/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.UniformSphereLaw
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation

/-! # Auxiliary results: A connected open set left almost surely from one point is Greenian

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The exit expectation of the constant function `1` is the probability of a finite exit time. -/
private lemma exitExpectation_one_eq_toReal_prob (x : EuclideanSpace ℝ (Fin d)) :
    exitExpectation Q D (fun _ ↦ 1) x = (Q x {ω | domainExitTime D ω < ⊤}).toReal := by
  rw [exitExpectation, setIntegral_const, measureReal_def, smul_eq_mul, mul_one]

/-- The exit expectation of `1` equals `1` exactly when the exit time is almost surely finite. -/
private lemma exitExpectation_one_eq_one_iff (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d))
    [IsProbabilityMeasure (Q x)] :
    exitExpectation Q D (fun _ ↦ 1) x = 1 ↔ ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω < ⊤}
  have hS : MeasurableSet S := measurableSet_lt (measurable_domainExitTime hD) measurable_const
  change exitExpectation Q D (fun _ ↦ 1) x = 1 ↔ S ∈ ae (Q x)
  rw [exitExpectation_one_eq_toReal_prob]
  constructor
  · intro h
    have hm : Q x S = 1 :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 (by simpa using h)
    have hc : Sᶜᶜ ∈ ae (Q x) := compl_mem_ae_iff.2 ((prob_compl_eq_zero_iff hS).2 hm)
    simpa only [compl_compl] using hc
  · intro h
    have hc : Sᶜᶜ ∈ ae (Q x) := by simpa only [compl_compl] using h
    have hm : Q x S = 1 := (prob_compl_eq_zero_iff hS).1 (compl_mem_ae_iff.1 hc)
    rw [show {ω | domainExitTime D ω < ⊤} = S from rfl, hm]
    simp

/-- In dimension zero, no Brownian family has an almost surely finite domain exit time. -/
private lemma not_exists_ae_domainExitTime_lt_top_fin_zero
    {Q : Kernel (EuclideanSpace ℝ (Fin 0)) (ContinuousPath (EuclideanSpace ℝ (Fin 0)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin 0))} :
    ¬ ∃ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
  rintro ⟨x, hx, hfin⟩
  let connProbabilityMeasure : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  obtain ⟨ω, hω⟩ := hfin.exists
  have hDuniv : D = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hyx : y = x := Subsingleton.elim _ _
    simpa only [hyx] using hx
  have htop : domainExitTime D ω = ⊤ := by
    unfold domainExitTime
    rw [hDuniv, Set.compl_univ]
    exact Kallenberg.Internal.BrownianCalculus.hittingPos_eq_top_iff.2 (fun _ _ hmem ↦ by simp at hmem)
  rw [htop] at hω
  exact lt_irrefl _ hω

/-- In positive dimension, almost sure exit at one point propagates through a preconnected open set.
-/
private lemma ae_domainExitTime_lt_top_of_preconnected [NeZero d] (hQ : IsBrownianFamily Q)
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hex : ∃ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤) :
    ∀ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ := by
  let connNonemptyFin : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (NeZero.pos d)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := exitExpectation Q D (fun _ ↦ 1)
  have hharm : InnerProductSpace.HarmonicOnNhd h D :=
    harmonicOnNhd_exitExpectation hQ hD measurable_const (C := 1) (fun y ↦ by simp)
  have hcont : ContinuousOn h D := hharm.continuousOn
  have hMVP : HasMeanValueProperty h D :=
    (harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hD h).1.1 hharm
  have hnonneg : ∀ x, 0 ≤ h x := by
    intro x
    let connProbabilityMeasure : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    change 0 ≤ exitExpectation Q D (fun _ ↦ 1) x
    rw [exitExpectation_one_eq_toReal_prob]
    exact ENNReal.toReal_nonneg
  have hle : ∀ x, h x ≤ 1 := by
    intro x
    let connProbabilityMeasure : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    change exitExpectation Q D (fun _ ↦ 1) x ≤ 1
    rw [exitExpectation_one_eq_toReal_prob]
    exact measureReal_le_one
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | x ∈ D ∧ h x = 1}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hxA
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD x hxA.1
    have hclosedD : Metric.closedBall x (ε / 2) ⊆ D :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεD
    have hballA : Metric.ball x (ε / 2) ⊆ A := by
      intro y hy
      have hyclosed : y ∈ Metric.closedBall x (ε / 2) := Metric.ball_subset_closedBall hy
      refine ⟨hclosedD hyclosed, ?_⟩
      by_cases hyx : y = x
      · simpa only [hyx] using hxA.2
      have hr : 0 < dist y x := dist_pos.2 hyx
      have hrle : dist y x ≤ ε / 2 := Metric.mem_closedBall.1 hyclosed
      have hsphereD : Metric.closedBall x (dist y x) ⊆ D :=
        (Metric.closedBall_subset_closedBall hrle).trans hclosedD
      have hint : ∫ z, h z ∂sphereUniform x (dist y x) = 1 := by
        rw [hMVP.integral_eq x _ hr hsphereD, hxA.2]
      exact eq_const_of_continuousOn_sphere_of_integral_sphereUniform_eq x hr
        (hcont.mono (Metric.sphere_subset_closedBall.trans hsphereD)) (fun z _ ↦ hle z) hint y
        (Metric.mem_sphere.2 rfl)
    exact mem_of_superset (Metric.ball_mem_nhds x (half_pos hε)) hballA
  have hclosure : closure A ∩ D ⊆ A := by
    rintro x ⟨hxcl, hxD⟩
    refine ⟨hxD, ?_⟩
    let B : Set (EuclideanSpace ℝ (Fin d)) := (D ∩ h ⁻¹' ({1}ᶜ))ᶜ
    have hBclosed : IsClosed B :=
      (hcont.isOpen_inter_preimage hD isOpen_compl_singleton).isClosed_compl
    have hAB : A ⊆ B := by
      intro y hy
      simp only [B, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_and, not_not]
      intro _
      exact hy.2
    by_contra hx1
    exact (closure_minimal hAB hBclosed hxcl) ⟨hxD, hx1⟩
  obtain ⟨x₀, hx₀D, hx₀fin⟩ := hex
  have hx₀A : x₀ ∈ A := by
    refine ⟨hx₀D, ?_⟩
    let connProbabilityMeasure : IsProbabilityMeasure (Q x₀) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x₀
    exact (exitExpectation_one_eq_one_iff hD x₀).2 hx₀fin
  have hDA : D ⊆ A := hconn.subset_of_closure_inter_subset hAopen ⟨x₀, hx₀D, hx₀A⟩ hclosure
  intro x hxD
  let connProbabilityMeasure : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  exact (exitExpectation_one_eq_one_iff hD x).1 (hDA hxD).2

/-- [kallenberg2021], before Theorem 34.8: a connected open set `D` is Greenian as soon as Brownian
motion leaves it almost surely from one of its points. -/
theorem isGreenian_of_exists_ae_domainExitTime_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hconn : IsPreconnected D)
    (h : ∃ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤) : IsGreenian Q D := by
  by_cases hd : 3 ≤ d
  · exact Or.inl hd
  refine Or.inr ?_
  by_cases hd0 : d = 0
  · subst d
    exact (not_exists_ae_domainExitTime_lt_top_fin_zero hQ h).elim
  let connNeZero : NeZero d := ⟨hd0⟩
  exact ae_domainExitTime_lt_top_of_preconnected hQ hD hconn h

end Kallenberg.Internal.PotentialTheory
