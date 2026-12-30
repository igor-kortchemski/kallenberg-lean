/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.SignedIntensities
public import Kallenberg.Internal.PalmMeasures.SignedAverages
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.ErgodicTheory.WeightAverageProbabilityConvergence
import Kallenberg.Internal.ErgodicTheory.VagueConvergenceSubsequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Real

/-! # Auxiliary results: Weighted point averages in probability

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

/-- For the convergence in probability in [kallenberg2021], Theorem 31.6 (ii), let `(ξ, η)` be
stationary with `0 < ξ̄ < ∞` almost surely. With asymptotically invariant weights, the point
averages of a bounded measurable `f(θ_{-x} (ξ, η))` converge in probability to the conditional
expectation of `f` for the modified Palm distribution given the invariant σ-field of the pair,
evaluated at `(ξ, η)`. -/
theorem tendstoInMeasure_average_point_condExp [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ⨍ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop fun ω ↦
      (modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
  classical
  obtain ⟨U, V, hU, hV, hparts⟩ := SignedIntensities.parts hξ hst hpos hf hfC
  have hξstat : IsStationaryRandomMeasure ξ P := by
    refine ⟨hξ, fun s ↦ ?_⟩
    have hs := isTranslationStationary_of_isVAddStationaryPair hst s
    have hfun : (fun ω ↦ (ξ ω).translate s) = fun ω ↦ (ξ ω).map (s + ·) := by
      funext ω
      rw [Measure.translate]
      congr 1
      funext x
      exact add_comm x s
    rw [hfun]
    exact hs
  let Y : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ if j = 0 then U else if j = 1 then V else ξ
  have hY0 : Y 0 = U := by simp [Y]
  have hY1 : Y 1 = V := by simp [Y]
  have hY2 : Y 2 = ξ := by simp [Y]
  have hYstat : ∀ j, IsStationaryRandomMeasure (Y j) P := by
    intro j
    by_cases h0 : j = 0
    · subst j
      simpa [hY0] using hU
    · by_cases h1 : j = 1
      · subst j
        simpa [hY1] using hV
      · simpa [Y, h0, h1] using hξstat
  let X : ℕ → ℕ → Ω → ℝ≥0∞ := fun j n ω ↦ ∫⁻ x, p n x ∂Y j ω
  let Z : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ sampleIntensity (Y j) P ω
  have hZ0 : Z 0 = sampleIntensity U P := by
    simp [Z, hY0]
  have hZ1 : Z 1 = sampleIntensity V P := by
    simp [Z, hY1]
  have hZ2 : Z 2 = sampleIntensity ξ P := by
    simp [Z, hY2]
  have hX : ∀ j, TendstoInMeasureENNReal (X j) atTop (Z j) P := fun j ↦
    Kallenberg.Internal.ErgodicTheory.tendstoInMeasureENNReal_lintegral_sampleIntensity (hYstat j) hp hinv
  have hXmeas : ∀ j n, Measurable (X j n) := by
    intro j n
    exact (Measure.measurable_lintegral (hp n).measurable.coe_nnreal_ennreal).comp (hYstat j).measurable
  let R : ℕ → Ω → ℝ := fun n ω ↦
    ((X 0 n ω).toReal - (X 1 n ω).toReal) / (X 2 n ω).toReal
  have hRmeas : ∀ n, Measurable (R n) := by
    intro n
    dsimp only [R]
    exact ((ENNReal.measurable_toReal.comp (hXmeas 0 n)).sub
      (ENNReal.measurable_toReal.comp (hXmeas 1 n))).div
      (ENNReal.measurable_toReal.comp (hXmeas 2 n))
  have hRconv : TendstoInMeasure P R atTop fun ω ↦
      (modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hRmeas n).aestronglyMeasurable)]
    intro ns hns
    have hXns : ∀ j, TendstoInMeasureENNReal (fun n ω ↦ X j (ns n) ω) atTop (Z j) P := by
      intro j
      dsimp only [TendstoInMeasureENNReal]
      have h := TendstoInMeasure.comp (hX j) hns.tendsto_atTop
      simpa only [Function.comp_def] using h
    obtain ⟨ψ, hψ, hconv⟩ :=
      Kallenberg.Internal.ErgodicTheory.exists_strictMono_subseq_forall_tendsto_ae_of_tendstoInMeasureENNReal hXns
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hconv, hparts, hpos] with ω hconvω hpartsω hposω
    obtain ⟨_, _, hUfin, hVfin, hlim_eq⟩ := hpartsω
    have hfin0 : Z 0 ω ≠ ∞ := by
      rw [hZ0]
      exact hUfin
    have hfin1 : Z 1 ω ≠ ∞ := by
      rw [hZ1]
      exact hVfin
    have hfin2 : Z 2 ω ≠ ∞ := by
      rw [hZ2]
      exact ne_of_lt hposω.2
    have ht0 : Tendsto (fun i ↦ (X 0 (ns (ψ i)) ω).toReal) atTop (𝓝 ((Z 0 ω).toReal)) :=
      (ENNReal.tendsto_toReal hfin0).comp (hconvω 0)
    have ht1 : Tendsto (fun i ↦ (X 1 (ns (ψ i)) ω).toReal) atTop (𝓝 ((Z 1 ω).toReal)) :=
      (ENNReal.tendsto_toReal hfin1).comp (hconvω 1)
    have ht2 : Tendsto (fun i ↦ (X 2 (ns (ψ i)) ω).toReal) atTop (𝓝 ((Z 2 ω).toReal)) :=
      (ENNReal.tendsto_toReal hfin2).comp (hconvω 2)
    have hden_pos : 0 < (Z 2 ω).toReal := by
      rw [hZ2]
      exact ENNReal.toReal_pos (ne_of_gt hposω.1) (ne_of_lt hposω.2)
    have hlim_eq' : ((Z 0 ω).toReal - (Z 1 ω).toReal) / (Z 2 ω).toReal =
        (modifiedPalmDistribution ξ η P)[f |
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) := by
      simp only [hZ0, hZ1, hZ2]
      exact hlim_eq
    have hratio : Tendsto (fun i ↦ R (ns (ψ i)) ω) atTop (𝓝
        ((modifiedPalmDistribution ξ η P)[f |
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω))) := by
      dsimp only [R]
      have h := (ht0.sub ht1).div ht2 hden_pos.ne'
      rw [hlim_eq'] at h
      exact h
    exact hratio
  have havg_eq_R : ∀ n,
      (fun ω ↦ ⨍ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) =ᵐ[P] R n := by
    intro n
    filter_upwards [hξ.ae_isBoundedlyFinite, hparts] with ω hbf hpartsω
    obtain ⟨hUeqω, hVeqω, _, _, _⟩ := hpartsω
    have hvadd : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.vaddPair (-x) (ξ ω, η ω) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite hbf
    have hw := SignedAverages.weighted (g := fun x ↦ f (Measure.vaddPair (-x) (ξ ω, η ω)))
      (ξ ω) (hf.comp hvadd) (fun x ↦ hfC _) (p := p n) (hp n).measurable
    dsimp only [R]
    rw [hw, ← hUeqω, ← hVeqω]
    simp [X, Y]
  exact TendstoInMeasure.congr_left (fun n ↦ (havg_eq_R n).symm) hRconv

end Kallenberg.Internal.PalmMeasures
