/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Kallenberg.Internal.LevyProcesses.LebesgueTime

/-! # Auxiliary results: Local finiteness from bounded potentials

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.PotentialTheory

namespace GreenFiniteness

/-- The integral of the survival indicator against Lebesgue measure on the half-line is measurable
in the path. -/
private lemma measurable_lt_domainExitTime_indicator_one {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0) :=
    {p | (p.2 : WithTop ℝ≥0) < domainExitTime D p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_snd)
      ((measurable_domainExitTime hD).comp measurable_fst)
  have hInd : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) p :=
    measurable_const.indicator hS
  have hInt := hInd.lintegral_prod_right' (ν := lebesgueNNReal)
  convert hInt using 1
  funext ω
  have hs : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurableSet_lt WithTop.measurable_coe measurable_const
  rw [← lintegral_indicator hs (fun _ => (1 : ℝ≥0∞))]
  rfl

/-- A positive exit time gives positive mass to the corresponding initial time interval. -/
private lemma inner_integral_lt_domainExitTime_pos {E : Type*} [TopologicalSpace E]
    (D : Set E) (ω : ContinuousPath E) (hζ : 0 < domainExitTime D ω) :
    0 < ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
  obtain ⟨z, hz0, hzlt⟩ : ∃ z : ℝ≥0, 0 < z ∧ (z : WithTop ℝ≥0) < domainExitTime D ω := by
    by_cases htop : domainExitTime D ω = ⊤
    · refine ⟨1, one_pos, ?_⟩
      rw [htop]
      exact WithTop.coe_lt_top 1
    · obtain ⟨c, hceq⟩ := WithTop.ne_top_iff_exists.1 htop
      have hc : 0 < c := by
        rw [← hceq] at hζ
        exact WithTop.coe_lt_coe.mp hζ
      refine ⟨c / 2, half_pos hc, ?_⟩
      rw [← hceq]
      exact WithTop.coe_lt_coe.2 (half_lt_self hc)
  have hsub : Set.Iic z ⊆ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro t ht
    exact lt_of_le_of_lt (show (t : WithTop ℝ≥0) ≤ (z : WithTop ℝ≥0) from WithTop.coe_le_coe.mpr ht) hzlt
  have hle : ∫⁻ _ in Set.Iic z, (1 : ℝ≥0∞) ∂lebesgueNNReal ≤
      ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, (1 : ℝ≥0∞) ∂lebesgueNNReal :=
    lintegral_mono_set hsub
  have hIic : ∫⁻ _ in Set.Iic z, (1 : ℝ≥0∞) ∂lebesgueNNReal = (z : ℝ≥0∞) := by
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
      Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
  rw [hIic] at hle
  exact lt_of_lt_of_le (ENNReal.coe_pos.2 hz0) hle

/-- A positive value at an interior point gives a positive finite lower bound on an open
neighborhood in the domain. -/
private lemma exists_neighborhood_greenFunction_bound {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D)
    (hgy : 0 < greenFunction Q D y x) :
    ∃ (a : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin d))),
      0 < a ∧ a ≠ ⊤ ∧ IsOpen U ∧ y ∈ U ∧ U ⊆ D ∧
        ∀ z ∈ U, a ≤ greenFunction Q D z x := by
  obtain ⟨a, ha0, hafy⟩ := exists_between hgy
  have hatop : a ≠ ⊤ := by
    have hlt : a < ⊤ := lt_of_lt_of_le hafy le_top
    exact ne_top_of_lt hlt
  have hf_eq : (fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D z x) =
      greenPotential Q D (Measure.dirac x) := by
    funext z
    simp [greenPotential]
  have hexc : IsExcessiveOn Q (fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D z x) D := by
    have h := isExcessiveOn_greenPotential hQ hD (Measure.dirac x)
    rwa [← hf_eq] at h
  have hlsc : LowerSemicontinuousOn (fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D z x) D :=
    ((isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD _).1 hexc).2
  have hevent : ∀ᶠ z in 𝓝[D] y, a < greenFunction Q D z x :=
    (lowerSemicontinuousWithinAt_iff.mp (hlsc y hy)) a hafy
  have hevent' : ∀ᶠ z in 𝓝 y, a < greenFunction Q D z x := by
    rwa [nhdsWithin_eq_nhds.2 (hD.mem_nhds hy)] at hevent
  obtain ⟨U₀, hU₀_lower, hU₀_open, hyU₀⟩ := eventually_nhds_iff.1 hevent'
  refine ⟨a, U₀ ∩ D, ha0, hatop, hU₀_open.inter hD, ⟨hyU₀, hy⟩, Set.inter_subset_right,
    fun z hz => le_of_lt (hU₀_lower z hz.1)⟩

/-- A constant lower bound on the Green function of a point bounds the mass of the corresponding
set. -/
private lemma measure_le_of_greenPotential_bound {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)}
    {a : ℝ≥0∞} (ha0 : 0 < a)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUopen : IsOpen U)
    (hlower : ∀ z ∈ U, a ≤ greenFunction Q D z x)
    {C : ℝ≥0} (hC : greenPotential Q D ν x ≤ (C : ℝ≥0∞)) :
    ν U < ⊤ := by
  have hrestr_mono : ∫⁻ z in U, a ∂ν ≤ ∫⁻ z in U, greenFunction Q D x z ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    have hzlower : a ≤ greenFunction Q D z x := hlower z hz
    rw [greenFunction_comm hQ hD z x] at hzlower
    exact hzlower
  have h_lower : a * ν U ≤ greenPotential Q D ν x := by
    calc
      a * ν U = ∫⁻ z in U, a ∂ν := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ z in U, greenFunction Q D x z ∂ν := hrestr_mono
      _ ≤ ∫⁻ z, greenFunction Q D x z ∂ν := setLIntegral_le_lintegral U _
      _ = greenPotential Q D ν x := rfl
  have hleC : a * ν U ≤ (C : ℝ≥0∞) := h_lower.trans hC
  by_contra hnot
  have htop : ν U = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  have hmul : a * ν U = ⊤ := by
    rw [htop, ENNReal.mul_top ha0.ne']
  rw [hmul] at hleC
  exact ENNReal.coe_ne_top (top_le_iff.mp hleC)

/-- If all Green potentials on bounded open sets are bounded, then the measure is locally finite. -/
theorem finite {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) : IsLocallyFiniteMeasure ν := by
  refine ⟨fun y => ?_⟩
  let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y 1
  have hDopen : IsOpen D := Metric.isOpen_ball
  have hDbounded : Bornology.IsBounded D := Metric.isBounded_ball
  have hyD : y ∈ D := Metric.mem_ball_self zero_lt_one
  let F : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω =>
    ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, (1 : ℝ≥0∞) ∂lebesgueNNReal
  have hFmeas : Measurable F := measurable_lt_domainExitTime_indicator_one hDopen
  have hprob : IsProbabilityMeasure (Q y) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure y
  have hintQ_pos : 0 < ∫⁻ ω, F ω ∂Q y := by
    by_contra hnot
    have hz : ∫⁻ ω, F ω ∂Q y = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hF0 : F =ᵐ[Q y] 0 := (lintegral_eq_zero_iff hFmeas).1 hz
    have hae0 : ∀ᵐ ω ∂Q y, ω.1 0 = y :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero y
    obtain ⟨ω, hω0, hωzero⟩ := (hae0.and hF0).exists
    have hpos : 0 < F ω := by
      exact inner_integral_lt_domainExitTime_pos D ω
        (domainExitTime_pos_of_mem hDopen (by rw [hω0]; exact hyD))
    rw [hωzero] at hpos
    exact lt_irrefl _ hpos
  have hEq := (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hDopen
    (f := fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ≥0∞)) measurable_const (x := y) hyD).1
  have hint_vol_pos : 0 < ∫⁻ z, greenFunction Q D y z ∂volume := by
    have hEq' := hEq
    simp only [mul_one] at hEq'
    rw [hEq'.symm]
    exact hintQ_pos
  have hmeas_g : Measurable (fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D y z) := by
    change Measurable ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      greenFunction Q D p.1 p.2) ∘ Prod.mk y)
    exact (measurable_greenFunction hQ hDopen).comp measurable_prodMk_left
  have hsupp_pos : 0 < volume (Function.support fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D y z) :=
    (lintegral_pos_iff_support hmeas_g).1 hint_vol_pos
  obtain ⟨x, hxsupp⟩ := nonempty_of_measure_ne_zero hsupp_pos.ne'
  have hgyx_pos : 0 < greenFunction Q D y x := pos_iff_ne_zero.2 hxsupp
  have hxD : x ∈ D := by
    by_contra hxnot
    have hzero : greenFunction Q D y x = 0 := by
      simp only [greenFunction, killedDensity_of_notMem_right (Q := Q) y hxnot,
        ENNReal.ofReal_zero, lintegral_zero]
    exact hgyx_pos.ne' hzero
  obtain ⟨a, U, ha0, ha_top, hUopen, hyU, hUD, hlower⟩ :=
    exists_neighborhood_greenFunction_bound hQ hDopen hyD hgyx_pos
  obtain ⟨C, hC⟩ := hν D hDopen hDbounded
  have hUfin : ν U < ⊤ :=
    measure_le_of_greenPotential_bound hQ hDopen ν ha0 hUopen hlower (hC x hxD)
  exact ⟨U, hUopen.mem_nhds hyU, hUfin⟩

/-- In dimension `0`, a measure with bounded Green potentials is zero. -/
theorem zero {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) (hd : d = 0) : ν = 0 := by
  subst hd
  let D : Set (EuclideanSpace ℝ (Fin 0)) := Set.univ
  have hDopen : IsOpen D := isOpen_univ
  have hDbounded : Bornology.IsBounded D := by
    rw [Metric.isBounded_iff]
    refine ⟨1, fun {x} _ {y} _ => ?_⟩
    simp [Subsingleton.elim x y]
  obtain ⟨C, hC⟩ := hν D hDopen hDbounded
  have hgreen_top : ∀ x y : EuclideanSpace ℝ (Fin 0), greenFunction Q D x y = ⊤ := by
    intro x y
    have hx : x ∈ D := Set.mem_univ x
    have hy : y ∈ D := Set.mem_univ y
    have hdens : ∀ t : ℝ≥0, killedDensity Q D t x y = 1 := by
      intro t
      rw [killedDensity_of_mem hx hy]
      have hxy : x - y = 0 := Subsingleton.elim _ _
      have hdensity1 : brownianDensity 0 t (x - y) = 1 := by
        rw [hxy]
        simp [brownianDensity]
      have hempty : {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
          domainExitTime D ω < t} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro ω
        rw [Set.mem_ofPred_eq, show domainExitTime D ω = ⊤ from by
          rw [domainExitTime, hittingPos]
          have hset : {t : ℝ≥0 | 0 < t ∧ ω.1 t ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))ᶜ} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            simp
          rw [hset, Set.image_empty, sInf_empty]]
        exact not_lt_of_ge le_top
      rw [hdensity1, hempty]
      simp
    calc
      greenFunction Q D x y = ∫⁻ _ : ℝ≥0, ENNReal.ofReal 1 ∂lebesgueNNReal := by
        simp [greenFunction, hdens]
      _ = lebesgueNNReal Set.univ := by
        rw [show ENNReal.ofReal (1 : ℝ) = 1 by norm_num, lintegral_one]
      _ = ⊤ := Kallenberg.Internal.LevyProcesses.lebesgueNNReal_univ
  let x₀ : EuclideanSpace ℝ (Fin 0) := 0
  have hpot : greenPotential Q D ν x₀ = ⊤ * ν Set.univ := by
    calc
      greenPotential Q D ν x₀ = ∫⁻ _, (⊤ : ℝ≥0∞) ∂ν := by
        simp [greenPotential, hgreen_top x₀]
      _ = ⊤ * ν Set.univ := by
        rw [lintegral_const]
  have hle : ⊤ * ν Set.univ ≤ (C : ℝ≥0∞) := by
    rw [← hpot]
    exact hC x₀ (Set.mem_univ x₀)
  have hnu_zero : ν Set.univ = 0 := by
    by_contra hν0
    have htop : ⊤ * ν Set.univ = ⊤ := ENNReal.top_mul hν0
    rw [htop] at hle
    exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  exact Measure.measure_univ_eq_zero.mp hnu_zero

end GreenFiniteness

end Kallenberg.Internal.PotentialTheory
