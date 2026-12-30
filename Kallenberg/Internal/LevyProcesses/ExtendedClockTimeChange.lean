/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CompensatorClock

/-! # The time change for a compensator of any total mass, on an extension

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

* `lintegral_expNegENN_of_isPoissonProcess`: the Laplace functional of a Poisson process.
* `measurable_restrict_lt`: the restriction of a random measure to the times after an independent
  random level is measurable.
* `lintegral_exp_map_clock_eq_one`: the exponential formula for the image of a point process under
  the clock of its compensator.
* `exists_isPoissonProcess_restrict_eq_map_clock`: the image under the clock is a stopped Poisson
  process, on an extension. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

open Kallenberg.Internal.PointProcesses

/-! ### The Laplace functional of a Poisson process, and a random restriction -/

section Tail

/-- The Laplace functional of a Poisson process: `E exp (- ∫ f dη) = exp (- ∫ (1 - e^{-f}) dμ)` for
every measurable `f ≥ 0`. -/
theorem lintegral_expNegENN_of_isPoissonProcess {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace T] {η : Ω → Measure T} {μ : Measure T} [SigmaFinite μ] (hη : IsPoissonProcess η μ P) {f : T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, expNegENN (∫⁻ t, f t ∂η ω) ∂P = expNegENN (∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂μ) := by
  have h := (Internal.BrownianCalculus.isConditionallyPoisson_bot_iff.2 hη).condExp_expNeg f hf
  rw [condExp_bot] at h
  obtain ⟨ω, hω⟩ := h.exists
  simp only [← oneSubExpNeg_eq_ofReal] at hω
  rw [Internal.BrownianCalculus.integral_expNeg_eq_toReal (g := fun ω ↦ ∫⁻ t, f t ∂η ω)
    ((Measure.measurable_lintegral hf).comp hη.measurable)] at hω
  have h1 : ∫⁻ ω, expNegENN (∫⁻ t, f t ∂η ω) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω ↦ expNegENN_le_one _).trans (by simp))
  rw [← ENNReal.ofReal_toReal h1, hω, expNegENN_eq_ofReal_expNeg]

/-- Let `R` be a random level in `[0, ∞]` and `M` a random measure on `ℝ₊`, on two spaces. The
restriction of `M` to the times after `R` is measurable on the product. Nothing is assumed on the
finiteness of `M`. -/
theorem measurable_restrict_lt {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {R : Ω → ℝ≥0∞} (hR : Measurable R)
    {M : Ω₀ → Measure ℝ≥0} (hM : Measurable M) :
    Measurable fun p : Ω × Ω₀ ↦ (M p.2).restrict {t : ℝ≥0 | R p.1 < t} := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let r : ℚ → ℝ≥0 := fun q ↦ Real.toNNReal q
  let E : Ω → ℚ → Set ℝ≥0 := fun ω q ↦ {t | R ω < r q ∧ r q < t}
  have hE (ω : Ω) : B ∩ {t : ℝ≥0 | R ω < t} = ⋃ q, B ∩ E ω q := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨hB, ht⟩
      obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
      exact ⟨q, hB, h1, ENNReal.coe_lt_coe.1 h2⟩
    · rintro ⟨q, hB, h1, h2⟩
      exact ⟨hB, h1.trans (ENNReal.coe_lt_coe.2 h2)⟩
  have hdir (ω : Ω) : Directed (· ⊆ ·) fun q ↦ B ∩ E ω q := by
    intro q q'
    by_cases h : R ω < r q
    · by_cases h' : R ω < r q'
      · rcases le_total (r q) (r q') with hq | hq
        · exact ⟨q, subset_rfl, fun t ht ↦ ⟨ht.1, h, hq.trans_lt ht.2.2⟩⟩
        · exact ⟨q', fun t ht ↦ ⟨ht.1, h', hq.trans_lt ht.2.2⟩, subset_rfl⟩
      · exact ⟨q, subset_rfl, fun t ht ↦ absurd ht.2.1 h'⟩
    · exact ⟨q', fun t ht ↦ absurd ht.2.1 h, subset_rfl⟩
  have hval (p : Ω × Ω₀) : (M p.2).restrict {t : ℝ≥0 | R p.1 < t} B =
      ⨆ q, {p : Ω × Ω₀ | R p.1 < r q}.indicator (fun p ↦ M p.2 (B ∩ Set.Ioi (r q))) p := by
    rw [Measure.restrict_apply hB, hE, (hdir p.1).measure_iUnion]
    refine iSup_congr fun q ↦ ?_
    by_cases h : R p.1 < r q
    · rw [Set.indicator_of_mem (show p ∈ {p : Ω × Ω₀ | R p.1 < r q} from h)]
      congr 1
      ext t
      simp [E, h]
    · rw [Set.indicator_of_notMem (show p ∉ {p : Ω × Ω₀ | R p.1 < r q} from h)]
      have h0 : B ∩ E p.1 q = ∅ := by
        ext t
        simp [E, h]
      rw [h0, measure_empty]
  simp only [hval]
  refine Measurable.iSup fun q ↦ ?_
  exact Measurable.indicator ((Measure.measurable_coe (hB.inter measurableSet_Ioi)).comp (hM.comp measurable_snd))
    (measurableSet_lt (hR.comp measurable_fst) measurable_const)

end Tail

/-! ### The image under the clock of the compensator -/

section Clock

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {ξ ξh : Ω → Measure ℝ≥0}

/-- A function of the clock of a compensator is predictable, for a space of marks with one point. -/
private lemma isPredictableOnMarks_clock (hξ : IsTimeCompensator 𝓕 P ξ ξh) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    IsPredictableOnMarks 𝓕 fun t ω (_ : Unit) ↦ f (Measure.clock (ξh ω) t) :=
  hf.comp ((measurable_predictable_clock hξ).comp (@measurable_fst _ _ 𝓕.predictable _))

/-- An integral over the image under the clock, as an integral over marked times. -/
private lemma lintegral_map_clock_eq (hξ : IsTimeCompensator 𝓕 P ξ ξh) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (μ : Measure ℝ≥0) (ω : Ω) :
    ∫⁻ t, f t ∂μ.map (Measure.clock (ξh ω)) = ∫⁻ p, f (Measure.clock (ξh ω) p.1) ∂μ.map fun t ↦ (t, ()) := by
  have hc := measurable_clock (hξ.isTimeRandomMeasure.isBoundedlyFinite ω)
  rw [lintegral_map hf hc, lintegral_map (f := fun p : ℝ≥0 × Unit ↦ f (Measure.clock (ξh ω) p.1))
    ((hf.comp hc).comp measurable_fst) measurable_prodMk_unit]

variable [IsProbabilityMeasure P]

/-- The image of a random measure on `(0, ∞)` under the clock of its compensator is a random
measure. -/
theorem measurable_map_clock (hξ : IsTimeCompensator 𝓕 P ξ ξh) : Measurable fun ω ↦ (ξ ω).map (Measure.clock (ξh ω)) := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp only [← lintegral_indicator_one hB, lintegral_map_clock_eq hξ (measurable_one.indicator hB)]
  exact Kallenberg.Internal.Discounted.measurable_markedLIntegral (isCompensatorMeasure_map_unit hξ).source
    (isPredictableOnMarks_clock hξ (measurable_one.indicator hB))

variable [𝓕.IsRightContinuous]

/-- The exponential formula on the time scale of the compensator: let `η` be the image of a simple,
quasi-left-continuous point process `ξ` under the clock of its compensator `ξh`, and let `f ≥ 0` be
such that `∫ (1 - e^{-f}) dλ < ∞`. Then `E (exp (- ∫ f dη) exp (∫_{[0, R]} (1 - e^{-f}) dλ)) = 1`,
where `R = ξh (0, ∞)` is the total mass, which can be finite or not. -/
theorem lintegral_exp_map_clock_eq_one (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeCompensator 𝓕 P ξ ξh)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal ≠ ∞) :
    ∫⁻ ω, expNegENN (∫⁻ t, f t ∂(ξ ω).map (Measure.clock (ξh ω))) *
      Internal.BrownianCalculus.expENN (∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh ω Set.univ}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal) ∂P = 1 := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  have hg : Measurable fun t ↦ ENNReal.oneSubExpNeg (f t) := measurable_oneSubExpNeg.comp hf
  have hcomp : ∀ᵐ ω ∂P, ∫⁻ p, ENNReal.oneSubExpNeg (f (Measure.clock (ξh ω) p.1)) ∂(ξh ω).map (fun t ↦ (t, ())) =
      ∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh ω Set.univ}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal := by
    filter_upwards [ae_forall_compensator_singleton_eq_zero h𝓕 hξ hql] with ω hω
    rw [← lintegral_map_clock_eq hξ hg, map_clock_eq_restrict (hξ.isTimeRandomMeasure.isBoundedlyFinite ω) hω]
  have h := lintegral_exp_compensated_eq_one h𝓕 (isMarkedPointProcess_map_unit hξ hsimple) (isCompensatorMeasure_map_unit hξ)
    (by simpa only [fst_map_prodMk_unit] using hql) (isPredictableOnMarks_clock hξ hf) hfin
    (hcomp.mono fun ω hω ↦ hω.le.trans (setLIntegral_le_lintegral _ _))
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [hcomp] with ω hω
  rw [hω, lintegral_map_clock_eq hξ hf]
  rfl

end Clock

/-! ### The extension -/

section Extension

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Let `M` be a unit rate Poisson process on another space. The image of `ξ` under the clock of its
compensator, continued after the total mass of the compensator by the points of `M`, is a unit rate
Poisson process on the product space. -/
theorem isPoissonProcess_map_clock_add_restrict (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0}
    (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {M : Ω₀ → Measure ℝ≥0}
    (hM : IsPoissonProcess M lebesgueNNReal P₀) :
    IsPoissonProcess (fun p : Ω × Ω₀ ↦ (ξ p.1).map (Measure.clock (ξh p.1)) +
      (M p.2).restrict {t : ℝ≥0 | ξh p.1 Set.univ < t}) lebesgueNNReal (P.prod P₀) := by
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hR : Measurable fun ω ↦ ξh ω Set.univ := (Measure.measurable_coe MeasurableSet.univ).comp hξ.isTimeRandomMeasure.measurable
  have hD (ω : Ω) : MeasurableSet {t : ℝ≥0 | ξh ω Set.univ < t} := measurableSet_lt measurable_const measurable_coe_nnreal_ennreal
  have hN : Measurable fun p : Ω × Ω₀ ↦ (ξ p.1).map (Measure.clock (ξh p.1)) +
      (M p.2).restrict {t : ℝ≥0 | ξh p.1 Set.univ < t} := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [Measure.add_apply]
    exact ((Measure.measurable_coe hB).comp ((measurable_map_clock hξ).comp measurable_fst)).add
      ((Measure.measurable_coe hB).comp (measurable_restrict_lt hR hM.measurable))
  refine isPoissonProcess_of_laplace hN fun f hf hfin ↦ ?_
  set C : ℝ≥0∞ := ∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal with hC
  -- the Laplace functional of the part of `M` after a fixed level
  have htail (ω : Ω) : ∫⁻ ω₀, expNegENN (∫⁻ t in {t : ℝ≥0 | ξh ω Set.univ < t}, f t ∂M ω₀) ∂P₀ =
      expNegENN (∫⁻ t in {t : ℝ≥0 | ξh ω Set.univ < t}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal) := by
    have e (t : ℝ≥0) : ENNReal.oneSubExpNeg ({t : ℝ≥0 | ξh ω Set.univ < t}.indicator f t) =
        {t : ℝ≥0 | ξh ω Set.univ < t}.indicator (fun t ↦ ENNReal.oneSubExpNeg (f t)) t := by
      by_cases ht : t ∈ {t : ℝ≥0 | ξh ω Set.univ < t}
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, oneSubExpNeg_zero]
    have h := lintegral_expNegENN_of_isPoissonProcess hM (hf.indicator (hD ω))
    simp only [e, lintegral_indicator (hD ω)] at h
    exact h
  -- the mass after the level is the whole mass minus the mass before it
  have hsplit (ω : Ω) : expNegENN (∫⁻ t in {t : ℝ≥0 | ξh ω Set.univ < t}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal) =
      expNegENN C * Internal.BrownianCalculus.expENN
        (∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh ω Set.univ}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal) := by
    have hcompl : {t : ℝ≥0 | ξh ω Set.univ < t}ᶜ = {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh ω Set.univ} := by
      ext t
      simp
    have h1 := lintegral_add_compl (μ := lebesgueNNReal) (fun t ↦ ENNReal.oneSubExpNeg (f t)) (hD ω)
    rw [hcompl, ← hC] at h1
    rw [← h1, expNegENN_add, mul_assoc, Internal.BrownianCalculus.expNegENN_mul_expENN
      (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)), mul_one]
  have hinner (ω : Ω) : ∫⁻ ω₀, expNegENN (∫⁻ t, f t ∂((ξ ω).map (Measure.clock (ξh ω)) +
      (M ω₀).restrict {t : ℝ≥0 | ξh ω Set.univ < t})) ∂P₀ =
        expNegENN C * (expNegENN (∫⁻ t, f t ∂(ξ ω).map (Measure.clock (ξh ω))) * Internal.BrownianCalculus.expENN
          (∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh ω Set.univ}, ENNReal.oneSubExpNeg (f t) ∂lebesgueNNReal)) := by
    simp only [lintegral_add_measure, expNegENN_add]
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (expNegENN_le_one _)), htail, hsplit, mul_left_comm]
  have hmeas : Measurable fun p : Ω × Ω₀ ↦ expNegENN (∫⁻ t, f t ∂((ξ p.1).map (Measure.clock (ξh p.1)) +
      (M p.2).restrict {t : ℝ≥0 | ξh p.1 Set.univ < t})) :=
    Internal.BrownianCalculus.continuous_expNegENN.measurable.comp ((Measure.measurable_lintegral hf).comp hN)
  rw [lintegral_prod _ hmeas.aemeasurable]
  simp only [hinner]
  rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (expNegENN_le_one _)),
    lintegral_exp_map_clock_eq_one h𝓕 hξ hsimple hql hf hfin, mul_one]

/-- [kallenberg2021], after Theorem 15.15, for any total mass of the compensator: on an extension of
the probability space there is a unit rate Poisson process `N` on `ℝ₊` such that, almost surely, the
image of `ξ` under the clock `t ↦ ξh (0, t]` is the restriction of `N` to the interval
`[0, ξh (0, ∞)]`. The right end is included where it is finite: the last point of `ξ` can be there.
-/
theorem exists_isPoissonProcess_restrict_eq_map_clock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0}
    (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (N : Ω' → Measure ℝ≥0),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsPoissonProcess N lebesgueNNReal P' ∧
        ∀ᵐ ω ∂P', (ξ (π ω)).map (Measure.clock (ξh (π ω))) = (N ω).restrict {t | (t : ℝ≥0∞) ≤ ξh (π ω) Set.univ} := by
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨Ω₀, m₀, P₀, M, hP₀, hM⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess lebesgueNNReal
  have hne : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  refine ⟨Ω × Ω₀, inferInstance, P.prod P₀, Prod.fst, _, inferInstance, measurePreserving_fst, Prod.fst_surjective,
    isPoissonProcess_map_clock_add_restrict h𝓕 hξ hsimple hql hM, .of_forall fun p ↦ ?_⟩
  have hfin := hξ.isTimeRandomMeasure.isBoundedlyFinite p.1
  have hA : MeasurableSet {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh p.1 Set.univ} := measurableSet_le measurable_coe_nnreal_ennreal measurable_const
  have h1 : ((ξ p.1).map (Measure.clock (ξh p.1))).restrict {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh p.1 Set.univ} =
      (ξ p.1).map (Measure.clock (ξh p.1)) := by
    refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff (measurable_clock hfin).aemeasurable hA).2 (.of_forall fun s ↦ ?_))
    rw [coe_clock hfin]
    exact measure_mono (Set.subset_univ _)
  have h2 : ((M p.2).restrict {t : ℝ≥0 | ξh p.1 Set.univ < t}).restrict {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh p.1 Set.univ} = 0 := by
    have h0 : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ξh p.1 Set.univ} ∩ {t : ℝ≥0 | ξh p.1 Set.univ < t} = ∅ := by
      ext t
      simp
    rw [Measure.restrict_restrict hA, h0, Measure.restrict_empty]
  rw [Measure.restrict_add, h1, h2, add_zero]

end Extension

end Kallenberg.Internal.LevyProcesses
