/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Counterexamples.DefinitionsConditional
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.OptionalJumpDefinitions
public import Kallenberg.Internal.Discounted.Examples
public import Kallenberg.Internal.PureJump.HiddenCoordinate
public import Kallenberg.Internal.PureJump.TrivialField

import all Kallenberg.Internal.PureJump.HiddenCoordinate
import all Kallenberg.Internal.PureJump.TrivialField
import Kallenberg.Internal.JumpProcess.Paths
import Kallenberg.Compensator.RandomMeasures
import Kallenberg.Feller.Compactification
import Kallenberg.Internal.Feller.ZeroAtInfty

/-! # Proofs of the counterexamples on compensators, jump processes and semigroups

The statements are in `Kallenberg.Counterexamples.JumpSemigroups`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe v

namespace Kallenberg.Internal.Counterexamples.JumpSemigroup

open Kallenberg

/-! ### A multiple of the Dirac mass at time `1` -/

section SmulDirac

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The measure `c δ_1`, with one mark, for every sample point. -/
noncomputable def smulDirac (Ω : Type*) (c : ℝ≥0∞) : Ω → Measure (ℝ≥0 × Unit) := fun _ ↦ c • Measure.dirac (1, ())

lemma smulDirac_of_mem (c : ℝ≥0∞) (ω : Ω) {A : Set (ℝ≥0 × Unit)} (h : ((1 : ℝ≥0), ()) ∈ A) : smulDirac Ω c ω A = c := by
  rw [smulDirac, Measure.smul_apply, Measure.dirac_apply_of_mem h, smul_eq_mul, mul_one]

lemma smulDirac_of_notMem (c : ℝ≥0∞) (ω : Ω) {A : Set (ℝ≥0 × Unit)} (h : ((1 : ℝ≥0), ()) ∉ A) : smulDirac Ω c ω A = 0 := by
  rw [smulDirac, Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h, smul_zero]

lemma smulDirac_Ioc (c : ℝ≥0∞) (ω : Ω) (t : ℝ≥0) : smulDirac Ω c ω (Set.Ioc 0 t ×ˢ Set.univ) = if t < 1 then 0 else c := by
  split_ifs with h
  · exact smulDirac_of_notMem c ω fun hm ↦ absurd hm.1.2 (not_le.2 h)
  · exact smulDirac_of_mem c ω ⟨⟨one_pos, not_lt.1 h⟩, trivial⟩

lemma isMarkedRandomMeasure_smulDirac {c : ℝ≥0∞} (hc : c ≤ 1) : IsMarkedRandomMeasure (smulDirac Ω c) where
  measurable := measurable_const
  measure_zero ω := smulDirac_of_notMem c ω (by simp)
  isBoundedlyFinite ω := ⟨fun B _ ↦ (measure_mono (Set.subset_univ B)).trans_lt (by
    rw [smulDirac_of_mem c ω (Set.mem_univ _)]
    exact hc.trans_lt ENNReal.one_lt_top)⟩

lemma isPredictableMeasure_smulDirac (𝓕 : Filtration ℝ≥0 m) (c : ℝ≥0∞) : IsPredictableMeasure 𝓕 (smulDirac Ω c) := by
  intro B hB _
  have hmeas : Measurable fun t : ℝ≥0 ↦ ((c • Measure.dirac ((1 : ℝ≥0), ()) : Measure (ℝ≥0 × Unit)) (Set.Ioc 0 t ×ˢ B)).toReal :=
    ENNReal.measurable_toReal.comp
      (Monotone.measurable fun s t hst ↦ measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) le_rfl))
  exact Kallenberg.Internal.Discounted.isStronglyPredictable_of_measurable_time (𝓕 := 𝓕) hmeas

lemma survivalProcess_smulDirac (c : ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    survivalProcess (smulDirac Ω c) t ω = if t < 1 then 1 else 1 - c.toReal := by
  rw [survivalProcess, markProcess, smulDirac_Ioc]
  split_ifs <;> simp

lemma leftSurvival_smulDirac (c : ℝ≥0∞) (ω : Ω) : leftSurvival (smulDirac Ω c) 1 ω = 1 := by
  rw [leftSurvival, smulDirac_of_notMem c ω (by simp)]
  simp

lemma integral_smulDirac (c : ℝ≥0∞) (ω : Ω) (f : ℝ≥0 × Unit → ℝ) : ∫ p, f p ∂smulDirac Ω c ω = c.toReal * f (1, ()) := by
  rw [smulDirac, integral_smul_measure, integral_dirac, smul_eq_mul]

lemma markedIntegral_smulDirac (U : ℝ≥0 → Ω → Unit → ℝ) (c : ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    markedIntegral U (smulDirac Ω c) t ω = if t < 1 then 0 else c.toReal * U 1 ω () := by
  classical
  rw [markedIntegral, smulDirac, Measure.restrict_smul, restrict_dirac]
  split_ifs with h1 h2 h2
  · exact absurd h1.1.2 (not_le.2 h2)
  · rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  · simp
  · exact absurd ⟨⟨one_pos, not_lt.1 h2⟩, trivial⟩ h1

lemma integrable_smulDirac {c : ℝ≥0∞} (hc : c ≤ 1) (ω : Ω) (f : ℝ≥0 × Unit → ℝ) : Integrable f (smulDirac Ω c ω) :=
  (integrable_dirac (by simp)).smul_measure (hc.trans_lt ENNReal.one_lt_top).ne

lemma discountedIntegrand_smulDirac {c : ℝ≥0∞} (hc : c.toReal < 1) (ω : Ω) :
    discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Ω c) 1 ω () = (1 - c.toReal)⁻¹ := by
  have h : 1 - c.toReal ≠ 0 := by linarith
  rw [discountedIntegrand, survivalProcess_smulDirac, markedIntegral_smulDirac]
  simp only [lt_irrefl, ite_false, mul_one]
  field_simp
  ring

lemma terminalSurvival_smulDirac (c : ℝ≥0∞) (ω : Ω) : terminalSurvival (smulDirac Ω c) ω = 1 - c.toReal := by
  rw [terminalSurvival, smulDirac_of_mem c ω (Set.mem_univ _)]

lemma isPredictableOnMarks_one (𝓕 : Filtration ℝ≥0 m) : IsPredictableOnMarks 𝓕 fun _ (_ : Ω) (_ : Unit) ↦ (1 : ℝ) := by
  unfold IsPredictableOnMarks
  exact measurable_const

lemma smulDirac_one : smulDirac Ω 1 = fun _ ↦ Measure.dirac (1, ()) := by
  funext ω
  exact one_smul _ _

end SmulDirac

/-! ### 10.24 and 10.25: the formula for the discounted compensator, taken literally -/

section TailDiscount

variable {Ω : Type*} {m : MeasurableSpace Ω}

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma isTailDiscountedCompensator_smulDirac (𝓕 : Filtration ℝ≥0 m) {c : ℝ≥0∞} (h0 : 0 < c) (hc : c ≤ 1) :
    IsTailDiscountedCompensator 𝓕 P (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) (fun _ ↦ Measure.dirac (1, ())) (smulDirac Ω c) where
  isMarkedRandomMeasure := isMarkedRandomMeasure_smulDirac hc
  isPredictableMeasure := isPredictableMeasure_smulDirac 𝓕 c
  measure_univ_le_one := .of_forall fun ω ↦ (smulDirac_of_mem c ω (Set.mem_univ _)).trans_le hc
  measure_gt_eq_zero := .of_forall fun ω ↦ smulDirac_of_notMem c ω fun h ↦ lt_irrefl ((1 : ℝ≥0) : WithTop ℝ≥0) h
  ae_eq := .of_forall fun ω ↦ by
    have h : (c • Measure.dirac ((1 : ℝ≥0), ()) : Measure (ℝ≥0 × Unit)) (Set.Ici ((1 : ℝ≥0), ()).1 ×ˢ Set.univ) = c :=
      smulDirac_of_mem c ω ⟨le_rfl, trivial⟩
    rw [weightedMeasure]
    conv_rhs => rw [smulDirac]
    rw [withDensity_smul_measure, dirac_withDensity, h, smul_smul,
      ENNReal.mul_inv_cancel h0.ne' (hc.trans_lt ENNReal.one_lt_top).ne, one_smul]

lemma isCompensatorMeasure_const (𝓕 : Filtration ℝ≥0 m) :
    IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) fun _ ↦ ()) fun _ ↦ Measure.dirac (1, ()) :=
  (Kallenberg.Internal.Discounted.isDiscountedCompensator_const 𝓕 one_pos).1

theorem exists_isTailDiscountedCompensator_not_unique (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η : Ω → Measure (ℝ≥0 × Unit)),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
      (∀ c : ℝ≥0∞, 0 < c → c ≤ 1 → IsTailDiscountedCompensator 𝓕 P τ η fun _ ↦ c • Measure.dirac (1, ())) ∧
      ¬ ∀ ζ ζ' : Ω → Measure (ℝ≥0 × Unit), IsTailDiscountedCompensator 𝓕 P τ η ζ → IsTailDiscountedCompensator 𝓕 P τ η ζ' →
        ∀ᵐ ω ∂P, ζ' ω = ζ ω := by
  refine ⟨fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0), fun _ ↦ Measure.dirac (1, ()), fun _ ↦ rfl, fun _ ↦ rfl, isCompensatorMeasure_const 𝓕,
    fun c h0 hc ↦ isTailDiscountedCompensator_smulDirac 𝓕 h0 hc, fun h ↦ ?_⟩
  obtain ⟨ω, hω⟩ := (h _ _ (isTailDiscountedCompensator_smulDirac 𝓕 one_pos le_rfl)
    (isTailDiscountedCompensator_smulDirac 𝓕 (c := 2⁻¹) (by simp) (by simp))).exists
  have h1 := congrArg (fun μ ↦ μ Set.univ) hω
  simp only [smulDirac_of_mem _ ω (Set.mem_univ _)] at h1
  simp at h1

lemma fst_dirac_one : (Measure.dirac ((1 : ℝ≥0), ())).fst = Measure.dirac 1 := by
  rw [Measure.fst, Measure.map_dirac' measurable_fst]

lemma integral_Ioc_dirac_one (f : ℝ≥0 → ℝ) : ∫ s in Set.Ioc 0 1, f s ∂(Measure.dirac ((1 : ℝ≥0), ())).fst = f 1 := by
  classical
  rw [fst_dirac_one, restrict_dirac, ite_eq_left ⟨one_pos, le_rfl⟩, integral_dirac]

theorem exists_isTailDiscountedCompensator_survivalProcess_ne (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧ IsTailDiscountedCompensator 𝓕 P τ η ζ ∧
      (∀ t ω, survivalProcess ζ t ω = if t < 1 then 1 else 2⁻¹) ∧
      (∀ ω, ζ ω ≠ weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival ζ t ω)) η ω) ∧
      (∀ ω, survivalProcess ζ 1 ω ≠ 1 - ∫ s in Set.Ioc 0 1, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst) ∧
      (∀ ω, Multipliable (fun s : Set.Ioc (0 : ℝ≥0) 1 ↦ 1 - ((η ω).fst {(s : ℝ≥0)}).toReal) ∧
        survivalProcess ζ 1 ω ≠ Real.exp (-((η ω).fst (Set.Ioc 0 1 \ Measure.atoms (η ω).fst)).toReal) *
          ∏' s : Set.Ioc (0 : ℝ≥0) 1, (1 - ((η ω).fst {(s : ℝ≥0)}).toReal)) ∧
      ∀ ω, IntegrableOn (fun s ↦ (survivalProcess ζ s ω)⁻¹) (Set.Ioc 0 1) (η ω).fst ∧
        (survivalProcess ζ 1 ω)⁻¹ ≠ 1 + ∫ s in Set.Ioc 0 1, (survivalProcess ζ s ω)⁻¹ ∂(η ω).fst := by
  have hsurv : ∀ t (ω : Ω), survivalProcess (smulDirac Ω 2⁻¹) t ω = if t < 1 then 1 else 2⁻¹ := fun t ω ↦ by
    rw [survivalProcess_smulDirac]
    norm_num
  have hsurv1 : ∀ ω : Ω, survivalProcess (smulDirac Ω 2⁻¹) 1 ω = 2⁻¹ := fun ω ↦ by simp [hsurv]
  refine ⟨fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0), fun _ ↦ Measure.dirac (1, ()), smulDirac Ω 2⁻¹, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    isCompensatorMeasure_const 𝓕, isTailDiscountedCompensator_smulDirac 𝓕 (by simp) (by simp), hsurv, fun ω h ↦ ?_, fun ω ↦ ?_,
    fun ω ↦ ?_, fun ω ↦ ⟨?_, ?_⟩⟩
  · rw [weightedMeasure, dirac_withDensity, leftSurvival_smulDirac] at h
    have h1 := congrArg (fun μ ↦ μ Set.univ) h
    simp only [smulDirac_of_mem _ ω (Set.mem_univ _)] at h1
    simp at h1
  · have hlim : Function.leftLim (fun r ↦ survivalProcess (smulDirac Ω 2⁻¹) r ω) 1 = 1 := by
      have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hsurv, ite_eq_left (show s < 1 from hs)]
    rw [integral_Ioc_dirac_one, hlim, hsurv1]
    norm_num
  · have hprod : HasProd (fun s : Set.Ioc (0 : ℝ≥0) 1 ↦ 1 - ((Measure.dirac ((1 : ℝ≥0), ())).fst {(s : ℝ≥0)}).toReal) 0 := by
      have h := hasProd_single (f := fun s : Set.Ioc (0 : ℝ≥0) 1 ↦ 1 - ((Measure.dirac ((1 : ℝ≥0), ())).fst {(s : ℝ≥0)}).toReal)
        ⟨1, one_pos, le_rfl⟩ fun s hs ↦ by
          have hs' : (1 : ℝ≥0) ∉ ({(s : ℝ≥0)} : Set ℝ≥0) := fun h ↦ hs (Subtype.ext h.symm)
          rw [fst_dirac_one, Measure.dirac_apply, Set.indicator_of_notMem hs']
          simp
      simpa [fst_dirac_one] using h
    refine ⟨hprod.multipliable, ?_⟩
    rw [hprod.tprod_eq, mul_zero, hsurv1]
    norm_num
  · rw [fst_dirac_one]
    exact (integrable_dirac (by simp)).integrableOn
  · rw [integral_Ioc_dirac_one, hsurv1]
    norm_num

theorem exists_isTailDiscountedCompensator_fundamentalProcess_not_tendsto (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
      (∀ t ω x, V t ω x = 1) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧ IsTailDiscountedCompensator 𝓕 P τ η ζ ∧
      IsPredictableOnMarks 𝓕 V ∧ (∀ ω, Integrable (fun p : ℝ≥0 × Unit ↦ V p.1 ω p.2) (ζ ω)) ∧ (∀ ω, terminalSurvival ζ ω = 2⁻¹) ∧
      (∀ ω, Integrable (fun p : ℝ≥0 × Unit ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω)) ∧
      Integrable (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ()) P ∧
      (∀ ω, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop (𝓝 0)) ∧
      (¬ ∀ᵐ ω ∂P, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop
        (𝓝 (valueAtPair V τ (fun _ ↦ ()) ω))) ∧
      ∫ ω, valueAtPair V τ (fun _ ↦ ()) ω ∂P = 1 := by
  have hU : ∀ ω : Ω, discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Ω 2⁻¹) 1 ω () = 2 := fun ω ↦ by
    rw [discountedIntegrand_smulDirac (by norm_num)]
    norm_num
  have hval : ∀ ω : Ω, valueAtPair (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Ω 2⁻¹)) (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
      (fun _ ↦ ()) ω = 2 := hU
  have hlim : ∀ ω : Ω, Tendsto (fun t ↦ fundamentalProcess (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) (fun _ ↦ ()) (fun _ ↦ Measure.dirac (1, ()))
      (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Ω 2⁻¹)) t ω) atTop (𝓝 0) := fun ω ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [fundamentalProcess, Set.indicator_of_mem (show ω ∈ {_ω : Ω | ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} from WithTop.coe_le_coe.2 ht),
      hval, ← smulDirac_one, markedIntegral_smulDirac, ite_eq_right (not_lt.2 ht), hU]
    simp
  refine ⟨fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0), fun _ ↦ Measure.dirac (1, ()), smulDirac Ω 2⁻¹, fun _ _ _ ↦ 1, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ _ ↦ rfl, isCompensatorMeasure_const 𝓕, isTailDiscountedCompensator_smulDirac 𝓕 (by simp) (by simp),
    isPredictableOnMarks_one 𝓕, fun ω ↦ integrable_smulDirac (by simp) ω _, fun ω ↦ ?_, fun ω ↦ integrable_dirac (by simp), ?_, hlim,
    fun h ↦ ?_, ?_⟩
  · rw [terminalSurvival_smulDirac]
    norm_num
  · rw [show valueAtPair (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Ω 2⁻¹)) (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
      (fun _ ↦ ()) = fun _ ↦ (2 : ℝ) from funext hval]
    exact integrable_const _
  · obtain ⟨ω, hω⟩ := h.exists
    exact zero_ne_one (tendsto_nhds_unique (hlim ω) hω)
  · simp [valueAtPair]

end TailDiscount

/-! ### Deterministic processes -/

/-- A process that is not random has the transition kernels `μ`, for every filtration, if these
kernels follow its path. -/
lemma hasTransitionKernels_of_eq {ι Ω S : Type*} [Preorder ι] {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → S} {f : ι → S} (hX : ∀ t ω, X t ω = f t) (𝓕 : Filtration ι m) {μ : ι → ι → Kernel S S}
    (hM : ∀ s t, s ≤ t → IsMarkovKernel (μ s t)) (hμ : ∀ s t, s ≤ t → μ s t (f s) = Measure.dirac (f t)) :
    HasTransitionKernels X 𝓕 μ P where
  adapted t := by
    rw [show X t = fun _ ↦ f t from funext (hX t)]
    exact measurable_const
  isMarkovKernel s t hst := hM s t hst
  condProb s t hst B hB := by
    classical
    have h1 : ∀ ω, (μ s t (X s ω)).real B = B.indicator (fun _ ↦ (1 : ℝ)) (f t) := fun ω ↦ by
      rw [hX, hμ s t hst, measureReal_def, Measure.dirac_apply' _ hB]
      by_cases h : f t ∈ B <;> simp [h]
    have h2 : (X t ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (f t) := by
      funext ω
      by_cases h : f t ∈ B <;> simp [Set.indicator, hX, h]
    simp only [h1]
    rw [h2, condExp_const (𝓕.le s)]

/-! ### 10.25 (ii): the maximal inequality when the time can be infinite -/

section Survival

open Kallenberg.Internal.Discounted

/-- The law on `Bool` that gives the mass `q` to `false` and `1 - q` to `true`. -/
noncomputable def coin (q : ℝ≥0) : Measure Bool := (q : ℝ≥0∞) • Measure.dirac false + (1 - q : ℝ≥0∞) • Measure.dirac true

/-- The time `∞` at `false` and `1` at `true`. -/
noncomputable def coinTime (b : Bool) : WithTop ℝ≥0 := if b then ((1 : ℝ≥0) : WithTop ℝ≥0) else ⊤

lemma coinTime_true : coinTime true = ((1 : ℝ≥0) : WithTop ℝ≥0) := rfl

lemma coinTime_false : coinTime false = ⊤ := rfl

lemma coin_false (q : ℝ≥0) : coin q {false} = q := by
  simp [coin]

lemma coin_true (q : ℝ≥0) : coin q {true} = 1 - q := by
  simp [coin]

lemma isProbabilityMeasure_coin {q : ℝ≥0} (hq : q < 1) : IsProbabilityMeasure (coin q) := ⟨by
  have h : (q : ℝ≥0∞) ≤ 1 := by exact_mod_cast hq.le
  simp [coin, add_tsub_cancel_of_le h]⟩

lemma lintegral_coin (q : ℝ≥0) (f : Bool → ℝ≥0∞) : ∫⁻ ω, f ω ∂coin q = q * f false + (1 - q) * f true := by
  rw [coin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

lemma isCompleteFor_coin {q : ℝ≥0} (h0 : 0 < q) (hq : q < 1) : twoPointFiltration.IsCompleteFor (coin q) := by
  refine ⟨⟨fun s _ ↦ trivial⟩, fun t A hA ↦ ?_⟩
  have h1 : (1 - q : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt (by exact_mod_cast hq)).ne'
  have hA0 : A = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun b hb ↦ ?_
    have hle : coin q {b} ≤ coin q A := measure_mono (Set.singleton_subset_iff.2 hb)
    rw [hA, nonpos_iff_eq_zero] at hle
    cases b
    · rw [coin_false] at hle
      exact h0.ne' (by exact_mod_cast hle)
    · rw [coin_true] at hle
      exact h1 hle
  rw [hA0]
  exact @MeasurableSet.empty Bool (twoPointFiltration t)

lemma singlePointMeasure_coinTime_true : singlePointMeasure coinTime (fun _ ↦ ()) true = Measure.dirac (1, ()) := by
  simp [singlePointMeasure, coinTime]

lemma singlePointMeasure_coinTime_false : singlePointMeasure coinTime (fun _ ↦ ()) false = 0 := by
  simp [singlePointMeasure, coinTime]

lemma isAdaptedMeasure_coinTime : IsAdaptedMeasure twoPointFiltration (singlePointMeasure coinTime fun _ ↦ ()) := by
  intro B _ _ t
  by_cases ht : t < 1
  · have h : markProcess (singlePointMeasure coinTime fun _ ↦ ()) B t = fun _ ↦ 0 := by
      funext ω
      cases ω
      · rw [markProcess, singlePointMeasure_coinTime_false]
        simp
      · have h1 : ((1 : ℝ≥0), ()) ∉ Set.Ioc 0 t ×ˢ B := fun hm ↦ absurd hm.1.2 (not_le.2 ht)
        rw [markProcess, singlePointMeasure_coinTime_true, Measure.dirac_apply, Set.indicator_of_notMem h1]
        simp
    rw [h]
    exact measurable_const
  · have htop : twoPointFiltration t = (⊤ : MeasurableSpace Bool) := ite_eq_right ht
    rw [htop]
    exact measurable_from_top

lemma isCompensatorMeasure_coin {q : ℝ≥0} (h0 : 0 < q) (hq : q < 1) :
    IsCompensatorMeasure twoPointFiltration (coin q) (singlePointMeasure coinTime fun _ ↦ ()) (smulDirac Bool (1 - q)) := by
  have := isProbabilityMeasure_coin hq
  have := isRightContinuous_twoPointFiltration
  refine (Kallenberg.isCompensatorMeasure_iff_lintegral_eq (isCompleteFor_coin h0 hq)
    (isMarkedRandomMeasure_singlePointMeasure (fun ω ↦ by cases ω <;> simp [coinTime])
      (measurable_singlePointMeasure measurable_from_top measurable_const)) isAdaptedMeasure_coinTime
    isLocallyIntegrableMeasure_singlePointMeasure (isMarkedRandomMeasure_smulDirac tsub_le_self)
    (isPredictableMeasure_smulDirac _ _)).2 fun V hV ↦ ?_
  have hpair : V 1 true () = V 1 false () :=
    predictable_twoPointFiltration_apply_one (f := fun q ↦ V q.1 q.2 ()) (hV.comp (measurable_id.prodMk measurable_const))
  have hη : ∀ ω, markedLIntegral V (smulDirac Bool (1 - q)) ω = (1 - q) * V 1 ω () := fun ω ↦ by
    rw [markedLIntegral, smulDirac, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hsum : (q : ℝ≥0∞) + (1 - q) = 1 := add_tsub_cancel_of_le (by exact_mod_cast hq.le)
  rw [lintegral_coin, lintegral_coin, hη, hη, markedLIntegral, markedLIntegral, singlePointMeasure_coinTime_true,
    singlePointMeasure_coinTime_false, lintegral_zero_measure, lintegral_dirac, mul_zero, zero_add, hpair, ← add_mul, hsum, one_mul]

lemma isDiscountedCompensator_coin {q : ℝ≥0} :
    IsDiscountedCompensator twoPointFiltration (coin q) coinTime (smulDirac Bool (1 - q)) (smulDirac Bool (1 - q)) where
  isMarkedRandomMeasure := isMarkedRandomMeasure_smulDirac tsub_le_self
  isPredictableMeasure := isPredictableMeasure_smulDirac _ _
  measure_univ_le_one := .of_forall fun ω ↦ (smulDirac_of_mem _ ω (Set.mem_univ _)).trans_le tsub_le_self
  measure_gt_eq_zero := .of_forall fun ω ↦ smulDirac_of_notMem _ ω fun h ↦ by
    change coinTime ω < ((1 : ℝ≥0) : WithTop ℝ≥0) at h
    cases ω
    · exact absurd h not_top_lt
    · exact lt_irrefl _ h
  ae_eq := .of_forall fun ω ↦ by
    have h := leftSurvival_smulDirac (1 - q : ℝ≥0∞) ω
    rw [weightedMeasure]
    conv_rhs => rw [show smulDirac Bool (1 - q : ℝ≥0∞) ω = (1 - q : ℝ≥0∞) • Measure.dirac (1, ()) from rfl]
    rw [withDensity_smul_measure, dirac_withDensity, h]
    simp [smulDirac]

/-- For `p > 1` and every constant there is `q` in `(0, 1/2)` with `q ^ (1 / p - 1)` larger than
twice this constant. -/
lemma exists_lt_rpow {p : ℝ} (hp : 1 < p) (C : ℝ≥0) : ∃ q : ℝ≥0, 0 < q ∧ q < 2⁻¹ ∧ 2 * (C : ℝ) < (q : ℝ) ^ (1 / p - 1) := by
  have hneg : 1 / p - 1 < 0 := by
    rw [sub_neg, div_lt_one (by linarith)]
    exact hp
  have h1 := (tendsto_rpow_neg_nhdsGT_zero hneg).eventually_gt_atTop (2 * (C : ℝ))
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 2⁻¹ := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x, hx, hx0, hx2⟩ := (h1.and h2).exists
  exact ⟨⟨x, hx0.le⟩, hx0, NNReal.coe_lt_coe.1 (show x < ((2⁻¹ : ℝ≥0) : ℝ) by simpa using hx2), hx⟩

theorem exists_mul_eLpNorm_indicator_lt_eLpNorm_iSup_fundamentalProcess {p : ℝ} (hp : 1 < p) (C : ℝ≥0) :
    ∃ (q : ℝ≥0) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›) (τ : Ω → WithTop ℝ≥0)
      (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
      0 < q ∧ q < 1 ∧ P {ω | τ ω = ⊤} = q ∧ P {ω | τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)} = 1 - q ∧
      (∀ ω, η ω = (1 - q : ℝ≥0∞) • Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (1 - q : ℝ≥0∞) • Measure.dirac (1, ())) ∧ (∀ t ω x, V t ω x = 1) ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
      IsDiscountedCompensator 𝓕 P τ η ζ ∧ IsPredictableOnMarks 𝓕 V ∧
      (∀ ω, Integrable (fun s : ℝ≥0 × Unit ↦ V s.1 ω s.2) (ζ ω)) ∧ (∀ ω, terminalSurvival ζ ω = q) ∧
      (∀ ω, Integrable (fun s : ℝ≥0 × Unit ↦ discountedIntegrand V ζ s.1 ω s.2) (η ω)) ∧
      Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ())) P ∧
      eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P < ∞ ∧
      C * eLpNorm ({ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ())) (ENNReal.ofReal p) P <
        eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P := by
  obtain ⟨q, h0, hq2, hC⟩ := exists_lt_rpow hp C
  have hq2' : (q : ℝ) < 2⁻¹ := by exact_mod_cast hq2
  have h0' : (0 : ℝ) < q := by exact_mod_cast h0
  have hq : q < 1 := hq2.trans (by
    rw [← NNReal.coe_lt_coe]
    norm_num)
  have hprob := isProbabilityMeasure_coin hq
  have hc1 : (1 - q : ℝ≥0∞) ≤ 1 := tsub_le_self
  have hreal : (1 - q : ℝ≥0∞).toReal = 1 - q := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hq.le) ENNReal.one_ne_top]
    simp
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using by linarith
  refine ⟨q, Bool, ⊤, coin q, hprob, twoPointFiltration, coinTime, smulDirac Bool (1 - q), smulDirac Bool (1 - q), fun _ _ _ ↦ 1, h0, hq,
    ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, isRightContinuous_twoPointFiltration, isCompleteFor_coin h0 hq,
    isCompensatorMeasure_coin h0 hq, isDiscountedCompensator_coin, isPredictableOnMarks_one _, fun ω ↦ integrable_smulDirac hc1 ω _, fun ω ↦ ?_,
    fun ω ↦ integrable_smulDirac hc1 ω _, ?_, ?_, ?_⟩
  · rw [← coin_false q]
    congr 1
    ext ω
    cases ω <;> simp [coinTime]
  · rw [← coin_true q]
    congr 1
    ext ω
    cases ω <;> simp [coinTime]
  · rw [terminalSurvival_smulDirac, hreal]
    ring
  · exact Integrable.of_finite
  · have hU : ∀ ω, discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q)) 1 ω () = (q : ℝ)⁻¹ := fun ω ↦ by
      rw [discountedIntegrand_smulDirac (by rw [hreal]; linarith), hreal, sub_sub_cancel]
    have hinv : 0 < (q : ℝ)⁻¹ := inv_pos.2 h0'
    have hbound : ∀ ω t, ‖fundamentalProcess coinTime (fun _ ↦ ()) (smulDirac Bool (1 - q))
        (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q))) t ω‖ ≤ 2 * (q : ℝ)⁻¹ := fun ω t ↦ by
      have h1 : ‖{ω | coinTime ω ≤ t}.indicator (valueAtPair (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q))) coinTime
          fun _ ↦ ()) ω‖ ≤ (q : ℝ)⁻¹ := by
        by_cases hω : ω ∈ {ω | coinTime ω ≤ t}
        · rw [Set.indicator_of_mem hω]
          cases ω
          · exact absurd (show (⊤ : WithTop ℝ≥0) ≤ t from hω) (WithTop.not_top_le_coe t)
          · change ‖discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q)) 1 true ()‖ ≤ _
            rw [hU, Real.norm_of_nonneg hinv.le]
        · rw [Set.indicator_of_notMem hω, norm_zero]
          exact hinv.le
      have h2 : ‖markedIntegral (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q))) (smulDirac Bool (1 - q)) t ω‖ ≤ (q : ℝ)⁻¹ := by
        rw [markedIntegral_smulDirac]
        split_ifs
        · rw [norm_zero]
          exact hinv.le
        · rw [hU, hreal, Real.norm_of_nonneg (mul_nonneg (by linarith) hinv.le)]
          exact mul_le_of_le_one_left hinv.le (by linarith)
      rw [fundamentalProcess]
      exact (norm_sub_le _ _).trans (by linarith)
    refine (eLpNorm_mono_enorm (g := fun _ : Bool ↦ 2 * (q : ℝ)⁻¹) measurable_from_top.aestronglyMeasurable fun ω ↦ ?_).trans_lt ?_
    · rw [enorm_eq_self]
      refine iSup_le fun t ↦ enorm_le_iff_norm_le.2 ((hbound ω t).trans (le_abs_self _))
    · exact (memLp_const _).eLpNorm_lt_top
  · have hle : eLpNorm ({ω | coinTime ω < ⊤}.indicator (valueAtPair (fun _ _ _ ↦ (1 : ℝ)) coinTime fun _ ↦ ())) (ENNReal.ofReal p) (coin q) ≤ 1 := by
      have h := eLpNorm_mono_enorm (μ := coin q) (p := ENNReal.ofReal p) (g := fun _ : Bool ↦ (1 : ℝ))
        (f := {ω | coinTime ω < ⊤}.indicator (valueAtPair (fun _ _ _ ↦ (1 : ℝ)) coinTime fun _ ↦ ()))
        measurable_from_top.aestronglyMeasurable fun ω ↦ by
          by_cases hω : ω ∈ {ω | coinTime ω < ⊤}
          · rw [Set.indicator_of_mem hω]
            rfl
          · rw [Set.indicator_of_notMem hω]
            simp
      refine h.trans_eq ?_
      rw [eLpNorm_const _ hp0 hprob.ne_zero, measure_univ, ENNReal.one_rpow, mul_one]
      simp
    have hM : ‖(1 - q : ℝ) / q‖ₑ ≤ ⨆ t, ‖fundamentalProcess coinTime (fun _ ↦ ()) (smulDirac Bool (1 - q))
        (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q))) t false‖ₑ := by
      refine le_iSup_of_le 1 (le_of_eq ?_)
      have hnot : false ∉ {ω | coinTime ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)} := by simp [coinTime]
      rw [fundamentalProcess, Set.indicator_of_notMem hnot, markedIntegral_smulDirac, ite_eq_right (lt_irrefl _),
        discountedIntegrand_smulDirac (by rw [hreal]; linarith), hreal, zero_sub, enorm_neg, sub_sub_cancel, div_eq_mul_inv]
    have hge : eLpNorm (({false} : Set Bool).indicator fun _ ↦ (1 - q : ℝ) / q) (ENNReal.ofReal p) (coin q) ≤
        eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess coinTime (fun _ ↦ ()) (smulDirac Bool (1 - q))
          (discountedIntegrand (fun _ _ _ ↦ (1 : ℝ)) (smulDirac Bool (1 - q))) t ω‖ₑ) (ENNReal.ofReal p) (coin q) := by
      refine eLpNorm_mono_enorm measurable_from_top.aestronglyMeasurable fun ω ↦ ?_
      cases ω
      · simpa using hM
      · simp
    refine (mul_le_of_le_one_right' hle).trans_lt (lt_of_lt_of_le ?_ hge)
    rw [eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet hp0 ENNReal.ofReal_ne_top, coin_false,
      ENNReal.toReal_ofReal (by linarith), Real.enorm_eq_ofReal (div_nonneg (by linarith) h0'.le), ← ENNReal.ofReal_coe_nnreal (p := q),
      ENNReal.ofReal_rpow_of_pos h0', ← ENNReal.ofReal_mul (div_nonneg (by linarith) h0'.le), ← ENNReal.ofReal_coe_nnreal (p := C)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg C.coe_nonneg).2 ?_
    have hpow : (q : ℝ) ^ (1 / p) = (q : ℝ) ^ (1 / p - 1) * q := by
      rw [Real.rpow_sub_one h0'.ne']
      field_simp
    have hcalc : (1 - q : ℝ) / q * (q : ℝ) ^ (1 / p) = (1 - q) * (q : ℝ) ^ (1 / p - 1) := by
      rw [hpow]
      field_simp
    rw [hcalc]
    have hpos : 0 < (q : ℝ) ^ (1 / p - 1) := Real.rpow_pos_of_pos h0' _
    nlinarith

end Survival

/-! ### 13.3: the embedded chain alone, and the clocks alone -/

section HiddenCoordinate

open Kallenberg.Internal.PureJump

private lemma measure_eq_of_visible (κ : Kernel State State) {B : Set State} (hB : MeasurableSet B) (x y : State)
    (h : x.visible = y.visible) : κ x B = κ y B := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  obtain rfl : a = a' := h
  have hm : MeasurableSet {z : State | κ z B = κ ⟨a, b⟩ B} := κ.measurable_coe hB (measurableSet_singleton _)
  exact ((mem_of_measurable_iff_visible hm a b b').1 rfl).symm

private lemma isProbabilityMeasure_of_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) : IsProbabilityMeasure P' := ⟨by
  rw [← Set.preimage_univ (f := π), hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩

private lemma not_clocks (x : State) (α' : Kernel State State) {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → ℝ)
    (Y : ℕ → Ω' → State) (γ : ℕ → Ω' → ℝ) (hπ : MeasurePreserving π P' (expMeasure 1)) (hc : IsChainWithClocks α'.jumpKernel Y γ P') :
    ¬ ∀ᵐ ω ∂P', ∀ n, timeToENNReal (jumpTime (fun s ↦ proc x s (π ω)) n) = holdingSum α' (fun k ↦ Y k ω) (fun k ↦ γ k ω) n := by
  intro hjump
  have hprob : IsProbabilityMeasure P' := isProbabilityMeasure_of_measurePreserving hπ
  let r : Bool → ℝ≥0∞ := fun a ↦ α' ⟨a, false⟩ Set.univ
  let M : ℝ := (r false).toReal + (r true).toReal
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hγpos : ∀ᵐ ω ∂P', 0 < γ 0 ω := by
    have h : P' {ω | γ 0 ω ∈ Set.Iic (0 : ℝ)} = 0 := by
      rw [(hc.hasLaw_clock 0).measure_eq (p := fun y ↦ y ∈ Set.Iic (0 : ℝ)) measurableSet_Iic]
      exact measure_Iic_zero_expMeasure
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    exact not_le.1 hω
  have hle : ∀ᵐ ω ∂P', ¬ M < γ 0 ω := by
    filter_upwards [hγpos, hjump] with ω hpos hj
    have h1 := hj 1
    have hsum : holdingSum α' (fun k ↦ Y k ω) (fun k ↦ γ k ω) 1 = ENNReal.ofReal (γ 0 ω) / r (Y 0 ω).visible := by
      simp only [holdingSum, Finset.range_one, Finset.sum_singleton]
      rw [measure_eq_of_visible α' MeasurableSet.univ (Y 0 ω) ⟨(Y 0 ω).visible, false⟩ rfl]
    rw [hsum] at h1
    have hτ0 : 0 < ENNReal.ofReal (γ 0 ω) / r (Y 0 ω).visible := h1 ▸ timeToENNReal_tau_pos x (π ω)
    have hτ1 : ENNReal.ofReal (γ 0 ω) / r (Y 0 ω).visible ≤ 1 := h1 ▸ timeToENNReal_tau_le_one x (π ω)
    have hr0 : r (Y 0 ω).visible ≠ 0 := fun h ↦ by
      rw [h, ENNReal.div_zero (by simpa using hpos)] at hτ1
      exact absurd hτ1 (by simp)
    have hrtop : r (Y 0 ω).visible ≠ ∞ := fun h ↦ by
      rw [h, ENNReal.div_top] at hτ0
      exact lt_irrefl _ hτ0
    have h2 : ENNReal.ofReal (γ 0 ω) ≤ r (Y 0 ω).visible := by simpa using (ENNReal.div_le_iff hr0 hrtop).1 hτ1
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hrtop).1 h2
    refine not_lt.2 (h3.trans ?_)
    cases (Y 0 ω).visible
    · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hzero : P' {ω | M < γ 0 ω} = 0 := by simpa only [not_not] using ae_iff.1 hle
  rw [(hc.hasLaw_clock 0).measure_eq (p := fun y ↦ M < y) measurableSet_Ioi] at hzero
  change (expMeasure 1) (Set.Ioi M) = 0 at hzero
  rw [expMeasure_Ioi one_pos hM, ENNReal.ofReal_eq_zero] at hzero
  exact absurd hzero (not_le.2 (Real.exp_pos _))

/-- The state `(0, 0)`. -/
private def start : State := ⟨false, false⟩

/-- The states where the first coordinate is `0`. -/
private def unmoved : Set State := {y | y.visible = false}

private lemma measurableSet_unmoved : MeasurableSet unmoved := measurableSet_visible false

private lemma jumpTime_start {ω : ℝ} : jumpTime (fun s ↦ proc start s ω) 1 = ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) := by
  rw [jumpTime_one_proc]
  rfl

private lemma jumpTime_two {ω : ℝ} (h : expTime ω ≠ 1) :
    jumpTime (fun s ↦ proc start s ω) 2 = ((max (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) := by
  refine (Kallenberg.Internal.JumpProcess.jumpTime_succ_eq_coe_iff (proc_isPureJumpPath start ω) 1 _).2
    ⟨min (expTime ω) 1, jumpTime_start, min_lt_max.2 h, ?_, fun r hr1 hr2 ↦ ?_⟩
  · rcases lt_or_gt_of_ne h with h1 | h1
    · simp [proc, start, max_eq_right h1.le, min_eq_left h1.le, not_le.2 h1]
    · simp [proc, start, max_eq_left h1.le, min_eq_right h1.le, not_le.2 h1]
  · rcases lt_or_gt_of_ne h with h1 | h1
    · rw [min_eq_left h1.le] at hr1 ⊢
      rw [max_eq_right h1.le] at hr2
      simp [proc, start, hr1, not_le.2 hr2, not_le.2 h1]
    · rw [min_eq_right h1.le] at hr1 ⊢
      rw [max_eq_left h1.le] at hr2
      simp [proc, start, hr1, not_le.2 hr2, not_le.2 h1]

private lemma expTime_ne_one : ∀ᵐ ω ∂expMeasure 1, expTime ω ≠ 1 := by
  have h1 : (expMeasure 1) {1} = 0 := withDensity_absolutelyContinuous _ _ (by simp)
  have h : (expMeasure 1) (Set.Iic 0 ∪ {1}) = 0 := measure_union_null measure_Iic_zero_expMeasure h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω he
  have hpos : 0 < ω := not_le.1 fun hle ↦ hω (Or.inl hle)
  refine hω (Or.inr ?_)
  rw [Set.mem_singleton_iff, ← expTime_coe_of_pos hpos, he]
  rfl

private lemma not_chain (κ : Kernel State State) {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → ℝ)
    (Y : ℕ → Ω' → State) (hYm : ∀ n, Measurable (Y n)) (hπ : MeasurePreserving π P' (expMeasure 1))
    (hY : HasTransitionKernels Y (Filtration.induced Y hYm) (fun k n ↦ κ ^ (n - k)) P') :
    ¬ ∀ᵐ ω ∂P', ∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ proc start s (π ω)) n ≤ t → t < jumpTime (fun s ↦ proc start s (π ω)) (n + 1) →
      proc start t (π ω) = Y n ω := by
  intro hae
  have hprob : IsProbabilityMeasure P' := isProbabilityMeasure_of_measurePreserving hπ
  set p : ℝ := (κ start).real unmoved with hp
  -- one step of the chain from the set of the unmoved states
  have hstep : ∀ n, P'.real (Y n ⁻¹' unmoved ∩ Y (n + 1) ⁻¹' unmoved) = P'.real (Y n ⁻¹' unmoved) * p := fun n ↦ by
    have hA : MeasurableSet[Filtration.induced Y hYm n] (Y n ⁻¹' unmoved) := hY.adapted n measurableSet_unmoved
    have hB : MeasurableSet (Y (n + 1) ⁻¹' unmoved) := hYm _ measurableSet_unmoved
    have h1 := setIntegral_condExp ((Filtration.induced Y hYm).le n)
      ((integrable_const (1 : ℝ)).indicator hB : Integrable ((Y (n + 1) ⁻¹' unmoved).indicator fun _ ↦ (1 : ℝ)) P') hA
    have h2 : ∫ ω in Y n ⁻¹' unmoved, (P'⟦Y (n + 1) ⁻¹' unmoved | Filtration.induced Y hYm n⟧) ω ∂P' = ∫ _ in Y n ⁻¹' unmoved, p ∂P' := by
      refine setIntegral_congr_ae (hYm n measurableSet_unmoved) ?_
      filter_upwards [hY.condProb n.le_succ measurableSet_unmoved] with ω hω hmem
      refine hω.trans ?_
      simp only [Nat.succ_eq_add_one, add_tsub_cancel_left, pow_one]
      rw [hp, measureReal_def, measureReal_def, measure_eq_of_visible κ measurableSet_unmoved (Y n ω) start hmem]
    rw [h2, integral_indicator hB, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_restrict_apply hB, Set.inter_comm] at h1
    exact h1.symm
  have hY0 : ∀ᵐ ω ∂P', Y 0 ω ∈ unmoved := by
    filter_upwards [hae] with ω h
    have h0 := h 0 0 le_rfl (by
      rw [zero_add, jumpTime_start]
      exact WithTop.coe_lt_coe.2 (lt_min (expTime_pos _) one_pos))
    rw [← h0, proc_zero]
    rfl
  have hY1 : P'.real (Y 1 ⁻¹' unmoved) = p := by
    have h1 := hstep 0
    have hr : P'.real (Y 0 ⁻¹' unmoved) = 1 := by
      rw [measureReal_congr (eventuallyEqSet_univ.2 hY0 : Y 0 ⁻¹' unmoved =ᵐ[P'] Set.univ), probReal_univ]
    rw [hr, one_mul] at h1
    rw [← h1]
    refine measureReal_congr ?_
    filter_upwards [hY0] with ω hω
    exact propext ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
  have hY2 : P'.real (Y 1 ⁻¹' unmoved ∩ Y 2 ⁻¹' unmoved) = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null Set.inter_subset_right (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hae, hπ.quasiMeasurePreserving.ae expTime_ne_one] with ω h hne hmem
    have hj := jumpTime_two hne
    have h2 := h 2 _ hj.le (Kallenberg.Internal.JumpProcess.lt_jumpTime_succ (proc_isPureJumpPath start (π ω)) hj)
    have hmem' : (Y 2 ω).visible = false := hmem
    rw [← h2] at hmem'
    simp [proc] at hmem'
  have hp0 : 0 < p := by
    have hsub : P' (π ⁻¹' {ω | 1 < expTime ω}) ≤ P' (Y 1 ⁻¹' unmoved) := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with ω h hT
      have hT' : 1 < expTime (π ω) := hT
      have hj : jumpTime (fun s ↦ proc start s (π ω)) 1 = ((1 : ℝ≥0) : WithTop ℝ≥0) := by rw [jumpTime_start, min_eq_right hT'.le]
      have h1 := h 1 1 hj.le (Kallenberg.Internal.JumpProcess.lt_jumpTime_succ (proc_isPureJumpPath start (π ω)) hj)
      change (Y 1 ω).visible = false
      rw [← h1]
      simp [proc, start, hT']
    rw [hπ.measure_preimage (measurableSet_lt measurable_const expTime_measurable).nullMeasurableSet, measure_expTime_gt] at hsub
    rw [← hY1, measureReal_def]
    exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hsub).ne' (measure_ne_top _ _)
  have h2 := hstep 1
  rw [hY1] at h2
  exact (mul_pos hp0 hp0).ne' (h2.symm.trans hY2)

theorem exists_isPureJumpPath_not_eq_chain_not_jumpTime_eq_holdingSum :
    ∃ (S Ω : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) (X : S → ℝ≥0 → Ω → S)
      (hXm : ∀ x t, Measurable (X x t)) (τ : S → Ω → WithTop ℝ≥0),
      IsProbabilityMeasure P ∧ Kernel.IsTransitionSemigroup μ ∧ (∀ x ω, τ x ω = jumpTime (fun t ↦ X x t ω) 1) ∧
        (∀ x, (∀ ω, X x 0 ω = x) ∧ (∀ ω, IsPureJumpPath fun t ↦ X x t ω) ∧
          HasTransitionKernels (X x) (Filtration.induced (X x) (hXm x)) (fun s t ↦ μ (t - s)) P ∧
          IsStoppingTime (Filtration.induced (X x) (hXm x)) (τ x) ∧ (∀ ω, τ x ω ≤ 1) ∧
          ∀ B, MeasurableSet B → α x B = (∫⁻ ω, timeToENNReal (τ x ω) ∂P)⁻¹ * P {ω | ∃ t : ℝ≥0, τ x ω = t ∧ X x t ω ∈ B}) ∧
        (∃ x, ∀ (κ : Kernel S S) (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (hYm : ∀ n, Measurable (Y n)),
          MeasurePreserving π P' P → HasTransitionKernels Y (Filtration.induced Y hYm) (fun k n ↦ κ ^ (n - k)) P' →
            ¬ ∀ᵐ ω ∂P', ∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ X x s (π ω)) n ≤ t → t < jumpTime (fun s ↦ X x s (π ω)) (n + 1) →
              X x t (π ω) = Y n ω) ∧
        ∀ (x : S) (α' : Kernel S S) (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (γ : ℕ → Ω' → ℝ),
          MeasurePreserving π P' P → IsChainWithClocks α'.jumpKernel Y γ P' →
            ¬ ∀ᵐ ω ∂P', ∀ n, timeToENNReal (jumpTime (fun s ↦ X x s (π ω)) n) = holdingSum α' (fun k ↦ Y k ω) (fun k ↦ γ k ω) n := by
  exact ⟨State, ℝ, nodeStateMeasurableSpace, inferInstance, expMeasure 1, transKernel, alphaKernel, proc, proc_measurable, tau, inferInstance,
    isTransitionSemigroup_transKernel, fun _ _ ↦ rfl,
    fun x ↦ ⟨proc_zero x, proc_isPureJumpPath x, hasTransitionKernels_proc x, isStoppingTime_tau x, tau_le_one x, fun _ hB ↦ alphaKernel_apply x hB⟩,
    ⟨start, fun κ _ _ P' π Y hYm hπ hY ↦ not_chain κ P' π Y hYm hπ hY⟩, fun x α' _ _ P' π Y γ hπ hc ↦ not_clocks x α' P' π Y γ hπ hc⟩

end HiddenCoordinate

/-! ### 13.8: an invariant rate kernel without a compound Poisson representation -/

section TrivialGroup

open Kallenberg.Internal.PureJump

private lemma measure_group2_eq (μ ν : Measure Group2) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  simpa using map_eq_of_trivial (P := μ) (Q := ν) (fun x ↦ x) (fun x ↦ x)

private lemma jumpTime_step {S : Type*} {a b : S} (hab : b ≠ a) :
    jumpTime (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then b else a) 1 = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  rw [Kallenberg.Internal.JumpProcess.jumpTime_one]
  refine (Kallenberg.Internal.JumpProcess.nextJump_eq_coe_iff (isPureJumpPath_step 1 a b) 0 1).2 ⟨one_pos, ?_, fun r _ hr ↦ ?_⟩
  · simpa using hab
  · simp [not_le.2 hr]

private lemma add_one2_ne (x : Group2) : x + one2 ≠ x := by
  intro h
  exact zero2_ne_one2 (add_eq_left.1 h).symm

theorem exists_hasOptionalRateKernel_invariant_not_isCompoundPoisson :
    ∃ (S : Type) (_ : AddCommGroup S) (mS : MeasurableSpace S) (a : S) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
      (hXm : ∀ t, Measurable (X t)) (μ : ℝ≥0 → Kernel S S) (α : Kernel S S),
      Nonempty (S ≃+ ZMod 2) ∧ mS = ⊥ ∧ MeasurableAdd₂ S ∧ MeasurableNeg S ∧ IsProbabilityMeasure P ∧
        (∀ t ω, X t ω = if 1 ≤ t then a else 0) ∧ (∀ ω, IsPureJumpPath fun t ↦ X t ω) ∧
        (∀ ω, jumpTime (fun t ↦ X t ω) 1 = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧
        HasOptionalRateKernel.{0, 0} μ α ∧ (∀ x, α x = Measure.dirac (x + a)) ∧ (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
        ¬ ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧
            IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P' := by
  have hsemi : Kernel.IsTransitionSemigroup fun _ : ℝ≥0 ↦ (Kernel.id : Kernel Group2 Group2) :=
    ⟨fun _ ↦ inferInstance, rfl, fun _ _ ↦ (Kernel.id_comp _).symm⟩
  refine ⟨Group2, inferInstance, nodeGroup2MeasurableSpace, one2, Unit, inferInstance, Measure.dirac (), stepProcess,
    fun t ↦ measurable_to_trivial _, fun _ ↦ Kernel.id, Kernel.const _ (Measure.dirac one2), ⟨(AddEquiv.refl (ZMod 2) : Group2 ≃+ ZMod 2)⟩, rfl,
    measurableAdd₂_group2, measurableNeg_group2, inferInstance, fun _ _ ↦ rfl, isPureJumpPath_stepProcess, fun ω ↦ ?_, ⟨hsemi, fun x ↦ ?_⟩,
    fun x ↦ measure_group2_eq _ _, fun x B hB ↦ ?_, ?_, ?_⟩
  · exact jumpTime_step zero2_ne_one2.symm
  · refine ⟨Unit, inferInstance, Measure.dirac (), ⊤, fun t _ ↦ if (1 : ℝ≥0) ≤ t then x + one2 else x, fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0),
      inferInstance, ?_, .of_forall fun _ ↦ ⟨by simp, isPureJumpPath_step 1 x (x + one2), (jumpTime_step (add_one2_ne x)).symm⟩,
      isStoppingTime_const _ _, fun B hB ↦ ?_⟩
    · exact hasTransitionKernels_of_eq (f := fun t ↦ if (1 : ℝ≥0) ≤ t then x + one2 else x) (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ inferInstance)
        fun _ _ _ ↦ measure_group2_eq _ _
    · change MeasurableSet[⊥] B at hB
      rw [MeasurableSpace.measurableSet_bot_iff] at hB
      have h1 : ∫⁻ _ : Unit, timeToENNReal ((1 : ℝ≥0) : WithTop ℝ≥0) ∂Measure.dirac () = 1 := by
        rw [lintegral_const, measure_univ, mul_one]
        rfl
      rw [h1]
      rcases hB with rfl | rfl
      · simp
      · simp
  · change MeasurableSet[⊥] B at hB
    rw [MeasurableSpace.measurableSet_bot_iff] at hB
    rcases hB with rfl | rfl <;> simp
  · exact hasTransitionKernels_of_eq (f := fun t ↦ stepProcess t ()) (fun _ _ ↦ rfl) _ (fun _ _ _ ↦ inferInstance)
      fun _ _ _ ↦ measure_group2_eq _ _
  · rintro ⟨Ω', mΩ', P', π, Y, N, q, c, _, _, _, _, κ, _, hpp⟩
    have hpois : IsPoissonCounting N c P' := hpp.isPoissonCounting
    have hinc : HasLaw (fun ω ↦ N 1 ω - N 0 ω) (poissonMeasure c) P' := by simpa using hpois.hasLaw_increment 0 1
    have hB : P' {ω | N 1 ω - N 0 ω = 0} = poissonMeasure c {0} := by
      simpa using hinc.measure_eq (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0)
    have hne : ∀ᵐ ω ∂P', ¬ N 1 ω - N 0 ω = 0 := by
      filter_upwards [hpp.ae_eq, hpois.zero_ae] with ω h h0 hN
      have hN1 : N 1 ω = 0 := by simpa [h0] using hN
      have e0 := h 0
      have e1 := h 1
      rw [h0] at e0
      rw [hN1] at e1
      have h01 : stepProcess 0 (π ω) = stepProcess 1 (π ω) := e0.trans e1.symm
      exact zero2_ne_one2 (by simpa [stepProcess] using h01)
    rw [ae_iff] at hne
    simp only [not_not] at hne
    rw [hne, poissonMeasure_singleton] at hB
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(c : ℝ)) * (c : ℝ) ^ 0 / (Nat.factorial 0)) := by positivity
    exact absurd hB (by positivity)

end TrivialGroup

/-! ### 17.25 and 17.28: convergence of the paths for given processes -/

section GivenProcesses

/-- A function on `{0, 1}`, as an element of `C₀`. -/
noncomputable def ofFun (g : Fin 2 → ℝ) : C₀(Fin 2, ℝ) where
  toFun := g
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot

lemma ofFun_apply (g : Fin 2 → ℝ) (x : Fin 2) : ofFun g x = g x := rfl

lemma exp_neg_mem (t : ℝ≥0) : 0 ≤ Real.exp (-t) ∧ 0 ≤ 1 - Real.exp (-t) :=
  ⟨(Real.exp_pos _).le, sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp))⟩

lemma exists_jumpOp (t : ℝ≥0) : ∃ U : C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ),
    (∀ f, U f = ofFun ![f 0, Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0]) ∧ ‖U‖ ≤ 1 := by
  let L : C₀(Fin 2, ℝ) →ₗ[ℝ] C₀(Fin 2, ℝ) :=
    { toFun f := ofFun ![f 0, Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0]
      map_add' f g := by
        ext x
        fin_cases x
        · simp [ofFun_apply]
        · simp [ofFun_apply]
          ring
      map_smul' c f := by
        ext x
        fin_cases x
        · simp [ofFun_apply]
        · simp [ofFun_apply]
          ring }
  have hbound : ∀ f : C₀(Fin 2, ℝ), ‖L f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    have hf : ∀ x, |f x| ≤ ‖f‖ := fun x ↦ by
      simpa [Real.norm_eq_abs] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f x
    obtain ⟨h0, h1⟩ := exp_neg_mem t
    rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ ?_
    change |(![f 0, Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0] : Fin 2 → ℝ) x| ≤ ‖f‖
    fin_cases x
    · simpa using hf 0
    · change |Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0| ≤ ‖f‖
      calc |Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0|
          ≤ |Real.exp (-t) * f 1| + |(1 - Real.exp (-t)) * f 0| := abs_add_le _ _
        _ = Real.exp (-t) * |f 1| + (1 - Real.exp (-t)) * |f 0| := by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
        _ ≤ Real.exp (-t) * ‖f‖ + (1 - Real.exp (-t)) * ‖f‖ := by gcongr <;> exact hf _
        _ = ‖f‖ := by ring
  exact ⟨L.mkContinuous 1 hbound, fun _ ↦ rfl, L.mkContinuous_norm_le zero_le_one hbound⟩

/-- The semigroup of the process that jumps from `1` to `0` at rate `1`. -/
noncomputable def jumpOp (t : ℝ≥0) : C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ) := (exists_jumpOp t).choose

lemma jumpOp_zero (t : ℝ≥0) (f : C₀(Fin 2, ℝ)) : jumpOp t f 0 = f 0 := by
  rw [jumpOp, (exists_jumpOp t).choose_spec.1 f]
  rfl

lemma jumpOp_one (t : ℝ≥0) (f : C₀(Fin 2, ℝ)) : jumpOp t f 1 = Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0 := by
  rw [jumpOp, (exists_jumpOp t).choose_spec.1 f]
  rfl

lemma isFellerSemigroup_jumpOp : IsFellerSemigroup jumpOp where
  zero := by
    ext f x
    fin_cases x
    · exact jumpOp_zero 0 f
    · refine (jumpOp_one 0 f).trans ?_
      simp
  add s t := by
    ext f x
    fin_cases x
    · change jumpOp (s + t) f 0 = jumpOp s (jumpOp t f) 0
      rw [jumpOp_zero, jumpOp_zero, jumpOp_zero]
    · change jumpOp (s + t) f 1 = jumpOp s (jumpOp t f) 1
      rw [jumpOp_one, jumpOp_one, jumpOp_one, jumpOp_zero, NNReal.coe_add, neg_add, Real.exp_add]
      ring
  nonneg t f hf x := by
    obtain ⟨h0, h1⟩ := exp_neg_mem t
    fin_cases x
    · exact (hf 0).trans_eq (jumpOp_zero t f).symm
    · exact (add_nonneg (mul_nonneg h0 (hf 1)) (mul_nonneg h1 (hf 0))).trans_eq (jumpOp_one t f).symm
  norm_le_one t := (exists_jumpOp t).choose_spec.2
  tendsto_zero f x := by
    fin_cases x
    · change Tendsto (fun t ↦ jumpOp t f 0) (𝓝 0) (𝓝 (f 0))
      simp only [jumpOp_zero]
      exact tendsto_const_nhds
    · change Tendsto (fun t ↦ jumpOp t f 1) (𝓝 0) (𝓝 (f 1))
      simp only [jumpOp_one]
      have hc : Continuous fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * f 1 + (1 - Real.exp (-(t : ℝ))) * f 0 := by fun_prop
      simpa using hc.tendsto 0

lemma isFellerSemigroup_id : IsFellerSemigroup fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ) where
  zero := rfl
  add _ _ := rfl
  nonneg _ _ hf := hf
  norm_le_one _ := ContinuousLinearMap.norm_id_le
  tendsto_zero _ _ := tendsto_const_nhds

lemma jumpOp_ne {t : ℝ≥0} (ht : 0 < t) : jumpOp t (ofFun ![1, 0]) ≠ ofFun ![1, 0] := by
  intro h
  have h1 := congrArg (fun f : C₀(Fin 2, ℝ) ↦ f 1) h
  simp only [jumpOp_one, ofFun_apply] at h1
  have h2 : Real.exp (-(t : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by simpa using ht)
  simp at h1
  have h3 : Real.exp (-(t : ℝ)) = 1 := by linarith
  exact h2.ne h3

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace (OnePoint (Fin 2))] [BorelSpace (OnePoint (Fin 2))]

lemma isFellerProcess_const {T : ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)} (hT : IsFellerSemigroup T) (h0 : ∀ t f, T t f 0 = f 0)
    (𝓕 : Filtration ℝ≥0 m) : IsFellerProcess T (fun _ _ ↦ ((0 : Fin 2) : OnePoint (Fin 2))) 𝓕 P := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_hasFellerKernels hT
  refine ⟨hT, μ, hμ, hasTransitionKernels_of_eq (fun _ _ ↦ rfl) 𝓕 (fun s t _ ↦ hμ.isTransitionSemigroup.isMarkovKernel _) fun s t _ ↦ ?_⟩
  have := hμ.isTransitionSemigroup.isMarkovKernel (t - s)
  set ν := μ (t - s) ((0 : Fin 2) : OnePoint (Fin 2)) with hν
  have hint : ∫ y, (ofFun ![1, 0]).toOnePoint y ∂ν = 1 := by
    rw [hν, ← hμ.apply_eq, h0]
    rfl
  have hfun : (fun y ↦ (ofFun ![1, 0]).toOnePoint y) = ({((0 : Fin 2) : OnePoint (Fin 2))} : Set (OnePoint (Fin 2))).indicator 1 := by
    funext y
    induction y using OnePoint.rec with
    | infty => simp
    | coe x =>
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
      fin_cases x
      · simp [ofFun_apply]
      · simp [ofFun_apply]
  rw [hfun, integral_indicator_one (measurableSet_singleton _)] at hint
  have hae : ∀ᵐ y ∂ν, y = ((0 : Fin 2) : OnePoint (Fin 2)) := by
    have h1 : ν {((0 : Fin 2) : OnePoint (Fin 2))} = 1 := by
      rw [measureReal_def] at hint
      exact (ENNReal.toReal_eq_one_iff _).1 hint
    exact (prob_compl_eq_zero_iff (measurableSet_singleton _)).2 h1
  calc ν = ν.map id := Measure.map_id.symm
    _ = ν.map fun _ ↦ ((0 : Fin 2) : OnePoint (Fin 2)) := Measure.map_congr hae
    _ = Measure.dirac ((0 : Fin 2) : OnePoint (Fin 2)) := by rw [Measure.map_const, measure_univ, one_smul]

omit [MeasurableSpace (OnePoint (Fin 2))] [BorelSpace (OnePoint (Fin 2))] in
lemma tendstoInDistribution_of_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] (x : E) :
    TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ x) atTop (fun _ : Ω ↦ x) (fun _ ↦ P) P where
  forall_aemeasurable _ := aemeasurable_const
  aemeasurable_limit := aemeasurable_const
  tendsto := tendsto_const_nhds

theorem exists_isFellerProcess_tendstoInDistribution_not_tendsto (𝓕 : Filtration ℝ≥0 m) :
    ∃ (Tn : ℕ → ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (T : ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (X : ℕ → Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2)))
      (Z : Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))),
      (∀ n t, Tn n t = ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ)) ∧
      (∀ t f, T t f 0 = f 0 ∧ T t f 1 = Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0) ∧
      (∀ n ω t, X n ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧ (∀ ω t, Z ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧
      (∀ n, IsFellerProcess (Tn n) (fun t ω ↦ X n ω t) 𝓕 P) ∧ IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕 P ∧
      TendstoInDistribution (fun n ω ↦ X n ω 0) atTop (fun ω ↦ Z ω 0) (fun _ ↦ P) P ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      ∃ f : C₀(Fin 2, ℝ), ∀ t, 0 < t → ¬ Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)) := by
  exact ⟨fun _ _ ↦ ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ), jumpOp, fun _ _ ↦ ⟨fun _ ↦ ((0 : Fin 2) : OnePoint (Fin 2)), IsCadlag.const⟩,
    fun _ ↦ ⟨fun _ ↦ ((0 : Fin 2) : OnePoint (Fin 2)), IsCadlag.const⟩, fun _ _ ↦ rfl, fun t f ↦ ⟨jumpOp_zero t f, jumpOp_one t f⟩,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ isFellerProcess_const isFellerSemigroup_id (fun _ _ ↦ rfl) 𝓕,
    isFellerProcess_const isFellerSemigroup_jumpOp jumpOp_zero 𝓕, tendstoInDistribution_of_eq _, tendstoInDistribution_of_eq _,
    ofFun ![1, 0], fun _ ht h ↦ jumpOp_ne ht (tendsto_nhds_unique h tendsto_const_nhds)⟩

theorem exists_markovChain_tendstoInDistribution_not_tendsto (𝓕 : Filtration ℝ≥0 m) (𝓖 : ℕ → Filtration ℕ m) (h : ℕ → ℝ≥0) :
    ∃ (κ : ℕ → Kernel (Fin 2) (Fin 2)) (U : ℕ → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (T : ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (Y : ℕ → ℕ → Ω → Fin 2)
      (X : ℕ → Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))) (Z : Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))),
      (∀ n, κ n = Kernel.id) ∧ (∀ n f x, U n f x = (κ n).transitionOp f x) ∧
      (∀ t f, T t f 0 = f 0 ∧ T t f 1 = Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0) ∧
      (∀ n k ω, Y n k ω = 0) ∧ (∀ n ω t, X n ω t = (Y n ⌊t / h n⌋₊ ω : OnePoint (Fin 2))) ∧
      (∀ ω t, Z ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧
      (∀ n, HasTransitionKernels (Y n) (𝓖 n) (fun i j ↦ κ n ^ (j - i)) P) ∧ IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕 P ∧
      TendstoInDistribution (fun n ω ↦ (Y n 0 ω : OnePoint (Fin 2))) atTop (fun ω ↦ Z ω 0) (fun _ ↦ P) P ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      ∃ f : C₀(Fin 2, ℝ), ∀ t : ℝ≥0, 0 < t → ¬ Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)) := by
  have hpow : ∀ k : ℕ, (Kernel.id : Kernel (Fin 2) (Fin 2)) ^ k = Kernel.id := fun k ↦ one_pow k
  refine ⟨fun _ ↦ Kernel.id, fun _ ↦ ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ), jumpOp, fun _ _ _ ↦ 0,
    fun _ _ ↦ ⟨fun _ ↦ ((0 : Fin 2) : OnePoint (Fin 2)), IsCadlag.const⟩,
    fun _ ↦ ⟨fun _ ↦ ((0 : Fin 2) : OnePoint (Fin 2)), IsCadlag.const⟩, fun _ ↦ rfl, fun _ f x ↦ ?_,
    fun t f ↦ ⟨jumpOp_zero t f, jumpOp_one t f⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun n ↦ ?_,
    isFellerProcess_const isFellerSemigroup_jumpOp jumpOp_zero 𝓕, tendstoInDistribution_of_eq _, tendstoInDistribution_of_eq _,
    ofFun ![1, 0], fun t ht hlim ↦ ?_⟩
  · simp [Kernel.transitionOp, Kernel.id_apply]
  · refine hasTransitionKernels_of_eq (f := fun _ ↦ 0) (fun _ _ ↦ rfl) _ (fun i j _ ↦ ?_) fun i j _ ↦ ?_
    · rw [hpow]
      infer_instance
    · rw [hpow, Kernel.id_apply]
  · have hU : ∀ k : ℕ, (ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ)) ^ k = ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ) := fun k ↦ one_pow k
    simp only [hU] at hlim
    exact jumpOp_ne ht (tendsto_nhds_unique hlim tendsto_const_nhds)

end GivenProcesses

end Kallenberg.Internal.Counterexamples.JumpSemigroup
