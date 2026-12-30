/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.BrownianDensities
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.LocalTime.FunctionalFromPotential
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Auxiliary results: Duality of the potential and of the Revuz measure

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`.

For a translation invariant family of laws on the space of continuous paths, symmetric, and an
invariant measure `μ`, the potential of an additive functional `A` with a finite Revuz measure `ν`
satisfies `∫ f U_A^α dμ = ∫ U^α f dν`. A potential which is known almost everywhere is known
everywhere, if the laws of the positions at positive times are absolutely continuous. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.LocalTime

/-! ### The discount factor and the measure of a path -/

/-- The discount factor `e^{-α t}`, in `[0, ∞]`. -/
private noncomputable def expDiscount (α t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * t)))

private lemma measurable_expDiscount (α : ℝ≥0) : Measurable (expDiscount α) := by
  unfold expDiscount
  fun_prop

private lemma expDiscount_anti (α : ℝ≥0) {s t : ℝ≥0} (h : s ≤ t) : expDiscount α t ≤ expDiscount α s := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) α.coe_nonneg

private lemma expDiscount_le_mul (α : ℝ≥0) {s r h : ℝ≥0} (hr : r ≤ s + h) :
    expDiscount α s ≤ ENNReal.ofReal (Real.exp (α * h)) * expDiscount α r := by
  rw [expDiscount, expDiscount, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : (r : ℝ) ≤ s + h := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_left h1 α.coe_nonneg]

/-- The integral of the discount factor `e^{-α t}` over the times `t ≥ 0` is `1 / α`. -/
theorem lintegral_exp_neg_mul_lebesgueNNReal {α : ℝ≥0} (hα : 0 < α) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) ∂lebesgueNNReal = (α : ℝ≥0∞)⁻¹ := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  rw [Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(α * t))),
    setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hα'
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have h := integral_exp_mul_Ioi (a := -(α : ℝ)) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
  rw [h, ENNReal.ofReal_inv_of_pos hα', ENNReal.ofReal_coe_nnreal]

/-- For a measure `ρ` on the times, the integral of `e^{-α t} ρ (t, t + h]` compared with
`h ∫ e^{-α r} ρ(dr)`. -/
private lemma lintegral_expDiscount_mul_Ioc (ρ : Measure ℝ≥0) [SFinite ρ] (α h : ℝ≥0) :
    h * ∫⁻ r in Set.Ici h, expDiscount α r ∂ρ ≤ ∫⁻ t, expDiscount α t * ρ (Set.Ioc t (t + h)) ∂lebesgueNNReal ∧
      ∫⁻ t, expDiscount α t * ρ (Set.Ioc t (t + h)) ∂lebesgueNNReal ≤
        h * (ENNReal.ofReal (Real.exp (α * h)) * ∫⁻ r, expDiscount α r ∂ρ) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hS : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ p.2 ≤ p.1 + h} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le (f := fun p : ℝ≥0 × ℝ≥0 ↦ p.2) (g := fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + h) measurable_snd (measurable_fst.add_const h))
  let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun t r ↦ {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ p.2 ≤ p.1 + h}.indicator (fun p ↦ expDiscount α p.1) (t, r)
  have hK : Measurable (Function.uncurry K) := ((measurable_expDiscount α).comp measurable_fst).indicator hS
  have h1 : ∫⁻ t, expDiscount α t * ρ (Set.Ioc t (t + h)) ∂lebesgueNNReal = ∫⁻ r, ∫⁻ t, K t r ∂lebesgueNNReal ∂ρ := by
    rw [← lintegral_lintegral_swap hK.aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [← lintegral_indicator_const measurableSet_Ioc]
    refine lintegral_congr fun r ↦ ?_
    simp only [K, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
  rw [h1]
  constructor
  · rw [← lintegral_const_mul _ (measurable_expDiscount α), ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr : r ∈ Set.Ici h
    · rw [Set.indicator_of_mem hr]
      have hr' : h ≤ r := hr
      have h2 : ∫⁻ t in Set.Ico (r - h) r, expDiscount α r ∂lebesgueNNReal = h * expDiscount α r := by
        rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, mul_comm]
        congr 1
        rw [← ENNReal.coe_sub, tsub_tsub_cancel_of_le hr']
      rw [← h2, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ Set.Ico (r - h) r
      · rw [Set.indicator_of_mem ht]
        have h3 : (t, r) ∈ {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ p.2 ≤ p.1 + h} := ⟨ht.2, tsub_le_iff_right.1 ht.1⟩
        simp only [K]
        rw [Set.indicator_of_mem h3]
        exact expDiscount_anti α ht.2.le
      · rw [Set.indicator_of_notMem ht]
        exact zero_le
    · rw [Set.indicator_of_notMem hr]
      exact zero_le
  · rw [← lintegral_const_mul _ (measurable_expDiscount α), ← lintegral_const_mul _ ((measurable_expDiscount α).const_mul _)]
    refine lintegral_mono fun r ↦ ?_
    have h2 : ∫⁻ t in Set.Ico (r - h) r, ENNReal.ofReal (Real.exp (α * h)) * expDiscount α r ∂lebesgueNNReal ≤
        h * (ENNReal.ofReal (Real.exp (α * h)) * expDiscount α r) := by
      rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, mul_comm]
      gcongr
      rw [← ENNReal.coe_sub]
      exact_mod_cast tsub_tsub_le
    refine le_trans ?_ h2
    rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : (t, r) ∈ {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ p.2 ≤ p.1 + h}
    · simp only [K]
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Set.Ico (r - h) r from ⟨tsub_le_iff_right.2 ht.2, ht.1⟩)]
      exact expDiscount_le_mul α ht.2
    · simp only [K]
      rw [Set.indicator_of_notMem ht]
      exact zero_le

private lemma sFinite_pathMeasure (a : ℝ≥0 → ℝ) : SFinite (pathMeasure a) := by
  have := Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathMeasure a
  infer_instance

/-! ### Symmetry of the transition operators -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Q : Kernel E (ContinuousPath E)}

omit [SecondCountableTopology E] in
/-- The position is a measurable function of the time and the path. -/
private lemma measurable_eval_uncurry : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ p.2.1 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (fun ω : ContinuousPath E ↦ ω.2) measurable_continuousPath_eval

/-- The transition operators of a translation invariant family are symmetric for an invariant
measure `μ`, if the law of the increments is symmetric:
`∫ E_x f(X_t) w(x) μ(dx) = ∫ f(x) E_x w(X_t) μ(dx)`. -/
theorem lintegral_transition_mul_eq (hQ : IsTranslationFamily Q) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant] (t : ℝ≥0)
    (hsym : (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t) {f w : E → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    ∫⁻ x, (∫⁻ ω, f (ω.1 t) ∂Q x) * w x ∂μ = ∫⁻ x, f x * ∫⁻ ω, w (ω.1 t) ∂Q x ∂μ := by
  have := hQ.isMarkovKernel
  have hX : Measurable fun ω : ContinuousPath E ↦ ω.1 t := measurable_continuousPath_eval t
  have h1 (g : E → ℝ≥0∞) (hg : Measurable g) (x : E) : ∫⁻ ω, g (ω.1 t) ∂Q x = ∫⁻ ω, g (x + ω.1 t) ∂Q 0 :=
    hQ.lintegral_eq x (hg.comp hX)
  have h2 (x : E) : ∫⁻ ω, w (ω.1 t) ∂Q x = ∫⁻ ω, w (x - ω.1 t) ∂Q 0 := by
    have hg : Measurable fun y ↦ w (x + y) := hw.comp (measurable_const_add x)
    rw [h1 w hw x, ← lintegral_map (f := fun y ↦ w (x + y)) hg hX, ← hsym,
      lintegral_map (f := fun y ↦ w (x + y)) hg (show Measurable fun ω : ContinuousPath E ↦ -(ω.1 t) from hX.neg)]
    simp only [sub_eq_add_neg]
  have hadd : Measurable fun p : E × ContinuousPath E ↦ p.1 + p.2.1 t := measurable_fst.add (hX.comp measurable_snd)
  have hsub : Measurable fun p : E × ContinuousPath E ↦ p.1 - p.2.1 t := measurable_fst.sub (hX.comp measurable_snd)
  calc
    ∫⁻ x, (∫⁻ ω, f (ω.1 t) ∂Q x) * w x ∂μ = ∫⁻ x, ∫⁻ ω, f (x + ω.1 t) * w x ∂Q 0 ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [h1 f hf x, lintegral_mul_const (f := fun ω : ContinuousPath E ↦ f (x + ω.1 t)) _
        (hf.comp (hadd.comp measurable_prodMk_left))]
    _ = ∫⁻ ω, ∫⁻ x, f (x + ω.1 t) * w x ∂μ ∂Q 0 :=
      lintegral_lintegral_swap ((hf.comp hadd).mul (hw.comp measurable_fst)).aemeasurable
    _ = ∫⁻ ω, ∫⁻ x, f x * w (x - ω.1 t) ∂μ ∂Q 0 := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← lintegral_add_right_eq_self (μ := μ) (fun x ↦ f x * w (x - ω.1 t)) (ω.1 t)]
      simp only [add_sub_cancel_right]
    _ = ∫⁻ x, ∫⁻ ω, f x * w (x - ω.1 t) ∂Q 0 ∂μ :=
      (lintegral_lintegral_swap ((hf.comp measurable_fst).mul (hw.comp hsub)).aemeasurable).symm
    _ = ∫⁻ x, f x * ∫⁻ ω, w (ω.1 t) ∂Q x ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [h2 x, lintegral_const_mul (f := fun ω : ContinuousPath E ↦ w (x - ω.1 t)) _
        (hw.comp (hsub.comp measurable_prodMk_left))]

/-- The mean `E_x f(X_t)` is a measurable function of the state and the time. -/
private lemma measurable_transition (hQ : IsTranslationFamily Q) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : E × ℝ≥0 ↦ ∫⁻ ω, f (ω.1 p.2) ∂Q p.1 := by
  have := hQ.isMarkovKernel
  have h : (fun p : E × ℝ≥0 ↦ ∫⁻ ω, f (ω.1 p.2) ∂Q p.1) = fun p ↦ ∫⁻ ω, f (p.1 + ω.1 p.2) ∂Q 0 :=
    funext fun p ↦ hQ.lintegral_eq p.1 (hf.comp (measurable_continuousPath_eval p.2))
  rw [h]
  refine Measurable.lintegral_prod_right' (f := fun q : (E × ℝ≥0) × ContinuousPath E ↦ f (q.1.1 + q.2.1 q.1.2)) (hf.comp ?_)
  exact (measurable_fst.comp measurable_fst).add
    (measurable_eval_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The `α`-potential `U^α f(x) = ∫ e^{-α t} E_x f(X_t) dt` of a measurable `f ≥ 0` is measurable.
-/
theorem measurable_lintegral_exp_mul_transition (hQ : IsTranslationFamily Q) (α : ℝ≥0) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x ↦ ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  exact Measurable.lintegral_prod_right' (f := fun q : E × ℝ≥0 ↦ expDiscount α q.2 * ∫⁻ ω, f (ω.1 q.2) ∂Q q.1)
    (((measurable_expDiscount α).comp measurable_snd).mul (measurable_transition hQ hf))

/-- The `α`-potential operator `U^α f(x) = ∫ e^{-α t} E_x f(X_t) dt` of a symmetric translation
invariant family is symmetric for an invariant measure. -/
theorem lintegral_potential_mul_eq (hQ : IsTranslationFamily Q) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t) (α : ℝ≥0) {f w : E → ℝ≥0∞} (hf : Measurable f)
    (hw : Measurable w) :
    ∫⁻ x, (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal) * w x ∂μ =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ x, f x * ∫⁻ ω, w (ω.1 t) ∂Q x ∂μ ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hT := measurable_transition hQ hf
  have hT' : Measurable fun q : E × ℝ≥0 ↦ expDiscount α q.2 * ∫⁻ ω, f (ω.1 q.2) ∂Q q.1 :=
    ((measurable_expDiscount α).comp measurable_snd).mul hT
  change ∫⁻ x, (∫⁻ t : ℝ≥0, expDiscount α t * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal) * w x ∂μ =
    ∫⁻ t : ℝ≥0, expDiscount α t * ∫⁻ x, f x * ∫⁻ ω, w (ω.1 t) ∂Q x ∂μ ∂lebesgueNNReal
  calc
    _ = ∫⁻ x, ∫⁻ t, expDiscount α t * (∫⁻ ω, f (ω.1 t) ∂Q x) * w x ∂lebesgueNNReal ∂μ :=
      lintegral_congr fun x ↦ (lintegral_mul_const _ (hT'.comp measurable_prodMk_left)).symm
    _ = ∫⁻ t, ∫⁻ x, expDiscount α t * (∫⁻ ω, f (ω.1 t) ∂Q x) * w x ∂μ ∂lebesgueNNReal :=
      lintegral_lintegral_swap (hT'.mul (hw.comp measurable_fst)).aemeasurable
    _ = _ := by
      refine lintegral_congr fun t ↦ ?_
      simp only [mul_assoc]
      rw [lintegral_const_mul (f := fun x ↦ (∫⁻ ω, f (ω.1 t) ∂Q x) * w x) _ ((hT.comp measurable_prodMk_right).mul hw),
        lintegral_transition_mul_eq hQ t (hsym t) hf hw]

/-- The `α`-potential `U^α f` of a bounded continuous `f ≥ 0` is continuous, for `α > 0`. -/
theorem continuous_lintegral_exp_mul_transition (hQ : IsTranslationFamily Q) {α : ℝ≥0} (hα : 0 < α) (f : E →ᵇ ℝ≥0) :
    Continuous fun x ↦ ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal := by
  have := hQ.isMarkovKernel
  have hfm : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hle (x : E) : (f x : ℝ≥0∞) ≤ nndist f 0 := by
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x
  have h1 (t : ℝ≥0) : Continuous fun x ↦ ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) ∂Q x := by
    have h2 : (fun x ↦ ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) ∂Q x) = fun x ↦ ∫⁻ ω, (f (x + ω.1 t) : ℝ≥0∞) ∂Q 0 :=
      funext fun x ↦ hQ.lintegral_eq x (hfm.comp (measurable_continuousPath_eval t))
    rw [h2, continuous_iff_continuousAt]
    refine fun x ↦ tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (nndist f 0 : ℝ≥0∞))
      (.of_forall fun y ↦ hfm.comp ((measurable_continuousPath_eval t).const_add y)) (.of_forall fun y ↦ .of_forall fun ω ↦ hle _)
      (by simp) (.of_forall fun ω ↦ ?_)
    exact (ENNReal.continuous_coe.comp (f.continuous.comp (continuous_id.add continuous_const))).tendsto x
  rw [continuous_iff_continuousAt]
  refine fun x ↦ tendsto_lintegral_filter_of_dominated_convergence (fun t ↦ expDiscount α t * nndist f 0)
    (.of_forall fun y ↦ (measurable_expDiscount α).mul ((measurable_transition hQ hfm).comp measurable_prodMk_left))
    (.of_forall fun y ↦ .of_forall fun t ↦ ?_) ?_ (.of_forall fun t ↦ ?_)
  · refine mul_le_mul_right ((lintegral_mono fun ω ↦ hle _).trans ?_) _
    simp
  · rw [lintegral_mul_const _ (measurable_expDiscount α)]
    refine ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top
    exact (lintegral_exp_neg_mul_lebesgueNNReal hα).trans_ne (ENNReal.inv_ne_top.2 (by exact_mod_cast hα.ne'))
  · exact ENNReal.Tendsto.const_mul ((h1 t).tendsto x) (Or.inr ENNReal.ofReal_ne_top)

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The `α`-potential `U^α f` of a bounded continuous `f ≥ 0` is bounded, for `α > 0`. -/
private lemma exists_lintegral_exp_mul_transition_le (hQ : IsTranslationFamily Q) {α : ℝ≥0} (hα : 0 < α) (f : E →ᵇ ℝ≥0) :
    ∃ C : ℝ≥0, ∀ x, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal ≤ C := by
  have := hQ.isMarkovKernel
  refine ⟨α⁻¹ * nndist f 0, fun x ↦ ?_⟩
  calc
    _ ≤ ∫⁻ t, expDiscount α t * nndist f 0 ∂lebesgueNNReal := by
      refine lintegral_mono fun t ↦ mul_le_mul_right ((lintegral_mono (g := fun _ ↦ (nndist f 0 : ℝ≥0∞)) fun ω ↦ ?_).trans ?_) _
      · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      · simp
    _ = _ := by
      rw [lintegral_mul_const _ (measurable_expDiscount α)]
      have h := lintegral_exp_neg_mul_lebesgueNNReal hα
      unfold expDiscount
      rw [h, ENNReal.coe_mul, ENNReal.coe_inv hα.ne']

/-! ### The regular version of the functional -/

/-- `R` is a regular version of the additive functional `A`: its paths are all `0` at time `0`,
nondecreasing and continuous. -/
private structure IsRegularVersion (Q : Kernel E (ContinuousPath E)) (A R : ℝ≥0 → ContinuousPath E → ℝ) : Prop where
  measurable : ∀ t, Measurable (R t)
  zero : ∀ ω, R 0 ω = 0
  mono : ∀ ω, Monotone fun t ↦ R t ω
  cont : ∀ ω, Continuous fun t ↦ R t ω
  eq_of_regular : ∀ ω, A 0 ω = 0 → Monotone (fun t ↦ A t ω) → Continuous (fun t ↦ A t ω) → ∀ t, R t ω = A t ω
  ae_eq : ∀ x, ∀ᵐ ω ∂Q x, (fun t ↦ A t ω) = fun t ↦ R t ω

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma exists_isRegularVersion {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) :
    ∃ R, IsRegularVersion Q A R := by
  obtain ⟨R, h1, h2, h3⟩ := exists_measurable_regular_version
    fun t ↦ (hA.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl
  refine ⟨R, h1, fun ω ↦ (h2 ω).1, fun ω ↦ (h2 ω).2.1, fun ω ↦ (h2 ω).2.2, h3, fun x ↦ ?_⟩
  filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h0 hm hc
  exact funext fun t ↦ (h3 ω h0 hm hc t).symm

variable {A R : ℝ≥0 → ContinuousPath E → ℝ}

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma IsRegularVersion.pathMeasure_Ioc (hR : IsRegularVersion Q A R) (ω : ContinuousPath E) (s t : ℝ≥0) :
    pathMeasure (fun t ↦ R t ω) (Set.Ioc s t) = ENNReal.ofReal (R t ω - R s ω) :=
  (Kallenberg.Internal.Compensator.pathMeasure_spec (hR.mono ω) (hR.cont ω).isRightContinuous).1 s t

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma IsRegularVersion.pathMeasure_zero (hR : IsRegularVersion Q A R) (ω : ContinuousPath E) :
    pathMeasure (fun t ↦ R t ω) {0} = 0 :=
  Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero (hR.mono ω) (hR.cont ω).isRightContinuous

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The value at the time `h` for the shifted path is the mass of the interval `(s, s + h]`. -/
private lemma IsRegularVersion.ae_shift (hR : IsRegularVersion Q A R) (hA : IsContinuousPathAdditiveFunctional Q A) (x : E)
    (s h : ℝ≥0) : ∀ᵐ ω ∂Q x, ENNReal.ofReal (R h (ω.shift s)) = pathMeasure (fun t ↦ R t ω) (Set.Ioc s (s + h)) := by
  filter_upwards [hR.ae_eq x, regular_shift hA x s] with ω h1 h2
  obtain ⟨h3, h4⟩ := h2 (WithTop.coe_lt_top s)
  rw [hR.pathMeasure_Ioc, hR.eq_of_regular _ h3.1 h3.2.1 h3.2.2 h, h4 h, congrFun h1 (s + h), congrFun h1 s]

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma IsRegularVersion.additivePotential_eq (hR : IsRegularVersion Q A R) (α : ℝ≥0) (x : E) :
    additivePotential Q A α x = ∫⁻ ω, ∫⁻ t, expDiscount α t ∂pathMeasure (fun t ↦ R t ω) ∂Q x := by
  refine lintegral_congr_ae ?_
  filter_upwards [hR.ae_eq x] with ω hω
  rw [hω]
  rfl

private lemma IsRegularVersion.lintegral_revuzMeasure (hR : IsRegularVersion Q A R) (hQ : IsTranslationFamily Q) {μ : Measure E}
    [SFinite μ] [μ.IsAddRightInvariant] (hA : IsContinuousPathAdditiveFunctional Q A) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Ioc 0 1, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ := by
  have h := lintegral_scaled hQ hA hg (μ := μ) inferInstance inferInstance 1 le_rfl
  simp only [Nat.cast_one, div_one, one_mul] at h
  rw [h]
  refine lintegral_congr fun x ↦ lintegral_congr_ae ?_
  filter_upwards [hR.ae_eq x] with ω hω
  rw [hω]

/-! ### Riemann sums along the paths -/

/-- The left end point of the interval `(k / N, (k + 1) / N]` containing `t > 0`. -/
private noncomputable def leftPoint (N : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌈(N : ℝ≥0) * t⌉₊ - 1 : ℕ) : ℝ≥0) / N

private lemma measurable_leftPoint (N : ℕ) : Measurable (leftPoint N) := by
  have h : Measurable fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ≥0) := measurable_from_top
  exact (h.comp (Nat.measurable_ceil.comp (measurable_const_mul _))).div_const _

private lemma leftPoint_eq {N k : ℕ} (hN : 1 ≤ N) {t : ℝ≥0} (ht : t ∈ Set.Ioc ((k : ℝ≥0) / N) (((k : ℝ≥0) + 1) / N)) :
    leftPoint N t = (k : ℝ≥0) / N := by
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have h : ⌈(N : ℝ≥0) * t⌉₊ = k + 1 := by
    refine (Nat.ceil_eq_iff k.succ_ne_zero).2 ⟨?_, ?_⟩
    · have h1 := (div_lt_iff₀ hN').1 ht.1
      rw [mul_comm]
      simpa using h1
    · have h1 := (le_div_iff₀ hN').1 ht.2
      rw [mul_comm]
      exact_mod_cast h1
  rw [leftPoint, h, Nat.add_sub_cancel]

private lemma tendsto_leftPoint {t : ℝ≥0} (ht : 0 < t) : Tendsto (fun n : ℕ ↦ leftPoint (n + 1) t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 0 < ⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2 : (((n + 1 : ℕ) : ℝ≥0) * t : ℝ≥0) ≤ ⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ := Nat.le_ceil _
  have h3 : (⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) * t + 1 := Nat.ceil_lt_add_one zero_le
  have h2' : ((n : ℝ) + 1) * t ≤ ⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ := by exact_mod_cast h2
  have h3' : (⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ) < ((n : ℝ) + 1) * t + 1 := by exact_mod_cast h3
  have h4 : ((leftPoint (n + 1) t : ℝ≥0) : ℝ) = ((⌈((n + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℝ) - 1) / ((n : ℝ) + 1) := by
    rw [leftPoint, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_pred h1]
    push_cast
    rfl
  rw [h4, Real.dist_eq, abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg, sub_add_eq_add_sub, sub_nonneg, ← add_div, le_div_iff₀ hN]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hN, add_mul, one_div, inv_mul_cancel₀ hN.ne']
    linarith

/-- The interval `(0, 1]` is the union of the intervals `(k / N, (k + 1) / N]`, `k < N`. -/
private lemma Ioc_one_eq_biUnion {N : ℕ} (hN : 1 ≤ N) :
    Set.Ioc (0 : ℝ≥0) 1 = ⋃ k ∈ Finset.range N, Set.Ioc ((k : ℝ≥0) / N) (((k : ℝ≥0) + 1) / N) := by
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  refine Set.Subset.antisymm ?_ fun t ht ↦ ?_
  · have h := Ioc_subset_biUnion_Ioc N fun k : ℕ ↦ (k : ℝ≥0) / N
    simpa [div_self hN'.ne'] using h
  · simp only [Set.mem_iUnion, Finset.mem_range] at ht
    obtain ⟨k, hk, h1, h2⟩ := ht
    refine ⟨lt_of_le_of_lt zero_le h1, h2.trans ((div_le_one₀ hN').2 ?_)⟩
    exact_mod_cast Nat.succ_le_of_lt hk

private lemma pairwiseDisjoint_Ioc_div {N : ℕ} (hN : 1 ≤ N) :
    Set.PairwiseDisjoint (Finset.range N : Set ℕ) fun k : ℕ ↦ Set.Ioc ((k : ℝ≥0) / N) (((k : ℝ≥0) + 1) / N) := by
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  intro j _ k _ hjk
  refine Set.disjoint_left.2 fun t h1 h2 ↦ hjk ?_
  have h3 := (leftPoint_eq hN h1).symm.trans (leftPoint_eq hN h2)
  exact_mod_cast (div_left_inj' hN'.ne').1 h3

omit [SecondCountableTopology E] in
/-- The integral over `(0, 1]` of the Riemann approximation is measurable in the path. -/
private lemma IsRegularVersion.measurable_riemann (hR : IsRegularVersion Q A R) {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    {d : ℝ≥0 → ℝ≥0} (hd : Measurable d) :
    Measurable fun ω ↦ ∫⁻ t in Set.Ioc 0 1, φ (ω.1 (d t)) ∂pathMeasure (fun t ↦ R t ω) := by
  simp only [← lintegral_indicator (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := 1))]
  have h : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ φ (p.2.1 (d p.1)) :=
    hφ.comp (measurable_eval_uncurry.comp ((hd.comp measurable_fst).prodMk measurable_snd))
  exact measurable_lintegral_pathMeasure hR.mono hR.measurable
    (h.indicator (measurableSet_Ioc.preimage (measurable_fst (α := ℝ≥0) (β := ContinuousPath E))))

/-- The mean of the Riemann sum is `N` times the integral on the first interval. -/
private lemma IsRegularVersion.riemann_eq (hR : IsRegularVersion Q A R) (hQ : IsTranslationFamily Q) {μ : Measure E}
    [SFinite μ] [μ.IsAddRightInvariant] (hA : IsContinuousPathAdditiveFunctional Q A) {φ : E → ℝ≥0∞} (hφ : Measurable φ) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Ioc 0 1, φ (ω.1 (leftPoint N t)) ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ =
      N * ∫⁻ x, φ x * ∫⁻ ω, ENNReal.ofReal (R (1 / N) ω) ∂Q x ∂μ := by
  have := hQ.isMarkovKernel
  have hRm : Measurable fun ω ↦ ENNReal.ofReal (R (1 / N) ω) := (hR.measurable _).ennreal_ofReal
  let ξ : ContinuousPath E → ℝ≥0∞ := fun ω ↦ φ (ω.1 0) * ENNReal.ofReal (R (1 / N) ω)
  have hξ : Measurable ξ := (hφ.comp (measurable_continuousPath_eval 0)).mul hRm
  have hs (s : ℝ≥0) : Measurable fun ω : ContinuousPath E ↦ ω.shift s := measurable_continuousPath_shift measurable_const
  have h1 (x : E) : ∀ᵐ ω ∂Q x, ∫⁻ t in Set.Ioc 0 1, φ (ω.1 (leftPoint N t)) ∂pathMeasure (fun t ↦ R t ω) =
      ∑ k ∈ Finset.range N, ξ (ω.shift ((k : ℝ≥0) / N)) := by
    filter_upwards [ae_all_iff.2 fun k : ℕ ↦ hR.ae_shift hA x ((k : ℝ≥0) / N) (1 / N)] with ω hω
    rw [Ioc_one_eq_biUnion hN, lintegral_biUnion_finset (pairwiseDisjoint_Ioc_div hN) fun _ _ ↦ measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : ∫⁻ t in Set.Ioc ((k : ℝ≥0) / N) (((k : ℝ≥0) + 1) / N), φ (ω.1 (leftPoint N t)) ∂pathMeasure (fun t ↦ R t ω) =
        ∫⁻ _ in Set.Ioc ((k : ℝ≥0) / N) (((k : ℝ≥0) + 1) / N), φ (ω.1 ((k : ℝ≥0) / N)) ∂pathMeasure (fun t ↦ R t ω) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp only [leftPoint_eq hN ht]
    have h3 : (ω.shift ((k : ℝ≥0) / N)).1 0 = ω.1 ((k : ℝ≥0) / N) := congrArg ω.1 (zero_add _)
    simp only [ξ]
    rw [h2, setLIntegral_const, hω k, h3, add_div]
  calc
    _ = ∫⁻ x, ∑ k ∈ Finset.range N, ∫⁻ ω, ξ (ω.shift ((k : ℝ≥0) / N)) ∂Q x ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_congr_ae (h1 x)]
      exact lintegral_finsetSum _ fun k _ ↦ hξ.comp (hs _)
    _ = ∑ k ∈ Finset.range N, ∫⁻ x, ∫⁻ ω, ξ (ω.shift ((k : ℝ≥0) / N)) ∂Q x ∂μ :=
      lintegral_finsetSum _ fun k _ ↦ (hξ.comp (hs _)).lintegral_kernel
    _ = N * ∫⁻ x, ∫⁻ ω, ξ ω ∂Q x ∂μ := by
      simp only [hQ.lintegral_lintegral_shift μ _ hξ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = _ := by
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_const_mul _ hRm]
      refine lintegral_congr_ae ?_
      filter_upwards [hQ.ae_eval_zero x] with ω hω
      simp only [ξ, hω]

/-- For a bounded continuous `φ`, `n ∫ φ(x) E_x A_{1/n} μ(dx)` tends to the integral of `φ` for the
Revuz measure, if this measure is finite. -/
private lemma IsRegularVersion.tendsto_riemann (hR : IsRegularVersion Q A R) (hQ : IsTranslationFamily Q) {μ : Measure E}
    [SFinite μ] [μ.IsAddRightInvariant] (hA : IsContinuousPathAdditiveFunctional Q A)
    (hν : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A Set.univ < ∞) {φ : E → ℝ≥0∞} (hφ : Continuous φ) {C : ℝ≥0} (hC : ∀ x, φ x ≤ C) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, φ x * ∫⁻ ω, ENNReal.ofReal (R (1 / ((n + 1 : ℕ) : ℝ≥0)) ω) ∂Q x ∂μ) atTop
      (𝓝 (∫⁻ y, φ y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A)) := by
  have hbind {F : ContinuousPath E → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, ∫⁻ ω, F ω ∂Q x ∂μ = ∫⁻ ω, F ω ∂μ.bind Q :=
    (Measure.lintegral_bind Q.aemeasurable hF.aemeasurable).symm
  have hmass : Measurable fun ω : ContinuousPath E ↦ ∫⁻ _ in Set.Ioc (0 : ℝ≥0) 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t ↦ R t ω) :=
    hR.measurable_riemann (φ := fun _ ↦ 1) measurable_const measurable_id
  simp only [← hR.riemann_eq hQ hA hφ.measurable (Nat.succ_pos _)]
  have hid : Measurable fun ω ↦ ∫⁻ t in Set.Ioc 0 1, φ (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) :=
    hR.measurable_riemann hφ.measurable measurable_id
  rw [hR.lintegral_revuzMeasure hQ hA hφ.measurable, hbind hid]
  simp only [hbind (hR.measurable_riemann hφ.measurable (measurable_leftPoint _))]
  refine tendsto_lintegral_of_dominated_convergence
    (fun ω ↦ C * ∫⁻ _ in Set.Ioc (0 : ℝ≥0) 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t ↦ R t ω))
    (fun n ↦ hR.measurable_riemann hφ.measurable (measurable_leftPoint _)) (fun n ↦ .of_forall fun ω ↦ ?_) ?_ (.of_forall fun ω ↦ ?_)
  · simp only
    rw [← lintegral_const_mul _ measurable_const]
    simp only [mul_one]
    exact lintegral_mono fun t ↦ hC _
  · rw [lintegral_const_mul _ hmass, ← hbind hmass, ← hR.lintegral_revuzMeasure hQ hA (g := fun _ ↦ 1) measurable_const,
      lintegral_one]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hν.ne
  · refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (C : ℝ≥0∞))
      (fun n ↦ hφ.measurable.comp (ω.2.measurable.comp (measurable_leftPoint _))) (fun n ↦ .of_forall fun t ↦ hC _) ?_ ?_
    · rw [setLIntegral_const, hR.pathMeasure_Ioc]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ((hφ.comp ω.2).tendsto t).comp (tendsto_leftPoint ht.1)

/-! ### The potential as a limit -/

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma IsRegularVersion.measurable_setLIntegral_expDiscount (hR : IsRegularVersion Q A R) (α : ℝ≥0) {S : Set ℝ≥0}
    (hS : MeasurableSet S) : Measurable fun ω ↦ ∫⁻ t in S, expDiscount α t ∂pathMeasure (fun t ↦ R t ω) := by
  simp only [← lintegral_indicator hS]
  exact measurable_lintegral_pathMeasure hR.mono hR.measurable (((measurable_expDiscount α).indicator hS).comp measurable_fst)

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma IsRegularVersion.measurable_lintegral_expDiscount (hR : IsRegularVersion Q A R) (α : ℝ≥0) :
    Measurable fun ω ↦ ∫⁻ t, expDiscount α t ∂pathMeasure (fun t ↦ R t ω) :=
  measurable_lintegral_pathMeasure hR.mono hR.measurable ((measurable_expDiscount α).comp measurable_fst)

private lemma tendsto_one_div_succ : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ Eq.symm ?_
  push_cast
  rfl

private lemma antitone_one_div_succ : Antitone fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0) := by
  intro m n hmn
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.succ_le_succ hmn

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The discounted integrals over `[1 / n, ∞)` increase to the integral over `[0, ∞)`. -/
private lemma IsRegularVersion.tendsto_lintegral_Ici (hR : IsRegularVersion Q A R) (α : ℝ≥0) (x : E) :
    Monotone (fun n : ℕ ↦ ∫⁻ ω, ∫⁻ t in Set.Ici (1 / ((n + 1 : ℕ) : ℝ≥0)), expDiscount α t ∂pathMeasure (fun t ↦ R t ω) ∂Q x) ∧
    Tendsto (fun n : ℕ ↦ ∫⁻ ω, ∫⁻ t in Set.Ici (1 / ((n + 1 : ℕ) : ℝ≥0)), expDiscount α t ∂pathMeasure (fun t ↦ R t ω) ∂Q x) atTop
      (𝓝 (additivePotential Q A α x)) := by
  have hm (ω : ContinuousPath E) :
      Monotone fun n : ℕ ↦ ∫⁻ t in Set.Ici (1 / ((n + 1 : ℕ) : ℝ≥0)), expDiscount α t ∂pathMeasure (fun t ↦ R t ω) :=
    fun m n hmn ↦ lintegral_mono_set (Set.Ici_subset_Ici.2 (antitone_one_div_succ hmn))
  refine ⟨fun m n hmn ↦ lintegral_mono fun ω ↦ hm ω hmn, ?_⟩
  rw [hR.additivePotential_eq]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hR.measurable_setLIntegral_expDiscount α measurableSet_Ici).aemeasurable) (.of_forall hm) (.of_forall fun ω ↦ ?_)
  simp only [← lintegral_indicator (measurableSet_Ici (α := ℝ≥0))]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ((measurable_expDiscount α).indicator measurableSet_Ici).aemeasurable)
    (.of_forall fun t m n hmn ↦ ?_) ?_
  · exact Set.indicator_le_indicator_of_subset (Set.Ici_subset_Ici.2 (antitone_one_div_succ hmn)) (fun _ ↦ zero_le) t
  · filter_upwards [compl_mem_ae_iff.2 (hR.pathMeasure_zero ω)] with t ht
    have ht' : 0 < t := pos_iff_ne_zero.2 ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_succ.eventually_lt_const ht'] with n hn
    rw [Set.indicator_of_mem (show t ∈ Set.Ici (1 / ((n + 1 : ℕ) : ℝ≥0)) from hn.le)]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Interchange of the integral over the time with those over the state and the path. -/
private lemma lintegral_time_swap [IsMarkovKernel Q] {μ : Measure E} [SFinite μ] {f : E → ℝ≥0∞} (hf : Measurable f)
    {G : ℝ≥0 → ContinuousPath E → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ t, ∫⁻ x, f x * ∫⁻ ω, G t ω ∂Q x ∂μ ∂lebesgueNNReal = ∫⁻ x, f x * ∫⁻ ω, ∫⁻ t, G t ω ∂lebesgueNNReal ∂Q x ∂μ := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have h1 : Measurable fun p : ℝ≥0 × E ↦ ∫⁻ ω, G p.1 ω ∂Q p.2 := by
    have h := Measurable.lintegral_kernel_prod_right (κ := Q.comap (Prod.snd : ℝ≥0 × E → E) measurable_snd)
      (f := fun (p : ℝ≥0 × E) ω ↦ G p.1 ω) (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact h
  rw [lintegral_lintegral_swap ((hf.comp measurable_snd).mul h1).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_const_mul (f := fun t ↦ ∫⁻ ω, G t ω ∂Q x) _ (h1.comp measurable_prodMk_right), lintegral_lintegral_swap hG.aemeasurable]

/-- The integral of `U^α f(x) E_x A_h` for `μ`, by the symmetry and the Markov property. -/
private lemma IsRegularVersion.lintegral_potential_mul (hR : IsRegularVersion Q A R) (hQ : IsTranslationFamily Q) {μ : Measure E}
    [SFinite μ] [μ.IsAddRightInvariant] (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t)
    (hA : IsContinuousPathAdditiveFunctional Q A) (α h : ℝ≥0) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal) *
        ∫⁻ ω, ENNReal.ofReal (R h ω) ∂Q x ∂μ =
      ∫⁻ x, f x * ∫⁻ ω, ∫⁻ t, expDiscount α t * pathMeasure (fun t ↦ R t ω) (Set.Ioc t (t + h)) ∂lebesgueNNReal ∂Q x ∂μ := by
  have := hQ.isMarkovKernel
  have hRh : Measurable fun ω ↦ ENNReal.ofReal (R h ω) := (hR.measurable h).ennreal_ofReal
  have hRu : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ R p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t ω ↦ R t ω) hR.cont hR.measurable
  have hm : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ pathMeasure (fun t ↦ R t p.2) (Set.Ioc p.1 (p.1 + h)) := by
    simp only [hR.pathMeasure_Ioc]
    exact ((hRu.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hRu).ennreal_ofReal
  have hG : Measurable (Function.uncurry fun (t : ℝ≥0) (ω : ContinuousPath E) ↦
      expDiscount α t * pathMeasure (fun t ↦ R t ω) (Set.Ioc t (t + h))) :=
    ((measurable_expDiscount α).comp measurable_fst).mul hm
  rw [lintegral_potential_mul_eq hQ hsym α hf hRh.lintegral_kernel, ← lintegral_time_swap hf hG]
  refine lintegral_congr fun t ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [mul_left_comm, ← hQ.lintegral_shift x t hRh, lintegral_congr_ae (hR.ae_shift hA x t h),
    lintegral_const_mul' (expDiscount α t) _ ENNReal.ofReal_ne_top]
  rfl

/-- [kallenberg2021], in the proof of Theorem 29.21, for a symmetric translation invariant family of
laws on the space of continuous paths, and an invariant measure `μ`: if the Revuz measure `ν` of the
continuous additive functional `A` is finite, then `∫ f U_A^α dμ = ∫ U^α f dν` for `α > 0` and a
bounded continuous `f ≥ 0`, where `U^α f(x) = ∫ e^{-α t} E_x f(X_t) dt`. -/
theorem lintegral_mul_additivePotential_eq (hQ : IsTranslationFamily Q) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t) (hA : IsContinuousPathAdditiveFunctional Q A)
    (hν : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A Set.univ < ∞) {α : ℝ≥0} (hα : 0 < α) (f : E →ᵇ ℝ≥0) :
    ∫⁻ x, f x * additivePotential Q A α x ∂μ =
      ∫⁻ y, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q y ∂lebesgueNNReal
        ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A := by
  have := hQ.isMarkovKernel
  obtain ⟨R, hR⟩ := exists_isRegularVersion hA
  obtain ⟨C, hC⟩ := exists_lintegral_exp_mul_transition_le hQ hα f
  have hfm : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hlim := hR.tendsto_riemann hQ hA hν (continuous_lintegral_exp_mul_transition hQ hα f) hC
  simp only [hR.lintegral_potential_mul hQ hsym hA α _ hfm] at hlim
  have hone (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) * ((1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div_cancel (by positivity), ENNReal.coe_one]
  have hbd (n : ℕ) (ω : ContinuousPath E) := by
    have := sFinite_pathMeasure fun t ↦ R t ω
    exact lintegral_expDiscount_mul_Ioc (pathMeasure fun t ↦ R t ω) α (1 / ((n + 1 : ℕ) : ℝ≥0))
  refine le_antisymm ?_ ?_
  · have h1 : Tendsto (fun n : ℕ ↦ ∫⁻ x, f x * ∫⁻ ω, ∫⁻ t in Set.Ici (1 / ((n + 1 : ℕ) : ℝ≥0)), expDiscount α t
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ) atTop (𝓝 (∫⁻ x, f x * additivePotential Q A α x ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n ↦ (hfm.mul (hR.measurable_setLIntegral_expDiscount α measurableSet_Ici).lintegral_kernel).aemeasurable)
        (.of_forall fun x m n hmn ↦ mul_le_mul_right ((hR.tendsto_lintegral_Ici α x).1 hmn) _) (.of_forall fun x ↦ ?_)
      exact ENNReal.Tendsto.const_mul (hR.tendsto_lintegral_Ici α x).2 (Or.inr ENNReal.coe_ne_top)
    refine le_of_tendsto_of_tendsto' h1 hlim fun n ↦ ?_
    rw [← one_mul (∫⁻ x, _ ∂μ), ← hone n, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul_right (lintegral_mono fun ω ↦ (hbd n ω).1) _
  · have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (α * (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0))) *
        ∫⁻ x, f x * additivePotential Q A α x ∂μ) atTop (𝓝 (1 * ∫⁻ x, f x * additivePotential Q A α x ∂μ)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
      have h2 : Continuous fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (α * s)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := (h2.tendsto 0).comp tendsto_one_div_succ
      simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h3
      exact h3
    rw [one_mul] at h1
    refine le_of_tendsto_of_tendsto' hlim h1 fun n ↦ ?_
    refine (mul_le_mul_right (lintegral_mono fun x ↦ mul_le_mul_right (lintegral_mono fun ω ↦ (hbd n ω).2) _) _).trans_eq ?_
    have h4 (x : E) : (f x : ℝ≥0∞) * ∫⁻ ω, (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) *
        (ENNReal.ofReal (Real.exp (α * (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0))) *
          ∫⁻ r, expDiscount α r ∂pathMeasure (fun t ↦ R t ω)) ∂Q x =
        (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) * (ENNReal.ofReal (Real.exp (α * (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0))) *
          (f x * additivePotential Q A α x)) := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hR.additivePotential_eq]
      ring
    simp only [h4]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hone n, one_mul]

/-- [kallenberg2021], in the proof of Theorem 29.21: the integral of the `α`-potential of `A` for
the invariant measure is `ν_A 1 / α`, for `α > 0`, if the Revuz measure `ν_A` is finite. -/
theorem lintegral_additivePotential_eq (hQ : IsTranslationFamily Q) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t) (hA : IsContinuousPathAdditiveFunctional Q A)
    (hν : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A Set.univ < ∞) {α : ℝ≥0} (hα : 0 < α) :
    ∫⁻ x, additivePotential Q A α x ∂μ = revuzMeasure μ Q (fun t ω ↦ ω.1 t) A Set.univ / α := by
  have := hQ.isMarkovKernel
  have h := lintegral_mul_additivePotential_eq hQ hsym hA hν hα (BoundedContinuousFunction.const E 1)
  simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one, one_mul, lintegral_const, measure_univ, mul_one,
    lintegral_exp_neg_mul_lebesgueNNReal hα] at h
  rw [h, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

/-- [kallenberg2021], in the proof of Theorem 29.21: if the Revuz measure of `A` is finite, the
`α`-potential of `A` is finite almost everywhere for the invariant measure, for `α > 0`. -/
theorem ae_additivePotential_lt_top (hQ : IsTranslationFamily Q) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t) (hA : IsContinuousPathAdditiveFunctional Q A)
    (hν : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A Set.univ < ∞) {α : ℝ≥0} (hα : 0 < α) :
    ∀ᵐ x ∂μ, additivePotential Q A α x < ∞ := by
  refine ae_lt_top (measurable_additivePotential hA α) ?_
  rw [lintegral_additivePotential_eq hQ hsym hA hν hα]
  exact ENNReal.div_ne_top hν.ne (by exact_mod_cast hα.ne')

/-! ### From almost every state to every state -/

/-- The mean of the discounted integral of `A` after the time `h` is given by the potential at the
state `X_h`: `e^{-α h} E_x U_A^α(X_h) = E_x ∫_{(h, ∞)} e^{-α s} dA_s`, for `α ≥ 0`. -/
theorem exp_mul_lintegral_additivePotential_eq (hQ : IsTranslationFamily Q) (hA : IsContinuousPathAdditiveFunctional Q A) (α h : ℝ≥0)
    (x : E) :
    ENNReal.ofReal (Real.exp (-(α * h))) * ∫⁻ ω, additivePotential Q A α (ω.1 h) ∂Q x =
      ∫⁻ ω, ∫⁻ s in Set.Ioi h, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure (fun s ↦ A s ω) ∂Q x := by
  have hζ : IsTerminalTime (Filtration.pathRightCont (S := E) Continuous) ContinuousPath.shift fun _ ↦ ⊤ := by
    refine ⟨fun t ↦ ?_, fun t ω _ ↦ rfl⟩
    have h1 : {ω : ContinuousPath E | (⊤ : WithTop ℝ≥0) ≤ t} = ∅ := Set.eq_empty_of_forall_notMem fun _ hω ↦
      not_lt_of_ge (show (⊤ : WithTop ℝ≥0) ≤ t from hω) (WithTop.coe_lt_top t)
    rw [h1]
    exact @MeasurableSet.empty _ (Filtration.pathRightCont (S := E) Continuous t)
  have h1 := setLIntegral_tail_eq_setLIntegral_additivePotential hQ.isMarkovFamily hζ hA α x h MeasurableSet.univ
  have h2 : Set.univ ∩ {ω : ContinuousPath E | (h : WithTop ℝ≥0) < ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ ⟨trivial, WithTop.coe_lt_top h⟩
  rw [h2, Measure.restrict_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  exact h1.symm

/-- The `α`-potential of a continuous additive functional is `α`-excessive:
`e^{-α h} E_x U_A^α(X_h)` tends to `U_A^α(x)` as `h → 0`, at every state `x`, for `α ≥ 0`. The
values may be infinite. -/
theorem tendsto_exp_mul_lintegral_additivePotential (hQ : IsTranslationFamily Q) (hA : IsContinuousPathAdditiveFunctional Q A) (α : ℝ≥0)
    (x : E) :
    Tendsto (fun h : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(α * h))) * ∫⁻ ω, additivePotential Q A α (ω.1 h) ∂Q x) (𝓝 0)
      (𝓝 (additivePotential Q A α x)) := by
  obtain ⟨R, hR⟩ := exists_isRegularVersion hA
  have h1 (h : ℝ≥0) : ENNReal.ofReal (Real.exp (-(α * h))) * ∫⁻ ω, additivePotential Q A α (ω.1 h) ∂Q x =
      ∫⁻ ω, ∫⁻ s in Set.Ioi h, expDiscount α s ∂pathMeasure (fun s ↦ R s ω) ∂Q x := by
    rw [exp_mul_lintegral_additivePotential_eq hQ hA α h x]
    refine lintegral_congr_ae ?_
    filter_upwards [hR.ae_eq x] with ω hω
    rw [hω]
    rfl
  simp only [h1]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun h ↦ lt_of_le_of_lt ?_ hc⟩
  · obtain ⟨n, hn⟩ := ((hR.tendsto_lintegral_Ici α x).2.eventually_const_lt hc).exists
    have hpos : (0 : ℝ≥0) < 1 / ((n + 1 : ℕ) : ℝ≥0) := by positivity
    filter_upwards [Iio_mem_nhds hpos] with h hh
    exact hn.trans_le (lintegral_mono fun ω ↦ lintegral_mono_set (Set.Ici_subset_Ioi.2 hh))
  · rw [hR.additivePotential_eq]
    exact lintegral_mono fun ω ↦ setLIntegral_le_lintegral _ _

/-- [kallenberg2021], in the proof of Theorem 29.21: if the laws of the positions at positive times
are absolutely continuous for `μ`, and `V` is a function with `e^{-α h} E_x V(X_h) → V(x)` at every
state `x`, along some sequence `h` of positive times with limit `0`, then `U_A^α = V` almost
everywhere for `μ` implies `U_A^α = V` everywhere. Here `α ≥ 0`, and the Revuz measure need not be
finite. -/
theorem additivePotential_eq_of_ae_eq (hQ : IsTranslationFamily Q) {μ : Measure E}
    (hac : ∀ (x : E) (h : ℝ≥0), 0 < h → (Q x).map (fun ω ↦ ω.1 h) ≪ μ) (hA : IsContinuousPathAdditiveFunctional Q A) (α : ℝ≥0)
    {V : E → ℝ≥0∞} {h : ℕ → ℝ≥0} (hpos : ∀ᶠ n in atTop, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (hV : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-(α * h n))) * ∫⁻ ω, V (ω.1 (h n)) ∂Q x) atTop (𝓝 (V x)))
    (hAV : ∀ᵐ x ∂μ, additivePotential Q A α x = V x) (x : E) : additivePotential Q A α x = V x := by
  refine tendsto_nhds_unique ((tendsto_exp_mul_lintegral_additivePotential hQ hA α x).comp hlim) ((hV x).congr' ?_)
  filter_upwards [hpos] with n hn
  simp only [Function.comp_apply]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map (measurable_continuousPath_eval (h n)).aemeasurable ((hac x (h n) hn).ae_le hAV)] with ω hω
  exact hω.symm

/-- [kallenberg2021], in the proof of Theorem 29.21: if the laws of the positions at positive times
are absolutely continuous for `μ`, two continuous additive functionals whose `α`-potentials are
equal almost everywhere for `μ` have equal `α`-potentials everywhere, for `α ≥ 0`. -/
theorem additivePotential_eq_additivePotential_of_ae_eq (hQ : IsTranslationFamily Q) {μ : Measure E}
    (hac : ∀ (x : E) (h : ℝ≥0), 0 < h → (Q x).map (fun ω ↦ ω.1 h) ≪ μ) {B : ℝ≥0 → ContinuousPath E → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) (hB : IsContinuousPathAdditiveFunctional Q B) (α : ℝ≥0)
    (hAB : ∀ᵐ x ∂μ, additivePotential Q A α x = additivePotential Q B α x) (x : E) :
    additivePotential Q A α x = additivePotential Q B α x :=
  additivePotential_eq_of_ae_eq hQ hac hA α (.of_forall fun n : ℕ ↦ show (0 : ℝ≥0) < 1 / ((n + 1 : ℕ) : ℝ≥0) by positivity)
    tendsto_one_div_succ (fun y ↦ (tendsto_exp_mul_lintegral_additivePotential hQ hB α y).comp tendsto_one_div_succ) hAB x

end Family

/-! ### Symmetry of the Brownian families -/

/-- The law of the position at the time `t` of the Brownian motion in `ℝ^d` starting at `0` is
symmetric. -/
theorem map_neg_eval_eq_of_isBrownianFamily {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q) (t : ℝ≥0) :
    (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t := by
  have hX : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 t := measurable_continuousPath_eval t
  rcases eq_or_ne t 0 with rfl | ht
  · refine Measure.map_congr ?_
    filter_upwards [(isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero 0] with ω hω
    rw [hω, neg_zero]
  · have h1 := map_eq_withDensity_brownianDensity_of_isBrownianVec (hQ 0) (pos_iff_ne_zero.2 ht)
    simp only [sub_zero] at h1
    have h2 : (Q 0).map (fun ω ↦ -(ω.1 t)) = ((Q 0).map fun ω ↦ ω.1 t).map Neg.neg := (Measure.map_map measurable_neg hX).symm
    rw [h2, h1]
    refine Measure.ext fun B hB ↦ ?_
    have hB' : MeasurableSet (Neg.neg ⁻¹' B) := measurable_neg hB
    have h3 : ∫⁻ y, (Neg.neg ⁻¹' B).indicator (brownianDensity d t) y = ∫⁻ y, B.indicator (brownianDensity d t) (-y) := by
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : -y ∈ B
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ Neg.neg ⁻¹' B from hy), brownianDensity_neg]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ Neg.neg ⁻¹' B from hy)]
    rw [Measure.map_apply measurable_neg hB, withDensity_apply _ hB', withDensity_apply _ hB, ← lintegral_indicator hB', h3,
      lintegral_neg_eq_self (B.indicator (brownianDensity d t)), lintegral_indicator hB]

/-- The law of the position at the time `t` of the Brownian motion in `ℝ` starting at `0` is
symmetric. -/
theorem map_neg_eval_eq_of_isRealBrownianFamily {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (t : ℝ≥0) :
    (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t := by
  have hX : Measurable fun ω : ContinuousPath ℝ ↦ ω.1 t := measurable_continuousPath_eval t
  have h1 := ((hQ 0).hasLaw_eval t).map_eq
  simp only [sub_zero] at h1
  have h2 : (Q 0).map (fun ω ↦ -(ω.1 t)) = ((Q 0).map fun ω ↦ ω.1 t).map fun y ↦ -y := (Measure.map_map measurable_neg hX).symm
  rw [h2, h1, gaussianReal_map_neg, neg_zero]

end Kallenberg.Internal.LocalTime
