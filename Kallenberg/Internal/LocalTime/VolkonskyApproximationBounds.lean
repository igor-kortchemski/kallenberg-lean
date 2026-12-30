/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.KilledSemigroupPotentials
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.DensityAdditiveFunctional
public import Kallenberg.Internal.Feller.ResolventEquation
public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Martingale.OptionalSampling

/-! # Auxiliary results: Volkonsky: the approximating densities and the L² maximum inequality

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

set_option linter.style.longFile 0

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The Volkonsky approximating density `g_h(x) = h⁻¹ (f(x) - e^{-αh} T_h f(x))`, as a nonnegative
function on `S ∪ {∞}`; it is meant for `h > 0` and a uniformly `α`-excessive `f`. -/
noncomputable def volkDensity (Q : Kernel (OnePoint S) (FellerPath S)) (f : OnePoint S → ℝ)
    (α h : ℝ≥0) (x : OnePoint S) : ℝ≥0 :=
  Real.toNNReal (((h : ℝ)⁻¹) * (f x - Real.exp (-(α * h)) *
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f x))

/-- The potential of the Volkonsky approximating density:
`h⁻¹ ∫_0^h e^{-α s} E_x f(X_s) ds`. -/
noncomputable def volkPot (Q : Kernel (OnePoint S) (FellerPath S)) (f : OnePoint S → ℝ)
    (α h : ℝ≥0) (x : OnePoint S) : ℝ :=
  ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, Real.exp (-(α * s)) *
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x
      ∂lebesgueNNReal

/-- The discounted integral functional of the approximating density:
`a^h_t = ∫_0^t e^{-α s} g_h(X_s) ds`. -/
noncomputable def volkProcess (Q : Kernel (OnePoint S) (FellerPath S)) (f : OnePoint S → ℝ)
    (α h : ℝ≥0) (t : ℝ≥0) (ω : FellerPath S) : ℝ :=
  ∫ s in Set.Iic t, Real.exp (-(α * s)) *
    (volkDensity Q f α h (ω.1 s) : ℝ) ∂lebesgueNNReal

/-- The terminal value `a^h_∞ = ∫_0^∞ e^{-α s} g_h(X_s) ds` of the discounted integral
functional of the approximating density. -/
noncomputable def volkProcessInfty (Q : Kernel (OnePoint S) (FellerPath S)) (f : OnePoint S → ℝ)
    (α h : ℝ≥0) (ω : FellerPath S) : ℝ :=
  ∫ s : ℝ≥0, Real.exp (-(α * s)) * (volkDensity Q f α h (ω.1 s) : ℝ) ∂lebesgueNNReal

/-- The potential `U^α g(x) = ∫_0^∞ e^{-α s} E_x g(X_s) ds` of a bounded measurable function `g`
vanishing at `∞`. -/
noncomputable def fellerPotential (Q : Kernel (OnePoint S) (FellerPath S)) (α : ℝ≥0)
    (g : OnePoint S → ℝ) (x : OnePoint S) : ℝ :=
  ∫ s : ℝ≥0, Real.exp (-(α * s)) * ∫ ω, g (ω.1 s) ∂Q x ∂lebesgueNNReal

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A nonnegative upper bound on the absolute value of a function is nonnegative. -/
private lemma nonneg_of_abs_bound' {g : OnePoint S → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) : 0 ≤ C :=
  le_trans (abs_nonneg (g OnePoint.infty)) (hC OnePoint.infty)

/-- The exponential weight `e^{-α t}` is integrable on `ℝ≥0` for `α > 0`. -/
private lemma integrable_exp_neg_mul' {α : ℝ≥0} (hα : 0 < α) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) lebesgueNNReal := by
  have hlam : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h := Kallenberg.Internal.Feller.integrable_exp_weight (lam := (α : ℝ)) hlam
  refine h.congr ?_
  filter_upwards with t
  congr 1
  ring

/-- The integral of the exponential weight on `ℝ≥0` is `α⁻¹`. -/
private lemma integral_exp_neg_mul' {α : ℝ≥0} (hα : 0 < α) :
    (∫ t : ℝ≥0, Real.exp (-(α * t)) ∂lebesgueNNReal) = (α : ℝ)⁻¹ := by
  have hlam : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h := Kallenberg.Internal.Feller.integral_exp_weight (lam := (α : ℝ)) hlam
  rw [← h]
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- A nonnegative function has nonnegative expectation. -/
private lemma evalIntegral_nonneg' {g : OnePoint S → ℝ} (hg : ∀ y, 0 ≤ g y)
    (t : ℝ≥0) (x : OnePoint S) :
    0 ≤ ∫ ω : FellerPath S, g (ω.1 t) ∂Q x :=
  integral_nonneg fun ω ↦ hg (ω.1 t)

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A bound on the absolute value of a function bounds its expectation under the canonical law. -/
private lemma abs_evalIntegral_le' (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ} {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) (t : ℝ≥0) (x : OnePoint S) :
    |∫ ω : FellerPath S, g (ω.1 t) ∂Q x| ≤ C := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  calc
    |∫ ω : FellerPath S, g (ω.1 t) ∂Q x| = ‖∫ ω : FellerPath S, g (ω.1 t) ∂Q x‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ C * (Q x).real Set.univ := by
        refine norm_integral_le_of_norm_le_const ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hg (ω.1 t)
    _ = C := by simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- `killedTransition` is bounded by a bound on `|g|`. -/
private lemma abs_killedTransition_le (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ} {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) (t : ℝ≥0) (x : OnePoint S) :
    |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t g x| ≤ C := by
  have hC0 : 0 ≤ C := nonneg_of_abs_bound' hg
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  rw [killedTransition]
  calc
    |∫ ω in {ω | (t : WithTop ℝ≥0) < terminalTime ω.1}, g (ω.1 t) ∂Q x| =
        ‖∫ ω in {ω | (t : WithTop ℝ≥0) < terminalTime ω.1}, g (ω.1 t) ∂Q x‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ C * ((Q x).restrict {ω | (t : WithTop ℝ≥0) < terminalTime ω.1}).real Set.univ := by
        refine norm_integral_le_of_norm_le_const ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hg (ω.1 t)
    _ ≤ C * (Q x).real Set.univ := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        rw [Measure.real, Measure.real]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        rw [Measure.restrict_apply_univ]
        exact measure_mono (Set.subset_univ _)
    _ = C := by simp

/-- For `t > 0`, the killed transition at `∞` vanishes, since the process started at `∞` is
already in the cemetery. -/
private lemma killedTransition_infty_eq_zero (hQ : IsFellerFamily T Q) (g : OnePoint S → ℝ)
    (t : ℝ≥0) :
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t g OnePoint.infty = 0 := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hmap := Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ OnePoint.infty t
  have hne : Q OnePoint.infty {ω : FellerPath S | ω.1 t ≠ OnePoint.infty} = 0 := by
    have hmeas : MeasurableSet ({OnePoint.infty} : Set (OnePoint S))ᶜ :=
      (measurableSet_singleton _).compl
    have hpre : (fun y : FellerPath S ↦ y.1 t) ⁻¹' ({OnePoint.infty} : Set (OnePoint S))ᶜ =
        {ω : FellerPath S | ω.1 t ≠ OnePoint.infty} := rfl
    rw [← hpre, ← Measure.map_apply (Kallenberg.Internal.Feller.measurable_fellerPath_eval t) hmeas,
      hmap, hμ.absorbing_infty t]
    simp
  have hsub : {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} ⊆
      {ω : FellerPath S | ω.1 t ≠ OnePoint.infty} := by
    intro ω hω heq
    exact (not_lt_of_ge ((Kallenberg.eq_infty_iff_terminalTime_le ω t).1.1 heq)) hω
  have hnull : Q OnePoint.infty {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} = 0 :=
    measure_mono_null hsub hne
  rw [killedTransition, Measure.restrict_eq_zero.2 hnull]
  simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A uniformly `α`-excessive function is nonnegative. -/
theorem isUniformlyExcessive_nonneg (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (x : OnePoint S) :
    0 ≤ f x := by
  have _ := hQ
  have hlim1 : Tendsto (fun t : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t f x)
      (𝓝[>] 0) (𝓝 (f x)) :=
    hf.tendstoUniformly.tendsto_at x
  have hc : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) := by fun_prop
  have hlim2 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) (𝓝 0)
        (𝓝 (Real.exp (-(α * (0 : ℝ≥0))))) := hc.tendsto 0
    simp at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ≥0 ↦
      Real.exp (-(α * t)) * killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
        (fun ω ↦ terminalTime ω.1) t f x)
      (𝓝[>] 0) (𝓝 (f x)) := by
    simpa using hlim2.mul hlim1
  exact ge_of_tendsto hlim (Eventually.of_forall fun t ↦ hf.nonneg t x)

/-- A uniformly `α`-excessive function vanishes at the cemetery point `∞`. -/
theorem isUniformlyExcessive_infty_eq_zero (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) :
    f OnePoint.infty = 0 := by
  have hlim : Tendsto (fun t : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t f OnePoint.infty)
      (𝓝[>] 0) (𝓝 (f OnePoint.infty)) :=
    hf.tendstoUniformly.tendsto_at OnePoint.infty
  have hzero : Tendsto (fun t : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t f OnePoint.infty)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ≥0))] with t _ht
    exact (killedTransition_infty_eq_zero hQ f t).symm
  exact tendsto_nhds_unique hlim hzero

omit [SecondCountableTopology S] in
/-- Measurability in the initial state of the killed transition of a measurable function. -/
private lemma measurable_killedTransition {g : OnePoint S → ℝ} (hg : Measurable g) (t : ℝ≥0) :
    Measurable fun x : OnePoint S ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t g x := by
  have hset : MeasurableSet {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} := by
    have hpre : (fun y : FellerPath S ↦ y.1 t) ⁻¹' ({OnePoint.infty} : Set (OnePoint S))ᶜ =
        {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_not_ge fun hle ↦ hne ((Kallenberg.eq_infty_iff_terminalTime_le ω t).1.2 hle),
        fun hlt hEq ↦ (not_le_of_gt hlt) ((Kallenberg.eq_infty_iff_terminalTime_le ω t).1.1 hEq)⟩
    rw [← hpre]
    exact (Kallenberg.Internal.Feller.measurable_fellerPath_eval t) (measurableSet_singleton _).compl
  have hind : StronglyMeasurable (fun ω : FellerPath S ↦
      {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1}.indicator
        (fun ω : FellerPath S ↦ g (ω.1 t)) ω) :=
    (hg.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval t)).stronglyMeasurable.indicator hset
  have hI : StronglyMeasurable (fun x : OnePoint S ↦
      ∫ ω : FellerPath S,
        {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1}.indicator
          (fun ω : FellerPath S ↦ g (ω.1 t)) ω ∂Q x) :=
    StronglyMeasurable.integral_kernel (κ := Q) hind
  convert hI.measurable using 1
  funext x
  rw [killedTransition, ← integral_indicator hset]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The real value of the Volkonsky density for `h > 0` is the real quotient defining it. -/
lemma volkDensity_coe (_hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (x : OnePoint S) :
    (volkDensity Q f α h x : ℝ) =
      ((h : ℝ)⁻¹) * (f x - Real.exp (-(α * h)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f x) := by
  unfold volkDensity
  exact Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hf.le h x)))

omit [SecondCountableTopology S] in
/-- The Volkonsky density is measurable. -/
theorem volkDensity_measurable (_hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (h : ℝ≥0) :
    Measurable (volkDensity Q f α h) := by
  have hmeas := measurable_killedTransition (Q := Q) hf.measurable h
  have hreal : Measurable (fun x : OnePoint S ↦ ((h : ℝ)⁻¹) * (f x - Real.exp (-(α * h)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f x)) := by
    exact measurable_const.mul (hf.measurable.sub (measurable_const.mul hmeas))
  exact hreal.real_toNNReal

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For `h > 0`, the Volkonsky density is bounded by `h⁻¹ K` when `|f| ≤ K`. -/
lemma volkDensity_le (_hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) {h : ℝ≥0} (hh : 0 < h)
    (x : OnePoint S) :
    (volkDensity Q f α h x : ℝ) ≤ ((h : ℝ)⁻¹) * K := by
  have hcoe : (volkDensity Q f α h x : ℝ) = ((h : ℝ)⁻¹) *
      (f x - Real.exp (-(α * h)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f x) := by
    unfold volkDensity
    exact Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hf.le h x)))
  rw [hcoe]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
  exact (sub_le_self _ (hf.nonneg h x)).trans (abs_le.mp (hK x)).2

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The Volkonsky density is bounded in the initial state. -/
theorem volkDensity_exists_le (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) :
    ∃ C : ℝ≥0, ∀ x : OnePoint S, volkDensity Q f α h x ≤ C := by
  obtain ⟨K, hK⟩ := hf.exists_le
  refine ⟨Real.toNNReal (((h : ℝ)⁻¹) * K), fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  calc (volkDensity Q f α h x : ℝ) ≤ ((h : ℝ)⁻¹) * K := volkDensity_le hQ hf hK hh x
    _ = (Real.toNNReal (((h : ℝ)⁻¹) * K) : ℝ) :=
        (Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hh.le) (nonneg_of_abs_bound' hK))).symm

/-- The Volkonsky density vanishes at the cemetery point `∞`. -/
theorem volkDensity_infty (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (h : ℝ≥0) :
    volkDensity Q f α h OnePoint.infty = 0 := by
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  unfold volkDensity
  rw [killedTransition_infty_eq_zero hQ f h, hf0]
  simp

/-- The expectation `E_x g(X_t) = ∫ g(x_t) dP_x` of a function on the state space at a fixed time.
-/
private noncomputable def evalIntegral (Q : Kernel (OnePoint S) (FellerPath S)) (g : OnePoint S → ℝ)
    (t : ℝ≥0) (x : OnePoint S) : ℝ :=
  ∫ ω : FellerPath S, g (ω.1 t) ∂Q x

/-- Joint measurability of `(x, t) ↦ E_x g(X_t)` for measurable `g`. -/
private lemma measurable_evalIntegral_pair (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ}
    (hg : Measurable g) :
    Measurable (fun p : OnePoint S × ℝ≥0 ↦ evalIntegral Q g p.2 p.1) := by
  let κ : Kernel (OnePoint S × ℝ≥0) (FellerPath S) := Q.comap Prod.fst measurable_fst
  have hEval : Measurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ q.2.1 q.1.2) := by
    have h1 : Measurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ ((q.1).2, q.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact Kallenberg.measurable_eval_and_fellerShift.1.comp h1
  have hF : StronglyMeasurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ g (q.2.1 q.1.2)) :=
    (hg.comp hEval).stronglyMeasurable
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hI : StronglyMeasurable (fun p : OnePoint S × ℝ≥0 ↦
      ∫ ω : FellerPath S, g (ω.1 p.2) ∂κ p) :=
    StronglyMeasurable.integral_kernel_prod_right (κ := κ) hF
  simpa [κ, evalIntegral] using hI.measurable

/-- The Markov property at a deterministic time for the canonical Feller laws. -/
private lemma evalIntegral_add' (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ}
    (hg : Measurable g) (hb : ∃ C, ∀ x, |g x| ≤ C)
    (h t : ℝ≥0) (x : OnePoint S) :
    evalIntegral Q g (h + t) x = ∫ ω : FellerPath S, evalIntegral Q g t (ω.1 h) ∂Q x := by
  rcases hb with ⟨C, hgC⟩
  obtain ⟨hP, -, hX⟩ := Kallenberg.Internal.Feller.isFellerProcess_canonical hQ (Measure.dirac x)
  rw [Measure.dirac_bind Q.measurable] at hP hX
  have : IsProbabilityMeasure (Q x) := hP
  obtain ⟨μ', hμ', hk⟩ := hX.exists_kernels
  have hst : h ≤ h + t := le_add_right le_rfl
  have hcond := Kallenberg.Internal.Feller.condExp_comp_ae_eq (P := Q x) hk hst hg ⟨C, hgC⟩
  have hsub : (h + t) - h = t := add_tsub_cancel_left h t
  rw [hsub] at hcond
  have hcond' : (Q x)[fun ω : FellerPath S ↦ g (ω.1 (h + t)) | fellerFiltration S h] =ᵐ[Q x]
      fun ω ↦ ∫ y, g y ∂μ' t (ω.1 h) := by
    simpa only [Function.comp_def] using hcond
  have hInt := integral_condExp (μ := Q x) (m := fellerFiltration S h)
    (f := fun ω : FellerPath S ↦ g (ω.1 (h + t))) ((fellerFiltration S).le h)
  calc
    evalIntegral Q g (h + t) x
        = ∫ ω : FellerPath S, g (ω.1 (h + t)) ∂Q x := rfl
    _ = ∫ ω, (Q x)[fun ω : FellerPath S ↦ g (ω.1 (h + t)) | fellerFiltration S h] ω ∂Q x := by
        rw [hInt]
    _ = ∫ ω, ∫ y, g y ∂μ' t (ω.1 h) ∂Q x := by
        refine integral_congr_ae ?_
        filter_upwards [hcond'] with ω hω
        exact hω
    _ = ∫ ω, evalIntegral Q g t (ω.1 h) ∂Q x := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [evalIntegral]
        rw [← Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ' (ω.1 h) t]
        exact integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
          hg.aestronglyMeasurable

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A bounded measurable function is integrable under a canonical law. -/
private lemma integrable_of_bound (hQ : IsFellerFamily T Q) {g : FellerPath S → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) (x : OnePoint S) :
    Integrable g (Q x) := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

/-- Integrability of `s ↦ e^{-α s} g s` for a bounded measurable `g` and `α > 0`. -/
private lemma integrable_exp_mul_of_bound {g : ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) {α : ℝ≥0} (hα : 0 < α) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * g s) lebesgueNNReal := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (g 0)) (hC 0)
  have hExp := integrable_exp_neg_mul' hα
  have hmeas : Measurable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * g s) := by
    have hexp : Measurable (fun s : ℝ≥0 ↦ Real.exp (-(α * s))) := by fun_prop
    exact hexp.mul hg
  refine (hExp.const_mul C).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(α * s)) * |g s| ≤ Real.exp (-(α * s)) * C :=
        mul_le_mul_of_nonneg_left (hC s) (Real.exp_pos _).le
    _ = C * Real.exp (-(α * s)) := mul_comm _ _

/-- Markov property at a deterministic time: `E_x T_h g(X_s) = E_x g(X_{s+h})` for a bounded
measurable `g` vanishing at `∞`. -/
theorem killedTransition_eval_shift (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ}
    (hg : Measurable g) (hb : ∃ C, ∀ x, |g x| ≤ C) (h0 : g OnePoint.infty = 0)
    (s h : ℝ≥0) (x : OnePoint S) :
    ∫ ω : FellerPath S,
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
          g (ω.1 s) ∂Q x =
      ∫ ω : FellerPath S, g (ω.1 (s + h)) ∂Q x := by
  calc
    ∫ ω : FellerPath S,
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
          g (ω.1 s) ∂Q x
        = ∫ ω : FellerPath S, evalIntegral Q g h (ω.1 s) ∂Q x := by
          refine integral_congr_ae ?_
          filter_upwards with ω
          exact killedTransition_eq_integral_eval (Q := Q) h0 h (ω.1 s)
    _ = evalIntegral Q g (s + h) x := (evalIntegral_add' hQ hg hb s h x).symm
    _ = ∫ ω : FellerPath S, g (ω.1 (s + h)) ∂Q x := rfl

/-- The expectation of the Volkonsky density at time `s`:
`e^{-α s} E_x g_h(X_s) = h⁻¹ (u_x(s) - u_x(s+h))` with `u_x(t) = e^{-α t} E_x f(X_t)`. -/
lemma evalIntegral_volkDensity (hQ : IsFellerFamily T Q) {α h : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (hh : 0 < h) (s : ℝ≥0) (x : OnePoint S) :
    Real.exp (-(α * s)) * ∫ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ) ∂Q x =
      ((h : ℝ)⁻¹) * (Real.exp (-(α * s)) * ∫ ω : FellerPath S, f (ω.1 s) ∂Q x -
        Real.exp (-(α * (s + h))) * ∫ ω : FellerPath S, f (ω.1 (s + h)) ∂Q x) := by
  obtain ⟨K, hK⟩ := hf.exists_le
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  have hTmeas : Measurable fun y : OnePoint S ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f y :=
    measurable_killedTransition (Q := Q) hf.measurable h
  have hTint : Integrable (fun ω : FellerPath S ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h f (ω.1 s)) (Q x) := by
    refine integrable_of_bound (C := K) hQ (hTmeas.comp
      (Kallenberg.Internal.Feller.measurable_fellerPath_eval s)) ?_ x
    intro ω
    exact abs_killedTransition_le hQ hK h (ω.1 s)
  have hfint : Integrable (fun ω : FellerPath S ↦ f (ω.1 s)) (Q x) := by
    refine integrable_of_bound (C := K) hQ
      (hf.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s)) ?_ x
    intro ω
    exact hK (ω.1 s)
  have hE :
      ∫ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ) ∂Q x =
        ((h : ℝ)⁻¹) * (∫ ω : FellerPath S, f (ω.1 s) ∂Q x -
          Real.exp (-(α * h)) * ∫ ω : FellerPath S, f (ω.1 (s + h)) ∂Q x) := by
    calc
      ∫ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ) ∂Q x
          = ∫ ω : FellerPath S, ((h : ℝ)⁻¹) *
              (f (ω.1 s) - Real.exp (-(α * h)) *
                killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                  (fun ω ↦ terminalTime ω.1) h f (ω.1 s)) ∂Q x := by
            refine integral_congr_ae ?_
            filter_upwards with ω
            exact volkDensity_coe hQ hf hh (ω.1 s)
      _ = ((h : ℝ)⁻¹) * ∫ ω : FellerPath S,
              (f (ω.1 s) - Real.exp (-(α * h)) *
                killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                  (fun ω ↦ terminalTime ω.1) h f (ω.1 s)) ∂Q x := by
            rw [integral_const_mul]
      _ = ((h : ℝ)⁻¹) * (∫ ω : FellerPath S, f (ω.1 s) ∂Q x -
              ∫ ω : FellerPath S, Real.exp (-(α * h)) *
                killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                  (fun ω ↦ terminalTime ω.1) h f (ω.1 s) ∂Q x) := by
            rw [integral_sub hfint (hTint.const_mul _)]
      _ = ((h : ℝ)⁻¹) * (∫ ω : FellerPath S, f (ω.1 s) ∂Q x -
              Real.exp (-(α * h)) * ∫ ω : FellerPath S,
                killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                  (fun ω ↦ terminalTime ω.1) h f (ω.1 s) ∂Q x) := by
            rw [integral_const_mul]
      _ = ((h : ℝ)⁻¹) * (∫ ω : FellerPath S, f (ω.1 s) ∂Q x -
              Real.exp (-(α * h)) * ∫ ω : FellerPath S, f (ω.1 (s + h)) ∂Q x) := by
            rw [killedTransition_eval_shift hQ hf.measurable hf.exists_le hf0 s h x]
  rw [hE]
  have hexp : Real.exp (-((α : ℝ) * ((s : ℝ) + (h : ℝ)))) =
      Real.exp (-((α : ℝ) * (s : ℝ))) * Real.exp (-((α : ℝ) * (h : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- The potential of the Volkonsky density equals `volkPot`. -/
theorem fellerPotential_volkDensity_eq_volkPot (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (x : OnePoint S) :
    fellerPotential Q α (fun y ↦ (volkDensity Q f α h y : ℝ)) x = volkPot Q f α h x := by
  obtain ⟨K, hK⟩ := hf.exists_le
  have hK0 : 0 ≤ K := nonneg_of_abs_bound' hK
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  let e : ℝ≥0 → ℝ := fun s ↦ ∫ ω : FellerPath S, f (ω.1 s) ∂Q x
  let u : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(α * s)) * e s
  have he_meas : Measurable e := by
    have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hf.measurable
    have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
    exact hV.comp hpair
  have he_bound : ∀ s : ℝ≥0, |e s| ≤ K := fun s ↦ abs_evalIntegral_le' hQ hK s x
  have hu_meas : Measurable u := by
    have hexp : Measurable fun s : ℝ≥0 ↦ Real.exp (-(α * s)) := by fun_prop
    exact hexp.mul he_meas
  have hu_int : Integrable u lebesgueNNReal := integrable_exp_mul_of_bound he_meas he_bound hα
  have hu_bound : ∀ s : ℝ≥0, |u s| ≤ K := by
    intro s
    dsimp only [u]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE := he_bound s
    have hexp_le : Real.exp (-(α * s)) ≤ 1 := by
      have hle : Real.exp (-(α * s)) ≤ Real.exp 0 := by
        refine Real.exp_le_exp.mpr ?_
        have : (0 : ℝ) ≤ (α : ℝ) * (s : ℝ) := by positivity
        linarith
      simpa using hle
    calc Real.exp (-(α * s)) * |e s| ≤ 1 * K := by
          refine mul_le_mul hexp_le hE (abs_nonneg _) (by norm_num)
      _ = K := one_mul K
  have hev (s : ℝ≥0) :
      Real.exp (-(α * s)) * ∫ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ) ∂Q x =
        ((h : ℝ)⁻¹) * (u s - u (s + h)) := by
    rw [evalIntegral_volkDensity hQ hf hh s x]
    dsimp only [u, e]
    rw [show ((s + h : ℝ≥0) : ℝ) = (s : ℝ) + (h : ℝ) by simp [NNReal.coe_add]]
  -- Rewrite the potential as an integral of `u s - u (s + h)`.
  have hpot :
      fellerPotential Q α (fun y ↦ (volkDensity Q f α h y : ℝ)) x =
        ((h : ℝ)⁻¹) * ∫ s : ℝ≥0, (u s - u (s + h)) ∂lebesgueNNReal := by
    unfold fellerPotential
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    exact hev s
  -- Integrability of the shifted function.
  have he_shift_meas : Measurable fun s : ℝ≥0 ↦ e (s + h) := by
    have hcont : Measurable fun s : ℝ≥0 ↦ s + h := measurable_id.add_const h
    exact he_meas.comp hcont
  have he_shift_bound : ∀ s : ℝ≥0, |e (s + h)| ≤ K := fun s ↦ he_bound (s + h)
  have hus_int : Integrable (fun s : ℝ≥0 ↦ u (s + h)) lebesgueNNReal := by
    have hbase : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * e (s + h)) lebesgueNNReal :=
      integrable_exp_mul_of_bound he_shift_meas he_shift_bound hα
    refine (hbase.const_mul (Real.exp (-(α * h)))).congr ?_
    filter_upwards with s
    dsimp only [u]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    rw [NNReal.coe_add]
    ring
  -- Translation of the integral.
  have htranslate :
      ∫ s : ℝ≥0, u (s + h) ∂lebesgueNNReal =
        ∫ r : ℝ≥0, (Set.Ici h).indicator u r ∂lebesgueNNReal := by
    let g : ℝ → ℝ := fun r ↦ Real.exp (-(α * (r.toNNReal))) *
      ∫ ω : FellerPath S, f (ω.1 (r.toNNReal)) ∂Q x
    have h1 : (∫ s : ℝ≥0, u (s + h) ∂lebesgueNNReal) =
        ∫ s : ℝ≥0, g ((h : ℝ) + (s : ℝ)) ∂lebesgueNNReal := by
      apply integral_congr_ae
      filter_upwards with s
      dsimp only [u, e, g]
      have hadd : ((h : ℝ) + (s : ℝ)) = ((s + h : ℝ≥0) : ℝ) := by
        push_cast
        ring
      rw [hadd]
      simp only [Real.toNNReal_coe]
    calc
      ∫ s : ℝ≥0, u (s + h) ∂lebesgueNNReal
          = ∫ s : ℝ≥0, g ((h : ℝ) + (s : ℝ)) ∂lebesgueNNReal := h1
      _ = ∫ r in Set.Ici (h : ℝ), g r := Kallenberg.Internal.Feller.integral_add_lebesgueNNReal g h
      _ = ∫ r : ℝ≥0, (Set.Ici h).indicator (fun r : ℝ≥0 ↦ g r) r ∂lebesgueNNReal :=
          Kallenberg.Internal.Feller.setIntegral_Ici_eq_indicator_lebesgueNNReal g h
      _ = ∫ r : ℝ≥0, (Set.Ici h).indicator u r ∂lebesgueNNReal := by
          apply integral_congr_ae
          filter_upwards with r
          by_cases hr : r ∈ Set.Ici h
          · simp only [Set.indicator_of_mem hr]
            dsimp only [g, u, e]
            simp only [Real.toNNReal_coe]
          · simp only [Set.indicator_of_notMem hr]
  have hsplit :
      ∫ r : ℝ≥0, (Set.Ici h).indicator u r ∂lebesgueNNReal =
        ∫ r : ℝ≥0, u r ∂lebesgueNNReal - ∫ r in Set.Iio h, u r ∂lebesgueNNReal := by
    rw [integral_indicator measurableSet_Ici]
    have hIci : (Set.Iio h : Set ℝ≥0)ᶜ = Set.Ici h := by ext r; simp
    rw [← hIci, setIntegral_compl measurableSet_Iio hu_int]
  have hIio_eq_Ioc : ∫ r in Set.Iio h, u r ∂lebesgueNNReal =
      ∫ r in Set.Ioc 0 h, u r ∂lebesgueNNReal := by
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
      intro r hr
      rcases hr with ⟨hrIio, hrnot⟩
      have hlt : r < h := hrIio
      by_contra hr0
      exact hrnot ⟨pos_iff_ne_zero.mpr hr0, le_of_lt hlt⟩
    · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton h)
      intro r hr
      rcases hr with ⟨hrIoc, hrnot⟩
      have hnotlt : ¬ r < h := hrnot
      exact le_antisymm hrIoc.2 (le_of_not_gt hnotlt)
  -- Assemble.
  rw [hpot]
  have hsub_int : ∫ s : ℝ≥0, (u s - u (s + h)) ∂lebesgueNNReal =
      ∫ r in Set.Iio h, u r ∂lebesgueNNReal := by
    rw [integral_sub hu_int hus_int, htranslate, hsplit]
    ring
  rw [hsub_int, hIio_eq_Ioc]
  unfold volkPot
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  dsimp only [u, e]
  rw [killedTransition_eq_integral_eval (Q := Q) hf0 r x]

/-- Measurability in time of the discounted killed transition at a fixed initial state. -/
private lemma measurable_weighted_killedTransition (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (x : OnePoint S) :
    Measurable fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x := by
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hf.measurable
  have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
  have hEq : (fun s : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x) =
      fun s : ℝ≥0 ↦ evalIntegral Q f s x := by
    funext s
    exact killedTransition_eq_integral_eval (Q := Q) hf0 s x
  have hVs : Measurable fun s : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x := by
    rw [hEq]
    exact hV.comp hpair
  have hexp : Measurable fun s : ℝ≥0 ↦ Real.exp (-(α * s)) := by fun_prop
  exact hexp.mul hVs

/-- Integrability in time of the discounted killed transition at a fixed initial state. -/
private lemma integrable_weighted_killedTransition (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    (hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) (x : OnePoint S) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x)
      lebesgueNNReal := by
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hf.measurable
  have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
  have hEq : (fun s : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x) =
      fun s : ℝ≥0 ↦ evalIntegral Q f s x := by
    funext s
    exact killedTransition_eq_integral_eval (Q := Q) hf0 s x
  have hg_meas : Measurable fun s : ℝ≥0 ↦
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x := by
    rw [hEq]
    exact hV.comp hpair
  have hg_bound : ∀ s : ℝ≥0, |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) s f x| ≤ K := fun s ↦ abs_killedTransition_le hQ hK s x
  exact integrable_exp_mul_of_bound hg_meas hg_bound hα

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The potential of the approximating density is nonnegative. -/
theorem volkPot_nonneg (_hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (h : ℝ≥0) (x : OnePoint S) :
    0 ≤ volkPot Q f α h x := by
  unfold volkPot
  refine mul_nonneg (inv_nonneg.mpr h.coe_nonneg) ?_
  refine setIntegral_nonneg_of_ae ?_
  refine ae_of_all _ fun s ↦ ?_
  refine mul_nonneg (Real.exp_pos _).le ?_
  by_contra hneg
  have hTneg : killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) s f x < 0 := not_le.mp hneg
  have := mul_neg_of_pos_of_neg (Real.exp_pos (-(α * s))) hTneg
  linarith [hf.nonneg s x]

/-- The potential of the approximating density is bounded above by `f`. -/
theorem volkPot_le_f (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (x : OnePoint S) :
    volkPot Q f α h x ≤ f x := by
  obtain ⟨K, hK⟩ := hf.exists_le
  have hint : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x)
      (Set.Ioc 0 h) lebesgueNNReal :=
    (integrable_weighted_killedTransition hQ hα hf hK x).integrableOn
  have hfin : lebesgueNNReal (Set.Ioc 0 h) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ f x) (Set.Ioc 0 h) lebesgueNNReal :=
    integrableOn_const hfin.ne
  have hle_int : ∫ s in Set.Ioc 0 h, Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x
        ∂lebesgueNNReal ≤
      ∫ _ in Set.Ioc 0 h, f x ∂lebesgueNNReal := by
    refine setIntegral_mono_on hint hconst measurableSet_Ioc ?_
    intro s hs
    exact hf.le s x
  have hconst_val : ∫ _ in Set.Ioc 0 h, f x ∂lebesgueNNReal = (h : ℝ) * f x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  calc
    volkPot Q f α h x
        = ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, Real.exp (-(α * s)) *
            killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
              (fun ω ↦ terminalTime ω.1) s f x ∂lebesgueNNReal := rfl
    _ ≤ ((h : ℝ)⁻¹) * ∫ _ in Set.Ioc 0 h, f x ∂lebesgueNNReal := by
        refine mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hh.le)
    _ = ((h : ℝ)⁻¹) * ((h : ℝ) * f x) := by rw [hconst_val]
    _ = f x := by field_simp [hhR]

/-- The integral form of the potential identity: the potential of `g_h` is the nonnegative
Lebesgue integral `∫⁻ e^{-α s} E_x g_h(X_s) ds`. -/
theorem ofReal_volkPot_eq_lintegral (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (x : OnePoint S) :
    ENNReal.ofReal (volkPot Q f α h x) =
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * s))) *
        ∫⁻ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ≥0∞) ∂Q x ∂lebesgueNNReal := by
  obtain ⟨C, hC⟩ := volkDensity_exists_le hQ hf hh
  let g : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h y : ℝ)
  have hg_meas : Measurable g := (volkDensity_measurable hQ hf h).coe_nnreal_real
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ NNReal.coe_nonneg _
  have hg_bound : ∀ y, |g y| ≤ (C : ℝ) := by
    intro y
    rw [abs_of_nonneg (hg_nonneg y)]
    exact_mod_cast hC y
  let E : ℝ≥0 → ℝ := fun s ↦ ∫ ω : FellerPath S, g (ω.1 s) ∂Q x
  have hE_meas : Measurable E := by
    have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hg_meas
    have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
    exact hV.comp hpair
  have hE_bound : ∀ s : ℝ≥0, |E s| ≤ (C : ℝ) := fun s ↦ abs_evalIntegral_le' hQ hg_bound s x
  have hE_nonneg : ∀ s : ℝ≥0, 0 ≤ E s :=
    fun s ↦ integral_nonneg fun ω ↦ hg_nonneg (ω.1 s)
  have hInt : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * E s) lebesgueNNReal :=
    integrable_exp_mul_of_bound hE_meas hE_bound hα
  have hInt_nonneg : ∀ s : ℝ≥0, 0 ≤ Real.exp (-(α * s)) * E s :=
    fun s ↦ mul_nonneg (Real.exp_pos _).le (hE_nonneg s)
  have h1 : ENNReal.ofReal (fellerPotential Q α g x) =
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * s)) * E s) ∂lebesgueNNReal := by
    unfold fellerPotential
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hInt_nonneg)
  have h2 : (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * s)) * E s) ∂lebesgueNNReal) =
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * s))) *
        ∫⁻ ω : FellerPath S, (volkDensity Q f α h (ω.1 s) : ℝ≥0∞) ∂Q x ∂lebesgueNNReal := by
    apply lintegral_congr_ae
    filter_upwards with s
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hE_int : Integrable (fun ω : FellerPath S ↦ g (ω.1 s)) (Q x) :=
      integrable_of_bound (C := (C : ℝ)) hQ
        (hg_meas.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
        (fun ω ↦ hg_bound (ω.1 s)) x
    have hEof : ENNReal.ofReal (E s) =
        ∫⁻ ω : FellerPath S, ENNReal.ofReal (g (ω.1 s)) ∂Q x := by
      unfold E
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hE_int
        (ae_of_all _ fun ω ↦ hg_nonneg (ω.1 s))
    rw [hEof]
    refine lintegral_congr_ae ?_
    filter_upwards with ω
    exact ENNReal.ofReal_coe_nnreal
  rw [← fellerPotential_volkDensity_eq_volkPot hQ hα hf hh x, h1, h2]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The elementary bound `|e^{-α s} T_s f - f| ≤ |T_s f - f| + (1-e^{-α s}) K`. -/
private lemma abs_exp_mul_killedTransition_sub_f_le (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    {f : OnePoint S → ℝ} {K : ℝ} (hK : ∀ y, |f y| ≤ K) (s : ℝ≥0) (x : OnePoint S) :
    |Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x -
          f x| ≤
      |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x -
          f x| + (1 - Real.exp (-(α * s))) * K := by
  have _ := hQ
  have he0 : 0 < Real.exp (-(α * s)) := Real.exp_pos _
  have he1 : Real.exp (-(α * s)) ≤ 1 := by
    have hle : Real.exp (-(α * s)) ≤ Real.exp 0 := by
      refine Real.exp_le_exp.mpr ?_
      have : (0 : ℝ) ≤ (α : ℝ) * (s : ℝ) := by positivity
      linarith
    simpa using hle
  calc
    |Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
          (fun ω ↦ terminalTime ω.1) s f x - f x|
        = |Real.exp (-(α * s)) *
            (killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
              (fun ω ↦ terminalTime ω.1) s f x - f x) +
            (Real.exp (-(α * s)) - 1) * f x| := by
          congr 1
          ring
    _ ≤ |Real.exp (-(α * s)) *
            (killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
              (fun ω ↦ terminalTime ω.1) s f x - f x)| +
          |(Real.exp (-(α * s)) - 1) * f x| := abs_add_le _ _
    _ = Real.exp (-(α * s)) *
            |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
              (fun ω ↦ terminalTime ω.1) s f x - f x| +
          (1 - Real.exp (-(α * s))) * |f x| := by
          rw [abs_mul, abs_mul, abs_of_pos he0]
          have hneg : Real.exp (-(α * s)) - 1 ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          ring
    _ ≤ 1 * |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
              (fun ω ↦ terminalTime ω.1) s f x - f x| +
          (1 - Real.exp (-(α * s))) * K := by
          have h1 : Real.exp (-(α * s)) *
              |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                (fun ω ↦ terminalTime ω.1) s f x - f x| ≤
              1 * |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
                (fun ω ↦ terminalTime ω.1) s f x - f x| :=
            mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
          have h2 : (1 - Real.exp (-(α * s))) * |f x| ≤
              (1 - Real.exp (-(α * s))) * K :=
            mul_le_mul_of_nonneg_left (hK x) (by linarith)
          linarith
    _ = |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
            (fun ω ↦ terminalTime ω.1) s f x - f x| +
          (1 - Real.exp (-(α * s))) * K := by ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The discounted killed semigroup at time `s` is uniformly close to `f` as `s ↓ 0`. -/
private lemma tendstoUniformly_exp_mul_killedTransition (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    (_hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) :
    TendstoUniformly (fun s : ℝ≥0 ↦ fun x : OnePoint S ↦ Real.exp (-(α * s)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x)
      f (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := hf.exists_le
  have hP := (Metric.tendstoUniformly_iff.mp hf.tendstoUniformly) (ε / 2) (half_pos hε)
  have hexp_lim : Tendsto (fun s : ℝ≥0 ↦ Real.exp (-(α * s))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ≥0 ↦ Real.exp (-(α * s)) := by fun_prop
    have h0 : Tendsto (fun s : ℝ≥0 ↦ Real.exp (-(α * s))) (𝓝 0) (𝓝 (Real.exp (-(α * (0 : ℝ≥0))))) :=
      hc.tendsto 0
    simp at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsub_lim : Tendsto (fun s : ℝ≥0 ↦ 1 - Real.exp (-(α * s))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim
  have hbound_tend : Tendsto (fun s : ℝ≥0 ↦ (1 - Real.exp (-(α * s))) * K) (𝓝[>] 0) (𝓝 0) := by
    have h := hsub_lim.mul (tendsto_const_nhds (x := K))
    simpa using h
  filter_upwards [hP, hbound_tend.eventually (Iio_mem_nhds (half_pos hε))] with s hs hb x
  rw [Real.dist_eq]
  have h1 : |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) s f x - f x| < ε / 2 := by
    have := hs x
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this
  have h2 : (1 - Real.exp (-(α * s))) * K < ε / 2 := hb
  have hle := abs_exp_mul_killedTransition_sub_f_le (α := α) hQ hK s x
  rw [abs_sub_comm]
  linarith

/-- The elementary estimate `|volkPot h x - f x| ≤ M` when `|e^{-α s} T_s f - f| ≤ M` on `(0, h]`.
-/
private lemma abs_volkPot_sub_le (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) {M : ℝ}
    (hM : ∀ s ∈ Set.Ioc 0 h, ∀ y : OnePoint S,
      |Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
          (fun ω ↦ terminalTime ω.1) s f y - f y| ≤ M)
    (x : OnePoint S) :
    |volkPot Q f α h x - f x| ≤ M := by
  obtain ⟨K, hK⟩ := hf.exists_le
  let g : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(α * s)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) s f x
  have hg_int : IntegrableOn g (Set.Ioc 0 h) lebesgueNNReal :=
    (integrable_weighted_killedTransition hQ hα hf hK x).integrableOn
  have hfin : lebesgueNNReal (Set.Ioc 0 h) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hc_int : IntegrableOn (fun _ : ℝ≥0 ↦ f x) (Set.Ioc 0 h) lebesgueNNReal :=
    integrableOn_const hfin.ne
  have hsub_int : IntegrableOn (fun s ↦ g s - f x) (Set.Ioc 0 h) lebesgueNNReal :=
    hg_int.sub hc_int
  have hconst_val : ∫ _ in Set.Ioc 0 h, f x ∂lebesgueNNReal = (h : ℝ) * f x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdiff : volkPot Q f α h x - f x =
      ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, (g s - f x) ∂lebesgueNNReal := by
    unfold volkPot
    change ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, g s ∂lebesgueNNReal - f x =
      ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, (g s - f x) ∂lebesgueNNReal
    rw [integral_sub hg_int hc_int, hconst_val, mul_sub]
    field_simp [hhR]
  have habs : |volkPot Q f α h x - f x| ≤
      ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, |g s - f x| ∂lebesgueNNReal := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast hh : (0 : ℝ) < (h : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
    exact abs_integral_le_integral_abs
  have hpt : ∀ s ∈ Set.Ioc 0 h, |g s - f x| ≤ M := fun s hs ↦ hM s hs x
  have hle_int : ∫ s in Set.Ioc 0 h, |g s - f x| ∂lebesgueNNReal ≤
      ∫ _ in Set.Ioc 0 h, M ∂lebesgueNNReal := by
    refine setIntegral_mono_on hsub_int.abs (integrableOn_const hfin.ne) measurableSet_Ioc hpt
  have hMval : ∫ _ in Set.Ioc 0 h, M ∂lebesgueNNReal = (h : ℝ) * M := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  calc
    |volkPot Q f α h x - f x|
        ≤ ((h : ℝ)⁻¹) * ∫ s in Set.Ioc 0 h, |g s - f x| ∂lebesgueNNReal := habs
    _ ≤ ((h : ℝ)⁻¹) * ((h : ℝ) * M) := by
        rw [← hMval]
        exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hh.le)
    _ = M := by field_simp [hhR]

/-- The potentials of the approximating densities converge uniformly to `f` as `h ↓ 0`. -/
theorem tendstoUniformly_volkPot (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) :
    TendstoUniformly (fun h : ℝ≥0 ↦ volkPot Q f α h) f (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hPev : ∀ᶠ (s : ℝ≥0) in 𝓝 (0 : ℝ≥0), 0 < s → ∀ x : OnePoint S,
      |Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
          (fun ω ↦ terminalTime ω.1) s f x - f x| ≤ ε / 2 := by
    have hP := (Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_exp_mul_killedTransition hQ hα hf)) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff] at hP
    filter_upwards [hP] with s hs hpos x
    have := hs hpos x
    rw [Real.dist_eq, abs_sub_comm] at this
    exact le_of_lt this
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hPev
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℝ≥0) hδpos)] with h hh0 hball
  intro x
  have hh_lt : dist h 0 < δ := by simpa using hball
  have hh_ltR : (h : ℝ) < δ := by
    rw [NNReal.dist_eq] at hh_lt
    simpa using hh_lt
  have hM : ∀ (s : ℝ≥0), s ∈ Set.Ioc 0 h → ∀ y : OnePoint S,
      |Real.exp (-(α * s)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
          (fun ω ↦ terminalTime ω.1) s f y - f y| ≤ ε / 2 := by
    intro s hs y
    have hsδ : dist s 0 < δ := by
      have hsR : (s : ℝ) < δ := lt_of_le_of_lt (by exact_mod_cast hs.2) hh_ltR
      rw [NNReal.dist_eq]
      simpa using hsR
    exact hδ hsδ hs.1 y
  have habs := abs_volkPot_sub_le hQ hα hf hh0 hM x
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-- For an integrable function on `ℝ≥0`, the square of its integral is twice the double integral
over the strict upper triangle `s < r`. -/
private lemma square_integral_eq_two_Ioi {φ : ℝ≥0 → ℝ} (_hφm : Measurable φ)
    (hφ : Integrable φ lebesgueNNReal) :
    (∫ s : ℝ≥0, φ s ∂lebesgueNNReal) ^ 2 =
      2 * ∫ s : ℝ≥0, ∫ r in Set.Ioi s, φ s * φ r ∂lebesgueNNReal ∂lebesgueNNReal := by
  let μ : Measure ℝ≥0 := lebesgueNNReal
  let F : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ φ p.1 * φ p.2
  let A : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  let A' : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  let D : Set (ℝ≥0 × ℝ≥0) := {p | p.1 = p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hA' : MeasurableSet A' := measurableSet_lt measurable_snd measurable_fst
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hF_int : Integrable F (μ.prod μ) := hφ.mul_prod hφ
  have hD_zero : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hD]
    have hzero : ∀ s : ℝ≥0, μ (Prod.mk s ⁻¹' D) = 0 := by
      intro s
      have hpre : Prod.mk s ⁻¹' D = {s} := by ext r; simp [D]
      rw [hpre, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
    simp_rw [hzero]
    simp
  have hswap : ∫ p in A', F p ∂(μ.prod μ) = ∫ p in A, F p ∂(μ.prod μ) := by
    have h1 : ∫ p in A', F p ∂(μ.prod μ) =
        ∫ p, (A.indicator F) (Prod.swap p) ∂(μ.prod μ) := by
      rw [← integral_indicator hA']
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ A'
      · have hsp : Prod.swap p ∈ A := by
          simp only [A, A', Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact hp
        simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hsp]
        dsimp only [F]
        simp only [Prod.fst_swap, Prod.snd_swap]
        ring
      · have hsp : Prod.swap p ∉ A := by
          simp only [A, A', Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact hp
        simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hsp]
    rw [h1]
    have h2 : ∫ p, (A.indicator F) (Prod.swap p) ∂(μ.prod μ) =
        ∫ p, (A.indicator F) p ∂(μ.prod μ) :=
      integral_prod_swap (μ := μ) (ν := μ) (A.indicator F)
    rw [h2, integral_indicator hA]
  have hdisj1 : Disjoint A A' := by
    rw [Set.disjoint_left]
    intro p hpA hpA'
    exact (lt_irrefl p.1) (hpA.trans hpA')
  have hdisj2 : Disjoint (A ∪ A') D := by
    rw [Set.disjoint_left]
    intro p hpU hpD
    have hpDeq : p.1 = p.2 := by simpa [D] using hpD
    rcases hpU with hpA | hpA'
    · have h : p.1 < p.2 := by simpa [A] using hpA
      rw [hpDeq] at h
      exact (lt_irrefl _) h
    · have h : p.2 < p.1 := by simpa [A'] using hpA'
      rw [hpDeq] at h
      exact (lt_irrefl _) h
  have huniv : A ∪ A' ∪ D = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hDint0 : ∫ p in D, F p ∂(μ.prod μ) = 0 := by
    rw [Measure.restrict_eq_zero.2 hD_zero]
    simp
  have hpart : ∫ p, F p ∂(μ.prod μ) =
      ∫ p in A, F p ∂(μ.prod μ) + ∫ p in A', F p ∂(μ.prod μ) := by
    have h1 : ∫ p, F p ∂(μ.prod μ) =
        ∫ p in A ∪ A' ∪ D, F p ∂(μ.prod μ) := by
      rw [← setIntegral_univ, ← huniv]
    rw [h1, setIntegral_union hdisj2 hD hF_int.integrableOn hF_int.integrableOn,
      setIntegral_union hdisj1 hA' hF_int.integrableOn hF_int.integrableOn, hDint0]
    ring
  have hA_eq : ∫ p in A, F p ∂(μ.prod μ) =
      ∫ s : ℝ≥0, ∫ r in Set.Ioi s, φ s * φ r ∂μ ∂μ := by
    rw [← integral_indicator hA]
    have hind_int : Integrable (A.indicator F) (μ.prod μ) := hF_int.indicator hA
    rw [MeasureTheory.integral_prod (A.indicator F) hind_int]
    apply integral_congr_ae
    filter_upwards with s
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Set.Ioi s
    · have hp : (s, r) ∈ A := by
        simp only [A, Set.mem_ofPred_eq, Set.mem_Ioi] at hr ⊢
        exact hr
      simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hp, F]
    · have hp : (s, r) ∉ A := by
        simp only [A, Set.mem_ofPred_eq, Set.mem_Ioi] at hr ⊢
        exact hr
      simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem hp]
  have hprod : ∫ p, F p ∂(μ.prod μ) =
      (∫ s : ℝ≥0, φ s ∂lebesgueNNReal) ^ 2 := by
    have h := MeasureTheory.integral_prod_mul (μ := lebesgueNNReal) (ν := lebesgueNNReal) φ φ
    simpa [F, μ, sq] using h
  rw [← hprod, hpart, hswap, hA_eq]
  ring

/-- Integrability of `s ↦ e^{-α s} E_x g(X_s)` for a bounded measurable `g` and `α > 0`. -/
private lemma integrable_exp_evalIntegral (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g : OnePoint S → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (x : OnePoint S) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * ∫ ω : FellerPath S, g (ω.1 s) ∂Q x)
      lebesgueNNReal := by
  have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hg
  have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
  have hmeas : Measurable fun s : ℝ≥0 ↦ ∫ ω : FellerPath S, g (ω.1 s) ∂Q x := hV.comp hpair
  have hbound : ∀ s : ℝ≥0, |∫ ω : FellerPath S, g (ω.1 s) ∂Q x| ≤ C :=
    fun s ↦ abs_evalIntegral_le' hQ hC s x
  exact integrable_exp_mul_of_bound hmeas hbound hα

/-- Linearity of the discounted potential in the function. -/
private lemma fellerPotential_sub (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g g' : OnePoint S → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hb : ∃ C, ∀ y, |g y| ≤ C) (hb' : ∃ C, ∀ y, |g' y| ≤ C) (x : OnePoint S) :
    fellerPotential Q α (fun y ↦ g y - g' y) x =
      fellerPotential Q α g x - fellerPotential Q α g' x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨C', hC'⟩ := hb'
  have hg_int_on : ∀ s : ℝ≥0, Integrable (fun ω : FellerPath S ↦ g (ω.1 s)) (Q x) := fun s ↦
    integrable_of_bound (C := C) hQ (hg.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
      (fun ω ↦ hC (ω.1 s)) x
  have hg'_int_on : ∀ s : ℝ≥0, Integrable (fun ω : FellerPath S ↦ g' (ω.1 s)) (Q x) := fun s ↦
    integrable_of_bound (C := C') hQ (hg'.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
      (fun ω ↦ hC' (ω.1 s)) x
  have hint : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * ∫ ω, g (ω.1 s) ∂Q x)
      lebesgueNNReal :=
    integrable_exp_evalIntegral hQ hα hg hC x
  have hint' : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * ∫ ω, g' (ω.1 s) ∂Q x)
      lebesgueNNReal :=
    integrable_exp_evalIntegral hQ hα hg' hC' x
  unfold fellerPotential
  rw [← integral_sub hint hint']
  apply integral_congr_ae
  filter_upwards with s
  rw [← mul_sub, ← integral_sub (hg_int_on s) (hg'_int_on s)]

/-- Integrability of `s ↦ e^{-α s} g_h(X_s)` along a fixed path. -/
private lemma integrable_volkProcessInfty (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (ω : FellerPath S) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      (volkDensity Q f α h (ω.1 s) : ℝ)) lebesgueNNReal := by
  obtain ⟨C, hC⟩ := volkDensity_exists_le hQ hf hh
  have hpath : Measurable fun s : ℝ≥0 ↦ ω.1 s :=
    (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp
      (measurable_id.prodMk measurable_const)
  have hgm : Measurable fun s : ℝ≥0 ↦ (volkDensity Q f α h (ω.1 s) : ℝ) :=
    (volkDensity_measurable hQ hf h).coe_nnreal_real.comp hpath
  have hgb : ∀ s : ℝ≥0, |(volkDensity Q f α h (ω.1 s) : ℝ)| ≤ (C : ℝ) := by
    intro s
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hC (ω.1 s)
  exact integrable_exp_mul_of_bound hgm hgb hα

/-- The two terminal values differ by the integral of the difference of the densities. -/
private lemma volkProcessInfty_sub_eq (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    (ω : FellerPath S) :
    volkProcessInfty Q f α h ω - volkProcessInfty Q f α h' ω =
      ∫ s : ℝ≥0, Real.exp (-(α * s)) *
        ((volkDensity Q f α h (ω.1 s) : ℝ) - (volkDensity Q f α h' (ω.1 s) : ℝ))
        ∂lebesgueNNReal := by
  unfold volkProcessInfty
  rw [← integral_sub (integrable_volkProcessInfty hQ hα hf hh ω)
    (integrable_volkProcessInfty hQ hα hf hh' ω)]
  apply integral_congr_ae
  filter_upwards with s
  rw [mul_sub]

/-- Pulling a bounded measurable function out of a conditional expectation, integrated. -/
private lemma integral_mul_condExp_of_stronglyMeasurable' {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} {Cf : ℝ} (hCf : ∀ᵐ ω ∂P, |f ω| ≤ Cf)
    (hf_meas : StronglyMeasurable[m'] f) (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, f ω * P[g | m'] ω ∂P = ∫ ω, f ω * g ω ∂P := by
  have hf_norm : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Cf := by
    filter_upwards [hCf] with ω hω
    rwa [Real.norm_eq_abs]
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    (hg.mul_bdd (c := Cf) hf.aestronglyMeasurable hf_norm).congr
      (Eventually.of_forall fun ω ↦ by ring)
  have hmul : P[f * g | m'] =ᵐ[P] fun ω ↦ f ω * P[g | m'] ω :=
    condExp_mul_of_stronglyMeasurable_left (f := f) (g := g) hf_meas hfg_int hg
  have hint : (∫ ω, P[f * g | m'] ω ∂P) = ∫ ω, f ω * g ω ∂P :=
    integral_condExp (f := f * g) hm
  rw [← hint]
  exact (integral_congr_ae hmul).symm

/-- Markov property for a product of two evaluations at times `s` and `s+t`. -/
private lemma markov_integral_mul_eval (hQ : IsFellerFamily T Q)
    {g h : OnePoint S → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hb : ∃ C, ∀ y, |g y| ≤ C) (hb' : ∃ C, ∀ y, |h y| ≤ C)
    (s t : ℝ≥0) (x : OnePoint S) :
    ∫ ω : FellerPath S, g (ω.1 s) * h (ω.1 (s + t)) ∂Q x =
      ∫ ω : FellerPath S, g (ω.1 s) * (∫ ω' : FellerPath S, h (ω'.1 t) ∂Q (ω.1 s)) ∂Q x := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨C', hC'⟩ := hb'
  obtain ⟨hP, -, hX⟩ := Kallenberg.Internal.Feller.isFellerProcess_canonical hQ (Measure.dirac x)
  rw [Measure.dirac_bind Q.measurable] at hP hX
  have hprob : IsProbabilityMeasure (Q x) := hP
  obtain ⟨μ', hμ', hk⟩ := hX.exists_kernels
  have hst : s ≤ s + t := le_add_right le_rfl
  have hcond := Kallenberg.Internal.Feller.condExp_comp_ae_eq (P := Q x) hk hst hh ⟨C', hC'⟩
  have hsub : (s + t) - s = t := add_tsub_cancel_left s t
  rw [hsub] at hcond
  have hcond' : (Q x)[fun ω : FellerPath S ↦ h (ω.1 (s + t)) | fellerFiltration S s] =ᵐ[Q x]
      fun ω ↦ ∫ ω' : FellerPath S, h (ω'.1 t) ∂Q (ω.1 s) := by
    filter_upwards [hcond] with ω hω
    have hω' : (Q x)[fun ω : FellerPath S ↦ h (ω.1 (s + t)) | fellerFiltration S s] ω =
        ∫ y, h y ∂μ' t (ω.1 s) := hω
    rw [hω']
    rw [← Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ' (ω.1 s) t]
    exact integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
      hh.aestronglyMeasurable
  let f : FellerPath S → ℝ := fun ω ↦ g (ω.1 s)
  let k : FellerPath S → ℝ := fun ω ↦ h (ω.1 (s + t))
  have hf_meas : StronglyMeasurable[fellerFiltration S s] f := by
    have hfm : Measurable[fellerFiltration S s] f :=
      hg.comp (Kallenberg.Internal.Feller.adapted_eval s)
    exact hfm.stronglyMeasurable
  have hf_bound : ∀ᵐ ω ∂Q x, |f ω| ≤ C :=
    ae_of_all _ fun ω ↦ hC (ω.1 s)
  have hf_int : Integrable f (Q x) :=
    integrable_of_bound (C := C) hQ
      (hg.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
      (fun ω ↦ hC (ω.1 s)) x
  have hk_int : Integrable k (Q x) :=
    integrable_of_bound (C := C') hQ
      (hh.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval (s + t)))
      (fun ω ↦ hC' (ω.1 (s + t))) x
  have hstep := integral_mul_condExp_of_stronglyMeasurable' (P := Q x)
    (m' := fellerFiltration S s) ((fellerFiltration S).le s) hf_bound hf_meas hf_int hk_int
  calc
    ∫ ω : FellerPath S, g (ω.1 s) * h (ω.1 (s + t)) ∂Q x
        = ∫ ω, f ω * k ω ∂Q x := rfl
    _ = ∫ ω, f ω * (Q x)[k | fellerFiltration S s] ω ∂Q x := hstep.symm
    _ = ∫ ω, f ω * (∫ ω' : FellerPath S, h (ω'.1 t) ∂Q (ω.1 s)) ∂Q x := by
        apply integral_congr_ae
        filter_upwards [hcond'] with ω hω
        rw [hω]

/-- Translation of a set integral over `(s, ∞)` on `ℝ≥0`. -/
private lemma setIntegral_Ioi_add_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (s : ℝ≥0) :
    ∫ r in Set.Ioi s, f r ∂lebesgueNNReal = ∫ u : ℝ≥0, f (s + u) ∂lebesgueNNReal := by
  have hset : Set.Ioi s =ᵐ[lebesgueNNReal] Set.Ici s := by
    rw [ae_eq_set]
    constructor
    · have hempty : Set.Ioi s \ Set.Ici s = ∅ := by
        ext r
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hgt, hnot⟩
        exact hnot (le_of_lt hgt)
      rw [hempty, measure_empty]
    · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s)
      intro r hr
      rcases hr with ⟨hrIci, hrnotIoi⟩
      exact le_antisymm (le_of_not_gt hrnotIoi) hrIci
  rw [setIntegral_congr_set hset]
  let g : ℝ → E := fun r ↦ f r.toNNReal
  have h1 : (∫ u : ℝ≥0, f (s + u) ∂lebesgueNNReal) =
      ∫ u : ℝ≥0, g ((s : ℝ) + (u : ℝ)) ∂lebesgueNNReal := by
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [g]
    have hadd : ((s : ℝ) + (u : ℝ)) = ((s + u : ℝ≥0) : ℝ) := by
      push_cast
      ring
    rw [hadd, Real.toNNReal_coe]
  rw [h1, Kallenberg.Internal.Feller.integral_add_lebesgueNNReal g s,
    Kallenberg.Internal.Feller.setIntegral_Ici_eq_indicator_lebesgueNNReal g s]
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Set.Ici s
  · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr]
    dsimp only [g]
    rw [Real.toNNReal_coe]
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]

/-- The potential of the difference of two approximating densities is the difference of the
potentials. -/
private lemma fellerPotential_volkDensity_sub (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    (x : OnePoint S) :
    fellerPotential Q α
        (fun y ↦ (volkDensity Q f α h y : ℝ) - (volkDensity Q f α h' y : ℝ)) x =
      volkPot Q f α h x - volkPot Q f α h' x := by
  obtain ⟨C₁, hC₁⟩ := volkDensity_exists_le hQ hf hh
  obtain ⟨C₂, hC₂⟩ := volkDensity_exists_le hQ hf hh'
  have hg₁ : Measurable fun y ↦ (volkDensity Q f α h y : ℝ) :=
    (volkDensity_measurable hQ hf h).coe_nnreal_real
  have hg₂ : Measurable fun y ↦ (volkDensity Q f α h' y : ℝ) :=
    (volkDensity_measurable hQ hf h').coe_nnreal_real
  have hb₁ : ∃ C, ∀ y, |(volkDensity Q f α h y : ℝ)| ≤ C := by
    refine ⟨(C₁ : ℝ), fun y ↦ ?_⟩
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hC₁ y
  have hb₂ : ∃ C, ∀ y, |(volkDensity Q f α h' y : ℝ)| ≤ C := by
    refine ⟨(C₂ : ℝ), fun y ↦ ?_⟩
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hC₂ y
  rw [fellerPotential_sub hQ hα hg₁ hg₂ hb₁ hb₂ x,
    fellerPotential_volkDensity_eq_volkPot hQ hα hf hh x,
    fellerPotential_volkDensity_eq_volkPot hQ hα hf hh' x]

/-- The discounted potential of `|g_h - g_{h'}|` is bounded by `volkPot h + volkPot h'`. -/
private lemma fellerPotential_abs_volkDensity_le (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    (hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    (x : OnePoint S) :
    fellerPotential Q α
        (fun y ↦ |(volkDensity Q f α h y : ℝ) - (volkDensity Q f α h' y : ℝ)|) x ≤
      volkPot Q f α h x + volkPot Q f α h' x := by
  obtain ⟨C₁, hC₁⟩ := volkDensity_exists_le hQ hf hh
  obtain ⟨C₂, hC₂⟩ := volkDensity_exists_le hQ hf hh'
  let g₁ : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h y : ℝ)
  let g₂ : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h' y : ℝ)
  have hg₁m : Measurable g₁ := (volkDensity_measurable hQ hf h).coe_nnreal_real
  have hg₂m : Measurable g₂ := (volkDensity_measurable hQ hf h').coe_nnreal_real
  have hg₁0 : ∀ y, 0 ≤ g₁ y := fun y ↦ NNReal.coe_nonneg _
  have hg₂0 : ∀ y, 0 ≤ g₂ y := fun y ↦ NNReal.coe_nonneg _
  have hb₁ : ∀ y, |g₁ y| ≤ (C₁ : ℝ) := by
    intro y; rw [abs_of_nonneg (hg₁0 y)]; exact_mod_cast hC₁ y
  have hb₂ : ∀ y, |g₂ y| ≤ (C₂ : ℝ) := by
    intro y; rw [abs_of_nonneg (hg₂0 y)]; exact_mod_cast hC₂ y
  have hkm : Measurable fun y ↦ |g₁ y - g₂ y| :=
    continuous_abs.measurable.comp (hg₁m.sub hg₂m)
  have hkb : ∀ y, |g₁ y - g₂ y| ≤ (C₁ : ℝ) + C₂ := by
    intro y
    calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := by
          calc |g₁ y - g₂ y| = |g₁ y + (-g₂ y)| := by rw [sub_eq_add_neg]
            _ ≤ |g₁ y| + |-g₂ y| := abs_add_le _ _
            _ = |g₁ y| + |g₂ y| := by rw [abs_neg]
      _ ≤ (C₁ : ℝ) + C₂ := add_le_add (hb₁ y) (hb₂ y)
  have hint_abs : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      ∫ ω : FellerPath S, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x) lebesgueNNReal :=
    integrable_exp_evalIntegral hQ hα hkm (C := (C₁ : ℝ) + C₂)
      (fun y ↦ by rw [abs_abs]; exact hkb y) x
  have hint₁ : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      ∫ ω : FellerPath S, g₁ (ω.1 s) ∂Q x) lebesgueNNReal :=
    integrable_exp_evalIntegral hQ hα hg₁m (C := (C₁ : ℝ)) hb₁ x
  have hint₂ : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) *
      ∫ ω : FellerPath S, g₂ (ω.1 s) ∂Q x) lebesgueNNReal :=
    integrable_exp_evalIntegral hQ hα hg₂m (C := (C₂ : ℝ)) hb₂ x
  have hpt (s : ℝ≥0) :
      Real.exp (-(α * s)) * ∫ ω : FellerPath S, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x ≤
        Real.exp (-(α * s)) * ∫ ω : FellerPath S, g₁ (ω.1 s) ∂Q x +
          Real.exp (-(α * s)) * ∫ ω : FellerPath S, g₂ (ω.1 s) ∂Q x := by
    have hi1 : Integrable (fun ω : FellerPath S ↦ g₁ (ω.1 s)) (Q x) :=
      integrable_of_bound (C := (C₁ : ℝ)) hQ
        (hg₁m.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
        (fun ω ↦ hb₁ (ω.1 s)) x
    have hi2 : Integrable (fun ω : FellerPath S ↦ g₂ (ω.1 s)) (Q x) :=
      integrable_of_bound (C := (C₂ : ℝ)) hQ
        (hg₂m.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
        (fun ω ↦ hb₂ (ω.1 s)) x
    have hle_int : ∫ ω : FellerPath S, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x ≤
        ∫ ω : FellerPath S, g₁ (ω.1 s) ∂Q x + ∫ ω : FellerPath S, g₂ (ω.1 s) ∂Q x := by
      have h1 : Integrable (fun ω : FellerPath S ↦ |g₁ (ω.1 s) - g₂ (ω.1 s)|) (Q x) :=
        integrable_of_bound (C := (C₁ : ℝ) + C₂) hQ
          (hkm.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
          (fun ω ↦ by
            simpa only [Function.comp_apply, abs_abs] using hkb (ω.1 s)) x
      calc ∫ ω, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x
          ≤ ∫ ω, (g₁ (ω.1 s) + g₂ (ω.1 s)) ∂Q x := by
            refine integral_mono h1 (hi1.add hi2) ?_
            intro ω
            refine abs_le.2 ⟨?_, ?_⟩
            · linarith [hg₁0 (ω.1 s), hg₂0 (ω.1 s)]
            · linarith [hg₁0 (ω.1 s), hg₂0 (ω.1 s)]
        _ = ∫ ω, g₁ (ω.1 s) ∂Q x + ∫ ω, g₂ (ω.1 s) ∂Q x := integral_add hi1 hi2
    calc Real.exp (-(α * s)) * ∫ ω, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x
        ≤ Real.exp (-(α * s)) * (∫ ω, g₁ (ω.1 s) ∂Q x + ∫ ω, g₂ (ω.1 s) ∂Q x) :=
          mul_le_mul_of_nonneg_left hle_int (Real.exp_pos _).le
      _ = Real.exp (-(α * s)) * ∫ ω, g₁ (ω.1 s) ∂Q x +
          Real.exp (-(α * s)) * ∫ ω, g₂ (ω.1 s) ∂Q x := mul_add _ _ _
  have hmono := integral_mono hint_abs (hint₁.add hint₂) hpt
  calc fellerPotential Q α (fun y ↦ |g₁ y - g₂ y|) x
      = ∫ s : ℝ≥0, Real.exp (-(α * s)) *
          ∫ ω : FellerPath S, |g₁ (ω.1 s) - g₂ (ω.1 s)| ∂Q x ∂lebesgueNNReal := rfl
    _ ≤ ∫ s : ℝ≥0, (Real.exp (-(α * s)) * ∫ ω : FellerPath S, g₁ (ω.1 s) ∂Q x +
          Real.exp (-(α * s)) * ∫ ω : FellerPath S, g₂ (ω.1 s) ∂Q x) ∂lebesgueNNReal := hmono
    _ = fellerPotential Q α g₁ x + fellerPotential Q α g₂ x := integral_add hint₁ hint₂
    _ = volkPot Q f α h x + volkPot Q f α h' x := by
        rw [fellerPotential_volkDensity_eq_volkPot hQ hα hf hh x,
          fellerPotential_volkDensity_eq_volkPot hQ hα hf hh' x]

/-- Measurability of the potential `volkPot` in the initial state. -/
theorem volkPot_measurable (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (h : ℝ≥0) :
    Measurable (volkPot Q f α h) := by
  have hf0 : f OnePoint.infty = 0 := isUniformlyExcessive_infty_eq_zero hQ hf
  let H : OnePoint S × ℝ≥0 → ℝ := fun p =>
    (Set.Ioc (0 : ℝ≥0) h).indicator
      (fun s ↦ Real.exp (-(α * s)) * evalIntegral Q f s p.1) p.2
  have hH : Measurable H := by
    have hmeas : Measurable fun p : OnePoint S × ℝ≥0 ↦
        Real.exp (-(α * p.2)) * evalIntegral Q f p.2 p.1 := by
      have hexp : Measurable fun p : OnePoint S × ℝ≥0 ↦ Real.exp (-(α * p.2)) := by fun_prop
      exact hexp.mul (measurable_evalIntegral_pair (Q := Q) (T := T) hQ hf.measurable)
    have hset : MeasurableSet {p : OnePoint S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) h} :=
      measurable_snd measurableSet_Ioc
    exact hmeas.ite hset measurable_const
  have hstrong : StronglyMeasurable (fun x : OnePoint S ↦ ∫ s : ℝ≥0, H (x, s) ∂lebesgueNNReal) :=
    StronglyMeasurable.integral_prod_right' hH.stronglyMeasurable
  have hEq : volkPot Q f α h = fun x : OnePoint S ↦
      ((h : ℝ)⁻¹) * ∫ s : ℝ≥0, H (x, s) ∂lebesgueNNReal := by
    funext x
    unfold volkPot
    congr 1
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) h
    · simp only [Set.indicator_of_mem hs, H]
      rw [killedTransition_eq_integral_eval (Q := Q) hf0 s x]
      rfl
    · simp only [Set.indicator_of_notMem hs, H]
  rw [hEq]
  exact measurable_const.mul hstrong.measurable

/-- The L² bound for the difference of the terminal values of the approximating functionals:
`E_x (a^h_∞ - a^{h'}_∞)² ≤ 4 ε K`. -/
theorem volkProcessInfty_sub_sq_le (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f)
    {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    {K ε : ℝ} (hK : ∀ y, |f y| ≤ K)
    (hε : ∀ y, |volkPot Q f α h y - volkPot Q f α h' y| ≤ ε)
    (x : OnePoint S) :
    ∫ ω : FellerPath S,
      (volkProcessInfty Q f α h ω - volkProcessInfty Q f α h' ω) ^ 2 ∂Q x ≤ 4 * ε * K := by
  let μ : Measure ℝ≥0 := lebesgueNNReal
  have : SigmaFinite μ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  let g₁ : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h y : ℝ)
  let g₂ : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h' y : ℝ)
  let k : OnePoint S → ℝ := fun y ↦ g₁ y - g₂ y
  let φ : FellerPath S → ℝ≥0 → ℝ := fun ω s ↦ Real.exp (-(α * s)) * k (ω.1 s)
  obtain ⟨C₁, hC₁⟩ := volkDensity_exists_le hQ hf hh
  obtain ⟨C₂, hC₂⟩ := volkDensity_exists_le hQ hf hh'
  let C : ℝ := (C₁ : ℝ) + (C₂ : ℝ)
  have hC0 : 0 ≤ C := by positivity
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε OnePoint.infty)
  have hK0 : 0 ≤ K := nonneg_of_abs_bound' hK
  have hg₁m : Measurable g₁ := (volkDensity_measurable hQ hf h).coe_nnreal_real
  have hg₂m : Measurable g₂ := (volkDensity_measurable hQ hf h').coe_nnreal_real
  have hkm : Measurable k := hg₁m.sub hg₂m
  have hk_bound : ∀ y, |k y| ≤ C := by
    intro y
    have hb₁ : |g₁ y| ≤ (C₁ : ℝ) := by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hC₁ y
    have hb₂ : |g₂ y| ≤ (C₂ : ℝ) := by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hC₂ y
    calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := by
          calc |g₁ y - g₂ y| = |g₁ y + (-g₂ y)| := by rw [sub_eq_add_neg]
            _ ≤ |g₁ y| + |-g₂ y| := abs_add_le _ _
            _ = |g₁ y| + |g₂ y| := by rw [abs_neg]
      _ ≤ (C₁ : ℝ) + C₂ := add_le_add hb₁ hb₂
  have hphi_meas : Measurable fun p : FellerPath S × ℝ≥0 ↦ φ p.1 p.2 := by
    have heval : Measurable fun p : FellerPath S × ℝ≥0 ↦ p.1.1 p.2 :=
      (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp measurable_swap
    have hkcomp : Measurable fun p : FellerPath S × ℝ≥0 ↦ k (p.1.1 p.2) := hkm.comp heval
    have hexp : Measurable fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)) := by fun_prop
    exact hexp.mul hkcomp
  have hphi_bound : ∀ p : FellerPath S × ℝ≥0,
      |φ p.1 p.2| ≤ C * Real.exp (-(α * p.2)) := by
    intro p
    dsimp only [φ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(α * p.2)) * |k (p.1.1 p.2)|
        ≤ Real.exp (-(α * p.2)) * C :=
          mul_le_mul_of_nonneg_left (hk_bound _) (Real.exp_pos _).le
      _ = C * Real.exp (-(α * p.2)) := mul_comm _ _
  have hphi_ω_int (ω : FellerPath S) : Integrable (fun s : ℝ≥0 ↦ φ ω s) μ := by
    have h1 := integrable_volkProcessInfty hQ hα hf hh ω
    have h2 := integrable_volkProcessInfty hQ hα hf hh' ω
    refine (h1.sub h2).congr ?_
    filter_upwards with s
    dsimp only [φ, k, g₁, g₂]
    simp only [Pi.sub_apply, mul_sub]
  have hphi_ω_meas (ω : FellerPath S) : Measurable fun s : ℝ≥0 ↦ φ ω s :=
    hphi_meas.comp (measurable_const.prodMk measurable_id)
  have hsq (ω : FellerPath S) :
      (∫ s : ℝ≥0, φ ω s ∂μ) ^ 2 =
        2 * ∫ s : ℝ≥0, ∫ r in Set.Ioi s, φ ω s * φ ω r ∂μ ∂μ :=
    square_integral_eq_two_Ioi (hphi_ω_meas ω) (hphi_ω_int ω)
  -- The function `G` and its integrability.
  let G : FellerPath S × ℝ≥0 → ℝ := fun p ↦ ∫ r in Set.Ioi p.2, φ p.1 p.2 * φ p.1 r ∂μ
  have hG_meas : Measurable G := by
    let H : (FellerPath S × ℝ≥0) × ℝ≥0 → ℝ := fun q ↦
      if q.1.2 < q.2 then φ q.1.1 q.1.2 * φ q.1.1 q.2 else 0
    have hcond : MeasurableSet {q : (FellerPath S × ℝ≥0) × ℝ≥0 | q.1.2 < q.2} :=
      measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd
    have hval : Measurable fun q : (FellerPath S × ℝ≥0) × ℝ≥0 ↦
        φ q.1.1 q.1.2 * φ q.1.1 q.2 := by
      have hp1 : Measurable fun q : (FellerPath S × ℝ≥0) × ℝ≥0 ↦ (q.1.1, q.1.2) :=
        (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)
      have hp2 : Measurable fun q : (FellerPath S × ℝ≥0) × ℝ≥0 ↦ (q.1.1, q.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact (hphi_meas.comp hp1).mul (hphi_meas.comp hp2)
    have hH_meas : Measurable H := Measurable.ite hcond hval measurable_const
    have hstrong : StronglyMeasurable
        (fun p : FellerPath S × ℝ≥0 ↦ ∫ r : ℝ≥0, H (p, r) ∂μ) :=
      StronglyMeasurable.integral_prod_right' hH_meas.stronglyMeasurable
    have hEq : G = fun p : FellerPath S × ℝ≥0 ↦ ∫ r : ℝ≥0, H (p, r) ∂μ := by
      funext p
      dsimp only [G]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ Set.Ioi p.2
      · have hlt : p.2 < r := hr
        rw [Set.indicator_of_mem hr]
        dsimp only [H]
        rw [ite_eq_left hlt]
      · have hnot : ¬ p.2 < r := by simpa [Set.mem_Ioi] using hr
        rw [Set.indicator_of_notMem hr]
        dsimp only [H]
        rw [ite_eq_right hnot]
    rw [hEq]
    exact hstrong.measurable
  have hexp_snd : Integrable (fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2))) ((Q x).prod μ) := by
    have h := (integrable_const (μ := Q x) (1 : ℝ)).mul_prod (integrable_exp_neg_mul' hα)
    refine h.congr ?_
    filter_upwards with p
    simp
  have hIoi_exp_le (s : ℝ≥0) : ∫ r in Set.Ioi s, Real.exp (-(α * r)) ∂μ ≤ (α : ℝ)⁻¹ := by
    calc ∫ r in Set.Ioi s, Real.exp (-(α * r)) ∂μ
        ≤ ∫ r : ℝ≥0, Real.exp (-(α * r)) ∂μ :=
          setIntegral_le_integral (integrable_exp_neg_mul' hα)
            (ae_of_all _ fun r ↦ (Real.exp_pos _).le)
      _ = (α : ℝ)⁻¹ := integral_exp_neg_mul' hα
  have hG_int : Integrable G ((Q x).prod μ) := by
    refine (hexp_snd.const_mul (C * C * (α : ℝ)⁻¹)).mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards with p
    have hpt : ∀ r : ℝ≥0,
        |φ p.1 p.2 * φ p.1 r| ≤ (C * Real.exp (-(α * p.2))) * (C * Real.exp (-(α * r))) := by
      intro r
      rw [abs_mul]
      exact mul_le_mul (hphi_bound (p.1, p.2)) (hphi_bound (p.1, r)) (abs_nonneg _)
        (by positivity)
    have hdom : Integrable (fun r : ℝ≥0 ↦
        (C * Real.exp (-(α * p.2))) * (C * Real.exp (-(α * r)))) μ := by
      have := (integrable_exp_neg_mul' hα).const_mul (C * Real.exp (-(α * p.2)) * C)
      refine this.congr ?_
      filter_upwards with r
      ring
    have hmeas_r : Measurable fun r : ℝ≥0 ↦ |φ p.1 p.2 * φ p.1 r| := by
      have h1 : Measurable fun r : ℝ≥0 ↦ φ p.1 r :=
        hphi_meas.comp (measurable_const.prodMk measurable_id)
      exact continuous_abs.measurable.comp (measurable_const.mul h1)
    have hleft_int : IntegrableOn (fun r : ℝ≥0 ↦ |φ p.1 p.2 * φ p.1 r|) (Set.Ioi p.2) μ :=
      Integrable.mono' hdom.integrableOn hmeas_r.aestronglyMeasurable
        (ae_of_all _ fun r ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact hpt r)
    have hle1 : ∫ r in Set.Ioi p.2, |φ p.1 p.2 * φ p.1 r| ∂μ ≤
        ∫ r in Set.Ioi p.2, (C * Real.exp (-(α * p.2))) * (C * Real.exp (-(α * r))) ∂μ :=
      setIntegral_mono_on hleft_int hdom.integrableOn measurableSet_Ioi (fun r _ ↦ hpt r)
    have hle2 : ∫ r in Set.Ioi p.2, (C * Real.exp (-(α * p.2))) * (C * Real.exp (-(α * r))) ∂μ ≤
        C * C * (α : ℝ)⁻¹ * Real.exp (-(α * p.2)) := by
      have hEqInt : (fun r : ℝ≥0 ↦ (C * Real.exp (-(α * p.2))) * (C * Real.exp (-(α * r)))) =
          fun r : ℝ≥0 ↦ (C * Real.exp (-(α * p.2)) * C) * Real.exp (-(α * r)) := by
        funext r; ring
      rw [hEqInt, integral_const_mul]
      have hmul : (C * Real.exp (-(α * p.2)) * C) *
            (∫ r in Set.Ioi p.2, Real.exp (-(α * r)) ∂μ) ≤
          (C * Real.exp (-(α * p.2)) * C) * (α : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (hIoi_exp_le p.2)
          (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hC0)
      calc (C * Real.exp (-(α * p.2)) * C) * ∫ r in Set.Ioi p.2, Real.exp (-(α * r)) ∂μ
          ≤ (C * Real.exp (-(α * p.2)) * C) * (α : ℝ)⁻¹ := hmul
        _ = C * C * (α : ℝ)⁻¹ * Real.exp (-(α * p.2)) := by ring
    have hgen : |G p| ≤ C * C * (α : ℝ)⁻¹ * Real.exp (-(α * p.2)) := by
      calc |G p| = |∫ r in Set.Ioi p.2, φ p.1 p.2 * φ p.1 r ∂μ| := rfl
        _ ≤ ∫ r in Set.Ioi p.2, |φ p.1 p.2 * φ p.1 r| ∂μ := abs_integral_le_integral_abs
        _ ≤ C * C * (α : ℝ)⁻¹ * Real.exp (-(α * p.2)) := hle1.trans hle2
    exact hgen
  -- Rewrite the left-hand side using the square identity.
  have hleft : ∫ ω : FellerPath S,
        (∫ s : ℝ≥0, φ ω s ∂μ) ^ 2 ∂Q x =
      2 * ∫ ω : FellerPath S, ∫ s : ℝ≥0, G (ω, s) ∂μ ∂Q x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    exact hsq ω
  have hswap1 : ∫ ω : FellerPath S, ∫ s : ℝ≥0, G (ω, s) ∂μ ∂Q x =
      ∫ s : ℝ≥0, ∫ ω : FellerPath S, G (ω, s) ∂Q x ∂μ := by
    rw [integral_integral_swap hG_int]
  -- The inner identity for fixed `s`.
  have hswap2 (s : ℝ≥0) :
      ∫ ω : FellerPath S, G (ω, s) ∂Q x =
        ∫ r in Set.Ioi s, ∫ ω : FellerPath S, φ ω s * φ ω r ∂Q x ∂μ := by
    let J : FellerPath S × ℝ≥0 → ℝ := fun p ↦
      if s < p.2 then φ p.1 s * φ p.1 p.2 else 0
    have hJ_meas : Measurable J := by
      have hcond : MeasurableSet {p : FellerPath S × ℝ≥0 | s < p.2} :=
        measurableSet_lt measurable_const measurable_snd
      have h1 : Measurable fun p : FellerPath S × ℝ≥0 ↦ φ p.1 s :=
        hphi_meas.comp (measurable_fst.prodMk measurable_const)
      have hval : Measurable fun p : FellerPath S × ℝ≥0 ↦ φ p.1 s * φ p.1 p.2 :=
        h1.mul hphi_meas
      exact Measurable.ite hcond hval measurable_const
    have hJ_int : Integrable J ((Q x).prod μ) := by
      refine (hexp_snd.const_mul (C * C * Real.exp (-(α * s)))).mono' hJ_meas.aestronglyMeasurable ?_
      filter_upwards with p
      by_cases hp : s < p.2
      · have h1 := hphi_bound (p.1, s)
        have h2 := hphi_bound (p.1, p.2)
        have hle : |φ p.1 s * φ p.1 p.2| ≤
            (C * Real.exp (-(α * s))) * (C * Real.exp (-(α * p.2))) := by
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        dsimp only [J]; rw [ite_eq_left hp]
        calc |φ p.1 s * φ p.1 p.2| ≤ (C * Real.exp (-(α * s))) * (C * Real.exp (-(α * p.2))) := hle
          _ = C * C * Real.exp (-(α * s)) * Real.exp (-(α * p.2)) := by ring
      · dsimp only [J]; rw [ite_eq_right hp]
        have : 0 ≤ C * C * Real.exp (-(α * s)) * Real.exp (-(α * p.2)) := by positivity
        simpa using this
    have h1 : (∫ ω : FellerPath S, G (ω, s) ∂Q x) =
        ∫ ω : FellerPath S, ∫ r : ℝ≥0, J (ω, r) ∂μ ∂Q x := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [G]
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ Set.Ioi s
      · have hlt : s < r := hr
        rw [Set.indicator_of_mem hr]
        dsimp only [J]
        rw [ite_eq_left hlt]
      · have hnot : ¬ s < r := by simpa [Set.mem_Ioi] using hr
        rw [Set.indicator_of_notMem hr]
        dsimp only [J]
        rw [ite_eq_right hnot]
    rw [h1, integral_integral_swap hJ_int]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Set.Ioi s
    · have hlt : s < r := hr
      rw [Set.indicator_of_mem hr]
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [J]
      rw [ite_eq_left hlt]
    · have hnot : ¬ s < r := by simpa [Set.mem_Ioi] using hr
      rw [Set.indicator_of_notMem hr]
      have hzero : (fun ω : FellerPath S ↦ J (ω, r)) = fun _ ↦ 0 := by
        funext ω
        dsimp only [J]
        rw [ite_eq_right hnot]
      rw [hzero]
      simp
  -- Markov computation for fixed `s`.
  have hinner (s : ℝ≥0) :
      ∫ ω : FellerPath S, G (ω, s) ∂Q x =
        Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) *
          ∫ ω : FellerPath S, k (ω.1 s) * fellerPotential Q α k (ω.1 s) ∂Q x := by
    rw [hswap2 s]
    have hpoint (r : ℝ≥0) (hsr : s < r) :
        ∫ ω : FellerPath S, φ ω s * φ ω r ∂Q x =
          Real.exp (-(α * s)) * Real.exp (-(α * r)) *
            ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
              k (ω'.1 (r - s)) ∂Q (ω.1 s) ∂Q x := by
      have hr_eq : r = s + (r - s) := (add_tsub_cancel_of_le hsr.le).symm
      have h1 : (∫ ω : FellerPath S, φ ω s * φ ω r ∂Q x) =
          ∫ ω : FellerPath S, (Real.exp (-(α * s)) * Real.exp (-(α * r))) *
            (k (ω.1 s) * k (ω.1 r)) ∂Q x := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [φ]
        ring
      rw [h1, integral_const_mul]
      have h2 : (∫ ω : FellerPath S, k (ω.1 s) * k (ω.1 r) ∂Q x) =
          ∫ ω : FellerPath S, k (ω.1 s) * (∫ ω' : FellerPath S,
            k (ω'.1 (r - s)) ∂Q (ω.1 s)) ∂Q x := by
        have hfun : (fun ω : FellerPath S ↦ k (ω.1 s) * k (ω.1 r)) =
            fun ω : FellerPath S ↦ k (ω.1 s) * k (ω.1 (s + (r - s))) := by
          funext ω
          exact congrArg (fun x : ℝ≥0 ↦ k (ω.1 s) * k (ω.1 x)) hr_eq
        rw [hfun]
        exact markov_integral_mul_eval hQ hkm hkm ⟨C, hk_bound⟩ ⟨C, hk_bound⟩ s (r - s) x
      rw [h2]
    have hrewrite : (∫ r in Set.Ioi s, ∫ ω : FellerPath S, φ ω s * φ ω r ∂Q x ∂μ) =
        ∫ r in Set.Ioi s, Real.exp (-(α * s)) * (Real.exp (-(α * r)) *
          ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
            k (ω'.1 (r - s)) ∂Q (ω.1 s) ∂Q x) ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi ?_
      intro r hr
      dsimp only
      rw [hpoint r hr]
      ring
    rw [hrewrite, integral_const_mul]
    have htrans := setIntegral_Ioi_add_eq (fun r : ℝ≥0 ↦ Real.exp (-(α * r)) *
        ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
          k (ω'.1 (r - s)) ∂Q (ω.1 s) ∂Q x) s
    rw [htrans]
    have htrans2 : (∫ u : ℝ≥0, Real.exp (-((α : ℝ) * ((s + u : ℝ≥0) : ℝ))) *
          ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
            k (ω'.1 ((s + u) - s)) ∂Q (ω.1 s) ∂Q x ∂μ) =
        Real.exp (-(α * s)) * ∫ u : ℝ≥0, Real.exp (-(α * u)) *
          ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
            k (ω'.1 u) ∂Q (ω.1 s) ∂Q x ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      have hadd : Real.exp (-((α : ℝ) * ((s + u : ℝ≥0) : ℝ))) =
          Real.exp (-(α * s)) * Real.exp (-(α * u)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hadd, add_tsub_cancel_left]
      ring
    rw [htrans2]
    -- Fubini in `(ω, u)`.
    let H : FellerPath S × ℝ≥0 → ℝ := fun p ↦ k (p.1.1 s) *
      (Real.exp (-(α * p.2)) * ∫ ω' : FellerPath S, k (ω'.1 p.2) ∂Q (p.1.1 s))
    have hH_meas : Measurable H := by
      have hs_eval : Measurable fun p : FellerPath S × ℝ≥0 ↦ p.1.1 s :=
        (Kallenberg.Internal.Feller.measurable_fellerPath_eval s).comp measurable_fst
      have hk_s : Measurable fun p : FellerPath S × ℝ≥0 ↦ k (p.1.1 s) := hkm.comp hs_eval
      have hpair : Measurable fun p : FellerPath S × ℝ≥0 ↦ (p.1.1 s, p.2) :=
        hs_eval.prodMk measurable_snd
      have hE : Measurable fun p : FellerPath S × ℝ≥0 ↦
          ∫ ω' : FellerPath S, k (ω'.1 p.2) ∂Q (p.1.1 s) :=
        (measurable_evalIntegral_pair (Q := Q) (T := T) hQ hkm).comp hpair
      have hexp : Measurable fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)) := by fun_prop
      exact hk_s.mul (hexp.mul hE)
    have hH_int : Integrable H ((Q x).prod μ) := by
      refine (hexp_snd.const_mul (C * C)).mono' hH_meas.aestronglyMeasurable ?_
      filter_upwards with p
      have hk_s := hk_bound (p.1.1 s)
      have hE := abs_evalIntegral_le' hQ hk_bound p.2 (p.1.1 s)
      dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |k (p.1.1 s)| * (Real.exp (-(α * p.2)) *
            |∫ ω' : FellerPath S, k (ω'.1 p.2) ∂Q (p.1.1 s)|)
          ≤ C * (Real.exp (-(α * p.2)) * C) :=
            mul_le_mul hk_s (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)
              (by positivity) hC0
        _ = C * C * Real.exp (-(α * p.2)) := by ring
    have hHswap : (∫ u : ℝ≥0, Real.exp (-(α * u)) *
        ∫ ω : FellerPath S, k (ω.1 s) * ∫ ω' : FellerPath S,
          k (ω'.1 u) ∂Q (ω.1 s) ∂Q x ∂μ) =
        ∫ u : ℝ≥0, ∫ ω : FellerPath S, H (ω, u) ∂Q x ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [H]
      ring
    rw [hHswap, ← integral_integral_swap hH_int]
    have hmain : (∫ ω : FellerPath S, ∫ u : ℝ≥0, H (ω, u) ∂μ ∂Q x) =
        ∫ ω : FellerPath S, k (ω.1 s) * fellerPotential Q α k (ω.1 s) ∂Q x := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp only [H]
      rw [integral_const_mul]
      rfl
    rw [hmain]
    rw [← mul_assoc]
    have hexp2 : Real.exp (-(α * s)) * Real.exp (-(α * s)) =
        Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← mul_assoc, hexp2]
    rw [show -(2 * (α : ℝ) * (s : ℝ)) = -(2 * ((α : ℝ) * (s : ℝ))) by ring]
  -- Bound the inner integral.
  have hbound_inner (s : ℝ≥0) :
      |∫ ω : FellerPath S, k (ω.1 s) * fellerPotential Q α k (ω.1 s) ∂Q x| ≤
        ε * ∫ ω : FellerPath S, |k (ω.1 s)| ∂Q x := by
    let p : FellerPath S → ℝ := fun ω ↦ fellerPotential Q α k (ω.1 s)
    have hp_eq : p = fun ω ↦ volkPot Q f α h (ω.1 s) - volkPot Q f α h' (ω.1 s) := by
      funext ω
      exact fellerPotential_volkDensity_sub hQ hα hf hh hh' (ω.1 s)
    have hp_meas : Measurable p := by
      rw [hp_eq]
      exact ((volkPot_measurable hQ hf h).comp
        (Kallenberg.Internal.Feller.measurable_fellerPath_eval s)).sub
        ((volkPot_measurable hQ hf h').comp
          (Kallenberg.Internal.Feller.measurable_fellerPath_eval s))
    have hp_bound : ∀ ω, |p ω| ≤ ε := by
      intro ω
      rw [hp_eq]
      exact hε (ω.1 s)
    have hk_s_meas : Measurable fun ω : FellerPath S ↦ k (ω.1 s) :=
      hkm.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s)
    have hk_s_bound : ∀ ω : FellerPath S, |k (ω.1 s)| ≤ C := fun ω ↦ hk_bound (ω.1 s)
    have hprod_int : Integrable (fun ω : FellerPath S ↦ k (ω.1 s) * p ω) (Q x) := by
      refine integrable_of_bound (C := C * ε) hQ (hk_s_meas.mul hp_meas) ?_ x
      intro ω
      dsimp only [Pi.mul_apply]
      rw [abs_mul]
      exact mul_le_mul (hk_s_bound ω) (hp_bound ω) (abs_nonneg _) hC0
    have hkabs_int : Integrable (fun ω : FellerPath S ↦ |k (ω.1 s)|) (Q x) :=
      (integrable_of_bound (C := C) hQ hk_s_meas hk_s_bound x).abs
    have hle1 : |∫ ω : FellerPath S, k (ω.1 s) * p ω ∂Q x| ≤
        ∫ ω : FellerPath S, |k (ω.1 s) * p ω| ∂Q x := abs_integral_le_integral_abs
    have hkabs_eps_int : Integrable (fun ω : FellerPath S ↦ |k (ω.1 s)| * ε) (Q x) :=
      (hkabs_int.const_mul ε).congr (ae_of_all _ fun ω ↦ by ring)
    have hle2 : ∫ ω : FellerPath S, |k (ω.1 s) * p ω| ∂Q x ≤
        ∫ ω : FellerPath S, |k (ω.1 s)| * ε ∂Q x := by
      refine integral_mono hprod_int.abs hkabs_eps_int ?_
      intro ω
      dsimp only [Pi.abs_apply]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp_bound ω) (abs_nonneg _)
    have hle3 : ∫ ω : FellerPath S, |k (ω.1 s)| * ε ∂Q x =
        ε * ∫ ω : FellerPath S, |k (ω.1 s)| ∂Q x := by
      rw [integral_mul_const, mul_comm]
    calc |∫ ω : FellerPath S, k (ω.1 s) * p ω ∂Q x|
        ≤ ∫ ω : FellerPath S, |k (ω.1 s) * p ω| ∂Q x := hle1
      _ ≤ ∫ ω : FellerPath S, |k (ω.1 s)| * ε ∂Q x := hle2
      _ = ε * ∫ ω : FellerPath S, |k (ω.1 s)| ∂Q x := hle3
  have hG_abs_bound (s : ℝ≥0) :
      |∫ ω : FellerPath S, G (ω, s) ∂Q x| ≤
        Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) *
          (ε * ∫ ω : FellerPath S, |k (ω.1 s)| ∂Q x) := by
    rw [hinner s, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound_inner s) (Real.exp_pos _).le
  -- Integrability and final bound.
  have hInt_inner : Integrable (fun s : ℝ≥0 ↦ ∫ ω : FellerPath S, G (ω, s) ∂Q x) μ :=
    hG_int.integral_prod_right
  let A : ℝ≥0 → ℝ := fun s ↦ ∫ ω : FellerPath S, |k (ω.1 s)| ∂Q x
  have hA_meas : Measurable A := by
    have hkabs_meas : Measurable fun y : OnePoint S ↦ |k y| :=
      continuous_abs.measurable.comp hkm
    have hV := measurable_evalIntegral_pair (Q := Q) (T := T) hQ hkabs_meas
    have hpair : Measurable fun s : ℝ≥0 ↦ (x, s) := measurable_const.prodMk measurable_id
    exact hV.comp hpair
  have hA_bound : ∀ s : ℝ≥0, |A s| ≤ C := by
    intro s
    dsimp only [A]
    exact abs_evalIntegral_le' hQ (g := fun y ↦ |k y|)
      (fun y ↦ by simpa only [abs_abs] using hk_bound y) s x
  have hA_nonneg : ∀ s : ℝ≥0, 0 ≤ A s := fun s ↦ integral_nonneg fun ω ↦ abs_nonneg _
  have hα2 : (0 : ℝ≥0) < 2 * α := by positivity
  have hInt_2A_raw : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(((2 * α : ℝ≥0) : ℝ) * (s : ℝ))) * A s) μ :=
    integrable_exp_mul_of_bound hA_meas hA_bound hα2
  have hInt_2A : Integrable (fun s : ℝ≥0 ↦
      Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * A s) μ := by
    refine hInt_2A_raw.congr ?_
    filter_upwards with s
    have he : Real.exp (-(((2 * α : ℝ≥0) : ℝ) * (s : ℝ))) =
        Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) := by
      congr 1
      push_cast
      ring
    rw [he]
  have hInt_1A : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * A s) μ :=
    integrable_exp_mul_of_bound hA_meas hA_bound hα
  have hInt_g : Integrable (fun s : ℝ≥0 ↦
      Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * (ε * A s)) μ := by
    refine (hInt_2A.const_mul ε).congr ?_
    filter_upwards with s
    ring
  have hstep1 : ∫ s : ℝ≥0, ∫ ω : FellerPath S, G (ω, s) ∂Q x ∂μ ≤
      ∫ s : ℝ≥0, |∫ ω : FellerPath S, G (ω, s) ∂Q x| ∂μ :=
    integral_mono hInt_inner hInt_inner.abs (fun s ↦ le_abs_self _)
  have hstep2 : ∫ s : ℝ≥0, |∫ ω : FellerPath S, G (ω, s) ∂Q x| ∂μ ≤
      ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * (ε * A s) ∂μ :=
    integral_mono hInt_inner.abs hInt_g (fun s ↦ hG_abs_bound s)
  have hstep3 : ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * (ε * A s) ∂μ =
      ε * ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * A s ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  have hstep4 : ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * A s ∂μ ≤
      ∫ s : ℝ≥0, Real.exp (-(α * s)) * A s ∂μ := by
    refine integral_mono hInt_2A hInt_1A ?_
    intro s
    refine mul_le_mul_of_nonneg_right ?_ (hA_nonneg s)
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : (0 : ℝ) ≤ (α : ℝ) * (s : ℝ) := by positivity
    nlinarith
  have hstep5 : ∫ s : ℝ≥0, Real.exp (-(α * s)) * A s ∂μ =
      fellerPotential Q α (fun y ↦ |k y|) x := rfl
  have hstep6 : fellerPotential Q α (fun y ↦ |k y|) x ≤
      volkPot Q f α h x + volkPot Q f α h' x := by
    change fellerPotential Q α
      (fun y ↦ |(volkDensity Q f α h y : ℝ) - (volkDensity Q f α h' y : ℝ)|) x ≤ _
    exact fellerPotential_abs_volkDensity_le hQ hα hf hh hh' x
  have hfinal_abs : ∫ s : ℝ≥0, ∫ ω : FellerPath S, G (ω, s) ∂Q x ∂μ ≤ 2 * ε * K := by
    calc ∫ s : ℝ≥0, ∫ ω : FellerPath S, G (ω, s) ∂Q x ∂μ
        ≤ ∫ s : ℝ≥0, |∫ ω : FellerPath S, G (ω, s) ∂Q x| ∂μ := hstep1
      _ ≤ ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * (ε * A s) ∂μ := hstep2
      _ = ε * ∫ s : ℝ≥0, Real.exp (-(2 * ((α : ℝ) * (s : ℝ)))) * A s ∂μ := hstep3
      _ ≤ ε * ∫ s : ℝ≥0, Real.exp (-(α * s)) * A s ∂μ := by
            refine mul_le_mul_of_nonneg_left hstep4 hε0
      _ = ε * fellerPotential Q α (fun y ↦ |k y|) x := by rw [hstep5]
      _ ≤ ε * (volkPot Q f α h x + volkPot Q f α h' x) := by
            refine mul_le_mul_of_nonneg_left hstep6 hε0
      _ ≤ ε * (2 * K) := by
            refine mul_le_mul_of_nonneg_left ?_ hε0
            have h1 := volkPot_le_f hQ hα hf hh x
            have h2 := volkPot_le_f hQ hα hf hh' x
            have hfxK : f x ≤ K := (abs_le.mp (hK x)).2
            linarith
      _ = 2 * ε * K := by ring
  have hgoal_rewrite : ∫ ω : FellerPath S,
        (volkProcessInfty Q f α h ω - volkProcessInfty Q f α h' ω) ^ 2 ∂Q x =
      ∫ ω : FellerPath S, (∫ s : ℝ≥0, φ ω s ∂μ) ^ 2 ∂Q x := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [volkProcessInfty_sub_eq hQ hα hf hh hh' ω]
  rw [hgoal_rewrite, hleft, hswap1]
  linarith

/-! ### The maximum inequality -/

/-- A right-continuous process with values in a metric space, measurable at each time, is jointly
measurable up to each fixed time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous' {Ω E : Type*} {m : MeasurableSpace Ω}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {f : ℝ≥0 → Ω → E} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable (f s)) (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ f (min p.1 t) p.2 := by
  have hr (ω : Ω) : IsRightContinuous fun s ↦ f (min s t) ω := fun s ↦ by
    have h1 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici (min s t)) (min s t) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ f s ω) (f := fun s ↦ min s t) h1
      (continuous_id.min continuous_const).continuousWithinAt fun r hr ↦
        min_le_min_right t (Set.mem_Ioi.1 hr).le
  exact Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun s (p : ℝ≥0 × Ω) ↦ f (min s t) p.2)
    (fun s ↦ (hm _ (min_le_right s t)).comp measurable_snd)
    (fun p ↦ hr p.2) (ρ := fun p ↦ p.1) measurable_fst

/-- The discounted integral functional of a measurable function is adapted to the Feller
filtration. -/
private lemma measurable_setIntegral_discount {k : OnePoint S → ℝ} (hk : Measurable k) (α t : ℝ≥0) :
    Measurable[fellerFiltration S t] fun ω : FellerPath S ↦
      ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal := by
  have hEq : (fun ω : FellerPath S ↦
      ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal) =
      fun ω : FellerPath S ↦
        ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 (min s t)) ∂lebesgueNNReal := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [min_eq_left (Set.mem_Iic.1 hs)]
  rw [hEq]
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  let _ : MeasurableSpace (FellerPath S) := fellerFiltration S t
  have heval : Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.1 (min p.1 t) :=
    measurable_uncurry_of_isRightContinuous' (f := fun s (ω : FellerPath S) ↦ ω.1 s)
      (fun s hs ↦ (Kallenberg.Internal.Feller.adapted_eval s).mono ((fellerFiltration S).mono hs) le_rfl)
      fun ω ↦ ω.2.isCadlag.isRightContinuous
  have hexp : Measurable fun p : ℝ≥0 × FellerPath S ↦ Real.exp (-(α * p.1)) := by fun_prop
  exact (hexp.mul (hk.comp heval)).stronglyMeasurable.integral_prod_left'.measurable

/-- The Markov property at a deterministic time, for a bounded measurable function of the shifted
path. -/
private lemma condExp_comp_shift_ae_eq (hQ : IsFellerFamily T Q) (x : OnePoint S) (t : ℝ≥0)
    {ξ : FellerPath S → ℝ} (hξ : Measurable ξ) (hbdd : ∃ C, ∀ ω, |ξ ω| ≤ C) :
    (Q x)[fun ω : FellerPath S ↦ ξ (ω.shift t) | fellerFiltration S t] =ᵐ[Q x]
      fun ω ↦ ∫ ω', ξ ω' ∂Q (ω.1 t) := by
  let τ : FellerPath S → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime (fellerFiltration S) τ := isStoppingTime_const (fellerFiltration S) t
  have hτ_amb : hτ.ambientSpace = fellerFiltration S t := by
    obtain ⟨_, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (fellerFiltration S) t
    exact hh
  have hsm := Kallenberg.Internal.Feller.condExp_comp_fellerShift_ae_eq (T := T) (Q := Q) hQ
    (Measure.dirac x) hτ (σ := fun _ ↦ t) (fun _ _ ↦ rfl) hξ hbdd
  rw [Measure.dirac_bind Q.measurable] at hsm
  have hfun : ({y : FellerPath S | τ y ≠ ⊤}.indicator fun y ↦ ξ (y.shift t)) =
      fun ω : FellerPath S ↦ ξ (ω.shift t) := by
    funext y
    exact Set.indicator_of_mem (show τ y ≠ ⊤ from WithTop.coe_ne_top) _
  rw [hfun, hτ_amb] at hsm
  filter_upwards [hsm] with y hy
  exact hy WithTop.coe_ne_top

/-- The path of the canonical process is measurable in time. -/
private lemma measurable_path_eval (ω : FellerPath S) : Measurable fun s : ℝ≥0 ↦ ω.1 s :=
  (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp
    (measurable_id.prodMk measurable_const)

/-- The terminal value of the discounted functional is its value at time `t`, plus the discounted
terminal value for the path shifted by `t`. -/
private lemma integral_discount_eq_add_shift {k : OnePoint S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ y, |k y| ≤ C) {α : ℝ≥0} (hα : 0 < α) (t : ℝ≥0) (ω : FellerPath S) :
    ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal =
      ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal +
        Real.exp (-(α * t)) *
          ∫ s : ℝ≥0, Real.exp (-(α * s)) * k ((ω.shift t).1 s) ∂lebesgueNNReal := by
  have hint : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * k (ω.1 s)) lebesgueNNReal :=
    integrable_exp_mul_of_bound (hk.comp (measurable_path_eval ω)) (fun s ↦ hC (ω.1 s)) hα
  rw [← integral_add_compl (measurableSet_Iic (a := t)) hint, Set.compl_Iic,
    setIntegral_Ioi_add_eq, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [Kallenberg.Internal.Feller.fellerShift_apply, ← mul_assoc, ← Real.exp_add, add_comm s t]
  congr 2
  push_cast
  ring

/-- The terminal value of the discounted functional is measurable. -/
private lemma measurable_integral_discount {k : OnePoint S → ℝ} (hk : Measurable k) (α : ℝ≥0) :
    Measurable fun ω : FellerPath S ↦
      ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal := by
  have hexp : Measurable fun p : ℝ≥0 × FellerPath S ↦ Real.exp (-(α * p.1)) := by fun_prop
  exact (hexp.mul (hk.comp (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift
    (S := S)).1)).stronglyMeasurable.integral_prod_left'.measurable

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
/-- The terminal value of the discounted functional of a bounded function is bounded. -/
private lemma abs_integral_discount_le {k : OnePoint S → ℝ} {C : ℝ}
    (hC : ∀ y, |k y| ≤ C) {α : ℝ≥0} (hα : 0 < α) (ω : FellerPath S) :
    |∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal| ≤ C * (α : ℝ)⁻¹ := by
  rw [← integral_exp_neg_mul' hα, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_exp_neg_mul' hα).const_mul C)
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le

/-- The mean of the terminal value of the discounted functional is the potential. -/
private lemma integral_integral_discount (hQ : IsFellerFamily T Q) {k : OnePoint S → ℝ}
    (hk : Measurable k) {C : ℝ} (hC : ∀ y, |k y| ≤ C) {α : ℝ≥0} (hα : 0 < α) (x : OnePoint S) :
    ∫ ω : FellerPath S, ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal ∂Q x =
      fellerPotential Q α k x := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  have hmeas : Measurable fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)) * k (p.1.1 p.2) := by
    have hexp : Measurable fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)) := by fun_prop
    exact hexp.mul (hk.comp
      ((Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp measurable_swap))
  have hdom : Integrable (fun p : FellerPath S × ℝ≥0 ↦ C * Real.exp (-(α * p.2)))
      ((Q x).prod lebesgueNNReal) :=
    (integrable_const (μ := Q x) C).mul_prod (integrable_exp_neg_mul' hα)
  have hint : Integrable (fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)) * k (p.1.1 p.2))
      ((Q x).prod lebesgueNNReal) := by
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  rw [integral_integral_swap (f := fun (ω : FellerPath S) (s : ℝ≥0) ↦
    Real.exp (-(α * s)) * k (ω.1 s)) hint]
  unfold fellerPotential
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  exact integral_const_mul _ _

/-- The closed martingale of the discounted functional: the conditional expectation of the terminal
value given `𝓕_t` is the value at `t`, plus the discounted potential at `X_t`. -/
private lemma condExp_integral_discount_ae_eq (hQ : IsFellerFamily T Q) {k : OnePoint S → ℝ}
    (hk : Measurable k) {C : ℝ} (hC : ∀ y, |k y| ≤ C) {α : ℝ≥0} (hα : 0 < α) (x : OnePoint S)
    (t : ℝ≥0) :
    (Q x)[fun ω : FellerPath S ↦ ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal |
        fellerFiltration S t] =ᵐ[Q x]
      fun ω ↦ ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal +
        Real.exp (-(α * t)) * fellerPotential Q α k (ω.1 t) := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  let D : FellerPath S → ℝ := fun ω ↦
    ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal
  let d : FellerPath S → ℝ := fun ω ↦
    ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal
  let R : FellerPath S → ℝ := fun ω ↦ D (ω.shift t)
  have hDm : Measurable D := measurable_integral_discount hk α
  have hDb : ∀ ω, |D ω| ≤ C * (α : ℝ)⁻¹ := abs_integral_discount_le hC hα
  have hshift : Measurable fun ω : FellerPath S ↦ ω.shift t :=
    (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).2.comp
      (measurable_const.prodMk measurable_id)
  have hDint : Integrable D (Q x) := integrable_of_bound hQ hDm hDb x
  have hRint : Integrable R (Q x) :=
    integrable_of_bound hQ (hDm.comp hshift) (fun ω ↦ hDb (ω.shift t)) x
  have hsplit : D = d + Real.exp (-(α * t)) • R := by
    funext ω
    exact integral_discount_eq_add_shift hk hC hα t ω
  have hdm : Measurable[fellerFiltration S t] d := measurable_setIntegral_discount hk α t
  have hdint : Integrable d (Q x) := by
    have h : d = D - Real.exp (-(α * t)) • R := by rw [hsplit]; abel
    rw [h]
    exact hDint.sub (hRint.smul _)
  have h1 : (Q x)[D | fellerFiltration S t] =ᵐ[Q x]
      (Q x)[d | fellerFiltration S t] + (Q x)[Real.exp (-(α * t)) • R | fellerFiltration S t] := by
    rw [hsplit]
    exact condExp_add hdint (hRint.smul _) _
  have h2 : (Q x)[d | fellerFiltration S t] = d :=
    condExp_of_stronglyMeasurable ((fellerFiltration S).le t) hdm.stronglyMeasurable hdint
  have h3 : (Q x)[Real.exp (-(α * t)) • R | fellerFiltration S t] =ᵐ[Q x]
      Real.exp (-(α * t)) • (Q x)[R | fellerFiltration S t] := condExp_smul _ _ _
  have h4 : (Q x)[R | fellerFiltration S t] =ᵐ[Q x] fun ω ↦ ∫ ω', D ω' ∂Q (ω.1 t) :=
    condExp_comp_shift_ae_eq hQ x t hDm ⟨_, hDb⟩
  filter_upwards [h1, h3, h4] with ω hω1 hω3 hω4
  have hω1' : (Q x)[D | fellerFiltration S t] ω = (Q x)[d | fellerFiltration S t] ω +
      (Q x)[Real.exp (-(α * t)) • R | fellerFiltration S t] ω := hω1
  have hω3' : (Q x)[Real.exp (-(α * t)) • R | fellerFiltration S t] ω =
      Real.exp (-(α * t)) * (Q x)[R | fellerFiltration S t] ω := hω3
  change (Q x)[D | fellerFiltration S t] ω = d ω + _
  rw [hω1', h2, hω3', hω4, integral_integral_discount hQ hk hC hα]

/-- Doob's inequality in `L²` for a closed martingale, along the rational times. -/
private lemma lintegral_iSup_condExp_sq_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) (D : Ω → ℝ) :
    ∫⁻ ω, ⨆ q : ℚ≥0, ‖P[D | 𝓕 (q : ℝ≥0)] ω‖ₑ ^ 2 ∂P ≤ 4 * eLpNorm D 2 P ^ 2 := by
  let 𝓖 : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun q r hqr ↦ 𝓕.mono (by exact_mod_cast hqr)
      le' := fun q ↦ 𝓕.le _ }
  let N : ℚ≥0 → Ω → ℝ := fun q ↦ P[D | 𝓖 q]
  have hN : Martingale N 𝓖 P := martingale_condExp D 𝓖 P
  have hNm (q : ℚ≥0) : Measurable fun ω ↦ ‖N q ω‖ₑ :=
    ((stronglyMeasurable_condExp (μ := P) (f := D) (m := 𝓖 q)).mono (𝓖.le q)).measurable.enorm
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ s ≤ (n : ℚ≥0), ‖N s ω‖ₑ
  have hFm (n : ℕ) : Measurable (F n) :=
    Measurable.iSup fun s ↦ Measurable.iSup fun _ ↦ hNm s
  have hFmono : Monotone F := fun a b hab ω ↦
    iSup_mono fun s ↦ iSup_le fun hs ↦
      le_iSup_of_le (hs.trans (by exact_mod_cast hab)) le_rfl
  have hle (n : ℕ) : ∫⁻ ω, F n ω ^ 2 ∂P ≤ 4 * eLpNorm D 2 P ^ 2 := by
    have h := Kallenberg.eLpNorm_iSup_enorm_le hN (p := 2) (q := 2) (by norm_num) (by norm_num)
      (by norm_num) (n : ℚ≥0)
    rw [ENNReal.ofReal_ofNat] at h
    have h2 : eLpNorm (F n) 2 P ≤ 2 * eLpNorm D 2 P :=
      h.trans (mul_le_mul_right (eLpNorm_condExp_le_eLpNorm D (by norm_num)) 2)
    have h3 : eLpNorm (F n) 2 P ^ 2 = ∫⁻ ω, F n ω ^ 2 ∂P := by
      have := eLpNorm_nnreal_pow_eq_lintegral (f := F n) (μ := P) (p := 2) (by norm_num)
      simpa using this (hFm n).aestronglyMeasurable
    calc ∫⁻ ω, F n ω ^ 2 ∂P = eLpNorm (F n) 2 P ^ 2 := h3.symm
      _ ≤ (2 * eLpNorm D 2 P) ^ 2 := pow_le_pow_left' h2 2
      _ = 4 * eLpNorm D 2 P ^ 2 := by rw [mul_pow]; norm_num
  calc ∫⁻ ω, ⨆ q : ℚ≥0, ‖P[D | 𝓕 (q : ℝ≥0)] ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ⨆ n, F n ω ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ iSup_le fun q ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge q
        refine le_iSup_of_le n (pow_le_pow_left' ?_ 2)
        exact le_iSup₂_of_le (f := fun s (_ : s ≤ (n : ℚ≥0)) ↦ ‖N s ω‖ₑ) q hn le_rfl
    _ = ⨆ n, ∫⁻ ω, F n ω ^ 2 ∂P :=
        lintegral_iSup (fun n ↦ (hFm n).pow_const 2) fun a b hab ω ↦
          pow_le_pow_left' (hFmono hab ω) 2
    _ ≤ 4 * eLpNorm D 2 P ^ 2 := iSup_le hle

/-- The discounted functional `a^h` of the approximating density has continuous paths. -/
theorem volkProcess_continuous (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h : ℝ≥0} (hh : 0 < h) (ω : FellerPath S) :
    Continuous fun t ↦ volkProcess Q f α h t ω := by
  obtain ⟨C, hC⟩ := volkDensity_exists_le hQ hf hh
  have hm : Measurable fun s : ℝ≥0 ↦
      Real.exp (-(α * s)) * (volkDensity Q f α h (ω.1 s) : ℝ) := by
    have hexp : Measurable fun s : ℝ≥0 ↦ Real.exp (-(α * s)) := by fun_prop
    exact hexp.mul ((volkDensity_measurable hQ hf h).coe_nnreal_real.comp (measurable_path_eval ω))
  refine Kallenberg.Internal.Feller.continuous_setIntegral_Iic hm (C := (C : ℝ)) fun s ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (NNReal.coe_nonneg _)]
  have h1 : Real.exp (-(α * s)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc Real.exp (-(α * s)) * (volkDensity Q f α h (ω.1 s) : ℝ) ≤ 1 * (C : ℝ) :=
        mul_le_mul h1 (by exact_mod_cast hC (ω.1 s)) (NNReal.coe_nonneg _) zero_le_one
    _ = C := one_mul _

/-- The discounted functional `a^h` of the approximating density is adapted to the Feller
filtration. -/
theorem volkProcess_adapted (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) (h : ℝ≥0) :
    Adapted (fellerFiltration S) (volkProcess Q f α h) := fun t ↦
  measurable_setIntegral_discount (volkDensity_measurable hQ hf h).coe_nnreal_real α t

/-- The supremum over all times of `|a^h_t - a^{h'}_t|²` is the supremum over the rational
times. -/
theorem iSup_enorm_volkProcess_sub_sq_eq (hQ : IsFellerFamily T Q) {α : ℝ≥0} {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    (ω : FellerPath S) :
    ⨆ t : ℝ≥0, ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2 =
      ⨆ q : ℚ≥0, ‖volkProcess Q f α h (q : ℝ≥0) ω - volkProcess Q f α h' (q : ℝ≥0) ω‖ₑ ^ 2 := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun q ↦ le_iSup (fun t : ℝ≥0 ↦
    ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2) (q : ℝ≥0))
  have hcont : Continuous fun t : ℝ≥0 ↦
      ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp
      ((volkProcess_continuous hQ hf hh ω).sub (volkProcess_continuous hQ hf hh' ω)).enorm
  exact Kallenberg.Internal.LevyProcesses.denseRange_nnratCast.induction_on t
    (isClosed_le hcont continuous_const) fun q ↦ le_iSup (fun q : ℚ≥0 ↦
      ‖volkProcess Q f α h (q : ℝ≥0) ω - volkProcess Q f α h' (q : ℝ≥0) ω‖ₑ ^ 2) q

/-- The supremum over all times of `|a^h_t - a^{h'}_t|²` is measurable. -/
theorem measurable_iSup_enorm_volkProcess_sub_sq (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f) {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h') :
    Measurable fun ω : FellerPath S ↦
      ⨆ t : ℝ≥0, ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2 := by
  simp_rw [iSup_enorm_volkProcess_sub_sq_eq hQ hf hh hh']
  refine Measurable.iSup fun q ↦ Measurable.pow_const (Measurable.enorm ?_) 2
  exact ((volkProcess_adapted hQ hf h _).mono ((fellerFiltration S).le _) le_rfl).sub
    ((volkProcess_adapted hQ hf h' _).mono ((fellerFiltration S).le _) le_rfl)

/-- [kallenberg2021], Theorem 29.23, the maximum inequality of the proof: if `|f| ≤ K` and the
potentials of the two approximating densities differ by at most `ε`, then for every initial state
`E_x sup_t |a^h_t - a^{h'}_t|² ≤ 32 ε K + 2 ε²`. -/
theorem lintegral_iSup_volkProcess_sub_sq_le (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
      (fun ω ↦ terminalTime ω.1) α f)
    {h h' : ℝ≥0} (hh : 0 < h) (hh' : 0 < h')
    {K ε : ℝ} (hK : ∀ y, |f y| ≤ K)
    (hε : ∀ y, |volkPot Q f α h y - volkPot Q f α h' y| ≤ ε)
    (x : OnePoint S) :
    ∫⁻ ω : FellerPath S,
        ⨆ t : ℝ≥0, ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2 ∂Q x ≤
      ENNReal.ofReal (32 * ε * K + 2 * ε ^ 2) := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε OnePoint.infty)
  have hK0 : 0 ≤ K := nonneg_of_abs_bound' hK
  let k : OnePoint S → ℝ := fun y ↦ (volkDensity Q f α h y : ℝ) - (volkDensity Q f α h' y : ℝ)
  have hk : Measurable k := (volkDensity_measurable hQ hf h).coe_nnreal_real.sub
    (volkDensity_measurable hQ hf h').coe_nnreal_real
  obtain ⟨C₁, hC₁⟩ := volkDensity_exists_le hQ hf hh
  obtain ⟨C₂, hC₂⟩ := volkDensity_exists_le hQ hf hh'
  have hC : ∀ y, |k y| ≤ (C₁ : ℝ) + C₂ := fun y ↦ by
    have h1 : (volkDensity Q f α h y : ℝ) ≤ C₁ := by exact_mod_cast hC₁ y
    have h2 : (volkDensity Q f α h' y : ℝ) ≤ C₂ := by exact_mod_cast hC₂ y
    have h3 : (0 : ℝ) ≤ volkDensity Q f α h y := NNReal.coe_nonneg _
    have h4 : (0 : ℝ) ≤ volkDensity Q f α h' y := NNReal.coe_nonneg _
    exact abs_le.2 ⟨by dsimp only [k]; linarith, by dsimp only [k]; linarith⟩
  let D : FellerPath S → ℝ := fun ω ↦
    ∫ s : ℝ≥0, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal
  have hDm : Measurable D := measurable_integral_discount hk α
  have hDb : ∀ ω, |D ω| ≤ ((C₁ : ℝ) + C₂) * (α : ℝ)⁻¹ := abs_integral_discount_le hC hα
  -- The difference of the two functionals.
  have hd (t : ℝ≥0) (ω : FellerPath S) :
      volkProcess Q f α h t ω - volkProcess Q f α h' t ω =
        ∫ s in Set.Iic t, Real.exp (-(α * s)) * k (ω.1 s) ∂lebesgueNNReal := by
    unfold volkProcess
    rw [← integral_sub (integrable_volkProcessInfty hQ hα hf hh ω).integrableOn
      (integrable_volkProcessInfty hQ hα hf hh' ω).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact (mul_sub _ _ _).symm
  -- Comparison with the closed martingale.
  have hae : ∀ᵐ ω ∂Q x, ∀ q : ℚ≥0,
      ‖volkProcess Q f α h (q : ℝ≥0) ω - volkProcess Q f α h' (q : ℝ≥0) ω‖ₑ ^ 2 ≤
        2 * ‖(Q x)[D | fellerFiltration S (q : ℝ≥0)] ω‖ₑ ^ 2 + ENNReal.ofReal (2 * ε ^ 2) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [condExp_integral_discount_ae_eq hQ hk hC hα x (q : ℝ≥0)] with ω hω
    have hω' : (Q x)[D | fellerFiltration S (q : ℝ≥0)] ω =
        (volkProcess Q f α h (q : ℝ≥0) ω - volkProcess Q f α h' (q : ℝ≥0) ω) +
          Real.exp (-(α * (q : ℝ≥0))) * fellerPotential Q α k (ω.1 (q : ℝ≥0)) := by
      rw [hd]
      exact hω
    set a : ℝ := volkProcess Q f α h (q : ℝ≥0) ω - volkProcess Q f α h' (q : ℝ≥0) ω
    set n : ℝ := (Q x)[D | fellerFiltration S (q : ℝ≥0)] ω
    set r : ℝ := Real.exp (-(α * (q : ℝ≥0))) * fellerPotential Q α k (ω.1 (q : ℝ≥0)) with hr
    have hrε : |r| ≤ ε := by
      have h1 : Real.exp (-(α * (q : ℝ≥0))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have h2 : |fellerPotential Q α k (ω.1 (q : ℝ≥0))| ≤ ε := by
        rw [fellerPotential_volkDensity_sub hQ hα hf hh hh']
        exact hε _
      rw [hr, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (one_mul ε).le
    have hr2 : r ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 hrε).1 (abs_le.1 hrε).2
    have hreal : a ^ 2 ≤ 2 * n ^ 2 + 2 * ε ^ 2 := by
      have ha : a = n - r := by rw [hω']; ring
      rw [ha]
      nlinarith [sq_nonneg (n + r)]
    have henorm (u : ℝ) : ‖u‖ₑ ^ 2 = ENNReal.ofReal (u ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg u), sq_abs]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [henorm, henorm, h2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- The `L²` norm of the terminal value.
  have hD2 : eLpNorm D 2 (Q x) ^ 2 ≤ ENNReal.ofReal (4 * ε * K) := by
    have h1 : eLpNorm D 2 (Q x) ^ 2 = ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂Q x := by
      have h := eLpNorm_nnreal_pow_eq_lintegral (f := D) (μ := Q x) (p := 2) (by norm_num)
      have h' : eLpNorm D 2 (Q x) ^ 2 = ∫⁻ ω, ‖D ω‖ₑ ^ 2 ∂Q x := by
        simpa using h hDm.aestronglyMeasurable
      rw [h']
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hint : Integrable (fun ω ↦ D ω ^ 2) (Q x) := by
      refine integrable_of_bound hQ (hDm.pow_const 2)
        (C := (((C₁ : ℝ) + C₂) * (α : ℝ)⁻¹) ^ 2) (fun ω ↦ ?_) x
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_) (volkProcessInfty_sub_sq_le hQ hα hf hh hh' hK hε x)
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [volkProcessInfty_sub_eq hQ hα hf hh hh' ω]
  have hNm (q : ℚ≥0) : Measurable fun ω ↦ ‖(Q x)[D | fellerFiltration S (q : ℝ≥0)] ω‖ₑ ^ 2 :=
    ((stronglyMeasurable_condExp (μ := Q x) (f := D) (m := fellerFiltration S (q : ℝ≥0))).mono
      ((fellerFiltration S).le _)).measurable.enorm.pow_const 2
  calc ∫⁻ ω : FellerPath S,
        ⨆ t : ℝ≥0, ‖volkProcess Q f α h t ω - volkProcess Q f α h' t ω‖ₑ ^ 2 ∂Q x
      ≤ ∫⁻ ω, (2 * (⨆ q : ℚ≥0, ‖(Q x)[D | fellerFiltration S (q : ℝ≥0)] ω‖ₑ ^ 2) +
          ENNReal.ofReal (2 * ε ^ 2)) ∂Q x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        rw [iSup_enorm_volkProcess_sub_sq_eq hQ hf hh hh' ω]
        refine iSup_le fun q ↦ (hω q).trans ?_
        gcongr
        exact le_iSup (fun q : ℚ≥0 ↦ ‖(Q x)[D | fellerFiltration S (q : ℝ≥0)] ω‖ₑ ^ 2) q
    _ = 2 * ∫⁻ ω, ⨆ q : ℚ≥0, ‖(Q x)[D | fellerFiltration S (q : ℝ≥0)] ω‖ₑ ^ 2 ∂Q x +
          ENNReal.ofReal (2 * ε ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (Measurable.iSup hNm),
          lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * (4 * ENNReal.ofReal (4 * ε * K)) + ENNReal.ofReal (2 * ε ^ 2) := by
        gcongr
        refine (lintegral_iSup_condExp_sq_le (fellerFiltration S) D).trans ?_
        gcongr
    _ = ENNReal.ofReal (32 * ε * K + 2 * ε ^ 2) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
        have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
        rw [h2, h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Feller

end Kallenberg.Internal.LocalTime
