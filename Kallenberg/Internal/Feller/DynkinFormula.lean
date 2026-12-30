/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.ResolventSupermartingale
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Martingale.ContinuousTime
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results ([kallenberg2021], 17.21: Dynkin's martingale and formula)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dynkin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### Integrals over initial intervals of the half-line -/

section HalfLine

/-- The interval `[0, t]` has finite Lebesgue measure. -/
theorem lebesgueNNReal_Iic_lt_top (t : ℝ≥0) : lebesgueNNReal (Set.Iic t) < ∞ := by
  have hsub : Set.Iic t ⊆ Set.Ico 0 (t + 1) := fun s hs ↦ ⟨zero_le, (Set.mem_Iic.1 hs).trans_lt (lt_add_one t)⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
  exact tsub_le_self.trans_lt ENNReal.coe_lt_top

/-- Lebesgue measure on `[0, t]` is finite. -/
theorem isFiniteMeasure_restrict_Iic_lebesgueNNReal (t : ℝ≥0) : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Iic t)) :=
  isFiniteMeasure_restrict.2 (lebesgueNNReal_Iic_lt_top t).ne

/-- A right-continuous real function on the half-line is measurable. -/
theorem measurable_of_isRightContinuous_nnreal {y : ℝ≥0 → ℝ} (hy : IsRightContinuous y) : Measurable y :=
  measurable_of_rightContinuous fun t ↦ continuousWithinAt_Ioi_iff_Ici.1 (hy t)

/-- A bounded, measurable function is integrable on `[0, t]`. -/
private lemma integrableOn_Iic_of_bounded {y : ℝ≥0 → ℝ} (hy : Measurable y) {C : ℝ} (hC : ∀ s, |y s| ≤ C) (t : ℝ≥0) :
    IntegrableOn y (Set.Iic t) lebesgueNNReal := by
  have hfin := isFiniteMeasure_restrict_Iic_lebesgueNNReal t
  exact Integrable.of_bound hy.aestronglyMeasurable C (ae_of_all _ hC)

private lemma intervalIntegrable_toNNReal {y : ℝ≥0 → ℝ} (hy : Measurable y) {C : ℝ} (hC : ∀ s, |y s| ≤ C) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ y r.toNNReal) volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' (hy.comp measurable_real_toNNReal).aestronglyMeasurable
    (ae_of_all _ fun r ↦ hC r.toNNReal)

private lemma setIntegral_Iic_eq_intervalIntegral (y : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Iic t, y s ∂lebesgueNNReal = ∫ r in 0..(t : ℝ), y r.toNNReal := by
  rw [← integral_indicator measurableSet_Iic]
  simpa only [Real.toNNReal_coe] using integral_indicator_Iic_lebesgueNNReal (fun r : ℝ ↦ y r.toNNReal) t

/-- The integral of a bounded, measurable function over `[0, t]`, minus the integral over `[0, s]`,
is the integral over `[0, t - s]` of the function shifted by `s`. -/
theorem setIntegral_Iic_sub_setIntegral_Iic {y : ℝ≥0 → ℝ} (hy : Measurable y) {C : ℝ} (hC : ∀ s, |y s| ≤ C) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫ u in Set.Iic t, y u ∂lebesgueNNReal - ∫ u in Set.Iic s, y u ∂lebesgueNNReal =
      ∫ u in Set.Iic (t - s), y (s + u) ∂lebesgueNNReal := by
  rw [setIntegral_Iic_eq_intervalIntegral, setIntegral_Iic_eq_intervalIntegral,
    setIntegral_Iic_eq_intervalIntegral (fun u ↦ y (s + u)),
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_toNNReal hy hC _ _) (intervalIntegrable_toNNReal hy hC _ _)]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := ((t - s : ℝ≥0) : ℝ)) (fun r : ℝ ↦ y r.toNNReal) (s : ℝ)
  rw [NNReal.coe_sub hst, add_zero, add_sub_cancel] at h
  rw [← h, NNReal.coe_sub hst]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at hr
  rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]

/-- The integral of a bounded, measurable function over `[0, t]` is continuous in `t`. -/
theorem continuous_setIntegral_Iic {y : ℝ≥0 → ℝ} (hy : Measurable y) {C : ℝ} (hC : ∀ s, |y s| ≤ C) :
    Continuous fun t ↦ ∫ s in Set.Iic t, y s ∂lebesgueNNReal := by
  simp only [setIntegral_Iic_eq_intervalIntegral]
  exact (intervalIntegral.continuous_primitive (intervalIntegrable_toNNReal hy hC) 0).comp NNReal.continuous_coe

end HalfLine

/-! ### Measurability of right-continuous processes and of their integrals -/

section Measurability

variable {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ}

/-- A real process with right-continuous paths is jointly measurable in the time and in `ω`. -/
theorem measurable_uncurry_of_isRightContinuous (hY : ∀ t, Measurable (Y t)) (hrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ Y p.1 p.2 :=
  Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (Y := fun t (p : ℝ≥0 × Ω) ↦ Y t p.2)
    (fun t ↦ (hY t).comp measurable_snd) (fun p ↦ hrc p.2) measurable_fst

/-- Let `Y` be a real process with right-continuous paths. If the `Y s`, for `s ≤ t`, are measurable
for some σ-field, then so is `∫_0^t Y_s ds`. -/
theorem measurable_setIntegral_Iic {t : ℝ≥0} (hY : ∀ s ≤ t, Measurable (Y s)) (hrc : ∀ ω, IsRightContinuous fun s ↦ Y s ω) :
    Measurable fun ω ↦ ∫ s in Set.Iic t, Y s ω ∂lebesgueNNReal := by
  have hfin := isFiniteMeasure_restrict_Iic_lebesgueNNReal t
  have hrc' : ∀ ω, IsRightContinuous fun s ↦ Y (min s t) ω := fun ω s ↦ by
    rcases lt_or_ge s t with hst | hst
    · refine (hrc ω s).congr_of_eventuallyEq ?_ (by rw [min_eq_left hst.le])
      filter_upwards [Ioo_mem_nhdsGT hst] with u hu
      rw [min_eq_left hu.2.le]
    · refine (continuousWithinAt_const (b := Y t ω)).congr_of_eventuallyEq ?_ (by rw [min_eq_right hst])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [min_eq_right (hst.trans (le_of_lt hu))]
  have h1 := measurable_uncurry_of_isRightContinuous (Y := fun s ω ↦ Y (min s t) ω) (fun s ↦ hY _ (min_le_right _ _)) hrc'
  have h2 : (fun ω ↦ ∫ s in Set.Iic t, Y s ω ∂lebesgueNNReal) =
      fun ω ↦ ∫ s in Set.Iic t, Y (min s t) ω ∂lebesgueNNReal := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    simp only [min_eq_left (Set.mem_Iic.1 hs)]
  rw [h2]
  exact h1.stronglyMeasurable.integral_prod_left'.measurable

/-- The value `0` being used where an optional time is infinite, an optional time is measurable. -/
theorem measurable_untopD_of_isStoppingTime {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ (τ ω).untopD 0 :=
  hτ.measurable'.untopD 0

end Measurability

/-! ### Dynkin's martingale -/

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Check of `dynkinProcess`: along a right-continuous path, `A f(x_s)` is integrable on `[0, t]`,
so that the integral has its usual meaning. The process starts from `0`. -/
theorem integrableOn_generator_and_dynkinProcess_zero (f : (semigroupGenerator T).domain) {x : ℝ≥0 → OnePoint S}
    (hx : IsRightContinuous x) :
    (∀ t, IntegrableOn (fun s ↦ (semigroupGenerator T f).toOnePoint (x s)) (Set.Iic t) lebesgueNNReal) ∧
      dynkinProcess T f x 0 = 0 := by
  constructor
  · exact integrableOn_Iic_of_bounded (measurable_of_isRightContinuous_nnreal
      (hx.continuous_comp (semigroupGenerator T f).toOnePoint.continuous)) fun s ↦ abs_toOnePoint_le _ _
  · have h0 : Set.Iic (0 : ℝ≥0) = {0} := by
      ext s
      simp
    have h1 : lebesgueNNReal.restrict (Set.Iic (0 : ℝ≥0)) = 0 := by
      rw [h0, Measure.restrict_eq_zero, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
    rw [dynkinProcess, h1, integral_zero_measure, sub_self, sub_zero]

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Step for [kallenberg2021], Lemma 17.21: at every point `y` of `S ∪ {∞}`,
`∫_0^h T_u A f (y) du = T_h f (y) - f (y)`, for `f` in the domain of the generator `A`. -/
theorem setIntegral_semigroup_generator_toOnePoint (hT : IsFellerSemigroup T) (f : (semigroupGenerator T).domain) (h : ℝ≥0)
    (y : OnePoint S) :
    ∫ u in Set.Iic h, (T u (semigroupGenerator T f)).toOnePoint y ∂lebesgueNNReal =
      (T h f).toOnePoint y - (f : C₀(S, ℝ)).toOnePoint y := by
  have hfin := isFiniteMeasure_restrict_Iic_lebesgueNNReal h
  have hint : Integrable (fun u ↦ T u (semigroupGenerator T f)) (lebesgueNNReal.restrict (Set.Iic h)) :=
    Integrable.of_bound (stronglyMeasurable_semigroup hT _).aestronglyMeasurable ‖semigroupGenerator T f‖
      (ae_of_all _ fun u ↦ norm_semigroup_le hT _ u)
  have h1 := (evalOnePointCLM y).integral_comp_comm hint
  rw [← (continuous_and_sub_eq_integral hT).2 f h, map_sub] at h1
  exact h1

section Dynkin

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → OnePoint S}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [IsProbabilityMeasure P] in
private lemma measurable_of_isFellerProcess (hX : IsFellerProcess T X 𝓕 P) (t : ℝ≥0) : Measurable[𝓕 t] (X t) := by
  obtain ⟨μ, -, hk⟩ := hX.exists_kernels
  exact hk.adapted t

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A function `f ∈ C₀(S)`, extended by `0`, of a Feller process at a fixed time is integrable. -/
theorem integrable_toOnePoint_comp (hX : IsFellerProcess T X 𝓕 P) (f : C₀(S, ℝ)) (t : ℝ≥0) :
    Integrable (fun ω ↦ f.toOnePoint (X t ω)) P :=
  Integrable.of_bound (f.toOnePoint.continuous.measurable.comp
    ((measurable_of_isFellerProcess hX t).mono (𝓕.le t) le_rfl)).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω ↦ abs_toOnePoint_le f (X t ω))

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For an event `A` of `𝓕 s`, `E[f(X (s + h)); A] = E[T_h f (X s); A]`. -/
theorem setIntegral_toOnePoint_add (hX : IsFellerProcess T X 𝓕 P) (f : C₀(S, ℝ)) (s h : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, f.toOnePoint (X (s + h) ω) ∂P = ∫ ω in A, (T h f).toOnePoint (X s ω) ∂P := by
  have h1 := condExp_toOnePoint_ae_eq hX (le_self_add : s ≤ s + h) f
  rw [add_tsub_cancel_left] at h1
  rw [← setIntegral_condExp (𝓕.le s) (integrable_toOnePoint_comp hX f (s + h)) hA]
  exact setIntegral_congr_ae (𝓕.le s A hA) (h1.mono fun ω hω _ ↦ hω)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Along a right-continuous path, `M^f` is right-continuous. -/
theorem isRightContinuous_dynkinProcess (f : (semigroupGenerator T).domain) {x : ℝ≥0 → OnePoint S} (hx : IsRightContinuous x) :
    IsRightContinuous (dynkinProcess T f x) := by
  intro t
  have h1 : ContinuousWithinAt (fun t ↦ (f : C₀(S, ℝ)).toOnePoint (x t)) (Set.Ioi t) t :=
    hx.continuous_comp (f : C₀(S, ℝ)).toOnePoint.continuous t
  have h2 := continuous_setIntegral_Iic (measurable_of_isRightContinuous_nnreal
      (hx.continuous_comp (semigroupGenerator T f).toOnePoint.continuous)) fun s ↦ abs_toOnePoint_le _ (x s)
  exact (h1.sub continuousWithinAt_const).sub h2.continuousWithinAt

omit [LocallyCompactSpace S] [SecondCountableTopology S] [IsProbabilityMeasure P] in
/-- For a Feller process with right-continuous paths, `M^f` is adapted. -/
theorem measurable_dynkinProcess (hX : IsFellerProcess T X 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ dynkinProcess T f (fun s ↦ X s ω) t := by
  have h1 (g : C₀(S, ℝ)) (s : ℝ≥0) (hs : s ≤ t) : Measurable[𝓕 t] fun ω ↦ g.toOnePoint (X s ω) :=
    g.toOnePoint.continuous.measurable.comp ((measurable_of_isFellerProcess hX s).mono (𝓕.mono hs) le_rfl)
  have h2 : Measurable[𝓕 t] fun ω ↦ ∫ s in Set.Iic t, (semigroupGenerator T f).toOnePoint (X s ω) ∂lebesgueNNReal :=
    measurable_setIntegral_Iic (m := 𝓕 t) (Y := fun s ω ↦ (semigroupGenerator T f).toOnePoint (X s ω)) (h1 _)
      fun ω ↦ (hrc ω).continuous_comp (semigroupGenerator T f).toOnePoint.continuous
  exact ((h1 _ t le_rfl).sub (h1 _ 0 zero_le)).sub h2

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For a Feller process with right-continuous paths, `M^f_t` is integrable. -/
theorem integrable_dynkinProcess (hX : IsFellerProcess T X 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) : Integrable (fun ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) P := by
  refine Integrable.of_bound ((measurable_dynkinProcess hX hrc f t).mono (𝓕.le t) le_rfl).aestronglyMeasurable
    (‖(f : C₀(S, ℝ))‖ + ‖(f : C₀(S, ℝ))‖ + ‖semigroupGenerator T f‖ * lebesgueNNReal.real (Set.Iic t)) (ae_of_all _ fun ω ↦ ?_)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (abs_toOnePoint_le _ _) (abs_toOnePoint_le _ _)))
    (norm_setIntegral_le_of_norm_le_const (lebesgueNNReal_Iic_lt_top t) fun s _ ↦ abs_toOnePoint_le _ _))

/-- For an event `A` of `𝓕 s`, `E[∫_0^h A f (X_{s + u}) du; A] = E[T_h f (X_s) - f (X_s); A]`. -/
private lemma setIntegral_integral_generator (hX : IsFellerProcess T X 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (f : (semigroupGenerator T).domain) (s h : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, ∫ u in Set.Iic h, (semigroupGenerator T f).toOnePoint (X (s + u) ω) ∂lebesgueNNReal ∂P =
      ∫ ω in A, ((T h f).toOnePoint (X s ω) - (f : C₀(S, ℝ)).toOnePoint (X s ω)) ∂P := by
  have hT := hX.isFellerSemigroup
  have hfin := isFiniteMeasure_restrict_Iic_lebesgueNNReal h
  have hm (r : ℝ≥0) : Measurable (X r) := (measurable_of_isFellerProcess hX r).mono (𝓕.le r) le_rfl
  set g := semigroupGenerator T f
  have h1 : Measurable fun p : ℝ≥0 × Ω ↦ g.toOnePoint (X (s + p.1) p.2) := by
    have h := measurable_uncurry_of_isRightContinuous (Y := fun t ω ↦ g.toOnePoint (X t ω))
      (fun t ↦ g.toOnePoint.continuous.measurable.comp (hm t)) fun ω ↦ (hrc ω).continuous_comp g.toOnePoint.continuous
    exact h.comp ((measurable_fst.const_add s).prodMk measurable_snd)
  have h2 : Measurable fun p : ℝ≥0 × Ω ↦ (T p.1 g).toOnePoint (X s p.2) :=
    measurable_uncurry_of_isRightContinuous (Y := fun t ω ↦ (T t g).toOnePoint (X s ω))
      (fun t ↦ (T t g).toOnePoint.continuous.measurable.comp (hm s)) fun ω ↦
        ((evalOnePointCLM (X s ω)).continuous.comp ((continuous_and_sub_eq_integral hT).1 g)).isRightContinuous
  have hint1 : Integrable (Function.uncurry fun (ω : Ω) (u : ℝ≥0) ↦ g.toOnePoint (X (s + u) ω))
      ((P.restrict A).prod (lebesgueNNReal.restrict (Set.Iic h))) :=
    Integrable.of_bound (h1.comp measurable_swap).aestronglyMeasurable ‖g‖ (ae_of_all _ fun p ↦ abs_toOnePoint_le g _)
  have hint2 : Integrable (Function.uncurry fun (ω : Ω) (u : ℝ≥0) ↦ (T u g).toOnePoint (X s ω))
      ((P.restrict A).prod (lebesgueNNReal.restrict (Set.Iic h))) :=
    Integrable.of_bound (h2.comp measurable_swap).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun p ↦ (abs_toOnePoint_le _ _).trans (norm_semigroup_le hT g _))
  rw [integral_integral_swap hint1]
  simp only [setIntegral_toOnePoint_add hX g s _ hA]
  rw [← integral_integral_swap hint2]
  simp only [g, setIntegral_semigroup_generator_toOnePoint hT f h]

/-- [kallenberg2021], Lemma 17.21 (i): let `X` be a Feller process with right-continuous paths, with
any initial law, and let `f` be in the domain of the generator `A`. Then
`M^f_t = f(X_t) - f(X_0) - ∫_0^t A f(X_s) ds` is a martingale for the filtration of `X`. The
canonical process under `P_ν` is a case, for every `ν`, by `isFellerProcess_canonical`. -/
theorem martingale_dynkinProcess (hX : IsFellerProcess T X 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (f : (semigroupGenerator T).domain) : Martingale (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) 𝓕 P := by
  have had := measurable_dynkinProcess hX hrc f
  have hint := integrable_dynkinProcess hX hrc f
  refine ⟨fun t ↦ (had t).stronglyMeasurable, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t) (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
    (had s).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨h, rfl⟩ := exists_add_of_le hst
  have hincr (ω : Ω) : dynkinProcess T f (fun r ↦ X r ω) (s + h) - dynkinProcess T f (fun r ↦ X r ω) s =
      ((f : C₀(S, ℝ)).toOnePoint (X (s + h) ω) - (f : C₀(S, ℝ)).toOnePoint (X s ω)) -
        ∫ u in Set.Iic h, (semigroupGenerator T f).toOnePoint (X (s + u) ω) ∂lebesgueNNReal := by
    have h1 := setIntegral_Iic_sub_setIntegral_Iic (y := fun r ↦ (semigroupGenerator T f).toOnePoint (X r ω))
      (measurable_of_isRightContinuous_nnreal ((hrc ω).continuous_comp (semigroupGenerator T f).toOnePoint.continuous))
      (fun r ↦ abs_toOnePoint_le _ (X r ω)) hst
    rw [add_tsub_cancel_left] at h1
    rw [← h1]
    simp only [dynkinProcess]
    ring
  have hf (r : ℝ≥0) := (integrable_toOnePoint_comp hX (f : C₀(S, ℝ)) r).integrableOn (s := A)
  have hI : IntegrableOn (fun ω ↦ ∫ u in Set.Iic h, (semigroupGenerator T f).toOnePoint (X (s + u) ω) ∂lebesgueNNReal) A P := by
    refine (((hf (s + h)).sub (hf s)).sub ((hint (s + h)).sub (hint s)).integrableOn).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, hincr]
    ring
  refine (sub_eq_zero.1 ?_).symm
  rw [← integral_sub (hint (s + h)).integrableOn (hint s).integrableOn]
  simp only [hincr]
  have hdiff : IntegrableOn (fun ω ↦ (f : C₀(S, ℝ)).toOnePoint (X (s + h) ω) - (f : C₀(S, ℝ)).toOnePoint (X s ω)) A P :=
    (hf (s + h)).sub (hf s)
  rw [integral_sub hdiff hI, setIntegral_integral_generator hX hrc f s h hA, integral_sub (hf (s + h)) (hf s),
    integral_sub ((integrable_toOnePoint_comp hX (T h f) s).integrableOn) (hf s), setIntegral_toOnePoint_add hX _ s h hA, sub_self]

/-! ### Dynkin's formula -/

/-- Optional sampling at a bounded time, for a right-continuous sub-martingale started from `0`. -/
private lemma integrable_and_integral_stoppedValue_nonneg [𝓕.IsRightContinuous] {Y : ℝ≥0 → Ω → ℝ} (hY : Submartingale Y 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω) (h0 : ∀ ω, Y 0 ω = 0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hbdd : IsAEBoundedTime P τ) : Integrable (stoppedValue Y τ) P ∧ 0 ≤ ∫ ω, stoppedValue Y τ ω ∂P := by
  have hσ : IsStoppingTime 𝓕 fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 0
  obtain ⟨h1, h2⟩ := Kallenberg.Internal.Martingale.submartingale_stoppedValue_min_le_condExp hY (ae_of_all _ hrc) hσ hτ hbdd
  have h3 : (fun ω ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)) = fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := funext fun ω ↦ by
    cases τ ω with
    | top => exact min_eq_left le_top
    | coe s => exact min_eq_left (WithTop.coe_le_coe.2 zero_le)
  have hle : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  refine ⟨h1, ?_⟩
  rw [← integral_condExp hle]
  refine integral_nonneg_of_ae ?_
  rw [h3, stoppedValue_const] at h2
  filter_upwards [h2] with ω hω
  rwa [h0 ω] at hω

/-- The mean of `M^f` is `0` at an optional time which is almost surely bounded. -/
theorem integrable_and_integral_stoppedValue_dynkinProcess (hX : IsFellerProcess T X 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ)
    (f : (semigroupGenerator T).domain) :
    Integrable (stoppedValue (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) τ) P ∧
      ∫ ω, stoppedValue (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) τ ω ∂P = 0 := by
  have hM := martingale_dynkinProcess (isFellerProcess_rightCont hX hrc) hrc f
  have hτ' : IsStoppingTime 𝓕.rightCont τ := fun i ↦ 𝓕.le_rightCont i _ (hτ i)
  have hMrc (ω : Ω) := isRightContinuous_dynkinProcess f (hrc ω)
  have h0 (ω : Ω) := (integrableOn_generator_and_dynkinProcess_zero f (hrc ω)).2
  obtain ⟨h1, h2⟩ := integrable_and_integral_stoppedValue_nonneg hM.submartingale hMrc h0 hτ' hbdd
  obtain ⟨-, h3⟩ := integrable_and_integral_stoppedValue_nonneg hM.neg.submartingale
    (fun ω ↦ (hMrc ω).continuous_comp continuous_neg) (fun ω ↦ neg_eq_zero.2 (h0 ω)) hτ' hbdd
  refine ⟨h1, le_antisymm ?_ h2⟩
  have h4 : ∫ ω, stoppedValue (-fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) τ ω ∂P =
      -∫ ω, stoppedValue (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) τ ω ∂P :=
    integral_neg _
  rw [h4] at h3
  linarith

/-- [kallenberg2021], Lemma 17.21 (ii) (Dynkin's formula), for a Feller process `X` with
right-continuous paths and any initial law: if `τ` is an optional time, almost surely bounded by a
constant, then `E f(X_τ) = E f(X_0) + E ∫_0^τ A f(X_s) ds`, for `f` in the domain of `A`. The value
`0` given to `f(X_τ)` where `τ = ⊤` concerns a null set. -/
theorem integral_stoppedValue_eq_add_integral_generator (hX : IsFellerProcess T X 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ)
    (f : (semigroupGenerator T).domain) :
    ∫ ω, stoppedValueWithTop (fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω)) (fun _ ↦ 0) τ ω ∂P =
      ∫ ω, (f : C₀(S, ℝ)).toOnePoint (X 0 ω) ∂P +
        ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, (semigroupGenerator T f).toOnePoint (X s ω) ∂lebesgueNNReal ∂P := by
  obtain ⟨hMint, hM0⟩ := integrable_and_integral_stoppedValue_dynkinProcess hX hrc hτ hbdd f
  have hf0 := integrable_toOnePoint_comp hX (f : C₀(S, ℝ)) 0
  have hnull : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have hfin : ∀ᵐ ω ∂P, ∃ v : ℝ≥0, τ ω = v := by
    obtain ⟨u, hu⟩ := hbdd
    filter_upwards [hu] with ω hω
    exact ⟨_, (WithTop.coe_untop _ (ne_top_of_le_ne_top WithTop.coe_ne_top hω)).symm⟩
  have hSV : Integrable (stoppedValueWithTop (fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω)) (fun _ ↦ 0) τ) P := by
    have h1 : Measurable fun ω ↦ (f : C₀(S, ℝ)).toOnePoint (X ((τ ω).untopD 0) ω) :=
      Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (Y := fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω))
        (fun t ↦ (f : C₀(S, ℝ)).toOnePoint.continuous.measurable.comp
          ((measurable_of_isFellerProcess hX t).mono (𝓕.le t) le_rfl))
        (fun ω ↦ (hrc ω).continuous_comp (f : C₀(S, ℝ)).toOnePoint.continuous) (measurable_untopD_of_isStoppingTime hτ)
    refine (Integrable.of_bound h1.aestronglyMeasurable ‖(f : C₀(S, ℝ))‖ (ae_of_all _ fun ω ↦ abs_toOnePoint_le _ _)).congr ?_
    filter_upwards [hfin] with ω ⟨v, hv⟩
    simp only [stoppedValueWithTop, hv, WithTop.map_coe, WithTop.untopD_coe]
  have hkey : (fun ω ↦ ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, (semigroupGenerator T f).toOnePoint (X s ω) ∂lebesgueNNReal) =ᵐ[P]
      fun ω ↦ stoppedValueWithTop (fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω)) (fun _ ↦ 0) τ ω -
        (f : C₀(S, ℝ)).toOnePoint (X 0 ω) - stoppedValue (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) τ ω := by
    filter_upwards [hfin] with ω ⟨v, hv⟩
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} = Set.Iio v := by
      ext s
      rw [Set.mem_ofPred_eq, hv, WithTop.coe_lt_coe, Set.mem_Iio]
    rw [hset, setIntegral_congr_set Iio_ae_eq_Iic]
    simp only [stoppedValueWithTop, stoppedValue, hv, WithTop.map_coe, WithTop.untopA, WithTop.untopD_coe, dynkinProcess]
    ring
  have hdiff : Integrable (fun ω ↦ stoppedValueWithTop (fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω)) (fun _ ↦ 0) τ ω -
      (f : C₀(S, ℝ)).toOnePoint (X 0 ω)) P := hSV.sub hf0
  rw [integral_congr_ae hkey, integral_sub hdiff hMint, integral_sub hSV hf0, hM0]
  ring

end Dynkin

/-- [kallenberg2021], Lemma 17.21 (ii) (Dynkin's formula): for the canonical process, `x ∈ S`, and
an optional time `τ` for the right-continuous filtration, bounded `P_x`-almost surely,
`E_x f(X_τ) = f(x) + E_x ∫_0^τ A f(X_s) ds`. -/
theorem dynkin_formula (hQ : IsFellerFamily T Q) (x : S) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) (hbdd : IsAEBoundedTime (Q x) τ) (f : (semigroupGenerator T).domain) :
    ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0) τ y ∂Q x =
      (f : C₀(S, ℝ)) x +
        ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y}, (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x := by
  have h := isFellerProcess_canonical hQ (Measure.dirac (x : OnePoint S))
  rw [Measure.dirac_bind Q.measurable] at h
  obtain ⟨hP, h0, hF⟩ := h
  have h1 : ∫ y : FellerPath S, (f : C₀(S, ℝ)).toOnePoint (y.1 0) ∂Q x = (f : C₀(S, ℝ)) x := by
    rw [← integral_map (φ := fun y : FellerPath S ↦ y.1 0) (f := (f : C₀(S, ℝ)).toOnePoint)
      (measurable_fellerPath_eval 0).aemeasurable (f : C₀(S, ℝ)).toOnePoint.continuous.measurable.aestronglyMeasurable, h0,
      integral_dirac, ZeroAtInftyContinuousMap.toOnePoint_coe]
  rw [← h1]
  exact integral_stoppedValue_eq_add_integral_generator hF (fun y ↦ y.2.isCadlag.isRightContinuous) hτ hbdd f

end Kallenberg.Internal.Feller
