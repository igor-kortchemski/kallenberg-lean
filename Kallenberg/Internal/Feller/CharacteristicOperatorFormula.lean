/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.EscapeTimes
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.MeanEscapeTime
public import Kallenberg.Internal.Feller.MaximumPrinciple

/-! # Auxiliary results ([kallenberg2021], 17.23: the characteristic operator)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dynkin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### Integrals up to a time in `[0, ∞]` -/

section TimeIntegrals

/-- The set of the times before `a` is measurable. -/
theorem measurableSet_coe_lt (a : WithTop ℝ≥0) : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < a} := by
  induction a using WithTop.recTopCoe with
  | top =>
    have h : {s : ℝ≥0 | (s : WithTop ℝ≥0) < ⊤} = Set.univ := Set.eq_univ_of_forall fun s ↦ WithTop.coe_lt_top s
    rw [h]
    exact MeasurableSet.univ
  | coe v =>
    have h : {s : ℝ≥0 | (s : WithTop ℝ≥0) < v} = Set.Iio v := Set.ext fun s ↦ WithTop.coe_lt_coe
    rw [h]
    exact measurableSet_Iio

/-- The Lebesgue measure of the set of the times before `a` is `a`. -/
theorem lebesgueNNReal_coe_lt (a : WithTop ℝ≥0) : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < a} = timeToENNReal a := by
  induction a using WithTop.recTopCoe with
  | top =>
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have h := Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico 0 r
    rw [ENNReal.coe_zero, tsub_zero] at h
    rw [← h]
    exact measure_mono fun s _ ↦ WithTop.coe_lt_top s
  | coe v =>
    have h := Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico 0 v
    rw [ENNReal.coe_zero, tsub_zero] at h
    refine Eq.trans (congrArg _ ?_) h
    exact Set.ext fun s ↦ WithTop.coe_lt_coe.trans ⟨fun hs ↦ ⟨zero_le, hs⟩, fun hs ↦ hs.2⟩

/-- A function bounded by `C` before the finite time `a` has an integral up to `a` bounded by `C a`.
-/
theorem abs_setIntegral_coe_lt_le {g : ℝ≥0 → ℝ} {C : ℝ} {a : WithTop ℝ≥0} (ha : a ≠ ⊤)
    (hC : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < a → |g s| ≤ C) :
    |∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < a}, g s ∂lebesgueNNReal| ≤ C * (timeToENNReal a).toReal := by
  have hfin : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < a} < ∞ := by
    rw [lebesgueNNReal_coe_lt]
    obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.1 ha
    exact ENNReal.coe_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (f := g) (C := C) hfin fun s hs ↦ (Real.norm_eq_abs _).trans_le (hC s hs)
  rwa [Measure.real, lebesgueNNReal_coe_lt] at h

/-- The map from times to `[0, ∞]` is monotone. -/
private lemma timeToENNReal_mono {a b : WithTop ℝ≥0} (hab : a ≤ b) : timeToENNReal a ≤ timeToENNReal b := by
  rw [← lebesgueNNReal_coe_lt, ← lebesgueNNReal_coe_lt]
  exact measure_mono fun s hs ↦ lt_of_lt_of_le hs hab

end TimeIntegrals

/-! ### Dynkin's formula at a time with a finite mean -/

section FiniteMean

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For `f ∈ C₀(S)`, extended by `0`, the value `f(x_t)` is jointly measurable in the time and in
the path. -/
theorem measurable_toOnePoint_fellerPath (f : C₀(S, ℝ)) :
    Measurable fun p : ℝ≥0 × FellerPath S ↦ f.toOnePoint (p.2.1 p.1) :=
  measurable_uncurry_of_isRightContinuous (Y := fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t))
    (fun t ↦ f.toOnePoint.continuous.measurable.comp (measurable_fellerPath_eval t))
    fun y ↦ y.2.isCadlag.isRightContinuous.continuous_comp f.toOnePoint.continuous

omit [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)] [T2Space S] in
/-- An optional time of the canonical space is measurable as a function with values in `[0, ∞]`. -/
theorem measurable_timeToENNReal_of_isStoppingTime {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) : Measurable fun y ↦ timeToENNReal (τ y) := by
  refine measurable_timeToENNReal_comp fun t ↦ ?_
  have h : {y | (t : WithTop ℝ≥0) < τ y} = {y | τ y ≤ (t : WithTop ℝ≥0)}ᶜ := by
    ext y
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact lt_iff_not_ge
  rw [h]
  exact ((fellerFiltration S).le t _ (hτ t)).compl

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The variable `f(X_τ)`, with the value `0` where `τ = ⊤`, is bounded by the norm of `f`. -/
theorem abs_stoppedValueWithTop_toOnePoint_le (f : C₀(S, ℝ)) (τ : FellerPath S → WithTop ℝ≥0) (y : FellerPath S) :
    |stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) τ y| ≤ ‖f‖ := by
  unfold stoppedValueWithTop
  cases τ y with
  | top => simp
  | coe v => exact abs_toOnePoint_le f _

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For an optional time `τ`, the variable `f(X_τ)`, with the value `0` where `τ = ⊤`, is
measurable. -/
theorem measurable_stoppedValueWithTop_toOnePoint (f : C₀(S, ℝ)) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) :
    Measurable (stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) τ) := by
  classical
  have h1 : Measurable fun y : FellerPath S ↦ f.toOnePoint (y.1 ((τ y).untopD 0)) :=
    (measurable_toOnePoint_fellerPath f).comp ((measurable_untopD_of_isStoppingTime hτ).prodMk measurable_id)
  have h2 : MeasurableSet {y | timeToENNReal (τ y) = ∞} :=
    measurable_timeToENNReal_of_isStoppingTime hτ (measurableSet_singleton _)
  have h3 : stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) τ =
      fun y ↦ if timeToENNReal (τ y) = ∞ then 0 else f.toOnePoint (y.1 ((τ y).untopD 0)) := by
    funext y
    unfold stoppedValueWithTop
    cases τ y with
    | top => exact (ite_eq_left rfl).symm
    | coe v => exact (ite_eq_right ENNReal.coe_ne_top).symm
  rw [h3]
  exact Measurable.ite h2 measurable_const h1

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For an optional time `τ` and a finite measure, `f(X_τ)` is integrable. -/
theorem integrable_stoppedValueWithTop_toOnePoint (P : Measure (FellerPath S)) [IsFiniteMeasure P] (f : C₀(S, ℝ))
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) :
    Integrable (stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) τ) P :=
  Integrable.of_bound (measurable_stoppedValueWithTop_toOnePoint f hτ).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun y ↦ abs_stoppedValueWithTop_toOnePoint_le f τ y)

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For an optional time `τ`, the integral `∫_0^τ g(X_s) ds` is measurable. -/
theorem stronglyMeasurable_setIntegral_toOnePoint (g : C₀(S, ℝ)) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) :
    StronglyMeasurable fun y : FellerPath S ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y}, g.toOnePoint (y.1 s) ∂lebesgueNNReal := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hA : MeasurableSet {p : ℝ≥0 × FellerPath S | (p.1 : ℝ≥0∞) < timeToENNReal (τ p.2)} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      ((measurable_timeToENNReal_of_isStoppingTime hτ).comp measurable_snd)
  have h1 := ((measurable_toOnePoint_fellerPath g).indicator hA).stronglyMeasurable.integral_prod_left' (μ := lebesgueNNReal)
  convert h1 using 1
  funext y
  rw [← integral_indicator (measurableSet_coe_lt (τ y))]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : (s : WithTop ℝ≥0) < τ y
  · have hs' : (s, y) ∈ {p : ℝ≥0 × FellerPath S | (p.1 : ℝ≥0∞) < timeToENNReal (τ p.2)} := (coe_lt_timeToENNReal_iff s _).2 hs
    have hs'' : s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y} := hs
    simp only [Set.indicator_of_mem hs', Set.indicator_of_mem hs'']
  · have hs' : (s, y) ∉ {p : ℝ≥0 × FellerPath S | (p.1 : ℝ≥0∞) < timeToENNReal (τ p.2)} :=
      fun h ↦ hs ((coe_lt_timeToENNReal_iff s _).1 h)
    have hs'' : s ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y} := hs
    simp only [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs'']

omit [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)] [T2Space S] in
/-- An optional time with a finite mean is almost surely finite. -/
theorem ae_ne_top_of_lintegral_lt_top {P : Measure (FellerPath S)} {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) (hfin : ∫⁻ y, timeToENNReal (τ y) ∂P < ∞) : ∀ᵐ y ∂P, τ y ≠ ⊤ := by
  filter_upwards [ae_lt_top (measurable_timeToENNReal_of_isStoppingTime hτ) hfin.ne] with y hy htop
  rw [htop] at hy
  exact lt_irrefl _ hy

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For an optional time `τ` with a finite mean, `∫_0^τ g(X_s) ds` is integrable. -/
theorem integrable_setIntegral_toOnePoint {P : Measure (FellerPath S)} (g : C₀(S, ℝ)) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) (hfin : ∫⁻ y, timeToENNReal (τ y) ∂P < ∞) :
    Integrable (fun y : FellerPath S ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y}, g.toOnePoint (y.1 s) ∂lebesgueNNReal) P := by
  refine ((integrable_toReal_of_lintegral_ne_top (measurable_timeToENNReal_of_isStoppingTime hτ).aemeasurable
    hfin.ne).const_mul ‖g‖).mono' (stronglyMeasurable_setIntegral_toOnePoint g hτ).aestronglyMeasurable ?_
  filter_upwards [ae_ne_top_of_lintegral_lt_top hτ hfin] with y hy
  exact abs_setIntegral_coe_lt_le hy fun s _ ↦ abs_toOnePoint_le g _

/-- Step for [kallenberg2021], Theorem 17.23: Dynkin's formula for an optional time `τ` with a
finite mean, not assumed to be bounded: `E_x f(X_τ) - f(x) = E_x ∫_0^τ A f(X_s) ds`, for `x ∈ S` and
`f` in the domain of `A`. -/
theorem integral_stoppedValue_sub_eq_of_lintegral_lt_top (hQ : IsFellerFamily T Q) (x : S) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) (hfin : ∫⁻ y, timeToENNReal (τ y) ∂Q x < ∞) (f : (semigroupGenerator T).domain) :
    ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0) τ y ∂Q x -
        (f : C₀(S, ℝ)) x =
      ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y}, (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x := by
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  let σ : ℕ → FellerPath S → WithTop ℝ≥0 := fun n y ↦ min (τ y) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hσ (n : ℕ) : IsStoppingTime (fellerFiltration S) (σ n) := hτ.min_const (n : ℝ≥0)
  have hne := ae_ne_top_of_lintegral_lt_top hτ hfin
  have hev : ∀ᵐ y ∂Q x, ∀ᶠ n in atTop, σ n y = τ y := by
    filter_upwards [hne] with y hy
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hy
    obtain ⟨N, hN⟩ := exists_nat_ge v
    filter_upwards [eventually_ge_atTop N] with n hn
    refine min_eq_left ?_
    rw [← hv]
    exact WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn))
  have hD (n : ℕ) := dynkin_formula hQ x (hσ n) ⟨n, ae_of_all _ fun y ↦ min_le_right _ _⟩ f
  have h1 : Tendsto (fun n ↦ ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
      (σ n) y ∂Q x) atTop (𝓝 (∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
        τ y ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖(f : C₀(S, ℝ))‖)
      (fun n ↦ (measurable_stoppedValueWithTop_toOnePoint _ (hσ n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun y ↦ abs_stoppedValueWithTop_toOnePoint_le _ _ y) ?_
    filter_upwards [hev] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy] with n hn
    simp only [stoppedValueWithTop, hn]
  have h2 : Tendsto (fun n ↦ ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ n y},
      (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x) atTop
      (𝓝 (∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y},
        (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖semigroupGenerator T f‖ * (timeToENNReal (τ y)).toReal)
      (fun n ↦ (stronglyMeasurable_setIntegral_toOnePoint _ (hσ n)).aestronglyMeasurable)
      ((integrable_toReal_of_lintegral_ne_top (measurable_timeToENNReal_of_isStoppingTime hτ).aemeasurable hfin.ne).const_mul _)
      (fun n ↦ ?_) ?_
    · filter_upwards [hne] with y hy
      have hy' : σ n y ≠ ⊤ := ne_top_of_le_ne_top hy (min_le_left _ _)
      refine (abs_setIntegral_coe_lt_le hy' fun s _ ↦ abs_toOnePoint_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ (timeToENNReal_mono (min_le_left _ _))) (norm_nonneg _)
      obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hy
      rw [← hv]
      exact ENNReal.coe_ne_top
    · filter_upwards [hev] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with n hn
      rw [hn]
  have h3 := tendsto_nhds_unique h1 ((h2.const_add ((f : C₀(S, ℝ)) x)).congr fun n ↦ (hD n).symm)
  rw [h3, add_sub_cancel_left]

end FiniteMean

/-! ### The characteristic formula -/

section Characteristic

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

/-- Step for [kallenberg2021], Theorem 17.23: Dynkin's formula at the escape time `τ_h`, if its mean
is finite: `E_x f(X_{τ_h}) - f(x) = E_x ∫_0^{τ_h} A f(X_s) ds`, for `x ∈ S` and `f` in the domain of
`A`. -/
theorem integral_stoppedValue_escapeTime_eq (hQ : IsFellerFamily T Q) (x : S) {h : ℝ} (hh : 0 < h)
    (hfin : ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x < ∞) (f : (semigroupGenerator T).domain) :
    ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
        (fun y ↦ escapeTime h y.1) y ∂Q x - (f : C₀(S, ℝ)) x =
      ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < escapeTime h y.1},
        (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x :=
  integral_stoppedValue_sub_eq_of_lintegral_lt_top hQ x (isStoppingTime_escapeTime hh) hfin f

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Before the escape time `τ_h`, a path started from `x ∈ S` is in the closed ball of radius `h`
around `x`. -/
theorem mem_closedBall_of_lt_escapeTime {x : S} {h : ℝ} (hh : 0 ≤ h) {y : ℝ≥0 → OnePoint S} (hy : y 0 = x) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < escapeTime h y) : ∃ z ∈ Metric.closedBall x h, (z : OnePoint S) = y s := by
  by_contra hout
  refine not_le_of_gt hs ?_
  rw [(escapeTime_spec x hh).1 y hy]
  exact sInf_le ⟨s, hout, rfl⟩

/-- Step for [kallenberg2021], Theorem 17.23: if `A f` differs from `A f(x)` by at most `ε` on the
closed ball of radius `h` around `x`, and `E_x τ_h < ∞`, then `E_x f(X_{τ_h}) - f(x)` differs from
`A f(x) E_x τ_h` by at most `ε E_x τ_h`. -/
theorem abs_integral_stoppedValue_escapeTime_sub_le (hQ : IsFellerFamily T Q) (x : S) {h : ℝ} (hh : 0 < h)
    (hfin : ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x < ∞) (f : (semigroupGenerator T).domain) {ε : ℝ}
    (hε : ∀ z ∈ Metric.closedBall x h, |semigroupGenerator T f z - semigroupGenerator T f x| ≤ ε) :
    |∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
        (fun y ↦ escapeTime h y.1) y ∂Q x - (f : C₀(S, ℝ)) x -
      semigroupGenerator T f x * (∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x).toReal| ≤
      ε * (∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x).toReal := by
  have hτ := isStoppingTime_escapeTime (S := S) hh
  have hm := measurable_timeToENNReal_of_isStoppingTime hτ
  have hne := ae_ne_top_of_lintegral_lt_top hτ hfin
  have hint := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne
  have hmean : (∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x).toReal = ∫ y, (timeToENNReal (escapeTime h y.1)).toReal ∂Q x :=
    (integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)).symm
  rw [integral_stoppedValue_escapeTime_eq hQ x hh hfin f, hmean, ← integral_const_mul,
    ← integral_sub (integrable_setIntegral_toOnePoint _ hτ hfin) (hint.const_mul _), ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.const_mul ε) ?_
  filter_upwards [hne, (isMarkovKernel_of_isFellerFamily hQ).2 x] with y hy hy0
  rw [Real.norm_eq_abs]
  have hvol : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < escapeTime h y.1} ≠ ∞ := by
    rw [lebesgueNNReal_coe_lt]
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hy
    rw [← hv]
    exact ENNReal.coe_ne_top
  have hfinm : IsFiniteMeasure (lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) < escapeTime h y.1}) :=
    isFiniteMeasure_restrict.2 hvol
  have hgm : Measurable fun s : ℝ≥0 ↦ (semigroupGenerator T f).toOnePoint (y.1 s) :=
    (measurable_toOnePoint_fellerPath (semigroupGenerator T f)).comp (measurable_id.prodMk measurable_const)
  have hgi : Integrable (fun s : ℝ≥0 ↦ (semigroupGenerator T f).toOnePoint (y.1 s))
      (lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) < escapeTime h y.1}) :=
    Integrable.of_bound hgm.aestronglyMeasurable ‖semigroupGenerator T f‖ (ae_of_all _ fun s ↦ abs_toOnePoint_le _ _)
  have hconst : semigroupGenerator T f x * (timeToENNReal (escapeTime h y.1)).toReal =
      ∫ _ in {s : ℝ≥0 | (s : WithTop ℝ≥0) < escapeTime h y.1}, semigroupGenerator T f x ∂lebesgueNNReal := by
    rw [setIntegral_const, Measure.real, lebesgueNNReal_coe_lt, smul_eq_mul, mul_comm]
  rw [hconst, ← integral_sub hgi (integrable_const _)]
  refine abs_setIntegral_coe_lt_le hy fun s hs ↦ ?_
  obtain ⟨z, hz, hzs⟩ := mem_closedBall_of_lt_escapeTime hh.le hy0 hs
  rw [← hzs, ZeroAtInftyContinuousMap.toOnePoint_coe]
  exact hε z hz

/-- If `x ∈ S` is absorbing, then `A f(x) = 0` for every `f` in the domain of the generator `A`. -/
theorem semigroupGenerator_apply_eq_zero_of_isAbsorbingState (hQ : IsFellerFamily T Q) {x : S} (hx : IsAbsorbingState (Q x) x)
    (f : (semigroupGenerator T).domain) : semigroupGenerator T f x = 0 := by
  have hT : ∀ t (g : C₀(S, ℝ)), T t g x = g x := ((isAbsorbingState_tfae hQ x).out 1 3).1 hx
  have hev : Continuous (fun g : C₀(S, ℝ) ↦ g x) := by
    have h1 : Continuous (fun g : C₀(S, ℝ) ↦ g.toBCF) := ZeroAtInftyContinuousMap.isometry_toBCF.continuous
    have h2 : Continuous (fun g : BoundedContinuousFunction S ℝ ↦ g x) :=
      (BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).continuous
    exact h2.comp h1
  have hlim : Tendsto (fun h : ℝ≥0 ↦ ((h : ℝ)⁻¹ • (T h (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)))) x)
      (𝓝[>] 0) (𝓝 ((semigroupGenerator T f) x)) :=
    (hev.tendsto _).comp f.2.choose_spec
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun h ↦ ?_)
  simp [hT]

/-- [kallenberg2021], Theorem 17.23 (i) (Dynkin): let `f` be in the domain of the generator `A` of a
Feller process, and `x ∈ S`. Then `A f(x) = 0` if `x` is absorbing, and otherwise
`A f(x) = lim_{h ↓ 0} (E_x f(X_{τ_h}) - f(x)) / E_x τ_h`. -/
theorem hasCharacteristicFormula_semigroupGenerator (hQ : IsFellerFamily T Q) :
    HasCharacteristicFormula Q (semigroupGenerator T) := by
  refine fun f x ↦ ⟨fun hx ↦ semigroupGenerator_apply_eq_zero_of_isAbsorbingState hQ hx f, fun hx ↦ ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (map_continuous (semigroupGenerator T f)).continuousAt (ε / 2) (half_pos hε)
  filter_upwards [eventually_lintegral_escapeTime_lt_top hQ hx, Ioo_mem_nhdsGT hδ] with h hfin hh
  have hm : 0 < (∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x).toReal :=
    ENNReal.toReal_pos (lintegral_escapeTime_pos hQ x hh.1).ne' hfin.ne
  have h1 := abs_integral_stoppedValue_escapeTime_sub_le hQ x hh.1 hfin f (ε := ε / 2) fun z hz ↦
    (hball (lt_of_le_of_lt hz hh.2)).le
  rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_lt_iff₀ hm, mul_comm _ (semigroupGenerator T f x)]
  exact h1.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hm)

/-! ### The generator is the greatest operator with the characteristic formula -/

omit [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- Two operators with the characteristic formula agree on the common part of their domains. -/
theorem apply_eq_of_hasCharacteristicFormula {A B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hA : HasCharacteristicFormula Q A)
    (hB : HasCharacteristicFormula Q B) (f : A.domain) (g : B.domain) (hfg : (f : C₀(S, ℝ)) = g) : A f = B g := by
  ext x
  by_cases hx : IsAbsorbingState (Q x) x
  · rw [(hA f x).1 hx, (hB g x).1 hx]
  · have h1 := (hA f x).2 hx
    rw [hfg] at h1
    exact tendsto_nhds_unique h1 ((hB g x).2 hx)

/-- The common extension of two operators with the characteristic formula, to the sum of their
domains, satisfies this formula. -/
theorem hasCharacteristicFormula_sup (hQ : IsFellerFamily T Q) {A B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hA : HasCharacteristicFormula Q A) (hB : HasCharacteristicFormula Q B) :
    HasCharacteristicFormula Q (A.sup B (apply_eq_of_hasCharacteristicFormula hA hB)) := by
  intro u x
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.1 u.2
  have hu := LinearPMap.sup_apply (apply_eq_of_hasCharacteristicFormula hA hB) ⟨f, hf⟩ ⟨g, hg⟩ u hfg
  rw [hu, ZeroAtInftyContinuousMap.add_apply]
  refine ⟨fun hx ↦ by rw [(hA _ x).1 hx, (hB _ x).1 hx, add_zero], fun hx ↦ ?_⟩
  refine (((hA ⟨f, hf⟩ x).2 hx).add ((hB ⟨g, hg⟩ x).2 hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hτ := isStoppingTime_escapeTime (S := S) hh
  have hadd : ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (u : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
        (fun y ↦ escapeTime h y.1) y ∂Q x =
      ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) (fun y ↦ escapeTime h y.1) y ∂Q x +
        ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ g.toOnePoint (y.1 t)) (fun _ ↦ 0)
          (fun y ↦ escapeTime h y.1) y ∂Q x := by
    rw [← integral_add (integrable_stoppedValueWithTop_toOnePoint (Q x) f hτ)
      (integrable_stoppedValueWithTop_toOnePoint (Q x) g hτ), ← hfg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [stoppedValueWithTop, ZeroAtInftyContinuousMap.toOnePoint_add, ContinuousMap.add_apply]
    cases escapeTime h y.1 with
    | top => simp
    | coe v => rfl
  have hux : (u : C₀(S, ℝ)) x = f x + g x := by
    rw [← hfg]
    rfl
  rw [hadd, hux, ← add_div]
  congr 1
  ring

/-- Step for [kallenberg2021], Theorem 17.23 (ii): an operator with the characteristic formula
satisfies the positive-maximum principle. -/
theorem positiveMaximumPrinciple_of_hasCharacteristicFormula (hQ : IsFellerFamily T Q) {B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hB : HasCharacteristicFormula Q B) : B.PositiveMaximumPrinciple := by
  intro f x hx0 hmax
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  by_cases hx : IsAbsorbingState (Q x) x
  · exact ((hB f x).1 hx).le
  refine le_of_tendsto ((hB f x).2 hx) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) ENNReal.toReal_nonneg
  have hle (z : OnePoint S) : (f : C₀(S, ℝ)).toOnePoint z ≤ (f : C₀(S, ℝ)) x := by
    induction z using OnePoint.rec with
    | infty => simpa using hx0
    | coe z => exact hmax z
  have h1 : ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
      (fun y ↦ escapeTime h y.1) y ∂Q x ≤ ∫ _, (f : C₀(S, ℝ)) x ∂Q x := by
    refine integral_mono (integrable_stoppedValueWithTop_toOnePoint (Q x) _ (isStoppingTime_escapeTime hh))
      (integrable_const _) fun y ↦ ?_
    simp only [stoppedValueWithTop]
    cases escapeTime h y.1 with
    | top => exact hx0
    | coe v => exact hle _
  simpa using h1

/-- [kallenberg2021], Theorem 17.23 (ii): among all linear operators `B` on `C₀(S)`, with a domain,
which satisfy the description in (i) for every `f` in their domain and every `x ∈ S`, the generator
is the greatest: it belongs to this class and extends every member. -/
theorem isGreatest_semigroupGenerator (hQ : IsFellerFamily T Q) :
    IsGreatest {B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ) | HasCharacteristicFormula Q B} (semigroupGenerator T) := by
  have hA := hasCharacteristicFormula_semigroupGenerator hQ
  refine ⟨hA, fun B hB ↦ ?_⟩
  have hC := hasCharacteristicFormula_sup hQ hA hB
  have h1 := semigroupGenerator_eq_of_le hQ.isFellerSemigroup (LinearPMap.left_le_sup _ _ _)
    (positiveMaximumPrinciple_of_hasCharacteristicFormula hQ hC)
  rw [h1]
  exact LinearPMap.right_le_sup _ _ _

end Characteristic

end Kallenberg.Internal.Feller
