/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.EscapeTimes
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # Auxiliary results ([kallenberg2021], 17.22: the mean escape time)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dynkin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### Random times and their means -/

section RandomTimes

/-- Comparing `timeToENNReal` from below with a finite bound. -/
theorem coe_lt_timeToENNReal_iff (t : ℝ≥0) (a : WithTop ℝ≥0) :
    (t : ℝ≥0∞) < timeToENNReal a ↔ (t : WithTop ℝ≥0) < a := by
  induction a using WithTop.recTopCoe with
  | top => exact ⟨fun _ ↦ WithTop.coe_lt_top t, fun _ ↦ ENNReal.coe_lt_top⟩
  | coe s => exact ENNReal.coe_lt_coe.trans WithTop.coe_lt_coe.symm

/-- A random time `τ` with measurable events `{t < τ}` is measurable as a function with values in
`[0, ∞]`. -/
theorem measurable_timeToENNReal_comp {Ω : Type*} {m : MeasurableSpace Ω} {τ : Ω → WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) : Measurable fun ω ↦ timeToENNReal (τ ω) := by
  refine measurable_of_Ioi fun a ↦ ?_
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have : (fun ω ↦ timeToENNReal (τ ω)) ⁻¹' Set.Ioi (t : ℝ≥0∞) = {ω | (t : WithTop ℝ≥0) < τ ω} :=
      Set.ext fun ω ↦ coe_lt_timeToENNReal_iff t (τ ω)
    rw [this]
    exact h t

/-- Step for [kallenberg2021], Lemma 17.22: if `P (τ > n t) ≤ p ^ n` for all `n`, then
`E τ ≤ t / (1 - p)`. No measurability is needed. -/
theorem lintegral_timeToENNReal_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0}
    (ht : 0 < t) {p : ℝ≥0∞} (h : ∀ n : ℕ, P {ω | ((n * t : ℝ≥0) : WithTop ℝ≥0) < τ ω} ≤ p ^ n) :
    ∫⁻ ω, timeToENNReal (τ ω) ∂P ≤ t * (1 - p)⁻¹ := by
  let A : ℕ → Set Ω := fun n ↦ toMeasurable P {ω | ((n * t : ℝ≥0) : WithTop ℝ≥0) < τ ω}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hmem (n : ℕ) (ω : Ω) (hω : ((n * t : ℝ≥0) : WithTop ℝ≥0) < τ ω) : ω ∈ A n := subset_toMeasurable _ _ hω
  have hpt (ω : Ω) : timeToENNReal (τ ω) ≤ ∑' n, (A n).indicator (fun _ ↦ (t : ℝ≥0∞)) ω := by
    rcases eq_or_ne (τ ω) ⊤ with htop | hne
    · have h1 : ∀ n, (A n).indicator (fun _ ↦ (t : ℝ≥0∞)) ω = t := fun n ↦
        Set.indicator_of_mem (hmem n ω (by rw [htop]; exact WithTop.coe_lt_top _)) _
      simp only [h1]
      rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.coe_ne_zero.2 ht.ne')]
      exact le_top
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
      let N : ℕ := ⌈s / t⌉₊
      have h1 : ∀ n ∈ Finset.range N, (A n).indicator (fun _ ↦ (t : ℝ≥0∞)) ω = t := fun n hn ↦ by
        refine Set.indicator_of_mem (hmem n ω ?_) _
        rw [← hs]
        exact WithTop.coe_lt_coe.2 ((lt_div_iff₀ ht).1 (Nat.lt_ceil.1 (Finset.mem_range.1 hn)))
      have h2 : s ≤ N * t := (div_le_iff₀ ht).1 (Nat.le_ceil _)
      calc timeToENNReal (τ ω) = (s : ℝ≥0∞) := by rw [← hs]; rfl
        _ ≤ ((N * t : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h2
        _ = ∑ n ∈ Finset.range N, (A n).indicator (fun _ ↦ (t : ℝ≥0∞)) ω := by
          rw [Finset.sum_congr rfl h1]
          simp
        _ ≤ _ := ENNReal.sum_le_tsum _
  calc ∫⁻ ω, timeToENNReal (τ ω) ∂P ≤ ∫⁻ ω, ∑' n, (A n).indicator (fun _ ↦ (t : ℝ≥0∞)) ω ∂P := lintegral_mono hpt
    _ = ∑' n, t * P (A n) := by
      rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hA n)).aemeasurable]
      exact tsum_congr fun n ↦ lintegral_indicator_const (hA n) _
    _ ≤ ∑' n, t * p ^ n := ENNReal.tsum_le_tsum fun n ↦ by
      gcongr
      exact (measure_toMeasurable _).trans_le (h n)
    _ = t * (1 - p)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- The infimum of the times after `a` is `a`. -/
private lemma sInf_image_coe_eq (a : WithTop ℝ≥0) :
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | a ≤ (t : WithTop ℝ≥0)}) = a := by
  refine le_antisymm ?_ (le_sInf ?_)
  · induction a using WithTop.recTopCoe with
    | top => exact le_top
    | coe s => exact sInf_le ⟨s, le_refl (s : WithTop ℝ≥0), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht

/-- The mean of an exponential time of rate `c`, which is `∞` if `c = 0`. -/
private lemma lintegral_timeToENNReal_of_exp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hm : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) {c : ℝ≥0}
    (h : ∀ t : ℝ≥0, P {ω | (t : WithTop ℝ≥0) < τ ω} = ENNReal.ofReal (Real.exp (-(c * t)))) :
    ∫⁻ ω, timeToENNReal (τ ω) ∂P = (c : ℝ≥0∞)⁻¹ := by
  have hmeas := measurable_timeToENNReal_comp hm
  rcases eq_or_ne c 0 with rfl | hc
  · have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, (((n : ℝ≥0)) : WithTop ℝ≥0) < τ ω := by
      refine ae_all_iff.2 fun n ↦ ?_
      refine (prob_compl_eq_zero_iff (hm n)).2 ?_
      rw [h]
      simp
    have h2 : ∀ᵐ ω ∂P, timeToENNReal (τ ω) = ∞ := by
      filter_upwards [h1] with ω hω
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact (ENNReal.coe_le_coe.2 hn).trans ((coe_lt_timeToENNReal_iff n (τ ω)).2 (hω n)).le
    rw [lintegral_congr_ae h2]
    simp
  · have hc0 : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hfin : ∀ᵐ ω ∂P, timeToENNReal (τ ω) ≠ ∞ := by
      have hle (n : ℕ) : P {ω | ¬ timeToENNReal (τ ω) ≠ ∞} ≤ ENNReal.ofReal (Real.exp (-(c * n))) := by
        have h3 := h n
        rw [NNReal.coe_natCast] at h3
        rw [← h3]
        refine measure_mono fun ω hω ↦ (coe_lt_timeToENNReal_iff n (τ ω)).1 ?_
        rw [not_not.1 hω]
        exact ENNReal.coe_lt_top
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(c * n)))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
        exact tendsto_natCast_atTop_atTop.const_mul_atTop hc0
      exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
    have h4 : ∫⁻ ω, timeToENNReal (τ ω) ∂P = ∫⁻ ω, ENNReal.ofReal (timeToENNReal (τ ω)).toReal ∂P :=
      lintegral_congr_ae (hfin.mono fun ω hω ↦ (ENNReal.ofReal_toReal hω).symm)
    rw [h4, lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hmeas.ennreal_toReal.aemeasurable]
    have h5 : ∀ s ∈ Set.Ioi (0 : ℝ), P {ω | s < (timeToENNReal (τ ω)).toReal} = ENNReal.ofReal (Real.exp (-c * s)) := by
      intro s hs
      lift s to ℝ≥0 using (Set.mem_Ioi.1 hs).le
      rw [neg_mul, ← h s]
      refine measure_congr ?_
      filter_upwards [hfin] with ω hω
      refine propext (Iff.trans ?_ (coe_lt_timeToENNReal_iff s (τ ω)))
      rw [← ENNReal.coe_toReal, ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hω]
    rw [setLIntegral_congr_fun measurableSet_Ioi h5,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc0) 0)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (neg_lt_zero.2 hc0) 0]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_coe_nnreal]

end RandomTimes

/-! ### The mean escape time -/

section EscapeMean

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

omit [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [LocallyCompactSpace S] in
/-- A cutoff function: for a compact closed ball of radius `r > 0`, a function of `C₀(S)` with
values in `[0, 1]`, equal to `1` on the closed ball of radius `r / 2`, and to `0` outside the ball
of radius `r`. -/
private lemma exists_cutoff (x : S) {r : ℝ} (hr : 0 < r) (hc : IsCompact (Metric.closedBall x r)) :
    ∃ g : C₀(S, ℝ), (∀ z, 0 ≤ g z) ∧ (∀ z, g z ≤ 1) ∧ (∀ z ∈ Metric.closedBall x (r / 2), g z = 1) ∧
      ∀ z, g z ≠ 0 → z ∈ Metric.closedBall x r := by
  let g : S → ℝ := fun z ↦ max 0 (min 1 (2 - 2 * dist z x / r))
  have hg : Continuous g := by fun_prop
  have h0 (z : S) (hz : z ∉ Metric.closedBall x r) : g z = 0 := by
    have h1 : r < dist z x := not_le.1 hz
    have h2 : 2 ≤ 2 * dist z x / r := by
      rw [le_div_iff₀ hr]
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨⟨⟨g, hg⟩, ?_⟩, fun z ↦ le_max_left _ _, fun z ↦ max_le zero_le_one (min_le_left _ _), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.compl_mem_cocompact] with z hz
    exact (h0 z hz).symm
  · have h1 : dist z x ≤ r / 2 := hz
    have h2 : 2 * dist z x / r ≤ 1 := by
      rw [div_le_iff₀ hr]
      linarith
    change max 0 (min 1 (2 - 2 * dist z x / r)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · by_contra hn
    exact hz (h0 z hn)

/-- Step for [kallenberg2021], Lemma 17.22: if `x` is not absorbing, there are `t > 0`, `p < 1`,
`h₀ > 0` and a function `g ≥ 0` of `C₀(S)`, with `g = 1` and `T_t g ≤ p` on the closed ball of
radius `h₀` around `x`. -/
private lemma exists_semigroup_le (hQ : IsFellerFamily T Q) {x : S} (hx : ¬ IsAbsorbingState (Q x) x) :
    ∃ t : ℝ≥0, 0 < t ∧ ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ g : C₀(S, ℝ), (∀ z, 0 ≤ g z) ∧
      ∀ z ∈ Metric.closedBall x h₀, g z = 1 ∧ T t g z ≤ p := by
  obtain ⟨hQm, hstart⟩ := isMarkovKernel_of_isFellerFamily hQ
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have h1 : ¬ ∀ t, ∀ᵐ y ∂Q x, y.1 t = (x : OnePoint S) := fun h ↦ hx (((isAbsorbingState_tfae hQ x).out 1 2).2 h)
  obtain ⟨t, ht⟩ := not_forall.1 h1
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact ht (hstart x)
  obtain ⟨R, hR, hRc⟩ := Metric.exists_isCompact_closedBall x
  -- some small ball is left at time `t` with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ ∀ᵐ y ∂Q x, y.1 t ∈ ((↑) : S → OnePoint S) '' Metric.closedBall x (R / (n + 1)) := by
    by_contra! hall
    refine ht ?_
    filter_upwards [ae_all_iff.2 hall] with y hy
    obtain ⟨z, -, hz⟩ := hy 0
    have hzx : dist z x ≤ 0 := by
      refine ge_of_tendsto' (tendsto_const_div_atTop_nhds_zero_nat R |>.comp (tendsto_add_atTop_nat 1)) fun n ↦ ?_
      obtain ⟨z', hz', hzz'⟩ := hy n
      have : z' = z := OnePoint.coe_injective (hzz'.trans hz.symm)
      rw [← this]
      simpa using hz'
    rw [← hz, dist_le_zero.1 hzx]
  let r : ℝ := R / (n + 1)
  have hr : 0 < r := by positivity
  have hrR : r ≤ R := div_le_self hR.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨g, hg0, hg1, hgone, hgsupp⟩ := exists_cutoff x hr
    (hRc.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall hrR))
  have hgK (z : OnePoint S) : 0 ≤ g.toOnePoint z ∧ g.toOnePoint z ≤ 1 := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe z => exact ⟨hg0 z, hg1 z⟩
  have hgm : Measurable fun y : FellerPath S ↦ g.toOnePoint (y.1 t) :=
    g.toOnePoint.continuous.measurable.comp (measurable_fellerPath_eval t)
  have hint : Integrable (fun y : FellerPath S ↦ g.toOnePoint (y.1 t)) (Q x) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgK _).1]
      exact (hgK _).2)
  have heq : T t g x = ∫ y, g.toOnePoint (y.1 t) ∂Q x := by
    rw [hμ.apply_eq t g x, ← map_eval_eq_kernel hQ hμ (x : OnePoint S) t,
      integral_map (measurable_fellerPath_eval t).aemeasurable g.toOnePoint.continuous.measurable.aestronglyMeasurable]
  have hlt : T t g x < 1 := by
    rw [heq]
    by_contra! hge
    refine hn ?_
    have hz : ∫ y, (1 - g.toOnePoint (y.1 t)) ∂Q x = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun y ↦ sub_nonneg.2 (hgK _).2)
      rw [integral_sub (integrable_const _) hint]
      simpa using hge
    have hz' := (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.2 (hgK _).2) ((integrable_const _).sub hint)).1 hz
    filter_upwards [hz'] with y hy
    have hy1 : g.toOnePoint (y.1 t) = 1 := by
      have : 1 - g.toOnePoint (y.1 t) = 0 := hy
      linarith
    generalize y.1 t = w at hy1
    induction w using OnePoint.rec with
    | infty => simp at hy1
    | coe w =>
      refine ⟨w, hgsupp w ?_, rfl⟩
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe] at hy1
      rw [hy1]
      exact one_ne_zero
  obtain ⟨p, hp, hp1⟩ := exists_between hlt
  have hev : ∀ᶠ z in 𝓝 x, T t g z < p := (map_continuous (T t g)).continuousAt.eventually (Iio_mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨t, ht0, p, (hQ.isFellerSemigroup.nonneg t g hg0 x).trans hp.le, hp1, min ε (r / 2), by positivity, g, hg0, fun z hz ↦ ?_⟩
  exact ⟨hgone z (Metric.closedBall_subset_closedBall (min_le_right _ _) hz),
    (hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)).le⟩

/-- Step for [kallenberg2021], Lemma 17.22: if `g ≥ 0`, and `g = 1` and `T_t g ≤ p` on the closed
ball `C`, then the process is in `C` at all the times `0, t, …, n t` with probability at most
`p ^ n`. -/
private lemma measureReal_forall_mem_closedBall_le (hQ : IsFellerFamily T Q) (x : S) {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p)
    {h : ℝ} {g : C₀(S, ℝ)} (hg0 : ∀ z, 0 ≤ g z) (hg : ∀ z ∈ Metric.closedBall x h, g z = 1 ∧ T t g z ≤ p) (n : ℕ) :
    (Q x).real {y | ∀ k ≤ n, y.1 (k * t) ∈ ((↑) : S → OnePoint S) '' Metric.closedBall x h} ≤ p ^ n := by
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  have hX := (isFellerProcess_canonical hQ (Measure.dirac (x : OnePoint S))).2.2
  rw [Measure.dirac_bind Q.measurable] at hX
  let B : Set (OnePoint S) := ((↑) : S → OnePoint S) '' Metric.closedBall x h
  have hB : MeasurableSet B := by
    have hB' : B = (((↑) : S → OnePoint S) '' (Metric.closedBall x h)ᶜ ∪ {OnePoint.infty})ᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp [B]
      | coe z => simp [B]
    rw [hB']
    exact ((OnePoint.isOpenMap_coe _ Metric.isClosed_closedBall.isOpen_compl).measurableSet.union
      (measurableSet_singleton _)).compl
  let A : ℕ → Set (FellerPath S) := fun n ↦ {y | ∀ k ≤ n, y.1 (k * t) ∈ B}
  have hA (n : ℕ) : MeasurableSet[fellerFiltration S (n * t)] (A n) := by
    have : A n = ⋂ k ∈ Set.Iic n, (fun y : FellerPath S ↦ y.1 (k * t)) ⁻¹' B := by
      ext y
      simp [A]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun k hk ↦ ?_
    have hkn : (k : ℝ≥0) * t ≤ n * t := by
      gcongr
      exact hk
    exact (adapted_eval (S := S)).measurable_le hkn hB
  have hA' (n : ℕ) : MeasurableSet (A n) := (fellerFiltration S).le _ _ (hA n)
  have hint (f : C₀(S, ℝ)) (s : ℝ≥0) : Integrable (fun y : FellerPath S ↦ f.toOnePoint (y.1 s)) (Q x) :=
    Integrable.of_bound (f.toOnePoint.continuous.measurable.comp (measurable_fellerPath_eval s)).aestronglyMeasurable
      ‖f.toOnePoint‖ (ae_of_all _ fun y ↦ f.toOnePoint.norm_coe_le_norm _)
  have hgK (z : OnePoint S) : 0 ≤ g.toOnePoint z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe z => exact hg0 z
  change (Q x).real (A n) ≤ p ^ n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : A (n + 1) ⊆ A n := fun y hy k hk ↦ hy k (hk.trans n.le_succ)
    have hlt : (n : ℝ≥0) * t < (n + 1 : ℕ) * t := by
      gcongr
      exact n.lt_succ_self
    have hdiff : ((n + 1 : ℕ) : ℝ≥0) * t - n * t = t := by
      rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_left]
    have hM := setIntegral_toOnePoint_rightCont hX (fun y ↦ y.2.isCadlag.isRightContinuous) hlt g
      ((fellerFiltration S).le_rightCont _ _ (hA n))
    rw [hdiff] at hM
    calc (Q x).real (A (n + 1)) = ∫ y in A (n + 1), (1 : ℝ) ∂Q x := by simp
      _ ≤ ∫ y in A (n + 1), g.toOnePoint (y.1 ((n + 1 : ℕ) * t)) ∂Q x := by
        refine setIntegral_mono_on (integrable_const _).integrableOn (hint g _).integrableOn (hA' _) fun y hy ↦ ?_
        obtain ⟨z, hz, hzy⟩ := hy (n + 1) le_rfl
        rw [← hzy, ZeroAtInftyContinuousMap.toOnePoint_coe, (hg z hz).1]
      _ ≤ ∫ y in A n, g.toOnePoint (y.1 ((n + 1 : ℕ) * t)) ∂Q x :=
        setIntegral_mono_set (hint g _).integrableOn (ae_of_all _ fun y ↦ hgK _) hsub.eventuallyLE
      _ = ∫ y in A n, (T t g).toOnePoint (y.1 (n * t)) ∂Q x := hM
      _ ≤ ∫ y in A n, p ∂Q x := by
        refine setIntegral_mono_on (hint _ _).integrableOn (integrable_const _).integrableOn (hA' _) fun y hy ↦ ?_
        obtain ⟨z, hz, hzy⟩ := hy n le_rfl
        rw [← hzy, ZeroAtInftyContinuousMap.toOnePoint_coe]
        exact (hg z hz).2
      _ = (Q x).real (A n) * p := by simp
      _ ≤ p ^ n * p := mul_le_mul_of_nonneg_right ih hp
      _ = p ^ (n + 1) := (pow_succ p n).symm

/-- [kallenberg2021], Lemma 17.22: if `x ∈ S` is not absorbing, then `E_x τ_h < ∞` for all small
enough `h > 0`. The metric is any metric compatible with the topology of `S`. -/
theorem eventually_lintegral_escapeTime_lt_top (hQ : IsFellerFamily T Q) {x : S} (hx : ¬ IsAbsorbingState (Q x) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x < ∞ := by
  obtain ⟨t, ht, p, hp, hp1, h₀, hh₀, g, hg0, hg⟩ := exists_semigroup_le hQ hx
  obtain ⟨hQm, hstart⟩ := isMarkovKernel_of_isFellerFamily hQ
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  filter_upwards [Ioc_mem_nhdsGT hh₀] with h hh
  have hbound (n : ℕ) : Q x {y | ((n * t : ℝ≥0) : WithTop ℝ≥0) < escapeTime h y.1} ≤ ENNReal.ofReal p ^ n := by
    have h1 := measureReal_forall_mem_closedBall_le hQ x ht hp hg0
      (fun z hz ↦ hg z (Metric.closedBall_subset_closedBall hh.2 hz)) n
    rw [← ENNReal.ofReal_pow hp]
    refine le_trans (measure_mono_ae ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h1)
    filter_upwards [hstart x] with y hy hlt k hk
    by_contra hout
    have hle : escapeTime h y.1 ≤ ((k * t : ℝ≥0) : WithTop ℝ≥0) := by
      rw [(escapeTime_spec x hh.1.le).1 y.1 hy]
      exact sInf_le ⟨k * t, hout, rfl⟩
    have hkn : (k : ℝ≥0) * t ≤ n * t := by gcongr
    exact not_lt_of_ge (hle.trans (WithTop.coe_le_coe.2 hkn)) hlt
  refine (lintegral_timeToENNReal_le ht hbound).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
  exact ENNReal.ofReal_lt_one.2 hp1

/-- For `h > 0`, the escape time `τ_h` is measurable as a function with values in `[0, ∞]`. -/
theorem measurable_timeToENNReal_escapeTime {h : ℝ} (hh : 0 < h) :
    Measurable fun y : FellerPath S ↦ timeToENNReal (escapeTime h y.1) := by
  refine measurable_timeToENNReal_comp fun t ↦ ?_
  have h1 := (fellerFiltration S).le t _ (isStoppingTime_escapeTime hh t)
  have h2 : {y : FellerPath S | (t : WithTop ℝ≥0) < escapeTime h y.1} =
      {y : FellerPath S | escapeTime h y.1 ≤ (t : WithTop ℝ≥0)}ᶜ := by
    ext y
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact lt_iff_not_ge
  rw [h2]
  exact h1.compl

/-- For the quotient in Theorem 17.23: `E_x τ_h > 0` for every `x ∈ S` and `h > 0`, since the paths
are right-continuous at time `0`. -/
theorem lintegral_escapeTime_pos (hQ : IsFellerFamily T Q) (x : S) {h : ℝ} (hh : 0 < h) :
    0 < ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x := by
  obtain ⟨hQm, hstart⟩ := isMarkovKernel_of_isFellerFamily hQ
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  have hpos : ∀ᵐ y ∂Q x, 0 < timeToENNReal (escapeTime h y.1) := by
    filter_upwards [hstart x] with y hy
    have hU : ((↑) : S → OnePoint S) '' Metric.ball x h ∈ 𝓝 (y.1 0) := by
      rw [hy]
      exact (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self hh, rfl⟩
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), y.1 s ∈ ((↑) : S → OnePoint S) '' Metric.ball x h :=
      y.2.isCadlag.isRightContinuous 0 hU
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : ℝ≥0) < 1)).1 hev
    have hδτ : (δ : WithTop ℝ≥0) ≤ escapeTime h y.1 := by
      rw [(escapeTime_spec x hh.le).1 y.1 hy]
      refine le_sInf ?_
      rintro _ ⟨s, hs, rfl⟩
      refine WithTop.coe_le_coe.2 (not_lt.1 fun hsδ ↦ hs ?_)
      rcases eq_or_ne s 0 with rfl | hs0
      · exact ⟨x, Metric.mem_closedBall_self hh.le, hy.symm⟩
      · exact Set.image_mono Metric.ball_subset_closedBall (hsub ⟨pos_iff_ne_zero.2 hs0, hsδ⟩)
    exact (coe_lt_timeToENNReal_iff 0 _).2 (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hδ) hδτ)
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have hz := (lintegral_eq_zero_iff (measurable_timeToENNReal_escapeTime hh)).1 h0
  obtain ⟨y, hy1, hy2⟩ := (hpos.and hz).exists
  exact hy1.ne' hy2

/-- Under uniform killing, the escape time `τ_h` is almost surely the terminal time, for every
`h > 0`. -/
private lemma escapeTime_ae_eq_terminalTime {c : ℝ≥0} (hQ : IsFellerFamily (uniformKilling S c) Q) (x : S) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ y ∂Q x, escapeTime h y.1 = terminalTime y.1 := by
  filter_upwards [(isMarkovKernel_of_isFellerFamily hQ).2 x, (isFellerFamily_uniformKilling hQ x 0).1] with y hy hstay
  rw [(escapeTime_spec x hh.le).1 y.1 hy]
  have hset : {t : ℝ≥0 | y.1 t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall x h} =
      {t : ℝ≥0 | terminalTime y.1 ≤ (t : WithTop ℝ≥0)} := by
    ext t
    constructor
    · intro ht
      by_contra hlt
      exact ht ⟨x, Metric.mem_closedBall_self hh.le, (hstay t (not_le.1 hlt)).symm⟩
    · rintro ht ⟨z, -, hz⟩
      rw [(eq_infty_iff_terminalTime_le y t).1.2 ht] at hz
      exact OnePoint.coe_ne_infty z hz
  rw [hset, sInf_image_coe_eq]

/-- Check of `escapeTime` and `IsAbsorbingState`: for uniform killing at rate `c`, `E_x τ_h = 1 / c`
for every `h > 0`, which is `∞` if `c = 0`, and the states of `S` are absorbing iff `c = 0`. -/
theorem lintegral_escapeTime_uniformKilling {c : ℝ≥0} (hQ : IsFellerFamily (uniformKilling S c) Q) (x : S) :
    (∀ h : ℝ, 0 < h → ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x = (c : ℝ≥0∞)⁻¹) ∧
      (IsAbsorbingState (Q x) x ↔ c = 0) := by
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  refine ⟨fun h hh ↦ ?_, fun habs ↦ ?_, ?_⟩
  · rw [lintegral_congr_ae ((escapeTime_ae_eq_terminalTime hQ x hh).mono fun y hy ↦ congrArg timeToENNReal hy)]
    refine lintegral_timeToENNReal_of_exp (fun t ↦ ?_) fun t ↦ (isFellerFamily_uniformKilling hQ x t).2
    have hset : {y : FellerPath S | (t : WithTop ℝ≥0) < terminalTime y.1} =
        (fun y : FellerPath S ↦ y.1 t) ⁻¹' {OnePoint.infty}ᶜ := by
      ext y
      exact not_le.symm.trans (not_congr (eq_infty_iff_terminalTime_le y t).1.symm)
    rw [hset]
    exact measurable_fellerPath_eval t (measurableSet_singleton _).compl
  · have h1 : Q x {y | ((1 : ℝ≥0) : WithTop ℝ≥0) < terminalTime y.1} = 1 := by
      refine (measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ
      filter_upwards [habs] with y hy
      refine not_le.1 fun hle ↦ OnePoint.coe_ne_infty x ?_
      rw [← hy 1]
      exact (eq_infty_iff_terminalTime_le y 1).1.2 hle
    rw [(isFellerFamily_uniformKilling hQ x 1).2, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at h1
    simpa using h1
  · rintro rfl
    refine ((isAbsorbingState_tfae hQ x).out 1 3).2 fun t f ↦ ?_
    simp [uniformKilling]

end EscapeMean

end Kallenberg.Internal.Feller
