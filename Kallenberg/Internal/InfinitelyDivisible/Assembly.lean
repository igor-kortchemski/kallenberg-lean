/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Real.Cardinality
public import Kallenberg.Internal.InfinitelyDivisible.Closure
public import Kallenberg.Internal.InfinitelyDivisible.Remainder
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness

/-! # Auxiliary results ([kallenberg2021], Theorem 7.7)

Extraction of a limit Lévy measure, closure of the laws with a Lévy–Khinchin exponent under weak
convergence, and the convergence criterion of Theorem 7.7 for these laws. -/
set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-! ### Elementary facts about punctured tests -/

/-- The `ENNReal` weight `min (‖x‖ ^ 2) 1` is the `ofReal` of the real weight. -/
private lemma min_enorm_sq_eq_ofReal_min {E : Type*} [SeminormedAddCommGroup E]
    (x : E) :
    min (‖x‖ₑ ^ 2) 1 = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
  rw [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]

/-- A punctured test vanishes at the origin. -/
private lemma puncturedTest_eq_zero_at_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) : f 0 = 0 := by
  have h1 : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.continuous.tendsto 0
  have h2 : Tendsto f (𝓝 0) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hf.eventually_eq_zero.mono fun x hx => hx.symm)
  exact tendsto_nhds_unique h1 h2

/-- A punctured test vanishes on a ball around the origin. -/
private lemma puncturedTest_exists_pos_norm_lt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∃ δ > 0, ∀ x, ‖x‖ < δ → f x = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hf.eventually_eq_zero
  exact ⟨δ, hδ, fun x hx => h (y := x) (by simpa [Metric.mem_ball] using hx)⟩

/-- A punctured test is bounded, since its limit at infinity is finite. -/
private lemma puncturedTest_bounded {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  have hev := hl (Metric.ball_mem_nhds l zero_lt_one)
  rw [Filter.mem_map] at hev
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hev
  have hbdd : ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C :=
    hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max (1 + |l|) (max C 0), le_max_of_le_left (by positivity), fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    exact h1.trans ((le_max_left C 0).trans (le_max_right _ _))
  · have hxs : dist (f x) l < 1 := hKs hx
    rw [Real.dist_eq] at hxs
    have h1 : |f x| ≤ |f x - l| + |l| := by
      simpa [sub_eq_add_neg, add_comm] using abs_add_le (f x - l) l
    have h2 : |f x - l| ≤ 1 := le_of_lt hxs
    linarith [le_max_left (1 + |l|) (max C 0)]

/-- The ratio of a punctured test by `min (‖x‖ ^ 2) 1` is nonnegative. -/
private lemma puncturedTest_nonneg_div_weight {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∀ x, 0 ≤ f x / min (‖x‖ ^ 2) 1 := fun x =>
  div_nonneg (hf.nonneg x) (le_min (sq_nonneg _) zero_le_one)

/-- The ratio of a punctured test by `min (‖x‖ ^ 2) 1` is continuous. -/
private lemma puncturedTest_continuous_div_weight {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    Continuous (fun x : E ↦ f x / min (‖x‖ ^ 2) 1) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    obtain ⟨δ, hδ, hδf⟩ := puncturedTest_exists_pos_norm_lt hf
    have hev : (fun _ : E ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : E)] (fun y : E ↦ f y / min (‖y‖ ^ 2) 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [hδf y hy, zero_div]
    have hcont0 : ContinuousAt (fun _ : E ↦ (0 : ℝ)) 0 := continuousAt_const
    exact hcont0.congr hev
  · have hw : min (‖x‖ ^ 2) 1 ≠ 0 := by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact (lt_min (pow_pos hpos 2) zero_lt_one).ne'
    exact hf.continuous.continuousAt.div (by fun_prop) hw

/-- The ratio of a punctured test by `min (‖x‖ ^ 2) 1` is bounded above. -/
private lemma puncturedTest_bounded_div_weight {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, f x / min (‖x‖ ^ 2) 1 ≤ B := by
  obtain ⟨M, hM0, hM⟩ := puncturedTest_bounded hf
  obtain ⟨δ, hδ, hδf⟩ := puncturedTest_exists_pos_norm_lt hf
  let mδ : ℝ := min (δ ^ 2) 1
  have hmδ : 0 < mδ := lt_min (pow_pos hδ 2) zero_lt_one
  refine ⟨M / mδ, div_nonneg hM0 hmδ.le, fun x => ?_⟩
  by_cases hx : ‖x‖ < δ
  · rw [hδf x hx, zero_div]
    exact div_nonneg hM0 hmδ.le
  · have hx' : δ ≤ ‖x‖ := not_lt.mp hx
    have hw : mδ ≤ min (‖x‖ ^ 2) 1 :=
      min_le_min (pow_le_pow_left₀ hδ.le hx' 2) le_rfl
    have hwpos : 0 < min (‖x‖ ^ 2) 1 := lt_of_lt_of_le hmδ hw
    have hle : f x ≤ M := (le_abs_self _).trans (hM x)
    have hdiv1 : f x / min (‖x‖ ^ 2) 1 ≤ M / min (‖x‖ ^ 2) 1 :=
      div_le_div_of_nonneg_right hle hwpos.le
    have hdiv2 : M / min (‖x‖ ^ 2) 1 ≤ M / mδ :=
      div_le_div_of_nonneg_left hM0 hmδ hw
    exact hdiv1.trans hdiv2

/-! ### A subsequence principle -/

/-- In any topological space, a sequence converges to `L` if every subsequence has a further
subsequence converging to `L`. -/
private theorem tendsto_of_subseq_tendsto {X : Type*} [TopologicalSpace X] {x : ℕ → X} {L : X}
    (h : ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n ↦ x (k (l n))) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnot
  rw [Filter.Tendsto] at hnot
  obtain ⟨U, hU⟩ := not_forall.mp hnot
  have hU_nhds : U ∈ 𝓝 L := by
    by_contra hcon
    exact hU (fun hmem => (hcon hmem).elim)
  have hU_not : ¬ (x ⁻¹' U ∈ atTop) := fun hmem => hU (fun _ => hmem)
  have hfreq : ∃ᶠ n in atTop, x n ∉ U := Filter.not_eventually.mp hU_not
  obtain ⟨k, hk, hkout⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨l, hl, hconv⟩ := h k hk
  have hev : ∀ᶠ n in atTop, x (k (l n)) ∈ U := hconv hU_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact hkout (l N) (hN N le_rfl)

/-! ### The weighted finite measure -/

/-- The weight `min (‖x‖ ^ 2) 1` used to turn a Lévy measure into a finite measure. -/
private noncomputable def levyWeight {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℝ :=
  min (‖x‖ ^ 2) 1

/-- The finite measure with density `min (‖x‖ ^ 2) 1` against a Lévy measure. -/
private noncomputable def weightedMeasure {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure E) : Measure E :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (levyWeight x))

private lemma measurable_ofReal_levyWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (fun x : E ↦ ENNReal.ofReal (levyWeight x)) := by
  unfold levyWeight
  exact ENNReal.measurable_ofReal.comp
    (((continuous_norm.pow 2).min continuous_const).measurable)

private lemma isFiniteMeasure_weightedMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ν : Measure E} (hν : ν.IsLevyMeasure) :
    IsFiniteMeasure (weightedMeasure ν) := by
  constructor
  rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : (∫⁻ x, ENNReal.ofReal (levyWeight x) ∂ν) = ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν :=
    lintegral_congr fun x => by rw [levyWeight, ← min_enorm_sq_eq_ofReal_min]
  rw [h]
  exact hν.lintegral_lt_top

private lemma weightedMeasure_apply {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure E) {s : Set E} (hs : MeasurableSet s) :
    weightedMeasure ν s = ∫⁻ x in s, ENNReal.ofReal (levyWeight x) ∂ν := by
  rw [weightedMeasure, withDensity_apply _ hs]

private lemma weightedMeasure_univ {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure E) :
    weightedMeasure ν Set.univ = ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
  rw [weightedMeasure_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_congr fun x => (min_enorm_sq_eq_ofReal_min x).symm

/-- The pointwise identity removing the weight from a punctured test. -/
private lemma puncturedTest_div_weight_mul {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) (x : E) :
    ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) * ENNReal.ofReal (min (‖x‖ ^ 2) 1) =
      ENNReal.ofReal (f x) := by
  by_cases hx : x = 0
  · subst hx
    rw [puncturedTest_eq_zero_at_zero hf]
    simp
  · have hw : 0 < min (‖x‖ ^ 2) 1 := by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact lt_min (pow_pos hpos 2) zero_lt_one
    rw [← ENNReal.ofReal_mul (div_nonneg (hf.nonneg x) hw.le), div_mul_cancel₀ _ hw.ne']

/-- For a punctured test, the integral against `ν` equals the integral of the quotient by the
weight against the weighted finite measure `weightedMeasure ν`. -/
private lemma lintegral_puncturedTest_eq_weighted {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf : IsPuncturedTest f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν =
      ∫⁻ x, ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂(weightedMeasure ν) := by
  have hcont_min : Continuous fun x : E ↦ min (‖x‖ ^ 2) 1 := by fun_prop
  have hg : Measurable (fun x : E ↦ ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact hf.continuous.measurable.div hcont_min.measurable
  have h := lintegral_withDensity_eq_lintegral_mul ν (measurable_ofReal_levyWeight (E := E))
    (g := fun x : E ↦ ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1)) hg
  rw [weightedMeasure, h]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, mul_comm, levyWeight, puncturedTest_div_weight_mul hf x]

/-- The reciprocal of the weight, used as a density against the weighted finite measure. -/
private noncomputable def invLevyWeight {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℝ≥0∞ :=
  (ENNReal.ofReal (levyWeight x))⁻¹

private lemma measurable_invLevyWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (fun x : E ↦ invLevyWeight x) :=
  (measurable_ofReal_levyWeight (E := E)).inv

private lemma weightedMeasure_tail_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : Measure E) {s : Set E} (hs : MeasurableSet s) :
    weightedMeasure ν s ≤ ν s := by
  rw [weightedMeasure_apply ν hs, ← setLIntegral_one]
  refine setLIntegral_mono' hs fun x _ => ?_
  unfold levyWeight
  exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)

private lemma weightedMeasure_univ_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ν : Measure E} {C : ℝ≥0}
    (hC : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ C) :
    weightedMeasure ν Set.univ ≤ C := by
  rw [weightedMeasure_univ]
  exact hC

/-- For a finite measure, the tail outside a large ball is eventually smaller than any positive
threshold. -/
private lemma exists_radius_probabilityMeasure_tail_lt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : ProbabilityMeasure E) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, (μ : Measure E) {x | R < ‖x‖} ≤ ε := by
  have hmeas : ∀ R : ℝ, NullMeasurableSet {x : E | R < ‖x‖} (μ : Measure E) := fun R =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet
  have hanti : Antitone fun R : ℝ => {x : E | R < ‖x‖} := fun R R' hRR' x hx =>
    lt_of_le_of_lt hRR' hx
  have hfin : ∃ R : ℝ, (μ : Measure E) {x : E | R < ‖x‖} ≠ ∞ := by
    refine ⟨0, ?_⟩
    have hle : (μ : Measure E) {x : E | (0 : ℝ) < ‖x‖} ≤ (1 : ℝ≥0∞) := by
      calc (μ : Measure E) {x : E | (0 : ℝ) < ‖x‖} ≤ (μ : Measure E) Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure E))
    (s := fun R : ℝ => {x : E | R < ‖x‖}) hmeas hanti hfin
  have hinter : (⋂ R : ℝ, {x : E | R < ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have h1 : ‖x‖ + 1 < ‖x‖ := h (‖x‖ + 1)
    linarith
  rw [hinter, measure_empty] at ht
  have hev : ∀ᶠ R in atTop, (μ : Measure E) {x : E | R < ‖x‖} < ε :=
    ht (isOpen_Iio.mem_nhds hε)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  refine ⟨max R₀ 0, le_max_right _ _, fun R hR => ?_⟩
  exact le_of_lt (hR₀ R (le_trans (le_max_left _ _) hR))

/-- For a punctured test, the integral against the density `1 / w` (on `{0}ᶜ`) of a finite
measure equals the integral of the quotient by `w` against that measure. -/
private lemma lintegral_puncturedTest_eq_invDensity {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {m₀ : Measure E} {f : E → ℝ}
    (hf : IsPuncturedTest f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂((m₀.restrict {0}ᶜ).withDensity (fun x ↦ invLevyWeight x)) =
      ∫⁻ x, ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂m₀ := by
  have hf_meas : Measurable fun x : E ↦ ENNReal.ofReal (f x) :=
    ENNReal.measurable_ofReal.comp hf.continuous.measurable
  have h1 := lintegral_withDensity_eq_lintegral_mul (m₀.restrict {0}ᶜ)
    (measurable_invLevyWeight (E := E)) (g := fun x : E ↦ ENNReal.ofReal (f x)) hf_meas
  rw [h1]
  simp only [Pi.mul_apply]
  have h2 : ∫⁻ x in {0}ᶜ, invLevyWeight x * ENNReal.ofReal (f x) ∂m₀
      = ∫⁻ x in {0}ᶜ, ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂m₀ := by
    refine setLIntegral_congr_fun (MeasurableSet.compl (MeasurableSet.singleton 0)) ?_
    intro x hx
    dsimp only
    have hx0 : x ≠ 0 := hx
    have hw : 0 < min (‖x‖ ^ 2) 1 := by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      exact lt_min (pow_pos hpos 2) zero_lt_one
    unfold invLevyWeight levyWeight
    rw [ENNReal.ofReal_div_of_pos hw, div_eq_mul_inv, mul_comm]
  rw [h2]
  have hzero : ∫⁻ x in ({0} : Set E), ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂m₀ = 0 := by
    have hg0 : ENNReal.ofReal (f 0 / min (‖(0 : E)‖ ^ 2) 1) = 0 := by
      simp [puncturedTest_eq_zero_at_zero hf]
    calc
      ∫⁻ x in ({0} : Set E), ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂m₀
          = ∫⁻ x in ({0} : Set E), (0 : ℝ≥0∞) ∂m₀ := by
            refine setLIntegral_congr_fun (MeasurableSet.singleton 0) ?_
            intro x hx
            rw [Set.mem_singleton_iff.mp hx]
            exact hg0
      _ = 0 := by simp
  have hadd := lintegral_add_compl (fun x : E ↦ ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1))
    (μ := m₀) (MeasurableSet.singleton (0 : E))
  rw [hzero, zero_add] at hadd
  exact hadd

/-- If the weighted masses converge to a positive limit, a subsequence of the Lévy measures
converges puncturedly to a Lévy measure. -/
private theorem exists_subseq_tendstoPunctured_of_pos {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n ≤ C)
    (htail : Tendsto (fun R : ℝ ↦ ⨆ n, ν n {x | R < ‖x‖}) atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : StrictMono k) {c : ℝ} (hc : 0 < c)
    (hmass : Tendsto (fun n ↦ (weightedMeasure (ν (k n)) Set.univ).toReal) atTop (𝓝 c)) :
    ∃ (l : ℕ → ℕ) (ν₀ : Measure (EuclideanSpace ℝ (Fin d))), StrictMono l ∧
      ν₀.IsLevyMeasure ∧ TendstoPunctured (fun n ↦ ν (k (l n))) atTop ν₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let m : ℕ → Measure E := fun n => weightedMeasure (ν (k n))
  have hm_le : ∀ n, m n Set.univ ≤ C := fun n => weightedMeasure_univ_le (hC (k n))
  have hm_ne_top : ∀ n, m n Set.univ ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (by simp) (hm_le n)
  let cInf : ℝ≥0∞ := ENNReal.ofReal c
  have hcInf_pos : 0 < cInf := ENNReal.ofReal_pos.mpr hc
  have hcInf_ne_top : cInf ≠ ∞ := ENNReal.ofReal_ne_top
  have hm_enn : Tendsto (fun n ↦ m n Set.univ) atTop (𝓝 cInf) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto c).comp hmass
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    exact ENNReal.ofReal_toReal (hm_ne_top n)
  have hcInf_half_pos : 0 < cInf / 2 := ENNReal.div_pos hcInf_pos.ne' (by simp)
  have hcInf_half_lt : cInf / 2 < cInf := ENNReal.half_lt_self hcInf_pos.ne' hcInf_ne_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hm_enn.eventually_ne hcInf_pos.ne')
  let k₁ : ℕ → ℕ := fun n => k (n + N)
  have hk₁ : StrictMono k₁ := fun a b hab => hk (Nat.add_lt_add_right hab N)
  let m₁ : ℕ → Measure E := fun n => weightedMeasure (ν (k₁ n))
  have hm₁_enn : Tendsto (fun n ↦ m₁ n Set.univ) atTop (𝓝 cInf) := by
    simpa only [Function.comp_def, m₁, k₁, m] using hm_enn.comp (tendsto_add_atTop_nat N)
  have hm₁_real : Tendsto (fun n ↦ (m₁ n Set.univ).toReal) atTop (𝓝 c) := by
    simpa only [Function.comp_def, m₁, k₁, m] using hmass.comp (tendsto_add_atTop_nat N)
  have hm₁_pos : ∀ n, m₁ n Set.univ ≠ 0 := fun n => hN (n + N) (Nat.le_add_left N n)
  have hm₁_ne_top : ∀ n, m₁ n Set.univ ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (by simp) (weightedMeasure_univ_le (hC (k₁ n)))
  let ρ : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(m₁ n Set.univ)⁻¹ • m₁ n, by
      constructor
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (hm₁_pos n) (hm₁_ne_top n)⟩
  have hρ_coe : ∀ n, (ρ n : Measure E) = (m₁ n Set.univ)⁻¹ • m₁ n := fun _ => rfl
  have hm₁_eq : ∀ n, m₁ n = (m₁ n Set.univ) • (ρ n : Measure E) := by
    intro n
    rw [hρ_coe n, smul_smul, ENNReal.mul_inv_cancel (hm₁_pos n) (hm₁_ne_top n), one_smul]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm₁_enn.eventually_const_le hcInf_half_lt)
  have hB_exists : ∃ B : ℝ≥0, ∀ n, (m₁ n Set.univ)⁻¹ ≤ (B : ℝ≥0∞) := by
    let B : ℝ≥0 := (Finset.range N₁).sup (fun n => ((m₁ n Set.univ)⁻¹).toNNReal) ⊔
      ((cInf / 2)⁻¹).toNNReal
    refine ⟨B, fun n => ?_⟩
    by_cases hn : n < N₁
    · have hle : ((m₁ n Set.univ)⁻¹).toNNReal ≤
          (Finset.range N₁).sup (fun n => ((m₁ n Set.univ)⁻¹).toNNReal) :=
        Finset.le_sup (s := Finset.range N₁) (f := fun n => ((m₁ n Set.univ)⁻¹).toNNReal)
          (Finset.mem_range.mpr hn)
      have hle' : ((m₁ n Set.univ)⁻¹).toNNReal ≤ B := hle.trans le_sup_left
      calc (m₁ n Set.univ)⁻¹ = (((m₁ n Set.univ)⁻¹).toNNReal : ℝ≥0∞) := by
            rw [ENNReal.coe_toNNReal]
            exact ENNReal.inv_ne_top.mpr (hm₁_pos n)
        _ ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle'
    · have hn' : N₁ ≤ n := le_of_not_gt hn
      have hge : cInf / 2 ≤ m₁ n Set.univ := hN₁ n hn'
      have hinv : (m₁ n Set.univ)⁻¹ ≤ (cInf / 2)⁻¹ := ENNReal.inv_le_inv.mpr hge
      have hle' : ((cInf / 2)⁻¹).toNNReal ≤ B := le_sup_right
      calc (m₁ n Set.univ)⁻¹ ≤ (cInf / 2)⁻¹ := hinv
        _ = (((cInf / 2)⁻¹).toNNReal : ℝ≥0∞) := by
            rw [ENNReal.coe_toNNReal]
            exact ENNReal.inv_ne_top.mpr hcInf_half_pos.ne'
        _ ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle'
  obtain ⟨B, hB⟩ := hB_exists
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ∞
    · refine ⟨∅, isCompact_empty, ?_⟩
      intro μ _
      rw [hεtop]
      simp
    let δ : ℝ≥0∞ := ε / (2 * ((B : ℝ≥0∞) + 1))
    have h2B_ne_top : 2 * ((B : ℝ≥0∞) + 1) ≠ ∞ := by
      have h1 : ((B : ℝ≥0∞) + 1) ≠ ∞ := by simp
      exact ENNReal.mul_ne_top (by norm_num) h1
    have hδ_pos : 0 < δ := by
      refine ENNReal.div_pos hε.ne' ?_
      exact h2B_ne_top
    have hBδ_le : (B : ℝ≥0∞) * δ ≤ ε := by
      have hB_le : (B : ℝ≥0∞) ≤ 2 * ((B : ℝ≥0∞) + 1) := by
        have h1 : (B : ℝ≥0∞) ≤ (B : ℝ≥0∞) + 1 := le_add_right le_rfl
        have h2 : (B : ℝ≥0∞) + 1 ≤ 2 * ((B : ℝ≥0∞) + 1) := by
          have hpos : (0 : ℝ≥0∞) < (B : ℝ≥0∞) + 1 := by positivity
          calc (B : ℝ≥0∞) + 1 = 1 * ((B : ℝ≥0∞) + 1) := (one_mul _).symm
            _ ≤ 2 * ((B : ℝ≥0∞) + 1) := by gcongr; norm_num
        exact h1.trans h2
      calc (B : ℝ≥0∞) * δ ≤ (2 * ((B : ℝ≥0∞) + 1)) * δ := by gcongr
        _ = ε := by
            dsimp only [δ]
            rw [ENNReal.mul_div_cancel]
            · simp
            · exact h2B_ne_top
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htail (isOpen_Iio.mem_nhds hδ_pos))
    have hRn : ∀ n, ∃ R : ℝ, 0 ≤ R ∧ ∀ R' ≥ R, (ρ n : Measure E) {x | R' < ‖x‖} ≤ ε :=
      fun n => exists_radius_probabilityMeasure_tail_lt (ρ n) hε
    choose Rn hRn0 hRn_le using hRn
    let Rfin : ℝ≥0 := (Finset.range N₁).sup (fun n => (Rn n).toNNReal)
    let R₀ : ℝ := max (max R₁ 0) (Rfin : ℝ)
    have hR₀_nonneg : 0 ≤ R₀ := le_trans (le_max_right R₁ 0) (le_max_left _ _)
    have hKc : (Metric.closedBall (0 : E) R₀)ᶜ = {x : E | R₀ < ‖x‖} := by
      ext x
      simp [Metric.mem_closedBall, dist_zero_right, not_le]
    refine ⟨Metric.closedBall (0 : E) R₀, isCompact_closedBall (0 : E) R₀, ?_⟩
    rintro μ ⟨νprob, hνprob, hμ⟩
    rw [← hμ]
    obtain ⟨n, rfl⟩ := hνprob
    rw [hKc]
    by_cases hn : n < N₁
    · have hle : Rn n ≤ (Rfin : ℝ) := by
        have h1 : (Rn n).toNNReal ≤ Rfin :=
          Finset.le_sup (s := Finset.range N₁) (f := fun n => (Rn n).toNNReal)
            (Finset.mem_range.mpr hn)
        calc Rn n = ((Rn n).toNNReal : ℝ) := (Real.coe_toNNReal (Rn n) (hRn0 n)).symm
          _ ≤ (Rfin : ℝ) := by exact_mod_cast h1
      exact hRn_le n R₀ (le_trans hle (le_max_right _ _))
    · have hn' : N₁ ≤ n := le_of_not_gt hn
      calc (ρ n : Measure E) {x : E | R₀ < ‖x‖}
          = (m₁ n Set.univ)⁻¹ * m₁ n {x : E | R₀ < ‖x‖} := by
              rw [hρ_coe n, Measure.smul_apply, smul_eq_mul]
        _ ≤ (m₁ n Set.univ)⁻¹ * ν (k₁ n) {x : E | R₀ < ‖x‖} := by
              refine mul_le_mul_right ?_ _
              exact weightedMeasure_tail_le (ν (k₁ n)) (s := {x : E | R₀ < ‖x‖})
                (isOpen_lt continuous_const continuous_norm).measurableSet
        _ ≤ (B : ℝ≥0∞) * ν (k₁ n) {x : E | R₀ < ‖x‖} := by gcongr; exact hB n
        _ ≤ (B : ℝ≥0∞) * (⨆ m, ν m {x : E | R₀ < ‖x‖}) := by
              gcongr
              exact le_iSup (fun m => ν m {x : E | R₀ < ‖x‖}) (k₁ n)
        _ ≤ (B : ℝ≥0∞) * δ := by
              gcongr
              exact le_of_lt (hR₁ R₀ (le_trans (le_max_left R₁ 0) (le_max_left _ _)))
        _ ≤ ε := hBδ_le
  have hcomp : IsCompact (closure (Set.range ρ)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ρ₀, -, φ, hφ_mono, hρφ⟩ :=
    hcomp.tendsto_subseq (x := ρ) (fun n => subset_closure ⟨n, rfl⟩)
  let k₂ : ℕ → ℕ := fun n => k₁ (φ n)
  have hk₂ : StrictMono k₂ := hk₁.comp hφ_mono
  have hm₂_real : Tendsto (fun n ↦ (weightedMeasure (ν (k₂ n)) Set.univ).toReal) atTop (𝓝 c) := by
    simpa only [Function.comp_def, k₂, m₁] using hm₁_real.comp hφ_mono.tendsto_atTop
  let m₀ : Measure E := cInf • (ρ₀ : Measure E)
  have hm₀_univ : m₀ Set.univ = cInf := by
    dsimp only [m₀]
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hcInf_lt_top : cInf < ∞ := ENNReal.ofReal_lt_top
  let ν₀ : Measure E := (m₀.restrict {0}ᶜ).withDensity (fun x => invLevyWeight x)
  have hν₀_zero : ν₀ {0} = 0 := by
    dsimp only [ν₀]
    rw [withDensity_apply _ (MeasurableSet.singleton 0)]
    have h0 : (m₀.restrict {0}ᶜ) {0} = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton 0)]
      simp
    exact setLIntegral_measure_zero {0} (fun x => invLevyWeight x) h0
  have hν₀_lintegral : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν₀ < ∞ := by
    have hg_meas : Measurable (fun x : E ↦ min (‖x‖ₑ ^ 2) 1) := by
      simpa only [levyWeight, ← min_enorm_sq_eq_ofReal_min] using
        measurable_ofReal_levyWeight (E := E)
    have h1 := lintegral_withDensity_eq_lintegral_mul (m₀.restrict {0}ᶜ)
      (measurable_invLevyWeight (E := E)) (g := fun x : E ↦ min (‖x‖ₑ ^ 2) 1) hg_meas
    dsimp only [ν₀]
    rw [h1]
    simp only [Pi.mul_apply]
    have hcongr : ∀ x ∈ ({0}ᶜ : Set E),
        invLevyWeight x * min (‖x‖ₑ ^ 2) 1 = (1 : ℝ≥0∞) := by
      intro x hx
      have hx0 : x ≠ 0 := hx
      have hw : 0 < min (‖x‖ ^ 2) 1 := by
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        exact lt_min (pow_pos hpos 2) zero_lt_one
      unfold invLevyWeight levyWeight
      rw [min_enorm_sq_eq_ofReal_min]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top
    have h2 : ∫⁻ x, invLevyWeight x * min (‖x‖ₑ ^ 2) 1 ∂(m₀.restrict {0}ᶜ)
        = m₀ {0}ᶜ := by
      rw [show ∫⁻ x, invLevyWeight x * min (‖x‖ₑ ^ 2) 1 ∂(m₀.restrict {0}ᶜ)
          = ∫⁻ x in {0}ᶜ, invLevyWeight x * min (‖x‖ₑ ^ 2) 1 ∂m₀ from rfl]
      rw [setLIntegral_congr_fun (MeasurableSet.compl (MeasurableSet.singleton 0)) hcongr,
        setLIntegral_one]
    rw [h2]
    calc m₀ {0}ᶜ ≤ m₀ Set.univ := measure_mono (Set.subset_univ _)
      _ = cInf := hm₀_univ
      _ < ∞ := hcInf_lt_top
  have hν₀ : ν₀.IsLevyMeasure := ⟨hν₀_zero, hν₀_lintegral⟩
  refine ⟨fun n => φ n + N, ν₀, fun a b hab => Nat.add_lt_add_right (hφ_mono hab) N, hν₀, ?_⟩
  intro f hf
  obtain ⟨Bf, hBf0, hBf⟩ := puncturedTest_bounded_div_weight hf
  let g : E → ℝ := fun x => f x / min (‖x‖ ^ 2) 1
  have hg_cont : Continuous g := puncturedTest_continuous_div_weight hf
  have hg_nonneg : ∀ x, 0 ≤ g x := puncturedTest_nonneg_div_weight hf
  have hg_le : ∀ x, g x ≤ Bf := hBf
  let G : BoundedContinuousFunction E ℝ :=
    ⟨⟨g, hg_cont⟩, ⟨2 * Bf, fun x y => by
      rw [Real.dist_eq]
      have hx : |g x| ≤ Bf := by rw [abs_of_nonneg (hg_nonneg x)]; exact hg_le x
      have hy : |g y| ≤ Bf := by rw [abs_of_nonneg (hg_nonneg y)]; exact hg_le y
      calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
        _ ≤ Bf + Bf := add_le_add hx hy
        _ = 2 * Bf := by ring⟩⟩
  have hG_lim : Tendsto (fun n ↦ ∫ x, G x ∂(ρ (φ n) : Measure E)) atTop
      (𝓝 (∫ x, G x ∂(ρ₀ : Measure E))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρφ) G
  have h_int_m : ∀ n, ∫ x, G x ∂weightedMeasure (ν (k₂ n)) =
      (weightedMeasure (ν (k₂ n)) Set.univ).toReal * ∫ x, G x ∂(ρ (φ n) : Measure E) := by
    intro n
    have hm_eq_n : weightedMeasure (ν (k₂ n)) =
        (weightedMeasure (ν (k₂ n)) Set.univ) • (ρ (φ n) : Measure E) := by
      simpa [k₂, m₁] using hm₁_eq (φ n)
    conv_lhs => rw [hm_eq_n]
    rw [integral_smul_measure, smul_eq_mul]
  have h_int_m₀ : ∫ x, G x ∂m₀ = c * ∫ x, G x ∂(ρ₀ : Measure E) := by
    dsimp only [m₀, cInf]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  have h_prod_lim : Tendsto (fun n ↦ (weightedMeasure (ν (k₂ n)) Set.univ).toReal *
      ∫ x, G x ∂(ρ (φ n) : Measure E)) atTop (𝓝 (c * ∫ x, G x ∂(ρ₀ : Measure E))) :=
    hm₂_real.mul hG_lim
  have h_real_lim : Tendsto (fun n ↦ ∫ x, G x ∂weightedMeasure (ν (k₂ n))) atTop
      (𝓝 (∫ x, G x ∂m₀)) := by
    rw [h_int_m₀]
    exact h_prod_lim.congr' (Eventually.of_forall fun n => (h_int_m n).symm)
  have hint_m : ∀ n, Integrable g (weightedMeasure (ν (k₂ n))) := by
    intro n
    have : IsFiniteMeasure (weightedMeasure (ν (k₂ n))) :=
      isFiniteMeasure_weightedMeasure (hν (k₂ n))
    refine Integrable.of_bound (hg_cont.aestronglyMeasurable (μ := weightedMeasure (ν (k₂ n)))) Bf ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
    exact hg_le x
  have hint_m₀ : Integrable g m₀ := by
    have : IsFiniteMeasure m₀ := ⟨by rw [hm₀_univ]; exact hcInf_lt_top⟩
    refine Integrable.of_bound (hg_cont.aestronglyMeasurable (μ := m₀)) Bf ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
    exact hg_le x
  have h_lintegral_lim :
      Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂weightedMeasure (ν (k₂ n))) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂m₀)) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, g x ∂weightedMeasure (ν (k₂ n)))) atTop
        (𝓝 (ENNReal.ofReal (∫ x, g x ∂m₀))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp h_real_lim
    have h_eq_0 : ENNReal.ofReal (∫ x, g x ∂m₀) = ∫⁻ x, ENNReal.ofReal (g x) ∂m₀ :=
      ofReal_integral_eq_lintegral_ofReal hint_m₀ (Eventually.of_forall hg_nonneg)
    rw [h_eq_0] at h1
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hint_m n) (Eventually.of_forall hg_nonneg)
  have h_lint_m : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂ν (k₂ n) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂weightedMeasure (ν (k₂ n)) := fun n =>
    lintegral_puncturedTest_eq_weighted hf
  have h_lint₀ : ∫⁻ x, ENNReal.ofReal (f x) ∂ν₀ =
      ∫⁻ x, ENNReal.ofReal (g x) ∂m₀ := by
    simpa [ν₀, g] using lintegral_puncturedTest_eq_invDensity (m₀ := m₀) hf
  rw [h_lint₀]
  exact h_lintegral_lim.congr' (Eventually.of_forall fun n => (h_lint_m n).symm)

/-- If the weighted total masses tend to zero, the integral of any punctured test tends to zero. -/
private lemma tendsto_lintegral_puncturedTest_of_weighted_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : ℕ → Measure E} {f : E → ℝ} (hf : IsPuncturedTest f)
    (hm : Tendsto (fun n ↦ weightedMeasure (ν n) Set.univ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂ν n) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := puncturedTest_bounded_div_weight hf
  have hle : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂ν n ≤
      ENNReal.ofReal B * weightedMeasure (ν n) Set.univ := by
    intro n
    rw [lintegral_puncturedTest_eq_weighted hf]
    calc
      ∫⁻ x, ENNReal.ofReal (f x / min (‖x‖ ^ 2) 1) ∂weightedMeasure (ν n)
          ≤ ∫⁻ _, ENNReal.ofReal B ∂weightedMeasure (ν n) := by
            refine lintegral_mono fun x => ?_
            exact ENNReal.ofReal_le_ofReal (hB x)
      _ = ENNReal.ofReal B * weightedMeasure (ν n) Set.univ := by
            rw [lintegral_const]
  have hzero : Tendsto (fun n ↦ ENNReal.ofReal B * weightedMeasure (ν n) Set.univ) atTop
      (𝓝 0) := by
    have hcont : Continuous fun x : ℝ≥0∞ => ENNReal.ofReal B * x :=
      ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
    have h := (hcont.tendsto 0).comp hm
    have hmulzero : ENNReal.ofReal B * (0 : ℝ≥0∞) = 0 := mul_zero _
    rw [hmulzero] at h
    simpa only [Function.comp_def] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ => zero_le) hle

/-- [kallenberg2021], Theorem 7.7(ii), extraction step: a uniformly controlled sequence of Lévy
measures has a puncturedly convergent subsequence. -/
theorem exists_subseq_tendstoPunctured {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n ≤ C)
    (htail : Tendsto (fun R : ℝ ↦ ⨆ n, ν n {x | R < ‖x‖}) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (ν₀ : Measure (EuclideanSpace ℝ (Fin d))), StrictMono k ∧ ν₀.IsLevyMeasure ∧
      TendstoPunctured (fun n ↦ ν (k n)) atTop ν₀ := by
  let m : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n => weightedMeasure (ν n)
  have hm_le : ∀ n, m n Set.univ ≤ C := fun n => weightedMeasure_univ_le (hC n)
  have hm_ne_top : ∀ n, m n Set.univ ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (by simp) (hm_le n)
  let a : ℕ → ℝ := fun n => (m n Set.univ).toReal
  have ha_mem : ∀ n, a n ∈ Set.Icc (0 : ℝ) (C : ℝ) := by
    intro n
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h := ENNReal.toReal_mono (by simp : (C : ℝ≥0∞) ≠ ∞) (hm_le n)
    simpa using h
  obtain ⟨c, hc_mem, k, hk_mono, hk_tendsto⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hc_nonneg : 0 ≤ c := hc_mem.1
  by_cases hc0 : c = 0
  · refine ⟨k, 0, hk_mono, ⟨by simp, by simp⟩, ?_⟩
    intro f hf
    have hm_to_zero : Tendsto (fun n ↦ weightedMeasure (ν (k n)) Set.univ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ENNReal.ofReal (a (k n))) atTop (𝓝 (ENNReal.ofReal c)) :=
        (ENNReal.continuous_ofReal.tendsto c).comp hk_tendsto
      have h2 : Tendsto (fun n ↦ m (k n) Set.univ) atTop (𝓝 (ENNReal.ofReal c)) := by
        refine h1.congr' (Eventually.of_forall fun n => ?_)
        exact ENNReal.ofReal_toReal (hm_ne_top (k n))
      rw [hc0] at h2
      simpa [m] using h2
    have hlim := tendsto_lintegral_puncturedTest_of_weighted_tendsto_zero hf hm_to_zero
    have h0 : ∫⁻ x, ENNReal.ofReal (f x) ∂(0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
      simp
    rw [h0]
    exact hlim
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have hmass : Tendsto (fun n ↦ (weightedMeasure (ν (k n)) Set.univ).toReal) atTop (𝓝 c) := by
      simpa only [Function.comp_def, a, m] using hk_tendsto
    obtain ⟨l, ν₀, hl_mono, hν₀, hv⟩ :=
      exists_subseq_tendstoPunctured_of_pos hν hC htail hk_mono hc_pos hmass
    exact ⟨fun n => k (l n), ν₀, hk_mono.comp hl_mono, hν₀, hv⟩

/-- A Lévy measure does not charge every sphere of radius `h ∈ (0, 1)`. -/
private lemma exists_radius_not_mem_sphere {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ν {x | ‖x‖ = h} = 0 := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite hν
  have hcount : Set.Countable {r : ℝ | 0 < ν {x | ‖x‖ = r}} :=
    Measure.countable_meas_level_set_pos
      (μ := ν) (g := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) continuous_norm.measurable
  have hnotcount : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    norm_num
  by_contra hno
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {r : ℝ | 0 < ν {x | ‖x‖ = r}} := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hne : ν {x | ‖x‖ = r} ≠ 0 := fun h0 => hno ⟨r, hr0, hr1, h0⟩
    exact lt_of_le_of_ne zero_le (Ne.symm hne)
  exact hnotcount (hcount.mono hsub)

/-- A uniformly bounded sequence of truncated covariances and drifts has a convergent
subsequence. -/
private lemma exists_subseq_tendsto_cov_drift {T : ℕ → LevyTriple d} {h : ℝ}
    {C : ℝ} (hC : ∀ n, (∀ i j, |(T n).truncCov h i j| ≤ C) ∧ ‖(T n).truncDrift h‖ ≤ C) :
    ∃ (l : ℕ → ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : EuclideanSpace ℝ (Fin d)),
      StrictMono l ∧ Tendsto (fun n ↦ (T (l n)).truncCov h) atTop (𝓝 A) ∧
        Tendsto (fun n ↦ (T (l n)).truncDrift h) atTop (𝓝 B) := by
  let r : ℝ := max C 0 + 1
  let X : ℕ → (Fin d → Fin d → ℝ) × EuclideanSpace ℝ (Fin d) := fun n =>
    (fun i j => (T n).truncCov h i j, (T n).truncDrift h)
  have hX_mem : ∀ n, X n ∈ Metric.closedBall
      (0 : (Fin d → Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) r := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · have hle : ‖(fun i j : Fin d => (T n).truncCov h i j)‖ ≤ max C 0 := by
        refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).mpr fun i => ?_
        refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        exact ((hC n).1 i j).trans (le_max_left C 0)
      exact hle.trans (by dsimp [r]; linarith)
    · have hle : ‖(T n).truncDrift h‖ ≤ max C 0 := (hC n).2.trans (le_max_left C 0)
      exact hle.trans (by dsimp [r]; linarith)
  obtain ⟨L, -, l, hl_mono, hX_lim⟩ :=
    (isCompact_closedBall (0 : (Fin d → Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) r).tendsto_subseq
      hX_mem
  have h1 : Tendsto (fun n => (X (l n)).1) atTop (𝓝 L.1) :=
    (continuous_fst.tendsto L).comp hX_lim
  have h2 : Tendsto (fun n => (X (l n)).2) atTop (𝓝 L.2) :=
    (continuous_snd.tendsto L).comp hX_lim
  have hcov : Tendsto (fun n => (T (l n)).truncCov h) atTop (𝓝 (fun i j => L.1 i j)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hcont_eval : Continuous fun A : Fin d → Fin d → ℝ => A i j :=
      (continuous_apply j).comp (continuous_apply i)
    have hcoord : Tendsto (fun n => (X (l n)).1 i j) atTop (𝓝 (L.1 i j)) :=
      (hcont_eval.tendsto (L.1)).comp h1
    simpa [X] using hcoord
  refine ⟨l, fun i j => L.1 i j, L.2, hl_mono, hcov, ?_⟩
  simpa [X] using h2

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 7.7(i): the laws with a Lévy–Khinchin exponent are closed under weak
convergence. The two remainder statements are taken as hypotheses. -/
theorem exists_levyTriple_of_tendsto_of
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hrem1 : ∀ {T : ℕ → LevyTriple d} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
      (hν₀ : ν₀.IsLevyMeasure) {h : ℝ} (hh : 0 < h) (hsphere : ν₀ {x | ‖x‖ = h} = 0)
      {A : Matrix (Fin d) (Fin d) ℝ} {B : EuclideanSpace ℝ (Fin d)}
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 A))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 B))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop ν₀),
      ∃ T₀ : LevyTriple d, T₀.levy = ν₀ ∧ T₀.truncCov h = A ∧ T₀.truncDrift h = B)
    (hrem2 : ∀ {T : ℕ → LevyTriple d} {T₀ : LevyTriple d} {h : ℝ} (hh : 0 < h)
      (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy) (u : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u))) :
    ∃ T₀ : LevyTriple d, ∀ u,
      charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u) := by
  obtain ⟨C, hC⟩ := exists_lintegral_min_le hT hμ
  have htail := tendsto_iSup_levy_tail hT hμ
  obtain ⟨k, ν₀, hk_mono, hν₀, hv⟩ :=
    exists_subseq_tendstoPunctured (fun n => (T n).isLevyMeasure) hC htail
  obtain ⟨h, hh0, hh1, hsphere⟩ := exists_radius_not_mem_sphere hν₀
  have hh : 0 < h := hh0
  obtain ⟨Ctrunc, hCtrunc⟩ := exists_norm_trunc_le hT hμ hh
  have hCtrunc' : ∀ n, (∀ i j, |(T (k n)).truncCov h i j| ≤ Ctrunc) ∧
      ‖(T (k n)).truncDrift h‖ ≤ Ctrunc := fun n => hCtrunc (k n)
  obtain ⟨l, A, B, hl_mono, hA, hB⟩ := exists_subseq_tendsto_cov_drift hCtrunc'
  let T' : ℕ → LevyTriple d := fun n => T (k (l n))
  have hv' : TendstoPunctured (fun n => (T' n).levy) atTop ν₀ := by
    intro f hf
    exact (hv f hf).comp hl_mono.tendsto_atTop
  obtain ⟨T₀, hlevy, hcov, hdrift⟩ := hrem1 hν₀ hh hsphere hA hB hv'
  refine ⟨T₀, fun u => ?_⟩
  have hA₀ : Tendsto (fun n => (T' n).truncCov h) atTop (𝓝 (T₀.truncCov h)) := by
    rw [hcov]
    exact hA
  have hB₀ : Tendsto (fun n => (T' n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) := by
    rw [hdrift]
    exact hB
  have hsphere₀ : T₀.levy {x | ‖x‖ = h} = 0 := by
    rw [hlevy]
    exact hsphere
  have hv₀ : TendstoPunctured (fun n => (T' n).levy) atTop T₀.levy := by
    rw [hlevy]
    exact hv'
  have hve : Tendsto (fun n => levyExponent (T' n) u) atTop (𝓝 (levyExponent T₀ u)) :=
    hrem2 hh hsphere₀ hA₀ hB₀ hv₀ u
  have hcexp : Tendsto (fun n => cexp (levyExponent (T' n) u)) atTop
      (𝓝 (cexp (levyExponent T₀ u))) :=
    (Complex.continuous_exp.tendsto _).comp hve
  have hchar : Tendsto (fun n => charFun (μ (k (l n)) : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
      (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
    have hcharlim : Tendsto (fun n => charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) :=
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ) u
    exact hcharlim.comp (hk_mono.comp hl_mono).tendsto_atTop
  have hchar' : (fun n => charFun (μ (k (l n)) : Measure (EuclideanSpace ℝ (Fin d))) u) =
      (fun n => cexp (levyExponent (T' n) u)) := by
    funext n
    exact hT (k (l n)) u
  rw [hchar'] at hchar
  exact tendsto_nhds_unique hchar hcexp

/-- A continuous, nonnegative function vanishing at infinity and near the origin is a punctured
test. -/
private lemma IsPuncturedTest.of_continuous_compactSupport
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [ProperSpace E]
    {F : E → ℝ} (hcont : Continuous F) (hnonneg : ∀ x, 0 ≤ F x)
    (hzero : ∀ᶠ x in 𝓝 0, F x = 0)
    (hcomp : ∃ R : ℝ, ∀ x, R < ‖x‖ → F x = 0) :
    IsPuncturedTest F := by
  refine ⟨hcont, hnonneg, hzero, 0, ?_⟩
  rw [Filter.Tendsto]
  intro U hU
  obtain ⟨R, hR⟩ := hcomp
  refine mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  intro x hx
  have hx' : R < ‖x‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  simp only [Set.mem_preimage, hR x hx']
  exact mem_of_mem_nhds hU

/-- On the complement of a ball of radius `r > 0`, a Lévy-type measure is bounded by the
`min (|x|²) 1` integral. -/
private lemma measure_norm_gt_le {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞}
    (hC : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ C) :
    ν {x | r < ‖x‖} ≤ (ENNReal.ofReal (min (r ^ 2) 1))⁻¹ * C := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (r ^ 2) 1)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (lt_min (pow_pos hr 2) zero_lt_one)
  have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem_meas : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hle : ∀ x ∈ {x : E | r < ‖x‖}, c ≤ min (‖x‖ₑ ^ 2) 1 := by
    intro x hx
    rw [min_enorm_sq_eq_ofReal_min]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx' : r ≤ ‖x‖ := le_of_lt hx
    exact min_le_min (pow_le_pow_left₀ hr.le hx' 2) le_rfl
  have h1 : c * ν {x : E | r < ‖x‖} = ∫⁻ x in {x : E | r < ‖x‖}, c ∂ν := by
    rw [setLIntegral_const, mul_comm]
  calc ν {x : E | r < ‖x‖} = c⁻¹ * (c * ν {x : E | r < ‖x‖}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_ne_top, one_mul]
    _ = c⁻¹ * ∫⁻ x in {x : E | r < ‖x‖}, c ∂ν := by rw [h1]
    _ ≤ c⁻¹ * ∫⁻ x in {x : E | r < ‖x‖}, min (‖x‖ₑ ^ 2) 1 ∂ν :=
          mul_le_mul_right (setLIntegral_mono' hmem_meas hle) _
    _ ≤ c⁻¹ * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ c⁻¹ * C := mul_le_mul_right hC _

/-- Outside a ball of radius `r > 0`, a measure with finite `min (|x|²) 1` integral is finite. -/
private lemma measure_norm_gt_lt_top {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} {r : ℝ} (hr : 0 < r)
    (hint : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν < ∞) :
    ν {x | r < ‖x‖} < ∞ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (r ^ 2) 1)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (lt_min (pow_pos hr 2) zero_lt_one)
  have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem_meas : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hle : ∀ x ∈ {x : E | r < ‖x‖}, c ≤ min (‖x‖ₑ ^ 2) 1 := by
    intro x hx
    rw [min_enorm_sq_eq_ofReal_min]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx' : r ≤ ‖x‖ := le_of_lt hx
    exact min_le_min (pow_le_pow_left₀ hr.le hx' 2) le_rfl
  have h1 : c * ν {x : E | r < ‖x‖} = ∫⁻ x in {x : E | r < ‖x‖}, c ∂ν := by
    rw [setLIntegral_const, mul_comm]
  have h2 : c * ν {x : E | r < ‖x‖} < ∞ := by
    calc c * ν {x : E | r < ‖x‖} = ∫⁻ x in {x : E | r < ‖x‖}, c ∂ν := h1
      _ ≤ ∫⁻ x in {x : E | r < ‖x‖}, min (‖x‖ₑ ^ 2) 1 ∂ν :=
            setLIntegral_mono' hmem_meas hle
      _ ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hint
  rcases ENNReal.mul_lt_top_iff.mp h2 with ⟨_, hfin⟩ | hc0 | hν0
  · exact hfin
  · exact (hc_pos.ne' hc0).elim
  · simp [hν0]

/-- For a nonnegative punctured test with uniformly bounded `lintegral`, the real integrals
converge. -/
private lemma tendsto_integral_of_puncturedTest_nonneg
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : ℕ → Measure E} {ν₀ : Measure E}
    (hv : TendstoPunctured ν atTop ν₀)
    {F : E → ℝ} (hF : IsPuncturedTest F) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBn : ∀ n, ∫⁻ x, ENNReal.ofReal (F x) ∂ν n ≤ B)
    (hB₀ : ∫⁻ x, ENNReal.ofReal (F x) ∂ν₀ ≤ B) :
    Tendsto (fun n ↦ ∫ x, F x ∂ν n) atTop (𝓝 (∫ x, F x ∂ν₀)) := by
  have hlin : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (F x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂ν₀)) := hv F hF
  have hne_top₀ : (∫⁻ x, ENNReal.ofReal (F x) ∂ν₀) ≠ ∞ :=
    ne_top_of_le_ne_top hB (le_of_tendsto hlin (Eventually.of_forall hBn))
  have hreal : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (F x) ∂ν n).toReal) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂ν₀).toReal) :=
    (ENNReal.tendsto_toReal hne_top₀).comp hlin
  have hint : ∀ n, Integrable F (ν n) := by
    intro n
    refine ⟨hF.continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖F x‖ₑ ∂ν n = ∫⁻ x, ENNReal.ofReal (F x) ∂ν n := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hF.nonneg x)]
      _ ≤ B := hBn n
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have hint₀ : Integrable F ν₀ := by
    refine ⟨hF.continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖F x‖ₑ ∂ν₀ = ∫⁻ x, ENNReal.ofReal (F x) ∂ν₀ := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hF.nonneg x)]
      _ ≤ B := hB₀
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have heq : ∀ n, ∫ x, F x ∂ν n = (∫⁻ x, ENNReal.ofReal (F x) ∂ν n).toReal := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall hF.nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun x => hF.nonneg x)]
  have heq₀ : ∫ x, F x ∂ν₀ = (∫⁻ x, ENNReal.ofReal (F x) ∂ν₀).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint₀ (Eventually.of_forall hF.nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun x => hF.nonneg x)]
  rw [← heq₀] at hreal
  exact hreal.congr' (Eventually.of_forall fun n => (heq n).symm)

/-- For a compactly supported continuous function vanishing near the origin, the real integrals
against a puncturedly convergent sequence converge, provided the `|F|` integrals are uniformly
bounded. -/
private lemma tendsto_integral_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [ProperSpace E]
    {ν : ℕ → Measure E} {ν₀ : Measure E}
    (hv : TendstoPunctured ν atTop ν₀)
    {F : E → ℝ} (hcont : Continuous F) (hzero : ∀ᶠ x in 𝓝 0, F x = 0)
    (hcomp : ∃ R : ℝ, ∀ x, R < ‖x‖ → F x = 0)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBn : ∀ n, ∫⁻ x, ENNReal.ofReal |F x| ∂ν n ≤ B)
    (hB₀ : ∫⁻ x, ENNReal.ofReal |F x| ∂ν₀ ≤ B) :
    Tendsto (fun n ↦ ∫ x, F x ∂ν n) atTop (𝓝 (∫ x, F x ∂ν₀)) := by
  let Fp : E → ℝ := fun x => max (F x) 0
  let Fm : E → ℝ := fun x => max (-F x) 0
  have hFp_nonneg : ∀ x, 0 ≤ Fp x := fun x => le_max_right _ _
  have hFm_nonneg : ∀ x, 0 ≤ Fm x := fun x => le_max_right _ _
  have hFp_cont : Continuous Fp := hcont.max continuous_const
  have hFm_cont : Continuous Fm := hcont.neg.max continuous_const
  have hFp_zero : ∀ᶠ x in 𝓝 0, Fp x = 0 := by
    filter_upwards [hzero] with x hx
    simp [Fp, hx]
  have hFm_zero : ∀ᶠ x in 𝓝 0, Fm x = 0 := by
    filter_upwards [hzero] with x hx
    simp [Fm, hx]
  have hFp_comp : ∃ R : ℝ, ∀ x, R < ‖x‖ → Fp x = 0 := by
    obtain ⟨R, hR⟩ := hcomp
    exact ⟨R, fun x hx => by simp [Fp, hR x hx]⟩
  have hFm_comp : ∃ R : ℝ, ∀ x, R < ‖x‖ → Fm x = 0 := by
    obtain ⟨R, hR⟩ := hcomp
    exact ⟨R, fun x hx => by simp [Fm, hR x hx]⟩
  have hFp_test : IsPuncturedTest Fp :=
    IsPuncturedTest.of_continuous_compactSupport hFp_cont hFp_nonneg hFp_zero hFp_comp
  have hFm_test : IsPuncturedTest Fm :=
    IsPuncturedTest.of_continuous_compactSupport hFm_cont hFm_nonneg hFm_zero hFm_comp
  have hFp_le : ∀ x, Fp x ≤ |F x| := fun x => max_le (le_abs_self _) (abs_nonneg _)
  have hFm_le : ∀ x, Fm x ≤ |F x| := fun x =>
    max_le (neg_le_abs _) (abs_nonneg _)
  have hBn_p : ∀ n, ∫⁻ x, ENNReal.ofReal (Fp x) ∂ν n ≤ B := fun n =>
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFp_le x)).trans (hBn n)
  have hB₀_p : ∫⁻ x, ENNReal.ofReal (Fp x) ∂ν₀ ≤ B :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFp_le x)).trans hB₀
  have hBn_m : ∀ n, ∫⁻ x, ENNReal.ofReal (Fm x) ∂ν n ≤ B := fun n =>
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFm_le x)).trans (hBn n)
  have hB₀_m : ∫⁻ x, ENNReal.ofReal (Fm x) ∂ν₀ ≤ B :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFm_le x)).trans hB₀
  have hlim_p := tendsto_integral_of_puncturedTest_nonneg hv hFp_test hB hBn_p hB₀_p
  have hlim_m := tendsto_integral_of_puncturedTest_nonneg hv hFm_test hB hBn_m hB₀_m
  have hint_p : ∀ n, Integrable Fp (ν n) := by
    intro n
    refine ⟨hFp_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖Fp x‖ₑ ∂ν n = ∫⁻ x, ENNReal.ofReal (Fp x) ∂ν n := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hFp_nonneg x)]
      _ ≤ B := hBn_p n
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have hint_m : ∀ n, Integrable Fm (ν n) := by
    intro n
    refine ⟨hFm_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖Fm x‖ₑ ∂ν n = ∫⁻ x, ENNReal.ofReal (Fm x) ∂ν n := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hFm_nonneg x)]
      _ ≤ B := hBn_m n
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have hint_p₀ : Integrable Fp ν₀ := by
    refine ⟨hFp_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖Fp x‖ₑ ∂ν₀ = ∫⁻ x, ENNReal.ofReal (Fp x) ∂ν₀ := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hFp_nonneg x)]
      _ ≤ B := hB₀_p
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have hint_m₀ : Integrable Fm ν₀ := by
    refine ⟨hFm_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ x, ‖Fm x‖ₑ ∂ν₀ = ∫⁻ x, ENNReal.ofReal (Fm x) ∂ν₀ := by
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hFm_nonneg x)]
      _ ≤ B := hB₀_m
      _ < ∞ := lt_top_iff_ne_top.mpr hB
  have hfun : F = fun x => Fp x - Fm x := by
    funext x
    rcases le_total (F x) 0 with hx | hx
    · simp [Fp, Fm, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    · simp [Fp, Fm, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  have hsub_n : ∀ n, ∫ x, F x ∂ν n = ∫ x, Fp x ∂ν n - ∫ x, Fm x ∂ν n := by
    intro n
    rw [hfun]
    exact integral_sub (hint_p n) (hint_m n)
  have hsub₀ : ∫ x, F x ∂ν₀ = ∫ x, Fp x ∂ν₀ - ∫ x, Fm x ∂ν₀ := by
    rw [hfun]
    exact integral_sub hint_p₀ hint_m₀
  have hlim_sub := hlim_p.sub hlim_m
  rw [hsub₀]
  exact hlim_sub.congr' (Eventually.of_forall fun n => (hsub_n n).symm)

/-! ### Cutoff functions on an annulus -/

/-- The lower continuous cutoff on `{a < ‖x‖ < b}`: equal to `1` away from the boundaries and
supported inside the open annulus. -/
private noncomputable def annulusLower {d : ℕ} (a b δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (max ((‖x‖ - a) / δ) 0) 1 * min (max ((b - ‖x‖) / δ) 0) 1

/-- The upper continuous cutoff on `{a < ‖x‖ ≤ b}`: equal to `1` on `{a ≤ ‖x‖ ≤ b}` and
supported inside `{a - δ < ‖x‖ < b + δ}`. -/
private noncomputable def annulusUpper {d : ℕ} (a b δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (max ((‖x‖ - a + δ) / δ) 0) 1 * min (max ((b + δ - ‖x‖) / δ) 0) 1

private lemma continuous_annulusLower {d : ℕ} (a b δ : ℝ) :
    Continuous (annulusLower (d := d) a b δ) := by
  unfold annulusLower
  fun_prop

private lemma continuous_annulusUpper {d : ℕ} (a b δ : ℝ) :
    Continuous (annulusUpper (d := d) a b δ) := by
  unfold annulusUpper
  fun_prop

private lemma annulusLower_nonneg {d : ℕ} (a b δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ annulusLower a b δ x := by
  unfold annulusLower
  have hf : 0 ≤ min (max ((‖x‖ - a) / δ) 0) 1 :=
    le_min (le_max_right ((‖x‖ - a) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  have hg : 0 ≤ min (max ((b - ‖x‖) / δ) 0) 1 :=
    le_min (le_max_right ((b - ‖x‖) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  exact mul_nonneg hf hg

private lemma annulusLower_le_one {d : ℕ} (a b δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annulusLower a b δ x ≤ 1 := by
  unfold annulusLower
  calc min (max ((‖x‖ - a) / δ) 0) 1 * min (max ((b - ‖x‖) / δ) 0) 1
      ≤ 1 * 1 := mul_le_mul (min_le_right (max ((‖x‖ - a) / δ) 0) 1)
        (min_le_right (max ((b - ‖x‖) / δ) 0) 1)
        (le_min (le_max_right ((b - ‖x‖) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1)
    _ = 1 := by norm_num

private lemma annulusUpper_nonneg {d : ℕ} (a b δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ annulusUpper a b δ x := by
  unfold annulusUpper
  have hf : 0 ≤ min (max ((‖x‖ - a + δ) / δ) 0) 1 :=
    le_min (le_max_right ((‖x‖ - a + δ) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  have hg : 0 ≤ min (max ((b + δ - ‖x‖) / δ) 0) 1 :=
    le_min (le_max_right ((b + δ - ‖x‖) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  exact mul_nonneg hf hg

private lemma annulusUpper_le_one {d : ℕ} (a b δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annulusUpper a b δ x ≤ 1 := by
  unfold annulusUpper
  calc min (max ((‖x‖ - a + δ) / δ) 0) 1 * min (max ((b + δ - ‖x‖) / δ) 0) 1
      ≤ 1 * 1 := mul_le_mul (min_le_right (max ((‖x‖ - a + δ) / δ) 0) 1)
        (min_le_right (max ((b + δ - ‖x‖) / δ) 0) 1)
        (le_min (le_max_right ((b + δ - ‖x‖) / δ) (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1)
    _ = 1 := by norm_num

private lemma annulusLower_eq_zero_of_norm_le {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ a) : annulusLower a b δ x = 0 := by
  unfold annulusLower
  have h1 : (‖x‖ - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  have h2 : max ((‖x‖ - a) / δ) 0 = 0 := max_eq_right h1
  simp [h2]

private lemma annulusLower_eq_zero_of_norm_ge {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : b ≤ ‖x‖) : annulusLower a b δ x = 0 := by
  unfold annulusLower
  have h1 : (b - ‖x‖) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  have h2 : max ((b - ‖x‖) / δ) 0 = 0 := max_eq_right h1
  simp [h2]

private lemma annulusLower_le_indicator {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annulusLower a b δ x ≤
      ({x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator (fun _ => (1 : ℝ))) x := by
  by_cases hx : a < ‖x‖ ∧ ‖x‖ ≤ b
  · rw [Set.indicator_of_mem (a := x) hx _]
    exact annulusLower_le_one a b δ x
  · rw [Set.indicator_of_notMem (a := x) hx _]
    have hx' : ‖x‖ ≤ a ∨ b < ‖x‖ := by
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_of_not_gt h)
      · exact Or.inr (lt_of_not_ge h)
    rcases hx' with hxa | hxb
    · exact (annulusLower_eq_zero_of_norm_le hδ hxa).le
    · exact (annulusLower_eq_zero_of_norm_ge hδ (le_of_lt hxb)).le

private lemma annulusUpper_eq_one_of_mem {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : a < ‖x‖ ∧ ‖x‖ ≤ b) :
    annulusUpper a b δ x = 1 := by
  unfold annulusUpper
  have h1 : 1 ≤ (‖x‖ - a + δ) / δ := by
    rw [le_div_iff₀ hδ]
    linarith [hx.1]
  have h2 : 1 ≤ (b + δ - ‖x‖) / δ := by
    rw [le_div_iff₀ hδ]
    linarith [hx.2]
  have hmax1 : 1 ≤ max ((‖x‖ - a + δ) / δ) 0 := le_trans h1 (le_max_left _ _)
  have hmax2 : 1 ≤ max ((b + δ - ‖x‖) / δ) 0 := le_trans h2 (le_max_left _ _)
  rw [min_eq_right hmax1, min_eq_right hmax2, mul_one]

private lemma indicator_le_annulusUpper {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ({x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator (fun _ => (1 : ℝ))) x ≤
      annulusUpper a b δ x := by
  by_cases hx : a < ‖x‖ ∧ ‖x‖ ≤ b
  · rw [Set.indicator_of_mem (a := x) hx _, annulusUpper_eq_one_of_mem hδ hx]
  · rw [Set.indicator_of_notMem (a := x) hx _]
    exact annulusUpper_nonneg a b δ x

private lemma annulusUpper_eq_zero_of_norm_le_sub {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ a - δ) : annulusUpper a b δ x = 0 := by
  unfold annulusUpper
  have h1 : (‖x‖ - a + δ) / δ ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
    linarith
  have h2 : max ((‖x‖ - a + δ) / δ) 0 = 0 := max_eq_right h1
  simp [h2]

private lemma annulusUpper_eq_zero_of_norm_ge {d : ℕ} {a b δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : b + δ ≤ ‖x‖) : annulusUpper a b δ x = 0 := by
  unfold annulusUpper
  have h1 : (b + δ - ‖x‖) / δ ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
    linarith
  have h2 : max ((b + δ - ‖x‖) / δ) 0 = 0 := max_eq_right h1
  simp [h2]

private lemma tendsto_annulusLower {d : ℕ} {a b : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun δ : ℝ => annulusLower a b δ x) (𝓝[>] 0)
      (𝓝 (if a < ‖x‖ ∧ ‖x‖ < b then (1 : ℝ) else 0)) := by
  by_cases hx : a < ‖x‖ ∧ ‖x‖ < b
  · rw [ite_eq_left hx]
    have hc : 0 < min ((‖x‖ - a) / 2) ((b - ‖x‖) / 2) := by
      exact lt_min (by linarith [hx.1]) (by linarith [hx.2])
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ δ ≤ min ((‖x‖ - a) / 2) ((b - ‖x‖) / 2) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hc)] with δ hδpos hδle
      exact ⟨hδpos, hδle⟩
    have hlim : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [hev] with δ ⟨hδpos, hδle⟩
    symm
    unfold annulusLower
    have hδ1 : δ ≤ (‖x‖ - a) / 2 := (le_min_iff.mp hδle).1
    have hδ2 : δ ≤ (b - ‖x‖) / 2 := (le_min_iff.mp hδle).2
    have h1 : 1 ≤ (‖x‖ - a) / δ := by
      rw [le_div_iff₀ hδpos]
      linarith [hx.1]
    have h2 : 1 ≤ (b - ‖x‖) / δ := by
      rw [le_div_iff₀ hδpos]
      linarith [hx.2]
    have hmax1 : 1 ≤ max ((‖x‖ - a) / δ) 0 := le_trans h1 (le_max_left _ _)
    have hmax2 : 1 ≤ max ((b - ‖x‖) / δ) 0 := le_trans h2 (le_max_left _ _)
    rw [min_eq_right hmax1, min_eq_right hmax2, mul_one]
  · rw [ite_eq_right hx]
    rw [not_and_or, not_lt, not_lt] at hx
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), annulusLower a b δ x = 0 := by
      filter_upwards [self_mem_nhdsWithin] with δ hδpos
      rcases hx with hxa | hxb
      · exact annulusLower_eq_zero_of_norm_le hδpos hxa
      · exact annulusLower_eq_zero_of_norm_ge hδpos hxb
    exact tendsto_const_nhds.congr' (hev.mono fun δ hδ => hδ.symm)

private lemma tendsto_annulusUpper {d : ℕ} {a b : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun δ : ℝ => annulusUpper a b δ x) (𝓝[>] 0)
      (𝓝 (if a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (1 : ℝ) else 0)) := by
  by_cases hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b
  · rw [ite_eq_left hx]
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), annulusUpper a b δ x = 1 := by
      filter_upwards [self_mem_nhdsWithin] with δ hδpos
      unfold annulusUpper
      have h1 : 1 ≤ (‖x‖ - a + δ) / δ := by
        rw [le_div_iff₀ hδpos]
        linarith [hx.1]
      have h2 : 1 ≤ (b + δ - ‖x‖) / δ := by
        rw [le_div_iff₀ hδpos]
        linarith [hx.2]
      have hmax1 : 1 ≤ max ((‖x‖ - a + δ) / δ) 0 := le_trans h1 (le_max_left _ _)
      have hmax2 : 1 ≤ max ((b + δ - ‖x‖) / δ) 0 := le_trans h2 (le_max_left _ _)
      rw [min_eq_right hmax1, min_eq_right hmax2, mul_one]
    exact tendsto_const_nhds.congr' (hev.mono fun δ hδ => hδ.symm)
  · rw [ite_eq_right hx]
    rw [not_and_or, not_le, not_le] at hx
    rcases hx with hxa | hxb
    · have hpos : 0 < a - ‖x‖ := sub_pos.mpr hxa
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < a - ‖x‖ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with δ hδpos hδlt
        exact ⟨hδpos, hδlt⟩
      have hev0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), annulusUpper a b δ x = 0 := by
        filter_upwards [hev] with δ ⟨hδpos, hδlt⟩
        exact annulusUpper_eq_zero_of_norm_le_sub hδpos (by linarith)
      exact tendsto_const_nhds.congr' (hev0.mono fun δ hδ => hδ.symm)
    · have hpos : 0 < ‖x‖ - b := sub_pos.mpr hxb
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < ‖x‖ - b := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with δ hδpos hδlt
        exact ⟨hδpos, hδlt⟩
      have hev0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), annulusUpper a b δ x = 0 := by
        filter_upwards [hev] with δ ⟨hδpos, hδlt⟩
        exact annulusUpper_eq_zero_of_norm_ge hδpos (by linarith)
      exact tendsto_const_nhds.congr' (hev0.mono fun δ hδ => hδ.symm)

private lemma integrableOn_norm_gt_of_continuous {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {r : ℝ} (hr : 0 < r)
    (hint : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ < ∞)
    {f : E → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, r ≤ ‖x‖ → |f x| ≤ M) :
    IntegrableOn f {x | r < ‖x‖} μ := by
  have hfin : μ {x | r < ‖x‖} < ∞ := measure_norm_gt_lt_top hr hint
  have hmeas : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  refine IntegrableOn.of_bound hfin (hf.aestronglyMeasurable (μ := μ.restrict {x | r < ‖x‖})) M ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  rw [Real.norm_eq_abs]
  exact hM x (le_of_lt hx)

private lemma integrable_of_continuous_bounded_on_gt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {r : ℝ} (hr : 0 < r)
    (hint : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ < ∞)
    {f : E → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hsupp : ∀ x, ¬ r < ‖x‖ → f x = 0) :
    Integrable f μ := by
  have hmeas : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hIntOn : IntegrableOn f {x : E | r < ‖x‖} μ :=
    integrableOn_norm_gt_of_continuous hr hint hf (fun x _ => hM x)
  have hsupp' : ({x : E | r < ‖x‖}).indicator f = f := by
    funext x
    by_cases hx : r < ‖x‖
    · rw [Set.indicator_of_mem (a := x) hx _]
    · rw [Set.indicator_of_notMem (a := x) hx _, hsupp x hx]
  rw [← hsupp', integrable_indicator_iff hmeas]
  exact hIntOn

private lemma integrable_indicator_of_bounded_on_gt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {r : ℝ} (hr : 0 < r)
    (hint : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ < ∞)
    {s : Set E} (hs : MeasurableSet s) (hs_sub : s ⊆ {x | r < ‖x‖})
    {f : E → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ s, |f x| ≤ M) :
    Integrable (s.indicator f) μ := by
  have hfin : μ {x : E | r < ‖x‖} < ∞ := measure_norm_gt_lt_top hr hint
  have hmeas_r : MeasurableSet {x : E | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have : IsFiniteMeasure (μ.restrict {x : E | r < ‖x‖}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hInt_restrict : Integrable (s.indicator f) (μ.restrict {x : E | r < ‖x‖}) := by
    refine Integrable.of_bound (hf.aestronglyMeasurable.indicator hs) M ?_
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem (a := x) hx, Real.norm_eq_abs]
      exact hM x hx
    · simp only [Set.indicator_of_notMem (a := x) hx, norm_zero]
      exact hM0
  have hsupp : ({x : E | r < ‖x‖}).indicator (s.indicator f) = s.indicator f := by
    funext x
    by_cases hx : r < ‖x‖
    · rw [Set.indicator_of_mem (a := x) hx _]
    · have hxs : x ∉ s := fun h => hx (hs_sub h)
      rw [Set.indicator_of_notMem (a := x) hx _, Set.indicator_of_notMem (a := x) hxs]
  rw [← hsupp, integrable_indicator_iff hmeas_r]
  exact hInt_restrict

/-- Annular convergence for a nonnegative continuous function `g` bounded on a ball. -/
private lemma tendsto_setIntegral_annulus_nonneg
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν₀ : ν₀.IsLevyMeasure)
    {C : ℝ≥0} (hC : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n ≤ C)
    (hv : TendstoPunctured ν atTop ν₀)
    {a b : ℝ} (ha : 0 < a)
    (hν₀a : ν₀ {x | ‖x‖ = a} = 0) (hν₀b : ν₀ {x | ‖x‖ = b} = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖x‖ ≤ b + 1 → |g x| ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂ν₀)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {x | a < ‖x‖ ∧ ‖x‖ ≤ b}
  let Tlim : Set E := {x | a / 2 < ‖x‖ ∧ ‖x‖ ≤ b + 1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hTlim_meas : MeasurableSet Tlim :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hC_lt_top : (C : ℝ≥0∞) < ∞ := ENNReal.coe_lt_top
  have hint_n : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n < ∞ := fun n =>
    lt_of_le_of_lt (hC n) hC_lt_top
  have hint₀ : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν₀ < ∞ := hν₀.lintegral_lt_top
  have hG_int : ∀ (μ : Measure E), (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ < ∞) →
      Integrable (S.indicator g) μ := by
    intro μ hμ
    refine integrable_indicator_of_bounded_on_gt ha hμ hS_meas ?_ hg_cont
      (le_max_right M 0) ?_
    · intro x hx
      exact hx.1
    · intro x hx
      exact (hM x (by linarith [hx.2])).trans (le_max_left _ _)
  -- Bounds for products with the cutoffs
  have hfl_bound : ∀ δ : ℝ, 0 < δ → ∀ x, |g x * annulusLower a b δ x| ≤ max M 0 := by
    intro δ hδ x
    by_cases hx : ‖x‖ ≤ b + 1
    · have h1 : |g x * annulusLower a b δ x| =
          |g x| * annulusLower a b δ x := by
        rw [abs_mul, abs_of_nonneg (annulusLower_nonneg a b δ x)]
      rw [h1]
      calc |g x| * annulusLower a b δ x ≤ M * 1 :=
            mul_le_mul (hM x hx) (annulusLower_le_one a b δ x)
              (annulusLower_nonneg a b δ x) hM0
        _ = M := mul_one M
        _ ≤ max M 0 := le_max_left _ _
    · have hb : b < ‖x‖ := by linarith
      rw [annulusLower_eq_zero_of_norm_ge hδ (le_of_lt hb), mul_zero, abs_zero]
      exact le_max_right M 0
  have hfl_supp : ∀ δ : ℝ, 0 < δ → ∀ x, ¬ a < ‖x‖ → g x * annulusLower a b δ x = 0 := by
    intro δ hδ x hx
    rw [annulusLower_eq_zero_of_norm_le hδ (le_of_not_gt hx), mul_zero]
  have hfu_bound : ∀ δ : ℝ, 0 < δ → δ < min (a / 2) 1 →
      ∀ x, |g x * annulusUpper a b δ x| ≤ max M 0 := by
    intro δ hδ hδlt x
    by_cases hx : ‖x‖ ≤ b + 1
    · have h1 : |g x * annulusUpper a b δ x| =
          |g x| * annulusUpper a b δ x := by
        rw [abs_mul, abs_of_nonneg (annulusUpper_nonneg a b δ x)]
      rw [h1]
      calc |g x| * annulusUpper a b δ x ≤ M * 1 :=
            mul_le_mul (hM x hx) (annulusUpper_le_one a b δ x)
              (annulusUpper_nonneg a b δ x) hM0
        _ = M := mul_one M
        _ ≤ max M 0 := le_max_left _ _
    · have hb : b + δ ≤ ‖x‖ := by
        have hδ1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right _ _)
        linarith
      rw [annulusUpper_eq_zero_of_norm_ge hδ hb, mul_zero, abs_zero]
      exact le_max_right M 0
  have hfu_supp : ∀ δ : ℝ, 0 < δ → δ < min (a / 2) 1 →
      ∀ x, ¬ a / 2 < ‖x‖ → g x * annulusUpper a b δ x = 0 := by
    intro δ hδ hδlt x hx
    have hδhalf : δ < a / 2 := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hxa : ‖x‖ ≤ a - δ := by
      have : ‖x‖ ≤ a / 2 := le_of_not_gt hx
      linarith
    rw [annulusUpper_eq_zero_of_norm_le_sub hδ hxa, mul_zero]
  let c : ℝ≥0∞ := ENNReal.ofReal (min ((a / 2) ^ 2) 1)
  have hc_pos : 0 < c :=
    ENNReal.ofReal_pos.mpr (lt_min (pow_pos (by positivity) 2) zero_lt_one)
  have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  let K₀ : ℝ≥0∞ := (C : ℝ≥0∞) ⊔ (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν₀)
  have hK₀_lt_top : K₀ < ∞ := max_lt hC_lt_top hint₀
  let K : ℝ≥0∞ := c⁻¹ * K₀
  have hK_ne_top : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc_pos.ne') hK₀_lt_top.ne
  let Bnd : ℝ≥0∞ := ENNReal.ofReal (max M 0) * K
  have hBnd_ne_top : Bnd ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_ne_top
  have hTle : ∀ (μ : Measure E), (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ ≤ K₀) → μ Tlim ≤ K := by
    intro μ hμ
    calc μ Tlim ≤ μ {x | a / 2 < ‖x‖} := measure_mono (fun x hx => hx.1)
      _ ≤ c⁻¹ * K₀ := measure_norm_gt_le (r := a / 2) (C := K₀) (by positivity) hμ
  have hlint_le : ∀ (μ : Measure E), (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ ≤ K₀) →
      ∀ {F : E → ℝ}, (∀ x, |F x| ≤ max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x) →
      ∫⁻ x, ENNReal.ofReal |F x| ∂μ ≤ Bnd := by
    intro μ hμ F hF
    calc ∫⁻ x, ENNReal.ofReal |F x| ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hF x)
      _ = ∫⁻ x, ENNReal.ofReal (max M 0) *
            Tlim.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul (le_max_right M 0)]
          by_cases hx : x ∈ Tlim
          · simp [Set.indicator_of_mem (a := x) hx]
          · simp [Set.indicator_of_notMem (a := x) hx]
      _ = ENNReal.ofReal (max M 0) * μ Tlim := by
          rw [lintegral_const_mul _ (measurable_const.indicator hTlim_meas)]
          congr 1
          exact lintegral_indicator_one (μ := μ) hTlim_meas
      _ ≤ ENNReal.ofReal (max M 0) * K := mul_le_mul_right (hTle μ hμ) _
      _ = Bnd := rfl
  -- Bound of the products by the fixed dominating function
  have hfl_bd : ∀ δ : ℝ, 0 < δ → ∀ x,
      |g x * annulusLower a b δ x| ≤ max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x := by
    intro δ hδ x
    by_cases hxT : x ∈ Tlim
    · rw [Set.indicator_of_mem (a := x) hxT, mul_one]
      exact hfl_bound δ hδ x
    · have hx' : ‖x‖ ≤ a / 2 ∨ b + 1 < ‖x‖ := by
        rcases not_and_or.mp hxT with h | h
        · exact Or.inl (le_of_not_gt h)
        · exact Or.inr (lt_of_not_ge h)
      have hF0 : g x * annulusLower a b δ x = 0 := by
        rcases hx' with hxa | hxb
        · exact hfl_supp δ hδ x (not_lt.mpr (by linarith : ‖x‖ ≤ a))
        · rw [annulusLower_eq_zero_of_norm_ge hδ (le_of_lt (by linarith : b < ‖x‖)), mul_zero]
      rw [Set.indicator_of_notMem (a := x) hxT, mul_zero, hF0, abs_zero]
  have hfu_bd : ∀ δ : ℝ, 0 < δ → δ < min (a / 2) 1 → ∀ x,
      |g x * annulusUpper a b δ x| ≤ max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x := by
    intro δ hδ hδlt x
    by_cases hxT : x ∈ Tlim
    · rw [Set.indicator_of_mem (a := x) hxT, mul_one]
      exact hfu_bound δ hδ hδlt x
    · have hx' : ‖x‖ ≤ a / 2 ∨ b + 1 < ‖x‖ := by
        rcases not_and_or.mp hxT with h | h
        · exact Or.inl (le_of_not_gt h)
        · exact Or.inr (lt_of_not_ge h)
      have hF0 : g x * annulusUpper a b δ x = 0 := by
        rcases hx' with hxa | hxb
        · exact hfu_supp δ hδ hδlt x (not_lt.mpr hxa)
        · have hδ1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right _ _)
          rw [annulusUpper_eq_zero_of_norm_ge hδ (by linarith), mul_zero]
      rw [Set.indicator_of_notMem (a := x) hxT, mul_zero, hF0, abs_zero]
  -- Convergence along `ν` for fixed `δ`
  have hconv_l : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ ∫ x, g x * annulusLower a b δ x ∂ν n) atTop
        (𝓝 (∫ x, g x * annulusLower a b δ x ∂ν₀)) := by
    intro δ hδ
    have hcont : Continuous fun x : E => g x * annulusLower a b δ x :=
      hg_cont.mul (continuous_annulusLower a b δ)
    have hzero : ∀ᶠ x in 𝓝 (0 : E), g x * annulusLower a b δ x = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) ha] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hfl_supp δ hδ x (not_lt.mpr (le_of_lt hx))
    have hcomp : ∃ R : ℝ, ∀ x, R < ‖x‖ → g x * annulusLower a b δ x = 0 := by
      refine ⟨b, fun x hx => ?_⟩
      rw [annulusLower_eq_zero_of_norm_ge hδ (le_of_lt hx), mul_zero]
    have hBn : ∀ n, ∫⁻ x, ENNReal.ofReal |g x * annulusLower a b δ x| ∂ν n ≤ Bnd :=
      fun n => hlint_le (ν n) ((hC n).trans le_sup_left) (hfl_bd δ hδ)
    have hB₀ : ∫⁻ x, ENNReal.ofReal |g x * annulusLower a b δ x| ∂ν₀ ≤ Bnd :=
      hlint_le ν₀ (le_sup_right) (hfl_bd δ hδ)
    exact tendsto_integral_of_compactSupport hv hcont hzero hcomp hBnd_ne_top hBn hB₀
  have hconv_u : ∀ δ : ℝ, 0 < δ → δ < min (a / 2) 1 →
      Tendsto (fun n ↦ ∫ x, g x * annulusUpper a b δ x ∂ν n) atTop
        (𝓝 (∫ x, g x * annulusUpper a b δ x ∂ν₀)) := by
    intro δ hδ hδlt
    have hδhalf : δ < a / 2 := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hcont : Continuous fun x : E => g x * annulusUpper a b δ x :=
      hg_cont.mul (continuous_annulusUpper a b δ)
    have hzero : ∀ᶠ x in 𝓝 (0 : E), g x * annulusUpper a b δ x = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < a / 2)] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hfu_supp δ hδ hδlt x (not_lt.mpr (le_of_lt hx))
    have hcomp : ∃ R : ℝ, ∀ x, R < ‖x‖ → g x * annulusUpper a b δ x = 0 := by
      refine ⟨b + 1, fun x hx => ?_⟩
      have hδ1 : δ < 1 := lt_of_lt_of_le hδlt (min_le_right _ _)
      rw [annulusUpper_eq_zero_of_norm_ge hδ (by linarith), mul_zero]
    have hBn : ∀ n, ∫⁻ x, ENNReal.ofReal |g x * annulusUpper a b δ x| ∂ν n ≤ Bnd :=
      fun n => hlint_le (ν n) ((hC n).trans le_sup_left) (hfu_bd δ hδ hδlt)
    have hB₀ : ∫⁻ x, ENNReal.ofReal |g x * annulusUpper a b δ x| ∂ν₀ ≤ Bnd :=
      hlint_le ν₀ (le_sup_right) (hfu_bd δ hδ hδlt)
    exact tendsto_integral_of_compactSupport hv hcont hzero hcomp hBnd_ne_top hBn hB₀
  -- Dominated convergence of the cutoff integrals against `ν₀`
  have hTlim_int : Integrable (Tlim.indicator (fun _ => max M 0)) ν₀ := by
    refine integrable_indicator_of_bounded_on_gt (by positivity : 0 < a / 2) hint₀ hTlim_meas ?_
      continuous_const (le_max_right M 0) ?_
    · intro x hx
      exact hx.1
    · intro x _
      rw [abs_of_nonneg (le_max_right M 0)]
  have hdc_l : Tendsto (fun δ : ℝ => ∫ x, g x * annulusLower a b δ x ∂ν₀) (𝓝[>] 0)
      (𝓝 (∫ x, g x * (if a < ‖x‖ ∧ ‖x‖ < b then (1 : ℝ) else 0) ∂ν₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ)) (μ := ν₀)
      (F := fun (δ : ℝ) (x : E) => g x * annulusLower a b δ x)
      (f := fun x : E => g x * (if a < ‖x‖ ∧ ‖x‖ < b then (1 : ℝ) else 0))
      (Tlim.indicator (fun _ => max M 0)) ?_ ?_ hTlim_int ?_
    · refine Eventually.of_forall fun δ => ?_
      exact (hg_cont.mul (continuous_annulusLower a b δ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδpos
      filter_upwards with x
      rw [Real.norm_eq_abs]
      calc |g x * annulusLower a b δ x|
          ≤ max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x := hfl_bd δ hδpos x
        _ = Tlim.indicator (fun _ => max M 0) x := by
            by_cases hxT : x ∈ Tlim
            · simp [Set.indicator_of_mem (a := x) hxT]
            · simp [Set.indicator_of_notMem (a := x) hxT]
    · refine Eventually.of_forall fun x => ?_
      have h := (tendsto_annulusLower (d := d) (a := a) (b := b) x).mul
        (tendsto_const_nhds (x := g x))
      simpa [mul_comm] using h
  have hdc_u : Tendsto (fun δ : ℝ => ∫ x, g x * annulusUpper a b δ x ∂ν₀) (𝓝[>] 0)
      (𝓝 (∫ x, g x * (if a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (1 : ℝ) else 0) ∂ν₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ)) (μ := ν₀)
      (F := fun (δ : ℝ) (x : E) => g x * annulusUpper a b δ x)
      (f := fun x : E => g x * (if a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (1 : ℝ) else 0))
      (Tlim.indicator (fun _ => max M 0)) ?_ ?_ hTlim_int ?_
    · refine Eventually.of_forall fun δ => ?_
      exact (hg_cont.mul (continuous_annulusUpper a b δ)).aestronglyMeasurable
    · have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < min (a / 2) 1 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < min (a / 2) 1 by positivity))]
          with δ hδpos hδlt
        exact ⟨hδpos, hδlt⟩
      filter_upwards [hev] with δ ⟨hδpos, hδlt⟩
      filter_upwards with x
      rw [Real.norm_eq_abs]
      calc |g x * annulusUpper a b δ x|
          ≤ max M 0 * Tlim.indicator (fun _ => (1 : ℝ)) x :=
            hfu_bd δ hδpos hδlt x
        _ = Tlim.indicator (fun _ => max M 0) x := by
            by_cases hxT : x ∈ Tlim
            · simp [Set.indicator_of_mem (a := x) hxT]
            · simp [Set.indicator_of_notMem (a := x) hxT]
    · refine Eventually.of_forall fun x => ?_
      have h := (tendsto_annulusUpper (d := d) (a := a) (b := b) x).mul
        (tendsto_const_nhds (x := g x))
      simpa [mul_comm] using h
  -- Identify the two limits with the integral over `S`
  have hdc_l_eq :
      ∫ x, g x * (if a < ‖x‖ ∧ ‖x‖ < b then (1 : ℝ) else 0) ∂ν₀ = ∫ x in S, g x ∂ν₀ := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hν₀b] with x hx
    have hxb : ‖x‖ ≠ b := hx
    by_cases hS : x ∈ S
    · rw [Set.indicator_of_mem (a := x) hS]
      have hlt : ‖x‖ < b := lt_of_le_of_ne hS.2 hxb
      simp [hS.1, hlt]
    · rw [Set.indicator_of_notMem (a := x) hS]
      have hnot : ¬ (a < ‖x‖ ∧ ‖x‖ < b) := fun h => hS ⟨h.1, le_of_lt h.2⟩
      simp [hnot]
  have hdc_u_eq :
      ∫ x, g x * (if a ≤ ‖x‖ ∧ ‖x‖ ≤ b then (1 : ℝ) else 0) ∂ν₀ = ∫ x in S, g x ∂ν₀ := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hν₀a] with x hx
    have hxa : ‖x‖ ≠ a := hx
    by_cases hS : x ∈ S
    · rw [Set.indicator_of_mem (a := x) hS]
      have hlt : a < ‖x‖ := hS.1
      simp [le_of_lt hlt, hS.2]
    · rw [Set.indicator_of_notMem (a := x) hS]
      have hnot : ¬ (a ≤ ‖x‖ ∧ ‖x‖ ≤ b) := by
        rintro ⟨h1, h2⟩
        have hlt : a < ‖x‖ := lt_of_le_of_ne h1 (Ne.symm hxa)
        exact hS ⟨hlt, h2⟩
      simp [hnot]
  rw [hdc_l_eq] at hdc_l
  rw [hdc_u_eq] at hdc_u
  -- Sandwich argument
  have hsand : ∀ δ : ℝ, 0 < δ → δ < min (a / 2) 1 → ∀ n,
      ∫ x, g x * annulusLower a b δ x ∂ν n ≤ ∫ x in S, g x ∂ν n ∧
        ∫ x in S, g x ∂ν n ≤ ∫ x, g x * annulusUpper a b δ x ∂ν n := by
    intro δ hδ hδlt n
    have hfl_cont : Continuous fun x : E => g x * annulusLower a b δ x :=
      hg_cont.mul (continuous_annulusLower a b δ)
    have hfu_cont : Continuous fun x : E => g x * annulusUpper a b δ x :=
      hg_cont.mul (continuous_annulusUpper a b δ)
    have hfl_int : Integrable (fun x => g x * annulusLower a b δ x) (ν n) :=
      integrable_of_continuous_bounded_on_gt ha (hint_n n) hfl_cont
        (hfl_bound δ hδ) (hfl_supp δ hδ)
    have hfu_int : Integrable (fun x => g x * annulusUpper a b δ x) (ν n) :=
      integrable_of_continuous_bounded_on_gt (by positivity : 0 < a / 2) (hint_n n) hfu_cont
        (hfu_bound δ hδ hδlt) (hfu_supp δ hδ hδlt)
    have hGμ_int : Integrable (S.indicator g) (ν n) := hG_int (ν n) (hint_n n)
    constructor
    · rw [← integral_indicator hS_meas]
      refine integral_mono hfl_int hGμ_int fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem (a := x) hx]
        simpa using mul_le_mul_of_nonneg_left (annulusLower_le_one a b δ x) (hg_nonneg x)
      · rw [Set.indicator_of_notMem (a := x) hx]
        have hlx0 : annulusLower a b δ x = 0 := by
          have hx' : ‖x‖ ≤ a ∨ b < ‖x‖ := by
            rcases not_and_or.mp hx with h | h
            · exact Or.inl (le_of_not_gt h)
            · exact Or.inr (lt_of_not_ge h)
          rcases hx' with hxa | hxb
          · exact annulusLower_eq_zero_of_norm_le hδ hxa
          · exact annulusLower_eq_zero_of_norm_ge hδ (le_of_lt hxb)
        rw [hlx0, mul_zero]
    · rw [← integral_indicator hS_meas]
      refine integral_mono hGμ_int hfu_int fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem (a := x) hx]
        have hux : 1 ≤ annulusUpper a b δ x := by
          rw [annulusUpper_eq_one_of_mem hδ hx]
        simpa using mul_le_mul_of_nonneg_left hux (hg_nonneg x)
      · rw [Set.indicator_of_notMem (a := x) hx]
        exact mul_nonneg (hg_nonneg x) (annulusUpper_nonneg a b δ x)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let L : ℝ := ∫ x in S, g x ∂ν₀
  have hl_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L - ε < ∫ x, g x * annulusLower a b δ x ∂ν₀ :=
    hdc_l.eventually (Ioi_mem_nhds (by linarith : L - ε < L))
  have hu_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ x, g x * annulusUpper a b δ x ∂ν₀ < L + ε :=
    hdc_u.eventually (Iio_mem_nhds (by linarith : L < L + ε))
  have hδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < min (a / 2) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < min (a / 2) 1 by positivity))] with δ hδpos hδlt
    exact ⟨hδpos, hδlt⟩
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      L - ε < ∫ x, g x * annulusLower a b δ x ∂ν₀ ∧
        ∫ x, g x * annulusUpper a b δ x ∂ν₀ < L + ε ∧
        0 < δ ∧ δ < min (a / 2) 1 := by
    filter_upwards [hl_ev, hu_ev, hδ_ev] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ₀, hδ₀_l, hδ₀_u, hδ₀_pos, hδ₀_lt⟩ := Filter.nonempty_of_mem hev
  have hl_n := (hconv_l δ₀ hδ₀_pos).eventually (Ioi_mem_nhds hδ₀_l)
  have hu_n := (hconv_u δ₀ hδ₀_pos hδ₀_lt).eventually (Iio_mem_nhds hδ₀_u)
  have hfinal : ∀ᶠ n in atTop,
      dist (∫ x in S, g x ∂ν n) (∫ x in S, g x ∂ν₀) < ε := by
    filter_upwards [hl_n, hu_n] with n hnl hnu
    have h1 : L - ε < ∫ x in S, g x ∂ν n := lt_of_lt_of_le hnl (hsand δ₀ hδ₀_pos hδ₀_lt n).1
    have h2 : ∫ x in S, g x ∂ν n < L + ε := lt_of_le_of_lt (hsand δ₀ hδ₀_pos hδ₀_lt n).2 hnu
    rw [show (∫ x in S, g x ∂ν₀) = L from rfl, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hfinal

/-- Annular convergence for a continuous function `g` bounded on a ball. -/
private lemma tendsto_setIntegral_annulus
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν₀ : ν₀.IsLevyMeasure)
    {C : ℝ≥0} (hC : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n ≤ C)
    (hv : TendstoPunctured ν atTop ν₀)
    {a b : ℝ} (ha : 0 < a)
    (hν₀a : ν₀ {x | ‖x‖ = a} = 0) (hν₀b : ν₀ {x | ‖x‖ = b} = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, ‖x‖ ≤ b + 1 → |g x| ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂ν₀)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {x | a < ‖x‖ ∧ ‖x‖ ≤ b}
  let gp : E → ℝ := fun x => max (g x) 0
  let gm : E → ℝ := fun x => max (-g x) 0
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hgp_cont : Continuous gp := hg.max continuous_const
  have hgm_cont : Continuous gm := hg.neg.max continuous_const
  have hgp_nonneg : ∀ x, 0 ≤ gp x := fun x => le_max_right _ _
  have hgm_nonneg : ∀ x, 0 ≤ gm x := fun x => le_max_right _ _
  have hM'0 : 0 ≤ max M 0 := le_max_right M 0
  have hgp_bound : ∀ x, ‖x‖ ≤ b + 1 → |gp x| ≤ max M 0 := by
    intro x hx
    rw [abs_of_nonneg (hgp_nonneg x)]
    refine max_le ?_ hM'0
    exact ((le_abs_self (g x)).trans (hM x hx)).trans (le_max_left M 0)
  have hgm_bound : ∀ x, ‖x‖ ≤ b + 1 → |gm x| ≤ max M 0 := by
    intro x hx
    rw [abs_of_nonneg (hgm_nonneg x)]
    refine max_le ?_ hM'0
    have h1 : -g x ≤ |g x| := neg_le_abs (g x)
    exact (h1.trans (hM x hx)).trans (le_max_left M 0)
  have hlim_p := tendsto_setIntegral_annulus_nonneg hν₀ hC hv ha hν₀a hν₀b hgp_cont hgp_nonneg hM'0 hgp_bound
  have hlim_m := tendsto_setIntegral_annulus_nonneg hν₀ hC hv ha hν₀a hν₀b hgm_cont hgm_nonneg hM'0 hgm_bound
  have hsub : ∀ (μ : Measure E), (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂μ < ∞) →
      ∫ x in S, g x ∂μ = ∫ x in S, gp x ∂μ - ∫ x in S, gm x ∂μ := by
    intro μ hμ
    have hfinS : μ S < ∞ :=
      lt_of_le_of_lt (measure_mono (fun x hx => hx.1)) (measure_norm_gt_lt_top ha hμ)
    have : IsFiniteMeasure (μ.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfinS⟩
    have hgp_int : Integrable gp (μ.restrict S) := by
      refine Integrable.of_bound hgp_cont.aestronglyMeasurable (max M 0) ?_
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      rw [Real.norm_eq_abs]
      exact hgp_bound x (by linarith [hx.2])
    have hgm_int : Integrable gm (μ.restrict S) := by
      refine Integrable.of_bound hgm_cont.aestronglyMeasurable (max M 0) ?_
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      rw [Real.norm_eq_abs]
      exact hgm_bound x (by linarith [hx.2])
    have hfun : g = fun x => gp x - gm x := by
      funext x
      rcases le_total (g x) 0 with hx | hx
      · simp [gp, gm, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      · simp [gp, gm, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    calc ∫ x in S, g x ∂μ = ∫ x in S, (fun x => gp x - gm x) x ∂μ := by rw [hfun]
      _ = ∫ x in S, gp x ∂μ - ∫ x in S, gm x ∂μ := integral_sub hgp_int hgm_int
  have hsub_n : ∀ n, ∫ x in S, g x ∂ν n = ∫ x in S, gp x ∂ν n - ∫ x in S, gm x ∂ν n :=
    fun n => hsub (ν n) (lt_of_le_of_lt (hC n) ENNReal.coe_lt_top)
  have hsub₀ : ∫ x in S, g x ∂ν₀ = ∫ x in S, gp x ∂ν₀ - ∫ x in S, gm x ∂ν₀ :=
    hsub ν₀ hν₀.lintegral_lt_top
  have hlim_sub := hlim_p.sub hlim_m
  change Tendsto (fun n => ∫ x in S, gp x ∂ν n - ∫ x in S, gm x ∂ν n) atTop
    (𝓝 (∫ x in S, gp x ∂ν₀ - ∫ x in S, gm x ∂ν₀)) at hlim_sub
  rw [← hsub₀] at hlim_sub
  change Tendsto (fun n => ∫ x in S, g x ∂ν n) atTop (𝓝 (∫ x in S, g x ∂ν₀))
  exact hlim_sub.congr' (Eventually.of_forall fun n => (hsub_n n).symm)

private lemma integrableOn_id_of_norm_le {T : LevyTriple d}
    {s : Set (EuclideanSpace ℝ (Fin d))} {r R : ℝ} (hr : 0 < r) (hs : MeasurableSet s)
    (hs_sub : s ⊆ {x | r < ‖x‖}) (hR : ∀ x ∈ s, ‖x‖ ≤ R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x) s T.levy := by
  have hfin : T.levy s < ∞ :=
    lt_of_le_of_lt (measure_mono hs_sub)
      (measure_norm_gt_lt_top hr T.isLevyMeasure.lintegral_lt_top)
  refine IntegrableOn.of_bound hfin (continuous_id.aestronglyMeasurable (μ := T.levy.restrict s)) R ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hR x hx

/-- Coordinates are bounded by the Euclidean norm. -/
private lemma abs_coord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) x
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single]
    norm_num
  rw [hinner, hnorm, one_mul] at h
  exact h

/-- The product of two coordinates is integrable on every ball. -/
private lemma integrableOn_xi_mul_xj {T : LevyTriple d} {b : ℝ} (i j : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i * x j) {x | ‖x‖ ≤ b} T.levy := by
  have hxi_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) => x i * x j := by fun_prop
  have hsplit : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ b} =
      {x | ‖x‖ ≤ min b 1} ∪ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} := by
    ext x
    constructor
    · intro hx
      have hxb : ‖x‖ ≤ b := hx
      by_cases hx1 : ‖x‖ ≤ 1
      · exact Or.inl (le_min hxb hx1)
      · exact Or.inr ⟨lt_of_not_ge hx1, hxb⟩
    · rintro (hx | ⟨_, hx⟩)
      · have hx' : ‖x‖ ≤ min b 1 := hx
        exact hx'.trans (min_le_left _ _)
      · have hx' : ‖x‖ ≤ b := hx
        exact hx'
  have hmeas1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ min b 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)
      {x | ‖x‖ ≤ min b 1} T.levy := by
    have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min (‖x‖ ^ 2) 1) T.levy :=
      integrable_min_norm_sq_one T.isLevyMeasure
    refine Integrable.mono' (hmin_int.mono_measure Measure.restrict_le_self)
      hxi_cont.aestronglyMeasurable ?_
    · filter_upwards [ae_restrict_mem hmeas1] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hxi := abs_coord_le_norm x i
      have hxj := abs_coord_le_norm x j
      have hnorm_le : ‖x‖ ≤ 1 := hx.trans (min_le_right _ _)
      calc |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
            mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := by ring
        _ = min (‖x‖ ^ 2) 1 := (min_eq_left (pow_le_one₀ (norm_nonneg _) hnorm_le)).symm
  have hmeas2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)
      {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} T.levy := by
    have hfin : T.levy {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b} < ∞ :=
      lt_of_le_of_lt (measure_mono (fun x hx => hx.1))
        (measure_norm_gt_lt_top (by norm_num : (0 : ℝ) < 1) T.isLevyMeasure.lintegral_lt_top)
    refine IntegrableOn.of_bound hfin (hxi_cont.aestronglyMeasurable (μ := T.levy.restrict _))
      (b ^ 2) ?_
    filter_upwards [ae_restrict_mem hmeas2] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hxi := abs_coord_le_norm x i
    have hxj := abs_coord_le_norm x j
    have hxn : ‖x‖ ≤ b := hx.2
    calc |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
          mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg _)
      _ = ‖x‖ ^ 2 := by ring
      _ ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
  rw [hsplit]
  exact hint1.union hint2

/-- Comparing truncated covariances at two radii. -/
private lemma truncCov_sub_eq_annulus {T : LevyTriple d} {a b : ℝ}
    (hab : a ≤ b) (i j : Fin d) :
    T.truncCov b i j - T.truncCov a i j =
      ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x i * x j ∂T.levy := by
  have hset : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ b} \ {x | ‖x‖ ≤ a} =
      {x | a < ‖x‖ ∧ ‖x‖ ≤ b} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
    exact and_comm
  have hsub : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ a} ⊆ {x | ‖x‖ ≤ b} :=
    fun x hx => hx.trans hab
  have hmeas_a : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ a} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hint_b : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)
      {x | ‖x‖ ≤ b} T.levy := integrableOn_xi_mul_xj i j
  have hdiff : ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ b}, x i * x j ∂T.levy -
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ a}, x i * x j ∂T.levy =
      ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x i * x j ∂T.levy := by
    rw [← hset]
    exact (setIntegral_sdiff hmeas_a hint_b hsub).symm
  have htrunc_a : T.truncCov a i j =
      T.cov i j + ∫ x in {x | ‖x‖ ≤ a}, x i * x j ∂T.levy := rfl
  have htrunc_b : T.truncCov b i j =
      T.cov i j + ∫ x in {x | ‖x‖ ≤ b}, x i * x j ∂T.levy := rfl
  rw [htrunc_a, htrunc_b]
  rw [show (T.cov i j + ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ b}, x i * x j ∂T.levy) -
      (T.cov i j + ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ a}, x i * x j ∂T.levy) =
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ b}, x i * x j ∂T.levy) -
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ a}, x i * x j ∂T.levy) by abel]
  exact hdiff

/-- Comparing truncated drifts at two radii: monotonicity in the radius. -/
private lemma truncDrift_sub_eq_neg_annulus {T : LevyTriple d} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    T.truncDrift a - T.truncDrift b =
      - ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases lt_or_eq_of_le hab with hab_lt | rfl
  · have hint_below_a : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
        {x | a < ‖x‖ ∧ ‖x‖ ≤ 1} T.levy :=
      integrableOn_id_of_norm_le ha
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        (fun x hx => hx.1) (fun x hx => hx.2)
    have hint_below_b : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
        {x | b < ‖x‖ ∧ ‖x‖ ≤ 1} T.levy :=
      integrableOn_id_of_norm_le hb
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        (fun x hx => hx.1) (fun x hx => hx.2)
    have hint_above_a : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ a} T.levy :=
      integrableOn_id_of_norm_le (by norm_num : (0 : ℝ) < 1)
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left a 0))
    have hint_above_b : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} T.levy :=
      integrableOn_id_of_norm_le (by norm_num : (0 : ℝ) < 1)
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left b 0))
    have hint_annulus : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
        {x | a < ‖x‖ ∧ ‖x‖ ≤ b} T.levy :=
      integrableOn_id_of_norm_le ha
        ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet)
        (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left b 0))
    by_cases hb1 : b ≤ 1
    · -- b ≤ 1
      have hSa_empty : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        linarith
      have hSb_empty : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        linarith
      have hset : {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} =
          {x | a < ‖x‖ ∧ ‖x‖ ≤ 1} \ {x | b < ‖x‖ ∧ ‖x‖ ≤ 1} := by
        ext x
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by linarith⟩, fun hcon => not_le.mpr hcon.1 h2⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          refine ⟨h1, ?_⟩
          by_contra hcon
          exact hnot ⟨lt_of_not_ge hcon, h2⟩
      have hsub : {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1} ⊆
          {x | a < ‖x‖ ∧ ‖x‖ ≤ 1} := by
        intro x hx
        exact ⟨lt_trans hab_lt hx.1, hx.2⟩
      have hmeas_b : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hdiff : ∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy -
          ∫ x in {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy =
          ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
        rw [hset]
        exact (setIntegral_sdiff hmeas_b hint_below_a hsub).symm
      have hta : T.truncDrift a = T.drift -
          ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy := by
        unfold LevyTriple.truncDrift
        rw [hSa_empty]
        simp
      have htb : T.truncDrift b = T.drift -
          ∫ x in {x | b < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy := by
        unfold LevyTriple.truncDrift
        rw [hSb_empty]
        simp
      rw [hta, htb]
      rw [show (T.drift - ∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) -
          (T.drift - ∫ x in {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) =
          -((∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) -
          (∫ x in {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy)) by abel]
      rw [hdiff]
    · -- 1 < b
      have hb1' : 1 < b := lt_of_not_ge hb1
      by_cases ha1 : a ≤ 1
      · -- a ≤ 1 < b
        have hSa_empty : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          linarith
        have hSb_empty : {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          linarith
        have hset : {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} =
            {x | a < ‖x‖ ∧ ‖x‖ ≤ 1} ∪ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} := by
          ext x
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hx1 : ‖x‖ ≤ 1
            · exact Or.inl ⟨h1, hx1⟩
            · exact Or.inr ⟨lt_of_not_ge hx1, h2⟩
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact ⟨h1, by linarith⟩
            · exact ⟨by linarith, h2⟩
        have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}
            {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} := by
          refine Set.disjoint_left.mpr ?_
          intro x hx1 hx2
          exact not_lt_of_ge hx1.2 hx2.1
        have hmeas2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b} :=
          (isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isClosed_le continuous_norm continuous_const).measurableSet
        have hdiff : ∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy +
            ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy =
            ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
          rw [hset]
          exact (setIntegral_union hdisj hmeas2 hint_below_a hint_above_b).symm
        have hta : T.truncDrift a = T.drift -
            ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy := by
          unfold LevyTriple.truncDrift
          rw [hSa_empty]
          simp
        have htb : T.truncDrift b = T.drift +
            ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
          unfold LevyTriple.truncDrift
          rw [hSb_empty]
          simp
        rw [hta, htb]
        rw [show (T.drift - ∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) -
            (T.drift + ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy) =
            -((∫ x in {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) +
            (∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy)) by abel]
        rw [hdiff]
      · -- 1 < a < b
        have ha1' : 1 < a := lt_of_not_ge ha1
        have hSa_empty : {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩
          linarith
        have hSb_empty : {x : EuclideanSpace ℝ (Fin d) | b < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩
          linarith
        have hset : {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} =
            {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} \ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ a} := by
          ext x
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by linarith, h2⟩, fun hcon => not_le_of_gt h1 hcon.2⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            refine ⟨?_, h2⟩
            by_contra hcon
            exact hnot ⟨h1, le_of_not_gt hcon⟩
        have hsub : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a} ⊆
            {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b} := by
          intro x hx
          exact ⟨hx.1, hx.2.trans hab⟩
        have hmeas_a' : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a} :=
          (isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isClosed_le continuous_norm continuous_const).measurableSet
        have hdiff : ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy -
            ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a}, x ∂T.levy =
            ∫ x in {x | a < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
          rw [hset]
          exact (setIntegral_sdiff hmeas_a' hint_above_b hsub).symm
        have hta : T.truncDrift a = T.drift +
            ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ a}, x ∂T.levy := by
          unfold LevyTriple.truncDrift
          rw [hSa_empty]
          simp
        have htb : T.truncDrift b = T.drift +
            ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy := by
          unfold LevyTriple.truncDrift
          rw [hSb_empty]
          simp
        rw [hta, htb]
        rw [show (T.drift + ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a}, x ∂T.levy) -
            (T.drift + ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy) =
            -((∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ b}, x ∂T.levy) -
            (∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ a}, x ∂T.levy)) by abel]
        rw [hdiff]
  · have hempty : {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ a} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    rw [hempty]
    simp

/-- The coordinates of a vector-valued set integral are the set integrals of the coordinates. -/
private lemma setIntegral_coord {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))} (k : Fin d)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x) s ν) :
    (∫ x in s, x ∂ν).ofLp k =
      ∫ x in s, ((fun x : EuclideanSpace ℝ (Fin d) => x.ofLp k) :
        EuclideanSpace ℝ (Fin d) → ℝ) x ∂ν := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    { toFun := fun v => v.ofLp k
      map_add' := fun v w => by simp
      map_smul' := fun r v => by simp
      cont := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k }
  change L (∫ x, x ∂(ν.restrict s)) = _
  rw [← ContinuousLinearMap.integral_comp_comm L (μ := ν.restrict s) hint]
  rfl

set_option linter.unusedVariables false in
private lemma exists_subseq_convergence_of_tendsto
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hT₀ : ∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {h : ℝ} (hh : 0 < h)
    (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
    (hrem1 : ∀ {T : ℕ → LevyTriple d} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
      (hν₀ : ν₀.IsLevyMeasure) {h : ℝ} (hh : 0 < h) (hsphere : ν₀ {x | ‖x‖ = h} = 0)
      {A : Matrix (Fin d) (Fin d) ℝ} {B : EuclideanSpace ℝ (Fin d)}
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 A))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 B))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop ν₀),
      ∃ T₀ : LevyTriple d, T₀.levy = ν₀ ∧ T₀.truncCov h = A ∧ T₀.truncDrift h = B)
    (hrem2 : ∀ {T : ℕ → LevyTriple d} {T₀ : LevyTriple d} {h : ℝ} (hh : 0 < h)
      (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy) (u : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u)))
    (k : ℕ → ℕ) (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n ↦ (T (k (l n))).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
        Tendsto (fun n ↦ (T (k (l n))).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T (k (l n))).levy) atTop T₀.levy := by
  let E := EuclideanSpace ℝ (Fin d)
  let T₁ : ℕ → LevyTriple d := fun n => T (k n)
  let μ₁ : ℕ → ProbabilityMeasure E := fun n => μ (k n)
  have hT₁ : ∀ n u, charFun (μ₁ n : Measure E) u = cexp (levyExponent (T₁ n) u) :=
    fun n u => hT (k n) u
  have hμ₁ : Tendsto μ₁ atTop (𝓝 μ₀) := by
    have h := hμ.comp hk.tendsto_atTop
    simpa only [Function.comp_def, μ₁] using h
  obtain ⟨C, hC⟩ := exists_lintegral_min_le hT₁ hμ₁
  have htail := tendsto_iSup_levy_tail hT₁ hμ₁
  obtain ⟨l₁, ν₀, hl₁, hν₀, hv₁⟩ :=
    exists_subseq_tendstoPunctured (ν := fun n => (T₁ n).levy)
      (fun n => (T₁ n).isLevyMeasure) hC htail
  let T₂ : ℕ → LevyTriple d := fun n => T₁ (l₁ n)
  obtain ⟨h', hh'0, hh'1, hsphere'⟩ := exists_radius_not_mem_sphere hν₀
  have hh' : 0 < h' := hh'0
  obtain ⟨Ctrunc, hCtrunc⟩ := exists_norm_trunc_le hT₁ hμ₁ hh'
  have hCtrunc₂ : ∀ n, (∀ i j, |(T₂ n).truncCov h' i j| ≤ Ctrunc) ∧
      ‖(T₂ n).truncDrift h'‖ ≤ Ctrunc := fun n => hCtrunc (l₁ n)
  obtain ⟨l₂, A, B, hl₂, hA, hB⟩ :=
    exists_subseq_tendsto_cov_drift (T := T₂) (h := h') hCtrunc₂
  let T₃ : ℕ → LevyTriple d := fun n => T₂ (l₂ n)
  have hv₃ : TendstoPunctured (fun n => (T₃ n).levy) atTop ν₀ := by
    intro f hf
    exact (hv₁ f hf).comp hl₂.tendsto_atTop
  obtain ⟨T', hlevy', hcov', hdrift'⟩ := hrem1 hν₀ hh' hsphere' hA hB hv₃
  have hsphere'' : T'.levy {x | ‖x‖ = h'} = 0 := by
    rw [hlevy']
    exact hsphere'
  have hA' : Tendsto (fun n => (T₃ n).truncCov h') atTop (𝓝 (T'.truncCov h')) := by
    rw [hcov']
    exact hA
  have hB' : Tendsto (fun n => (T₃ n).truncDrift h') atTop (𝓝 (T'.truncDrift h')) := by
    rw [hdrift']
    exact hB
  have hv₃' : TendstoPunctured (fun n => (T₃ n).levy) atTop T'.levy := by
    rw [hlevy']
    exact hv₃
  have hexp' : ∀ u, Tendsto (fun n => levyExponent (T₃ n) u) atTop (𝓝 (levyExponent T' u)) :=
    fun u => hrem2 hh' hsphere'' hA' hB' hv₃' u
  -- Identify `T'` with `T₀` via uniqueness
  have hcexp_eq : ∀ u, cexp (levyExponent T' u) = cexp (levyExponent T₀ u) := by
    intro u
    have hce : Tendsto (fun n => cexp (levyExponent (T₃ n) u)) atTop
        (𝓝 (cexp (levyExponent T' u))) :=
      (Complex.continuous_exp.tendsto _).comp (hexp' u)
    have hcharlim : Tendsto (fun n => charFun (μ₁ (l₁ (l₂ n)) : Measure E) u) atTop
        (𝓝 (charFun (μ₀ : Measure E) u)) := by
      have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ₁) u
      exact h1.comp (hl₁.comp hl₂).tendsto_atTop
    have hchar_eq : (fun n => charFun (μ₁ (l₁ (l₂ n)) : Measure E) u) =
        (fun n => cexp (levyExponent (T₃ n) u)) := by
      funext n
      exact hT₁ (l₁ (l₂ n)) u
    rw [hchar_eq] at hcharlim
    have h_eq : charFun (μ₀ : Measure E) u = cexp (levyExponent T' u) :=
      tendsto_nhds_unique hcharlim hce
    have h₀ := hT₀ u
    exact h_eq.symm.trans h₀
  have hT'eq : T' = T₀ := levyTriple_eq_of_cexp_levyExponent_eq hcexp_eq
  have hν₀_eq : ν₀ = T₀.levy := by
    rw [hT'eq] at hlevy'
    exact hlevy'.symm
  have hv₃₀ : TendstoPunctured (fun n => (T₃ n).levy) atTop T₀.levy := by
    rw [hν₀_eq] at hv₃
    exact hv₃
  have hA₃ : Tendsto (fun n => (T₃ n).truncCov h') atTop (𝓝 (T₀.truncCov h')) := by
    rw [hT'eq] at hcov'
    rw [hcov']
    exact hA
  have hB₃ : Tendsto (fun n => (T₃ n).truncDrift h') atTop (𝓝 (T₀.truncDrift h')) := by
    rw [hT'eq] at hdrift'
    rw [hdrift']
    exact hB
  have hsphere₀ : T₀.levy {x | ‖x‖ = h'} = 0 := by
    rw [← hν₀_eq]
    exact hsphere'
  have hC₃ : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T₃ n).levy ≤ C :=
    fun n => hC (l₁ (l₂ n))
  -- Pass from `h'` to `h` for the truncated covariances
  have hcov_coord : ∀ i j : Fin d,
      Tendsto (fun n => (T₃ n).truncCov h i j) atTop (𝓝 ((T₀.truncCov h) i j)) := by
    intro i j
    have hA_elem : Tendsto (fun n => (T₃ n).truncCov h' i j) atTop
        (𝓝 ((T₀.truncCov h') i j)) :=
      ((continuous_apply_apply i j).tendsto (T₀.truncCov h')).comp hA₃
    have hg_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i * x.ofLp j := by fun_prop
    let M : ℝ := max (h + 1) (h' + 1)
    have hM_nonneg : 0 ≤ M := by positivity
    have hg_bound_M : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ M →
        |x.ofLp i * x.ofLp j| ≤ M ^ 2 := by
      intro x hx
      rw [abs_mul]
      have hxi := abs_coord_le_norm x i
      have hxj := abs_coord_le_norm x j
      calc |x.ofLp i| * |x.ofLp j| ≤ ‖x‖ * ‖x‖ :=
            mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := by ring
        _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    by_cases hh_le : h' ≤ h
    · have hann : Tendsto
          (fun n => ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x.ofLp i * x.ofLp j ∂(T₃ n).levy)
          atTop (𝓝 (∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x.ofLp i * x.ofLp j ∂T₀.levy)) :=
        tendsto_setIntegral_annulus T₀.isLevyMeasure hC₃ hv₃₀ hh' hsphere₀ hsphere hg_cont
          (fun x hx => hg_bound_M x (hx.trans (le_max_left _ _)))
      have hdiff_n : ∀ n, (T₃ n).truncCov h i j - (T₃ n).truncCov h' i j =
          ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x.ofLp i * x.ofLp j ∂(T₃ n).levy :=
        fun n => truncCov_sub_eq_annulus hh_le i j
      have hdiff₀ : (T₀.truncCov h) i j - (T₀.truncCov h') i j =
          ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x.ofLp i * x.ofLp j ∂T₀.levy :=
        truncCov_sub_eq_annulus hh_le i j
      have hdiff : Tendsto
          (fun n => (T₃ n).truncCov h i j - (T₃ n).truncCov h' i j) atTop
          (𝓝 ((T₀.truncCov h) i j - (T₀.truncCov h') i j)) := by
        rw [hdiff₀]
        exact hann.congr' (Eventually.of_forall fun n => (hdiff_n n).symm)
      have hsum := hdiff.add hA_elem
      simpa [sub_add_cancel] using hsum
    · have hh_lt : h < h' := lt_of_not_ge hh_le
      have hh_le' : h ≤ h' := le_of_lt hh_lt
      have hann : Tendsto
          (fun n => ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, x.ofLp i * x.ofLp j ∂(T₃ n).levy)
          atTop (𝓝 (∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, x.ofLp i * x.ofLp j ∂T₀.levy)) :=
        tendsto_setIntegral_annulus T₀.isLevyMeasure hC₃ hv₃₀ hh hsphere hsphere₀ hg_cont
          (fun x hx => hg_bound_M x (hx.trans (le_max_right _ _)))
      have hdiff_n : ∀ n, (T₃ n).truncCov h i j - (T₃ n).truncCov h' i j =
          - ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, x.ofLp i * x.ofLp j ∂(T₃ n).levy := by
        intro n
        have h := truncCov_sub_eq_annulus (T := T₃ n) hh_le' i j
        rw [← h]
        ring
      have hdiff₀ : (T₀.truncCov h) i j - (T₀.truncCov h') i j =
          - ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, x.ofLp i * x.ofLp j ∂T₀.levy := by
        have h := truncCov_sub_eq_annulus (T := T₀) hh_le' i j
        rw [← h]
        ring
      have hdiff : Tendsto
          (fun n => (T₃ n).truncCov h i j - (T₃ n).truncCov h' i j) atTop
          (𝓝 ((T₀.truncCov h) i j - (T₀.truncCov h') i j)) := by
        rw [hdiff₀]
        exact hann.neg.congr' (Eventually.of_forall fun n => (hdiff_n n).symm)
      have hsum := hdiff.add hA_elem
      simpa [sub_add_cancel] using hsum
  have hcov_lim : Tendsto (fun n => (T₃ n).truncCov h) atTop (𝓝 (T₀.truncCov h)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hcov_coord i j
  -- Pass from `h'` to `h` for the truncated drifts
  have hdrift_coord : ∀ i : Fin d,
      Tendsto (fun n => ((T₃ n).truncDrift h).ofLp i) atTop
        (𝓝 (((T₀.truncDrift h).ofLp i))) := by
    intro i
    let gi : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x.ofLp i
    have hgi_cont : Continuous gi := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
    have hB_elem : Tendsto (fun n => ((T₃ n).truncDrift h').ofLp i) atTop
        (𝓝 (((T₀.truncDrift h').ofLp i))) := by
      have h0 := (hgi_cont.tendsto (T₀.truncDrift h')).comp hB₃
      simpa only [gi, Function.comp_def] using h0
    let M : ℝ := max (h + 1) (h' + 1)
    have hM_nonneg : 0 ≤ M := by positivity
    have hgi_bound_M : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ M → |gi x| ≤ M := by
      intro x hx
      have hxi := abs_coord_le_norm x i
      exact hxi.trans hx
    by_cases hh_le : h ≤ h'
    · have hann : Tendsto
          (fun n => ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, gi x ∂(T₃ n).levy)
          atTop (𝓝 (∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, gi x ∂T₀.levy)) :=
        tendsto_setIntegral_annulus T₀.isLevyMeasure hC₃ hv₃₀ hh hsphere hsphere₀ hgi_cont
          (fun x hx => hgi_bound_M x (hx.trans (le_max_right _ _)))
      have hdiff_n : ∀ n, ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i =
          - ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, gi x ∂(T₃ n).levy := by
        intro n
        have hvec := truncDrift_sub_eq_neg_annulus (T := T₃ n) hh hh_le
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) hvec
        simp only [PiLp.sub_apply, PiLp.neg_apply] at hcoord
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
            {x | h < ‖x‖ ∧ ‖x‖ ≤ h'} (T₃ n).levy :=
          integrableOn_id_of_norm_le hh
            ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
              (isClosed_le continuous_norm continuous_const).measurableSet)
            (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left h' 0))
        rw [hcoord, setIntegral_coord i hint]
      have hdiff₀ : ((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i) =
          - ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ h'}, gi x ∂T₀.levy := by
        have hvec := truncDrift_sub_eq_neg_annulus (T := T₀) hh hh_le
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) hvec
        simp only [PiLp.sub_apply, PiLp.neg_apply] at hcoord
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
            {x | h < ‖x‖ ∧ ‖x‖ ≤ h'} T₀.levy :=
          integrableOn_id_of_norm_le hh
            ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
              (isClosed_le continuous_norm continuous_const).measurableSet)
            (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left h' 0))
        rw [hcoord, setIntegral_coord i hint]
      have hdiff : Tendsto
          (fun n => ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i) atTop
          (𝓝 (((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i))) := by
        rw [hdiff₀]
        exact hann.neg.congr' (Eventually.of_forall fun n => (hdiff_n n).symm)
      have hsum := hdiff.add hB_elem
      simpa [sub_add_cancel] using hsum
    · have hh_lt : h' < h := lt_of_not_ge hh_le
      have hh_le' : h' ≤ h := le_of_lt hh_lt
      have hann : Tendsto
          (fun n => ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, gi x ∂(T₃ n).levy)
          atTop (𝓝 (∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, gi x ∂T₀.levy)) :=
        tendsto_setIntegral_annulus T₀.isLevyMeasure hC₃ hv₃₀ hh' hsphere₀ hsphere hgi_cont
          (fun x hx => hgi_bound_M x (hx.trans (le_max_left _ _)))
      have hdiff_n : ∀ n, ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i =
          ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, gi x ∂(T₃ n).levy := by
        intro n
        have hvec := truncDrift_sub_eq_neg_annulus (T := T₃ n) hh' hh_le'
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) hvec
        simp only [PiLp.sub_apply, PiLp.neg_apply] at hcoord
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
            {x | h' < ‖x‖ ∧ ‖x‖ ≤ h} (T₃ n).levy :=
          integrableOn_id_of_norm_le hh'
            ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
              (isClosed_le continuous_norm continuous_const).measurableSet)
            (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left h 0))
        have hcoord' : ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i =
            (∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂(T₃ n).levy).ofLp i := by
          rw [show ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i =
              -(((T₃ n).truncDrift h').ofLp i - ((T₃ n).truncDrift h).ofLp i) by ring,
            hcoord, neg_neg]
        rw [hcoord', setIntegral_coord i hint]
      have hdiff₀ : ((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i) =
          ∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, gi x ∂T₀.levy := by
        have hvec := truncDrift_sub_eq_neg_annulus (T := T₀) hh' hh_le'
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp i) hvec
        simp only [PiLp.sub_apply, PiLp.neg_apply] at hcoord
        have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x)
            {x | h' < ‖x‖ ∧ ‖x‖ ≤ h} T₀.levy :=
          integrableOn_id_of_norm_le hh'
            ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
              (isClosed_le continuous_norm continuous_const).measurableSet)
            (fun x hx => hx.1) (fun x hx => hx.2.trans (le_max_left h 0))
        have hcoord' : ((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i) =
            (∫ x in {x | h' < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂T₀.levy).ofLp i := by
          rw [show ((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i) =
              -(((T₀.truncDrift h').ofLp i) - ((T₀.truncDrift h).ofLp i)) by ring,
            hcoord, neg_neg]
        rw [hcoord', setIntegral_coord i hint]
      have hdiff : Tendsto
          (fun n => ((T₃ n).truncDrift h).ofLp i - ((T₃ n).truncDrift h').ofLp i) atTop
          (𝓝 (((T₀.truncDrift h).ofLp i) - ((T₀.truncDrift h').ofLp i))) := by
        rw [hdiff₀]
        exact hann.congr' (Eventually.of_forall fun n => (hdiff_n n).symm)
      have hsum := hdiff.add hB_elem
      simpa [sub_add_cancel] using hsum
  have hdrift_lim : Tendsto (fun n => (T₃ n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) := by
    let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
    refine e.isInducing.tendsto_nhds_iff.mpr ?_
    exact tendsto_pi_nhds.mpr fun i => hdrift_coord i
  refine ⟨l₁ ∘ l₂, hl₁.comp hl₂, ?_, ?_, ?_⟩
  · simpa only [T₃, T₂, T₁, Function.comp_def] using hcov_lim
  · simpa only [T₃, T₂, T₁, Function.comp_def] using hdrift_lim
  · simpa only [T₃, T₂, T₁, Function.comp_def] using hv₃₀

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 7.7(ii): convergence of laws with a Lévy–Khinchin exponent is
equivalent to convergence of the truncated characteristics and the Lévy measures at a radius `h`
whose sphere is not charged by the limit Lévy measure. The two remainder statements are taken as
hypotheses. -/
theorem tendsto_iff_of_levyExponent_of
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hT₀ : ∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u))
    {h : ℝ} (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
    (hrem1 : ∀ {T : ℕ → LevyTriple d} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
      (hν₀ : ν₀.IsLevyMeasure) {h : ℝ} (hh : 0 < h) (hsphere : ν₀ {x | ‖x‖ = h} = 0)
      {A : Matrix (Fin d) (Fin d) ℝ} {B : EuclideanSpace ℝ (Fin d)}
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 A))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 B))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop ν₀),
      ∃ T₀ : LevyTriple d, T₀.levy = ν₀ ∧ T₀.truncCov h = A ∧ T₀.truncDrift h = B)
    (hrem2 : ∀ {T : ℕ → LevyTriple d} {T₀ : LevyTriple d} {h : ℝ} (hh : 0 < h)
      (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
      (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)))
      (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
      (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy) (u : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u))) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
        Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
  constructor
  · intro hμ
    have hsub : ∀ (k : ℕ → ℕ), StrictMono k →
        ∃ l : ℕ → ℕ, StrictMono l ∧
          Tendsto (fun n ↦ (T (k (l n))).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
            Tendsto (fun n ↦ (T (k (l n))).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
            TendstoPunctured (fun n ↦ (T (k (l n))).levy) atTop T₀.levy :=
      fun k hk => exists_subseq_convergence_of_tendsto hT hT₀ hμ hh hsphere hrem1 hrem2 k hk
    have hcov : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) :=
      tendsto_of_subseq_tendsto fun k hk => by
        obtain ⟨l, hl, h1, _, _⟩ := hsub k hk
        exact ⟨l, hl, h1⟩
    have hdrift : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) :=
      tendsto_of_subseq_tendsto fun k hk => by
        obtain ⟨l, hl, _, h2, _⟩ := hsub k hk
        exact ⟨l, hl, h2⟩
    have hv : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
      intro f hf
      refine tendsto_of_subseq_tendsto fun k hk => ?_
      obtain ⟨l, hl, _, _, h3⟩ := hsub k hk
      exact ⟨l, hl, h3 f hf⟩
    exact ⟨hcov, hdrift, hv⟩
  · rintro ⟨hA, hB, hv⟩
    have hexp : ∀ u, Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u)) :=
      fun u => hrem2 hh hsphere hA hB hv u
    have hchar : ∀ u, Tendsto (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
      intro u
      have h1 : Tendsto (fun n ↦ cexp (levyExponent (T n) u)) atTop
          (𝓝 (cexp (levyExponent T₀ u))) :=
        (Complex.continuous_exp.tendsto _).comp (hexp u)
      have h2 : (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) =
          (fun n ↦ cexp (levyExponent (T n) u)) := by
        funext n
        exact hT n u
      rw [h2]
      have h3 : charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u) :=
        hT₀ u
      rw [h3]
      exact h1
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr hchar

/-- [kallenberg2021], Theorem 7.7(i), in terms of exponents: a weak limit of laws with Lévy–Khinchin
exponents has such an exponent. -/
theorem exists_levyTriple_of_tendsto {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ T₀ : LevyTriple d, ∀ u,
      charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u) :=
  exists_levyTriple_of_tendsto_of hT hμ
    (fun hν₀ _ hh hsphere _ _ hA hB hv ↦
      exists_levyTriple_of_tendsto_trunc hν₀ hh hsphere hA hB hv)
    (fun hh hsphere hA hB hv u ↦ tendsto_levyExponent_of_tendsto_trunc hh hsphere hA hB hv u)

/-- [kallenberg2021], Theorem 7.7(ii), in terms of exponents. -/
theorem tendsto_iff_of_levyExponent {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hT₀ : ∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u))
    {h : ℝ} (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
        Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy :=
  tendsto_iff_of_levyExponent_of hT hT₀ hh hsphere
    (fun hν₀ _ hh hsphere _ _ hA hB hv ↦
      exists_levyTriple_of_tendsto_trunc hν₀ hh hsphere hA hB hv)
    (fun hh hsphere hA hB hv u ↦ tendsto_levyExponent_of_tendsto_trunc hh hsphere hA hB hv u)

end Kallenberg.Internal.InfinitelyDivisible
