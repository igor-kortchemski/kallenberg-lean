/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.IntegralInProbability
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments

/-! # PoissonIntegralCriteria

Existence criteria for Poisson integrals: the integral exists if and only if the intensity integral
of the truncated absolute value is finite, and if and only if the elementary integral laws are
tight. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma min_le_scaled_min {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht1 : t ≤ 1) :
    min x 1 ≤ (4 / t) * min (t * x) 1 := by
  by_cases hx1 : x ≤ 1
  · have htx : t * x ≤ 1 := by nlinarith
    rw [min_eq_left hx1, min_eq_left htx]
    have heq : (4 / t) * (t * x) = 4 * x := by field_simp
    rw [heq]
    linarith
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    rw [min_eq_right hx1']
    have hmin : t ≤ min (t * x) 1 := le_min (by nlinarith) ht1
    have hmul := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 4 / t by positivity)
    have heq : (4 / t) * t = 4 := by field_simp
    rw [heq] at hmul
    linarith

private lemma min_ofReal_le_scaled_oneSubExpNeg {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (min x 1) ≤ ENNReal.ofReal (16 / t) * ENNReal.oneSubExpNeg (ENNReal.ofReal (t * x)) := by
  have htx : 0 ≤ t * x := mul_nonneg ht.le hx
  have h₁ := min_le_scaled_min hx ht ht1
  have h₂ := min_le_four_mul_one_sub_exp_neg htx
  have hreal : min x 1 ≤ (16 / t) * (1 - Real.exp (-(t * x))) := by
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 / t by positivity)
    have heq : (4 / t) * (4 * (1 - Real.exp (-(t * x)))) =
        (16 / t) * (1 - Real.exp (-(t * x))) := by ring
    rw [heq] at hmul
    exact h₁.trans hmul
  rw [oneSubExpNeg_ofReal htx, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 / t)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma lintegral_oneSubExpNeg_le_of_tail_set {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (_hX : Measurable X)
    {B : Set Ω} (hB : NullMeasurableSet B P) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ ω ∂P, ω ∉ B → X ω ≤ ENNReal.ofReal M) {ε : ℝ≥0∞} (htail : P B ≤ ε) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P ≤ ENNReal.ofReal (1 - Real.exp (-M)) + ε := by
  calc
    _ ≤ ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
        ENNReal.ofReal (1 - Real.exp (-M)) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with ω hω
      by_cases hωB : ω ∈ B
      · simp only [Set.indicator_of_mem hωB]
        exact (oneSubExpNeg_le_one _).trans (by simp)
      · simp only [Set.indicator_of_notMem hωB, zero_add]
        exact (oneSubExpNeg_mono (hω hωB)).trans_eq (oneSubExpNeg_ofReal hM)
    _ = P B + ENNReal.ofReal (1 - Real.exp (-M)) := by
      rw [lintegral_add_left' (aemeasurable_const.indicator₀ hB), lintegral_indicator_const₀ hB,
        lintegral_const]
      simp
    _ ≤ _ := by rw [add_comm (P B)]; exact add_le_add le_rfl htail

/-- The function `f` truncated to the truncation set `truncSet f n`. -/
noncomputable def truncatedFunction {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (f : S → ℝ) (n : ℕ) : S → ℝ :=
  (truncSet f n).indicator f

/-- The truncation sets of a function increase with the truncation level. -/
lemma monotone_truncSet {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (f : S → ℝ) : Monotone (truncSet f) := by
  intro m n hmn s hs
  refine ⟨LocalizedSpace.monotone_seq hmn hs.1, ?_⟩
  change |f s| ≤ (n : ℝ)
  exact hs.2.trans (Nat.cast_le.mpr hmn)

private lemma eventually_mem_truncSet {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (f : S → ℝ) (s : S) : ∀ᶠ n in atTop, s ∈ truncSet f n := by
  have hs : s ∈ ⋃ n, LocalizedSpace.seq S n := by
    rw [LocalizedSpace.iUnion_seq]
    exact Set.mem_univ s
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
  obtain ⟨m, hm⟩ := exists_nat_ge |f s|
  filter_upwards [eventually_ge_atTop (max n m)] with k hk
  exact ⟨LocalizedSpace.monotone_seq (le_trans (le_max_left _ _) hk) hn,
    hm.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))⟩

/-- The truncated function of a measurable `f` is elementary with bound `f`. -/
lemma isElementaryAbsLE_truncatedFunction {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {f : S → ℝ} (hf : Measurable f) (n : ℕ) :
    IsElementaryAbsLE f (truncatedFunction f n) := by
  refine ⟨(hf.indicator (measurableSet_truncSet hf n)), ⟨n, fun s ↦ ?_⟩, ?_, fun s ↦ ?_⟩
  · by_cases hs : s ∈ truncSet f n
    · simpa [truncatedFunction, Set.indicator_of_mem hs] using hs.2
    · simp [truncatedFunction, Set.indicator_of_notMem hs]
  · apply (LocalizedSpace.isBounded_seq n).subset
    intro s hs
    by_contra hsn
    apply hs
    exact Set.indicator_of_notMem (fun hsA ↦ hsn hsA.1) f
  · by_cases hs : s ∈ truncSet f n
    · simp [truncatedFunction, Set.indicator_of_mem hs]
    · simp [truncatedFunction, Set.indicator_of_notMem hs]

/-- The truncation of a nonnegative function is nonnegative. -/
lemma truncatedFunction_nonneg {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (n : ℕ) (s : S) :
    0 ≤ truncatedFunction f n s := by
  by_cases hs : s ∈ truncSet f n
  · simpa [truncatedFunction, Set.indicator_of_mem hs] using hf s
  · simp [truncatedFunction, Set.indicator_of_notMem hs]

/-- The truncated functions of a nonnegative function increase pointwise with the truncation level.
-/
lemma monotone_truncatedFunction {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) : Monotone (truncatedFunction f) := by
  intro m n hmn s
  by_cases hs : s ∈ truncSet f m
  · have hsn : s ∈ truncSet f n := monotone_truncSet f hmn hs
    simp [truncatedFunction, Set.indicator_of_mem hs, Set.indicator_of_mem hsn]
  · simp only [truncatedFunction, Set.indicator_of_notMem hs]
    exact Set.indicator_nonneg (fun s _ ↦ hf s) s

/-- The truncated functions converge pointwise to the original function. -/
lemma tendsto_truncatedFunction {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (f : S → ℝ) (s : S) :
    Tendsto (fun n ↦ truncatedFunction f n s) atTop (𝓝 (f s)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_truncSet f s] with n hn
  simp [truncatedFunction, Set.indicator_of_mem hn]

private lemma lintegral_min_lt_top_of_isTightMeasureSet_nonneg {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f F : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hF : Measurable F)
    (hF0 : ∀ s, 0 ≤ F s) (hFle : ∀ s, |F s| ≤ |f s|)
    (ht : IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ ↦ 0) f P)) :
    ∫⁻ s, ENNReal.ofReal (min (F s) 1) ∂μ < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ ↦ by simp⟩
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hξ.measurable measurable_const hξb h0b] at ht
  obtain ⟨M, hM⟩ := ht (ENNReal.ofReal (1 / 4)) (by simp)
  by_contra hfin
  have htotal : (∫⁻ s, ENNReal.ofReal (min (F s) 1) ∂μ) = ∞ := top_unique (le_of_not_gt hfin)
  let N : ℝ := max M 0
  let t : ℝ := (4 * (N + 1))⁻¹
  let C : ℝ≥0∞ := ENNReal.ofReal (16 / t)
  let g : ℕ → S → ℝ := truncatedFunction F
  let B : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ s, ENNReal.ofReal (min (g n s) 1) ∂μ
  let A : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ s, ENNReal.oneSubExpNeg (ENNReal.ofReal (t * g n s)) ∂μ
  have hN0 : 0 ≤ N := le_max_right _ _
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ N + 1 := by linarith
    nlinarith
  have hCtop : C < ∞ := ENNReal.ofReal_lt_top
  have hg0 (n : ℕ) (s : S) : 0 ≤ g n s := truncatedFunction_nonneg hF0 n s
  have hgm (n : ℕ) : Measurable (g n) := (isElementaryAbsLE_truncatedFunction hF n).measurable
  have hgf (n : ℕ) : IsElementaryAbsLE f (g n) := by
    have hg := isElementaryAbsLE_truncatedFunction hF n
    exact ⟨hg.measurable, hg.exists_abs_le, hg.isBounded_support,
      fun s ↦ (hg.abs_le_abs s).trans (hFle s)⟩
  have hBA (n : ℕ) : B n ≤ C * A n := by
    calc
      B n ≤ ∫⁻ s, ENNReal.ofReal (16 / t) *
          ENNReal.oneSubExpNeg (ENNReal.ofReal (t * g n s)) ∂μ := by
        apply lintegral_mono
        intro s
        exact min_ofReal_le_scaled_oneSubExpNeg (hg0 n s) ht0 ht1
      _ = C * A n := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hBm (n : ℕ) : Measurable (fun s ↦ ENNReal.ofReal (min (g n s) 1)) :=
    ENNReal.measurable_ofReal.comp ((hgm n).min measurable_const)
  have hBmono : Monotone (fun n ↦ fun s ↦ ENNReal.ofReal (min (g n s) 1)) := by
    intro m n hmn s
    exact ENNReal.ofReal_le_ofReal (min_le_min (monotone_truncatedFunction hF0 hmn s) le_rfl)
  have hBsup (s : S) : (⨆ n, ENNReal.ofReal (min (g n s) 1)) =
      ENNReal.ofReal (min (F s) 1) := by
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (min (g n s) 1)) atTop
        (𝓝 (ENNReal.ofReal (min (F s) 1))) := by
      apply ENNReal.tendsto_ofReal
      exact (tendsto_truncatedFunction F s).min tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun m n hmn ↦ hBmono hmn s)) hlim
  have hSup : (⨆ n, B n) = ∞ := by
    rw [← lintegral_iSup hBm hBmono]
    simp_rw [hBsup]
    exact htotal
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show C < ⨆ n, B n by rw [hSup]; exact hCtop)
  have hAn : 1 < A n := by
    by_contra hnot
    have hAle : A n ≤ 1 := le_of_not_gt hnot
    have hBle : B n ≤ C := (hBA n).trans (by simpa using mul_le_mul_of_nonneg_left hAle (bot_le : (0 : ℝ≥0∞) ≤ C))
    exact (not_le_of_gt hn) hBle
  have hscaledm (n : ℕ) : Measurable (fun s ↦ ENNReal.ofReal (t * g n s)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hgm n))
  have hupper (n : ℕ) : ENNReal.oneSubExpNeg (A n) ≤ ENNReal.ofReal (1 / 2) := by
    let X : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s, ENNReal.ofReal (t * g n s) ∂ξ ω
    let E : Set Ω := {ω | N < |elementaryIntegral ξ (fun _ ↦ 0) (g n) ω|}
    have hXm : Measurable X := (Measure.measurable_lintegral (hscaledm n)).comp hξ.measurable
    have hIm := (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b (hgf n)).1
    have hEset : NullMeasurableSet E P := by
      change NullMeasurableSet ((fun ω ↦ |elementaryIntegral ξ (fun _ ↦ 0) (g n) ω|) ⁻¹'
        Set.Ioi N) P
      simpa only [Real.norm_eq_abs] using hIm.norm.nullMeasurable measurableSet_Ioi
    have htailN : P E ≤ ENNReal.ofReal (1 / 4) := by
      calc
        P E ≤ P {ω | M < |elementaryIntegral ξ (fun _ ↦ 0) (g n) ω|} := by
          apply measure_mono
          intro ω hω
          exact (le_max_left M 0).trans_lt hω
        _ ≤ _ := hM (g n) (hgf n)
    have houtside : ∀ᵐ ω ∂P, ω ∉ E → X ω ≤ ENNReal.ofReal (t * N) := by
      have hi := (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b (hgf n)).2
      filter_upwards [hi] with ω hω
      intro hωE
      let Y : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (g n s) ∂ξ ω
      have hY : Y < ∞ := (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (hg0 n))).1 hω.1.hasFiniteIntegral
      have hreal : Y.toReal ≤ N := by
        rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hg0 n))
          (hgm n).aestronglyMeasurable]
        have hpos : 0 ≤ ∫ s, g n s ∂ξ ω := integral_nonneg (hg0 n)
        have hle : |elementaryIntegral ξ (fun _ ↦ 0) (g n) ω| ≤ N := le_of_not_gt hωE
        simpa [elementaryIntegral, abs_of_nonneg hpos] using hle
      have hXeq : X ω = ENNReal.ofReal t * Y := by
        change (∫⁻ s, ENNReal.ofReal (t * g n s) ∂ξ ω) =
          ENNReal.ofReal t * ∫⁻ s, ENNReal.ofReal (g n s) ∂ξ ω
        simp_rw [ENNReal.ofReal_mul ht0.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hXeq, ENNReal.ofReal_mul ht0.le]
      exact mul_le_mul_of_nonneg_left ((ENNReal.le_ofReal_iff_toReal_le hY.ne hN0).2 hreal) bot_le
    have hE := lintegral_oneSubExpNeg_le_of_tail_set hXm hEset (mul_nonneg ht0.le hN0)
      houtside htailN
    have hlap := lintegral_oneSubExpNeg_poisson hξ (hscaledm n)
    have htN : t * N ≤ 1 / 4 := by
      dsimp [t]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (N + 1))]
      nlinarith
    have hsmall : ENNReal.ofReal (1 - Real.exp (-(t * N))) ≤ ENNReal.ofReal (1 / 4) :=
      ENNReal.ofReal_le_ofReal ((one_sub_exp_neg_le_min.trans (min_le_left _ _)).trans htN)
    rw [hlap] at hE
    calc
      _ ≤ ENNReal.ofReal (1 - Real.exp (-(t * N))) + ENNReal.ofReal (1 / 4) := hE
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hsmall le_rfl
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
        norm_num
  have hnum : ENNReal.ofReal (1 / 2) < ENNReal.oneSubExpNeg 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, oneSubExpNeg_ofReal zero_le_one]
    apply ENNReal.ofReal_lt_ofReal_iff'.2
    have he := Real.exp_neg_one_lt_d9
    constructor
    · norm_num at he ⊢
      linarith
    · norm_num at he ⊢
  exact (not_lt_of_ge (hupper n)) (hnum.trans_le (oneSubExpNeg_mono hAn.le))

private lemma lintegral_min_abs_lt_top_of_isTightMeasureSet {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hf : Measurable f) (ht : IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ ↦ 0) f P)) :
    ∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ < ∞ := by
  have hp : (∫⁻ s, ENNReal.ofReal (min (max (f s) 0) 1) ∂μ) < ∞ :=
    lintegral_min_lt_top_of_isTightMeasureSet_nonneg hξ (hf.max measurable_const)
      (fun s ↦ le_max_right _ _) (fun s ↦ by
        by_cases hs : 0 ≤ f s
        · simp [max_eq_left hs, abs_of_nonneg hs]
        · simp [max_eq_right (le_of_not_ge hs)]) ht
  have hn : (∫⁻ s, ENNReal.ofReal (min (max (-f s) 0) 1) ∂μ) < ∞ :=
    lintegral_min_lt_top_of_isTightMeasureSet_nonneg hξ (hf.neg.max measurable_const)
      (fun s ↦ le_max_right _ _) (fun s ↦ by
        by_cases hs : f s ≤ 0
        · simp [max_eq_left (neg_nonneg.mpr hs), abs_of_nonpos hs]
        · simp [max_eq_right (neg_nonpos.mpr (le_of_not_ge hs))]) ht
  have heq (s : S) : min |f s| 1 = min (max (f s) 0) 1 + min (max (-f s) 0) 1 := by
    by_cases hs : 0 ≤ f s
    · simp [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), abs_of_nonneg hs]
    · have hs' : f s ≤ 0 := le_of_not_ge hs
      simp [max_eq_right hs', max_eq_left (neg_nonneg.mpr hs'), abs_of_nonpos hs']
  have hadd : (∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ) =
      (∫⁻ s, ENNReal.ofReal (min (max (f s) 0) 1) ∂μ) +
        ∫⁻ s, ENNReal.ofReal (min (max (-f s) 0) 1) ∂μ := by
    simp_rw [heq, ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ min (max (f _) 0) 1)
      (by positivity : (0 : ℝ) ≤ min (max (-f _) 0) 1)]
    exact lintegral_add_left (ENNReal.measurable_ofReal.comp ((hf.max measurable_const).min
      measurable_const)) _
  rw [hadd]
  exact ENNReal.add_lt_top.2 ⟨hp, hn⟩

private lemma exists_poisson_iff_lintegral_min_abs {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hf : Measurable f) :
    ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔
      ∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  constructor
  · rintro ⟨Z, hZ⟩
    exact lintegral_min_abs_lt_top_of_isTightMeasureSet hξ hf
      (isTightMeasureSet_of_hasIntegralInProbability hξ.measurable measurable_const
        (ae_isBoundedlyFinite_of_isPoissonProcess hξ) (by
          filter_upwards [] with ω
          exact ⟨fun B _ ↦ by simp⟩) hZ)
  · intro h
    exact ⟨fun ω ↦ ∫ s, f s ∂ξ ω, hasIntegralInProbability_of_ae_integrable hξ hf
      ((ae_integrable_iff_lintegral_min_abs_lt_top hξ hf).2 h)⟩

/-- [kallenberg2021], Proposition 15.20 (i): existence of a Poisson integral is equivalent to
finiteness of the truncated intensity and to tightness of the elementary integral laws. -/
theorem existsIntegralInProbability_poisson_iff {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔ ∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔
        IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ ↦ 0) f P)) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  refine ⟨exists_poisson_iff_lintegral_min_abs hξ hf, ?_⟩
  constructor
  · rintro ⟨Z, hZ⟩
    exact isTightMeasureSet_of_hasIntegralInProbability hξ.measurable measurable_const
      (ae_isBoundedlyFinite_of_isPoissonProcess hξ) (by
        filter_upwards [] with ω
        exact ⟨fun B _ ↦ by simp⟩) hZ
  · exact fun ht ↦ (exists_poisson_iff_lintegral_min_abs hξ hf).2
      (lintegral_min_abs_lt_top_of_isTightMeasureSet hξ hf ht)

/-- Check of `HasIntegralInProbability`: a Poisson integral exists exactly when the integrand is
almost surely integrable, and every such integral is almost surely the usual integral. -/
theorem existsIntegralInProbability_poisson_iff_ae_integrable {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hf : Measurable f) :
    (ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔ ∀ᵐ ω ∂P, Integrable f (ξ ω)) ∧
      ∀ Z : Ω → ℝ, HasIntegralInProbability ξ (fun _ ↦ 0) f Z P →
        ∀ᵐ ω ∂P, Z ω = ∫ s, f s ∂ξ ω := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have he : ExistsIntegralInProbability ξ (fun _ ↦ 0) f P ↔ ∀ᵐ ω ∂P, Integrable f (ξ ω) :=
    (exists_poisson_iff_lintegral_min_abs hξ hf).trans
      (ae_integrable_iff_lintegral_min_abs_lt_top hξ hf).symm
  refine ⟨he, fun Z hZ ↦ ?_⟩
  have hint : ∀ᵐ ω ∂P, Integrable f (ξ ω) := he.1 ⟨Z, hZ⟩
  exact ae_eq_of_hasIntegralInProbability hZ (hasIntegralInProbability_of_ae_integrable hξ hf hint)

/-- Check of `HasIntegralInProbability` for a nonnegative integrand: the integral is characterized
almost surely by nonnegativity and the corresponding Lebesgue integral. -/
theorem hasIntegralInProbability_poisson_iff_lintegral {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ≥0}
    (hf : Measurable f) (Z : Ω → ℝ) :
    HasIntegralInProbability ξ (fun _ ↦ 0) (fun s ↦ (f s : ℝ)) Z P ↔
      ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ ENNReal.ofReal (Z ω) = ∫⁻ s, f s ∂ξ ω := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hfR : Measurable (fun s ↦ (f s : ℝ)) := hf.coe_nnreal_real
  constructor
  · intro hZ
    have hi : ∀ᵐ ω ∂P, Integrable (fun s ↦ (f s : ℝ)) (ξ ω) :=
      (existsIntegralInProbability_poisson_iff_ae_integrable hξ hfR).1.1 ⟨Z, hZ⟩
    have heq := (existsIntegralInProbability_poisson_iff_ae_integrable hξ hfR).2 Z hZ
    filter_upwards [hi, heq] with ω hω heqω
    rw [heqω]
    refine ⟨integral_nonneg (fun s ↦ (f s).2), ?_⟩
    simpa using ofReal_integral_eq_lintegral_ofReal hω
      (Filter.Eventually.of_forall fun s ↦ (f s).2)
  · intro hZ
    have hi : ∀ᵐ ω ∂P, Integrable (fun s ↦ (f s : ℝ)) (ξ ω) := by
      filter_upwards [hZ] with ω hω
      refine ⟨hfR.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun s ↦ (f s).2)).2 ?_⟩
      have heq : (∫⁻ s, ENNReal.ofReal (f s : ℝ) ∂ξ ω) = ENNReal.ofReal (Z ω) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using hω.2.symm
      exact lt_of_eq_of_lt heq ENNReal.ofReal_lt_top
    let W : Ω → ℝ := fun ω ↦ ∫ s, (f s : ℝ) ∂ξ ω
    have hW : HasIntegralInProbability ξ (fun _ ↦ 0) (fun s ↦ (f s : ℝ)) W P :=
      hasIntegralInProbability_of_ae_integrable hξ hfR hi
    have hZW : Z =ᵐ[P] W := by
      filter_upwards [hZ, hi] with ω hω hiω
      have hof : ENNReal.ofReal (Z ω) = ENNReal.ofReal (W ω) := by
        rw [hω.2]
        simpa [W] using (ofReal_integral_eq_lintegral_ofReal hiω
          (Filter.Eventually.of_forall fun s ↦ (f s).2)).symm
      have ht := congrArg ENNReal.toReal hof
      have hW0 : 0 ≤ W ω := integral_nonneg (fun s ↦ (f s).2)
      rw [ENNReal.toReal_ofReal hω.1, ENNReal.toReal_ofReal hW0] at ht
      exact ht
    refine ⟨hW.measurable_integrand, hW.aemeasurable.congr hZW.symm, fun u hu ↦ ?_⟩
    exact (hW.tendstoInMeasure u hu).congr_right hZW.symm

end Kallenberg.Internal.PointProcesses
