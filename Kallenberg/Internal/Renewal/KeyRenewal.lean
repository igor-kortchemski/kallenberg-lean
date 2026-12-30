/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.RiemannIntegrability
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.Internal.Renewal.RenewalEquation
public import Kallenberg.Internal.Renewal.StationaryOccupation
public import Kallenberg.Internal.Renewal.InfiniteMean
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Auxiliary results ([kallenberg2021], 12.24 (ii))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### From 12.21 (ii) to the convergence of the renewal measure -/

/-- A non-arithmetic probability law is not the Dirac mass at `0`. -/
private lemma isNonArithmetic_ne_dirac_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hna : μ.IsNonArithmetic) : μ ≠ Measure.dirac 0 := by
  intro h
  have h1 := (Kallenberg.Internal.Renewal.isNonArithmetic_iff μ).mp hna 0
  subst h
  apply h1
  have hz : (AddSubgroup.zmultiples (0 : ℝ) : Set ℝ) = {0} := by
    ext x
    simp
  rw [hz]
  simp

/-- The negative part of the mean of a law supported on `[0, ∞)` vanishes. -/
private lemma lintegral_ofReal_neg_eq_zero_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∫⁻ x, ENNReal.ofReal (-x) ∂μ = 0 := by
  refine (lintegral_eq_zero_iff (f := fun x : ℝ => ENNReal.ofReal (-x))
    (ENNReal.measurable_ofReal.comp continuous_neg.measurable)).2 ?_
  filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ] with x hx
  simpa using hx

/-- For a law supported on `[0, ∞)`, the extended mean is the lower Lebesgue integral of the
identity. -/
private lemma extMean_eq_coe_lintegral_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    μ.extMean = ((∫⁻ x, ENNReal.ofReal x ∂μ : ℝ≥0∞) : EReal) := by
  rw [Measure.extMean, lintegral_ofReal_neg_eq_zero_of_Iio_zero hμ]
  simp

/-- A probability law on `[0, ∞)` different from `δ₀` has positive mean. -/
private lemma lintegral_pos_of_Iio_zero_of_ne_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0) :
    0 < ∫⁻ x, ENNReal.ofReal x ∂μ := by
  rw [lintegral_pos_iff_support (f := fun x : ℝ => ENNReal.ofReal x) ENNReal.measurable_ofReal]
  convert measure_Ioi_pos_of_ne_dirac_zero hμ hne using 2
  ext x
  simp

/-- [kallenberg2021], Theorem 12.21 (ii), for a walk started at `0` with step law `μ`, gives the
vague convergence of the future of the renewal measure. -/
private theorem tendstoVaguely_renewalMeasure_of_occupationIntensity
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsRandomWalkFrom X μ (Measure.dirac 0) P) (hμ : μ (Set.Iio 0) = 0)
    (hna : μ.IsNonArithmetic)
    (hii : Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal)) :
    Measure.TendstoVaguely (fun t : ℝ ↦ μ.renewalMeasure.futureFrom t) atTop
      ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal) := by
  have : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  have hocc : occupationIntensity X P = μ.renewalMeasure := by
    rw [occupationIntensity_eq_conv_renewalMeasure hX, Measure.dirac_conv]
    simp
  have hmax : (max μ.extMean⁻¹ 0).toENNReal = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ := by
    rw [extMean_eq_coe_lintegral_of_Iio_zero hμ]
    exact toENNReal_max_inv_coe_ennreal
      (lintegral_pos_of_Iio_zero_of_ne_dirac hμ (isNonArithmetic_ne_dirac_zero hna)).ne'
  rwa [hocc, hmax] at hii

/-! ### Regular step functions and Lebesgue measure -/

/-- The absolute value of a regular step function is a regular step function. -/
private lemma abs_regularStep {h : ℝ≥0} (a : ℕ → ℝ) (t : ℝ≥0) :
    |regularStep h a t| = regularStep h (fun j => |a j|) t := by
  simp [regularStep]

/-- If the absolute value of a regular step function has finite Lebesgue integral, its coefficients
are summable. -/
private lemma summable_coeff_of_lintegral_abs_regularStep_lt_top {h : ℝ≥0} (hh : 0 < h)
    (a : ℕ → ℝ)
    (hint : ∫⁻ t : ℝ≥0, ENNReal.ofReal |regularStep h a t| ∂lebesgueNNReal < ∞) :
    Summable (fun j => |a j|) := by
  have hlin : ∫⁻ t : ℝ≥0, ENNReal.ofReal (regularStep h (fun j => |a j|) t) ∂lebesgueNNReal < ∞ := by
    convert hint using 2
    ext t
    simp [abs_regularStep]
  rw [lintegral_regularStep hh (fun j => |a j|), ENNReal.tsum_mul_right] at hlin
  have hh0 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hh.ne'
  have hsum_top : (∑' j : ℕ, ENNReal.ofReal |a j|) ≠ ∞ := by
    rcases (ENNReal.mul_lt_top_iff.mp hlin) with ⟨h1, _⟩ | h1 | h1
    · exact h1.ne
    · rw [h1]
      exact ENNReal.zero_ne_top
    · exact (hh0 h1).elim
  let f : ℕ → ℝ≥0 := fun j => ⟨|a j|, abs_nonneg _⟩
  have hf : Summable f := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hcoe : (fun j => (f j : ℝ≥0∞)) = fun j => ENNReal.ofReal |a j| := by
      funext j
      rw [ENNReal.coe_nnreal_eq]
      rfl
    rw [hcoe]
    exact hsum_top
  have hreal : Summable (fun j => (f j : ℝ)) := NNReal.summable_coe.mpr hf
  convert hreal using 1
  funext j
  rfl

/-! ### Uniform bounds on translates of the renewal measure -/

/-- The renewal measure of a law on `[0, ∞)` other than `δ₀` is uniformly bounded on intervals of
fixed length. -/
private lemma exists_uniform_bound_renewalMeasure_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0) (h : ℝ≥0) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (a : ℝ) (d : ℝ≥0), d ≤ h →
      μ.renewalMeasure (Set.Ioc a (a + (d : ℝ))) ≤ C := by
  obtain ⟨Ω, m, P, X, hP, _, hX⟩ := exists_isRandomWalkFrom μ (Measure.dirac 0)
  have : IsProbabilityMeasure P := hP
  let Y : ℕ → Ω → ℝ := fun n ω => X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hocc : occupationIntensity Y P = μ.renewalMeasure := by
    have hY0 : IsRandomWalkFrom Y μ (Measure.dirac 0) P := by
      refine ⟨hasLaw_dirac_of_ae_eq hY.zero_ae, ?_, ?_, ?_⟩
      · simpa [Y] using hY
      · simpa [Y] using hX.hasLaw_step
      · simpa [Y] using (indepFun_const_left (0 : ℝ) fun ω n => Y n ω)
    have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
    rw [occupationIntensity_eq_conv_renewalMeasure hY0, Measure.dirac_zero_conv]
  let V := μ.renewalMeasure
  let Cset : Set ℝ := Set.Icc (-(h : ℝ)) (h : ℝ)
  have hCmeas : MeasurableSet Cset := measurableSet_Icc
  have hCbdd : Bornology.IsBounded Cset := Metric.isBounded_Icc _ _
  have hCfin : V Cset < ∞ :=
    (renewalMeasure_isBoundedlyFinite hμ hne).2.measure_lt_top_of_isBounded hCbdd
  refine ⟨V Cset, hCfin, fun a d hd => ?_⟩
  have hmeas : MeasurableSet (Set.Ioc a (a + (d : ℝ))) := measurableSet_Ioc
  have hle : V (Set.Ioc a (a + (d : ℝ))) ≤ V Cset := by
    dsimp only [V]
    rw [← hocc]
    refine occupationIntensity_le_of_sub_mem hY hmeas hCmeas ?_
    intro x hx y hy
    simp only [Set.mem_Ioc, Cset, Set.mem_Icc] at hx hy ⊢
    have hd' : (d : ℝ) ≤ (h : ℝ) := NNReal.coe_le_coe.mpr hd
    have habs : |y - x| ≤ (d : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h1 := (abs_le.mp habs).1
    have h2 := (abs_le.mp habs).2
    constructor <;> linarith
  exact hle

/-! ### Test functions for intervals on `[0, ∞)` -/

/-- For `2 d ≤ h`, we have `d ≤ h - d`. -/
private lemma nnreal_le_sub_of_two_mul_le {d h : ℝ≥0} (h2 : 2 * d ≤ h) : d ≤ h - d := by
  rw [← NNReal.coe_le_coe]
  have h2R : 2 * (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast h2
  have hdh : d ≤ h := by
    rw [← NNReal.coe_le_coe]
    linarith [d.coe_nonneg]
  rw [NNReal.coe_sub hdh]
  linarith

/-- For `2 d ≤ h`, we have `(h - d) - d = h - 2 d`. -/
private lemma nnreal_sub_sub_eq_sub_two_mul {d h : ℝ≥0} (h2 : 2 * d ≤ h) :
    (h - d) - d = h - 2 * d := by
  apply NNReal.coe_injective
  have h2R : 2 * (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast h2
  have hdh : d ≤ h := by
    rw [← NNReal.coe_le_coe]
    linarith [d.coe_nonneg]
  have hsub1 : d ≤ h - d := nnreal_le_sub_of_two_mul_le h2
  have hsub2 : 2 * d ≤ h := h2
  rw [NNReal.coe_sub hsub1, NNReal.coe_sub hdh, NNReal.coe_sub hsub2]
  push_cast
  linarith [d.coe_nonneg]

/-- A continuous compactly supported test function equal to `1` on `[d, h - d]` and vanishing
outside `(0, h)`. -/
private lemma exists_lower_test_function {h d : ℝ≥0} (hd : 0 < d) (h2 : 2 * d ≤ h) :
    ∃ φ : ℝ≥0 → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → x ∈ Set.Ioo 0 h) ∧
      (∀ x ∈ Set.Icc d (h - d), φ x = 1) := by
  have h2R : 2 * (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast h2
  have hdh : d ≤ h := by
    rw [← NNReal.coe_le_coe]
    linarith [d.coe_nonneg]
  have hle : d ≤ h - d := nnreal_le_sub_of_two_mul_le h2
  have hsub_lt : h - d < h := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub hdh]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hs : IsCompact (Set.Icc d (h - d)) := isCompact_Icc
  have ht : IsClosed (Set.Ioo (0 : ℝ≥0) h)ᶜ := isOpen_Ioo.isClosed_compl
  have hdisj : Disjoint (Set.Icc d (h - d)) (Set.Ioo (0 : ℝ≥0) h)ᶜ := by
    rw [Set.disjoint_compl_right_iff_subset]
    intro x hx
    have hx' := Set.mem_Icc.mp hx
    have hx0 : (0 : ℝ≥0) < x := lt_of_lt_of_le hd hx'.1
    have hxh : x < h := lt_of_le_of_lt hx'.2 hsub_lt
    exact ⟨hx0, hxh⟩
  obtain ⟨φ, hφ1, hφ0, hφc, hφr⟩ := exists_continuous_one_zero_of_isCompact hs ht hdisj
  refine ⟨φ, φ.continuous, hφc, fun x => (hφr x).1, fun x => (hφr x).2, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    exact hx (hφ0 hnot)
  · intro x hx
    exact hφ1 hx

/-- A continuous compactly supported test function equal to `1` on `[0, h]` and vanishing on
`[h + d, ∞)`. -/
private lemma exists_upper_test_function {h d : ℝ≥0} (hd : 0 < d) :
    ∃ ψ : ℝ≥0 → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x, ψ x ≤ 1) ∧ (∀ x ∈ Set.Icc 0 h, ψ x = 1) ∧
      (∀ x, h + d ≤ x → ψ x = 0) := by
  have hs : IsCompact (Set.Icc (0 : ℝ≥0) h) := isCompact_Icc
  have ht : IsClosed (Set.Ici (h + d : ℝ≥0)) := isClosed_Ici
  have hdisj : Disjoint (Set.Icc (0 : ℝ≥0) h) (Set.Ici (h + d : ℝ≥0)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : x ≤ h := (Set.mem_Icc.mp hx1).2
    have h2 : h + d ≤ x := hx2
    have hlt : h < h + d := lt_add_of_pos_right h hd
    exact (not_lt_of_ge h1) (hlt.trans_le h2)
  obtain ⟨ψ, hψ1, hψ0, hψc, hψr⟩ := exists_continuous_one_zero_of_isCompact hs ht hdisj
  refine ⟨ψ, ψ.continuous, hψc, fun x => (hψr x).1, fun x => (hψr x).2, ?_, ?_⟩
  · intro x hx
    exact hψ1 hx
  · intro x hx
    exact hψ0 hx

/-- A nonnegative test function bounded by one and supported in `(0, h)` has integral at most the
mass of `(0, h]`. -/
private lemma lintegral_le_measure_Ioc_zero_of_test {ρ : Measure ℝ≥0} {φ : ℝ≥0 → ℝ} {h : ℝ≥0}
    (hφ1 : ∀ x, φ x ≤ 1)
    (hφsupp : ∀ x, φ x ≠ 0 → x ∈ Set.Ioo 0 h) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂ρ ≤ ρ (Set.Ioc 0 h) := by
  have hmono : ∫⁻ x, ENNReal.ofReal (φ x) ∂ρ ≤
      ∫⁻ x, (Set.Ioc (0 : ℝ≥0) h).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.Ioc (0 : ℝ≥0) h
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hφ1 x)
    · rw [Set.indicator_of_notMem hx]
      by_cases hφx : φ x = 0
      · rw [hφx]
        simp
      · exfalso
        have hx' := hφsupp x hφx
        exact hx ⟨hx'.1, le_of_lt hx'.2⟩
  simpa [lintegral_indicator_one measurableSet_Ioc] using hmono

/-- A test function equal to one on `[a, b]` has integral at least the measure of `[a, b]`. -/
private lemma measure_Icc_le_lintegral_of_test {ρ : Measure ℝ≥0} {φ : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hφ1 : ∀ x ∈ Set.Icc a b, φ x = 1) :
    ρ (Set.Icc a b) ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂ρ := by
  have hmono : ∫⁻ x, (Set.Icc a b).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ ≤
      ∫⁻ x, ENNReal.ofReal (φ x) ∂ρ := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx, hφ1 x hx]
      simp
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  simpa [lintegral_indicator_one measurableSet_Icc] using hmono

/-- A nonnegative test function bounded by one and vanishing after `b` has integral at most the mass
of `[0, b]`. -/
private lemma lintegral_le_measure_Icc_zero_of_test {ρ : Measure ℝ≥0} {ψ : ℝ≥0 → ℝ} {b : ℝ≥0}
    (hψ1 : ∀ x, ψ x ≤ 1) (hψsupp : ∀ x, b ≤ x → ψ x = 0) :
    ∫⁻ x, ENNReal.ofReal (ψ x) ∂ρ ≤ ρ (Set.Icc 0 b) := by
  have hmono : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ρ ≤
      ∫⁻ x, (Set.Icc (0 : ℝ≥0) b).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.Icc (0 : ℝ≥0) b
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hψ1 x)
    · rw [Set.indicator_of_notMem hx]
      have hxb : b ≤ x := by
        by_contra hnot
        exact hx ⟨zero_le, le_of_lt (lt_of_not_ge hnot)⟩
      rw [hψsupp x hxb]
      simp
  simpa [lintegral_indicator_one measurableSet_Icc] using hmono

/-- Multiplying a finite `ℝ≥0∞` number by `ofReal r` is `ofReal (c.toReal * r)`. -/
private lemma mul_ennreal_eq_ofReal_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (r : ℝ) :
    c * ENNReal.ofReal r = ENNReal.ofReal (c.toReal * r) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- For `0 < h`, the mass of `(0, h]` under the future from `s` of the renewal measure tends to
`(∫ x dμ)⁻¹` times `h`, as `s → ∞`. -/
private lemma tendsto_futureFrom_Ioc_zero_toReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    (hV : Measure.TendstoVaguely (fun t : ℝ ↦ μ.renewalMeasure.futureFrom t) atTop
      ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal))
    {h : ℝ≥0} (hh : 0 < h) :
    Tendsto (fun s : ℝ ↦ ((μ.renewalMeasure.futureFrom s) (Set.Ioc 0 h)).toReal) atTop
      (𝓝 (((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹).toReal * (h : ℝ))) := by
  let V := μ.renewalMeasure
  let c : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹
  have hMpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ := lintegral_pos_of_Iio_zero_of_ne_dirac hμ hne
  have hc_ne : c ≠ ∞ := ENNReal.inv_ne_top.mpr hMpos.ne'
  have hch_ne : c * (h : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top hc_ne ENNReal.coe_ne_top
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hc_nonneg : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  obtain ⟨C, hCfin, hCbound⟩ := exists_uniform_bound_renewalMeasure_Ioc hμ hne h
  have hfin_all : ∀ s : ℝ, (V.futureFrom s) (Set.Ioc 0 h) ≠ ∞ := by
    intro s
    have heq : (V.futureFrom s) (Set.Ioc 0 h) = V (Set.Ioc s (s + (h : ℝ))) := by
      rw [(futureFrom_apply V s (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := h))).1]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx1 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.1
        have hx2 : (x : ℝ) ≤ (h : ℝ) := by exact_mod_cast hx.2
        exact ⟨by linarith, by linarith⟩
      · intro hy
        refine ⟨⟨y - s, ?_⟩, ?_, ?_⟩
        · have h0 : (0 : ℝ) < y - s := by linarith [hy.1]
          exact_mod_cast h0.le
        · constructor
          · have : (0 : ℝ) < y - s := by linarith [hy.1]
            exact_mod_cast this
          · exact_mod_cast (show y - s ≤ (h : ℝ) by linarith [hy.2])
        · change (y - s) + s = y
          ring
    rw [heq]
    exact ne_of_lt (lt_of_le_of_lt (hCbound s h le_rfl) hCfin)
  have hENN : Tendsto (fun s : ℝ => (V.futureFrom s) (Set.Ioc 0 h)) atTop
      (𝓝 (c * (h : ℝ≥0∞))) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      have hch_lt : c * (h : ℝ≥0∞) < ∞ := lt_top_iff_ne_top.mpr hch_ne
      have hy_ne : y ≠ ∞ := ne_top_of_lt (hy.trans hch_lt)
      have hreal_lt : y.toReal < c.toReal * (h : ℝ) := by
        have h1 := (ENNReal.toReal_lt_toReal hy_ne hch_ne).mpr hy
        rwa [ENNReal.toReal_mul, show (h : ℝ≥0∞).toReal = (h : ℝ) by simp] at h1
      have hgap : 0 < c.toReal * (h : ℝ) - y.toReal := sub_pos.mpr hreal_lt
      let εd : ℝ := min ((h : ℝ) / 4) ((c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1)))
      have hεd_pos : 0 < εd := lt_min (by positivity) (div_pos hgap (by positivity))
      let d : ℝ≥0 := ⟨εd, hεd_pos.le⟩
      have hd : 0 < d := hεd_pos
      have hd_le : (d : ℝ) ≤ (h : ℝ) / 4 := by
        change εd ≤ (h : ℝ) / 4
        exact min_le_left _ _
      have h2 : 2 * d ≤ h := by
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      have hd_le_gap : (d : ℝ) ≤ (c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1)) := by
        change εd ≤ (c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1))
        exact min_le_right _ _
      have hc_lt_one : c.toReal / (c.toReal + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hgap4_pos : 0 < (c.toReal * (h : ℝ) - y.toReal) / 4 := by positivity
      have hmul : c.toReal * (d : ℝ) ≤
          c.toReal * ((c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1))) :=
        mul_le_mul_of_nonneg_left hd_le_gap hc_nonneg
      have hfrac : c.toReal * ((c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1)))
          < (c.toReal * (h : ℝ) - y.toReal) / 4 := by
        calc c.toReal * ((c.toReal * (h : ℝ) - y.toReal) / (4 * (c.toReal + 1)))
            = (c.toReal / (c.toReal + 1)) * ((c.toReal * (h : ℝ) - y.toReal) / 4) := by
                field_simp
          _ < 1 * ((c.toReal * (h : ℝ) - y.toReal) / 4) :=
                mul_lt_mul_of_pos_right hc_lt_one hgap4_pos
          _ = (c.toReal * (h : ℝ) - y.toReal) / 4 := one_mul _
      have hgap_lt : y.toReal < c.toReal * ((h : ℝ) - 2 * (d : ℝ)) := by
        have hcd_lt : c.toReal * (d : ℝ) < (c.toReal * (h : ℝ) - y.toReal) / 4 :=
          lt_of_le_of_lt hmul hfrac
        linarith
      obtain ⟨φ, hφ_cont, hφc, hφ0, hφ_le1, hφ_supp, hφ_one⟩ :=
        exists_lower_test_function hd h2
      have hIφ_ge : ENNReal.ofReal ((h : ℝ) - 2 * (d : ℝ)) ≤
          ∫⁻ x, ENNReal.ofReal (φ x) ∂lebesgueNNReal := by
        have h1 := measure_Icc_le_lintegral_of_test (ρ := lebesgueNNReal) (a := d) (b := h - d) hφ_one
        rw [lebesgueNNReal_apply_Icc] at h1
        have hsub : ((h - d) - d : ℝ≥0) = h - 2 * d := nnreal_sub_sub_eq_sub_two_mul h2
        have hcoe : (((h - d) - d : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((h : ℝ) - 2 * (d : ℝ)) := by
          rw [ENNReal.coe_nnreal_eq, hsub, NNReal.coe_sub h2]
          congr 1
        rwa [hcoe] at h1
      have hylt : y < c * ENNReal.ofReal ((h : ℝ) - 2 * (d : ℝ)) := by
        have hrhs_pos : 0 < c.toReal * ((h : ℝ) - 2 * (d : ℝ)) := by
          exact lt_of_le_of_lt y.toReal_nonneg hgap_lt
        rw [mul_ennreal_eq_ofReal_mul hc_ne ((h : ℝ) - 2 * (d : ℝ)), ← ENNReal.ofReal_toReal hy_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hgap_lt
      have hy_lt_lim : y < c * ∫⁻ x, ENNReal.ofReal (φ x) ∂lebesgueNNReal := by
        refine lt_of_lt_of_le hylt ?_
        gcongr
      have hconvφ := hV φ hφ_cont hφc hφ0
      rw [lintegral_smul_measure] at hconvφ
      simp only [smul_eq_mul] at hconvφ
      filter_upwards [hconvφ.eventually (Ioi_mem_nhds hy_lt_lim)] with s hs
      exact lt_of_lt_of_le hs (lintegral_le_measure_Ioc_zero_of_test hφ_le1 hφ_supp)
    · intro y hy
      by_cases hy_top : y = ∞
      · rw [hy_top]
        filter_upwards [] with s
        exact lt_top_iff_ne_top.mpr (hfin_all s)
      · have hreal_gt : c.toReal * (h : ℝ) < y.toReal := by
          have h1 := (ENNReal.toReal_lt_toReal hch_ne hy_top).mpr hy
          rwa [ENNReal.toReal_mul, show (h : ℝ≥0∞).toReal = (h : ℝ) by simp] at h1
        have hgap : 0 < y.toReal - c.toReal * (h : ℝ) := sub_pos.mpr hreal_gt
        let εd : ℝ := (y.toReal - c.toReal * (h : ℝ)) / (4 * (c.toReal + 1))
        have hεd_pos : 0 < εd := div_pos hgap (by positivity)
        let d : ℝ≥0 := ⟨εd, hεd_pos.le⟩
        have hd : 0 < d := hεd_pos
        have hd_le_gap : (d : ℝ) ≤ (y.toReal - c.toReal * (h : ℝ)) / (4 * (c.toReal + 1)) := by
          change εd ≤ _
          exact le_rfl
        have hc_lt_one : c.toReal / (c.toReal + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have hgap4_pos : 0 < (y.toReal - c.toReal * (h : ℝ)) / 4 := by positivity
        have hmul : c.toReal * (d : ℝ) ≤
            c.toReal * ((y.toReal - c.toReal * (h : ℝ)) / (4 * (c.toReal + 1))) :=
          mul_le_mul_of_nonneg_left hd_le_gap hc_nonneg
        have hfrac : c.toReal * ((y.toReal - c.toReal * (h : ℝ)) / (4 * (c.toReal + 1)))
            < (y.toReal - c.toReal * (h : ℝ)) / 4 := by
          calc c.toReal * ((y.toReal - c.toReal * (h : ℝ)) / (4 * (c.toReal + 1)))
              = (c.toReal / (c.toReal + 1)) * ((y.toReal - c.toReal * (h : ℝ)) / 4) := by
                  field_simp
            _ < 1 * ((y.toReal - c.toReal * (h : ℝ)) / 4) :=
                  mul_lt_mul_of_pos_right hc_lt_one hgap4_pos
            _ = (y.toReal - c.toReal * (h : ℝ)) / 4 := one_mul _
        have hgap_gt : c.toReal * ((h : ℝ) + (d : ℝ)) < y.toReal := by
          have hcd_lt : c.toReal * (d : ℝ) < (y.toReal - c.toReal * (h : ℝ)) / 4 :=
            lt_of_le_of_lt hmul hfrac
          linarith
        obtain ⟨ψ, hψ_cont, hψc, hψ0, hψ_le1, hψ_one, hψ_zero⟩ := exists_upper_test_function hd
        have hIψ_le : ∫⁻ x, ENNReal.ofReal (ψ x) ∂lebesgueNNReal ≤
            ENNReal.ofReal ((h : ℝ) + (d : ℝ)) := by
          have h1 := lintegral_le_measure_Icc_zero_of_test (ρ := lebesgueNNReal) hψ_le1 hψ_zero
          rw [lebesgueNNReal_apply_Icc] at h1
          have h2 : (((h + d : ℝ≥0) - 0 : ℝ≥0) : ℝ≥0∞) =
              ENNReal.ofReal ((h : ℝ) + (d : ℝ)) := by
            rw [ENNReal.coe_nnreal_eq]
            congr 1
            simp [NNReal.coe_add]
          rwa [h2] at h1
        have hlim_lt : c * ∫⁻ x, ENNReal.ofReal (ψ x) ∂lebesgueNNReal < y := by
          calc c * ∫⁻ x, ENNReal.ofReal (ψ x) ∂lebesgueNNReal
              ≤ c * ENNReal.ofReal ((h : ℝ) + (d : ℝ)) := by
                gcongr
            _ = ENNReal.ofReal (c.toReal * ((h : ℝ) + (d : ℝ))) :=
                mul_ennreal_eq_ofReal_mul hc_ne ((h : ℝ) + (d : ℝ))
            _ < ENNReal.ofReal y.toReal := by
                have hpos : 0 < y.toReal := by
                  have h0 : 0 ≤ c.toReal * ((h : ℝ) + (d : ℝ)) :=
                    mul_nonneg hc_nonneg (by positivity)
                  linarith
                exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgap_gt
            _ = y := ENNReal.ofReal_toReal hy_top
        have hconvψ := hV ψ hψ_cont hψc hψ0
        rw [lintegral_smul_measure] at hconvψ
        simp only [smul_eq_mul] at hconvψ
        filter_upwards [hconvψ.eventually (Iio_mem_nhds hlim_lt)] with s hs
        exact lt_of_le_of_lt
          (le_trans (measure_mono Set.Ioc_subset_Icc_self)
            (measure_Icc_le_lintegral_of_test hψ_one)) hs
  have htoReal := (ENNReal.tendsto_toReal_iff hfin_all hch_ne).mpr hENN
  rwa [ENNReal.toReal_mul, show (h : ℝ≥0∞).toReal = (h : ℝ) by simp] at htoReal

/-- The Lebesgue integral of a regular step function with summable absolute coefficients. -/
private lemma integral_regularStep_of_summable {h : ℝ≥0} (hh : 0 < h) {a : ℕ → ℝ}
    (ha : Summable fun j => |a j|) :
    ∫ t : ℝ≥0, regularStep h a t ∂lebesgueNNReal = (h : ℝ) * ∑' j, a j := by
  let s : ℕ → Set ℝ≥0 := fun j => Set.Ico ((j : ℝ≥0) * h) (((j : ℝ≥0) * h) + h)
  let F : ℕ → ℝ≥0 → ℝ := fun j t => a j * (s j).indicator 1 t
  have hsm : ∀ j, MeasurableSet (s j) := fun j => measurableSet_Ico
  have hcell : ∀ j, ((s j : Set ℝ≥0) = Set.Ico ((j : ℝ≥0) * h) (((j : ℝ≥0) * h) + h)) :=
    fun j => rfl
  have hcell_meas (j : ℕ) : lebesgueNNReal (s j) = (h : ℝ≥0∞) := by
    rw [lebesgueNNReal_apply_Ico]
    simp
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) lebesgueNNReal := fun j => by
    have hm : Measurable (F j) := measurable_const.mul (measurable_const.indicator (hsm j))
    exact hm.aestronglyMeasurable
  have hF_int : ∀ j, Integrable (F j) lebesgueNNReal := by
    intro j
    refine ⟨hF_meas j, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : (fun t : ℝ≥0 => ENNReal.ofReal ‖F j t‖) ≤
        fun t : ℝ≥0 => ENNReal.ofReal |a j| * (s j).indicator 1 t := by
      intro t
      change ENNReal.ofReal ‖F j t‖ ≤
        ENNReal.ofReal |a j| * (s j).indicator 1 t
      by_cases ht : t ∈ s j
      · rw [Set.indicator_of_mem ht]
        have hnorm : ‖F j t‖ = |a j| := by
          simp [F, ht, Real.norm_eq_abs]
        rw [hnorm]
        simp
      · rw [Set.indicator_of_notMem ht]
        have hzero : F j t = 0 := by simp [F, ht]
        simp [hzero]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    have hind_meas : Measurable fun t : ℝ≥0 =>
        (s j).indicator (1 : ℝ≥0 → ℝ≥0∞) t :=
      measurable_const.indicator (hsm j)
    rw [lintegral_const_mul _ hind_meas, lintegral_indicator_one (hsm j), hcell_meas j]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  have hF_norm (j : ℕ) : ∫ t : ℝ≥0, ‖F j t‖ ∂lebesgueNNReal = |a j| * (h : ℝ) := by
    have hnorm : ∀ t : ℝ≥0, ‖F j t‖ = |a j| * (s j).indicator 1 t := by
      intro t
      by_cases ht : t ∈ s j <;> simp [F, ht, Real.norm_eq_abs]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_indicator_one (hsm j), measureReal_def, hcell_meas j]
    simp
  have hF_val (j : ℕ) : ∫ t : ℝ≥0, F j t ∂lebesgueNNReal = a j * (h : ℝ) := by
    simp only [F]
    rw [integral_const_mul, integral_indicator_one (hsm j), measureReal_def, hcell_meas j]
    simp
  have hsum_norm : Summable fun j => ∫ t : ℝ≥0, ‖F j t‖ ∂lebesgueNNReal := by
    simp_rw [hF_norm]
    exact ha.mul_right (h : ℝ)
  have htsum_eq := integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpoint : ∀ t : ℝ≥0, (∑' j, F j t) = regularStep h a t := by
    intro t
    rw [regularStep_eq_tsum hh a t]
    refine tsum_congr fun j => ?_
    have hmem_iff : t / h ∈ Set.Ico (j : ℝ≥0) (j + 1) ↔ ⌊t / h⌋₊ = j := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t / h)]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
    by_cases ht : t ∈ s j
    · have ht' : t / h ∈ Set.Ico (j : ℝ≥0) (j + 1) :=
        hmem_iff.mpr ((regularStep_mem_cell_iff hh j t).1 ht)
      simp [F, ht, ht']
    · have ht' : t / h ∉ Set.Ico (j : ℝ≥0) (j + 1) :=
        fun h' => ht ((regularStep_mem_cell_iff hh j t).2 (hmem_iff.mp h'))
      simp [F, ht, ht']
  calc ∫ t : ℝ≥0, regularStep h a t ∂lebesgueNNReal
      = ∫ t : ℝ≥0, (∑' j, F j t) ∂lebesgueNNReal := by
          simp_rw [hpoint]
    _ = ∑' j, ∫ t : ℝ≥0, F j t ∂lebesgueNNReal := htsum_eq.symm
    _ = ∑' j, a j * (h : ℝ) := tsum_congr hF_val
    _ = (∑' j, a j) * (h : ℝ) := tsum_mul_right
    _ = (h : ℝ) * ∑' j, a j := mul_comm _ _

/-- An integrable regular step function has summable absolute coefficients. -/
private lemma summable_coeff_of_integrable_regularStep {h : ℝ≥0} (hh : 0 < h) {a : ℕ → ℝ}
    (hint : Integrable (regularStep h a) lebesgueNNReal) :
    Summable fun j => |a j| := by
  refine summable_coeff_of_lintegral_abs_regularStep_lt_top hh a ?_
  have h1 := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h1
  simpa [Real.norm_eq_abs] using h1

/-! ### The renewal integral of a regular step function -/

/-- The set of integration times `s ∈ [0, t]` for which `t - s` lies in `[j h, (j + 1) h)`. -/
private def intervalCell (h t : ℝ≥0) (j : ℕ) : Set ℝ :=
  Set.Ioc ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) ((t : ℝ) - (j : ℝ) * (h : ℝ)) ∩
    Set.Icc 0 (t : ℝ)

/-- The cells are Borel. -/
private lemma measurableSet_intervalCell (h t : ℝ≥0) (j : ℕ) :
    MeasurableSet (intervalCell h t j) :=
  measurableSet_Ioc.inter measurableSet_Icc

/-- The cells are contained in `[0, t]`. -/
private lemma intervalCell_subset_Icc (h t : ℝ≥0) (j : ℕ) :
    intervalCell h t j ⊆ Set.Icc 0 (t : ℝ) :=
  Set.inter_subset_right

/-- Above the floor of `t / h`, the cells are empty. -/
private lemma intervalCell_empty_of_floor_lt {h : ℝ≥0} (hh : 0 < h) {t : ℝ≥0} {j : ℕ}
    (hj : ⌊t / h⌋₊ < j) : intervalCell h t j = ∅ := by
  ext s
  simp only [intervalCell, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hj_gt : (t : ℝ) < (j : ℝ) * (h : ℝ) := by
    have hlt : ((t / h : ℝ≥0) : ℝ) < (⌊t / h⌋₊ : ℝ) + 1 := by
      exact_mod_cast Nat.lt_floor_add_one (t / h)
    have hltR : (t : ℝ) < ((⌊t / h⌋₊ : ℝ) + 1) * (h : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hlt hhR
      have hdiv : ((t / h : ℝ≥0) : ℝ) * (h : ℝ) = (t : ℝ) := by
        rw [NNReal.coe_div]
        field_simp
      rwa [hdiv] at hmul
    have hj_le : ((⌊t / h⌋₊ : ℝ) + 1) ≤ (j : ℝ) := by
      have := Nat.succ_le_of_lt hj
      exact_mod_cast this
    exact lt_of_lt_of_le hltR (mul_le_mul_of_nonneg_right hj_le hhR.le)
  have hj_le_t : (j : ℝ) * (h : ℝ) ≤ (t : ℝ) - s := by linarith
  linarith

/-- The pointwise decomposition of a regular step function into the cells. -/
private lemma regularStep_eq_sum_intervalCell {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ)
    (t : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)) :
    regularStep h a (t - s.toNNReal) =
      ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1), a j * (intervalCell h t j).indicator 1 s := by
  let u : ℝ≥0 := t - s.toNNReal
  let j0 : ℕ := ⌊u / h⌋₊
  have hsu : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
  have hst : s.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, hsu]
    exact hs.2
  have hu_coe : (u : ℝ) = (t : ℝ) - s := by
    simp [u, NNReal.coe_sub hst, hsu]
  have hu_le : u ≤ t := tsub_le_self
  have hj0_le : j0 ≤ ⌊t / h⌋₊ := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right hu_le hh.le
  have hle_u : (j0 : ℝ≥0) * h ≤ u := by
    have h := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ u / h)
    exact (le_div_iff₀ hh).mp h
  have hlt_u : u < ((j0 : ℝ≥0) + 1) * h := by
    have h := Nat.lt_floor_add_one (u / h)
    exact (div_lt_iff₀ hh).mp h
  have hleR : (j0 : ℝ) * (h : ℝ) ≤ (t : ℝ) - s := by
    rw [← hu_coe]
    exact_mod_cast hle_u
  have hltR : (t : ℝ) - s < ((j0 : ℝ) + 1) * (h : ℝ) := by
    rw [← hu_coe]
    exact_mod_cast hlt_u
  have hsE : s ∈ intervalCell h t j0 := by
    simp only [intervalCell, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hs.1, hs.2⟩
    · linarith
    · linarith
  have hfloor_eq : ∀ j : ℕ, s ∈ intervalCell h t j → j0 = j := by
    intro j hj
    simp only [intervalCell, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc] at hj
    have hle_u' : (j : ℝ≥0) * h ≤ u := by
      rw [← NNReal.coe_le_coe, hu_coe]
      push_cast
      linarith [hj.1.2]
    have hlt_u' : u < ((j : ℝ≥0) + 1) * h := by
      rw [← NNReal.coe_lt_coe, hu_coe]
      push_cast
      linarith [hj.1.1]
    have hfloor : ⌊u / h⌋₊ = j := by
      rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ u / h)]
      exact ⟨(le_div_iff₀ hh).mpr hle_u', (div_lt_iff₀ hh).mpr hlt_u'⟩
    exact hfloor
  have hsum : ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1),
      a j * (intervalCell h t j).indicator 1 s = a j0 := by
    rw [Finset.sum_eq_single j0]
    · rw [Set.indicator_of_mem hsE]
      simp
    · intro j _ hne
      have hnot : s ∉ intervalCell h t j := fun hmem => hne (hfloor_eq j hmem).symm
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj0_le))
  simpa [regularStep, j0] using hsum.symm

/-- The renewal integral of a regular step function is a finite sum over the cells. -/
private lemma halfLineConv_regularStep_eq_sum {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ)
    {V : Measure ℝ} (t : ℝ≥0) (hVfin : V (Set.Icc 0 (t : ℝ)) < ∞) :
    halfLineConv (regularStep h a) V t =
      ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1), a j * (V (intervalCell h t j)).toReal := by
  let ρ : Measure ℝ := V.restrict (Set.Icc 0 (t : ℝ))
  have : IsFiniteMeasure ρ := by
    constructor
    rw [show ρ univ = V (Set.Icc 0 (t : ℝ)) by
      rw [show ρ = V.restrict (Set.Icc 0 (t : ℝ)) from rfl, Measure.restrict_apply_univ]]
    exact hVfin
  have hF_int : ∀ j : ℕ, Integrable (fun s : ℝ => a j * (intervalCell h t j).indicator 1 s) ρ := by
    intro j
    have hm : Measurable (fun s : ℝ => a j * (intervalCell h t j).indicator 1 s) :=
      measurable_const.mul (measurable_const.indicator (measurableSet_intervalCell h t j))
    refine Integrable.of_bound hm.aestronglyMeasurable |a j| ?_
    filter_upwards [] with s
    by_cases hs : s ∈ intervalCell h t j
    · rw [Set.indicator_of_mem hs]
      simp [Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hs]
      simp
  have hterm : ∀ j : ℕ,
      ∫ s, a j * (intervalCell h t j).indicator 1 s ∂ρ =
        a j * (V (intervalCell h t j)).toReal := by
    intro j
    rw [integral_const_mul]
    congr 1
    rw [integral_indicator_one (measurableSet_intervalCell h t j), measureReal_def]
    have hEmeas : MeasurableSet (intervalCell h t j) := measurableSet_intervalCell h t j
    have hsub : intervalCell h t j ⊆ Set.Icc 0 (t : ℝ) := intervalCell_subset_Icc h t j
    have hρE : ρ (intervalCell h t j) = V (intervalCell h t j) := by
      rw [Measure.restrict_apply hEmeas, Set.inter_eq_left.mpr hsub]
    rw [hρE]
  have hpoint : ∀ᵐ s ∂ρ, regularStep h a (t - s.toNNReal) =
      ∑ j ∈ Finset.range (⌊t / h⌋₊ + 1), a j * (intervalCell h t j).indicator 1 s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact regularStep_eq_sum_intervalCell hh a t hs
  change ∫ s, regularStep h a (t - s.toNNReal) ∂ρ = _
  rw [integral_congr_ae hpoint, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => hterm j
  · intro j _
    exact hF_int j

/-- The renewal integral of a regular step function is an infinite sum over the cells. -/
private lemma halfLineConv_regularStep_eq_tsum {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ)
    {V : Measure ℝ} (t : ℝ≥0) (hVfin : V (Set.Icc 0 (t : ℝ)) < ∞) :
    halfLineConv (regularStep h a) V t =
      ∑' j : ℕ, a j * (V (intervalCell h t j)).toReal := by
  rw [halfLineConv_regularStep_eq_sum hh a t hVfin]
  refine (tsum_eq_sum (s := Finset.range (⌊t / h⌋₊ + 1)) ?_).symm
  intro j hj
  have hj' : ⌊t / h⌋₊ < j := by
    have : ¬ j < ⌊t / h⌋₊ + 1 := by
      simpa [Finset.mem_range] using hj
    omega
  rw [intervalCell_empty_of_floor_lt hh hj']
  simp

/-- The future from `s₀` of the interval `(0, h]` is the translate `(s₀, s₀ + h]`. -/
private lemma futureFrom_Ioc_zero_eq {V : Measure ℝ} (s0 : ℝ) {h : ℝ≥0} :
    (V.futureFrom s0) (Set.Ioc 0 h) = V (Set.Ioc s0 (s0 + (h : ℝ))) := by
  rw [(futureFrom_apply V s0 (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := h))).1]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.1
    have hx2 : (x : ℝ) ≤ (h : ℝ) := by exact_mod_cast hx.2
    exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨⟨y - s0, ?_⟩, ?_, ?_⟩
    · have h0 : (0 : ℝ) < y - s0 := by linarith [hy.1]
      exact_mod_cast h0.le
    · constructor
      · have h0 : (0 : ℝ) < y - s0 := by linarith [hy.1]
        exact_mod_cast h0
      · exact_mod_cast (show y - s0 ≤ (h : ℝ) by linarith [hy.2])
    · change (y - s0) + s0 = y
      ring

/-- If `t` is at least `(j + 1) h`, the `(j + 1)`-st cell is the interval
`(t - (j + 1) h, t - j h]`. -/
private lemma intervalCell_eq_Ioc_of_le {h t : ℝ≥0} {j : ℕ}
    (ht : ((j : ℝ) + 1) * (h : ℝ) ≤ (t : ℝ)) :
    intervalCell h t j =
      Set.Ioc ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ))
        (((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) + (h : ℝ)) := by
  ext s
  have hright : (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ) + (h : ℝ) =
      (t : ℝ) - (j : ℝ) * (h : ℝ) := by ring
  constructor
  · intro hs
    have h1 : (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ) < s := hs.1.1
    have h2 : s ≤ (t : ℝ) - (j : ℝ) * (h : ℝ) := hs.1.2
    refine ⟨h1, ?_⟩
    rw [hright]
    exact h2
  · intro hs
    have hleft : (0 : ℝ) ≤ (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ) := by linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) * (h : ℝ) := mul_nonneg (Nat.cast_nonneg j) h.coe_nonneg
    have hs2' : s ≤ (t : ℝ) - (j : ℝ) * (h : ℝ) := by
      have := hs.2
      rw [hright] at this
      exact this
    have hs1 : (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ) < s := hs.1
    refine ⟨⟨hs1, hs2'⟩, le_trans hleft hs1.le, by linarith⟩

/-- For a summable regular step function, its renewal integral converges to `(∫ x dμ)⁻¹` times its
Lebesgue integral. -/
private lemma tendsto_halfLineConv_regularStep_of_summable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    (hV : Measure.TendstoVaguely (fun t : ℝ ↦ μ.renewalMeasure.futureFrom t) atTop
      ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal))
    {h : ℝ≥0} (hh : 0 < h) {a : ℕ → ℝ} (ha : Summable fun j => |a j|) :
    Tendsto (fun t : ℝ≥0 ↦ halfLineConv (regularStep h a) μ.renewalMeasure t) atTop
      (𝓝 (((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹).toReal *
        ∫ u : ℝ≥0, regularStep h a u ∂lebesgueNNReal)) := by
  let V := μ.renewalMeasure
  let c : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹
  have hconv := tendsto_futureFrom_Ioc_zero_toReal hμ hne hV hh
  obtain ⟨C, hCfin, hCbound⟩ := exists_uniform_bound_renewalMeasure_Ioc hμ hne h
  have hVfin : ∀ t : ℝ≥0, V (Set.Icc 0 (t : ℝ)) < ∞ := by
    intro t
    have hbdd : Bornology.IsBounded (Set.Icc (0 : ℝ) (t : ℝ)) := Metric.isBounded_Icc _ _
    exact (renewalMeasure_isBoundedlyFinite hμ hne).2.measure_lt_top_of_isBounded hbdd
  have hconv_at (j : ℕ) :
      Tendsto (fun t : ℝ≥0 => a j * (V (intervalCell h t j)).toReal) atTop
        (𝓝 (a j * (c.toReal * (h : ℝ)))) := by
    have hsub_top : Tendsto (fun t : ℝ≥0 => (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro R
      let T : ℝ≥0 := ⟨max (R + ((j : ℝ) + 1) * (h : ℝ)) 0, le_max_right _ _⟩
      filter_upwards [eventually_ge_atTop T] with t ht
      have htR : (T : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
      have hT : R + ((j : ℝ) + 1) * (h : ℝ) ≤ (T : ℝ) := le_max_left _ _
      linarith
    have hcomp := hconv.comp hsub_top
    have heq : (fun t : ℝ≥0 => a j * ((V.futureFrom ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)))
            (Set.Ioc 0 h)).toReal)
        =ᶠ[atTop] fun t : ℝ≥0 => a j * (V (intervalCell h t j)).toReal := by
      filter_upwards [hsub_top.eventually (eventually_ge_atTop 0)] with t ht
      have ht' : ((j : ℝ) + 1) * (h : ℝ) ≤ (t : ℝ) := by linarith
      rw [intervalCell_eq_Ioc_of_le ht', futureFrom_Ioc_zero_eq (V := V)
        ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) (h := h)]
    exact Tendsto.congr' heq (hcomp.const_mul (a j))
  have hbound : ∀ t : ℝ≥0, ∀ j : ℕ,
      ‖a j * (V (intervalCell h t j)).toReal‖ ≤ |a j| * C.toReal := by
    intro t j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (a j))
    have hsub : intervalCell h t j ⊆
        Set.Ioc ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ))
          (((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) + (h : ℝ)) := by
      intro s hs
      refine ⟨hs.1.1, ?_⟩
      rw [show (t : ℝ) - ((j : ℝ) + 1) * (h : ℝ) + (h : ℝ) =
        (t : ℝ) - (j : ℝ) * (h : ℝ) by ring]
      exact hs.1.2
    have hle : V (intervalCell h t j) ≤
        V (Set.Ioc ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ))
          (((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) + (h : ℝ))) := measure_mono hsub
    have hleC := hCbound ((t : ℝ) - ((j : ℝ) + 1) * (h : ℝ)) h le_rfl
    exact ENNReal.toReal_mono hCfin.ne (hle.trans hleC)
  have hsum_bound : Summable fun j => |a j| * C.toReal := ha.mul_right C.toReal
  have hT := tendsto_tsum_of_dominated_convergence (f := fun (t : ℝ≥0) (j : ℕ) =>
      a j * (V (intervalCell h t j)).toReal)
    (g := fun j => a j * (c.toReal * (h : ℝ))) (bound := fun j => |a j| * C.toReal)
    hsum_bound hconv_at (Eventually.of_forall hbound)
  have hlim_eq : (∑' j, a j * (c.toReal * (h : ℝ))) =
      c.toReal * ∫ u : ℝ≥0, regularStep h a u ∂lebesgueNNReal := by
    rw [tsum_mul_right, integral_regularStep_of_summable hh ha]
    ring
  rw [← hlim_eq]
  refine Tendsto.congr' (Eventually.of_forall fun t => ?_) hT
  exact (halfLineConv_regularStep_eq_tsum hh a t (hVfin t)).symm

/-- A regular step function is measurable. -/
private lemma measurable_regularStep (h : ℝ≥0) (a : ℕ → ℝ) : Measurable (regularStep h a) := by
  unfold regularStep
  have hdiv : Measurable fun t : ℝ≥0 => t / h := measurable_id.div_const h
  exact (Measurable.of_discrete (f := a)).comp (Nat.measurable_floor.comp hdiv)

/-- An integrable regular step function is bounded. -/
private lemma exists_bound_of_integrable_regularStep {h : ℝ≥0} (hh : 0 < h) {a : ℕ → ℝ}
    (hint : Integrable (regularStep h a) lebesgueNNReal) :
    ∃ C, ∀ t, |regularStep h a t| ≤ C := by
  have hlin : ∫⁻ t : ℝ≥0, ENNReal.ofReal |regularStep h a t| ∂lebesgueNNReal < ∞ := by
    have h1 := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h1
    simpa [Real.norm_eq_abs] using h1
  obtain ⟨C, hC⟩ := exists_bound_of_lintegral_abs_regularStep_lt_top hh a hlin
  refine ⟨C, fun t => ?_⟩
  simp only [regularStep]
  exact hC ⌊t / h⌋₊

/-- A measurable function whose difference from an integrable function has finite lower integral is
integrable. -/
private lemma integrable_of_abs_sub_lintegral_lt_top {f g : ℝ≥0 → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f lebesgueNNReal) (hg_meas : Measurable g)
    (hgap : ∫⁻ t, ENNReal.ofReal |g t - f t| ∂lebesgueNNReal < ∞) :
    Integrable g lebesgueNNReal := by
  have hf_lin : ∫⁻ t, ENNReal.ofReal |f t| ∂lebesgueNNReal < ∞ := by
    have h := hf_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h
    simpa [Real.norm_eq_abs] using h
  have hf_meas_enn : Measurable fun t : ℝ≥0 => ENNReal.ofReal |f t| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf_meas)
  have hle : ∀ t : ℝ≥0, ENNReal.ofReal |g t| ≤
      ENNReal.ofReal |f t| + ENNReal.ofReal |g t - f t| := by
    intro t
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := abs_add_le (f t) (g t - f t)
    have heq : f t + (g t - f t) = g t := by ring
    rwa [heq] at this
  have hmono := lintegral_mono (μ := lebesgueNNReal) hle
  rw [lintegral_add_left hf_meas_enn _] at hmono
  have hfin : ∫⁻ t, ENNReal.ofReal |g t| ∂lebesgueNNReal < ∞ :=
    lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨hf_lin, hgap⟩)
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa [Real.norm_eq_abs] using hfin

/-- The composed integrand of a half-line convolution is integrable on `[0, t]` when the renewal
measure is boundedly finite there. -/
private lemma integrableOn_halfLineConv_comp {F : ℝ≥0 → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bdd : ∀ u, |F u| ≤ C) (V : Measure ℝ) (t : ℝ≥0)
    (hVfin : V (Set.Icc 0 (t : ℝ)) < ∞) :
    IntegrableOn (fun s : ℝ => F (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) V := by
  have : IsFiniteMeasure (V.restrict (Set.Icc 0 (t : ℝ))) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hVfin
  have hm : Measurable (fun s : ℝ => F (t - s.toNNReal)) :=
    hF_meas.comp (measurable_const.sub measurable_real_toNNReal)
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [] with s
  exact hF_bdd (t - s.toNNReal)

/-- Monotonicity of the half-line convolution in its function argument. -/
private lemma halfLineConv_le_of_le {F G : ℝ≥0 → ℝ} (hFG : ∀ u, F u ≤ G u)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bdd : ∃ C, ∀ u, |F u| ≤ C) (hG_bdd : ∃ C, ∀ u, |G u| ≤ C)
    (V : Measure ℝ) (t : ℝ≥0) (hVfin : V (Set.Icc 0 (t : ℝ)) < ∞) :
    halfLineConv F V t ≤ halfLineConv G V t := by
  rcases hF_bdd with ⟨CF, hCF⟩
  rcases hG_bdd with ⟨CG, hCG⟩
  rw [halfLineConv, halfLineConv]
  exact setIntegral_mono
    (integrableOn_halfLineConv_comp hF_meas hCF V t hVfin)
    (integrableOn_halfLineConv_comp hG_meas hCG V t hVfin)
    (fun s => hFG (t - s.toNNReal))

/-- [kallenberg2021], Theorem 12.24 (ii), assuming the vague convergence of the future of the
renewal measure from [kallenberg2021], Theorem 12.21 (ii). -/
private theorem tendsto_halfLineConv_renewalMeasure_of_tendstoVaguely
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ≥0 → ℝ}
    (hμ : μ (Set.Iio 0) = 0) (hna : μ.IsNonArithmetic)
    (hf : IsDirectlyRiemannIntegrable f)
    (hV : Measure.TendstoVaguely (fun t : ℝ ↦ μ.renewalMeasure.futureFrom t) atTop
      ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal)) :
    Tendsto (halfLineConv f μ.renewalMeasure) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal * ∫ t, f t ∂lebesgueNNReal)) := by
  rcases hf.exists_step with ⟨lo, up, hlo_step, hup_step, hbound, hlim⟩
  have hne : μ ≠ Measure.dirac 0 := isNonArithmetic_ne_dirac_zero hna
  let V := μ.renewalMeasure
  let c : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹
  have hVbf : V.IsBoundedlyFinite := (renewalMeasure_isBoundedlyFinite hμ hne).2
  have hVfin : ∀ t : ℝ≥0, V (Set.Icc 0 (t : ℝ)) < ∞ := fun t =>
    hVbf.measure_lt_top_of_isBounded (Metric.isBounded_Icc _ _)
  obtain ⟨Cf, hCf⟩ := IsDirectlyRiemannIntegrable_exists_bound hf
  have hlo_meas : ∀ n, Measurable (lo n) := by
    intro n
    rcases hlo_step n with ⟨h, _, a, heq⟩
    rw [heq]
    exact measurable_regularStep h a
  have hup_meas : ∀ n, Measurable (up n) := by
    intro n
    rcases hup_step n with ⟨h, _, a, heq⟩
    rw [heq]
    exact measurable_regularStep h a
  have hev : ∀ᶠ n in atTop, ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal < ∞ :=
    hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlo_int : ∀ n, N ≤ n → Integrable (lo n) lebesgueNNReal := by
    intro n hn
    have hgap : ∫⁻ t : ℝ≥0, ENNReal.ofReal |lo n t - f t| ∂lebesgueNNReal < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun t => ?_) (hN n hn)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonpos (sub_nonpos.mpr (hbound n t).1)]
      have := (hbound n t).2
      linarith
    exact integrable_of_abs_sub_lintegral_lt_top hf.measurable hf.integrable (hlo_meas n) hgap
  have hup_int : ∀ n, N ≤ n → Integrable (up n) lebesgueNNReal := by
    intro n hn
    have hgap : ∫⁻ t : ℝ≥0, ENNReal.ofReal |up n t - f t| ∂lebesgueNNReal < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun t => ?_) (hN n hn)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (sub_nonneg.mpr (hbound n t).2)]
      have := (hbound n t).1
      linarith
    exact integrable_of_abs_sub_lintegral_lt_top hf.measurable hf.integrable (hup_meas n) hgap
  have hgap_real : Tendsto (fun n : ℕ => ∫ x : ℝ≥0, (up n x - lo n x) ∂lebesgueNNReal)
      atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n : ℕ =>
        (∫⁻ x : ℝ≥0, ENNReal.ofReal (up n x - lo n x) ∂lebesgueNNReal).toReal)
        atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      simpa only [Function.comp_def, ENNReal.toReal_zero] using this
    refine Tendsto.congr' ?_ htoReal
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnonneg : ∀ x : ℝ≥0, 0 ≤ up n x - lo n x := fun x => by
      have h1 := (hbound n x).1
      have h2 := (hbound n x).2
      linarith
    have hint : Integrable (fun x : ℝ≥0 => up n x - lo n x) lebesgueNNReal :=
      (hup_int n hn).sub (hlo_int n hn)
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
    rw [← heq]
    exact ENNReal.toReal_ofReal (integral_nonneg hnonneg)
  have hdiff_conv : Tendsto (fun n : ℕ =>
      (∫ x : ℝ≥0, up n x ∂lebesgueNNReal) - (∫ x : ℝ≥0, lo n x ∂lebesgueNNReal))
      atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ hgap_real
    filter_upwards [eventually_ge_atTop N] with n hn
    exact integral_sub (hup_int n hn) (hlo_int n hn)
  let L : ℝ := ∫ x : ℝ≥0, f x ∂lebesgueNNReal
  have hL_sub_A : Tendsto (fun n : ℕ => L - ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_conv ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal ≤ L :=
        integral_mono (hlo_int n hn) hf.integrable (fun x => (hbound n x).1)
      linarith
    · filter_upwards [eventually_ge_atTop N] with n hn
      have h2 : L ≤ ∫ x : ℝ≥0, up n x ∂lebesgueNNReal :=
        integral_mono hf.integrable (hup_int n hn) (fun x => (hbound n x).2)
      linarith
  have hlo_lim : Tendsto (fun n : ℕ => ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal) atTop (𝓝 L) := by
    have := (tendsto_const_nhds (x := L)).sub hL_sub_A
    simpa [sub_sub_cancel] using this
  have hup_sub_L : Tendsto (fun n : ℕ =>
      (∫ x : ℝ≥0, up n x ∂lebesgueNNReal) - L) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_conv ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      have h2 : L ≤ ∫ x : ℝ≥0, up n x ∂lebesgueNNReal :=
        integral_mono hf.integrable (hup_int n hn) (fun x => (hbound n x).2)
      linarith
    · filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal ≤ L :=
        integral_mono (hlo_int n hn) hf.integrable (fun x => (hbound n x).1)
      linarith
  have hup_lim : Tendsto (fun n : ℕ => ∫ x : ℝ≥0, up n x ∂lebesgueNNReal) atTop (𝓝 L) := by
    have := hup_sub_L.add (tendsto_const_nhds (x := L))
    simpa using this
  have hlo_conv : ∀ n, N ≤ n → Tendsto (fun t : ℝ≥0 => halfLineConv (lo n) V t) atTop
      (𝓝 (c.toReal * ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal)) := by
    intro n hn
    rcases hlo_step n with ⟨h, hh, a, heq⟩
    have hint : Integrable (regularStep h a) lebesgueNNReal := by
      rw [← heq]
      exact hlo_int n hn
    have hsum : Summable fun j => |a j| := summable_coeff_of_integrable_regularStep hh hint
    have hconv := tendsto_halfLineConv_regularStep_of_summable hμ hne hV hh hsum
    have hconv' : Tendsto (fun t : ℝ≥0 => halfLineConv (regularStep h a) V t) atTop
        (𝓝 (c.toReal * ∫ u : ℝ≥0, regularStep h a u ∂lebesgueNNReal)) := by
      simpa [V, c] using hconv
    rw [← heq] at hconv'
    exact hconv'
  have hup_conv : ∀ n, N ≤ n → Tendsto (fun t : ℝ≥0 => halfLineConv (up n) V t) atTop
      (𝓝 (c.toReal * ∫ x : ℝ≥0, up n x ∂lebesgueNNReal)) := by
    intro n hn
    rcases hup_step n with ⟨h, hh, a, heq⟩
    have hint : Integrable (regularStep h a) lebesgueNNReal := by
      rw [← heq]
      exact hup_int n hn
    have hsum : Summable fun j => |a j| := summable_coeff_of_integrable_regularStep hh hint
    have hconv := tendsto_halfLineConv_regularStep_of_summable hμ hne hV hh hsum
    have hconv' : Tendsto (fun t : ℝ≥0 => halfLineConv (regularStep h a) V t) atTop
        (𝓝 (c.toReal * ∫ u : ℝ≥0, regularStep h a u ∂lebesgueNNReal)) := by
      simpa [V, c] using hconv
    rw [← heq] at hconv'
    exact hconv'
  have hlo_lim_c := hlo_lim.const_mul c.toReal
  have hup_lim_c := hup_lim.const_mul c.toReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  have hnear : ∀ᶠ n : ℕ in atTop,
      dist (c.toReal * ∫ x : ℝ≥0, lo n x ∂lebesgueNNReal) (c.toReal * L) < ε / 2 ∧
      dist (c.toReal * ∫ x : ℝ≥0, up n x ∂lebesgueNNReal) (c.toReal * L) < ε / 2 := by
    have h1 := hlo_lim_c.eventually (Metric.ball_mem_nhds _ hε2)
    have h2 := hup_lim_c.eventually (Metric.ball_mem_nhds _ hε2)
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨by simpa [Metric.mem_ball] using hn1, by simpa [Metric.mem_ball] using hn2⟩
  rw [Filter.eventually_atTop] at hnear
  obtain ⟨N1, hN1⟩ := hnear
  let n := max N N1
  have hnN : N ≤ n := le_max_left _ _
  have hnN1 : N1 ≤ n := le_max_right _ _
  have hclose := hN1 n hnN1
  have hlobdd : ∃ C, ∀ u, |lo n u| ≤ C := by
    rcases hlo_step n with ⟨h, hh, a, heq⟩
    have hint : Integrable (regularStep h a) lebesgueNNReal := by
      rw [← heq]
      exact hlo_int n hnN
    obtain ⟨C, hC⟩ := exists_bound_of_integrable_regularStep hh hint
    refine ⟨C, fun u => ?_⟩
    rw [heq]
    exact hC u
  have hubdd : ∃ C, ∀ u, |up n u| ≤ C := by
    rcases hup_step n with ⟨h, hh, a, heq⟩
    have hint : Integrable (regularStep h a) lebesgueNNReal := by
      rw [← heq]
      exact hup_int n hnN
    obtain ⟨C, hC⟩ := exists_bound_of_integrable_regularStep hh hint
    refine ⟨C, fun u => ?_⟩
    rw [heq]
    exact hC u
  have htlo := (hlo_conv n hnN).eventually (Metric.ball_mem_nhds _ hε2)
  have htup := (hup_conv n hnN).eventually (Metric.ball_mem_nhds _ hε2)
  filter_upwards [htlo, htup] with t htlo' htup'
  change dist (halfLineConv f V t) (c.toReal * L) < ε
  have htri : ∀ a b d : ℝ, dist a b < ε / 2 → dist b d < ε / 2 → |a - d| < ε := by
    intro a b d hab hbd
    rw [Real.dist_eq] at hab hbd
    rw [← Real.dist_eq]
    calc dist a d ≤ dist a b + dist b d := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hab hbd
      _ = ε := by ring
  have hlo_close : |halfLineConv (lo n) V t - c.toReal * L| < ε :=
    htri _ _ _ htlo' hclose.1
  have hup_close : |halfLineConv (up n) V t - c.toReal * L| < ε :=
    htri _ _ _ htup' hclose.2
  have hlo_le : halfLineConv (lo n) V t ≤ halfLineConv f V t :=
    halfLineConv_le_of_le (fun u => (hbound n u).1) (hlo_meas n) hf.measurable
      hlobdd ⟨Cf, hCf⟩ V t (hVfin t)
  have hf_le : halfLineConv f V t ≤ halfLineConv (up n) V t :=
    halfLineConv_le_of_le (fun u => (hbound n u).2) hf.measurable (hup_meas n)
      ⟨Cf, hCf⟩ hubdd V t (hVfin t)
  rw [Real.dist_eq]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have := (abs_lt.mp hlo_close).1
    linarith
  · have := (abs_lt.mp hup_close).2
    linarith

/-- [kallenberg2021], Theorem 12.24 (ii) (key renewal theorem): for a non-arithmetic law `μ` on
`[0, ∞)` with mean `m ∈ (0, ∞]` and a directly Riemann integrable `f`, the convolution of `f` with
the renewal measure tends to `m⁻¹ ∫ f`. -/
theorem tendsto_halfLineConv_renewalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ≥0 → ℝ}
    (hμ : μ (Set.Iio 0) = 0) (hna : μ.IsNonArithmetic) (hf : IsDirectlyRiemannIntegrable f) :
    Tendsto (halfLineConv f μ.renewalMeasure) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal * ∫ t, f t ∂lebesgueNNReal)) := by
  obtain ⟨Ω, _, P, X, _, -, hX⟩ := exists_isRandomWalkFrom.{0} μ (Measure.dirac (0 : ℝ))
  have hne : μ.extMean ≠ 0 := by
    rw [extMean_eq_coe_lintegral_of_Iio_zero hμ]
    exact_mod_cast (lintegral_pos_of_Iio_zero_of_ne_dirac hμ (isNonArithmetic_ne_dirac_zero hna)).ne'
  have hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞ :=
    Or.inr (by simp [lintegral_ofReal_neg_eq_zero_of_Iio_zero hμ])
  exact tendsto_halfLineConv_renewalMeasure_of_tendstoVaguely hμ hna hf
    (tendstoVaguely_renewalMeasure_of_occupationIntensity hX hμ hna
      (tendstoVaguely_occupationIntensity hX hna hmean hne))

end Kallenberg.Internal.Renewal
