/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.CentralLimitTheorem
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.LimitTheorems.ImportsAttraction

/-! # Local limits, weak laws, domains of attraction and vague convergence

[kallenberg2021], 6.11, 6.17 to 6.21.

All sums run over the indices `0, …, n - 1` in place of `1, …, n`. In 6.17, for `1 < p < 2`, the
theorem assumes mean zero; the reading without this assumption is written as a proposition with a
counterexample. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-- [kallenberg2021], Theorem 6.11: a non-lattice law gives mass less than one to every coset of
every proper closed additive subgroup. -/
def IsNonLattice {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (H : AddSubgroup (EuclideanSpace ℝ (Fin d))),
    IsClosed (H : Set (EuclideanSpace ℝ (Fin d))) → H ≠ ⊤ →
      ∀ a, μ {x | x - a ∈ H} < 1

/-- [kallenberg2021], Theorem 6.11: the one-coordinate smoothing factor is extended
 at its removable singularity by the value `h² / 2`. -/
noncomputable def stoneSmoothingFactor (h x : ℝ) : ℝ :=
  if x = 0 then h ^ 2 / 2 else (1 - Real.cos (h * x)) / x ^ 2

/-- [kallenberg2021], Theorem 6.11: the smoothing density is the normalized product
 of the continuously extended coordinate factors, used for `h > 0`. -/
noncomputable def stoneSmoothingDensity {d : ℕ} (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.pi * h) ^ (-(d : ℤ)) * ∏ i, stoneSmoothingFactor h (x i)

/-- [kallenberg2021], Theorem 6.11: convolution powers iterate Mathlib's additive
 convolution, starting with the Dirac mass at zero. -/
noncomputable def Measure.convPower {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (μ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n + 1 => (μ.convPower n).conv μ

end MeasureTheory

/-- [kallenberg2021], Theorem 6.11: for a non-lattice law with finite second moments, mean zero and
identity covariance, and for `h > 0`, the smoothed convolution densities approach the Gaussian ones
at rate `o(n^(-d/2))` in the supremum norm. -/
theorem Kallenberg.stone_local_limit {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hnonlat : IsNonLattice μ)
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((d : ℝ) / 2)) *
      ⨆ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
        |(∫ y, stoneSmoothingDensity h (x - y) ∂(μ.convPower n)) -
          ∏ i, gaussianPDFReal 0 (n : ℝ≥0) (x i)|) atTop (𝓝 0) := by
  have hprob : ∀ n, IsProbabilityMeasure (μ.convPower n) := by
    intro n
    induction n with
    | zero =>
      change IsProbabilityMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
      infer_instance
    | succ n ih =>
      change IsProbabilityMeasure ((μ.convPower n).conv μ)
      infer_instance
  have hchar : ∀ n t, charFun (μ.convPower n) t = charFun μ t ^ n := by
    intro n t
    induction n with
    | zero =>
      change charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) t = charFun μ t ^ 0
      simp [charFun_dirac]
    | succ n ih =>
      have := hprob n
      change charFun ((μ.convPower n).conv μ) t = charFun μ t ^ (n + 1)
      rw [charFun_conv, ih, pow_succ]
  exact Kallenberg.Internal.LimitTheorems.stone_local_limit_of_charFun μ hnonlat hmoment hmean hcov
    hh (stoneSmoothingFactor h) (fun _ ↦ rfl) (stoneSmoothingDensity h) (fun _ ↦ rfl)
    μ.convPower hprob hchar

/-- [kallenberg2021], Theorem 6.17: truncated means are integrable for every finite
 cutoff, so the Bochner integrals in the weak-law criterion have their usual meaning. -/
theorem MeasureTheory.integrableOn_abs_le_cutoff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (r : ℝ) :
    IntegrableOn X {ω | |X ω| ≤ r} P := by
  apply Integrable.of_bound hX.aestronglyMeasurable r
  have hs : MeasurableSet {ω | |X ω| ≤ r} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hX.norm measurable_const
  filter_upwards [ae_restrict_mem hs] with ω hω
  exact hω

section WeakLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 6.17, `0 < p < 1`: convergence in probability of the
 normalized sums is equivalent to the vanishing rescaled tail. -/
theorem Kallenberg.weakLaw_lt_one_iff
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∃ Z : Ω → ℝ, Measurable Z ∧ TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop Z) ↔
    Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
  constructor
  · rintro ⟨Z, _, hlim⟩
    exact Kallenberg.Internal.LimitTheorems.tendsto_scaled_tail_of_tendstoInMeasure_iid_sum
      hX hind hid hp hlim
  · intro htail
    exact ⟨fun _ ↦ 0, measurable_const,
      Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_lt_one hX hind hid hp hp1 htail⟩

/-- [kallenberg2021], Theorem 6.17, `0 < p < 1`: under the tail criterion the
 normalized sums converge in probability to zero. -/
theorem Kallenberg.weakLaw_lt_one_limit
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_lt_one hX hind hid hp hp1 htail

/-- [kallenberg2021], Theorem 6.17, `p = 1`: convergence in probability is equivalent
 to the tail criterion and existence of a finite limit of the truncated means. -/
theorem Kallenberg.weakLaw_one_iff
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    (∃ Z : Ω → ℝ, Measurable Z ∧ TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop Z) ↔
    (Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      ∃ c : ℝ, Tendsto (fun r : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ r}, X 0 ω ∂P)
        atTop (𝓝 c)) := by
  constructor
  · rintro ⟨Z, _, hlim⟩
    have htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
      have hh := Kallenberg.Internal.LimitTheorems.tendsto_scaled_tail_of_tendstoInMeasure_iid_sum
        hX hind hid (p := 1) one_pos (by simpa only [div_one, Real.rpow_neg_one] using hlim)
      simpa only [Real.rpow_one] using hh
    exact ⟨htail,
      Kallenberg.Internal.LimitTheorems.exists_tendsto_truncated_mean_of_tendstoInMeasure_iid_average
        hX hind hid htail hlim⟩
  · rintro ⟨htail, c, hmean⟩
    exact ⟨fun _ ↦ c, measurable_const,
      Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_one hX hind hid htail hmean⟩

/-- [kallenberg2021], Theorem 6.17, `p = 1`: the probability limit is the limit
 of the truncated means, even when the untruncated variable is not integrable. -/
theorem Kallenberg.weakLaw_one_limit
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {c : ℝ}
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0))
    (hmean : Tendsto (fun r : ℝ ↦ ∫ ω in {ω | |X 0 ω| ≤ r}, X 0 ω ∂P) atTop (𝓝 c)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop (fun _ ↦ c) := by
  exact Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_one hX hind hid htail hmean

/-- [kallenberg2021], Theorem 6.17, `1 < p < 2`, with mean zero: the criterion includes
integrability and mean zero, which are necessary for convergence to zero. -/
theorem Kallenberg.weakLaw_gt_one_iff
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    (∃ Z : Ω → ℝ, Measurable Z ∧ TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop Z) ↔
    (Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = 0) := by
  constructor
  · rintro ⟨Z, _, hlim⟩
    have htail := Kallenberg.Internal.LimitTheorems.tendsto_scaled_tail_of_tendstoInMeasure_iid_sum
      hX hind hid (zero_lt_one.trans hp1) hlim
    have hint := Kallenberg.Internal.LimitTheorems.integrable_of_scaled_tail_gt_one
      P (X 0) (hX 0) hp1 htail
    exact ⟨htail, hint,
      Kallenberg.Internal.LimitTheorems.integral_eq_zero_of_tendstoInMeasure_iid_sum
        hX hind hid hp1 hint hlim⟩
  · rintro ⟨htail, _, hmean⟩
    exact ⟨fun _ ↦ 0, measurable_const,
      Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_gt_one hX hind hid hp1 hp2 htail hmean⟩

/-- [kallenberg2021], Theorem 6.17, `1 < p < 2`: under the tail criterion and mean zero, the
normalized sums converge to zero. -/
theorem Kallenberg.weakLaw_gt_one_limit
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0))
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.LimitTheorems.tendstoInMeasure_iid_gt_one hX hind hid hp1 hp2 htail hmean

end WeakLaws

/-- [kallenberg2021], Theorem 6.17, `1 < p < 2`, literal reading, as a proposition: the tail
criterion alone characterizes convergence to zero, without a condition on the mean. -/
def Kallenberg.WeakLawGtOneWithoutMeanZero : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ), (∀ n, Measurable (X n)) → iIndepFun X P →
    (∀ n, IdentDistrib (X n) (X 0) P P) → ∀ p : ℝ, 1 < p → p < 2 →
    (((∃ Z : Ω → ℝ, Measurable Z ∧ TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop Z) ↔
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) ∧
      (Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) →
        TendstoInMeasure P (fun (n : ℕ) ω ↦
          (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (fun _ ↦ 0)))

/-- [kallenberg2021], Theorem 6.17, `1 < p < 2`, counterexample to the literal reading: the constant
sequence `1`. -/
theorem Kallenberg.not_weakLawGtOneWithoutMeanZero : ¬ Kallenberg.WeakLawGtOneWithoutMeanZero := by
  classical
  intro h
  let P : Measure ℝ := Measure.dirac 0
  let X : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  have hind : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hs
    simp [P, X, Set.indicator, Finset.prod_boole]
  have htail : Tendsto (fun r : ℝ ↦ r ^ (3 / 2 : ℝ) *
      P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simp [P, X, not_lt_of_ge hr]
  have hzero := (h ℝ P X (fun _ ↦ measurable_const) hind
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable) (3 / 2) (by norm_num)
      (by norm_num)).2 htail
  have hlim := tendstoInMeasure_iff_dist.mp hzero 1 (by norm_num)
  have heq : (fun n : ℕ ↦ P {ω | 1 ≤ dist
      ((n : ℝ) ^ (-1 / (3 / 2 : ℝ)) * ∑ k ∈ Finset.range n, X k ω) 0})
      =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnreal
    have hbound : 1 ≤ (n : ℝ) ^ (-1 / (3 / 2 : ℝ)) * n := by
      calc
        1 = (n : ℝ) ^ (-1 : ℝ) * n := by
          rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num)) hpos.le
    have hset : {ω : ℝ | 1 ≤ dist
        ((n : ℝ) ^ (-1 / (3 / 2 : ℝ)) * ∑ k ∈ Finset.range n, X k ω) 0} = Set.univ := by
      ext ω
      simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Real.dist_eq, sub_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hbound.trans (le_abs_self _)
    rw [hset, measure_univ]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hlim)

namespace MeasureTheory

/-- [kallenberg2021], Theorem 6.18: slow variation at infinity means monotonicity,
 nonnegativity, eventual positivity and asymptotic equivalence under every positive dilation. -/
def MonotoneSlowlyVaryingAtTop (L : ℝ → ℝ) : Prop :=
  Monotone L ∧ (∀ x, 0 ≤ L x) ∧ (∀ᶠ x in atTop, 0 < L x) ∧
    ∀ c : ℝ, 0 < c → Asymptotics.IsEquivalent atTop (fun x ↦ L (c * x)) L

/-- [kallenberg2021], Theorem 6.18: the asymptotic-equivalence definition of slow variation implies
the ratio formulation. -/
theorem MonotoneSlowlyVaryingAtTop.tendsto_ratio {L : ℝ → ℝ} (hL : MonotoneSlowlyVaryingAtTop L)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1) := by
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (hL.2.2.1.mono fun _ hx ↦ ne_of_gt hx)).mp (hL.2.2.2 c hc)

/-- [kallenberg2021], Lemma 6.19: the truncated second moment about `m` is an
 extended nonnegative integral, so infinite values never silently become zero. -/
noncomputable def truncatedSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (m r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | |X ω - m| ≤ r}, ENNReal.ofReal ((X ω - m) ^ 2) ∂P

/-- [kallenberg2021], Lemma 6.19: every truncated second moment of a finite measure
 is finite, which justifies its real-valued slow-variation interface. -/
theorem truncatedSecondMoment_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X) (m r : ℝ) :
    truncatedSecondMoment P X m r < ∞ := by
  apply (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun ω ↦ sq_nonneg (X ω - m))).mp
  apply HasFiniteIntegral.of_bounded (C := r ^ 2)
  have hs : MeasurableSet {ω | |X ω - m| ≤ r} := by
    simpa only [Real.norm_eq_abs] using
      measurableSet_le (hX.sub_const m).norm measurable_const
  filter_upwards [ae_restrict_mem hs] with ω hω
  simpa only [Real.norm_eq_abs, abs_sq, sq_abs] using
    (sq_le_sq₀ (abs_nonneg (X ω - m)) ((abs_nonneg _).trans hω)).mpr hω

/-- [kallenberg2021], Lemma 6.19: conversion of the finite truncated second moment
 to a real number agrees with the usual truncated expectation. -/
theorem truncatedSecondMoment_toReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X) (m r : ℝ) :
    (truncatedSecondMoment P X m r).toReal =
      ∫ ω in {ω | |X ω - m| ≤ r}, (X ω - m) ^ 2 ∂P := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hX.sub_const m).pow_const 2).aestronglyMeasurable

end MeasureTheory

section Attraction

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}

/-- [kallenberg2021], Theorem 6.18, (i) iff (ii): a nondegenerate i.i.d. law is in
 the Gaussian domain of attraction exactly when its truncated second moment varies slowly. -/
theorem Kallenberg.gaussian_attraction_iff_slowVariation
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) Q) :
    (∃ a m : ℕ → ℝ, TendstoInDistribution
      (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n)) atTop Z (fun _ ↦ P) Q) ↔
    MonotoneSlowlyVaryingAtTop (fun r ↦ (truncatedSecondMoment P (X 0) 0 r).toReal) := by
  have h0 : (fun r ↦ (truncatedSecondMoment P (X 0) 0 r).toReal) =
      fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P (X 0) r).toReal := by
    funext r
    simp [truncatedSecondMoment, Kallenberg.Internal.LimitTheorems.sqMomentLE]
  rw [h0]
  constructor
  · rintro ⟨a, m, hlim⟩
    exact Kallenberg.Internal.LimitTheorems.isMonotoneSlowlyVarying_of_tendstoInDistribution hX hind hid
      hnd hZlaw hlim
  · intro hL
    obtain ⟨_, a, ha⟩ :=
      Kallenberg.Internal.LimitTheorems.center_by_mean_aux hX hind hid hnd hZ hZlaw hL
    exact ⟨a, fun _ ↦ ∫ ω, X 0 ω ∂P, ha⟩

/-- [kallenberg2021], Theorem 6.18, centering: in the Gaussian domain of attraction
 the mean exists and can be used as the centering for every summand. -/
theorem Kallenberg.gaussian_attraction_center_by_mean
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    (hL : MonotoneSlowlyVaryingAtTop (fun r ↦ (truncatedSecondMoment P (X 0) 0 r).toReal)) :
    Integrable (X 0) P ∧ ∃ a : ℕ → ℝ, TendstoInDistribution
      (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - ∫ ω, X 0 ω ∂P))
      atTop Z (fun _ ↦ P) Q := by
  have h0 : (fun r ↦ (truncatedSecondMoment P (X 0) 0 r).toReal) =
      fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P (X 0) r).toReal := by
    funext r
    simp [truncatedSecondMoment, Kallenberg.Internal.LimitTheorems.sqMomentLE]
  have hL' : Kallenberg.Internal.LimitTheorems.IsMonotoneSlowlyVarying
      (fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P (X 0) r).toReal) := by
    rw [← h0]
    exact hL
  exact Kallenberg.Internal.LimitTheorems.center_by_mean_aux hX hind hid hnd hZ hZlaw hL'

/-- [kallenberg2021], Theorem 6.18, final sufficiency: zero mean and unit second
 moment give the Gaussian limit with the prescribed square-root normalization. -/
theorem Kallenberg.gaussian_attraction_sqrt_sufficiency
    (_hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (_hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (_hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hsecond : ∫ ω, (X 0 ω) ^ 2 ∂P = 1) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, X k ω) atTop Z (fun _ ↦ P) Q := by
  exact tendstoInDistribution_inv_sqrt_mul_sum hZlaw hmean hsecond hind hid

/-- [kallenberg2021], Theorem 6.18, final necessity: the prescribed uncentered
 square-root Gaussian limit forces integrability, zero mean and unit second moment. -/
theorem Kallenberg.gaussian_attraction_sqrt_necessity
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, X k ω) atTop Z (fun _ ↦ P) Q) :
    Integrable (X 0) P ∧ Integrable (fun ω ↦ (X 0 ω) ^ 2) P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = 1) := by
  have _ := hnd
  have _ := hZ
  exact Kallenberg.Internal.LimitTheorems.sqrt_necessity_aux hX hind hid hZlaw hlim

end Attraction

/-- [kallenberg2021], Lemma 6.19, recentering: slow variation of the truncated
 second moment is preserved by every real translation of a nondegenerate variable. -/
theorem Kallenberg.slowVariation_truncatedSecondMoment_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hnd : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hL : MonotoneSlowlyVaryingAtTop (fun r ↦ (truncatedSecondMoment P X 0 r).toReal)) (m : ℝ) :
    MonotoneSlowlyVaryingAtTop (fun r ↦ (truncatedSecondMoment P X m r).toReal) := by
  have h0 : (fun r ↦ (truncatedSecondMoment P X 0 r).toReal) =
      fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P X r).toReal := by
    funext r
    simp [truncatedSecondMoment, Kallenberg.Internal.LimitTheorems.sqMomentLE]
  have hL' : Kallenberg.Internal.LimitTheorems.IsMonotoneSlowlyVarying
      (fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P X r).toReal) := by
    rw [← h0]
    exact hL
  exact Kallenberg.Internal.LimitTheorems.isMonotoneSlowlyVarying_shift hX hnd hL' m

/-- [kallenberg2021], Lemma 6.19, (6): for every `0 ≤ p < 2`, the rescaled tail
 moment divided by the truncated second moment tends to zero, with extended integrals. -/
theorem Kallenberg.slowVariation_tail_moment_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hnd : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hL : MonotoneSlowlyVaryingAtTop (fun r ↦ (truncatedSecondMoment P X 0 r).toReal))
    {p : ℝ} (hp : 0 ≤ p) (hp2 : p < 2) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 - p)) *
      (∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (|X ω| ^ p) ∂P) /
        truncatedSecondMoment P X 0 r) atTop (𝓝 0) := by
  have _ := hnd
  have _ := hp
  have h0 : ∀ r, truncatedSecondMoment P X 0 r =
      Kallenberg.Internal.LimitTheorems.sqMomentLE P X r := by
    intro r
    simp [truncatedSecondMoment, Kallenberg.Internal.LimitTheorems.sqMomentLE]
  have hL' : Kallenberg.Internal.LimitTheorems.IsMonotoneSlowlyVarying
      (fun r ↦ (Kallenberg.Internal.LimitTheorems.sqMomentLE P X r).toReal) := by
    simp only [← h0]
    exact hL
  simp only [h0]
  exact Kallenberg.Internal.LimitTheorems.tendsto_tail_moment_ratio hX hL' hp2

namespace MeasureTheory

/-- [kallenberg2021], Theorem 6.20: vague convergence on Euclidean space tests continuous compactly
supported nonnegative real functions on measures that are finite on bounded sets. -/
def TendstoVaguelyEuclidean {d : ℕ}
    (μ : ℕ → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
    (∀ x, 0 ≤ f x) → Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))))

end MeasureTheory

/-- [kallenberg2021], Theorem 6.20: every sequence of Euclidean probability measures
 has a vaguely convergent subsequence, whose locally finite limit has mass at most one. -/
theorem Kallenberg.helly_vague_subsequence {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    ∃ (s : ℕ → ℕ) (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      StrictMono s ∧ (ν : Measure (EuclideanSpace ℝ (Fin d))) Set.univ ≤ 1 ∧
      TendstoVaguelyEuclidean (fun n ↦ ⟨(μ (s n) : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩) ν := by
  let e : OnePoint (EuclideanSpace ℝ (Fin d)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let _ : TopologicalSpace.PseudoMetrizableSpace
      (OnePoint (EuclideanSpace ℝ (Fin d))) := e.isInducing.pseudoMetrizableSpace
  let _ : SecondCountableTopology
      (OnePoint (EuclideanSpace ℝ (Fin d))) := e.isEmbedding.secondCountableTopology
  obtain ⟨s, ν, hs, hνfin, hνmass, hv⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_vague_subsequence_onePoint μ
  let _ : IsFiniteMeasure ν := hνfin
  refine ⟨s, ⟨ν, inferInstance⟩, hs, hνmass, ?_⟩
  exact hv

/-- [kallenberg2021], Lemma 6.21, (i) iff (ii): a vaguely convergent sequence of
 probability measures is tight exactly when the limiting measure has total mass one. -/
theorem Kallenberg.vague_tight_iff_mass_one {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hv : TendstoVaguelyEuclidean (fun n ↦ ⟨(μ n : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩) ν) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) ↔
      (ν : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = 1 := by
  constructor
  · intro ht
    have hp : IsProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) :=
      Kallenberg.Internal.LimitTheorems.isProbabilityMeasure_of_vague_of_tight μ ν
        (fun f hf hfc hf0 ↦ hv f hf hfc hf0) ht
    exact hp.measure_univ
  · intro hmass
    let _ : IsProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) := ⟨hmass⟩
    exact Kallenberg.Internal.LimitTheorems.isTightMeasureSet_range_of_vague_of_mass_one μ ν
      (fun f hf hfc hf0 ↦ hv f hf hfc hf0)

/-- [kallenberg2021], Lemma 6.21, (ii) iff (iii): a vague limit has mass one exactly
 when it can be bundled as the weak limit in `ProbabilityMeasure`. -/
theorem Kallenberg.vague_mass_one_iff_weak {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hv : TendstoVaguelyEuclidean (fun n ↦ ⟨(μ n : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩) ν) :
    (ν : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = 1 ↔
      ∃ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        (ρ : Measure (EuclideanSpace ℝ (Fin d))) = (ν : Measure (EuclideanSpace ℝ (Fin d))) ∧ Tendsto μ atTop (𝓝 ρ) := by
  constructor
  · intro hmass
    let _ : IsProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) := ⟨hmass⟩
    have ht := Kallenberg.Internal.LimitTheorems.isTightMeasureSet_range_of_vague_of_mass_one μ ν
      (fun f hf hfc hf0 ↦ hv f hf hfc hf0)
    have hweak := Kallenberg.Internal.LimitTheorems.tendsto_probability_of_vague_of_tight μ ν
      (fun f hf hfc hf0 ↦ hv f hf hfc hf0) ht
    exact ⟨Measure.toProbabilityMeasure ν, rfl, hweak⟩
  · rintro ⟨ρ, hρν, -⟩
    rw [← hρν]
    exact measure_univ
