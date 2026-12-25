/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.Approximation
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Auxiliary results ([kallenberg2021], 7.9 and 7.10)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

@[expose] public section

set_option linter.style.longFile 0

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- The nonnegative orthant is measurable. -/
private lemma rows_measurableSet_nonnegOrthant : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

/-! ### Integrals against a measure restricted off the origin -/

/-- Restricting a measure off the origin does not change the lower integral of a nonnegative
function that vanishes at the origin. -/
private lemma rows_lintegral_restrict_compl_singleton_eq {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Zero E] {μ : Measure E} {f : E → ℝ≥0∞} (hf : f 0 = 0) :
    ∫⁻ x in {0}ᶜ, f x ∂μ = ∫⁻ x, f x ∂μ := by
  have h := lintegral_add_compl f (μ := μ) (measurableSet_singleton (0 : E))
  rw [lintegral_singleton, hf, zero_mul, zero_add] at h
  exact h

/-- Restricting a measure off the origin does not change the lower integral over a measurable set
of a nonnegative function that vanishes at the origin. -/
private lemma rows_lintegral_restrict_compl_singleton_eq' {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Zero E] {μ : Measure E} {A : Set E} (hA : MeasurableSet A)
    {f : E → ℝ≥0∞} (hf : f 0 = 0) :
    ∫⁻ x in A, f x ∂(μ.restrict {0}ᶜ) = ∫⁻ x in A, f x ∂μ := by
  have hcomm : (μ.restrict {0}ᶜ).restrict A = (μ.restrict A).restrict {0}ᶜ := by
    rw [Measure.restrict_restrict (μ := μ) (t := {0}ᶜ) (s := A) hA,
      Measure.restrict_restrict (μ := μ) (t := A) (s := {0}ᶜ) (measurableSet_singleton (0 : E)).compl,
      Set.inter_comm]
  calc
    ∫⁻ x in A, f x ∂(μ.restrict {0}ᶜ) = ∫⁻ x, f x ∂((μ.restrict {0}ᶜ).restrict A) := rfl
    _ = ∫⁻ x, f x ∂((μ.restrict A).restrict {0}ᶜ) := by rw [hcomm]
    _ = ∫⁻ x, f x ∂(μ.restrict A) :=
      rows_lintegral_restrict_compl_singleton_eq hf
    _ = ∫⁻ x in A, f x ∂μ := rfl

/-- Restricting a measure off the origin does not change the Bochner integral of an integrable
function that vanishes at the origin. -/
private lemma rows_integral_restrict_compl_singleton_eq {E G : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Zero E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : Measure E} {f : E → G} (hf : f 0 = 0) (hint : Integrable f μ) :
    ∫ x in {0}ᶜ, f x ∂μ = ∫ x, f x ∂μ := by
  have h := integral_add_compl (μ := μ) (f := f) (measurableSet_singleton (0 : E)) hint
  rw [integral_singleton, hf, smul_zero, zero_add] at h
  exact h

/-- Restricting a measure off the origin does not change the Bochner integral over a measurable
set of an integrable function that vanishes at the origin. -/
private lemma rows_integral_restrict_compl_singleton_eq' {E G : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Zero E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : Measure E} {A : Set E} (hA : MeasurableSet A) {f : E → G}
    (hf : f 0 = 0) (hint : IntegrableOn f A μ) :
    ∫ x in A, f x ∂(μ.restrict {0}ᶜ) = ∫ x in A, f x ∂μ := by
  have hcomm : (μ.restrict {0}ᶜ).restrict A = (μ.restrict A).restrict {0}ᶜ := by
    rw [Measure.restrict_restrict (μ := μ) (t := {0}ᶜ) (s := A) hA,
      Measure.restrict_restrict (μ := μ) (t := A) (s := {0}ᶜ) (measurableSet_singleton (0 : E)).compl,
      Set.inter_comm]
  calc
    ∫ x in A, f x ∂(μ.restrict {0}ᶜ) = ∫ x, f x ∂((μ.restrict {0}ᶜ).restrict A) := rfl
    _ = ∫ x, f x ∂((μ.restrict A).restrict {0}ᶜ) := by rw [hcomm]
    _ = ∫ x, f x ∂(μ.restrict A) :=
      rows_integral_restrict_compl_singleton_eq hf hint
    _ = ∫ x in A, f x ∂μ := rfl

/-- On a closed ball, the identity is integrable against a finite measure. -/
private lemma rows_integrableOn_id_ball {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {h : ℝ} (_hh : 0 ≤ h) :
    IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      {x | ‖x‖ ≤ h} ν := by
  refine IntegrableOn.of_bound (measure_lt_top ν _) continuous_id.aestronglyMeasurable h ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_norm continuous_const).measurableSet]
    with x hx
  exact hx

/-- On a closed ball, each product of two coordinates is integrable against a finite measure. -/
private lemma rows_integrableOn_coord_mul_coord {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {h : ℝ} (hh : 0 ≤ h) (i k : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i * x k) {x | ‖x‖ ≤ h} ν := by
  refine IntegrableOn.of_bound (measure_lt_top ν _) (by fun_prop) (h ^ 2) ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_norm continuous_const).measurableSet]
    with x hx
  have hi : |x i| ≤ h := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  have hk : |x k| ≤ h := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x k).trans hx
  rw [Real.norm_eq_abs, abs_mul, pow_two]
  exact mul_le_mul hi hk (abs_nonneg _) hh

/-! ### Lévy triples and orthant pairs attached to finite families of measures -/

/-- The Lévy triple of a finite family of finite measures: zero Gaussian covariance, drift the sum
of the truncated first moments, and Lévy measure the total measure restricted off the origin. -/
noncomputable def rows_levyTripleOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)] :
    LevyTriple d where
  cov := 0
  drift := ∑ j, ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν j
  levy := (∑ j, ν j).restrict {0}ᶜ
  posSemidef := Matrix.PosSemidef.zero
  isLevyMeasure := by
    constructor
    · rw [Measure.restrict_apply (measurableSet_singleton 0), Set.inter_comm]
      simp
    · refine lt_of_le_of_lt ?_ (measure_lt_top (∑ j, ν j) Set.univ)
      calc
        ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂((∑ j, ν j).restrict {0}ᶜ)
            ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂((∑ j, ν j).restrict {0}ᶜ) := by
              refine lintegral_mono fun x => min_le_right _ _
        _ = ((∑ j, ν j).restrict {0}ᶜ) Set.univ := by simp
        _ = (∑ j, ν j) {0}ᶜ := by simp [Measure.restrict_apply]
        _ ≤ (∑ j, ν j) Set.univ := measure_mono (Set.subset_univ _)

/-- The orthant pair of a finite family of finite measures supported on the nonnegative orthant:
zero drift and Lévy measure the total measure restricted off the origin. -/
noncomputable def rows_orthantPairOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    (hνsupp : ∀ j, (ν j) (nonnegOrthant d)ᶜ = 0) : OrthantPair d where
  drift := 0
  levy := (∑ j, ν j).restrict {0}ᶜ
  drift_mem := by
    intro i
    simp
  levy_compl := by
    have hA : MeasurableSet (nonnegOrthant d)ᶜ :=
      rows_measurableSet_nonnegOrthant.compl
    have h1 : ((∑ j, ν j).restrict {0}ᶜ) (nonnegOrthant d)ᶜ =
        (∑ j, ν j) ((nonnegOrthant d)ᶜ ∩ {0}ᶜ) :=
      Measure.restrict_apply (μ := ∑ j, ν j) (s := {0}ᶜ) (t := (nonnegOrthant d)ᶜ) hA
    rw [h1]
    have hzero : (∑ j, ν j) (nonnegOrthant d)ᶜ = 0 := by
      simp [hνsupp]
    refine le_antisymm ?_ (by simp)
    exact (measure_mono Set.inter_subset_left).trans_eq hzero
  levy_zero := by
    rw [Measure.restrict_apply (measurableSet_singleton 0), Set.inter_comm]
    simp
  lintegral_lt_top := by
    refine lt_of_le_of_lt ?_ (measure_lt_top (∑ j, ν j) Set.univ)
    calc
      ∫⁻ x, min ‖x‖ₑ 1 ∂((∑ j, ν j).restrict {0}ᶜ)
          ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂((∑ j, ν j).restrict {0}ᶜ) := by
            refine lintegral_mono fun x => min_le_right _ _
      _ = ((∑ j, ν j).restrict {0}ᶜ) Set.univ := by simp
      _ = (∑ j, ν j) {0}ᶜ := by simp [Measure.restrict_apply]
      _ ≤ (∑ j, ν j) Set.univ := measure_mono (Set.subset_univ _)

/-- The Lévy–Khinchin exponent of the triple attached to a finite family of finite measures is the
sum of the compound Poisson exponents of the measures. -/
private lemma rows_levyExponent_rows_levyTripleOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent (rows_levyTripleOfFamily ν) u =
      ∑ j, ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hA : MeasurableSet A := (isClosed_le continuous_norm continuous_const).measurableSet
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x => cexp (⟪u, x⟫ * I) - 1
  let h : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x => A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x
  let K : EuclideanSpace ℝ (Fin d) → ℂ := fun x => g x - h x
  have hg_bound : ∀ x, ‖g x‖ ≤ 2 := by
    intro x
    have hnorm : ‖cexp (⟪u, x⟫ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, norm_one]; norm_num
  have hh_bound : ∀ x, ‖h x‖ ≤ ‖u‖ := by
    intro x
    by_cases hx : x ∈ A
    · have hxA : ‖x‖ ≤ 1 := hx
      rw [show h x = ((⟪u, x⟫ : ℝ) : ℂ) * I by simp [h, A, hx]]
      rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      calc |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hxA (norm_nonneg u)
        _ = ‖u‖ := mul_one _
    · have : h x = 0 := by simp [h, A, hx]
      rw [this, norm_zero]
      exact norm_nonneg u
  have hK_bound : ∀ x, ‖K x‖ ≤ 2 + ‖u‖ := by
    intro x
    calc ‖g x - h x‖ ≤ ‖g x‖ + ‖h x‖ := norm_sub_le _ _
      _ ≤ 2 + ‖u‖ := add_le_add (hg_bound x) (hh_bound x)
  have hK0 : K 0 = 0 := by
    simp [K, g, h, A]
  have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
  have hh_meas : Measurable h := by
    refine Measurable.indicator ?_ hA
    fun_prop
  have hK_meas_global : Measurable K := hg_meas.sub hh_meas
  have hK_int_total : Integrable K (∑ j, ν j) :=
    Integrable.of_bound hK_meas_global.aestronglyMeasurable (2 + ‖u‖) (ae_of_all _ hK_bound)
  have hK_int (j : Fin m) : Integrable K (ν j) :=
    Integrable.of_bound hK_meas_global.aestronglyMeasurable (2 + ‖u‖) (ae_of_all _ hK_bound)
  have hK_restrict : ∫ x, K x ∂((∑ j, ν j).restrict {0}ᶜ) = ∫ x, K x ∂(∑ j, ν j) :=
    rows_integral_restrict_compl_singleton_eq hK0 hK_int_total
  have hK_sum : ∫ x, K x ∂(∑ j, ν j) = ∑ j, ∫ x, K x ∂ν j := by
    have h := integral_finsetSum_measure (f := K) (μ := ν) (s := Finset.univ)
      (fun j _ => hK_int j)
    simpa using h
  have hterm (j : Fin m) :
      ((⟪u, ∫ x in A, x ∂ν j⟫ : ℝ) : ℂ) * I =
        ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j := by
    have hint := rows_integrableOn_id_ball (ν := ν j) (h := 1) zero_le_one
    have h := complex_inner_integral_eq_integral (ν := ν j) (A := A) hint u
    simpa [A, real_inner_comm] using h
  have hdrift_term : ((⟪u, ∑ j, ∫ x in A, x ∂ν j⟫ : ℝ) : ℂ) * I =
      ∑ j, ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j := by
    have hinner : ⟪u, ∑ j, ∫ x in A, x ∂ν j⟫ = ∑ j, ⟪u, ∫ x in A, x ∂ν j⟫ := by
      rw [inner_sum]
    rw [hinner]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hg_int (j : Fin m) : Integrable g (ν j) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 2 (ae_of_all _ hg_bound)
  have hh_int (j : Fin m) : Integrable h (ν j) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable ‖u‖ (ae_of_all _ hh_bound)
  have hK_j (j : Fin m) :
      ∫ x, K x ∂ν j = (∫ x, g x ∂ν j) - (∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j) := by
    have hsub : ∫ x, K x ∂ν j = ∫ x, g x ∂ν j - ∫ x, h x ∂ν j :=
      integral_sub (hg_int j) (hh_int j)
    rw [hsub]
    congr 1
    exact integral_indicator hA
  have hT_cov : (rows_levyTripleOfFamily ν).cov = 0 := rfl
  have hT_drift : (rows_levyTripleOfFamily ν).drift = ∑ j, ∫ x in A, x ∂ν j := rfl
  have hT_levy : (rows_levyTripleOfFamily ν).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  have hcov_zero : (∑ i : Fin d, ∑ j : Fin d,
      u i * (rows_levyTripleOfFamily ν).cov i j * u j : ℝ) = 0 := by
    simp [hT_cov]
  rw [levyExponent, hcov_zero, hT_drift, hT_levy]
  simp only [Complex.ofReal_zero, zero_div, sub_zero]
  rw [hK_restrict, hK_sum]
  calc
    ((⟪u, ∑ j, ∫ x in A, x ∂ν j⟫ : ℝ) : ℂ) * I + ∑ j, ∫ x, K x ∂ν j
        = (∑ j, ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j) +
            ∑ j, ((∫ x, g x ∂ν j) - (∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j)) := by
          rw [hdrift_term]
          congr 1
          exact Finset.sum_congr rfl fun j _ => hK_j j
    _ = ∑ j, ((∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j) +
            ((∫ x, g x ∂ν j) - (∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν j))) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ j, ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-! ### Truncated moments of the row triples -/

/-- Closed balls in a Euclidean space are measurable. -/
private lemma rows_measurableSet_norm_le (r : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} :=
  (isClosed_le continuous_norm continuous_const).measurableSet

/-- Closed annuli in a Euclidean space are measurable. -/
private lemma rows_measurableSet_norm_annulus (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

/-- The truncated drift of a positive cut-off rewrites as the integral over the ball of radius
`h`. -/
private lemma rows_ball_integral_identity {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {h : ℝ} (hh : 0 < h) :
    (∫ x in {x | ‖x‖ ≤ 1}, x ∂ν) - (∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) +
      (∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂ν) =
    ∫ x in {x | ‖x‖ ≤ h}, x ∂ν := by
  by_cases hle : h ≤ 1
  · have hempty : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      linarith [hx.1, hx.2]
    have hzero : ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂ν = 0 := by
      rw [hempty]
      simp
    rw [hzero, add_zero]
    have hunion : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} =
        {x | ‖x‖ ≤ h} ∪ {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hx
        by_cases hxh : ‖x‖ ≤ h
        · exact Or.inl hxh
        · exact Or.inr ⟨lt_of_not_ge hxh, hx⟩
      · rintro (hx | hx)
        · exact hx.trans hle
        · exact hx.2
    have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
        {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx1' : ‖x‖ ≤ h := hx1
      have hx2' : h < ‖x‖ := hx2.1
      linarith
    have hint1 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        {x | ‖x‖ ≤ h} ν := rows_integrableOn_id_ball hh.le
    have hint2 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} ν :=
      (rows_integrableOn_id_ball (ν := ν) (h := 1) zero_le_one).mono_set
        (fun _ hx => hx.2)
    have hunion_int := setIntegral_union (μ := ν) (f := fun x : EuclideanSpace ℝ (Fin d) => x)
      hdisj (rows_measurableSet_norm_annulus h 1) hint1 hint2
    rw [hunion, hunion_int]
    rw [add_sub_cancel_right]
  · have h1h : 1 < h := lt_of_not_ge hle
    have hempty : {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      linarith [hx.1, hx.2]
    have hzero : ∫ x in {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν = 0 := by
      rw [hempty]
      simp
    rw [hzero, sub_zero]
    have hunion : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} =
        {x | ‖x‖ ≤ 1} ∪ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hx
        by_cases hx1 : ‖x‖ ≤ 1
        · exact Or.inl hx1
        · exact Or.inr ⟨lt_of_not_ge hx1, hx⟩
      · rintro (hx | hx)
        · exact hx.trans h1h.le
        · exact hx.2
    have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
        {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx1' : ‖x‖ ≤ 1 := hx1
      have hx2' : 1 < ‖x‖ := hx2.1
      linarith
    have hint1 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        {x | ‖x‖ ≤ 1} ν := rows_integrableOn_id_ball zero_le_one
    have hint2 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} ν :=
      (rows_integrableOn_id_ball (ν := ν) (h := h) hh.le).mono_set
        (fun _ hx => hx.2)
    have hunion_int := setIntegral_union (μ := ν) (f := fun x : EuclideanSpace ℝ (Fin d) => x)
      hdisj (rows_measurableSet_norm_annulus 1 h) hint1 hint2
    rw [hunion, hunion_int]

/-- The restriction of a finite sum of measures to a measurable set is the sum of the
restrictions. -/
private lemma rows_restrict_finsetSum {m : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin m → Measure E) {A : Set E} (_hA : MeasurableSet A) :
    (∑ j, ν j).restrict A = ∑ j, (ν j).restrict A := by
  ext s hs
  simp only [Measure.restrict_apply hs, Measure.coe_finsetSum, Finset.sum_apply]

/-- The truncated covariance matrix of the triple attached to a finite family of finite measures
is the sum of the truncated second moments of the measures. -/
private lemma rows_truncCov_rows_levyTripleOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    {h : ℝ} (hh : 0 ≤ h) :
    (rows_levyTripleOfFamily ν).truncCov h =
      fun i k => ∑ j, ∫ x in {x | ‖x‖ ≤ h}, x i * x k ∂ν j := by
  funext i k
  rw [LevyTriple.truncCov]
  have hcov : (rows_levyTripleOfFamily ν).cov = 0 := rfl
  have hlevy : (rows_levyTripleOfFamily ν).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hcov, hlevy]
  simp only [Matrix.zero_apply, zero_add]
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  have hA : MeasurableSet A := rows_measurableSet_norm_le h
  have hrestrict : ∫ x in A, x i * x k ∂(∑ j, ν j) =
      ∑ j, ∫ x in A, x i * x k ∂ν j := by
    rw [show ∫ x in A, x i * x k ∂(∑ j, ν j) =
        ∫ x, (fun x => x i * x k) x ∂((∑ j, ν j).restrict A) from rfl,
      rows_restrict_finsetSum ν hA]
    exact integral_finsetSum_measure (s := Finset.univ)
      (fun j _ => rows_integrableOn_coord_mul_coord (ν := ν j) hh i k)
  calc
    ∫ x in A, x i * x k ∂((∑ j, ν j).restrict {0}ᶜ)
        = ∫ x in A, x i * x k ∂(∑ j, ν j) :=
          rows_integral_restrict_compl_singleton_eq' hA (by simp) (by
            exact rows_integrableOn_coord_mul_coord (ν := ∑ j, ν j) hh i k)
    _ = ∑ j, ∫ x in A, x i * x k ∂ν j := hrestrict

/-- The truncated drift of the triple attached to a finite family of finite measures is the sum
of the truncated first moments of the measures. -/
private lemma rows_truncDrift_rows_levyTripleOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    {h : ℝ} (hh : 0 < h) :
    (rows_levyTripleOfFamily ν).truncDrift h =
      ∑ j, ∫ x in {x | ‖x‖ ≤ h}, x ∂ν j := by
  rw [LevyTriple.truncDrift]
  have hdrift : (rows_levyTripleOfFamily ν).drift =
      ∑ j, ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν j := rfl
  have hlevy : (rows_levyTripleOfFamily ν).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hdrift, hlevy]
  have hA1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    rows_measurableSet_norm_annulus h 1
  have hA2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} :=
    rows_measurableSet_norm_annulus 1 h
  have hint1 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} (∑ j, ν j) :=
    (rows_integrableOn_id_ball (ν := ∑ j, ν j) (h := 1) zero_le_one).mono_set
      (fun _ hx => hx.2)
  have hint2 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} (∑ j, ν j) :=
    (rows_integrableOn_id_ball (ν := ∑ j, ν j) (h := h) hh.le).mono_set
      (fun _ hx => hx.2)
  have h1 : ∫ x in {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂((∑ j, ν j).restrict {0}ᶜ) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂(∑ j, ν j) :=
    rows_integral_restrict_compl_singleton_eq' hA1 (by simp) hint1
  have h2 : ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂((∑ j, ν j).restrict {0}ᶜ) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂(∑ j, ν j) :=
    rows_integral_restrict_compl_singleton_eq' hA2 (by simp) hint2
  rw [h1, h2]
  have hsum1 : (∑ j, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}, x ∂ν j) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}, x ∂(∑ j, ν j) := by
    rw [show ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}, x ∂(∑ j, ν j) =
        ∫ x, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
          ∂((∑ j, ν j).restrict {x | ‖x‖ ≤ 1}) from rfl,
      rows_restrict_finsetSum ν (rows_measurableSet_norm_le 1)]
    exact (integral_finsetSum_measure (s := Finset.univ)
      (fun j _ => rows_integrableOn_id_ball (ν := ν j) (h := 1) zero_le_one)).symm
  have hsum2 : (∑ j, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂ν j) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂(∑ j, ν j) := by
    rw [show ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂(∑ j, ν j) =
        ∫ x, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
          ∂((∑ j, ν j).restrict {x | ‖x‖ ≤ h}) from rfl,
      rows_restrict_finsetSum ν (rows_measurableSet_norm_le h)]
    exact (integral_finsetSum_measure (s := Finset.univ)
      (fun j _ => rows_integrableOn_id_ball (ν := ν j) (h := h) hh.le)).symm
  rw [hsum1, hsum2]
  exact rows_ball_integral_identity (ν := ∑ j, ν j) hh

/-- The orthant exponent of the orthant pair attached to a finite family of finite measures
supported on the orthant is the sum of the compound Poisson exponents of the measures. -/
private lemma rows_orthantExponent_rows_orthantPairOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    (hνsupp : ∀ j, (ν j) (nonnegOrthant d)ᶜ = 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    orthantExponent (rows_orthantPairOfFamily ν hνsupp) u =
      ∑ j, ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂ν j := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - Real.exp (-⟪u, x⟫)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : Continuous g := by fun_prop
  have hνtotal_supp : (∑ j, ν j) (nonnegOrthant d)ᶜ = 0 := by
    simp [hνsupp]
  have hg_ae_bound : ∀ᵐ x ∂(∑ j, ν j), ‖g x‖ ≤ 1 := by
    rw [ae_iff]
    refine le_antisymm ?_ (by simp)
    refine le_trans (measure_mono ?_) (le_of_eq hνtotal_supp)
    intro x hx hxmem
    apply hx
    have hnonneg : 0 ≤ ⟪u, x⟫ := inner_nonneg_of_mem_nonnegOrthant hu hxmem
    have hexp_le : Real.exp (-⟪u, x⟫) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
    have hg_nonneg : 0 ≤ g x := by
      dsimp [g]; linarith [Real.exp_pos (-⟪u, x⟫), hexp_le]
    have hg_le : g x ≤ 1 := by
      dsimp [g]; linarith [Real.exp_pos (-⟪u, x⟫)]
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
    exact hg_le
  have hg_int : Integrable g (∑ j, ν j) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 hg_ae_bound
  have hg_int_j (j : Fin m) : Integrable g (ν j) := by
    have hνj_supp : (ν j) (nonnegOrthant d)ᶜ = 0 := hνsupp j
    have hg_ae_j : ∀ᵐ x ∂(ν j), ‖g x‖ ≤ 1 := by
      rw [ae_iff]
      refine le_antisymm ?_ (by simp)
      refine le_trans (measure_mono ?_) (le_of_eq hνj_supp)
      intro x hx hxmem
      apply hx
      have hnonneg : 0 ≤ ⟪u, x⟫ := inner_nonneg_of_mem_nonnegOrthant hu hxmem
      have hexp_le : Real.exp (-⟪u, x⟫) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
      have hg_nonneg : 0 ≤ g x := by
        dsimp [g]; linarith [Real.exp_pos (-⟪u, x⟫), hexp_le]
      have hg_le : g x ≤ 1 := by
        dsimp [g]; linarith [Real.exp_pos (-⟪u, x⟫)]
      rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
      exact hg_le
    exact Integrable.of_bound hg_cont.aestronglyMeasurable 1 hg_ae_j
  have hrestrict : ∫ x, g x ∂((∑ j, ν j).restrict {0}ᶜ) = ∫ x, g x ∂(∑ j, ν j) :=
    rows_integral_restrict_compl_singleton_eq hg0 hg_int
  have hsum : ∫ x, g x ∂(∑ j, ν j) = ∑ j, ∫ x, g x ∂ν j := by
    have h := integral_finsetSum_measure (f := g) (μ := ν) (s := Finset.univ)
      (fun j _ => hg_int_j j)
    simpa using h
  rw [orthantExponent]
  have hdrift : (rows_orthantPairOfFamily ν hνsupp).drift = 0 := rfl
  have hlevy : (rows_orthantPairOfFamily ν hνsupp).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hdrift, hlevy]
  simp only [inner_zero_right, zero_add]
  rw [hrestrict, hsum]

/-- The truncated drift of the orthant pair attached to a finite family of finite measures is
the sum of the truncated first moments of the measures. -/
private lemma rows_truncDrift_rows_orthantPairOfFamily {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    (hνsupp : ∀ j, (ν j) (nonnegOrthant d)ᶜ = 0) {h : ℝ} (hh : 0 ≤ h) :
    (rows_orthantPairOfFamily ν hνsupp).truncDrift h =
      ∑ j, ∫ x in {x | ‖x‖ ≤ h}, x ∂ν j := by
  rw [OrthantPair.truncDrift]
  have hdrift : (rows_orthantPairOfFamily ν hνsupp).drift = 0 := rfl
  have hlevy : (rows_orthantPairOfFamily ν hνsupp).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hdrift, hlevy]
  simp only [zero_add]
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  have hA : MeasurableSet A := rows_measurableSet_norm_le h
  have hrestrict : ∫ x in A, x ∂(∑ j, ν j) = ∑ j, ∫ x in A, x ∂ν j := by
    rw [show ∫ x in A, x ∂(∑ j, ν j) =
        ∫ x, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
          ∂((∑ j, ν j).restrict A) from rfl,
      rows_restrict_finsetSum ν hA]
    exact integral_finsetSum_measure (s := Finset.univ)
      (fun j _ => rows_integrableOn_id_ball (ν := ν j) hh)
  calc
    ∫ x in A, x ∂((∑ j, ν j).restrict {0}ᶜ)
        = ∫ x in A, x ∂(∑ j, ν j) :=
          rows_integral_restrict_compl_singleton_eq' hA (by simp)
            (rows_integrableOn_id_ball (ν := ∑ j, ν j) hh)
    _ = ∑ j, ∫ x in A, x ∂ν j := hrestrict

/-! ### Independent compound Poisson rows -/

/-- The product probability space carrying independent compound Poisson variables indexed by
`(n, j)`. -/
noncomputable def rows_compoundPoissonSpace {m : ℕ → ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : (n : ℕ) → Fin (m n) → Measure E) [∀ n j, IsFiniteMeasure (ν n j)] :
    Measure ((Σ n : ℕ, Fin (m n)) → E) :=
  Measure.infinitePi fun p : Σ n : ℕ, Fin (m n) => (ν p.1 p.2).compoundPoisson

/-- The product space of the compound Poisson rows is a probability space. -/
private lemma rows_isProbabilityMeasure_compoundPoissonSpace {m : ℕ → ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ν : (n : ℕ) → Fin (m n) → Measure E)
    [∀ n j, IsFiniteMeasure (ν n j)] :
    IsProbabilityMeasure (rows_compoundPoissonSpace ν) := by
  unfold rows_compoundPoissonSpace
  have : ∀ p : Σ n : ℕ, Fin (m n),
      IsProbabilityMeasure ((ν p.1 p.2).compoundPoisson) :=
    fun p => isProbabilityMeasure_compoundPoisson (ν p.1 p.2)
  infer_instance

/-- The `(n, j)`-coordinate on the product space of compound Poisson rows. -/
def rows_compoundPoissonArray {m : ℕ → ℕ} {E : Type*} :
    (n : ℕ) → Fin (m n) → ((Σ n : ℕ, Fin (m n)) → E) → E :=
  fun n j ω => ω ⟨n, j⟩

/-- The compound Poisson array has independent rows. -/
private lemma rows_iIndepFun_compoundPoissonArray {m : ℕ → ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ν : (n : ℕ) → Fin (m n) → Measure E)
    [∀ n j, IsFiniteMeasure (ν n j)] (n : ℕ) :
    iIndepFun (rows_compoundPoissonArray n) (rows_compoundPoissonSpace ν) := by
  have : ∀ p : Σ n : ℕ, Fin (m n),
      IsProbabilityMeasure ((ν p.1 p.2).compoundPoisson) :=
    fun p => isProbabilityMeasure_compoundPoisson (ν p.1 p.2)
  have hglobal : iIndepFun (fun p : Σ n : ℕ, Fin (m n) =>
      fun ω : (Σ n : ℕ, Fin (m n)) → E => ω p)
      (Measure.infinitePi fun p : Σ n : ℕ, Fin (m n) => (ν p.1 p.2).compoundPoisson) :=
    iIndepFun_infinitePi
      (P := fun p : Σ n : ℕ, Fin (m n) => (ν p.1 p.2).compoundPoisson)
      (X := fun _ : Σ n : ℕ, Fin (m n) => (id : E → E)) (fun _ => measurable_id)
  exact hglobal.precomp (g := fun j : Fin (m n) => (⟨n, j⟩ : Σ n' : ℕ, Fin (m n')))
    (fun a b hab => by cases hab; rfl)

/-- Each coordinate of the compound Poisson array has the prescribed compound Poisson law. -/
private lemma rows_hasLaw_compoundPoissonArray {m : ℕ → ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ν : (n : ℕ) → Fin (m n) → Measure E)
    [∀ n j, IsFiniteMeasure (ν n j)] (n : ℕ) (j : Fin (m n)) :
    HasLaw (rows_compoundPoissonArray n j) ((ν n j).compoundPoisson)
      (rows_compoundPoissonSpace ν) := by
  classical
  have : ∀ p : Σ n : ℕ, Fin (m n),
      IsProbabilityMeasure ((ν p.1 p.2).compoundPoisson) :=
    fun p => isProbabilityMeasure_compoundPoisson (ν p.1 p.2)
  let p : Σ n : ℕ, Fin (m n) := ⟨n, j⟩
  have h := measurePreserving_eval_infinitePi
    (fun p : Σ n : ℕ, Fin (m n) => (ν p.1 p.2).compoundPoisson) p
  exact h.hasLaw

/-- The characteristic function of the law of a sum of independent random vectors is the product
of the characteristic functions of their laws. -/
private lemma rows_charFun_prod_of_hasLaw_sum {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P) {ν : Measure E}
    (hν : HasLaw (fun ω => ∑ j, X j ω) ν P) (u : E) :
    charFun ν u = ∏ j, charFun (P.map (X j)) u := by
  rw [← hν.map_eq]
  simpa using congrFun (hind.charFun_map_fun_sum_eq_prod hX) u

/-- The Laplace transform of the law of a sum of independent random vectors is the product of
the Laplace transforms of their laws. -/
private lemma rows_laplaceTransform_prod_of_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {m : ℕ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasLaw (fun ω => ∑ j, X j ω) ν P) (u : EuclideanSpace ℝ (Fin d)) :
    laplaceTransform ν u = ∏ j, laplaceTransform (P.map (X j)) u := by
  have hmap : ∀ j, ∫ ω, Real.exp (-inner ℝ u (X j ω)) ∂P =
      laplaceTransform (P.map (X j)) u := by
    intro j
    rw [laplaceTransform]
    exact (integral_map (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
      (hX j) (by fun_prop)).symm
  calc
    laplaceTransform ν u = ∫ x, Real.exp (-inner ℝ u x) ∂(P.map (fun ω => ∑ j, X j ω)) := by
      rw [laplaceTransform, hν.map_eq]
    _ = ∫ ω, Real.exp (-inner ℝ u (∑ j, X j ω)) ∂P := by
      rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
        hν.aemeasurable (by fun_prop)]
    _ = ∫ ω, ∏ j, Real.exp (-inner ℝ u (X j ω)) ∂P := by
      congr 1
      ext ω
      rw [inner_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ = ∏ j, ∫ ω, Real.exp (-inner ℝ u (X j ω)) ∂P := by
      refine hind.integral_fun_prod_comp
        (f := fun (j : Fin m) (x : EuclideanSpace ℝ (Fin d)) => Real.exp (-inner ℝ u x)) hX ?_
      intro j
      exact (Real.continuous_exp.comp ((continuous_const.inner continuous_id).neg)).aestronglyMeasurable
    _ = ∏ j, laplaceTransform (P.map (X j)) u := by
      simp_rw [hmap]

/-- Punctured convergence only sees the restriction off the origin: for punctured tests, the
Lévy measures attached to finite families have the same integrals as the sums of the measures. -/
private lemma rows_lintegral_levyTripleOfFamily_apply {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : f 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂((rows_levyTripleOfFamily ν).levy) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j, ν j) := by
  have hlevy : (rows_levyTripleOfFamily ν).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hlevy]
  exact rows_lintegral_restrict_compl_singleton_eq (by simp [hf0])

/-- Punctured convergence of the Lévy measures attached to finite families of finite measures is
equivalent to that of the sums of the measures. -/
private lemma rows_tendstoPunctured_levyTripleOfFamily_iff {m : ℕ → ℕ}
    (ν : (n : ℕ) → Fin (m n) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ n j, IsFiniteMeasure (ν n j)] {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} :
    TendstoPunctured (fun n => (rows_levyTripleOfFamily (ν n)).levy) atTop ν₀ ↔
      TendstoPunctured (fun n => ∑ j, ν n j) atTop ν₀ := by
  have hpt : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ), f 0 = 0 →
      ∫⁻ x, ENNReal.ofReal (f x) ∂((rows_levyTripleOfFamily (ν n)).levy) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j, ν n j) :=
    fun n f hf0 => rows_lintegral_levyTripleOfFamily_apply (ν n) hf0
  constructor
  · intro h f hf
    have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
    have hlim := h f hf
    refine hlim.congr' ?_
    filter_upwards with n
    exact hpt n f hf0
  · intro h f hf
    have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
    have hlim := h f hf
    refine hlim.congr' ?_
    filter_upwards with n
    exact (hpt n f hf0).symm

/-- Punctured convergence only sees the restriction off the origin: for punctured tests, the
orthant Lévy measures attached to finite families have the same integrals as the sums of the
measures. -/
private lemma rows_lintegral_orthantPairOfFamily_apply {m : ℕ}
    (ν : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (ν j)]
    (hνsupp : ∀ j, (ν j) (nonnegOrthant d)ᶜ = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : f 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂((rows_orthantPairOfFamily ν hνsupp).levy) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j, ν j) := by
  have hlevy : (rows_orthantPairOfFamily ν hνsupp).levy = (∑ j, ν j).restrict {0}ᶜ := rfl
  rw [hlevy]
  exact rows_lintegral_restrict_compl_singleton_eq (by simp [hf0])

/-- Punctured convergence of the orthant Lévy measures attached to finite families of finite
measures is equivalent to that of the sums of the measures. -/
private lemma rows_tendstoPunctured_orthantPairOfFamily_iff {m : ℕ → ℕ}
    (ν : (n : ℕ) → Fin (m n) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ n j, IsFiniteMeasure (ν n j)]
    (hνsupp : ∀ n j, (ν n j) (nonnegOrthant d)ᶜ = 0)
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} :
    TendstoPunctured (fun n => (rows_orthantPairOfFamily (ν n) (hνsupp n)).levy) atTop ν₀ ↔
      TendstoPunctured (fun n => ∑ j, ν n j) atTop ν₀ := by
  have hpt : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ), f 0 = 0 →
      ∫⁻ x, ENNReal.ofReal (f x) ∂((rows_orthantPairOfFamily (ν n) (hνsupp n)).levy) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j, ν n j) :=
    fun n f hf0 => rows_lintegral_orthantPairOfFamily_apply (ν n) (hνsupp n) hf0
  constructor
  · intro h f hf
    have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
    have hlim := h f hf
    refine hlim.congr' ?_
    filter_upwards with n
    exact hpt n f hf0
  · intro h f hf
    have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
    have hlim := h f hf
    refine hlim.congr' ?_
    filter_upwards with n
    exact (hpt n f hf0).symm

/-! ### From random-variable convergence to weak convergence of the row laws -/

/-- Convergence in distribution is equivalent to weak convergence of the laws of the random
elements. -/
private lemma rows_tendstoInDistribution_iff_tendsto_probabilityMeasure {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    TendstoInDistribution X atTop Z (fun _ => P) P' ↔
      Tendsto (fun n => (P.map (X n)).toProbabilityMeasure) atTop
        (𝓝 (P'.map Z).toProbabilityMeasure) := by
  constructor
  · intro h
    exact h.tendsto
  · intro h
    exact ⟨fun n => (hX n).aemeasurable, hZ.aemeasurable, h⟩

/-- The Bochner integral of the identity over a ball after pushing forward a measure. -/
private lemma rows_setIntegral_map_id {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) {h : ℝ} :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂(P.map f) =
      ∫ ω in {ω | ‖f ω‖ ≤ h}, f ω ∂P := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  have hA : MeasurableSet A := rows_measurableSet_norm_le h
  calc
    ∫ x in A, x ∂(P.map f) = ∫ x, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
        ∂((P.map f).restrict A) := rfl
    _ = ∫ x, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
        ∂((P.restrict (f ⁻¹' A)).map f) := by rw [Measure.restrict_map hf hA]
    _ = ∫ ω, (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (f ω)
        ∂(P.restrict (f ⁻¹' A)) := by
          rw [integral_map hf.aemeasurable continuous_id.aestronglyMeasurable]
    _ = ∫ ω in {ω | ‖f ω‖ ≤ h}, f ω ∂P := rfl

/-- The Bochner integral of a product of two coordinates over a ball after pushing forward a
measure. -/
private lemma rows_setIntegral_map_coord_mul_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) {h : ℝ}
    (i k : Fin d) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x k ∂(P.map f) =
      ∫ ω in {ω | ‖f ω‖ ≤ h}, f ω i * f ω k ∂P := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i * x k
  have hA : MeasurableSet A := rows_measurableSet_norm_le h
  have hg_cont : Continuous g := by fun_prop
  calc
    ∫ x in A, g x ∂(P.map f) = ∫ x, g x ∂((P.map f).restrict A) := rfl
    _ = ∫ x, g x ∂((P.restrict (f ⁻¹' A)).map f) := by rw [Measure.restrict_map hf hA]
    _ = ∫ ω, g (f ω) ∂(P.restrict (f ⁻¹' A)) := by
          rw [integral_map hf.aemeasurable hg_cont.aestronglyMeasurable]
    _ = ∫ ω in {ω | ‖f ω‖ ≤ h}, f ω i * f ω k ∂P := rfl

/-! ### Corollary 7.9 -/

section IIDArray

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 7.9, with the convergence-of-exponents supplier as a hypothesis:
convergence of the row sums of an i.i.d. array to an infinitely divisible vector. -/
theorem IsIIDArray.tendstoInDistribution_iff_of
    (hlevy : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u)) →
      (∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u)) →
      ∀ {h : ℝ}, 0 < h → T₀.levy {x | ‖x‖ = h} = 0 →
        (Tendsto μ atTop (𝓝 μ₀) ↔
          Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
            Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
            TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy))
    (hiid : IsIIDArray ξ P) {T : LevyTriple d}
    (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy ∧
        Tendsto (fun n ↦ (fun i k ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P :
          Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
          (𝓝 (T.truncDrift h)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let ν : (n : ℕ) → Fin (m n) → Measure E := fun n j => P.map (ξ n j)
  let Pc : Measure ((Σ n : ℕ, Fin (m n)) → E) := rows_compoundPoissonSpace ν
  have hPc : IsProbabilityMeasure Pc := rows_isProbabilityMeasure_compoundPoissonSpace ν
  let ξ' : (n : ℕ) → Fin (m n) → ((Σ n : ℕ, Fin (m n)) → E) → E :=
    fun n j => rows_compoundPoissonArray n j
  have hindep : ∀ n, iIndepFun (ξ' n) Pc :=
    fun n => rows_iIndepFun_compoundPoissonArray ν n
  have hlaw : ∀ n j, HasLaw (ξ' n j) ((P.map (ξ n j)).compoundPoisson) Pc :=
    fun n j => rows_hasLaw_compoundPoissonArray ν n j
  let μ : ℕ → ProbabilityMeasure E := fun n =>
    (P.map (fun ω => ∑ j, ξ n j ω)).toProbabilityMeasure
  have hμ : ∀ n, HasLaw (fun ω => ∑ j, ξ n j ω) (μ n) P := by
    intro n
    exact hasLaw_map
      (Finset.measurable_sum Finset.univ fun j _ => hiid.measurable n j).aemeasurable
  let μ' : ℕ → ProbabilityMeasure E := fun n =>
    (Pc.map (fun ω => ∑ j, ξ' n j ω)).toProbabilityMeasure
  have hμ' : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ' n) Pc := by
    intro n
    exact hasLaw_map
      (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply (⟨n, j⟩ : Σ n : ℕ, Fin (m n)))).aemeasurable
  let μ₀ : ProbabilityMeasure E := (P'.map Z).toProbabilityMeasure
  let T' : ℕ → LevyTriple d := fun n => rows_levyTripleOfFamily (fun j : Fin (m n) => ν n j)
  have hT' : ∀ n u, charFun (μ' n : Measure E) u = cexp (levyExponent (T' n) u) := by
    intro n u
    have hprod := rows_charFun_prod_of_hasLaw_sum (P := Pc) (X := ξ' n)
      (fun j => (hlaw n j).aemeasurable) (hindep n) (hμ' n) u
    have hterm : ∀ j : Fin (m n),
        charFun (Pc.map (ξ' n j)) u =
          cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ n j))) := by
      intro j
      rw [(hlaw n j).map_eq, charFun_compoundPoisson]
    calc
      charFun (μ' n : Measure E) u = ∏ j, charFun (Pc.map (ξ' n j)) u := hprod
      _ = ∏ j, cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ n j))) :=
            Finset.prod_congr rfl fun j _ => hterm j
      _ = cexp (∑ j, ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ n j))) := by
            rw [← Complex.exp_sum]
      _ = cexp (levyExponent (T' n) u) := by
            congr 1
            exact (rows_levyExponent_rows_levyTripleOfFamily
              (fun j : Fin (m n) => ν n j) u).symm
  have hT0 : ∀ u, charFun (μ₀ : Measure E) u = cexp (levyExponent T u) := by
    intro u
    exact charFun_eq_cexp_levyExponent hT u
  have hlevy_app := hlevy (μ := μ') (μ₀ := μ₀) (T := T') (T₀ := T) hT' hT0 hh hsphere
  have hsub : SubseqEquiv μ μ' := subseqEquiv_compoundPoisson_of_iid hiid hindep hlaw hμ hμ'
  have hiff_mu : Tendsto μ atTop (𝓝 μ₀) ↔ Tendsto μ' atTop (𝓝 μ₀) := by
    simpa using hsub id strictMono_id μ₀
  have hTD : TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      Tendsto μ atTop (𝓝 μ₀) := by
    have hX : ∀ n, Measurable (fun ω => ∑ j, ξ n j ω) :=
      fun n => Finset.measurable_sum Finset.univ fun j _ => hiid.measurable n j
    have h := rows_tendstoInDistribution_iff_tendsto_probabilityMeasure
      (X := fun n ω => ∑ j, ξ n j ω) (Z := Z) (P := P) (P' := P') hX hZ
    simpa [μ, μ₀] using h
  have hlevy_conv : TendstoPunctured (fun n ↦ (T' n).levy) atTop T.levy ↔
      TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy :=
    rows_tendstoPunctured_levyTripleOfFamily_iff ν
  have hcov_eq : ∀ n, (T' n).truncCov h =
      fun i k => ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P := by
    intro n
    dsimp [T', ν]
    rw [rows_truncCov_rows_levyTripleOfFamily (fun j : Fin (m n) => P.map (ξ n j)) hh.le]
    funext i k
    exact Finset.sum_congr rfl fun j _ =>
      rows_setIntegral_map_coord_mul_coord (P := P) (f := ξ n j) (hiid.measurable n j) i k
  have hdrift_eq : ∀ n, (T' n).truncDrift h =
      ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P := by
    intro n
    dsimp [T', ν]
    rw [rows_truncDrift_rows_levyTripleOfFamily (fun j : Fin (m n) => P.map (ξ n j)) hh]
    exact Finset.sum_congr rfl fun j _ =>
      rows_setIntegral_map_id (P := P) (f := ξ n j) (hiid.measurable n j)
  have hcov_iff : Tendsto (fun n ↦ (T' n).truncCov h) atTop (𝓝 (T.truncCov h)) ↔
      Tendsto (fun n ↦ (fun i k ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P :
        Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) := by
    have hfun : (fun n ↦ (T' n).truncCov h) =
        fun n ↦ (fun i k ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P :
          Matrix (Fin d) (Fin d) ℝ) := funext hcov_eq
    rw [hfun]
    exact Iff.rfl
  have hdrift_iff : Tendsto (fun n ↦ (T' n).truncDrift h) atTop (𝓝 (T.truncDrift h)) ↔
      Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
        (𝓝 (T.truncDrift h)) := by
    have hfun : (fun n ↦ (T' n).truncDrift h) =
        fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P := funext hdrift_eq
    rw [hfun]
  have hcomb : Tendsto μ atTop (𝓝 μ₀) ↔
      (TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy ∧
        Tendsto (fun n ↦ (fun i k ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P :
          Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
          (𝓝 (T.truncDrift h))) := by
    rw [hiff_mu, hlevy_app, hlevy_conv, hcov_iff, hdrift_iff]
    constructor
    · rintro ⟨hcov, hdrift, hpunct⟩
      exact ⟨hpunct, hcov, hdrift⟩
    · rintro ⟨hpunct, hcov, hdrift⟩
      exact ⟨hcov, hdrift, hpunct⟩
  exact hTD.trans hcomb

end IIDArray

/-! ### Support of Poisson integrals on the nonnegative orthant -/

/-- A Poisson process with zero intensity on a measurable set takes the value zero there almost
surely. -/
private lemma rows_poisson_ae_compl_eq_zero {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Measure S} {ν : Measure S}
    (hη : IsPoissonProcess η ν P) {B : Set S} (hB : MeasurableSet B) (hνB : ν B = 0) :
    ∀ᵐ ω ∂P, η ω B = 0 := by
  have hLaw := hη.hasLaw_apply B hB (by rw [hνB]; exact ENNReal.zero_ne_top)
  rw [hνB] at hLaw
  simp only [ENNReal.toNNReal_zero] at hLaw
  have hae_map : ∀ᵐ (n : ℕ) ∂(poissonMeasure (0 : ℝ≥0)), (n : ℝ≥0∞) = 0 := by
    rw [ae_iff]
    have hset : {n : ℕ | ¬ (n : ℝ≥0∞) = 0} = ({0} : Set ℕ)ᶜ := by
      ext n
      simp [Nat.cast_eq_zero]
    rw [hset]
    have h1 : poissonMeasure (0 : ℝ≥0) {0} = 1 := by
      rw [poissonMeasure_singleton]
      simp
    rw [measure_compl (measurableSet_singleton (0 : ℕ)) (measure_ne_top _ _), h1, measure_univ,
      tsub_self]
  have hset0 : MeasurableSet {x : ℝ≥0∞ | x = 0} := by simp
  refine (hLaw.ae_iff (p := fun y : ℝ≥0∞ => y = 0)
    (measurableSet_setOfPred.mp hset0)).mpr ?_
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure (0 : ℝ≥0)))
    hset0]
  simpa [Set.mem_ofPred_eq] using hae_map

/-- A measure with orthant characteristics is supported on the closed nonnegative orthant. -/
private lemma rows_compl_eq_zero_of_hasOrthantCharacteristics {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : OrthantPair d}
    (h : HasOrthantCharacteristics μ T) :
    μ (nonnegOrthant d)ᶜ = 0 := by
  rcases h with ⟨Ω, mΩ, P, η, hP, hη, hLaw⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := nonnegOrthant d
  have hS : MeasurableSet S := Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet
  have hηcompl : ∀ᵐ ω ∂P, η ω Sᶜ = 0 :=
    rows_poisson_ae_compl_eq_zero hη hS.compl T.levy_compl
  have hcoord_nonneg : ∀ᵐ ω ∂P, ∀ i : Fin d, 0 ≤ (∫ x, x ∂η ω) i := by
    filter_upwards [hηcompl] with ω hω i
    by_cases hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η ω)
    · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      have hinner : ⟪e, ∫ x, x ∂η ω⟫ = (∫ x, x ∂η ω) i := by
        simp [e, EuclideanSpace.inner_single_left]
      have hcomm := ContinuousLinearMap.integral_comp_comm (L := innerSL ℝ e) hint
      have hcomm' : ⟪e, ∫ x, x ∂η ω⟫ = ∫ x, innerSL ℝ e x ∂η ω := by
        simpa using hcomm.symm
      have hcoord : (∫ x, x ∂η ω) i = ∫ x, x i ∂η ω := by
        rw [← hinner]
        calc
          ⟪e, ∫ x, x ∂η ω⟫ = ∫ x, innerSL ℝ e x ∂η ω := hcomm'
          _ = ∫ x, x i ∂η ω := by
                refine integral_congr_ae ?_
                filter_upwards with x
                simp [e, EuclideanSpace.inner_single_left]
      rw [hcoord]
      have hae_nonneg : ∀ᵐ x ∂η ω, 0 ≤ x i := by
        rw [ae_iff]
        have hsub : {x : EuclideanSpace ℝ (Fin d) | ¬ 0 ≤ x i} ⊆ Sᶜ := by
          intro x hx
          change ¬ ∀ j, 0 ≤ x j
          exact fun hall => hx (hall i)
        exact measure_mono_null hsub (by rw [hω])
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_nonneg] with x hx
      exact hx
    · have h0 : ∫ x, x ∂η ω = 0 := integral_undef hint
      simp [h0]
  have hae : ∀ᵐ ω ∂P, T.drift + ∫ x, x ∂η ω ∈ S := by
    filter_upwards [hcoord_nonneg] with ω hω i
    simp only [PiLp.add_apply]
    exact add_nonneg (T.drift_mem i) (hω i)
  have hX_meas : AEMeasurable (fun ω => T.drift + ∫ x, x ∂η ω) P := hLaw.aemeasurable
  have hcompl_X : P {ω | T.drift + ∫ x, x ∂η ω ∉ S} = 0 := by
    rwa [ae_iff] at hae
  rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hX_meas hS.compl]
  exact hcompl_X

/-! ### The one-dimensional Euclidean embedding -/

/-- `toEuclideanOne` is continuous. -/
private lemma rows_continuous_toEuclideanOne : Continuous toEuclideanOne := by
  have hfun : toEuclideanOne =
      (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ∘ Pi.single (0 : Fin 1) := rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (by
    refine continuous_pi fun i => ?_
    fin_cases i
    exact continuous_id)

/-- The inverse of `toEuclideanOne` on `ℝ¹`, given by the zeroth coordinate. -/
def rows_invToEuclideanOne (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

/-- The inverse of `toEuclideanOne` is continuous. -/
private lemma rows_continuous_invToEuclideanOne : Continuous rows_invToEuclideanOne := by
  change Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0
  fun_prop

/-- `toEuclideanOne` is a left inverse of `rows_invToEuclideanOne`. -/
private lemma rows_toEuclideanOne_invToEuclideanOne (v : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanOne (rows_invToEuclideanOne v) = v := by
  ext i
  fin_cases i
  simp [rows_invToEuclideanOne, toEuclideanOne]

/-- `toEuclideanOne` is a right inverse of `rows_invToEuclideanOne`. -/
private lemma rows_invToEuclideanOne_toEuclideanOne (x : ℝ) :
    rows_invToEuclideanOne (toEuclideanOne x) = x := by
  simp [rows_invToEuclideanOne, toEuclideanOne]

/-- `toEuclideanOne` preserves norm. -/
private lemma rows_toEuclideanOne_norm (x : ℝ) : ‖toEuclideanOne x‖ = |x| := by
  rw [toEuclideanOne, PiLp.norm_single]
  simp

/-- `toEuclideanOne` preserves zero. -/
private lemma rows_toEuclideanOne_zero : toEuclideanOne (0 : ℝ) = 0 := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

/-- `toEuclideanOne` commutes with negation. -/
private lemma rows_toEuclideanOne_neg (x : ℝ) : toEuclideanOne (-x) = -toEuclideanOne x := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

/-- `toEuclideanOne` commutes with addition. -/
private lemma rows_toEuclideanOne_add (x y : ℝ) :
    toEuclideanOne (x + y) = toEuclideanOne x + toEuclideanOne y := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

/-- `toEuclideanOne` commutes with finite sums. -/
private lemma rows_toEuclideanOne_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    toEuclideanOne (∑ i ∈ s, f i) = ∑ i ∈ s, toEuclideanOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rows_toEuclideanOne_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rows_toEuclideanOne_add, ih]

/-- A nonnegative real number maps into the nonnegative orthant of `ℝ¹`. -/
private lemma rows_toEuclideanOne_mem_nonnegOrthant {x : ℝ} (hx : 0 ≤ x) :
    toEuclideanOne x ∈ nonnegOrthant 1 := by
  intro i
  fin_cases i
  simpa [toEuclideanOne] using hx

/-- Squaring tends to cocompact along cocompact on `ℝ`. -/
private lemma rows_tendsto_sq_cocompact :
    Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop]
  have htop : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hbot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
    have := htop.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq] using this
  have hsup : Tendsto (fun x : ℝ => x ^ 2) (atBot ⊔ atTop) atTop := hbot.sup htop
  exact hsup.mono_right le_sup_right

/-- Negation tends to cocompact along cocompact on `ℝ`. -/
private lemma rows_tendsto_neg_cocompact :
    Tendsto (fun x : ℝ => -x) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop]
  have h := (tendsto_neg_atBot_atTop (G := ℝ)).sup_sup (tendsto_neg_atTop_atBot (G := ℝ))
  simpa [sup_comm] using h

/-- Absolute value tends to `atTop` along `cocompact` on `ℝ`. -/
private lemma rows_tendsto_abs_cocompact_atTop :
    Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  have htop : Tendsto (fun y : ℝ => |y|) atTop atTop := by
    refine (tendsto_id (α := ℝ) : Tendsto (fun y : ℝ => y) atTop atTop).congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
    exact (abs_of_nonneg hy).symm
  have hbot : Tendsto (fun y : ℝ => |y|) atBot atTop := by
    refine tendsto_neg_atBot_atTop.congr' ?_
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with y hy
    exact (abs_of_nonpos hy).symm
  exact hbot.sup htop

/-- `toEuclideanOne` tends to cocompact along cocompact. -/
private lemma rows_tendsto_toEuclideanOne_cocompact :
    Tendsto toEuclideanOne (cocompact ℝ) (cocompact (EuclideanSpace ℝ (Fin 1))) := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  refine Filter.mem_cocompact.mpr ⟨toEuclideanOne ⁻¹' K, ?_, ?_⟩
  · have hKimg : rows_invToEuclideanOne '' K = toEuclideanOne ⁻¹' K := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rw [Set.mem_preimage, ← hyx, rows_toEuclideanOne_invToEuclideanOne]
        exact hy
      · intro hx
        exact ⟨toEuclideanOne x, hx, rows_invToEuclideanOne_toEuclideanOne x⟩
    rw [← hKimg]
    exact hK.image rows_continuous_invToEuclideanOne
  · intro x hx
    exact hKs hx

/-- `rows_invToEuclideanOne` tends to cocompact along cocompact. -/
private lemma rows_tendsto_invToEuclideanOne_cocompact :
    Tendsto rows_invToEuclideanOne (cocompact (EuclideanSpace ℝ (Fin 1))) (cocompact ℝ) := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  have hpre : {v : EuclideanSpace ℝ (Fin 1) | rows_invToEuclideanOne v ∈ K} =
      toEuclideanOne '' K := by
    ext v
    constructor
    · intro hv
      refine ⟨rows_invToEuclideanOne v, hv, ?_⟩
      exact rows_toEuclideanOne_invToEuclideanOne v
    · rintro ⟨y, hy, rfl⟩
      simpa [rows_invToEuclideanOne, toEuclideanOne] using hy
  refine Filter.mem_cocompact.mpr
    ⟨{v : EuclideanSpace ℝ (Fin 1) | rows_invToEuclideanOne v ∈ K}, ?_, ?_⟩
  · rw [hpre]
    exact hK.image rows_continuous_toEuclideanOne
  · intro v hv
    apply hKs
    simpa using hv

/-- A punctured test composed with `toEuclideanOne` is a punctured test on `ℝ`. -/
private lemma rows_isPuncturedTest_comp_toEuclideanOne {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IsPuncturedTest f) : IsPuncturedTest (fun x : ℝ => f (toEuclideanOne x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.continuous.comp rows_continuous_toEuclideanOne
  · intro x
    exact hf.nonneg _
  · have hcont : Tendsto toEuclideanOne (𝓝 (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      simpa [rows_toEuclideanOne_zero] using rows_continuous_toEuclideanOne.tendsto (0 : ℝ)
    exact hcont.eventually hf.eventually_eq_zero
  · obtain ⟨l, hl⟩ := hf.tendsto_cocompact
    exact ⟨l, hl.comp rows_tendsto_toEuclideanOne_cocompact⟩

/-- A punctured test composed with `rows_invToEuclideanOne` is a punctured test on `ℝ¹`. -/
private lemma rows_isPuncturedTest_comp_invToEuclideanOne {f : ℝ → ℝ}
    (hf : IsPuncturedTest f) :
    IsPuncturedTest (fun v : EuclideanSpace ℝ (Fin 1) => f (rows_invToEuclideanOne v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.continuous.comp rows_continuous_invToEuclideanOne
  · intro v
    exact hf.nonneg _
  · have hcont : Tendsto rows_invToEuclideanOne (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) (𝓝 (0 : ℝ)) := by
      have h := rows_continuous_invToEuclideanOne.tendsto (0 : EuclideanSpace ℝ (Fin 1))
      simpa [rows_invToEuclideanOne] using h
    exact hcont.eventually hf.eventually_eq_zero
  · obtain ⟨l, hl⟩ := hf.tendsto_cocompact
    exact ⟨l, hl.comp rows_tendsto_invToEuclideanOne_cocompact⟩

/-- Punctured convergence on `ℝ` is equivalent to punctured convergence on `ℝ¹` under
`toEuclideanOne`. -/
private lemma rows_tendstoPunctured_toEuclideanOne_iff {μ : ℕ → Measure ℝ} {ν : Measure ℝ} :
    TendstoPunctured μ atTop ν ↔
      TendstoPunctured (fun n => (μ n).map toEuclideanOne) atTop (ν.map toEuclideanOne) := by
  constructor
  · intro h f hf
    have hcomp : IsPuncturedTest (fun x : ℝ => f (toEuclideanOne x)) :=
      rows_isPuncturedTest_comp_toEuclideanOne hf
    have hlim := h (fun x : ℝ => f (toEuclideanOne x)) hcomp
    have hmap (ρ : Measure ℝ) :
        ∫⁻ v : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (f v) ∂(ρ.map toEuclideanOne) =
          ∫⁻ x : ℝ, ENNReal.ofReal (f (toEuclideanOne x)) ∂ρ := by
      have hmeas : Measurable fun v : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (f v) :=
        ENNReal.continuous_ofReal.measurable.comp hf.continuous.measurable
      exact lintegral_map (f := fun v : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (f v))
        (g := toEuclideanOne) hmeas rows_continuous_toEuclideanOne.measurable
    simpa [hmap] using hlim
  · intro h f hf
    have hcomp : IsPuncturedTest (fun v : EuclideanSpace ℝ (Fin 1) => f (rows_invToEuclideanOne v)) :=
      rows_isPuncturedTest_comp_invToEuclideanOne hf
    have hlim := h (fun v : EuclideanSpace ℝ (Fin 1) => f (rows_invToEuclideanOne v)) hcomp
    have hmap (ρ : Measure ℝ) :
        ∫⁻ v : EuclideanSpace ℝ (Fin 1),
            ENNReal.ofReal (f (rows_invToEuclideanOne v)) ∂(ρ.map toEuclideanOne) =
          ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ := by
      have hmeas : Measurable fun v : EuclideanSpace ℝ (Fin 1) =>
          ENNReal.ofReal (f (rows_invToEuclideanOne v)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (hf.continuous.measurable.comp rows_continuous_invToEuclideanOne.measurable)
      rw [lintegral_map (f := fun v : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal (f (rows_invToEuclideanOne v))) (g := toEuclideanOne)
        hmeas rows_continuous_toEuclideanOne.measurable]
      refine lintegral_congr_ae ?_
      filter_upwards with x
      simp [rows_invToEuclideanOne_toEuclideanOne]
    simpa [hmap] using hlim

/-- Convergence in distribution on `ℝ` is equivalent to convergence in distribution on `ℝ¹`
under `toEuclideanOne`. -/
private lemma rows_tendstoInDistribution_toEuclideanOne_iff {Ω Ω₁ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] {P : Measure Ω} {P₁ : Measure Ω₁} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₁] {X : ℕ → Ω → ℝ} {Z : Ω₁ → ℝ} :
    TendstoInDistribution X atTop Z (fun _ => P) P₁ ↔
      TendstoInDistribution (fun n ω => toEuclideanOne (X n ω)) atTop
        (fun ω => toEuclideanOne (Z ω)) (fun _ => P) P₁ := by
  constructor
  · intro h
    exact h.continuous_comp rows_continuous_toEuclideanOne
  · intro h
    have h1 := h.continuous_comp rows_continuous_invToEuclideanOne
    refine h1.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · simp [rows_invToEuclideanOne_toEuclideanOne]
    · simp [rows_invToEuclideanOne_toEuclideanOne]

/-- A null array of real random variables remains a null array after applying `toEuclideanOne`. -/
private lemma rows_isNullArray_toEuclideanOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ} (hnull : IsNullArray ξ P) :
    IsNullArray (fun n j ω => toEuclideanOne (ξ n j ω)) P := by
  refine ⟨?_, ?_, ?_⟩
  · intro n j
    exact rows_continuous_toEuclideanOne.measurable.comp (hnull.measurable n j)
  · intro n
    exact (hnull.iIndepFun_row n).comp (fun _ => toEuclideanOne)
      (fun _ => rows_continuous_toEuclideanOne.measurable)
  · have hnorm : ∀ x : ℝ, ‖toEuclideanOne x‖ₑ = ‖x‖ₑ := by
      intro x
      rw [← ofReal_norm, ← ofReal_norm, rows_toEuclideanOne_norm, Real.norm_eq_abs]
    have hle : ∀ n, (⨆ j, ∫⁻ ω, min ‖toEuclideanOne (ξ n j ω)‖ₑ 1 ∂P) ≤
        (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) := by
      intro n
      refine iSup_le fun j => ?_
      calc
        ∫⁻ ω, min ‖toEuclideanOne (ξ n j ω)‖ₑ 1 ∂P =
            ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := by
              refine lintegral_congr fun ω => ?_
              rw [hnorm]
        _ ≤ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P :=
              le_ciSup (f := fun j : Fin (m n) => ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P)
                (Set.finite_range _).bddAbove j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hnull.tendsto_iSup_lintegral (Eventually.of_forall fun n => by simp)
      (Eventually.of_forall hle)

/-- The squares of a null array of real random variables form a null array. -/
private lemma rows_isNullArray_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ} (hnull : IsNullArray ξ P) :
    IsNullArray (fun n j ω => ξ n j ω ^ 2) P := by
  refine ⟨?_, ?_, ?_⟩
  · intro n j
    exact (hnull.measurable n j).pow_const 2
  · intro n
    exact (hnull.iIndepFun_row n).comp (fun _ : Fin (m n) => fun x : ℝ => x ^ 2)
      (fun _ => by fun_prop)
  · have hmin : ∀ x : ℝ, min ‖x ^ 2‖ₑ 1 ≤ min ‖x‖ₑ 1 := by
      intro x
      have hsq : ‖x ^ 2‖ₑ = ‖x‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          show |x ^ 2| = |x| ^ 2 by rw [pow_two, abs_mul, pow_two],
          ENNReal.ofReal_pow (abs_nonneg x)]
      rw [hsq]
      by_cases hx : ‖x‖ₑ ≤ 1
      · have hsquare : ‖x‖ₑ ^ 2 ≤ ‖x‖ₑ := by
          simpa [pow_two] using mul_le_mul_of_nonneg_left hx (zero_le)
        rw [min_eq_left (hsquare.trans hx), min_eq_left hx]
        exact hsquare
      · have hx1 : 1 ≤ ‖x‖ₑ := le_of_not_ge hx
        rw [min_eq_right hx1]
        exact min_le_right _ _
    have hle : ∀ n, (⨆ j, ∫⁻ ω, min ‖ξ n j ω ^ 2‖ₑ 1 ∂P) ≤
        (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) := by
      intro n
      refine iSup_le fun j => ?_
      calc
        ∫⁻ ω, min ‖ξ n j ω ^ 2‖ₑ 1 ∂P ≤ ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P :=
          lintegral_mono fun ω => hmin (ξ n j ω)
        _ ≤ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P :=
              le_ciSup (f := fun j : Fin (m n) => ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P)
                (Set.finite_range _).bddAbove j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hnull.tendsto_iSup_lintegral (Eventually.of_forall fun n => by simp)
      (Eventually.of_forall hle)

/-! ### Symmetry, cut-offs and punctured convergence of squares -/

/-- The integral of the identity over a symmetric measurable set against a symmetric measure
vanishes. -/
private lemma rows_integral_id_eq_zero_of_symmetric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E}
    (hν : ν.map (fun x : E => -x) = ν) {A : Set E} (hA : MeasurableSet A)
    (hAsymm : ∀ x, x ∈ A ↔ -x ∈ A) :
    ∫ x in A, x ∂ν = 0 := by
  let g : E → E := A.indicator (fun x => x)
  have hg_meas : Measurable g := measurable_id.indicator hA
  have hchange : ∫ x, g x ∂ν = ∫ x, g (-x) ∂ν := by
    calc
      ∫ x, g x ∂ν = ∫ x, g x ∂(ν.map (fun x : E => -x)) := by rw [hν]
      _ = ∫ x, g (-x) ∂ν := integral_map continuous_neg.measurable.aemeasurable
            (by rw [hν]; exact hg_meas.aestronglyMeasurable)
  have hneg_g : ∀ x, g (-x) = -g x := by
    intro x
    by_cases hx : x ∈ A
    · have hnx : -x ∈ A := (hAsymm x).mp hx
      simp [g, hx, hnx]
    · have hnx : -x ∉ A := by
        intro h
        exact hx ((hAsymm x).mpr h)
      simp [g, hx, hnx]
  have hneg_int : ∫ x, g (-x) ∂ν = -∫ x, g x ∂ν := by
    simp_rw [hneg_g]
    exact integral_neg g
  have h := hchange.trans hneg_int
  rw [show ∫ x in A, x ∂ν = ∫ x, g x ∂ν from by rw [← integral_indicator hA]]
  have hI : ∫ x, g x ∂ν = -(∫ x, g x ∂ν) := h
  have hsum : (∫ x, g x ∂ν) + (∫ x, g x ∂ν) = 0 := by
    nth_rewrite 2 [hI]
    rw [add_neg_cancel]
  have h2 : (2 : ℝ) • (∫ x, g x ∂ν) = 0 := by
    rw [two_smul]
    exact hsum
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The Bochner integral of the identity over an interval after pushing forward a real
measure. -/
private lemma rows_setIntegral_map_id_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {h : ℝ} :
    ∫ x in {x : ℝ | |x| ≤ h}, x ∂(P.map f) =
      ∫ ω in {ω | |f ω| ≤ h}, f ω ∂P := by
  let A : Set ℝ := {x | |x| ≤ h}
  have hA : MeasurableSet A := (isClosed_le continuous_abs continuous_const).measurableSet
  calc
    ∫ x in A, x ∂(P.map f) = ∫ x, (id : ℝ → ℝ) x ∂((P.map f).restrict A) := rfl
    _ = ∫ x, (id : ℝ → ℝ) x ∂((P.restrict (f ⁻¹' A)).map f) := by rw [Measure.restrict_map hf hA]
    _ = ∫ ω, (id : ℝ → ℝ) (f ω) ∂(P.restrict (f ⁻¹' A)) := by
          rw [integral_map hf.aemeasurable continuous_id.aestronglyMeasurable]
    _ = ∫ ω in {ω | |f ω| ≤ h}, f ω ∂P := rfl

/-- The truncated mean of a symmetric real random variable vanishes. -/
private lemma rows_truncated_mean_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {h : ℝ} (hf : Measurable f)
    (hsymm : IdentDistrib f (fun ω => -f ω) P P) :
    ∫ ω in {ω | |f ω| ≤ h}, f ω ∂P = 0 := by
  have hmap_neg : (P.map f).map (fun x : ℝ => -x) = P.map f := by
    calc
      (P.map f).map (fun x : ℝ => -x) = P.map (fun ω => -f ω) := by
        rw [Measure.map_map continuous_neg.measurable hf]
        rfl
      _ = P.map f := hsymm.map_eq.symm
  let A : Set ℝ := {x | |x| ≤ h}
  have hAmeas : MeasurableSet A := (isClosed_le continuous_abs continuous_const).measurableSet
  have hAsymm : ∀ x, x ∈ A ↔ -x ∈ A := by
    intro x
    simp [A, abs_neg]
  have hint := rows_integral_id_eq_zero_of_symmetric hmap_neg hAmeas hAsymm
  rw [← rows_setIntegral_map_id_real (P := P) (f := f) hf (h := h)]
  exact hint

/-- A Lévy measure admits a positive sphere radius of zero mass. -/
private lemma rows_exists_good_sphere_cutoff {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    ∃ h : ℝ, 0 < h ∧ ν {x | ‖x‖ = h} = 0 := by
  have hSigma : SigmaFinite ν := sigmaFinite_of_isLevyMeasure hν
  have hS : Set.Countable {t : ℝ | 0 < ν {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = t}} :=
    Measure.countable_meas_level_set_pos (μ := ν) (g := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)
      continuous_norm.measurable
  by_contra hno
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | 0 < ν {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = t}} := by
    intro t ht
    have hne : ν {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = t} ≠ 0 := by
      intro hzero
      exact hno ⟨t, ht.1, hzero⟩
    exact pos_iff_ne_zero.mpr hne
  have hIoo : (Set.Ioo (0 : ℝ) 1).Countable := hS.mono hsub
  exact (by norm_num : ¬ ((1 : ℝ) ≤ 0)) (Cardinal.Real.Ioo_countable_iff.mp hIoo)

/-- For symmetric measures, punctured convergence is equivalent to punctured convergence of the
pushforwards under the square map. -/
private lemma rows_tendstoPunctured_sq_iff {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hμsymm : ∀ n, (μ n).map (fun x : ℝ => -x) = μ n)
    (hνsymm : ν.map (fun x : ℝ => -x) = ν) :
    TendstoPunctured μ atTop ν ↔
      TendstoPunctured (fun n => (μ n).map (fun x : ℝ => x ^ 2)) atTop
        (ν.map (fun x : ℝ => x ^ 2)) := by
  constructor
  · intro h g hg
    let f : ℝ → ℝ := fun x => g (x ^ 2)
    have hf : IsPuncturedTest f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hg.continuous.comp (by fun_prop : Continuous fun x : ℝ => x ^ 2)
      · intro x
        exact hg.nonneg _
      · have hsq_tendsto : Tendsto (fun x : ℝ => x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_pow 2 : Continuous fun x : ℝ => x ^ 2).tendsto 0
        exact hsq_tendsto.eventually hg.eventually_eq_zero
      · obtain ⟨l, hl⟩ := hg.tendsto_cocompact
        exact ⟨l, hl.comp rows_tendsto_sq_cocompact⟩
    have hlim := h f hf
    have hmap (ρ : Measure ℝ) :
        ∫⁻ y : ℝ, ENNReal.ofReal (g y) ∂(ρ.map (fun x : ℝ => x ^ 2)) =
          ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ := by
      have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (g y) :=
        ENNReal.continuous_ofReal.measurable.comp hg.continuous.measurable
      exact lintegral_map (f := fun y : ℝ => ENNReal.ofReal (g y))
        (g := fun x : ℝ => x ^ 2) hmeas (by fun_prop : Measurable fun x : ℝ => x ^ 2)
    rw [(hmap ν).symm] at hlim
    refine hlim.congr' ?_
    filter_upwards with n
    exact (hmap (μ n)).symm
  · intro h f hf
    let g : ℝ → ℝ := fun y => (f (Real.sqrt |y|) + f (-Real.sqrt |y|)) / 2
    have hsqrt_tendsto : Tendsto (fun y : ℝ => Real.sqrt |y|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun y : ℝ => Real.sqrt |y| :=
        Real.continuous_sqrt.comp continuous_abs
      simpa using hcont.tendsto 0
    have hneg_sqrt_tendsto : Tendsto (fun y : ℝ => -Real.sqrt |y|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hsqrt_tendsto.neg
    have hg : IsPuncturedTest g := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hcont1 : Continuous fun y : ℝ => f (Real.sqrt |y|) :=
          hf.continuous.comp (Real.continuous_sqrt.comp continuous_abs)
        have hcont2 : Continuous fun y : ℝ => f (-Real.sqrt |y|) :=
          hf.continuous.comp (continuous_neg.comp (Real.continuous_sqrt.comp continuous_abs))
        exact (hcont1.add hcont2).div_const 2
      · intro y
        exact div_nonneg (add_nonneg (hf.nonneg _) (hf.nonneg _)) (by norm_num)
      · filter_upwards [hsqrt_tendsto.eventually hf.eventually_eq_zero,
          hneg_sqrt_tendsto.eventually hf.eventually_eq_zero] with y hy1 hy2
        simp [g, hy1, hy2]
      · obtain ⟨l, hl⟩ := hf.tendsto_cocompact
        have hsqrt_cocomp : Tendsto (fun y : ℝ => Real.sqrt |y|) (cocompact ℝ) (cocompact ℝ) :=
          (Real.tendsto_sqrt_atTop.comp rows_tendsto_abs_cocompact_atTop).mono_right
            atTop_le_cocompact
        have hneg_sqrt_cocomp : Tendsto (fun y : ℝ => -Real.sqrt |y|) (cocompact ℝ)
            (cocompact ℝ) :=
          rows_tendsto_neg_cocompact.comp hsqrt_cocomp
        have h1 : Tendsto (fun y : ℝ => f (Real.sqrt |y|)) (cocompact ℝ) (𝓝 l) :=
          hl.comp hsqrt_cocomp
        have h2 : Tendsto (fun y : ℝ => f (-Real.sqrt |y|)) (cocompact ℝ) (𝓝 l) :=
          hl.comp hneg_sqrt_cocomp
        have h3 : Tendsto (fun y : ℝ => (f (Real.sqrt |y|) + f (-Real.sqrt |y|)) / 2)
            (cocompact ℝ) (𝓝 ((l + l) / 2)) := (h1.add h2).div_const 2
        have hl2 : (l + l) / 2 = l := by ring
        rw [hl2] at h3
        exact ⟨l, h3⟩
    have hg_sq : ∀ x : ℝ, g (x ^ 2) = (f x + f (-x)) / 2 := by
      intro x
      dsimp [g]
      rw [abs_of_nonneg (sq_nonneg x), Real.sqrt_sq_eq_abs]
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
      · have hxneg : x ≤ 0 := le_of_not_ge hx
        rw [abs_of_nonpos hxneg, neg_neg, add_comm]
    have hsymm_lintegral (ρ : Measure ℝ) (hρ : ρ.map (fun x : ℝ => -x) = ρ) :
        ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ =
          ∫⁻ x : ℝ, ENNReal.ofReal ((f x + f (-x)) / 2) ∂ρ := by
      have hneg : ∫⁻ x : ℝ, ENNReal.ofReal (f (-x)) ∂ρ =
          ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ := by
        have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (f y) :=
          ENNReal.continuous_ofReal.measurable.comp hf.continuous.measurable
        have hmap := lintegral_map (μ := ρ) (f := fun y : ℝ => ENNReal.ofReal (f y))
          (g := fun x : ℝ => -x) hmeas continuous_neg.measurable
        rw [hρ] at hmap
        exact hmap.symm
      have hsum : ∀ x : ℝ, ENNReal.ofReal ((f x + f (-x)) / 2) =
          (ENNReal.ofReal (f x) + ENNReal.ofReal (f (-x))) * (2 : ℝ≥0∞)⁻¹ := by
        intro x
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_add (hf.nonneg x) (hf.nonneg (-x)),
          show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num, ENNReal.div_eq_inv_mul,
          mul_comm]
      simp_rw [hsum]
      have hmeas_f : Measurable fun x : ℝ => ENNReal.ofReal (f x) :=
        ENNReal.continuous_ofReal.measurable.comp hf.continuous.measurable
      have hmeas_add : Measurable fun x : ℝ =>
          ENNReal.ofReal (f x) + ENNReal.ofReal (f (-x)) :=
        hmeas_f.add (hmeas_f.comp continuous_neg.measurable)
      rw [lintegral_mul_const _ hmeas_add, lintegral_add_left hmeas_f, hneg]
      have hmul : ((∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ) + (∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ)) *
          (2 : ℝ≥0∞)⁻¹ = (∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ) := by
        rw [← mul_two, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
      exact hmul.symm
    have hlim := h g hg
    have hmap (ρ : Measure ℝ) (hρ : ρ.map (fun x : ℝ => -x) = ρ) :
        ∫⁻ y : ℝ, ENNReal.ofReal (g y) ∂(ρ.map (fun x : ℝ => x ^ 2)) =
          ∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂ρ := by
      have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (g y) :=
        ENNReal.continuous_ofReal.measurable.comp hg.continuous.measurable
      rw [lintegral_map (f := fun y : ℝ => ENNReal.ofReal (g y))
        (g := fun x : ℝ => x ^ 2) hmeas (by fun_prop : Measurable fun x : ℝ => x ^ 2)]
      simp_rw [hg_sq]
      exact (hsymm_lintegral ρ hρ).symm
    rw [hmap ν hνsymm] at hlim
    refine hlim.congr' ?_
    filter_upwards with n
    exact hmap (μ n) (hμsymm n)

/-! ### Finite sums of pushed-forward measures and one-dimensional matrices -/

/-- Pushing forward a finite sum of measures distributes over the sum. -/
private lemma rows_map_finsetSum {m : ℕ} {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) (μ : Fin m → Measure E) :
    (∑ j, μ j).map f = ∑ j, (μ j).map f := by
  ext s hs
  simp only [Measure.map_apply hf hs, Measure.coe_finsetSum, Finset.sum_apply]

/-- The sphere of radius `h` under `toEuclideanOne` corresponds to `{y : ℝ | |y| = h}`. -/
private lemma rows_measure_abs_eq_of_sphere_toEuclideanOne {ν : Measure ℝ} {h : ℝ} :
    (ν.map toEuclideanOne) {x | ‖x‖ = h} = ν {y | |y| = h} := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ = h} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [Measure.map_apply rows_continuous_toEuclideanOne.measurable hmeas]
  congr 1
  ext y
  simp [rows_toEuclideanOne_norm]

/-- The second moment of the first coordinate under the pushforward to `ℝ¹` equals the second
moment on `ℝ`. -/
private lemma rows_integral_coord_sq_map_toEuclideanOne {ν : Measure ℝ} {h : ℝ} :
    ∫ x in {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ h}, x 0 * x 0 ∂(ν.map toEuclideanOne) =
      ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ h}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0 * x 0
  have hA : MeasurableSet A := rows_measurableSet_norm_le h
  have hg_cont : Continuous g := by fun_prop
  have hpre : toEuclideanOne ⁻¹' A = {y : ℝ | |y| ≤ h} := by
    ext y
    simp [A, rows_toEuclideanOne_norm]
  calc
    ∫ x in A, g x ∂(ν.map toEuclideanOne)
        = ∫ x, g x ∂((ν.map toEuclideanOne).restrict A) := rfl
    _ = ∫ x, g x ∂((ν.restrict (toEuclideanOne ⁻¹' A)).map toEuclideanOne) := by
          rw [Measure.restrict_map rows_continuous_toEuclideanOne.measurable hA]
    _ = ∫ y, g (toEuclideanOne y) ∂(ν.restrict (toEuclideanOne ⁻¹' A)) := by
          exact integral_map (μ := ν.restrict (toEuclideanOne ⁻¹' A))
            rows_continuous_toEuclideanOne.measurable.aemeasurable hg_cont.aestronglyMeasurable
    _ = ∫ y, y ^ 2 ∂(ν.restrict {y : ℝ | |y| ≤ h}) := by
          rw [hpre]
          refine integral_congr_ae ?_
          filter_upwards with y
          simp [g, toEuclideanOne, pow_two]
    _ = ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν := rfl

/-- Weak convergence of one-by-one real matrices is equivalent to convergence of their unique
entry. -/
private lemma rows_tendsto_matrix_one_iff {f : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    {g : Matrix (Fin 1) (Fin 1) ℝ} :
    Tendsto f atTop (𝓝 g) ↔ Tendsto (fun n => f n 0 0) atTop (𝓝 (g 0 0)) := by
  constructor
  · intro h
    have hcont : Continuous fun p : Matrix (Fin 1) (Fin 1) ℝ => p 0 0 :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
    exact (hcont.tendsto g).comp h
  · intro h
    have hfun : f = fun n => (fun _ : Fin 1 => fun _ : Fin 1 => f n 0 0) := by
      funext n
      ext i j
      fin_cases i
      fin_cases j
      rfl
    have hgfun : g = (fun _ : Fin 1 => fun _ : Fin 1 => g 0 0) := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    rw [hfun, hgfun]
    exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => h

/-! ### Convolution powers and compound Poisson laws in the nonnegative orthant -/

/-- The origin belongs to the nonnegative orthant. -/
private lemma rows_zero_mem_nonnegOrthant : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i
  simp

/-- The nonnegative orthant is closed under addition. -/
private lemma rows_nonnegOrthant_add {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  simp only [PiLp.add_apply]
  exact add_nonneg (hx i) (hy i)

/-- Convolution powers of a finite measure supported on the nonnegative orthant remain supported
there. -/
private lemma rows_convPower_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [rows_zero_mem_nonnegOrthant]
  | succ n ih =>
      have := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      refine (ae_map_iff (μ := (ν.convPower n).prod ν)
        (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (p := fun x => x ∈ nonnegOrthant d) (by fun_prop)
        (by exact rows_measurableSet_nonnegOrthant)).mpr ?_
      refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
      · exact rows_measurableSet_nonnegOrthant.preimage
          (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            p.1 + p.2)
      · filter_upwards [ih] with x hx
        filter_upwards [hν] with y hy
        exact rows_nonnegOrthant_add hx hy

/-- The compound Poisson law of a finite measure supported on the nonnegative orthant is supported
there. -/
private theorem rows_compoundPoisson_compl_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ν (nonnegOrthant d)ᶜ = 0) :
    ν.compoundPoisson (nonnegOrthant d)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by rwa [ae_iff]
  have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
    have h := rows_convPower_ae_mem_nonnegOrthant hae n
    rwa [ae_iff] at h
  have hsum_apply := Measure.sum_apply (μ := fun n : ℕ => ((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n)
    (s := (nonnegOrthant d)ᶜ) rows_measurableSet_nonnegOrthant.compl
  rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (Real.exp (-ν.real Set.univ)) *
    (Measure.sum fun n : ℕ => ((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n) (nonnegOrthant d)ᶜ = 0
  rw [hsum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, hterm, mul_zero, tsum_zero, mul_zero]

/-- A finite sum of random vectors almost surely in the nonnegative orthant is almost surely in
the nonnegative orthant. -/
private lemma rows_map_sum_compl_nonnegOrthant_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {m : ℕ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, Measurable (X j)) (hpos : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ nonnegOrthant d) :
    (P.map (fun ω => ∑ j, X j ω)) (nonnegOrthant d)ᶜ = 0 := by
  have hae : ∀ᵐ ω ∂P, (∑ j, X j ω) ∈ nonnegOrthant d := by
    filter_upwards [eventually_all.2 hpos] with ω hω i
    have hcoord : (∑ j, X j ω) i = ∑ j, (X j ω) i := by simp
    rw [hcoord]
    exact Finset.sum_nonneg fun j _ => hω j i
  have hmeas : Measurable fun ω => ∑ j, X j ω :=
    Finset.measurable_sum Finset.univ fun j _ => hX j
  have hzero : P {ω | (∑ j, X j ω) ∉ nonnegOrthant d} = 0 := by
    rwa [ae_iff] at hae
  rw [Measure.map_apply hmeas
    (rows_measurableSet_nonnegOrthant.compl)]
  exact hzero

/-- The Laplace transform of a sum of independent compound Poisson variables supported in the
orthant is the exponential of minus the orthant exponent of the summed intensity. -/
private lemma rows_laplaceTransform_compoundPoisson_row {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {ρ : Fin m → Measure (EuclideanSpace ℝ (Fin 1))} [∀ j, IsFiniteMeasure (ρ j)]
    (hρsupp : ∀ j, (ρ j) (nonnegOrthant 1)ᶜ = 0)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) ((ρ j).compoundPoisson) P)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hμ : HasLaw (fun ω => ∑ j, X j ω) μ P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ nonnegOrthant 1) :
    laplaceTransform μ u =
      Real.exp (-orthantExponent (rows_orthantPairOfFamily ρ hρsupp) u) := by
  have hprod := rows_laplaceTransform_prod_of_hasLaw_sum hX hind hμ u
  rw [hprod]
  have hterm (j : Fin m) :
      laplaceTransform (P.map (X j)) u =
        Real.exp (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ρ j) := by
    rw [(hlaw j).map_eq]
    refine laplaceTransform_compoundPoisson_orthant ?_ hu
    filter_upwards [ae_iff.mpr (hρsupp j)] with x hx
    exact hx
  simp_rw [hterm]
  rw [← Real.exp_sum]
  congr 1
  rw [rows_orthantExponent_rows_orthantPairOfFamily ρ hρsupp hu]
  have hsum : (∑ j, ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ρ j) =
      ∑ j, (-(∫ x, (1 - Real.exp (-inner ℝ u x)) ∂ρ j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (-inner ℝ u x) - 1) =
        fun x => -(1 - Real.exp (-inner ℝ u x)) := by
      funext x
      ring
    rw [hneg, integral_neg]
  rw [hsum, Finset.sum_neg_distrib]

/-! ### Symmetric Lévy triples and their truncated moments -/

/-- A symmetric Lévy measure pushed forward from `ℝ` to `ℝ¹` stays symmetric. -/
private lemma rows_levy_symm_of_real_symm {ν : Measure ℝ}
    (hν : ν.map (fun x : ℝ => -x) = ν) :
    (ν.map toEuclideanOne).map (fun x : EuclideanSpace ℝ (Fin 1) => -x) =
      ν.map toEuclideanOne := by
  calc
    (ν.map toEuclideanOne).map (fun x : EuclideanSpace ℝ (Fin 1) => -x)
        = ν.map ((fun x : EuclideanSpace ℝ (Fin 1) => -x) ∘ toEuclideanOne) := by
          rw [Measure.map_map continuous_neg.measurable rows_continuous_toEuclideanOne.measurable]
    _ = ν.map (toEuclideanOne ∘ (fun x : ℝ => -x)) := by
          congr 1
          funext x
          simp [rows_toEuclideanOne_neg]
    _ = (ν.map (fun x : ℝ => -x)).map toEuclideanOne := by
          rw [Measure.map_map rows_continuous_toEuclideanOne.measurable continuous_neg.measurable]
    _ = ν.map toEuclideanOne := by rw [hν]

/-- The truncated drift of a symmetric Lévy triple with zero drift vanishes. -/
private lemma rows_truncDrift_eq_zero_of_symmetric {T : LevyTriple 1}
    (hdrift : T.drift = 0)
    (hlevy_symm : T.levy.map (fun x : EuclideanSpace ℝ (Fin 1) => -x) = T.levy) (h : ℝ) :
    T.truncDrift h = 0 := by
  rw [LevyTriple.truncDrift, hdrift, zero_sub]
  have hA1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | h < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    rows_measurableSet_norm_annulus h 1
  have hA2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} :=
    rows_measurableSet_norm_annulus 1 h
  have hsymm1 : ∀ x, x ∈ {x : EuclideanSpace ℝ (Fin 1) | h < ‖x‖ ∧ ‖x‖ ≤ 1} ↔
      -x ∈ {x : EuclideanSpace ℝ (Fin 1) | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
    intro x
    simp [norm_neg]
  have hsymm2 : ∀ x, x ∈ {x : EuclideanSpace ℝ (Fin 1) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} ↔
      -x ∈ {x : EuclideanSpace ℝ (Fin 1) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
    intro x
    simp [norm_neg]
  have h1 := rows_integral_id_eq_zero_of_symmetric hlevy_symm hA1 hsymm1
  have h2 := rows_integral_id_eq_zero_of_symmetric hlevy_symm hA2 hsymm2
  rw [h1, h2]
  simp

/-- The truncated covariance entry of a Lévy triple on `ℝ¹` with real covariance `a` and Lévy
measure `ν.map toEuclideanOne`. -/
private lemma rows_truncCov_one_apply {T : LevyTriple 1} {ν : Measure ℝ} {a : ℝ≥0}
    (hcov : T.cov = fun _ _ => (a : ℝ)) (hlevy : T.levy = ν.map toEuclideanOne) (h : ℝ) :
    T.truncCov h 0 0 = (a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν := by
  rw [LevyTriple.truncCov, hcov, hlevy, rows_integral_coord_sq_map_toEuclideanOne]

/-- `toEuclideanOne` commutes with scalar multiplication. -/
private lemma rows_toEuclideanOne_smul (c x : ℝ) :
    toEuclideanOne (c * x) = c • toEuclideanOne x := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

/-- `toEuclideanOne` commutes with Bochner integration. -/
private lemma rows_integral_toEuclideanOne_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → ℝ) :
    ∫ ω, toEuclideanOne (f ω) ∂P = toEuclideanOne (∫ ω, f ω ∂P) := by
  have hfun : (fun ω => toEuclideanOne (f ω)) =
      fun ω => (f ω) • toEuclideanOne (1 : ℝ) := by
    funext ω
    simpa using (rows_toEuclideanOne_smul (f ω) (1 : ℝ))
  rw [hfun]
  rw [integral_smul_const (𝕜 := ℝ) (μ := P) f (toEuclideanOne (1 : ℝ))]
  simpa using (rows_toEuclideanOne_smul (∫ ω, f ω ∂P) (1 : ℝ)).symm

/-- `toEuclideanOne` commutes with set integration of real-valued functions. -/
private lemma rows_setIntegral_toEuclideanOne_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Set Ω} (hB : MeasurableSet B) (f : Ω → ℝ) :
    ∫ ω in B, toEuclideanOne (f ω) ∂P = toEuclideanOne (∫ ω in B, f ω ∂P) := by
  have h1 : ∫ ω in B, toEuclideanOne (f ω) ∂P =
      ∫ ω, B.indicator (fun ω => toEuclideanOne (f ω)) ω ∂P :=
    (integral_indicator hB).symm
  have h2 : ∫ ω, B.indicator (fun ω => toEuclideanOne (f ω)) ω ∂P =
      ∫ ω, toEuclideanOne (B.indicator f ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards with ω
    by_cases hω : ω ∈ B
    · simp [Set.indicator_of_mem, hω]
    · simp [Set.indicator_of_notMem, hω, rows_toEuclideanOne_zero]
  rw [h1, h2, rows_integral_toEuclideanOne_real]
  congr 1
  exact integral_indicator (μ := P) (f := f) hB

/-- Convergence of vectors of the form `toEuclideanOne (s n)` is equivalent to convergence of the
real sequence `s`. -/
private lemma rows_tendsto_toEuclideanOne_iff {s : ℕ → ℝ} {s₀ : ℝ} :
    Tendsto (fun n => toEuclideanOne (s n)) atTop (𝓝 (toEuclideanOne s₀)) ↔
      Tendsto s atTop (𝓝 s₀) := by
  constructor
  · intro h
    have h1 := (rows_continuous_invToEuclideanOne.tendsto (toEuclideanOne s₀)).comp h
    simpa [Function.comp_def, rows_invToEuclideanOne_toEuclideanOne] using h1
  · intro h
    exact (rows_continuous_toEuclideanOne.tendsto (s₀)).comp h

/-- The integral of `toEuclideanOne` over `{y : ℝ | |y| ≤ h²}` after squaring is the image under
`toEuclideanOne` of the second moment over `{x : ℝ | |x| ≤ h}`. -/
private lemma rows_integral_toEuclideanOne_sq_map {ν : Measure ℝ} {h : ℝ} (hh : 0 < h) :
    ∫ y in {y : ℝ | |y| ≤ h ^ 2}, toEuclideanOne y ∂(ν.map (fun x : ℝ => x ^ 2)) =
      toEuclideanOne (∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν) := by
  let A : Set ℝ := {y | |y| ≤ h ^ 2}
  let B : Set ℝ := {x | |x| ≤ h}
  have hA : MeasurableSet A := (isClosed_le continuous_abs continuous_const).measurableSet
  have hB : MeasurableSet B := (isClosed_le continuous_abs continuous_const).measurableSet
  have hpre : (fun x : ℝ => x ^ 2) ⁻¹' A = B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, B]
    rw [abs_of_nonneg (sq_nonneg x), sq_le_sq, abs_of_nonneg hh.le]
  have h1 : ∫ y in A, toEuclideanOne y ∂(ν.map (fun x : ℝ => x ^ 2)) =
      ∫ x, A.indicator (fun y : ℝ => toEuclideanOne y) (x ^ 2) ∂ν := by
    rw [show ∫ y in A, toEuclideanOne y ∂(ν.map (fun x : ℝ => x ^ 2)) =
        ∫ y, A.indicator (fun y : ℝ => toEuclideanOne y) y ∂(ν.map (fun x : ℝ => x ^ 2)) from
      (integral_indicator hA).symm]
    have hmeas_ind : Measurable (A.indicator (fun y : ℝ => toEuclideanOne y)) :=
      rows_continuous_toEuclideanOne.measurable.indicator hA
    exact integral_map (μ := ν) (φ := fun x : ℝ => x ^ 2)
      (by fun_prop : Measurable fun x : ℝ => x ^ 2).aemeasurable
      hmeas_ind.aestronglyMeasurable
  have hpt : ∀ x : ℝ, A.indicator (fun y : ℝ => toEuclideanOne y) (x ^ 2) =
      B.indicator (fun x : ℝ => toEuclideanOne (x ^ 2)) x := by
    intro x
    by_cases hx : x ∈ B
    · have hx2 : x ^ 2 ∈ A := by
        have := hpre ▸ hx
        exact this
      simp [Set.indicator_of_mem, hx, hx2]
    · have hx2 : x ^ 2 ∉ A := by
        intro h
        exact hx (hpre ▸ h)
      simp [Set.indicator_of_notMem, hx, hx2]
  rw [h1]
  simp_rw [hpt]
  rw [integral_indicator hB, rows_setIntegral_toEuclideanOne_real hB (fun x : ℝ => x ^ 2)]

/-! ### Theorem 7.10 -/

section SymmetricArray

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

/-- [kallenberg2021], Theorem 7.10, with the convergence-of-exponents and Laplace-transform
suppliers as hypotheses: for a null array of symmetric real random variables, convergence of the
row sums to a symmetric infinitely divisible law is equivalent to convergence of the row sums of
squares to the corresponding nonnegative infinitely divisible law. -/
theorem symmetric_tendstoInDistribution_iff_sum_sq_of
    (hlevy : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u)) →
      (∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u)) →
      ∀ {h : ℝ}, 0 < h → T₀.levy {x | ‖x‖ = h} = 0 →
        (Tendsto μ atTop (𝓝 μ₀) ↔
          Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
            Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
            TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy))
    (horth : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → OrthantPair d} {T₀ : OrthantPair d},
      (∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0) →
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0 →
      (∀ n, ∀ u ∈ nonnegOrthant d,
        laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = Real.exp (-orthantExponent (T n) u)) →
      (∀ u ∈ nonnegOrthant d,
        laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = Real.exp (-orthantExponent T₀ u)) →
      ∀ {h : ℝ}, 0 < h → T₀.levy {x | ‖x‖ = h} = 0 →
        (Tendsto μ atTop (𝓝 μ₀) ↔
          Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
            TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy))
    (hnull : IsNullArray ξ P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P) {a : ℝ≥0} {ν : Measure ℝ}
    (hν : ν.map (fun x ↦ -x) = ν) {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hXlaw : HasRealCharacteristics (P₁.map X) a 0 ν)
    (hYlaw : HasNonnegCharacteristics (P₂.map Y) a (ν.map fun x ↦ x ^ 2)) :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop X (fun _ ↦ P) P₁ ↔
      TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop Y (fun _ ↦ P) P₂ := by
  classical
  obtain ⟨T_X, hTX_cov, hTX_drift, hTX_levy, hTX_char⟩ := hXlaw
  obtain ⟨T_Y, hTY_drift, hTY_levy, hTY_orth⟩ := hYlaw
  let E := EuclideanSpace ℝ (Fin 1)
  let μ_X : ProbabilityMeasure E := ((P₁.map X).map toEuclideanOne).toProbabilityMeasure
  let μ_Y : ProbabilityMeasure E := ((P₂.map Y).map toEuclideanOne).toProbabilityMeasure
  obtain ⟨h, hh, hsphereX⟩ := rows_exists_good_sphere_cutoff (ν := T_X.levy) T_X.isLevyMeasure
  have hν_abs : ν {y : ℝ | |y| = h} = 0 := by
    calc
      ν {y : ℝ | |y| = h} = (ν.map toEuclideanOne) {x | ‖x‖ = h} :=
        (rows_measure_abs_eq_of_sphere_toEuclideanOne (ν := ν) (h := h)).symm
      _ = T_X.levy {x | ‖x‖ = h} := by rw [hTX_levy]
      _ = 0 := hsphereX
  have hsphereY : T_Y.levy {x | ‖x‖ = h ^ 2} = 0 := by
    rw [hTY_levy]
    calc
      (ν.map (fun x : ℝ => x ^ 2)).map toEuclideanOne {x | ‖x‖ = h ^ 2}
          = (ν.map (fun x : ℝ => x ^ 2)) {y : ℝ | |y| = h ^ 2} :=
            rows_measure_abs_eq_of_sphere_toEuclideanOne (ν := ν.map (fun x : ℝ => x ^ 2))
              (h := h ^ 2)
      _ = ν {x : ℝ | |x ^ 2| = h ^ 2} := by
            rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x ^ 2)
              (by measurability : MeasurableSet {y : ℝ | |y| = h ^ 2})]
            rfl
      _ = ν {x : ℝ | |x| = h} := by
            congr 1
            ext x
            simp only [Set.mem_ofPred_eq]
            rw [abs_of_nonneg (sq_nonneg x), sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hh.le]
      _ = 0 := hν_abs
  have hTX_truncCov : T_X.truncCov h 0 0 =
      (a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν :=
    rows_truncCov_one_apply hTX_cov hTX_levy h
  have hTX_drift_zero : T_X.drift = 0 := by
    rw [hTX_drift, rows_toEuclideanOne_zero]
  have hTX_levy_symm : T_X.levy.map (fun x : E => -x) = T_X.levy := by
    rw [hTX_levy]
    exact rows_levy_symm_of_real_symm hν
  have hTX_truncDrift_zero : T_X.truncDrift h = 0 :=
    rows_truncDrift_eq_zero_of_symmetric hTX_drift_zero hTX_levy_symm h
  have hTX_charfun : ∀ u, charFun (μ_X : Measure E) u = cexp (levyExponent T_X u) :=
    fun u => charFun_eq_cexp_levyExponent hTX_char u
  -- The first array and its compound Poisson row.
  let ξ₁ : (n : ℕ) → Fin (m n) → Ω → E := fun n j ω => toEuclideanOne (ξ n j ω)
  let ν₁ : (n : ℕ) → Fin (m n) → Measure E := fun n j => P.map (ξ₁ n j)
  let Pc₁ : Measure ((Σ n : ℕ, Fin (m n)) → E) := rows_compoundPoissonSpace ν₁
  have hPc₁_prob : IsProbabilityMeasure Pc₁ := rows_isProbabilityMeasure_compoundPoissonSpace ν₁
  let ξ' : (n : ℕ) → Fin (m n) → ((Σ n : ℕ, Fin (m n)) → E) → E :=
    fun n j => rows_compoundPoissonArray n j
  have hindep₁ : ∀ n, iIndepFun (ξ' n) Pc₁ := fun n => rows_iIndepFun_compoundPoissonArray ν₁ n
  have hlaw₁ : ∀ n j, HasLaw (ξ' n j) ((P.map (ξ₁ n j)).compoundPoisson) Pc₁ :=
    fun n j => rows_hasLaw_compoundPoissonArray ν₁ n j
  let μ_ξ : ℕ → ProbabilityMeasure E := fun n =>
    (P.map (fun ω => ∑ j, ξ₁ n j ω)).toProbabilityMeasure
  have hμ_ξ : ∀ n, HasLaw (fun ω => ∑ j, ξ₁ n j ω) (μ_ξ n) P := by
    intro n
    exact hasLaw_map (Finset.measurable_sum Finset.univ fun j _ =>
      rows_continuous_toEuclideanOne.measurable.comp (hnull.measurable n j)).aemeasurable
  let μ'₁ : ℕ → ProbabilityMeasure E := fun n =>
    (Pc₁.map (fun ω => ∑ j, ξ' n j ω)).toProbabilityMeasure
  have hμ'₁ : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ'₁ n) Pc₁ := by
    intro n
    exact hasLaw_map (Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_pi_apply (⟨n, j⟩ : Σ n : ℕ, Fin (m n)))).aemeasurable
  let T'₁ : ℕ → LevyTriple 1 := fun n => rows_levyTripleOfFamily (fun j : Fin (m n) => ν₁ n j)
  have hT'₁ : ∀ n u, charFun (μ'₁ n : Measure E) u = cexp (levyExponent (T'₁ n) u) := by
    intro n u
    have hprod := rows_charFun_prod_of_hasLaw_sum (P := Pc₁) (X := ξ' n)
      (fun j => (hlaw₁ n j).aemeasurable) (hindep₁ n) (hμ'₁ n) u
    have hterm : ∀ j : Fin (m n),
        charFun (Pc₁.map (ξ' n j)) u =
          cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ₁ n j))) := by
      intro j
      rw [(hlaw₁ n j).map_eq, charFun_compoundPoisson]
    calc
      charFun (μ'₁ n : Measure E) u = ∏ j, charFun (Pc₁.map (ξ' n j)) u := hprod
      _ = ∏ j, cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ₁ n j))) :=
            Finset.prod_congr rfl fun j _ => hterm j
      _ = cexp (∑ j, ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(P.map (ξ₁ n j))) := by
            rw [← Complex.exp_sum]
      _ = cexp (levyExponent (T'₁ n) u) := by
            congr 1
            exact (rows_levyExponent_rows_levyTripleOfFamily
              (fun j : Fin (m n) => ν₁ n j) u).symm
  have hnull₁ : IsNullArray ξ₁ P := rows_isNullArray_toEuclideanOne hnull
  have hsymm₁ : ∀ n j, IdentDistrib (ξ₁ n j) (fun ω => -ξ₁ n j ω) P P := by
    intro n j
    have h := (hsymm n j).comp rows_continuous_toEuclideanOne.measurable
    simpa [Function.comp_def, rows_toEuclideanOne_neg] using h
  have hsub₁ : SubseqEquiv μ_ξ μ'₁ :=
    subseqEquiv_compoundPoisson_of_symmetric hnull₁ hsymm₁ hindep₁ hlaw₁ hμ_ξ hμ'₁
  have hiff_μ'₁ : Tendsto μ_ξ atTop (𝓝 μ_X) ↔ Tendsto μ'₁ atTop (𝓝 μ_X) := by
    simpa using hsub₁ id strictMono_id μ_X
  have hlevy_app₁ := hlevy (μ := μ'₁) (μ₀ := μ_X) (T := T'₁) (T₀ := T_X)
    hT'₁ hTX_charfun hh hsphereX
  have hLHS_iff : TendstoInDistribution (fun n ω => ∑ j, ξ n j ω) atTop X (fun _ => P) P₁ ↔
      Tendsto μ_ξ atTop (𝓝 μ_X) := by
    have h1 := rows_tendstoInDistribution_toEuclideanOne_iff
      (X := fun n ω => ∑ j, ξ n j ω) (Z := X) (P := P) (P₁ := P₁)
    have hsum_eq : (fun n ω => toEuclideanOne (∑ j, ξ n j ω)) =
        fun n ω => ∑ j, ξ₁ n j ω := by
      funext n ω
      exact rows_toEuclideanOne_sum Finset.univ (fun j => ξ n j ω)
    rw [hsum_eq] at h1
    have hX_meas : ∀ n, Measurable (fun ω => ∑ j, ξ₁ n j ω) :=
      fun n => Finset.measurable_sum Finset.univ fun j _ =>
        rows_continuous_toEuclideanOne.measurable.comp (hnull.measurable n j)
    have hZ_meas : Measurable (fun ω => toEuclideanOne (X ω)) :=
      rows_continuous_toEuclideanOne.measurable.comp hX
    have hTD_iff := rows_tendstoInDistribution_iff_tendsto_probabilityMeasure
      (X := fun n ω => ∑ j, ξ₁ n j ω) (Z := fun ω => toEuclideanOne (X ω))
      (P := P) (P' := P₁) hX_meas hZ_meas
    have hmap_X : P₁.map (fun ω => toEuclideanOne (X ω)) =
        (P₁.map X).map toEuclideanOne :=
      (Measure.map_map rows_continuous_toEuclideanOne.measurable hX).symm
    exact h1.trans (by simpa [μ_ξ, μ_X, hmap_X] using hTD_iff)
  have hcov_eq₁ : ∀ n, (T'₁ n).truncCov h 0 0 =
      ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P := by
    intro n
    dsimp [T'₁, ν₁]
    rw [show (rows_levyTripleOfFamily fun j : Fin (m n) => P.map (ξ₁ n j)).truncCov h 0 0 =
        ∑ j, ∫ x in {x : E | ‖x‖ ≤ h}, x 0 * x 0 ∂(P.map (ξ₁ n j)) by
      rw [rows_truncCov_rows_levyTripleOfFamily (fun j : Fin (m n) => P.map (ξ₁ n j)) hh.le]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmeas : Measurable (ξ₁ n j) :=
      rows_continuous_toEuclideanOne.measurable.comp (hnull.measurable n j)
    rw [rows_setIntegral_map_coord_mul_coord (P := P) (f := ξ₁ n j) hmeas (h := h) 0 0]
    have hset : {ω | ‖ξ₁ n j ω‖ ≤ h} = {ω | |ξ n j ω| ≤ h} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ξ₁]
      rw [rows_toEuclideanOne_norm]
    rw [hset]
    refine integral_congr_ae ?_
    filter_upwards with ω
    simp [ξ₁, toEuclideanOne]
    ring
  have hDRIFT₁_zero : ∀ n, (T'₁ n).truncDrift h = 0 := by
    intro n
    dsimp [T'₁, ν₁]
    rw [rows_truncDrift_rows_levyTripleOfFamily (fun j : Fin (m n) => P.map (ξ₁ n j)) hh]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmap_neg : (P.map (ξ₁ n j)).map (fun x : E => -x) = P.map (ξ₁ n j) := by
      calc
        (P.map (ξ₁ n j)).map (fun x : E => -x) = P.map (fun ω => -ξ₁ n j ω) := by
          have h := Measure.map_map (μ := P) (g := fun x : E => -x) (f := ξ₁ n j)
            continuous_neg.measurable
            (rows_continuous_toEuclideanOne.measurable.comp (hnull.measurable n j))
          simpa [Function.comp_def] using h
        _ = P.map (ξ₁ n j) := (hsymm₁ n j).map_eq.symm
    have hA : MeasurableSet {x : E | ‖x‖ ≤ h} := rows_measurableSet_norm_le h
    have hsymm_set : ∀ x, x ∈ {x : E | ‖x‖ ≤ h} ↔ -x ∈ {x : E | ‖x‖ ≤ h} := by
      intro x
      simp [norm_neg]
    exact rows_integral_id_eq_zero_of_symmetric hmap_neg hA hsymm_set
  have hlevy_conv₁ : TendstoPunctured (fun n => (T'₁ n).levy) atTop T_X.levy ↔
      TendstoPunctured (fun n => ∑ j, P.map (ξ n j)) atTop ν := by
    rw [rows_tendstoPunctured_levyTripleOfFamily_iff ν₁]
    have hsum_ξ₁ : ∀ n, ∑ j, P.map (ξ₁ n j) =
        (∑ j, P.map (ξ n j)).map toEuclideanOne := by
      intro n
      calc
        ∑ j, P.map (ξ₁ n j) = ∑ j, (P.map (ξ n j)).map toEuclideanOne := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [ξ₁]
          rw [Measure.map_map rows_continuous_toEuclideanOne.measurable (hnull.measurable n j)]
          rfl
        _ = (∑ j, P.map (ξ n j)).map toEuclideanOne := by
          rw [rows_map_finsetSum rows_continuous_toEuclideanOne.measurable]
    have hsum_fun : (fun n => ∑ j, P.map (ξ₁ n j)) =
        fun n => (∑ j, P.map (ξ n j)).map toEuclideanOne := funext hsum_ξ₁
    rw [hsum_fun, hTX_levy]
    exact (rows_tendstoPunctured_toEuclideanOne_iff
      (μ := fun n => ∑ j, P.map (ξ n j)) (ν := ν)).symm
  have hcov_iff_LHS : Tendsto (fun n => (T'₁ n).truncCov h) atTop (𝓝 (T_X.truncCov h)) ↔
      Tendsto (fun n => ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) atTop
        (𝓝 ((a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν)) := by
    rw [rows_tendsto_matrix_one_iff]
    have hleft : (fun n => (T'₁ n).truncCov h 0 0) =
        fun n => ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P := funext hcov_eq₁
    rw [hleft, hTX_truncCov]
  have hDRIFT_true :
      Tendsto (fun n => (T'₁ n).truncDrift h) atTop (𝓝 (T_X.truncDrift h)) := by
    have hfun : (fun n => (T'₁ n).truncDrift h) = fun _ => (0 : E) := by
      funext n
      exact hDRIFT₁_zero n
    rw [hfun, hTX_truncDrift_zero]
    exact tendsto_const_nhds
  have hLHS_comb :
      TendstoInDistribution (fun n ω => ∑ j, ξ n j ω) atTop X (fun _ => P) P₁ ↔
        (TendstoPunctured (fun n => ∑ j, P.map (ξ n j)) atTop ν ∧
          Tendsto (fun n => ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) atTop
            (𝓝 ((a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν))) := by
    rw [hLHS_iff, hiff_μ'₁, hlevy_app₁, hlevy_conv₁, hcov_iff_LHS]
    constructor
    · rintro ⟨hcov, _hdrift, hpunct⟩
      exact ⟨hpunct, hcov⟩
    · rintro ⟨hpunct, hcov⟩
      exact ⟨hcov, hDRIFT_true, hpunct⟩
  -- The second array: squares and their compound Poisson row.
  let η : (n : ℕ) → Fin (m n) → Ω → ℝ := fun n j ω => ξ n j ω ^ 2
  let η₁ : (n : ℕ) → Fin (m n) → Ω → E := fun n j ω => toEuclideanOne (η n j ω)
  have hnull_η : IsNullArray η P := rows_isNullArray_sq hnull
  have hnull_η₁ : IsNullArray η₁ P := rows_isNullArray_toEuclideanOne hnull_η
  have hη₁_mem : ∀ n j ω, η₁ n j ω ∈ nonnegOrthant 1 := by
    intro n j ω
    exact rows_toEuclideanOne_mem_nonnegOrthant (sq_nonneg (ξ n j ω))
  have hsupp_η₁ : ∀ n j, (P.map (η₁ n j)) (nonnegOrthant 1)ᶜ = 0 := by
    intro n j
    have hmeas : Measurable (η₁ n j) :=
      rows_continuous_toEuclideanOne.measurable.comp ((hnull.measurable n j).pow_const 2)
    rw [Measure.map_apply hmeas rows_measurableSet_nonnegOrthant.compl]
    have hpre : (η₁ n j) ⁻¹' (nonnegOrthant 1)ᶜ = ∅ := by
      ext ω
      simp [hη₁_mem n j ω]
    rw [hpre]
    simp
  let R : ℕ → OrthantPair 1 := fun n =>
    rows_orthantPairOfFamily (fun j : Fin (m n) => P.map (η₁ n j)) (hsupp_η₁ n)
  let ν₂ : (n : ℕ) → Fin (m n) → Measure E := fun n j => P.map (η₁ n j)
  let Pc₂ : Measure ((Σ n : ℕ, Fin (m n)) → E) := rows_compoundPoissonSpace ν₂
  have hPc₂_prob : IsProbabilityMeasure Pc₂ := rows_isProbabilityMeasure_compoundPoissonSpace ν₂
  let ξ'' : (n : ℕ) → Fin (m n) → ((Σ n : ℕ, Fin (m n)) → E) → E :=
    fun n j => rows_compoundPoissonArray n j
  have hindep₂ : ∀ n, iIndepFun (ξ'' n) Pc₂ := fun n => rows_iIndepFun_compoundPoissonArray ν₂ n
  have hlaw₂ : ∀ n j, HasLaw (ξ'' n j) ((P.map (η₁ n j)).compoundPoisson) Pc₂ :=
    fun n j => rows_hasLaw_compoundPoissonArray ν₂ n j
  let μ_η₁ : ℕ → ProbabilityMeasure E := fun n =>
    (P.map (fun ω => ∑ j, η₁ n j ω)).toProbabilityMeasure
  have hμ_η₁ : ∀ n, HasLaw (fun ω => ∑ j, η₁ n j ω) (μ_η₁ n) P := by
    intro n
    exact hasLaw_map (Finset.measurable_sum Finset.univ fun j _ =>
      rows_continuous_toEuclideanOne.measurable.comp ((hnull.measurable n j).pow_const 2)).aemeasurable
  let μ'' : ℕ → ProbabilityMeasure E := fun n =>
    (Pc₂.map (fun ω => ∑ j, ξ'' n j ω)).toProbabilityMeasure
  have hμ'' : ∀ n, HasLaw (fun ω => ∑ j, ξ'' n j ω) (μ'' n) Pc₂ := by
    intro n
    exact hasLaw_map (Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_pi_apply (⟨n, j⟩ : Σ n : ℕ, Fin (m n)))).aemeasurable
  have hsupp_μ'' : ∀ n, (μ'' n : Measure E) (nonnegOrthant 1)ᶜ = 0 := by
    intro n
    have hpos_coord : ∀ j : Fin (m n), ∀ᵐ ω ∂Pc₂, ξ'' n j ω ∈ nonnegOrthant 1 := by
      intro j
      have hzero : (Pc₂.map (ξ'' n j)) (nonnegOrthant 1)ᶜ = 0 := by
        rw [(hlaw₂ n j).map_eq]
        exact rows_compoundPoisson_compl_nonnegOrthant (hν := hsupp_η₁ n j)
      have hmeas_ξ'' : Measurable (ξ'' n j) :=
        measurable_pi_apply (⟨n, j⟩ : Σ n : ℕ, Fin (m n))
      have hzero' : Pc₂ ((ξ'' n j) ⁻¹' (nonnegOrthant 1)ᶜ) = 0 := by
        rw [← Measure.map_apply hmeas_ξ'' rows_measurableSet_nonnegOrthant.compl]
        exact hzero
      rw [ae_iff]
      simpa [Set.preimage] using hzero'
    have hX_meas : ∀ j : Fin (m n), Measurable (ξ'' n j) :=
      fun j => measurable_pi_apply (⟨n, j⟩ : Σ n : ℕ, Fin (m n))
    have hzero : (Pc₂.map (fun ω => ∑ j, ξ'' n j ω)) (nonnegOrthant 1)ᶜ = 0 :=
      rows_map_sum_compl_nonnegOrthant_zero hX_meas hpos_coord
    change (Pc₂.map (fun ω => ∑ j, ξ'' n j ω)) (nonnegOrthant 1)ᶜ = 0
    exact hzero
  have hR : ∀ n, ∀ u ∈ nonnegOrthant 1,
      laplaceTransform (μ'' n : Measure E) u = Real.exp (-orthantExponent (R n) u) := by
    intro n u hu
    exact rows_laplaceTransform_compoundPoisson_row (P := Pc₂)
      (ρ := fun j : Fin (m n) => P.map (η₁ n j)) (hρsupp := hsupp_η₁ n) (X := ξ'' n)
      (fun j => (hlaw₂ n j).aemeasurable) (hindep₂ n) (hlaw₂ n)
      (μ := (μ'' n : Measure E)) (hμ'' n) hu
  have hRT : ∀ u ∈ nonnegOrthant 1,
      laplaceTransform (μ_Y : Measure E) u = Real.exp (-orthantExponent T_Y u) :=
    fun u hu => laplaceTransform_eq_exp_neg_orthantExponent hTY_orth hu
  have hsupp_μY : (μ_Y : Measure E) (nonnegOrthant 1)ᶜ = 0 := by
    change ((P₂.map Y).map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0
    exact rows_compl_eq_zero_of_hasOrthantCharacteristics hTY_orth
  have horth_app := horth (μ := μ'') (μ₀ := μ_Y) (T := R) (T₀ := T_Y)
    hsupp_μ'' hsupp_μY hR hRT (pow_pos hh 2) hsphereY
  have hpos_η₁ : ∀ n j, ∀ᵐ ω ∂P, η₁ n j ω ∈ nonnegOrthant 1 :=
    fun n j => Eventually.of_forall (hη₁_mem n j)
  have hsub₂ : SubseqEquiv μ_η₁ μ'' :=
    subseqEquiv_compoundPoisson_of_nonneg hnull_η₁ hpos_η₁ hindep₂ hlaw₂ hμ_η₁ hμ''
  have hiff_μ'' : Tendsto μ_η₁ atTop (𝓝 μ_Y) ↔ Tendsto μ'' atTop (𝓝 μ_Y) := by
    simpa using hsub₂ id strictMono_id μ_Y
  have hRHS_iff : TendstoInDistribution (fun n ω => ∑ j, ξ n j ω ^ 2) atTop Y
      (fun _ => P) P₂ ↔ Tendsto μ_η₁ atTop (𝓝 μ_Y) := by
    have h1 := rows_tendstoInDistribution_toEuclideanOne_iff
      (X := fun n ω => ∑ j, ξ n j ω ^ 2) (Z := Y) (P := P) (P₁ := P₂)
    have hsum_eq : (fun n ω => toEuclideanOne (∑ j, ξ n j ω ^ 2)) =
        fun n ω => ∑ j, η₁ n j ω := by
      funext n ω
      exact rows_toEuclideanOne_sum Finset.univ (fun j => η n j ω)
    rw [hsum_eq] at h1
    have hX_meas : ∀ n, Measurable (fun ω => ∑ j, η₁ n j ω) :=
      fun n => Finset.measurable_sum Finset.univ fun j _ =>
        rows_continuous_toEuclideanOne.measurable.comp ((hnull.measurable n j).pow_const 2)
    have hZ_meas : Measurable (fun ω => toEuclideanOne (Y ω)) :=
      rows_continuous_toEuclideanOne.measurable.comp hY
    have hTD_iff := rows_tendstoInDistribution_iff_tendsto_probabilityMeasure
      (X := fun n ω => ∑ j, η₁ n j ω) (Z := fun ω => toEuclideanOne (Y ω))
      (P := P) (P' := P₂) hX_meas hZ_meas
    have hmap_Y : P₂.map (fun ω => toEuclideanOne (Y ω)) =
        (P₂.map Y).map toEuclideanOne :=
      (Measure.map_map rows_continuous_toEuclideanOne.measurable hY).symm
    exact h1.trans (by simpa [μ_η₁, μ_Y, hmap_Y] using hTD_iff)
  have hR_truncDrift_eq : ∀ n, (R n).truncDrift (h ^ 2) =
      toEuclideanOne (∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) := by
    intro n
    dsimp [R]
    rw [rows_truncDrift_rows_orthantPairOfFamily (fun j : Fin (m n) => P.map (η₁ n j))
      (hsupp_η₁ n) (sq_nonneg h)]
    have hj (j : Fin (m n)) :
        ∫ x in {x : E | ‖x‖ ≤ h ^ 2}, x ∂(P.map (η₁ n j)) =
          toEuclideanOne (∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) := by
      have hmeas_η₁ : Measurable (η₁ n j) :=
        rows_continuous_toEuclideanOne.measurable.comp ((hnull.measurable n j).pow_const 2)
      rw [rows_setIntegral_map_id (P := P) (f := η₁ n j) hmeas_η₁ (h := h ^ 2)]
      have hset : {ω | ‖η₁ n j ω‖ ≤ h ^ 2} = {ω | |ξ n j ω| ≤ h} := by
        ext ω
        dsimp [η₁, η]
        rw [rows_toEuclideanOne_norm, abs_of_nonneg (sq_nonneg (ξ n j ω)),
          sq_le_sq, abs_of_nonneg hh.le]
      rw [hset]
      have hB : MeasurableSet {ω : Ω | |ξ n j ω| ≤ h} :=
        (isClosed_le continuous_abs continuous_const).measurableSet.preimage (hnull.measurable n j)
      have hfun : (fun ω => η₁ n j ω) = fun ω => toEuclideanOne (ξ n j ω ^ 2) := by
        funext ω
        rfl
      rw [hfun, rows_setIntegral_toEuclideanOne_real hB (fun ω => ξ n j ω ^ 2)]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    exact (rows_toEuclideanOne_sum Finset.univ
      (fun j : Fin (m n) => ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P)).symm
  have hTY_truncDrift_eq : T_Y.truncDrift (h ^ 2) =
      toEuclideanOne ((a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν) := by
    rw [OrthantPair.truncDrift, hTY_drift, hTY_levy]
    have h2 : ∫ x in {x : E | ‖x‖ ≤ h ^ 2}, x
        ∂((ν.map (fun x : ℝ => x ^ 2)).map toEuclideanOne) =
        toEuclideanOne (∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν) := by
      rw [rows_setIntegral_map_id (P := ν.map (fun x : ℝ => x ^ 2)) (f := toEuclideanOne)
        rows_continuous_toEuclideanOne.measurable (h := h ^ 2)]
      simpa [rows_toEuclideanOne_norm] using rows_integral_toEuclideanOne_sq_map (ν := ν) hh
    rw [h2, ← rows_toEuclideanOne_add]
  have hDRIFT_iff_RHS :
      Tendsto (fun n => (R n).truncDrift (h ^ 2)) atTop (𝓝 (T_Y.truncDrift (h ^ 2))) ↔
        Tendsto (fun n => ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) atTop
          (𝓝 ((a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν)) := by
    have hfun : (fun n => (R n).truncDrift (h ^ 2)) =
        fun n => toEuclideanOne (∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) :=
      funext hR_truncDrift_eq
    rw [hfun, hTY_truncDrift_eq, rows_tendsto_toEuclideanOne_iff]
  have hlevy_conv_RHS :
      TendstoPunctured (fun n => (R n).levy) atTop T_Y.levy ↔
        TendstoPunctured (fun n => ∑ j, P.map (ξ n j)) atTop ν := by
    rw [rows_tendstoPunctured_orthantPairOfFamily_iff ν₂ hsupp_η₁]
    have hterm (n : ℕ) (j : Fin (m n)) :
        P.map (η₁ n j) = ((P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne := by
      have hmeas_sq : Measurable fun ω : Ω => ξ n j ω ^ 2 :=
        (by fun_prop : Measurable fun x : ℝ => x ^ 2).comp (hnull.measurable n j)
      have h1 : P.map (η₁ n j) = (P.map (fun ω => ξ n j ω ^ 2)).map toEuclideanOne := by
        dsimp [η₁, η]
        exact (Measure.map_map rows_continuous_toEuclideanOne.measurable hmeas_sq).symm
      have h2 : (P.map (fun ω => ξ n j ω ^ 2)).map toEuclideanOne =
          ((P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne := by
        congr 1
        have hmeas_sq_real : Measurable fun x : ℝ => x ^ 2 := by fun_prop
        exact (Measure.map_map hmeas_sq_real (hnull.measurable n j)).symm
      exact h1.trans h2
    have hsum_η₁ (n : ℕ) :
        ∑ j, P.map (η₁ n j) = ((∑ j, P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne := by
      calc
        ∑ j, P.map (η₁ n j) =
            ∑ j, ((P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne :=
              Finset.sum_congr rfl fun j _ => hterm n j
        _ = (∑ j, (P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne :=
              (rows_map_finsetSum rows_continuous_toEuclideanOne.measurable _).symm
        _ = ((∑ j, P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne := by
              rw [rows_map_finsetSum (by fun_prop : Measurable fun x : ℝ => x ^ 2)]
    have hsum_fun : (fun n => ∑ j, P.map (η₁ n j)) =
        fun n => ((∑ j, P.map (ξ n j)).map (fun x : ℝ => x ^ 2)).map toEuclideanOne :=
      funext hsum_η₁
    rw [hsum_fun, hTY_levy]
    have hμsymm_sum : ∀ n, (∑ j, P.map (ξ n j)).map (fun x : ℝ => -x) = ∑ j, P.map (ξ n j) := by
      intro n
      rw [rows_map_finsetSum continuous_neg.measurable]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (P.map (ξ n j)).map (fun x : ℝ => -x) = P.map (fun ω => -ξ n j ω) := by
          rw [Measure.map_map continuous_neg.measurable (hnull.measurable n j)]
          rfl
        _ = P.map (ξ n j) := (hsymm n j).map_eq.symm
    have hsq := rows_tendstoPunctured_sq_iff (μ := fun n => ∑ j, P.map (ξ n j)) (ν := ν)
      hμsymm_sum hν
    have htoE1 := (rows_tendstoPunctured_toEuclideanOne_iff
      (μ := fun n => (∑ j, P.map (ξ n j)).map (fun x : ℝ => x ^ 2))
      (ν := ν.map (fun x : ℝ => x ^ 2))).symm
    exact htoE1.trans hsq.symm
  have hRHS_comb :
      TendstoInDistribution (fun n ω => ∑ j, ξ n j ω ^ 2) atTop Y (fun _ => P) P₂ ↔
        (TendstoPunctured (fun n => ∑ j, P.map (ξ n j)) atTop ν ∧
          Tendsto (fun n => ∑ j, ∫ ω in {ω | |ξ n j ω| ≤ h}, ξ n j ω ^ 2 ∂P) atTop
            (𝓝 ((a : ℝ) + ∫ y in {y : ℝ | |y| ≤ h}, y ^ 2 ∂ν))) := by
    rw [hRHS_iff, hiff_μ'', horth_app, hDRIFT_iff_RHS, hlevy_conv_RHS]
    constructor
    · rintro ⟨hcov, hpunct⟩
      exact ⟨hpunct, hcov⟩
    · rintro ⟨hpunct, hcov⟩
      exact ⟨hcov, hpunct⟩
  exact hLHS_comb.trans hRHS_comb.symm

end SymmetricArray

end Kallenberg.Internal.InfinitelyDivisible
