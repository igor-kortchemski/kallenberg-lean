/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Markov.Visits
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.ParticleSystems.MotionLaws
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-! # Auxiliary results: Conditioning one increment of a long sum

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`.

Conditioning one increment of a long sum of independent and identically distributed vectors on an
event of positive probability does not change the law of the sum much, in total variation. By
symmetry the conditioned increment may be any of the increments; averaging over them replaces the
conditioning by the density `(frequency of the event) / μ A`, which tends to one by the strong law
of large numbers. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace Kallenberg.Internal.ParticleSystems.SymmetricIncrement

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- The evaluations are independent under the infinite power of a law. -/
private theorem iIndepFun_eval (μ : Measure D) [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ℕ) (x : ℕ → D) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- The joint law of a sum of evaluations and of an evaluation outside the sum, from the law of the
sum. -/
private theorem map_sum_prodMk (μ : Measure D) [IsProbabilityMeasure μ] {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ (∑ j ∈ s, x j, x i)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x ↦ ∑ j ∈ s, x j).prod μ := by
  have h := (iIndepFun_eval μ).indepFun_finsetSum_of_notMem (fun j ↦ measurable_pi_apply j) hi
  have hs : (∑ j ∈ s, fun x : ℕ → D ↦ x j) = fun x ↦ ∑ j ∈ s, x j := by
    ext1 x
    simp
  rw [hs] at h
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (measurable_pi_apply i).aemeasurable).1 h,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i]

/-- A sum of `k` evaluations has the law `μ.convPower k` under the infinite power of `μ`. -/
private theorem map_sum (μ : Measure D) [IsProbabilityMeasure μ] (s : Finset ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ ∑ j ∈ s, x j) = μ.convPower s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Measure.convPower]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Measure.convPower, ← ih, Measure.conv, ← map_sum_prodMk μ hi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext1 x
    simp [Finset.sum_insert hi, add_comm]

/-- The probability that a sum of `n + 1` evaluations is in `B` and that one of them is in `A`. -/
private theorem real_sum_mem_inter (μ : Measure D) [IsProbabilityMeasure μ] {A B : Set D} (ha : MeasurableSet A)
    (hp : μ A ≠ 0) (hB : MeasurableSet B) {n i : ℕ} (hi : i ∈ Finset.range (n + 1)) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        ((fun x ↦ x i) ⁻¹' A ∩ (fun x ↦ ∑ j ∈ Finset.range (n + 1), x j) ⁻¹' B) =
      μ.real A * (μ.convPower n ∗ ProbabilityTheory.cond μ A).real B := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ n
  have hcard : ((Finset.range (n + 1)).erase i).card = n := by
    rw [Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
  have hlaw := map_sum_prodMk μ (Finset.notMem_erase i (Finset.range (n + 1)))
  rw [map_sum, hcard] at hlaw
  have hadd : MeasurableSet ((fun p : D × D ↦ p.1 + p.2) ⁻¹' B) := measurable_add hB
  have hrestrict : μ.restrict A = μ A • ProbabilityTheory.cond μ A := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top μ A), one_smul]
  have hset : (fun x : ℕ → D ↦ x i) ⁻¹' A ∩ (fun x ↦ ∑ j ∈ Finset.range (n + 1), x j) ⁻¹' B =
      (fun x ↦ (∑ j ∈ (Finset.range (n + 1)).erase i, x j, x i)) ⁻¹'
        ((fun p : D × D ↦ p.1 + p.2) ⁻¹' B ∩ Set.univ ×ˢ A) := by
    ext x
    simp [← Finset.sum_erase_add _ _ hi, and_comm]
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, hset,
    ← Measure.map_apply (by fun_prop) (hadd.inter (MeasurableSet.univ.prod ha)), hlaw,
    ← Measure.restrict_apply hadd, ← Measure.prod_restrict, Measure.restrict_univ, hrestrict,
    Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul, Measure.conv, Measure.map_apply measurable_add hB]

/-- The frequency of the visits to `A` among the first `n + 1` evaluations, divided by `μ A`. -/
private noncomputable def density (μ : Measure D) (A : Set D) (n : ℕ) (x : ℕ → D) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) (x i)) / ((n + 1 : ℕ) : ℝ) / μ.real A

private theorem measurable_density (μ : Measure D) {A : Set D} (ha : MeasurableSet A) (n : ℕ) :
    Measurable (density μ A n) := by
  have h : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator ha
  exact ((Finset.measurable_sum _ fun i _ ↦ h.comp (measurable_pi_apply i)).div_const _).div_const _

private theorem density_nonneg (μ : Measure D) (A : Set D) (n : ℕ) (x : ℕ → D) : 0 ≤ density μ A n x :=
  div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Nat.cast_nonneg _)) measureReal_nonneg

private theorem density_le (μ : Measure D) (A : Set D) (n : ℕ) (x : ℕ → D) : density μ A n x ≤ 1 / μ.real A := by
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  refine (div_le_one (by positivity)).2 ?_
  calc ∑ i ∈ Finset.range (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) (x i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    _ = ((n + 1 : ℕ) : ℝ) := by simp

private theorem abs_density_sub_one_le (μ : Measure D) (A : Set D) (n : ℕ) (x : ℕ → D) :
    |density μ A n x - 1| ≤ 1 + 1 / μ.real A := by
  have h0 := density_nonneg μ A n x
  have h1 := density_le μ A n x
  rw [abs_le]
  constructor <;> linarith

private theorem integrable_density (μ : Measure D) [IsProbabilityMeasure μ] {A : Set D} (ha : MeasurableSet A)
    (n : ℕ) : Integrable (density μ A n) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  Integrable.of_bound (measurable_density μ ha n).aestronglyMeasurable (1 / μ.real A)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (density_nonneg μ A n x)]
      exact density_le μ A n x)

/-- The law of the sum with one conditioned increment is the integral of the density over the event.
-/
private theorem setIntegral_density (μ : Measure D) [IsProbabilityMeasure μ] {A B : Set D} (ha : MeasurableSet A)
    (hp : μ A ≠ 0) (hB : MeasurableSet B) (n : ℕ) :
    ∫ x in (fun x : ℕ → D ↦ ∑ j ∈ Finset.range (n + 1), x j) ⁻¹' B, density μ A n x
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      (μ.convPower n ∗ ProbabilityTheory.cond μ A).real B := by
  have hq : μ.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ A)).2 hp
  have hind : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator ha
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ∫ x in (fun x : ℕ → D ↦ ∑ j ∈ Finset.range (n + 1), x j) ⁻¹' B, A.indicator (fun _ ↦ (1 : ℝ)) (x i)
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      μ.real A * (μ.convPower n ∗ ProbabilityTheory.cond μ A).real B := by
    intro i hi
    have hAi : MeasurableSet ((fun x : ℕ → D ↦ x i) ⁻¹' A) := measurable_pi_apply i ha
    rw [← real_sum_mem_inter μ ha hp hB hi, ← measureReal_restrict_apply hAi, ← integral_indicator_one hAi]
    rfl
  unfold density
  rw [integral_div, integral_div, integral_finsetSum _ fun i _ ↦ ?_, Finset.sum_congr rfl hterm]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · refine Integrable.of_bound (hind.comp (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    exact (norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) (x i)).trans_eq norm_one

/-- The bound of the difference of the probabilities of an event, uniform in the event. -/
private theorem abs_real_sub_le (μ : Measure D) [IsProbabilityMeasure μ] {A B : Set D} (ha : MeasurableSet A)
    (hp : μ A ≠ 0) (hB : MeasurableSet B) (n : ℕ) :
    |(μ.convPower n ∗ ProbabilityTheory.cond μ A).real B - (μ.convPower (n + 1)).real B| ≤
      ∫ x, |density μ A n x - 1| ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hint := (integrable_density μ ha n).sub (integrable_const (1 : ℝ))
  have hsum : Measurable fun x : ℕ → D ↦ ∑ j ∈ Finset.range (n + 1), x j := by fun_prop
  have hlaw : (μ.convPower (n + 1)).real B =
      ∫ _x in (fun x : ℕ → D ↦ ∑ j ∈ Finset.range (n + 1), x j) ⁻¹' B, (1 : ℝ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← map_measureReal_apply hsum hB, map_sum, Finset.card_range]
  rw [hlaw, ← setIntegral_density μ ha hp hB n,
    ← integral_sub (integrable_density μ ha n).integrableOn (integrable_const _)]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _))

/-- The density tends to one in mean. -/
private theorem tendsto_integral_abs_density_sub_one (μ : Measure D) [IsProbabilityMeasure μ] {A : Set D}
    (ha : MeasurableSet A) (hp : μ A ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ x, |density μ A n x - 1| ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) atTop (𝓝 0) := by
  have hq : μ.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ A)).2 hp
  have hind : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator ha
  have hident : ∀ i : ℕ, IdentDistrib (fun x : ℕ → D ↦ x i) (fun x ↦ x 0) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0]⟩
  have hmean : ∫ x : ℕ → D, A.indicator (fun _ ↦ (1 : ℝ)) (x 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = μ.real A := by
    rw [← integral_map (φ := fun x : ℕ → D ↦ x 0) (measurable_pi_apply 0).aemeasurable hind.aestronglyMeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0]
    exact integral_indicator_one ha
  have hslln := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (fun (i : ℕ) (x : ℕ → D) ↦ A.indicator (fun _ ↦ (1 : ℝ)) (x i))
    (Integrable.of_bound (hind.comp (measurable_pi_apply 0)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦
      (norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) (x 0)).trans_eq norm_one))
    (fun i j hij ↦ ((iIndepFun_eval μ).comp (fun _ ↦ A.indicator fun _ ↦ (1 : ℝ)) fun _ ↦ hind).indepFun hij)
    (fun i ↦ (hident i).comp hind)
  rw [hmean] at hslln
  rw [← integral_zero (ℕ → D) ℝ (μ := Measure.infinitePi fun _ : ℕ ↦ μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1 + 1 / μ.real A)
    (fun n ↦ ((integrable_density μ ha n).sub (integrable_const (1 : ℝ))).abs.aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_density_sub_one_le μ A n x) ?_
  filter_upwards [hslln] with x hx
  have h := (((hx.comp (tendsto_add_atTop_nat 1)).div_const (μ.real A)).sub_const 1).abs
  rw [div_self hq, sub_self, abs_zero] at h
  exact h

/-- Conditioning one increment on an event of positive probability does not change, in the limit,
the law of a long sum of independent increments of law `μ`: the total variation distance between
`μ^{*n} * μ(· | A)` and `μ^{*(n+1)}` tends to zero. -/
theorem conditioned (μ : Measure D) [IsProbabilityMeasure μ] {A : Set D}
    (ha : MeasurableSet A) (hp : μ A ≠ 0) :
    Tendsto (fun n : ℕ ↦ etvDist (μ.convPower n ∗ ProbabilityTheory.cond μ A)
      (μ.convPower (n+1))) atTop (𝓝 0) := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  have hcond : IsProbabilityMeasure (ProbabilityTheory.cond μ A) := cond_isProbabilityMeasure hp
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ENNReal.ofReal
      (∫ x, |density μ A n x - 1| ∂(Measure.infinitePi fun _ : ℕ ↦ μ))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.tendsto_ofReal (tendsto_integral_abs_density_sub_one μ ha hp)) (Or.inr ENNReal.ofNat_ne_top)
    rwa [ENNReal.ofReal_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun n ↦ ?_
  dsimp only
  rw [Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup]
  gcongr
  exact iSup₂_le fun B hB ↦ ENNReal.ofReal_le_ofReal (abs_real_sub_le μ ha hp hB n)

end Kallenberg.Internal.ParticleSystems.SymmetricIncrement
