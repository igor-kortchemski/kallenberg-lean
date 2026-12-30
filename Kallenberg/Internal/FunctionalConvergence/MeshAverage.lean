/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions

import Kallenberg.Internal.Feller.ResolventEquation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results: Discounted step averages

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Feller
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.MeshAverage

/-- Every power of a contraction operator has operator norm at most one. -/
theorem norm_pow_le_one {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U : B →L[ℝ] B) (hu : ‖U‖ ≤ 1) (n : ℕ) : ‖U ^ n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  · calc ‖U ^ n‖ ≤ ‖U‖ ^ n := norm_pow_le' U hn
      _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg U) hu n
      _ = 1 := one_pow n

/-- The exponentially weighted powers of an operator are strongly measurable, even when the space
is not separable, because they factor through the countable range of the floor. -/
private lemma stronglyMeasurable_weighted_power {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (U : B →L[ℝ] B) (h : ℝ≥0) :
    StronglyMeasurable
      (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) : ℝ≥0 → (B →L[ℝ] B)) := by
  have hfloor : Measurable (fun t : ℝ≥0 ↦ ⌊t / h⌋₊) :=
    (Measurable.div measurable_id measurable_const).nat_floor
  have hpow : StronglyMeasurable
      (fun t : ℝ≥0 ↦ U ^ ⌊t / h⌋₊ : ℝ≥0 → (B →L[ℝ] B)) :=
    (StronglyMeasurable.of_discrete (f := fun n : ℕ ↦ U ^ n)).comp_measurable hfloor
  have hexp : StronglyMeasurable (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) : ℝ≥0 → ℝ) :=
    (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).stronglyMeasurable
  exact hexp.smul hpow

/-- The exponential weight `exp (-t)` is integrable on the nonnegative half-line. -/
private lemma integrable_exp_neg :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) lebesgueNNReal := by
  simpa [neg_one_mul] using (integrable_exp_weight (lam := 1) (by norm_num : (0 : ℝ) < 1))

/-- The integral of the exponential weight `exp (-t)` on the nonnegative half-line is one. -/
private lemma integral_exp_neg :
    (∫ t : ℝ≥0, Real.exp (-(t : ℝ)) ∂lebesgueNNReal) = 1 := by
  have := integral_exp_weight (lam := 1) (by norm_num : (0 : ℝ) < 1)
  simpa [neg_one_mul] using this

/-- The exponentially weighted powers of a contraction are Bochner integrable. -/
private lemma integrable_weighted_power {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (U : B →L[ℝ] B) (hu : ‖U‖ ≤ 1) (h : ℝ≥0) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) : ℝ≥0 → (B →L[ℝ] B))
      lebesgueNNReal := by
  have hsm := stronglyMeasurable_weighted_power U h
  refine integrable_exp_neg.mono' hsm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_pow_le_one U hu ⌊t / h⌋₊)

/-- The Bochner integral of the exponentially weighted powers of a contraction has norm at most
one. -/
private lemma norm_weighted_power_integral_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (U : B →L[ℝ] B) (hu : ‖U‖ ≤ 1) (h : ℝ≥0) :
    ‖∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) ∂lebesgueNNReal‖ ≤ 1 := by
  have hint := integrable_weighted_power U hu h
  calc ‖∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) ∂lebesgueNNReal‖
      ≤ ∫ t : ℝ≥0, ‖Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊)‖ ∂lebesgueNNReal :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ≥0, Real.exp (-(t : ℝ)) ∂lebesgueNNReal := by
        refine integral_mono_ae hint.norm integrable_exp_neg ?_
        filter_upwards with t
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_pow_le_one U hu ⌊t / h⌋₊)
    _ = 1 := integral_exp_neg

/-- The exponential weight has mass `1 - exp (-h)` on `[0, h)`. -/
private lemma integral_exp_Iio (h : ℝ≥0) :
    (∫ t in Set.Iio h, Real.exp (-(t : ℝ)) ∂lebesgueNNReal) = 1 - Real.exp (-(h : ℝ)) := by
  have hsplit := integral_add_compl (s := Set.Iio h) measurableSet_Iio integrable_exp_neg
  rw [Set.compl_Iio] at hsplit
  have htail_eq : (∫ t in Set.Ici h, Real.exp (-(t : ℝ)) ∂lebesgueNNReal) =
      ∫ s : ℝ≥0, Real.exp (-((h : ℝ) + (s : ℝ))) ∂lebesgueNNReal := by
    rw [← integral_indicator measurableSet_Ici (f := fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)))]
    rw [← setIntegral_Ici_eq_indicator_lebesgueNNReal (g := fun x : ℝ ↦ Real.exp (-x)) h]
    exact (integral_add_lebesgueNNReal (fun x : ℝ ↦ Real.exp (-x)) h).symm
  have htail_val : (∫ s : ℝ≥0, Real.exp (-((h : ℝ) + (s : ℝ))) ∂lebesgueNNReal) =
      Real.exp (-(h : ℝ)) := by
    have hfun : (fun s : ℝ≥0 ↦ Real.exp (-((h : ℝ) + (s : ℝ)))) =
        fun s : ℝ≥0 ↦ Real.exp (-(h : ℝ)) * Real.exp (-(s : ℝ)) := by
      funext s
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul, integral_exp_neg, mul_one]
  rw [htail_eq, htail_val, integral_exp_neg] at hsplit
  linarith

/-- Splitting the discounted average of the step powers at the step size `h` gives
`A b = (1 - exp (-h)) • b + exp (-h) • U (A b)`. -/
private lemma integral_weighted_power_apply_decomp {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (U : B →L[ℝ] B) (hu : ‖U‖ ≤ 1) {h : ℝ≥0} (hp : 0 < h)
    (b : B) :
    (∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) b ∂lebesgueNNReal) =
      (1 - Real.exp (-(h : ℝ))) • b +
        Real.exp (-(h : ℝ)) •
          U (∫ s : ℝ≥0, Real.exp (-(s : ℝ)) • (U ^ ⌊s / h⌋₊) b ∂lebesgueNNReal) := by
  let f : ℝ≥0 → B := fun t ↦ Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) b
  have hf_int : Integrable f lebesgueNNReal := by
    have h := (ContinuousLinearMap.apply ℝ B b).integrable_comp (integrable_weighted_power U hu h)
    simpa [f, ContinuousLinearMap.apply_apply, smul_apply] using h
  have hsplit := integral_add_compl (s := Set.Iio h) measurableSet_Iio hf_int
  rw [Set.compl_Iio] at hsplit
  have hfirst : (∫ t in Set.Iio h, f t ∂lebesgueNNReal) =
      (1 - Real.exp (-(h : ℝ))) • b := by
    have hcongr : (∫ t in Set.Iio h, f t ∂lebesgueNNReal) =
        ∫ t in Set.Iio h, Real.exp (-(t : ℝ)) • b ∂lebesgueNNReal := by
      refine setIntegral_congr_fun measurableSet_Iio ?_
      intro t ht
      have ht' : t / h < 1 := by
        rw [div_lt_one hp]
        exact ht
      have hfloor : ⌊t / h⌋₊ = 0 := Nat.floor_eq_zero.mpr ht'
      dsimp only [f]
      rw [hfloor, pow_zero]
      simp
    rw [hcongr, integral_smul_const, integral_exp_Iio h]
  have htail : (∫ t in Set.Ici h, f t ∂lebesgueNNReal) =
      Real.exp (-(h : ℝ)) • U (∫ s : ℝ≥0, f s ∂lebesgueNNReal) := by
    let g : ℝ → B := fun x ↦ f x.toNNReal
    have hstep1 : (∫ t in Set.Ici h, f t ∂lebesgueNNReal) =
        ∫ s : ℝ≥0, g ((h : ℝ) + (s : ℝ)) ∂lebesgueNNReal := by
      rw [← integral_indicator measurableSet_Ici (f := f)]
      have hfun : (Set.Ici h).indicator f = (Set.Ici h).indicator (fun u : ℝ≥0 ↦ g u) := by
        funext u
        simp [g, Real.toNNReal_coe]
      rw [hfun, ← setIntegral_Ici_eq_indicator_lebesgueNNReal (g := g) h,
        ← integral_add_lebesgueNNReal g h]
    have hpoint : ∀ s : ℝ≥0, g ((h : ℝ) + (s : ℝ)) =
        Real.exp (-(h : ℝ)) • U (f s) := by
      intro s
      have htoNN : Real.toNNReal ((h : ℝ) + (s : ℝ)) = h + s := by
        rw [← NNReal.coe_add]
        exact Real.toNNReal_coe
      dsimp only [g]
      rw [htoNN]
      dsimp only [f]
      have hdiv : (h + s) / h = s / h + 1 := by
        rw [add_div, div_self hp.ne', add_comm]
      have hfloor : ⌊(h + s) / h⌋₊ = ⌊s / h⌋₊ + 1 := by
        rw [hdiv, Nat.floor_add_one zero_le]
      rw [NNReal.coe_add, hfloor, pow_succ', mul_apply_eq_comp, map_smul, smul_smul]
      congr 1
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hstep1]
    calc ∫ s : ℝ≥0, g ((h : ℝ) + (s : ℝ)) ∂lebesgueNNReal
        = ∫ s : ℝ≥0, Real.exp (-(h : ℝ)) • U (f s) ∂lebesgueNNReal := by
            apply integral_congr_ae
            filter_upwards with s
            exact hpoint s
      _ = Real.exp (-(h : ℝ)) • ∫ s : ℝ≥0, U (f s) ∂lebesgueNNReal := by
            rw [integral_smul]
      _ = Real.exp (-(h : ℝ)) • U (∫ s : ℝ≥0, f s ∂lebesgueNNReal) := by
            rw [ContinuousLinearMap.integral_comp_comm U hf_int]
  refine hsplit.symm.trans ?_
  rw [hfirst, htail]

/-- The decomposition `A = (1 - exp (-h)) • b + exp (-h) • U A` is equivalent to
`U A - A = (exp h - 1) • (A - b)`. -/
private lemma eq_of_decomp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : B →L[ℝ] B} {h : ℝ≥0} {b A : B}
    (hdecomp : A = (1 - Real.exp (-(h : ℝ))) • b + Real.exp (-(h : ℝ)) • U A) :
    U A - A = (Real.exp h - 1) • (A - b) := by
  set q : ℝ := Real.exp (-(h : ℝ))
  set e : ℝ := Real.exp (h : ℝ)
  have hqe : e * q = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul : e • A = (e - 1) • b + U A := by
    have hdecomp' : A = (1 - q) • b + q • U A := hdecomp
    calc e • A = e • ((1 - q) • b + q • U A) := by
          conv_lhs => rw [hdecomp']
      _ = e • ((1 - q) • b) + e • (q • U A) := by rw [smul_add]
      _ = (e * (1 - q)) • b + (e * q) • U A := by rw [smul_smul, smul_smul]
      _ = (e - 1) • b + U A := by
            have h1 : e * (1 - q) = e - 1 := by
              rw [mul_sub, mul_one, hqe]
            rw [h1, hqe, one_smul]
  have hUA : U A = e • A - (e - 1) • b := by
    rw [hmul]
    abel
  rw [hUA]
  have hsub : e • A - A = (e - 1) • A := by
    rw [sub_smul, one_smul]
  calc (e • A - (e - 1) • b) - A
      = (e • A - A) - (e - 1) • b := by abel
    _ = (e - 1) • A - (e - 1) • b := by rw [hsub]
    _ = (e - 1) • (A - b) := by rw [smul_sub]

/-- For a contraction `U` on a Banach space and a positive step `h`, the exponentially weighted
average `R b = ∫ t, exp (-t) • U ^ ⌊t / h⌋₊ b` of the step powers defines a contraction `R`
commuting with `U` and satisfying `U (R b) - R b = (exp h - 1) • (R b - b)`. -/
theorem exists_discounted_average {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (U : B →L[ℝ] B) (hu : ‖U‖ ≤ 1) {h : ℝ≥0} (hp : 0 < h) :
    ∃ R : B →L[ℝ] B, ‖R‖ ≤ 1 ∧
      (∀ b, R b = ∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) b ∂lebesgueNNReal) ∧
      (∀ b, U (R b) = R (U b)) ∧
      ∀ b, U (R b) - R b = (Real.exp h - 1) • (R b - b) := by
  let F : ℝ≥0 → B →L[ℝ] B := fun t ↦ Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊)
  have hF_int : Integrable F lebesgueNNReal := integrable_weighted_power U hu h
  let R : B →L[ℝ] B := ∫ t : ℝ≥0, F t ∂lebesgueNNReal
  have hR_norm : ‖R‖ ≤ 1 := norm_weighted_power_integral_le U hu h
  have hR_apply_F : ∀ b : B, R b = ∫ t : ℝ≥0, F t b ∂lebesgueNNReal := by
    intro b
    have hcomm := (ContinuousLinearMap.apply ℝ B b).integral_comp_comm hF_int
    simpa [R, ContinuousLinearMap.apply_apply] using hcomm.symm
  have hRapply : ∀ b : B, R b =
      ∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) b ∂lebesgueNNReal := by
    intro b
    simpa [F, smul_apply] using hR_apply_F b
  have hRcomm : ∀ b : B, U (R b) = R (U b) := by
    intro b
    have hfb_int : Integrable (fun t : ℝ≥0 ↦ F t b) lebesgueNNReal := by
      have h := (ContinuousLinearMap.apply ℝ B b).integrable_comp hF_int
      simpa [F, ContinuousLinearMap.apply_apply] using h
    have hshift : ∀ t : ℝ≥0, U (F t b) = F t (U b) := by
      intro t
      dsimp only [F]
      rw [smul_apply, smul_apply, map_smul]
      have h1 : U ((U ^ ⌊t / h⌋₊) b) = (U ^ (⌊t / h⌋₊ + 1)) b := by
        rw [pow_succ', mul_apply_eq_comp]
      have h2 : (U ^ ⌊t / h⌋₊) (U b) = (U ^ (⌊t / h⌋₊ + 1)) b := by
        rw [← mul_apply_eq_comp, ← pow_succ]
      rw [h1, h2]
    calc U (R b) = U (∫ t : ℝ≥0, F t b ∂lebesgueNNReal) := by rw [hR_apply_F b]
      _ = ∫ t : ℝ≥0, U (F t b) ∂lebesgueNNReal :=
          (ContinuousLinearMap.integral_comp_comm U hfb_int).symm
      _ = ∫ t : ℝ≥0, F t (U b) ∂lebesgueNNReal := by
          apply integral_congr_ae
          filter_upwards with t
          exact hshift t
      _ = R (U b) := by rw [hR_apply_F (U b)]
  have hReq : ∀ b : B, U (R b) - R b = (Real.exp h - 1) • (R b - b) := by
    intro b
    have hRdecomp : R b =
        (1 - Real.exp (-(h : ℝ))) • b + Real.exp (-(h : ℝ)) • U (R b) := by
      calc R b = ∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U ^ ⌊t / h⌋₊) b ∂lebesgueNNReal :=
            hRapply b
        _ = (1 - Real.exp (-(h : ℝ))) • b +
              Real.exp (-(h : ℝ)) •
                U (∫ s : ℝ≥0,
                  Real.exp (-(s : ℝ)) • (U ^ ⌊s / h⌋₊) b ∂lebesgueNNReal) :=
              integral_weighted_power_apply_decomp U hu hp b
        _ = (1 - Real.exp (-(h : ℝ))) • b + Real.exp (-(h : ℝ)) • U (R b) := by
              rw [hRapply b]
    exact eq_of_decomp hRdecomp
  exact ⟨R, hR_norm, hRapply, hRcomm, hReq⟩

end Kallenberg.Internal.FunctionalConvergence.MeshAverage
