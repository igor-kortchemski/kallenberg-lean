/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.PointProcesses.LocalIntegrableExpLeftLim
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.SimplePointProcess
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Internal.Feller.GoodPath
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # The compensated Poisson process and its predictable bracket

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.PointProcesses

/-! ### Moments of the Poisson law -/

private lemma summable_poissonWeight (r : ℝ≥0) : Summable (poissonWeight r) :=
  (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).summable

private lemma tsum_poissonWeight (r : ℝ≥0) : ∑' n : ℕ, poissonWeight r n = 1 :=
  (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).tsum_eq

private lemma poissonWeight_mul_pred_shift (r : ℝ≥0) (n : ℕ) :
    poissonWeight r (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 2 - 1)) =
      poissonWeight r n * (r : ℝ) ^ 2 := by
  unfold poissonWeight
  have h1 : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
  rw [h1]
  have hfac2 : (((n + 2).factorial : ℕ) : ℝ) =
      ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  rw [hfac2]
  have hpow : (r : ℝ) ^ (n + 2) = (r : ℝ) ^ n * (r : ℝ) ^ 2 := by rw [pow_add]
  rw [hpow]
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_poissonWeight_mul_pred (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))) := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))
  have hshift : ∀ n, f (n + 2) = poissonWeight r n * (r : ℝ) ^ 2 := by
    intro n
    dsimp [f]
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact poissonWeight_mul_pred_shift r n
  have hsum_shift : Summable (fun n => f (n + 2)) := by
    have := (summable_poissonWeight r).mul_right ((r : ℝ) ^ 2)
    simpa [hshift] using this
  exact (summable_nat_add_iff 2).mp hsum_shift

private lemma tsum_poissonWeight_mul_pred (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) = (r : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))
  have hshift : ∀ n, f (n + 2) = poissonWeight r n * (r : ℝ) ^ 2 := by
    intro n
    dsimp [f]
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
    exact poissonWeight_mul_pred_shift r n
  have hsum_shift : Summable (fun n => f (n + 2)) := by
    have := (summable_poissonWeight r).mul_right ((r : ℝ) ^ 2)
    simpa [hshift] using this
  have hsum_f : Summable f := (summable_nat_add_iff 2).mp hsum_shift
  have h := hsum_f.sum_add_tsum_nat_add 2
  have htsum_shift : ∑' n, f (n + 2) = (r : ℝ) ^ 2 := by
    calc ∑' n, f (n + 2) = ∑' n, poissonWeight r n * (r : ℝ) ^ 2 := by simp_rw [hshift]
      _ = (∑' n, poissonWeight r n) * (r : ℝ) ^ 2 := tsum_mul_right
      _ = 1 * (r : ℝ) ^ 2 := by rw [tsum_poissonWeight]
      _ = (r : ℝ) ^ 2 := one_mul _
  have hrange : ∑ i ∈ Finset.range 2, f i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  rw [hrange, zero_add, htsum_shift] at h
  exact h.symm

private lemma summable_poissonWeight_mul_id (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * (n : ℝ)) := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * (n : ℝ)
  have hshift : ∀ n, f (n + 1) = poissonWeight r n * (r : ℝ) := by
    intro n
    dsimp [f]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact poissonWeight_succ_mul r n
  have hsum_shift : Summable (fun n => f (n + 1)) := by
    have := (summable_poissonWeight r).mul_right (r : ℝ)
    simpa [hshift] using this
  exact (summable_nat_add_iff 1).mp hsum_shift

private lemma tsum_poissonWeight_mul_id (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * (n : ℝ) = r := by
  let f : ℕ → ℝ := fun n => poissonWeight r n * (n : ℝ)
  have hshift : ∀ n, f (n + 1) = poissonWeight r n * (r : ℝ) := by
    intro n
    dsimp [f]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact poissonWeight_succ_mul r n
  have hsum_shift : Summable (fun n => f (n + 1)) := by
    have := (summable_poissonWeight r).mul_right (r : ℝ)
    simpa [hshift] using this
  have hsum_f : Summable f := (summable_nat_add_iff 1).mp hsum_shift
  have h := hsum_f.sum_add_tsum_nat_add 1
  have hf0 : f 0 = 0 := by simp [f]
  have htsum_shift : ∑' n, f (n + 1) = (r : ℝ) := by
    calc ∑' n, f (n + 1) = ∑' n, poissonWeight r n * (r : ℝ) := by simp_rw [hshift]
      _ = (∑' n, poissonWeight r n) * (r : ℝ) := tsum_mul_right
      _ = 1 * (r : ℝ) := by rw [tsum_poissonWeight]
      _ = (r : ℝ) := one_mul _
  simpa [Finset.sum_range_one, hf0, htsum_shift] using h.symm

private lemma summable_poissonWeight_mul_sq (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * ((n : ℝ) ^ 2)) := by
  have hsplit : (fun n : ℕ => poissonWeight r n * ((n : ℝ) ^ 2)) =
      fun n => poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ) := by
    funext n
    have : (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by ring
    rw [this, mul_add]
  rw [hsplit]
  exact (summable_poissonWeight_mul_pred r).add (summable_poissonWeight_mul_id r)

private lemma tsum_poissonWeight_mul_sq (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * ((n : ℝ) ^ 2) = r + (r : ℝ) ^ 2 := by
  have hsplit : ∀ n : ℕ, poissonWeight r n * ((n : ℝ) ^ 2) =
      poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ) := by
    intro n
    have : (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by ring
    rw [this, mul_add]
  calc ∑' n, poissonWeight r n * ((n : ℝ) ^ 2)
        = ∑' n, (poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1)) + poissonWeight r n * (n : ℝ)) := by
          simp_rw [hsplit]
    _ = (∑' n, poissonWeight r n * ((n : ℝ) * ((n : ℝ) - 1))) + ∑' n, poissonWeight r n * (n : ℝ) :=
          (summable_poissonWeight_mul_pred r).tsum_add (summable_poissonWeight_mul_id r)
    _ = (r : ℝ) ^ 2 + r := by rw [tsum_poissonWeight_mul_pred, tsum_poissonWeight_mul_id]
    _ = r + (r : ℝ) ^ 2 := add_comm _ _

private lemma lintegral_natCast_sq_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ^ 2 ∂poissonMeasure r = (r : ℝ≥0∞) + (r : ℝ≥0∞) ^ 2 := by
  rw [lintegral_poissonMeasure]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (poissonWeight r n) * (n : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (poissonWeight r n * ((n : ℝ) ^ 2)) := by
    intro n
    have hn : (n : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_pow (Nat.cast_nonneg n) 2).symm
    rw [hn, ← ENNReal.ofReal_mul (poissonWeight_nonneg r n)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (poissonWeight_nonneg r n) (sq_nonneg _))
    (summable_poissonWeight_mul_sq r)]
  rw [tsum_poissonWeight_mul_sq]
  have hr2 : ENNReal.ofReal ((r : ℝ) ^ 2) = (r : ℝ≥0∞) ^ 2 := by
    rw [show (r : ℝ) ^ 2 = ((r ^ 2 : ℝ≥0) : ℝ) by norm_cast, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  rw [ENNReal.ofReal_add (NNReal.coe_nonneg r) (sq_nonneg _), ENNReal.ofReal_coe_nnreal, hr2]

private lemma integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n => Nat.cast_nonneg n)
    measurable_from_nat.aestronglyMeasurable]
  have hof : (fun n : ℕ => ENNReal.ofReal (n : ℝ)) = fun n : ℕ => (n : ℝ≥0∞) := by
    funext n; simp
  rw [hof, Kallenberg.Internal.PointProcesses.lintegral_natCast_poissonMeasure r]
  simp

private lemma integral_sq_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) + (r : ℝ) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n => sq_nonneg _)
    measurable_from_nat.aestronglyMeasurable]
  have hof : (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ 2)) = fun n : ℕ => (n : ℝ≥0∞) ^ 2 := by
    funext n
    rw [← ENNReal.ofReal_natCast n]
    exact ENNReal.ofReal_pow (Nat.cast_nonneg n) 2
  rw [hof, lintegral_natCast_sq_poissonMeasure r]
  have hsum : (r : ℝ≥0∞) + (r : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((r : ℝ) + (r : ℝ) ^ 2) := by
    have h1 : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [h1, ← ENNReal.ofReal_pow (NNReal.coe_nonneg r) 2,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg r) (sq_nonneg _)]
  rw [hsum, ENNReal.toReal_ofReal (by positivity)]

/-! ### Real-valued laws of Poisson counts -/

section PoissonCounting

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma memLp_two_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    measurable_from_nat.aestronglyMeasurable]
  have h : (fun n : ℕ => ‖(n : ℝ)‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun n : ℕ => (n : ℝ≥0∞) ^ 2 := by
    funext n
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ENNReal.rpow_ofNat,
      enorm_sq_eq_ofReal_sq, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg n) 2]
  rw [h, lintegral_natCast_sq_poissonMeasure r]
  exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.pow_lt_top (by simp)⟩

private lemma memLp_two_id_mapCast_poissonMeasure (r : ℝ≥0) :
    MemLp (id : ℝ → ℝ) 2 ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_from_nat.aemeasurable]
  simpa [Function.comp_def] using memLp_two_natCast_poissonMeasure r

private lemma integral_id_mapCast_poissonMeasure (r : ℝ≥0) :
    ∫ x : ℝ, x ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) := by
  rw [integral_map (f := fun x : ℝ => x) measurable_from_nat.aemeasurable
    measurable_id.aestronglyMeasurable]
  simpa [Function.comp_def] using integral_natCast_poissonMeasure r

private lemma integral_sq_id_mapCast_poissonMeasure (r : ℝ≥0) :
    ∫ x : ℝ, x * x ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) + (r : ℝ) ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x * x)
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by fun_prop
  rw [integral_map (f := fun x : ℝ => x * x) measurable_from_nat.aemeasurable hmeas]
  simpa [Function.comp_def, pow_two] using integral_sq_natCast_poissonMeasure r

omit [IsProbabilityMeasure P] in
private lemma hasLaw_real_natCast_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    HasLaw (fun ω => (N u ω : ℝ)) ((poissonMeasure (c * u)).map (Nat.cast : ℕ → ℝ)) P := by
  have h0 := hN.hasLaw_increment 0 u
  simp only [zero_add] at h0
  have hN0 : (fun ω => N u ω - N 0 ω) =ᵐ[P] fun ω => N u ω := by
    filter_upwards [hN.zero_ae] with ω hω
    simp [hω]
  have hNat : HasLaw (fun ω => N u ω) (poissonMeasure (c * u)) P := h0.congr hN0.symm
  have hcast := (hasLaw_map (P := poissonMeasure (c * u))
    (X := fun n : ℕ => (n : ℝ)) measurable_from_nat.aemeasurable).comp hNat
  simpa [Function.comp_def] using hcast

omit [IsProbabilityMeasure P] in
private lemma hasLaw_real_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => (N t ω : ℝ) - (N s ω : ℝ))
      ((poissonMeasure (c * (t - s))).map (Nat.cast : ℕ → ℝ)) P := by
  have h := hN.hasLaw_increment s (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  have hcast := (hasLaw_map (P := poissonMeasure (c * (t - s)))
    (X := fun n : ℕ => (n : ℝ)) measurable_from_nat.aemeasurable).comp h
  have hmono : (fun ω => ((N t ω - N s ω : ℕ) : ℝ)) =ᵐ[P]
      fun ω => (N t ω : ℝ) - (N s ω : ℝ) := by
    filter_upwards [hN.monotone_ae] with ω hω
    exact Nat.cast_sub (hω hst)
  refine hcast.congr ?_
  simpa [Function.comp_def] using hmono.symm

omit [IsProbabilityMeasure P] in
private lemma memLp_two_real_natCast_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    MemLp (fun ω => (N u ω : ℝ)) 2 P :=
  (hasLaw_real_natCast_of_isPoissonCounting hN u).memLp
    (memLp_two_id_mapCast_poissonMeasure (c * u))

omit [IsProbabilityMeasure P] in
private lemma memLp_two_real_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω => (N t ω : ℝ) - (N s ω : ℝ)) 2 P :=
  (hasLaw_real_sub_of_isPoissonCounting hN hst).memLp
    (memLp_two_id_mapCast_poissonMeasure (c * (t - s)))

omit [IsProbabilityMeasure P] in
private lemma integral_real_natCast_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    ∫ ω, (N u ω : ℝ) ∂P = (c : ℝ) * (u : ℝ) := by
  have hlaw := hasLaw_real_natCast_of_isPoissonCounting hN u
  have h := hlaw.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  simpa [Function.comp_def] using h.trans (integral_id_mapCast_poissonMeasure (c * u))

omit [IsProbabilityMeasure P] in
private lemma integral_sq_real_natCast_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    ∫ ω, (N u ω : ℝ) * (N u ω : ℝ) ∂P =
      (c : ℝ) * (u : ℝ) + ((c : ℝ) * (u : ℝ)) ^ 2 := by
  have hlaw := hasLaw_real_natCast_of_isPoissonCounting hN u
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x * x)
      ((poissonMeasure (c * u)).map (Nat.cast : ℕ → ℝ)) := by fun_prop
  have h := hlaw.integral_comp (f := fun x : ℝ => x * x) hmeas
  have h' : ∫ ω, (N u ω : ℝ) * (N u ω : ℝ) ∂P =
      ∫ x : ℝ, x * x ∂((poissonMeasure (c * u)).map (Nat.cast : ℕ → ℝ)) := by
    simpa [Function.comp_def] using h
  rw [h', integral_sq_id_mapCast_poissonMeasure (c * u), NNReal.coe_mul]

omit [IsProbabilityMeasure P] in
private lemma integral_real_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ((N t ω : ℝ) - (N s ω : ℝ)) ∂P = (c : ℝ) * ((t - s : ℝ≥0) : ℝ) := by
  have hlaw := hasLaw_real_sub_of_isPoissonCounting hN hst
  have h := hlaw.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  have h' : ∫ ω, ((fun x : ℝ => x) ((fun ω => (N t ω : ℝ) - (N s ω : ℝ)) ω)) ∂P =
      ∫ x : ℝ, x ∂((poissonMeasure (c * (t - s))).map (Nat.cast : ℕ → ℝ)) := h
  rw [integral_id_mapCast_poissonMeasure (c * (t - s))] at h'
  simpa [Function.comp_def] using h'

omit [IsProbabilityMeasure P] in
private lemma integral_sq_real_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ((N t ω : ℝ) - (N s ω : ℝ)) * ((N t ω : ℝ) - (N s ω : ℝ)) ∂P =
      (c : ℝ) * ((t - s : ℝ≥0) : ℝ) + ((c : ℝ) * ((t - s : ℝ≥0) : ℝ)) ^ 2 := by
  have hlaw := hasLaw_real_sub_of_isPoissonCounting hN hst
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x * x)
      ((poissonMeasure (c * (t - s))).map (Nat.cast : ℕ → ℝ)) := by fun_prop
  have h := hlaw.integral_comp (f := fun x : ℝ => x * x) hmeas
  have h' : ∫ ω, ((N t ω : ℝ) - (N s ω : ℝ)) * ((N t ω : ℝ) - (N s ω : ℝ)) ∂P =
      ∫ x : ℝ, x * x ∂((poissonMeasure (c * (t - s))).map (Nat.cast : ℕ → ℝ)) := by
    simpa [Function.comp_def] using h
  rw [h', integral_sq_id_mapCast_poissonMeasure (c * (t - s)), NNReal.coe_mul]

private lemma integral_sq_sub_mul_time_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    ∫ ω, ((N u ω : ℝ) - (c : ℝ) * (u : ℝ)) * ((N u ω : ℝ) - (c : ℝ) * (u : ℝ)) ∂P =
      (c : ℝ) * (u : ℝ) := by
  let R : ℝ := (c : ℝ) * (u : ℝ)
  let X : Ω → ℝ := fun ω => (N u ω : ℝ)
  have hXmem : MemLp X 2 P := memLp_two_real_natCast_of_isPoissonCounting hN u
  have hXint : Integrable X P := hXmem.integrable (by norm_num)
  have hX2int : Integrable (fun ω => X ω * X ω) P := hXmem.integrable_mul hXmem
  have hEq : (fun ω => ((N u ω : ℝ) - (c : ℝ) * (u : ℝ)) * ((N u ω : ℝ) - (c : ℝ) * (u : ℝ))) =
      fun ω => X ω * X ω - (2 * R) * X ω + R * R := by
    funext ω
    dsimp [X, R]
    ring
  rw [hEq]
  have h1 : Integrable (fun ω => X ω * X ω - (2 * R) * X ω) P :=
    hX2int.sub (hXint.const_mul (2 * R))
  have h2 : Integrable (fun _ : Ω => R * R) P := integrable_const _
  rw [integral_add h1 h2, integral_sub hX2int (hXint.const_mul (2 * R)), integral_const_mul,
    integral_const_mul, integral_const]
  rw [show (fun ω => X ω * X ω) = fun ω => (N u ω : ℝ) * (N u ω : ℝ) from rfl,
    integral_sq_real_natCast_of_isPoissonCounting hN u,
    show X = fun ω => (N u ω : ℝ) from rfl, integral_real_natCast_of_isPoissonCounting hN u]
  simp [probReal_univ, R]
  ring

/-! ### Paths of counting processes -/

private lemma eVariationOn_le_of_monotone_nonneg_le {a : ℝ≥0 → ℝ} (hmono : Monotone a)
    (ha0 : 0 ≤ a 0) {C : ℝ} (hC : ∀ t, a t ≤ C) :
    eVariationOn a Set.univ ≤ ENNReal.ofReal C := by
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (a (u (i + 1))) (a (u i)) = ENNReal.ofReal (a (u (i + 1)) - a (u i)) := by
    intro i _
    rw [edist_dist, Real.dist_eq, abs_of_nonneg]
    exact sub_nonneg_of_le (hmono (hu (Nat.le_succ i)))
  calc
    ∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal (a (u (i + 1)) - a (u i)) :=
          Finset.sum_congr rfl hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (a (u (i + 1)) - a (u i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact sub_nonneg_of_le (hmono (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (a (u n) - a (u 0)) := by
          rw [Finset.sum_range_sub (fun i => a (u i)) n]
    _ ≤ ENNReal.ofReal C := by
          apply ENNReal.ofReal_le_ofReal
          have ha_u0 : 0 ≤ a (u 0) := ha0.trans (hmono zero_le)
          have hleC : a (u n) ≤ C := hC (u n)
          linarith

end PoissonCounting

/-! ### The compensated Poisson process is a martingale and its square minus `ct` is one -/

section Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma martingale_sub_mul_time_and_sq_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω => (N t ω : ℝ)) 𝓕 P) :
    Martingale (fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)) 𝓕 P ∧
      Martingale (fun t ω =>
        ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)) * ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)) -
          (c : ℝ) * (t : ℝ)) 𝓕 P := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)
  let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω * M t ω - (c : ℝ) * (t : ℝ)
  change Martingale M 𝓕 P ∧ Martingale L 𝓕 P
  have hNadapt : StronglyAdapted 𝓕 (fun t ω => (N t ω : ℝ)) := hind.adapted.stronglyAdapted
  have hCadapt : StronglyAdapted 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) :=
    fun _ => stronglyMeasurable_const
  have hMadapt : StronglyAdapted 𝓕 M := hNadapt.sub hCadapt
  have hLadapt : StronglyAdapted 𝓕 L := (hMadapt.mul hMadapt).sub hCadapt
  have hboth : ∀ {s t : ℝ≥0}, s ≤ t →
      condExp (𝓕 s) P (M t) =ᵐ[P] M s ∧ condExp (𝓕 s) P (L t) =ᵐ[P] L s := by
    intro s t hst
    let r : ℝ := (c : ℝ) * ((t - s : ℝ≥0) : ℝ)
    let D : Ω → ℝ := fun ω => (N t ω : ℝ) - (N s ω : ℝ)
    let Z : Ω → ℝ := fun ω => D ω - r
    have hsub : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
    have hZ_eq : Z = fun ω => M t ω - M s ω := by
      funext ω
      dsimp [Z, D, M, r]
      rw [hsub]
      ring
    have hNt_meas : Measurable (fun ω => (N t ω : ℝ)) :=
      (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ))).comp (hN.measurable t)
    have hNs_meas : Measurable (fun ω => (N s ω : ℝ)) :=
      (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ))).comp (hN.measurable s)
    have hDmeas : Measurable D := hNt_meas.sub hNs_meas
    have hDmem : MemLp D 2 P := memLp_two_real_sub_of_isPoissonCounting hN hst
    have hDint : Integrable D P := hDmem.integrable (by norm_num)
    have hDint_eq : ∫ ω, D ω ∂P = r := by
      dsimp [D, r]
      exact integral_real_sub_of_isPoissonCounting hN hst
    have hD2int : Integrable (fun ω => D ω * D ω) P := hDmem.integrable_mul hDmem
    have hD2int_eq : ∫ ω, D ω * D ω ∂P = r + r ^ 2 := by
      dsimp [D, r]
      rw [integral_sq_real_sub_of_isPoissonCounting hN hst, sq]
    have hindepD : Indep (MeasurableSpace.comap D inferInstance) (𝓕 s) P := by
      refine indep_of_indep_of_le_left (hind.indep s) ?_
      have e : D = (fun y : ℝ≥0 → ℝ => y (t - s)) ∘
          fun ω (u : ℝ≥0) => (N (s + u) ω : ℝ) - (N s ω : ℝ) := by
        funext ω
        simp only [Function.comp_apply]
        rw [add_tsub_cancel_of_le hst]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (t - s)).comap_le
    have hZint_eq : ∫ ω, Z ω ∂P = 0 := by
      have hEq : Z = fun ω => D ω - r := rfl
      rw [hEq, integral_sub hDint (integrable_const r), hDint_eq]
      simp [probReal_univ]
    have hZint : Integrable Z P := (hDmem.sub (memLp_const r)).integrable (by norm_num)
    have hZmem : MemLp Z 2 P := hDmem.sub (memLp_const r)
    have hZmeas : Measurable Z := hDmeas.sub measurable_const
    have hindepZ : Indep (MeasurableSpace.comap Z inferInstance) (𝓕 s) P := by
      have e : Z = (fun x : ℝ => x - r) ∘ D := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left hindepD
        (MeasurableSpace.comap_mono (measurable_id.sub measurable_const).comap_le)
    have hZcond : condExp (𝓕 s) P Z =ᵐ[P] fun _ => (0 : ℝ) := by
      have hsm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] Z :=
        (comap_measurable Z).stronglyMeasurable
      have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap Z inferInstance)
        (m₂ := 𝓕 s) (f := Z) hZmeas.comap_le (𝓕.le s) hsm hindepZ
      refine h.trans ?_
      filter_upwards with ω
      simp [hZint_eq]
    have hZ2int : Integrable (fun ω => Z ω * Z ω) P := hZmem.integrable_mul hZmem
    have hZ2int_eq : ∫ ω, Z ω * Z ω ∂P = r := by
      have hEq : (fun ω => Z ω * Z ω) = fun ω => D ω * D ω - (2 * r) * D ω + r * r := by
        funext ω
        dsimp [Z]
        ring
      rw [hEq]
      have h1 : Integrable (fun ω => D ω * D ω - (2 * r) * D ω) P :=
        hD2int.sub (hDint.const_mul (2 * r))
      have h2 : Integrable (fun _ : Ω => r * r) P := integrable_const _
      rw [integral_add h1 h2, integral_sub hD2int (hDint.const_mul (2 * r)), integral_const_mul,
        integral_const_mul, integral_const]
      rw [hD2int_eq, hDint_eq]
      simp [probReal_univ]
      ring
    let W : Ω → ℝ := fun ω => Z ω * Z ω - r
    have hWint : Integrable W P := hZ2int.sub (integrable_const r)
    have hWint_eq : ∫ ω, W ω ∂P = 0 := by
      dsimp [W]
      rw [integral_sub hZ2int (integrable_const r), hZ2int_eq]
      simp [probReal_univ]
    have hWmeas : Measurable W := (hZmeas.mul hZmeas).sub measurable_const
    have hindepW : Indep (MeasurableSpace.comap W inferInstance) (𝓕 s) P := by
      have e : W = (fun x : ℝ => x * x - r) ∘ Z := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left hindepZ
        (MeasurableSpace.comap_mono
          (((measurable_id.mul measurable_id).sub measurable_const).comap_le))
    have hWcond : condExp (𝓕 s) P W =ᵐ[P] fun _ => (0 : ℝ) := by
      have hsm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] W :=
        (comap_measurable W).stronglyMeasurable
      have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap W inferInstance)
        (m₂ := 𝓕 s) (f := W) hWmeas.comap_le (𝓕.le s) hsm hindepW
      refine h.trans ?_
      filter_upwards with ω
      simp [hWint_eq]
    let B : Ω → ℝ := fun ω => 2 * M s ω * Z ω
    have hMs_mem : MemLp (M s) 2 P :=
      (memLp_two_real_natCast_of_isPoissonCounting hN s).sub (memLp_const ((c : ℝ) * (s : ℝ)))
    have hMsint : Integrable (M s) P := hMs_mem.integrable (by norm_num)
    have hBint : Integrable B P := by
      have h2Ms : MemLp (fun ω => 2 * M s ω) 2 P := hMs_mem.const_mul 2
      have h := h2Ms.integrable_mul hZmem
      refine h.congr ?_
      filter_upwards with ω
      simp [B, Pi.mul_apply]
    have hBcond : condExp (𝓕 s) P B =ᵐ[P] fun _ => (0 : ℝ) := by
      have h2Ms_sm : StronglyMeasurable[𝓕 s] (fun ω => 2 * M s ω) :=
        stronglyMeasurable_const.mul (hMadapt s)
      have hprod : Integrable ((fun ω => 2 * M s ω) * Z) P := by
        refine hBint.congr ?_
        filter_upwards with ω
        simp [B, Pi.mul_apply]
      have h := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω => 2 * M s ω) (g := Z) h2Ms_sm hprod hZint
      have hBeq : B = (fun ω => 2 * M s ω) * Z := by
        funext ω
        simp [B, Pi.mul_apply]
      rw [hBeq]
      refine h.trans ?_
      filter_upwards [hZcond] with ω hZω
      simp [Pi.mul_apply, hZω]
    let A : Ω → ℝ := fun ω => M s ω * M s ω - (c : ℝ) * (s : ℝ)
    have hMs2int : Integrable (fun ω => M s ω * M s ω) P := hMs_mem.integrable_mul hMs_mem
    have hAint : Integrable A P := hMs2int.sub (integrable_const _)
    have hA_sm : StronglyMeasurable[𝓕 s] A :=
      ((hMadapt s).mul (hMadapt s)).sub stronglyMeasurable_const
    have hAcond : condExp (𝓕 s) P A =ᵐ[P] A :=
      EventuallyEq.of_eq (l := ae P) (condExp_of_stronglyMeasurable (𝓕.le s) hA_sm hAint)
    have hL_decomp : (fun ω => M t ω * M t ω - (c : ℝ) * (t : ℝ)) = A + (B + W) := by
      funext ω
      dsimp [A, B, W, Z, D, M, r]
      rw [hsub]
      ring
    have hLcond : condExp (𝓕 s) P (L t) =ᵐ[P] L s := by
      change condExp (𝓕 s) P (fun ω => M t ω * M t ω - (c : ℝ) * (t : ℝ)) =ᵐ[P]
        fun ω => M s ω * M s ω - (c : ℝ) * (s : ℝ)
      rw [hL_decomp]
      have hBW : Integrable (B + W) P := hBint.add hWint
      have hadd := condExp_add hAint hBW (𝓕 s) (μ := P)
      have hadd2 := condExp_add hBint hWint (𝓕 s) (μ := P)
      refine hadd.trans ?_
      filter_upwards [hAcond, hadd2, hBcond, hWcond] with ω hA h1 hB hW
      simp only [Pi.add_apply] at h1 ⊢
      rw [hA, h1, hB, hW]
      simp [A]
    have hMs_cond : condExp (𝓕 s) P (M s) =ᵐ[P] M s :=
      EventuallyEq.of_eq (l := ae P)
        (condExp_of_stronglyMeasurable (𝓕.le s) (hMadapt s) hMsint)
    have hM_eq : M t = M s + Z := by
      funext ω
      have h' := congrFun hZ_eq ω
      rw [Pi.add_apply]
      linarith [h']
    have hMcond : condExp (𝓕 s) P (M t) =ᵐ[P] M s := by
      rw [hM_eq]
      have hadd := condExp_add hMsint hZint (𝓕 s) (μ := P)
      refine hadd.trans ?_
      filter_upwards [hMs_cond, hZcond] with ω hMs hZ
      simp [hMs, hZ]
    exact ⟨hMcond, hLcond⟩
  exact ⟨⟨hMadapt, fun s t hst => (hboth hst).1⟩, ⟨hLadapt, fun s t hst => (hboth hst).2⟩⟩

end Martingale

/-! ### The local `L²`-martingale and the predictable bracket -/

section Bracket

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma eLpNorm_two_sub_mul_time_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    eLpNorm (fun ω => (N u ω : ℝ) - (c : ℝ) * (u : ℝ)) 2 P =
      (ENNReal.ofReal ((c : ℝ) * (u : ℝ))) ^ (1 / 2 : ℝ) := by
  let f : Ω → ℝ := fun ω => (N u ω : ℝ) - (c : ℝ) * (u : ℝ)
  have hNmem : MemLp (fun ω => (N u ω : ℝ)) 2 P := memLp_two_real_natCast_of_isPoissonCounting hN u
  have hfmem : MemLp f 2 P := hNmem.sub (memLp_const ((c : ℝ) * (u : ℝ)))
  have hfmeas : AEStronglyMeasurable f P := hfmem.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hfmeas]
  have hsq : (fun ω => ‖f ω‖ₑ ^ (2 : ℝ≥0∞).toReal) =
      fun ω => ENNReal.ofReal (f ω * f ω) := by
    funext ω
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ENNReal.rpow_ofNat,
      enorm_sq_eq_ofReal_sq, pow_two]
  rw [hsq]
  have hnonneg : 0 ≤ᵐ[P] fun ω => f ω * f ω := Eventually.of_forall fun ω => mul_self_nonneg (f ω)
  have hsqint : Integrable (fun ω => f ω * f ω) P := hfmem.integrable_mul hfmem
  rw [← ofReal_integral_eq_lintegral_ofReal hsqint hnonneg]
  rw [show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
  rw [integral_sq_sub_mul_time_of_isPoissonCounting hN u]

private lemma isL2BoundedMartingale_stoppedProcess_natCast {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P)
    (hM_mart : Martingale (fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)) 𝓕 P) (n : ℕ) :
    IsL2BoundedMartingale 𝓕 P
      (stoppedProcess (fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ))
        (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)
  let τ : Ω → WithTop ℝ≥0 := fun _ => ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 (n : ℝ≥0)
  have hcount : (Set.range τ).Countable := Set.finite_range_const.countable
  refine ⟨?_, ?_, ?_⟩
  · exact Kallenberg.Internal.Martingale.martingale_stoppedProcess hM_mart hτ hcount
  · filter_upwards [hN.pureJump_ae] with ω hpure
    have hNcad : IsCadlag fun t : ℝ≥0 => (N t ω : ℝ) :=
      isCadlag_natCast_of_isPureJumpPath hpure
    have hCcad : IsCadlag fun t : ℝ≥0 => (c : ℝ) * (t : ℝ) :=
      (continuous_const.mul NNReal.continuous_coe).isCadlag
    have hMcad : IsCadlag fun t : ℝ≥0 => (N t ω : ℝ) - (c : ℝ) * (t : ℝ) := hNcad.sub hCcad
    have hfun : (fun t : ℝ≥0 => stoppedProcess M τ t ω) =
        fun t : ℝ≥0 => (N (min t (n : ℝ≥0)) ω : ℝ) - (c : ℝ) * ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) := by
      funext t
      rw [show stoppedProcess M τ t ω = M (min t (n : ℝ≥0)) ω from
        Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply _ (n : ℝ≥0) t ω]
    rw [hfun]
    exact Kallenberg.Internal.Feller.isCadlag_min_const hMcad (n : ℝ≥0)
  · have hbound : ∀ t : ℝ≥0,
        eLpNorm (stoppedProcess M τ t) 2 P ≤
          (ENNReal.ofReal ((c : ℝ) * (n : ℝ))) ^ (1 / 2 : ℝ) := by
      intro t
      have hfun : stoppedProcess M τ t =
          fun ω => (N (min t (n : ℝ≥0)) ω : ℝ) -
            (c : ℝ) * ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) := by
        funext ω
        rw [show stoppedProcess M τ t ω = M (min t (n : ℝ≥0)) ω from
          Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply _ (n : ℝ≥0) t ω]
      rw [hfun, eLpNorm_two_sub_mul_time_of_isPoissonCounting hN (min t (n : ℝ≥0))]
      apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right t (n : ℝ≥0))
        (NNReal.coe_nonneg c)
    refine lt_of_le_of_lt (iSup_le hbound) ?_
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

private lemma isLocalL2Martingale_sub_mul_time_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω => (N t ω : ℝ)) 𝓕 P) :
    IsLocalL2Martingale 𝓕 P (fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)) := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω : ℝ) - (c : ℝ) * (t : ℝ)
  change IsLocalL2Martingale 𝓕 P M
  have hNadapt : StronglyAdapted 𝓕 (fun t ω => (N t ω : ℝ)) := hind.adapted.stronglyAdapted
  have hCadapt : StronglyAdapted 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) :=
    fun _ => stronglyMeasurable_const
  have hMadapt : StronglyAdapted 𝓕 M := hNadapt.sub hCadapt
  have hM_mart : Martingale M 𝓕 P :=
    (martingale_sub_mul_time_and_sq_of_isPoissonCounting hN hind).1
  refine ⟨hMadapt, ?_⟩
  refine ⟨fun n (_ : Ω) => ((n : ℝ≥0) : WithTop ℝ≥0),
    Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P, fun n => ?_⟩
  exact isL2BoundedMartingale_stoppedProcess_natCast hN hM_mart n

private lemma isSignedCompensator_sq_sub_mul_time_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ}
    {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    (hM2_mart : Martingale (fun t ω =>
      ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)) * ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)) -
        (c : ℝ) * (t : ℝ)) 𝓕 P) :
    IsSignedCompensator 𝓕 P
      (fun t ω => ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)) * ((N t ω : ℝ) - (c : ℝ) * (t : ℝ)))
      (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hN.pureJump_ae] with ω hpure
    have hNcad : IsCadlag fun t : ℝ≥0 => (N t ω : ℝ) :=
      isCadlag_natCast_of_isPureJumpPath hpure
    have hCcad : IsCadlag fun t : ℝ≥0 => (c : ℝ) * (t : ℝ) :=
      (continuous_const.mul NNReal.continuous_coe).isCadlag
    have hMcad : IsCadlag fun t : ℝ≥0 => (N t ω : ℝ) - (c : ℝ) * (t : ℝ) := hNcad.sub hCcad
    exact hMcad.mul hMcad
  · refine ⟨fun t (_ : Ω) => (c : ℝ) * (t : ℝ),
      Kallenberg.Internal.PointProcesses.isStronglyPredictable_const_mul_time 𝓕 c,
      Indistinguishable.refl P _⟩
  · exact ae_of_all P fun _ => (continuous_const.mul NNReal.continuous_coe).isCadlag
  · exact ae_of_all P fun _ => by simp
  · refine ⟨?_, ?_⟩
    · refine ae_of_all P fun ω => ?_
      have hmono : Monotone fun t : ℝ≥0 => (c : ℝ) * (t : ℝ) :=
        fun a b hab => mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (NNReal.coe_nonneg c)
      exact hmono.monotoneOn Set.univ |>.locallyBoundedVariationOn
    · refine ⟨fun n (_ : Ω) => ((n : ℝ≥0) : WithTop ℝ≥0),
        Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P, fun n => ?_⟩
      let a : ℝ≥0 → ℝ := fun t => (c : ℝ) * ((min t (n : ℝ≥0) : ℝ≥0) : ℝ)
      have hmono : Monotone a := fun s t hst =>
        mul_le_mul_of_nonneg_left (show ((min s (n : ℝ≥0) : ℝ≥0) : ℝ) ≤
          ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) by
            exact_mod_cast min_le_min_right (n : ℝ≥0) hst) (NNReal.coe_nonneg c)
      have h0 : 0 ≤ a 0 := by
        dsimp [a]
        positivity
      have hC : ∀ t, a t ≤ (c : ℝ) * (n : ℝ) := fun t =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right t (n : ℝ≥0))
          (NNReal.coe_nonneg c)
      have hvar : ∀ ω : Ω, eVariationOn (fun t : ℝ≥0 =>
          stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
            (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω) Set.univ ≤
            ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := by
        intro ω
        have hfun : (fun t : ℝ≥0 => stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
            (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω) = a := by
          funext t
          rw [show stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
            (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω =
            (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ)) (min t (n : ℝ≥0)) ω from
            Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply _ (n : ℝ≥0) t ω]
        rw [hfun]
        exact eVariationOn_le_of_monotone_nonneg_le hmono h0 hC
      refine lt_of_le_of_lt (lintegral_mono fun ω => hvar ω) ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
  · exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hM2_mart

end Bracket

section MainTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsPredictableCovariation`: let `N` be a homogeneous Poisson process of rate `c`, with
increments independent of the past of `𝓕`. Then `M_t = N_t - c t` is a local `L²`-martingale, with
`⟨M⟩_t = c t`. -/
theorem isPredictableCovariation_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P) :
    IsLocalL2Martingale 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) ∧
      IsPredictableCovariation 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) (fun t ω ↦ (N t ω : ℝ) - c * t) fun t _ ↦ (c : ℝ) * t := by
  have hboth := martingale_sub_mul_time_and_sq_of_isPoissonCounting hN hind
  constructor
  · exact isLocalL2Martingale_sub_mul_time_of_isPoissonCounting hN hind
  · exact isSignedCompensator_sq_sub_mul_time_of_isPoissonCounting hN hboth.2

end MainTarget

/-! ### Jumps of a Poisson counting process -/

section Jumps

private lemma pathJump_eq_zero_or_one_and_tsum_of_indicator {N : ℝ≥0 → ℕ} {T : ℝ≥0} {k : ℕ}
    {x : Fin k → ℝ≥0} (hxinj : Function.Injective x) (hxpos : ∀ i, 0 < x i)
    (hxle : ∀ i, x i ≤ T)
    (hNs : ∀ s ≤ T, (N s : ℝ) = ∑ i : Fin k, if x i ≤ s then (1 : ℝ) else 0)
    (hpure : IsPureJumpPath N) :
    (∀ s ≤ T, pathJump (fun r : ℝ≥0 => (N r : ℝ)) s = 0 ∨
        pathJump (fun r : ℝ≥0 => (N r : ℝ)) s = 1) ∧
      Summable (fun s : Set.Iic T => pathJump (fun r : ℝ≥0 => (N r : ℝ)) (s : ℝ≥0)) ∧
        (N T : ℝ) = ∑' s : Set.Iic T, pathJump (fun r : ℝ≥0 => (N r : ℝ)) (s : ℝ≥0) := by
  let c_le : ℝ≥0 → ℝ := fun s => ∑ i : Fin k, if x i ≤ s then (1 : ℝ) else 0
  let c_lt : ℝ≥0 → ℝ := fun s => ∑ i : Fin k, if x i < s then (1 : ℝ) else 0
  let g : ℝ≥0 → ℝ := fun r => ∑ i : Fin k, if x i ≤ r then (1 : ℝ) else 0
  have hpath_formula : ∀ s ≤ T,
      pathJump (fun r : ℝ≥0 => (N r : ℝ)) s = ∑ i : Fin k, if x i = s then (1 : ℝ) else 0 := by
    intro s hsT
    rcases eq_or_ne s 0 with rfl | hne
    · rw [Kallenberg.Internal.Compensator.pathJump_zero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne0 : x i ≠ 0 := ne_of_gt (hxpos i)
      simp [hne0]
    · have hs : 0 < s := pos_iff_ne_zero.mpr hne
      obtain ⟨a, ha⟩ := hpure.eventually_left s
      have hne_bot : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt (a := s) ⟨0, hs⟩
      have hleft_fin : (fun r : ℝ≥0 => (N r : ℝ)) =ᶠ[𝓝[<] s] fun _ => (a : ℝ) := by
        filter_upwards [ha] with r hr
        rw [hr]
      have hleft : Function.leftLim (fun r : ℝ≥0 => (N r : ℝ)) s = (a : ℝ) :=
        leftLim_eq_of_tendsto (h := hne_bot)
          (tendsto_const_nhds.congr' hleft_fin.symm)
      have hg_lt : ∀ᶠ r in 𝓝[<] s, g r = c_lt s := by
        have hev : ∀ i : Fin k, ∀ᶠ r in 𝓝[<] s,
            (if x i ≤ r then (1 : ℝ) else 0) = (if x i < s then (1 : ℝ) else 0) := by
          intro i
          by_cases hlt : x i < s
          · rw [ite_eq_left hlt]
            have hmem : Set.Ioo (x i) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hlt
            filter_upwards [hmem] with r hr
            rw [ite_eq_left hr.1.le]
          · rw [ite_eq_right hlt]
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hrx : r < x i := lt_of_lt_of_le hr (not_lt.mp hlt)
            rw [ite_eq_right (not_le.mpr hrx)]
        have hall := Filter.eventually_all.mpr hev
        filter_upwards [hall] with r hr
        simp only [g, c_lt]
        exact Finset.sum_congr rfl fun i _ => hr i
      have ha_eq : (a : ℝ) = c_lt s := by
        have h2 : ∀ᶠ r in 𝓝[<] s, (N r : ℝ) = g r := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hrT : r ≤ T := le_of_lt (lt_of_lt_of_le hr hsT)
          exact hNs r hrT
        have hconst : ∀ᶠ r in 𝓝[<] s, (a : ℝ) = c_lt s := by
          filter_upwards [hleft_fin, h2, hg_lt] with r h1 h2r h3
          rw [← h1, h2r, h3]
        exact hconst.exists.choose_spec
      rw [pathJump, hleft, hNs s hsT, ha_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hlt : x i < s
      · have hle : x i ≤ s := hlt.le
        have hne' : x i ≠ s := ne_of_lt hlt
        simp [hlt, hle, hne']
      · by_cases heq : x i = s
        · rw [heq]
          simp
        · have hgt : s < x i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hle : ¬ x i ≤ s := not_le.mpr hgt
          simp [hlt, hle, heq]
  have hpath01 : ∀ s ≤ T, pathJump (fun r : ℝ≥0 => (N r : ℝ)) s = 0 ∨
      pathJump (fun r : ℝ≥0 => (N r : ℝ)) s = 1 := by
    intro s hsT
    rw [hpath_formula s hsT]
    by_cases hmem : ∃ i : Fin k, x i = s
    · obtain ⟨i, rfl⟩ := hmem
      right
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : x j ≠ x i := fun h => hji (hxinj h)
        simp [hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · left
      push Not at hmem
      apply Finset.sum_eq_zero
      intro i _
      simp [hmem i]
  let φ : Fin k → Set.Iic T := fun i => ⟨x i, Set.mem_Iic.2 (hxle i)⟩
  let F : Finset (Set.Iic T) := Finset.univ.image φ
  have hφinj : Function.Injective φ := fun i j hij => hxinj (congrArg Subtype.val hij)
  have hFcard : F.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · exact hφinj
  let f : Set.Iic T → ℝ := fun s => pathJump (fun r : ℝ≥0 => (N r : ℝ)) (s : ℝ≥0)
  have hfone : ∀ s ∈ F, f s = 1 := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    dsimp [f, φ]
    rw [hpath_formula (x i) (hxle i), Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : x j ≠ x i := fun h => hji (hxinj h)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hfzero : ∀ s ∉ F, f s = 0 := by
    intro s hs
    obtain ⟨y, hy⟩ := s
    dsimp [f, φ] at hs ⊢
    rw [hpath_formula y hy]
    apply Finset.sum_eq_zero
    intro i _
    have hne : x i ≠ y := by
      intro h
      apply hs
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext ?_⟩
      exact h
    simp [hne]
  have hsummable : Summable f := summable_of_ne_finset_zero hfzero
  have htsum_eq : ∑' s : Set.Iic T, f s = (k : ℝ) := by
    rw [tsum_eq_sum hfzero]
    calc ∑ s ∈ F, f s = ∑ s ∈ F, (1 : ℝ) := Finset.sum_congr rfl (fun s hs => hfone s hs)
      _ = (F.card : ℝ) := by simp
      _ = (k : ℝ) := by rw [hFcard]
  have hNT_eq : (N T : ℝ) = k := by
    rw [hNs T le_rfl]
    simp [hxle]
  refine ⟨hpath01, ?_⟩
  refine ⟨hsummable, ?_⟩
  rw [hNT_eq]
  exact htsum_eq.symm

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost surely, the jumps of a Poisson counting process are `0` or `1`, it starts at `0`, and its
value at any time is the sum of its jumps up to that time. -/
theorem ae_pathJump_eq_zero_or_one_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) :
    ∀ᵐ ω ∂P, N 0 ω = 0 ∧
      (∀ t : ℝ≥0, pathJump (fun s ↦ (N s ω : ℝ)) t = 0 ∨ pathJump (fun s ↦ (N s ω : ℝ)) t = 1) ∧
      ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ (N r ω : ℝ)) (s : ℝ≥0)) ∧
        (N t ω : ℝ) = ∑' s : Set.Iic t, pathJump (fun r ↦ (N r ω : ℝ)) (s : ℝ≥0) := by
  obtain ⟨ξ, hξproc, hNξ⟩ := (Kallenberg.Internal.JumpProcess.isPoissonCounting_iff hN.measurable).1 hN
  have hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure :=
    Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess hξproc
  filter_upwards [hN.zero_ae, hN.pureJump_ae, hNξ, hsimple] with ω hN0 hpure hξω hsimp
  have hT : ∀ T : ℝ≥0,
      (∀ s ≤ T, pathJump (fun r : ℝ≥0 => (N r ω : ℝ)) s = 0 ∨
          pathJump (fun r : ℝ≥0 => (N r ω : ℝ)) s = 1) ∧
        Summable (fun s : Set.Iic T => pathJump (fun r : ℝ≥0 => (N r ω : ℝ)) (s : ℝ≥0)) ∧
          (N T ω : ℝ) = ∑' s : Set.Iic T, pathJump (fun r : ℝ≥0 => (N r ω : ℝ)) (s : ℝ≥0) := by
    intro T
    let k : ℕ := N T ω
    let ρ : Measure ℝ≥0 := (ξ ω).restrict (Set.Iic T)
    have hξ0 : ξ ω {0} = 0 := by
      have h0 := hξω 0
      have hIic : Set.Iic (0 : ℝ≥0) = {0} := by ext y; simp
      rw [hIic, hN0, Nat.cast_zero] at h0
      exact h0.symm
    have hρbf : ρ.IsBoundedlyFinite := by
      refine ⟨fun B hB => ?_⟩
      rw [Measure.restrict_apply' measurableSet_Iic]
      have hle : ξ ω (B ∩ Set.Iic T) ≤ ξ ω (Set.Iic T) :=
        measure_mono (Set.inter_subset_right : B ∩ Set.Iic T ⊆ Set.Iic T)
      have hfin : ξ ω (Set.Iic T) = (k : ℝ≥0∞) := (hξω T).symm
      rw [hfin] at hle
      exact lt_of_le_of_lt hle ENNReal.coe_lt_top
    have hρsimp : ρ.IsSimplePointMeasure :=
      Kallenberg.Internal.PointProcesses.isSimplePointMeasure_restrict measurableSet_Iic hsimp
    have hρuniv : ρ Set.univ = (k : ℝ≥0∞) := by
      rw [Measure.restrict_apply' measurableSet_Iic, Set.univ_inter]
      exact (hξω T).symm
    obtain ⟨x, hxinj, hρeq⟩ :=
      Kallenberg.Internal.PointProcesses.exists_fin_sum_dirac_of_isSimplePointMeasure hρbf hρsimp hρuniv
    have hρ_singleton : ∀ i : Fin k, ρ {x i} = 1 := by
      intro i
      rw [hρeq, Measure.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : x j ≠ x i := fun h => hji (hxinj h)
        simp [hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hxle : ∀ i : Fin k, x i ≤ T := by
      intro i
      by_contra hx
      have hnot : x i ∉ Set.Iic T := hx
      have hρ0 : ρ {x i} = 0 := by
        rw [Measure.restrict_apply' measurableSet_Iic]
        have hempty : {x i} ∩ Set.Iic T = (∅ : Set ℝ≥0) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl, hyT⟩
          exact hnot hyT
        rw [hempty, measure_empty]
      have hsing := hρ_singleton i
      rw [hρ0] at hsing
      exact one_ne_zero hsing.symm
    have hxpos : ∀ i : Fin k, 0 < x i := by
      intro i
      have hne : x i ≠ 0 := by
        intro hx0
        have hρ0 : ρ {0} = 0 := by
          rw [Measure.restrict_apply' measurableSet_Iic]
          have hset : {0} ∩ Set.Iic T = ({0} : Set ℝ≥0) := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iic]
            constructor
            · rintro ⟨rfl, -⟩; rfl
            · rintro rfl; exact ⟨rfl, zero_le⟩
          rw [hset, hξ0]
        have hsing := hρ_singleton i
        rw [hx0] at hsing
        rw [hρ0] at hsing
        exact one_ne_zero hsing.symm
      exact pos_iff_ne_zero.mpr hne
    have hNs : ∀ s ≤ T, (N s ω : ℝ) = ∑ i : Fin k, if x i ≤ s then (1 : ℝ) else 0 := by
      intro s hsT
      have hNs_enn : (N s ω : ℝ≥0∞) = ρ (Set.Iic s) := by
        rw [hξω s]
        symm
        rw [Measure.restrict_apply' measurableSet_Iic]
        congr 1
        exact Set.inter_eq_left.2 (Set.Iic_subset_Iic.2 hsT)
      have hsum : (N s ω : ℝ≥0∞) =
          ∑ i : Fin k, (if x i ≤ s then (1 : ℝ≥0∞) else 0) := by
        rw [hNs_enn, hρeq, Measure.finsetSum_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Measure.dirac_apply]
          by_cases hmem : x i ≤ s <;> simp [hmem, Set.mem_Iic]
      have hcast := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_sum] at hcast
      · have hleft : ENNReal.toReal (N s ω : ℝ≥0∞) = (N s ω : ℝ) := by simp
        have hterm : ∀ i : Fin k, ENNReal.toReal (if x i ≤ s then (1 : ℝ≥0∞) else 0) =
            (if x i ≤ s then (1 : ℝ) else 0) := by
          intro i
          split_ifs <;> simp
        rw [hleft] at hcast
        simp_rw [hterm] at hcast
        exact hcast
      · intro i _
        split_ifs <;> simp
    exact pathJump_eq_zero_or_one_and_tsum_of_indicator hxinj hxpos hxle hNs hpure
  refine ⟨hN0, ?_, ?_⟩
  · intro t
    exact (hT t).1 t le_rfl
  · intro t
    exact (hT t).2

end Jumps

end Kallenberg.Internal.Semimartingales
