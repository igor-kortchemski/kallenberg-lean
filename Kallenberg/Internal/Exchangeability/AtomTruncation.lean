/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
-- `import all` for the private `lintegral_bridgeJumpMeasure`
import all Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Kallenberg.Internal.Exchangeability.BridgeEuclidean
import Kallenberg.Internal.LevyProcesses.EuclideanLine
import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: Finite atoms and sorted approximations

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LevyProcesses (realToEuclidean norm_realToEuclidean inner_realToEuclidean)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.Exchangeability

/-- The measure `squareWeightedAtoms x` is the bridge-jump measure with drift `0` and the entries of
`x` followed by zeros. -/
private lemma squareWeightedAtoms_eq_bridgeJumpMeasure {m : ℕ} (x : Fin m → ℝ) :
    squareWeightedAtoms x =
      bridgeJumpMeasure 0 (fun j ↦ if h : j < m then x ⟨j, h⟩ else 0) := by
  refine Measure.ext fun s _ ↦ ?_
  set y : ℕ → ℝ := fun j ↦ if h : j < m then x ⟨j, h⟩ else 0
  have hterm (j : ℕ) (hj : j ∉ Finset.range m) : y j = 0 := by
    have hjm : ¬ j < m := by simpa [Finset.mem_range] using hj
    simp [y, hjm]
  calc
    squareWeightedAtoms x s
        = ∑ j : Fin m, ENNReal.ofReal (x j ^ 2) * Measure.dirac (x j) s := by
          simp [squareWeightedAtoms, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal (y j ^ 2) * Measure.dirac (y j) s := by
          rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
            ENNReal.ofReal (y j ^ 2) * Measure.dirac (y j) s) m]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y, j.isLt, dite_true]
    _ = ∑' j : ℕ, ENNReal.ofReal (y j ^ 2) * Measure.dirac (y j) s := by
          rw [tsum_eq_sum]
          intro j hj
          rw [hterm j hj]
          simp
    _ = (Measure.sum fun j : ℕ ↦ ENNReal.ofReal (y j ^ 2) • Measure.dirac (y j)) s := by
          rw [Measure.sum_apply_of_countable]
          refine tsum_congr fun j ↦ ?_
          simp [Measure.smul_apply, smul_eq_mul]
    _ = bridgeJumpMeasure 0 y s := by
          simp [bridgeJumpMeasure, zero_pow two_ne_zero]

/-- The total mass of `squareWeightedAtoms x` is `∑ x j ^ 2`. -/
private lemma squareWeightedAtoms_measure_univ {m : ℕ} (x : Fin m → ℝ) :
    squareWeightedAtoms x Set.univ = ENNReal.ofReal (∑ j, x j ^ 2) := by
  rw [squareWeightedAtoms, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, mul_one, smul_eq_mul]
  exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (x j)).symm

/-- Check of `squareWeightedAtoms`: it is the measure (12) for `σ = 0` and the jumps `x_j`,
continued by zeros, and its total mass is `∑ x_j²`. -/
theorem squareWeightedAtoms_eq_bridgeJumpMeasure_and_measure_univ {m : ℕ} (x : Fin m → ℝ) :
    squareWeightedAtoms x = bridgeJumpMeasure 0 (fun j ↦ if h : j < m then x ⟨j, h⟩ else 0) ∧
      squareWeightedAtoms x Set.univ = ENNReal.ofReal (∑ j, x j ^ 2) :=
  ⟨squareWeightedAtoms_eq_bridgeJumpMeasure x, squareWeightedAtoms_measure_univ x⟩

/-! ### Sorted truncations -/

/-- The first `n` entries of `b`, sorted in nonincreasing absolute value and completed by zeros. -/
private noncomputable def sortedTruncation (b : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if h : j < n then b (Tuple.sort (fun i : Fin n ↦ -|b i|) ⟨j, h⟩) else 0

private lemma sortedTruncation_of_le (b : ℕ → ℝ) {n j : ℕ} (hj : n ≤ j) : sortedTruncation b n j = 0 :=
  dite_eq_right (not_lt.2 hj)

private lemma antitone_abs_sortedTruncation (b : ℕ → ℝ) (n : ℕ) :
    Antitone fun j ↦ |sortedTruncation b n j| := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [sortedTruncation, hi, hj, dite_true]
    have hmono := Tuple.monotone_sort (fun i : Fin n ↦ -|b i|)
      (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    simpa only [Function.comp_apply, neg_le_neg_iff] using hmono
  · simp [sortedTruncation, hj]

private lemma summable_sq_sortedTruncation (b : ℕ → ℝ) (n : ℕ) :
    Summable fun j ↦ sortedTruncation b n j ^ 2 := by
  refine summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦ ?_
  have hjn : ¬ j < n := by simpa [Finset.mem_range] using hj
  rw [sortedTruncation_of_le b (Nat.le_of_not_lt hjn)]
  simp

private lemma sum_sortedTruncation (b : ℕ → ℝ) (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ j ∈ Finset.range n, f (sortedTruncation b n j) = ∑ i : Fin n, f (b i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (sortedTruncation b n j)) n]
  rw [← Equiv.sum_comp (Tuple.sort (fun i : Fin n ↦ -|b i|)) fun i ↦ f (b i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sortedTruncation, j.isLt, dite_true]

private lemma prod_sortedTruncation (b : ℕ → ℝ) (n : ℕ) {M : Type*} [CommMonoid M] (f : ℝ → M) :
    ∏ j ∈ Finset.range n, f (sortedTruncation b n j) = ∏ i : Fin n, f (b i) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ f (sortedTruncation b n j)) n]
  rw [← Equiv.prod_comp (Tuple.sort (fun i : Fin n ↦ -|b i|)) fun i ↦ f (b i)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sortedTruncation, j.isLt, dite_true]

/-! ### Convergence of the bridge-jump measures -/

/-- If the squares of `x j` are summable and `g` is bounded, then `x j ^ 2 * g (x j)` is summable.
-/
private lemma summable_sq_mul {x : ℕ → ℝ} (hx : Summable fun j ↦ x j ^ 2) {g : ℝ → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Summable fun j ↦ x j ^ 2 * g (x j) := by
  refine Summable.of_norm_bounded (hx.mul_right C) fun j ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)

private lemma summable_sq_mul_nnreal {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) (f : ℝ →ᵇ ℝ≥0) :
    Summable fun j ↦ b j ^ 2 * (f (b j) : ℝ) :=
  summable_sq_mul (g := fun y ↦ (f y : ℝ)) (C := (nndist f 0 : ℝ)) hb fun y ↦ by
    rw [abs_of_nonneg (f y).coe_nonneg]
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f y

private lemma lintegral_bridgeJumpMeasure_sortedTruncation (s : ℝ) (b : ℕ → ℝ) (f : ℝ →ᵇ ℝ≥0) (n : ℕ) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂(bridgeJumpMeasure s (sortedTruncation b n)) =
      ENNReal.ofReal (s ^ 2 * (f 0 : ℝ) + ∑ j ∈ Finset.range n, b j ^ 2 * (f (b j) : ℝ)) := by
  have hbf_n : Summable fun j ↦ sortedTruncation b n j ^ 2 * (f (sortedTruncation b n j) : ℝ) :=
    summable_sq_mul_nnreal (summable_sq_sortedTruncation b n) f
  rw [lintegral_bridgeJumpMeasure s (f := fun x ↦ (f x : ℝ≥0)) hbf_n]
  congr 1
  congr 1
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj ↦ ?_)]
  · rw [sum_sortedTruncation b n (fun x ↦ x ^ 2 * (f x : ℝ))]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ b j ^ 2 * (f (b j) : ℝ)) n
  · have hjn : ¬ j < n := by simpa [Finset.mem_range] using hj
    rw [sortedTruncation_of_le b (Nat.le_of_not_lt hjn)]
    simp

private lemma tendsto_finiteVersion_sortedTruncation {s : ℝ} {b : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) :
    Tendsto (fun n ↦ (bridgeJumpMeasure s (sortedTruncation b n)).finiteVersion)
      atTop (𝓝 (bridgeJumpMeasure s b).finiteVersion) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have hbf : Summable fun j ↦ b j ^ 2 * (f (b j) : ℝ) := summable_sq_mul_nnreal hb f
  have hcoen (n : ℕ) : ((bridgeJumpMeasure s (sortedTruncation b n)).finiteVersion : Measure ℝ) =
      bridgeJumpMeasure s (sortedTruncation b n) :=
    Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure
      (isFiniteMeasure_bridgeJumpMeasure s (summable_sq_sortedTruncation b n))
  have hcoe : ((bridgeJumpMeasure s b).finiteVersion : Measure ℝ) = bridgeJumpMeasure s b :=
    Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure
      (isFiniteMeasure_bridgeJumpMeasure s hb)
  simp_rw [hcoen, hcoe]
  have hL (n : ℕ) : ∫⁻ x, (f x : ℝ≥0∞) ∂bridgeJumpMeasure s (sortedTruncation b n) =
      ENNReal.ofReal (s ^ 2 * (f 0 : ℝ) + ∑ j ∈ Finset.range n, b j ^ 2 * (f (b j) : ℝ)) :=
    lintegral_bridgeJumpMeasure_sortedTruncation s b f n
  have hR : ∫⁻ x, (f x : ℝ≥0∞) ∂bridgeJumpMeasure s b =
      ENNReal.ofReal (s ^ 2 * (f 0 : ℝ) + ∑' j, b j ^ 2 * (f (b j) : ℝ)) :=
    lintegral_bridgeJumpMeasure s hbf
  simp_rw [hL, hR]
  refine ENNReal.tendsto_ofReal ?_
  exact tendsto_const_nhds.add hbf.hasSum.tendsto_sum_nat

/-! ### Convergence of the characteristic functions -/

private noncomputable def charFactor {K : ℕ} (p u : Fin K → ℝ) (x : ℝ) : ℂ :=
  ∑ k, (p k : ℂ) * Complex.exp (Complex.I * (((u k - ∑ l, p l * u l) * x : ℝ) : ℂ))

private noncomputable def bridgeJumpCharPrefactor {K : ℕ} (p u : Fin K → ℝ) (a s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((∑ k, p k * u k) * a : ℝ) : ℂ)) *
    Complex.exp ((-(1 / 2) * (s ^ 2 * ∑ k, p k * (u k - ∑ l, p l * u l) ^ 2) : ℝ) : ℂ)

private lemma charFactor_zero {K : ℕ} {p u : Fin K → ℝ} (hp1 : ∑ k, p k = 1) :
    charFactor p u 0 = 1 := by
  simp only [charFactor, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum]
  simp [hp1]

private lemma tprod_charFactor_sortedTruncation {K : ℕ} {p u : Fin K → ℝ} (hp1 : ∑ k, p k = 1)
    (b : ℕ → ℝ) (n : ℕ) :
    ∏' j, charFactor p u (sortedTruncation b n j) =
      ∏ j ∈ Finset.range n, charFactor p u (b j) := by
  rw [tprod_eq_prod (s := Finset.range n) (fun j hj ↦ ?_)]
  · rw [prod_sortedTruncation b n (fun x ↦ charFactor p u x)]
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ charFactor p u (b j)) n
  · have hjn : ¬ j < n := by simpa [Finset.mem_range] using hj
    rw [sortedTruncation_of_le b (Nat.le_of_not_lt hjn)]
    exact charFactor_zero hp1

private lemma bridgeJumpCharFunReal_sortedTruncation {K : ℕ} {p u : Fin K → ℝ}
    (hp1 : ∑ k, p k = 1) (a s : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    bridgeJumpCharFunReal p u a s (sortedTruncation b n) =
      bridgeJumpCharPrefactor p u a s * ∏ j ∈ Finset.range n, charFactor p u (b j) := by
  change bridgeJumpCharPrefactor p u a s * ∏' j, charFactor p u (sortedTruncation b n j) =
    bridgeJumpCharPrefactor p u a s * ∏ j ∈ Finset.range n, charFactor p u (b j)
  rw [tprod_charFactor_sortedTruncation hp1 b n]

private lemma charFactor_eq_sum_realToEuclidean {K : ℕ} (p u : Fin K → ℝ) (x : ℝ) :
    charFactor p u x =
      ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ
        (realToEuclidean (u k) - ∑ l, p l • realToEuclidean (u l)) (realToEuclidean x) : ℝ) : ℂ)) := by
  have hc : ∑ l, p l • realToEuclidean (u l) = realToEuclidean (∑ l, p l * u l) :=
    sum_smul_realToEuclidean p u
  simp only [charFactor, hc, ← map_sub, inner_realToEuclidean]

private lemma tendsto_bridgeJumpCharFunReal_sortedTruncation {K : ℕ} {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1) (u : Fin K → ℝ) (a s : ℝ) {b : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) :
    Tendsto (fun n ↦ bridgeJumpCharFunReal p u a s (sortedTruncation b n))
      atTop (𝓝 (bridgeJumpCharFunReal p u a s b)) := by
  have hb' : Summable fun j ↦ ‖realToEuclidean (b j)‖ ^ 2 := by
    simpa [norm_realToEuclidean, sq_abs] using hb
  have hmult := multipliable_bridgeJumpCharFun (p := p) (u := fun k ↦ realToEuclidean (u k))
    hp h1 hb'
  have hmult' : Multipliable fun j ↦ charFactor p u (b j) :=
    hmult.congr fun j ↦ (charFactor_eq_sum_realToEuclidean p u (b j)).symm
  have hlim := (hmult'.hasProd.tendsto_prod_nat).const_mul (bridgeJumpCharPrefactor p u a s)
  have hseq : (fun n ↦ bridgeJumpCharFunReal p u a s (sortedTruncation b n)) =
      fun n ↦ bridgeJumpCharPrefactor p u a s * ∏ j ∈ Finset.range n, charFactor p u (b j) := by
    funext n
    exact bridgeJumpCharFunReal_sortedTruncation h1 a s b n
  have htarget : bridgeJumpCharFunReal p u a s b =
      bridgeJumpCharPrefactor p u a s * ∏' j, charFactor p u (b j) := by
    simp only [bridgeJumpCharFunReal, bridgeJumpCharPrefactor, charFactor]
  rw [hseq, htarget]
  exact hlim

/-- Every bridge-jump measure and its scalar characteristic function are limits of their sorted,
finitely supported approximations, padded by zeros. -/
theorem AtomTruncation.exists_sortedTruncation_tendsto {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (u : Fin K → ℝ) (a s : ℝ) (b : ℕ → ℝ) (hb : Summable fun j ↦ b j ^ 2) :
    ∃ c : ℕ → ℕ → ℝ, (∀ n, Antitone fun j ↦ |c n j|) ∧ (∀ n j, n ≤ j → c n j = 0) ∧
      Tendsto (fun n ↦ (bridgeJumpMeasure s (c n)).finiteVersion) atTop (𝓝 (bridgeJumpMeasure s b).finiteVersion) ∧
      Tendsto (fun n ↦ bridgeJumpCharFunReal p u a s (c n)) atTop (𝓝 (bridgeJumpCharFunReal p u a s b)) := by
  refine ⟨fun n ↦ sortedTruncation b n, ?_, ?_, ?_, ?_⟩
  · exact antitone_abs_sortedTruncation b
  · intro n j hj
    exact sortedTruncation_of_le b hj
  · exact tendsto_finiteVersion_sortedTruncation hb
  · exact tendsto_bridgeJumpCharFunReal_sortedTruncation hp h1 u a s hb

end Kallenberg.Internal.Exchangeability
