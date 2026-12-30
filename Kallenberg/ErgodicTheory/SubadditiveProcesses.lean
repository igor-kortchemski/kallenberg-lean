/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.StationarySubadditiveMinorant
public import Kallenberg.Internal.ErgodicTheory.SubadditiveLpConvergence
public import Kallenberg.Internal.ErgodicTheory.SubadditiveErgodicLimits
public import Kallenberg.Internal.ErgodicTheory.RandomPositiveMatrixProducts

/-! # Subadditive processes and products of random matrices

[kallenberg2021], 25.19 to 25.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 25.19 to 25.21: sub-additive sequences and arrays, random matrices -/

/-- [kallenberg2021], Lemma 25.19: if `c_{m+n} ≤ c_m + c_n` for all `m, n ≥ 1`, then `c_n / n`
converges to `inf_{n ≥ 1} c_n / n`, in `[-∞, ∞)`. The value `c 0` plays no role. Mathlib's
`Subadditive.tendsto_lim` assumes that the infimum is finite. -/
theorem tendsto_div_iInf_of_subadditive {c : ℕ → ℝ} (hc : ∀ m n, 1 ≤ m → 1 ≤ n → c (m + n) ≤ c m + c n) :
    Tendsto (fun n : ℕ ↦ ((c n / n : ℝ) : EReal)) atTop (𝓝 (⨅ (n : ℕ) (_ : 1 ≤ n), ((c n / n : ℝ) : EReal))) ∧
      (⨅ (n : ℕ) (_ : 1 ≤ n), ((c n / n : ℝ) : EReal)) < ⊤ := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_div_iInf_of_subadditive hc

section Subadditive

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 25.20 (i) (Kingman, Liggett): let the array `ξ` satisfy the conditions
(5) to (7), and let `E ξ_{0,1}⁺ < ∞`. Then `ξ_{0,n} / n` converges almost surely to a variable `η`
with values in `[-∞, ∞)`, and `E η = inf_{n ≥ 1} E ξ_{0,n} / n`. These means are in `[-∞, ∞)`; the
one of `η` has a meaning since `E η⁺ < ∞`. -/
theorem exists_ae_tendsto_div_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) :
    ∃ η : Ω → EReal, Measurable η ∧ (∀ᵐ ω ∂P, η ω < ⊤) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop (𝓝 (η ω))) ∧
      ∫⁻ ω, (η ω).toENNReal ∂P < ∞ ∧
      extIntegral η P = ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_ae_tendsto_div_of_isStationarySubadditiveArray hξ hpos

/-- [kallenberg2021], Theorem 25.20 (ii): if moreover the number `c = inf_{n ≥ 1} E ξ_{0,n} / n` is
not `-∞`, then the limit is an integrable real variable with mean `c`, and the convergence also
holds in `L¹`. -/
theorem exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P) (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞)
    (hc : ⊥ < ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal)) :
    ∃ η : Ω → ℝ, Integrable η P ∧ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ξ 0 n ω / n) atTop (𝓝 (η ω))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ξ 0 n ω / n - η ω) 1 P) atTop (𝓝 0) ∧
      ((∫ ω, η ω ∂P : ℝ) : EReal) = ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray hξ hpos hc

/-- [kallenberg2021], Theorem 25.20 (iii): if, for every `k ≥ 1`, the stationary sequence
`ξ_{0,k}, ξ_{k,2k}, …` of condition (5) is ergodic, then the limit of `ξ_{0,n} / n` is almost surely
constant, equal to `c = inf_{n ≥ 1} E ξ_{0,n} / n`. Here `c` may be `-∞`. -/
theorem ae_tendsto_div_const_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞)
    (herg : ∀ k, 1 ≤ k → Ergodic (shiftPath 1) (P.map fun ω (j : ℕ) ↦ ξ (j * k) ((j + 1) * k) ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop
      (𝓝 (⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal))) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_div_const_of_isStationarySubadditiveArray hξ hpos herg

/-- [kallenberg2021], Theorem 25.21 (Furstenberg, Kesten): let `X^1, X^2, …` be a stationary
sequence of random `d × d` matrices whose entries are almost surely positive and have integrable
logarithms. Then there is an integrable variable `η` such that, for all `i, j`,
`n⁻¹ log (X^1 ⋯ X^n)_{ij} → η` almost surely and in `L¹`. The variable `η` does not depend on
`i, j`. The book's `X^k` is `X (k - 1)`. The hypotheses on the entries are only asked for the first
matrix; by stationarity they hold for all. -/
theorem exists_integrable_ae_tendsto_and_tendsto_eLpNorm_inv_mul_log_list_prod {d : ℕ} {X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsStationaryProcess X P)
    (hpos : ∀ i j, ∀ᵐ ω ∂P, 0 < X 0 ω i j) (hlog : ∀ i j, Integrable (fun ω ↦ Real.log (X 0 ω i j)) P) :
    ∃ η : Ω → ℝ, Integrable η P ∧ ∀ i j,
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (((List.range n).map fun k ↦ X k ω).prod i j)) atTop (𝓝 (η ω))) ∧
        Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * Real.log (((List.range n).map fun k ↦ X k ω).prod i j) - η ω) 1 P) atTop
          (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_integrable_ae_tendsto_and_tendsto_eLpNorm_inv_mul_log_list_prod hX hpos hlog

end Subadditive

end Kallenberg

