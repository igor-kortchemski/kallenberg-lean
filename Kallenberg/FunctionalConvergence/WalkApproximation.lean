/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.BrownianClockOscillation
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkBrownianApproximation
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkIteratedLogarithm

/-! # Brownian approximation and the iterated logarithm for random walks

[kallenberg2021], 22.6 to 22.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 22.6 to 22.8: approximation of a random walk, law of the iterated logarithm -/

/-- [kallenberg2021], Theorem 22.6 (Skorohod, Strassen): let `ξ 0, ξ 1, …` be i.i.d. with mean `0`
and variance `1`, and `X n = ∑_{k < n} ξ k`. On an extension of the probability space there is one
Brownian motion `B` such that (i) `t^{-1/2} sup_{s ≤ t} |X_{[s]} - B_s| → 0` in probability, and
(ii) `(X_{[t]} - B_t) / √(2 t log log t) → 0` almost surely, as `t → ∞` through the real numbers. -/
theorem exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsBrownianReal B P' ∧
        TendstoInMeasure P' (fun (t : ℝ≥0) ω ↦
          runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k (π ω) - B s ω) t ω / ENNReal.ofReal √t) atTop (fun _ ↦ 0) ∧
          ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 ↦
            (∑ k ∈ Finset.range ⌊t⌋₊, ξ k (π ω) - B t ω) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range hind hid hmean hvar

/-- [kallenberg2021], Lemma 22.7: for a real Brownian motion `B`, almost surely the upper limit, as
`t → ∞`, of `sup_{t ≤ u ≤ r t} |B_u - B_t| / √(2 t log log t)` tends to `0` as `r` decreases to `1`.
One null set serves for all `r`. -/
theorem ae_tendsto_limsup_iSup_enorm_sub_div_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℝ≥0 ↦ limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal √(2 * t * Real.log (Real.log t))) atTop) (𝓝[>] 1) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_tendsto_limsup_iSup_enorm_sub_div_of_isBrownianReal hB

/-- [kallenberg2021], Corollary 22.8 (Hartman, Wintner): let `ξ 0, ξ 1, …` be i.i.d. with mean `0`
and variance `1`, and `X n = ∑_{k < n} ξ k`. Then almost surely the upper limit of
`X n / √(2 n log log n)` is `1`. -/
theorem ae_limsup_sum_range_div_sqrt_mul_log_log_eq_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.range n, ξ k ω) / √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_limsup_sum_range_div_sqrt_mul_log_log_eq_one hind hid hmean hvar

end Kallenberg

