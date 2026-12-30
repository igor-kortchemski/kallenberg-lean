/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingVariationCloseness

/-! # Comparing time scales of embedded martingales

[kallenberg2021], 22.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 22.18: comparison of the time scales -/

/-- [kallenberg2021], Lemma 22.18: let the martingales `M^n`, for the filtrations `𝓕^n`, be as in
Theorem 22.17, each on its own probability space, with `|ΔM^n_k| ≤ 1` almost surely and
`sup_k |ΔM^n_k| → 0` in probability. Let `M^n_k = B^n (τ^n_k)` be embeddings in Brownian motions, on
the same spaces, with all the properties of Theorem 22.16; so `M^n_0 = 0` almost surely. Let
`κ^n_t = inf {k ; [M^n]_k > t}`, which is infinite if there is no such `k`. Then for every `t`, in
probability as `n → ∞`, the supremum over the finite indices `k ≤ κ^n_t` of
`|τ^n_k - [M^n]_k| ∨ |[M^n]_k - ⟨M^n⟩_k|` tends to `0`. The index `κ^n_t` itself counts when it is
finite. Here `⟨M^n⟩` is the predictable variation for `𝓕^n`. The version for the filtration induced
by `M^n` is the case where `𝓕^n` is this filtration, as the embedding does not depend on `𝓕^n`. The
book takes `t > 0`. -/
theorem tendsto_measure_iSup_edist_discreteQuadraticVariation_of_isSkorohodEmbedding {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ} {𝓑 : ∀ n, Filtration ℝ≥0 (m n)}
    {B : ∀ n, ℝ≥0 → Ω n → ℝ} {τ : ∀ n, ℕ → Ω n → ℝ≥0} (hM : ∀ n, Martingale (M n) (𝓕 n) (P n))
    (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0))
    (hB : ∀ n, IsSkorohodEmbedding (𝓑 n) (P n) (M n) (B n) (τ n)) (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤
      ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter (discreteQuadraticVariation (M n)) (Set.Ioi (t : ℝ≥0∞)) 0 ω),
        max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
          (edist (discreteQuadraticVariation (M n) k ω) (discretePredictableVariation (𝓕 n) (P n) (M n) k ω))}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_measure_iSup_edist_discreteQuadraticVariation_of_isSkorohodEmbedding hM hjump hsmall hB t hε

end Kallenberg

