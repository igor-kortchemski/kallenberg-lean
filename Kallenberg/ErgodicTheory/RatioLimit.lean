/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.MarkovPathExpectations
public import Kallenberg.Internal.ErgodicTheory.PathwiseRatioLimits
public import Kallenberg.Internal.ErgodicTheory.ExpectedRatioLimits

/-! # Ratio limits for Markov chains

[kallenberg2021], 26.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### The ratio limit theorem, 26.8 -/

section RatioLimit

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} {f g : (ℕ → S) → ℝ}

/-- [kallenberg2021], Corollary 26.8 (i): let `ν` be an invariant measure, finite or not, of the
Markov chain with kernel `κ`, and let `f`, `g` be integrable for `P_ν` with `g ≥ 0`. With
`S_n f = ∑_{k < n} f ∘ θ_k`, the ratio `S_n f / S_n g` converges to a finite limit almost everywhere
for `P_ν` on the set of the paths with `S_∞ g > 0`. -/
theorem ae_exists_tendsto_sum_shiftPath_div (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel))
    (hg : Integrable g (ν.bind κ.pathKernel)) (hg0 : 0 ≤ᵐ[ν.bind κ.pathKernel] g) :
    ∀ᵐ y ∂ν.bind κ.pathKernel, 0 < ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (shiftPath k y)) / ∑ k ∈ Finset.range n, g (shiftPath k y))
        atTop (𝓝 c) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_exists_tendsto_sum_shiftPath_div hν hf hg hg0

/-- [kallenberg2021], Corollary 26.8 (ii), a precision left out by the book: for almost every `x`,
all the sums `S_n f` are integrable for `P_x`, so that `E_x S_n f` is defined. -/
theorem ae_integrable_sum_shiftPath (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel)) :
    ∀ᵐ x ∂ν, ∀ n : ℕ, Integrable (fun y ↦ ∑ k ∈ Finset.range n, f (shiftPath k y)) (κ.pathKernel x) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_integrable_sum_shiftPath hν hf

/-- [kallenberg2021], Corollary 26.8 (ii): under the assumptions of (i), the ratio
`E_x S_n f / E_x S_n g` converges to a finite limit for `ν`-almost every `x` with `E_x S_∞ g > 0`.
The expectation `E_x S_∞ g` is taken in `[0, ∞]`, since it can be infinite. The other expectations
are finite for almost every `x`, see `ae_integrable_sum_shiftPath`. -/
theorem ae_exists_tendsto_integral_sum_shiftPath_div (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel))
    (hg : Integrable g (ν.bind κ.pathKernel)) (hg0 : 0 ≤ᵐ[ν.bind κ.pathKernel] g) :
    ∀ᵐ x ∂ν, 0 < ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) ∂κ.pathKernel x →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (∫ y, ∑ k ∈ Finset.range n, f (shiftPath k y) ∂κ.pathKernel x) /
        ∫ y, ∑ k ∈ Finset.range n, g (shiftPath k y) ∂κ.pathKernel x) atTop (𝓝 c) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_exists_tendsto_integral_sum_shiftPath_div hν hf hg hg0

end RatioLimit

end Kallenberg

