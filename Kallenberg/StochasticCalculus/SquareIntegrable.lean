/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.FiniteStepMartingaleBounds
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.SquareIntegrableCompleteness
public import Kallenberg.Internal.StochasticCalculus.InfiniteStepIntegrals

/-! # Square integrable martingales and elementary integrals

[kallenberg2021], 18.3, 18.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 18.3 and 18.4: elementary integrals and the space `𝓜²` -/

section SquareIntegrable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 18.3, for finitely many steps: if `M` is a continuous `L²`-martingale
and `V` a step process with `|V| ≤ 1`, then `V · M` is an `L²`-martingale and
`E (V · M)_t² ≤ E M_t²`. The book also assumes `M 0 = 0`, which is not needed. -/
theorem martingale_stepProcess_integral (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P) (V : StepProcess 𝓕)
    (hV : ∀ᵐ ω ∂P, ∀ t, |V.toProcess t ω| ≤ 1) :
    Martingale (V.integral M) 𝓕 P ∧ ∀ t, MemLp (V.integral M t) 2 P ∧
      ∫ ω, V.integral M t ω ^ 2 ∂P ≤ ∫ ω, M t ω ^ 2 ∂P := by
  exact Kallenberg.Internal.StochasticCalculus.martingale_stepProcess_integral h𝓕 hM hcont hL2 V hV

/-- [kallenberg2021], Lemma 18.3, for infinitely many steps: the optional times `τ k` increase to
infinity almost surely, `η k` is measurable for the σ-field at `τ k`, and
`V = ∑_k η_k 1_{(τ_k, τ_{k+1}]}` satisfies `|V| ≤ 1`. Then
`V · M = ∑_k η_k (M_{t ∧ τ_{k+1}} - M_{t ∧ τ_k})` is an `L²`-martingale and `E (V · M)_t² ≤ E M_t²`.
Almost surely, for each `t`, the sums have finitely many nonzero terms. -/
theorem martingale_tsum_stepIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P) {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) {η : ℕ → Ω → ℝ} (hη : ∀ k, Measurable[(hτ.isStoppingTime k).ambientSpace] (η k))
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |∑' k, {ω | τ k ω < t ∧ t ≤ τ (k + 1) ω}.indicator (η k) ω| ≤ 1) :
    Martingale (fun t ω ↦ ∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 𝓕 P ∧
      ∀ t, MemLp (fun ω ↦ ∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 2 P ∧
        ∫ ω, (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) ^ 2 ∂P ≤
          ∫ ω, M t ω ^ 2 ∂P := by
  exact Kallenberg.Internal.StochasticCalculus.martingale_tsum_stepIntegral h𝓕 hM hcont hL2 hτ hη hV

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Lemma 18.4: a martingale `M` of `𝓜²` has a terminal variable `M_∞` in
`L²`, the limit of `M_t` almost surely and in `L²`, with `M_t = E (M_∞ | 𝓕 t)`. Its norm is
`sup_t ‖M_t‖₂`, and `‖M*‖₂ ≤ 2 ‖M_∞‖₂`. -/
theorem exists_terminal_of_isL2BoundedContinuousMartingale {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      Tendsto (fun t ↦ eLpNorm (fun ω ↦ M t ω - ξ ω) 2 P) atTop (𝓝 0) ∧ (∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) ∧
        eLpNorm ξ 2 P = ⨆ t, eLpNorm (M t) 2 P ∧ eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P := by
  exact Kallenberg.Internal.StochasticCalculus.exists_terminal_of_isL2BoundedContinuousMartingale hM

omit [𝓕.IsRightContinuous] in
/-- Check of `continuousMartingaleL2`: `M ↦ M_∞` is a bijection from `𝓜²`, up to
indistinguishability, onto this space, and the norm is `‖M_∞‖₂`. -/
theorem continuousMartingaleL2_correspondence :
    (∀ M, IsL2BoundedContinuousMartingale 𝓕 P M → ∃! ξ : Lp ℝ 2 P, ξ ∈ continuousMartingaleL2 𝓕 P ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      (∀ ξ : continuousMartingaleL2 𝓕 P, ∃ M, IsL2BoundedContinuousMartingale 𝓕 P M ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 ((ξ : Lp ℝ 2 P) ω))) ∧ ‖ξ‖ₑ = ⨆ t, eLpNorm (M t) 2 P) ∧
        ∀ M N, IsL2BoundedContinuousMartingale 𝓕 P M → IsL2BoundedContinuousMartingale 𝓕 P N → ∀ ξ : Ω → ℝ,
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) →
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) → Indistinguishable P M N := by
  exact Kallenberg.Internal.StochasticCalculus.continuousMartingaleL2_correspondence

/-- [kallenberg2021], Lemma 18.4: the space `𝓜²`, with the norm `‖M_∞‖₂`, is complete, and closed in
`L²`. It is thus a Hilbert space: Mathlib gives a subspace of `L²` the inner product `E M_∞ N_∞`. -/
theorem isClosed_and_completeSpace_continuousMartingaleL2 (h𝓕 : 𝓕.IsCompleteFor P) :
    IsClosed (continuousMartingaleL2 𝓕 P : Set (Lp ℝ 2 P)) ∧ CompleteSpace (continuousMartingaleL2 𝓕 P) := by
  exact Kallenberg.Internal.StochasticCalculus.isClosed_and_completeSpace_continuousMartingaleL2 h𝓕

/-- [kallenberg2021], Lemma 18.4, for processes: if `M n` is a sequence in `𝓜²` whose terminal
variables `ξ n` form a Cauchy sequence in `L²`, then there is `N` in `𝓜²`, with terminal variable
`ζ`, such that `‖ξ n - ζ‖₂ → 0`. Moreover `‖(M n - N)*‖₂ → 0`, as in the proof of the book. -/
theorem exists_tendsto_of_cauchy_terminal (h𝓕 : 𝓕.IsCompleteFor P) {M : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ n, IsL2BoundedContinuousMartingale 𝓕 P (M n)) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω) atTop (𝓝 (ξ n ω)))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K, eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < ε) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ), IsL2BoundedContinuousMartingale 𝓕 P N ∧ MemLp ζ 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω))) ∧
        Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_tendsto_of_cauchy_terminal h𝓕 hM hξ hcauchy

end SquareIntegrable

end Kallenberg

