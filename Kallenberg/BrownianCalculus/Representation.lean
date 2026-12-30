/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
public import Kallenberg.Internal.BrownianCalculus.BrownianMartingaleRepresentation
public import Kallenberg.Internal.BrownianCalculus.DoobBrownianRepresentation

/-! # Brownian integral representations

[kallenberg2021], 19.11 to 19.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### 19.11 to 19.13: integral representations -/

section Representation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Theorem 19.11: let `B` be a Brownian motion in `ℝ^d` with complete induced
filtration `𝓕`. Every local `𝓕`-martingale `M` with almost surely right-continuous paths is almost
surely continuous. Without the regularity of the paths only some version of `M` is continuous. -/
theorem ae_continuous_of_isLocalMartingale_of_isCompleteInducedFiltration (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  exact Kallenberg.Internal.BrownianCalculus.ae_continuous_of_isLocalMartingale_of_isCompleteInducedFiltration hB h𝓕 hM hrc

/-- [kallenberg2021], Theorem 19.11, the representation (5): for `M` as before, there are processes
`V k` in `L(B^k)`, `k ≤ d`, with `M = M_0 + ∑_k V^k · B^k` almost surely, at all times together, and
they are unique almost everywhere for `P ⊗ λ`. All the classes `L(B^k)` are the same. -/
theorem exists_isStochasticIntegral_sum_eq_and_unique_of_isLocalMartingale (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    (∃ V J : Fin d → ℝ≥0 → Ω → ℝ, (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) ∧
      Indistinguishable P M fun t ω ↦ M 0 ω + ∑ k, J k t ω) ∧
      ∀ V V' J J' : Fin d → ℝ≥0 → Ω → ℝ, (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) →
        (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V' k) (J' k)) →
          Indistinguishable P M (fun t ω ↦ M 0 ω + ∑ k, J k t ω) →
            Indistinguishable P M (fun t ω ↦ M 0 ω + ∑ k, J' k t ω) →
              ∀ k, ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isStochasticIntegral_sum_eq_and_unique_of_isLocalMartingale hB h𝓕 hM hrc

/-- [kallenberg2021], Lemma 19.12 (Itô): let `B` be a Brownian motion in `ℝ^d` with complete induced
filtration `𝓕`, and `ξ` a square-integrable variable with mean `0`, measurable for `𝓕_∞`, that is,
equal almost surely to a function of `B`. There are processes `V k` in `L(B^k)` with
`E ∫_0^∞ |V_t|² dt < ∞` and `ξ = ∑_k ∫_0^∞ V^k dB^k` almost surely, unique almost everywhere for
`P ⊗ λ` among those with this moment condition. Moreover `E ξ² = E ∫_0^∞ |V_t|² dt`. -/
theorem exists_isTerminalIntegral_and_unique_of_memLp (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Ω → ℝ}
    (hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P) (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) :
    (∃ V : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ ∧
      IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ) ∧
      (∀ V : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ →
        IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ →
          ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P) ∧
        ∀ V V' : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ →
          ∫⁻ ω, ∫⁻ t, ∑ k, ‖V' k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ → IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ →
            IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V' ξ →
              ∀ k, ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isTerminalIntegral_and_unique_of_memLp hB h𝓕 hξm hξ hξ0

/-- [kallenberg2021], footnote to Lemma 19.12: without the moment condition the uniqueness fails.
For a real Brownian motion `B` there is a process `V` in `L(B)` with `∫_0^∞ V dB = 0` almost surely,
although `V` does not vanish almost everywhere for `P ⊗ λ`. -/
theorem exists_isTerminalIntegral_zero_not_ae_eq_zero {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P W) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ W) (fun _ ↦ V) (fun _ ↦ 0) ∧
      ¬ ∀ᵐ p ∂P.prod lebesgueNNReal, V p.2 p.1 = 0 := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isTerminalIntegral_zero_not_ae_eq_zero hW h𝓕

end Representation

/-- [kallenberg2021], Theorem 19.13 (Doob): let `M` be a continuous local `𝓕`-martingale in `ℝ^d`
with `M 0 = 0` and `[M^i, M^j]_t = ∑_{k ≤ n} ∫_0^t V^i_k V^j_k ds`, for progressive processes
`V^i_k`, `i ≤ d`, `k ≤ n`. On a standard extension `(Ω', 𝓖)` of `(Ω, 𝓕)` there is a `𝓖`-Brownian
motion `B` in `ℝ^n` with `M^i = ∑_k V^i_k · B^k` almost surely. The book writes `ℝ^d` for the space
of `B`; the sum shows that its dimension is `n`. The local square integrability of `V`, implicit in
the book, is written out. -/
theorem exists_isStandardExtensionBy_brownian_isStochasticIntegral {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d n : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    {V : Fin d → Fin n → ℝ≥0 → Ω → ℝ} (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k))
    (hV2 : ∀ i k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V i k s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hcov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j)
      fun t ω ↦ ∑ k, ∫ s in Set.Ioc 0 t, V i k s ω * V j k s ω ∂lebesgueNNReal) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)) (J : Fin d → Fin n → ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
        IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧ IsFiltrationBrownianVec 𝓖 P' B ∧
          (∀ i k, IsStochasticIntegral 𝓖 P' (fun t ω ↦ B t ω k) (fun t ω ↦ V i k t (π ω)) (J i k)) ∧
            ∀ i, Indistinguishable P' (fun t ω ↦ M t (π ω) i) fun t ω ↦ ∑ k, J i k t ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isStandardExtensionBy_brownian_isStochasticIntegral h𝓕 hM hM0 hV hV2 hcov

end Kallenberg

