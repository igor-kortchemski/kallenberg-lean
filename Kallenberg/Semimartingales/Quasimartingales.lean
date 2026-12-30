/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.QuasimartingaleChecks
public import Kallenberg.Internal.Semimartingales.DeterministicSemimartingales
public import Kallenberg.Internal.Semimartingales.RaoDecomposition
public import Kallenberg.Internal.Semimartingales.QuasimartingaleDecomposition

/-! # Quasimartingales and deterministic semimartingales

[kallenberg2021], 20.20, 20.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.20: quasi-martingales -/

section Quasimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], before Theorem 20.20: the sum of an `L¹`-bounded martingale `M` and of an
adapted process `A` of integrable variation starting at `0`, both with almost surely
right-continuous paths, is a quasi-martingale. -/
theorem isQuasimartingale_add {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hMb : ⨆ t, eLpNorm (M t) 1 P < ∞) (hA : Adapted 𝓕 A) (hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hA₀ : ∀ᵐ ω ∂P, A 0 ω = 0) (hAvar : ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P < ∞) :
    IsQuasimartingale 𝓕 P fun t ω ↦ M t ω + A t ω := by
  exact Kallenberg.Internal.Semimartingales.isQuasimartingale_add hM hMrc hMb hA hArc hA₀ hAvar

/-- Check of `quasiVariation`: for a martingale it is `sup_t E |M_t|`, and for a nonnegative
super-martingale it is `E Y_0`. -/
theorem quasiVariation_eq_of_martingale_and_of_supermartingale :
    (∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → quasiVariation 𝓕 P M = ⨆ t, eLpNorm (M t) 1 P) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, Supermartingale Y 𝓕 P → (∀ t, 0 ≤ᵐ[P] Y t) →
        quasiVariation 𝓕 P Y = ENNReal.ofReal (∫ ω, Y 0 ω ∂P) := by
  exact Kallenberg.Internal.Semimartingales.quasiVariation_eq_of_martingale_and_of_supermartingale

/-- Check of `IsQuasimartingale` and `IsLocalQuasimartingale`: the process `X_t = t` is a local
quasi-martingale, but not a quasi-martingale, because of the last term of the sum (16). -/
theorem isLocalQuasimartingale_coe_and_not_isQuasimartingale :
    IsLocalQuasimartingale 𝓕 P (fun t _ ↦ (t : ℝ)) ∧ ¬ IsQuasimartingale 𝓕 P fun t _ ↦ (t : ℝ) := by
  exact Kallenberg.Internal.Semimartingales.isLocalQuasimartingale_coe_and_not_isQuasimartingale

/-- Check of `IsLocalQuasimartingale`: if `X_0 = 0`, no centering is needed: the stopped processes
themselves are quasi-martingales. -/
theorem isLocalQuasimartingale_iff_of_zero {X : ℝ≥0 → Ω → ℝ} (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsLocalQuasimartingale 𝓕 P X ↔ Adapted 𝓕 X ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, IsQuasimartingale 𝓕 P (stoppedProcess X (τ n)) := by
  exact Kallenberg.Internal.Semimartingales.isLocalQuasimartingale_iff_of_zero hX₀

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.20 (Rao), first assertion, with its converse: a process is a
quasi-martingale iff it is almost surely, at all times together, the difference of two nonnegative
super-martingales with regular paths. The book states the direct implication. -/
theorem isQuasimartingale_iff_exists_supermartingale_sub (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsQuasimartingale 𝓕 P X ↔ ∃ Y Z : ℝ≥0 → Ω → ℝ, (Supermartingale Y 𝓕 P ∧ ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Y t ω) ∧ ∀ t, 0 ≤ Y t ω) ∧
      (Supermartingale Z 𝓕 P ∧ ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Z t ω) ∧ ∀ t, 0 ≤ Z t ω) ∧
        Indistinguishable P X fun t ω ↦ Y t ω - Z t ω := by
  exact Kallenberg.Internal.Semimartingales.isQuasimartingale_iff_exists_supermartingale_sub h𝓕

/-- [kallenberg2021], Theorem 20.20 (Rao), equivalence of (i) and (ii): a process is a local
quasi-martingale iff it is a special semi-martingale. The book assumes `X_0 = 0`; this is not needed
here, since the localization is centered, see `isLocalQuasimartingale_iff_of_zero`. -/
theorem isLocalQuasimartingale_iff_isSpecialSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsLocalQuasimartingale 𝓕 P X ↔ IsSpecialSemimartingale 𝓕 P X := by
  exact Kallenberg.Internal.Semimartingales.isLocalQuasimartingale_iff_isSpecialSemimartingale h𝓕

end Quasimartingales

/-! ### 20.21: non-random semi-martingales -/

section NonRandom

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 20.21: a non-random process `x` in `ℝ^d` is a semi-martingale iff it
is right-continuous with left limits, and of finite variation on every bounded interval. The second
condition does not involve the filtration, which may be any right-continuous and complete one. -/
theorem isVectorSemimartingale_deterministic_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} :
    IsVectorSemimartingale 𝓕 P (fun t _ ↦ x t) ↔ IsCadlag x ∧ LocallyBoundedVariationOn x Set.univ := by
  exact Kallenberg.Internal.Semimartingales.isVectorSemimartingale_deterministic_iff h𝓕

/-- [kallenberg2021], Corollary 20.21, for a real process. -/
theorem isSemimartingale_deterministic_iff (h𝓕 : 𝓕.IsCompleteFor P) {x : ℝ≥0 → ℝ} :
    IsSemimartingale 𝓕 P (fun t _ ↦ x t) ↔ IsCadlag x ∧ LocallyBoundedVariationOn x Set.univ := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_deterministic_iff h𝓕

end NonRandom

end Kallenberg

