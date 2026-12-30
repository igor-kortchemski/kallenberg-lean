/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.RationalArrayCoupling
public import Kallenberg.Internal.Exchangeability.HalfLineConditionalIndependence

/-! # Conditional independence of exchangeable arrays

[kallenberg2021], 28.4, 28.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Lemmas 28.4 and 28.5 -/

section Coupling

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 28.4 (i): let `X`, `Y`, `Z` be arrays on `T̂^(d)` such that `X` and `Z`
are conditionally independent given `Y`. If the pairs `(X, Y)` and `(Y, Z)` are jointly
exchangeable, so is the triple `(X, Y, Z)`. The three arrays may have different spaces of values,
which need not be Borel, and `T` is any index set. -/
theorem isJointlyExchangeable_prodMk_of_condIndepField {T S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace S₃] {d : ℕ∞} {X : TupleIndex T d → Ω → S₁} {Y : TupleIndex T d → Ω → S₂} {Z : TupleIndex T d → Ω → S₃}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k)) (hZ : ∀ k, Measurable (Z k))
    (h : CondIndepField (MeasurableSpace.comap (fun ω k ↦ Y k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ X k ω) inferInstance) (MeasurableSpace.comap (fun ω k ↦ Z k ω) inferInstance) P)
    (hXY : IsJointlyExchangeable (fun k ω ↦ (X k ω, Y k ω)) P) (hYZ : IsJointlyExchangeable (fun k ω ↦ (Y k ω, Z k ω)) P) :
    IsJointlyExchangeable (fun k ω ↦ (X k ω, Y k ω, Z k ω)) P := by
  exact Kallenberg.Internal.Exchangeability.isJointlyExchangeable_prodMk_of_condIndepField hX hY hZ h hXY hYZ

/-- [kallenberg2021], Lemma 28.4 (ii): let `X`, `Y`, `Z` be arrays on `ℚ̃^d` such that `X` and `Z`
are conditionally independent given `Y`. If the pairs `(X, Y)` and `(Y, Z)` are contractable, so is
the triple `(X, Y, Z)`. The index set is `ℚ`, as in the book. -/
theorem isContractableOnSets_prodMk_of_condIndepField {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace S₃] {d : ℕ∞} {X : SetIndex ℚ d → Ω → S₁} {Y : SetIndex ℚ d → Ω → S₂} {Z : SetIndex ℚ d → Ω → S₃}
    (hX : ∀ J, Measurable (X J)) (hY : ∀ J, Measurable (Y J)) (hZ : ∀ J, Measurable (Z J))
    (h : CondIndepField (MeasurableSpace.comap (fun ω J ↦ Y J ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ X J ω) inferInstance) (MeasurableSpace.comap (fun ω J ↦ Z J ω) inferInstance) P)
    (hXY : IsContractableOnSets (fun J ω ↦ (X J ω, Y J ω)) P) (hYZ : IsContractableOnSets (fun J ω ↦ (Y J ω, Z J ω)) P) :
    IsContractableOnSets (fun J ω ↦ (X J ω, Y J ω, Z J ω)) P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_prodMk_of_condIndepField hX hY hZ h hXY hYZ

/-- [kallenberg2021], Lemma 28.5: let `(X, ξ)` be a contractable array on `ℤ̃^d`, where `ξ` has
independent entries. Then the restriction of `X` to the sets of integers `≥ 0` is conditionally
independent of the whole array `ξ`, given the restriction of `ξ` to these sets. The book's
`ℕ = {1, 2, …}` inside `ℤ` is here `{0, 1, …}`. -/
theorem condIndepField_restrict_nonneg_of_isContractableOnSets {S E : Type*} [MeasurableSpace S] [MeasurableSpace E] {d : ℕ∞}
    {X : SetIndex ℤ d → Ω → S} {ξ : SetIndex ℤ d → Ω → E} (hX : ∀ J, Measurable (X J)) (hξ : ∀ J, Measurable (ξ J))
    (hXξ : IsContractableOnSets (fun J ω ↦ (X J ω, ξ J ω)) P) (hind : iIndepFun ξ P) :
    CondIndepField (⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (ξ J) inferInstance)
      (⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (X J) inferInstance)
      (⨆ J : SetIndex ℤ d, MeasurableSpace.comap (ξ J) inferInstance) P := by
  exact Kallenberg.Internal.Exchangeability.condIndepField_restrict_nonneg_of_isContractableOnSets hX hξ hXξ hind

end Coupling

end Kallenberg

