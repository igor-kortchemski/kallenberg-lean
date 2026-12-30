/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.CodedArrayShellIndependence
public import Kallenberg.Internal.Exchangeability.DissociatedArrayIndependence
public import Kallenberg.Internal.Exchangeability.ShellMeasurability
public import Kallenberg.Internal.Exchangeability.NegativeQuadrantConditionalLaws
public import Kallenberg.Internal.Exchangeability.DissociatedArrayCoding

/-! # Dissociated and shell-measurable arrays

[kallenberg2021], 28.17, 28.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 28.17 and Corollary 28.18 -/

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- [kallenberg2021], Theorem 28.17 (i): for the array `X_{ij} = f (α, ξ_i, η_j, ζ_{ij})`, the shell
σ-field is almost surely contained in `σ(α, ξ, η)`. In all the parts of this theorem the space `S`
is any measurable space. -/
theorem shellField_le_completionWithin_rowColumnField (hX : IsSeparateCoding X f α ξ η ζ P) :
    shellField (finTwoArray X) ≤ P.completionWithin (rowColumnField α ξ η) (rowColumnField_le hX) := by
  exact Kallenberg.Internal.Exchangeability.shellField_le_completionWithin_rowColumnField hX

/-- [kallenberg2021], Theorem 28.17 (ii): `X` is conditionally independent of `(α, ξ, η)`, given the
shell σ-field. -/
theorem condIndepField_shellField_rowColumnField (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    CondIndepField (shellField (finTwoArray X)) (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) (rowColumnField α ξ η) P := by
  exact Kallenberg.Internal.Exchangeability.condIndepField_shellField_rowColumnField hXm hX

/-- [kallenberg2021], Theorem 28.17 (iii): the entries `X_{ij}` are conditionally independent, given
the shell σ-field. -/
theorem iCondIndepField_shellField (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    iCondIndepField (shellField (finTwoArray X)) (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) P := by
  exact Kallenberg.Internal.Exchangeability.iCondIndepField_shellField hXm hX

/-- [kallenberg2021], Theorem 28.17 (iv): the entries `X_{ij}` are i.i.d. iff `X` is independent of
`(α, ξ, η)`. -/
theorem iIndepFun_and_identDistrib_iff_indepFun (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    (iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P ∧ ∀ s t : ℕ × ℕ, IdentDistrib (X s.1 s.2) (X t.1 t.2) P P) ↔
      IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω ↦ (α ω, fun i ↦ ξ i ω, fun j ↦ η j ω)) P := by
  exact Kallenberg.Internal.Exchangeability.iIndepFun_and_identDistrib_iff_indepFun hXm hX

/-- [kallenberg2021], Theorem 28.17 (v): `X` is dissociated iff it is independent of `α`. -/
theorem isDissociated_iff_indepFun (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsDissociated X P ↔ IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) α P := by
  exact Kallenberg.Internal.Exchangeability.isDissociated_iff_indepFun hXm hX

/-- [kallenberg2021], Theorem 28.17 (vi): `X` is measurable for its shell σ-field, up to null sets,
iff it is independent of `ζ`. -/
theorem isShellMeasurable_iff_indepFun (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsShellMeasurable X P ↔ IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) P := by
  exact Kallenberg.Internal.Exchangeability.isShellMeasurable_iff_indepFun hXm hX

/-- [kallenberg2021], Theorem 28.17 (vii), event by event and for an arbitrary space `S`: let `Z` be
a separately exchangeable array on `ℤ²` that extends `X`, and let `X⁻` be its restriction to `ℤ₋²`.
Then for every measurable set `B` of arrays, the conditional probabilities of `{X ∈ B}` given `X⁻`
and given `α` are almost surely equal. For the equality of the conditional laws, see
`condDistrib_negativeQuadrantField_ae_eq_condDistrib`. Nothing is supposed on the dependence between
`Z` and the coding variables. -/
theorem condExp_negativeQuadrantField_ae_eq_condExp_comap (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    {Z : ℤ → ℤ → Ω → S} (hZ : ∀ i j, Measurable (Z i j)) (hexch : IsSeparatelyExchangeable (finTwoArray Z) P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {B : Set (ℕ × ℕ → S)} (hB : MeasurableSet B) :
    P⟦(fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) ⁻¹' B | negativeQuadrantField Z⟧ =ᵐ[P]
      P⟦(fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) ⁻¹' B | MeasurableSpace.comap α inferInstance⟧ := by
  exact Kallenberg.Internal.Exchangeability.condExp_negativeQuadrantField_ae_eq_condExp_comap hXm hX hZ hexch hext hB

/-- [kallenberg2021], Theorem 28.17 (vii): let `Z` be a separately exchangeable array on `ℤ²` that
extends `X`, with values in a Borel space, and let `X⁻` be its restriction to `ℤ₋²`. Then the
conditional laws of `X` given `X⁻` and given `α` are almost surely equal, as probability measures.
-/
theorem condDistrib_negativeQuadrantField_ae_eq_condDistrib [StandardBorelSpace S] [Nonempty S] [IsProbabilityMeasure P]
    (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    {Z : ℤ → ℤ → Ω → S} (hZ : ∀ i j, Measurable (Z i j)) (hexch : IsSeparatelyExchangeable (finTwoArray Z) P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) :
    let Y := fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω
    let W := fun ω (t : {t : ℤ × ℤ // t.1 < 0 ∧ t.2 < 0}) ↦ Z t.1.1 t.1.2 ω
    (fun ω ↦ condDistrib Y W P (W ω)) =ᵐ[P] fun ω ↦ condDistrib Y α P (α ω) := by
  exact Kallenberg.Internal.Exchangeability.condDistrib_negativeQuadrantField_ae_eq_condDistrib hXm hX hZ hexch hext

end Conditioning

section SpecialCases

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
  {X : ℕ → ℕ → Ω → S}

/-- [kallenberg2021], Corollary 28.18 (i) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is dissociated iff `X_{ij} = f (ξ_i, η_j, ζ_{ij})` almost surely, on an
extension of the probability space, for a measurable `f` and i.i.d. uniform variables
`ξ_i, η_j, ζ_{ij}`. -/
theorem isDissociated_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j)) (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsDissociated X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S) (ξ η : ℕ → Ω' → I) (ζ : ℕ → ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P' ∧
            ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω, ζ i j ω) := by
  exact Kallenberg.Internal.Exchangeability.isDissociated_iff_exists_extension_coding hX hexch

/-- [kallenberg2021], Corollary 28.18 (ii) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is measurable for its shell σ-field, up to null sets, iff
`X_{ij} = f (α, ξ_i, η_j)` almost surely, on an extension of the probability space, for a measurable
`f` and i.i.d. uniform variables `α, ξ_i, η_j`. -/
theorem isShellMeasurable_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j)) (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsShellMeasurable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S) (α : Ω' → I) (ξ η : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) ↦ o.elim α (Sum.elim ξ η)) P' ∧
            ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (α ω, ξ i ω, η j ω) := by
  exact Kallenberg.Internal.Exchangeability.isShellMeasurable_iff_exists_extension_coding hX hexch

/-- [kallenberg2021], Corollary 28.18 (iii) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is dissociated and measurable for its shell σ-field, up to null sets, iff
`X_{ij} = f (ξ_i, η_j)` almost surely, on an extension of the probability space, for a measurable
`f` and i.i.d. uniform variables `ξ_i, η_j`. -/
theorem isDissociated_and_isShellMeasurable_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j))
    (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsDissociated X P ∧ IsShellMeasurable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S) (ξ η : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily (Sum.elim ξ η) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω) := by
  exact Kallenberg.Internal.Exchangeability.isDissociated_and_isShellMeasurable_iff_exists_extension_coding hX hexch

end SpecialCases

end Kallenberg

