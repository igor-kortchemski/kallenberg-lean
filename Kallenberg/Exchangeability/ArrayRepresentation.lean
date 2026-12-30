/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.SeparateCodingCounterexample
public import Kallenberg.Internal.Exchangeability.JointPairRepresentation
public import Kallenberg.Internal.Exchangeability.SeparateArrayRepresentation

/-! # Representations of jointly and separately exchangeable arrays

[kallenberg2021], 28.1, 28.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Theorem 28.1 (i) and Corollary 28.2 -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 28.1 (i) (Aldous, Hoover, Kallenberg): an array `X` on `ℕ̂^(d)` with
values in a Borel space is jointly exchangeable iff there are a coding function `f` and a U-array
`ξ` on `ℕ̃^d`, on an extension of the probability space, such that `X_k = f (ξ̂_k)` almost surely
for every sequence `k` of at most `d` distinct indices. There is one function `f m` for each length
`m`. -/
theorem isJointlyExchangeable_iff_exists_extension_coding [StandardBorelSpace S] {d : ℕ} {X : TupleIndex ℕ d → Ω → S}
    (hX : ∀ k, Measurable (X k)) :
    IsJointlyExchangeable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k) := by
  exact Kallenberg.Internal.Exchangeability.isJointlyExchangeable_iff_exists_extension_coding hX

/-- [kallenberg2021], formula (2) of Chapter 28, the case of an array `(X_{ij})` on the pairs
`i ≠ j`: it is jointly exchangeable iff `X_{ij} = f (α, ξ_i, ξ_j, ζ_{ij})` almost surely, where `α`,
the `ξ_i` and the `ζ_{ij} = ζ_{ji}` are i.i.d. uniform. All these variables are written as one
family `ξ` indexed by the finite sets. -/
theorem isInvariantInLaw_offDiag_iff_exists_measurePreserving_isUniformFamily [StandardBorelSpace S] {X : ℕ → ℕ → Ω → S}
    (hX : ∀ i j, Measurable (X i j)) :
    IsInvariantInLaw (fun t : {t : ℕ × ℕ // t.1 ≠ t.2} ↦ X t.1.1 t.1.2)
        (Set.range fun (p : Equiv.Perm ℕ) (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I × I → S) (ξ : Finset ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ i j, i ≠ j → ∀ᵐ ω ∂P', X i j (π ω) = f (ξ ∅ ω, ξ {i} ω, ξ {j} ω, ξ {i, j} ω) := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_offDiag_iff_exists_measurePreserving_isUniformFamily hX

/-- [kallenberg2021], Corollary 28.2: an array `X` on `ℕ^d` with values in a Borel space is
separately exchangeable iff there are a measurable function `f` and a U-array `ξ`, on an extension
of the probability space, such that `X_k = f (ξ̂_k)` almost surely for every `k`. The variables of
`ξ` are indexed by the vectors with some coordinates absent, so that a row and a column with the
same number have different variables, as in formula (4). If they had the same variable, the "if"
part would be false, see `exists_not_isSeparatelyExchangeable_of_isUniformFamily`. -/
theorem isSeparatelyExchangeable_iff_exists_measurePreserving_isUniformFamily [StandardBorelSpace S] {d : ℕ} {X : (Fin d → ℕ) → Ω → S}
    (hX : ∀ k, Measurable (X k)) :
    IsSeparatelyExchangeable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : (Finset (Fin d) → I) → S)
        (ξ : (Fin d → Option ℕ) → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f (separateHat (fun h ↦ ξ h ω) fun i ↦ some (k i)) := by
  exact Kallenberg.Internal.Exchangeability.isSeparatelyExchangeable_iff_exists_measurePreserving_isUniformFamily hX

/-- [kallenberg2021], formula (4) of Chapter 28, the case of an array `(X_{ij})` on `ℕ²`: it is
separately exchangeable iff `X_{ij} = f (α, ξ_i, η_j, ζ_{ij})` almost surely, where `α`, the `ξ_i`,
the `η_j` and the `ζ_{ij}` are i.i.d. uniform. The four kinds of variables are written as one family
`ξ`, at `(none, none)`, `(some i, none)`, `(none, some j)` and `(some i, some j)`. -/
theorem isInvariantInLaw_prod_iff_exists_measurePreserving_isUniformFamily [StandardBorelSpace S] {X : ℕ → ℕ → Ω → S}
    (hX : ∀ i j, Measurable (X i j)) :
    IsInvariantInLaw (fun t : ℕ × ℕ ↦ X t.1 t.2)
        (Set.range fun (p : Equiv.Perm ℕ × Equiv.Perm ℕ) (t : ℕ × ℕ) ↦ (p.1 t.1, p.2 t.2)) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I × I → S)
        (ξ : Option ℕ × Option ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ (none, none) ω, ξ (some i, none) ω, ξ (none, some j) ω, ξ (some i, some j) ω) := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_prod_iff_exists_measurePreserving_isUniformFamily hX

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Corollary 28.2, the literal reading does not hold: if the coding variables are
indexed by the plain sequences of at most `d` indices, without the coordinate they belong to, then
the row `i` and the column `i` share their variable, and `X_k = f (ξ̂_k)` need not be separately
exchangeable. For `d = 2` take `X_{ij} = ξ_i - ξ_j`: then `X_{00} = 0`, while `X_{01} ≠ 0` almost
surely. -/
theorem exists_not_isSeparatelyExchangeable_of_isUniformFamily {ξ : List ℕ → Ω → I} (hξ : IsUniformFamily ξ P) :
    ∃ f : (Finset (Fin 2) → I) → ℝ, Measurable f ∧
      ¬ IsSeparatelyExchangeable (fun (k : Fin 2 → ℕ) ω ↦ f fun A ↦ ξ (A.sort.map k) ω) P := by
  exact Kallenberg.Internal.Exchangeability.exists_not_isSeparatelyExchangeable_of_isUniformFamily hξ

end Representation

end Kallenberg

