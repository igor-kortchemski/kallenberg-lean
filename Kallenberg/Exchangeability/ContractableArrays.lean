/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ExchangeableSetCoding
public import Kallenberg.Internal.Exchangeability.CodingFunctionCounterexamples
public import Kallenberg.Internal.Exchangeability.EquivalentArrayCodings
public import Kallenberg.Internal.Exchangeability.ContractableSetRepresentation
public import Kallenberg.Internal.Exchangeability.ContractabilityCharacterization

/-! # Representations of contractable and exchangeable arrays

[kallenberg2021], 28.1, 28.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 28.1 (ii) and (iii) -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ}

/-- [kallenberg2021], Theorem 28.1 (ii): for an array `X` on `ℕ̃^d` with values in a Borel space,
the following are equivalent: (1) `X` is contractable; (2) on an extension of the probability space,
`X` extends to a jointly exchangeable array `Z` on `ℕ̂^(d)`, where a set `J` is identified with the
increasing sequence of its elements; (3) on an extension of the probability space, `X_J = f (ξ̂_J)`
almost surely for every `J`, for a coding function `f` and a U-array `ξ` on `ℕ̃^d`. -/
theorem isContractableOnSets_exists_isJointlyExchangeable_exists_coding_tfae {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    [IsContractableOnSets X P,
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : TupleIndex ℕ d → Ω' → S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ k, Measurable (Z k)) ∧
          IsJointlyExchangeable Z P' ∧ ∀ J ω, Z J.toTupleIndex ω = X J (π ω),
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ ξ K ω) J].TFAE := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_exists_isJointlyExchangeable_exists_coding_tfae hX

/-- [kallenberg2021], Theorem 28.1 (iii): an array `X` on `ℕ̃^d` with values in a Borel space is
exchangeable iff it has a representation `X_J = f (ξ̂_J)`, almost surely on an extension of the
probability space, with a symmetric coding function `f` and a U-array `ξ` on `ℕ̃^d`. The book
supposes that `X` is contractable, which follows from each of the two properties. -/
theorem isExchangeableOnSets_iff_exists_extension_isSymmetric_coding {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    IsExchangeableOnSets X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧ f.IsSymmetric ∧
          IsUniformFamily ξ P' ∧ ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ ξ K ω) J := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableOnSets_iff_exists_extension_isSymmetric_coding hX

/-- The hypothesis "all contractable arrays are representable" of Lemmas 28.13 and 28.16 holds for
every `d`: this is Theorem 28.1 (ii), for the law of the array. The two lemmas keep the hypothesis
because they are steps of the proof of the theorem. -/
theorem hasUniformCodingOnSets_of_isContractableOnSets {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    HasUniformCodingOnSets X P := by
  exact Kallenberg.Internal.Exchangeability.hasUniformCodingOnSets_of_isContractableOnSets hX hcon

end Representation

/-! ### Theorem 28.3 -/

section EquivalentCodings

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 28.3 (Hoover, Kallenberg): let `f, g : [0, 1]⁴ → S` be measurable, and
let `α, ξ_i, ζ_{ij} = ζ_{ji}` and `α', ξ'_i, ζ'_{ij} = ζ'_{ji}` be independent uniform variables,
all together. They are written as two families `ξ`, `ξ'` on the sets of at most two indices:
`α = ξ_∅`, `ξ_i = ξ_{i}`, `ζ_{ij} = ξ_{i,j}`. The following are equivalent: (i)
`f (α, ξ_i, ξ_j, ζ_{ij}) = g (α̃, ξ̃_i, ξ̃_j, ζ̃_{ij})` almost surely for `i ≠ j`, for some
independent uniform variables `α̃, ξ̃_i, ζ̃_{ij} = ζ̃_{ji}`; (ii) the arrays
`f (α, ξ_i, ξ_j, ζ_{ij})` and `g (α, ξ_i, ξ_j, ζ_{ij})`, for `i ≠ j`, have the same law; (iii)
`f (T α, U (α, ξ_i), U (α, ξ_j), V (α, ξ_i, ξ_j, ζ_{ij}))` is equal to the same expression in
`g, T', U', V'` almost surely for `i ≠ j`, for some functions that preserve Lebesgue measure in the
last argument, with `V` and `V'` symmetric in `ξ_i` and `ξ_j`; (iv) `f (α, ξ_i, ξ_j, ζ_{ij})` is
equal to `g` at the functions `T`, `U`, `U`, `V` of the pairs `(α, α')`, `(ξ_i, ξ'_i)`,
`(ξ_j, ξ'_j)`, `(ζ_{ij}, ζ'_{ij})`, almost surely for `i ≠ j`, for some functions that send `λ²` to
`λ` in the last pair of arguments, with `V` symmetric. The two families are jointly i.i.d. as in the
book. Equalities in (iii) and (iv) are understood almost surely. In (i) the new variables are on the
given space: the second family makes an extension unnecessary. Countable separation of `S` suffices
and includes every Borel space, as in the setting of Theorem 28.1. For an arbitrary measurable space
the equivalence fails. -/
theorem identDistrib_offDiag_exists_isFiberwiseMeasurePreserving_tfae [MeasurableSpace.CountablySeparated S] {f g : I × I × I × I → S}
    (hf : Measurable f) (hg : Measurable g) {ξ ξ' : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily (Sum.elim ξ ξ') P) :
    [∃ ξ₁ : SetIndex ℕ (2 : ℕ) → Ω → I, IsUniformFamily ξ₁ P ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
        f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
          g (ξ₁ .empty ω, ξ₁ (.single i) ω, ξ₁ (.single j) ω, ξ₁ (.pair i j) ω),
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P,
      ∃ (T T' : I → I) (U U' : I × I → I) (V V' : (I × I × I) × I → I),
        MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
            IsFiberwiseMeasurePreserving V volume volume ∧ IsFiberwiseMeasurePreserving V' volume volume ∧
              (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧ (∀ a x y z, V' ((a, x, y), z) = V' ((a, y, x), z)) ∧
                ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
                  f (T (ξ .empty ω), U (ξ .empty ω, ξ (.single i) ω), U (ξ .empty ω, ξ (.single j) ω),
                      V ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)) =
                    g (T' (ξ .empty ω), U' (ξ .empty ω, ξ (.single i) ω), U' (ξ .empty ω, ξ (.single j) ω),
                      V' ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)),
      ∃ (T : I × I → I) (U : (I × I) × I × I → I) (V : ((I × I) × (I × I) × I × I) × I × I → I),
        MeasurePreserving T (volume.prod volume) volume ∧ IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          IsFiberwiseMeasurePreserving V (volume.prod volume) volume ∧ (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧
            ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
                g (T (ξ .empty ω, ξ' .empty ω), U ((ξ .empty ω, ξ' .empty ω), ξ (.single i) ω, ξ' (.single i) ω),
                  U ((ξ .empty ω, ξ' .empty ω), ξ (.single j) ω, ξ' (.single j) ω),
                  V (((ξ .empty ω, ξ' .empty ω), (ξ (.single i) ω, ξ' (.single i) ω), ξ (.single j) ω, ξ' (.single j) ω),
                    ξ (.pair i j) ω, ξ' (.pair i j) ω))].TFAE := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_offDiag_exists_isFiberwiseMeasurePreserving_tfae hf hg hU

/-- [kallenberg2021], footnote to Theorem 28.3: in (iii) it is not enough to consider
measure-preserving functions `U, V, U', V'` of the single variables `ξ_i` and `ζ_{ij}`. For example
`f (a, x, y, z) = (a, x)` and `g (a, x, y, z) = (a, a + x mod 1)`. -/
theorem exists_identDistrib_offDiag_not_exists_measurePreserving {ξ : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily ξ P) :
    ∃ f g : I × I × I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P ∧
        ¬ ∃ T T' U U' V V' : I → I, MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          MeasurePreserving U volume volume ∧ MeasurePreserving U' volume volume ∧ MeasurePreserving V volume volume ∧
            MeasurePreserving V' volume volume ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (T (ξ .empty ω), U (ξ (.single i) ω), U (ξ (.single j) ω), V (ξ (.pair i j) ω)) =
                g (T' (ξ .empty ω), U' (ξ (.single i) ω), U' (ξ (.single j) ω), V' (ξ (.pair i j) ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_identDistrib_offDiag_not_exists_measurePreserving hU

/-- [kallenberg2021], footnote to Theorem 28.3: (iv) does not follow from (ii) without the
additional variables `α', ξ'_i, ζ'_{ij}`. For example `f (a, x, y, z) = (a, x)` and
`g (a, x, y, z) = (2a mod 1, x)`. -/
theorem exists_identDistrib_offDiag_not_exists_isFiberwiseMeasurePreserving {ξ : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily ξ P) :
    ∃ f g : I × I × I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P ∧
        ¬ ∃ (T : I → I) (U : I × I → I) (V : (I × I × I) × I → I), MeasurePreserving T volume volume ∧
          IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving V volume volume ∧
            (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
                g (T (ξ .empty ω), U (ξ .empty ω, ξ (.single i) ω), U (ξ .empty ω, ξ (.single j) ω),
                  V ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_identDistrib_offDiag_not_exists_isFiberwiseMeasurePreserving hU

end EquivalentCodings

end Kallenberg

