/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ArrayInversion
public import Kallenberg.Exchangeability.CodingFunctions
public import Kallenberg.Exchangeability.ConditionalCoding
public import Kallenberg.Internal.Exchangeability.ConstantOffCountable
public import Kallenberg.Internal.Exchangeability.CountableCocountable

/-! # Coding fails on spaces that are not countably separated

[kallenberg2021], 27.4, 28.8, 28.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Proposition 27.4: equivalent coding functions -/

section EquivalentCoding

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A counterexample for the implications from (ii) to (i), (iii) and (iv) in [kallenberg2021],
Proposition 27.4, without countable separation of the target space. Take `S = [0, 1] × {0, 1}` with
the countable-cocountable σ-field, which contains all singletons. The measurable maps
`f (a, x) = (x, 0)` and `g (a, x) = (x, 1)` have disjoint ranges. For any jointly independent family
of uniform variables `α, α', ξ i, ξ' i`, the sequences `f (α, ξ i)` and `g (α', ξ' i)` have the same
law, since each coordinate gives probability zero to every countable set. Disjointness prevents
almost sure agreement by recoding with another uniform family, by separate measure-preserving
changes of the inputs, or by measure-preserving changes using both families of inputs. It also
prevents agreement on an extension of the probability space. For the four equivalent conditions on a
countably separated target, see `identDistrib_exists_isFiberwiseMeasurePreserving_tfae`. -/
theorem exists_identDistrib_not_exists_ae_eq_coding {α α' : Ω → I} {ξ ξ' : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ')) P) :
    ∃ (S : Type) (_ : MeasurableSpace S) (f g : I × I → S), MeasurableSingletonClass S ∧ Measurable f ∧ Measurable g ∧
      (∀ p q, f p ≠ g q) ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
      (¬ ∃ (α₁ : Ω → I) (ξ₁ : ℕ → Ω → I), IsUniformFamily (fun o : Option ℕ ↦ o.elim α₁ ξ₁) P ∧
        ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (α₁ ω, ξ₁ i ω)) ∧
      (¬ ∃ (T T' : I → I) (U U' : I × I → I), MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
        IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (α ω, ξ i ω)) = g (T' (α ω), U' (α ω, ξ i ω))) ∧
      ¬ ∃ (T : I × I → I) (U : (I × I) × I × I → I), MeasurePreserving T (volume.prod volume) volume ∧
        IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω, α' ω), U ((α ω, α' ω), ξ i ω, ξ' i ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_identDistrib_not_exists_ae_eq_coding hU

end EquivalentCoding

/-! ### Lemma 28.8: coding of conditionally independent pairs -/

section ConditionalCoding

/-- A counterexample for [kallenberg2021], Lemma 28.8, on a general measurable target space, already
for one index and with all singletons measurable. Take `S = [0, 1]` with the countable-cocountable
σ-field. On the unit square with Lebesgue measure, let `ϑ` and `ξ` be the two coordinates, with `ξ`
viewed as an `S`-valued random element, and let `η` be constant. The pairs `(ξ j, η j)` have the
same law, `ξ j` is conditionally independent of the other variables given `η j`, and the uniform
array `ϑ` is independent of `(ξ, η)`. For a measurable `g`, with `η` held at its constant value,
there is a countable set `C ⊂ S` outside which `g (x, η, t)` is independent of `x` for every `t`.
For each value of `ϑ`, equality `ξ = f (η, g (ξ, η, ϑ))` can then hold only for `ξ` in `C` or at one
other point. Each such section is contained in a countable set of Lebesgue measure zero, and the
full equality event need not be measurable. For this independent uniform array there are no
measurable `f`, `g` giving the equality almost surely. For coding on Borel targets, see
`exists_measurable_coding_of_condIndepField`. -/
theorem exists_condIndepField_not_exists_measurable_coding :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S T : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace T)
      (ξ : Unit → Ω → S) (η : Unit → Ω → T) (ϑ : Unit → Ω → I),
      IsProbabilityMeasure P ∧ MeasurableSingletonClass S ∧ (∀ j, Measurable (ξ j)) ∧ (∀ j, Measurable (η j)) ∧
      (∀ i j, IdentDistrib (fun ω ↦ (ξ i ω, η i ω)) (fun ω ↦ (ξ j ω, η j ω)) P P) ∧
      (∀ j, CondIndepField (MeasurableSpace.comap (η j) inferInstance) (MeasurableSpace.comap (ξ j) inferInstance)
        ((⨆ (i : Unit) (_ : i ≠ j), MeasurableSpace.comap (ξ i) inferInstance) ⊔
          ⨆ i : Unit, MeasurableSpace.comap (η i) inferInstance) P) ∧
      IsUniformFamily ϑ P ∧ IndepFun (fun ω j ↦ ϑ j ω) (fun ω ↦ (fun j ↦ ξ j ω, fun j ↦ η j ω)) P ∧
      ¬ ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
        ∀ j, ∀ᵐ ω ∂P, ξ j ω = f (η j ω, g (ξ j ω, η j ω, ϑ j ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_condIndepField_not_exists_measurable_coding

end ConditionalCoding

/-! ### Proposition 28.12: inversion of the coding of an array -/

section Inversion

/-- A counterexample for inverse coding in [kallenberg2021], Proposition 28.12 (i) and (ii), on a
general measurable target space, in every dimension `d` and with all singletons measurable. Take
`E = [0, 1]` with the countable-cocountable σ-field. Let `ξ` and `ϑ` come from independent U-arrays,
with the entries of `ξ` viewed as random elements of `E`. Then `ξ` is contractable with independent
entries. Take a constant coding family `f`, which is measurable and symmetric and gives a coded
array `η` with independent entries. For this `ϑ`, there are no jointly measurable encoders `g` and
measurable decoders `h` recovering `ξ_J = h (η̂_J, ζ̂_J)` almost surely even for `J = ∅`, where
`ζ_J = g (ξ̂_J, ϑ_J)`. The obstruction holds without symmetry requirements on `g` and `h`. For
inverse coding on Borel targets, see `exists_measurable_inverse_coding` and
`exists_isSymmetric_inverse_coding`. -/
theorem exists_isContractableOnSets_not_exists_measurable_inverse_coding (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E S : Type) (_ : MeasurableSpace E) (_ : MeasurableSpace S)
      (ξ : SetIndex ℕ d → Ω → E) (f : CodingFamily E S) (ϑ : SetIndex ℕ d → Ω → I),
      IsProbabilityMeasure P ∧ MeasurableSingletonClass E ∧ (∀ J, Measurable (ξ J)) ∧ IsContractableOnSets ξ P ∧ iIndepFun ξ P ∧
      (∀ n, Measurable (f n)) ∧ f.IsSymmetric ∧
      iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P ∧
      IsUniformFamily ϑ P ∧ IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P ∧
      ¬ ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
        (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          ∀ᵐ ω ∂P, ξ .empty ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) .empty := by
  exact Kallenberg.Internal.Exchangeability.exists_isContractableOnSets_not_exists_measurable_inverse_coding d

end Inversion

end Kallenberg
