/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Measure.Definitions
public import Kallenberg.Process.LawsAndPaths
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Brownian.Definitions

/-! # Symmetries and mixtures of random families

[kallenberg2021], Chapter 27. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

/-! ### Definitions -/

namespace ProbabilityTheory

variable {Ω ι κ S : Type*}

section Symmetries

variable {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 27.2 and in Chapter 28: the law of the family `(X (f i))_i` is
the same for all the index maps `f : κ → ι` of the class `F`. If `F` contains the identity, this
says that `X ∘ f` has the law of `X` for all `f` in `F`, see `isInvariantInLaw_iff_of_id_mem`. The
index type `κ` may differ from `ι`, so that finite patterns are allowed. -/
def IsInvariantInLaw (X : ι → Ω → S) (F : Set (κ → ι)) (P : Measure Ω) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, IdentDistrib (fun ω i ↦ X (f i) ω) (fun ω i ↦ X (g i) ω) P P

/-- [kallenberg2021], before Theorem 27.2: a finite or infinite family is exchangeable if its law is
invariant under the permutations of the index set. All permutations are allowed; it is the same to
allow only those that move finitely many indices, as the book does, see
`isExchangeable_iff_forall_finite_support`. -/
def IsExchangeable (X : ι → Ω → S) (P : Measure Ω) : Prop :=
  IsInvariantInLaw X (Set.range fun (π : Equiv.Perm ι) (i : ι) ↦ π i) P

/-- [kallenberg2021], before Theorem 27.2: a family indexed by an ordered set is contractable if for
every `n` all its subfamilies `(X (k 0), …, X (k (n - 1)))` with `k 0 < ⋯ < k (n - 1)` have the same
law. For sequences it is the same to say that all the infinite subsequences have the same law, as
the book does, see `isContractable_iff_forall_strictMono`. -/
def IsContractable [Preorder ι] (X : ι → Ω → S) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, IsInvariantInLaw X {k : Fin n → ι | StrictMono k} P

/-- [kallenberg2021], before Proposition 27.15: a family of random vectors is rotatable if for all
distinct indices `k 0, …, k (n - 1)` and every orthogonal matrix `U` of order `n`, the family
`(∑ j, U i j • X (k j))_i` has the law of `(X (k i))_i`. The matrix acts on the indices, not on the
space `E` of the values, which may be `ℝ`, `ℝ^d` or a space of sequences. -/
def IsRotatable {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] (X : ι → Ω → E) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (k : Fin n ↪ ι) (U : Matrix.orthogonalGroup (Fin n) ℝ),
    IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X (k j) ω) (fun ω i ↦ X (k i) ω) P P

end Symmetries

section Mixtures

variable [MeasurableSpace S]

/-- [kallenberg2021], Theorem 27.2 (iii): the family `X` is mixed i.i.d.: its law is a mixture
`E η^∞` of laws of i.i.d. families. The mixing law `Q`, the law of `η`, is a probability measure on
the space of the probability measures on `S`. The family is required to be almost everywhere
measurable, since `Measure.map` has an arbitrary value otherwise. -/
def IsMixedIID {m : MeasurableSpace Ω} (X : ι → Ω → S) (P : Measure Ω) : Prop :=
  AEMeasurable (fun ω i ↦ X i ω) P ∧ ∃ Q : Measure (ProbabilityMeasure S), IsProbabilityMeasure Q ∧
    P.map (fun ω i ↦ X i ω) = Q.bind fun μ ↦ Measure.infinitePi fun _ : ι ↦ (μ : Measure S)

/-- [kallenberg2021], after Theorem 27.2: given the σ-field `𝓖`, the family `X` is conditionally
i.i.d. with the law `η`, where `η` is a `𝓖`-measurable random probability measure: the conditional
law of the whole family is `η^∞`. -/
structure IsConditionallyIID (𝓖 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (X : ι → Ω → S) (η : Ω → Measure S) (P : Measure Ω) :
    Prop where
  le : 𝓖 ≤ m
  measurable : Measurable[𝓖] η
  ae_isProbabilityMeasure : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)
  hasConditionalLaw : HasConditionalLaw 𝓖 (fun ω i ↦ X i ω) (fun ω ↦ Measure.infinitePi fun _ : ι ↦ η ω) P

/-- [kallenberg2021], Theorem 27.2 (iv): `η` is a directing random measure of the family `X`:
`L(X | η) = η^∞` almost surely. -/
abbrev IsIIDDirectedBy {m : MeasurableSpace Ω} (X : ι → Ω → S) (η : Ω → Measure S) (P : Measure Ω) : Prop :=
  IsConditionallyIID (MeasurableSpace.comap η inferInstance) X η P

end Mixtures

/-- [kallenberg2021], Corollary 27.3, and the U-arrays of Chapter 28: the random variables `ξ i` are
independent and uniform on `[0, 1]`. A family made of one variable `α` and a sequence `ζ` is written
`fun o : Option ℕ ↦ o.elim α ζ`. -/
structure IsUniformFamily {m : MeasurableSpace Ω} (ξ : ι → Ω → I) (P : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (ξ i)
  hasLaw : ∀ i, HasLaw (ξ i) volume P
  iIndepFun : iIndepFun ξ P

end ProbabilityTheory

namespace MeasureTheory

/-- [kallenberg2021], Proposition 27.4 (iii), (iv) and Theorem 28.3: the function `f (a, b)`
preserves the measure in its last argument: it is jointly measurable, and for every `a` the map
`b ↦ f (a, b)` sends the measure `ν` to `ρ`. The arguments `a` of lower order may be several, with
`α` a product; also `b` may be a pair, with `ν = λ²`. It is the same, up to a change of `f` on a
null set of `a`, to ask it for almost every `a`, see `exists_isFiberwiseMeasurePreserving_of_ae`. -/
structure IsFiberwiseMeasurePreserving {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (f : α × β → γ)
    (ν : Measure β) (ρ : Measure γ) : Prop where
  measurable : Measurable f
  map_eq : ∀ a, ν.map (fun b ↦ f (a, b)) = ρ

end MeasureTheory
