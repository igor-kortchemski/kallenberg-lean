/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks

/-! # Invariance in law under index maps

[kallenberg2021], 14.3, 27.2. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg

/-! ### Checks of the symmetries -/

section Symmetries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ι κ S : Type*} [MeasurableSpace S]

/-- Check of `IsInvariantInLaw`: if the class contains the identity, the invariance says that
`X ∘ f` has the law of `X`. -/
theorem isInvariantInLaw_iff_of_id_mem {X : ι → Ω → S} {F : Set (ι → ι)} (hF : id ∈ F) :
    IsInvariantInLaw X F P ↔ ∀ f ∈ F, IdentDistrib (fun ω i ↦ X (f i) ω) (fun ω i ↦ X i ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_iff_of_id_mem hF

/-- The invariance in law passes to smaller classes of index maps, and to the maps `f ∘ h` for a
fixed `h`. -/
theorem isInvariantInLaw_image_comp_of_subset {X : ι → Ω → S} {κ' : Type*} {F G : Set (κ → ι)} (hF : IsInvariantInLaw X F P)
    (hGF : G ⊆ F) (h : κ' → κ) : IsInvariantInLaw X ((fun f ↦ f ∘ h) '' G) P := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_image_comp_of_subset hF hGF h

/-- Check of `IsExchangeable`: the law of `X ∘ π` is that of `X`, for every permutation `π`. -/
theorem isExchangeable_iff_forall_perm {X : ι → Ω → S} :
    IsExchangeable X P ↔ ∀ π : Equiv.Perm ι, IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_perm

/-- [kallenberg2021], formula (1) of Chapter 27: it is enough to consider the permutations that move
finitely many indices. The measure `P` must be finite, since the law of `X` is then determined by
its finite-dimensional marginals. -/
theorem isExchangeable_iff_forall_finite_support [IsProbabilityMeasure P] {X : ι → Ω → S} (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    IsExchangeable X P ↔
      ∀ π : Equiv.Perm ι, {i | π i ≠ i}.Finite → IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_finite_support hX

/-- Check of `IsExchangeable`, by finite patterns: all the subfamilies `(X (k 0), …, X (k (n - 1)))`
with distinct indices have the same law. Compare `IsContractable`. -/
theorem isExchangeable_iff_forall_injective [IsProbabilityMeasure P] {X : ι → Ω → S} (hX : ∀ i, Measurable (X i)) :
    IsExchangeable X P ↔ ∀ n : ℕ, IsInvariantInLaw X {k : Fin n → ι | Function.Injective k} P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_injective hX

/-- Check of `IsContractable`, for sequences: every subsequence has the law of the sequence. This is
the definition of the book. -/
theorem isContractable_iff_forall_strictMono [IsProbabilityMeasure P] {X : ℕ → Ω → S} :
    IsContractable X P ↔ ∀ k : ℕ → ℕ, StrictMono k → IdentDistrib (fun ω i ↦ X (k i) ω) (fun ω i ↦ X i ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isContractable_iff_forall_strictMono

/-- [kallenberg2021], before Theorem 27.2: an exchangeable family is contractable, for every order
of the index set. -/
theorem isContractable_of_isExchangeable [Preorder ι] {X : ι → Ω → S} (hX : IsExchangeable X P) : IsContractable X P := by
  exact Kallenberg.Internal.Exchangeability.isContractable_of_isExchangeable hX

/-- A contractable sequence is stationary. -/
theorem isStationaryProcess_of_isContractable [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsContractable X P) :
    IsStationaryProcess X P := by
  exact Kallenberg.Internal.Exchangeability.isStationaryProcess_of_isContractable hX

/-- Comparison of `IsExchangeable`, for finite sequences, with `Measure.SymmetricOnTuples`. -/
theorem isExchangeable_iff_symmetricOnTuples {n : ℕ} {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) P) :
    IsExchangeable X P ↔ (P.map fun ω i ↦ X i ω).SymmetricOnTuples := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_symmetricOnTuples hX

/-- Comparison of `IsExchangeable`, for infinite sequences, with `MeasurableSpace.permInvariants`:
if `X` is exchangeable, then it remains so on every event `{X ∈ B}` with `B` in the
permutation-invariant σ-field. Conversely `B = univ` gives the exchangeability. -/
theorem isExchangeable_iff_forall_measurableSet_permInvariants [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : ∀ i, Measurable (X i)) :
    IsExchangeable X P ↔ ∀ B, MeasurableSet[MeasurableSpace.permInvariants S] B →
      IsExchangeable X (P.restrict ((fun ω i ↦ X i ω) ⁻¹' B)) := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_measurableSet_permInvariants hX

/-- Check of `IsInvariantInLaw` on arrays `X (i, j)`: an array whose law is invariant under separate
permutations of the rows and the columns (separately exchangeable) is invariant under the same
permutation of both (jointly exchangeable). -/
theorem isInvariantInLaw_joint_of_separate {X : κ × κ → Ω → S}
    (hX : IsInvariantInLaw X (Set.range fun (π : Equiv.Perm κ × Equiv.Perm κ) (p : κ × κ) ↦ (π.1 p.1, π.2 p.2)) P) :
    IsInvariantInLaw X (Set.range fun (π : Equiv.Perm κ) (p : κ × κ) ↦ (π p.1, π p.2)) P := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_joint_of_separate hX

/-- Check of the difference between joint and separate exchangeability: the array `1{i = j}` is
jointly, not separately exchangeable. -/
theorem isInvariantInLaw_joint_and_not_separate_indicator [IsProbabilityMeasure P] :
    IsInvariantInLaw (fun (p : ℕ × ℕ) (_ : Ω) ↦ if p.1 = p.2 then (1 : ℝ) else 0)
        (Set.range fun (π : Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π p.1, π p.2)) P ∧
      ¬ IsInvariantInLaw (fun (p : ℕ × ℕ) (_ : Ω) ↦ if p.1 = p.2 then (1 : ℝ) else 0)
        (Set.range fun (π : Equiv.Perm ℕ × Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π.1 p.1, π.2 p.2)) P := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_joint_and_not_separate_indicator

/-- Check of `IsContractable`: for finite sequences it is weaker than exchangeability. There are
three random variables that form a contractable sequence and not an exchangeable one. -/
theorem exists_isContractable_not_isExchangeable :
    ∃ (Q : Measure (Fin 3 → ℝ)), IsProbabilityMeasure Q ∧ IsContractable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) Q ∧
      ¬ IsExchangeable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) Q := by
  exact Kallenberg.Internal.Exchangeability.exists_isContractable_not_isExchangeable

/-- Comparison of `IsRotatable`, for real random variables, with `Measure.IsSphericallySymmetric`:
all the finite subfamilies with distinct indices have a spherically symmetric law. -/
theorem isRotatable_iff_forall_isSphericallySymmetric {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    IsRotatable X P ↔ ∀ (n : ℕ) (k : Fin n ↪ ι),
      (P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X (k i) ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric := by
  exact Kallenberg.Internal.Exchangeability.isRotatable_iff_forall_isSphericallySymmetric hX

/-- [kallenberg2021], Theorem 14.3 (i): a sequence of real random variables is rotatable iff the law
of `(X 0, …, X (n - 1))` is spherically symmetric for every `n`. -/
theorem isRotatable_nat_iff_forall_isSphericallySymmetric {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    IsRotatable X P ↔ ∀ n : ℕ,
      (P.map fun ω ↦ WithLp.toLp 2 fun i : Fin n ↦ X i ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric := by
  exact Kallenberg.Internal.Exchangeability.isRotatable_nat_iff_forall_isSphericallySymmetric hX

/-- A rotatable family is exchangeable. -/
theorem isExchangeable_of_isRotatable [IsProbabilityMeasure P] {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {X : ι → Ω → E} (hXm : ∀ i, Measurable (X i)) (hX : IsRotatable X P) : IsExchangeable X P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_of_isRotatable hXm hX

end Symmetries

end Kallenberg

