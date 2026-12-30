/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.FiniteRotationMatrices
public import Kallenberg.Internal.Exchangeability.GaussianRotationSymmetry
public import Kallenberg.Internal.Exchangeability.MarkedPartitionChecks

/-! # Symmetries of rotatable arrays and marked partitions

[kallenberg2021], 28.19, 28.20, 28.23 to 28.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksRotations

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `extendMatrix`: the extension of the identity matrix is `δ_{ij}`. -/
theorem extendMatrix_one (n i j : ℕ) : extendMatrix (1 : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0 := by
  exact Kallenberg.Internal.Exchangeability.extendMatrix_one n i j

/-- Check of `IsSeparatelyRotatable`, on `ℕ²`: it is the definition of the book, `(U ⊗ V) X =ᵈ X`
for the orthogonal matrices `U`, `V` of finite order `n`, extended by `δ_{ij}`. In the sum
`∑_{h, k} U_{ih} V_{jk} X_{hk}` only the terms with `h < max n (i + 1)` and `k < max n (j + 1)` can
be different from `0`. -/
theorem isSeparatelyRotatable_iff_forall_extendMatrix [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    IsSeparatelyRotatable X P ↔ ∀ (n : ℕ) (U V : Matrix.orthogonalGroup (Fin n) ℝ),
      IdentDistrib
        (fun ω (t : ℕ × ℕ) ↦ ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h * extendMatrix (V : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω)
        (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isSeparatelyRotatable_iff_forall_extendMatrix hX

/-- Check of `IsJointlyRotatable`, on `ℕ²`: it is the definition of the book, `(U ⊗ U) X =ᵈ X`. -/
theorem isJointlyRotatable_iff_forall_extendMatrix [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    IsJointlyRotatable X P ↔ ∀ (n : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ),
      IdentDistrib
        (fun ω (t : ℕ × ℕ) ↦ ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h * extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω)
        (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isJointlyRotatable_iff_forall_extendMatrix hX

/-- Comparison of `IsSeparatelyRotatable` with `IsRotatable`: the rows of a separately rotatable
array, as random elements of the space of the sequences, form a rotatable sequence. -/
theorem isRotatable_rows_of_isSeparatelyRotatable [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j))
    (hrot : IsSeparatelyRotatable X P) : IsRotatable (fun (i : ℕ) (ω : Ω) (j : ℕ) ↦ X i j ω) P := by
  exact Kallenberg.Internal.Exchangeability.isRotatable_rows_of_isSeparatelyRotatable hX hrot

/-- [kallenberg2021], Lemma 28.20, the rotatable extension used there: a separately rotatable array
on `ℕ²` extends, on an extension of the probability space, to a separately rotatable array on `ℤ²`.
-/
theorem exists_extension_int_of_isSeparatelyRotatable [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j))
    (hrot : IsSeparatelyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : ℤ → ℤ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ i j, Measurable (Z i j)) ∧
        IsSeparatelyRotatable Z P' ∧ ∀ (i j : ℕ) (ω : Ω'), Z i j ω = X i j (π ω) := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_int_of_isSeparatelyRotatable hX hrot

/-- Check of `IsSeparatelyRotatable`: a G-array is separately rotatable. -/
theorem isSeparatelyRotatable_of_isStandardGaussianFamily {ζ : ℕ → ℕ → Ω → ℝ} (hζ : IsStandardGaussianFamily (fun t : ℕ × ℕ ↦ ζ t.1 t.2) P) :
    IsSeparatelyRotatable ζ P := by
  exact Kallenberg.Internal.Exchangeability.isSeparatelyRotatable_of_isStandardGaussianFamily hζ

/-- Check of the difference between the two notions: the array `δ_{ij}` is jointly, not separately
rotatable. -/
theorem isJointlyRotatable_and_not_isSeparatelyRotatable_indicator [IsProbabilityMeasure P] :
    IsJointlyRotatable (fun (i j : ℕ) (_ : Ω) ↦ if i = j then (1 : ℝ) else 0) P ∧
      ¬ IsSeparatelyRotatable (fun (i j : ℕ) (_ : Ω) ↦ if i = j then (1 : ℝ) else 0) P := by
  exact Kallenberg.Internal.Exchangeability.isJointlyRotatable_and_not_isSeparatelyRotatable_indicator

/-- Comparison of `IsStandardGaussianFamily` with `IsStandardGaussianSequence`, for a sequence of
vectors in `ℝᵈ`. -/
theorem isStandardGaussianSequence_iff_isStandardGaussianFamily {d : ℕ} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ n, Measurable (ζ n)) :
    IsStandardGaussianSequence ζ P ↔ IsStandardGaussianFamily (fun (t : ℕ × Fin d) ω ↦ ζ t.1 ω t.2) P := by
  exact Kallenberg.Internal.Exchangeability.isStandardGaussianSequence_iff_isStandardGaussianFamily hζ

end ChecksRotations

section ChecksPartitions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} {S : Type v} [MeasurableSpace S]

/-- Check of `IsMarkedPartition`: the array `κ_i 1{i ∼ j}` of the book does not determine the
partition: if all the marks are `0`, two different partitions have the same array. -/
theorem exists_ne_and_mul_indicator_eq :
    ∃ (r r' : Setoid ℕ) (κ : ℕ → ℝ), r ≠ r' ∧ (∀ i j, r.r i j → κ i = κ j) ∧ (∀ i j, r'.r i j → κ i = κ j) ∧
      ∀ i j, κ i * {t : ℕ × ℕ | r.r t.1 t.2}.indicator 1 (i, j) = κ i * {t : ℕ × ℕ | r'.r t.1 t.2}.indicator 1 (i, j) := by
  exact Kallenberg.Internal.Exchangeability.exists_ne_and_mul_indicator_eq

/-- Check of `IsSymmetricMarkedPartition`: the partition and the marks, taken together, have the
same law after every map `p` of the class. -/
theorem isSymmetricMarkedPartition_iff_forall_identDistrib {F : Set (ι → ι)} {r : Ω → Setoid ι} {κ : ι → Ω → S}
    (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition F r κ P ↔ ∀ p ∈ F,
      IdentDistrib (fun ω ↦ (fun t : ι × ι ↦ (r ω).r (p t.1) (p t.2), fun i ↦ κ (p i) ω)) (fun ω ↦ (fun t : ι × ι ↦ (r ω).r t.1 t.2, fun i ↦ κ i ω))
        P P := by
  exact Kallenberg.Internal.Exchangeability.isSymmetricMarkedPartition_iff_forall_identDistrib hr

/-- Check of `leadElement`: for an equivalence relation, `m_j(r)` is the least element of the class
of `j`, and two elements are in the same class iff they have the same lead element. -/
theorem isLeast_leadElement_and_rel_iff_leadElement_eq {r : ℕ → ℕ → Prop} (hr : Equivalence r) :
    (∀ j, IsLeast {i | r i j} (leadElement r j)) ∧ ∀ i j, r i j ↔ leadElement r i = leadElement r j := by
  exact Kallenberg.Internal.Exchangeability.isLeast_leadElement_and_rel_iff_leadElement_eq hr

end ChecksPartitions

end Kallenberg

