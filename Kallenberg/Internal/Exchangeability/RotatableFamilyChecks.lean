/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Rotatable families: spherical symmetry, permutations and subfamilies

Checks of `IsRotatable` against `Measure.IsSphericallySymmetric`, and the exchangeability of the
rotatable families.

The central remark is `identDistrib_sum_smul_of_mul_transpose_eq_one`: if the law of
`(X_0, …, X_(N-1))` is invariant under the orthogonal matrices of order `N`, then `V X` has the law
of `(X_0, …, X_(r-1))` for every `r × N` matrix `V` with orthonormal rows. It contains the
permutations, the passage to subfamilies, and the rotations of subfamilies. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}

/-! ### Spherical symmetry and orthogonal matrices -/

/-- A measure on `ℝ^n` is spherically symmetric iff it is invariant under all the orthogonal
matrices. -/
theorem isSphericallySymmetric_iff_forall_orthogonalGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : Measure (EuclideanSpace ℝ κ)) :
    μ.IsSphericallySymmetric ↔
      ∀ U : Matrix.orthogonalGroup κ ℝ, μ.map (Matrix.toEuclideanLin (U : Matrix κ κ ℝ)) = μ := by
  constructor
  · intro h U
    have hU : (U : Matrix κ κ ℝ).transpose * (U : Matrix κ κ ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' κ ℝ).1 U.2
    let g : EuclideanSpace ℝ κ →ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
      (Matrix.toEuclideanLin (U : Matrix κ κ ℝ)).isometryOfInner fun x y ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
    have := h (g.toLinearIsometryEquiv rfl)
    rwa [LinearIsometry.coe_toLinearIsometryEquiv] at this
  · intro h f
    let b := EuclideanSpace.basisFun κ ℝ
    have hf := h ⟨_, f.toMatrix_mem_unitaryGroup b b⟩
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix] at hf
    exact hf

/-- For a finite family of real random variables, the law on `ℝ^n` is spherically symmetric iff
`U X` has the law of `X` for every orthogonal matrix `U` of order `n`. -/
theorem isSphericallySymmetric_map_iff_forall_identDistrib {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    (P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric ↔
      ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
        IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X j ω) (fun ω i ↦ X i ω) P P := by
  have hXm : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hL : AEMeasurable (fun ω ↦ (WithLp.toLp 2 fun i ↦ X i ω : EuclideanSpace ℝ (Fin n))) P :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp_aemeasurable hXm
  rw [isSphericallySymmetric_iff_forall_orthogonalGroup]
  refine forall_congr' fun U ↦ ?_
  have hUX : AEMeasurable (fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X j ω) P :=
    AEMeasurable.of_eval fun i ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ (hX j).const_mul _
  have hUm : Measurable (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have h1 : (P.map fun ω ↦ (WithLp.toLp 2 fun i ↦ X i ω : EuclideanSpace ℝ (Fin n))).map
        (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) =
      (P.map fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X j ω).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hUm.aemeasurable hL,
      AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable hUX]
    rfl
  have h2 : (P.map fun ω ↦ (WithLp.toLp 2 fun i ↦ X i ω : EuclideanSpace ℝ (Fin n))) =
      (P.map fun ω i ↦ X i ω).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable hXm]
    rfl
  rw [h1, h2, (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_measurableEquiv_injective.eq_iff]
  exact ⟨fun h ↦ ⟨hUX, hXm, h⟩, fun h ↦ h.map_eq⟩

/-! ### Matrices with orthonormal rows -/

/-- A real `r × N` matrix with orthonormal rows is formed by the first `r` rows of an orthogonal
matrix of order `N`. -/
theorem exists_orthogonalGroup_extension {r N : ℕ} (hrN : r ≤ N) (V : Matrix (Fin r) (Fin N) ℝ) (hV : V * V.transpose = 1) :
    ∃ U : Matrix.orthogonalGroup (Fin N) ℝ, ∀ i j, (U : Matrix (Fin N) (Fin N) ℝ) (Fin.castLE hrN i) j = V i j := by
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦
    if h : (i : ℕ) < r then WithLp.toLp 2 (V ⟨i, h⟩) else 0
  let s : Set (Fin N) := {i | (i : ℕ) < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) < r := hi
    have hj' : (j : ℕ) < r := hj
    have := congrFun (congrFun hV ⟨j, hj'⟩) ⟨i, hi'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.mk.injEq] at this
    simp only [Set.domRestrict_apply, v, hi', hj', dite_true, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, this, Subtype.mk.injEq, Fin.ext_iff, eq_comm]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨Matrix.of fun i j ↦ b i j, ?_⟩, fun i j ↦ ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal j i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, this, eq_comm]
  · have := hb (Fin.castLE hrN i) (by simp [s])
    simp [this, v]

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]

/-- If the law of `(X_0, …, X_(N-1))` is invariant under the orthogonal matrices of order `N`, and
`V` is an `r × N` matrix with orthonormal rows, then `V X` has the law of `(X_0, …, X_(r-1))`. No
measurability is asked of the operations of `E`. -/
theorem identDistrib_sum_smul_of_mul_transpose_eq_one {r N : ℕ} {X : Fin N → Ω → E}
    (hX : ∀ U : Matrix.orthogonalGroup (Fin N) ℝ,
      IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin N) (Fin N) ℝ) i j • X j ω) (fun ω i ↦ X i ω) P P)
    (hrN : r ≤ N) (V : Matrix (Fin r) (Fin N) ℝ) (hV : V * V.transpose = 1) :
    IdentDistrib (fun ω i ↦ ∑ j, V i j • X j ω) (fun ω i ↦ X (Fin.castLE hrN i) ω) P P := by
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_extension hrN V hV
  have hu : Measurable fun (x : Fin N → E) (i : Fin r) ↦ x (Fin.castLE hrN i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have h := (hX U).comp hu
  simpa only [Function.comp_def, hU] using h

/-- The matrix of an injective selection of indices, multiplied by an orthogonal matrix, has
orthonormal rows. -/
private lemma mul_selection_mul_transpose {n N : ℕ} (k : Fin n ↪ Fin N) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0).transpose = 1 := by
  have hK : (Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0) *
      (Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0).transpose = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (U : Matrix (Fin n) (Fin n) ℝ).transpose, hK,
    Matrix.one_mul, hU]

omit [MeasurableSpace E] in
private lemma sum_mul_selection_smul {n N : ℕ} (k : Fin n ↪ Fin N) (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin N → E) (i : Fin n) :
    ∑ j, (U * Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0) i j • x j = ∑ l, U i l • x (k l) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [ite_smul]

/-- If the law of `(X_0, …, X_(N-1))` is invariant under the orthogonal matrices of order `N`, then
the rotated subfamily `U (X_(k i))_i` has the law of `(X_0, …, X_(n-1))`, for distinct
`k_0, …, k_(n-1)`. -/
private lemma identDistrib_sum_smul_comp_embedding {n N : ℕ} {X : Fin N → Ω → E}
    (hX : ∀ U : Matrix.orthogonalGroup (Fin N) ℝ,
      IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin N) (Fin N) ℝ) i j • X j ω) (fun ω i ↦ X i ω) P P)
    (hnN : n ≤ N) (k : Fin n ↪ Fin N) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X (k j) ω) (fun ω i ↦ X (Fin.castLE hnN i) ω) P P := by
  have h := identDistrib_sum_smul_of_mul_transpose_eq_one hX hnN _ (mul_selection_mul_transpose k U)
  have he : ∀ ω i, ∑ j, ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.of fun i j ↦ if k i = j then (1 : ℝ) else 0) i j • X j ω =
      ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X (k j) ω := fun ω i ↦ sum_mul_selection_smul k _ (fun j ↦ X j ω) i
  simpa only [he] using h

/-- A finite family `(X_0, …, X_(N-1))` is rotatable iff its law is invariant under the orthogonal
matrices of order `N`: the rotations of the subfamilies need not be checked. -/
theorem isRotatable_fin_iff_forall_orthogonalGroup {N : ℕ} {X : Fin N → Ω → E} :
    IsRotatable X P ↔ ∀ U : Matrix.orthogonalGroup (Fin N) ℝ,
      IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin N) (Fin N) ℝ) i j • X j ω) (fun ω i ↦ X i ω) P P := by
  refine ⟨fun h U ↦ h N (Function.Embedding.refl _) U, fun h n k U ↦ ?_⟩
  have hnN : n ≤ N := by simpa using Fintype.card_le_of_embedding k
  have h1 := identDistrib_sum_smul_comp_embedding h hnN k 1
  simp only [Matrix.UnitaryGroup.one_val, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h1
  exact (identDistrib_sum_smul_comp_embedding h hnN k U).trans h1.symm

/-- If `X_0, …, X_(N-1)` is rotatable and `V` is an `r × N` real matrix with orthonormal rows, then
`(∑ j, V i j • X_j)_(i < r)` has the law of `(X_0, …, X_(r-1))`. -/
theorem identDistrib_sum_smul_of_isRotatable {r N : ℕ} {X : Fin N → Ω → E} (hX : IsRotatable X P) (hrN : r ≤ N)
    (V : Matrix (Fin r) (Fin N) ℝ) (hV : V * V.transpose = 1) :
    IdentDistrib (fun ω i ↦ ∑ j, V i j • X j ω) (fun ω i ↦ X (Fin.castLE hrN i) ω) P P :=
  identDistrib_sum_smul_of_mul_transpose_eq_one (isRotatable_fin_iff_forall_orthogonalGroup.1 hX) hrN V hV

/-- A subfamily with distinct indices of a rotatable family is rotatable. -/
theorem isRotatable_comp_embedding {ι' : Type*} {X : ι → Ω → E} (hX : IsRotatable X P) (e : ι' ↪ ι) :
    IsRotatable (fun i ↦ X (e i)) P :=
  fun n k U ↦ hX n (k.trans e) U

/-- A finite rotatable family is exchangeable, with no hypothesis on `P` and no measurability of the
operations of `E`. -/
theorem isExchangeable_fin_of_isRotatable {n : ℕ} {X : Fin n → Ω → E} (hX : IsRotatable X P) : IsExchangeable X P := by
  rw [isExchangeable_iff_forall_perm]
  intro π
  have h := identDistrib_sum_smul_comp_embedding (isRotatable_fin_iff_forall_orthogonalGroup.1 hX) le_rfl π.toEmbedding 1
  simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Equiv.coe_toEmbedding, Fin.castLE_rfl, id_eq] using h

end Module

/-- A rotatable family is exchangeable. -/
theorem isExchangeable_of_isRotatable [IsProbabilityMeasure P] {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {X : ι → Ω → E} (hXm : ∀ i, Measurable (X i)) (hX : IsRotatable X P) : IsExchangeable X P := by
  classical
  rw [isExchangeable_iff_forall_injective hXm]
  intro n k hk k' hk'
  let I : Finset ι := Finset.univ.image k ∪ Finset.univ.image k'
  let e : Fin I.card ↪ ι := I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hkI : ∀ i, k i ∈ I := fun i ↦ by simp [I]
  have hkI' : ∀ i, k' i ∈ I := fun i ↦ by simp [I]
  have he : ∀ i, e (I.equivFin ⟨k i, hkI i⟩) = k i := fun i ↦ by simp [e]
  have he' : ∀ i, e (I.equivFin ⟨k' i, hkI' i⟩) = k' i := fun i ↦ by simp [e]
  have hex := isExchangeable_fin_of_isRotatable (isRotatable_comp_embedding hX e)
  have h := (isExchangeable_iff_forall_injective fun i ↦ hXm (e i)).1 hex n
    (fun i ↦ I.equivFin ⟨k i, hkI i⟩) (fun i j hij ↦ hk (by simpa using hij))
    (fun i ↦ I.equivFin ⟨k' i, hkI' i⟩) (fun i j hij ↦ hk' (by simpa using hij))
  simpa only [he, he'] using h

/-! ### Rotatable families of real random variables -/

/-- Comparison of `IsRotatable`, for real random variables, with `Measure.IsSphericallySymmetric`:
all the finite subfamilies with distinct indices have a spherically symmetric law. -/
theorem isRotatable_iff_forall_isSphericallySymmetric {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    IsRotatable X P ↔ ∀ (n : ℕ) (k : Fin n ↪ ι),
      (P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X (k i) ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric :=
  forall_congr' fun _ ↦ forall_congr' fun k ↦ (isSphericallySymmetric_map_iff_forall_identDistrib fun i ↦ hX (k i)).symm

/-- [kallenberg2021], Theorem 14.3 (i): a sequence of real random variables is rotatable iff the law
of `(X 0, …, X (n - 1))` is spherically symmetric for every `n`. -/
theorem isRotatable_nat_iff_forall_isSphericallySymmetric {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    IsRotatable X P ↔ ∀ n : ℕ,
      (P.map fun ω ↦ WithLp.toLp 2 fun i : Fin n ↦ X i ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric := by
  refine ⟨fun h n ↦ (isRotatable_iff_forall_isSphericallySymmetric hX).1 h n Fin.valEmbedding, fun h n k U ↦ ?_⟩
  let N : ℕ := Finset.univ.sup (fun i ↦ k i + 1)
  have hN : ∀ i, k i < N := fun i ↦ Finset.le_sup (f := fun i ↦ k i + 1) (Finset.mem_univ i)
  have hrot : IsRotatable (fun i : Fin N ↦ X i) P :=
    isRotatable_fin_iff_forall_orthogonalGroup.2
      ((isSphericallySymmetric_map_iff_forall_identDistrib fun i : Fin N ↦ hX i).1 (h N))
  exact hrot n ⟨fun i ↦ ⟨k i, hN i⟩, fun i j hij ↦ k.injective (by simpa using hij)⟩ U

end Kallenberg.Internal.Exchangeability
