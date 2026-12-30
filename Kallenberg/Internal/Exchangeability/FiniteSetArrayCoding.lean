/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Exchangeability.ArrayIndex

/-! # Auxiliary results

Coded arrays on sets of at most two elements, representability on an extension, contractable pairs.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ShellFields`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg
namespace Internal.Exchangeability

section IndexChecks

variable {T : Type*}

/-- The increasing enumeration of the empty set is the empty sequence. -/
theorem toTupleIndex_empty [LinearOrder T] {d : ℕ∞} :
    (SetIndex.empty : SetIndex T d).toTupleIndex =
      ⟨0, by simp, ⟨fun i => i.elim0, fun a => a.elim0⟩⟩ := by
  refine TupleIndex.ext rfl fun i => ?_
  exact i.elim0

/-- The increasing enumeration of the singleton `{i}` is the one-element sequence `(i)`. -/
theorem toTupleIndex_single [LinearOrder T] {i : T} :
    (SetIndex.single i).toTupleIndex =
      ⟨1, by simp, ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩⟩ := by
  let e : Fin 1 ↪o T := OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (by
    intro a b hab
    have h : (a : ℕ) < (b : ℕ) := hab
    omega)
  have hc : (SetIndex.single i).1.card = 1 := by simp [SetIndex.single]
  have hord : e = (SetIndex.single i).1.orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique' hc fun x => ?_
    fin_cases x
    change i ∈ (SetIndex.single i).1
    simp [SetIndex.single]
  refine TupleIndex.ext hc fun a => ?_
  change ((SetIndex.single i).1.orderEmbOfFin rfl) a = e (Fin.cast hc a)
  have hcast : ((SetIndex.single i).1.orderEmbOfFin rfl) a =
      ((SetIndex.single i).1.orderEmbOfFin hc) (Fin.cast hc a) :=
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := (SetIndex.single i).1)
      (k := (SetIndex.single i).1.card) (l := 1) (h := rfl) (h' := hc)
      (i := a) (j := Fin.cast hc a)).2 (by rfl)
  rw [hcast, hord]

/-- For `i < j`, the increasing enumeration of `{i, j}` is the sequence `(i, j)`. -/
theorem toTupleIndex_pair_of_lt [LinearOrder T] {i j : T} (hij : i < j) :
    (SetIndex.pair i j).toTupleIndex =
      ⟨2, le_rfl, ⟨![i, j], by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩⟩ := by
  let e : Fin 2 ↪o T := OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all)
  have hc : (SetIndex.pair i j).1.card = 2 := by
    simp [SetIndex.pair, hij.ne]
  have hord : e = (SetIndex.pair i j).1.orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique' hc fun x => ?_
    fin_cases x
    · change i ∈ (SetIndex.pair i j).1
      simp [SetIndex.pair]
    · change j ∈ (SetIndex.pair i j).1
      simp [SetIndex.pair]
  refine TupleIndex.ext hc fun a => ?_
  change ((SetIndex.pair i j).1.orderEmbOfFin rfl) a = e (Fin.cast hc a)
  have hcast : ((SetIndex.pair i j).1.orderEmbOfFin rfl) a =
      ((SetIndex.pair i j).1.orderEmbOfFin hc) (Fin.cast hc a) :=
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := (SetIndex.pair i j).1)
      (k := (SetIndex.pair i j).1.card) (l := 2) (h := rfl) (h' := hc)
      (i := a) (j := Fin.cast hc a)).2 (by rfl)
  rw [hcast, hord]

/-- The subsets of `Fin 2` are the four subsets `∅`, `{0}`, `{1}`, `{0, 1}`. -/
private lemma finset_fin_two_cases (A : Finset (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · right; right; right
    ext t; fin_cases t <;> simp [h0, h1]
  · right; left
    ext t; fin_cases t <;> simp [h0, h1]
  · right; right; left
    ext t; fin_cases t <;> simp [h0, h1]
  · left
    ext t; fin_cases t <;> simp [h0, h1]

/-- The subsets of `Fin 1` are `∅` and `{0}`. -/
private lemma finset_fin_one_cases (A : Finset (Fin 1)) : A = ∅ ∨ A = {0} := by
  by_cases h0 : (0 : Fin 1) ∈ A
  · right
    ext t; fin_cases t; simp [h0]
  · left
    ext t; fin_cases t; simp [h0]

end IndexChecks

section CodingChecks

variable {T E S : Type*} {d : ℕ∞}

/-- The coded value of the empty array is `f 0` applied to its single entry. -/
theorem codedArray_empty [LinearOrder T] (f : CodingFamily E S) (x : SetIndex T d → E) :
    f.codedArray x SetIndex.empty = f 0 (fun _ => x SetIndex.empty) := by
  unfold CodingFamily.codedArray
  rw [toTupleIndex_empty]
  apply congrArg (f 0)
  funext A
  have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i _ => i.elim0)
  rw [hA]
  simp [arrayHat, SetIndex.empty]

/-- The coded value of the singleton `{i}` is `f 1` applied to `(x_∅, x_i)`. -/
theorem codedArray_single [LinearOrder T] (f : CodingFamily E S) (x : SetIndex T (2 : ℕ) → E) (i : T) :
    f.codedArray x (SetIndex.single i) =
      f 1 fun A => if A = ∅ then x SetIndex.empty else x (SetIndex.single i) := by
  unfold CodingFamily.codedArray
  rw [toTupleIndex_single]
  apply congrArg (f 1)
  funext A
  rcases finset_fin_one_cases A with rfl | rfl
  · simp [arrayHat, SetIndex.empty]
  · simp only [arrayHat, SetIndex.single]
    apply congrArg x
    apply Subtype.ext
    change Finset.map (⟨fun _ : Fin 1 => i, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ T) {0} = {i}
    have hemb : (⟨fun _ : Fin 1 => i, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ T) 0 = i := rfl
    rw [Finset.map_singleton, hemb]

/-- The coded array `x ↦ f.codedArray x J` is measurable when `f` is. -/
theorem measurable_codedArray [LinearOrder T] [MeasurableSpace E] [MeasurableSpace S]
    {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) (J : SetIndex T d) :
    Measurable fun (x : SetIndex T d → E) => f.codedArray x J := by
  exact (hf J.toTupleIndex.length).comp (measurable_arrayHat J.toTupleIndex)

/-- The coded array commutes with the order embeddings of the index sets. -/
theorem codedArray_map {T T' E S : Type*} {d : ℕ∞} [LinearOrder T] [LinearOrder T'] (f : CodingFamily E S) (p : T ↪o T')
    (x : SetIndex T' d → E) (J : SetIndex T d) :
    f.codedArray (fun K ↦ x (K.map p.toEmbedding)) J = f.codedArray x (J.map p.toEmbedding) := by
  unfold CodingFamily.codedArray
  rw [SetIndex.toTupleIndex_map, arrayHat_map]
  rfl

end CodingChecks

section ChecksSets

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {T : Type*} {S : Type v} [MeasurableSpace S] {d : ℕ∞}

omit [MeasurableSpace S] in
/-- Check of `CodingFamily.codedArray`: for `i < j` its value at `{i, j}` is
`f (x_∅, x_i, x_j, x_{ij})`, with the smaller index in the first position. -/
theorem codedArray_pair [LinearOrder T] {E : Type*} (f : CodingFamily E S) (x : SetIndex T (2 : ℕ) → E) {i j : T} (hij : i < j) :
    f.codedArray x (SetIndex.pair i j) = f 2 fun A =>
      if A = ∅ then x SetIndex.empty else if A = {0} then x (SetIndex.single i) else if A = {1} then x (SetIndex.single j)
        else x (SetIndex.pair i j) := by
  unfold CodingFamily.codedArray
  rw [toTupleIndex_pair_of_lt hij]
  apply congrArg (f 2)
  funext A
  have hemb0 : (⟨![i, j], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩ : Fin 2 ↪ T) 0 = i := rfl
  have hemb1 : (⟨![i, j], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩ : Fin 2 ↪ T) 1 = j := rfl
  rcases finset_fin_two_cases A with rfl | rfl | rfl | rfl
  · simp [arrayHat, SetIndex.empty]
  · rw [ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ ∅), ite_eq_left rfl]
    simp only [arrayHat, SetIndex.single]
    apply congrArg x
    apply Subtype.ext
    have hmap : Finset.map (⟨![i, j], by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩ : Fin 2 ↪ T) {0} = {i} := by
      rw [Finset.map_singleton, hemb0]
    exact hmap
  · rw [ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ ∅),
      ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ {0}), ite_eq_left rfl]
    simp only [arrayHat, SetIndex.single]
    apply congrArg x
    apply Subtype.ext
    have hmap : Finset.map (⟨![i, j], by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩ : Fin 2 ↪ T) {1} = {j} := by
      rw [Finset.map_singleton, hemb1]
    exact hmap
  · rw [ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ ∅),
      ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ {0}),
      ite_eq_right (by decide : ({0, 1} : Finset (Fin 2)) ≠ {1})]
    simp only [arrayHat, SetIndex.pair]
    apply congrArg x
    apply Subtype.ext
    have hmap : Finset.map (⟨![i, j], by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne.symm]⟩ : Fin 2 ↪ T) {0, 1} = {i, j} := by
      rw [show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
        Finset.map_insert, Finset.map_singleton, hemb0, hemb1]
    exact hmap

/-- Check of `HasUniformCodingOnSets`: an array with values in a Borel space is representable iff on
an extension of the probability space there are a coding function `f` and a U-array `ξ` with
`X_J = f (ξ̂_J)` almost surely, for every `J`. -/
theorem hasUniformCodingOnSets_iff_exists_extension [IsProbabilityMeasure P] [LinearOrder T] [Countable T] [StandardBorelSpace S]
    {X : SetIndex T d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    HasUniformCodingOnSets X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex T d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K => ξ K ω) J := by
  classical
  have hAe : AEMeasurable (fun ω J => X J ω) P := (measurable_pi_iff.mpr hX).aemeasurable
  constructor
  · intro h
    rw [HasUniformCodingOnSets] at h
    rcases h with ⟨_, f, hf, hmap⟩
    have hF : ∀ J : SetIndex T d, Measurable (fun x : SetIndex T d → I => f.codedArray x J) :=
      fun J => measurable_codedArray hf J
    have hiff := exists_extension_uniform_iff (ι := SetIndex T d) (κ := SetIndex T d) (P := P)
      (X := X) (F := fun J x => f.codedArray x J) hX hF
    obtain ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩ := hiff.mp hmap
    exact ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    rw [HasUniformCodingOnSets]
    refine ⟨hAe, f, hf, ?_⟩
    have hF : ∀ J : SetIndex T d, Measurable (fun x : SetIndex T d → I => f.codedArray x J) :=
      fun J => measurable_codedArray hf J
    have hiff := exists_extension_uniform_iff (ι := SetIndex T d) (κ := SetIndex T d) (P := P)
      (X := X) (F := fun J x => f.codedArray x J) hX hF
    exact hiff.mpr ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩

/-- Check of `IsContractableOnSetsPair`: for two arrays on the same index set, it says that the
array of the pairs `(X_J, Y_J)` is contractable. -/
theorem isContractableOnSetsPair_iff_prodMk [Preorder T] {S' : Type*} [MeasurableSpace S'] {X : SetIndex T d → Ω → S} {Y : SetIndex T d → Ω → S'} :
    IsContractableOnSetsPair X Y P ↔ IsContractableOnSets (fun J ω => (X J ω, Y J ω)) P := by
  unfold IsContractableOnSetsPair IsContractableOnSets IsInvariantInLaw
  simp only [Set.forall_mem_range]
  constructor
  · intro h n p q
    let e := MeasurableEquiv.arrowProdEquivProdArrow S S' (SetIndex (Fin n) d)
    have hcomp := (h n p q).comp e.symm.measurable
    convert hcomp using 1
    · funext ω J
      rfl
    · funext ω J
      rfl
  · intro h n p q
    let e := MeasurableEquiv.arrowProdEquivProdArrow S S' (SetIndex (Fin n) d)
    have hcomp := (h n p q).comp e.measurable
    convert hcomp using 1
    · funext ω
      rfl
    · funext ω
      rfl

end ChecksSets

end Internal.Exchangeability
end Kallenberg
