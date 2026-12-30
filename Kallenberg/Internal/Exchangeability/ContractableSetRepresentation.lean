/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.FiniteSetArrayCoding
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.ContractableArrayRecursion
public import Kallenberg.Internal.Exchangeability.ArrayCodingExtension
public import Kallenberg.Internal.Exchangeability.SliceIndexSets
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Representation

/-! # Auxiliary results: Every contractable array on finite sets is representable

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ContractableArrays`.

* `exists_measurable_inverse_randomization`: the uniform variable of a given randomization is a
  function of the data and of a new uniform variable.
* `isUniformFamily_uncurry`: a uniform family of codes of uniform families gives one uniform family.
* `hasUniformCodingOnSets_succ`: the induction step, from the sets of at most `d` indices to those
  of at most `d + 1` indices.
* `hasUniformCodingOnSets_of_isContractableOnSets`: every contractable array on finite sets is
  representable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Two lemmas on uniform variables -/

section Uniform

/-- Let `x = F (y, u)` with `u` uniform and independent of `y`. There is a measurable function `g`
such that, for `v` uniform and independent of `(x, y)`, the variable `g (x, y, v)` is uniform and
independent of `y`, and `x = F (y, g (x, y, v))` almost surely. The statement is on the law of
`((x, y), v)`. Compare `exists_measurable_coding_pair`, where the function `F` is not given. -/
theorem exists_measurable_inverse_randomization {S T : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {F : T × I → S} (hF : Measurable F) :
    ∃ g : S × T × I → I, Measurable g ∧
      (((ν.prod (volume : Measure I)).map fun p ↦ (F p, p.1)).prod (volume : Measure I)).map
          (fun q : (S × T) × I ↦ (q.1.2, g (q.1.1, q.1.2, q.2))) = ν.prod (volume : Measure I) ∧
        ∀ᵐ q ∂((ν.prod (volume : Measure I)).map fun p ↦ (F p, p.1)).prod (volume : Measure I),
          q.1.1 = F (q.1.2, g (q.1.1, q.1.2, q.2)) := by
  let R : Measure (T × I) := ν.prod volume
  let G : T × I → S × T := fun p ↦ (F p, p.1)
  have hG : Measurable G := hF.prodMk measurable_fst
  have hR : IsProbabilityMeasure (R.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  obtain ⟨g₀, hg₀, hg₀κ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib Prod.snd G R)
  have hg : Measurable (Function.uncurry g₀) := hg₀
  have h2 : ((R.map G).prod (volume : Measure I)).map (fun q ↦ (q.1, Function.uncurry g₀ q)) = R.map fun p ↦ (G p, p.2) :=
    (Kallenberg.Internal.Conditioning.map_prod_comp_randomization hg hg₀κ).trans
      (compProd_map_condDistrib hG.aemeasurable measurable_snd.aemeasurable)
  have hG' : Measurable fun q : (S × T) × I ↦ (q.1, Function.uncurry g₀ q) := measurable_fst.prodMk hg
  have hGs : Measurable fun p : T × I ↦ (G p, p.2) := hG.prodMk measurable_snd
  refine ⟨fun z ↦ g₀ (z.1, z.2.1) z.2.2, hg.comp (by fun_prop : Measurable fun z : S × T × I ↦ ((z.1, z.2.1), z.2.2)), ?_, ?_⟩
  · have hv : Measurable fun z : (S × T) × I ↦ (z.1.2, z.2) := by fun_prop
    have h3 := congrArg (Measure.map fun z : (S × T) × I ↦ (z.1.2, z.2)) h2
    rw [Measure.map_map hv hG', Measure.map_map hv hGs] at h3
    exact h3.trans Measure.map_id
  · have hA : MeasurableSet {z : (S × T) × I | z.1.1 = F (z.1.2, z.2)} :=
      measurableSet_eq_fun (by fun_prop) (hF.comp (by fun_prop))
    have h3 : ∀ᵐ z ∂R.map fun p ↦ (G p, p.2), z.1.1 = F (z.1.2, z.2) :=
      (ae_map_iff hGs.aemeasurable hA).2 (ae_of_all _ fun p ↦ rfl)
    rw [← h2, ae_map_iff hG'.aemeasurable hA] at h3
    exact h3

/-- If `c` sends Lebesgue measure to the law of a uniform family indexed by `κ`, and if `ζ` is a
uniform family indexed by `ι`, then the variables `c (ζ i) j` form a uniform family indexed by
`ι × κ`. -/
theorem isUniformFamily_uncurry {Ω ι κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : ι → Ω → I} (hζ : IsUniformFamily ζ P)
    {c : I → κ → I} (hc : Measurable c)
    (hcl : (volume : Measure I).map c = Measure.infinitePi fun _ : κ ↦ (volume : Measure I)) :
    IsUniformFamily (fun (p : ι × κ) ω ↦ c (ζ p.1 ω) p.2) P := by
  have hm (i : ι) (j : κ) : Measurable fun ω ↦ c (ζ i ω) j := (measurable_pi_apply j).comp (hc.comp (hζ.measurable i))
  have hi (i : ι) : IsUniformFamily (fun j ω ↦ c (ζ i ω) j) P := by
    refine (isUniformFamily_iff_hasLaw_infinitePi (hm i)).2 ?_
    exact (⟨hc.aemeasurable, hcl⟩ : HasLaw c _ volume).comp (hζ.hasLaw i)
  exact ⟨fun p ↦ hm p.1 p.2, fun p ↦ (hi p.1).hasLaw p.2,
    iIndepFun_uncurry' (X := fun i j ω ↦ c (ζ i ω) j) hm (hζ.iIndepFun.comp (fun _ ↦ c) fun _ ↦ hc) fun i ↦ (hi i).iIndepFun⟩

end Uniform

/-! ### The index sets of the slices -/

section Slices

variable {d : ℕ}

/-- The set `J + n + 1`. -/
private def shiftIndex (n : ℕ) (J : SetIndex ℕ d) : SetIndex ℕ d := J.map (addRightEmbedding (n + 1))

private lemma card_consShift (n : ℕ) (J : Finset ℕ) : (consShift n J).card = J.card + 1 := by
  rw [consShift, Finset.card_insert_of_notMem, Finset.card_map]
  simp only [Finset.mem_map, addRightEmbedding_apply, not_exists, not_and]
  intro j _ h
  omega

/-- The set `{n} ∪ (J + n + 1)`. -/
private def consIndex (n : ℕ) (J : SetIndex ℕ d) : SetIndex ℕ (d + 1 : ℕ) :=
  ⟨consShift n J.1, by
    rw [card_consShift]
    exact Nat.cast_le.2 (Nat.succ_le_succ (Nat.cast_le.1 J.2))⟩

/-- A set of at most `d` elements as a set of at most `d + 1` elements. -/
private def liftIndex (J : SetIndex ℕ d) : SetIndex ℕ (d + 1 : ℕ) := ⟨J.1, J.2.trans (Nat.cast_le.2 d.le_succ)⟩

/-- The array `y`, completed by `0` on the sets of `d + 1` elements. -/
private def extendZero {T : Type*} (y : SetIndex T d → I) (K : SetIndex T (d + 1 : ℕ)) : I :=
  if h : (K.1.card : ℕ∞) ≤ d then y ⟨K.1, h⟩ else 0

private lemma extendZero_of_le {T : Type*} (y : SetIndex T d → I) (K : SetIndex T (d + 1 : ℕ)) (h : (K.1.card : ℕ∞) ≤ d) :
    extendZero y K = y ⟨K.1, h⟩ := dite_eq_left h

private lemma extendZero_of_not_le {T : Type*} (y : SetIndex T d → I) (K : SetIndex T (d + 1 : ℕ)) (h : ¬ (K.1.card : ℕ∞) ≤ d) :
    extendZero y K = 0 := dite_eq_right h

private lemma extendZero_map{T T' : Type*} (y : SetIndex T' d → I) (p : T ↪ T') (K : SetIndex T (d + 1 : ℕ)) :
    extendZero (fun J ↦ y (J.map p)) K = extendZero y (K.map p) := by
  have h1 : (K.map p).1.card = K.1.card := Finset.card_map p
  by_cases h : (K.1.card : ℕ∞) ≤ d
  · have h' : ((K.map p).1.card : ℕ∞) ≤ d := by rwa [h1]
    simp only [extendZero, h, h', dite_true]
    rfl
  · have h' : ¬ ((K.map p).1.card : ℕ∞) ≤ d := by rwa [h1]
    simp only [extendZero, h, h', dite_false]

private lemma measurable_extendZero {T : Type*} (K : SetIndex T (d + 1 : ℕ)) : Measurable fun y : SetIndex T d → I ↦ extendZero y K := by
  by_cases h : (K.1.card : ℕ∞) ≤ d
  · simp only [extendZero, h, dite_true]
    exact measurable_pi_apply _
  · simp only [extendZero, h, dite_false]
    exact measurable_const

private lemma extendZero_liftIndex (y : SetIndex ℕ d → I) (J : SetIndex ℕ d) : extendZero y (liftIndex J) = y J := dite_eq_left J.2

/-- The entries of `y` used by the slice with the smallest element `n`: the pair of the entries at
`J + n + 1` and at `{n} ∪ (J + n + 1)`. -/
private def sliceInput (n : ℕ) (y : SetIndex ℕ d → I) (J : SetIndex ℕ d) : I × I := (y (shiftIndex n J), extendZero y (consIndex n J))

private lemma measurable_sliceInput (n : ℕ) : Measurable (sliceInput (d := d) n) :=
  measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).prodMk (measurable_extendZero _)

/-- The increasing map that sends `0` to `n` and `j + 1` to `q j + n + 1`. -/
private def consEmb (n : ℕ) (q : ℕ ↪o ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun j ↦ Nat.casesOn j n fun j ↦ q j + (n + 1)) (strictMono_nat_of_lt_succ fun j ↦ by
    cases j with
    | zero => exact Nat.lt_of_lt_of_le n.lt_succ_self (Nat.le_add_left _ _)
    | succ j => exact Nat.add_lt_add_right (q.strictMono j.lt_succ_self) _)

private lemma map_shift_consEmb (n : ℕ) (q : ℕ ↪o ℕ) (J : Finset ℕ) :
    (J.map (addRightEmbedding (0 + 1))).map (consEmb n q).toEmbedding = (J.map q.toEmbedding).map (addRightEmbedding (n + 1)) := by
  rw [Finset.map_map, Finset.map_map]
  congr 1

private lemma shiftIndex_map (n : ℕ) (q : ℕ ↪o ℕ) (J : SetIndex ℕ d) :
    (shiftIndex 0 J).map (consEmb n q).toEmbedding = shiftIndex n (J.map q.toEmbedding) :=
  Subtype.ext (map_shift_consEmb n q J.1)

private lemma consIndex_map (n : ℕ) (q : ℕ ↪o ℕ) (J : SetIndex ℕ d) :
    (consIndex 0 J).map (consEmb n q).toEmbedding = consIndex n (J.map q.toEmbedding) := by
  refine Subtype.ext ?_
  change (insert 0 (J.1.map (addRightEmbedding (0 + 1)))).map _ = insert n _
  rw [Finset.map_insert, map_shift_consEmb]
  rfl

private lemma sliceInput_map (n : ℕ) (q : ℕ ↪o ℕ) (y : SetIndex ℕ d → I) (J : SetIndex ℕ d) :
    sliceInput 0 (fun L ↦ y (L.map (consEmb n q).toEmbedding)) J = sliceInput n y (J.map q.toEmbedding) := by
  simp only [sliceInput, extendZero_map, shiftIndex_map, consIndex_map]

/-- Every set of indices is empty or is `{n} ∪ (J + n + 1)`. -/
private lemma eq_empty_or_exists_consIndex (K : SetIndex ℕ (d + 1 : ℕ)) :
    ∃ o : Option (ℕ × SetIndex ℕ d), o.elim (K = .empty) fun t ↦ K = consIndex t.1 t.2 := by
  rcases K.1.eq_empty_or_nonempty with h | h
  · exact ⟨none, Subtype.ext h⟩
  · obtain ⟨⟨n, J⟩, hJ, -⟩ := (existsUnique_eq_consShift_iff_nonempty K.1).2 h
    have hc : (J.card : ℕ∞) ≤ d := by
      have h1 := Nat.cast_le.1 K.2
      rw [hJ, card_consShift] at h1
      exact Nat.cast_le.2 (Nat.le_of_succ_le_succ h1)
    exact ⟨some (n, ⟨J, hc⟩), Subtype.ext hJ⟩

private lemma consIndex_injective : Function.Injective fun t : ℕ × SetIndex ℕ d ↦ consIndex t.1 t.2 := by
  rintro ⟨n, J⟩ ⟨n', J'⟩ h
  have h1 : consShift n J.1 = consShift n' J'.1 := congrArg Subtype.val h
  obtain ⟨t, -, ht⟩ := (existsUnique_eq_consShift_iff_nonempty (consShift n J.1)).2 ⟨n, Finset.mem_insert_self _ _⟩
  have h2 := (ht (n, J.1) rfl).trans (ht (n', J'.1) h1).symm
  have h3 : n = n' := congrArg Prod.fst h2
  have h4 : J.1 = J'.1 := congrArg Prod.snd h2
  exact Prod.ext h3 (Subtype.ext h4)

end Slices

/-! ### The coding function of the whole array -/

section Coding

variable {S : Type*} {d : ℕ}

/-- The coding function built from the function `φ` for the empty set and from the coding function
`f` of the slices. The map `c` splits a variable in two. -/
private def codingSucc (d : ℕ) (φ : I → S) (f : CodingFamily ((I × I) × I) S) (c : I → Bool → I) : CodingFamily I S
  | 0, x => φ (c (x ∅) false)
  | k + 1, x => f k fun A ↦
      ((c (x (A.map (Fin.succEmb k))) false,
        if ((A.card + 1 : ℕ) : ℕ∞) ≤ d then c (x (insert 0 (A.map (Fin.succEmb k)))) false else 0),
        c (x (insert 0 (A.map (Fin.succEmb k)))) true)

private lemma measurable_codingSucc [MeasurableSpace S] {φ : I → S} (hφ : Measurable φ) {f : CodingFamily ((I × I) × I) S}
    (hf : ∀ n, Measurable (f n)) {c : I → Bool → I} (hc : Measurable c) : ∀ n, Measurable (codingSucc d φ f c n)
  | 0 => hφ.comp ((measurable_pi_apply false).comp (hc.comp (measurable_pi_apply ∅)))
  | k + 1 => by
    have h (b : Bool) (B : Finset (Fin (k + 1))) : Measurable fun x : Finset (Fin (k + 1)) → I ↦ c (x B) b :=
      (measurable_pi_apply b).comp (hc.comp (measurable_pi_apply B))
    refine (hf k).comp (measurable_pi_iff.2 fun A ↦ ((h _ _).prodMk ?_).prodMk (h _ _))
    by_cases hA : ((A.card + 1 : ℕ) : ℕ∞) ≤ d
    · simp only [hA, ite_true]
      exact h _ _
    · simp only [hA, ite_false]
      exact measurable_const

/-- The increasing enumeration of `{n} ∪ (J + n + 1)`. -/
private def consTuple (n : ℕ) (J : SetIndex ℕ d) : Fin (J.1.card + 1) ↪o ℕ :=
  OrderEmbedding.ofStrictMono (Fin.cons n fun i ↦ J.1.orderEmbOfFin rfl i + (n + 1)) (by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    rw [Fin.cons_succ]
    rcases i with ⟨_ | i, hi⟩
    · exact Nat.lt_of_lt_of_le n.lt_succ_self (Nat.le_add_left _ _)
    · refine Nat.add_lt_add_right ((J.1.orderEmbOfFin rfl).strictMono (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi⟩) ?_) (n + 1)
      exact Fin.mk_lt_mk.2 i.lt_succ_self)

private lemma toTupleIndex_consIndex (n : ℕ) (J : SetIndex ℕ d) :
    (consIndex n J).toTupleIndex = ⟨J.1.card + 1, Nat.cast_le.2 (Nat.succ_le_succ (Nat.cast_le.1 J.2)), (consTuple n J).toEmbedding⟩ := by
  have hc : (consIndex n J).1.card = J.1.card + 1 := card_consShift n J.1
  have hord : consTuple n J = (consIndex n J).1.orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique' hc fun x ↦ ?_
    change _ ∈ insert n (J.1.map (addRightEmbedding (n + 1)))
    refine Fin.cases ?_ (fun i ↦ ?_) x
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem (addRightEmbedding (n + 1)) (Finset.orderEmbOfFin_mem J.1 rfl i))
  refine TupleIndex.ext hc fun a ↦ ?_
  change ((consIndex n J).1.orderEmbOfFin rfl) a = consTuple n J (Fin.cast hc a)
  rw [hord]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (i := a) (j := Fin.cast hc a)).2 rfl

/-- The subset of `J` given by the set `A` of its positions. -/
private def subIndex (J : SetIndex ℕ d) (A : Finset (Fin J.1.card)) : SetIndex ℕ d :=
  ⟨A.map (J.1.orderEmbOfFin rfl).toEmbedding, by
    rw [Finset.card_map]
    exact Nat.cast_le.2 ((Finset.card_le_univ A).trans ((Fintype.card_fin _).le.trans (Nat.cast_le.1 J.2)))⟩

private lemma map_succ_consTuple (n : ℕ) (J : SetIndex ℕ d) (A : Finset (Fin J.1.card)) :
    (A.map (Fin.succEmb _)).map (consTuple n J).toEmbedding =
      (A.map (J.1.orderEmbOfFin rfl).toEmbedding).map (addRightEmbedding (n + 1)) := by
  rw [Finset.map_map, Finset.map_map]
  congr 1

private lemma codedArray_codingSucc_consIndex (φ : I → S) (f : CodingFamily ((I × I) × I) S) (c : I → Bool → I)
    (x : SetIndex ℕ (d + 1 : ℕ) → I) (n : ℕ) (J : SetIndex ℕ d) :
    (codingSucc d φ f c).codedArray x (consIndex n J) =
      f.codedArray (fun L ↦ (sliceInput n (fun M ↦ c (x (liftIndex M)) false) L, c (x (consIndex n L)) true)) J := by
  unfold CodingFamily.codedArray
  rw [toTupleIndex_consIndex]
  change f J.1.card _ = f J.1.card _
  refine congrArg (f J.1.card) (funext fun A ↦ ?_)
  have h1 : arrayHat x ⟨J.1.card + 1, Nat.cast_le.2 (Nat.succ_le_succ (Nat.cast_le.1 J.2)), (consTuple n J).toEmbedding⟩
      (insert 0 (A.map (Fin.succEmb _))) =
      x (consIndex n (subIndex J A)) := by
    refine congrArg x (Subtype.ext ?_)
    change (insert 0 (A.map (Fin.succEmb _))).map (consTuple n J).toEmbedding = insert n _
    rw [Finset.map_insert, map_succ_consTuple]
    rfl
  have h2 : arrayHat x ⟨J.1.card + 1, Nat.cast_le.2 (Nat.succ_le_succ (Nat.cast_le.1 J.2)), (consTuple n J).toEmbedding⟩
      (A.map (Fin.succEmb _)) =
      x (liftIndex (shiftIndex n (subIndex J A))) :=
    congrArg x (Subtype.ext (map_succ_consTuple n J A))
  rw [h1, h2]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  have hc : (consShift n (A.map (J.1.orderEmbOfFin rfl).toEmbedding)).card = A.card + 1 := by rw [card_consShift, Finset.card_map]
  by_cases hA : ((A.card + 1 : ℕ) : ℕ∞) ≤ d
  · have hA' : ((consShift n (A.map (J.1.orderEmbOfFin rfl).toEmbedding)).card : ℕ∞) ≤ d := by rwa [hc]
    simp only [hA, ite_true]
    exact (extendZero_of_le (fun M ↦ c (x (liftIndex M)) false) (consIndex n (subIndex J A)) hA').symm
  · have hA' : ¬ ((consShift n (A.map (J.1.orderEmbOfFin rfl).toEmbedding)).card : ℕ∞) ≤ d := by rwa [hc]
    simp only [hA, ite_false]
    exact (extendZero_of_not_le (fun M ↦ c (x (liftIndex M)) false) (consIndex n (subIndex J A)) hA').symm

private lemma codedArray_codingSucc_empty (φ : I → S) (f : CodingFamily ((I × I) × I) S) (c : I → Bool → I)
    (x : SetIndex ℕ (d + 1 : ℕ) → I) : (codingSucc d φ f c).codedArray x .empty = φ (c (x (liftIndex .empty)) false) := by
  rw [CodingFamily.codedArray, toTupleIndex_empty]
  exact congrArg (fun K ↦ φ (c (x K) false)) (Subtype.ext (Finset.map_empty _))

end Coding

/-! ### The entries of the U-array used by one slice -/

section SliceFields

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

private lemma comap_sliceInput_le (η : SetIndex ℕ d → Ω → I) (n : ℕ) (J : SetIndex ℕ d) :
    MeasurableSpace.comap (fun ω ↦ sliceInput n (fun K ↦ η K ω) J) inferInstance ≤
      ⨆ K ∈ {K : SetIndex ℕ d | K = shiftIndex n J ∨ K.1 = consShift n J.1}, MeasurableSpace.comap (η K) inferInstance := by
  have h (K : SetIndex ℕ d) (hK : K = shiftIndex n J ∨ K.1 = consShift n J.1) :
      MeasurableSpace.comap (η K) inferInstance ≤
        ⨆ K ∈ {K : SetIndex ℕ d | K = shiftIndex n J ∨ K.1 = consShift n J.1}, MeasurableSpace.comap (η K) inferInstance :=
    le_iSup₂_of_le (f := fun K (_ : K ∈ {K : SetIndex ℕ d | K = shiftIndex n J ∨ K.1 = consShift n J.1}) ↦
      MeasurableSpace.comap (η K) inferInstance) K hK le_rfl
  refine (MeasurableSpace.comap_prodMk (fun ω ↦ η (shiftIndex n J) ω) fun ω ↦ extendZero (fun K ↦ η K ω) (consIndex n J)).le.trans
    (sup_le (h _ (Or.inl rfl)) ?_)
  by_cases hc : ((consIndex n J).1.card : ℕ∞) ≤ d
  · simp only [extendZero_of_le _ _ hc]
    exact h ⟨(consIndex n J).1, hc⟩ (Or.inr rfl)
  · simp only [extendZero_of_not_le _ _ hc]
    exact measurable_const.comap_le

/-- The pairs of entries used by one slice are independent. -/
private lemma iIndepFun_sliceInput {η : SetIndex ℕ d → Ω → I} (hη : IsUniformFamily η P) (n : ℕ) :
    iIndepFun (fun J ω ↦ sliceInput n (fun K ↦ η K ω) J) P := by
  have hP : IsProbabilityMeasure P := hη.iIndepFun.isProbabilityMeasure
  have hn (J : SetIndex ℕ d) : n ∉ (shiftIndex n J).1 := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
    rw [addRightEmbedding_apply] at hj
    omega
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (iIndep.biSup_of_pairwiseDisjoint hη.iIndepFun.iIndep (fun K ↦ (hη.measurable K).comap_le)
    (fun J : SetIndex ℕ d ↦ {K : SetIndex ℕ d | K = shiftIndex n J ∨ K.1 = consShift n J.1}) fun J J' hJ ↦ ?_)
    fun J ↦ comap_sliceInput_le η n J
  refine Set.disjoint_left.2 fun K hK hK' ↦ hJ (Subtype.ext ?_)
  rcases hK with hK | hK <;> rcases hK' with hK' | hK'
  · exact Finset.map_injective _ (congrArg Subtype.val (hK.symm.trans hK'))
  · exact (hn J (by rw [← hK, hK']; exact Finset.mem_insert_self _ _)).elim
  · exact (hn J' (by rw [← hK', hK]; exact Finset.mem_insert_self _ _)).elim
  · exact consShift_injective n (hK.symm.trans hK')

/-- The entries of the U-array on the sets of integers `k ≥ n` are entries of the input of the
slice. -/
private lemma iSup_comap_le_comap_sliceInput (η : SetIndex ℕ d → Ω → I) (n : ℕ) :
    (⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance) ≤
      MeasurableSpace.comap (fun ω ↦ sliceInput n (fun K ↦ η K ω)) inferInstance := by
  refine iSup₂_le fun K hK ↦ ?_
  have hy (J : SetIndex ℕ d) : Measurable[MeasurableSpace.comap (fun ω ↦ sliceInput n (fun K ↦ η K ω)) inferInstance]
      fun ω ↦ sliceInput n (fun K ↦ η K ω) J :=
    (measurable_pi_apply J).comp (comap_measurable fun ω ↦ sliceInput n (fun K ↦ η K ω))
  by_cases hn : n ∈ K.1
  · obtain ⟨J, hJ⟩ := (exists_eq_consShift_iff K.1 n).2 ⟨hn, hK⟩
    have hc : K.1.card = J.card + 1 := by rw [hJ, card_consShift]
    have hJd : (J.card : ℕ∞) ≤ d := Nat.cast_le.2 ((Nat.le_succ _).trans (hc.symm.le.trans (Nat.cast_le.1 K.2)))
    have h1 : η K = Prod.snd ∘ fun ω ↦ sliceInput n (fun K ↦ η K ω) ⟨J, hJd⟩ := by
      funext ω
      have h2 : ((consIndex n (⟨J, hJd⟩ : SetIndex ℕ d)).1.card : ℕ∞) ≤ d := by
        change ((consShift n J).card : ℕ∞) ≤ d
        rw [← hJ]
        exact K.2
      refine Eq.trans ?_ (extendZero_of_le (fun K ↦ η K ω) (consIndex n ⟨J, hJd⟩) h2).symm
      exact congrArg (fun K ↦ η K ω) (Subtype.ext hJ)
    rw [h1]
    exact (measurable_snd.comp (hy _)).comap_le
  · obtain ⟨J, hJ⟩ := exists_map_addRightEmbedding_eq (K := K.1) (n := n) fun k hk ↦
      lt_of_le_of_ne (hK k hk) fun h ↦ hn (h ▸ hk)
    have hJd : (J.card : ℕ∞) ≤ d := by
      rw [← Finset.card_map (addRightEmbedding (n + 1)), hJ]
      exact K.2
    have h1 : η K = Prod.fst ∘ fun ω ↦ sliceInput n (fun K ↦ η K ω) ⟨J, hJd⟩ := by
      funext ω
      exact congrArg (fun K ↦ η K ω) (Subtype.ext hJ.symm)
    rw [h1]
    exact (measurable_fst.comp (hy _)).comap_le

/-- The input of the slice is made of entries of the U-array on sets of integers `k ≥ n`. -/
private lemma comap_sliceInput_le_iSup (η : SetIndex ℕ d → Ω → I) (n : ℕ) :
    MeasurableSpace.comap (fun ω ↦ sliceInput n (fun K ↦ η K ω)) inferInstance ≤
      ⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance := by
  refine (MeasurableSpace.comap_process_pi fun J ω ↦ sliceInput n (fun K ↦ η K ω) J).le.trans (iSup_le fun J ↦ ?_)
  refine (comap_sliceInput_le η n J).trans (iSup₂_le fun K hK ↦ ?_)
  refine le_iSup₂_of_le (f := fun (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j) ↦ MeasurableSpace.comap (η K) inferInstance) K ?_ le_rfl
  rcases hK with rfl | hK
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    rw [addRightEmbedding_apply]
    omega
  · intro j hj
    rw [hK] at hj
    exact (isLeast_consShift n J.1).2 (Finset.mem_coe.2 hj)

end SliceFields

/-! ### The coding of all the slices -/

section Step

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  [StandardBorelSpace S] {d : ℕ}

/-- Step for [kallenberg2021], Theorem 28.1 (ii): the simultaneous coding of the slices, on a space
that carries a uniform sequence `ϑ` independent of the array `X` and of the U-array `η`. The
function `F` codes the slice with the smallest element `0`. -/
private theorem exists_coding_slices {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} {η : SetIndex ℕ d → Ω → I} {ϑ : ℕ → Ω → I}
    (hX : ∀ K, Measurable (X K)) (hη : IsUniformFamily η P) (hϑ : IsUniformFamily ϑ P)
    (hind : IndepFun (fun ω n ↦ ϑ n ω) (fun ω ↦ (fun K ↦ X K ω, fun K ↦ η K ω)) P)
    {F : (SetIndex ℕ d → I × I) × I → SetIndex ℕ d → S} (hF : Measurable F) {ν : Measure (SetIndex ℕ d → I × I)} [IsProbabilityMeasure ν]
    (hlaw : ∀ n, P.map (fun ω ↦ (fun J ↦ X (consIndex n J) ω, sliceInput n (fun K ↦ η K ω))) =
      (ν.prod (volume : Measure I)).map fun p ↦ (F p, p.1))
    (hci : ∀ n : ℕ, CondIndepField
      (⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance)
      (⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (X K) inferInstance)
      ((⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (X K) inferInstance) ⊔
        ⨆ K : SetIndex ℕ d, MeasurableSpace.comap (η K) inferInstance) P) :
    ∃ ζ : ℕ → Ω → I, IsUniformFamily ζ P ∧ IndepFun (fun ω K ↦ η K ω) (fun ω n ↦ ζ n ω) P ∧
      ∀ n, ∀ᵐ ω ∂P, (fun J ↦ X (consIndex n J) ω) = F (sliceInput n (fun K ↦ η K ω), ζ n ω) := by
  obtain ⟨g, hg, hgl, hgae⟩ := exists_measurable_inverse_randomization (ν := ν) hF
  let x (n : ℕ) (ω : Ω) : SetIndex ℕ d → S := fun J ↦ X (consIndex n J) ω
  let y (n : ℕ) (ω : Ω) : SetIndex ℕ d → I × I := sliceInput n (fun K ↦ η K ω)
  have hηm : Measurable fun ω K ↦ η K ω := measurable_pi_iff.2 hη.measurable
  have hx (n) : Measurable (x n) := measurable_pi_iff.2 fun J ↦ hX _
  have hy (n) : Measurable (y n) := (measurable_sliceInput n).comp hηm
  have hW (n) : Measurable fun ω ↦ ((x n ω, y n ω), ϑ n ω) := ((hx n).prodMk (hy n)).prodMk (hϑ.measurable n)
  have hWlaw (n) : P.map (fun ω ↦ ((x n ω, y n ω), ϑ n ω)) =
      ((ν.prod (volume : Measure I)).map fun p ↦ (F p, p.1)).prod (volume : Measure I) := by
    have h1 : IndepFun (fun ω ↦ (x n ω, y n ω)) (ϑ n) P :=
      (hind.comp (φ := fun t : ℕ → I ↦ t n)
        (ψ := fun z : (SetIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦ (fun J ↦ z.1 (consIndex n J), sliceInput n z.2))
        (measurable_pi_apply n) ((measurable_pi_iff.2 fun J ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          ((measurable_sliceInput n).comp measurable_snd))).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map ((hx n).prodMk (hy n)).aemeasurable (hϑ.measurable n).aemeasurable).1 h1,
      (hϑ.hasLaw n).map_eq]
    exact congrArg (fun μ : Measure _ ↦ μ.prod (volume : Measure I)) (hlaw n)
  let ζ (n : ℕ) (ω : Ω) : I := g (x n ω, y n ω, ϑ n ω)
  have hζ (n) : Measurable (ζ n) := hg.comp ((hx n).prodMk ((hy n).prodMk (hϑ.measurable n)))
  have hyζ (n) : P.map (fun ω ↦ (y n ω, ζ n ω)) = ν.prod (volume : Measure I) := by
    have hG : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → I × I)) × I ↦ (q.1.2, g (q.1.1, q.1.2, q.2)) := by fun_prop
    rw [← hgl, ← hWlaw n, Measure.map_map hG (hW n)]
    rfl
  have hζl (n) : P.map (ζ n) = volume := by
    have h1 := congrArg (Measure.map Prod.snd) (hyζ n)
    rw [Measure.map_map measurable_snd ((hy n).prodMk (hζ n)), measurePreserving_snd.map_eq] at h1
    exact h1
  have hyl (n) : P.map (y n) = ν := by
    have h1 := congrArg (Measure.map Prod.fst) (hyζ n)
    rw [Measure.map_map measurable_fst ((hy n).prodMk (hζ n)), measurePreserving_fst.map_eq] at h1
    exact h1
  have hyζi (n) : IndepFun (y n) (ζ n) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hy n).aemeasurable (hζ n).aemeasurable, hyζ, hyl, hζl]
  have hB := isUniformFamily_and_indep_of_condIndepField (P := P) (ϑ := ϑ) (ζ := ζ)
    (𝓚 := ⨆ K : SetIndex ℕ d, MeasurableSpace.comap (η K) inferInstance)
    (𝓤 := fun n ↦ ⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance)
    (𝓐 := fun n ↦ ⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (X K) inferInstance)
    (iSup_le fun K ↦ (hη.measurable K).comap_le)
    (fun n ↦ iSup₂_le fun K _ ↦ le_iSup (fun K ↦ MeasurableSpace.comap (η K) inferInstance) K)
    (fun n ↦ iSup₂_le fun K _ ↦ (hX K).comap_le) ?_ hϑ ?_ ?_ (fun n ↦ ⟨(hζ n).aemeasurable, hζl n⟩) ?_
  · refine ⟨ζ, hB.1, ?_, fun n ↦ ?_⟩
    · rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi η, MeasurableSpace.comap_process_pi ζ]
      exact hB.2.symm
    · have h1 := hgae
      rw [← hWlaw n] at h1
      exact ae_of_ae_map (hW n).aemeasurable h1
  · intro n
    refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl (sup_le_sup_right ?_ _) (hci n)
    refine iSup₂_le fun i hi ↦ iSup₂_le fun K hK ↦ ?_
    exact le_iSup₂_of_le (f := fun (K : SetIndex ℕ (d + 1 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n) ↦
      MeasurableSpace.comap (X K) inferInstance) K (fun h ↦ hi (hK.unique h)) le_rfl
  · have h1 := (IndepFun_iff_Indep _ _ _).1 hind
    have h2 : MeasurableSpace.comap (fun ω ↦ (fun K ↦ X K ω, fun K ↦ η K ω)) Prod.instMeasurableSpace = _ :=
      MeasurableSpace.comap_prodMk (fun ω K ↦ X K ω) (fun ω K ↦ η K ω)
    rw [h2, MeasurableSpace.comap_process_pi ϑ, MeasurableSpace.comap_process_pi X, MeasurableSpace.comap_process_pi η] at h1
    refine indep_of_indep_of_le_right h1 (sup_le le_sup_right (le_trans ?_ le_sup_left))
    exact iSup_le fun n ↦ iSup₂_le fun K _ ↦ le_iSup (fun K ↦ MeasurableSpace.comap (X K) inferInstance) K
  · intro n
    refine hg.comp (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · refine measurable_iff_comap_le.2 ((MeasurableSpace.comap_process_pi fun J ω ↦ x n ω J).le.trans (iSup_le fun J ↦ ?_))
      refine le_trans ?_ (le_sup_left.trans le_sup_left)
      exact le_iSup₂_of_le (f := fun (K : SetIndex ℕ (d + 1 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n) ↦
        MeasurableSpace.comap (X K) inferInstance) (consIndex n J) (isLeast_consShift n J.1) le_rfl
    · exact measurable_iff_comap_le.2 ((comap_sliceInput_le_iSup η n).trans (le_sup_right.trans le_sup_left))
    · exact (comap_measurable (ϑ n)).mono le_sup_right le_rfl
  · intro n
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 (hyζi n)).symm (iSup_comap_le_comap_sliceInput η n)

omit [StandardBorelSpace S] in
/-- The slices of a contractable pair have the same law, and are contractable: the law of the slice
with the smallest element `n`, along an increasing map `q`, depends neither on `n` nor on `q`. -/
private theorem identDistrib_slice {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} {η : SetIndex ℕ d → Ω → I}
    (hcon : IsContractableOnSetsPair X η P) (n : ℕ) (q : ℕ ↪o ℕ) :
    IdentDistrib (fun ω ↦ (fun J ↦ X (consIndex n (J.map q.toEmbedding)) ω, fun J ↦ sliceInput n (fun K ↦ η K ω) (J.map q.toEmbedding)))
      (fun ω ↦ (fun J ↦ X (consIndex 0 J) ω, sliceInput 0 (fun K ↦ η K ω))) P P := by
  let Z (K : SetIndex ℕ (d + 1 : ℕ)) (ω : Ω) : S × I := (X K ω, extendZero (fun J ↦ η J ω) K)
  have hZ : IsContractableOnSets Z P := by
    rintro k _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    have hu : Measurable fun (z : (SetIndex (Fin k) (d + 1 : ℕ) → S) × (SetIndex (Fin k) d → I)) (K : SetIndex (Fin k) (d + 1 : ℕ)) ↦
        (z.1 K, extendZero z.2 K) :=
      measurable_pi_iff.2 fun K ↦ ((measurable_pi_apply K).comp measurable_fst).prodMk ((measurable_extendZero K).comp measurable_snd)
    have h := (hcon k p p').comp hu
    simp only [Function.comp_def] at h
    have h1 (r : Fin k ↪o ℕ) (ω : Ω) (K : SetIndex (Fin k) (d + 1 : ℕ)) :
        extendZero (fun J : SetIndex (Fin k) d ↦ η (J.map r.toEmbedding) ω) K = extendZero (fun J ↦ η J ω) (K.map r.toEmbedding) :=
      extendZero_map (fun J ↦ η J ω) r.toEmbedding K
    simp only [h1] at h
    exact h
  have h := isContractableOnSets_iff_forall_orderEmbedding.1 hZ (consEmb n q)
  have hu : Measurable fun z : SetIndex ℕ (d + 1 : ℕ) → S × I ↦
      ((fun J : SetIndex ℕ d ↦ (z (consIndex 0 J)).1), sliceInput 0 fun J : SetIndex ℕ d ↦ (z (liftIndex J)).2) :=
    (measurable_pi_iff.2 fun J ↦ measurable_fst.comp (measurable_pi_apply _)).prodMk
      ((measurable_sliceInput 0).comp (measurable_pi_iff.2 fun J ↦ measurable_snd.comp (measurable_pi_apply _)))
  have h1 := h.comp hu
  have h2 (ω : Ω) (J : SetIndex ℕ d) : (Z ((liftIndex J).map (consEmb n q).toEmbedding) ω).2 = η (J.map (consEmb n q).toEmbedding) ω :=
    extendZero_liftIndex (fun K ↦ η K ω) (J.map (consEmb n q).toEmbedding)
  have h3 (ω : Ω) (J : SetIndex ℕ d) : (Z (liftIndex J) ω).2 = η J ω := extendZero_liftIndex (fun K ↦ η K ω) J
  have h4 (ω : Ω) : sliceInput 0 (fun K ↦ η (K.map (consEmb n q).toEmbedding) ω) =
      fun J ↦ sliceInput n (fun K ↦ η K ω) (J.map q.toEmbedding) := funext fun J ↦ sliceInput_map n q (fun K ↦ η K ω) J
  simp only [Function.comp_def, h2, h3, h4, consIndex_map] at h1
  exact h1

/-- Step for [kallenberg2021], Theorem 28.1 (ii): the law of the slice with the smallest element `0`
and of its input, given by a coding function `f` and by one uniform variable, which `c` turns into a
U-array. -/
private theorem exists_coding_slice_zero
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ K, Measurable (X K)) {η : SetIndex ℕ d → Ω → I} (hη : IsUniformFamily η P)
    (hcon : IsContractableOnSetsPair X η P) {c : I → SetIndex ℕ d → I} (hc : Measurable c)
    (hcl : (volume : Measure I).map c = Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) :
    ∃ f : CodingFamily ((I × I) × I) S, (∀ n, Measurable (f n)) ∧
      P.map (fun ω ↦ (fun J ↦ X (consIndex 0 J) ω, sliceInput 0 (fun K ↦ η K ω))) =
        ((P.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)).prod (volume : Measure I)).map
          fun p ↦ (fun J ↦ f.codedArray (fun K ↦ (p.1 K, c p.2 K)) J, p.1) := by
  have hηm : Measurable fun ω K ↦ η K ω := measurable_pi_iff.2 hη.measurable
  have hy : Measurable fun ω ↦ sliceInput 0 (fun K ↦ η K ω) := (measurable_sliceInput 0).comp hηm
  have hyJ (J : SetIndex ℕ d) : Measurable fun ω ↦ sliceInput 0 (fun K ↦ η K ω) J := (measurable_pi_apply J).comp hy
  have hx : Measurable fun ω (J : SetIndex ℕ d) ↦ X (consIndex 0 J) ω := measurable_pi_iff.2 fun J ↦ hX _
  have hcon₀ : IsContractableOnSets (fun (J : SetIndex ℕ d) ω ↦ (X (consIndex 0 J) ω, sliceInput 0 (fun K ↦ η K ω) J)) P := by
    refine isContractableOnSets_iff_forall_orderEmbedding.2 fun q ↦ ?_
    have hu : Measurable fun (z : (SetIndex ℕ d → S) × (SetIndex ℕ d → I × I)) (J : SetIndex ℕ d) ↦ (z.1 J, z.2 J) :=
      measurable_pi_iff.2 fun J ↦ ((measurable_pi_apply J).comp measurable_fst).prodMk ((measurable_pi_apply J).comp measurable_snd)
    exact (identDistrib_slice hcon 0 q).comp hu
  obtain ⟨Ω', m', P', π, f, ζ, hP', hπ, -, hf, hζ, hind, hae⟩ :=
    exists_extension_coding_of_iIndepFun hrep (fun J ↦ hX (consIndex 0 J)) hyJ hcon₀ (iIndepFun_sliceInput hη 0)
  refine ⟨f, hf, ?_⟩
  let G : (SetIndex ℕ d → I × I) × (SetIndex ℕ d → I) → (SetIndex ℕ d → S) × (SetIndex ℕ d → I × I) :=
    fun p ↦ (fun J ↦ f.codedArray (fun K ↦ (p.1 K, p.2 K)) J, p.1)
  have hG : Measurable G := by
    refine (measurable_pi_iff.2 fun J ↦ (measurable_codedArray hf J).comp (measurable_pi_iff.2 fun K ↦ ?_)).prodMk measurable_fst
    exact ((measurable_pi_apply K).comp measurable_fst).prodMk ((measurable_pi_apply K).comp measurable_snd)
  have hζm : Measurable fun ω K ↦ ζ K ω := measurable_pi_iff.2 hζ.measurable
  have hyπ : Measurable fun ω ↦ sliceInput 0 (fun K ↦ η K (π ω)) := hy.comp hπ.measurable
  have hpair : P'.map (fun ω ↦ (sliceInput 0 (fun K ↦ η K (π ω)), fun K ↦ ζ K ω)) =
      (P.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)).prod (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) := by
    have h1 : IndepFun (fun ω ↦ sliceInput 0 (fun K ↦ η K (π ω))) (fun ω K ↦ ζ K ω) P' := hind.symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hyπ.aemeasurable hζm.aemeasurable).1 h1,
      ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ).map_eq, ← hπ.map_eq, Measure.map_map hy hπ.measurable]
    rfl
  have hyP : IsProbabilityMeasure (P.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have hprod : (P.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)).prod (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) =
      ((P.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)).prod (volume : Measure I)).map (Prod.map id c) := by
    rw [← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id, hcl]
  have hae' : ∀ᵐ ω ∂P', ∀ J, X (consIndex 0 J) (π ω) = f.codedArray (fun K ↦ (sliceInput 0 (fun K ↦ η K (π ω)) K, ζ K ω)) J :=
    ae_all_iff.2 hae
  calc P.map (fun ω ↦ (fun J ↦ X (consIndex 0 J) ω, sliceInput 0 (fun K ↦ η K ω)))
      = P'.map (fun ω ↦ (fun J ↦ X (consIndex 0 J) (π ω), sliceInput 0 (fun K ↦ η K (π ω)))) := by
        rw [← hπ.map_eq, Measure.map_map (hx.prodMk hy) hπ.measurable]
        rfl
    _ = P'.map (G ∘ fun ω ↦ (sliceInput 0 (fun K ↦ η K (π ω)), fun K ↦ ζ K ω)) := by
        refine Measure.map_congr ?_
        filter_upwards [hae'] with ω hω
        exact Prod.ext (funext hω) rfl
    _ = _ := by
        rw [← Measure.map_map hG (hyπ.prodMk hζm), hpair, hprod, Measure.map_map hG (measurable_id.prodMap hc)]
        rfl

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- Step for [kallenberg2021], Theorem 28.1 (ii): the codings of the slices form one coding of the
whole array. The statement is on the law of the array. -/
private theorem hasUniformCodingOnSets_of_slices {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ K, Measurable (X K)) {η : SetIndex ℕ d → Ω → I}
    (hη : IsUniformFamily η P) {ζ : ℕ → Ω → I} (hζ : IsUniformFamily ζ P) (hind : IndepFun (fun ω K ↦ η K ω) (fun ω n ↦ ζ n ω) P)
    {φ : I → S} (hφ : Measurable φ) (hempty : ∀ ω, X .empty ω = φ (η .empty ω))
    {f : CodingFamily ((I × I) × I) S} (hf : ∀ n, Measurable (f n)) {c : I → SetIndex ℕ d → I} (hc : Measurable c)
    (hcl : (volume : Measure I).map c = Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I))
    (hae : ∀ n, ∀ᵐ ω ∂P, (fun J ↦ X (consIndex n J) ω) =
      fun J ↦ f.codedArray (fun K ↦ (sliceInput n (fun L ↦ η L ω) K, c (ζ n ω) K)) J) :
    HasUniformCodingOnSets X P := by
  obtain ⟨b, hb, hbl⟩ := (Measure.infinitePi fun _ : Bool ↦ (volume : Measure I)).exists_measurable_map_eq
  choose e he using fun K : SetIndex ℕ (d + 1 : ℕ) ↦ eq_empty_or_exists_consIndex K
  refine ⟨(measurable_pi_iff.2 hX).aemeasurable, codingSucc d φ f b, measurable_codingSucc hφ hf hb, ?_⟩
  let R : Measure (SetIndex ℕ (d + 1 : ℕ) → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  -- the array as a function of one U-array
  let G (y : SetIndex ℕ d ⊕ ℕ × SetIndex ℕ d → I) (K : SetIndex ℕ (d + 1 : ℕ)) : S :=
    (e K).elim (φ (y (.inl .empty))) fun t ↦ f.codedArray (fun L ↦ (sliceInput t.1 (fun M ↦ y (.inl M)) L, y (.inr (t.1, L)))) t.2
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun K ↦ ?_
    simp only [G]
    rcases e K with _ | t
    · exact hφ.comp (measurable_pi_apply _)
    · refine (measurable_codedArray hf t.2).comp (measurable_pi_iff.2 fun L ↦ Measurable.prodMk ?_ (measurable_pi_apply _))
      have hl : Measurable fun (y : SetIndex ℕ d ⊕ ℕ × SetIndex ℕ d → I) (M : SetIndex ℕ d) ↦ y (.inl M) :=
        measurable_pi_iff.2 fun M ↦ measurable_pi_apply (Sum.inl M)
      exact (measurable_pi_apply L).comp ((measurable_sliceInput t.1).comp hl)
  -- the U-array of the given space
  let Y : SetIndex ℕ d ⊕ ℕ × SetIndex ℕ d → Ω → I := Sum.elim η fun p ω ↦ c (ζ p.1 ω) p.2
  have hY : IsUniformFamily Y P := by
    refine isUniformFamily_sumElim hη (isUniformFamily_uncurry hζ hc hcl) ?_
    exact hind.comp (φ := id) (ψ := fun (z : ℕ → I) (p : ℕ × SetIndex ℕ d) ↦ c (z p.1) p.2) measurable_id
      (measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp (hc.comp (measurable_pi_apply p.1)))
  -- the U-array made of the canonical one
  let τ : SetIndex ℕ d ⊕ ℕ × SetIndex ℕ d → SetIndex ℕ (d + 1 : ℕ) × Bool := Sum.elim (fun J ↦ (liftIndex J, false)) fun t ↦ (consIndex t.1 t.2, true)
  have hτ : Function.Injective τ := by
    rintro (J | t) (J' | t') h
    · have h1 : liftIndex J = liftIndex J' := congrArg Prod.fst h
      have h2 : J.1 = J'.1 := congrArg (fun K : SetIndex ℕ (d + 1 : ℕ) ↦ K.1) h1
      exact congrArg Sum.inl (Subtype.ext h2)
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
    · exact absurd (congrArg Prod.snd h).symm Bool.false_ne_true
    · have h1 : consIndex t.1 t.2 = consIndex t'.1 t'.2 := congrArg Prod.fst h
      exact congrArg Sum.inr (consIndex_injective h1)
  have hcan : IsUniformFamily (fun K (x : SetIndex ℕ (d + 1 : ℕ) → I) ↦ x K) R :=
    (isUniformFamily_iff_hasLaw_infinitePi fun K ↦ measurable_pi_apply K).2 ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hY' : IsUniformFamily (fun s (x : SetIndex ℕ (d + 1 : ℕ) → I) ↦ b (x (τ s).1) (τ s).2) R :=
    isUniformFamily_comp_of_injective (isUniformFamily_uncurry hcan hb hbl) hτ
  have h1 : ∀ᵐ ω ∂P, (fun K ↦ X K ω) = G fun s ↦ Y s ω := by
    filter_upwards [ae_all_iff.2 hae] with ω hω
    funext K
    have hK := he K
    simp only [G]
    rcases h : e K with _ | t
    · rw [h] at hK
      have hK' : K = .empty := hK
      rw [hK']
      exact hempty ω
    · rw [h] at hK
      have hK' : K = consIndex t.1 t.2 := hK
      rw [hK']
      exact congrFun (hω t.1) t.2
  have h2 (x : SetIndex ℕ (d + 1 : ℕ) → I) : (G fun s ↦ b (x (τ s).1) (τ s).2) = fun K ↦ (codingSucc d φ f b).codedArray x K := by
    funext K
    have hK := he K
    simp only [G]
    rcases h : e K with _ | t
    · rw [h] at hK
      have hK' : K = .empty := hK
      rw [hK', codedArray_codingSucc_empty]
      rfl
    · rw [h] at hK
      have hK' : K = consIndex t.1 t.2 := hK
      rw [hK', codedArray_codingSucc_consIndex]
      rfl
  have h3 := ((identDistrib_of_isUniformFamily hY hY').comp hG).map_eq
  simp only [Function.comp_def, h2] at h3
  exact (Measure.map_congr h1).trans h3

/-- Induction step for [kallenberg2021], Theorem 28.1 (ii): if all the contractable arrays on `ℕ̃^d`
with values in `[0, 1]` are representable, then so are all the contractable arrays on `ℕ̃^(d+1)`
with values in a Borel space. -/
theorem hasUniformCodingOnSets_succ
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    HasUniformCodingOnSets X P := by
  obtain ⟨Ω₁, m₁, P₁, π₁, η, hP₁, hπ₁, -, hη, hpc, ⟨φ, hφ, hempty⟩, hci⟩ :=
    exists_extension_condIndepField_isLeast_of_forall_hasUniformCodingOnSets hrep hX hcon
  obtain ⟨c, hc, hcl⟩ := (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)).exists_measurable_map_eq
  have hX₁ (K) : Measurable fun ω ↦ X K (π₁ ω) := (hX K).comp hπ₁.measurable
  have hηm : Measurable fun ω K ↦ η K ω := measurable_pi_iff.2 hη.measurable
  obtain ⟨f, hf, hlaw₀⟩ := exists_coding_slice_zero hrep hX₁ hη hpc hc hcl
  -- the extension by a uniform sequence
  let R : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  have hfst : MeasurePreserving (Prod.fst : Ω₁ × (ℕ → I) → Ω₁) (P₁.prod R) P₁ := measurePreserving_fst
  have hη₂ : IsUniformFamily (fun K (ω : Ω₁ × (ℕ → I)) ↦ η K ω.1) (P₁.prod R) := by
    refine (isUniformFamily_iff_hasLaw_infinitePi fun K ↦ (hη.measurable K).comp measurable_fst).2 ?_
    exact ((isUniformFamily_iff_hasLaw_infinitePi hη.measurable).1 hη).comp hfst.hasLaw
  have hϑ : IsUniformFamily (fun n (ω : Ω₁ × (ℕ → I)) ↦ ω.2 n) (P₁.prod R) :=
    (isUniformFamily_iff_hasLaw_infinitePi fun n ↦ (measurable_pi_apply n).comp measurable_snd).2
      (measurePreserving_snd (μ := P₁) (ν := R)).hasLaw
  have hpair : Measurable fun ω ↦ (fun K ↦ X K (π₁ ω), fun K ↦ η K ω) := (measurable_pi_iff.2 hX₁).prodMk hηm
  let F : (SetIndex ℕ d → I × I) × I → SetIndex ℕ d → S := fun p J ↦ f.codedArray (fun K ↦ (p.1 K, c p.2 K)) J
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun J ↦ (measurable_codedArray hf J).comp (measurable_pi_iff.2 fun K ↦ ?_)
    exact ((measurable_pi_apply K).comp measurable_fst).prodMk ((measurable_pi_apply K).comp (hc.comp measurable_snd))
  have hνP : IsProbabilityMeasure (P₁.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω)) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_sliceInput 0).comp hηm).aemeasurable).2 inferInstance
  obtain ⟨ζ, hζ, hind, hae⟩ := exists_coding_slices (P := P₁.prod R) (X := fun K (ω : Ω₁ × (ℕ → I)) ↦ X K (π₁ ω.1))
    (η := fun K ω ↦ η K ω.1) (ϑ := fun n ω ↦ ω.2 n) (fun K ↦ (hX₁ K).comp measurable_fst) hη₂ hϑ (indepFun_prod hpair measurable_id).symm
    (F := F) hF (ν := P₁.map fun ω ↦ sliceInput 0 (fun K ↦ η K ω))
    (fun n ↦ by
      have hm : Measurable fun ω ↦ (fun J ↦ X (consIndex n J) (π₁ ω), sliceInput n (fun K ↦ η K ω)) :=
        (measurable_pi_iff.2 fun J ↦ hX₁ _).prodMk ((measurable_sliceInput n).comp hηm)
      have h1 := (identDistrib_slice hpc n (RelEmbedding.refl _)).map_eq
      have h2 (J : SetIndex ℕ d) : J.map (RelEmbedding.refl (· ≤ · : ℕ → ℕ → Prop)).toEmbedding = J := SetIndex.map_refl J
      simp only [h2] at h1
      refine Eq.trans ?_ (h1.trans hlaw₀)
      exact (Measure.map_map hm measurable_fst).symm.trans (congrArg (Measure.map _) hfst.map_eq))
    (fun n ↦ by
      have h1 := condIndepField_comap_of_measurePreserving hfst (iSup₂_le fun K _ ↦ (hη.measurable K).comap_le)
        (iSup₂_le fun K _ ↦ (hX₁ K).comap_le)
        (sup_le (iSup₂_le fun K _ ↦ (hX₁ K).comap_le) (iSup_le fun K ↦ (hη.measurable K).comap_le)) (hci n)
      simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] at h1
      exact h1)
  obtain ⟨-, f', hf', hmap⟩ := hasUniformCodingOnSets_of_slices (P := P₁.prod R) (X := fun K (ω : Ω₁ × (ℕ → I)) ↦ X K (π₁ ω.1))
    (fun K ↦ (hX₁ K).comp measurable_fst) hη₂ hζ hind hφ (fun ω ↦ hempty ω.1) hf hc hcl hae
  refine ⟨(measurable_pi_iff.2 hX).aemeasurable, f', hf', Eq.trans ?_ hmap⟩
  have hπ := hπ₁.comp hfst
  rw [← hπ.map_eq, Measure.map_map (measurable_pi_iff.2 hX) hπ.measurable]
  rfl

end Step

/-! ### The theorem -/

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ}

/-- Step for [kallenberg2021], Theorem 28.1 (ii), the case `d = 0`: an array with one entry is
representable. -/
private theorem hasUniformCodingOnSets_zero {X : SetIndex ℕ (0 : ℕ) → Ω → S} (hX : ∀ J, Measurable (X J)) : HasUniformCodingOnSets X P := by
  have hJ (J : SetIndex ℕ (0 : ℕ)) : J = .empty := Subtype.ext (Finset.card_eq_zero.1 (Nat.le_zero.1 (Nat.cast_le.1 J.2)))
  have : IsProbabilityMeasure (P.map (X .empty)) := (Measure.isProbabilityMeasure_map_iff (hX .empty).aemeasurable).2 inferInstance
  have : Nonempty S := (nonempty_of_isProbabilityMeasure P).map (X .empty)
  obtain ⟨g, hg, hgX⟩ := (P.map (X .empty)).exists_measurable_map_eq
  have hc : Measurable fun (s : S) (_ : SetIndex ℕ (0 : ℕ)) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  have h1 : (fun ω J ↦ X J ω) = (fun (s : S) (_ : SetIndex ℕ (0 : ℕ)) ↦ s) ∘ X .empty := by
    funext ω J
    rw [hJ J]
    rfl
  let f : CodingFamily I S := fun _ u ↦ g (u ∅)
  have h2 : (fun (x : SetIndex ℕ (0 : ℕ) → I) (J : SetIndex ℕ (0 : ℕ)) ↦ f.codedArray x J) =
      ((fun (s : S) (_ : SetIndex ℕ (0 : ℕ)) ↦ s) ∘ g) ∘ fun x ↦ x .empty := by
    funext x J
    exact congrArg (fun J ↦ g (x J)) (Subtype.ext (Finset.map_empty _))
  refine ⟨(measurable_pi_iff.2 hX).aemeasurable, f, fun _ ↦ hg.comp (measurable_pi_apply _), ?_⟩
  rw [h1, h2, ← Measure.map_map hc (hX .empty), ← hgX, ← Measure.map_map (hc.comp hg) (measurable_pi_apply SetIndex.empty),
    Measure.infinitePi_map_eval, Measure.map_map hc hg]

/-- The hypothesis "all contractable arrays are representable" of [kallenberg2021], Lemmas 28.13 and
28.16, holds for every `d`: this is [kallenberg2021], Theorem 28.1 (ii), for the law of the array.
-/
theorem hasUniformCodingOnSets_of_isContractableOnSets {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    HasUniformCodingOnSets X P := by
  have hrep (d : ℕ) : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q →
        HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q := by
    induction d with
    | zero => exact fun Q _ _ ↦ hasUniformCodingOnSets_zero fun J ↦ measurable_pi_apply J
    | succ d ih => exact fun Q _ hQ ↦ hasUniformCodingOnSets_succ ih (fun J ↦ measurable_pi_apply J) hQ
  cases d with
  | zero => exact hasUniformCodingOnSets_zero hX
  | succ d => exact hasUniformCodingOnSets_succ (hrep d) hX hcon

end Main

end Kallenberg.Internal.Exchangeability
