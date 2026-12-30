/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Auxiliary results

The induction step: coding of the entries of lower order, with conditional independence.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayRecursion`.

The index set `ℕ` is split into two copies: the array is seen as an array `Z` on `ℕ ⊕ ℕ`, whose
restriction to the first copy has the law of the original array. All the entries of `Z` whose
indices in the first copy are among those of `k` are coded in one variable `V_k` (`patternCode`).
The array `V` is on the sequences of at most `d` indices, so that it is representable by the
hypothesis of induction. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning Kallenberg.Internal.Markov
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg.Internal.Exchangeability

/-! ### Sequences of indices in two copies of `ℕ` -/

section Index

variable {T T' : Type*} {D : ℕ∞} {d : ℕ}

/-- A sequence obtained from a sequence `g` of at most `d` indices of the first copy does not have
`d + 1` components in this copy. -/
private lemma toSetIndex_map_sumMap_ne {K : Finset ℕ} (hK : K.card = d + 1) (g : TupleIndex ℕ d)
    (r : TupleIndex (Fin g.length ⊕ ℕ) (d + 1 : ℕ)) :
    (r.map (g.toEmbedding.sumMap (.refl ℕ))).toSetIndex.1 ≠ K.map .inl := by
  intro h
  have hsub : K ⊆ g.toSetIndex.1 := by
    intro i hi
    have hmem : (Sum.inl i : ℕ ⊕ ℕ) ∈ (r.map (g.toEmbedding.sumMap (.refl ℕ))).toSetIndex.1 := by
      rw [h]; exact Finset.mem_map_of_mem _ hi
    obtain ⟨a, ha⟩ := TupleIndex.mem_toSetIndex.1 hmem
    change Sum.map g.toEmbedding (Function.Embedding.refl ℕ) (r.toEmbedding a) = Sum.inl i at ha
    rcases hr : r.toEmbedding a with b | b
    · rw [hr] at ha
      exact TupleIndex.mem_toSetIndex.2 ⟨b, Sum.inl_injective ha⟩
    · rw [hr] at ha
      simp at ha
  have h1 := Finset.card_le_card hsub
  have h2 : g.length ≤ d := Nat.cast_le.1 g.length_le
  rw [TupleIndex.card_toSetIndex, hK] at h1
  omega

/-- The injection of `ℕ ⊕ ℕ` that fixes the elements of `K` in the first copy, and sends all the
other elements to the second copy. -/
private def pushOut (K : Finset ℕ) : ℕ ⊕ ℕ ↪ ℕ ⊕ ℕ where
  toFun := Sum.elim (fun i ↦ if i ∈ K then Sum.inl i else Sum.inr (2 * i)) fun i ↦ Sum.inr (2 * i + 1)
  inj' := by
    rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl] at h
      split_ifs at h <;> simp_all
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      have := Sum.inr_injective h
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      have := Sum.inr_injective h
      omega
    · simp only [Sum.elim_inr] at h
      have := Sum.inr_injective h
      congr 1
      omega

private lemma pushOut_eq_inl {K : Finset ℕ} {x : ℕ ⊕ ℕ} {i : ℕ} (h : pushOut K x = Sum.inl i) : x = Sum.inl i ∧ i ∈ K := by
  rcases x with a | a
  · change (if a ∈ K then Sum.inl a else Sum.inr (2 * a)) = (Sum.inl i : ℕ ⊕ ℕ) at h
    split_ifs at h with ha
    · obtain rfl := Sum.inl_injective h
      exact ⟨rfl, ha⟩
  · cases h

/-- `pushOut K` fixes the sequences of elements of `K`. -/
private lemma map_inl_map_pushOut {K : Finset ℕ} {h : TupleIndex ℕ D} (hh : h.toSetIndex.1 = K) :
    (h.map .inl).map (pushOut K) = h.map .inl := by
  refine congrArg (TupleIndex.mk h.length h.length_le) (Function.Embedding.ext fun a ↦ ?_)
  have ha : h.toEmbedding a ∈ K := hh ▸ TupleIndex.mem_toSetIndex.2 ⟨a, rfl⟩
  exact ite_eq_left ha

/-- If the set of the components of `h` is not the set `K` of `d + 1` elements of the first copy,
the image of `h` under `pushOut K` has at most `d` components in the first copy, all in `K`. -/
private lemma exists_map_sumMap_eq_map_pushOut {K : Finset ℕ} (hK : K.card = d + 1) {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ)}
    (hh : h.toSetIndex.1 ≠ K.map .inl) :
    ∃ g : TupleIndex ℕ d, g.toSetIndex.1 ⊆ K ∧
      ∃ r : TupleIndex (Fin g.length ⊕ ℕ) (d + 1 : ℕ), r.map (g.toEmbedding.sumMap (.refl ℕ)) = h.map (pushOut K) := by
  classical
  let B : Finset ℕ := {i ∈ K | (Sum.inl i : ℕ ⊕ ℕ) ∈ h.toSetIndex.1}
  have hBK : B ⊆ K := Finset.filter_subset _ _
  have hB : B.card ≤ d := by
    by_contra hlt
    have hBeq : B = K := Finset.eq_of_subset_of_card_le hBK (by omega)
    have hsub : K.map .inl ⊆ h.toSetIndex.1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      rw [← hBeq] at hi
      exact (Finset.mem_filter.1 hi).2
    refine hh (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have h2 : h.length ≤ d + 1 := Nat.cast_le.1 h.length_le
    rw [TupleIndex.card_toSetIndex, Finset.card_map, hK]
    exact h2
  let J : SetIndex ℕ d := ⟨B, Nat.cast_le.2 hB⟩
  have hJ : J.toTupleIndex.toSetIndex.1 = B := congrArg Subtype.val (toSetIndex_toTupleIndex J)
  refine ⟨J.toTupleIndex, hJ.trans_subset hBK, TupleIndex.exists_map_eq _ fun a ↦ ?_⟩
  change pushOut K (h.toEmbedding a) ∈ _
  rcases hx : pushOut K (h.toEmbedding a) with i | i
  · obtain ⟨h1, h2⟩ := pushOut_eq_inl hx
    have hi : i ∈ J.toTupleIndex.toSetIndex.1 := by
      rw [hJ]
      exact Finset.mem_filter.2 ⟨h2, TupleIndex.mem_toSetIndex.2 ⟨a, h1⟩⟩
    obtain ⟨b, hb⟩ := TupleIndex.mem_toSetIndex.1 hi
    exact ⟨Sum.inl b, congrArg Sum.inl hb⟩
  · exact ⟨Sum.inr i, rfl⟩

end Index

/-! ### The array of codes -/

section Code

variable {S : Type*} {d : ℕ}

/-- The code of all the entries of `z` whose indices in the first copy of `ℕ` are components of `k`.
-/
private def patternCode (j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I) (z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → S)
    (k : TupleIndex ℕ d) : I :=
  j k.length fun r ↦ z (r.map (k.toEmbedding.sumMap (.refl ℕ)))

/-- A permutation of the first copy acts in the same way on the array and on its codes. -/
private lemma patternCode_map (j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I) (z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → S)
    (p : Equiv.Perm ℕ) (k : TupleIndex ℕ d) :
    patternCode j (fun h ↦ z (h.map (p.sumCongr (.refl ℕ)).toEmbedding)) k = patternCode j z (k.map p.toEmbedding) := by
  refine congrArg (j k.length) (funext fun r ↦ congrArg z ?_)
  refine congrArg (TupleIndex.mk r.length r.length_le) (Function.Embedding.ext fun a ↦ ?_)
  change (p.sumCongr (.refl ℕ)) (Sum.map _ _ (r.toEmbedding a)) = Sum.map _ _ (r.toEmbedding a)
  rcases r.toEmbedding a with b | b <;> rfl

variable [MeasurableSpace S]

private lemma measurable_patternCode {j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I} (hj : ∀ m, Measurable (j m))
    (k : TupleIndex ℕ d) : Measurable fun z ↦ patternCode j z k :=
  (hj _).comp (.of_eval fun _ ↦ measurable_pi_apply _)

variable {Ω : Type*}

/-- The codes are functions of the entries other than those on `K`, if `K` has `d + 1` elements. -/
private lemma comap_patternCode_le {j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I} (hj : ∀ m, Measurable (j m))
    (Z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → Ω → S) {K : Finset ℕ} (hK : K.card = d + 1) :
    MeasurableSpace.comap (fun ω (g : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) g) inferInstance ≤
      MeasurableSpace.comap (fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z h ω)
        inferInstance :=
  MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z h ω)
    (h := fun z (g : TupleIndex ℕ d) ↦ j g.length fun r ↦ z ⟨_, toSetIndex_map_sumMap_ne hK g r⟩)
    (.of_eval fun _ ↦ (hj _).comp (.of_eval fun _ ↦ measurable_pi_apply _)) rfl

/-- The codes on the subsets of `K` are functions of the entries other than those on `K`, if `K` has
`d + 1` elements. -/
private lemma comap_patternCode_subtype_le {j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I} (hj : ∀ m, Measurable (j m))
    (Z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → Ω → S) {K : Finset ℕ} (hK : K.card = d + 1) :
    MeasurableSpace.comap (fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ patternCode j (fun h ↦ Z h ω) g) inferInstance ≤
      MeasurableSpace.comap (fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z h ω)
        inferInstance :=
  (MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω (g : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) g)
    (h := fun y (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ y g) (by fun_prop) rfl).trans (comap_patternCode_le hj Z hK)

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional independence for the array on two copies of `ℕ`: given the codes on the subsets
of `K`, the entries on `K` in the first copy are conditionally independent of all the other entries.
-/
private lemma condIndepField_patternCode [Nonempty S] {j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I}
    (hj : ∀ m, MeasurableEmbedding (j m)) {Z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → Ω → S} (hZ : ∀ h, Measurable (Z h))
    (hinv : ∀ φ : ℕ ⊕ ℕ ↪ ℕ ⊕ ℕ, IdentDistrib (fun ω h ↦ Z (h.map φ) ω) (fun ω h ↦ Z h ω) P P) {K : Finset ℕ} (hK : K.card = d + 1) :
    CondIndepField
      (MeasurableSpace.comap (fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ patternCode j (fun h ↦ Z h ω) g) inferInstance)
      (MeasurableSpace.comap (fun ω (h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K}) ↦ Z (h.1.map .inl) ω) inferInstance)
      (MeasurableSpace.comap (fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z h ω)
        inferInstance) P := by
  have hA : Measurable fun ω (h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K}) ↦ Z (h.1.map .inl) ω := .of_eval fun _ ↦ hZ _
  have hW : Measurable fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z h ω :=
    .of_eval fun _ ↦ hZ _
  have hE : Measurable fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z (h.1.map (pushOut K)) ω :=
    .of_eval fun _ ↦ hZ _
  -- the entries moved to the second copy are functions of the codes on the subsets of `K`
  have hEY : MeasurableSpace.comap
      (fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z (h.1.map (pushOut K)) ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ patternCode j (fun h ↦ Z h ω) g)
        inferInstance := by
    rw [MeasurableSpace.comap_process_pi fun (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z (h.1.map (pushOut K))]
    refine iSup_le fun h ↦ ?_
    obtain ⟨g, hg, r, hr⟩ := exists_map_sumMap_eq_map_pushOut hK h.2
    have heq : Z (h.1.map (pushOut K)) =
        fun ω ↦ (fun y : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K} → I ↦ (hj g.length).invFun (y ⟨g, hg⟩) r)
          (fun g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K} ↦ patternCode j (fun h ↦ Z h ω) g) := by
      funext ω
      simp only [patternCode]
      rw [(hj g.length).leftInverse_invFun, hr]
    rw [heq]
    exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ patternCode j (fun h ↦ Z h ω) g)
      (h := fun y : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K} → I ↦ (hj g.length).invFun (y ⟨g, hg⟩) r)
      ((measurable_pi_apply r).comp ((hj g.length).measurable_invFun.comp (measurable_pi_apply _))) rfl
  have hYW := comap_patternCode_subtype_le (fun m ↦ (hj m).measurable) Z hK
  have hid : IdentDistrib
      (fun ω ↦ (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K} ↦ Z (h.1.map .inl) ω,
        fun h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl} ↦ Z (h.1.map (pushOut K)) ω))
      (fun ω ↦ (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K} ↦ Z (h.1.map .inl) ω,
        fun h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl} ↦ Z h ω)) P P := by
    have h := (hinv (pushOut K)).comp (u := fun z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → S ↦
      (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K} ↦ z (h.1.map .inl),
        fun h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl} ↦ z h)) (by fun_prop)
    have hfix : ∀ h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K},
        (h.1.map .inl).map (pushOut K) = h.1.map .inl := fun h ↦ map_inl_map_pushOut h.2
    simpa only [Function.comp_def, hfix] using h
  have hc := condIndepField_comm.1 (Internal.Conditioning.condIndepField_of_identDistrib_of_comap_le hA hE hW hid (hEY.trans hYW))
  exact condIndepField_comm.1 (condIndepField_of_between hEY hYW le_rfl hW.comap_le hA.comap_le hc)

end Code

/-! ### The induction step -/

section Recursion

/-- The induction step for an array on two copies of `ℕ`: on some probability space there are a copy
`X'` of the restriction of `Z` to the first copy, a coding function `f` and a U-array `ξ` with the
properties of [kallenberg2021], Lemma 28.14. -/
private lemma exists_coding_of_two_copies {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v}
    [MeasurableSpace S] [Nonempty S] {d : ℕ}
    (hrep : ∀ Q : Measure (TupleIndex ℕ d → I), IsProbabilityMeasure Q →
      IsJointlyExchangeable (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q → HasUniformCoding (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q)
    {j : ∀ m : ℕ, (TupleIndex (Fin m ⊕ ℕ) (d + 1 : ℕ) → S) → I} (hj : ∀ m, MeasurableEmbedding (j m))
    {Z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → Ω → S} (hZ : ∀ h, Measurable (Z h))
    (hinv : ∀ φ : ℕ ⊕ ℕ ↪ ℕ ⊕ ℕ, IdentDistrib (fun ω h ↦ Z (h.map φ) ω) (fun ω h ↦ Z h ω) P P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X' : TupleIndex ℕ (d + 1 : ℕ) → Ω' → S) (f : CodingFamily I S)
      (ξ : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ (∀ k, Measurable (X' k)) ∧
        IdentDistrib (fun ω k ↦ X' k ω) (fun ω (k : TupleIndex ℕ (d + 1 : ℕ)) ↦ Z (k.map .inl) ω) P' P ∧
        (∀ n, Measurable (f n)) ∧ IsUniformFamily ξ P' ∧
        (∀ k : TupleIndex ℕ d, ∀ᵐ ω ∂P',
          X' (k.castLE (Nat.cast_le.2 d.le_succ)) ω = f k.length (arrayHat (fun J ↦ ξ J ω) k)) ∧
        (∀ p : Equiv.Perm ℕ,
          IdentDistrib (fun ω ↦ (fun k ↦ X' (k.map p.toEmbedding) ω, fun J ↦ ξ (J.map p.toEmbedding) ω))
            (fun ω ↦ (fun k ↦ X' k ω, fun J ↦ ξ J ω)) P' P') ∧
        ∀ K : Finset ℕ, K.card = d + 1 →
          CondIndepField (MeasurableSpace.comap (fun ω (J : {J : SetIndex ℕ d // J.1 ⊆ K}) ↦ ξ J ω) inferInstance)
            (MeasurableSpace.comap (fun ω (h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K}) ↦ X' h ω) inferInstance)
            (MeasurableSpace.comap (fun ω ↦ (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 ≠ K} ↦ X' h ω,
              fun J : SetIndex ℕ d ↦ ξ J ω)) inferInstance) P' := by
  classical
  have : Countable (TupleIndex ℕ d) := instCountableTupleIndex
  have hjm : ∀ m, Measurable (j m) := fun m ↦ (hj m).measurable
  have hcode : Measurable fun (z : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → S) (k : TupleIndex ℕ d) ↦ patternCode j z k :=
    .of_eval (measurable_patternCode hjm)
  have hZ' : Measurable fun ω h ↦ Z h ω := .of_eval hZ
  have hV : Measurable fun ω (k : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) k := hcode.comp hZ'
  -- the array of codes is jointly exchangeable, hence representable
  obtain ⟨-, f₀, hf₀, hlaw⟩ := hrep (P.map fun ω (k : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) k)
    ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance) <| by
      have hp : ∀ p : Equiv.Perm ℕ, Measurable fun (x : TupleIndex ℕ d → I) (k : TupleIndex ℕ d) ↦ x (k.map p.toEmbedding) :=
        fun p ↦ .of_eval fun k ↦ measurable_pi_apply _
      refine isJointlyExchangeable_iff_forall_perm.2 fun p ↦ ⟨(hp p).aemeasurable, by fun_prop, ?_⟩
      have h := ((hinv (p.sumCongr (.refl ℕ)).toEmbedding).comp hcode).map_eq
      rw [Measure.map_map (hp p) hV, Measure.map_map (by fun_prop) hV]
      have heq : (fun (x : TupleIndex ℕ d → I) (k : TupleIndex ℕ d) ↦ x (k.map p.toEmbedding)) ∘
          (fun ω (k : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) k) = fun ω (k : TupleIndex ℕ d) ↦
            patternCode j (fun h ↦ Z (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω) k :=
        funext₂ fun ω k ↦ (patternCode_map j (fun h ↦ Z h ω) p k).symm
      rw [heq]
      exact h
  let F : (SetIndex ℕ d → I) → TupleIndex ℕ d → I := fun x k ↦ f₀ k.length (arrayHat x k)
  have hF : Measurable F := .of_eval fun k ↦ (hf₀ _).comp (measurable_arrayHat k)
  have hVF : IdentDistrib (fun ω (k : TupleIndex ℕ d) ↦ patternCode j (fun h ↦ Z h ω) k) F P
      (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) :=
    ⟨hV.aemeasurable, hF.aemeasurable, by rw [← hlaw]; exact Measure.map_id.symm⟩
  obtain ⟨Ω', _, P', π, η, hP', hπ, -, hη, hpair, hci⟩ :=
    Internal.Conditioning.exists_extension_transfer hF measurable_id hV hZ' hVF
  -- the array `Z` on the extension
  let Z' : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → Ω' → S := fun h ω ↦ Z h (π ω)
  let V' : TupleIndex ℕ d → Ω' → I := fun k ω ↦ patternCode j (fun h ↦ Z' h ω) k
  let ξ : SetIndex ℕ d → Ω' → I := fun J ω ↦ η ω J
  have hZm : ∀ h, Measurable (Z' h) := fun h ↦ (hZ h).comp hπ.measurable
  have hVm : ∀ k, Measurable (V' k) := fun k ↦ ((measurable_pi_apply k).comp hV).comp hπ.measurable
  have hξm : ∀ J, Measurable (ξ J) := fun J ↦ (measurable_pi_apply J).comp hη
  have hinv' : ∀ φ : ℕ ⊕ ℕ ↪ ℕ ⊕ ℕ, IdentDistrib (fun ω h ↦ Z' (h.map φ) ω) (fun ω h ↦ Z' h ω) P' P' := by
    intro φ
    refine ⟨(Measurable.of_eval fun h ↦ hZm _).aemeasurable, (Measurable.of_eval hZm).aemeasurable, ?_⟩
    have h := (hinv φ).map_eq
    rw [← hπ.map_eq, Measure.map_map (.of_eval fun h ↦ hZ _) hπ.measurable, Measure.map_map hZ' hπ.measurable] at h
    exact h
  have hξ : IsUniformFamily ξ P' := by
    refine (isUniformFamily_iff_hasLaw_infinitePi hξm).2 ⟨hη.aemeasurable, ?_⟩
    exact (hpair.comp measurable_snd).map_eq.trans Measure.map_id
  have hVae : ∀ᵐ ω ∂P', ∀ k, V' k ω = F (fun J ↦ ξ J ω) k := by
    refine ae_all_iff.2 fun k ↦ ?_
    exact hpair.symm.ae_mem_snd (t := {q : (TupleIndex ℕ d → I) × (SetIndex ℕ d → I) | q.1 k = F q.2 k})
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (ae_of_all _ fun _ ↦ rfl)
  refine ⟨Ω', inferInstance, P', fun k ↦ Z' (k.map .inl),
    fun n u ↦ if h : n ≤ d then
      (hj n).invFun (f₀ n u) ⟨n, Nat.cast_le.2 (h.trans d.le_succ), .inl⟩ else Classical.arbitrary S,
    ξ, hP', fun k ↦ hZm _, ?_, fun n ↦ ?_, hξ, fun k ↦ ?_, fun p ↦ ?_, fun K hK ↦ ?_⟩
  · -- the law of `X'`
    have hm : Measurable fun ω (k : TupleIndex ℕ (d + 1 : ℕ)) ↦ Z (k.map .inl) ω := .of_eval fun k ↦ hZ _
    refine ⟨(hm.comp hπ.measurable).aemeasurable, hm.aemeasurable, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hm hπ.measurable]
    rfl
  · by_cases h : n ≤ d
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).comp ((hj n).measurable_invFun.comp (hf₀ n))
    · simp only [h, dite_false]
      exact measurable_const
  · -- decoding
    filter_upwards [hVae] with ω hω
    have hk : k.length ≤ d := Nat.cast_le.1 k.length_le
    simp only [hk, dite_true]
    have h1 : f₀ k.length (arrayHat (fun J ↦ ξ J ω) k) = V' k ω := (hω k).symm
    rw [h1]
    simp only [V', patternCode]
    rw [(hj k.length).leftInverse_invFun]
    rfl
  · -- exchangeability of the pair
    have hξp : IdentDistrib (fun ω J ↦ ξ (J.map p.toEmbedding) ω) (fun ω J ↦ ξ J ω) P' P' :=
      identDistrib_of_isUniformFamily (isUniformFamily_comp_of_injective hξ (SetIndex.permEquiv p).injective) hξ
    have hFp : ∀ (x : SetIndex ℕ d → I) k, F (fun J ↦ x (J.map p.toEmbedding)) k = F x (k.map p.toEmbedding) := fun x k ↦
      congrArg (f₀ k.length) (arrayHat_map p.toEmbedding x k)
    have hyz : IdentDistrib (fun ω ↦ (fun k ↦ V' (k.map p.toEmbedding) ω, fun J ↦ ξ (J.map p.toEmbedding) ω))
        (fun ω ↦ (fun k ↦ V' k ω, fun J ↦ ξ J ω)) P' P' := by
      have h := hξp.comp (u := fun x ↦ (F x, x)) (hF.prodMk measurable_id)
      have h1 : (fun ω ↦ (fun k ↦ V' (k.map p.toEmbedding) ω, fun J ↦ ξ (J.map p.toEmbedding) ω)) =ᵐ[P']
          (fun x ↦ (F x, x)) ∘ fun ω J ↦ ξ (J.map p.toEmbedding) ω := by
        filter_upwards [hVae] with ω hω
        refine Prod.ext (funext fun k ↦ ?_) rfl
        exact (hω _).trans (hFp _ k).symm
      have h2 : (fun ω ↦ (fun k ↦ V' k ω, fun J ↦ ξ J ω)) =ᵐ[P'] (fun x ↦ (F x, x)) ∘ fun ω J ↦ ξ J ω := by
        filter_upwards [hVae] with ω hω
        exact Prod.ext (funext hω) rfl
      exact (IdentDistrib.of_ae_eq
        ((Measurable.of_eval fun k ↦ hVm _).prodMk (.of_eval fun J ↦ hξm _)).aemeasurable h1).trans
        (h.trans (IdentDistrib.of_ae_eq ((Measurable.of_eval hVm).prodMk (.of_eval hξm)).aemeasurable h2).symm)
    have hxy : IdentDistrib
        (fun ω ↦ (fun h ↦ Z' (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω, fun k ↦ V' (k.map p.toEmbedding) ω))
        (fun ω ↦ (fun h ↦ Z' h ω, fun k ↦ V' k ω)) P' P' := by
      have h := (hinv' (p.sumCongr (.refl ℕ)).toEmbedding).comp (u := fun z ↦ (z, fun k : TupleIndex ℕ d ↦ patternCode j z k))
        (measurable_id.prodMk hcode)
      have heq : (fun ω (k : TupleIndex ℕ d) ↦ V' (k.map p.toEmbedding) ω) = fun ω (k : TupleIndex ℕ d) ↦
          patternCode j (fun h ↦ Z' (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω) k :=
        funext₂ fun ω k ↦ (patternCode_map j (fun h ↦ Z' h ω) p k).symm
      have heq' : (fun ω ↦ (fun h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) ↦ Z' (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω,
            fun k : TupleIndex ℕ d ↦ V' (k.map p.toEmbedding) ω)) =
          fun ω ↦ (fun h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) ↦ Z' (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω, fun k : TupleIndex ℕ d ↦
            patternCode j (fun h ↦ Z' (h.map (p.sumCongr (.refl ℕ)).toEmbedding) ω) k) :=
        funext fun ω ↦ Prod.ext rfl (congrFun heq ω)
      rw [heq']
      exact h
    have htriple := identDistrib_comp_equiv_of_condIndepField (P := P') (x := Z') (y := V') (z := ξ) hZm hVm hξm
      (condIndepField_comm.1 hci) (TupleIndex.equivMap (p.sumCongr (.refl ℕ))) (TupleIndex.permEquiv p) (SetIndex.permEquiv p) hxy hyz
    exact htriple.comp (u := fun q : (TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) → S) × (TupleIndex ℕ d → I) × (SetIndex ℕ d → I) ↦
      (fun k : TupleIndex ℕ (d + 1 : ℕ) ↦ q.1 (k.map .inl), q.2.2)) (by fun_prop)
  · -- conditional independence
    have hA : Measurable fun ω (h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K}) ↦ Z' (h.1.map .inl) ω :=
      .of_eval fun _ ↦ hZm _
    have hW : Measurable fun ω (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ Z' h ω :=
      .of_eval fun _ ↦ hZm _
    have hY : Measurable fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ V' g ω := .of_eval fun _ ↦ hVm _
    have hY' : Measurable fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ F (fun J ↦ ξ J ω) g :=
      .of_eval fun g ↦ ((measurable_pi_apply g.1).comp hF).comp hη
    have h1 := condIndepField_patternCode hj hZm hinv' hK
    have h2 := condIndepField_of_between (comap_patternCode_le hjm Z' hK)
      (MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω h ↦ Z' h ω)
        (h := fun z (h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl}) ↦ z h) (by fun_prop) rfl)
      (MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω h ↦ Z' h ω)
        (h := fun z (h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = K}) ↦ z (h.1.map .inl)) (by fun_prop) rfl)
      (Measurable.of_eval hZm).comap_le hη.comap_le (condIndepField_comm.1 hci)
    have h3 := (condIndepField_sup_iff hW.comap_le hη.comap_le hY.comap_le hA.comap_le).2
      ⟨h1, by rwa [sup_eq_right.2 (comap_patternCode_subtype_le hjm Z' hK)]⟩
    rw [← MeasurableSpace.comap_prodMk] at h3
    have hYY' : (fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ V' g ω) =ᵐ[P']
        fun ω (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ F (fun J ↦ ξ J ω) g := by
      filter_upwards [hVae] with ω hω
      exact funext fun g ↦ hω g
    have h4 := (condIndepField_congr_of_ae_eq hA hY (hW.prodMk hη) hA hY' (hW.prodMk hη) .rfl hYY' .rfl).1 h3
    refine condIndepField_comm.1 (condIndepField_of_between ?_ ?_ ?_ (hW.prodMk hη).comap_le hA.comap_le (condIndepField_comm.1 h4))
    · exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω (J : {J : SetIndex ℕ d // J.1 ⊆ K}) ↦ ξ J ω)
        (h := fun x (g : {g : TupleIndex ℕ d // g.toSetIndex.1 ⊆ K}) ↦ f₀ g.1.length fun A ↦
          x ⟨⟨A.map g.1.toEmbedding, le_trans (by simpa using Finset.card_le_univ A) g.1.length_le⟩,
            (Finset.map_subset_map.2 (Finset.subset_univ A)).trans g.2⟩)
        (.of_eval fun g ↦ (hf₀ _).comp (.of_eval fun A ↦ measurable_pi_apply _)) rfl
    · exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω ↦
          (fun h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl} ↦ Z' h ω, η ω))
        (h := fun q (J : {J : SetIndex ℕ d // J.1 ⊆ K}) ↦ q.2 J) (by fun_prop) rfl
    · have hne : ∀ h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 ≠ K},
          (h.1.map (.inl : ℕ ↪ ℕ ⊕ ℕ)).toSetIndex.1 ≠ K.map .inl := fun h heq ↦
        h.2 (Finset.map_injective _ ((congrArg Subtype.val (TupleIndex.toSetIndex_map _ _)).symm.trans heq))
      exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω ↦
          (fun h : {h : TupleIndex (ℕ ⊕ ℕ) (d + 1 : ℕ) // h.toSetIndex.1 ≠ K.map .inl} ↦ Z' h ω, η ω))
        (h := fun q ↦ (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 ≠ K} ↦ q.1 ⟨_, hne h⟩, q.2)) (by fun_prop) rfl

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  [StandardBorelSpace S] {d : ℕ}

/-- [kallenberg2021], Lemma 28.14, where the book's `d ≥ 1` is `d + 1`. Suppose that all the jointly
exchangeable arrays on `ℕ̂^(d)` are representable; it is enough to suppose it for the laws of arrays
with values in `[0, 1]`. Let `X` be a jointly exchangeable array on `ℕ̂^(d+1)`, with values in a
Borel space. Then on an extension of the probability space there are a coding function `f` and a
U-array `ξ` on `ℕ̃^d` such that `X_k = f (ξ̂_k)` almost surely for the sequences `k` of at most `d`
indices, the pair `(X, ξ)` is jointly exchangeable, and for every sequence `k` of `d + 1` indices
the variables `X_h` with `h̃ = k̃` are conditionally independent of the other entries of `X` and of
`ξ`, given the variables `ξ_J` with `J ⊂ k̃`. -/
theorem exists_extension_coding_castLE_of_forall_hasUniformCoding
    (hrep : ∀ Q : Measure (TupleIndex ℕ d → I), IsProbabilityMeasure Q →
      IsJointlyExchangeable (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q → HasUniformCoding (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q)
    {X : TupleIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ k, Measurable (X k)) (hexch : IsJointlyExchangeable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧ IsUniformFamily ξ P' ∧
        (∀ k : TupleIndex ℕ d, ∀ᵐ ω ∂P',
          X (k.castLE (Nat.cast_le.2 d.le_succ)) (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k)) ∧
        (∀ p : Equiv.Perm ℕ,
          IdentDistrib (fun ω ↦ (fun k ↦ X (k.map p.toEmbedding) (π ω), fun J ↦ ξ (J.map p.toEmbedding) ω))
            (fun ω ↦ (fun k ↦ X k (π ω), fun J ↦ ξ J ω)) P' P') ∧
        ∀ k : Fin (d + 1) ↪ ℕ,
          CondIndepField
            (⨆ (J : SetIndex ℕ d) (_ : J.1 ⊆ Finset.univ.map k), MeasurableSpace.comap (ξ J) inferInstance)
            (⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 = Finset.univ.map k),
              MeasurableSpace.comap (fun ω ↦ X h (π ω)) inferInstance)
            ((⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 ≠ Finset.univ.map k),
              MeasurableSpace.comap (fun ω ↦ X h (π ω)) inferInstance) ⊔
              ⨆ J : SetIndex ℕ d, MeasurableSpace.comap (ξ J) inferInstance) P' := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty S := ⟨X ⟨0, by simp, ⟨Fin.elim0, fun a ↦ a.elim0⟩⟩ ω₀⟩
  have hcount : ∀ n : ℕ, Countable (TupleIndex (Fin n ⊕ ℕ) (d + 1 : ℕ)) := fun n ↦ instCountableTupleIndex
  let e : ℕ ⊕ ℕ ↪ ℕ := Equiv.natSumNatEquivNat.toEmbedding
  have hX' : Measurable fun ω k ↦ X k ω := .of_eval hX
  obtain ⟨Ω₁, _, P₁, X₁, f, ξ₁, hP₁, hX₁, hlaw, hf, hξ₁, hcod, hex, hci⟩ :=
    exists_coding_of_two_copies (P := P) (Z := fun h ↦ X (h.map e)) hrep
      (fun n ↦ measurableEmbedding_sigmoid_comp_embeddingReal (TupleIndex (Fin n ⊕ ℕ) (d + 1 : ℕ) → S)) (fun h ↦ hX _)
      fun φ ↦ identDistrib_map_of_isJointlyExchangeable hX hexch (φ.trans e) e
  have hX₁' : Measurable fun ω k ↦ X₁ k ω := .of_eval hX₁
  have hξ₁' : Measurable fun ω J ↦ ξ₁ J ω := .of_eval hξ₁.measurable
  have hXX : IdentDistrib (fun ω k ↦ X k ω) (fun ω k ↦ X₁ k ω) P P₁ :=
    (identDistrib_map_of_isJointlyExchangeable hX hexch (.refl ℕ) (Function.Embedding.inl.trans e)).trans hlaw.symm
  -- the U-array is transferred to an extension of the original space; the conclusions depend only on the law of the pair
  obtain ⟨Ω', _, P', π, η, hP', hπ, hπs, hη, hpair, -⟩ :=
    Internal.Conditioning.exists_extension_transfer (ζ := fun _ : Ω ↦ ()) hX₁' hξ₁' hX' measurable_const hXX
  have hηm : ∀ J, Measurable fun ω ↦ η ω J := fun J ↦ (measurable_pi_apply J).comp hη
  have hXm : ∀ k, Measurable fun ω ↦ X k (π ω) := fun k ↦ (hX k).comp hπ.measurable
  refine ⟨Ω', inferInstance, P', π, f, fun J ω ↦ η ω J, hP', hπ, hπs, hf, ?_, fun k ↦ ?_, fun p ↦ ?_, fun k ↦ ?_⟩
  · refine (isUniformFamily_iff_hasLaw_infinitePi hηm).2 ⟨hη.aemeasurable, ?_⟩
    exact (hpair.comp measurable_snd).map_eq.trans ((isUniformFamily_iff_hasLaw_infinitePi hξ₁.measurable).1 hξ₁).map_eq
  · have hm : Measurable fun q : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦ f k.length (arrayHat q.2 k) :=
      (hf _).comp ((measurable_arrayHat k).comp measurable_snd)
    exact hpair.symm.ae_mem_snd (t := {q : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) |
      q.1 (k.castLE (Nat.cast_le.2 d.le_succ)) = f k.length (arrayHat q.2 k)}) (measurableSet_eq_fun (by fun_prop) hm) (hcod k)
  · exact (hpair.comp (u := fun q : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦
      (fun k : TupleIndex ℕ (d + 1 : ℕ) ↦ q.1 (k.map p.toEmbedding), fun J : SetIndex ℕ d ↦ q.2 (J.map p.toEmbedding)))
      ((Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        (.of_eval fun J ↦ (measurable_pi_apply _).comp measurable_snd))).trans ((hex p).trans hpair.symm)
  · have hK : (Finset.univ.map k).card = d + 1 := by simp
    rw [← comap_pi_subtype_eq_iSup (fun (J : SetIndex ℕ d) ω ↦ η ω J) fun J ↦ J.1 ⊆ Finset.univ.map k,
      ← comap_pi_subtype_eq_iSup (fun h ω ↦ X h (π ω)) fun h ↦ h.toSetIndex.1 = Finset.univ.map k,
      ← comap_pi_subtype_eq_iSup (fun h ω ↦ X h (π ω)) fun h ↦ h.toSetIndex.1 ≠ Finset.univ.map k,
      ← MeasurableSpace.comap_process_pi fun (J : SetIndex ℕ d) ω ↦ η ω J, ← MeasurableSpace.comap_prodMk]
    refine (condIndepField_iff_of_identDistrib (.of_eval fun h ↦ hXm _) (.of_eval fun J ↦ hηm _)
      ((Measurable.of_eval fun h ↦ hXm _).prodMk hη) (.of_eval fun h ↦ hX₁ _) (.of_eval fun J ↦ hξ₁.measurable _)
      ((Measurable.of_eval fun h ↦ hX₁ _).prodMk hξ₁') ?_).2 (hci _ hK)
    exact hpair.comp (u := fun q : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦
      (fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 = Finset.univ.map k} ↦ q.1 h,
        fun J : {J : SetIndex ℕ d // J.1 ⊆ Finset.univ.map k} ↦ q.2 J,
        fun h : {h : TupleIndex ℕ (d + 1 : ℕ) // h.toSetIndex.1 ≠ Finset.univ.map k} ↦ q.1 h, q.2)) (by fun_prop)

end Recursion

end Kallenberg.Internal.Exchangeability
