/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayShift
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.SliceIndexSets
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Conditioning.Basic
public import Kallenberg.Conditioning.Disintegration

/-! # Auxiliary results: the slices of a contractable array by the smallest element

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArraySlices`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-! ### Finite sets of negative integers in a bounded subtype -/

/-- A set of negative integers seen as a set of integers `z < b`, for `b ≥ 0`. -/
private def negativeInFinset {b : ℤ} (hb : 0 ≤ b) (N : NegativeSet) : Finset {z : ℤ // z < b} :=
  N.1.attach.map
    ⟨fun z => ⟨z.1, by have hz := N.2.2 z.1 z.2; omega⟩,
      fun a c h => Subtype.ext (by exact congrArg (fun z : {z : ℤ // z < b} => z.1) h)⟩

private lemma map_negativeInFinset {b : ℤ} (hb : 0 ≤ b) {θ : {z : ℤ // z < b} ↪o ℤ}
    (hθ : ∀ z : {z : ℤ // z < b}, z.1 < 0 → θ z = z.1) (N : NegativeSet) :
    (negativeInFinset hb N).map θ.toEmbedding = N.1 := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rw [negativeInFinset, Finset.mem_map] at hy
    rcases hy with ⟨z, _, hzy⟩
    have hyval : y.1 = z.1 :=
      congrArg (fun u : {z : ℤ // z < b} => u.1) hzy.symm
    have hneg : y.1 < 0 := by rw [hyval]; exact N.2.2 z.1 z.2
    have hθy : θ y = y.1 := hθ y hneg
    change θ y = x at hyx
    rw [← hyx, hθy, hyval]
    exact z.2
  · intro hx
    rw [Finset.mem_map]
    let y : {z : ℤ // z < b} := ⟨x, by have hxneg := N.2.2 x hx; omega⟩
    refine ⟨y, ?_, ?_⟩
    · rw [negativeInFinset, Finset.mem_map]
      refine ⟨⟨x, hx⟩, by simp, ?_⟩
      ext
      rfl
    · change θ y = x
      exact hθ y (N.2.2 x hx)

/-- The restrictions of a contractable array on the finite sets of integers along two order
embeddings have the same law. -/
private lemma identDistrib_map_finset_of_isContractableOnSets {T' : Type*} [LinearOrder T']
    [IsProbabilityMeasure P] {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P)
    (θ θ' : T' ↪o ℤ) :
    IdentDistrib (fun ω (K : SetIndex T' ⊤) ↦ X (K.1.map θ.toEmbedding) ω)
      (fun ω (K : SetIndex T' ⊤) ↦ X (K.1.map θ'.toEmbedding) ω) P P :=
  identDistrib_map_of_isContractableOnSets hcon θ θ' (measurable_pi_iff.mpr fun _ ↦ hX _).aemeasurable
    (measurable_pi_iff.mpr fun _ ↦ hX _).aemeasurable

/-! ### The order embeddings used for the slices -/

/-- The integers `z < r`. -/
private abbrev Below (r : ℕ) := {z : ℤ // z < (r : ℤ)}

/-- An integer `z` with `0 ≤ z < r`, seen as an element of `Fin r`. -/
private def belowIdx (r : ℕ) (z : Below r) (h : 0 ≤ z.1) : Fin r :=
  ⟨z.1.toNat, by
    have hcast : (z.1.toNat : ℤ) = z.1 := Int.toNat_of_nonneg h
    have hzlt : z.1 < (r : ℤ) := z.2
    omega⟩

private lemma belowIdx_lt_of_lt {r : ℕ} {a b : Below r} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hab : a.1 < b.1) : belowIdx r a ha < belowIdx r b hb := by
  apply Fin.mk_lt_mk.mpr
  have ha' : (a.1.toNat : ℤ) = a.1 := Int.toNat_of_nonneg ha
  have hb' : (b.1.toNat : ℤ) = b.1 := Int.toNat_of_nonneg hb
  omega

/-- The map on the integers `z < r` that fixes the negative ones and sends `0, …, r - 1` to
`p 0, …, p (r - 1)`. -/
private def belowFun (r : ℕ) (p : Fin r ↪o ℕ) (z : Below r) : ℤ :=
  if h : z.1 < 0 then z.1
  else ((p (belowIdx r z (le_of_not_gt h)) : ℕ) : ℤ)

private lemma belowFun_strictMono (r : ℕ) (p : Fin r ↪o ℕ) :
    StrictMono (belowFun r p) := by
  intro a b hab
  dsimp [belowFun]
  have hab' : a.1 < b.1 := hab
  by_cases ha : a.1 < 0
  · by_cases hb : b.1 < 0
    · rw [dite_eq_left ha, dite_eq_left hb]
      exact hab
    · rw [dite_eq_left ha, dite_eq_right hb]
      have hb0 : 0 ≤ b.1 := le_of_not_gt hb
      have hpb : (0 : ℤ) ≤ ((p (belowIdx r b hb0) : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      omega
  · by_cases hb : b.1 < 0
    · have ha0 : 0 ≤ a.1 := le_of_not_gt ha
      exfalso
      omega
    · rw [dite_eq_right ha, dite_eq_right hb]
      have ha0 : 0 ≤ a.1 := le_of_not_gt ha
      have hb0 : 0 ≤ b.1 := le_of_not_gt hb
      have hlt : belowIdx r a ha0 < belowIdx r b hb0 := belowIdx_lt_of_lt ha0 hb0 hab
      have hp : p (belowIdx r a ha0) < p (belowIdx r b hb0) := p.strictMono hlt
      exact_mod_cast hp

/-- The order embedding given by `belowFun`. -/
private def belowEmbedding (r : ℕ) (p : Fin r ↪o ℕ) : Below r ↪o ℤ :=
  OrderEmbedding.ofStrictMono (belowFun r p) (belowFun_strictMono r p)

private lemma belowEmbedding_apply_of_neg (r : ℕ) (p : Fin r ↪o ℕ) {z : Below r}
    (hz : z.1 < 0) : belowEmbedding r p z = z.1 := by
  simp only [belowEmbedding, OrderEmbedding.coe_ofStrictMono, belowFun]
  rw [dite_eq_left hz]

private lemma belowEmbedding_apply_of_nonneg (r : ℕ) (p : Fin r ↪o ℕ) {z : Below r}
    (hz : 0 ≤ z.1) :
    belowEmbedding r p z = ((p (belowIdx r z hz) : ℕ) : ℤ) := by
  simp only [belowEmbedding, OrderEmbedding.coe_ofStrictMono, belowFun]
  rw [dite_eq_right (not_lt.mpr hz)]

private def belowPosEmbedding (r : ℕ) : Fin r ↪ Below r :=
  ⟨fun i => ⟨(i.1 : ℤ), by exact_mod_cast i.isLt⟩,
    by
      intro a b h
      apply Fin.ext
      have h' : (a.1 : ℤ) = (b.1 : ℤ) :=
        congrArg (fun z : Below r => z.1) h
      exact_mod_cast h'⟩

private lemma belowPosEmbedding_trans_belowEmbedding (r : ℕ) (p : Fin r ↪o ℕ) :
    (belowPosEmbedding r).trans (belowEmbedding r p).toEmbedding =
      p.toEmbedding.trans Nat.castEmbedding := by
  ext i
  change belowEmbedding r p (belowPosEmbedding r i) = ((p i : ℕ) : ℤ)
  have hnonneg : 0 ≤ (belowPosEmbedding r i).1 := by
    change (0 : ℤ) ≤ (i.1 : ℤ)
    exact_mod_cast Nat.zero_le i.1
  rw [belowEmbedding_apply_of_nonneg r p hnonneg]
  congr 2

private lemma isContractableOnSets_pair_negativeSlice [IsProbabilityMeasure P] {X : Finset ℤ → Ω → S}
    (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) :
    IsContractableOnSets
      (fun (J : SetIndex ℕ ⊤) ω ↦ (X (J.1.map Nat.castEmbedding) ω, negativeSlice X J ω)) P := by
  classical
  intro r f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  let proj : (SetIndex (Below r) ⊤ → S) →
      SetIndex (Fin r) ⊤ → (S × (NegativeSet → S)) :=
    fun y J =>
      (y ⟨J.1.map (belowPosEmbedding r), le_top⟩,
        fun N => y ⟨negativeInFinset (Nat.cast_nonneg r) N ∪ J.1.map (belowPosEmbedding r), le_top⟩)
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro J
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_apply (⟨J.1.map (belowPosEmbedding r), le_top⟩ : SetIndex (Below r) ⊤)
    · rw [measurable_pi_iff]
      intro N
      exact measurable_pi_apply (⟨negativeInFinset (Nat.cast_nonneg r) N ∪ J.1.map (belowPosEmbedding r), le_top⟩ : SetIndex (Below r) ⊤)
  have hdist := (identDistrib_map_finset_of_isContractableOnSets hX hcon
    (belowEmbedding r p) (belowEmbedding r q)).comp hproj
  have hcomp_eq (k : Fin r ↪o ℕ) :
      (fun ω (J : SetIndex (Fin r) ⊤) ↦
        proj (fun K : SetIndex (Below r) ⊤ => X (K.1.map (belowEmbedding r k).toEmbedding) ω) J) =
      (fun ω (J : SetIndex (Fin r) ⊤) ↦
        (X ((J.1.map k.toEmbedding).map Nat.castEmbedding) ω,
          negativeSlice X (J.map k.toEmbedding) ω)) := by
    funext ω J
    have hmap : (J.1.map (belowPosEmbedding r)).map (belowEmbedding r k).toEmbedding =
        (J.1.map k.toEmbedding).map Nat.castEmbedding := by
      rw [Finset.map_map, Finset.map_map, belowPosEmbedding_trans_belowEmbedding]
    have hNT : ∀ N : NegativeSet,
        (negativeInFinset (Nat.cast_nonneg r) N).map (belowEmbedding r k).toEmbedding = N.1 :=
      fun N => map_negativeInFinset (Nat.cast_nonneg r)
        (fun z hz => belowEmbedding_apply_of_neg r k hz) N
    apply Prod.ext
    · dsimp only [proj]
      rw [hmap]
    · funext N
      dsimp only [proj]
      rw [Finset.map_union, hNT N, hmap]
      rfl
  change IdentDistrib
    (fun ω (J : SetIndex (Fin r) ⊤) =>
      proj (fun K : SetIndex (Below r) ⊤ => X (K.1.map (belowEmbedding r p).toEmbedding) ω) J)
    (fun ω (J : SetIndex (Fin r) ⊤) =>
      proj (fun K : SetIndex (Below r) ⊤ => X (K.1.map (belowEmbedding r q).toEmbedding) ω) J) P P at hdist
  rw [hcomp_eq p, hcomp_eq q] at hdist
  exact hdist

/-! ### The order embeddings shifting the nonnegative integers -/

/-- The map on `ℤ` that fixes the negative integers and moves the others `n` steps to the right. -/
private def intShiftFun (n : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then z else z + (n : ℤ)

private lemma intShiftFun_strictMono (n : ℕ) : StrictMono (intShiftFun n) := by
  intro a b hab
  dsimp [intShiftFun]
  have hab' : a < b := hab
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · rw [ite_eq_left ha, ite_eq_left hb]
    exact hab
  · rw [ite_eq_left ha, ite_eq_right hb]
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
    have hb0 : 0 ≤ b := le_of_not_gt hb
    omega
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    exfalso
    omega
  · rw [ite_eq_right ha, ite_eq_right hb]
    omega

/-- The order embedding given by `intShiftFun`. -/
private def intShiftEmbedding (n : ℕ) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (intShiftFun n) (intShiftFun_strictMono n)

private lemma intShiftEmbedding_apply_of_neg (n : ℕ) {z : ℤ} (hz : z < 0) :
    intShiftEmbedding n z = z := by
  simp only [intShiftEmbedding, OrderEmbedding.coe_ofStrictMono, intShiftFun]
  rw [ite_eq_left hz]

private lemma intShiftEmbedding_apply_of_nonneg (n : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    intShiftEmbedding n z = z + (n : ℤ) := by
  simp only [intShiftEmbedding, OrderEmbedding.coe_ofStrictMono, intShiftFun]
  rw [ite_eq_right (not_lt.mpr hz)]

/-- The embedding `j ↦ j + 1` of `ℕ` in `ℤ`. -/
private def natSuccToIntEmbedding : ℕ ↪ ℤ :=
  (addRightEmbedding 1).trans Nat.castEmbedding

private lemma natSuccToIntEmbedding_trans_intShiftEmbedding (n : ℕ) :
    natSuccToIntEmbedding.trans (intShiftEmbedding n).toEmbedding =
      (addRightEmbedding (n + 1)).trans Nat.castEmbedding := by
  ext j
  change intShiftEmbedding n ((j + 1 : ℕ) : ℤ) = ((j + (n + 1) : ℕ) : ℤ)
  have hnonneg : 0 ≤ ((j + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (j + 1)
  rw [intShiftEmbedding_apply_of_nonneg n hnonneg]
  push_cast
  omega

private lemma map_intShiftEmbedding_of_negativeSet (n : ℕ) (N : NegativeSet) :
    N.1.map (intShiftEmbedding n).toEmbedding = N.1 :=
  finset_map_eq_self fun k hk ↦ intShiftEmbedding_apply_of_neg n (N.2.2 k hk)

private lemma map_intShiftEmbedding_of_succ (n : ℕ) (J : Finset ℕ) :
    (J.map natSuccToIntEmbedding).map (intShiftEmbedding n).toEmbedding =
      (J.map (addRightEmbedding (n + 1))).map Nat.castEmbedding := by
  rw [Finset.map_map, Finset.map_map, natSuccToIntEmbedding_trans_intShiftEmbedding n]

private lemma map_intShiftEmbedding_of_insert_zero (n : ℕ) (J : Finset ℕ) :
    (insert (0 : ℤ) (J.map natSuccToIntEmbedding)).map (intShiftEmbedding n).toEmbedding =
      (consShift n J).map Nat.castEmbedding := by
  rw [Finset.map_insert, Finset.map_map, consShift, Finset.map_insert, Finset.map_map]
  have h0 : (intShiftEmbedding n).toEmbedding (0 : ℤ) = Nat.castEmbedding n := by
    change intShiftEmbedding n 0 = (n : ℤ)
    rw [intShiftEmbedding_apply_of_nonneg n (le_refl (0 : ℤ))]
    simp
  rw [h0, natSuccToIntEmbedding_trans_intShiftEmbedding n]

private lemma identDistrib_minSlice [IsProbabilityMeasure P] {X : Finset ℤ → Ω → S}
    (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) (n n' : ℕ) :
    IdentDistrib (fun ω (J : Finset ℕ) ↦ (minSlice X n J ω, minNegativeSlice X n J ω))
      (fun ω (J : Finset ℕ) ↦ (minSlice X n' J ω, minNegativeSlice X n' J ω)) P P := by
  classical
  let proj : (SetIndex ℤ ⊤ → S) →
      Finset ℕ → (S × ((NegativeSet → S) × (NegativeSet → S))) :=
    fun y J =>
      (y ⟨insert (0 : ℤ) (J.map natSuccToIntEmbedding), le_top⟩,
        (fun N => y ⟨N.1 ∪ J.map natSuccToIntEmbedding, le_top⟩,
          fun N => y ⟨N.1 ∪ insert (0 : ℤ) (J.map natSuccToIntEmbedding), le_top⟩))
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro J
    dsimp only [proj]
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_apply (⟨insert (0 : ℤ) (J.map natSuccToIntEmbedding), le_top⟩ : SetIndex ℤ ⊤)
    · refine Measurable.prodMk ?_ ?_
      · rw [measurable_pi_iff]
        intro N
        exact measurable_pi_apply (⟨N.1 ∪ J.map natSuccToIntEmbedding, le_top⟩ : SetIndex ℤ ⊤)
      · rw [measurable_pi_iff]
        intro N
        exact measurable_pi_apply (⟨N.1 ∪ insert (0 : ℤ) (J.map natSuccToIntEmbedding), le_top⟩ : SetIndex ℤ ⊤)
  have hdist := (identDistrib_map_finset_of_isContractableOnSets hX hcon
    (intShiftEmbedding n) (intShiftEmbedding n')).comp hproj
  have hcomp_eq (m : ℕ) :
      (fun ω (J : Finset ℕ) =>
        proj (fun K : SetIndex ℤ ⊤ => X (K.1.map (intShiftEmbedding m).toEmbedding) ω) J) =
      (fun ω (J : Finset ℕ) => (minSlice X m J ω, minNegativeSlice X m J ω)) := by
    funext ω J
    have hmap0 := map_intShiftEmbedding_of_insert_zero m J
    have hmapB := map_intShiftEmbedding_of_succ m J
    have hN := map_intShiftEmbedding_of_negativeSet m
    apply Prod.ext
    · dsimp only [proj]
      rw [hmap0]
      rfl
    · apply Prod.ext
      · funext N
        dsimp only [proj]
        rw [Finset.map_union, hN N, hmapB]
        rfl
      · funext N
        dsimp only [proj]
        rw [Finset.map_union, hN N, hmap0]
        rfl
  change IdentDistrib
    (fun ω (J : Finset ℕ) =>
      proj (fun K : SetIndex ℤ ⊤ => X (K.1.map (intShiftEmbedding n).toEmbedding) ω) J)
    (fun ω (J : Finset ℕ) =>
      proj (fun K : SetIndex ℤ ⊤ => X (K.1.map (intShiftEmbedding n').toEmbedding) ω) J) P P at hdist
  rw [hcomp_eq n, hcomp_eq n'] at hdist
  exact hdist

/-! ### The order embeddings used for the minimal slices -/

/-- The integers `z ≤ r`. -/
private abbrev BelowSucc (r : ℕ) := {z : ℤ // z < (r : ℤ) + 1}

private def succZero (r : ℕ) : BelowSucc r :=
  ⟨0, by
    have hr : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    omega⟩

private def succIdx (r : ℕ) (z : BelowSucc r) (h : 0 < z.1) : Fin r :=
  ⟨(z.1 - 1).toNat, by
    have hnonneg : 0 ≤ z.1 - 1 := by omega
    have hcast : ((z.1 - 1).toNat : ℤ) = z.1 - 1 := Int.toNat_of_nonneg hnonneg
    have hzlt : z.1 < (r : ℤ) + 1 := z.2
    omega⟩

private lemma succIdx_lt_of_lt {r : ℕ} {a b : BelowSucc r} (ha : 0 < a.1) (hb : 0 < b.1)
    (hab : a.1 < b.1) : succIdx r a ha < succIdx r b hb := by
  apply Fin.mk_lt_mk.mpr
  have ha' : ((a.1 - 1).toNat : ℤ) = a.1 - 1 := Int.toNat_of_nonneg (by omega)
  have hb' : ((b.1 - 1).toNat : ℤ) = b.1 - 1 := Int.toNat_of_nonneg (by omega)
  omega

/-- The map on the integers `z ≤ r` that fixes the negative ones, sends `0` to `n` and `j + 1` to
`n + 1 + p j`. -/
private def shiftSliceFun (n r : ℕ) (p : Fin r ↪o ℕ) (z : BelowSucc r) : ℤ :=
  if h : z.1 < 0 then z.1
  else if h0 : z.1 = 0 then (n : ℤ)
  else ((n + 1 + p (succIdx r z (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h0))) : ℕ) : ℤ)

private lemma shiftSliceFun_strictMono (n r : ℕ) (p : Fin r ↪o ℕ) :
    StrictMono (shiftSliceFun n r p) := by
  intro a b hab
  dsimp [shiftSliceFun]
  have hab' : a.1 < b.1 := hab
  by_cases ha : a.1 < 0
  · by_cases hb : b.1 < 0
    · rw [dite_eq_left ha, dite_eq_left hb]
      exact hab
    · rw [dite_eq_left ha, dite_eq_right hb]
      by_cases hb0 : b.1 = 0
      · rw [dite_eq_left hb0]
        have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
        omega
      · rw [dite_eq_right hb0]
        have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
        have hpb : (0 : ℤ) ≤
            ((p (succIdx r b (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hb0))) : ℕ) : ℤ) := by
          exact_mod_cast Nat.zero_le _
        omega
  · by_cases hb : b.1 < 0
    · exfalso
      omega
    · rw [dite_eq_right ha, dite_eq_right hb]
      by_cases ha0 : a.1 = 0
      · rw [dite_eq_left ha0]
        have hb0 : b.1 ≠ 0 := by omega
        rw [dite_eq_right hb0]
        have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
        have hpb : (0 : ℤ) ≤
            ((p (succIdx r b (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hb0))) : ℕ) : ℤ) := by
          exact_mod_cast Nat.zero_le _
        omega
      · rw [dite_eq_right ha0]
        have hapos : 0 < a.1 := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm ha0)
        have hb0 : b.1 ≠ 0 := by omega
        rw [dite_eq_right hb0]
        have hbpos : 0 < b.1 := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hb0)
        have hlt := succIdx_lt_of_lt hapos hbpos hab'
        have hp : p (succIdx r a hapos) < p (succIdx r b hbpos) := p.strictMono hlt
        have hpz : ((p (succIdx r a hapos) : ℕ) : ℤ) <
            ((p (succIdx r b hbpos) : ℕ) : ℤ) := by exact_mod_cast hp
        omega

/-- The order embedding given by `shiftSliceFun`. -/
private def shiftSliceEmbedding (n r : ℕ) (p : Fin r ↪o ℕ) : BelowSucc r ↪o ℤ :=
  OrderEmbedding.ofStrictMono (shiftSliceFun n r p) (shiftSliceFun_strictMono n r p)

private lemma shiftSliceEmbedding_apply_of_neg (n r : ℕ) (p : Fin r ↪o ℕ)
    {z : BelowSucc r} (hz : z.1 < 0) : shiftSliceEmbedding n r p z = z.1 := by
  simp only [shiftSliceEmbedding, OrderEmbedding.coe_ofStrictMono, shiftSliceFun]
  rw [dite_eq_left hz]

private lemma shiftSliceEmbedding_apply_zero (n r : ℕ) (p : Fin r ↪o ℕ) :
    shiftSliceEmbedding n r p (succZero r) = (n : ℤ) := by
  have hz0 : (succZero r).1 = 0 := rfl
  have hnotneg : ¬ (succZero r).1 < 0 := by rw [hz0]; exact not_lt.mpr le_rfl
  simp only [shiftSliceEmbedding, OrderEmbedding.coe_ofStrictMono, shiftSliceFun]
  rw [dite_eq_right hnotneg]
  exact dite_eq_left hz0

private lemma shiftSliceEmbedding_apply_of_pos (n r : ℕ) (p : Fin r ↪o ℕ)
    {z : BelowSucc r} (hz : 0 < z.1) :
    shiftSliceEmbedding n r p z =
      ((n + 1 + p (succIdx r z hz) : ℕ) : ℤ) := by
  have hnotneg : ¬ z.1 < 0 := not_lt.mpr (le_of_lt hz)
  have hne : z.1 ≠ 0 := ne_of_gt hz
  simp only [shiftSliceEmbedding, OrderEmbedding.coe_ofStrictMono, shiftSliceFun]
  rw [dite_eq_right hnotneg, dite_eq_right hne]

private def succPosEmbedding (r : ℕ) : Fin r ↪ BelowSucc r :=
  ⟨fun i => ⟨(i.1 : ℤ) + 1, by
      have hi : (i.1 : ℤ) < (r : ℤ) := by exact_mod_cast i.isLt
      omega⟩,
    by
      intro a b h
      apply Fin.ext
      have h' : (a.1 : ℤ) + 1 = (b.1 : ℤ) + 1 :=
        congrArg (fun z : BelowSucc r => z.1) h
      have h'' : (a.1 : ℤ) = (b.1 : ℤ) := by omega
      exact_mod_cast h''⟩

private lemma succPosEmbedding_trans_shiftSliceEmbedding (n r : ℕ) (p : Fin r ↪o ℕ) :
    (succPosEmbedding r).trans (shiftSliceEmbedding n r p).toEmbedding =
      p.toEmbedding.trans ((addRightEmbedding (n + 1)).trans Nat.castEmbedding) := by
  ext i
  change shiftSliceEmbedding n r p (succPosEmbedding r i) =
    ((p i + (n + 1) : ℕ) : ℤ)
  have hpos : 0 < (succPosEmbedding r i).1 := by
    change (0 : ℤ) < (i.1 : ℤ) + 1
    omega
  rw [shiftSliceEmbedding_apply_of_pos n r p hpos]
  have hidx : succIdx r (succPosEmbedding r i) hpos = i := by
    apply Fin.ext
    change (((i.1 : ℤ) + 1 - 1).toNat) = i.1
    have hsub : (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) := by ring
    rw [hsub, Int.toNat_natCast]
  rw [hidx]
  push_cast
  omega

private lemma isContractableOnSets_minSlice [IsProbabilityMeasure P] {X : Finset ℤ → Ω → S}
    (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) (n : ℕ) :
    IsContractableOnSets
      (fun (J : SetIndex ℕ ⊤) ω ↦ (minSlice X n J ω, minNegativeSlice X n J ω)) P := by
  classical
  intro r f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  have hr1 : (0 : ℤ) ≤ (r : ℤ) + 1 := by
    have hr : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    omega
  let proj : (SetIndex (BelowSucc r) ⊤ → S) →
      SetIndex (Fin r) ⊤ → (S × ((NegativeSet → S) × (NegativeSet → S))) :=
    fun y J =>
      (y ⟨insert (succZero r) (J.1.map (succPosEmbedding r)), le_top⟩,
        (fun N => y ⟨negativeInFinset hr1 N ∪ J.1.map (succPosEmbedding r), le_top⟩,
          fun N => y ⟨negativeInFinset hr1 N ∪ insert (succZero r) (J.1.map (succPosEmbedding r)),
            le_top⟩))
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro J
    dsimp only [proj]
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_apply
        (⟨insert (succZero r) (J.1.map (succPosEmbedding r)), le_top⟩ : SetIndex (BelowSucc r) ⊤)
    · refine Measurable.prodMk ?_ ?_
      · rw [measurable_pi_iff]
        intro N
        exact measurable_pi_apply
          (⟨negativeInFinset hr1 N ∪ J.1.map (succPosEmbedding r), le_top⟩ : SetIndex (BelowSucc r) ⊤)
      · rw [measurable_pi_iff]
        intro N
        exact measurable_pi_apply
          (⟨negativeInFinset hr1 N ∪ insert (succZero r) (J.1.map (succPosEmbedding r)),
            le_top⟩ : SetIndex (BelowSucc r) ⊤)
  have hdist := (identDistrib_map_finset_of_isContractableOnSets hX hcon
    (shiftSliceEmbedding n r p) (shiftSliceEmbedding n r q)).comp hproj
  have hcomp_eq (k : Fin r ↪o ℕ) :
      (fun ω (J : SetIndex (Fin r) ⊤) =>
        proj (fun K : SetIndex (BelowSucc r) ⊤ =>
          X (K.1.map (shiftSliceEmbedding n r k).toEmbedding) ω) J) =
      (fun ω (J : SetIndex (Fin r) ⊤) =>
        (minSlice X n (J.map k.toEmbedding) ω,
          minNegativeSlice X n (J.map k.toEmbedding) ω)) := by
    funext ω J
    have hmapA : (J.1.map (succPosEmbedding r)).map (shiftSliceEmbedding n r k).toEmbedding =
        ((J.1.map k.toEmbedding).map (addRightEmbedding (n + 1))).map Nat.castEmbedding := by
      simp only [Finset.map_map, succPosEmbedding_trans_shiftSliceEmbedding, Function.Embedding.trans_assoc]
    have hmapA0 :
        (insert (succZero r) (J.1.map (succPosEmbedding r))).map
          (shiftSliceEmbedding n r k).toEmbedding =
        (consShift n (J.1.map k.toEmbedding)).map Nat.castEmbedding := by
      rw [Finset.map_insert, hmapA, consShift, Finset.map_insert]
      have h0 : (shiftSliceEmbedding n r k).toEmbedding (succZero r) = Nat.castEmbedding n := by
        change shiftSliceEmbedding n r k (succZero r) = (n : ℤ)
        exact shiftSliceEmbedding_apply_zero n r k
      rw [h0]
    have hNT : ∀ N : NegativeSet,
        (negativeInFinset hr1 N).map (shiftSliceEmbedding n r k).toEmbedding = N.1 :=
      fun N => map_negativeInFinset hr1
        (fun z hz => shiftSliceEmbedding_apply_of_neg n r k hz) N
    apply Prod.ext
    · dsimp only [proj]
      rw [hmapA0]
      rfl
    · apply Prod.ext
      · funext N
        dsimp only [proj]
        rw [Finset.map_union, hNT N, hmapA]
        rfl
      · funext N
        dsimp only [proj]
        rw [Finset.map_union, hNT N, hmapA0]
        rfl
  change IdentDistrib
    (fun ω (J : SetIndex (Fin r) ⊤) =>
      proj (fun K : SetIndex (BelowSucc r) ⊤ =>
        X (K.1.map (shiftSliceEmbedding n r p).toEmbedding) ω) J)
    (fun ω (J : SetIndex (Fin r) ⊤) =>
      proj (fun K : SetIndex (BelowSucc r) ⊤ =>
        X (K.1.map (shiftSliceEmbedding n r q).toEmbedding) ω) J) P P at hdist
  rw [hcomp_eq p, hcomp_eq q] at hdist
  exact hdist

/-! ### The σ-fields entering the conditional independence statement -/

private abbrev TailSet (n : ℕ) := {K : Finset ℤ // ∀ k ∈ K, (n : ℤ) ≤ k}
private abbrev CompSet (n : ℕ) := {K : Finset ℤ // ¬ ∀ k ∈ K, (n : ℤ) ≤ k}

/-- The σ-field of the entries of `X` on the sets of integers `≥ n`. -/
@[instance_reducible] private noncomputable def tailField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (K : Finset ℤ) (_ : ∀ k ∈ K, (n : ℤ) ≤ k), MeasurableSpace.comap (X K) inferInstance

/-- The σ-field of the entries of `X` on the sets with an element `< n`. -/
@[instance_reducible] private noncomputable def compField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (K : Finset ℤ) (_ : ¬ ∀ k ∈ K, (n : ℤ) ≤ k), MeasurableSpace.comap (X K) inferInstance

/-- The σ-field of the array `minSlice X n`. -/
@[instance_reducible] private noncomputable def minField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ J : Finset ℕ, MeasurableSpace.comap (minSlice X n J) inferInstance

/-- The σ-field of the array `minNegativeSlice X n`. -/
@[instance_reducible] private noncomputable def negativeField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ J : Finset ℕ, MeasurableSpace.comap (minNegativeSlice X n J) inferInstance

/-- The σ-field of the entries of `X` that are not in the array `minSlice X n`. -/
@[instance_reducible] private noncomputable def otherField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (K : Finset ℤ) (_ : ∀ J : Finset ℕ, K ≠ (consShift n J).map Nat.castEmbedding),
    MeasurableSpace.comap (X K) inferInstance

/-- The σ-field of the entries of `X` on the sets with a negative element and no element in
`[0, n)`. -/
@[instance_reducible] private noncomputable def negativeGeneratorField (X : Finset ℤ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (K : Finset ℤ) (_ : (∃ k ∈ K, k < 0) ∧ ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k),
    MeasurableSpace.comap (X K) inferInstance

private lemma measurable_negativeSlice {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (J : Finset ℕ) : Measurable (negativeSlice X J) := by
  rw [measurable_pi_iff]
  intro N
  exact hX (N.1 ∪ J.map Nat.castEmbedding)

private lemma measurable_minNegativeSlice {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (n : ℕ) (J : Finset ℕ) : Measurable (minNegativeSlice X n J) := by
  have h1 := measurable_negativeSlice hX (J.map (addRightEmbedding (n + 1)))
  have h2 := measurable_negativeSlice hX (consShift n J)
  exact h1.prodMk h2

private lemma negativeField_le_generator (X : Finset ℤ → Ω → S) (n : ℕ) :
    negativeField X n ≤ negativeGeneratorField X n := by
  classical
  apply iSup_le
  intro J
  let M1 : Finset ℕ := J.map (addRightEmbedding (n + 1))
  let M2 : Finset ℕ := consShift n J
  have hcomp (M : Finset ℕ) (hM : ∀ m ∈ M, n ≤ m) :
      MeasurableSpace.comap (negativeSlice X M) inferInstance ≤ negativeGeneratorField X n := by
    have hfun : (fun ω (N : NegativeSet) => X (N.1 ∪ M.map Nat.castEmbedding) ω) =
        negativeSlice X M := rfl
    rw [← hfun]
    rw [MeasurableSpace.comap_process_pi (fun (N : NegativeSet) (ω : Ω) =>
      X (N.1 ∪ M.map Nat.castEmbedding) ω)]
    refine iSup_le fun N => ?_
    refine le_iSup₂ (f := fun (K : Finset ℤ)
      (_ : (∃ k ∈ K, k < 0) ∧ ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance) (N.1 ∪ M.map Nat.castEmbedding) ?_
    refine ⟨?_, ?_⟩
    · rcases N.2.1 with ⟨k, hk⟩
      exact ⟨k, Finset.mem_union_left _ hk, N.2.2 k hk⟩
    · intro k hk
      rcases Finset.mem_union.mp hk with hkN | hkM
      · exact Or.inl (N.2.2 k hkN)
      · right
        rcases Finset.mem_map.mp hkM with ⟨m, hm, rfl⟩
        rw [Nat.castEmbedding_apply]
        exact_mod_cast hM m hm
  have hM1_ge : ∀ m ∈ M1, n ≤ m := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
    simp only [addRightEmbedding_apply]
    omega
  have hM2_ge : ∀ m ∈ M2, n ≤ m := by
    intro m hm
    exact (isLeast_consShift n J).2 (by simpa [M2] using hm)
  have hpair : MeasurableSpace.comap
      (fun ω => (negativeSlice X M1 ω, negativeSlice X M2 ω)) inferInstance ≤
      negativeGeneratorField X n := by
    change MeasurableSpace.comap
      (fun ω => (negativeSlice X M1 ω, negativeSlice X M2 ω))
      (MeasurableSpace.prod inferInstance inferInstance) ≤ negativeGeneratorField X n
    rw [MeasurableSpace.comap_prodMk]
    exact sup_le (hcomp M1 hM1_ge) (hcomp M2 hM2_ge)
  exact hpair

private lemma generator_le_negativeField (X : Finset ℤ → Ω → S) (n : ℕ) :
    negativeGeneratorField X n ≤ negativeField X n := by
  classical
  refine iSup₂_le fun K hK => ?_
  obtain ⟨⟨N, M⟩, hKM, _⟩ := (existsUnique_eq_union_iff_exists_lt_zero K).2 hK.1
  have hMge : ∀ m ∈ M, n ≤ m := by
    intro m hm
    have hmemK : (m : ℤ) ∈ K := by
      rw [hKM]
      exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨m, hm, by rw [Nat.castEmbedding_apply]⟩)
    rcases hK.2 (m : ℤ) hmemK with hlt | hge
    · exact (Nat.cast_nonneg m).not_gt hlt |>.elim
    · exact_mod_cast hge
  by_cases hnM : n ∈ M
  · obtain ⟨J, hJ⟩ := (exists_eq_consShift_iff M n).2 ⟨hnM, hMge⟩
    have hcomp : (fun ω => X K ω) =
        (fun p : (NegativeSet → S) × (NegativeSet → S) => p.2 N) ∘
          minNegativeSlice X n J := by
      funext ω
      simp [minNegativeSlice, negativeSlice, hKM, hJ]
    have hmeas : Measurable
        (fun p : (NegativeSet → S) × (NegativeSet → S) => p.2 N) :=
      (measurable_pi_apply N).comp measurable_snd
    have hle := MeasurableSpace.comap_le_comap_of_eq_comp
      (f := minNegativeSlice X n J)
      (g := fun ω => X K ω)
      (fun p : (NegativeSet → S) × (NegativeSet → S) => p.2 N) hmeas hcomp
    exact hle.trans (le_iSup (fun J : Finset ℕ =>
      MeasurableSpace.comap (minNegativeSlice X n J) inferInstance) J)
  · obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, M = J.map (addRightEmbedding (n + 1)) :=
      (exists_map_addRightEmbedding_eq fun k hk ↦ lt_of_le_of_ne (hMge k hk) fun h ↦ hnM (h ▸ hk)).imp fun _ ↦ Eq.symm
    have hcomp : (fun ω => X K ω) =
        (fun p : (NegativeSet → S) × (NegativeSet → S) => p.1 N) ∘
          minNegativeSlice X n J := by
      funext ω
      simp [minNegativeSlice, negativeSlice, hKM, hJ]
    have hmeas : Measurable
        (fun p : (NegativeSet → S) × (NegativeSet → S) => p.1 N) :=
      (measurable_pi_apply N).comp measurable_fst
    have hle := MeasurableSpace.comap_le_comap_of_eq_comp
      (f := minNegativeSlice X n J)
      (g := fun ω => X K ω)
      (fun p : (NegativeSet → S) × (NegativeSet → S) => p.1 N) hmeas hcomp
    exact hle.trans (le_iSup (fun J : Finset ℕ =>
      MeasurableSpace.comap (minNegativeSlice X n J) inferInstance) J)

private lemma negativeField_eq_generator (X : Finset ℤ → Ω → S) (n : ℕ) :
    negativeField X n = negativeGeneratorField X n :=
  le_antisymm (negativeField_le_generator X n) (generator_le_negativeField X n)

private lemma exists_preimage_of_generator (n : ℕ) {K : Finset ℤ}
    (hneg : ∃ k ∈ K, k < 0)
    (hor : ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k) :
    ∃ K0 : Finset ℤ, ¬ (∀ k ∈ K0, (n : ℤ) ≤ k) ∧
      K0.map (shiftBelow n n).toEmbedding = K := by
  obtain ⟨K0, rfl⟩ := exists_finset_map_eq (f := (shiftBelow n n).toEmbedding) (K := K) fun k hk ↦ by
    rcases hor k hk with h | h
    · refine ⟨k + n, (shiftBelow_of_lt n (by omega)).trans (by omega)⟩
    · exact ⟨k, shiftBelow_of_le n h⟩
  refine ⟨K0, fun htail ↦ ?_, rfl⟩
  obtain ⟨k, hk, hkneg⟩ := hneg
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
  have h1 := htail j hj
  have h2 : shiftBelow n n j = j := shiftBelow_of_le n h1
  change shiftBelow n n j < 0 at hkneg
  omega

private lemma comap_map_shiftBelow_eq_generator (X : Finset ℤ → Ω → S)
    (n : ℕ) :
    MeasurableSpace.comap
      (fun ω (K : CompSet n) => X (K.1.map (shiftBelow n n).toEmbedding) ω)
      inferInstance = negativeGeneratorField X n := by
  classical
  apply le_antisymm
  · rw [MeasurableSpace.comap_process_pi (fun (K : CompSet n) (ω : Ω) =>
      X (K.1.map (shiftBelow n n).toEmbedding) ω)]
    refine iSup_le fun K => ?_
    have hKnot : ¬ ∀ k ∈ K.1, (n : ℤ) ≤ k := K.2
    have hex : ∃ k ∈ K.1, k < (n : ℤ) := by
      by_contra h
      push Not at h
      exact hKnot h
    have hclass : (∃ k ∈ K.1.map (shiftBelow n n).toEmbedding, k < 0) ∧
        ∀ k ∈ K.1.map (shiftBelow n n).toEmbedding,
          k < 0 ∨ (n : ℤ) ≤ k := by
      constructor
      · rcases hex with ⟨k, hkK, hklt⟩
        refine ⟨shiftBelow n n k, Finset.mem_map.mpr ⟨k, hkK, rfl⟩, ?_⟩
        rw [shiftBelow_of_lt n hklt]
        omega
      · intro k hk
        rcases Finset.mem_map.mp hk with ⟨y, hyK, rfl⟩
        by_cases hylt : y < (n : ℤ)
        · left
          change shiftBelow n n y < 0
          rw [shiftBelow_of_lt n hylt]
          omega
        · right
          change (n : ℤ) ≤ shiftBelow n n y
          rw [shiftBelow_of_le n (le_of_not_gt hylt)]
          exact le_of_not_gt hylt
    exact le_iSup₂ (f := fun (K : Finset ℤ)
      (_ : (∃ k ∈ K, k < 0) ∧ ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance)
      (K.1.map (shiftBelow n n).toEmbedding) hclass
  · refine iSup₂_le fun K hK => ?_
    obtain ⟨K0, hK0comp, hK0map⟩ := exists_preimage_of_generator n hK.1 hK.2
    have hfun : X K = (fun ω => X (K0.map (shiftBelow n n).toEmbedding) ω) := by
      funext ω
      rw [hK0map]
    rw [hfun]
    rw [MeasurableSpace.comap_process_pi (fun (K : CompSet n) (ω : Ω) =>
      X (K.1.map (shiftBelow n n).toEmbedding) ω)]
    exact le_iSup (fun K' : CompSet n =>
      MeasurableSpace.comap
        (fun ω => X (K'.1.map (shiftBelow n n).toEmbedding) ω) inferInstance)
      ⟨K0, hK0comp⟩

private lemma condIndepField_negative_tail_comp [IsProbabilityMeasure P]
    {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) (n : ℕ) :
    CondIndepField (negativeField X n) (tailField X n) (compField X n) P := by
  classical
  let p : ℤ ↪o ℤ := shiftBelow n n
  let ξ : Ω → (TailSet n → S) := fun ω K => X K.1 ω
  let η : Ω → (CompSet n → S) := fun ω K => X (K.1.map p.toEmbedding) ω
  let ζ : Ω → (CompSet n → S) := fun ω K => X K.1 ω
  have hξm : Measurable ξ := measurable_pi_iff.mpr fun K => hX K.1
  have hηm : Measurable η := measurable_pi_iff.mpr fun K => hX (K.1.map p.toEmbedding)
  have hζm : Measurable ζ := measurable_pi_iff.mpr fun K => hX K.1
  let proj : (SetIndex ℤ ⊤ → S) → (TailSet n → S) × (CompSet n → S) :=
    fun y => (fun K : TailSet n => y ⟨K.1, le_top⟩,
      fun K : CompSet n => y ⟨K.1, le_top⟩)
  have hproj : Measurable proj := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]
      intro K
      exact measurable_pi_apply (⟨K.1, le_top⟩ : SetIndex ℤ ⊤)
    · rw [measurable_pi_iff]
      intro K
      exact measurable_pi_apply (⟨K.1, le_top⟩ : SetIndex ℤ ⊤)
  have hdist_full := identDistrib_map_finset_of_isContractableOnSets hX hcon
    p (OrderEmbedding.id ℤ)
  have hdist_pair : IdentDistrib (fun ω => (ξ ω, η ω)) (fun ω => (ξ ω, ζ ω)) P P := by
    have h := hdist_full.comp hproj
    change IdentDistrib
      (fun ω => proj (fun K : SetIndex ℤ ⊤ => X (K.1.map p.toEmbedding) ω))
      (fun ω => proj (fun K : SetIndex ℤ ⊤ =>
        X (K.1.map (OrderEmbedding.id ℤ).toEmbedding) ω)) P P at h
    have hleft : (fun ω => proj (fun K : SetIndex ℤ ⊤ =>
          X (K.1.map p.toEmbedding) ω)) = fun ω => (ξ ω, η ω) := by
      funext ω
      apply Prod.ext
      · funext K
        dsimp only [proj, ξ, η]
        rw [show K.1.map p.toEmbedding = K.1 from finset_map_eq_self fun k hk ↦ shiftBelow_of_le n (K.2 k hk)]
      · funext K
        rfl
    have hright : (fun ω => proj (fun K : SetIndex ℤ ⊤ =>
          X (K.1.map (OrderEmbedding.id ℤ).toEmbedding) ω)) =
        fun ω => (ξ ω, ζ ω) := by
      have hid (K : Finset ℤ) : K.map (OrderEmbedding.id ℤ).toEmbedding = K := by
        ext x
        simp
      funext ω
      apply Prod.ext
      · funext K
        dsimp only [proj, ξ, ζ]
        rw [hid K.1]
      · funext K
        dsimp only [proj, ξ, ζ]
        rw [hid K.1]
    rw [hleft, hright] at h
    exact h
  have hξfield : MeasurableSpace.comap ξ inferInstance = tailField X n := by
    simpa [ξ, tailField] using comap_pi_subtype_eq_iSup
      (fun (K : Finset ℤ) (ω : Ω) => X K ω) (fun K : Finset ℤ => ∀ k ∈ K, (n : ℤ) ≤ k)
  have hζfield : MeasurableSpace.comap ζ inferInstance = compField X n := by
    simpa [ζ, compField] using comap_pi_subtype_eq_iSup
      (fun (K : Finset ℤ) (ω : Ω) => X K ω)
      (fun K : Finset ℤ => ¬ ∀ k ∈ K, (n : ℤ) ≤ k)
  have hηfield : MeasurableSpace.comap η inferInstance = negativeGeneratorField X n := by
    simpa [η, p] using comap_map_shiftBelow_eq_generator X n
  have hη_le_ζ : MeasurableSpace.comap η inferInstance ≤
      MeasurableSpace.comap ζ inferInstance := by
    change MeasurableSpace.comap (fun ω (K : CompSet n) => η ω K) inferInstance ≤
      MeasurableSpace.comap (fun ω (K : CompSet n) => ζ ω K) inferInstance
    rw [MeasurableSpace.comap_process_pi (fun (K : CompSet n) (ω : Ω) => η ω K),
      MeasurableSpace.comap_process_pi (fun (K : CompSet n) (ω : Ω) => ζ ω K)]
    refine iSup_le fun K => ?_
    have hKnot : ∃ k ∈ K.1, k < (n : ℤ) := by
      by_contra h
      push Not at h
      exact K.2 h
    rcases hKnot with ⟨k, hkK, hklt⟩
    have hnot : ¬ ∀ k ∈ K.1.map p.toEmbedding, (n : ℤ) ≤ k := by
      intro htail
      have hmem : p k ∈ K.1.map p.toEmbedding := Finset.mem_map.mpr ⟨k, hkK, rfl⟩
      have hge := htail (p k) hmem
      have hneg : p k < 0 := by
        rw [shiftBelow_of_lt n hklt]
        omega
      have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
      omega
    let K' : CompSet n := ⟨K.1.map p.toEmbedding, hnot⟩
    have hfun : (fun ω => η ω K) = (fun ω => ζ ω K') := rfl
    rw [hfun]
    exact le_iSup (fun K' : CompSet n =>
      MeasurableSpace.comap (fun ω => ζ ω K') inferInstance) K'
  have hci := Kallenberg.condIndepField_of_identDistrib_of_comap_le
    hξm hηm hζm hdist_pair hη_le_ζ
  rw [hηfield, hξfield, hζfield, ← negativeField_eq_generator] at hci
  exact hci

private lemma exists_eq_consShift_map_of_all_ge_of_mem {K : Finset ℤ} {n : ℕ}
    (hKtail : ∀ k ∈ K, (n : ℤ) ≤ k) (hnK : (n : ℤ) ∈ K) :
    ∃ J : Finset ℕ, K = (consShift n J).map Nat.castEmbedding := by
  obtain ⟨M, rfl⟩ := exists_map_natCastEmbedding_eq fun k hk ↦ (Nat.cast_nonneg n).trans (hKtail k hk)
  have hmem {k : ℕ} : (k : ℤ) ∈ M.map Nat.castEmbedding ↔ k ∈ M := Finset.mem_map' Nat.castEmbedding
  obtain ⟨J, rfl⟩ := (exists_eq_consShift_iff M n).2
    ⟨hmem.1 hnK, fun k hk ↦ by exact_mod_cast hKtail k (hmem.2 hk)⟩
  exact ⟨J, rfl⟩

private lemma negativeField_succ_le (X : Finset ℤ → Ω → S) (n : ℕ) :
    negativeField X (n + 1) ≤ negativeField X n := by
  rw [negativeField_eq_generator X (n + 1), negativeField_eq_generator X n]
  refine iSup₂_le fun K hK => ?_
  have hK' : (∃ k ∈ K, k < 0) ∧ ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k := by
    refine ⟨hK.1, fun k hk => ?_⟩
    rcases hK.2 k hk with hlt | hge
    · exact Or.inl hlt
    · right
      have hn : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_succ n
      omega
  exact le_iSup₂ (f := fun (K : Finset ℤ)
    (_ : (∃ k ∈ K, k < 0) ∧ ∀ k ∈ K, k < 0 ∨ (n : ℤ) ≤ k) =>
    MeasurableSpace.comap (X K) inferInstance) K hK'

private lemma negativeField_le_compField (X : Finset ℤ → Ω → S) (n : ℕ) :
    negativeField X n ≤ compField X n := by
  rw [negativeField_eq_generator X n]
  refine iSup₂_le fun K hK => ?_
  have hKnot : ¬ ∀ k ∈ K, (n : ℤ) ≤ k := by
    intro htail
    rcases hK.1 with ⟨k, hkK, hkneg⟩
    have hge := htail k hkK
    have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
    omega
  exact le_iSup₂ (f := fun (K : Finset ℤ) (_ : ¬ ∀ k ∈ K, (n : ℤ) ≤ k) =>
    MeasurableSpace.comap (X K) inferInstance) K hKnot

private lemma minField_le_tailField (X : Finset ℤ → Ω → S) (n : ℕ) :
    minField X n ≤ tailField X n := by
  apply iSup_le
  intro J
  have hKtail : ∀ k ∈ (consShift n J).map Nat.castEmbedding, (n : ℤ) ≤ k := by
    intro k hk
    rw [Finset.mem_map] at hk
    rcases hk with ⟨m, hm, rfl⟩
    rw [Nat.castEmbedding_apply]
    exact_mod_cast (isLeast_consShift n J).2 (by simpa using hm)
  exact le_iSup₂ (f := fun (K : Finset ℤ) (_ : ∀ k ∈ K, (n : ℤ) ≤ k) =>
    MeasurableSpace.comap (X K) inferInstance)
    ((consShift n J).map Nat.castEmbedding) hKtail

private lemma compField_succ_le_sup_minField (X : Finset ℤ → Ω → S) (n : ℕ) :
    compField X (n + 1) ≤ compField X n ⊔ minField X n := by
  classical
  refine iSup₂_le fun K hKnotsucc => ?_
  by_cases hKnot : ¬ ∀ k ∈ K, (n : ℤ) ≤ k
  · exact (le_iSup₂ (f := fun (K : Finset ℤ) (_ : ¬ ∀ k ∈ K, (n : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance) K hKnot).trans le_sup_left
  · push Not at hKnot
    have hKtail : ∀ k ∈ K, (n : ℤ) ≤ k := hKnot
    have hex : ∃ k ∈ K, k < ((n + 1 : ℕ) : ℤ) := by
      by_contra h
      push Not at h
      exact hKnotsucc h
    rcases hex with ⟨k, hkK, hklt⟩
    have hkn : k = (n : ℤ) := by
      have hle := hKtail k hkK
      have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by norm_num
      omega
    have hnmem : (n : ℤ) ∈ K := by rw [← hkn]; exact hkK
    obtain ⟨J, hKJ⟩ := exists_eq_consShift_map_of_all_ge_of_mem hKtail hnmem
    have hfun : X K = minSlice X n J := by
      rw [hKJ]
      rfl
    rw [hfun]
    exact (le_iSup (f := fun J : Finset ℕ =>
      MeasurableSpace.comap (minSlice X n J) inferInstance) J).trans le_sup_right

private lemma sup_compField_minField_le_succ (X : Finset ℤ → Ω → S) (n : ℕ) :
    compField X n ⊔ minField X n ≤ compField X (n + 1) := by
  refine sup_le ?_ ?_
  · refine iSup₂_le fun K hKnotn => ?_
    have hKnotsucc : ¬ ∀ k ∈ K, ((n + 1 : ℕ) : ℤ) ≤ k := by
      intro h
      apply hKnotn
      intro k hk
      have hle := h k hk
      have hcast : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_succ n
      omega
    exact le_iSup₂ (f := fun (K : Finset ℤ)
      (_ : ¬ ∀ k ∈ K, ((n + 1 : ℕ) : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance) K hKnotsucc
  · apply iSup_le
    intro J
    have hKnotsucc : ¬ ∀ k ∈ (consShift n J).map Nat.castEmbedding,
        ((n + 1 : ℕ) : ℤ) ≤ k := by
      intro h
      have hmem : (n : ℤ) ∈ (consShift n J).map Nat.castEmbedding :=
        Finset.mem_map.mpr ⟨n, Finset.mem_insert_self n _, by rw [Nat.castEmbedding_apply]⟩
      have hle := h (n : ℤ) hmem
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by norm_num
      omega
    exact le_iSup₂ (f := fun (K : Finset ℤ)
      (_ : ¬ ∀ k ∈ K, ((n + 1 : ℕ) : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance)
      ((consShift n J).map Nat.castEmbedding) hKnotsucc

private lemma compField_succ_eq_sup_minField (X : Finset ℤ → Ω → S) (n : ℕ) :
    compField X (n + 1) = compField X n ⊔ minField X n :=
  le_antisymm (compField_succ_le_sup_minField X n) (sup_compField_minField_le_succ X n)

private lemma otherField_le_compField_sup_tailField (X : Finset ℤ → Ω → S) (n : ℕ) :
    otherField X n ≤ compField X n ⊔ tailField X (n + 1) := by
  classical
  refine iSup₂_le fun K hKnotmin => ?_
  by_cases hKtail : ∀ k ∈ K, (n : ℤ) ≤ k
  · by_cases hnK : (n : ℤ) ∈ K
    · exfalso
      obtain ⟨J, hKJ⟩ := exists_eq_consShift_map_of_all_ge_of_mem hKtail hnK
      exact hKnotmin J hKJ
    · have hKtailnext : ∀ k ∈ K, ((n + 1 : ℕ) : ℤ) ≤ k := by
        intro k hk
        have hnk := hKtail k hk
        have hne : k ≠ (n : ℤ) := fun h => hnK (h ▸ hk)
        have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by norm_num
        omega
      exact (le_iSup₂ (f := fun (K : Finset ℤ)
        (_ : ∀ k ∈ K, ((n + 1 : ℕ) : ℤ) ≤ k) =>
        MeasurableSpace.comap (X K) inferInstance) K hKtailnext).trans le_sup_right
  · exact (le_iSup₂ (f := fun (K : Finset ℤ)
      (_ : ¬ ∀ k ∈ K, (n : ℤ) ≤ k) =>
      MeasurableSpace.comap (X K) inferInstance) K hKtail).trans le_sup_left

private lemma condIndepField_minField [IsProbabilityMeasure P] {X : Finset ℤ → Ω → S}
    (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) (n : ℕ) :
    CondIndepField (negativeField X n) (minField X n) (otherField X n) P := by
  have hneg_le_m : negativeField X n ≤ m := by
    rw [negativeField]
    exact iSup_le fun J ↦ (measurable_minNegativeSlice hX n J).comap_le
  have hmin_le_m : minField X n ≤ m := by
    rw [minField]
    exact iSup_le fun J ↦ (hX _).comap_le
  have hcomp_le_m : compField X n ≤ m := by
    rw [compField]
    exact iSup₂_le fun K _ ↦ (hX K).comap_le
  have htailnext_le_m : tailField X (n + 1) ≤ m := by
    rw [tailField]
    exact iSup₂_le fun K _ ↦ (hX K).comap_le
  have hneg_succ_le_m : negativeField X (n + 1) ≤ m := by
    rw [negativeField]
    exact iSup_le fun J ↦ (measurable_minNegativeSlice hX (n + 1) J).comap_le
  have hb_n := condIndepField_negative_tail_comp hX hcon n
  have hb_succ := condIndepField_negative_tail_comp hX hcon (n + 1)
  have hb_succ' : CondIndepField (negativeField X (n + 1)) (tailField X (n + 1))
      (compField X n ⊔ minField X n) P := by
    simpa [compField_succ_eq_sup_minField] using hb_succ
  have hci1_raw := ((Kallenberg.condIndepField_sup_iff
    hcomp_le_m hmin_le_m hneg_succ_le_m htailnext_le_m).1 hb_succ').2
  have hci1 : CondIndepField (compField X n) (tailField X (n + 1)) (minField X n) P := by
    have hle : negativeField X (n + 1) ≤ compField X n :=
      (negativeField_succ_le X n).trans (negativeField_le_compField X n)
    have h := hci1_raw
    rwa [sup_eq_right.mpr hle] at h
  have hci2 : CondIndepField (negativeField X n) (minField X n) (compField X n) P :=
    Kallenberg.Internal.Conditioning.condIndepField_mono (minField_le_tailField X n) le_rfl hb_n
  have hci1' : CondIndepField (compField X n) (minField X n) (tailField X (n + 1)) P :=
    Kallenberg.Internal.Conditioning.condIndepField_comm.1 hci1
  have hle_neg_comp : negativeField X n ≤ compField X n := negativeField_le_compField X n
  have hci1'' : CondIndepField (negativeField X n ⊔ compField X n)
      (minField X n) (tailField X (n + 1)) P := by
    rw [sup_eq_right.mpr hle_neg_comp]
    exact hci1'
  have hci_sup : CondIndepField (negativeField X n) (minField X n)
      (compField X n ⊔ tailField X (n + 1)) P :=
    (Kallenberg.condIndepField_sup_iff
      hcomp_le_m htailnext_le_m hneg_le_m hmin_le_m).2 ⟨hci2, hci1''⟩
  exact Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl
    (otherField_le_compField_sup_tailField X n) hci_sup

/-- [kallenberg2021], Lemma 28.15: let `X` be a contractable array on the set `ℤ̃` of all the
finite sets of integers. For the sets `J` of indices in `ℕ`, let `Y_J`, `X^n_J` and `Y^n_J` be
the arrays `negativeSlice`, `minSlice` and `minNegativeSlice`. Then the pair `(X, Y)` on `ℕ̃`
is contractable, all the pairs `(X^n, Y^n)` are contractable and have the same law, and `X^n`
is conditionally independent of the other entries of `X`, given `Y^n`. -/
theorem isContractableOnSets_and_condIndepField_minSlice [IsProbabilityMeasure P]
    {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) :
    IsContractableOnSets (fun (J : SetIndex ℕ ⊤) ω ↦
        (X (J.1.map Nat.castEmbedding) ω, negativeSlice X J ω)) P ∧
      (∀ n, IsContractableOnSets (fun (J : SetIndex ℕ ⊤) ω ↦
        (minSlice X n J ω, minNegativeSlice X n J ω)) P) ∧
      (∀ n n', IdentDistrib (fun ω (J : Finset ℕ) ↦
          (minSlice X n J ω, minNegativeSlice X n J ω))
        (fun ω (J : Finset ℕ) ↦ (minSlice X n' J ω, minNegativeSlice X n' J ω)) P P) ∧
      ∀ n, CondIndepField (⨆ J : Finset ℕ, MeasurableSpace.comap (minNegativeSlice X n J) inferInstance)
        (⨆ J : Finset ℕ, MeasurableSpace.comap (minSlice X n J) inferInstance)
        (⨆ (K : Finset ℤ) (_ : ∀ J : Finset ℕ, K ≠ (consShift n J).map Nat.castEmbedding),
          MeasurableSpace.comap (X K) inferInstance) P := by
  refine ⟨isContractableOnSets_pair_negativeSlice hX hcon, isContractableOnSets_minSlice hX hcon,
    identDistrib_minSlice hX hcon, ?_⟩
  intro n
  simpa only [negativeField, minField, otherField] using condIndepField_minField hX hcon n

end Kallenberg.Internal.Exchangeability
