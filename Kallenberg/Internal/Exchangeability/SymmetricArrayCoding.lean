/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing

/-! # Auxiliary results: hats of arrays coded by symmetric functions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.InvariantCoding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg
namespace Internal.Exchangeability

section Targets

variable {T E F S : Type*} {d : ℕ∞}

/-- A symmetric coding function takes the same value on the hats of an array at two sequences with
the same set of components. -/
theorem apply_arrayHat_eq_of_toSetIndex_eq {f : CodingFamily E S} (hf : f.IsSymmetric) (x : SetIndex T d → E)
    {k k' : TupleIndex T d} (h : k.toSetIndex = k'.toSetIndex) :
    f k.length (arrayHat x k) = f k'.length (arrayHat x k') := by
  have hlen : k.length = k'.length := by rw [← TupleIndex.card_toSetIndex, h, TupleIndex.card_toSetIndex]
  obtain ⟨n, hn, e⟩ := k
  obtain ⟨n', hn', e'⟩ := k'
  obtain rfl : n = n' := hlen
  obtain ⟨p, rfl⟩ := exists_perm_trans_eq_of_map_univ_eq (k := e) (k' := e') (congrArg Subtype.val h)
  refine Eq.trans (congrArg (f n) (funext fun A ↦ congrArg x (Subtype.ext ?_))) (hf n p (arrayHat x ⟨n, hn', e'⟩))
  exact (Finset.map_map _ _ _).symm

/-- [kallenberg2021], Lemma 28.11 (i): if `y_J = f (x̂_J)` for every `J` in `T̃^d`, then
`ŷ_J = f̂ (x̂_J)` for every `J`. The statement is on arrays that are not random; for random arrays
it is applied for each `ω`. -/
theorem arrayHat_toTupleIndex_eq_hat [LinearOrder T] {f : CodingFamily E S} {x : SetIndex T d → E} {y : SetIndex T d → S}
    (h : ∀ J, y J = f J.toTupleIndex.length (arrayHat x J.toTupleIndex)) (J : SetIndex T d) :
    arrayHat y J.toTupleIndex = f.hat J.toTupleIndex.length (arrayHat x J.toTupleIndex) := by
  funext A
  let k := J.toTupleIndex
  let K : SetIndex (Fin k.length) d := ⟨A, le_trans (by simpa using Finset.card_le_univ A) k.length_le⟩
  have hK : (K.map k.toEmbedding).toTupleIndex = K.toTupleIndex.map k.toEmbedding :=
    SetIndex.toTupleIndex_map (J.1.orderEmbOfFin rfl) K
  change y (K.map k.toEmbedding) = _
  rw [h, hK]
  exact congrArg (f A.card) (funext fun B ↦ congrArg x (Subtype.ext (Finset.map_map _ _ _).symm))

/-- [kallenberg2021], Lemma 28.11 (ii): if `f` is symmetric and `y_k = f (x̂_k)` for every sequence
`k` in `T̂^(d)`, then `y_k` depends only on the set `k̃`, so that `y` is an array on `T̃^d` and
`ŷ_k` has a meaning, and `ŷ_k = f̂ (x̂_k)` for every `k`. -/
theorem arrayHat_eq_hat_of_isSymmetric [LinearOrder T] {f : CodingFamily E S} (hf : f.IsSymmetric) {x : SetIndex T d → E}
    {y : TupleIndex T d → S} (h : ∀ k, y k = f k.length (arrayHat x k)) :
    (∀ k, y k = y k.toSetIndex.toTupleIndex) ∧
      ∀ k, arrayHat (fun J ↦ y J.toTupleIndex) k = f.hat k.length (arrayHat x k) := by
  refine ⟨fun k ↦ ?_, fun k ↦ funext fun A ↦ ?_⟩
  · rw [h k, h k.toSetIndex.toTupleIndex]
    exact apply_arrayHat_eq_of_toSetIndex_eq hf x (toSetIndex_toTupleIndex _).symm
  · have hA : (A.card : ℕ∞) ≤ d := le_trans (by simpa using Finset.card_le_univ A) k.length_le
    let K : SetIndex T d := ⟨A.map k.toEmbedding, by simpa using hA⟩
    let kA : TupleIndex T d := ⟨A.card, hA, (A.orderEmbOfFin rfl).toEmbedding.trans k.toEmbedding⟩
    have hK : K.toTupleIndex.toSetIndex = kA.toSetIndex := by
      rw [toSetIndex_toTupleIndex]
      refine Subtype.ext ?_
      change A.map k.toEmbedding = Finset.univ.map ((A.orderEmbOfFin rfl).toEmbedding.trans k.toEmbedding)
      rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ]
    change y K.toTupleIndex = _
    rw [h]
    refine (apply_arrayHat_eq_of_toSetIndex_eq hf x hK).trans ?_
    exact congrArg (f A.card) (funext fun B ↦ congrArg x (Subtype.ext (Finset.map_map _ _ _).symm))

/-- [kallenberg2021], Lemma 28.11 (iii): if the coding functions `f` and `g` are symmetric, so is
`f ∘ ĝ`. -/
theorem codingFamily_isSymmetric_comp {f : CodingFamily F S} {g : CodingFamily E F} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    (f.comp g).IsSymmetric := by
  intro m p x
  change f m (g.hat m (fun A => x (A.map p.toEmbedding))) = f m (g.hat m x)
  refine Eq.trans (congrArg (f m) (funext fun J ↦ ?_)) (hf m p (g.hat m x))
  let k : TupleIndex (Fin m) ⊤ := ⟨J.card, le_top, (J.orderEmbOfFin rfl).toEmbedding.trans p.toEmbedding⟩
  let k' : TupleIndex (Fin m) ⊤ := ⟨(J.map p.toEmbedding).card, le_top, ((J.map p.toEmbedding).orderEmbOfFin rfl).toEmbedding⟩
  have hk : k.toSetIndex = k'.toSetIndex := by
    refine Subtype.ext ?_
    change Finset.univ.map ((J.orderEmbOfFin rfl).toEmbedding.trans p.toEmbedding) =
      Finset.univ.map ((J.map p.toEmbedding).orderEmbOfFin rfl).toEmbedding
    rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ, Finset.map_orderEmbOfFin_univ]
  exact Eq.trans (congrArg (g J.card) (funext fun A ↦ congrArg x (Finset.map_map _ _ _)))
    (apply_arrayHat_eq_of_toSetIndex_eq hg (fun A : SetIndex (Fin m) ⊤ ↦ x A.1) hk)

/-- [kallenberg2021], Lemma 28.11 (iv): if the array `ξ` on `T̃^d` is exchangeable and `f` is
symmetric, then the array `η_J = f (ξ̂_J)` is exchangeable, even together with `ξ`; the second part
is the case of the sets `J` with exactly `n` elements. The book says "symmetric" for "exchangeable".
-/
theorem isExchangeableOnSets_coding_of_isSymmetric [LinearOrder T] [MeasurableSpace E] [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {f : CodingFamily E S} (hfm : ∀ n, Measurable (f n)) (hf : f.IsSymmetric)
    {ξ : SetIndex T d → Ω → E} (hξ : IsExchangeableOnSets ξ P) :
    IsExchangeableOnSets (fun J ω ↦ (ξ J ω, f J.toTupleIndex.length (arrayHat (fun K ↦ ξ K ω) J.toTupleIndex))) P ∧
      ∀ (n : ℕ) (hn : (n : ℕ∞) ≤ d), IsInvariantInLaw
        (fun (J : {J : Finset T // J.card = n}) ω ↦
          f _ (arrayHat (fun K ↦ ξ K ω) (SetIndex.toTupleIndex (⟨J.1, J.2.symm ▸ hn⟩ : SetIndex T d))))
        (Set.range fun (p : Equiv.Perm T) (J : {J : Finset T // J.card = n}) ↦
          ⟨J.1.map p.toEmbedding, (Finset.card_map _).trans J.2⟩) P := by
  have hF : Measurable (fun x : SetIndex T d → E => fun J : SetIndex T d =>
      (x J, f J.toTupleIndex.length (arrayHat x J.toTupleIndex))) := by
    rw [measurable_pi_iff]
    intro J
    exact (measurable_pi_apply J).prodMk
      ((hfm J.toTupleIndex.length).comp (measurable_arrayHat J.toTupleIndex))
  have hcomm : ∀ (p : Equiv.Perm T) (x : SetIndex T d → E),
      (fun J : SetIndex T d =>
        (x (J.map p.toEmbedding),
          f (J.map p.toEmbedding).toTupleIndex.length
            (arrayHat x ((J.map p.toEmbedding).toTupleIndex))))
      = fun J : SetIndex T d =>
        ((fun K => x (K.map p.toEmbedding)) J,
          f J.toTupleIndex.length
            (arrayHat (fun K => x (K.map p.toEmbedding)) J.toTupleIndex)) := by
    intro p x
    funext J
    apply Prod.ext
    · rfl
    · change f (J.map p.toEmbedding).toTupleIndex.length
          (arrayHat x ((J.map p.toEmbedding).toTupleIndex)) =
        f J.toTupleIndex.length
          (arrayHat (fun K => x (K.map p.toEmbedding)) J.toTupleIndex)
      rw [arrayHat_map p.toEmbedding x J.toTupleIndex]
      exact apply_arrayHat_eq_of_toSetIndex_eq hf x (k' := J.toTupleIndex.map p.toEmbedding)
        (by rw [toSetIndex_toTupleIndex, TupleIndex.toSetIndex_map, toSetIndex_toTupleIndex])
  have hη : IsExchangeableOnSets
      (fun J ω => (ξ J ω, f J.toTupleIndex.length (arrayHat (fun K => ξ K ω) J.toTupleIndex))) P := by
    unfold IsExchangeableOnSets IsInvariantInLaw
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have hdist : IdentDistrib (fun ω (K : SetIndex T d) => ξ (K.map p.toEmbedding) ω)
        (fun ω (K : SetIndex T d) => ξ (K.map q.toEmbedding) ω) P P :=
      hξ (fun J => J.map p.toEmbedding) ⟨p, rfl⟩ (fun J => J.map q.toEmbedding) ⟨q, rfl⟩
    have hcomp := hdist.comp hF
    have hp : (fun ω (J : SetIndex T d) =>
        (ξ (J.map p.toEmbedding) ω,
          f (J.map p.toEmbedding).toTupleIndex.length
            (arrayHat (fun K => ξ K ω) ((J.map p.toEmbedding).toTupleIndex)))) =
        (fun x : SetIndex T d → E => fun J : SetIndex T d =>
          (x J, f J.toTupleIndex.length (arrayHat x J.toTupleIndex)))
          ∘ (fun ω (K : SetIndex T d) => ξ (K.map p.toEmbedding) ω) := by
      funext ω J
      exact congrFun (hcomm p (fun K => ξ K ω)) J
    have hq : (fun ω (J : SetIndex T d) =>
        (ξ (J.map q.toEmbedding) ω,
          f (J.map q.toEmbedding).toTupleIndex.length
            (arrayHat (fun K => ξ K ω) ((J.map q.toEmbedding).toTupleIndex)))) =
        (fun x : SetIndex T d → E => fun J : SetIndex T d =>
          (x J, f J.toTupleIndex.length (arrayHat x J.toTupleIndex)))
          ∘ (fun ω (K : SetIndex T d) => ξ (K.map q.toEmbedding) ω) := by
      funext ω J
      exact congrFun (hcomm q (fun K => ξ K ω)) J
    rw [hp, hq]
    exact hcomp
  refine ⟨hη, ?_⟩
  intro n hn
  let Idx := {J : Finset T // J.card = n}
  let ι : Idx → SetIndex T d := fun J => ⟨J.1, J.2.symm ▸ hn⟩
  let Tp : Equiv.Perm T → Idx → Idx := fun p J =>
    ⟨J.1.map p.toEmbedding, (Finset.card_map _).trans J.2⟩
  let η : SetIndex T d → Ω → E × S := fun J ω =>
    (ξ J ω, f J.toTupleIndex.length (arrayHat (fun K => ξ K ω) J.toTupleIndex))
  let Z : Idx → Ω → S := fun J ω =>
    f (SetIndex.toTupleIndex (ι J)).length
      (arrayHat (fun K => ξ K ω) (SetIndex.toTupleIndex (ι J)))
  have hZ : (fun (J : {J : Finset T // J.card = n}) (ω : Ω) =>
      f _ (arrayHat (fun K => ξ K ω)
        (SetIndex.toTupleIndex (⟨J.1, J.2.symm ▸ hn⟩ : SetIndex T d)))) = Z := by
    funext J ω
    rfl
  rw [hZ]
  change IsInvariantInLaw Z (Set.range fun (p : Equiv.Perm T) (J : Idx) => Tp p J) P
  unfold IsInvariantInLaw
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have hη_pq : IdentDistrib (fun ω (K : SetIndex T d) => η (K.map p.toEmbedding) ω)
      (fun ω (K : SetIndex T d) => η (K.map q.toEmbedding) ω) P P :=
    hη (fun J => J.map p.toEmbedding) ⟨p, rfl⟩ (fun J => J.map q.toEmbedding) ⟨q, rfl⟩
  have hR : Measurable (fun y : SetIndex T d → E × S => fun J : Idx => (y (ι J)).2) := by
    rw [measurable_pi_iff]
    intro J
    exact measurable_snd.comp (measurable_pi_apply (ι J))
  have hcomp := hη_pq.comp hR
  have hTp : ∀ (p : Equiv.Perm T) (J : Idx),
      (ι J).map p.toEmbedding = ι (Tp p J) := by
    intro p J
    apply Subtype.ext
    rfl
  have hleft : ((fun y : SetIndex T d → E × S => fun J : Idx => (y (ι J)).2) ∘
      (fun ω (K : SetIndex T d) => η (K.map p.toEmbedding) ω)) = fun ω J => Z (Tp p J) ω := by
    funext ω J
    change (η ((ι J).map p.toEmbedding) ω).2 = Z (Tp p J) ω
    rw [hTp p J]
  have hright : ((fun y : SetIndex T d → E × S => fun J : Idx => (y (ι J)).2) ∘
      (fun ω (K : SetIndex T d) => η (K.map q.toEmbedding) ω)) = fun ω J => Z (Tp q J) ω := by
    funext ω J
    change (η ((ι J).map q.toEmbedding) ω).2 = Z (Tp q J) ω
    rw [hTp q J]
  rw [hleft, hright] at hcomp
  exact hcomp

end Targets

end Internal.Exchangeability
end Kallenberg
