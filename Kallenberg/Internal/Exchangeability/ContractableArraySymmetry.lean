/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results

Checks of contractable arrays; invariance under order embeddings of any ordered set.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArraySymmetry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-! ### Measurability of the entries, extension of finite increasing sequences -/

/-- The entries of a contractable array are almost everywhere measurable. -/
theorem aemeasurable_of_isContractableOnSets {T : Type*} [LinearOrder T] {d : ℕ∞}
    {X : SetIndex T d → Ω → S} (hX : IsContractableOnSets X P)
    (J : SetIndex T d) :
    AEMeasurable (fun ω => X J ω) P := by
  let n : ℕ := J.1.card
  let p : Fin n ↪o T := J.1.orderEmbOfFin rfl
  let J' : SetIndex (Fin n) d := ⟨Finset.univ, by simpa [n] using J.2⟩
  have hmap : J'.map p.toEmbedding = J := by
    apply Subtype.ext
    show Finset.univ.map p.toEmbedding = J.1
    exact Finset.map_orderEmbOfFin_univ J.1 rfl
  have hmem : (fun J'' : SetIndex (Fin n) d => J''.map p.toEmbedding) ∈
      Set.range fun (q : Fin n ↪o T) (J'' : SetIndex (Fin n) d) => J''.map q.toEmbedding :=
    ⟨p, rfl⟩
  have hdist := hX n _ hmem _ hmem
  have hae : AEMeasurable (fun ω (J'' : SetIndex (Fin n) d) => X (J''.map p.toEmbedding) ω) P :=
    hdist.aemeasurable_fst
  have haeJ' : AEMeasurable (fun ω => X (J'.map p.toEmbedding) ω) P :=
    hae.eval J'
  rwa [hmap] at haeJ'

/-- A finite increasing sequence of natural numbers is the beginning of an infinite one. -/
private lemma exists_orderEmbedding_fin_extend (n : ℕ) (k : Fin n ↪o ℕ) :
    ∃ K : ℕ ↪o ℕ, ∀ i : Fin n, K (i : ℕ) = (k i : ℕ) := by
  rcases n with _ | m
  · exact ⟨OrderEmbedding.id ℕ, fun i => Fin.elim0 i⟩
  · let f : ℕ → ℕ := fun i =>
      if h : i < m + 1 then (k ⟨i, h⟩ : ℕ)
      else (k ⟨m, by omega⟩ : ℕ) + 1 + (i - (m + 1))
    have hf : StrictMono f := by
      intro a b hab
      by_cases ha : a < m + 1
      · by_cases hb : b < m + 1
        · simp only [f, dite_eq_left ha, dite_eq_left hb]
          have hlt : (⟨a, ha⟩ : Fin (m + 1)) < ⟨b, hb⟩ := hab
          exact k.strictMono hlt
        · simp only [f, dite_eq_left ha, dite_eq_right hb]
          have hle : (⟨a, ha⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ := by
            simp [Fin.le_def]
            omega
          have h1 : (k ⟨a, ha⟩ : ℕ) ≤ k ⟨m, by omega⟩ := k.monotone hle
          omega
      · have hb : ¬ b < m + 1 := by omega
        simp only [f, dite_eq_right ha, dite_eq_right hb]
        omega
    refine ⟨OrderEmbedding.ofStrictMono f hf, fun i => ?_⟩
    simp only [OrderEmbedding.coe_ofStrictMono, f, dite_eq_left i.2]

/-! ### Invariance under order embeddings of any ordered set -/

/-- For a contractable array on `T̃^d` and two order embeddings `q, q' : T' ↪o T`, the arrays
`(X (J.map q))_J` and `(X (J.map q'))_J` indexed by `J ∈ T̃'^d` have the same law. -/
theorem identDistrib_map_of_isContractableOnSets {T T' : Type*} [LinearOrder T] [LinearOrder T']
    [IsProbabilityMeasure P] {d : ℕ∞}
    {X : SetIndex T d → Ω → S} (hX : IsContractableOnSets X P) (q q' : T' ↪o T)
    (hq : AEMeasurable (fun ω (J : SetIndex T' d) => X (J.map q.toEmbedding) ω) P)
    (hq' : AEMeasurable (fun ω (J : SetIndex T' d) => X (J.map q'.toEmbedding) ω) P) :
    IdentDistrib (fun ω (J : SetIndex T' d) => X (J.map q.toEmbedding) ω)
      (fun ω (J : SetIndex T' d) => X (J.map q'.toEmbedding) ω) P P := by
  classical
  refine (identDistrib_iff_forall_finset_identDistrib hq hq').mpr fun K => ?_
  let F : Finset T' := K.biUnion fun J => J.1
  let n : ℕ := F.card
  let k : Fin n ↪o T' := F.orderEmbOfFin rfl
  have hsub : ∀ J : K, ∀ x ∈ J.1.1, x ∈ Set.range k := fun J x hx ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨J.1, J.2, hx⟩)
  choose φ hφmap using fun J : K ↦ SetIndex.exists_map_eq k.toEmbedding (hsub J)
  have hmem_q : (fun J' : SetIndex (Fin n) d => J'.map (k.trans q).toEmbedding) ∈
      Set.range fun (p : Fin n ↪o T) (J' : SetIndex (Fin n) d) => J'.map p.toEmbedding :=
    ⟨k.trans q, rfl⟩
  have hmem_q' : (fun J' : SetIndex (Fin n) d => J'.map (k.trans q').toEmbedding) ∈
      Set.range fun (p : Fin n ↪o T) (J' : SetIndex (Fin n) d) => J'.map p.toEmbedding :=
    ⟨k.trans q', rfl⟩
  have hcontract := hX n _ hmem_q _ hmem_q'
  let u : (SetIndex (Fin n) d → S) → (K → S) := fun y J => y (φ J)
  have hu : Measurable u := by
    rw [measurable_pi_iff]
    intro J
    exact measurable_pi_apply (φ J)
  have hcomp := hcontract.comp hu
  have heq_left : (fun ω (J : K) => X ((φ J).map (k.trans q).toEmbedding) ω) =
      fun ω (J : K) => X (J.1.map q.toEmbedding) ω := by
    funext ω J
    congr 2
    calc
      (φ J).map (k.trans q).toEmbedding
          = ((φ J).map k.toEmbedding).map q.toEmbedding := by
            rw [SetIndex.map_map]
            rfl
      _ = J.1.map q.toEmbedding := by rw [hφmap J]
  have heq_right : (fun ω (J : K) => X ((φ J).map (k.trans q').toEmbedding) ω) =
      fun ω (J : K) => X (J.1.map q'.toEmbedding) ω := by
    funext ω J
    congr 2
    calc
      (φ J).map (k.trans q').toEmbedding
          = ((φ J).map k.toEmbedding).map q'.toEmbedding := by
            rw [SetIndex.map_map]
            rfl
      _ = J.1.map q'.toEmbedding := by rw [hφmap J]
  have hcomp' : IdentDistrib
      (fun ω (J : K) => X ((φ J).map (k.trans q).toEmbedding) ω)
      (fun ω (J : K) => X ((φ J).map (k.trans q').toEmbedding) ω) P P := by
    simpa only [Function.comp_def, u] using hcomp
  rw [heq_left, heq_right] at hcomp'
  exact hcomp'

section SymmetryChecks

variable {T : Type*} {d : ℕ∞}

/-- Check of `IsContractableOnSets`, for `T = ℕ`: the law is invariant under the infinite
subsequences. This is the definition of the book. -/
theorem isContractableOnSets_iff_forall_orderEmbedding [IsProbabilityMeasure P]
    {X : SetIndex ℕ d → Ω → S} :
    IsContractableOnSets X P ↔
      ∀ p : ℕ ↪o ℕ,
        IdentDistrib (fun ω J ↦ X (J.map p.toEmbedding) ω) (fun ω J ↦ X J ω) P P := by
  constructor
  · intro hX p
    have hmeas : ∀ J : SetIndex ℕ d, AEMeasurable (fun ω => X J ω) P :=
      fun J => aemeasurable_of_isContractableOnSets hX J
    have hq : AEMeasurable (fun ω (J : SetIndex ℕ d) => X (J.map p.toEmbedding) ω) P :=
      aemeasurable_pi_iff.mpr fun J => hmeas (J.map p.toEmbedding)
    have hq' : AEMeasurable
        (fun ω (J : SetIndex ℕ d) => X (J.map (OrderEmbedding.id ℕ).toEmbedding) ω) P :=
      aemeasurable_pi_iff.mpr fun J => by
        simpa [SetIndex.map] using hmeas J
    have hdist := identDistrib_map_of_isContractableOnSets hX p (OrderEmbedding.id ℕ) hq hq'
    simpa [SetIndex.map] using hdist
  · intro h n f hf g hg
    rcases hf with ⟨p, rfl⟩
    rcases hg with ⟨q, rfl⟩
    let inc : Fin n ↪o ℕ := Fin.valOrderEmb n
    obtain ⟨Pext, hPext⟩ := exists_orderEmbedding_fin_extend n p
    obtain ⟨Qext, hQext⟩ := exists_orderEmbedding_fin_extend n q
    have hincP : inc.toEmbedding.trans Pext.toEmbedding = p.toEmbedding := by
      ext i
      simpa [inc] using hPext i
    have hincQ : inc.toEmbedding.trans Qext.toEmbedding = q.toEmbedding := by
      ext i
      simpa [inc] using hQext i
    let u : (SetIndex ℕ d → S) → (SetIndex (Fin n) d → S) :=
      fun y J' => y (J'.map inc.toEmbedding)
    have hu : Measurable u := by
      rw [measurable_pi_iff]
      intro J'
      exact measurable_pi_apply (J'.map inc.toEmbedding)
    have hPdist : IdentDistrib
        (fun ω (J' : SetIndex (Fin n) d) => X (J'.map p.toEmbedding) ω)
        (fun ω (J' : SetIndex (Fin n) d) => X (J'.map inc.toEmbedding) ω) P P := by
      have hcomp := (h Pext).comp hu
      have heq : (fun ω (J' : SetIndex (Fin n) d) =>
            X ((J'.map inc.toEmbedding).map Pext.toEmbedding) ω) =
          fun ω (J' : SetIndex (Fin n) d) => X (J'.map p.toEmbedding) ω := by
        funext ω J'
        apply congrArg (fun K : SetIndex ℕ d => X K ω)
        apply Subtype.ext
        simp only [SetIndex.map]
        rw [Finset.map_map, hincP]
      have hcomp' : IdentDistrib
          (fun ω (J' : SetIndex (Fin n) d) => X ((J'.map inc.toEmbedding).map Pext.toEmbedding) ω)
          (fun ω (J' : SetIndex (Fin n) d) => X (J'.map inc.toEmbedding) ω) P P := hcomp
      rwa [heq] at hcomp'
    have hQdist : IdentDistrib
        (fun ω (J' : SetIndex (Fin n) d) => X (J'.map q.toEmbedding) ω)
        (fun ω (J' : SetIndex (Fin n) d) => X (J'.map inc.toEmbedding) ω) P P := by
      have hcomp := (h Qext).comp hu
      have heq : (fun ω (J' : SetIndex (Fin n) d) =>
            X ((J'.map inc.toEmbedding).map Qext.toEmbedding) ω) =
          fun ω (J' : SetIndex (Fin n) d) => X (J'.map q.toEmbedding) ω := by
        funext ω J'
        apply congrArg (fun K : SetIndex ℕ d => X K ω)
        apply Subtype.ext
        simp only [SetIndex.map]
        rw [Finset.map_map, hincQ]
      have hcomp' : IdentDistrib
          (fun ω (J' : SetIndex (Fin n) d) => X ((J'.map inc.toEmbedding).map Qext.toEmbedding) ω)
          (fun ω (J' : SetIndex (Fin n) d) => X (J'.map inc.toEmbedding) ω) P P := hcomp
      rwa [heq] at hcomp'
    exact hPdist.trans hQdist.symm

/-- Comparison of `IsContractableOnSets` with `IsContractable`, for the sets of one element. -/
theorem isContractable_of_isContractableOnSets [Preorder T]
    {X : SetIndex T (1 : ℕ) → Ω → S} (hX : IsContractableOnSets X P) :
    IsContractable (fun t : T ↦ X ⟨{t}, by simp⟩) P := by
  intro n f hf g hg
  let p : Fin n ↪o T := OrderEmbedding.ofStrictMono f hf
  let q : Fin n ↪o T := OrderEmbedding.ofStrictMono g hg
  have hmem_p : (fun J : SetIndex (Fin n) (1 : ℕ) => J.map p.toEmbedding) ∈
      Set.range fun (k : Fin n ↪o T) (J : SetIndex (Fin n) (1 : ℕ)) => J.map k.toEmbedding :=
    ⟨p, rfl⟩
  have hmem_q : (fun J : SetIndex (Fin n) (1 : ℕ) => J.map q.toEmbedding) ∈
      Set.range fun (k : Fin n ↪o T) (J : SetIndex (Fin n) (1 : ℕ)) => J.map k.toEmbedding :=
    ⟨q, rfl⟩
  have hcontract := hX n _ hmem_p _ hmem_q
  let u : (SetIndex (Fin n) (1 : ℕ) → S) → (Fin n → S) :=
    fun y i => y ⟨{i}, by simp⟩
  have hu : Measurable u := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply (X := fun _ : SetIndex (Fin n) (1 : ℕ) => S)
      (a := (⟨{i}, by simp⟩ : SetIndex (Fin n) (1 : ℕ)))
  have hcomp := hcontract.comp hu
  have hleft : (u ∘ fun ω (J : SetIndex (Fin n) (1 : ℕ)) => X (J.map p.toEmbedding) ω) =
      fun ω (i : Fin n) => X ⟨{f i}, by simp⟩ ω := by
    funext ω i
    simp only [Function.comp_apply, u]
    have hset : SetIndex.map p.toEmbedding (⟨{i}, by simp⟩ : SetIndex (Fin n) (1 : ℕ)) =
        (⟨{p i}, by simp⟩ : SetIndex T (1 : ℕ)) := by
      apply Subtype.ext
      simp [SetIndex.map]
    rw [hset]
    simp [p]
  have hright : (u ∘ fun ω (J : SetIndex (Fin n) (1 : ℕ)) => X (J.map q.toEmbedding) ω) =
      fun ω (i : Fin n) => X ⟨{g i}, by simp⟩ ω := by
    funext ω i
    simp only [Function.comp_apply, u]
    have hset : SetIndex.map q.toEmbedding (⟨{i}, by simp⟩ : SetIndex (Fin n) (1 : ℕ)) =
        (⟨{q i}, by simp⟩ : SetIndex T (1 : ℕ)) := by
      apply Subtype.ext
      simp [SetIndex.map]
    rw [hset]
    simp [q]
  rw [hleft, hright] at hcomp
  exact hcomp

/-- An exchangeable array on `T̃^d` is contractable. -/
theorem isContractableOnSets_of_isExchangeableOnSets [LinearOrder T]
    {X : SetIndex T d → Ω → S} (hX : IsExchangeableOnSets X P) :
    IsContractableOnSets X P := by
  intro n f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  obtain ⟨π, hπ⟩ :=
    Equiv.Perm.exists_extending_pair p.toEmbedding q.toEmbedding p.injective q.injective
  have hπemb : p.toEmbedding.trans π.toEmbedding = q.toEmbedding := by
    ext i
    simpa using hπ i
  have hmemπ : (fun J : SetIndex T d => J.map π.toEmbedding) ∈
      Set.range fun (e : Equiv.Perm T) (J : SetIndex T d) => J.map e.toEmbedding :=
    ⟨π, rfl⟩
  have hmem1 : (fun J : SetIndex T d => J) ∈
      Set.range fun (e : Equiv.Perm T) (J : SetIndex T d) => J.map e.toEmbedding := by
    refine ⟨1, ?_⟩
    funext J
    exact SetIndex.map_refl J
  have hdist : IdentDistrib (fun ω J => X (J.map π.toEmbedding) ω) (fun ω J => X J ω) P P :=
    hX _ hmemπ _ hmem1
  let u : (SetIndex T d → S) → (SetIndex (Fin n) d → S) :=
    fun y J' => y (J'.map p.toEmbedding)
  have hu : Measurable u := by
    rw [measurable_pi_iff]
    intro J'
    exact measurable_pi_apply (X := fun _ : SetIndex T d => S) (a := J'.map p.toEmbedding)
  have hcomp := hdist.comp hu
  have hleft : (u ∘ fun ω J => X (J.map π.toEmbedding) ω) =
      fun ω (J' : SetIndex (Fin n) d) => X (J'.map q.toEmbedding) ω := by
    funext ω J'
    simp only [Function.comp_apply, u]
    apply congrArg (fun K : SetIndex T d => X K ω)
    apply Subtype.ext
    simp only [SetIndex.map]
    rw [Finset.map_map, hπemb]
  have hright : (u ∘ fun ω J => X J ω) =
      fun ω (J' : SetIndex (Fin n) d) => X (J'.map p.toEmbedding) ω := by
    funext ω J'
    rfl
  rw [hleft, hright] at hcomp
  exact hcomp.symm

/-- [kallenberg2021], Theorem 28.1 (ii), the easy direction: the restriction of a jointly
exchangeable array to the increasing sequences is contractable. -/
theorem isContractableOnSets_of_isJointlyExchangeable [LinearOrder T]
    {X : TupleIndex T d → Ω → S} (hX : IsJointlyExchangeable X P) :
    IsContractableOnSets (fun J : SetIndex T d ↦ X J.toTupleIndex) P := by
  intro n f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  obtain ⟨π, hπ⟩ :=
    Equiv.Perm.exists_extending_pair p.toEmbedding q.toEmbedding p.injective q.injective
  have hmemπ : (fun k : TupleIndex T d => k.map π.toEmbedding) ∈
      Set.range fun (e : Equiv.Perm T) (k : TupleIndex T d) => k.map e.toEmbedding :=
    ⟨π, rfl⟩
  have hmem1 : (fun k : TupleIndex T d => k) ∈
      Set.range fun (e : Equiv.Perm T) (k : TupleIndex T d) => k.map e.toEmbedding := by
    refine ⟨1, ?_⟩
    funext k
    exact TupleIndex.map_refl k
  have hdist : IdentDistrib (fun ω k => X (k.map π.toEmbedding) ω) (fun ω k => X k ω) P P :=
    hX _ hmemπ _ hmem1
  let u : (TupleIndex T d → S) → (SetIndex (Fin n) d → S) :=
    fun y J' => y (J'.map p.toEmbedding).toTupleIndex
  have hu : Measurable u := by
    rw [measurable_pi_iff]
    intro J'
    exact measurable_pi_apply (X := fun _ : TupleIndex T d => S)
      (a := (J'.map p.toEmbedding).toTupleIndex)
  have hcomp := hdist.comp hu
  have hleft : (u ∘ fun ω k => X (k.map π.toEmbedding) ω) =
      fun ω (J' : SetIndex (Fin n) d) => X (J'.map q.toEmbedding).toTupleIndex ω := by
    funext ω J'
    simp only [Function.comp_apply, u]
    apply congrArg (fun K : TupleIndex T d => X K ω)
    rw [SetIndex.toTupleIndex_map, SetIndex.toTupleIndex_map, TupleIndex.map_map]
    exact congrArg (J'.toTupleIndex.map ·) (Function.Embedding.ext hπ)
  have hright : (u ∘ fun ω k => X k ω) =
      fun ω (J' : SetIndex (Fin n) d) => X (J'.map p.toEmbedding).toTupleIndex ω := by
    funext ω J'
    rfl
  rw [hleft, hright] at hcomp
  exact hcomp.symm

/-- Check of the difference between the two symmetries on `ℕ̃²`: for a U-sequence `ξ`, the array
`X_J = ξ_{max J}`, with `X_∅ = 0`, is contractable and not exchangeable. -/
theorem isContractableOnSets_max_and_not_isExchangeableOnSets {ξ : ℕ → Ω → I}
    (hξ : IsUniformFamily ξ P) :
    IsContractableOnSets (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) P ∧
      ¬ IsExchangeableOnSets (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) P := by
  have : IsProbabilityMeasure P := hξ.iIndepFun.isProbabilityMeasure
  let X : SetIndex ℕ (2 : ℕ) → Ω → I :=
    fun J ω => if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0
  change IsContractableOnSets X P ∧ ¬ IsExchangeableOnSets X P
  constructor
  · intro n f hf g hg
    rcases hf with ⟨p, rfl⟩
    rcases hg with ⟨q, rfl⟩
    let F : (Fin n → I) → (SetIndex (Fin n) (2 : ℕ) → I) :=
      fun x J => if h : J.1.Nonempty then x (J.1.max' h) else 0
    have hF_meas : Measurable F := by
      rw [measurable_pi_iff]
      intro J
      by_cases h : J.1.Nonempty
      · simp only [F, dite_eq_left h]
        exact measurable_pi_apply (X := fun _ : Fin n => I) (a := J.1.max' h)
      · simp only [F, dite_eq_right h]
        exact measurable_const
    have hξp_meas : ∀ p : Fin n ↪o ℕ, Measurable (fun ω (i : Fin n) => ξ (p i) ω) := by
      intro p
      rw [measurable_pi_iff]
      intro i
      exact hξ.measurable (p i)
    have hξp_law : ∀ p : Fin n ↪o ℕ, HasLaw (fun ω (i : Fin n) => ξ (p i) ω)
        (Measure.infinitePi fun _ : Fin n => volume) P := by
      intro p
      have hind := hξ.iIndepFun.precomp p.toEmbedding.injective
      exact hind.hasLaw_infinitePi (fun i => hξ.hasLaw (p i)) (hξp_meas p).aemeasurable
    have hX_map : ∀ (p : Fin n ↪o ℕ) (ω : Ω) (J : SetIndex (Fin n) (2 : ℕ)),
        X (J.map p.toEmbedding) ω = F (fun i => ξ (p i) ω) J := by
      intro p ω J
      by_cases h : J.1.Nonempty
      · have hmap : (J.map p.toEmbedding).1.Nonempty :=
          (Finset.map_nonempty (f := p.toEmbedding) (s := J.1)).mpr h
        simp only [X, F, dite_eq_left hmap, dite_eq_left h]
        have himage : (J.map p.toEmbedding).1 = J.1.image p := Finset.map_eq_image _ _
        simp only [himage, Finset.max'_image p.monotone]
      · have hmap : ¬ (J.map p.toEmbedding).1.Nonempty := by
          intro hm
          exact h (Finset.map_nonempty.mp hm)
        simp only [X, F, dite_eq_right hmap, dite_eq_right h]
    have hYp : ∀ p : Fin n ↪o ℕ,
        (fun ω (J : SetIndex (Fin n) (2 : ℕ)) => X (J.map p.toEmbedding) ω) =
          F ∘ (fun ω (i : Fin n) => ξ (p i) ω) := by
      intro p
      funext ω J
      exact hX_map p ω J
    have hdist_pq : IdentDistrib
        (fun ω (J : SetIndex (Fin n) (2 : ℕ)) => X (J.map p.toEmbedding) ω)
        (fun ω (J : SetIndex (Fin n) (2 : ℕ)) => X (J.map q.toEmbedding) ω) P P := by
      have hlaw := (hξp_law p).identDistrib (hξp_law q)
      have hcomp := hlaw.comp hF_meas
      rw [← hYp p, ← hYp q] at hcomp
      exact hcomp
    exact hdist_pq
  · intro hex
    let π : Equiv.Perm ℕ := Equiv.swap 0 1
    let J1 : SetIndex ℕ (2 : ℕ) := ⟨{1}, by simp⟩
    let J2 : SetIndex ℕ (2 : ℕ) := ⟨{0, 1}, by simp⟩
    have hmemπ : (fun J : SetIndex ℕ (2 : ℕ) => J.map π.toEmbedding) ∈
        Set.range fun (e : Equiv.Perm ℕ) (J : SetIndex ℕ (2 : ℕ)) => J.map e.toEmbedding :=
      ⟨π, rfl⟩
    have hmem1 : (fun J : SetIndex ℕ (2 : ℕ) => J) ∈
        Set.range fun (e : Equiv.Perm ℕ) (J : SetIndex ℕ (2 : ℕ)) => J.map e.toEmbedding := by
      refine ⟨1, ?_⟩
      funext J
      exact SetIndex.map_refl J
    have hdist : IdentDistrib (fun ω J => X (J.map π.toEmbedding) ω) (fun ω J => X J ω) P P :=
      hex _ hmemπ _ hmem1
    let u : (SetIndex ℕ (2 : ℕ) → I) → (I × I) := fun y => (y J1, y J2)
    have hu : Measurable u := by
      exact (measurable_pi_apply (X := fun _ : SetIndex ℕ (2 : ℕ) => I) (a := J1)).prodMk
        (measurable_pi_apply (X := fun _ : SetIndex ℕ (2 : ℕ) => I) (a := J2))
    have hpair := hdist.comp hu
    have hX_singleton : ∀ a : ℕ, X (⟨{a}, by simp⟩ : SetIndex ℕ (2 : ℕ)) = ξ a := by
      intro a
      funext ω
      dsimp only [X]
      have h : ({a} : Finset ℕ).Nonempty := Finset.singleton_nonempty a
      rw [dite_eq_left h, Finset.max'_singleton]
    have hX_pair : X (⟨{0, 1}, by simp⟩ : SetIndex ℕ (2 : ℕ)) = ξ 1 := by
      funext ω
      dsimp only [X]
      have h : ({0, 1} : Finset ℕ).Nonempty := by simp
      rw [dite_eq_left h, Finset.max'_pair]
      norm_num
    have hJ1map : J1.map π.toEmbedding = (⟨{0}, by simp⟩ : SetIndex ℕ (2 : ℕ)) := by
      apply Subtype.ext
      change ({1} : Finset ℕ).map π.toEmbedding = ({0} : Finset ℕ)
      ext x
      simp [π]
    have hJ2map : J2.map π.toEmbedding = (⟨{0, 1}, by simp⟩ : SetIndex ℕ (2 : ℕ)) := by
      apply Subtype.ext
      change ({0, 1} : Finset ℕ).map π.toEmbedding = ({0, 1} : Finset ℕ)
      ext x
      simp [π]
      exact or_comm
    have hleft_pair : (u ∘ fun ω J => X (J.map π.toEmbedding) ω) =
        fun ω => (ξ 0 ω, ξ 1 ω) := by
      funext ω
      simp only [Function.comp_apply, u, hJ1map, hJ2map]
      rw [hX_singleton 0, hX_pair]
    have hright_pair : (u ∘ fun ω J => X J ω) =
        fun ω => (ξ 1 ω, ξ 1 ω) := by
      funext ω
      simp only [Function.comp_apply, u]
      have h1 : J1 = (⟨{1}, by simp⟩ : SetIndex ℕ (2 : ℕ)) := rfl
      have h2 : J2 = (⟨{0, 1}, by simp⟩ : SetIndex ℕ (2 : ℕ)) := rfl
      rw [h1, h2, hX_singleton 1, hX_pair]
    rw [hleft_pair, hright_pair] at hpair
    have hdiag_zero : P {ω | ξ 0 ω = ξ 1 ω} = 0 := by
      simpa [ae_iff] using ae_ne_of_isUniformFamily hξ (zero_ne_one (α := ℕ))
    have hdiag_one : P {ω | ξ 1 ω = ξ 1 ω} = 1 := by
      have h : {ω | ξ 1 ω = ξ 1 ω} = Set.univ := by
        ext ω
        simp
      rw [h, measure_univ]
    have hEq := hpair.measure_mem_eq (s := Set.diagonal I) measurableSet_diagonal
    have hEq' : P {ω | ξ 0 ω = ξ 1 ω} = P {ω | ξ 1 ω = ξ 1 ω} := by
      simpa [Set.diagonal] using hEq
    rw [hdiag_zero, hdiag_one] at hEq'
    exact zero_ne_one hEq'

end SymmetryChecks

end Kallenberg.Internal.Exchangeability
