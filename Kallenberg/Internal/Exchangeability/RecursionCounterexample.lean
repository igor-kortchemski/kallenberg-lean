/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Internal.Exchangeability.RotatableUniformFamilies

/-! # Auxiliary results: a counterexample to the recursion lemma with a strict inequality

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u

namespace Kallenberg.Internal.Exchangeability

open Kallenberg.Internal.Conditioning

/-! ### Basic index and order-embedding helpers -/

/-- The one-point set `{i}` as an index in `ℕ̃¹`. -/
private def singletonIndex (i : ℕ) : SetIndex ℕ (1 : ℕ) := ⟨{i}, by simp⟩

/-- The order embedding of `ℕ` that fixes the integers `≤ n` and shifts the larger ones by `m`. -/
private def shiftAfter (n m : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun j ↦ if j ≤ n then j else j + m) fun a b hab ↦ by
    dsimp only
    split_ifs <;> omega

private lemma shiftAfter_of_le {n m j : ℕ} (hj : j ≤ n) : shiftAfter n m j = j := ite_eq_left hj

private lemma shiftAfter_of_lt {n m j : ℕ} (hj : n < j) : shiftAfter n m j = j + m :=
  ite_eq_right (not_le.2 hj)

private lemma map_empty {T T' : Type*} {d : ℕ∞} (p : T ↪ T') :
    (SetIndex.empty : SetIndex T d).map p = SetIndex.empty := by
  apply Subtype.ext
  simp [SetIndex.map, SetIndex.empty]

private lemma map_singleton_two {T T' : Type*} [DecidableEq T] [DecidableEq T'] (p : T ↪ T') (i : T) :
    ((SetIndex.single i : SetIndex T (2 : ℕ)).map p) = SetIndex.single (p i) := by
  apply Subtype.ext
  simp [SetIndex.map, SetIndex.single]

/-! ### The array `X` and the composed variables `U` -/

section MainProof

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The canonical array attached to a U-sequence, as in the statement. -/
private def maxArray (ξ : ℕ → Ω → I) : SetIndex ℕ (2 : ℕ) → Ω → I :=
  fun J ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0

private lemma measurable_maxArray {ξ : ℕ → Ω → I} (hξ : IsUniformFamily ξ P) (J : SetIndex ℕ (2 : ℕ)) :
    Measurable (maxArray ξ J) := by
  classical
  unfold maxArray
  by_cases h : J.1.Nonempty
  · have heq : (fun ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) = ξ (J.1.max' h) := by
      funext ω
      exact dite_eq_left h
    rw [heq]
    exact hξ.measurable (J.1.max' h)
  · have heq : (fun ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) = fun _ ↦ 0 := by
      funext ω
      exact dite_eq_right h
    rw [heq]
    exact measurable_const

private lemma maxArray_single {ξ : ℕ → Ω → I} (n : ℕ) :
    maxArray ξ (SetIndex.single n) = ξ n := by
  funext ω
  classical
  have h : ({n} : Finset ℕ).Nonempty := Finset.singleton_nonempty n
  simp [maxArray, SetIndex.single, h, Finset.max'_singleton]

private lemma maxArray_pair_zero {ξ : ℕ → Ω → I} {n : ℕ} :
    maxArray ξ (SetIndex.pair 0 n) = ξ n := by
  funext ω
  classical
  have h : ({0, n} : Finset ℕ).Nonempty := by simp
  simp [maxArray, SetIndex.pair, h]

/-! ### Extension of the pair to sets of two elements and shifts of the future -/

section Shift

variable {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- The pair `(X, η)` extended to an array on `ℕ̃²` by sending the entries of `η` at sets of two
elements to `0`. -/
private noncomputable def pairedArray (X : SetIndex ℕ (2 : ℕ) → Ω' → I) (η : SetIndex ℕ (1 : ℕ) → Ω' → I) :
    SetIndex ℕ (2 : ℕ) → Ω' → I × I :=
  fun J ω => (X J ω, if h : (J.1.card : ℕ∞) ≤ 1 then η ⟨J.1, h⟩ ω else 0)

private lemma measurable_pairedArray {X : SetIndex ℕ (2 : ℕ) → Ω' → I} {η : SetIndex ℕ (1 : ℕ) → Ω' → I}
    (hX : ∀ J, Measurable (X J)) (hη : ∀ K, Measurable (η K)) (J : SetIndex ℕ (2 : ℕ)) :
    Measurable (pairedArray X η J) := by
  classical
  unfold pairedArray
  refine Measurable.prodMk (hX J) ?_
  by_cases h : (J.1.card : ℕ∞) ≤ 1
  · have heq : (fun ω ↦ if h : (J.1.card : ℕ∞) ≤ 1 then η ⟨J.1, h⟩ ω else 0) = η ⟨J.1, h⟩ := by
      funext ω
      exact dite_eq_left h
    rw [heq]
    exact hη ⟨J.1, h⟩
  · have heq : (fun ω ↦ if h : (J.1.card : ℕ∞) ≤ 1 then η ⟨J.1, h⟩ ω else 0) = fun _ ↦ 0 := by
      funext ω
      exact dite_eq_right h
    rw [heq]
    exact measurable_const

private theorem isContractableOnSets_pairedArray {X : SetIndex ℕ (2 : ℕ) → Ω' → I}
    {η : SetIndex ℕ (1 : ℕ) → Ω' → I}
    (hpair : IsContractableOnSetsPair X η P') :
    IsContractableOnSets (pairedArray X η) P' := by
  classical
  intro n
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  let Φ : (SetIndex (Fin n) (2 : ℕ) → I) × (SetIndex (Fin n) (1 : ℕ) → I) →
      SetIndex (Fin n) (2 : ℕ) → I × I :=
    fun z J => (z.1 J, if h : (J.1.card : ℕ∞) ≤ 1 then z.2 ⟨J.1, h⟩ else 0)
  have hΦ : Measurable Φ := by
    rw [measurable_pi_iff]
    intro J
    refine Measurable.prodMk ((measurable_pi_apply J).comp measurable_fst) ?_
    by_cases h : (J.1.card : ℕ∞) ≤ 1
    · have heq : (fun z : (SetIndex (Fin n) (2 : ℕ) → I) × (SetIndex (Fin n) (1 : ℕ) → I) =>
          if h : (J.1.card : ℕ∞) ≤ 1 then z.2 ⟨J.1, h⟩ else 0) =
          fun z => z.2 ⟨J.1, h⟩ := by
        funext z
        exact dite_eq_left h
      rw [heq]
      exact (measurable_pi_apply (⟨J.1, h⟩ : SetIndex (Fin n) (1 : ℕ))).comp measurable_snd
    · have heq : (fun z : (SetIndex (Fin n) (2 : ℕ) → I) × (SetIndex (Fin n) (1 : ℕ) → I) =>
          if h : (J.1.card : ℕ∞) ≤ 1 then z.2 ⟨J.1, h⟩ else 0) = fun _ => 0 := by
        funext z
        exact dite_eq_right h
      rw [heq]
      exact measurable_const
  have hcomp := (hpair n p q).comp hΦ
  have heq_one (r : Fin n ↪o ℕ) :
      (Φ ∘ fun ω => (fun J : SetIndex (Fin n) (2 : ℕ) => X (J.map r.toEmbedding) ω,
          fun K : SetIndex (Fin n) (1 : ℕ) => η (K.map r.toEmbedding) ω)) =
        fun ω (J : SetIndex (Fin n) (2 : ℕ)) => pairedArray X η (J.map r.toEmbedding) ω := by
    funext ω J
    simp only [Function.comp_apply, Φ, pairedArray]
    by_cases h : (J.1.card : ℕ∞) ≤ 1
    · have h' : (((J.map r.toEmbedding).1.card : ℕ∞) ≤ 1) := by
        simpa [SetIndex.map] using h
      have hsub : (SetIndex.map r.toEmbedding (⟨J.1, h⟩ : SetIndex (Fin n) (1 : ℕ))) =
          (⟨(J.map r.toEmbedding).1, h'⟩ : SetIndex ℕ (1 : ℕ)) := by
        apply Subtype.ext
        rfl
      rw [dite_eq_left h, dite_eq_left h', hsub]
    · have h' : ¬ (((J.map r.toEmbedding).1.card : ℕ∞) ≤ 1) := by
        simpa [SetIndex.map] using h
      rw [dite_eq_right h, dite_eq_right h']
  rw [heq_one p, heq_one q] at hcomp
  exact hcomp

/-- The future of the uniform array after `n`, shifted by `s`: `η_∅` and the `η_{n + 1 + k + s}`. -/
private noncomputable def futureFamily (n : ℕ) (η : SetIndex ℕ (1 : ℕ) → Ω' → I) (s : ℕ) :
    Ω' → Option ℕ → I :=
  fun ω o =>
    match o with
    | none => η SetIndex.empty ω
    | some k => η (singletonIndex (n + 1 + k + s)) ω

/-- The measurable extraction of `X_{n}` and of the future entries from an array on `ℕ̃²`. -/
private noncomputable def extractFuture (n : ℕ) (z : SetIndex ℕ (2 : ℕ) → I × I) :
    I × (Option ℕ → I) :=
  ((z (SetIndex.single n)).1,
    fun o =>
      match o with
      | none => (z (SetIndex.empty : SetIndex ℕ (2 : ℕ))).2
      | some k => (z (SetIndex.single (n + 1 + k))).2)

private lemma measurable_extractFuture (n : ℕ) : Measurable (extractFuture n) := by
  unfold extractFuture
  refine Measurable.prodMk ((measurable_fst).comp (measurable_pi_apply (SetIndex.single n))) ?_
  rw [measurable_pi_iff]
  intro o
  cases o with
  | none =>
      exact measurable_snd.comp (measurable_pi_apply (SetIndex.empty : SetIndex ℕ (2 : ℕ)))
  | some k =>
      exact measurable_snd.comp (measurable_pi_apply (SetIndex.single (n + 1 + k)))

omit [MeasurableSpace Ω'] in
private lemma extractFuture_map_pairedArray {X : SetIndex ℕ (2 : ℕ) → Ω' → I}
    {η : SetIndex ℕ (1 : ℕ) → Ω' → I} (n s : ℕ) (q : ℕ ↪ ℕ)
    (hqn : q n = n) (hqfuture : ∀ k, q (n + 1 + k) = n + 1 + k + s) :
    (fun ω => extractFuture n (fun J : SetIndex ℕ (2 : ℕ) => pairedArray X η (J.map q) ω)) =
      fun ω => (X (SetIndex.single n) ω, futureFamily n η s ω) := by
  classical
  funext ω
  apply Prod.ext
  · simp only [extractFuture]
    rw [map_singleton_two q n, hqn]
    rfl
  · funext o
    cases o with
    | none =>
        simp only [extractFuture, futureFamily]
        rw [map_empty q]
        simp [pairedArray, SetIndex.empty]
    | some k =>
        simp only [extractFuture, futureFamily]
        rw [map_singleton_two q (n + 1 + k), hqfuture k]
        simp [pairedArray, SetIndex.single, singletonIndex]

private lemma eq_empty_or_singleton_of_mem_one (K : SetIndex ℕ (1 : ℕ)) :
    K = SetIndex.empty ∨ ∃ i : ℕ, K = singletonIndex i := by
  by_cases h : K.1.Nonempty
  · right
    have hcard_le : K.1.card ≤ 1 := by
      exact ENat.natCast_le_natCast.mp K.2
    have hcard_pos : 0 < K.1.card := Finset.card_pos.mpr h
    have hcard : K.1.card = 1 := le_antisymm hcard_le hcard_pos
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    exact ⟨i, Subtype.ext hi⟩
  · left
    apply Subtype.ext
    exact Finset.not_nonempty_iff_eq_empty.mp h

omit [MeasurableSpace Ω'] in
/-- The σ-field generated by the entries `η_K` with all elements of `K` larger than `n` is generated
by the single map `(η_∅, η_{n + 1}, η_{n + 2}, …)`. -/
private lemma futureField_eq_comap (n : ℕ) (η : SetIndex ℕ (1 : ℕ) → Ω' → I) :
    (⨆ (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j), MeasurableSpace.comap (η K) inferInstance) =
      MeasurableSpace.comap (futureFamily n η 0) inferInstance := by
  classical
  let Y : Ω' → Option ℕ → I := futureFamily n η 0
  change (⨆ (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j), MeasurableSpace.comap (η K) inferInstance) =
      MeasurableSpace.comap (fun ω o => Y ω o) inferInstance
  rw [MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · refine iSup₂_le fun K hK => ?_
    rcases eq_empty_or_singleton_of_mem_one K with rfl | ⟨i, rfl⟩
    · have hfun : (η (SetIndex.empty : SetIndex ℕ (1 : ℕ))) =
          fun ω => Y ω none := by
        funext ω
        simp [Y, futureFamily]
      rw [hfun]
      exact le_iSup (fun o => MeasurableSpace.comap (fun ω => Y ω o) inferInstance) none
    · have hi : n < i := hK i (by simp [singletonIndex])
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = n + 1 + k := ⟨i - (n + 1), by omega⟩
      have hfun : (η (singletonIndex (n + 1 + k))) =
          fun ω => Y ω (some k) := by
        funext ω
        simp [Y, futureFamily]
      rw [hfun]
      exact le_iSup (fun o => MeasurableSpace.comap (fun ω => Y ω o) inferInstance) (some k)
  · refine iSup_le fun o => ?_
    cases o with
    | none =>
        have hfun : (fun ω => Y ω none) = η (SetIndex.empty : SetIndex ℕ (1 : ℕ)) := by
          funext ω
          simp [Y, futureFamily]
        rw [hfun]
        exact le_iSup₂ (f := fun (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j) =>
          MeasurableSpace.comap (η K) inferInstance) (SetIndex.empty : SetIndex ℕ (1 : ℕ)) (by
            intro j hj
            simp [SetIndex.empty] at hj)
    | some k =>
        have hfun : (fun ω => Y ω (some k)) = η (singletonIndex (n + 1 + k)) := by
          funext ω
          simp [Y, futureFamily]
        rw [hfun]
        exact le_iSup₂ (f := fun (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j) =>
          MeasurableSpace.comap (η K) inferInstance) (singletonIndex (n + 1 + k)) (by
            intro j hj
            have hj' : j = n + 1 + k := by simpa [singletonIndex] using hj
            omega)

end Shift

/-! ### Conditional independence of independent blocks given a common independent block -/

section Blocks

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}

private lemma injective_futureIndex :
    Function.Injective (fun o : Option ℕ =>
      match o with
      | none => (SetIndex.empty : SetIndex ℕ (1 : ℕ))
      | some k => singletonIndex (k + 1)) := by
  intro a b h
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some k =>
          exfalso
          have hval := congrArg (fun K : SetIndex ℕ (1 : ℕ) => K.1) h
          simp [SetIndex.empty, singletonIndex] at hval
  | some a =>
      cases b with
      | none =>
          exfalso
          have hval := congrArg (fun K : SetIndex ℕ (1 : ℕ) => K.1) h
          simp [SetIndex.empty, singletonIndex] at hval
      | some b =>
          have hval : ({a + 1} : Finset ℕ) = {b + 1} := congrArg Subtype.val h
          have hpair : a + 1 = b + 1 := Finset.singleton_inj.mp hval
          exact congrArg Option.some (Nat.add_right_cancel hpair)

/-- Given a uniform family `η` on `ℕ̃¹`, the σ-fields `σ(η_∅, η_{k + 1})` are conditionally
independent given `σ(η_∅)`. -/
private theorem iCondIndepField_future_of_isUniformFamily {Ω' : Type u} [MeasurableSpace Ω']
    {P' : Measure Ω'} {η : SetIndex ℕ (1 : ℕ) → Ω' → I}
    (hη : IsUniformFamily η P') :
    iCondIndepField (MeasurableSpace.comap (η SetIndex.empty) inferInstance)
      (fun k : ℕ => MeasurableSpace.comap
        (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance) P' := by
  classical
  let hPprob : IsProbabilityMeasure P' := hη.iIndepFun.isProbabilityMeasure
  let G : MeasurableSpace Ω' := MeasurableSpace.comap (η SetIndex.empty) inferInstance
  let N : ℕ → MeasurableSpace Ω' := fun k =>
    MeasurableSpace.comap (η (singletonIndex (k + 1))) inferInstance
  have hG := (hη.measurable SetIndex.empty).comap_le
  have hN (k : ℕ) := (hη.measurable (singletonIndex (k + 1))).comap_le
  have hMind : iIndep (fun K : SetIndex ℕ (1 : ℕ) =>
      MeasurableSpace.comap (η K) inferInstance) P' :=
    (iIndepFun_iff_iIndep (fun _ : SetIndex ℕ (1 : ℕ) => (inferInstance : MeasurableSpace I)) η P').mp
      hη.iIndepFun
  let idx : Option ℕ → SetIndex ℕ (1 : ℕ) := fun o =>
    match o with
    | none => SetIndex.empty
    | some k => singletonIndex (k + 1)
  have hOpt : iIndep (fun o : Option ℕ => o.elim G N) P' := by
    have hpre := hMind.precomp (g := idx) injective_futureIndex
    have hfun : (fun o : Option ℕ => o.elim G N) =
        (fun K : SetIndex ℕ (1 : ℕ) => MeasurableSpace.comap (η K) inferInstance) ∘ idx := by
      funext o
      cases o <;> rfl
    rw [hfun]
    exact hpre
  have hmain := iCondIndepField_sup_of_iIndep hG hN hOpt
  change iCondIndepField G (fun k : ℕ => MeasurableSpace.comap
    (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance) P'
  have hfun : (fun k : ℕ => G ⊔ N k) = (fun k : ℕ => MeasurableSpace.comap
      (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance) := by
    funext k
    exact (MeasurableSpace.comap_prodMk (fun ω => η SetIndex.empty ω)
      (fun ω => η (singletonIndex (k + 1)) ω)).symm
  rw [hfun] at hmain
  exact hmain

end Blocks

/-! ### Measurable representatives of antitone families and the tail σ-field -/

section TailBounds

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}

/-- The σ-field of the shifted future after `n` is contained in the `M`-th tail of the blocks
`σ(η_∅, η_{k + 1})`. -/
private lemma futureFamily_comap_le_tailBlocks {Ω₁ : Type u} {η : SetIndex ℕ (1 : ℕ) → Ω₁ → I}
    (n M : ℕ) :
    MeasurableSpace.comap (futureFamily n η M) inferInstance ≤
      ⨆ k : ℕ, ⨆ (_ : M ≤ k), MeasurableSpace.comap
        (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance := by
  classical
  change MeasurableSpace.comap (fun ω o => futureFamily n η M ω o) inferInstance ≤ _
  rw [MeasurableSpace.comap_process_pi]
  refine iSup_le fun o => ?_
  cases o with
  | none =>
      let k₀ := M
      have hH : MeasurableSpace.comap (fun ω => η SetIndex.empty ω) inferInstance ≤
          MeasurableSpace.comap
            (fun ω => (η SetIndex.empty ω, η (singletonIndex (k₀ + 1)) ω)) inferInstance :=
        MeasurableSpace.comap_le_comap_of_eq_comp (fun p : I × I => p.1) measurable_fst
          (by funext ω; rfl)
      exact hH.trans (le_iSup₂ (f := fun k (_ : M ≤ k) => MeasurableSpace.comap
        (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance) k₀ le_rfl)
  | some k =>
      let k₀ := M + n + k
      have hk₀ : M ≤ k₀ := by omega
      have hidx : n + 1 + k + M = k₀ + 1 := by omega
      have hH : MeasurableSpace.comap (fun ω => η (singletonIndex (n + 1 + k + M)) ω) inferInstance ≤
          MeasurableSpace.comap
            (fun ω => (η SetIndex.empty ω, η (singletonIndex (k₀ + 1)) ω)) inferInstance := by
        rw [hidx]
        exact MeasurableSpace.comap_le_comap_of_eq_comp (fun p : I × I => p.2) measurable_snd
          (by funext ω; rfl)
      exact hH.trans (le_iSup₂ (f := fun k (_ : M ≤ k) => MeasurableSpace.comap
        (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance) k₀ hk₀)

/-- The intersection of the σ-fields of the shifted futures is contained in the tail σ-field of the
blocks. -/
private lemma futureFamily_iInf_le_tailBlocks {Ω₁ : Type u} {η : SetIndex ℕ (1 : ℕ) → Ω₁ → I}
    (n : ℕ) :
    (⨅ M : ℕ, MeasurableSpace.comap (futureFamily n η M) inferInstance) ≤
      ⨅ N : ℕ, ⨆ k : ℕ, ⨆ (_ : N ≤ k), MeasurableSpace.comap
        (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance := by
  refine le_iInf fun N => ?_
  exact (iInf_le (fun M => MeasurableSpace.comap (futureFamily n η M) inferInstance) N).trans
    (futureFamily_comap_le_tailBlocks n N)

/-- `futureFamily n η M` is antitone in the shift `M`, as a family of σ-fields. -/
private lemma futureFamily_comap_antitone {Ω₁ : Type u} {η : SetIndex ℕ (1 : ℕ) → Ω₁ → I}
    (n : ℕ) :
    Antitone (fun M : ℕ => MeasurableSpace.comap (futureFamily n η M) inferInstance) := by
  classical
  intro a b hab
  let φ : (Option ℕ → I) → (Option ℕ → I) := fun y o =>
    match o with
    | none => y none
    | some k => y (some (k + (b - a)))
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro o
    cases o with
    | none => exact measurable_pi_apply none
    | some k => exact measurable_pi_apply (some (k + (b - a)))
  have hfun : futureFamily n η b = φ ∘ futureFamily n η a := by
    funext ω o
    cases o with
    | none => rfl
    | some k =>
        simp only [Function.comp_apply, futureFamily, φ]
        rw [show n + 1 + k + b = n + 1 + (k + (b - a)) + a by omega]
  change MeasurableSpace.comap (futureFamily n η b) inferInstance ≤
    MeasurableSpace.comap (futureFamily n η a) inferInstance
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

end TailBounds

/-- For a contractable pair `(X, η)`, the pairs formed by the singleton entries `X_{1}`, `X_{2}` and
`η_∅` have the same law. -/
private lemma identDistrib_single_one_two {Ω₁ : Type u} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {X : SetIndex ℕ (2 : ℕ) → Ω₁ → I} {η : SetIndex ℕ (1 : ℕ) → Ω₁ → I}
    {U : ℕ → Ω₁ → I} (hpair : IsContractableOnSetsPair X η P₁)
    (hX1 : X (SetIndex.single 1) = U 1) (hX2 : X (SetIndex.single 2) = U 2) :
    IdentDistrib (fun ω => (U 1 ω, η SetIndex.empty ω))
      (fun ω => (U 2 ω, η SetIndex.empty ω)) P₁ P₁ := by
  classical
  let p : Fin 3 ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin 3 => (i : ℕ)) (fun a b hab => hab)
  let q : Fin 3 ↪o ℕ := OrderEmbedding.ofStrictMono
    (fun i : Fin 3 => if (i : ℕ) = 0 then 0 else (i : ℕ) + 1) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢)
  let extract : (SetIndex (Fin 3) (2 : ℕ) → I) × (SetIndex (Fin 3) (1 : ℕ) → I) → I × I :=
    fun z => (z.1 (SetIndex.single (1 : Fin 3)), z.2 (SetIndex.empty : SetIndex (Fin 3) (1 : ℕ)))
  have hextract : Measurable extract := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_pi_apply (X := fun _ : SetIndex (Fin 3) (2 : ℕ) => I)
        (a := SetIndex.single (1 : Fin 3))).comp measurable_fst
    · exact (measurable_pi_apply (X := fun _ : SetIndex (Fin 3) (1 : ℕ) => I)
        (a := SetIndex.empty)).comp measurable_snd
  have hcomp := (hpair 3 p q).comp hextract
  have hp1 : p (1 : Fin 3) = 1 := rfl
  have hq1 : q (1 : Fin 3) = 2 := by
    simp [q]
  have hleft : extract ∘ (fun ω => (fun J : SetIndex (Fin 3) (2 : ℕ) => X (J.map p.toEmbedding) ω,
      fun K : SetIndex (Fin 3) (1 : ℕ) => η (K.map p.toEmbedding) ω)) =
      fun ω => (U 1 ω, η SetIndex.empty ω) := by
    funext ω
    apply Prod.ext
    · simp only [Function.comp_apply, extract]
      rw [map_singleton_two p.toEmbedding (1 : Fin 3)]
      change X (SetIndex.single (p (1 : Fin 3))) ω = U 1 ω
      rw [hp1, hX1]
    · simp only [Function.comp_apply, extract]
      rw [map_empty p.toEmbedding]
  have hright : extract ∘ (fun ω => (fun J : SetIndex (Fin 3) (2 : ℕ) => X (J.map q.toEmbedding) ω,
      fun K : SetIndex (Fin 3) (1 : ℕ) => η (K.map q.toEmbedding) ω)) =
      fun ω => (U 2 ω, η SetIndex.empty ω) := by
    funext ω
    apply Prod.ext
    · simp only [Function.comp_apply, extract]
      rw [map_singleton_two q.toEmbedding (1 : Fin 3)]
      change X (SetIndex.single (q (1 : Fin 3))) ω = U 2 ω
      rw [hq1, hX2]
    · simp only [Function.comp_apply, extract]
      rw [map_empty q.toEmbedding]
  rw [hleft, hright] at hcomp
  exact hcomp

/-! ### The counterexample to the recursion lemma -/

/-- [kallenberg2021], Lemma 28.16, the reading with `K ⊂ {n + 1, n + 2, …}` does not hold for
`d = 2`: for a U-sequence `ξ`, let `X_J = ξ_{max J}` and `X_∅ = 0`. The array `X` is contractable,
but on no extension of the probability space is there a U-array `η` on `ℕ̃¹` such that `(X, η)` is
contractable and, for every `n`, the array `X^n` is conditionally independent of the other entries
of `X` and of `η`, given the `η_K` with `K ⊂ {n + 1, n + 2, …}`. -/
theorem not_exists_condIndepField_forall_lt_max {ξ : ℕ → Ω → I} (hξ : IsUniformFamily ξ P) :
    let X : SetIndex ℕ (2 : ℕ) → Ω → I := fun J ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : SetIndex ℕ (1 : ℕ) → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily η P' ∧
        IsContractableOnSetsPair (fun J ω ↦ X J (π ω)) η P' ∧
          ∀ n : ℕ, CondIndepField
            (⨆ (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j), MeasurableSpace.comap (η K) inferInstance)
            (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance)
            ((⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance) ⊔
              ⨆ K : SetIndex ℕ (1 : ℕ), MeasurableSpace.comap (η K) inferInstance) P' := by
  classical
  dsimp only
  rintro ⟨Ω', m', P', π, η, hP', hπ, hπsurj, hη, hpair, hci⟩
  let hP'inst : IsProbabilityMeasure P' := hP'
  let m'inst : MeasurableSpace Ω' := m'
  let U : ℕ → Ω' → I := fun n ω => ξ n (π ω)
  have hU : IsUniformFamily U P' := isUniformFamily_comp_measurePreserving hπ hξ
  let Xπ : SetIndex ℕ (2 : ℕ) → Ω' → I := fun J ω => maxArray ξ J (π ω)
  have hXπ_meas : ∀ J, Measurable (Xπ J) := fun J => (measurable_maxArray hξ J).comp hπ.measurable
  have hη_meas : ∀ K, Measurable (η K) := hη.measurable
  have hXπ_single : ∀ n, Xπ (SetIndex.single n) = U n := by
    intro n
    funext ω
    change maxArray ξ (SetIndex.single n) (π ω) = ξ n (π ω)
    rw [maxArray_single]
  have hXπ_pair : ∀ n, Xπ (SetIndex.pair 0 n) = U n := by
    intro n
    funext ω
    change maxArray ξ (SetIndex.pair 0 n) (π ω) = ξ n (π ω)
    rw [maxArray_pair_zero]
  have hZcon : IsContractableOnSets (pairedArray Xπ η) P' := isContractableOnSets_pairedArray hpair
  have hZmeas : ∀ J : SetIndex ℕ (2 : ℕ), Measurable (pairedArray Xπ η J) :=
    fun J => measurable_pairedArray hXπ_meas hη_meas J
  let G : MeasurableSpace Ω' := MeasurableSpace.comap (η SetIndex.empty) inferInstance
  let H : ℕ → MeasurableSpace Ω' := fun k =>
    MeasurableSpace.comap (fun ω => (η SetIndex.empty ω, η (singletonIndex (k + 1)) ω)) inferInstance
  let _ : MeasurableSpace Ω' := m'
  have hG_le : G ≤ m'inst := (hη.measurable SetIndex.empty).comap_le
  have hH_le : ∀ k, H k ≤ m'inst := fun k =>
    ((hη.measurable SetIndex.empty).prodMk (hη.measurable (singletonIndex (k + 1)))).comap_le
  have hFutureCI : iCondIndepField G H (mΩ := m'inst) P' := by
    have h := @iCondIndepField_future_of_isUniformFamily Ω' m'inst P' η hη
    simpa [G, H] using h
  have hT_le : (⨅ N : ℕ, ⨆ k : ℕ, ⨆ (_ : N ≤ k), H k) ≤ P'.completionWithin G hG_le :=
    Kallenberg.Internal.Martingale.iInf_iSup_le_completionWithin_of_iCondIndepField hG_le hH_le hFutureCI
  have completion_of_shift (n : ℕ) {F : (Option ℕ → I) → I} (hF_meas : Measurable F)
      (hF_shift : ∀ M, U n =ᵐ[P'] fun ω => F (futureFamily n η M ω)) :
      MeasurableSpace.comap (U n) inferInstance ≤ P'.completionWithin G hG_le := by
    intro A hA
    rcases hA with ⟨S, hS, rfl⟩
    let Ftail : ℕ → MeasurableSpace Ω' := fun M =>
      MeasurableSpace.comap (futureFamily n η M) inferInstance
    have hFanti : Antitone Ftail := futureFamily_comap_antitone (η := η) n
    let Bset : ℕ → Set Ω' := fun M => (fun ω => F (futureFamily n η M ω)) ⁻¹' S
    have hBmeas : ∀ M, MeasurableSet[Ftail M] (Bset M) := by
      intro M
      have hcomp : Measurable[Ftail M] (fun ω => F (futureFamily n η M ω)) :=
        hF_meas.comp (comap_measurable (futureFamily n η M))
      exact hcomp hS
    have hAB : ∀ M, (U n) ⁻¹' S =ᵐ[P'] Bset M := by
      intro M
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hF_shift M] with ω hω
      simp only [Bset, Set.mem_preimage]
      rw [hω]
    obtain ⟨C, hC_meas, hAC⟩ := exists_measurableSet_iInf_of_forall_ae_eq hFanti hBmeas hAB
    have hF_inf_le_T : (⨅ M, Ftail M) ≤ (⨅ N : ℕ, ⨆ k : ℕ, ⨆ (_ : N ≤ k), H k) := by
      simpa [Ftail, H] using futureFamily_iInf_le_tailBlocks (η := η) n
    have hF_inf_le_comp : (⨅ M, Ftail M) ≤ P'.completionWithin G hG_le :=
      hF_inf_le_T.trans hT_le
    have hC_comp : MeasurableSet[P'.completionWithin G hG_le] C := hF_inf_le_comp C hC_meas
    exact EventuallyMeasurableSet.congr hC_comp hAC
  have factor_of_completion (n : ℕ)
      (hcomp : MeasurableSpace.comap (U n) inferInstance ≤ P'.completionWithin G hG_le) :
      ∃ φ : I → I, Measurable φ ∧ U n =ᵐ[P'] fun ω => φ (η SetIndex.empty ω) := by
    have hmeas_comp : Measurable[P'.completionWithin G hG_le] (U n) :=
      Measurable.of_comap_le hcomp
    obtain ⟨g, hg_meas, hUg⟩ :=
      (MeasureTheory.Measure.measurable_completionWithin_iff G hG_le P' (U n)).1 hmeas_comp
    have hg_measG : Measurable[G] g := hg_meas
    have hg_measY : Measurable[MeasurableSpace.comap (η SetIndex.empty) inferInstance] g := by
      simpa [G] using hg_measG
    obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
      (Measurable.exists_eq_measurable_comp (f := η SetIndex.empty) hg_measY)
    refine ⟨φ, hφ_meas, ?_⟩
    have hφ_eq' : g =ᵐ[P'] fun ω => φ (η SetIndex.empty ω) := by
      simpa [Function.comp_def] using (Filter.EventuallyEq.of_eq hφ_eq)
    exact hUg.trans hφ_eq'
  have factor (n : ℕ) (hn : 1 ≤ n) :
      ∃ (F : (Option ℕ → I) → I) (φ : I → I), Measurable F ∧ Measurable φ ∧
        (∀ M, U n =ᵐ[P'] fun ω => F (futureFamily n η M ω)) ∧
        U n =ᵐ[P'] fun ω => φ (η SetIndex.empty ω) := by
    let Gn : MeasurableSpace Ω' :=
      ⨆ (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j), MeasurableSpace.comap (η K) inferInstance
    let A : MeasurableSpace Ω' :=
      ⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (Xπ K) inferInstance
    let B : MeasurableSpace Ω' :=
      ⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (Xπ K) inferInstance
    let EtaAll : MeasurableSpace Ω' := ⨆ K : SetIndex ℕ (1 : ℕ), MeasurableSpace.comap (η K) inferInstance
    let _ : MeasurableSpace Ω' := m'
    have hci_n : CondIndepField Gn A (B ⊔ EtaAll) (mΩ := m'inst) P' := by
      simpa only [Gn, A, B, EtaAll, Xπ, maxArray] using hci n
    have hU_le_A : MeasurableSpace.comap (U n) inferInstance ≤ A := by
      let K1 : SetIndex ℕ (2 : ℕ) := SetIndex.single n
      have hK1 : IsLeast (K1.1 : Set ℕ) n := by
        constructor
        · simp [K1, SetIndex.single]
        · intro b hb
          have hb' : b = n := by simpa [K1, SetIndex.single] using hb
          omega
      have hfun : Xπ K1 = U n := hXπ_single n
      have h := le_iSup₂ (f := fun (K : SetIndex ℕ (2 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n) =>
        MeasurableSpace.comap (Xπ K) inferInstance) K1 hK1
      simpa [A, hfun] using h
    have hU_le_B : MeasurableSpace.comap (U n) inferInstance ≤ B ⊔ EtaAll := by
      let K2 : SetIndex ℕ (2 : ℕ) := SetIndex.pair 0 n
      have hK2 : ¬ IsLeast (K2.1 : Set ℕ) n := by
        intro hleast
        have h0 : (0 : ℕ) ∈ (K2.1 : Set ℕ) := by simp [K2, SetIndex.pair]
        have hle : n ≤ 0 := hleast.2 h0
        omega
      have hfun : Xπ K2 = U n := hXπ_pair n
      have hBle : MeasurableSpace.comap (U n) inferInstance ≤ B := by
        have h := le_iSup₂ (f := fun (K : SetIndex ℕ (2 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n) =>
          MeasurableSpace.comap (Xπ K) inferInstance) K2 hK2
        simpa [B, hfun] using h
      exact hBle.trans le_sup_left
    have hGn_le : Gn ≤ m'inst := by
      refine iSup₂_le fun K _ => ?_
      exact (hη.measurable K).comap_le
    have hself : CondIndepField Gn (MeasurableSpace.comap (U n) inferInstance)
        (MeasurableSpace.comap (U n) inferInstance) (mΩ := m'inst) P' :=
      condIndepField_mono hU_le_A hU_le_B hci_n
    have hle_completion : MeasurableSpace.comap (U n) inferInstance ≤ P'.completionWithin Gn hGn_le :=
      (condIndepField_self_iff_le_completionWithin (hU.measurable n).comap_le hGn_le).1 hself
    have hGn_eq : Gn = MeasurableSpace.comap (futureFamily n η 0) inferInstance := by
      simpa [Gn] using futureField_eq_comap n η
    have hmeas_comp : Measurable[P'.completionWithin Gn hGn_le] (U n) :=
      Measurable.of_comap_le hle_completion
    obtain ⟨g, hg_meas, hUg⟩ :=
      (MeasureTheory.Measure.measurable_completionWithin_iff Gn hGn_le P' (U n)).1 hmeas_comp
    have hg_measY : Measurable[MeasurableSpace.comap (futureFamily n η 0) inferInstance] g := by
      rw [← hGn_eq]
      exact hg_meas
    obtain ⟨F, hF_meas, hFg⟩ :=
      (Measurable.exists_eq_measurable_comp (f := futureFamily n η 0) hg_measY)
    have hFae0' : U n =ᵐ[P'] F ∘ futureFamily n η 0 :=
      hUg.trans (Filter.EventuallyEq.of_eq hFg)
    have hFae0 : U n =ᵐ[P'] fun ω => F (futureFamily n η 0 ω) := by
      simpa [Function.comp_def] using hFae0'
    have hFshift : ∀ M, U n =ᵐ[P'] fun ω => F (futureFamily n η M ω) := by
      intro M
      let qMo : ℕ ↪o ℕ := shiftAfter n M
      let qIdo : ℕ ↪o ℕ := OrderEmbedding.id ℕ
      let qM : ℕ ↪ ℕ := qMo.toEmbedding
      let qId : ℕ ↪ ℕ := qIdo.toEmbedding
      have hqM_meas : @Measurable Ω' (SetIndex ℕ (2 : ℕ) → I × I) m'inst inferInstance
          (fun ω (J : SetIndex ℕ (2 : ℕ)) => pairedArray Xπ η (J.map qMo.toEmbedding) ω) :=
        measurable_pi_iff.mpr fun J => hZmeas (J.map qMo.toEmbedding)
      have hqId_meas : @Measurable Ω' (SetIndex ℕ (2 : ℕ) → I × I) m'inst inferInstance
          (fun ω (J : SetIndex ℕ (2 : ℕ)) => pairedArray Xπ η (J.map qIdo.toEmbedding) ω) :=
        measurable_pi_iff.mpr fun J => hZmeas (J.map qIdo.toEmbedding)
      have hqM_ae : AEMeasurable (_m := m'inst) (fun ω (J : SetIndex ℕ (2 : ℕ)) =>
          pairedArray Xπ η (J.map qMo.toEmbedding) ω) P' := hqM_meas.aemeasurable
      have hqId_ae : AEMeasurable (_m := m'inst) (fun ω (J : SetIndex ℕ (2 : ℕ)) =>
          pairedArray Xπ η (J.map qIdo.toEmbedding) ω) P' := hqId_meas.aemeasurable
      have hmap := identDistrib_map_of_isContractableOnSets hZcon qMo qIdo hqM_ae hqId_ae
      have hdist_raw := hmap.comp (measurable_extractFuture n)
      have hdist : IdentDistrib
          (fun ω => extractFuture n (fun J => pairedArray Xπ η (J.map qM) ω))
          (fun ω => extractFuture n (fun J => pairedArray Xπ η (J.map qId) ω)) P' P' := by
        simpa only [Function.comp_def, qM, qId] using hdist_raw
      have hqM_n : qM n = n := by
        change shiftAfter n M n = n
        exact shiftAfter_of_le le_rfl
      have hqM_future : ∀ k, qM (n + 1 + k) = n + 1 + k + M := by
        intro k
        change shiftAfter n M (n + 1 + k) = n + 1 + k + M
        exact shiftAfter_of_lt (by omega)
      have hqId_n : qId n = n := rfl
      have hqId_future : ∀ k, qId (n + 1 + k) = n + 1 + k + 0 := by
        intro k
        change n + 1 + k = n + 1 + k + 0
        omega
      have hleft_extract := extractFuture_map_pairedArray (X := Xπ) (η := η) n M qM hqM_n hqM_future
      have hright_extract := extractFuture_map_pairedArray (X := Xπ) (η := η) n 0 qId hqId_n hqId_future
      rw [hleft_extract, hright_extract] at hdist
      have hdist_pair : IdentDistrib (fun ω => (U n ω, futureFamily n η M ω))
          (fun ω => (U n ω, futureFamily n η 0 ω)) P' P' := by
        simpa [hXπ_single n] using hdist
      let E : Set (I × (Option ℕ → I)) := {p | p.1 = F p.2}
      have hEmeas : MeasurableSet E :=
        measurableSet_eq_fun measurable_fst (hF_meas.comp measurable_snd)
      have hF0_ae : ∀ᵐ ω ∂P', (U n ω, futureFamily n η 0 ω) ∈ E := by
        filter_upwards [hFae0] with ω hω
        exact hω
      have hFM_ae : ∀ᵐ ω ∂P', U n ω = F (futureFamily n η M ω) := by
        have h := hdist_pair.symm.ae_snd hEmeas hF0_ae
        simpa [E] using h
      exact hFM_ae
    have hcomp : MeasurableSpace.comap (U n) inferInstance ≤ P'.completionWithin G hG_le :=
      completion_of_shift n hF_meas hFshift
    obtain ⟨φ, hφ_meas, hφ_ae⟩ := factor_of_completion n hcomp
    exact ⟨F, φ, hF_meas, hφ_meas, hFshift, hφ_ae⟩
  obtain ⟨F1, φ1, hF1_meas, hφ1_meas, hF1_shift, hφ1_ae⟩ := factor 1 (by norm_num)
  obtain ⟨F2, φ2, hF2_meas, hφ2_meas, hF2_shift, hφ2_ae⟩ := factor 2 (by norm_num)
  have hpair12 : IdentDistrib (fun ω => (U 1 ω, η SetIndex.empty ω))
      (fun ω => (U 2 ω, η SetIndex.empty ω)) P' P' :=
    identDistrib_single_one_two hpair (hXπ_single 1) (hXπ_single 2)
  let f : Ω' → I × I := fun ω => (U 1 ω, η SetIndex.empty ω)
  let k2 : Ω' → I × I := fun ω => (U 2 ω, η SetIndex.empty ω)
  let g1 : Ω' → I × I := fun ω => (φ1 (η SetIndex.empty ω), η SetIndex.empty ω)
  let g2 : Ω' → I × I := fun ω => (φ2 (η SetIndex.empty ω), η SetIndex.empty ω)
  have hfg1 : f =ᵐ[P'] g1 := by
    filter_upwards [hφ1_ae] with ω hω
    exact Prod.ext hω rfl
  have hk2g2 : k2 =ᵐ[P'] g2 := by
    filter_upwards [hφ2_ae] with ω hω
    exact Prod.ext hω rfl
  have hg12 : IdentDistrib g1 g2 P' P' := by
    have h1 : IdentDistrib f g1 P' P' := IdentDistrib.of_ae_eq hpair12.aemeasurable_fst hfg1
    have h2 : IdentDistrib k2 g2 P' P' := IdentDistrib.of_ae_eq hpair12.aemeasurable_snd hk2g2
    exact h1.symm.trans (hpair12.trans h2)
  have hYlaw : HasLaw (η SetIndex.empty) volume P' := hη.hasLaw SetIndex.empty
  have hΦ1_meas : Measurable (fun x : I => (φ1 x, x)) := by
    simpa only [id_eq] using hφ1_meas.prodMk measurable_id
  have hΦ2_meas : Measurable (fun x : I => (φ2 x, x)) := by
    simpa only [id_eq] using hφ2_meas.prodMk measurable_id
  have hmap_eq : Measure.map (fun x : I => (φ1 x, x)) volume =
      Measure.map (fun x : I => (φ2 x, x)) volume := by
    have hmap_g1 : Measure.map g1 P' = Measure.map (fun x : I => (φ1 x, x)) volume := by
      calc
        Measure.map g1 P' = Measure.map ((fun x : I => (φ1 x, x)) ∘ (η SetIndex.empty)) P' := rfl
        _ = Measure.map (fun x : I => (φ1 x, x)) (Measure.map (η SetIndex.empty) P') :=
          (Measure.map_map hΦ1_meas (hη.measurable SetIndex.empty)).symm
        _ = Measure.map (fun x : I => (φ1 x, x)) volume := by rw [hYlaw.map_eq]
    have hmap_g2 : Measure.map g2 P' = Measure.map (fun x : I => (φ2 x, x)) volume := by
      calc
        Measure.map g2 P' = Measure.map ((fun x : I => (φ2 x, x)) ∘ (η SetIndex.empty)) P' := rfl
        _ = Measure.map (fun x : I => (φ2 x, x)) (Measure.map (η SetIndex.empty) P') :=
          (Measure.map_map hΦ2_meas (hη.measurable SetIndex.empty)).symm
        _ = Measure.map (fun x : I => (φ2 x, x)) volume := by rw [hYlaw.map_eq]
    rw [← hmap_g1, ← hmap_g2]
    exact hg12.map_eq
  let Sφ1 : Set (I × I) := {p | p.1 = φ1 p.2}
  have hSφ1_meas : MeasurableSet Sφ1 :=
    measurableSet_eq_fun measurable_fst (hφ1_meas.comp measurable_snd)
  have hvol_eq : volume {x : I | φ2 x = φ1 x} = 1 := by
    have h1 : (Measure.map (fun x : I => (φ1 x, x)) volume) Sφ1 = 1 := by
      rw [Measure.map_apply hΦ1_meas hSφ1_meas]
      have hpre : (fun x : I => (φ1 x, x)) ⁻¹' Sφ1 = Set.univ := by
        ext x
        simp [Sφ1]
      rw [hpre, measure_univ]
    rw [hmap_eq] at h1
    rw [Measure.map_apply hΦ2_meas hSφ1_meas] at h1
    have hpre : (fun x : I => (φ2 x, x)) ⁻¹' Sφ1 = {x : I | φ2 x = φ1 x} := by
      ext x
      simp [Sφ1]
    rwa [hpre] at h1
  have hvol_ae : ∀ᵐ x ∂volume, φ2 x = φ1 x := by
    rw [ae_iff]
    have hmeas_eq : MeasurableSet {x : I | φ2 x = φ1 x} :=
      measurableSet_eq_fun hφ2_meas hφ1_meas
    have hcompl : volume ({x : I | φ2 x = φ1 x}ᶜ) = 0 := by
      rw [measure_compl hmeas_eq (measure_ne_top volume _), hvol_eq, measure_univ]
      simp
    simpa [Set.compl_ofPred] using hcompl
  have hY_ae : ∀ᵐ ω ∂P', φ2 (η SetIndex.empty ω) = φ1 (η SetIndex.empty ω) := by
    have hvol_ae_map : ∀ᵐ x ∂(P'.map (η SetIndex.empty)), φ2 x = φ1 x := by
      rwa [hYlaw.map_eq]
    exact ae_of_ae_map (hη.measurable SetIndex.empty).aemeasurable hvol_ae_map
  have hUeq : U 1 =ᵐ[P'] U 2 := by
    filter_upwards [hφ1_ae, hφ2_ae, hY_ae] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hne : ∀ᵐ ω ∂P', U 1 ω ≠ U 2 ω :=
    ae_ne_of_isUniformFamily hU (i := 1) (j := 2) (by norm_num)
  have hfalse : ∀ᵐ ω ∂P', False := by
    filter_upwards [hne, hUeq] with ω h1 h2
    exact h1 h2
  have hzero : P' Set.univ = 0 := by
    simpa using (ae_iff (μ := P') (p := fun _ : Ω' => False)).1 hfalse
  have hne0 : P' Set.univ ≠ 0 := by
    rw [hP'.measure_univ]
    norm_num
  exact hne0 hzero

end MainProof

end Kallenberg.Internal.Exchangeability
