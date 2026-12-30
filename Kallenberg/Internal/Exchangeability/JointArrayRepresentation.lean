/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.EquivariantRandomization
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks
public import Kallenberg.Internal.Exchangeability.ArrayCodingInduction
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Kernel.Representation

/-! # Auxiliary results

Aldous, Hoover, Kallenberg: every jointly exchangeable array is representable.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayRecursion`.

* `hasUniformCoding_succ`: the induction step, from the sequences of at most `d` indices to those of
  at most `d + 1` indices.
* `hasUniformCoding_of_isJointlyExchangeable`: every jointly exchangeable array is representable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-! ### The coding that commutes with the permutations of the positions -/

section Permutations

variable {n : ℕ} {S : Type*}

/-- The permutations of the positions act on the families indexed by the permutations. -/
@[reducible] private def permFamilyAction : MulAction (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n) → S) where
  smul r x := fun p ↦ x (r⁻¹ * p)
  one_smul x := by
    funext p
    change x (1⁻¹ * p) = x p
    simp
  mul_smul r s x := by
    funext p
    change x ((r * s)⁻¹ * p) = x (s⁻¹ * (r⁻¹ * p))
    rw [mul_inv_rev, mul_assoc]

/-- The permutations of the positions act on the families indexed by the sets of positions. -/
@[reducible] private def permSubsetAction : MulAction (Equiv.Perm (Fin n)) (Finset (Fin n) → S) where
  smul r u := fun A ↦ u (A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding)
  one_smul u := by
    funext A
    have h : ((1 : Equiv.Perm (Fin n))⁻¹).toEmbedding = Function.Embedding.refl (Fin n) := by
      ext i
      rfl
    change u (A.map ((1 : Equiv.Perm (Fin n))⁻¹).toEmbedding) = u A
    rw [h, Finset.map_refl]
  mul_smul r s u := by
    funext A
    change u (A.map ((r * s)⁻¹ : Equiv.Perm (Fin n)).toEmbedding) =
      u ((A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding).map (s⁻¹ : Equiv.Perm (Fin n)).toEmbedding)
    rw [Finset.map_map]
    congr 2

/-- The coding `exists_measurable_smul_eq_of_identDistrib` for the group of the permutations of the
positions, with the actions written explicitly. -/
private theorem exists_measurable_coding_perm {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] {x : Ω → Equiv.Perm (Fin n) → S} {y : Ω → Finset (Fin n) → I}
    (hx : Measurable x) (hy : Measurable y)
    (hinv : ∀ r : Equiv.Perm (Fin n), IdentDistrib
      (fun ω ↦ (fun p ↦ x ω (r⁻¹ * p), fun A ↦ y ω (A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding))) (fun ω ↦ (x ω, y ω)) P P)
    (hfree : ∀ r : Equiv.Perm (Fin n), r ≠ 1 → ∀ᵐ ω ∂P, (fun A ↦ y ω (A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding)) ≠ y ω) :
    ∃ (f : (Finset (Fin n) → I) × I → Equiv.Perm (Fin n) → S) (b : (Equiv.Perm (Fin n) → S) × (Finset (Fin n) → I) × I → I),
      Measurable f ∧ Measurable b ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {x' : Ω' → Equiv.Perm (Fin n) → S}
        {y' : Ω' → Finset (Fin n) → I} {ϑ : Ω' → I},
        Measurable x' → Measurable y' → IdentDistrib (fun ω ↦ (x' ω, y' ω)) (fun ω ↦ (x ω, y ω)) P' P →
        Measurable ϑ → HasLaw ϑ volume P' → IndepFun ϑ (fun ω ↦ (x' ω, y' ω)) P' →
          HasLaw (fun ω ↦ b (x' ω, y' ω, ϑ ω)) volume P' ∧ IndepFun (fun ω ↦ b (x' ω, y' ω, ϑ ω)) y' P' ∧
            ∀ r : Equiv.Perm (Fin n), ∀ᵐ ω ∂P', (fun p ↦ x' ω (r⁻¹ * p)) =
              f (fun A ↦ y' ω (A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding), b (x' ω, y' ω, ϑ ω)) := by
  let a₁ : MulAction (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n) → S) := permFamilyAction
  let a₂ : MulAction (Equiv.Perm (Fin n)) (Finset (Fin n) → I) := permSubsetAction
  have h₁ : MeasurableConstSMul (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n) → S) :=
    ⟨fun r ↦ measurable_pi_iff.2 fun p ↦ measurable_pi_apply (r⁻¹ * p)⟩
  have h₂ : MeasurableConstSMul (Equiv.Perm (Fin n)) (Finset (Fin n) → I) :=
    ⟨fun r ↦ measurable_pi_iff.2 fun A ↦ measurable_pi_apply (A.map (r⁻¹ : Equiv.Perm (Fin n)).toEmbedding)⟩
  obtain ⟨f, b, hf, hb, -, h⟩ :=
    exists_measurable_smul_eq_of_identDistrib.{u, w} (G := Equiv.Perm (Fin n)) (P := P) hx hy hinv hfree
  exact ⟨f, b, hf, hb, fun hx' hy' hL hϑ hϑl hi ↦ h hx' hy' hL hϑ hϑl hi⟩

end Permutations

/-! ### The entries of lower order and the entries of a block -/

section Blocks

variable {T : Type*} {d n : ℕ}

/-- The entries of `x` on the sets of at most `d` components of `k`, completed by `0`. -/
private def lowHat (x : SetIndex T d → I) (k : Fin n ↪ T) : Finset (Fin n) → I :=
  fun A ↦ if h : (A.card : ℕ∞) ≤ d then x ⟨A.map k, by simpa using h⟩ else 0

private lemma lowHat_of_le (x : SetIndex T d → I) (k : Fin n ↪ T) {A : Finset (Fin n)} (h : (A.card : ℕ∞) ≤ d) :
    lowHat x k A = x ⟨A.map k, by simpa using h⟩ := dite_eq_left h

private lemma measurable_lowHat (k : Fin n ↪ T) : Measurable fun x : SetIndex T d → I ↦ lowHat x k := by
  refine measurable_pi_iff.2 fun A ↦ ?_
  by_cases h : (A.card : ℕ∞) ≤ d
  · simp only [lowHat, h, dite_true]
    exact measurable_pi_apply _
  · simp only [lowHat, h, dite_false]
    exact measurable_const

private lemma lowHat_map (x : SetIndex T d → I) (k : Fin n ↪ T) (q : Fin n ↪ Fin n) (A : Finset (Fin n)) :
    lowHat x k (A.map q) = lowHat x (q.trans k) A := by
  by_cases h : (A.card : ℕ∞) ≤ d
  · rw [lowHat_of_le x _ h, lowHat_of_le x k (by simpa using h)]
    congr 1
    exact Subtype.ext (Finset.map_map _ _ _)
  · have h' : ¬ ((A.map q).card : ℕ∞) ≤ d := by simpa using h
    simp only [lowHat, h, h', dite_false]

private lemma lowHat_perm (x : SetIndex T d → I) (k : Fin n ↪ T) (p : Equiv.Perm T) :
    lowHat (fun J ↦ x (J.map p.toEmbedding)) k = lowHat x (k.trans p.toEmbedding) := by
  funext A
  by_cases h : (A.card : ℕ∞) ≤ d
  · rw [lowHat_of_le _ _ h, lowHat_of_le _ _ h]
    congr 1
    exact Subtype.ext (Finset.map_map _ _ _)
  · simp only [lowHat, h, dite_false]

/-- A sequence of `d + 1` elements as an index of the array. -/
private def topTuple (k : Fin (d + 1) ↪ T) : TupleIndex T (d + 1 : ℕ) := ⟨d + 1, le_rfl, k⟩

/-- The entries of `x` on all the orderings of the sequence `k`. -/
private def blockHat {S : Type*} (x : TupleIndex T (d + 1 : ℕ) → S) (k : Fin (d + 1) ↪ T) : Equiv.Perm (Fin (d + 1)) → S :=
  fun p ↦ x (topTuple (p.toEmbedding.trans k))

private lemma measurable_blockHat {S : Type*} [MeasurableSpace S] (k : Fin (d + 1) ↪ T) :
    Measurable fun x : TupleIndex T (d + 1 : ℕ) → S ↦ blockHat x k :=
  measurable_pi_iff.2 fun p ↦ measurable_pi_apply (topTuple (p.toEmbedding.trans k))

/-- The sets of `d + 1` integers. -/
private abbrev TopSet (d : ℕ) : Type := {J : Finset ℕ // J.card = d + 1}

/-- The increasing enumeration of a set of `d + 1` integers. -/
private abbrev topEnum (J : TopSet d) : Fin (d + 1) ↪ ℕ := (J.1.orderEmbOfFin J.2).toEmbedding

/-- The set of the components of a sequence of `d + 1` integers. -/
private def topRange (k : Fin (d + 1) ↪ ℕ) : TopSet d := ⟨Finset.univ.map k, by simp⟩

/-- Every sequence is a permutation of the increasing enumeration of its components. -/
private lemma exists_perm_trans_topEnum (k : Fin (d + 1) ↪ ℕ) :
    ∃ r : Equiv.Perm (Fin (d + 1)), (r⁻¹ : Equiv.Perm (Fin (d + 1))).toEmbedding.trans (topEnum (topRange k)) = k := by
  obtain ⟨p, hp⟩ := exists_perm_trans_eq_of_map_univ_eq (k := k) (k' := topEnum (topRange k))
    (Finset.map_orderEmbOfFin_univ _ (topRange k).2).symm
  exact ⟨p⁻¹, by rwa [inv_inv]⟩

end Blocks

/-! ### The coding of the entries of the highest order -/

section Top

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  [StandardBorelSpace S] {d : ℕ}

/-- Step for [kallenberg2021], Theorem 28.1 (i): the coding of the entries of the highest order, on
a space that carries a uniform family `ϑ` independent of the array `X` and of the U-array `ξ`. -/
private theorem exists_coding_top {X : TupleIndex ℕ (d + 1 : ℕ) → Ω → S} {ξ : SetIndex ℕ d → Ω → I} {ϑ : TopSet d → Ω → I}
    (hX : ∀ k, Measurable (X k)) (hξ : IsUniformFamily ξ P) (hϑ : IsUniformFamily ϑ P)
    (hind : IndepFun (fun ω J ↦ ϑ J ω) (fun ω ↦ (fun k ↦ X k ω, fun J ↦ ξ J ω)) P)
    (hexch : ∀ p : Equiv.Perm ℕ,
      IdentDistrib (fun ω ↦ (fun k ↦ X (k.map p.toEmbedding) ω, fun J ↦ ξ (J.map p.toEmbedding) ω))
        (fun ω ↦ (fun k ↦ X k ω, fun J ↦ ξ J ω)) P P)
    (hci : ∀ k : Fin (d + 1) ↪ ℕ,
      CondIndepField
        (⨆ (J : SetIndex ℕ d) (_ : J.1 ⊆ Finset.univ.map k), MeasurableSpace.comap (ξ J) inferInstance)
        (⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 = Finset.univ.map k), MeasurableSpace.comap (X h) inferInstance)
        ((⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 ≠ Finset.univ.map k), MeasurableSpace.comap (X h) inferInstance) ⊔
          ⨆ J : SetIndex ℕ d, MeasurableSpace.comap (ξ J) inferInstance) P) :
    ∃ (F : (Finset (Fin (d + 1)) → I) × I → S) (ζ : TopSet d → Ω → I), Measurable F ∧ IsUniformFamily ζ P ∧
      IndepFun (fun ω J ↦ ξ J ω) (fun ω J ↦ ζ J ω) P ∧
      ∀ k : Fin (d + 1) ↪ ℕ, ∀ᵐ ω ∂P, X (topTuple k) ω = F (lowHat (fun J ↦ ξ J ω) k, ζ (topRange k) ω) := by
  have hXm : Measurable fun ω k ↦ X k ω := measurable_pi_iff.2 hX
  have hξm : Measurable fun ω J ↦ ξ J ω := measurable_pi_iff.2 hξ.measurable
  let x (k : Fin (d + 1) ↪ ℕ) (ω : Ω) : Equiv.Perm (Fin (d + 1)) → S := blockHat (fun h ↦ X h ω) k
  let y (k : Fin (d + 1) ↪ ℕ) (ω : Ω) : Finset (Fin (d + 1)) → I := lowHat (fun J ↦ ξ J ω) k
  have hx (k) : Measurable (x k) := (measurable_blockHat k).comp hXm
  have hy (k) : Measurable (y k) := (measurable_lowHat k).comp hξm
  have hxr (k) (r : Equiv.Perm (Fin (d + 1))) (ω) :
      (fun p ↦ x k ω (r⁻¹ * p)) = x ((r⁻¹ : Equiv.Perm (Fin (d + 1))).toEmbedding.trans k) ω := rfl
  have hyr (k) (r : Equiv.Perm (Fin (d + 1))) (ω) :
      (fun A : Finset (Fin (d + 1)) ↦ y k ω (A.map (r⁻¹ : Equiv.Perm (Fin (d + 1))).toEmbedding)) =
        y ((r⁻¹ : Equiv.Perm (Fin (d + 1))).toEmbedding.trans k) ω := by
    funext A
    exact lowHat_map _ _ _ _
  -- the law of a block does not depend on the block
  have hlaw (k k' : Fin (d + 1) ↪ ℕ) : IdentDistrib (fun ω ↦ (x k ω, y k ω)) (fun ω ↦ (x k' ω, y k' ω)) P P := by
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair k' k k'.injective k.injective
    have hk : k'.trans p.toEmbedding = k := Function.Embedding.ext hp
    have h1 := (hexch p).comp (u := fun z : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦ (blockHat z.1 k', lowHat z.2 k'))
      (((measurable_blockHat k').comp measurable_fst).prodMk ((measurable_lowHat k').comp measurable_snd))
    have h2 (ω : Ω) : blockHat (fun h ↦ X (h.map p.toEmbedding) ω) k' = x k ω := by
      rw [← hk]
      rfl
    have h3 (ω : Ω) : lowHat (fun J ↦ ξ (J.map p.toEmbedding) ω) k' = y k ω := by
      rw [← hk]
      exact lowHat_perm (fun J ↦ ξ J ω) k' p
    simpa only [Function.comp_def, h2, h3] using h1
  let k₀ : Fin (d + 1) ↪ ℕ := Fin.valEmbedding
  obtain ⟨f, b, hf, hb, hcod⟩ := exists_measurable_coding_perm.{u, u} (P := P) (hx k₀) (hy k₀)
    (fun r ↦ by simpa only [hxr, hyr] using hlaw _ k₀) (fun r hr ↦ by
      obtain ⟨i, hi⟩ : ∃ i, (r⁻¹ : Equiv.Perm (Fin (d + 1))) i ≠ i := by
        by_contra! h
        exact hr (inv_eq_one.1 (Equiv.ext h))
      have hd : 1 ≤ d := by
        by_contra! h
        obtain rfl : d = 0 := by omega
        exact hi (Subsingleton.elim (α := Fin 1) _ _)
      have h1 (j : Fin (d + 1)) : ((({j} : Finset (Fin (d + 1))).card : ℕ) : ℕ∞) ≤ d := by
        rw [Finset.card_singleton]
        exact_mod_cast hd
      have h2 (j : Fin (d + 1)) : (((({j} : Finset (Fin (d + 1))).map k₀).card : ℕ) : ℕ∞) ≤ d := by
        rw [Finset.card_map]
        exact h1 j
      have hne : (⟨_, h2 ((r⁻¹ : Equiv.Perm (Fin (d + 1))) i)⟩ : SetIndex ℕ d) ≠ ⟨_, h2 i⟩ := by
        intro h
        have h3 := Finset.map_injective k₀ (congrArg Subtype.val h)
        exact hi (Finset.singleton_injective h3)
      filter_upwards [ae_ne_of_isUniformFamily hξ hne] with ω hω h
      apply hω
      have h3 := congrFun h {i}
      simp only [Finset.map_singleton, Equiv.coe_toEmbedding] at h3
      simp only [y] at h3
      rwa [lowHat_of_le _ _ (h1 _), lowHat_of_le _ _ (h1 _)] at h3)
  -- the randomized variables
  have hreal (J : TopSet d) := hcod (hx (topEnum J)) (hy (topEnum J)) (hlaw _ k₀) (hϑ.measurable J) (hϑ.hasLaw J)
    (hind.comp (φ := fun t : TopSet d → I ↦ t J)
      (ψ := fun z : (TupleIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦ (blockHat z.1 (topEnum J), lowHat z.2 (topEnum J)))
      (measurable_pi_apply J)
      (((measurable_blockHat _).comp measurable_fst).prodMk ((measurable_lowHat _).comp measurable_snd)))
  let ζ : TopSet d → Ω → I := fun J ω ↦ b (x (topEnum J) ω, y (topEnum J) ω, ϑ J ω)
  have hB := isUniformFamily_and_indep_of_condIndepField (P := P) (ϑ := ϑ) (ζ := ζ)
    (𝓚 := ⨆ J : SetIndex ℕ d, MeasurableSpace.comap (ξ J) inferInstance)
    (𝓤 := fun J ↦ ⨆ (L : SetIndex ℕ d) (_ : L.1 ⊆ Finset.univ.map (topEnum J)), MeasurableSpace.comap (ξ L) inferInstance)
    (𝓐 := fun J ↦ ⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 = Finset.univ.map (topEnum J)),
      MeasurableSpace.comap (X h) inferInstance)
    (iSup_le fun J ↦ (hξ.measurable J).comap_le)
    (fun J ↦ iSup₂_le fun L _ ↦ le_iSup (fun L ↦ MeasurableSpace.comap (ξ L) inferInstance) L)
    (fun J ↦ iSup₂_le fun h _ ↦ (hX h).comap_le) ?_ hϑ ?_ ?_ (fun J ↦ (hreal J).1) ?_
  · refine ⟨fun q ↦ f q 1, ζ, (measurable_pi_apply 1).comp hf, hB.1, ?_, fun k ↦ ?_⟩
    · rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi ξ, MeasurableSpace.comap_process_pi ζ]
      exact hB.2.symm
    · obtain ⟨r, hr⟩ := exists_perm_trans_topEnum k
      filter_upwards [(hreal (topRange k)).2.2 r] with ω hω
      rw [hxr, hyr, hr] at hω
      exact congrFun hω 1
  · intro J
    refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl (sup_le_sup_right ?_ _) (hci (topEnum J))
    refine iSup₂_le fun i hi ↦ iSup₂_le fun h hh ↦ ?_
    refine le_iSup₂_of_le (f := fun (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 ≠ Finset.univ.map (topEnum J)) ↦
      MeasurableSpace.comap (X h) inferInstance) h ?_ le_rfl
    rw [hh, Finset.map_orderEmbOfFin_univ, Finset.map_orderEmbOfFin_univ]
    exact fun h1 ↦ hi (Subtype.ext h1)
  · have h1 := (IndepFun_iff_Indep _ _ _).1 hind
    have h2 : MeasurableSpace.comap (fun ω ↦ (fun k ↦ X k ω, fun J ↦ ξ J ω)) Prod.instMeasurableSpace = _ :=
      MeasurableSpace.comap_prodMk (fun ω k ↦ X k ω) (fun ω J ↦ ξ J ω)
    rw [h2, MeasurableSpace.comap_process_pi ϑ, MeasurableSpace.comap_process_pi X, MeasurableSpace.comap_process_pi ξ] at h1
    refine indep_of_indep_of_le_right h1 (sup_le le_sup_right (le_trans ?_ le_sup_left))
    exact iSup_le fun J ↦ iSup₂_le fun h _ ↦ le_iSup (fun h ↦ MeasurableSpace.comap (X h) inferInstance) h
  · intro J
    refine hb.comp (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · refine measurable_iff_comap_le.2 ((MeasurableSpace.comap_process_pi fun p ω ↦ x (topEnum J) ω p).le.trans (iSup_le fun p ↦ ?_))
      refine le_trans ?_ (le_sup_left.trans le_sup_left)
      refine le_iSup₂_of_le (f := fun (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 = Finset.univ.map (topEnum J)) ↦
        MeasurableSpace.comap (X h) inferInstance) (topTuple (p.toEmbedding.trans (topEnum J))) ?_ le_rfl
      change Finset.univ.map (p.toEmbedding.trans (topEnum J)) = _
      rw [← Finset.map_map, Finset.map_univ_equiv]
    · refine measurable_iff_comap_le.2 ((MeasurableSpace.comap_process_pi fun A ω ↦ y (topEnum J) ω A).le.trans (iSup_le fun A ↦ ?_))
      by_cases h : (A.card : ℕ∞) ≤ d
      · simp only [y, lowHat_of_le _ _ h]
        refine le_trans ?_ (le_sup_right.trans le_sup_left)
        exact le_iSup₂_of_le (f := fun (L : SetIndex ℕ d) (_ : L.1 ⊆ Finset.univ.map (topEnum J)) ↦
          MeasurableSpace.comap (ξ L) inferInstance) ⟨A.map (topEnum J), by simpa using h⟩
          (Finset.map_subset_map.2 (Finset.subset_univ A)) le_rfl
      · simp only [y, lowHat, h, dite_false]
        exact measurable_const.comap_le
    · exact (comap_measurable (ϑ J)).mono le_sup_right le_rfl
  · intro J
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 (hreal J).2.1) ?_
    refine iSup₂_le fun L hL ↦ ?_
    obtain ⟨A, -, hA⟩ := Finset.subset_map_iff.1 hL
    have hc : (A.card : ℕ∞) ≤ d := by
      have h1 := L.2
      rwa [hA, Finset.card_map] at h1
    have h1 : ξ L = (fun u : Finset (Fin (d + 1)) → I ↦ u A) ∘ y (topEnum J) := by
      funext ω
      simp only [Function.comp_apply, y, lowHat_of_le _ _ hc]
      exact congrArg (fun L ↦ ξ L ω) (Subtype.ext hA)
    rw [h1]
    exact ((measurable_pi_apply A).comp (comap_measurable (y (topEnum J)))).comap_le

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- Step for [kallenberg2021], Theorem 28.1 (i): the coding of the entries of lower order and the
coding of the entries of the highest order form one coding, on one U-array. -/
private theorem exists_coding_of_top {X : TupleIndex ℕ (d + 1 : ℕ) → Ω → S} {ξ : SetIndex ℕ d → Ω → I} {f : CodingFamily I S}
    (hf : ∀ n, Measurable (f n)) (hξ : IsUniformFamily ξ P)
    (hlow : ∀ k : TupleIndex ℕ d, ∀ᵐ ω ∂P,
      X (k.castLE (Nat.cast_le.2 d.le_succ)) ω = f k.length (arrayHat (fun J ↦ ξ J ω) k))
    {F : (Finset (Fin (d + 1)) → I) × I → S} {ζ : TopSet d → Ω → I} (hF : Measurable F) (hζ : IsUniformFamily ζ P)
    (hind : IndepFun (fun ω J ↦ ξ J ω) (fun ω J ↦ ζ J ω) P)
    (htop : ∀ k : Fin (d + 1) ↪ ℕ, ∀ᵐ ω ∂P, X (topTuple k) ω = F (lowHat (fun J ↦ ξ J ω) k, ζ (topRange k) ω)) :
    ∃ (f' : CodingFamily I S) (ξ' : SetIndex ℕ (d + 1 : ℕ) → Ω → I), (∀ n, Measurable (f' n)) ∧ IsUniformFamily ξ' P ∧
      ∀ k, ∀ᵐ ω ∂P, X k ω = f' k.length (arrayHat (fun J ↦ ξ' J ω) k) := by
  classical
  let e : SetIndex ℕ (d + 1 : ℕ) → SetIndex ℕ d ⊕ TopSet d := fun J ↦
    if h : (J.1.card : ℕ∞) ≤ d then .inl ⟨J.1, h⟩ else
      .inr ⟨J.1, le_antisymm (Nat.cast_le.1 J.2) (Nat.lt_of_not_le fun h1 ↦ h (Nat.cast_le.2 h1))⟩
  have hval (J) : Sum.elim Subtype.val Subtype.val (e J) = J.1 := by
    by_cases h : (J.1.card : ℕ∞) ≤ d
    · simp only [e, h, dite_true, Sum.elim_inl]
    · simp only [e, h, dite_false, Sum.elim_inr]
  have he : Function.Injective e := fun J K hJK ↦
    Subtype.ext ((hval J).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) hJK).trans (hval K)))
  let g : (Finset (Fin (d + 1)) → I) → S := fun u ↦ F (fun A ↦ if (A.card : ℕ∞) ≤ d then u A else 0, u Finset.univ)
  have hg : Measurable g := by
    refine hF.comp (Measurable.prodMk (measurable_pi_iff.2 fun A ↦ ?_) (measurable_pi_apply _))
    by_cases h : (A.card : ℕ∞) ≤ d
    · simp only [h, ite_true]
      exact measurable_pi_apply A
    · simp only [h, ite_false]
      exact measurable_const
  refine ⟨Function.update f (d + 1) g, Sum.elim ξ ζ ∘ e, fun n ↦ ?_,
    isUniformFamily_comp_of_injective (isUniformFamily_sumElim hξ hζ hind) he, ?_⟩
  · by_cases hn : n = d + 1
    · subst hn
      rw [Function.update_self]
      exact hg
    · rw [Function.update_of_ne hn]
      exact hf n
  have hel (J : SetIndex ℕ (d + 1 : ℕ)) (h : (J.1.card : ℕ∞) ≤ d) (ω : Ω) : (Sum.elim ξ ζ ∘ e) J ω = ξ ⟨J.1, h⟩ ω := by
    simp only [Function.comp_apply, e, h, dite_true, Sum.elim_inl]
  rintro ⟨n, hn, k⟩
  by_cases hnd : n = d + 1
  · subst hnd
    filter_upwards [htop k] with ω hω
    change X (topTuple k) ω = Function.update f (d + 1) g (d + 1) _
    rw [Function.update_self, hω]
    refine congrArg F (Prod.ext (funext fun A ↦ ?_) ?_)
    · by_cases h : (A.card : ℕ∞) ≤ d
      · simp only [h, ite_true]
        rw [lowHat_of_le _ _ h]
        exact (hel ⟨A.map k, _⟩ (by simpa using h) ω).symm
      · simp only [lowHat, h, dite_false, ite_false]
    · have h : ¬ ((Finset.univ.map k).card : ℕ∞) ≤ d := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.cast_le]
        omega
      simp only [arrayHat, Function.comp_apply, e, h, dite_false, Sum.elim_inr]
      rfl
  · have hnd' : (n : ℕ∞) ≤ d := by
      have h1 : n ≤ d + 1 := Nat.cast_le.1 hn
      exact Nat.cast_le.2 (by omega)
    filter_upwards [hlow ⟨n, hnd', k⟩] with ω hω
    change X ⟨n, hn, k⟩ ω = Function.update f (d + 1) g n _
    rw [Function.update_of_ne hnd]
    refine hω.trans (congrArg (f n) (funext fun A ↦ ?_))
    exact (hel ⟨A.map k, _⟩ _ ω).symm

/-- Induction step for [kallenberg2021], Theorem 28.1 (i): if all the jointly exchangeable arrays on
`ℕ̂^(d)` with values in `[0, 1]` are representable, then so are all the jointly exchangeable arrays
on `ℕ̂^(d+1)` with values in a Borel space. -/
theorem hasUniformCoding_succ
    (hrep : ∀ Q : Measure (TupleIndex ℕ d → I), IsProbabilityMeasure Q →
      IsJointlyExchangeable (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q → HasUniformCoding (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q)
    {X : TupleIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ k, Measurable (X k)) (hexch : IsJointlyExchangeable X P) :
    HasUniformCoding X P := by
  obtain ⟨Ω₁, m₁, P₁, π₁, f, ξ, hP₁, hπ₁, hsurj, hf, hξ, hcod, hinv, hci⟩ :=
    exists_extension_coding_castLE_of_forall_hasUniformCoding hrep hX hexch
  let R : Measure (TopSet d → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  have hfst : MeasurePreserving (Prod.fst : Ω₁ × (TopSet d → I) → Ω₁) (P₁.prod R) P₁ := measurePreserving_fst
  have hX₁ (k) : Measurable fun ω ↦ X k (π₁ ω) := (hX k).comp hπ₁.measurable
  have hξ₂ : IsUniformFamily (fun J (ω : Ω₁ × (TopSet d → I)) ↦ ξ J ω.1) (P₁.prod R) := by
    have hm (J) : Measurable fun ω : Ω₁ × (TopSet d → I) ↦ ξ J ω.1 := (hξ.measurable J).comp measurable_fst
    refine (isUniformFamily_iff_hasLaw_infinitePi hm).2 ?_
    exact ((isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).1 hξ).comp hfst.hasLaw
  have hϑ : IsUniformFamily (fun J (ω : Ω₁ × (TopSet d → I)) ↦ ω.2 J) (P₁.prod R) := by
    have hm (J) : Measurable fun ω : Ω₁ × (TopSet d → I) ↦ ω.2 J := (measurable_pi_apply J).comp measurable_snd
    exact (isUniformFamily_iff_hasLaw_infinitePi hm).2 (measurePreserving_snd (μ := P₁) (ν := R)).hasLaw
  have hpair : Measurable fun ω ↦ (fun k ↦ X k (π₁ ω), fun J ↦ ξ J ω) :=
    (measurable_pi_iff.2 hX₁).prodMk (measurable_pi_iff.2 hξ.measurable)
  obtain ⟨F, ζ, hF, hζ, hξζ, htop⟩ := exists_coding_top (P := P₁.prod R)
    (X := fun k (ω : Ω₁ × (TopSet d → I)) ↦ X k (π₁ ω.1)) (ξ := fun J ω ↦ ξ J ω.1) (ϑ := fun J ω ↦ ω.2 J)
    (fun k ↦ (hX₁ k).comp measurable_fst) hξ₂ hϑ (indepFun_prod hpair measurable_id).symm
    (fun p ↦ by
      have h1 (p : Equiv.Perm ℕ) : IdentDistrib
          (fun ω : Ω₁ × (TopSet d → I) ↦ (fun k : TupleIndex ℕ (d + 1 : ℕ) ↦ X (k.map p.toEmbedding) (π₁ ω.1),
            fun J : SetIndex ℕ d ↦ ξ (SetIndex.map p.toEmbedding J) ω.1))
          (fun ω ↦ (fun k : TupleIndex ℕ (d + 1 : ℕ) ↦ X (k.map p.toEmbedding) (π₁ ω),
            fun J : SetIndex ℕ d ↦ ξ (SetIndex.map p.toEmbedding J) ω)) (P₁.prod R) P₁ := by
        have hm : Measurable fun ω ↦ (fun k : TupleIndex ℕ (d + 1 : ℕ) ↦ X (k.map p.toEmbedding) (π₁ ω),
            fun J : SetIndex ℕ d ↦ ξ (SetIndex.map p.toEmbedding J) ω) :=
          (measurable_pi_iff.2 fun k ↦ hX₁ _).prodMk (measurable_pi_iff.2 fun J ↦ hξ.measurable _)
        exact ⟨(hm.comp measurable_fst).aemeasurable, hm.aemeasurable,
          (Measure.map_map hm measurable_fst).symm.trans (congrArg (Measure.map _) hfst.map_eq)⟩
      have h2 : IdentDistrib (fun ω : Ω₁ × (TopSet d → I) ↦ (fun k ↦ X k (π₁ ω.1), fun J ↦ ξ J ω.1))
          (fun ω ↦ (fun k ↦ X k (π₁ ω), fun J ↦ ξ J ω)) (P₁.prod R) P₁ :=
        ⟨(hpair.comp measurable_fst).aemeasurable, hpair.aemeasurable,
          (Measure.map_map hpair measurable_fst).symm.trans (congrArg (Measure.map _) hfst.map_eq)⟩
      exact ((h1 p).trans (hinv p)).trans h2.symm)
    (fun k ↦ by
      have h1 := condIndepField_comap_of_measurePreserving hfst (iSup₂_le fun J _ ↦ (hξ.measurable J).comap_le)
        (iSup₂_le fun h _ ↦ (hX₁ h).comap_le)
        (sup_le (iSup₂_le fun h _ ↦ (hX₁ h).comap_le) (iSup_le fun J ↦ (hξ.measurable J).comap_le)) (hci k)
      simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] at h1
      exact h1)
  obtain ⟨f', ξ', hf', hξ', hae⟩ := exists_coding_of_top (P := P₁.prod R) (X := fun k (ω : Ω₁ × (TopSet d → I)) ↦ X k (π₁ ω.1))
    hf hξ₂ (fun k ↦ hfst.quasiMeasurePreserving.ae (hcod k)) hF hζ hξζ htop
  exact (hasUniformCoding_iff_exists_extension hX).2 ⟨Ω₁ × (TopSet d → I), inferInstance, P₁.prod R, π₁ ∘ Prod.fst, f', ξ',
    inferInstance, hπ₁.comp hfst, hsurj.comp Prod.fst_surjective, hf', hξ', hae⟩

end Top

/-! ### The theorem -/

section Main

/-- Step for [kallenberg2021], Theorem 28.1 (i), the case `d = 0`: an array with one entry is
representable. -/
private theorem hasUniformCoding_zero {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v}
    [MeasurableSpace S] [StandardBorelSpace S] {X : TupleIndex ℕ (0 : ℕ) → Ω → S} (hX : ∀ k, Measurable (X k)) :
    HasUniformCoding X P := by
  let k₀ : TupleIndex ℕ (0 : ℕ) := ⟨0, le_rfl, ⟨Fin.elim0, fun a ↦ a.elim0⟩⟩
  have hk (k : TupleIndex ℕ (0 : ℕ)) : k = k₀ := by
    obtain ⟨n, hn, k⟩ := k
    obtain rfl : n = 0 := Nat.le_zero.1 (Nat.cast_le.1 hn)
    exact congrArg (TupleIndex.mk 0 hn) (Function.Embedding.ext fun a ↦ a.elim0)
  have : IsProbabilityMeasure (P.map (X k₀)) := (Measure.isProbabilityMeasure_map_iff (hX k₀).aemeasurable).2 inferInstance
  have : Nonempty S := (nonempty_of_isProbabilityMeasure P).map (X k₀)
  obtain ⟨g, hg, hgX⟩ := (P.map (X k₀)).exists_measurable_map_eq
  let J₀ : SetIndex ℕ (0 : ℕ) := ⟨∅, by simp⟩
  have hc : Measurable fun (s : S) (_ : TupleIndex ℕ (0 : ℕ)) ↦ s := measurable_pi_iff.2 fun _ ↦ measurable_id
  have h1 : (fun ω k ↦ X k ω) = (fun (s : S) (_ : TupleIndex ℕ (0 : ℕ)) ↦ s) ∘ X k₀ := by
    funext ω k
    rw [hk k]
    rfl
  have h2 : (fun (x : SetIndex ℕ (0 : ℕ) → I) (k : TupleIndex ℕ (0 : ℕ)) ↦ g (arrayHat x k ∅)) =
      ((fun (s : S) (_ : TupleIndex ℕ (0 : ℕ)) ↦ s) ∘ g) ∘ fun x ↦ x J₀ := by
    funext x k
    exact congrArg (fun J ↦ g (x J)) (Subtype.ext (Finset.map_empty _))
  refine ⟨(measurable_pi_iff.2 hX).aemeasurable, fun _ u ↦ g (u ∅), fun _ ↦ hg.comp (measurable_pi_apply _), ?_⟩
  rw [h1, h2, ← Measure.map_map hc (hX k₀), ← hgX, ← Measure.map_map (hc.comp hg) (measurable_pi_apply J₀),
    Measure.infinitePi_map_eval, Measure.map_map hc hg]

/-- The hypothesis of [kallenberg2021], Lemma 28.14, holds for every `d`: this is [kallenberg2021],
Theorem 28.1 (i), for the law of the array. Every jointly exchangeable array on `ℕ̂^(d)` with values
in a Borel space is representable. -/
theorem hasUniformCoding_of_isJointlyExchangeable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ} {X : TupleIndex ℕ d → Ω → S} (hX : ∀ k, Measurable (X k))
    (hexch : IsJointlyExchangeable X P) : HasUniformCoding X P := by
  have hrep (d : ℕ) : ∀ Q : Measure (TupleIndex ℕ d → I), IsProbabilityMeasure Q →
      IsJointlyExchangeable (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q →
        HasUniformCoding (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q := by
    induction d with
    | zero => exact fun Q _ _ ↦ hasUniformCoding_zero fun k ↦ measurable_pi_apply k
    | succ d ih => exact fun Q _ hQ ↦ hasUniformCoding_succ ih (fun k ↦ measurable_pi_apply k) hQ
  cases d with
  | zero => exact hasUniformCoding_zero hX
  | succ d => exact hasUniformCoding_succ (hrep d) hX hexch

end Main

end Kallenberg.Internal.Exchangeability
