/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.ProjectiveLimits
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.RationalArrayCoupling
public import Kallenberg.Internal.Exchangeability.FiniteSetArrayCoding
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Sum.Order
public import Mathlib.Topology.Instances.CantorSet

/-! # Auxiliary results: The recursion lemma for contractable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`.

The array is first extended to the finite subsets of the ordered set `ℚ ⊕ₗ ℚ`
(`exists_samePattern_extension`). The entries with an index in the first copy of `ℚ` play the part
of the entries with a negative index in [kallenberg2021], Lemma 28.15. The conditional independences
come from [kallenberg2021], Corollary 8.10, applied to order embeddings of the index sets; no limit
of conditional expectations is needed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning Kallenberg.Internal.Markov
open scoped ENNReal NNReal

universe u v

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Arrays with the same laws of the finite patterns -/

section Patterns

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {S : Type*} [MeasurableSpace S]
  {T T' T₀ : Type*} [LinearOrder T] [LinearOrder T'] [LinearOrder T₀] {D : ℕ∞}

/-- Two arrays, on two ordered index sets, have the same laws of their finite patterns: the
restrictions to the subsets of `{p 0 < ⋯ < p (n - 1)}` and of `{p' 0 < ⋯ < p' (n - 1)}` have the
same law. -/
def SamePattern (X : SetIndex T D → Ω → S) (P : Measure Ω) (X' : SetIndex T' D → Ω' → S) (P' : Measure Ω') : Prop :=
  ∀ (n : ℕ) (p : Fin n ↪o T) (p' : Fin n ↪o T'),
    IdentDistrib (fun ω (J : SetIndex (Fin n) D) ↦ X (J.map p.toEmbedding) ω) (fun ω J ↦ X' (J.map p'.toEmbedding) ω) P P'

omit [LinearOrder T] in
/-- The image of a set of at most `D` indices under any map. -/
private def imageIndex (g : T₀ → T) [DecidableEq T] (J : SetIndex T₀ D) : SetIndex T D :=
  ⟨J.1.image g, (Nat.cast_le.2 Finset.card_image_le).trans J.2⟩

private lemma samePattern_self_iff {X : SetIndex T D → Ω → S} : SamePattern X P X P ↔ IsContractableOnSets X P := by
  constructor
  · rintro h n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact h n p q
  · exact fun h n p q ↦ h n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩

private lemma imageIndex_coe (r : T₀ ↪o T) (J : SetIndex T₀ D) : imageIndex r J = J.map r.toEmbedding :=
  Subtype.ext (Finset.map_eq_image _ _).symm

private lemma imageIndex_map {T₁ : Type*} (p : T₁ ↪ T₀) (r : T₀ → T) (J : SetIndex T₁ D) :
    imageIndex r (J.map p) = imageIndex (fun i ↦ r (p i)) J := by
  refine Subtype.ext ?_
  simp only [SetIndex.map, imageIndex, Finset.map_eq_image, Finset.image_image]
  rfl

private lemma map_ofStrictMono_eq_imageIndex {T₁ : Type*} [LinearOrder T₁] {r : T₁ → T} (h : StrictMono r) (J : SetIndex T₁ D) :
    J.map (OrderEmbedding.ofStrictMono r h).toEmbedding = imageIndex r J :=
  Subtype.ext (Finset.map_eq_image _ _)

/-- The law of a finite pattern, when the two index sets are images of one set by maps that are
increasing on the indices that occur. -/
private lemma identDistrib_imageIndex {X : SetIndex T D → Ω → S} {X' : SetIndex T' D → Ω' → S} (h : SamePattern X P X' P') {A : Type*}
    (φ : A → SetIndex T₀ D) (U : Finset T₀) (hU : ∀ a, (φ a).1 ⊆ U) {g : T₀ → T} {g' : T₀ → T'} (hg : StrictMonoOn g U)
    (hg' : StrictMonoOn g' U) :
    IdentDistrib (fun ω a ↦ X (imageIndex g (φ a)) ω) (fun ω a ↦ X' (imageIndex g' (φ a)) ω) P P' := by
  let p : Fin U.card ↪o T₀ := U.orderEmbOfFin rfl
  have hp : ∀ i, p i ∈ (U : Set T₀) := fun i ↦ U.orderEmbOfFin_mem rfl i
  have hsub : ∀ a, ∀ x ∈ (φ a).1, x ∈ Set.range p := fun a x hx ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (hU a hx)
  choose ψ hψ using fun a ↦ SetIndex.exists_map_eq p.toEmbedding (hsub a)
  have hm : StrictMono fun i ↦ g (p i) := fun i j hij ↦ hg (hp i) (hp j) (p.strictMono hij)
  have hm' : StrictMono fun i ↦ g' (p i) := fun i j hij ↦ hg' (hp i) (hp j) (p.strictMono hij)
  have h1 := (h _ (.ofStrictMono _ hm) (.ofStrictMono _ hm')).comp
    (u := fun y a ↦ y (ψ a)) (.of_eval fun a ↦ measurable_pi_apply _)
  have e1 (a : A) : (ψ a).map (OrderEmbedding.ofStrictMono _ hm).toEmbedding = imageIndex g (φ a) := by
    rw [map_ofStrictMono_eq_imageIndex, ← hψ a, imageIndex_map]
    rfl
  have e2 (a : A) : (ψ a).map (OrderEmbedding.ofStrictMono _ hm').toEmbedding = imageIndex g' (φ a) := by
    rw [map_ofStrictMono_eq_imageIndex, ← hψ a, imageIndex_map]
    rfl
  simpa only [Function.comp_def, e1, e2] using h1

/-- Two arrays with the same finite patterns have the same restrictions, in law, to the images of an
ordered set. -/
theorem identDistrib_map_of_samePattern [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : SetIndex T D → Ω → S}
    {X' : SetIndex T' D → Ω' → S} (h : SamePattern X P X' P') (hX : ∀ J, Measurable (X J)) (hX' : ∀ J, Measurable (X' J))
    (q : T₀ ↪o T) (q' : T₀ ↪o T') :
    IdentDistrib (fun ω (J : SetIndex T₀ D) ↦ X (J.map q.toEmbedding) ω) (fun ω J ↦ X' (J.map q'.toEmbedding) ω) P P' := by
  have hm : Measurable fun ω (J : SetIndex T₀ D) ↦ X (J.map q.toEmbedding) ω := .of_eval fun J ↦ hX _
  have hm' : Measurable fun ω (J : SetIndex T₀ D) ↦ X' (J.map q'.toEmbedding) ω := .of_eval fun J ↦ hX' _
  refine ⟨hm.aemeasurable, hm'.aemeasurable, ?_⟩
  have hlim := isProjectiveLimit_map (P := P) (X := fun (J : SetIndex T₀ D) ω ↦ X (J.map q.toEmbedding) ω) hm.aemeasurable
  have hlim' := isProjectiveLimit_map (P := P') (X := fun (J : SetIndex T₀ D) ω ↦ X' (J.map q'.toEmbedding) ω) hm'.aemeasurable
  refine hlim.unique ?_
  convert! hlim' using 1
  funext K
  have h1 := identDistrib_imageIndex h (fun J : K ↦ J.1) (K.biUnion fun J ↦ J.1)
    (fun J ↦ Finset.subset_biUnion_of_mem (fun J : SetIndex T₀ D ↦ J.1) J.2) (q.strictMono.strictMonoOn _) (q'.strictMono.strictMonoOn _)
  simp only [imageIndex_coe] at h1
  exact h1.map_eq

/-- The rank of `x` in the finite set `U`. -/
private def rankIn (U : Finset T) (x : T) : ℕ := (U.filter (· < x)).card

private lemma strictMonoOn_rankIn (U : Finset T) : StrictMonoOn (rankIn U) U := by
  intro x hx y _ hxy
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  · exact Finset.mem_filter.2 ⟨hx, hxy⟩
  · simp

/-- Step for [kallenberg2021], Lemma 28.16: a contractable array on the finite sets of integers
`≥ 0` has a version on the finite subsets of any ordered set. The array is the coordinate process.
-/
theorem exists_samePattern_extension [IsProbabilityMeasure P] [StandardBorelSpace S] (T : Type*) [LinearOrder T] {X : SetIndex ℕ D → Ω → S}
    (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    ∃ Q : Measure (SetIndex T D → S), IsProbabilityMeasure Q ∧ SamePattern (fun J (x : SetIndex T D → S) ↦ x J) Q X P := by
  classical
  have hXX := samePattern_self_iff.2 hcon
  let supp : Finset (SetIndex T D) → Finset T := fun A ↦ A.biUnion fun J ↦ J.1
  have hsupp : ∀ {A : Finset (SetIndex T D)} {J : SetIndex T D}, J ∈ A → J.1 ⊆ supp A := fun {A J} hJ ↦
    Finset.subset_biUnion_of_mem (fun J : SetIndex T D ↦ J.1) hJ
  let Z : (A : Finset (SetIndex T D)) → Ω → A → S := fun A ω J ↦ X (imageIndex (rankIn (supp A)) J.1) ω
  have hZ : ∀ A, Measurable (Z A) := fun A ↦ .of_eval fun J ↦ hX _
  have hprob : ∀ A, IsProbabilityMeasure (P.map (Z A)) := fun A ↦
    (Measure.isProbabilityMeasure_map_iff (hZ A).aemeasurable).2 inferInstance
  obtain ⟨Q, hQ, hlim⟩ := Kallenberg.exists_isProjectiveLimit (X := fun _ : SetIndex T D ↦ S) (fun A ↦ P.map (Z A)) <| by
    intro A B hBA
    have hsub : supp B ⊆ supp A := Finset.biUnion_subset_biUnion_of_subset_left _ hBA
    refine Eq.trans ?_ (Measure.map_map (μ := P) (g := Finset.restrict₂ (π := fun _ ↦ S) hBA) (Finset.measurable_restrict₂ hBA)
      (hZ A)).symm
    exact (identDistrib_imageIndex hXX (fun J : B ↦ J.1) (supp B) (fun J ↦ hsupp J.2) (strictMonoOn_rankIn _)
      ((strictMonoOn_rankIn (supp A)).mono (Finset.coe_subset.2 hsub))).map_eq
  refine ⟨Q, hQ, fun n p p' ↦ ?_⟩
  have : Fintype (SetIndex (Fin n) D) := Fintype.ofFinite _
  let A : Finset (SetIndex T D) := Finset.univ.image fun J : SetIndex (Fin n) D ↦ J.map p.toEmbedding
  have hA : ∀ J : SetIndex (Fin n) D, J.map p.toEmbedding ∈ A := fun J ↦ Finset.mem_image_of_mem _ (Finset.mem_univ J)
  have h1 : IdentDistrib (fun (x : SetIndex T D → S) (J : SetIndex (Fin n) D) ↦ x (J.map p.toEmbedding))
      (fun ω (J : SetIndex (Fin n) D) ↦ X (imageIndex (rankIn (supp A)) (J.map p.toEmbedding)) ω) Q P := by
    have h2 : IdentDistrib (A.restrict (π := fun _ ↦ S)) (Z A) Q P := ⟨by fun_prop, (hZ A).aemeasurable, hlim A⟩
    exact h2.comp (u := fun (y : A → S) (J : SetIndex (Fin n) D) ↦ y ⟨_, hA J⟩) (.of_eval fun J ↦ measurable_pi_apply _)
  refine h1.trans ?_
  have h3 := identDistrib_imageIndex hXX (fun J : SetIndex (Fin n) D ↦ J) (Finset.univ.biUnion fun J : SetIndex (Fin n) D ↦ J.1)
    (fun J ↦ Finset.subset_biUnion_of_mem (fun J : SetIndex (Fin n) D ↦ J.1) (Finset.mem_univ J))
    (g := fun i ↦ rankIn (supp A) (p i)) (g' := p') (fun i hi j hj hij ↦ ?_) (p'.strictMono.strictMonoOn _)
  · simp only [imageIndex_coe] at h3
    simp only [imageIndex_map]
    exact h3
  · have hmem : ∀ i ∈ ((Finset.univ.biUnion fun J : SetIndex (Fin n) D ↦ J.1 : Finset (Fin n)) : Set (Fin n)), p i ∈ (supp A : Set T) := by
      intro i hi
      obtain ⟨J, -, hJ⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hi)
      exact hsupp (hA J) (Finset.mem_map_of_mem p.toEmbedding hJ)
    exact strictMonoOn_rankIn (supp A) (hmem i hi) (hmem j hj) (p.strictMono hij)

end Patterns

/-! ### The σ-field of the entries with a given property -/

section Fields

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ι → Ω → S} {p q : ι → Prop}

/-- The σ-field generated by the entries `X i` whose index has the property `p`. -/
@[instance_reducible]
private def entryField (X : ι → Ω → S) (p : ι → Prop) : MeasurableSpace Ω :=
  ⨆ (i : ι) (_ : p i), MeasurableSpace.comap (X i) inferInstance

omit m in
private lemma comap_le_entryField {i : ι} (hi : p i) : MeasurableSpace.comap (X i) inferInstance ≤ entryField X p :=
  le_iSup₂ (f := fun i (_ : p i) ↦ MeasurableSpace.comap (X i) inferInstance) i hi

omit m in
private lemma entryField_mono (h : ∀ i, p i → q i) : entryField X p ≤ entryField X q :=
  iSup₂_le fun i hi ↦ comap_le_entryField (h i hi)

private lemma entryField_le (hX : ∀ i, Measurable (X i)) : entryField X p ≤ m :=
  iSup₂_le fun i _ ↦ (hX i).comap_le

omit m in
private lemma comap_subtype_eq_entryField (X : ι → Ω → S) (p : ι → Prop) :
    MeasurableSpace.comap (fun ω (i : Subtype p) ↦ X i ω) inferInstance = entryField X p :=
  comap_pi_subtype_eq_iSup X p

omit m in
private lemma entryField_sup (X : ι → Ω → S) (p q : ι → Prop) : entryField X p ⊔ entryField X q = entryField X fun i ↦ p i ∨ q i := by
  refine le_antisymm (sup_le (entryField_mono fun _ ↦ .inl) (entryField_mono fun _ ↦ .inr)) (iSup₂_le fun i hi ↦ ?_)
  rcases hi with hi | hi
  · exact (comap_le_entryField hi).trans le_sup_left
  · exact (comap_le_entryField hi).trans le_sup_right

/-- For independent entries, two sub-families are conditionally independent given their common
entries. -/
private theorem condIndepField_entryField_of_iIndepFun [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (p q : ι → Prop) : CondIndepField (entryField X fun i ↦ p i ∧ q i) (entryField X p) (entryField X q) P := by
  classical
  have h1 : Indep (entryField X fun i ↦ q i ∧ ¬ p i) (entryField X p) P :=
    indep_iSup_of_disjoint (m := fun i ↦ MeasurableSpace.comap (X i) inferInstance) (fun i ↦ (hX i).comap_le)
      ((iIndepFun_iff_iIndep _ X P).1 hind) (S := {i | q i ∧ ¬ p i}) (T := {i | p i}) (Set.disjoint_left.2 fun i hi hi' ↦ hi.2 hi')
  have h2 : CondIndepField (entryField X fun i ↦ p i ∧ q i) (entryField X p) (entryField X fun i ↦ q i ∧ ¬ p i) P :=
    condIndepField_of_indep_sup (entryField_le hX) (entryField_le hX) (entryField_le hX)
      (indep_of_indep_of_le_right h1 (sup_le (entryField_mono fun _ h ↦ h.1) le_rfl))
  refine condIndepField_mono le_rfl ?_ ((condIndepField_iff_sup_right (entryField_le hX) (entryField_le hX) (entryField_le hX)).1 h2)
  rw [entryField_sup]
  exact entryField_mono fun i hi ↦ (em (p i)).imp (fun h ↦ ⟨h, hi⟩) fun h ↦ ⟨hi, h⟩

end Fields

/-! ### The slices of a contractable array -/

section Slices

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
  {T T₀ : Type*} [LinearOrder T] [LinearOrder T₀] {W : Finset T → Ω → S}

/-- The law of the images of an ordered set, for an array on all the finite sets. -/
private lemma identDistrib_finset_map (hW : ∀ K, Measurable (W K)) (hcon : IsContractableOnSets (fun K : SetIndex T ⊤ ↦ W K) P)
    (q q' : T₀ ↪o T) :
    IdentDistrib (fun ω (K : Finset T₀) ↦ W (K.map q.toEmbedding) ω) (fun ω K ↦ W (K.map q'.toEmbedding) ω) P P :=
  (identDistrib_map_of_samePattern (samePattern_self_iff.2 hcon) (fun K ↦ hW K) (fun K ↦ hW K) q q').comp
    (u := fun y (K : Finset T₀) ↦ y ⟨K, le_top⟩) (.of_eval fun _ ↦ measurable_pi_apply _)

/-- Consequence of [kallenberg2021], Corollary 8.10, for a contractable array: if the order
embedding `θ` fixes the sets with the property `p`, and sends the sets with the property `q` to sets
with the property `r`, which implies `q`, then the entries with the property `p` are conditionally
independent of those with the property `q`, given those with the property `r`. -/
private lemma condIndepField_entryField_of_orderEmbedding (hW : ∀ K, Measurable (W K))
    (hcon : IsContractableOnSets (fun K : SetIndex T ⊤ ↦ W K) P) (θ : T ↪o T) {p q r : Finset T → Prop}
    (hp : ∀ K, p K → K.map θ.toEmbedding = K) (hq : ∀ K, q K → r (K.map θ.toEmbedding)) (hr : ∀ K, r K → q K) :
    CondIndepField (entryField W r) (entryField W p) (entryField W q) P := by
  let ξ : Ω → Subtype p → S := fun ω K ↦ W K ω
  let η : Ω → Subtype q → S := fun ω K ↦ W (K.1.map θ.toEmbedding) ω
  let ζ : Ω → Subtype q → S := fun ω K ↦ W K ω
  have hξ : Measurable ξ := .of_eval fun K ↦ hW _
  have hη : Measurable η := .of_eval fun K ↦ hW _
  have hζ : Measurable ζ := .of_eval fun K ↦ hW _
  have hid : IdentDistrib (fun ω ↦ (ξ ω, η ω)) (fun ω ↦ (ξ ω, ζ ω)) P P := by
    have h := (identDistrib_finset_map hW hcon θ (.refl _)).comp
      (u := fun y : Finset T → S ↦ (fun K : Subtype p ↦ y K, fun K : Subtype q ↦ y K)) (by fun_prop)
    have e1 : ∀ K : Subtype p, K.1.map θ.toEmbedding = K := fun K ↦ hp K K.2
    have e2 : ∀ K : Finset T, K.map (RelEmbedding.refl (· ≤ ·) : T ↪o T).toEmbedding = K := fun _ ↦ Finset.map_refl
    simpa only [Function.comp_def, e1, e2] using h
  have hηr : MeasurableSpace.comap η inferInstance ≤ entryField W r := by
    rw [MeasurableSpace.comap_process_pi fun (K : Subtype q) ↦ W (K.1.map θ.toEmbedding)]
    exact iSup_le fun K ↦ comap_le_entryField (hq K K.2)
  have hζq : MeasurableSpace.comap ζ inferInstance = entryField W q := comap_subtype_eq_entryField W q
  have hξp : MeasurableSpace.comap ξ inferInstance = entryField W p := comap_subtype_eq_entryField W p
  have h := condIndepField_of_identDistrib_of_comap_le hξ hη hζ hid (hηr.trans (hζq ▸ entryField_mono hr))
  rw [hζq, hξp] at h
  exact condIndepField_comm.1
    (condIndepField_of_between hηr (entryField_mono hr) le_rfl (entryField_le hW) (entryField_le hW) (condIndepField_comm.1 h))

/-- The order embedding that fixes the elements of an upper set `U`, and moves the others by `g`
below `U`. -/
private noncomputable def moveBelow (g : T ↪o T) (U : Set T) (hU : IsUpperSet U) (hg : ∀ t, ∀ u ∈ U, g t < u) : T ↪o T := by
  classical
  exact .ofStrictMono (fun t ↦ if t ∈ U then t else g t) fun s t hst ↦ by
    by_cases hs : s ∈ U
    · simpa [hs, hU hst.le hs] using hst
    · by_cases ht : t ∈ U
      · simpa [hs, ht] using hg s t ht
      · simpa [hs, ht] using hst

private lemma moveBelow_of_mem {g : T ↪o T} {U : Set T} {hU : IsUpperSet U} {hg : ∀ t, ∀ u ∈ U, g t < u} {t : T} (ht : t ∈ U) :
    moveBelow g U hU hg t = t := ite_eq_left ht

private lemma moveBelow_of_notMem {g : T ↪o T} {U : Set T} {hU : IsUpperSet U} {hg : ∀ t, ∀ u ∈ U, g t < u} {t : T} (ht : t ∉ U) :
    moveBelow g U hU hg t = g t := ite_eq_right ht

/-- The entries on the subsets of an upper set `U` are conditionally independent of the others,
given the entries on the sets `K` contained in `U ∪ L` and not in `U`, where the whole index set can
be embedded in the set `L`, below `U`. -/
private lemma condIndepField_entryField_upperSet (hW : ∀ K, Measurable (W K)) (hcon : IsContractableOnSets (fun K : SetIndex T ⊤ ↦ W K) P)
    {L U : Set T} (hU : IsUpperSet U) (hLU : ∀ l ∈ L, ∀ u ∈ U, l < u) (g : T ↪o T) (hg : ∀ t, g t ∈ L) :
    CondIndepField (entryField W fun K ↦ (∃ t ∈ K, t ∉ U) ∧ ∀ t ∈ K, t ∈ U ∨ t ∈ L) (entryField W fun K ↦ ∀ t ∈ K, t ∈ U)
      (entryField W fun K ↦ ∃ t ∈ K, t ∉ U) P := by
  refine condIndepField_entryField_of_orderEmbedding hW hcon (moveBelow g U hU fun t u hu ↦ hLU _ (hg t) u hu)
    (fun K hK ↦ finset_map_eq_self fun k hk ↦ moveBelow_of_mem (hK k hk)) ?_ fun K hK ↦ hK.1
  rintro K ⟨t, ht, htU⟩
  refine ⟨⟨g t, ?_, fun h ↦ (hLU _ (hg t) _ h).false⟩, fun s hs ↦ ?_⟩
  · rw [← moveBelow_of_notMem (g := g) (hU := hU) (hg := fun t u hu ↦ hLU _ (hg t) u hu) htU]
    exact Finset.mem_map_of_mem _ ht
  · obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hs
    by_cases hr : r ∈ U
    · exact .inl ((moveBelow_of_mem hr).symm ▸ hr)
    · refine .inr ?_
      change moveBelow g U _ _ r ∈ L
      rw [moveBelow_of_notMem hr]
      exact hg r

/-- Step for [kallenberg2021], Lemma 28.16, the analogue of Lemma 28.15 for a general ordered index
set: the entries on the sets with the smallest element `c` are conditionally independent of all the
other entries, given the entries on the sets `K` contained in `L ∪ [c, ∞)` and not in `[c, ∞)`. Here
`L` is a set below `c` in which the whole index set can be embedded. -/
private theorem condIndepField_entryField_isLeast (hW : ∀ K, Measurable (W K)) (hcon : IsContractableOnSets (fun K : SetIndex T ⊤ ↦ W K) P)
    {L : Set T} {c : T} (hL : ∀ l ∈ L, l < c) (g : T ↪o T) (hg : ∀ t, g t ∈ L) :
    CondIndepField (entryField W fun K ↦ (∃ t ∈ K, ¬ c ≤ t) ∧ ∀ t ∈ K, c ≤ t ∨ t ∈ L) (entryField W fun K ↦ IsLeast (K : Set T) c)
      (entryField W fun K ↦ ¬ IsLeast (K : Set T) c) P := by
  have h1 := condIndepField_entryField_upperSet hW hcon (isUpperSet_Ici c) (fun l hl u hu ↦ (hL l hl).trans_le hu) g hg
  have h2 := condIndepField_entryField_upperSet hW hcon (isUpperSet_Ioi c) (fun l hl u hu ↦ (hL l hl).trans hu) g hg
  simp only [Set.mem_Ici, Set.mem_Ioi] at h1 h2
  have hle (p : Finset T → Prop) : entryField W p ≤ m := entryField_le hW
  -- the entries with all the indices above `c`
  have h3 : CondIndepField (entryField W fun K ↦ ∃ t ∈ K, ¬ c ≤ t) (entryField W fun K ↦ IsLeast (K : Set T) c)
      (entryField W fun K ↦ ∀ t ∈ K, c < t) P := by
    refine condIndepField_of_between (entryField_mono ?_) (entryField_mono ?_) (entryField_mono ?_) (hle _) (hle _) (condIndepField_comm.1 h2)
    · rintro K ⟨⟨t, ht, htc⟩, hK⟩
      exact ⟨t, ht, not_le.2 (hL t ((hK t ht).resolve_left htc))⟩
    · rintro K ⟨t, ht, htc⟩
      exact ⟨t, ht, fun h ↦ htc h.le⟩
    · exact fun K hK ↦ ⟨c, hK.1, lt_irrefl c⟩
  have h4 := (condIndepField_sup_iff (hle fun K ↦ ∃ t ∈ K, ¬ c ≤ t) (hle fun K ↦ ∀ t ∈ K, c < t)
    (hle fun K ↦ (∃ t ∈ K, ¬ c ≤ t) ∧ ∀ t ∈ K, c ≤ t ∨ t ∈ L) (hle fun K ↦ IsLeast (K : Set T) c)).2
    ⟨condIndepField_mono (entryField_mono fun K hK t ht ↦ hK.2 ht) le_rfl h1, by
      rwa [sup_eq_right.2 (entryField_mono fun K hK ↦ hK.1)]⟩
  refine condIndepField_mono le_rfl ?_ h4
  rw [entryField_sup]
  refine entryField_mono fun K hK ↦ ?_
  by_contra! h
  refine hK ⟨?_, fun t ht ↦ h.1 t ht⟩
  obtain ⟨t, ht, htc⟩ := h.2
  exact le_antisymm (h.1 t ht) htc ▸ ht

end Slices

/-! ### Coded arrays on ordered index sets -/

section Coded

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {E S : Type*}
  [MeasurableSpace E] [MeasurableSpace S] {T T' : Type*} [LinearOrder T] [LinearOrder T'] {D : ℕ∞}

omit m in
/-- The entry `J` of a coded array is a function of the entries on the subsets of `J`. -/
private lemma comap_codedArray_le {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) (ξ : SetIndex T D → Ω → E) (J : SetIndex T D) :
    MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance ≤ entryField ξ fun K ↦ K.1 ⊆ J.1 := by
  refine Measurable.comap_le ?_
  refine @Measurable.comp _ _ _ (entryField ξ fun K ↦ K.1 ⊆ J.1) _ _ _ _ (hf _) ?_
  refine @measurable_pi_iff _ _ _ (entryField ξ fun K ↦ K.1 ⊆ J.1) _ _ |>.2 fun A ↦ ?_
  refine measurable_iff_comap_le.2 (comap_le_entryField (X := ξ) (p := fun K ↦ K.1 ⊆ J.1) ?_)
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
  exact J.1.orderEmbOfFin_mem rfl i

private lemma samePattern_codedArray {ξ : SetIndex T D → Ω → I} {ξ' : SetIndex T' D → Ω' → I} (hξ : IsUniformFamily ξ P)
    (hξ' : IsUniformFamily ξ' P') {f : CodingFamily I S} (hf : ∀ n, Measurable (f n)) :
    SamePattern (fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P (fun J ω ↦ f.codedArray (fun K ↦ ξ' K ω) J) P' := by
  intro n p p'
  have h := (identDistrib_of_isUniformFamily (isUniformFamily_comp_of_injective hξ
      (τ := fun J : SetIndex (Fin n) D ↦ J.map p.toEmbedding)
      fun J K h ↦ Subtype.ext (Finset.map_injective p.toEmbedding (congrArg Subtype.val h)))
    (isUniformFamily_comp_of_injective hξ' (τ := fun J : SetIndex (Fin n) D ↦ J.map p'.toEmbedding)
      fun J K h ↦ Subtype.ext (Finset.map_injective p'.toEmbedding (congrArg Subtype.val h)))).comp
    (u := fun x (J : SetIndex (Fin n) D) ↦ f.codedArray x J) (.of_eval fun J ↦ measurable_codedArray hf J)
  simp only [← codedArray_map]
  exact h

private lemma samePattern_of_identDistrib {X : SetIndex T D → Ω → S} {X' : SetIndex T D → Ω' → S} (hX : IsContractableOnSets X P)
    (h : IdentDistrib (fun ω J ↦ X J ω) (fun ω J ↦ X' J ω) P P') : SamePattern X P X' P' := fun n p p' ↦
  (samePattern_self_iff.2 hX n p p').trans
    (h.comp (u := fun y (J : SetIndex (Fin n) D) ↦ y (J.map p'.toEmbedding)) (.of_eval fun _ ↦ measurable_pi_apply _))

private lemma samePattern_trans_nat {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''} {X : SetIndex T D → Ω → S}
    {Y : SetIndex ℕ D → Ω'' → S} {X' : SetIndex T' D → Ω' → S} (h : SamePattern X P Y P'') (h' : SamePattern Y P'' X' P') :
    SamePattern X P X' P' := fun n p p' ↦ (h n p (Fin.valOrderEmb n)).trans (h' n (Fin.valOrderEmb n) p')

end Coded

/-! ### The array on two copies of the rationals -/

section TwoCopies

variable {T₀ : Type*} [LinearOrder T₀]

/-- The first copy of `ℚ` in `ℚ ⊕ₗ T₀`. -/
private def inLeft (T₀ : Type*) [LinearOrder T₀] : ℚ ↪o ℚ ⊕ₗ T₀ := .ofStrictMono (fun x ↦ toLex (.inl x)) Sum.Lex.inl_strictMono

/-- The second summand of `ℚ ⊕ₗ T₀`. -/
private def inRight (T₀ : Type*) [LinearOrder T₀] : T₀ ↪o ℚ ⊕ₗ T₀ := .ofStrictMono (fun x ↦ toLex (.inr x)) Sum.Lex.inr_strictMono

/-- The order embedding of `ℚ ⊕ₗ T₀` in `ℚ ⊕ₗ ℚ` that is the identity on the first summand and `p`
on the second one. -/
private def fixLeft (p : T₀ ↪o ℚ) : ℚ ⊕ₗ T₀ ↪o ℚ ⊕ₗ ℚ :=
  .ofStrictMono (fun x ↦ toLex (Sum.map id p (ofLex x))) fun a b hab ↦ by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases a with a | a <;> rcases b with b | b
    · simpa using hab
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd hab Sum.Lex.not_inr_lt_inl
    · simpa using hab

private lemma map_union_fixLeft (p : T₀ ↪o ℚ) (K : Finset ℚ) (J : Finset T₀) :
    (K.map (inLeft T₀).toEmbedding ∪ J.map (inRight T₀).toEmbedding).map (fixLeft p).toEmbedding =
      K.map (inLeft ℚ).toEmbedding ∪ (J.map p.toEmbedding).map (inRight ℚ).toEmbedding := by
  rw [Finset.map_union, Finset.map_map, Finset.map_map, Finset.map_map]
  rfl

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
  {W : Finset (ℚ ⊕ₗ ℚ) → Ω → S} {s₀ : S} {d : ℕ}

/-- The entry `Y_J = (W_{K ∪ J})_K` of the array of the entries with an index in the first copy of
`ℚ`, where `K` runs through the finite subsets of this copy. For `K = ∅` only the entry `W_∅` is
kept, in `Y_∅`. -/
private def leftSlice (s₀ : S) (W : Finset (ℚ ⊕ₗ ℚ) → Ω → S) (J : Finset ℚ) (ω : Ω) (K : Finset ℚ) : S :=
  if K = ∅ ∧ J ≠ ∅ then s₀ else W (K.map (inLeft ℚ).toEmbedding ∪ J.map (inRight ℚ).toEmbedding) ω

private lemma measurable_leftSlice (hW : ∀ K, Measurable (W K)) (J : Finset ℚ) : Measurable (leftSlice s₀ W J) := by
  refine .of_eval fun K ↦ ?_
  unfold leftSlice
  split_ifs
  · exact measurable_const
  · exact hW _

omit [MeasurableSpace S] in
private lemma leftSlice_eq_const (hs : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀) {J : Finset ℚ} (hJ : d < J.card) (ω : Ω) :
    leftSlice s₀ W J ω = fun _ ↦ s₀ := by
  funext K
  unfold leftSlice
  split_ifs with h
  · rfl
  · refine hs _ ?_ ω
    have hJ' : J ≠ ∅ := by
      rintro rfl
      simp at hJ
    have hK : 0 < K.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun hK ↦ h ⟨hK, hJ'⟩)
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    · omega
    · refine Finset.disjoint_left.2 fun x hx hx' ↦ ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hx'
      exact (Sum.Lex.inl_lt_inr a b).ne' hb

private lemma isContractableOnSets_leftSlice (hW : ∀ K, Measurable (W K))
    (hcon : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P) :
    IsContractableOnSets (fun (J : SetIndex ℚ ⊤) ω ↦ (W (J.1.map (inRight ℚ).toEmbedding) ω, leftSlice s₀ W J ω)) P := by
  classical
  rintro n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  let u : (Finset (ℚ ⊕ₗ Fin n) → S) → SetIndex (Fin n) ⊤ → S × (Finset ℚ → S) := fun y J ↦
    (y (J.1.map (inRight _).toEmbedding), fun K ↦ if K = ∅ ∧ J.1 ≠ ∅ then s₀ else
      y (K.map (inLeft _).toEmbedding ∪ J.1.map (inRight _).toEmbedding))
  have hu : Measurable u := by
    refine .of_eval fun J ↦ (measurable_pi_apply _).prodMk (.of_eval fun K ↦ ?_)
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
  have key (r : Fin n ↪o ℚ) (ω : Ω) (J : SetIndex (Fin n) ⊤) :
      u (fun K ↦ W (K.map (fixLeft r).toEmbedding) ω) J =
        (W ((J.map r.toEmbedding).1.map (inRight ℚ).toEmbedding) ω, leftSlice s₀ W (J.map r.toEmbedding).1 ω) := by
    refine Prod.ext ?_ (funext fun K ↦ ?_)
    · have h := map_union_fixLeft r ∅ J.1
      simp only [Finset.map_empty, Finset.empty_union] at h
      exact congrArg (W · ω) h
    · have h1 : (J.map r.toEmbedding).1 = ∅ ↔ J.1 = ∅ := Finset.map_eq_empty
      simp only [u, leftSlice, ne_eq, h1, map_union_fixLeft]
      rfl
  have h := (identDistrib_finset_map hW hcon (fixLeft p) (fixLeft q)).comp hu
  have e (r : Fin n ↪o ℚ) : (u ∘ fun ω K ↦ W (K.map (fixLeft r).toEmbedding) ω) = fun ω (J : SetIndex (Fin n) ⊤) ↦
      (W ((J.map r.toEmbedding).1.map (inRight ℚ).toEmbedding) ω, leftSlice s₀ W (J.map r.toEmbedding).1 ω) :=
    funext₂ fun ω J ↦ key r ω J
  rw [e p, e q] at h
  exact h

end TwoCopies

/-! ### The coding variables -/

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  [StandardBorelSpace S] {W : Finset (ℚ ⊕ₗ ℚ) → Ω → S} {s₀ : S} {d : ℕ}

/-- Step for [kallenberg2021], Lemma 28.16, the coding: on an extension of the space there is a
U-array `η` on the sets of at most `d` rationals that codes the array `leftSlice`, and is
conditionally independent of the whole array `W`, given `leftSlice`. -/
private lemma exists_extension_codedArray_leftSlice
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    (hW : ∀ K, Measurable (W K)) (hcon : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I (Finset ℚ → S)) (η : SetIndex ℚ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ (∀ n, Measurable (f n)) ∧ IsUniformFamily η P' ∧
        (∀ᵐ ω ∂P', ∀ J : SetIndex ℚ d, leftSlice s₀ W J (π ω) = f.codedArray (fun K ↦ η K ω) J) ∧
        CondIndepField (MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J (π ω)) inferInstance)
          (MeasurableSpace.comap (fun ω J ↦ η J ω) inferInstance) (MeasurableSpace.comap (fun ω K ↦ W K (π ω)) inferInstance) P' := by
  have : Nonempty (Finset ℚ → S) := ⟨fun _ ↦ s₀⟩
  let V := Finset ℚ → S
  let e : V → I := unitInterval.sigmoid ∘ embeddingReal V
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid_comp_embeddingReal V
  let Y : SetIndex ℚ d → Ω → V := fun J ↦ leftSlice s₀ W J
  have hY : ∀ J, Measurable (Y J) := fun J ↦ measurable_leftSlice hW J.1
  let Z : SetIndex ℚ d → Ω → I := fun J ω ↦ e (Y J ω)
  have hZ : ∀ J, Measurable (Z J) := fun J ↦ he.measurable.comp (hY J)
  have hZcon : IsContractableOnSets Z P := by
    rintro n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact (samePattern_self_iff.2 (isContractableOnSets_leftSlice (s₀ := s₀) hW hcon) n p q).comp
      (u := fun (y : SetIndex (Fin n) ⊤ → S × V) (J : SetIndex (Fin n) d) ↦ e (y ⟨J.1, le_top⟩).2)
      (.of_eval fun J ↦ he.measurable.comp (measurable_snd.comp (measurable_pi_apply _)))
  -- the restriction to `ℕ` is representable
  let c : ℕ ↪o ℚ := Nat.castOrderEmbedding
  let A : SetIndex ℕ d → Ω → I := fun J ↦ Z (J.map c.toEmbedding)
  have hA : ∀ J, Measurable (A J) := fun J ↦ hZ _
  have hmap {n : ℕ} (r : Fin n ↪o ℕ) (J : SetIndex (Fin n) d) : Z (J.map (r.trans c).toEmbedding) = A (J.map r.toEmbedding) :=
    congrArg Z (SetIndex.map_map J r.toEmbedding c.toEmbedding).symm
  have hZA : SamePattern Z P A P := fun n p p' ↦ by
    simpa only [hmap] using samePattern_self_iff.2 hZcon n p (p'.trans c)
  have hAcon : IsContractableOnSets A P := samePattern_self_iff.1 fun n p p' ↦ by
    simpa only [hmap] using samePattern_self_iff.2 hZcon n (p.trans c) (p'.trans c)
  let Q : Measure (SetIndex ℕ d → I) := P.map fun ω J ↦ A J ω
  have hAm : Measurable fun ω J ↦ A J ω := .of_eval hA
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  have hAQ : IdentDistrib (fun ω J ↦ A J ω) (fun (x : SetIndex ℕ d → I) J ↦ x J) P Q :=
    ⟨hAm.aemeasurable, by fun_prop, Measure.map_id.symm⟩
  have hAQ' := samePattern_of_identDistrib (X' := fun J (x : SetIndex ℕ d → I) ↦ x J) hAcon hAQ
  have hQcon : IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q := samePattern_self_iff.1 fun n p q ↦
    (hAQ' n p p).symm.trans (hAQ' n p q)
  obtain ⟨-, f₀, hf₀, hlaw⟩ := hrep Q hQ hQcon
  let R (T : Type) : Measure (SetIndex T d → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  have hR (T : Type) : IsUniformFamily (fun J (x : SetIndex T d → I) ↦ x J) (R T) :=
    (isUniformFamily_iff_hasLaw_infinitePi fun J ↦ measurable_pi_apply J).2 ⟨by fun_prop, Measure.map_id⟩
  have hcoded : IdentDistrib (fun ω J ↦ A J ω) (fun (x : SetIndex ℕ d → I) J ↦ f₀.codedArray x J) P (R ℕ) :=
    hAQ.trans ⟨by fun_prop, (Measurable.of_eval fun J ↦ measurable_codedArray hf₀ J).aemeasurable, hlaw⟩
  have hZR : SamePattern Z P (fun J (x : SetIndex ℚ d → I) ↦ f₀.codedArray x J) (R ℚ) :=
    samePattern_trans_nat (samePattern_trans_nat hZA (samePattern_of_identDistrib
      (X' := fun J (x : SetIndex ℕ d → I) ↦ f₀.codedArray x J) hAcon hcoded)) (samePattern_codedArray (hR ℕ) (hR ℚ) hf₀)
  -- the law of the whole array on `ℚ`
  let f : CodingFamily I V := fun n x ↦ he.invFun (f₀ n x)
  have hf : ∀ n, Measurable (f n) := fun n ↦ he.measurable_invFun.comp (hf₀ n)
  let F : (SetIndex ℚ d → I) → SetIndex ℚ d → V := fun x J ↦ f.codedArray x J
  have hF : Measurable F := .of_eval fun J ↦ measurable_codedArray hf J
  have hYm : Measurable fun ω J ↦ Y J ω := .of_eval hY
  have hYF : IdentDistrib (fun ω J ↦ Y J ω) F P (R ℚ) := by
    have hinv : Measurable fun (y : SetIndex ℚ d → I) (J : SetIndex ℚ d) ↦ he.invFun (y J) := .of_eval fun J ↦
      show Measurable fun y : SetIndex ℚ d → I ↦ he.invFun (y J) from he.measurable_invFun.comp (measurable_pi_apply J)
    have h := (identDistrib_map_of_samePattern hZR hZ (fun J ↦ measurable_codedArray hf₀ J) (.refl _) (.refl _)).comp hinv
    have hid (J : SetIndex ℚ d) : J.map (RelEmbedding.refl (· ≤ ·) : ℚ ↪o ℚ).toEmbedding = J := SetIndex.map_refl J
    simp only [Function.comp_def, hid, Z, he.leftInverse_invFun _] at h
    exact h
  have hWm : Measurable fun ω K ↦ W K ω := .of_eval hW
  obtain ⟨Ω', _, P', π, η, hP', hπ, -, hη, hpair, hci⟩ :=
    Internal.Conditioning.exists_extension_transfer hF measurable_id hYm hWm hYF
  refine ⟨Ω', inferInstance, P', π, f, fun J ω ↦ η ω J, hP', hπ, hf, ?_, ?_, hci⟩
  · refine (isUniformFamily_iff_hasLaw_infinitePi fun J ↦ (measurable_pi_apply J).comp hη).2 ⟨hη.aemeasurable, ?_⟩
    exact (hpair.comp measurable_snd).map_eq.trans Measure.map_id
  · refine ae_all_iff.2 fun J ↦ ?_
    exact hpair.symm.ae_mem_snd (t := {q : (SetIndex ℚ d → V) × (SetIndex ℚ d → I) | q.1 J = F q.2 J})
      (measurableSet_eq_fun ((measurable_pi_apply J).comp measurable_fst) (((measurable_pi_apply J).comp hF).comp measurable_snd))
      (ae_of_all _ fun _ ↦ rfl)

end Coding

/-! ### Two order embeddings of the rationals whose ranges meet in the integers -/

section Contractions

/-- The order embedding of `ℚ` that fixes the integers and contracts each interval `[k, k + 1)`
towards `k`. -/
private def contractFloor : ℚ ↪o ℚ :=
  .ofStrictMono (fun x ↦ (x + ⌊x⌋) / 2) fun x y hxy ↦ by
    have h : (⌊x⌋ : ℚ) ≤ ⌊y⌋ := Int.cast_le.2 (Int.floor_mono hxy.le)
    change (x + ⌊x⌋) / 2 < (y + ⌊y⌋) / 2
    linarith

/-- The order embedding of `ℚ` that fixes the integers and contracts each interval `(k - 1, k]`
towards `k`. -/
private def contractCeil : ℚ ↪o ℚ :=
  .ofStrictMono (fun x ↦ (x + ⌈x⌉) / 2) fun x y hxy ↦ by
    have h : (⌈x⌉ : ℚ) ≤ ⌈y⌉ := Int.cast_le.2 (Int.ceil_mono hxy.le)
    change (x + ⌈x⌉) / 2 < (y + ⌈y⌉) / 2
    linarith

private lemma contractFloor_natCast (n : ℕ) : contractFloor (n : ℚ) = n := by
  change ((n : ℚ) + ⌊(n : ℚ)⌋) / 2 = n
  rw [Int.floor_natCast]
  push_cast
  ring

private lemma contractCeil_natCast (n : ℕ) : contractCeil (n : ℚ) = n := by
  change ((n : ℚ) + ⌈(n : ℚ)⌉) / 2 = n
  rw [Int.ceil_natCast]
  push_cast
  ring

private lemma exists_int_eq_of_contract_eq {x y : ℚ} (h : contractFloor x = contractCeil y) : ∃ k : ℤ, contractFloor x = k := by
  change (x + ⌊x⌋) / 2 = (y + ⌈y⌉) / 2 at h
  refine ⟨⌊x⌋, ?_⟩
  change (x + ⌊x⌋) / 2 = ⌊x⌋
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.le_ceil y
  have h4 := Int.ceil_lt_add_one y
  have h5 : (⌈y⌉ : ℚ) < ((⌊x⌋ + 1 : ℤ) : ℚ) := by push_cast; linarith
  have h6 : (⌈y⌉ : ℚ) ≤ ⌊x⌋ := Int.cast_le.2 (Int.lt_add_one_iff.1 (Int.cast_lt.1 h5))
  linarith

end Contractions

/-! ### The array and its coding variables -/

section Coupled

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
  {W : Finset (ℚ ⊕ₗ ℚ) → Ω → S} {s₀ : S} {d : ℕ} {f : CodingFamily I (Finset ℚ → S)} {η : SetIndex ℚ d → Ω → I}

/-- The array `η` on the sets of at most `d` rationals, extended by `0`. -/
private noncomputable def padArray (η : SetIndex ℚ d → Ω → I) (J : Finset ℚ) (ω : Ω) : I := by
  classical
  exact if h : (J.card : ℕ∞) ≤ d then η ⟨J, h⟩ ω else 0

private lemma padArray_coe (J : SetIndex ℚ d) : padArray η J.1 = η J := funext fun _ ↦ dite_eq_left J.2

private lemma padArray_of_lt {J : Finset ℚ} (h : ¬ (J.card : ℕ∞) ≤ d) : padArray η J = fun _ ↦ 0 := funext fun _ ↦ dite_eq_right h

private lemma measurable_padArray (hη : ∀ J, Measurable (η J)) (J : Finset ℚ) : Measurable (padArray η J) := by
  by_cases h : (J.card : ℕ∞) ≤ d
  · exact padArray_coe (η := η) ⟨J, h⟩ ▸ hη _
  · rw [padArray_of_lt h]
    exact measurable_const

/-- The σ-field of the whole array `leftSlice` is generated by its entries on the sets of at most
`d` rationals. -/
private lemma comap_leftSlice_le (hs : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀) :
    MeasurableSpace.comap (fun ω (J : SetIndex ℚ ⊤) ↦ leftSlice s₀ W J.1 ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω) inferInstance := by
  rw [MeasurableSpace.comap_process_pi fun (J : SetIndex ℚ ⊤) ω ↦ leftSlice s₀ W J.1 ω]
  refine iSup_le fun J ↦ ?_
  by_cases h : (J.1.card : ℕ∞) ≤ d
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω)
      (h := fun y ↦ y ⟨J.1, h⟩) (measurable_pi_apply _) rfl
  · have hc : (fun ω ↦ leftSlice s₀ W J.1 ω) = fun _ ↦ fun _ ↦ s₀ :=
      funext fun ω ↦ leftSlice_eq_const hs (not_le.1 fun h' ↦ h (Nat.cast_le.2 h')) ω
    rw [hc, MeasurableSpace.comap_const]
    exact bot_le

/-- Step for [kallenberg2021], Lemma 28.16: the array on the finite sets of rationals and its coding
variables form a contractable pair. -/
private lemma isContractableOnSets_padArray (hW : ∀ K, Measurable (W K))
    (hcon : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P) (hs : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀)
    (hf : ∀ n, Measurable (f n)) (hη : IsUniformFamily η P)
    (hcode : ∀ᵐ ω ∂P, ∀ J : SetIndex ℚ d, leftSlice s₀ W J.1 ω = f.codedArray (fun K ↦ η K ω) J)
    (hci : CondIndepField (MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ η J ω) inferInstance) (MeasurableSpace.comap (fun ω K ↦ W K ω) inferInstance) P) :
    IsContractableOnSets (fun (J : SetIndex ℚ ⊤) ω ↦ (W (J.1.map (inRight ℚ).toEmbedding) ω, padArray η J.1 ω)) P := by
  classical
  have hYm : ∀ J : SetIndex ℚ ⊤, Measurable (leftSlice s₀ W J.1) := fun J ↦ measurable_leftSlice hW J.1
  have hZm : ∀ J : SetIndex ℚ ⊤, Measurable (padArray η J.1) := fun J ↦ measurable_padArray hη.measurable J.1
  have hσ : MeasurableSpace.comap (fun ω (J : SetIndex ℚ ⊤) ↦ leftSlice s₀ W J.1 ω) inferInstance =
      MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω) inferInstance :=
    le_antisymm (comap_leftSlice_le hs) (MeasurableSpace.comap_le_comap_of_eq_comp
      (f := fun ω (J : SetIndex ℚ ⊤) ↦ leftSlice s₀ W J.1 ω) (h := fun y (J : SetIndex ℚ d) ↦ y ⟨J.1, le_top⟩)
      (.of_eval fun _ ↦ measurable_pi_apply _) rfl)
  have hci' : CondIndepField (MeasurableSpace.comap (fun ω (J : SetIndex ℚ ⊤) ↦ leftSlice s₀ W J.1 ω) inferInstance)
      (MeasurableSpace.comap (fun ω (J : SetIndex ℚ ⊤) ↦ W (J.1.map (inRight ℚ).toEmbedding) ω) inferInstance)
      (MeasurableSpace.comap (fun ω (J : SetIndex ℚ ⊤) ↦ padArray η J.1 ω) inferInstance) P := by
    rw [hσ]
    refine condIndepField_mono ?_ ?_ (condIndepField_comm.1 hci)
    · exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω K ↦ W K ω)
        (h := fun y (J : SetIndex ℚ ⊤) ↦ y (J.1.map (inRight ℚ).toEmbedding)) (.of_eval fun _ ↦ measurable_pi_apply _) rfl
    · rw [MeasurableSpace.comap_process_pi fun J : SetIndex ℚ ⊤ ↦ padArray η J.1]
      refine iSup_le fun J ↦ ?_
      by_cases h : (J.1.card : ℕ∞) ≤ d
      · rw [padArray_coe (η := η) ⟨J.1, h⟩]
        exact MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω J ↦ η J ω) (h := fun y ↦ y ⟨J.1, h⟩) (measurable_pi_apply _) rfl
      · rw [padArray_of_lt h, MeasurableSpace.comap_const]
        exact bot_le
  have hYZ : IsContractableOnSets (fun (J : SetIndex ℚ ⊤) ω ↦ (leftSlice s₀ W J.1 ω, padArray η J.1 ω)) P := by
    rintro n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    let H : (SetIndex (Fin n) d → I) → SetIndex (Fin n) ⊤ → (Finset ℚ → S) × I := fun x J ↦
      if h : (J.1.card : ℕ∞) ≤ d then (f.codedArray x ⟨J.1, h⟩, x ⟨J.1, h⟩) else (fun _ ↦ s₀, 0)
    have hH : Measurable H := by
      refine .of_eval fun J ↦ ?_
      by_cases h : (J.1.card : ℕ∞) ≤ d
      · simp only [H, h, dite_true]
        exact (measurable_codedArray hf _).prodMk (measurable_pi_apply _)
      · simp only [H, h, dite_false]
        exact measurable_const
    have hae (r : Fin n ↪o ℚ) : (fun ω (J : SetIndex (Fin n) ⊤) ↦
        (leftSlice s₀ W (J.map r.toEmbedding).1 ω, padArray η (J.map r.toEmbedding).1 ω)) =ᵐ[P]
          fun ω ↦ H fun J ↦ η (J.map r.toEmbedding) ω := by
      filter_upwards [hcode] with ω hω
      funext J
      have hcard : (J.map r.toEmbedding).1.card = J.1.card := Finset.card_map _
      by_cases h : (J.1.card : ℕ∞) ≤ d
      · simp only [H, h, dite_true]
        rw [codedArray_map f r (fun K ↦ η K ω) ⟨J.1, h⟩, ← hω]
        exact Prod.ext rfl (congrFun (padArray_coe (η := η) (SetIndex.map r.toEmbedding ⟨J.1, h⟩)) ω)
      · simp only [H, h, dite_false]
        have h' : ¬ ((J.map r.toEmbedding).1.card : ℕ∞) ≤ d := hcard ▸ h
        rw [padArray_of_lt h', leftSlice_eq_const hs (not_le.1 fun h'' ↦ h' (Nat.cast_le.2 h''))]
    have hinj (r : Fin n ↪o ℚ) : Function.Injective fun J : SetIndex (Fin n) d ↦ J.map r.toEmbedding := fun J K h ↦
      Subtype.ext (Finset.map_injective r.toEmbedding (congrArg Subtype.val h))
    have hm (r : Fin n ↪o ℚ) : AEMeasurable (fun ω (J : SetIndex (Fin n) ⊤) ↦
        (leftSlice s₀ W (J.map r.toEmbedding).1 ω, padArray η (J.map r.toEmbedding).1 ω)) P :=
      (Measurable.of_eval fun J ↦ (measurable_leftSlice hW _).prodMk (measurable_padArray hη.measurable _)).aemeasurable
    have hu := (identDistrib_of_isUniformFamily (isUniformFamily_comp_of_injective hη (hinj p))
      (isUniformFamily_comp_of_injective hη (hinj q))).comp hH
    exact ((IdentDistrib.of_ae_eq (hm p) (hae p)).trans hu).trans (IdentDistrib.of_ae_eq (hm q) (hae q)).symm
  have h3 := isContractableOnSets_prodMk_of_condIndepField (X := fun (J : SetIndex ℚ ⊤) ω ↦ W (J.1.map (inRight ℚ).toEmbedding) ω)
    (Y := fun J ↦ leftSlice s₀ W J.1) (Z := fun J ↦ padArray η J.1) (fun J ↦ hW _) hYm hZm hci' (isContractableOnSets_leftSlice hW hcon) hYZ
  rintro n _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact (samePattern_self_iff.2 h3 n p q).comp (u := fun (y : SetIndex (Fin n) ⊤ → S × (Finset ℚ → S) × I) J ↦ ((y J).1, (y J).2.2))
    (.of_eval fun J ↦ (measurable_fst.comp (measurable_pi_apply J)).prodMk
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply J)))

/-- The pair of the array and of its coding variables has the same law on the images of an ordered
set. -/
private lemma identDistrib_pair_map {T₀ : Type*} [LinearOrder T₀] (hW : ∀ K, Measurable (W K)) (hη : ∀ J, Measurable (η J))
    (hpair : IsContractableOnSets (fun (J : SetIndex ℚ ⊤) ω ↦ (W (J.1.map (inRight ℚ).toEmbedding) ω, padArray η J.1 ω)) P)
    (q q' : T₀ ↪o ℚ) :
    IdentDistrib (fun ω ↦ (fun K : Finset T₀ ↦ W ((K.map q.toEmbedding).map (inRight ℚ).toEmbedding) ω,
        fun J : SetIndex T₀ d ↦ η (J.map q.toEmbedding) ω))
      (fun ω ↦ (fun K : Finset T₀ ↦ W ((K.map q'.toEmbedding).map (inRight ℚ).toEmbedding) ω,
        fun J : SetIndex T₀ d ↦ η (J.map q'.toEmbedding) ω)) P P := by
  have h := (identDistrib_map_of_samePattern (samePattern_self_iff.2 hpair) (fun J ↦ (hW _).prodMk (measurable_padArray hη _))
    (fun J ↦ (hW _).prodMk (measurable_padArray hη _)) q q').comp
    (u := fun y : SetIndex T₀ ⊤ → S × I ↦ (fun K : Finset T₀ ↦ (y ⟨K, le_top⟩).1, fun J : SetIndex T₀ d ↦ (y ⟨J.1, le_top⟩).2))
    (by fun_prop)
  have e (r : T₀ ↪o ℚ) (ω : Ω) (J : SetIndex T₀ d) : padArray η (J.1.map r.toEmbedding) ω = η (J.map r.toEmbedding) ω :=
    congrFun (padArray_coe (η := η) (J.map r.toEmbedding)) ω
  simp only [← e]
  exact h

private lemma exists_eq_map_union (K : Finset (ℚ ⊕ₗ ℚ)) :
    ∃ K₁ J : Finset ℚ, K = K₁.map (inLeft ℚ).toEmbedding ∪ J.map (inRight ℚ).toEmbedding := by
  classical
  refine ⟨K.preimage (inLeft ℚ) (inLeft ℚ).injective.injOn, K.preimage (inRight ℚ) (inRight ℚ).injective.injOn, ?_⟩
  ext t
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
  constructor
  · intro ht
    obtain ⟨t, rfl⟩ := toLex.surjective t
    rcases t with t | t
    · exact .inl ⟨t, ht, rfl⟩
    · exact .inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact ht

/-- Step for [kallenberg2021], Lemma 28.16, second pass, for the rational inputs: the entries on the
sets with the smallest element `c`, in the second copy of `ℚ`, are conditionally independent of all
the other entries and of `η`, given the `η_J` with `J ⊂ [c, ∞)`. -/
private lemma condIndepField_isLeast_rat (hW : ∀ K, Measurable (W K))
    (hcon : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P) (hs : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀)
    (hf : ∀ n, Measurable (f n)) (hη : ∀ J, Measurable (η J))
    (hcode : ∀ᵐ ω ∂P, ∀ J : SetIndex ℚ d, leftSlice s₀ W J.1 ω = f.codedArray (fun K ↦ η K ω) J)
    (hci : CondIndepField (MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ η J ω) inferInstance) (MeasurableSpace.comap (fun ω K ↦ W K ω) inferInstance) P) (c : ℚ) :
    CondIndepField (entryField η fun J ↦ ∀ j ∈ J.1, c ≤ j) (entryField W fun K ↦ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ c))
      ((entryField W fun K ↦ ¬ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ c)) ⊔ entryField η fun _ ↦ True) P := by
  classical
  let y : Ω → {J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j} → Finset ℚ → S := fun ω J ↦ leftSlice s₀ W J.1.1 ω
  have hy : Measurable y := .of_eval fun J ↦ measurable_leftSlice hW _
  let y' : Ω → {J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j} → Finset ℚ → S := fun ω J ↦ f.codedArray (fun K ↦ η K ω) J.1
  have hy' : Measurable y' := .of_eval fun J ↦ (measurable_codedArray hf J.1).comp (.of_eval hη)
  set A := entryField W fun K ↦ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ c) with hA
  set B := entryField W fun K ↦ ¬ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ c) with hB
  set N := entryField W fun K ↦ (∃ t ∈ K, ¬ inRight ℚ c ≤ t) ∧ ∀ t ∈ K, inRight ℚ c ≤ t ∨ t ∈ Set.range (inLeft ℚ) with hN
  have hlt (a b : ℚ) : inLeft ℚ a < inRight ℚ b := Sum.Lex.inl_lt_inr a b
  have : Countable (ℚ ⊕ₗ ℚ) := inferInstanceAs (Countable (ℚ ⊕ ℚ))
  obtain ⟨g₀⟩ := Order.embedding_from_countable_to_dense (ℚ ⊕ₗ ℚ) ℚ
  have h1 : CondIndepField N A B P := condIndepField_entryField_isLeast hW hcon
    (L := Set.range (inLeft ℚ)) (by rintro _ ⟨a, rfl⟩; exact hlt a c) (g₀.trans (inLeft ℚ)) fun t ↦ ⟨g₀ t, rfl⟩
  have hηall : MeasurableSpace.comap (fun ω J ↦ η J ω) inferInstance = entryField η fun _ ↦ True := by
    rw [MeasurableSpace.comap_process_pi η]
    simp [entryField]
  have hWall : MeasurableSpace.comap (fun ω K ↦ W K ω) inferInstance = entryField W fun _ ↦ True := by
    rw [MeasurableSpace.comap_process_pi W]
    simp [entryField]
  have hleast (K : Finset ℚ) (J : Finset ℚ) (h : ¬ (K = ∅ ∧ J ≠ ∅)) :
      ¬ IsLeast ((K.map (inLeft ℚ).toEmbedding ∪ J.map (inRight ℚ).toEmbedding : Finset (ℚ ⊕ₗ ℚ)) : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ c) := by
    intro hl
    rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · obtain rfl : J = ∅ := by_contra fun hJ ↦ h ⟨rfl, hJ⟩
      simpa using hl.1
    · exact (hl.2 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_map_of_mem (inLeft ℚ).toEmbedding hk)))).not_gt (hlt k c)
  have hYB (J : Finset ℚ) : MeasurableSpace.comap (leftSlice s₀ W J) inferInstance ≤ B := by
    refine (MeasurableSpace.comap_process_pi fun K ω ↦ leftSlice s₀ W J ω K).trans_le (iSup_le fun K ↦ ?_)
    by_cases h : K = ∅ ∧ J ≠ ∅
    · have : (fun ω ↦ leftSlice s₀ W J ω K) = fun _ ↦ s₀ := funext fun ω ↦ ite_eq_left h
      rw [this, MeasurableSpace.comap_const]
      exact bot_le
    · have : (fun ω ↦ leftSlice s₀ W J ω K) = W (K.map (inLeft ℚ).toEmbedding ∪ J.map (inRight ℚ).toEmbedding) :=
        funext fun ω ↦ ite_eq_right h
      rw [this]
      exact comap_le_entryField (hleast K J h)
  have hBm : B ≤ m := entryField_le hW
  have hAm : A ≤ m := entryField_le hW
  have hηm : (entryField η fun _ ↦ True) ≤ m := entryField_le hη
  -- the variables `η` are added to the independent side
  rw [hηall, hWall] at hci
  have h2 : CondIndepField B A (entryField η fun _ ↦ True) P := by
    refine condIndepField_of_between ?_ (entryField_mono fun _ _ ↦ trivial) (entryField_mono fun _ _ ↦ trivial) (entryField_le hW) hηm
      (condIndepField_comm.1 hci)
    rw [MeasurableSpace.comap_process_pi fun (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1]
    exact iSup_le fun J ↦ hYB J.1
  have hNB : N ≤ B := entryField_mono fun K hK hl ↦ by
    obtain ⟨t, ht, htc⟩ := hK.1
    exact htc (hl.2 (Finset.mem_coe.2 ht))
  have h3 : CondIndepField N A (B ⊔ entryField η fun _ ↦ True) P :=
    (condIndepField_sup_iff hBm hηm (hNB.trans hBm) hAm).2 ⟨h1, by rwa [sup_eq_right.2 hNB]⟩
  -- the condition is replaced by the entries of `leftSlice` on the subsets of `[c, ∞)`
  have hyB : MeasurableSpace.comap y inferInstance ≤ B := by
    refine (MeasurableSpace.comap_process_pi fun J : {J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j} ↦ leftSlice s₀ W J.1.1).trans_le ?_
    exact iSup_le fun J ↦ hYB _
  have hNy : N ≤ MeasurableSpace.comap y inferInstance := by
    refine iSup₂_le fun K hK ↦ ?_
    obtain ⟨K₁, J, rfl⟩ := exists_eq_map_union K
    obtain ⟨⟨t, ht, htc⟩, hK2⟩ := hK
    have hJ : ∀ j ∈ J, c ≤ j := by
      intro j hj
      rcases hK2 _ (Finset.mem_union_right _ (Finset.mem_map_of_mem (inRight ℚ).toEmbedding hj)) with h | ⟨a, ha⟩
      · exact (inRight ℚ).le_iff_le.1 h
      · exact absurd ha (hlt a j).ne
    have hK₁ : K₁ ≠ ∅ := by
      rintro rfl
      rcases hK2 t ht with h | ⟨a, rfl⟩
      · exact htc h
      · rw [Finset.map_empty, Finset.empty_union] at ht
        obtain ⟨b, -, hb⟩ := Finset.mem_map.1 ht
        exact (hlt a b).ne' hb
    have hWY : W (K₁.map (inLeft ℚ).toEmbedding ∪ J.map (inRight ℚ).toEmbedding) = fun ω ↦ leftSlice s₀ W J ω K₁ :=
      funext fun ω ↦ (ite_eq_right fun h ↦ hK₁ h.1).symm
    by_cases h : (J.card : ℕ∞) ≤ d
    · rw [hWY]
      exact MeasurableSpace.comap_le_comap_of_eq_comp (f := y)
        (h := fun v : {J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j} → Finset ℚ → S ↦ v ⟨⟨J, h⟩, hJ⟩ K₁)
        ((measurable_pi_apply K₁).comp (measurable_pi_apply _)) rfl
    · have hc : (fun ω ↦ leftSlice s₀ W J ω K₁) = fun _ ↦ s₀ :=
        funext fun ω ↦ congrFun (leftSlice_eq_const hs (not_le.1 fun h' ↦ h (Nat.cast_le.2 h')) ω) K₁
      rw [hWY, hc, MeasurableSpace.comap_const]
      exact bot_le
  have h4 : CondIndepField (MeasurableSpace.comap y inferInstance) A (B ⊔ entryField η fun _ ↦ True) P :=
    condIndepField_comm.1 (condIndepField_of_between hNy (hyB.trans le_sup_left) le_rfl (sup_le hBm hηm) hAm (condIndepField_comm.1 h3))
  -- these entries are functions of `η`, up to a null set
  have hyy' : y =ᵐ[P] y' := by
    filter_upwards [hcode] with ω hω
    exact funext fun J ↦ hω J.1
  have hid {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ m) : @Measurable Ω Ω m 𝓕 id := measurable_id'' h𝓕
  have h5 : CondIndepField (MeasurableSpace.comap y' inferInstance) A (B ⊔ entryField η fun _ ↦ True) P := by
    have h := @condIndepField_congr_of_ae_eq Ω m P _ Ω ({J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j} → Finset ℚ → S) Ω A _
      (B ⊔ entryField η fun _ ↦ True) id id y y' id id (hid hAm) hy (hid (sup_le hBm hηm)) (hid hAm) hy' (hid (sup_le hBm hηm))
      .rfl hyy' .rfl
    simp only [MeasurableSpace.comap_id] at h
    exact h.1 h4
  refine condIndepField_comm.1 (condIndepField_of_between ?_ ?_ le_rfl (sup_le hBm hηm) hAm (condIndepField_comm.1 h5))
  · refine (MeasurableSpace.comap_process_pi fun (J : {J : SetIndex ℚ d // ∀ j ∈ J.1, c ≤ j}) ω ↦
      f.codedArray (fun K ↦ η K ω) J.1).trans_le (iSup_le fun J ↦ ?_)
    exact (comap_codedArray_le hf η J.1).trans (entryField_mono fun K hK j hj ↦ J.2 j (hK hj))
  · exact (entryField_mono fun _ _ ↦ trivial).trans le_sup_right

/-- A contraction `q` of the rationals that fixes the integers `≥ 0`: the entries of `W` on the sets
of integers with the smallest element `n` are conditionally independent of the `η_J` with
`J ⊂ [n, ∞)`, given those with `J = q (J')` for a set `J' ⊂ [n, ∞)`. -/
private lemma condIndepField_contraction (hW : ∀ K, Measurable (W K)) (hη : ∀ J, Measurable (η J))
    (hpair : IsContractableOnSets (fun (J : SetIndex ℚ ⊤) ω ↦ (W (J.1.map (inRight ℚ).toEmbedding) ω, padArray η J.1 ω)) P)
    (q : ℚ ↪o ℚ) (hq : ∀ k : ℕ, q k = k) (n : ℕ) :
    CondIndepField (entryField η fun J ↦ ∃ J' : SetIndex ℚ d, (∀ j ∈ J'.1, (n : ℚ) ≤ j) ∧ J'.map q.toEmbedding = J)
      (entryField (fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) fun K ↦ IsLeast (K : Set ℕ) n)
      (entryField η fun J ↦ ∀ j ∈ J.1, (n : ℚ) ≤ j) P := by
  let X : Finset ℕ → Ω → S := fun K ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)
  have hX : ∀ K, Measurable (X K) := fun K ↦ hW _
  let ξ : Ω → {K : Finset ℕ // IsLeast (K : Set ℕ) n} → S := fun ω K ↦ X K ω
  let u : Ω → {J : SetIndex ℚ d // ∀ j ∈ J.1, (n : ℚ) ≤ j} → I := fun ω J ↦ η (J.1.map q.toEmbedding) ω
  let v : Ω → {J : SetIndex ℚ d // ∀ j ∈ J.1, (n : ℚ) ≤ j} → I := fun ω J ↦ η J ω
  have hξ : Measurable ξ := .of_eval fun K ↦ hX _
  have hu : Measurable u := .of_eval fun J ↦ hη _
  have hv : Measurable v := .of_eval fun J ↦ hη _
  have hid : IdentDistrib (fun ω ↦ (ξ ω, u ω)) (fun ω ↦ (ξ ω, v ω)) P P := by
    have h := (identDistrib_pair_map hW hη hpair q (.refl _)).comp
      (u := fun y : (Finset ℚ → S) × (SetIndex ℚ d → I) ↦ (fun K : {K : Finset ℕ // IsLeast (K : Set ℕ) n} ↦ y.1 (K.1.map Nat.castEmbedding),
        fun J : {J : SetIndex ℚ d // ∀ j ∈ J.1, (n : ℚ) ≤ j} ↦ y.2 J.1)) (by fun_prop)
    have e1 (K : Finset ℕ) : (K.map (Nat.castEmbedding : ℕ ↪ ℚ)).map q.toEmbedding = K.map Nat.castEmbedding :=
      finset_map_eq_self fun k hk ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
        exact hq j
    have e2 (K : Finset ℚ) : K.map (RelEmbedding.refl (· ≤ ·) : ℚ ↪o ℚ).toEmbedding = K := Finset.map_refl
    have e3 (J : SetIndex ℚ d) : J.map (RelEmbedding.refl (· ≤ ·) : ℚ ↪o ℚ).toEmbedding = J := SetIndex.map_refl J
    simp only [Function.comp_def, e1, e2, e3] at h
    exact h
  have hle {J : SetIndex ℚ d} (hJ : ∀ j ∈ J.1, (n : ℚ) ≤ j) : ∀ j ∈ (J.map q.toEmbedding).1, (n : ℚ) ≤ j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact (hq n).symm.trans_le (q.monotone (hJ i hi))
  have hcu : MeasurableSpace.comap u inferInstance =
      entryField η fun J ↦ ∃ J' : SetIndex ℚ d, (∀ j ∈ J'.1, (n : ℚ) ≤ j) ∧ J'.map q.toEmbedding = J := by
    refine (MeasurableSpace.comap_process_pi fun J : {J : SetIndex ℚ d // ∀ j ∈ J.1, (n : ℚ) ≤ j} ↦ η (J.1.map q.toEmbedding)).trans ?_
    refine le_antisymm (iSup_le fun J ↦ comap_le_entryField ⟨J.1, J.2, rfl⟩) (iSup₂_le ?_)
    rintro _ ⟨J, hJ, rfl⟩
    exact le_iSup (fun J : {J : SetIndex ℚ d // ∀ j ∈ J.1, (n : ℚ) ≤ j} ↦ MeasurableSpace.comap (η (J.1.map q.toEmbedding)) inferInstance) ⟨J, hJ⟩
  have hcv : MeasurableSpace.comap v inferInstance = entryField η fun J ↦ ∀ j ∈ J.1, (n : ℚ) ≤ j := comap_subtype_eq_entryField η _
  have hcξ : MeasurableSpace.comap ξ inferInstance = entryField X fun K ↦ IsLeast (K : Set ℕ) n := comap_subtype_eq_entryField X _
  have h := condIndepField_of_identDistrib_of_comap_le hξ hu hv hid <| by
    rw [hcu, hcv]
    refine entryField_mono ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact hle hJ
  rwa [hcu, hcv, hcξ] at h

/-- Step for [kallenberg2021], Lemma 28.16, second pass, for the integer inputs: the entries on the
sets of integers with the smallest element `n` are conditionally independent of the other entries
and of `η`, given the `η_J` for the sets `J` of integers `≥ n`. -/
private lemma condIndepField_isLeast_nat (hW : ∀ K, Measurable (W K))
    (hcon : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P) (hs : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀)
    (hf : ∀ n, Measurable (f n)) (hη : IsUniformFamily η P)
    (hcode : ∀ᵐ ω ∂P, ∀ J : SetIndex ℚ d, leftSlice s₀ W J.1 ω = f.codedArray (fun K ↦ η K ω) J)
    (hci : CondIndepField (MeasurableSpace.comap (fun ω (J : SetIndex ℚ d) ↦ leftSlice s₀ W J.1 ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ η J ω) inferInstance) (MeasurableSpace.comap (fun ω K ↦ W K ω) inferInstance) P) (n : ℕ) :
    CondIndepField (entryField (fun J : SetIndex ℕ d ↦ η (J.map Nat.castEmbedding)) fun J ↦ ∀ j ∈ J.1, n ≤ j)
      (entryField (fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) fun K ↦ IsLeast (K : Set ℕ) n)
      ((entryField (fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) fun K ↦ ¬ IsLeast (K : Set ℕ) n) ⊔
        entryField (fun J : SetIndex ℕ d ↦ η (J.map Nat.castEmbedding)) fun _ ↦ True) P := by
  have hηm := hη.measurable
  have hpair := isContractableOnSets_padArray hW hcon hs hf hη hcode hci
  have h0 := condIndepField_isLeast_rat hW hcon hs hf hηm hcode hci n
  have h1 := condIndepField_contraction hW hηm hpair contractFloor contractFloor_natCast n
  have h2 := condIndepField_contraction hW hηm hpair contractCeil contractCeil_natCast n
  have hleast (K : Finset ℕ) : IsLeast (((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding : Finset (ℚ ⊕ₗ ℚ)) : Set (ℚ ⊕ₗ ℚ))
      (inRight ℚ (n : ℚ)) ↔ IsLeast (K : Set ℕ) n := by
    have hmem (k : ℕ) : inRight ℚ (k : ℚ) ∈ (K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding ↔ k ∈ K :=
      (Finset.mem_map' (inRight ℚ).toEmbedding (a := (k : ℚ))).trans (Finset.mem_map' Nat.castEmbedding)
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨(hmem n).1 h, fun k hk ↦ Nat.cast_le.1 ((inRight ℚ).le_iff_le.1 (h' ((hmem k).2 hk)))⟩
    · rintro ⟨h, h'⟩
      refine ⟨(hmem n).2 h, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ht)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hs
      exact (inRight ℚ).monotone (Nat.cast_le.2 (h' hk))
  let p₁ : SetIndex ℚ d → Prop := fun J ↦ ∃ J' : SetIndex ℚ d, (∀ j ∈ J'.1, (n : ℚ) ≤ j) ∧ J'.map contractFloor.toEmbedding = J
  let p₂ : SetIndex ℚ d → Prop := fun J ↦ ∃ J' : SetIndex ℚ d, (∀ j ∈ J'.1, (n : ℚ) ≤ j) ∧ J'.map contractCeil.toEmbedding = J
  have hp (q : ℚ ↪o ℚ) (hq : ∀ k : ℕ, q k = k) (J : SetIndex ℚ d) :
      (∃ J' : SetIndex ℚ d, (∀ j ∈ J'.1, (n : ℚ) ≤ j) ∧ J'.map q.toEmbedding = J) → ∀ j ∈ J.1, (n : ℚ) ≤ j := by
    rintro ⟨J', hJ', rfl⟩ j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact (hq n).symm.trans_le (q.monotone (hJ' i hi))
  have hp₁ : ∀ J, p₁ J → ∀ j ∈ J.1, (n : ℚ) ≤ j := hp _ contractFloor_natCast
  have hp₂ : ∀ J, p₂ J → ∀ j ∈ J.1, (n : ℚ) ≤ j := hp _ contractCeil_natCast
  have hE (p : SetIndex ℚ d → Prop) : entryField η p ≤ m := entryField_le hηm
  have hXm (p : Finset ℕ → Prop) :
      entryField (fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) p ≤ m := entryField_le fun _ ↦ hW _
  have hBm : (entryField W fun K ↦ ¬ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ n)) ≤ m := entryField_le hW
  -- the inputs of the two contractions are conditionally independent given the common ones
  have h12 : CondIndepField (entryField η fun J ↦ p₁ J ∧ p₂ J) (entryField η p₁) (entryField η p₂) P :=
    condIndepField_entryField_of_iIndepFun hηm hη.iIndepFun p₁ p₂
  have h3 := (condIndepField_sup_iff (hE p₂) (hXm fun K ↦ IsLeast (K : Set ℕ) n) (hE _) (hE p₁)).2 ⟨h12, by
    rw [sup_eq_right.2 (entryField_mono fun _ h ↦ h.2)]
    exact condIndepField_comm.1 (condIndepField_mono le_rfl (entryField_mono hp₁) h2)⟩
  have h4 := condIndepField_comm.1 (condIndepField_mono le_rfl le_sup_right h3)
  have h5 := (condIndepField_sup_iff (hE p₁) (hE fun J ↦ ∀ j ∈ J.1, (n : ℚ) ≤ j) (hE _) (hXm fun K ↦ IsLeast (K : Set ℕ) n)).2 ⟨h4, by
    rw [sup_eq_right.2 (entryField_mono fun _ h ↦ h.1)]
    exact h1⟩
  have h6 := condIndepField_mono le_rfl le_sup_right h5
  have hXA : (entryField (fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) fun K ↦ IsLeast (K : Set ℕ) n) ≤
      entryField W fun K ↦ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ n) :=
    iSup₂_le fun K hK ↦ comap_le_entryField ((hleast K).2 hK)
  have h7 := (condIndepField_sup_iff (hE fun J ↦ ∀ j ∈ J.1, (n : ℚ) ≤ j) (sup_le hBm (hE fun _ ↦ True)) (hE _)
    (hXm fun K ↦ IsLeast (K : Set ℕ) n)).2 ⟨h6, by
      rw [sup_eq_right.2 (entryField_mono fun J h ↦ hp₁ J h.1)]
      exact condIndepField_mono hXA le_rfl h0⟩
  have hηnat : (entryField (fun J : SetIndex ℕ d ↦ η (J.map Nat.castEmbedding)) fun _ ↦ True) ≤ entryField η fun _ ↦ True :=
    iSup₂_le fun J _ ↦ comap_le_entryField trivial
  refine condIndepField_comm.1 (condIndepField_of_between ?_ ?_ ?_ (sup_le (hE _) (sup_le hBm (hE _))) (hXm _) (condIndepField_comm.1 h7))
  · -- the common inputs are the integer ones
    refine iSup₂_le ?_
    rintro J ⟨⟨J₁, h₁, e₁⟩, J₂, h₂, e₂⟩
    have hJ : ∀ j ∈ J.1, ∃ k : ℕ, n ≤ k ∧ (k : ℚ) = j := by
      intro j hj
      have hj₁ := hj
      rw [← e₁] at hj₁
      have hj₂ := hj
      rw [← e₂] at hj₂
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hj₁
      obtain ⟨z, -, hz⟩ := Finset.mem_map.1 hj₂
      obtain ⟨k, hk⟩ := exists_int_eq_of_contract_eq (hx.trans hz.symm)
      have hkj : (k : ℚ) = j := hk.symm.trans hx
      have hnk : (n : ℤ) ≤ k := by
        have := hp₁ J ⟨J₁, h₁, e₁⟩ j hj
        rw [← hkj] at this
        exact_mod_cast this
      refine ⟨k.toNat, by omega, ?_⟩
      rw [← hkj, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    obtain ⟨L, rfl⟩ := SetIndex.exists_map_eq (Nat.castEmbedding : ℕ ↪ ℚ) (J := J) fun j hj ↦ by
      obtain ⟨k, -, hk⟩ := hJ j hj
      exact ⟨k, hk⟩
    refine comap_le_entryField (X := fun J : SetIndex ℕ d ↦ η (J.map Nat.castEmbedding)) (p := fun J ↦ ∀ j ∈ J.1, n ≤ j) (i := L) fun l hl ↦ ?_
    obtain ⟨k, hk, hkl⟩ := hJ l (Finset.mem_map_of_mem Nat.castEmbedding hl)
    exact (Nat.cast_injective hkl : k = l) ▸ hk
  · exact ((entryField_mono fun _ _ ↦ trivial).trans hηnat).trans (le_sup_right.trans le_sup_right)
  · refine (sup_le (iSup₂_le fun K hK ↦ ?_) (hηnat.trans le_sup_right)).trans le_sup_right
    exact (comap_le_entryField (X := W) (p := fun K ↦ ¬ IsLeast (K : Set (ℚ ⊕ₗ ℚ)) (inRight ℚ n)) (mt (hleast K).1 hK)).trans le_sup_left

end Coupled

/-! ### A null set that contains a copy of every Borel space -/

section Cantor

/-- The Cantor set has Lebesgue measure `0`. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have h3 (x : ℝ) : volume (AffineMap.homothety x (3⁻¹ : ℝ) '' cantorSet) = ENNReal.ofReal 3⁻¹ * volume cantorSet := by
    rw [Measure.addHaar_image_homothety]
    simp
  have e1 : (· / 3) '' cantorSet = AffineMap.homothety (0 : ℝ) (3⁻¹ : ℝ) '' cantorSet := by
    refine congrArg (· '' cantorSet) (funext fun x ↦ ?_)
    simp [AffineMap.homothety_apply]
    ring
  have e2 : (fun x ↦ (2 + x) / 3) '' cantorSet = AffineMap.homothety (1 : ℝ) (3⁻¹ : ℝ) '' cantorSet := by
    refine congrArg (· '' cantorSet) (funext fun x ↦ ?_)
    simp [AffineMap.homothety_apply]
    ring
  have hle : volume cantorSet ≤ ENNReal.ofReal 3⁻¹ * volume cantorSet + ENNReal.ofReal 3⁻¹ * volume cantorSet := by
    conv_lhs => rw [cantorSet_eq_union_halves, e1, e2]
    exact (measure_union_le _ _).trans_eq (by rw [h3, h3])
  have hfin : volume cantorSet ≠ ∞ := isCompact_cantorSet.measure_lt_top.ne
  by_contra h0
  have hpos : 0 < (volume cantorSet).toReal := ENNReal.toReal_pos h0 hfin
  have h := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  linarith

/-- Every Borel space can be embedded, by a measurable embedding, in a subset of `[0, 1]` of
Lebesgue measure `0`. -/
theorem exists_measurableEmbedding_volume_range_eq_zero (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] :
    ∃ k : S → I, MeasurableEmbedding k ∧ volume (Set.range k) = 0 := by
  let C : Set I := Subtype.val ⁻¹' cantorSet
  have hCm : MeasurableSet C := measurable_subtype_coe isClosed_cantorSet.measurableSet
  have hC0 : volume C = 0 :=
    (volume_preimage_coe measurableSet_Icc.nullMeasurableSet isClosed_cantorSet.measurableSet).trans
      (measure_mono_null Set.inter_subset_left volume_cantorSet)
  have hCB : StandardBorelSpace C := hCm.standardBorel
  have hCc : ¬ Countable C := by
    intro hc
    let r : (ℕ → Bool) → C := fun b ↦
      ⟨⟨(cantorSetHomeomorphNatToBool.symm b).1, cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm b).2⟩,
        (cantorSetHomeomorphNatToBool.symm b).2⟩
    have hr : Function.Injective r := fun a b h ↦
      cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext (congrArg (fun c : C ↦ (c.1 : ℝ)) h))
    have hcB : Countable (ℕ → Bool) := hr.countable
    obtain ⟨g, hg⟩ := hcB.exists_injective_nat
    classical
    refine Function.cantor_injective (fun s : Set ℕ ↦ g fun n ↦ decide (n ∈ s)) fun s t h ↦ Set.ext fun n ↦ ?_
    exact decide_eq_decide.1 (congrFun (hg h) n)
  have hIc : ¬ Countable I := fun hc ↦ hCc (Subtype.val_injective.countable (f := fun c : C ↦ c.1))
  let e : I ≃ᵐ C := PolishSpace.measurableEquivOfNotCountable hIc hCc
  refine ⟨fun s ↦ (e ((unitInterval.sigmoid ∘ embeddingReal S) s)).1,
    (MeasurableEmbedding.subtype_coe hCm).comp (e.measurableEmbedding.comp (measurableEmbedding_sigmoid_comp_embeddingReal S)),
    measure_mono_null ?_ hC0⟩
  rintro _ ⟨s, rfl⟩
  exact (e _).2

end Cantor

/-! ### The recursion lemma -/

section Recursion

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Step for [kallenberg2021], Lemma 28.16, on some probability space: there are an array `X₁` with
the law of `X` and a U-array `η` with the properties of the lemma. The entry `X₁_∅` is a function of
`η_∅` almost surely only. -/
private lemma exists_coupled_array [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ}
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X₁ : SetIndex ℕ (d + 1 : ℕ) → Ω' → S) (η : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ (∀ J, Measurable (X₁ J)) ∧ IdentDistrib (fun ω J ↦ X J ω) (fun ω J ↦ X₁ J ω) P P' ∧ IsUniformFamily η P' ∧
        IsContractableOnSetsPair X₁ η P' ∧ (∃ φ : I → S, Measurable φ ∧ ∀ᵐ ω ∂P', X₁ .empty ω = φ (η .empty ω)) ∧
          ∀ n : ℕ, CondIndepField (entryField η fun K ↦ ∀ j ∈ K.1, n ≤ j) (entryField X₁ fun K ↦ IsLeast (K.1 : Set ℕ) n)
            ((entryField X₁ fun K ↦ ¬ IsLeast (K.1 : Set ℕ) n) ⊔ entryField η fun _ ↦ True) P' := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let s₀ : S := X .empty ω₀
  obtain ⟨Q, hQ, hQX⟩ := exists_samePattern_extension (ℚ ⊕ₗ ℚ) hX hcon
  -- the array on the finite subsets of `ℚ ⊕ₗ ℚ`, constant on the sets with more than `d + 1` elements
  let W₀ : Finset (ℚ ⊕ₗ ℚ) → (SetIndex (ℚ ⊕ₗ ℚ) (d + 1 : ℕ) → S) → S := fun K x ↦
    if h : (K.card : ℕ∞) ≤ (d + 1 : ℕ) then x ⟨K, h⟩ else s₀
  have hW₀ : ∀ K, Measurable (W₀ K) := fun K ↦ by
    by_cases h : (K.card : ℕ∞) ≤ (d + 1 : ℕ)
    · simp only [W₀, h, dite_true]
      exact measurable_pi_apply _
    · simp only [W₀, h, dite_false]
      exact measurable_const
  have hs₀ : ∀ K, d + 1 < K.card → ∀ x, W₀ K x = s₀ := fun K hK x ↦ dite_eq_right fun h ↦ hK.not_ge (Nat.cast_le.1 h)
  have hcon₀ : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W₀ K) Q := by
    refine samePattern_self_iff.1 fun n p q ↦ ?_
    let u : (SetIndex (Fin n) (d + 1 : ℕ) → S) → SetIndex (Fin n) ⊤ → S := fun y J ↦
      if h : (J.1.card : ℕ∞) ≤ (d + 1 : ℕ) then y ⟨J.1, h⟩ else s₀
    have hu : Measurable u := .of_eval fun J ↦ by
      by_cases h : (J.1.card : ℕ∞) ≤ (d + 1 : ℕ)
      · simp only [u, h, dite_true]
        exact measurable_pi_apply _
      · simp only [u, h, dite_false]
        exact measurable_const
    have e (r : Fin n ↪o ℚ ⊕ₗ ℚ) : (u ∘ fun (x : SetIndex (ℚ ⊕ₗ ℚ) (d + 1 : ℕ) → S) J ↦ x (J.map r.toEmbedding)) =
        fun x J ↦ W₀ (J.map r.toEmbedding).1 x := by
      funext x J
      have hc : ((J.map r.toEmbedding).1.card : ℕ∞) = J.1.card := congrArg Nat.cast (Finset.card_map _)
      change (if h : (J.1.card : ℕ∞) ≤ (d + 1 : ℕ) then x (SetIndex.map r.toEmbedding ⟨J.1, h⟩) else s₀) =
        if h : ((J.map r.toEmbedding).1.card : ℕ∞) ≤ (d + 1 : ℕ) then x ⟨(J.map r.toEmbedding).1, h⟩ else s₀
      by_cases h : (J.1.card : ℕ∞) ≤ (d + 1 : ℕ)
      · rw [dite_eq_left h, dite_eq_left (hc.trans_le h)]
        rfl
      · rw [dite_eq_right h, dite_eq_right (fun h' ↦ h (hc.symm.trans_le h'))]
    have h := ((hQX n p (Fin.valOrderEmb n)).trans (hQX n q (Fin.valOrderEmb n)).symm).comp hu
    rwa [e p, e q] at h
  obtain ⟨Ω₁, _, P₁, π, f, η, hP₁, hπ, hf, hη, hcode, hci⟩ := exists_extension_codedArray_leftSlice (s₀ := s₀) hrep hW₀ hcon₀
  let W : Finset (ℚ ⊕ₗ ℚ) → Ω₁ → S := fun K ω ↦ W₀ K (π ω)
  have hW : ∀ K, Measurable (W K) := fun K ↦ (hW₀ K).comp hπ.measurable
  have hlift {ι : Type _} (Z : ι → (SetIndex (ℚ ⊕ₗ ℚ) (d + 1 : ℕ) → S) → S) (hZ : ∀ i, Measurable (Z i)) :
      IdentDistrib (fun ω i ↦ Z i (π ω)) (fun x i ↦ Z i x) P₁ Q := by
    have hm : Measurable fun x i ↦ Z i x := .of_eval hZ
    refine ⟨(hm.comp hπ.measurable).aemeasurable, hm.aemeasurable, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hm hπ.measurable]
    rfl
  have hconW : IsContractableOnSets (fun K : SetIndex (ℚ ⊕ₗ ℚ) ⊤ ↦ W K) P₁ := samePattern_self_iff.1 fun n p q ↦
    ((hlift (fun J : SetIndex (Fin n) ⊤ ↦ W₀ (J.map p.toEmbedding).1) fun _ ↦ hW₀ _).trans
      (samePattern_self_iff.2 hcon₀ n p q)).trans (hlift (fun J : SetIndex (Fin n) ⊤ ↦ W₀ (J.map q.toEmbedding).1) fun _ ↦ hW₀ _).symm
  have hsW : ∀ K, d + 1 < K.card → ∀ ω, W K ω = s₀ := fun K hK ω ↦ hs₀ K hK _
  let c : ℕ ↪o ℚ := Nat.castOrderEmbedding
  let X₁ : SetIndex ℕ (d + 1 : ℕ) → Ω₁ → S := fun K ↦ W ((K.1.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)
  let η₁ : SetIndex ℕ d → Ω₁ → I := fun J ↦ η (J.map Nat.castEmbedding)
  have hinj : Function.Injective fun J : SetIndex ℕ d ↦ J.map (Nat.castEmbedding : ℕ ↪ ℚ) := fun J K h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  refine ⟨Ω₁, inferInstance, P₁, X₁, η₁, hP₁, fun J ↦ hW _, ?_, isUniformFamily_comp_of_injective hη hinj, fun n p q ↦ ?_, ?_, fun n ↦ ?_⟩
  · -- the law of `X₁`
    have h1 := identDistrib_map_of_samePattern hQX (fun J ↦ measurable_pi_apply J) hX (c.trans (inRight ℚ)) (.refl _)
    have h2 := (hlift (fun J : SetIndex ℕ (d + 1 : ℕ) ↦ W₀ ((J.1.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) fun _ ↦ hW₀ _).symm
    have e1 (J : SetIndex ℕ (d + 1 : ℕ)) (x : SetIndex (ℚ ⊕ₗ ℚ) (d + 1 : ℕ) → S) :
        W₀ ((J.1.map Nat.castEmbedding).map (inRight ℚ).toEmbedding) x = x (J.map (c.trans (inRight ℚ)).toEmbedding) := by
      have hc : (((J.1.map (Nat.castEmbedding : ℕ ↪ ℚ)).map (inRight ℚ).toEmbedding).card : ℕ∞) ≤ (d + 1 : ℕ) := by
        rw [Finset.card_map, Finset.card_map]
        exact J.2
      exact (dite_eq_left hc).trans (congrArg x (Subtype.ext (Finset.map_map _ _ _)))
    have e2 (J : SetIndex ℕ (d + 1 : ℕ)) : J.map (RelEmbedding.refl (· ≤ ·) : ℕ ↪o ℕ).toEmbedding = J := SetIndex.map_refl J
    simp only [e2] at h1
    simp only [e1] at h2
    refine h1.symm.trans (h2.trans ?_)
    have e3 : (fun ω (J : SetIndex ℕ (d + 1 : ℕ)) ↦ π ω (J.map (c.trans (inRight ℚ)).toEmbedding)) = fun ω J ↦ X₁ J ω :=
      funext₂ fun ω J ↦ (e1 J (π ω)).symm
    rw [e3]
    exact .refl (Measurable.of_eval fun J ↦ hW _).aemeasurable
  · -- contractability of the pair
    have h := (identDistrib_pair_map hW hη.measurable (isContractableOnSets_padArray hW hconW hsW hf hη hcode hci)
      (p.trans c) (q.trans c)).comp
      (u := fun y : (Finset (Fin n) → S) × (SetIndex (Fin n) d → I) ↦ (fun K : SetIndex (Fin n) (d + 1 : ℕ) ↦ y.1 K.1, y.2)) (by fun_prop)
    have e1 (r : Fin n ↪o ℕ) (K : Finset (Fin n)) :
        K.map (r.trans c).toEmbedding = (K.map r.toEmbedding).map (Nat.castEmbedding : ℕ ↪ ℚ) := (Finset.map_map _ _ _).symm
    have e2 (r : Fin n ↪o ℕ) (J : SetIndex (Fin n) d) :
        J.map (r.trans c).toEmbedding = (J.map r.toEmbedding).map (Nat.castEmbedding : ℕ ↪ ℚ) := (SetIndex.map_map _ _ _).symm
    simp only [Function.comp_def, e1, e2] at h
    exact h
  · -- the entry on the empty set
    refine ⟨fun t ↦ f 0 (fun _ ↦ t) ∅, (measurable_pi_apply _).comp ((hf 0).comp (.of_eval fun _ ↦ measurable_id)), ?_⟩
    filter_upwards [hcode] with ω hω
    have h := congrFun (hω .empty) ∅
    have h1 : leftSlice s₀ W₀ (SetIndex.empty : SetIndex ℚ d).1 (π ω) ∅ = X₁ .empty ω :=
      (ite_eq_right fun h ↦ h.2 rfl).trans (congrArg (W · ω) (by simp [SetIndex.empty]))
    have h2 : f.codedArray (fun K ↦ η K ω) .empty = f 0 fun _ ↦ η₁ .empty ω := by
      refine congrArg (f 0) (funext fun A ↦ congrArg (η · ω) (Subtype.ext ?_))
      have hA : A = ∅ := Finset.eq_empty_of_isEmpty (α := Fin 0) A
      subst hA
      rfl
    rw [← h1, h, h2]
  · -- conditional independence
    have h := condIndepField_isLeast_nat hW hconW hsW hf hη hcode hci n
    exact condIndepField_mono (iSup₂_le fun K hK ↦ comap_le_entryField
        (X := fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) (i := K.1) hK)
      (sup_le_sup_right (iSup₂_le fun K hK ↦ comap_le_entryField
        (X := fun K : Finset ℕ ↦ W ((K.map Nat.castEmbedding).map (inRight ℚ).toEmbedding)) (p := fun K ↦ ¬ IsLeast (K : Set ℕ) n)
        (i := K.1) hK) _) h

/-- [kallenberg2021], Lemma 28.16, where the book's `d ≥ 1` is `d + 1`: suppose that all the
contractable arrays on `ℕ̃^d` are representable. Let `X` be a contractable array on `ℕ̃^(d+1)` with
values in a Borel space. Then on an extension of the probability space there is a U-array `η` on
`ℕ̃^d` such that the pair `(X, η)` is contractable, `X_∅` is a measurable function of `η_∅`, and for
every `n` the array made of the `X_K` where `K` has the smallest element `n` is conditionally
independent of all the other entries of `X` and of `η`, given the `η_K` with `K ⊂ {n, n + 1, …}`. -/
theorem exists_extension_condIndepField_isLeast_of_forall_hasUniformCodingOnSets [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ}
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily η P' ∧
        IsContractableOnSetsPair (fun J ω ↦ X J (π ω)) η P' ∧
          (∃ φ : I → S, Measurable φ ∧ ∀ ω : Ω', X .empty (π ω) = φ (η .empty ω)) ∧
            ∀ n : ℕ, CondIndepField
              (⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance)
              (⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance)
              ((⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance) ⊔
                ⨆ K : SetIndex ℕ d, MeasurableSpace.comap (η K) inferInstance) P' := by
  classical
  obtain ⟨Ω₁, _, P₁, X₁, η₁, hP₁, hX₁, hlaw, hη₁, hpair₁, ⟨φ₀, hφ₀, hφη⟩, hci⟩ := exists_coupled_array hrep hX hcon
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty S := ⟨X .empty ω₀⟩
  have hη₁m : Measurable fun ω J ↦ η₁ J ω := .of_eval hη₁.measurable
  obtain ⟨Ω', _, P', π, ζ, hP', hπ, hπs, hζ, hpair, -⟩ := Internal.Conditioning.exists_extension_transfer (ζ := fun _ : Ω ↦ ())
    (Measurable.of_eval hX₁) hη₁m (Measurable.of_eval hX) measurable_const hlaw
  have hζm : ∀ J, Measurable fun ω ↦ ζ ω J := fun J ↦ (measurable_pi_apply J).comp hζ
  have hXπ : ∀ J, Measurable fun ω ↦ X J (π ω) := fun J ↦ (hX J).comp hπ.measurable
  -- `ζ` is changed on a null set, with values in a null set that contains a copy of `S`
  obtain ⟨k, hk, hk0⟩ := exists_measurableEmbedding_volume_range_eq_zero S
  have hN : MeasurableSet (Set.range k) := hk.measurableSet_range
  let G : Set Ω' := {ω | ζ ω .empty ∉ Set.range k ∧ X .empty (π ω) = φ₀ (ζ ω .empty)}
  have hG : MeasurableSet G := ((hζm .empty) hN).compl.inter (measurableSet_eq_fun (hXπ .empty) (hφ₀.comp (hζm .empty)))
  have hζ0 : IdentDistrib (fun ω ↦ ζ ω .empty) (η₁ .empty) P' P₁ := hpair.comp ((measurable_pi_apply _).comp measurable_snd)
  have hGae : ∀ᵐ ω ∂P', ω ∈ G := by
    have h1 : ∀ᵐ ω ∂P', ζ ω .empty ∉ Set.range k := by
      have : P' ((fun ω ↦ ζ ω .empty) ⁻¹' Set.range k) = 0 := by
        rw [hζ0.measure_mem_eq hN, ← Measure.map_apply (hη₁.measurable _) hN, (hη₁.hasLaw _).map_eq, hk0]
      exact measure_eq_zero_iff_ae_notMem.1 this
    have h2 : ∀ᵐ ω ∂P', X .empty (π ω) = φ₀ (ζ ω .empty) :=
      hpair.symm.ae_mem_snd (t := {q : (SetIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) | q.1 .empty = φ₀ (q.2 .empty)})
        (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst) (hφ₀.comp ((measurable_pi_apply _).comp measurable_snd))) hφη
    exact h1.and h2
  let η : SetIndex ℕ d → Ω' → I := fun J ω ↦ if J = .empty ∧ ω ∉ G then k (X .empty (π ω)) else ζ ω J
  have hηm : ∀ J, Measurable (η J) := fun J ↦ by
    by_cases hJ : J = .empty
    · simp only [η, hJ, true_and]
      exact Measurable.ite hG.compl (hk.measurable.comp (hXπ _)) (hζm _)
    · simp only [η, hJ, false_and, ite_false]
      exact hζm J
  have hηζ : (fun ω J ↦ η J ω) =ᵐ[P'] ζ := by
    filter_upwards [hGae] with ω hω
    exact funext fun J ↦ ite_eq_right fun h ↦ h.2 hω
  have hXm' : Measurable fun ω J ↦ X J (π ω) := .of_eval hXπ
  have hηm' : Measurable fun ω J ↦ η J ω := .of_eval hηm
  have hlaw' : IdentDistrib (fun ω ↦ (fun J ↦ X J (π ω), fun J ↦ η J ω)) (fun ω ↦ (fun J ↦ X₁ J ω, fun J ↦ η₁ J ω)) P' P₁ :=
    (IdentDistrib.of_ae_eq (hXm'.prodMk hηm').aemeasurable (EventuallyEq.prodMk .rfl hηζ)).trans hpair
  let φ : I → S := fun t ↦ if t ∈ Set.range k then hk.invFun t else φ₀ t
  refine ⟨Ω', inferInstance, P', π, η, hP', hπ, hπs, ?_, fun n p q ↦ ?_, ⟨φ, .ite hN hk.measurable_invFun hφ₀, fun ω ↦ ?_⟩, fun n ↦ ?_⟩
  · refine (isUniformFamily_iff_hasLaw_infinitePi hηm).2 ⟨hηm'.aemeasurable, ?_⟩
    exact (hlaw'.comp measurable_snd).map_eq.trans ((isUniformFamily_iff_hasLaw_infinitePi hη₁.measurable).1 hη₁).map_eq
  · have hu (r : Fin n ↪o ℕ) : Measurable fun y : (SetIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦
        (fun J : SetIndex (Fin n) (d + 1 : ℕ) ↦ y.1 (J.map r.toEmbedding), fun J : SetIndex (Fin n) d ↦ y.2 (J.map r.toEmbedding)) :=
      (Measurable.of_eval fun J ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        (.of_eval fun J ↦ (measurable_pi_apply _).comp measurable_snd)
    exact ((hlaw'.comp (hu p)).trans (hpair₁ n p q)).trans (hlaw'.comp (hu q)).symm
  · by_cases hω : ω ∈ G
    · have h : η .empty ω = ζ ω .empty := ite_eq_right fun h ↦ h.2 hω
      rw [h]
      exact hω.2.trans (ite_eq_right hω.1).symm
    · have h : η .empty ω = k (X .empty (π ω)) := ite_eq_left ⟨rfl, hω⟩
      rw [h]
      exact ((ite_eq_left ⟨_, rfl⟩).trans (hk.leftInverse_invFun _)).symm
  · have h1 := hci n
    have hT {Ω₂ : Type _} (ϑ : SetIndex ℕ d → Ω₂ → I) :
        (entryField ϑ fun _ ↦ True) = MeasurableSpace.comap (fun ω J ↦ ϑ J ω) inferInstance := by
      rw [MeasurableSpace.comap_process_pi ϑ]
      simp [entryField]
    rw [hT, ← comap_subtype_eq_entryField, ← comap_subtype_eq_entryField, ← comap_subtype_eq_entryField, ← MeasurableSpace.comap_prodMk] at h1
    rw [← comap_pi_subtype_eq_iSup η fun K ↦ ∀ j ∈ K.1, n ≤ j,
      ← comap_pi_subtype_eq_iSup (fun K ω ↦ X K (π ω)) fun K ↦ IsLeast (K.1 : Set ℕ) n,
      ← comap_pi_subtype_eq_iSup (fun K ω ↦ X K (π ω)) fun K ↦ ¬ IsLeast (K.1 : Set ℕ) n,
      ← MeasurableSpace.comap_process_pi η, ← MeasurableSpace.comap_prodMk]
    refine (condIndepField_iff_of_identDistrib (.of_eval fun K ↦ hXπ _) (.of_eval fun K ↦ hηm _)
      ((Measurable.of_eval fun K ↦ hXπ _).prodMk hηm') (.of_eval fun K ↦ hX₁ _) (.of_eval fun K ↦ hη₁.measurable _)
      ((Measurable.of_eval fun K ↦ hX₁ _).prodMk hη₁m) ?_).2 h1
    exact hlaw'.comp (u := fun y : (SetIndex ℕ (d + 1 : ℕ) → S) × (SetIndex ℕ d → I) ↦
      (fun K : {K : SetIndex ℕ (d + 1 : ℕ) // IsLeast (K.1 : Set ℕ) n} ↦ y.1 K, fun J : {J : SetIndex ℕ d // ∀ j ∈ J.1, n ≤ j} ↦ y.2 J,
        (fun K : {K : SetIndex ℕ (d + 1 : ℕ) // ¬ IsLeast (K.1 : Set ℕ) n} ↦ y.1 K, y.2))) (by fun_prop)

end Recursion

end Kallenberg.Internal.Exchangeability
