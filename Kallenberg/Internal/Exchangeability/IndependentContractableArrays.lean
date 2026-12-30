/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.IndependentFaceArrays
public import Kallenberg.Internal.Exchangeability.FiniteSetArrayCoding
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence

/-! # Auxiliary results: Coded arrays on finite sets with independent entries

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`.

The entries of a contractable array `ξ` on `ℕ̃^d` with independent entries have laws that depend
only on the number of indices. So there is an array of the same kind on `T̃^d`, for every ordered
set `T`: the coordinates under the product measure `levelProduct ξ P T`. For `T = Fin n ×ₗ ℕ`, the
sets `{(i, k i) ; k i present}` turn it into a separately exchangeable array on `ℤ₊^n`, to which the
result for such arrays applies. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {d : ℕ∞}

/-! ### Coded arrays and order embeddings -/

omit [MeasurableSpace E] in
/-- The map of the index sets induced by an embedding is injective. -/
private theorem setIndex_map_injective {T T' : Type*} (p : T ↪ T') : Function.Injective fun J : SetIndex T d ↦ J.map p :=
  fun _ _ h ↦ Subtype.ext (Finset.map_injective p (congrArg Subtype.val h))

/-! ### The law of an entry depends only on the number of indices -/

/-- Step for [kallenberg2021], Corollary 28.7 (ii): the law of the entry `ξ_J` of a contractable
array on `ℕ̃^d` depends only on the number of elements of `J`. -/
theorem map_eq_map_of_card_eq_of_isContractableOnSets {ξ : SetIndex ℕ d → Ω → E} (hcon : IsContractableOnSets ξ P)
    {J K : SetIndex ℕ d} (h : J.1.card = K.1.card) : P.map (ξ J) = P.map (ξ K) := by
  let U : SetIndex (Fin J.1.card) d := ⟨Finset.univ, by simpa using J.2⟩
  have hJ : U.map (J.1.orderEmbOfFin rfl).toEmbedding = J := Subtype.ext (Finset.map_orderEmbOfFin_univ J.1 rfl)
  have hK : U.map (K.1.orderEmbOfFin h.symm).toEmbedding = K := Subtype.ext (Finset.map_orderEmbOfFin_univ K.1 h.symm)
  have hd := ((hcon J.1.card _ ⟨J.1.orderEmbOfFin rfl, rfl⟩ _ ⟨K.1.orderEmbOfFin h.symm, rfl⟩).comp
    (measurable_pi_apply U)).map_eq
  change P.map (ξ (U.map (J.1.orderEmbOfFin rfl).toEmbedding)) = P.map (ξ (U.map (K.1.orderEmbOfFin h.symm).toEmbedding)) at hd
  rwa [hJ, hK] at hd

/-! ### The array with the same laws on another ordered set -/

/-- The law, on the arrays on `T̃^d`, of independent entries where the entry at `K` has the law of
the entry of `ξ` at `{0, …, |K| - 1}`. -/
private noncomputable def levelProduct (ξ : SetIndex ℕ d → Ω → E) (P : Measure Ω) (T : Type*) : Measure (SetIndex T d → E) :=
  Measure.infinitePi fun K : SetIndex T d ↦ P.map (ξ ⟨Finset.range K.1.card, by simpa using K.2⟩)

/-- The law of a subfamily of the coordinates under `levelProduct`. It depends only on the numbers
of elements of the indices. -/
private theorem levelProduct_map_comp [IsProbabilityMeasure P] {ξ : SetIndex ℕ d → Ω → E} {T α : Type*} {s : α → SetIndex T d} (hs : Function.Injective s) :
    (levelProduct ξ P T).map (fun x a ↦ x (s a)) =
      Measure.infinitePi fun a ↦ P.map (ξ ⟨Finset.range (s a).1.card, by simpa using (s a).2⟩) := by
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun K : SetIndex T d ↦ P.map (ξ ⟨Finset.range K.1.card, by simpa using K.2⟩)) hs

/-- The measure `levelProduct` is a probability measure. -/
private theorem isProbabilityMeasure_levelProduct [IsProbabilityMeasure P] (ξ : SetIndex ℕ d → Ω → E) (T : Type*) :
    IsProbabilityMeasure (levelProduct ξ P T) := by
  unfold levelProduct
  infer_instance

/-- The coordinates are independent under `levelProduct`. -/
private theorem iIndepFun_levelProduct [IsProbabilityMeasure P] (ξ : SetIndex ℕ d → Ω → E) (T : Type*) :
    iIndepFun (fun (K : SetIndex T d) (x : SetIndex T d → E) ↦ x K) (levelProduct ξ P T) := by
  exact iIndepFun_infinitePi (X := fun (_ : SetIndex T d) (e : E) ↦ e) fun _ ↦ measurable_id

/-- On the subsets of a finite set of points, in increasing order, the array `ξ` and the coordinates
under `levelProduct` have the same law. -/
private theorem identDistrib_levelProduct {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {T : Type*} [LinearOrder T] {n : ℕ} (p : Fin n ↪o ℕ) (q : Fin n ↪o T) :
    IdentDistrib (fun ω (K : SetIndex (Fin n) d) ↦ ξ (K.map p.toEmbedding) ω)
      (fun (x : SetIndex T d → E) (K : SetIndex (Fin n) d) ↦ x (K.map q.toEmbedding)) P (levelProduct ξ P T) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine ⟨(measurable_pi_iff.2 fun K ↦ hξ _).aemeasurable, (measurable_pi_iff.2 fun K ↦ measurable_pi_apply _).aemeasurable, ?_⟩
  rw [(hind.precomp (setIndex_map_injective p.toEmbedding)).map_fun_eq_infinitePi_map fun K ↦ hξ _,
    levelProduct_map_comp (setIndex_map_injective q.toEmbedding)]
  congr 1
  funext K
  exact map_eq_map_of_card_eq_of_isContractableOnSets hcon (by simp [SetIndex.map])

/-- Independence of a family depends only on its joint law. -/
private theorem iIndepFun_of_identDistrib_pi {Ω' ι : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ι → Ω → S} {Y : ι → Ω' → S} (h : IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P P') (hX : iIndepFun X P) :
    iIndepFun Y P' := by
  have hi (i : ι) : P.map (X i) = P'.map (Y i) := (h.comp (measurable_pi_apply i)).map_eq
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ h.aemeasurable_snd, ← h.map_eq, hX.map_fun_eq_infinitePi_map₀ h.aemeasurable_fst]
  simp_rw [hi]

/-- If the array coded from `ξ` has independent entries, so does the array coded from the
coordinates under `levelProduct`. -/
private theorem iIndepFun_codedArray_levelProduct {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) (T : Type*) [LinearOrder T] :
    iIndepFun (fun (J : SetIndex T d) (x : SetIndex T d → E) ↦ f.codedArray x J) (levelProduct ξ P T) := by
  classical
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hprob' := isProbabilityMeasure_levelProduct (P := P) ξ T
  rw [iIndepFun_iff_finset]
  intro s
  let F : Finset T := s.biUnion fun J ↦ J.1
  let q : Fin F.card ↪o T := F.orderEmbOfFin rfl
  have hsub (J : s) : ∀ t ∈ J.1.1, t ∈ Set.range q.toEmbedding := fun t ht ↦ by
    change t ∈ Set.range (F.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨J.1, J.2, ht⟩)
  choose φ hφ using fun J : s ↦ SetIndex.exists_map_eq q.toEmbedding (hsub J)
  have hφinj : Function.Injective φ := fun J K h ↦ Subtype.ext (by rw [← hφ J, ← hφ K, h])
  have hlaw := (identDistrib_levelProduct hξ hind hcon (Fin.valOrderEmb F.card) q).comp
    (u := fun (y : SetIndex (Fin F.card) d → E) (J : SetIndex (Fin F.card) d) ↦ f.codedArray y J)
    (measurable_pi_iff.2 fun J ↦ measurable_codedArray hf J)
  have h1 : iIndepFun (fun (J : SetIndex (Fin F.card) d) ω ↦
      f.codedArray (fun K ↦ ξ (K.map (Fin.valOrderEmb F.card).toEmbedding) ω) J) P := by
    have h := hη.precomp (setIndex_map_injective (Fin.valOrderEmb F.card).toEmbedding)
    refine h.congr fun J ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    exact (codedArray_map f (Fin.valOrderEmb F.card) (fun K ↦ ξ K ω) J).symm
  have h2 := (iIndepFun_of_identDistrib_pi hlaw h1).precomp hφinj
  refine h2.congr fun J ↦ Filter.Eventually.of_forall fun x ↦ ?_
  change f.codedArray (fun K ↦ x (K.map q.toEmbedding)) (φ J) = f.codedArray x J.1
  rw [codedArray_map, hφ]

/-! ### The sets of points of an index whose coordinates may be absent -/

/-- The increasing map `i ↦ (i, k i)`, with the value `0` for the absent coordinates. -/
private def graphEmb {n : ℕ} (k : Fin n → Option ℕ) : Fin n ↪o (Fin n ×ₗ ℕ) :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (i, (k i).getD 0)) fun _ _ h ↦ Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- The set of the present coordinates, as an element of an index set. -/
private def presentIndex {n : ℕ} (hn : (n : ℕ∞) ≤ d) (k : Fin n → Option ℕ) : SetIndex (Fin n) d :=
  ⟨presentCoords k, le_trans (by simpa using Finset.card_le_univ (presentCoords k)) hn⟩

/-- The set `{(i, k i) ; k i present}`. The absent coordinates are omitted. -/
private def graphIndex {n : ℕ} (hn : (n : ℕ∞) ≤ d) (k : Fin n → Option ℕ) : SetIndex (Fin n ×ₗ ℕ) d :=
  (presentIndex hn k).map (graphEmb k).toEmbedding

/-- The elements of `graphIndex`. -/
private theorem mem_graphIndex {n : ℕ} {hn : (n : ℕ∞) ≤ d} {k : Fin n → Option ℕ} {i : Fin n} {a : ℕ} :
    toLex (i, a) ∈ (graphIndex hn k).1 ↔ k i = some a := by
  simp only [graphIndex, presentIndex, SetIndex.map, Finset.mem_map, presentCoords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h⟩
    have h' : (j, (k j).getD 0) = (i, a) := toLex.injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hj
    simp [hb]
  · intro h
    refine ⟨i, by simp [h], ?_⟩
    change toLex (i, (k i).getD 0) = toLex (i, a)
    simp [h]

/-- The set determines the index. -/
private theorem graphIndex_injective {n : ℕ} (hn : (n : ℕ∞) ≤ d) : Function.Injective (graphIndex hn) := fun k l h ↦ by
  funext i
  refine Option.ext fun a ↦ ?_
  rw [← mem_graphIndex (hn := hn), ← mem_graphIndex (hn := hn), h]

/-- The number of elements of `graphIndex` is the number of the present coordinates. -/
private theorem card_graphIndex {n : ℕ} (hn : (n : ℕ∞) ≤ d) (k : Fin n → Option ℕ) :
    (graphIndex hn k).1.card = (presentCoords k).card := Finset.card_map _

/-- The set of the index `k` restricted to a set `A` of present coordinates is the image of `A`. -/
private theorem graphIndex_restrict {n : ℕ} (hn : (n : ℕ∞) ≤ d) (k : Fin n → Option ℕ) {A : SetIndex (Fin n) d}
    (hA : A.1 ⊆ presentCoords k) :
    graphIndex hn (fun i ↦ if i ∈ A.1 then k i else none) = A.map (graphEmb k).toEmbedding := by
  refine Subtype.ext (Finset.ext fun t ↦ ?_)
  obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective t
  rw [mem_graphIndex]
  simp only [SetIndex.map, Finset.mem_map]
  constructor
  · intro h
    by_cases hi : i ∈ A.1
    · rw [ite_eq_left hi] at h
      refine ⟨i, hi, ?_⟩
      change toLex (i, (k i).getD 0) = toLex (i, a)
      simp [h]
    · simp [hi] at h
  · rintro ⟨j, hj, h⟩
    have h' : (j, (k j).getD 0) = (i, a) := toLex.injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    have hs : (k j).isSome := by simpa [presentCoords] using hA hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    simp [hj, hb]

/-- The coding functions of the array on `ℤ₊^n` deduced from a coding function for sets. -/
private def faceCoding (f : CodingFamily E S) (n : ℕ) (A : Finset (Fin n)) (y : Finset (Fin n) → E) : S :=
  f A.card fun B ↦ y (B.map (A.orderEmbOfFin rfl).toEmbedding)

omit [MeasurableSpace E] [MeasurableSpace S] in
/-- The coded array at the set of an index `k` is an array coded from the subindices of `k`. -/
private theorem codedArray_graphIndex (f : CodingFamily E S) {n : ℕ} (hn : (n : ℕ∞) ≤ d) (x : SetIndex (Fin n ×ₗ ℕ) d → E)
    (k : Fin n → Option ℕ) :
    f.codedArray x (graphIndex hn k) = faceCodedArray (faceCoding f n) (fun h ↦ x (graphIndex hn h)) k := by
  rw [graphIndex, ← codedArray_map]
  change f (presentCoords k).card _ = f (presentCoords k).card _
  congr 1
  funext B
  have hB : B.map ((presentCoords k).orderEmbOfFin rfl).toEmbedding ⊆ presentCoords k := fun i hi ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.orderEmbOfFin_mem _ rfl j
  exact congrArg x (graphIndex_restrict hn k
    (A := ⟨B.map ((presentCoords k).orderEmbOfFin rfl).toEmbedding,
      le_trans (Nat.cast_le.2 (Finset.card_le_card hB)) (presentIndex hn k).2⟩) hB).symm

/-- Under `levelProduct`, the array `k ↦ x_{s(k)}` is separately exchangeable. -/
private theorem isSeparatelyExchangeableOnOption_graphIndex [IsProbabilityMeasure P] (ξ : SetIndex ℕ d → Ω → E) {n : ℕ}
    (hn : (n : ℕ∞) ≤ d) :
    IsSeparatelyExchangeableOnOption (fun (k : Fin n → Option ℕ) (x : SetIndex (Fin n ×ₗ ℕ) d → E) ↦ x (graphIndex hn k))
      (levelProduct ξ P (Fin n ×ₗ ℕ)) := by
  have hcard (p : Fin n → Equiv.Perm ℕ) (k : Fin n → Option ℕ) :
      (graphIndex hn fun i ↦ (k i).map (p i)).1.card = (graphIndex hn k).1.card := by
    rw [card_graphIndex, card_graphIndex]
    congr 1
    ext i
    simp [presentCoords]
  have hinj (p : Fin n → Equiv.Perm ℕ) : Function.Injective fun k : Fin n → Option ℕ ↦ graphIndex hn fun i ↦ (k i).map (p i) :=
    fun k l h ↦ funext fun i ↦ Option.map_injective (p i).injective (congrFun (graphIndex_injective hn h) i)
  rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
  refine ⟨(measurable_pi_iff.2 fun K ↦ measurable_pi_apply _).aemeasurable,
    (measurable_pi_iff.2 fun K ↦ measurable_pi_apply _).aemeasurable, ?_⟩
  refine (levelProduct_map_comp (hinj p)).trans (Eq.trans ?_ (levelProduct_map_comp (hinj p')).symm)
  congr 1
  funext k
  congr 3
  rw [hcard p k, hcard p' k]

/-! ### Independence of an entry from the entries at the proper subsets -/

/-- Step for [kallenberg2021], Corollary 28.7 (ii), the necessity: let `ξ` be a contractable array
on `ℕ̃^d` with independent entries. If the array `η_J = f (ξ̂_J)` has independent entries, then
`η_J` is independent of the `ξ_K` with `K ⊂ J`, `K ≠ J`. -/
theorem indep_codedArray_of_iIndepFun_codedArray {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) (J : SetIndex ℕ d) :
    Indep (MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance)
      (⨆ (K : SetIndex ℕ d) (_ : K.1 ⊂ J.1), MeasurableSpace.comap (ξ K) inferInstance) P := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨n, hnJ⟩ : ∃ n, J.1.card = n := ⟨_, rfl⟩
  have hn : (n : ℕ∞) ≤ d := hnJ ▸ J.2
  let T := Fin n ×ₗ ℕ
  let ρ : Measure (SetIndex T d → E) := levelProduct ξ P T
  -- the array on `ℤ₊^n`, and the result at an index without absent coordinate
  have hface : iIndepFun (fun (k : Fin n → Option ℕ) (x : SetIndex T d → E) ↦
      faceCodedArray (faceCoding f n) (fun h ↦ x (graphIndex hn h)) k) ρ :=
    ((iIndepFun_codedArray_levelProduct hξ hind hcon hf hη T).precomp (graphIndex_injective hn)).congr fun k ↦
      Filter.Eventually.of_forall fun x ↦ codedArray_graphIndex f hn x k
  let k : Fin n → Option ℕ := fun _ ↦ some 0
  have hk : presentCoords k = Finset.univ := by simp [presentCoords, k]
  have hfull := (iIndepFun_faceCodedArray_iff_indep (P := ρ) (f := faceCoding f n)
    (ξ := fun (h : Fin n → Option ℕ) (x : SetIndex T d → E) ↦ x (graphIndex hn h)) (fun k ↦ measurable_pi_apply (graphIndex hn k))
    ((iIndepFun_levelProduct ξ T).precomp (graphIndex_injective hn)) (isSeparatelyExchangeableOnOption_graphIndex ξ hn)
    (fun A ↦ (hf _).comp (measurable_pi_iff.2 fun B ↦ measurable_pi_apply _))).1.1 hface k
  -- the arrays on the subsets of `Fin n`, with their two embeddings
  let U : SetIndex (Fin n) d := ⟨Finset.univ, by simpa using hn⟩
  let p : Fin n ↪o ℕ := J.1.orderEmbOfFin hnJ
  have hpU : U.map p.toEmbedding = J := Subtype.ext (Finset.map_orderEmbOfFin_univ J.1 hnJ)
  have hlaw := (identDistrib_levelProduct hξ hind hcon p (graphEmb k)).map_eq
  have hθ : Measurable fun ω (K : SetIndex (Fin n) d) ↦ ξ (K.map p.toEmbedding) ω := measurable_pi_iff.2 fun K ↦ hξ _
  have hθ' : Measurable fun (x : SetIndex T d → E) (K : SetIndex (Fin n) d) ↦ x (K.map (graphEmb k).toEmbedding) :=
    measurable_pi_iff.2 fun K ↦ measurable_pi_apply _
  -- the two σ-fields on these arrays
  let 𝓐 : MeasurableSpace (SetIndex (Fin n) d → E) := MeasurableSpace.comap (fun y ↦ f.codedArray y U) inferInstance
  let 𝓑 : MeasurableSpace (SetIndex (Fin n) d → E) :=
    ⨆ (K : SetIndex (Fin n) d) (_ : K ≠ U), MeasurableSpace.comap (fun y ↦ y K) inferInstance
  have h𝓐 : 𝓐 ≤ MeasurableSpace.pi := (measurable_codedArray hf U).comap_le
  have h𝓑 : 𝓑 ≤ MeasurableSpace.pi := iSup₂_le fun K _ ↦ (measurable_pi_apply K).comap_le
  -- the independence for the array on `T̃^d`
  have hρ : Indep (𝓐.comap fun (x : SetIndex T d → E) (K : SetIndex (Fin n) d) ↦ x (K.map (graphEmb k).toEmbedding))
      (𝓑.comap fun (x : SetIndex T d → E) (K : SetIndex (Fin n) d) ↦ x (K.map (graphEmb k).toEmbedding)) ρ := by
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hfull ?_) (le_of_eq ?_)
    · simp only [𝓑, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun K hK ↦ ?_
      have hKk : K.1 ⊆ presentCoords k := hk ▸ Finset.subset_univ _
      refine le_iSup₂_of_le (fun i ↦ if i ∈ K.1 then k i else none) ⟨fun i ↦ ?_, fun h ↦ hK (Subtype.ext ?_)⟩ ?_
      · by_cases hi : i ∈ K.1 <;> simp [hi]
      · refine Finset.eq_univ_iff_forall.2 fun i ↦ ?_
        by_contra hi
        have := congrFun h i
        simp [hi, k] at this
      · rw [graphIndex_restrict hn k hKk]
        exact le_rfl
    · have hU : U = presentIndex hn k := Subtype.ext hk.symm
      simp only [𝓐, MeasurableSpace.comap_comp]
      congr 1
      funext x
      change f.codedArray (fun K ↦ x (K.map (graphEmb k).toEmbedding)) U = _
      rw [← codedArray_graphIndex, codedArray_map, hU]
      rfl
  -- the transfer to the array `ξ`
  have hP := (indep_comap_iff_of_map (P := P) hθ h𝓐 h𝓑).2
    (hlaw ▸ (indep_comap_iff_of_map (P := ρ) hθ' h𝓐 h𝓑).1 hρ)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hP ?_) (le_of_eq ?_)
  · simp only [𝓑, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun K hK ↦ ?_
    obtain ⟨K', rfl⟩ := SetIndex.exists_map_eq p.toEmbedding (J := K) fun j hj ↦ by
      change j ∈ Set.range (J.1.orderEmbOfFin hnJ)
      rw [Finset.range_orderEmbOfFin]
      exact hK.1 hj
    refine le_iSup₂_of_le K' (fun h ↦ hK.ne ?_) le_rfl
    rw [h, hpU]
  · simp only [𝓐, MeasurableSpace.comap_comp]
    congr 1
    funext ω
    change _ = f.codedArray (fun K ↦ ξ (K.map p.toEmbedding) ω) U
    rw [codedArray_map f p (fun K ↦ ξ K ω) U, hpU]

/-! ### The equivalence -/

/-- [kallenberg2021], Corollary 28.7 (ii): let `ξ` be a contractable array on `ℕ̃^d` with
independent entries, and let `η_J = f (ξ̂_J)`. Then `η` has independent entries iff, for every `J`,
`η_J` is independent of the `ξ_K` with `K ⊂ J`, `K ≠ J`. In that case, for every `k ≤ d`, the
entries `η_J` with `|J| = k` are independent of the entries `ξ_J` with `|J| ≠ k`. -/
theorem iIndepFun_codedArray_iff_indep {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {E S : Type*} [MeasurableSpace E]
    [MeasurableSpace S] {d : ℕ} {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) :
    (iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P ↔
      ∀ J : SetIndex ℕ d, Indep (MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance)
        (⨆ (K : SetIndex ℕ d) (_ : K.1 ⊂ J.1), MeasurableSpace.comap (ξ K) inferInstance) P) ∧
      (iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P →
        ∀ k ≤ d,
          Indep (⨆ (J : SetIndex ℕ d) (_ : J.1.card = k),
              MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance)
            (⨆ (J : SetIndex ℕ d) (_ : J.1.card ≠ k), MeasurableSpace.comap (ξ J) inferInstance) P) := by
  classical
  let D : SetIndex ℕ d → Finset (SetIndex ℕ d) := fun J ↦ J.1.ssubsets.subtype fun K ↦ (K.card : ℕ∞) ≤ (d : ℕ∞)
  have hD (J K : SetIndex ℕ d) : K ∈ D J ↔ K.1 ⊂ J.1 := by simp [D]
  have hmeas (J : SetIndex ℕ d) : Measurable[⨆ K ∈ insert J (D J), MeasurableSpace.comap (ξ K) inferInstance]
      (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) := by
    unfold CodingFamily.codedArray
    refine (hf _).comp ?_
    refine @Measurable.of_eval _ _ _ (_) _ _ fun A ↦ ?_
    let K : SetIndex ℕ d := ⟨A.map J.toTupleIndex.toEmbedding,
      le_trans (by simpa using Finset.card_le_univ A) J.toTupleIndex.length_le⟩
    have hKJ : K.1 ⊆ J.1 := fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.orderEmbOfFin_mem J.1 rfl j
    have hmem : K ∈ insert J (D J) := by
      rw [Finset.mem_insert, hD]
      exact (eq_or_ssubset_of_subset hKJ).imp_left Subtype.ext
    exact (comap_measurable (ξ K)).mono (le_iSup₂_of_le K hmem le_rfl) le_rfl
  have hpeel := fun hcond ↦ indep_faceStructured_of_iIndepFun (η := fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J)
    (rank := fun J ↦ J.1.card) (D := D) hξ hind (fun J K hK ↦ Finset.card_lt_card ((hD J K).1 hK)) hmeas hcond
  have hfield (J : SetIndex ℕ d) : (⨆ K ∈ D J, MeasurableSpace.comap (ξ K) inferInstance) =
      ⨆ (K : SetIndex ℕ d) (_ : K.1 ⊂ J.1), MeasurableSpace.comap (ξ K) inferInstance := by simp only [hD]
  have hnec := indep_codedArray_of_iIndepFun_codedArray (P := P) hξ hind hcon hf
  refine ⟨⟨hnec, fun hcond ↦ (hpeel fun J ↦ ?_).2.2⟩, fun hη k _ ↦ ?_⟩
  · rw [hfield]
    exact hcond J
  · refine (hpeel fun J ↦ ?_).2.1 {J | J.1.card = k} fun J hJ K hK ↦ Eq.trans hJ (Eq.symm hK)
    rw [hfield]
    exact hnec hη J

end Kallenberg.Internal.Exchangeability
