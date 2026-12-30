/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.InverseArrayCoding
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.Conditioning.Extension
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Auxiliary results

Inversion on an extension of the space, and arrays paired with independent entries.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Helpers -/

/-- The composition of measurable coding families is measurable. -/
theorem measurable_codingFamily_comp {E F S : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace S]
    {f : CodingFamily F S} {g : CodingFamily E F} (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) :
    ∀ n, Measurable ((f.comp g) n) := fun n =>
  (hf n).comp (measurable_codingFamily_hat hg n)

/-- The composition of coding families acts on coded arrays by composition of the coded arrays. -/
theorem codedArray_comp {T : Type*} [LinearOrder T] {E F S : Type*} {d : ℕ∞} {f : CodingFamily F S} {g : CodingFamily E F}
    (x : SetIndex T d → E) (J : SetIndex T d) :
    (f.comp g).codedArray x J = f.codedArray (fun K ↦ g.codedArray x K) J := by
  change f J.toTupleIndex.length (g.hat J.toTupleIndex.length (arrayHat x J.toTupleIndex)) =
    f J.toTupleIndex.length (arrayHat (fun K ↦ g.codedArray x K) J.toTupleIndex)
  exact congrArg (f J.toTupleIndex.length)
    (arrayHat_toTupleIndex_eq_hat (f := g) (x := x) (y := fun K ↦ g.codedArray x K) (fun _ ↦ rfl) J).symm

/-- Contractability is preserved by composing with a measure-preserving map. -/
private theorem isContractableOnSets_comp_measurePreserving {T : Type*} [Preorder T] {d : ℕ∞}
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {X : SetIndex T d → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    IsContractableOnSets (fun J ω ↦ X J (π ω)) P' := by
  intro n
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have hp : Measurable fun ω : Ω ↦ (fun J : SetIndex (Fin n) d ↦ X (J.map p.toEmbedding) ω) :=
    measurable_pi_iff.2 fun J ↦ hX _
  have hq : Measurable fun ω : Ω ↦ (fun J : SetIndex (Fin n) d ↦ X (J.map q.toEmbedding) ω) :=
    measurable_pi_iff.2 fun J ↦ hX _
  have h := hcon n (fun J : SetIndex (Fin n) d ↦ J.map p.toEmbedding) ⟨p, rfl⟩
    (fun J : SetIndex (Fin n) d ↦ J.map q.toEmbedding) ⟨q, rfl⟩
  simpa only [Function.comp_def] using (Kallenberg.Internal.PointProcesses.identDistrib_comp_measurePreserving hπ hπ hp hq).2 h

/-- Independence of a family is preserved by composing with a measure-preserving map. -/
private theorem iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)} {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {g : ∀ i, Ω → β i} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g P) :
    iIndepFun (fun i ω ↦ g i (π ω)) P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hT : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ hg i (hsets i hi)
  have hpre : (⋂ i ∈ S, (fun ω ↦ g i (π ω)) ⁻¹' sets i) =
      π ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by
    ext ω
    simp
  rw [hpre, ← Measure.map_apply hπ.measurable hT, hπ.map_eq, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  change P (g i ⁻¹' sets i) = P' (π ⁻¹' (g i ⁻¹' sets i))
  rw [← Measure.map_apply hπ.measurable (hg i (hsets i hi)), hπ.map_eq]

/-- Independence of a family depends only on its joint law. -/
private theorem iIndepFun_of_identDistrib_family {Ω Ω' ι S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ι → Ω → S} {Y : ι → Ω' → S}
    (h : IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P P') (hX : iIndepFun X P) :
    iIndepFun Y P' := by
  have hi (i : ι) : P.map (X i) = P'.map (Y i) := (h.comp (measurable_pi_apply i)).map_eq
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ h.aemeasurable_snd, ← h.map_eq,
    hX.map_fun_eq_infinitePi_map₀ h.aemeasurable_fst]
  simp_rw [hi]

/-- A uniform family is contractable. -/
private theorem isContractableOnSets_of_isUniformFamily {T : Type*} [Preorder T] {d : ℕ∞}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : SetIndex T d → Ω → I}
    (hξ : IsUniformFamily ξ P) : IsContractableOnSets ξ P := by
  intro n
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have funiform (r : Fin n ↪o T) :
      IsUniformFamily (fun J : SetIndex (Fin n) d ↦ ξ (J.map r.toEmbedding)) P := by
    refine ⟨fun J ↦ hξ.measurable _, fun J ↦ hξ.hasLaw _, hξ.iIndepFun.precomp ?_⟩
    intro J K h
    apply Subtype.ext
    exact Finset.map_injective r.toEmbedding (congrArg Subtype.val h)
  have hp := (isUniformFamily_iff_hasLaw_infinitePi (funiform p).measurable).1 (funiform p)
  have hq := (isUniformFamily_iff_hasLaw_infinitePi (funiform q).measurable).1 (funiform q)
  exact hp.identDistrib hq

/-! ### Proposition 28.12 on an extension -/

section Extension

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {E : Type w} [MeasurableSpace E] [StandardBorelSpace E]
  {S : Type v} [MeasurableSpace S] {d : ℕ}

/-- [kallenberg2021], Proposition 28.12, on an extension of the probability space: there is always
an extension with a U-array `ζ` independent of `η` and `ξ_J = h (η̂_J, ζ̂_J)` almost surely, with
`h` symmetric if `f` is. This is what the proposition says when the given space carries no U-array
`ϑ` independent of `ξ`. -/
theorem exists_extension_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (h : CodingFamily (S × I) E) (ζ : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (h n)) ∧ (f.IsSymmetric → h.IsSymmetric) ∧
        IsUniformFamily ζ P' ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ f.codedArray (fun K ↦ ξ K (π ω)) J) P' ∧
          ∀ J, ∀ᵐ ω ∂P', ξ J (π ω) = h.codedArray (fun K ↦ (f.codedArray (fun L ↦ ξ L (π ω)) K, ζ K ω)) J := by
  let R : Measure (SetIndex ℕ d → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  let Ω' : Type u := Ω × (SetIndex ℕ d → I)
  let P' : Measure Ω' := P.prod R
  let π : Ω' → Ω := Prod.fst
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P := measurePreserving_fst
  have hsurj : Function.Surjective π := Prod.fst_surjective
  let ξ' : SetIndex ℕ d → Ω' → E := fun J ω ↦ ξ J (π ω)
  have hξ' : ∀ J, Measurable (ξ' J) := fun J ↦ (hξ J).comp hπ.measurable
  have hcon' : IsContractableOnSets ξ' P' :=
    isContractableOnSets_comp_measurePreserving hπ hξ hcon
  have hind' : iIndepFun ξ' P' :=
    iIndepFun_comp_measurePreserving hπ hξ hind
  have hηm : ∀ J, Measurable fun ω : Ω ↦ f.codedArray (fun K ↦ ξ K ω) J :=
    fun J ↦ measurable_codedArray hf J |>.comp (measurable_pi_iff.2 hξ)
  have hη' : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ' K ω) J) P' :=
    iIndepFun_comp_measurePreserving hπ hηm hη
  obtain ⟨g, h, hg, hh, hsymm, H⟩ :=
    exists_measurable_inverse_coding_of_isSymmetric_imp hξ' hcon' hind' hf hη'
  let ϑ : SetIndex ℕ d → Ω' → I := fun J ω ↦ ω.2 J
  have hϑ : IsUniformFamily ϑ P' := by
    have hm : ∀ J, Measurable fun ω : Ω' ↦ ω.2 J := fun J ↦ (measurable_pi_apply J).comp measurable_snd
    exact (isUniformFamily_iff_hasLaw_infinitePi hm).2 (measurePreserving_snd (μ := P) (ν := R)).hasLaw
  have hϑξ : IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ' J ω) P' := by
    have hξfam : Measurable fun (ω : Ω) J ↦ ξ J ω := measurable_pi_iff.2 hξ
    have hϑfam : Measurable fun (x : SetIndex ℕ d → I) J ↦ x J := measurable_pi_iff.2 fun J ↦ measurable_pi_apply J
    exact (indepFun_prod hξfam hϑfam).symm
  let ζ : SetIndex ℕ d → Ω' → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ' K ω) J
  have hH := H ϑ hϑ hϑξ
  refine ⟨Ω', inferInstance, P', π, h, ζ, hP', hπ, hsurj, hh, fun hs ↦ (hsymm hs).2,
    hH.1, ?_, ?_⟩
  · simpa [ζ, ξ', ϑ] using hH.2.1
  · intro J
    filter_upwards [hH.2.2 J] with ω hω
    simpa [ζ, ξ', ϑ] using hω

/-- [kallenberg2021], Lemma 28.13: suppose that all the contractable arrays on `ℕ̃^d` are
representable; it is enough to suppose it for the laws of arrays with values in `[0, 1]`. Let
`(X, ξ)` be a contractable array on `ℕ̃^d`, with values in Borel spaces, where `ξ` has independent
entries. Then on an extension of the probability space there are a coding function `f` and a U-array
`η` independent of `ξ` with `X_J = f (ξ̂_J, η̂_J)` almost surely for every `J`. -/
theorem exists_extension_coding_of_iIndepFun [StandardBorelSpace S]
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J))
    (hcon : IsContractableOnSets (fun J ω ↦ (X J ω, ξ J ω)) P) (hind : iIndepFun ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily (E × I) S) (η : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧ IsUniformFamily η P' ∧
        IndepFun (fun ω J ↦ η J ω) (fun ω J ↦ ξ J (π ω)) P' ∧
          ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ (ξ K (π ω), η K ω)) J := by
  classical
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty (S × E) := ⟨(X SetIndex.empty ω₀, ξ SetIndex.empty ω₀)⟩
  let e : S × E → I := unitInterval.sigmoid ∘ embeddingReal (S × E)
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid_comp_embeddingReal (S × E)
  -- the pair `(X, ξ)` is encoded in `[0, 1]`
  let A : SetIndex ℕ d → Ω → I := fun J ω ↦ e (X J ω, ξ J ω)
  have hA : ∀ J, Measurable (A J) := fun J ↦ he.measurable.comp ((hX J).prodMk (hξ J))
  have hAm : Measurable fun ω J ↦ A J ω := measurable_pi_iff.2 hA
  have hAcon : IsContractableOnSets A P := by
    intro n
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have hpair := hcon n (fun J : SetIndex (Fin n) d ↦ J.map p.toEmbedding) ⟨p, rfl⟩
      (fun J : SetIndex (Fin n) d ↦ J.map q.toEmbedding) ⟨q, rfl⟩
    have heArr : Measurable fun (arr : SetIndex (Fin n) d → S × E) ↦ (fun J ↦ e (arr J)) :=
      measurable_pi_iff.2 fun J ↦ he.measurable.comp (measurable_pi_apply J)
    have h := hpair.comp heArr
    simpa [A, Function.comp_def] using h
  -- its law is representable
  let Q : Measure (SetIndex ℕ d → I) := P.map fun ω J ↦ A J ω
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  have hAQ : IdentDistrib (fun ω J ↦ A J ω) (fun (x : SetIndex ℕ d → I) J ↦ x J) P Q :=
    ⟨hAm.aemeasurable, (measurable_pi_iff.2 fun J ↦ measurable_pi_apply J).aemeasurable, Measure.map_id.symm⟩
  have hQcon : IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q := by
    intro n
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have hpat (r : Fin n ↪o ℕ) : Measurable fun x : SetIndex ℕ d → I ↦
        (fun J : SetIndex (Fin n) d ↦ x (J.map r.toEmbedding)) :=
      measurable_pi_iff.2 fun J ↦ measurable_pi_apply _
    have hp := hAQ.comp (hpat p)
    have hq := hAQ.comp (hpat q)
    have hpq : IdentDistrib
        (fun ω ↦ fun J : SetIndex (Fin n) d ↦ A (J.map p.toEmbedding) ω)
        (fun ω ↦ fun J : SetIndex (Fin n) d ↦ A (J.map q.toEmbedding) ω) P P :=
      hAcon n (fun J : SetIndex (Fin n) d ↦ J.map p.toEmbedding) ⟨p, rfl⟩
        (fun J : SetIndex (Fin n) d ↦ J.map q.toEmbedding) ⟨q, rfl⟩
    exact hp.symm.trans (hpq.trans hq)
  obtain ⟨-, f₀, hf₀, hQlaw⟩ := hrep Q hQ hQcon
  let Ω₀ : Type := SetIndex ℕ d → I
  let R : Measure Ω₀ := Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)
  let ζ₀ : SetIndex ℕ d → Ω₀ → I := fun J x ↦ x J
  have hζ₀ : IsUniformFamily ζ₀ R :=
    (isUniformFamily_iff_hasLaw_infinitePi fun J ↦ measurable_pi_apply J).2 ⟨by fun_prop, Measure.map_id⟩
  have hζ₀con : IsContractableOnSets ζ₀ R := isContractableOnSets_of_isUniformFamily hζ₀
  let F₀ : Ω₀ → SetIndex ℕ d → I := fun x J ↦ f₀.codedArray x J
  have hF₀ : Measurable F₀ := measurable_pi_iff.2 fun J ↦ measurable_codedArray hf₀ J
  have hQeq : Q = R.map F₀ := by
    simpa [F₀, R, Ω₀, Measure.map_id] using hQlaw
  have hAF₀ : IdentDistrib (fun ω J ↦ A J ω) F₀ P R :=
    ⟨hAm.aemeasurable, hF₀.aemeasurable, hQeq⟩
  -- decode `(X, ξ)` from `f₀ (ζ̂₀)`
  let dec : I → S × E := he.invFun
  let a : CodingFamily I S := fun m x ↦ (dec (f₀ m x)).1
  let b : CodingFamily I E := fun m x ↦ (dec (f₀ m x)).2
  have ha : ∀ n, Measurable (a n) := fun n ↦
    measurable_fst.comp (he.measurable_invFun.comp (hf₀ n))
  have hb : ∀ n, Measurable (b n) := fun n ↦
    measurable_snd.comp (he.measurable_invFun.comp (hf₀ n))
  let aArr : Ω₀ → SetIndex ℕ d → S := fun x J ↦ a.codedArray x J
  let bArr : Ω₀ → SetIndex ℕ d → E := fun x J ↦ b.codedArray x J
  have haArr : Measurable aArr := measurable_pi_iff.2 fun J ↦ measurable_codedArray ha J
  have hbArr : Measurable bArr := measurable_pi_iff.2 fun J ↦ measurable_codedArray hb J
  let D : Ω₀ → (SetIndex ℕ d → S) × (SetIndex ℕ d → E) := fun x ↦ (aArr x, bArr x)
  have hD : Measurable D := haArr.prodMk hbArr
  let Xpair : Ω → (SetIndex ℕ d → S) × (SetIndex ℕ d → E) :=
    fun ω ↦ (fun J ↦ X J ω, fun J ↦ ξ J ω)
  have hXpair : Measurable Xpair :=
    (measurable_pi_iff.2 hX).prodMk (measurable_pi_iff.2 hξ)
  let decArr : (SetIndex ℕ d → I) → (SetIndex ℕ d → S) × (SetIndex ℕ d → E) :=
    fun y ↦ (fun J ↦ (he.invFun (y J)).1, fun J ↦ (he.invFun (y J)).2)
  have hdecArr : Measurable decArr := by
    refine (measurable_pi_iff.2 fun J ↦ ?_).prodMk (measurable_pi_iff.2 fun J ↦ ?_)
    · exact measurable_fst.comp (he.measurable_invFun.comp (measurable_pi_apply J))
    · exact measurable_snd.comp (he.measurable_invFun.comp (measurable_pi_apply J))
  have hleft : decArr ∘ (fun ω J ↦ A J ω) = Xpair := by
    funext ω
    apply Prod.ext <;> funext J
    · exact congrArg Prod.fst (he.leftInverse_invFun (X J ω, ξ J ω))
    · exact congrArg Prod.snd (he.leftInverse_invFun (X J ω, ξ J ω))
  have hright : decArr ∘ F₀ = D := by
    funext x
    apply Prod.ext <;> funext J <;> rfl
  have hpair_dist : IdentDistrib Xpair D P R := by
    have h := hAF₀.comp hdecArr
    rwa [hleft, hright] at h
  have hξD : IdentDistrib (fun ω J ↦ ξ J ω) bArr P R := by
    have h := hpair_dist.comp (measurable_snd : Measurable (Prod.snd : (SetIndex ℕ d → S) × (SetIndex ℕ d → E) → _))
    simpa [Function.comp_def, Xpair, D, bArr] using h
  have hindb : iIndepFun (fun (J : SetIndex ℕ d) (x : Ω₀) ↦ b.codedArray x J) R :=
    iIndepFun_of_identDistrib_family (P := P) (P' := R) (X := ξ) (Y := fun J x ↦ b.codedArray x J) hξD hind
  -- invert the coding `b` on the canonical U-array `ζ₀`
  have hindb' : iIndepFun (fun (J : SetIndex ℕ d) (x : Ω₀) ↦ b.codedArray (fun K ↦ ζ₀ K x) J) R := by
    simpa [ζ₀] using hindb
  obtain ⟨Ω₁, _, P₁, π₁, h', η₁, hP₁, hπ₁, hπ₁s, hh', -, hη₁, hindηb, hζeq⟩ :=
    exists_extension_inverse_coding (P := R) (ξ := ζ₀) (f := b)
      (fun J ↦ measurable_pi_apply J) hζ₀con hζ₀.iIndepFun hb hindb'
  let ζ₁ : SetIndex ℕ d → Ω₁ → I := fun K ω ↦ ζ₀ K (π₁ ω)
  let b₁ : SetIndex ℕ d → Ω₁ → E := fun K ω ↦ b.codedArray (fun L ↦ ζ₁ L ω) K
  let y₁ : SetIndex ℕ d → Ω₁ → E × I := fun K ω ↦ (b₁ K ω, η₁ K ω)
  let ηmodel : Ω₁ → SetIndex ℕ d → I := fun ω J ↦ η₁ J ω
  let f : CodingFamily (E × I) S := a.comp h'
  have hf : ∀ n, Measurable (f n) := measurable_codingFamily_comp ha hh'
  have hζ₁_eq : ∀ᵐ ω ∂P₁, ∀ K : SetIndex ℕ d, ζ₁ K ω = h'.codedArray (fun L ↦ y₁ L ω) K := by
    rw [ae_all_iff]
    intro K
    exact hζeq K
  have hstepd : ∀ J, ∀ᵐ ω ∂P₁,
      a.codedArray (fun K ↦ ζ₁ K ω) J = f.codedArray (fun K ↦ (b₁ K ω, η₁ K ω)) J := by
    intro J
    filter_upwards [hζ₁_eq] with ω hω
    let y : SetIndex ℕ d → E × I := fun K ↦ (b₁ K ω, η₁ K ω)
    have haeq : a.codedArray (fun K ↦ ζ₁ K ω) J = a.codedArray (fun K ↦ h'.codedArray y K) J := by
      congr 1
      funext K
      exact hω K
    rw [haeq]
    exact (codedArray_comp (f := a) (g := h') (x := y) J).symm
  let pairModel : Ω₁ → (SetIndex ℕ d → S) × (SetIndex ℕ d → E) := fun ω ↦ D (π₁ ω)
  have hpairModel : Measurable pairModel := hD.comp hπ₁.measurable
  have hηmodel : Measurable ηmodel := measurable_pi_iff.2 fun J ↦ hη₁.measurable J
  have hDπ₁ : IdentDistrib (fun ω : Ω₁ ↦ D (π₁ ω)) D P₁ R := by
    refine ⟨(hD.comp hπ₁.measurable).aemeasurable, hD.aemeasurable, ?_⟩
    calc
      P₁.map (D ∘ π₁) = (P₁.map π₁).map D := (Measure.map_map hD hπ₁.measurable).symm
      _ = R.map D := by rw [hπ₁.map_eq]
  have hdist_model : IdentDistrib Xpair pairModel P P₁ := by
    have h := hpair_dist.trans hDπ₁.symm
    simpa [pairModel] using h
  -- transfer to the original probability space
  obtain ⟨Ω₂, m₂, P₂, π₂, η₂, hP₂, hπ₂, hπ₂s, hη₂m, hpair₂, -⟩ :=
    Internal.Conditioning.exists_extension_transfer (P := P) (Ω₀ := Ω₁) (P₀ := P₁)
      (S := (SetIndex ℕ d → S) × (SetIndex ℕ d → E)) (T := SetIndex ℕ d → I) (U := Unit)
      (ξ := pairModel) (η := ηmodel) hpairModel hηmodel
      (ξ' := Xpair) (ζ := fun _ : Ω ↦ ()) hXpair measurable_const hdist_model
  let η : SetIndex ℕ d → Ω₂ → I := fun J ω ↦ η₂ ω J
  have hηm : ∀ J, Measurable (η J) := fun J ↦ (measurable_pi_apply J).comp hη₂m
  have hη₂_ident : IdentDistrib η₂ ηmodel P₂ P₁ := by
    have h := hpair₂.comp measurable_snd
    simpa [Function.comp_def] using h
  have hηunif : IsUniformFamily η P₂ := by
    have hmodel_law : HasLaw ηmodel (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) P₁ :=
      (isUniformFamily_iff_hasLaw_infinitePi hη₁.measurable).1 hη₁
    have hlaw₂ : HasLaw η₂ (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) P₂ :=
      hη₂_ident.symm.hasLaw hmodel_law
    have hlaw : HasLaw (fun ω : Ω₂ ↦ fun J ↦ η J ω)
        (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)) P₂ := by
      simpa [η] using hlaw₂
    exact (isUniformFamily_iff_hasLaw_infinitePi hηm).2 hlaw
  have hind_model : IndepFun (fun ω : Ω₁ ↦ ηmodel ω) (fun ω : Ω₁ ↦ (pairModel ω).2) P₁ := by
    simpa [ηmodel, pairModel, D, aArr, bArr, ζ₁] using hindηb
  have hproj_meas : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦
      (q.2, q.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hproj_ident : IdentDistrib
      (fun ω : Ω₂ ↦ (η₂ ω, (Xpair (π₂ ω)).2))
      (fun ω : Ω₁ ↦ (ηmodel ω, (pairModel ω).2)) P₂ P₁ := by
    have h := hpair₂.comp hproj_meas
    simpa [Function.comp_def, Xpair, pairModel, D, aArr, bArr] using h
  have hind_target : IndepFun (fun ω : Ω₂ ↦ η₂ ω) (fun ω : Ω₂ ↦ (Xpair (π₂ ω)).2) P₂ :=
    indepFun_of_identDistrib_pair (μ := P₁) (μ' := P₂) hind_model hproj_ident.symm
  have hmodel_ae : ∀ J, ∀ᵐ ω ∂P₁,
      (pairModel ω, ηmodel ω) ∈ {q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) |
        q.1.1 J = f.codedArray (fun K ↦ (q.1.2 K, q.2 K)) J} := by
    intro J
    filter_upwards [hstepd J] with ω hω
    simpa [pairModel, ηmodel, D, aArr, bArr, b₁, ζ₁] using hω
  refine ⟨Ω₂, m₂, P₂, π₂, f, η, hP₂, hπ₂, hπ₂s, hf, hηunif, ?_, ?_⟩
  · simpa [η, Xpair] using hind_target
  · intro J
    let Good : Set (((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I)) :=
      {q | q.1.1 J = f.codedArray (fun K ↦ (q.1.2 K, q.2 K)) J}
    have hGood : MeasurableSet Good := by
      have hq1 : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦ q.1 :=
        measurable_fst
      have hq11 : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦ q.1.1 :=
        measurable_fst.comp hq1
      have hq12 : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦ q.1.2 :=
        measurable_snd.comp hq1
      have hq2 : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦ q.2 :=
        measurable_snd
      have hleft : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦ q.1.1 J :=
        (measurable_pi_apply J).comp hq11
      have hright : Measurable fun q : ((SetIndex ℕ d → S) × (SetIndex ℕ d → E)) × (SetIndex ℕ d → I) ↦
          f.codedArray (fun K ↦ (q.1.2 K, q.2 K)) J := by
        refine (measurable_codedArray hf J).comp ?_
        refine measurable_pi_iff.2 fun K ↦ ?_
        exact ((measurable_pi_apply K).comp hq12).prodMk ((measurable_pi_apply K).comp hq2)
      exact measurableSet_eq_fun hleft hright
    have hmodel' : ∀ᵐ ω ∂P₁, (pairModel ω, ηmodel ω) ∈ Good := hmodel_ae J
    have h := hpair₂.symm.ae_snd hGood hmodel'
    filter_upwards [h] with ω hω
    simpa [Good, Xpair, η, Function.comp_def] using hω

end Extension

end Kallenberg.Internal.Exchangeability
