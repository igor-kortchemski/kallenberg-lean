/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.JointPairRepresentation
public import Kallenberg.Internal.Exchangeability.SymmetricArrayCoding

/-! # Auxiliary results: Exchangeable arrays on finite sets and symmetric coding functions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ContractableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u v

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg
namespace Internal.Exchangeability

/-! ### Exchangeability depends only on the law -/

/-- If two indexed families have the same joint law, then the invariance in law of one family under
a class of index maps is equivalent to that of the other. -/
private theorem isInvariantInLaw_congr_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {ι κ : Type*} {S : Type*} [MeasurableSpace S]
    {X : ι → Ω → S} {Y : ι → Ω' → S}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hmap : P.map (fun ω i => X i ω) = P'.map (fun ω' i => Y i ω')) (F : Set (κ → ι)) :
    IsInvariantInLaw X F P ↔ IsInvariantInLaw Y F P' := by
  have hXfam : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hYfam : Measurable (fun ω' i => Y i ω') := measurable_pi_iff.mpr hY
  have hpre_meas : ∀ f : κ → ι, Measurable (fun (z : ι → S) (i : κ) => z (f i)) :=
    fun f => measurable_pi_iff.mpr fun i => measurable_pi_apply (f i)
  have hmap_f : ∀ f : κ → ι,
      P.map (fun ω i => X (f i) ω) = P'.map (fun ω' i => Y (f i) ω') := by
    intro f
    calc
      P.map (fun ω i => X (f i) ω)
          = P.map ((fun (z : ι → S) (i : κ) => z (f i)) ∘ (fun ω i => X i ω)) := rfl
      _ = (P.map (fun ω i => X i ω)).map (fun (z : ι → S) (i : κ) => z (f i)) :=
            (Measure.map_map (hpre_meas f) hXfam).symm
      _ = (P'.map (fun ω' i => Y i ω')).map (fun (z : ι → S) (i : κ) => z (f i)) := by rw [hmap]
      _ = P'.map ((fun (z : ι → S) (i : κ) => z (f i)) ∘ (fun ω' i => Y i ω')) :=
            Measure.map_map (hpre_meas f) hYfam
      _ = P'.map (fun ω' i => Y (f i) ω') := rfl
  constructor
  · intro h f hf g hg
    refine ⟨(measurable_pi_iff.mpr fun i => hY (f i)).aemeasurable,
      (measurable_pi_iff.mpr fun i => hY (g i)).aemeasurable, ?_⟩
    rw [← hmap_f f, ← hmap_f g]
    exact (h f hf g hg).map_eq
  · intro h f hf g hg
    refine ⟨(measurable_pi_iff.mpr fun i => hX (f i)).aemeasurable,
      (measurable_pi_iff.mpr fun i => hX (g i)).aemeasurable, ?_⟩
    rw [hmap_f f, hmap_f g]
    exact (h f hf g hg).map_eq

/-- Exchangeability on sets is invariant under an almost sure equality of arrays on an extension of
the probability space: if `Y` agrees almost surely with the composition of `X` with a
measure-preserving map `π`, then `X` is exchangeable on sets if and only if `Y` is. -/
theorem isExchangeableOnSets_comp_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {T : Type*} {d : ℕ∞} {S : Type*} [MeasurableSpace S]
    {X : SetIndex T d → Ω → S} {Y : SetIndex T d → Ω' → S}
    (hX : ∀ J, Measurable (X J)) (hY : ∀ J, Measurable (Y J))
    (h : ∀ᵐ ω ∂P', ∀ J, Y J ω = X J (π ω)) :
    IsExchangeableOnSets X P ↔ IsExchangeableOnSets Y P' := by
  have hXfam : Measurable (fun ω J => X J ω) := measurable_pi_iff.mpr hX
  have hmap : P.map (fun ω J => X J ω) = P'.map (fun ω' J => Y J ω') := by
    calc
      P.map (fun ω J => X J ω)
          = (P'.map π).map (fun ω J => X J ω) := by rw [hπ.map_eq]
      _ = P'.map ((fun ω J => X J ω) ∘ π) := Measure.map_map hXfam hπ.measurable
      _ = P'.map (fun ω' J => Y J ω') := by
            apply Measure.map_congr
            filter_upwards [h] with ω hω
            funext J
            exact (hω J).symm
  exact isInvariantInLaw_congr_of_map_eq hX hY hmap
    (Set.range fun (p : Equiv.Perm T) (J : SetIndex T d) => J.map p.toEmbedding)

/-! ### A U-array is exchangeable on sets -/

/-- A uniform family on `T̃^d` is exchangeable on sets: its law is a product of copies of Lebesgue
measure, which is invariant under the permutations induced on the index set. -/
private theorem isExchangeableOnSets_of_isUniformFamily {T : Type*} {d : ℕ∞} {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : SetIndex T d → Ω → I}
    (hξ : IsUniformFamily ξ P) : IsExchangeableOnSets ξ P := by
  have hlaw := (isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).mp hξ
  let Pbig : Measure (SetIndex T d → I) :=
    Measure.infinitePi fun _ : SetIndex T d => (volume : Measure I)
  have hfam : Measurable (fun ω J => ξ J ω) := measurable_pi_iff.mpr hξ.measurable
  have hmap_perm : ∀ p : Equiv.Perm T,
      P.map (fun ω J => ξ (J.map p.toEmbedding) ω) = Pbig := by
    intro p
    let pre : (SetIndex T d → I) → (SetIndex T d → I) := fun x J => x (J.map p.toEmbedding)
    have hpre : Measurable pre := by
      rw [measurable_pi_iff]
      intro J
      exact measurable_pi_apply (J.map p.toEmbedding)
    have hcomp : (fun ω J => ξ (J.map p.toEmbedding) ω) = pre ∘ (fun ω J => ξ J ω) := by
      funext ω J
      rfl
    calc
      P.map (fun ω J => ξ (J.map p.toEmbedding) ω)
          = P.map (pre ∘ (fun ω J => ξ J ω)) := by rw [hcomp]
      _ = (P.map (fun ω J => ξ J ω)).map pre := (Measure.map_map hpre hfam).symm
      _ = Pbig.map pre := by rw [hlaw.map_eq]
      _ = Pbig := by
            have hmapinj := Measure.map_infinitePi_infinitePi_of_inj
              (P := fun _ : SetIndex T d => (volume : Measure I))
              (f := fun J : SetIndex T d => J.map p.toEmbedding)
              ((SetIndex.permEquiv p).injective)
            simpa [Pbig, pre] using hmapinj
  unfold IsExchangeableOnSets IsInvariantInLaw
  intro f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  refine ⟨(measurable_pi_iff.mpr fun J : SetIndex T d => hξ.measurable (J.map p.toEmbedding)).aemeasurable,
    (measurable_pi_iff.mpr fun J : SetIndex T d => hξ.measurable (J.map q.toEmbedding)).aemeasurable, ?_⟩
  rw [hmap_perm p, hmap_perm q]

/-- The projection of an exchangeable pair of arrays onto its second coordinate is exchangeable. -/
private theorem isExchangeableOnSets_snd_of_pair {T E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {d : ℕ∞} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : SetIndex T d → Ω → E} {Y : SetIndex T d → Ω → S}
    (h : IsExchangeableOnSets (fun J ω => (ξ J ω, Y J ω)) P) : IsExchangeableOnSets Y P := by
  unfold IsExchangeableOnSets IsInvariantInLaw at h ⊢
  intro f hf g hg
  let proj : (SetIndex T d → E × S) → (SetIndex T d → S) := fun z J => (z J).2
  have hproj : Measurable proj := by
    rw [measurable_pi_iff]
    intro J
    exact measurable_snd.comp (measurable_pi_apply J)
  simpa [Function.comp_def, proj] using (h f hf g hg).comp hproj

/-! ### The symmetrization of coding functions -/

/-- A permutation of the positions acts on the inputs of a coding function by precomposition with
the induced permutation of the subsets of the positions. -/
private def permSubsetPrecomp {m : ℕ} (p : Equiv.Perm (Fin m))
    (y : Finset (Fin m) → I) : Finset (Fin m) → I :=
  fun A => y (A.map p.toEmbedding)

/-- The action on inputs of coding functions is measurable. -/
private lemma measurable_permSubsetPrecomp {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Measurable (permSubsetPrecomp p) := by
  rw [measurable_pi_iff]
  intro A
  exact measurable_pi_apply (A.map p.toEmbedding)

/-- Composition of the permutations of the positions, oriented so that the induced action on the
inputs of a coding function composes in the same order. -/
private noncomputable def permSubsetComp {m : ℕ} (q p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (p ∘ q)
    (Finite.injective_iff_bijective.1 fun _ _ h => q.injective (p.injective h))

/-- The action on inputs of coding functions is a right action of the permutations of the positions.
-/
private lemma permSubsetPrecomp_comp {m : ℕ} (q p : Equiv.Perm (Fin m)) (y : Finset (Fin m) → I) :
    permSubsetPrecomp q (permSubsetPrecomp p y) = permSubsetPrecomp (permSubsetComp q p) y := by
  funext A
  change y ((A.map q.toEmbedding).map p.toEmbedding) = y (A.map (permSubsetComp q p).toEmbedding)
  congr 1
  rw [Finset.map_map]
  apply congrArg (fun e => A.map e)
  ext i
  rfl

/-- Applying a permutation and then its inverse leaves the input of a coding function unchanged. -/
private lemma permSubsetPrecomp_symm {m : ℕ} (p : Equiv.Perm (Fin m)) (y : Finset (Fin m) → I) :
    permSubsetPrecomp p.symm (permSubsetPrecomp p y) = y := by
  funext A
  change y ((A.map p.symm.toEmbedding).map p.toEmbedding) = y A
  congr 1
  rw [Finset.map_map]
  have hemb : p.symm.toEmbedding.trans p.toEmbedding = Function.Embedding.refl (Fin m) := by
    ext i
    simp
  rw [hemb, Finset.map_refl]

/-- [kallenberg2021], Theorem 28.1 (iii): an exchangeable array on `ℕ̃^d` with values in a Borel
space has, on an extension of the probability space, a representation by a symmetric coding function
and a U-array. -/
theorem isExchangeableOnSets_iff_exists_extension_isSymmetric_coding
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v}
    [MeasurableSpace S] [StandardBorelSpace S] {d : ℕ} {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) :
    IsExchangeableOnSets X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S)
        (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          f.IsSymmetric ∧ IsUniformFamily ξ P' ∧
            ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ ξ K ω) J := by
  classical
  constructor
  · intro hExch
    -- Step 1: the array on sequences `Z k = X (k̃)` is jointly exchangeable.
    let Z : TupleIndex ℕ d → Ω → S := fun k => X k.toSetIndex
    have hZmeas : ∀ k, Measurable (Z k) := fun k => hX k.toSetIndex
    have hZexch : IsJointlyExchangeable Z P := by
      rw [isJointlyExchangeable_iff_forall_perm]
      intro p
      let u : (SetIndex ℕ d → S) → (TupleIndex ℕ d → S) := fun y k => y k.toSetIndex
      have hu : Measurable u := by
        rw [measurable_pi_iff]
        intro k
        exact measurable_pi_apply k.toSetIndex
      have hperm : IdentDistrib (fun ω (J : SetIndex ℕ d) => X (J.map p.toEmbedding) ω)
          (fun ω (J : SetIndex ℕ d) => X J ω) P P :=
        hExch (fun J => J.map p.toEmbedding) ⟨p, rfl⟩ (fun J => J)
          ⟨Equiv.refl ℕ, by funext J; exact SetIndex.map_refl J⟩
      have hcomp := hperm.comp hu
      refine ⟨?_, ?_, ?_⟩
      · exact (measurable_pi_iff.mpr fun k : TupleIndex ℕ d => hZmeas (k.map p.toEmbedding)).aemeasurable
      · exact (measurable_pi_iff.mpr fun k => hZmeas k).aemeasurable
      · -- The two sides are the compositions with `u` of the permuted array and of `Z`.
        have hleft : (fun ω (k : TupleIndex ℕ d) => Z (k.map p.toEmbedding) ω) =
            u ∘ (fun ω (J : SetIndex ℕ d) => X (J.map p.toEmbedding) ω) := by
          funext ω k
          change X (k.map p.toEmbedding).toSetIndex ω =
            X ((k.toSetIndex).map p.toEmbedding) ω
          rw [TupleIndex.toSetIndex_map]
        have hright : (fun ω (k : TupleIndex ℕ d) => Z k ω) =
            u ∘ (fun ω (J : SetIndex ℕ d) => X J ω) := rfl
        rw [hleft, hright]
        exact hcomp.map_eq
    -- Step 2: obtain an extension with a uniform array and a coding function.
    obtain ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩ :=
      (isJointlyExchangeable_iff_exists_extension_coding hZmeas).mp hZexch
    -- Step 3: symmetrize `f` outside a permutation-invariant measurable full-measure set.
    let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
    let J₀ : SetIndex ℕ d := SetIndex.empty
    let s₀ : S := X J₀ ω₀
    let G : (n : ℕ) → Set (Finset (Fin n) → I) :=
      fun n => {y | ∀ p : Equiv.Perm (Fin n), f n (permSubsetPrecomp p y) = f n y}
    let fbar : CodingFamily I S := fun n y => if y ∈ G n then f n y else s₀
    have hG_meas : ∀ n, MeasurableSet (G n) := by
      intro n
      have h_eq : G n = ⋂ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          {y : Finset (Fin n) → I | f n (permSubsetPrecomp p y) = f n y} := by
        ext y
        simp [G]
      rw [h_eq]
      exact Finset.measurableSet_biInter _ fun p _ =>
        measurableSet_eq_fun ((hf n).comp (measurable_permSubsetPrecomp p)) (hf n)
    have hG_inv : ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (y : Finset (Fin n) → I),
        permSubsetPrecomp p y ∈ G n ↔ y ∈ G n := by
      intro n p y
      have hforward : ∀ (q : Equiv.Perm (Fin n)) (z : Finset (Fin n) → I),
          z ∈ G n → permSubsetPrecomp q z ∈ G n := by
        intro q z hz r
        rw [permSubsetPrecomp_comp r q z]
        exact (hz (permSubsetComp r q)).trans (hz q).symm
      constructor
      · intro hp
        have h1 := hforward p.symm (permSubsetPrecomp p y) hp
        rwa [permSubsetPrecomp_symm p y] at h1
      · exact hforward p y
    have hfbar_meas : ∀ n, Measurable (fbar n) := by
      intro n
      dsimp only [fbar]
      exact Measurable.ite (hG_meas n) (hf n) measurable_const
    have hfbar_sym : fbar.IsSymmetric := by
      intro n p y
      dsimp only [fbar]
      change (if permSubsetPrecomp p y ∈ G n then f n (permSubsetPrecomp p y) else s₀) =
        (if y ∈ G n then f n y else s₀)
      by_cases hy : y ∈ G n
      · have hpy : permSubsetPrecomp p y ∈ G n := (hG_inv n p y).mpr hy
        simpa [hy, hpy] using hy p
      · have hpy : permSubsetPrecomp p y ∉ G n := fun h => hy ((hG_inv n p y).mp h)
        simp [hy, hpy]
    have hfbar_ae : ∀ J : SetIndex ℕ d, ∀ᵐ ω ∂P',
        X J (π ω) = fbar.codedArray (fun K ↦ ξ K ω) J := by
      intro J
      let k := J.toTupleIndex
      have hk_set : k.toSetIndex = J := toSetIndex_toTupleIndex J
      have h1 : ∀ᵐ ω ∂P', X J (π ω) = f k.length (arrayHat (fun K => ξ K ω) k) := by
        filter_upwards [hae k] with ω hω
        have hω' : X k.toSetIndex (π ω) = f k.length (arrayHat (fun K => ξ K ω) k) := hω
        rw [hk_set] at hω'
        exact hω'
      have h_eq_perm : ∀ p : Equiv.Perm (Fin k.length),
          ∀ᵐ ω ∂P', f k.length (permSubsetPrecomp p (arrayHat (fun K => ξ K ω) k)) =
            f k.length (arrayHat (fun K => ξ K ω) k) := by
        intro p
        let kp : TupleIndex ℕ d := ⟨k.length, k.length_le, p.toEmbedding.trans k.toEmbedding⟩
        have hkp_set : kp.toSetIndex = J := by
          rw [← hk_set]
          apply Subtype.ext
          have huniv : Finset.univ.map p.toEmbedding = Finset.univ := by
            refine Finset.map_perm (s := (Finset.univ : Finset (Fin k.length))) ?_
            intro _ _
            simp
          change Finset.univ.map (p.toEmbedding.trans k.toEmbedding) =
            Finset.univ.map k.toEmbedding
          calc
            Finset.univ.map (p.toEmbedding.trans k.toEmbedding)
                = (Finset.univ.map p.toEmbedding).map k.toEmbedding := by
                    rw [Finset.map_map]
            _ = Finset.univ.map k.toEmbedding := by rw [huniv]
        have h_hat : ∀ ω : Ω', arrayHat (fun K => ξ K ω) kp =
            permSubsetPrecomp p (arrayHat (fun K => ξ K ω) k) := by
          intro ω
          funext A
          change ξ (⟨A.map kp.toEmbedding, _⟩ : SetIndex ℕ d) ω =
            ξ (⟨(A.map p.toEmbedding).map k.toEmbedding, _⟩ : SetIndex ℕ d) ω
          congr 2
          exact (Finset.map_map p.toEmbedding k.toEmbedding A).symm
        have h2 : ∀ᵐ ω ∂P', X J (π ω) = f k.length (arrayHat (fun K => ξ K ω) kp) := by
          filter_upwards [hae kp] with ω hω
          have hω' : X kp.toSetIndex (π ω) = f kp.length (arrayHat (fun K => ξ K ω) kp) := hω
          rw [hkp_set] at hω'
          exact hω'
        filter_upwards [h1, h2] with ω hω1 hω2
        rw [h_hat ω] at hω2
        exact hω2.symm.trans hω1
      have hG_ae : ∀ᵐ ω ∂P', arrayHat (fun K => ξ K ω) k ∈ G k.length := by
        change ∀ᵐ ω ∂P', ∀ p : Equiv.Perm (Fin k.length),
          f k.length (permSubsetPrecomp p (arrayHat (fun K => ξ K ω) k)) =
            f k.length (arrayHat (fun K => ξ K ω) k)
        rw [ae_all_iff]
        exact h_eq_perm
      filter_upwards [h1, hG_ae] with ω hω1 hωmem
      have hvalue : fbar k.length (arrayHat (fun K => ξ K ω) k) =
          f k.length (arrayHat (fun K => ξ K ω) k) := by
        dsimp only [fbar]
        simp [hωmem]
      rw [CodingFamily.codedArray]
      change X J (π ω) = fbar k.length (arrayHat (fun K => ξ K ω) k)
      rw [hvalue]
      exact hω1
    exact ⟨Ω', mΩ', P', π, fbar, ξ, hP', hπ, hsurj, hfbar_meas, hfbar_sym, hξ, hfbar_ae⟩
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, _, hf, hf_sym, hξ, hae⟩
    let Y : SetIndex ℕ d → Ω' → S := fun J ω => f.codedArray (fun K => ξ K ω) J
    have hY_meas : ∀ J, Measurable (Y J) := by
      intro J
      dsimp only [Y, CodingFamily.codedArray]
      exact (hf J.toTupleIndex.length).comp
        ((measurable_arrayHat J.toTupleIndex).comp (measurable_pi_iff.mpr hξ.measurable))
    have hξ_exch : IsExchangeableOnSets ξ P' :=
      isExchangeableOnSets_of_isUniformFamily hξ
    have hpair_exch : IsExchangeableOnSets (fun J ω => (ξ J ω, Y J ω)) P' := by
      simpa [Y, CodingFamily.codedArray] using
        (isExchangeableOnSets_coding_of_isSymmetric hf hf_sym hξ_exch).1
    have hY_exch : IsExchangeableOnSets Y P' :=
      isExchangeableOnSets_snd_of_pair hpair_exch
    have hae_all : ∀ᵐ ω ∂P', ∀ J : SetIndex ℕ d, Y J ω = X J (π ω) := by
      rw [ae_all_iff]
      intro J
      filter_upwards [hae J] with ω hω
      exact hω.symm
    have hiff := isExchangeableOnSets_comp_iff hπ hX hY_meas hae_all
    exact hiff.mpr hY_exch

end Internal.Exchangeability
end Kallenberg
