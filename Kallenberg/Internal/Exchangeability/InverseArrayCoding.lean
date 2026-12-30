/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.IndependentContractableArrays
public import Kallenberg.Internal.Exchangeability.SymmetricArrayCoding

/-! # Auxiliary results

Inversion of a coded array with independent entries, and its symmetric form.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`.

* `condIndepField_sup_of_indep_of_le_sup`: conditional independence of an independent σ-field given
  a variable that it determines in part.
* `isUniformFamily_and_indep_of_rank`: independence of randomized variables, level by level.
* `exists_measurable_inverse_coding_of_isSymmetric_imp`: the inversion of a coded array, with
  symmetric functions if the coding is symmetric; `exists_measurable_inverse_coding` and
  `exists_isSymmetric_inverse_coding` are its two parts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The entry at the set of all the positions -/

section Top

variable {E S : Type*} {n : ℕ}

/-- The family `w` with the entry at the set of all the positions replaced by `v`. -/
private def setTop (v : E) (w : Finset (Fin n) → E) : Finset (Fin n) → E :=
  fun A ↦ if A = Finset.univ then v else w A

private theorem setTop_setTop (v e : E) (w : Finset (Fin n) → E) : setTop v (setTop e w) = setTop v w := by
  funext A
  by_cases h : A = Finset.univ <;> simp [setTop, h]

private theorem setTop_self (w : Finset (Fin n) → E) : setTop (w Finset.univ) w = w := by
  funext A
  by_cases h : A = Finset.univ <;> simp [setTop, h]

private theorem setTop_perm (v : E) (w : Finset (Fin n) → E) (p : Equiv.Perm (Fin n)) :
    setTop v (fun A ↦ w (A.map p.toEmbedding)) = fun A ↦ setTop v w (A.map p.toEmbedding) := by
  funext A
  have h : A.map p.toEmbedding = Finset.univ ↔ A = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_eq_iff_eq_univ, Finset.card_map]
  simp only [setTop, h]

private theorem measurable_setTop [MeasurableSpace E] : Measurable fun q : E × (Finset (Fin n) → E) ↦ setTop q.1 q.2 := by
  refine measurable_pi_iff.2 fun A ↦ ?_
  by_cases h : A = Finset.univ
  · simpa [setTop, h] using measurable_fst
  · simp only [setTop, h, ite_false]
    exact (measurable_pi_apply A).comp measurable_snd

end Top

/-! ### A representative of the orbits of the permutations of the positions -/

/-- A measurable choice of one point in each orbit of the permutations of the positions. No freeness
of the action is needed. -/
private theorem exists_measurable_orbitRep {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (n : ℕ) :
    ∃ c : (Finset (Fin n) → E) → (Finset (Fin n) → E), Measurable c ∧
      (∀ x, ∃ p : Equiv.Perm (Fin n), c x = fun A ↦ x (A.map p.toEmbedding)) ∧
      ∀ (p : Equiv.Perm (Fin n)) x, c (fun A ↦ x (A.map p.toEmbedding)) = c x := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_measurableEmbedding_real (Finset (Fin n) → E)
  let act : Equiv.Perm (Fin n) → (Finset (Fin n) → E) → (Finset (Fin n) → E) := fun p x A ↦ x (A.map p.toEmbedding)
  have hact (p : Equiv.Perm (Fin n)) : Measurable (act p) := measurable_pi_iff.2 fun A ↦ measurable_pi_apply _
  have hcomp (p q : Equiv.Perm (Fin n)) (x : Finset (Fin n) → E) : act p (act q x) = act (p.trans q) x := by
    funext A
    exact congrArg x (Finset.map_map _ _ _)
  let M : (Finset (Fin n) → E) → ℝ := fun x ↦ ⨅ p : Equiv.Perm (Fin n), ψ (act p x)
  have hM : Measurable M := Measurable.iInf fun p ↦ hψ.measurable.comp (hact p)
  have hMx (x : Finset (Fin n) → E) : ∃ p, ψ (act p x) = M x := exists_eq_ciInf_of_finite
  refine ⟨fun x ↦ Function.invFun ψ (M x), ?_, fun x ↦ ?_, fun q x ↦ ?_⟩
  · -- the values `M x` are in the range of `ψ`
    intro B hB
    have h1 : (fun x ↦ Function.invFun ψ (M x)) ⁻¹' B = M ⁻¹' (ψ '' B) := by
      ext x
      obtain ⟨p, hp⟩ := hMx x
      simp only [Set.mem_preimage, ← hp, Function.leftInverse_invFun hψ.injective _, hψ.injective.mem_set_image]
    rw [h1]
    exact hM (hψ.measurableSet_image.2 hB)
  · obtain ⟨p, hp⟩ := hMx x
    refine ⟨p, ?_⟩
    simp only [← hp, Function.leftInverse_invFun hψ.injective _]
    rfl
  · have h1 : M (act q x) = M x := by
      simp only [M, hcomp]
      exact (Equiv.mulLeft q).iInf_congr fun p ↦ rfl
    exact congrArg (Function.invFun ψ) h1

/-! ### The inverse coding function, by recursion on the number of positions -/

section Inverse

variable {E S : Type*}

/-- The inverse coding function: the entries at the proper subsets are rebuilt first, then `F` is
applied to their compression by `c`. -/
private def inverseFamily (e₀ : E) (c : (n : ℕ) → (Finset (Fin n) → E) → (Finset (Fin n) → E))
    (F : (n : ℕ) → ((Finset (Fin n) → E) × S) × I → E) (n : ℕ) (y : Finset (Fin n) → S × I) : E :=
  F n ((c n fun A ↦ if _h : A = Finset.univ then e₀ else
    inverseFamily e₀ c F A.card fun B ↦ y (B.map (A.orderEmbOfFin rfl).toEmbedding), (y Finset.univ).1), (y Finset.univ).2)
termination_by n
decreasing_by simpa using Finset.card_lt_univ_of_notMem (Classical.not_forall.1 fun h ↦ _h (Finset.eq_univ_iff_forall.2 h)).choose_spec

variable {e₀ : E} {c : (n : ℕ) → (Finset (Fin n) → E) → (Finset (Fin n) → E)} {F : (n : ℕ) → ((Finset (Fin n) → E) × S) × I → E}

private theorem inverseFamily_eq (n : ℕ) (y : Finset (Fin n) → S × I) :
    inverseFamily e₀ c F n y =
      F n ((c n (setTop e₀ (CodingFamily.hat (inverseFamily e₀ c F) n y)), (y Finset.univ).1), (y Finset.univ).2) := by
  rw [inverseFamily]
  simp only [dite_eq_ite]
  rfl

private theorem card_lt_of_ne_univ {n : ℕ} {A : Finset (Fin n)} (h : A ≠ Finset.univ) : A.card < n := by
  simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.2 h)

private theorem measurable_inverseFamily [MeasurableSpace E] [MeasurableSpace S] (hc : ∀ n, Measurable (c n)) (hF : ∀ n, Measurable (F n))
    (n : ℕ) : Measurable (inverseFamily e₀ c F n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : Measurable fun y : Finset (Fin n) → S × I ↦ setTop e₀ (CodingFamily.hat (inverseFamily e₀ c F) n y) := by
      refine measurable_pi_iff.2 fun A ↦ ?_
      by_cases h : A = Finset.univ
      · simp [setTop, h]
      · simp only [setTop, h, ite_false]
        exact (ih _ (card_lt_of_ne_univ h)).comp (measurable_pi_iff.2 fun B ↦ measurable_pi_apply _)
    have h2 := (hF n).comp ((((hc n).comp h1).prodMk (measurable_fst.comp (measurable_pi_apply Finset.univ))).prodMk
      (measurable_snd.comp (measurable_pi_apply Finset.univ)))
    have h3 : inverseFamily e₀ c F n = _ := funext fun y ↦ inverseFamily_eq n y
    rw [h3]
    exact h2

/-- A coding function that is symmetric for one number of positions has the same value at two
sequences with the same components. -/
private theorem apply_comp_map_eq {T : Type*} {g : CodingFamily S E} {k k' : ℕ} (hk : k = k')
    (hg : ∀ (p : Equiv.Perm (Fin k)) (x : Finset (Fin k) → S), g k (fun A ↦ x (A.map p.toEmbedding)) = g k x)
    (e : Fin k ↪ T) (e' : Fin k' ↪ T) (h : Finset.univ.map e = Finset.univ.map e') (x : Finset T → S) :
    g k (fun B ↦ x (B.map e)) = g k' fun B ↦ x (B.map e') := by
  subst hk
  obtain ⟨p, rfl⟩ := exists_perm_trans_eq_of_map_univ_eq h
  refine Eq.trans (congrArg (g k) (funext fun A ↦ congrArg x ?_)) (hg p fun B ↦ x (B.map e'))
  exact (Finset.map_map _ _ _).symm

private theorem isSymmetric_inverseFamily
    (hc : ∀ n (p : Equiv.Perm (Fin n)) x, c n (fun A ↦ x (A.map p.toEmbedding)) = c n x) :
    CodingFamily.IsSymmetric (inverseFamily e₀ c F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p x
    have hu : (Finset.univ : Finset (Fin n)).map p.toEmbedding = Finset.univ := Finset.map_univ_equiv p
    have h1 : setTop e₀ (CodingFamily.hat (inverseFamily e₀ c F) n fun A ↦ x (A.map p.toEmbedding)) =
        setTop e₀ fun A ↦ CodingFamily.hat (inverseFamily e₀ c F) n x (A.map p.toEmbedding) := by
      funext A
      by_cases h : A = Finset.univ
      · simp [setTop, h]
      · simp only [setTop, h, ite_false]
        have h2 := apply_comp_map_eq (g := inverseFamily e₀ c F) (Finset.card_map p.toEmbedding (s := A)).symm (ih _ (card_lt_of_ne_univ h))
          ((A.orderEmbOfFin rfl).toEmbedding.trans p.toEmbedding) ((A.map p.toEmbedding).orderEmbOfFin rfl).toEmbedding
          (by rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ, Finset.map_orderEmbOfFin_univ]) x
        refine Eq.trans (congrArg (inverseFamily e₀ c F A.card) (funext fun B ↦ congrArg x ?_)) h2
        exact Finset.map_map _ _ _
    rw [inverseFamily_eq, inverseFamily_eq, h1, setTop_perm, hc, hu]

/-- An array that satisfies the inversion formula at every index is the array coded by the inverse
coding function. -/
private theorem eq_codedArray_inverseFamily {T : Type*} [LinearOrder T] {d : ℕ∞} {x : SetIndex T d → E} {y : SetIndex T d → S × I}
    (h : ∀ J, x J = F J.1.card ((c J.1.card (setTop e₀ (arrayHat x J.toTupleIndex)), (y J).1), (y J).2)) (J : SetIndex T d) :
    x J = CodingFamily.codedArray (inverseFamily e₀ c F) y J := by
  obtain ⟨n, hn⟩ : ∃ n, J.1.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    have hu : arrayHat y J.toTupleIndex Finset.univ = y J := congrArg y (Subtype.ext (Finset.map_orderEmbOfFin_univ J.1 rfl))
    have hhat := arrayHat_toTupleIndex_eq_hat (f := inverseFamily e₀ c F) (x := y)
      (y := CodingFamily.codedArray (inverseFamily e₀ c F) y) (fun _ ↦ rfl) J
    have h1 : setTop e₀ (arrayHat x J.toTupleIndex) =
        setTop e₀ (CodingFamily.hat (inverseFamily e₀ c F) J.toTupleIndex.length (arrayHat y J.toTupleIndex)) := by
      rw [← hhat]
      funext A
      by_cases hA : A = Finset.univ
      · simp [setTop, hA]
      · simp only [setTop, hA, ite_false]
        refine ih A.card (hn ▸ card_lt_of_ne_univ hA) _ (Finset.card_map _)
    rw [h J, CodingFamily.codedArray, inverseFamily_eq, hu, ← h1]
    rfl

end Inverse

/-! ### Independence of σ-fields -/

section Fields

variable {Ω : Type*} {𝓐 𝓑 𝓒 𝓡 𝓨 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Proposition 28.12: let `𝓐` be independent of `𝓡`, let `𝓒 ≤ 𝓡`, and
let `𝓨` be determined by `𝓐` and `𝓒`. Then `𝓐` is conditionally independent of `𝓡 ⊔ 𝓨` given
`𝓒 ⊔ 𝓨`. -/
theorem condIndepField_sup_of_indep_of_le_sup (h𝓐 : 𝓐 ≤ m) (h𝓡 : 𝓡 ≤ m) (h𝓒 : 𝓒 ≤ 𝓡) (h𝓨 : 𝓨 ≤ 𝓐 ⊔ 𝓒) (h : Indep 𝓐 𝓡 P) :
    CondIndepField (𝓒 ⊔ 𝓨) 𝓐 (𝓡 ⊔ 𝓨) P := by
  have hCm : 𝓒 ≤ m := h𝓒.trans h𝓡
  have hYm : 𝓨 ≤ m := h𝓨.trans (sup_le h𝓐 hCm)
  have h1 : CondIndepField 𝓒 𝓡 𝓐 P := condIndepField_of_indep_sup h𝓡 hCm h𝓐 (by rwa [sup_eq_right.2 h𝓒])
  have h2 : CondIndepField 𝓒 𝓡 (𝓨 ⊔ 𝓐) P :=
    Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl (sup_le (h𝓨.trans (sup_comm 𝓐 𝓒).le) le_sup_right)
      ((condIndepField_iff_sup_right h𝓡 hCm h𝓐).1 h1)
  have h3 := ((condIndepField_sup_iff hYm h𝓐 hCm h𝓡).1 h2).2
  refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl ?_
    ((condIndepField_iff_sup_right h𝓐 (sup_le hCm hYm) h𝓡).1 (Kallenberg.Internal.Conditioning.condIndepField_comm.1 h3))
  exact sup_le le_sup_right (le_sup_right.trans le_sup_left)

/-- Variables are independent if each of them is independent of the others of at most the same rank.
-/
private theorem iIndepFun_of_rank {ι α : Type*} [MeasurableSpace α] {ζ : ι → Ω → α} (rank : ι → ℕ)
    (h : ∀ j, Indep (MeasurableSpace.comap (ζ j) inferInstance)
      (⨆ (i : ι) (_ : i ≠ j ∧ rank i ≤ rank j), MeasurableSpace.comap (ζ i) inferInstance) P) : iIndepFun ζ P := by
  classical
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro A hA
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s rank hne
      have hrest : MeasurableSet[⨆ (i : ι) (_ : i ≠ j ∧ rank i ≤ rank j), MeasurableSpace.comap (ζ i) inferInstance]
          (⋂ i ∈ s.erase j, A i) := by
        refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
        exact (le_iSup₂_of_le (f := fun i (_ : i ≠ j ∧ rank i ≤ rank j) ↦ MeasurableSpace.comap (ζ i) inferInstance) i
          ⟨Finset.ne_of_mem_erase hi, hmax i (Finset.mem_of_mem_erase hi)⟩ le_rfl) _ (hA i (Finset.mem_of_mem_erase hi))
      have h1 := (Indep_iff _ _ _).1 (h j) (A j) _ (hA j hj) hrest
      have h2 := ih (s.erase j) (Finset.erase_ssubset hj) fun i hi ↦ hA i (Finset.mem_of_mem_erase hi)
      rw [← Finset.insert_erase hj, Finset.set_biInter_insert, Finset.prod_insert (Finset.notMem_erase j s), h1, h2]

/-- One level of `isUniformFamily_and_indep_of_rank`. The σ-field `O j` contains the variables of
the level except the `j`-th, and `Xne` those of the other levels. -/
private theorem isUniformFamily_and_indep_of_level {ι : Type*} {X Y C O : ι → MeasurableSpace Ω} {Xne Tne Xs Ts : MeasurableSpace Ω}
    {ϑ ζ : ι → Ω → I} (hXs : ∀ j, X j ≤ Xs) (hXsm : Xs ≤ m) (hTnem : Tne ≤ m) (hTneT : Tne ≤ Ts) (hOX : ∀ j, O j ≤ Xs)
    (hXO : ∀ i j, i ≠ j → X i ≤ O j) (hneO : ∀ j, Xne ≤ O j) (hC : ∀ j, C j ≤ Xne) (hY : ∀ j, Y j ≤ X j ⊔ C j)
    (hXi : ∀ j, Indep (X j) (O j) P) (hϑ : IsUniformFamily ϑ P) (hTT : ∀ j, MeasurableSpace.comap (ϑ j) inferInstance ≤ Ts)
    (hT : Indep (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) Tne P) (hTX : Indep Ts Xs P)
    (hζm : ∀ j, Measurable[X j ⊔ (C j ⊔ Y j) ⊔ MeasurableSpace.comap (ϑ j) inferInstance] (ζ j))
    (hζ : ∀ j, HasLaw (ζ j) volume P) (hζi : ∀ j, Indep (MeasurableSpace.comap (ζ j) inferInstance) (C j ⊔ Y j) P) :
    IsUniformFamily ζ P ∧ Indep (⨆ j, MeasurableSpace.comap (ζ j) inferInstance) ((Xne ⊔ ⨆ j, Y j) ⊔ Tne) P := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · refine ⟨⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j, iIndepFun.of_subsingleton⟩, ?_⟩
    rw [iSup_of_empty]
    exact indep_bot_left _
  have hneX : Xne ≤ Xs := (hneO j₀).trans (hOX j₀)
  have hYX (j : ι) : Y j ≤ Xs := (hY j).trans (sup_le (hXs j) ((hC j).trans hneX))
  have hYs : (⨆ j, Y j) ≤ Xs := iSup_le hYX
  have hXm (j : ι) : X j ≤ m := (hXs j).trans hXsm
  have hOm (j : ι) : O j ≤ m := (hOX j).trans hXsm
  have hϑm : (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) ≤ m := iSup_le fun j ↦ (hϑ.measurable j).comap_le
  refine isUniformFamily_and_indep_of_condIndepField (𝓤 := fun j ↦ C j ⊔ Y j) (𝓐 := X)
    (sup_le ((sup_le hneX hYs).trans hXsm) hTnem) (fun j ↦ ?_) hXm (fun j ↦ ?_) hϑ ?_ hζm hζ hζi
  · exact (sup_le_sup (hC j) (le_iSup Y j)).trans le_sup_left
  · have h2 : Indep (X j) (O j ⊔ Tne) P := by
      refine indep_sup_right_of_indep_sup (hXm j) (hOm j) hTnem (hXi j) ?_
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hTX.symm hTneT) (sup_le (hXs j) (hOX j))
    refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl ?_ (condIndepField_sup_of_indep_of_le_sup (hXm j) (sup_le (hOm j) hTnem)
      (((hC j).trans (hneO j)).trans le_sup_left) (hY j) h2)
    have hO : O j ≤ (O j ⊔ Tne) ⊔ Y j := le_sup_left.trans le_sup_left
    refine sup_le (iSup₂_le fun i hi ↦ (hXO i j hi).trans hO) (sup_le (sup_le ((hneO j).trans hO) (iSup_le fun i ↦ ?_)) ?_)
    · by_cases hij : i = j
      · exact hij ▸ le_sup_right
      · exact ((hY i).trans (sup_le (hXO i j hij) ((hC i).trans (hneO j)))).trans hO
    · exact le_sup_right.trans le_sup_left
  · have h2 : Indep (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) (Tne ⊔ Xs) P :=
      indep_sup_right_of_indep_sup hϑm hTnem hXsm hT (indep_of_indep_of_le_left hTX (sup_le (iSup_le hTT) hTneT))
    refine indep_of_indep_of_le_right h2 (sup_le (sup_le ?_ le_sup_left) ?_)
    · exact (sup_le hneX hYs).trans le_sup_right
    · exact (iSup_le hXs).trans le_sup_right

/-- Step for [kallenberg2021], Proposition 28.12, the combination of the levels. The σ-fields `X j`
are independent, `Y j` is determined by `X j` and by a σ-field `C j` of variables of lower rank, and
the `Y j` of one rank are independent of the `X j` of the other ranks. Let `ϑ` be a uniform family
independent of all the `X j`, and let `ζ j` be a uniform variable, independent of `C j ⊔ Y j` and
determined by `X j`, `C j`, `Y j` and `ϑ j`. Then `ζ` is a uniform family independent of all the
`Y j`. -/
theorem isUniformFamily_and_indep_of_rank {ι : Type*} {X Y C : ι → MeasurableSpace Ω} {ϑ ζ : ι → Ω → I} (rank : ι → ℕ) {N : ℕ}
    (hrank : ∀ j, rank j < N) (hXm : ∀ j, X j ≤ m) (hXi : iIndep X P) (hC : ∀ j, C j ≤ ⨆ (i : ι) (_ : rank i < rank j), X i)
    (hY : ∀ j, Y j ≤ X j ⊔ C j)
    (hYi : ∀ n, Indep (⨆ (j : ι) (_ : rank j = n), Y j) (⨆ (j : ι) (_ : rank j ≠ n), X j) P)
    (hϑ : IsUniformFamily ϑ P) (hϑX : Indep (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) (⨆ j, X j) P)
    (hζm : ∀ j, Measurable[X j ⊔ (C j ⊔ Y j) ⊔ MeasurableSpace.comap (ϑ j) inferInstance] (ζ j))
    (hζ : ∀ j, HasLaw (ζ j) volume P) (hζi : ∀ j, Indep (MeasurableSpace.comap (ζ j) inferInstance) (C j ⊔ Y j) P) :
    IsUniformFamily ζ P ∧ Indep (⨆ j, MeasurableSpace.comap (ζ j) inferInstance) (⨆ j, Y j) P := by
  classical
  let T : ι → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (ϑ j) inferInstance
  let Z : ι → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (ζ j) inferInstance
  let Xne : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ (j : ι) (_ : rank j ≠ n), X j
  let Tne : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ (j : ι) (_ : rank j ≠ n), T j
  let Yn : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ (j : ι) (_ : rank j = n), Y j
  let YL : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ (j : ι) (_ : rank j < n), Y j
  let ZL : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ (j : ι) (_ : rank j < n), Z j
  have hTm (j : ι) : T j ≤ m := (hϑ.measurable j).comap_le
  have hCX (j : ι) : C j ≤ ⨆ i, X i := (hC j).trans (iSup₂_le fun i _ ↦ le_iSup X i)
  have hYX (j : ι) : Y j ≤ ⨆ i, X i := (hY j).trans (sup_le (le_iSup X j) (hCX j))
  have hXsm : (⨆ i, X i) ≤ m := iSup_le hXm
  have hCm (j : ι) : C j ≤ m := (hCX j).trans hXsm
  have hYm (j : ι) : Y j ≤ m := (hYX j).trans hXsm
  have hZm (j : ι) : Z j ≤ m := (hζm j).comap_le.trans (sup_le (sup_le (hXm j) (sup_le (hCm j) (hYm j))) (hTm j))
  have hXneX (n : ℕ) : Xne n ≤ ⨆ i, X i := iSup₂_le fun i _ ↦ le_iSup X i
  have hYnX (n : ℕ) : Yn n ≤ ⨆ i, X i := iSup₂_le fun i _ ↦ hYX i
  have hXnem (n : ℕ) : Xne n ≤ m := (hXneX n).trans hXsm
  have hYnm (n : ℕ) : Yn n ≤ m := (hYnX n).trans hXsm
  have hTnem (n : ℕ) : Tne n ≤ m := iSup₂_le fun i _ ↦ hTm i
  have hTneT (n : ℕ) : Tne n ≤ ⨆ i, T i := iSup₂_le fun i _ ↦ le_iSup T i
  have hYLm (n : ℕ) : YL n ≤ m := iSup₂_le fun i _ ↦ hYm i
  have hZLm (n : ℕ) : ZL n ≤ m := iSup₂_le fun i _ ↦ hZm i
  -- lower ranks only involve the variables of the other ranks
  have hCne (j : ι) (n : ℕ) (h : rank j ≤ n) : C j ≤ Xne n :=
    (hC j).trans (iSup₂_le fun i hi ↦ le_iSup₂_of_le (f := fun i (_ : rank i ≠ n) ↦ X i) i (hi.trans_le h).ne le_rfl)
  have hYLX (n : ℕ) : YL n ≤ Xne n := iSup₂_le fun j hj ↦
    (hY j).trans (sup_le (le_iSup₂_of_le (f := fun i (_ : rank i ≠ n) ↦ X i) j hj.ne le_rfl) (hCne j n hj.le))
  have hZLX (n : ℕ) : ZL n ≤ Xne n ⊔ Tne n := by
    refine iSup₂_le fun j hj ↦ (hζm j).comap_le.trans (sup_le (sup_le ?_ (sup_le ?_ ?_)) ?_)
    · exact (le_iSup₂_of_le (f := fun i (_ : rank i ≠ n) ↦ X i) j hj.ne le_rfl).trans le_sup_left
    · exact (hCne j n hj.le).trans le_sup_left
    · exact ((le_iSup₂_of_le (f := fun i (_ : rank i < n) ↦ Y i) j hj le_rfl).trans (hYLX n)).trans le_sup_left
    · exact (le_iSup₂_of_le (f := fun i (_ : rank i ≠ n) ↦ T i) j hj.ne le_rfl).trans le_sup_right
  -- one level
  have hlevel (n : ℕ) : IsUniformFamily (fun j : {j // rank j = n} ↦ ζ j) P ∧
      Indep (⨆ j : {j // rank j = n}, Z j) ((Xne n ⊔ Yn n) ⊔ Tne n) P := by
    have hYn : Yn n = ⨆ j : {j // rank j = n}, Y j := (iSup_subtype' (p := fun j ↦ rank j = n) (f := fun j _ ↦ Y j))
    rw [hYn]
    have hT1 : Indep (⨆ j : {j // rank j = n}, T j) (Tne n) P := by
      have h := indep_iSup_of_disjoint hTm hϑ.iIndepFun.iIndep (S := {i | rank i = n}) (T := {i | rank i ≠ n})
        (Set.disjoint_left.2 fun i hi hi' ↦ hi' hi)
      rw [iSup_subtype]
      exact h
    refine isUniformFamily_and_indep_of_level (O := fun j : {j // rank j = n} ↦ ⨆ (i : ι) (_ : i ≠ j.1), X i) (Xs := ⨆ i, X i)
      (Ts := ⨆ i, T i) (ϑ := fun j ↦ ϑ j) (fun j ↦ le_iSup X j.1) hXsm (hTnem n) (hTneT n)
      (fun j ↦ iSup₂_le fun i _ ↦ le_iSup X i) (fun i j hij ↦ ?_) (fun j ↦ ?_) (fun j ↦ hCne j n j.2.le) (fun j ↦ hY j) (fun j ↦ ?_)
      ⟨fun j ↦ hϑ.measurable j, fun j ↦ hϑ.hasLaw j, hϑ.iIndepFun.precomp Subtype.val_injective⟩ (fun j ↦ le_iSup T j.1) hT1 hϑX
      (fun j ↦ hζm j) (fun j ↦ hζ j) fun j ↦ hζi j
    · exact le_iSup₂_of_le (f := fun i (_ : i ≠ j.1) ↦ X i) i.1 (fun h ↦ hij (Subtype.ext h)) le_rfl
    · exact iSup₂_le fun i hi ↦ le_iSup₂_of_le (f := fun i (_ : i ≠ j.1) ↦ X i) i (fun h ↦ hi (h ▸ j.2)) le_rfl
    · have h := indep_iSup_of_disjoint hXm hXi (S := {j.1}) (T := {i | i ≠ j.1}) (by simp)
      simpa using h
  have hZnZ (n : ℕ) (j : ι) (hj : rank j = n) : Z j ≤ ⨆ j : {j // rank j = n}, Z j :=
    le_iSup (fun j : {j // rank j = n} ↦ Z j) ⟨j, hj⟩
  have hZnm (n : ℕ) : (⨆ j : {j // rank j = n}, Z j) ≤ m := iSup_le fun j ↦ hZm j.1
  refine ⟨⟨fun j ↦ (hlevel (rank j)).1.measurable ⟨j, rfl⟩, hζ, iIndepFun_of_rank rank fun j ↦ ?_⟩, ?_⟩
  · have hOm : (⨆ (i : {i // rank i = rank j}) (_ : i ≠ ⟨j, rfl⟩), Z i) ≤ m := iSup₂_le fun i _ ↦ hZm i
    have h1 : Indep (Z j) (⨆ (i : {i // rank i = rank j}) (_ : i ≠ ⟨j, rfl⟩), Z i) P := by
      have h := indep_iSup_of_disjoint (fun i : {i // rank i = rank j} ↦ hZm i) (hlevel (rank j)).1.iIndepFun.iIndep
        (S := {⟨j, rfl⟩}) (T := {i | i ≠ ⟨j, rfl⟩}) (by simp)
      simpa using h
    have h2 := indep_sup_right_of_indep_sup (hZm j) hOm (hZLm (rank j)) h1 (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hlevel (rank j)).2 ((hZLX _).trans (sup_le_sup_right le_sup_left _)))
      (sup_le (hZnZ _ j rfl) (iSup₂_le fun i _ ↦ hZnZ _ i.1 i.2)))
    refine indep_of_indep_of_le_right h2 (iSup₂_le fun i hi ↦ ?_)
    rcases hi.2.lt_or_eq with h | h
    · exact (le_iSup₂_of_le (f := fun i (_ : rank i < rank j) ↦ Z i) i h le_rfl).trans le_sup_right
    · exact (le_iSup₂_of_le (f := fun (i : {i // rank i = rank j}) (_ : i ≠ ⟨j, rfl⟩) ↦ Z i) ⟨i, h⟩
        (fun h' ↦ hi.1 (congrArg Subtype.val h')) le_rfl).trans le_sup_left
  · have key (n : ℕ) : Indep (ZL n) (YL n) P := by
      induction n with
      | zero =>
        have h0 : ZL 0 = ⊥ := by simp [ZL]
        rw [h0]
        exact indep_bot_left _
      | succ n ih =>
        have h1 : Indep (Yn n) (YL n ⊔ ZL n) P := by
          refine indep_of_indep_of_le_right (indep_sup_right_of_indep_sup (hYnm n) (hXnem n) (hTnem n) (hYi n) ?_)
            (sup_le ((hYLX n).trans le_sup_left) (hZLX n))
          exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hϑX.symm (hTneT n)) (sup_le (hYnX n) (hXneX n))
        have h2 := Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup (hYnm n) (hYLm n) (hZLm n) h1 ih.symm
        have h3 : Indep (⨆ j : {j // rank j = n}, Z j) (ZL n ⊔ (Yn n ⊔ YL n)) P := by
          refine indep_of_indep_of_le_right (hlevel n).2 (sup_le ((hZLX n).trans (sup_le_sup_right le_sup_left _)) ?_)
          exact le_trans (sup_le le_sup_right ((hYLX n).trans le_sup_left)) le_sup_left
        have h4 := Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup (hZnm n) (hZLm n) (sup_le (hYnm n) (hYLm n)) h3 h2.symm
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h4 (iSup₂_le fun j hj ↦ ?_)) (iSup₂_le fun j hj ↦ ?_)
        · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | h
          · exact (le_iSup₂_of_le (f := fun i (_ : rank i < n) ↦ Y i) j h le_rfl).trans le_sup_right
          · exact (le_iSup₂_of_le (f := fun i (_ : rank i = n) ↦ Y i) j h le_rfl).trans le_sup_left
        · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | h
          · exact (le_iSup₂_of_le (f := fun i (_ : rank i < n) ↦ Z i) j h le_rfl).trans le_sup_right
          · exact (hZnZ n j h).trans le_sup_left
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (key N) (iSup_le fun j ↦ ?_)) (iSup_le fun j ↦ ?_)
    · exact le_iSup₂_of_le (f := fun i (_ : rank i < N) ↦ Y i) j (hrank j) le_rfl
    · exact le_iSup₂_of_le (f := fun i (_ : rank i < N) ↦ Z i) j (hrank j) le_rfl

end Fields

/-! ### The coding at one level -/

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {E : Type w} [MeasurableSpace E] {S : Type v} [MeasurableSpace S] {d : ℕ}

/-- The hat of an array at a set with `n` elements, indexed by the subsets of `n` positions. -/
private def levelHat (x : SetIndex ℕ d → E) {n : ℕ} (J : SetIndex ℕ d) (hJ : J.1.card = n) : Finset (Fin n) → E :=
  fun A ↦ x ⟨A.map (J.1.orderEmbOfFin hJ).toEmbedding, le_trans (by simpa using Finset.card_le_univ A) (hJ ▸ J.2 : (n : ℕ∞) ≤ d)⟩

omit [MeasurableSpace E] in
private theorem levelHat_univ (x : SetIndex ℕ d → E) {n : ℕ} (J : SetIndex ℕ d) (hJ : J.1.card = n) :
    levelHat x J hJ Finset.univ = x J :=
  congrArg x (Subtype.ext (Finset.map_orderEmbOfFin_univ J.1 hJ))

omit [MeasurableSpace E] [MeasurableSpace S] in
private theorem codedArray_eq_levelHat (f : CodingFamily E S) (x : SetIndex ℕ d → E) {n : ℕ} (J : SetIndex ℕ d) (hJ : J.1.card = n) :
    f.codedArray x J = f n (levelHat x J hJ) := by
  subst hJ
  rfl

private theorem measurable_levelHat {n : ℕ} (J : SetIndex ℕ d) (hJ : J.1.card = n) :
    Measurable fun x : SetIndex ℕ d → E ↦ levelHat x J hJ :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- The law of the hat of a contractable array depends only on the number of indices. -/
private theorem map_levelHat_eq {ξ : SetIndex ℕ d → Ω → E} (hcon : IsContractableOnSets ξ P) {n : ℕ} (J K : SetIndex ℕ d)
    (hJ : J.1.card = n) (hK : K.1.card = n) :
    P.map (fun ω ↦ levelHat (fun L ↦ ξ L ω) J hJ) = P.map fun ω ↦ levelHat (fun L ↦ ξ L ω) K hK := by
  have hn : (n : ℕ∞) ≤ d := hJ ▸ J.2
  have hu : Measurable fun (x : SetIndex (Fin n) d → E) (A : Finset (Fin n)) ↦
      x ⟨A, le_trans (by simpa using Finset.card_le_univ A) hn⟩ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  exact ((hcon n _ ⟨J.1.orderEmbOfFin hJ, rfl⟩ _ ⟨K.1.orderEmbOfFin hK, rfl⟩).comp hu).map_eq

/-- Step for [kallenberg2021], Proposition 28.12: the coding of `ξ_J` by the compressed entries at
the proper subsets of `J` and by `η_J`, with the same functions for all the sets `J` with `n`
elements. -/
private theorem exists_level_coding [IsProbabilityMeasure P] [StandardBorelSpace E] {ξ : SetIndex ℕ d → Ω → E}
    (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) (e₀ : E) (n : ℕ)
    {c : (Finset (Fin n) → E) → (Finset (Fin n) → E)} (hc : Measurable c) :
    ∃ (F : ((Finset (Fin n) → E) × S) × I → E) (G : E × ((Finset (Fin n) → E) × S) × I → I), Measurable F ∧ Measurable G ∧
      ∀ (J : SetIndex ℕ d) (hJ : J.1.card = n) (t : Ω → I), Measurable t → HasLaw t volume P →
        IndepFun t (fun ω J ↦ ξ J ω) P →
          let y : Ω → (Finset (Fin n) → E) × S := fun ω ↦
            (c (setTop e₀ (levelHat (fun K ↦ ξ K ω) J hJ)), f.codedArray (fun K ↦ ξ K ω) J)
          HasLaw (fun ω ↦ G (ξ J ω, y ω, t ω)) volume P ∧ IndepFun (fun ω ↦ G (ξ J ω, y ω, t ω)) y P ∧
            ∀ᵐ ω ∂P, ξ J ω = F (y ω, G (ξ J ω, y ω, t ω)) := by
  by_cases hex : ∃ J₀ : SetIndex ℕ d, J₀.1.card = n
  swap
  · exact ⟨fun _ ↦ e₀, fun _ ↦ 0, measurable_const, measurable_const, fun J hJ ↦ absurd ⟨J, hJ⟩ hex⟩
  obtain ⟨J₀, hJ₀⟩ := hex
  -- the pair as a function of the hat
  let Φ : (Finset (Fin n) → E) → E × ((Finset (Fin n) → E) × S) := fun w ↦ (w Finset.univ, (c (setTop e₀ w), f n w))
  have hΦ : Measurable Φ := (measurable_pi_apply _).prodMk
    ((hc.comp (measurable_setTop.comp (measurable_const.prodMk measurable_id))).prodMk (hf n))
  have hξp : Measurable fun ω J ↦ ξ J ω := measurable_pi_iff.2 hξ
  have hW (J : SetIndex ℕ d) (hJ : J.1.card = n) : Measurable fun ω ↦ levelHat (fun K ↦ ξ K ω) J hJ := (measurable_levelHat J hJ).comp hξp
  have hW₀ := hΦ.comp (hW J₀ hJ₀)
  obtain ⟨F, G, hF, hG, hlaw, hae⟩ := exists_measurable_coding_pair (P := P) (measurable_fst.comp hW₀) (measurable_snd.comp hW₀)
  refine ⟨F, G, hF, hG, fun J hJ t ht htl hind ↦ ?_⟩
  intro y
  have hxy (ω : Ω) : (ξ J ω, y ω) = Φ (levelHat (fun K ↦ ξ K ω) J hJ) := by
    simp only [Φ, y, levelHat_univ, codedArray_eq_levelHat f _ J hJ]
  have hxym : Measurable fun ω ↦ (ξ J ω, y ω) := by
    simp only [hxy]
    exact hΦ.comp (hW J hJ)
  have hym : Measurable y := measurable_snd.comp hxym
  have hpair : P.map (fun ω ↦ (ξ J ω, y ω)) = P.map fun ω ↦ Φ (levelHat (fun K ↦ ξ K ω) J₀ hJ₀) := by
    simp only [hxy]
    have h1 := congrArg (Measure.map Φ) (map_levelHat_eq hcon J J₀ hJ hJ₀)
    rwa [Measure.map_map hΦ (hW J hJ), Measure.map_map hΦ (hW J₀ hJ₀)] at h1
  have hT : Measurable fun ω ↦ ((ξ J ω, y ω), t ω) := hxym.prodMk ht
  have hTlaw : P.map (fun ω ↦ ((ξ J ω, y ω), t ω)) =
      (P.map fun ω ↦ Φ (levelHat (fun K ↦ ξ K ω) J₀ hJ₀)).prod (volume : Measure I) := by
    have h1 : IndepFun (fun ω ↦ (ξ J ω, y ω)) t P := by
      simp only [hxy]
      exact (hind.comp measurable_id (hΦ.comp (measurable_levelHat J hJ))).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hxym.aemeasurable ht.aemeasurable).1 h1, hpair, htl.map_eq]
  have hz : Measurable fun ω ↦ G (ξ J ω, y ω, t ω) := hG.comp ((hξ J).prodMk (hym.prodMk ht))
  have hyz : P.map (fun ω ↦ (y ω, G (ξ J ω, y ω, t ω))) =
      (P.map fun ω ↦ (Φ (levelHat (fun K ↦ ξ K ω) J₀ hJ₀)).2).prod (volume : Measure I) := by
    have hH : Measurable fun q : (E × ((Finset (Fin n) → E) × S)) × I ↦ (q.1.2, G (q.1.1, q.1.2, q.2)) := by fun_prop
    refine Eq.trans ?_ hlaw
    refine Eq.trans ?_ (congrArg (Measure.map fun q : (E × ((Finset (Fin n) → E) × S)) × I ↦ (q.1.2, G (q.1.1, q.1.2, q.2))) hTlaw)
    rw [Measure.map_map hH hT]
    rfl
  have hzlaw : P.map (fun ω ↦ G (ξ J ω, y ω, t ω)) = volume := by
    have h1 := congrArg (Measure.map Prod.snd) hyz
    rw [Measure.map_map measurable_snd (hym.prodMk hz), measurePreserving_snd.map_eq] at h1
    exact h1
  have hylaw : P.map y = P.map fun ω ↦ (Φ (levelHat (fun K ↦ ξ K ω) J₀ hJ₀)).2 := by
    have h1 := congrArg (Measure.map Prod.fst) hyz
    rw [Measure.map_map measurable_fst (hym.prodMk hz), measurePreserving_fst.map_eq] at h1
    exact h1
  refine ⟨⟨hz.aemeasurable, hzlaw⟩, IndepFun.symm ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map hym.aemeasurable hz.aemeasurable, hyz, hylaw, hzlaw]
  · refine ae_of_ae_map (p := fun q : (E × ((Finset (Fin n) → E) × S)) × I ↦ q.1.1 = F (q.1.2, G (q.1.1, q.1.2, q.2))) hT.aemeasurable ?_
    rw [hTlaw]
    exact hae

/-! ### The inversion -/

/-- Step for [kallenberg2021], Proposition 28.12, both parts at once: let `ξ` be a contractable
array on `ℕ̃^d` with independent entries in a Borel space, such that the array `η_J = f (ξ̂_J)` has
independent entries. There are measurable functions `g` and `h`, symmetric if `f` is symmetric, such
that, for every U-array `ϑ` independent of `ξ`, the variables `ζ_J = g (ξ̂_J, ϑ_J)` form a U-array
independent of `η`, and `ξ_J = h (η̂_J, ζ̂_J)` almost surely for every `J`. -/
theorem exists_measurable_inverse_coding_of_isSymmetric_imp [StandardBorelSpace E] {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J))
    (hcon : IsContractableOnSets ξ P) (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
      (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧
        (f.IsSymmetric → (∀ t, (g t).IsSymmetric) ∧ h.IsSymmetric) ∧
        ∀ ϑ : SetIndex ℕ d → Ω → I, IsUniformFamily ϑ P → IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P →
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          IsUniformFamily ζ P ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ η J ω) P ∧
            ∀ J, ∀ᵐ ω ∂P, ξ J ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) J := by
  classical
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let e₀ : E := ξ SetIndex.empty ω₀
  have hne : Nonempty E := ⟨e₀⟩
  -- the compression of the entries at the proper subsets
  obtain ⟨c, hc, hcf, hcs⟩ : ∃ c : (n : ℕ) → (Finset (Fin n) → E) → (Finset (Fin n) → E), (∀ n, Measurable (c n)) ∧
      (∀ n v w, f n (setTop v (c n w)) = f n (setTop v w)) ∧
      (f.IsSymmetric → ∀ n (p : Equiv.Perm (Fin n)) x, c n (fun A ↦ x (A.map p.toEmbedding)) = c n x) := by
    by_cases hs : f.IsSymmetric
    · choose c hc hcp hci using exists_measurable_orbitRep (E := E)
      refine ⟨c, hc, fun n v w ↦ ?_, fun _ ↦ hci⟩
      obtain ⟨p, hp⟩ := hcp n w
      rw [hp, setTop_perm]
      exact hs n p _
    · exact ⟨fun _ ↦ id, fun _ ↦ measurable_id, fun _ _ _ ↦ rfl, fun h ↦ absurd h hs⟩
  choose F G hF hG hFG using fun n ↦ exists_level_coding hξ hcon hf e₀ n (hc n)
  have hW (n : ℕ) : Measurable fun x : Finset (Fin n) → E ↦ c n (setTop e₀ x) :=
    (hc n).comp (measurable_setTop.comp (measurable_const.prodMk measurable_id))
  refine ⟨fun t n x ↦ G n (x Finset.univ, (c n (setTop e₀ x), f n x), t), inverseFamily e₀ c F, fun n ↦ ?_, measurable_inverseFamily hc hF,
    fun hs ↦ ⟨fun t n p x ↦ ?_, isSymmetric_inverseFamily (hcs hs)⟩, ?_⟩
  · exact (hG n).comp (((measurable_pi_apply _).comp measurable_snd).prodMk
      ((((hW n).comp measurable_snd).prodMk ((hf n).comp measurable_snd)).prodMk measurable_fst))
  · have hu : (Finset.univ : Finset (Fin n)).map p.toEmbedding = Finset.univ := Finset.map_univ_equiv p
    simp only [setTop_perm, hcs hs, hs n p x, hu]
  intro ϑ hϑ hϑξ η ζ
  have hξp : Measurable fun ω J ↦ ξ J ω := measurable_pi_iff.2 hξ
  -- the data at the set `J`
  let W : (J : SetIndex ℕ d) → Ω → Finset (Fin J.1.card) → E := fun J ω ↦ c _ (setTop e₀ (levelHat (fun K ↦ ξ K ω) J rfl))
  have hζeq (J : SetIndex ℕ d) (ω : Ω) : ζ J ω = G J.1.card (ξ J ω, (W J ω, η J ω), ϑ J ω) := by
    have h1 := levelHat_univ (fun K ↦ ξ K ω) J rfl
    change G J.1.card (levelHat (fun K ↦ ξ K ω) J rfl Finset.univ, _, _) = _
    rw [h1]
    rfl
  have hJ (J : SetIndex ℕ d) := hFG J.1.card J rfl (ϑ J) (hϑ.measurable J) (hϑ.hasLaw J)
    (hϑξ.comp (measurable_pi_apply J) measurable_id)
  have hζeq' (J : SetIndex ℕ d) : ζ J = fun ω ↦ G J.1.card (ξ J ω, (W J ω, η J ω), ϑ J ω) := funext (hζeq J)
  -- the σ-fields
  have hWm (J : SetIndex ℕ d) : MeasurableSpace.comap (W J) inferInstance ≤
      ⨆ (K : SetIndex ℕ d) (_ : K.1.card < J.1.card), MeasurableSpace.comap (ξ K) inferInstance := by
    refine Measurable.comap_le ((hc _).comp ?_)
    refine @Measurable.of_eval _ _ _ (_) _ _ fun A ↦ ?_
    by_cases hA : A = Finset.univ
    · simp only [setTop, hA, ite_true]
      exact measurable_const
    · simp only [setTop, hA, ite_false]
      refine (comap_measurable (ξ _)).mono (le_iSup₂_of_le
        (f := fun (K : SetIndex ℕ d) (_ : K.1.card < J.1.card) ↦ MeasurableSpace.comap (ξ K) inferInstance) _ ?_ le_rfl) le_rfl
      exact (Finset.card_map _).trans_lt (card_lt_of_ne_univ hA)
  have hηW (J : SetIndex ℕ d) : η J = fun ω ↦ f J.1.card (setTop (ξ J ω) (W J ω)) := by
    funext ω
    have h1 := setTop_self (levelHat (fun K ↦ ξ K ω) J rfl)
    rw [levelHat_univ] at h1
    simp only [W, hcf, setTop_setTop]
    rw [h1]
    rfl
  have hYm (J : SetIndex ℕ d) : MeasurableSpace.comap (η J) inferInstance ≤
      MeasurableSpace.comap (ξ J) inferInstance ⊔ MeasurableSpace.comap (W J) inferInstance := by
    rw [hηW J]
    refine Measurable.comap_le ((hf _).comp (measurable_setTop.comp (Measurable.prodMk ?_ ?_)))
    · exact (comap_measurable (ξ J)).mono le_sup_left le_rfl
    · exact (comap_measurable (W J)).mono le_sup_right le_rfl
  have hpair (J : SetIndex ℕ d) : MeasurableSpace.comap (fun ω ↦ (W J ω, η J ω)) inferInstance =
      MeasurableSpace.comap (W J) inferInstance ⊔ MeasurableSpace.comap (η J) inferInstance := MeasurableSpace.comap_prodMk _ _
  have hYi (n : ℕ) : Indep (⨆ (J : SetIndex ℕ d) (_ : J.1.card = n), MeasurableSpace.comap (η J) inferInstance)
      (⨆ (J : SetIndex ℕ d) (_ : J.1.card ≠ n), MeasurableSpace.comap (ξ J) inferInstance) P := by
    by_cases hn : n ≤ d
    · exact (iIndepFun_codedArray_iff_indep hξ hind hcon hf).2 hη n hn
    · refine indep_of_indep_of_le_left (indep_bot_left _) (iSup₂_le fun J hJn ↦ absurd ?_ hn)
      exact hJn ▸ Nat.cast_le.1 J.2
  have hϑX := (IndepFun_iff_Indep _ _ _).1 hϑξ
  rw [MeasurableSpace.comap_process_pi ϑ, MeasurableSpace.comap_process_pi ξ] at hϑX
  have hmain := isUniformFamily_and_indep_of_rank (P := P) (X := fun J ↦ MeasurableSpace.comap (ξ J) inferInstance)
    (Y := fun J ↦ MeasurableSpace.comap (η J) inferInstance) (C := fun J ↦ MeasurableSpace.comap (W J) inferInstance) (ϑ := ϑ) (ζ := ζ)
    (fun J : SetIndex ℕ d ↦ J.1.card) (N := d + 1) (fun J ↦ Nat.lt_succ_of_le (Nat.cast_le.1 J.2)) (fun J ↦ (hξ J).comap_le) hind.iIndep
    hWm hYm hYi hϑ hϑX (fun J ↦ ?_) (fun J ↦ ?_) (fun J ↦ ?_)
  · refine ⟨hmain.1, ?_, ?_⟩
    · rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi ζ, MeasurableSpace.comap_process_pi η]
      exact hmain.2
    · have hall : ∀ᵐ ω ∂P, ∀ J, ξ J ω = F J.1.card ((W J ω, η J ω), ζ J ω) := by
        refine ae_all_iff.2 fun J ↦ ?_
        filter_upwards [(hJ J).2.2] with ω hω
        rw [hζeq]
        exact hω
      intro J
      filter_upwards [hall] with ω hω
      exact eq_codedArray_inverseFamily (x := fun K ↦ ξ K ω) (y := fun K ↦ (η K ω, ζ K ω)) hω J
  · rw [hζeq' J]
    refine (hG _).comp (Measurable.prodMk ?_ (Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_))
    · exact (comap_measurable (ξ J)).mono (le_sup_left.trans le_sup_left) le_rfl
    · exact (comap_measurable (W J)).mono ((le_sup_left.trans le_sup_right).trans le_sup_left) le_rfl
    · exact (comap_measurable (η J)).mono ((le_sup_right.trans le_sup_right).trans le_sup_left) le_rfl
    · exact (comap_measurable (ϑ J)).mono le_sup_right le_rfl
  · rw [hζeq' J]
    exact (hJ J).1
  · rw [hζeq' J, ← hpair J]
    exact (IndepFun_iff_Indep _ _ _).1 (hJ J).2.1

end Coding

section Targets

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {E : Type w} [MeasurableSpace E] [StandardBorelSpace E] {S : Type v} [MeasurableSpace S]
  {d : ℕ}

/-- [kallenberg2021], Proposition 28.12 (i): let `ξ` be a contractable array on `ℕ̃^d` with
independent entries in a Borel space, and suppose that the array `η_J = f (ξ̂_J)` has independent
entries. Then there are measurable functions `g` and `h` such that, for every U-array `ϑ` on `ℕ̃^d`
independent of `ξ`, the variables `ζ_J = g (ξ̂_J, ϑ_J)` form a U-array independent of `η`, and
`ξ_J = h (η̂_J, ζ̂_J)` almost surely for every `J`. -/
theorem exists_measurable_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
      (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧
        ∀ ϑ : SetIndex ℕ d → Ω → I, IsUniformFamily ϑ P → IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P →
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          IsUniformFamily ζ P ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ η J ω) P ∧
            ∀ J, ∀ᵐ ω ∂P, ξ J ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) J := by
  obtain ⟨g, h, hg, hh, -, H⟩ := exists_measurable_inverse_coding_of_isSymmetric_imp hξ hcon hind hf hη
  exact ⟨g, h, hg, hh, H⟩

/-- [kallenberg2021], Proposition 28.12 (ii): if the function `f` is symmetric, the functions `g`
and `h` of part (i) can be chosen symmetric. For `g` this means that `g (x, t)` does not change
under the permutations of the positions, for every value `t` of `ϑ_J`. -/
theorem exists_isSymmetric_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) (hsymm : f.IsSymmetric)
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
      (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧ (∀ t, (g t).IsSymmetric) ∧ h.IsSymmetric ∧
        ∀ ϑ : SetIndex ℕ d → Ω → I, IsUniformFamily ϑ P → IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P →
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          IsUniformFamily ζ P ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ η J ω) P ∧
            ∀ J, ∀ᵐ ω ∂P, ξ J ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) J := by
  obtain ⟨g, h, hg, hh, hs, H⟩ := exists_measurable_inverse_coding_of_isSymmetric_imp hξ hcon hind hf hη
  exact ⟨g, h, hg, hh, (hs hsymm).1, (hs hsymm).2, H⟩

end Targets

end Kallenberg.Internal.Exchangeability
