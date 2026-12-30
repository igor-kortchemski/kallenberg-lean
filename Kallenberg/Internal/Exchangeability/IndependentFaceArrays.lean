/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ShellConditionalIndependence
public import Kallenberg.Internal.Exchangeability.ShellFieldProperties
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence

/-! # Auxiliary results: Coded arrays on ℤ₊^d with independent entries

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-- Peeling lemma for a family of independent variables and variables measurably coded from them
along a well-founded rank. The first part says that each variable is independent of all the base
variables except its own; the second that the variables on one rank level are independent of the
base variables outside that level; the third that the coded variables are independent. -/
theorem indep_faceStructured_of_iIndepFun {K : Type*} [DecidableEq K]
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {ξ : K → Ω → E} {η : K → Ω → S} {rank : K → ℕ} {D : K → Finset K}
    (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hrank : ∀ k h, h ∈ D k → rank h < rank k)
    (hη : ∀ k, Measurable[⨆ h ∈ insert k (D k), MeasurableSpace.comap (ξ h) inferInstance] (η k))
    (hcond : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance)
        (⨆ h ∈ D k, MeasurableSpace.comap (ξ h) inferInstance) P) :
    (∀ k, Indep (MeasurableSpace.comap (η k) inferInstance)
        (⨆ (h : K) (_ : h ≠ k), MeasurableSpace.comap (ξ h) inferInstance) P) ∧
      (∀ B : Set K, (∀ k ∈ B, ∀ l ∈ B, rank k = rank l) →
        Indep (⨆ (k : K) (_ : k ∈ B), MeasurableSpace.comap (η k) inferInstance)
          (⨆ (h : K) (_ : h ∉ B), MeasurableSpace.comap (ξ h) inferInstance) P) ∧
      iIndepFun η P := by
  classical
  let σξ : K → MeasurableSpace Ω := fun h => MeasurableSpace.comap (ξ h) inferInstance
  let ση : K → MeasurableSpace Ω := fun h => MeasurableSpace.comap (η h) inferInstance
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hξle : ∀ h, σξ h ≤ m := fun h => (hξ h).comap_le
  have hηle : ∀ h, ση h ≤ m := fun h => (hη h).comap_le.trans (iSup₂_le fun l _ => hξle l)
  have hξind : iIndep σξ P := by simpa [σξ] using hind.iIndep
  -- Part (a): each coded variable is independent of all the base variables except its own.
  have hA : ∀ k, Indep (ση k) (⨆ (h : K) (_ : h ≠ k), σξ h) P := by
    intro k
    have hkD : k ∉ D k := fun hk => (lt_irrefl (rank k)) (hrank k k hk)
    let L : MeasurableSpace Ω := ⨆ h ∈ D k, σξ h
    let R : MeasurableSpace Ω := ⨆ (h : K) (_ : h ≠ k ∧ h ∉ D k), σξ h
    let Rest : MeasurableSpace Ω := ⨆ (h : K) (_ : h ≠ k), σξ h
    have hL_le : L ≤ m := iSup₂_le fun h _ => hξle h
    have hR_le : R ≤ m := iSup₂_le fun h _ => hξle h
    have hRest_le : Rest ≤ m := iSup₂_le fun h _ => hξle h
    have hRest_eq : Rest = L ⊔ R := by
      apply le_antisymm
      · refine iSup₂_le fun h hh => ?_
        by_cases hD : h ∈ D k
        · exact le_sup_of_le_left (le_iSup₂ (f := fun h (_ : h ∈ D k) => σξ h) h hD)
        · exact le_sup_of_le_right (le_iSup₂ (f := fun h (_ : h ≠ k ∧ h ∉ D k) => σξ h) h ⟨hh, hD⟩)
      · refine sup_le ?_ ?_
        · refine iSup₂_le fun h hh => ?_
          exact le_iSup₂ (f := fun h (_ : h ≠ k) => σξ h) h (ne_of_mem_of_not_mem hh hkD)
        · refine iSup₂_le fun h hh => ?_
          exact le_iSup₂ (f := fun h (_ : h ≠ k) => σξ h) h hh.1
    have hξk_rest : Indep (σξ k) Rest P := by
      have h := indep_iSup_of_disjoint (m := σξ) hξle hξind
        (S := ({k} : Set K)) (T := {h | h ≠ k}) (by simp)
      simpa [Rest] using h
    have hLR : Indep L R P := by
      have h := indep_iSup_of_disjoint (m := σξ) hξle hξind
        (S := (D k : Set K)) (T := {h | h ≠ k ∧ h ∉ D k})
        (by refine Set.disjoint_left.mpr ?_; rintro h hhD ⟨_, hhnotD⟩; exact hhnotD hhD)
      simpa [L, R] using h
    have hξk_LR : Indep (σξ k) (L ⊔ R) P := by
      rw [← hRest_eq]
      exact hξk_rest
    have hkR : Indep (σξ k ⊔ L) R P :=
      Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup (hξle k) hL_le hR_le hξk_LR hLR
    have hη_le : ση k ≤ σξ k ⊔ L := by
      have hfield_le : (⨆ h ∈ insert k (D k), σξ h) ≤ σξ k ⊔ L := by
        refine iSup₂_le fun h hh => ?_
        rw [Finset.mem_insert] at hh
        rcases hh with rfl | hhD
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun h (_ : h ∈ D k) => σξ h) h hhD)
      exact (hη k).comap_le.trans hfield_le
    have hηL : Indep (ση k) L P := hcond k
    have hηsL_R : Indep (ση k ⊔ L) R P :=
      indep_of_indep_of_le_left hkR (sup_le hη_le le_sup_right)
    have hη_LR : Indep (ση k) (L ⊔ R) P :=
      indep_sup_right_of_indep_sup (hηle k) hL_le hR_le hηL hηsL_R
    change Indep (ση k) Rest P
    rw [hRest_eq]
    exact hη_LR
  -- Part (b): the coded variables on one rank level are independent of the other base variables.
  have hB : ∀ B : Set K, (∀ k ∈ B, ∀ l ∈ B, rank k = rank l) →
      Indep (⨆ (k : K) (_ : k ∈ B), ση k) (⨆ (h : K) (_ : h ∉ B), σξ h) P := by
    intro B hrankB
    let C : MeasurableSpace Ω := ⨆ (h : K) (_ : h ∉ B), σξ h
    have hC_le : C ≤ m := iSup₂_le fun h _ => hξle h
    have hfin : ∀ s : Finset K, (∀ k ∈ s, k ∈ B) → Indep (⨆ k ∈ s, ση k) C P := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        have hbot : (⨆ k ∈ (∅ : Finset K), ση k) = ⊥ := by simp
        rw [hbot]
        exact indep_bot_left C
      | insert k s hknots ih =>
        intro hsB
        have hkB : k ∈ B := hsB k (by simp)
        have hsB' : ∀ j ∈ s, j ∈ B := fun j hj => hsB j (by simp [hj])
        have ih' : Indep (⨆ j ∈ s, ση j) C P := ih hsB'
        have hother_le : (⨆ j ∈ s, ση j) ⊔ C ≤ ⨆ (h : K) (_ : h ≠ k), σξ h := by
          refine sup_le ?_ ?_
          · refine iSup₂_le fun j hj => ?_
            have hjk : j ≠ k := fun h => hknots (h ▸ hj)
            have hfield_le : (⨆ h ∈ insert j (D j), σξ h) ≤ ⨆ (h : K) (_ : h ≠ k), σξ h := by
              refine iSup₂_le fun h hh => ?_
              have hhne : h ≠ k := by
                rw [Finset.mem_insert] at hh
                rcases hh with rfl | hhD
                · exact hjk
                · intro hEq
                  have hlt : rank h < rank j := hrank j h hhD
                  have hjeq : rank j = rank k := hrankB j (hsB' j hj) k hkB
                  rw [hEq, hjeq] at hlt
                  exact lt_irrefl _ hlt
              exact le_iSup₂ (f := fun h (_ : h ≠ k) => σξ h) h hhne
            exact (hη j).comap_le.trans hfield_le
          · refine iSup₂_le fun h hhB => ?_
            have hhk : h ≠ k := fun hEq => hhB (hEq ▸ hkB)
            exact le_iSup₂ (f := fun h (_ : h ≠ k) => σξ h) h hhk
        have hk_indep : Indep (ση k) ((⨆ j ∈ s, ση j) ⊔ C) P :=
          indep_of_indep_of_le_right (hA k) hother_le
        have hsup_indep : Indep (ση k ⊔ ⨆ j ∈ s, ση j) C P :=
          Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup
            (hηle k) (iSup₂_le fun j _ => hηle j) hC_le hk_indep ih'
        have hsup_eq : (⨆ j ∈ insert k s, ση j) = ση k ⊔ ⨆ j ∈ s, ση j := by
          apply le_antisymm
          · refine iSup₂_le fun j hj => ?_
            rw [Finset.mem_insert] at hj
            rcases hj with rfl | hjs
            · exact le_sup_left
            · exact le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j ∈ s) => ση j) j hjs)
          · refine sup_le ?_ ?_
            · exact le_iSup₂_of_le k (by simp) le_rfl
            · refine iSup₂_le fun j hj => le_iSup₂_of_le j (by simp [hj]) le_rfl
        rw [hsup_eq]
        exact hsup_indep
    let mF : Finset K → MeasurableSpace Ω := fun s => ⨆ k ∈ s, ⨆ (_ : k ∈ B), ση k
    have hmF_le : ∀ s, mF s ≤ m := fun s => iSup₂_le fun k _ => iSup_le fun _ => hηle k
    have hdir : Directed (· ≤ ·) mF := by
      intro s t
      refine ⟨s ∪ t, ?_, ?_⟩
      · refine iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_union_left _ hk) le_rfl
      · refine iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_union_right _ hk) le_rfl
    have hstep : ∀ s : Finset K, Indep (mF s) C P := by
      intro s
      let sf := s.filter (fun k => k ∈ B)
      have hm_eq : mF s = ⨆ k ∈ sf, ση k := by
        apply le_antisymm
        · refine iSup₂_le fun k hks => ?_
          by_cases hkB : k ∈ B
          · have hpos : (⨆ (_ : k ∈ B), ση k) = ση k := iSup_pos hkB
            rw [hpos]
            exact le_iSup₂_of_le k (Finset.mem_filter.mpr ⟨hks, hkB⟩) le_rfl
          · have hbot : (⨆ (_ : k ∈ B), ση k) = ⊥ := by simp [hkB]
            rw [hbot]
            exact bot_le
        · refine iSup₂_le fun k hksf => ?_
          obtain ⟨hks, hkB⟩ := Finset.mem_filter.mp hksf
          exact le_iSup₂_of_le k hks (by simp [iSup_pos hkB])
      rw [hm_eq]
      exact hfin sf (fun k hk => (Finset.mem_filter.mp hk).2)
    have hsup := indep_iSup_of_directed_le (m := mF) (m1 := C)
      hstep hmF_le hC_le hdir
    have hsup_eq : (⨆ s : Finset K, mF s) = ⨆ (k : K) (_ : k ∈ B), ση k := by
      apply le_antisymm
      · refine iSup_le fun s => iSup₂_le fun k _ => ?_
        exact le_iSup (fun k : K => ⨆ (_ : k ∈ B), ση k) k
      · refine iSup₂_le fun k hkB => ?_
        have hle : ση k ≤ mF {k} :=
          le_iSup₂_of_le k (by simp) (by simp [iSup_pos hkB])
        exact hle.trans (le_iSup (fun s : Finset K => mF s) {k})
    rw [← hsup_eq]
    exact hsup
  -- Part (c): the coded family is independent.
  have hc : iIndepFun η P := by
    rw [iIndepFun_iff_iIndep (fun _ : K => (inferInstance : MeasurableSpace S)) η P, iIndep_iff]
    intro s
    refine Finset.strongInductionOn (p := fun s => ∀ {f' : K → Set Ω},
      (∀ i, i ∈ s → MeasurableSet[ση i] (f' i)) →
        P (⋂ i ∈ s, f' i) = ∏ i ∈ s, P (f' i)) s ?_
    intro s ih f' hs
    by_cases hne : s.Nonempty
    · obtain ⟨k, hks, hkmax⟩ := Finset.exists_max_image s rank hne
      let s' := s.erase k
      have hs'_sub : s' ⊂ s := Finset.erase_ssubset hks
      have hknots' : k ∉ s' := Finset.notMem_erase k s
      have hRest_le : ∀ j ∈ s', ση j ≤ ⨆ (h : K) (_ : h ≠ k), σξ h := by
        intro j hj
        have hjk : j ≠ k := fun h => hknots' (h ▸ hj)
        have hrankj : rank j ≤ rank k := hkmax j (Finset.mem_of_mem_erase hj)
        have hfield_le : (⨆ h ∈ insert j (D j), σξ h) ≤ ⨆ (h : K) (_ : h ≠ k), σξ h := by
          refine iSup₂_le fun h hh => ?_
          have hhne : h ≠ k := by
            rw [Finset.mem_insert] at hh
            rcases hh with rfl | hhD
            · exact hjk
            · intro hEq
              have hlt : rank h < rank j := hrank j h hhD
              rw [hEq] at hlt
              exact (lt_irrefl _) (lt_of_lt_of_le hlt hrankj)
          exact le_iSup₂ (f := fun h (_ : h ≠ k) => σξ h) h hhne
        exact (hη j).comap_le.trans hfield_le
      have hB_rest : MeasurableSet[⨆ (h : K) (_ : h ≠ k), σξ h] (⋂ i ∈ s', f' i) := by
        exact Finset.measurableSet_biInter s' fun i hi =>
          (hRest_le i hi) _ (hs i (Finset.mem_of_mem_erase hi))
      have hfactor : P (f' k ∩ ⋂ i ∈ s', f' i) = P (f' k) * P (⋂ i ∈ s', f' i) :=
        (Indep_iff _ _ _).1 (hA k) (f' k) (⋂ i ∈ s', f' i) (hs k hks) hB_rest
      have ihval := ih s' hs'_sub (f' := f') (fun i hi => hs i (Finset.mem_of_mem_erase hi))
      have hprod : ∏ i ∈ s, P (f' i) = P (f' k) * ∏ i ∈ s', P (f' i) := by
        have hs_eq : s = insert k s' := (Finset.insert_erase hks).symm
        rw [hs_eq, Finset.prod_insert hknots']
      have hinter : (⋂ i ∈ s, f' i) = f' k ∩ ⋂ i ∈ s', f' i := by
        have hs_eq : s = insert k s' := (Finset.insert_erase hks).symm
        rw [hs_eq, Finset.set_biInter_insert]
      rw [hinter, hfactor, ihval, hprod]
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hs_empty]
      simp
  exact ⟨hA, hB, hc⟩

/-- The finite set of subindices of `k`, obtained by forgetting or keeping each coordinate. -/
private noncomputable def subindexFinset {ι T : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq T]
    (k : ι → Option T) : Finset (ι → Option T) :=
  let all : Finset (Finset ι) := Finset.univ
  all.image (fun A : Finset ι => fun i : ι => if i ∈ A then k i else none)

/-- Membership in `subindexFinset`. -/
private lemma mem_subindexFinset {ι T : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq T]
    (k h : ι → Option T) :
    h ∈ subindexFinset k ↔ IsSubindex h k := by
  classical
  constructor
  · intro hh
    rw [subindexFinset, Finset.mem_image] at hh
    obtain ⟨A, _, rfl⟩ := hh
    intro i
    by_cases hi : i ∈ A <;> simp [hi]
  · intro hh
    rw [subindexFinset, Finset.mem_image]
    refine ⟨Finset.univ.filter (fun i => (h i).isSome), by simp, ?_⟩
    funext i
    cases hk : h i with
    | none =>
      have hmem : i ∉ Finset.univ.filter (fun i => (h i).isSome) := by simp [hk]
      simp only [hmem, ite_false]
    | some x =>
      have hmem : i ∈ Finset.univ.filter (fun i => (h i).isSome) := by simp [hk]
      simp only [hmem, ite_true]
      have hsub := hh i
      rw [hk] at hsub
      simpa [eq_comm] using hsub

/-- A coordinatewise permutation preserves the set of present coordinates. -/
private lemma presentCoords_optionMap_perm {ι T : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Equiv.Perm T) (k : ι → Option T) :
    presentCoords (fun i => Option.map (p i) (k i)) = presentCoords k := by
  ext i
  simp [presentCoords]

/-- A coordinatewise permutation of the indices acts on `faceCodedArray` by permuting the
underlying array. -/
private lemma faceCodedArray_optionMap_perm {ι T E S : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → (Finset ι → E) → S) (x : (ι → Option T) → E) (p : ι → Equiv.Perm T)
    (k : ι → Option T) :
    faceCodedArray f (fun h => x (fun i => Option.map (p i) (h i))) k =
      faceCodedArray f x (fun i => Option.map (p i) (k i)) := by
  unfold faceCodedArray
  rw [presentCoords_optionMap_perm]
  congr 1
  funext A
  simp only [separateHat]
  congr 1
  funext i
  by_cases hi : i ∈ A <;> simp [hi]

/-- The coded array is measurable as a function of the underlying array. -/
private lemma measurable_faceCodedArray {ι T E S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S]
    {f : Finset ι → (Finset ι → E) → S} (hf : ∀ J, Measurable (f J))
    (k : ι → Option T) :
    Measurable fun x : (ι → Option T) → E => faceCodedArray f x k := by
  unfold faceCodedArray
  refine (hf (presentCoords k)).comp ?_
  rw [measurable_pi_iff]
  intro A
  exact measurable_pi_apply (fun i => if i ∈ A then k i else none)

/-- A σ-field all of whose measurable sets have measure zero or one is independent of every other
σ-field. -/
private theorem indep_of_zeroOne_left {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓐 𝓑 : MeasurableSpace Ω} (h𝓐 : 𝓐 ≤ m)
    (htriv : ∀ {s : Set Ω}, MeasurableSet[𝓐] s → P s = 0 ∨ P s = 1) : Indep 𝓐 𝓑 P := by
  rw [Indep_iff]
  intro A B hA hB
  rcases htriv hA with h0 | h1
  · have hnull : P (A ∩ B) = 0 :=
      measure_mono_null Set.inter_subset_left (by rw [h0])
    rw [hnull, h0, zero_mul]
  · have hAc0 : P Aᶜ = 0 := by
      have hcompl := measure_compl (h𝓐 A hA) (measure_ne_top P A)
      rw [h1, measure_univ] at hcompl
      simpa using hcompl
    have hdiff : P (B \ A) = 0 := by
      refine measure_mono_null ?_ hAc0
      intro x hx
      exact hx.2
    have hsub : B ⊆ (A ∩ B) ∪ (B \ A) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hx⟩
      · exact Or.inr ⟨hx, hxA⟩
    have hle : P B ≤ P (A ∩ B) := by
      calc
        P B ≤ P ((A ∩ B) ∪ (B \ A)) := measure_mono hsub
        _ ≤ P (A ∩ B) + P (B \ A) := measure_union_le _ _
        _ = P (A ∩ B) := by rw [hdiff, add_zero]
    have heq : P (A ∩ B) = P B := le_antisymm (measure_mono Set.inter_subset_right) hle
    rw [heq, h1, one_mul]

/-- Conditional independence given a σ-field whose measurable sets have probability zero or one is
independence. -/
private theorem indep_of_condIndepField_of_zero_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓐 𝓖 𝓗 : MeasurableSpace Ω} (h𝓐 : 𝓐 ≤ m) (h𝓖 : 𝓖 ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hci : CondIndepField 𝓖 𝓐 𝓗 P)
    (htriv : ∀ {s : Set Ω}, MeasurableSet[𝓖] s → P s = 0 ∨ P s = 1) : Indep 𝓐 𝓗 P := by
  have hHG : Indep 𝓗 𝓖 P := (indep_of_zeroOne_left h𝓖 htriv).symm
  have hHGA : Indep 𝓗 (𝓖 ⊔ 𝓐) P :=
    Kallenberg.Internal.Exchangeability.indep_sup_of_condIndepField h𝓐 h𝓖 h𝓗 hci hHG
  exact (indep_of_indep_of_le_right hHGA le_sup_right).symm

/-- A set measurable for the completion of the trivial σ-field has probability zero or one. -/
private theorem zero_or_one_of_measurableSet_completionWithin_bot {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet[P.completionWithin ⊥ (bot_le : (⊥ : MeasurableSpace Ω) ≤ m)] A) :
    P A = 0 ∨ P A = 1 := by
  change ∃ t : Set Ω, MeasurableSet[⊥] t ∧ A =ᶠ[ae P] t at hA
  rcases hA with ⟨t, ht, hAt⟩
  rw [MeasurableSpace.measurableSet_bot_iff] at ht
  rcases ht with rfl | rfl
  · exact Or.inl (ae_eq_empty.mp hAt)
  · right
    have hAc : P Aᶜ = 0 := ae_eq_univ.mp hAt
    have h1 : (1 : ENNReal) ≤ P A := by
      have hunion : (1 : ENNReal) ≤ P (A ∪ Aᶜ) := by
        calc
          (1 : ENNReal) = P Set.univ := measure_univ.symm
          _ ≤ P (A ∪ Aᶜ) := measure_mono (μ := P) (by
            intro x _
            by_cases h : x ∈ A
            · exact Or.inl h
            · exact Or.inr h)
      have hle := measure_union_le A Aᶜ (μ := P)
      rw [hAc, add_zero] at hle
      exact hunion.trans hle
    have h2 : P A ≤ 1 := by
      calc
        P A ≤ P Set.univ := measure_mono (μ := P) (Set.subset_univ A)
        _ = 1 := measure_univ
    exact le_antisymm h2 h1

/-- Extend a function on a finite set of coordinates to all coordinates, using `none` outside. -/
private def optionExtend {ι T : Type*} [DecidableEq ι] (J : Finset ι) (m : J → Option T) :
    ι → Option T :=
  fun i => if h : i ∈ J then m ⟨i, h⟩ else none

/-- Extend coordinatewise permutations of a finite set of coordinates by the identity outside. -/
private def optionPermExtend {ι T : Type*} [DecidableEq ι] (J : Finset ι)
    (q : J → Equiv.Perm T) : ι → Equiv.Perm T :=
  fun i => if h : i ∈ J then q ⟨i, h⟩ else Equiv.refl T

/-- Extending a permuted function equals permuting the extended function. -/
private lemma optionExtend_optionMap {ι T : Type*} [DecidableEq ι] (J : Finset ι)
    (q : J → Equiv.Perm T) (m : J → Option T) :
    optionExtend J (fun i => Option.map (q i) (m i)) =
      fun i => Option.map (optionPermExtend J q i) (optionExtend J m i) := by
  funext i
  by_cases hi : i ∈ J <;> simp [optionExtend, optionPermExtend, hi]

/-- The array on a finite coordinate set whose positive part is the coded array and whose boundary
part is the underlying array. -/
private def faceOptionArray {ι T E S : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → (Finset ι → E) → S) (J : Finset ι) (x : (ι → Option T) → E)
    (m : J → Option T) : S ⊕ E :=
  if ∃ i : J, m i = none then Sum.inr (x (optionExtend J m))
  else Sum.inl (faceCodedArray f x (optionExtend J m))

/-- Coordinatewise permutations act equivariantly on `faceOptionArray`. -/
private lemma faceOptionArray_optionPermExtend {ι T E S : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → (Finset ι → E) → S) (J : Finset ι) (x : (ι → Option T) → E)
    (q : J → Equiv.Perm T) (m : J → Option T) :
    faceOptionArray f J
        (fun k => x (fun i => Option.map (optionPermExtend J q i) (k i))) m =
      faceOptionArray f J x (fun i => Option.map (q i) (m i)) := by
  unfold faceOptionArray
  have hmap : (∃ i : J, Option.map (q i) (m i) = none) ↔ ∃ i : J, m i = none := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      cases hm : m i <;> simp [hm] at hi ⊢
    · rintro ⟨i, hi⟩
      exact ⟨i, by simp [hi]⟩
  by_cases hm : ∃ i : J, m i = none
  · have hm' : ∃ i : J, Option.map (q i) (m i) = none := hmap.mpr hm
    simp only [hm, hm', ite_true]
    rw [optionExtend_optionMap]
  · have hm' : ¬ ∃ i : J, Option.map (q i) (m i) = none := fun h => hm (hmap.mp h)
    simp only [hm, hm', ite_false]
    rw [faceCodedArray_optionMap_perm, optionExtend_optionMap]

/-- `faceOptionArray` is measurable as a function of the underlying array. -/
private lemma measurable_faceOptionArray {ι T E S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S]
    {f : Finset ι → (Finset ι → E) → S} (hf : ∀ J, Measurable (f J)) (J : Finset ι) :
    Measurable fun x : (ι → Option T) → E =>
      (fun m : J → Option T => faceOptionArray f J x m) := by
  rw [measurable_pi_iff]
  intro m
  by_cases hm : ∃ i : J, m i = none
  · simp only [faceOptionArray, hm, ite_true]
    exact measurable_inr.comp (measurable_pi_apply (optionExtend J m))
  · simp only [faceOptionArray, hm, ite_false]
    exact measurable_inl.comp (measurable_faceCodedArray hf (optionExtend J m))

/-- The array `faceOptionArray` of a separately exchangeable array is separately exchangeable. -/
private lemma isSeparatelyExchangeableOnOption_faceOptionArray {Ω ι T E S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S] {ξ : (ι → Option T) → Ω → E}
    (hexch : IsSeparatelyExchangeableOnOption ξ P)
    {f : Finset ι → (Finset ι → E) → S} (hf : ∀ J, Measurable (f J)) (J : Finset ι) :
    IsSeparatelyExchangeableOnOption
      (fun (k : J → Option T) ω => faceOptionArray f J (fun h => ξ h ω) k) P := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
  have h := (hexch _ ⟨optionPermExtend J q, rfl⟩ _ ⟨optionPermExtend J q', rfl⟩).comp
    (measurable_faceOptionArray hf J)
  have key : ∀ r : J → Equiv.Perm T,
      (fun ω (k : J → Option T) =>
        faceOptionArray f J (fun h => ξ h ω) (fun i => Option.map (r i) (k i))) =
      fun ω (k : J → Option T) => faceOptionArray f J
        (fun h => ξ (fun i => Option.map (optionPermExtend J r i) (h i)) ω) k := by
    intro r
    funext ω k
    exact (faceOptionArray_optionPermExtend f J (fun h => ξ h ω) r k).symm
  change IdentDistrib
    (fun ω (k : J → Option T) =>
      faceOptionArray f J (fun h => ξ h ω) (fun i => Option.map (q i) (k i)))
    (fun ω (k : J → Option T) =>
      faceOptionArray f J (fun h => ξ h ω) (fun i => Option.map (q' i) (k i))) P P
  rw [key q, key q']
  exact h

/-- An index is the extension of its restriction to a set containing its present coordinates. -/
private lemma optionExtend_restrict {ι T : Type*} [DecidableEq ι] {J : Finset ι}
    {k : ι → Option T} (hk : ∀ i, i ∉ J → k i = none) :
    optionExtend J (fun i : J => k i) = k := by
  funext i
  by_cases hi : i ∈ J
  · simp [optionExtend, hi]
  · simp [optionExtend, hi, hk i hi]

/-- Necessity: if the coded array has independent entries, each of them is independent of the
underlying entries at the proper subindices. -/
private theorem indep_subindices_of_iIndepFun_faceCodedArray {Ω E S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [MeasurableSpace S] {d : ℕ} {ξ : (Fin d → Option ℕ) → Ω → E}
    (hξ : ∀ k, Measurable (ξ k)) (hexch : IsSeparatelyExchangeableOnOption ξ P)
    {f : Finset (Fin d) → (Finset (Fin d) → E) → S} (hf : ∀ J, Measurable (f J))
    (hη : iIndepFun (fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) P) (k : Fin d → Option ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) inferInstance)
      (⨆ (h : Fin d → Option ℕ) (_ : IsSubindex h k ∧ h ≠ k),
        MeasurableSpace.comap (ξ h) inferInstance) P := by
  classical
  let J : Finset (Fin d) := presentCoords k
  let Y : (J → Option ℕ) → Ω → S ⊕ E := fun l ω => faceOptionArray f J (fun h => ξ h ω) l
  have hξpi : Measurable fun ω h => ξ h ω := measurable_pi_iff.mpr hξ
  have hY : ∀ l, Measurable (Y l) := fun l =>
    (measurable_pi_iff.mp (measurable_faceOptionArray hf J) l).comp hξpi
  have hYexch : IsSeparatelyExchangeableOnOption Y P :=
    isSeparatelyExchangeableOnOption_faceOptionArray hexch hf J
  -- the entries with all coordinates present are the coded ones
  have hYfull : ∀ l : J → ℕ, Y (fun i => some (l i)) =
      Sum.inl ∘ fun ω => faceCodedArray f (fun h ↦ ξ h ω) (optionExtend J fun i => some (l i)) := by
    intro l
    funext ω
    simp [Y, faceOptionArray]
  have hinj : Function.Injective fun l : J → ℕ => optionExtend J fun i => some (l i) := by
    intro l l' hll
    funext i
    have hi := congrFun hll i.1
    simpa [optionExtend] using hi
  have hYind : iIndepFun (fun l : J → ℕ => Y fun i => some (l i)) P := by
    have h := (hη.precomp hinj).comp (fun _ => (Sum.inl : S → S ⊕ E)) fun _ => measurable_inl
    have heq : (fun l : J → ℕ => Y fun i => some (l i)) = fun l : J → ℕ =>
        Sum.inl ∘ fun ω => faceCodedArray f (fun h ↦ ξ h ω) (optionExtend J fun i => some (l i)) :=
      funext hYfull
    rw [heq]
    exact h
  -- hence the shell σ-field is trivial
  have hshell := shellField_le_completionWithin_of_iCondIndepField
    (X := fun l : J → ℕ => Y fun i => some (l i)) (bot_le : (⊥ : MeasurableSpace Ω) ≤ m)
    (fun l => hY _) (iCondIndepField_bot_of_iIndep (fun l => (hY _).comap_le) hYind.iIndep)
  have hci := condIndepField_shellField_of_isSeparatelyExchangeableOnOption_fintype hY hYexch
  have hindep := indep_of_condIndepField_of_zero_one
    (iSup_le fun l => (hY _).comap_le) (shellField_le fun l => hY _)
    (iSup₂_le fun l _ => (hY l).comap_le) hci
    (fun hs => zero_or_one_of_measurableSet_completionWithin_bot (hshell _ hs))
  have hkext : optionExtend J (fun i : J => k i) = k :=
    optionExtend_restrict fun i hi => by simpa [J, presentCoords] using hi
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep ?_) ?_
  · refine iSup₂_le fun h hh => ?_
    have hnone : ∀ i, k i = none → h i = none := fun i hi => (hh.1 i).elim id fun h' => h'.trans hi
    have hhext : optionExtend J (fun i : J => h i) = h :=
      optionExtend_restrict fun i hi => hnone i (by simpa [J, presentCoords] using hi)
    have hex : ∃ i : J, h i = none := by
      by_contra hcon
      push Not at hcon
      refine hh.2 (funext fun i => ?_)
      by_cases hi : i ∈ J
      · exact (hh.1 i).resolve_left (hcon ⟨i, hi⟩)
      · have hki : k i = none := by simpa [J, presentCoords] using hi
        rw [hki, hnone i hki]
    refine le_iSup₂_of_le (fun i : J => h i) hex ?_
    have hYh : Y (fun i : J => h i) = Sum.inr ∘ ξ h := by
      funext ω
      simp only [Y, faceOptionArray, hex, ite_true, hhext, Function.comp_apply]
    rw [hYh]
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Sum.inr '' B, measurableSet_inr_image.mpr hB, by
      rw [Set.preimage_comp, Set.preimage_image_eq _ Sum.inr_injective]⟩
  · have hsome : ∀ i : J, (k i).isSome := fun i => by
      have hi := i.2
      simpa [J, presentCoords] using hi
    refine le_iSup_of_le (fun i : J => (k i).get (hsome i)) ?_
    rw [hYfull]
    simp only [Option.some_get, hkext]
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Sum.inl '' B, measurableSet_inl_image.mpr hB, by
      rw [Set.preimage_comp, Set.preimage_image_eq _ Sum.inl_injective]⟩

/-- A proper subindex has fewer present coordinates. -/
private lemma card_presentCoords_lt_of_isSubindex {ι T : Type*} [Fintype ι]
    {h k : ι → Option T} (hhk : IsSubindex h k) (hne : h ≠ k) :
    (presentCoords h).card < (presentCoords k).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩)
  · simp only [presentCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hhk i with h0 | h1
    · simp [h0] at hi
    · rwa [← h1]
  · refine hne (funext fun i => (hhk i).elim (fun h0 => ?_) id)
    have hi : i ∉ presentCoords k := by rw [← heq]; simp [presentCoords, h0]
    have hki : k i = none := by simpa [presentCoords] using hi
    rw [h0, hki]

/-- [kallenberg2021], Corollary 28.7 (i): let `ξ` be an array on `ℤ₊^d` with independent entries,
separately exchangeable under permutations on `ℕ`, and let `η_k = f (ξ̂_k)`. Then `η` has
independent entries iff, for every `k`, `η_k` is independent of the `ξ_h` with `h ⊂ k`, `h ≠ k`. In
that case, for every set `J` of coordinates, the sub-array `η^J` is independent of the entries of
`ξ` that are not in `ξ^J`. -/
theorem iIndepFun_faceCodedArray_iff_indep {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {d : ℕ}
    {ξ : (Fin d → Option ℕ) → Ω → E} (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hexch : IsSeparatelyExchangeableOnOption ξ P)
    {f : Finset (Fin d) → (Finset (Fin d) → E) → S} (hf : ∀ J, Measurable (f J)) :
    (iIndepFun (fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) P ↔
      ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) inferInstance)
        (⨆ (h : Fin d → Option ℕ) (_ : IsSubindex h k ∧ h ≠ k),
          MeasurableSpace.comap (ξ h) inferInstance) P) ∧
      (iIndepFun (fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) P →
        ∀ J : Finset (Fin d),
          Indep (⨆ (k : Fin d → Option ℕ) (_ : presentCoords k = J),
              MeasurableSpace.comap (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) inferInstance)
            (⨆ (k : Fin d → Option ℕ) (_ : presentCoords k ≠ J),
              MeasurableSpace.comap (ξ k) inferInstance) P) := by
  classical
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let D : (Fin d → Option ℕ) → Finset (Fin d → Option ℕ) := fun k => (subindexFinset k).erase k
  have hD : ∀ k h, h ∈ D k ↔ IsSubindex h k ∧ h ≠ k := fun k h => by
    simp only [D, Finset.mem_erase, mem_subindexFinset, and_comm]
  have hmeas : ∀ k, Measurable[⨆ h ∈ insert k (D k), MeasurableSpace.comap (ξ h) inferInstance]
      (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) := by
    intro k
    unfold faceCodedArray
    refine (hf (presentCoords k)).comp ?_
    refine @Measurable.of_eval _ _ _ (_) _ _ fun A => ?_
    have hmem : (fun i => if i ∈ A then k i else none) ∈ insert k (D k) := by
      rw [Finset.mem_insert, hD]
      by_cases heq : (fun i => if i ∈ A then k i else none) = k
      · exact Or.inl heq
      · refine Or.inr ⟨fun i => ?_, heq⟩
        by_cases hi : i ∈ A <;> simp [hi]
    exact (comap_measurable _).mono (le_iSup₂_of_le _ hmem le_rfl) le_rfl
  have hpeel := fun hcond => indep_faceStructured_of_iIndepFun
    (η := fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k)
    (rank := fun k => (presentCoords k).card) (D := D) hξ hind
    (fun k h hh => card_presentCoords_lt_of_isSubindex ((hD k h).1 hh).1 ((hD k h).1 hh).2)
    hmeas hcond
  have hfield : ∀ k, (⨆ h ∈ D k, MeasurableSpace.comap (ξ h) inferInstance) =
      ⨆ (h : Fin d → Option ℕ) (_ : IsSubindex h k ∧ h ≠ k),
        MeasurableSpace.comap (ξ h) inferInstance := fun k => by
    simp only [hD]
  have hnec := indep_subindices_of_iIndepFun_faceCodedArray (P := P) hξ hexch hf
  refine ⟨⟨hnec, fun hcond => (hpeel fun k => ?_).2.2⟩, fun hη J => ?_⟩
  · rw [hfield]
    exact hcond k
  · refine (hpeel fun k => ?_).2.1 {k | presentCoords k = J} fun k hk l hl => ?_
    · rw [hfield]
      exact hnec hη k
    · exact congrArg Finset.card (Eq.trans hk (Eq.symm hl))

end Kallenberg.Internal.Exchangeability
