/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ArrayShift
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus

/-! # Auxiliary results: restriction from the integers to the integers ≥ 0, for independent entries

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ConditionalCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.Conditioning Kallenberg.Internal.Markov

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Restriction and the shift of the negative integers -/

private lemma map_shiftBelow_of_nonneg {d : ℕ∞} (n : ℕ) (J : SetIndex ℤ d) (hJ : ∀ j ∈ J.1, 0 ≤ j) :
    J.map (shiftBelow 0 n).toEmbedding = J :=
  SetIndex.map_eq_self fun j hj ↦ shiftBelow_of_le n (hJ j hj)

/-- A set of integers with an element in `[-n, -1]` is not in the range of the shift by `n`. -/
private lemma notMem_range_map_shiftBelow {d : ℕ∞} (n : ℕ) {J : SetIndex ℤ d}
    {j : ℤ} (hj : j ∈ J.1) (hj1 : -(n : ℤ) ≤ j) (hj2 : j ≤ -1) :
    J ∉ Set.range (fun K : SetIndex ℤ d => K.map (shiftBelow 0 n).toEmbedding) := by
  rintro ⟨K, rfl⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hj
  change -(n : ℤ) ≤ shiftBelow 0 n k at hj1
  change shiftBelow 0 n k ≤ -1 at hj2
  rcases lt_or_ge k 0 with hk | hk
  · rw [shiftBelow_of_lt n hk] at hj1
    omega
  · rw [shiftBelow_of_le n hk] at hj2
    omega

/-- Step for [kallenberg2021], Lemma 28.5: the restriction of `X` to the sets of integers `≥ 0` is
conditionally independent of the whole array `ξ`, given the array `ξ` shifted by `shiftBelow 0 n`.
-/
private lemma condIndepField_restrict_nonneg_shiftBelow {S E : Type*} [MeasurableSpace S]
    [MeasurableSpace E] {d : ℕ∞} {X : SetIndex ℤ d → Ω → S} {ξ : SetIndex ℤ d → Ω → E}
    (hX : ∀ J, Measurable (X J)) (hξ : ∀ J, Measurable (ξ J))
    (hXξ : IsContractableOnSets (fun J ω ↦ (X J ω, ξ J ω)) P) (n : ℕ) :
    CondIndepField
      (⨆ J : SetIndex ℤ d,
        MeasurableSpace.comap (ξ (J.map (shiftBelow 0 n).toEmbedding)) inferInstance)
      (⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j),
        MeasurableSpace.comap (X J) inferInstance)
      (⨆ J : SetIndex ℤ d, MeasurableSpace.comap (ξ J) inferInstance) P := by
  let q : ℤ ↪o ℤ := shiftBelow 0 n
  let Psub : SetIndex ℤ d → Prop := fun J => ∀ j ∈ J.1, 0 ≤ j
  let X' : Ω → (Subtype Psub → S) := fun ω J => X J.1 ω
  let η : Ω → (SetIndex ℤ d → E) := fun ω K => ξ (K.map q.toEmbedding) ω
  let ζ : Ω → (SetIndex ℤ d → E) := fun ω K => ξ K ω
  have hX' : Measurable X' := by
    rw [measurable_pi_iff]
    intro J
    exact hX J.1
  have hη : Measurable η := by
    rw [measurable_pi_iff]
    intro K
    exact hξ (K.map q.toEmbedding)
  have hζ : Measurable ζ := by
    rw [measurable_pi_iff]
    intro K
    exact hξ K
  have hmeas_q : ∀ q' : ℤ ↪o ℤ,
      AEMeasurable (fun ω (J : SetIndex ℤ d) =>
        (X (J.map q'.toEmbedding) ω, ξ (J.map q'.toEmbedding) ω)) P := by
    intro q'
    exact (measurable_pi_iff.mpr fun (J : SetIndex ℤ d) =>
      (hX (J.map q'.toEmbedding)).prodMk (hξ (J.map q'.toEmbedding))).aemeasurable
  have hdistY : IdentDistrib
      (fun ω (J : SetIndex ℤ d) =>
        (X (J.map q.toEmbedding) ω, ξ (J.map q.toEmbedding) ω))
      (fun ω (J : SetIndex ℤ d) =>
        (X (J.map (OrderEmbedding.id ℤ).toEmbedding) ω,
          ξ (J.map (OrderEmbedding.id ℤ).toEmbedding) ω)) P P :=
    identDistrib_map_of_isContractableOnSets hXξ q (OrderEmbedding.id ℤ)
      (hmeas_q q) (hmeas_q (OrderEmbedding.id ℤ))
  let u : (SetIndex ℤ d → S × E) → (Subtype Psub → S) × (SetIndex ℤ d → E) :=
    fun z => (fun J => (z J.1).1, fun K => (z K).2)
  have hu_fst : Measurable (fun z : SetIndex ℤ d → S × E =>
      fun J : Subtype Psub => (z J.1).1) := by
    rw [measurable_pi_iff]
    intro J
    exact measurable_fst.comp (measurable_pi_apply J.1)
  have hu_snd : Measurable (fun z : SetIndex ℤ d → S × E =>
      fun K : SetIndex ℤ d => (z K).2) := by
    rw [measurable_pi_iff]
    intro K
    exact measurable_snd.comp (measurable_pi_apply K)
  have hu : Measurable u := hu_fst.prodMk hu_snd
  have hleft : (u ∘ fun ω (J : SetIndex ℤ d) =>
      (X (J.map q.toEmbedding) ω, ξ (J.map q.toEmbedding) ω)) =
      fun ω => (X' ω, η ω) := by
    funext ω
    apply Prod.ext
    · funext J
      simp only [Function.comp_apply, u, X']
      rw [map_shiftBelow_of_nonneg n J.1 J.2]
    · funext K
      rfl
  have hright : (u ∘ fun ω (J : SetIndex ℤ d) =>
      (X (J.map (OrderEmbedding.id ℤ).toEmbedding) ω,
        ξ (J.map (OrderEmbedding.id ℤ).toEmbedding) ω)) =
      fun ω => (X' ω, ζ ω) := by
    have hid (J : SetIndex ℤ d) : J.map (OrderEmbedding.id ℤ).toEmbedding = J := SetIndex.map_refl J
    funext ω
    apply Prod.ext
    · funext J
      simp only [Function.comp_apply, u, X']
      rw [hid]
    · funext K
      simp only [Function.comp_apply, u, ζ]
      rw [hid]
  have hdist : IdentDistrib (fun ω => (X' ω, η ω)) (fun ω => (X' ω, ζ ω)) P P := by
    have h := hdistY.comp hu
    rw [hleft, hright] at h
    exact h
  have hη_comap : MeasurableSpace.comap η inferInstance =
      ⨆ K : SetIndex ℤ d,
        MeasurableSpace.comap (ξ (K.map q.toEmbedding)) inferInstance := by
    simpa [η, q] using MeasurableSpace.comap_process_pi
      (fun K : SetIndex ℤ d => fun ω => ξ (K.map q.toEmbedding) ω)
  have hζ_comap : MeasurableSpace.comap ζ inferInstance =
      ⨆ K : SetIndex ℤ d, MeasurableSpace.comap (ξ K) inferInstance := by
    simpa [ζ] using MeasurableSpace.comap_process_pi (fun K : SetIndex ℤ d => fun ω => ξ K ω)
  have hX'_comap : MeasurableSpace.comap X' inferInstance =
      ⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j),
        MeasurableSpace.comap (X J) inferInstance := by
    simpa [X', Psub] using comap_pi_subtype_eq_iSup
      (fun J : SetIndex ℤ d => fun ω => X J ω) (fun J : SetIndex ℤ d => ∀ j ∈ J.1, 0 ≤ j)
  have hle_comap : MeasurableSpace.comap η inferInstance ≤
      MeasurableSpace.comap ζ inferInstance := by
    rw [hη_comap, hζ_comap]
    refine iSup_le fun K => ?_
    exact le_iSup (fun L : SetIndex ℤ d => MeasurableSpace.comap (ξ L) inferInstance)
      (K.map q.toEmbedding)
  have h := condIndepField_of_identDistrib_of_comap_le hX' hη hζ hdist hle_comap
  rw [hη_comap, hζ_comap, hX'_comap] at h
  exact h

/-- [kallenberg2021], Lemma 28.5: let `(X, ξ)` be a contractable array on `ℤ̃^d`, where `ξ` has
independent entries. Then the restriction of `X` to the sets of integers `≥ 0` is conditionally
independent of the whole array `ξ`, given the restriction of `ξ` to these sets. The book's
`ℕ = {1, 2, …}` inside `ℤ` is here `{0, 1, …}`. -/
theorem condIndepField_restrict_nonneg_of_isContractableOnSets {S E : Type*} [MeasurableSpace S]
    [MeasurableSpace E] {d : ℕ∞}
    {X : SetIndex ℤ d → Ω → S} {ξ : SetIndex ℤ d → Ω → E} (hX : ∀ J, Measurable (X J))
    (hξ : ∀ J, Measurable (ξ J))
    (hXξ : IsContractableOnSets (fun J ω ↦ (X J ω, ξ J ω)) P) (hind : iIndepFun ξ P) :
    CondIndepField (⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (ξ J) inferInstance)
      (⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (X J) inferInstance)
      (⨆ J : SetIndex ℤ d, MeasurableSpace.comap (ξ J) inferInstance) P := by
  classical
  set 𝓖 : MeasurableSpace Ω :=
    ⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (ξ J) inferInstance with h𝓖
  set 𝓧 : MeasurableSpace Ω :=
    ⨆ (J : SetIndex ℤ d) (_ : ∀ j ∈ J.1, 0 ≤ j), MeasurableSpace.comap (X J) inferInstance with h𝓧
  set 𝓖all : MeasurableSpace Ω :=
    ⨆ J : SetIndex ℤ d, MeasurableSpace.comap (ξ J) inferInstance with h𝓖all
  have h𝓖_le : 𝓖 ≤ m := by
    rw [h𝓖]
    exact iSup₂_le fun J _ => (hξ J).comap_le
  have h𝓧_le : 𝓧 ≤ m := by
    rw [h𝓧]
    exact iSup₂_le fun J _ => (hX J).comap_le
  suffices hbi : CondIndepField 𝓖 𝓧
      (⨆ i ∈ (Set.univ : Set (SetIndex ℤ d)), MeasurableSpace.comap (ξ i) inferInstance) P from by
    simpa [h𝓖all] using hbi
  refine condIndepField_biSup_of_finset (m := m) (P := P) (𝓖 := 𝓖) (𝓕 := 𝓧)
    (𝓐 := fun J : SetIndex ℤ d => MeasurableSpace.comap (ξ J) inferInstance)
    (I := Set.univ) h𝓖_le h𝓧_le (fun J => (hξ J).comap_le) ?_ ?_
  · rw [h𝓖]
    refine iSup₂_le fun J _ => ?_
    exact le_iSup_of_le J (le_iSup_of_le (Set.mem_univ J) le_rfl)
  · intro s _
    let n : ℕ := s.sup (fun J : SetIndex ℤ d => J.1.sup (fun j : ℤ => j.natAbs))
    have hbound : ∀ J ∈ s, ∀ j ∈ J.1, -(n : ℤ) ≤ j := by
      intro J hJ j hj
      have h1 : j.natAbs ≤ J.1.sup (fun j : ℤ => j.natAbs) := Finset.le_sup hj
      have h2 : J.1.sup (fun j : ℤ => j.natAbs) ≤ n :=
        Finset.le_sup (f := fun J : SetIndex ℤ d => J.1.sup (fun j : ℤ => j.natAbs)) hJ
      have h3 : (j.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_trans h1 h2
      have h4 : -(j.natAbs : ℤ) ≤ j := by omega
      omega
    let p : ℤ ↪o ℤ := shiftBelow 0 n
    let 𝓖n : MeasurableSpace Ω :=
      ⨆ J : SetIndex ℤ d, MeasurableSpace.comap (ξ (J.map p.toEmbedding)) inferInstance
    let 𝓝 : MeasurableSpace Ω :=
      ⨆ (J : SetIndex ℤ d) (_ : J ∈ s) (_ : ¬ ∀ j ∈ J.1, 0 ≤ j),
        MeasurableSpace.comap (ξ J) inferInstance
    have h𝓖n_le : 𝓖n ≤ m := by
      exact iSup_le fun J => (hξ (J.map p.toEmbedding)).comap_le
    have h𝓝_le : 𝓝 ≤ m := by
      exact iSup_le fun J => iSup_le fun _ => iSup_le fun _ => (hξ J).comap_le
    have h𝓝_le_all : 𝓝 ≤ 𝓖all := by
      rw [h𝓖all]
      refine iSup_le fun J => iSup_le fun hJ => iSup_le fun hJneg => ?_
      exact le_iSup (fun K : SetIndex ℤ d => MeasurableSpace.comap (ξ K) inferInstance) J
    have h𝓖_le_n : 𝓖 ≤ 𝓖n := by
      rw [h𝓖]
      refine iSup₂_le fun J hJ => ?_
      have hmap : J.map p.toEmbedding = J := by
        simpa [p] using map_shiftBelow_of_nonneg n J hJ
      rw [← hmap]
      exact le_iSup (fun K : SetIndex ℤ d =>
        MeasurableSpace.comap (ξ (K.map p.toEmbedding)) inferInstance) J
    have h1 : CondIndepField 𝓖n 𝓧 𝓖all P := by
      have hstep := condIndepField_restrict_nonneg_shiftBelow hX hξ hXξ n
      simpa [𝓖n, 𝓧, 𝓖all, p] using hstep
    have h1N : CondIndepField 𝓖n 𝓧 𝓝 P :=
      condIndepField_mono le_rfl h𝓝_le_all h1
    have hind_ind : iIndep (fun J : SetIndex ℤ d =>
        MeasurableSpace.comap (ξ J) inferInstance) P :=
      (iIndepFun_iff_iIndep (fun _ : SetIndex ℤ d => (inferInstance : MeasurableSpace E)) ξ P).mp hind
    let S : Set (SetIndex ℤ d) := {J | J ∈ s ∧ ¬ ∀ j ∈ J.1, 0 ≤ j}
    let T : Set (SetIndex ℤ d) := Set.range (fun K : SetIndex ℤ d => K.map p.toEmbedding)
    have hST : Disjoint S T := by
      rw [Set.disjoint_left]
      intro J hJS hJT
      rcases hJT with ⟨K, rfl⟩
      have hJneg : ¬ ∀ j ∈ (K.map p.toEmbedding).1, 0 ≤ j := hJS.2
      push Not at hJneg
      rcases hJneg with ⟨j, hjmem, hjneg⟩
      have hjle : j ≤ -1 := by omega
      have hjge : -(n : ℤ) ≤ j := hbound (K.map p.toEmbedding) hJS.1 j hjmem
      exact notMem_range_map_shiftBelow n hjmem hjge hjle ⟨K, rfl⟩
    have hdisjIndep : Indep (⨆ J ∈ S, MeasurableSpace.comap (ξ J) inferInstance)
        (⨆ K ∈ T, MeasurableSpace.comap (ξ K) inferInstance) P :=
      indep_iSup_of_disjoint
        (m := fun J : SetIndex ℤ d => MeasurableSpace.comap (ξ J) inferInstance)
        (fun J => (hξ J).comap_le) hind_ind hST
    have hS_eq : (⨆ J ∈ S, MeasurableSpace.comap (ξ J) inferInstance) = 𝓝 := by
      simp only [S, 𝓝, Set.mem_ofPred_eq, iSup_and]
    have hT_eq : (⨆ K ∈ T, MeasurableSpace.comap (ξ K) inferInstance) = 𝓖n := by
      simp only [T, 𝓖n]
      exact iSup_range
    have hIndep_N_Gn : Indep 𝓝 𝓖n P := by
      rw [← hS_eq, ← hT_eq]
      exact hdisjIndep
    have hIndep_N_GnX : Indep 𝓝 (𝓖n ⊔ 𝓧) P :=
      indep_sup_of_condIndepField h𝓧_le h𝓖n_le h𝓝_le h1N hIndep_N_Gn
    have hIndep_N_GX : Indep 𝓝 (𝓖 ⊔ 𝓧) P :=
      indep_of_indep_of_le_right hIndep_N_GnX (sup_le_sup_right h𝓖_le_n 𝓧)
    have hcond_N : CondIndepField 𝓖 𝓧 𝓝 P :=
      condIndepField_of_indep_sup h𝓧_le h𝓖_le h𝓝_le hIndep_N_GX
    have hcond_N_sup : CondIndepField 𝓖 𝓧 (𝓖 ⊔ 𝓝) P :=
      (condIndepField_iff_sup_right h𝓧_le h𝓖_le h𝓝_le).mp hcond_N
    have hle_s : (⨆ J ∈ s, MeasurableSpace.comap (ξ J) inferInstance) ≤ 𝓖 ⊔ 𝓝 := by
      refine iSup₂_le fun J hJ => ?_
      by_cases hJnonneg : ∀ j ∈ J.1, 0 ≤ j
      · have hle : MeasurableSpace.comap (ξ J) inferInstance ≤ 𝓖 := by
          rw [h𝓖]
          exact le_iSup_of_le J (le_iSup_of_le hJnonneg le_rfl)
        exact hle.trans le_sup_left
      · have hle : MeasurableSpace.comap (ξ J) inferInstance ≤ 𝓝 := by
          show MeasurableSpace.comap (ξ J) inferInstance ≤
            ⨆ (J : SetIndex ℤ d) (_ : J ∈ s) (_ : ¬ ∀ j ∈ J.1, 0 ≤ j),
              MeasurableSpace.comap (ξ J) inferInstance
          exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le hJnonneg le_rfl))
        exact hle.trans le_sup_right
    exact condIndepField_mono le_rfl hle_s hcond_N_sup

end Kallenberg.Internal.Exchangeability
