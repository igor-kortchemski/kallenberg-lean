/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.CodedArrayShellIndependence
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.RotatableUniformFamilies
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Logic.Equiv.List

/-! # Auxiliary results: Arrays measurable for their shell σ-field

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DissociatedArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section GeneralLemmas
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private theorem iIndep_option_elim_of_iIndep {ι : Type*} {G : MeasurableSpace Ω} {N : ι → MeasurableSpace Ω}
    (hind : Indep G (⨆ i, N i) P) (hiN : iIndep N P) :
    iIndep (fun o : Option ι => o.elim G N) P := by
  classical
  rw [iIndep_iff_iIndepSets, iIndepSets_iff]
  intro s f hf
  by_cases hs : none ∈ s
  · let s' : Finset (Option ι) := s.erase none
    have hnone_not : none ∉ s' := Finset.notMem_erase none s
    have hs_eq : s = insert none s' := (Finset.insert_erase hs).symm
    let T : Finset ι := s'.preimage (fun i => some i) (Option.some_injective ι).injOn
    have hTmem : ∀ i, i ∈ T ↔ some i ∈ s' := fun i => Finset.mem_preimage
    have hB : MeasurableSet[⨆ i, N i] (⋂ o ∈ s', f o) := by
      refine Finset.measurableSet_biInter s' fun o ho => ?_
      cases o with
      | none => exact absurd ho hnone_not
      | some i => exact le_iSup (fun i => N i) i (f (some i)) (hf (some i) (Finset.mem_of_mem_erase ho))
    have h_s' : P (⋂ o ∈ s', f o) = ∏ o ∈ s', P (f o) := by
      have h1 := hiN.meas_biInter (S := T) (s := fun i => f (some i)) (fun i hi => hf (some i) (Finset.mem_of_mem_erase ((hTmem i).1 hi)))
      have hset : ⋂ i ∈ T, f (some i) = ⋂ o ∈ s', f o := by
        ext ω
        simp only [Set.mem_iInter]
        constructor
        · intro h o ho
          cases o with
          | none => exact absurd ho hnone_not
          | some i => exact h i ((hTmem i).2 ho)
        · intro h i hi
          exact h (some i) ((hTmem i).1 hi)
      have hprod : ∏ i ∈ T, P (f (some i)) = ∏ o ∈ s', P (f o) := by
        have himg : T.image (fun i : ι => (some i : Option ι)) = s' := by
          ext o
          constructor
          · intro ho
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
            exact (hTmem i).1 hi
          · intro ho
            cases o with
            | none => exact absurd ho hnone_not
            | some i => exact Finset.mem_image.mpr ⟨i, (hTmem i).2 ho, rfl⟩
        rw [← himg, Finset.prod_image (Option.some_injective ι).injOn]
      rw [← hset, h1, hprod]
    have h_inter : ⋂ o ∈ s, f o = f none ∩ ⋂ o ∈ s', f o := by
      rw [hs_eq, Finset.set_biInter_insert]
    have h_prod : ∏ o ∈ s, P (f o) = P (f none) * ∏ o ∈ s', P (f o) := by
      rw [hs_eq, Finset.prod_insert (Finset.notMem_erase none s)]
    rw [h_inter, h_prod]
    rw [(Indep_iff G (⨆ i, N i) P).1 hind (f none) (⋂ o ∈ s', f o) (hf none hs) hB, h_s']
  · let T : Finset ι := s.preimage (fun i => some i) (Option.some_injective ι).injOn
    have hTmem : ∀ i, i ∈ T ↔ some i ∈ s := fun i => Finset.mem_preimage
    have h_s : P (⋂ o ∈ s, f o) = ∏ o ∈ s, P (f o) := by
      have h1 := hiN.meas_biInter (S := T) (s := fun i => f (some i)) (fun i hi => hf (some i) ((hTmem i).1 hi))
      have hset : ⋂ i ∈ T, f (some i) = ⋂ o ∈ s, f o := by
        ext ω
        simp only [Set.mem_iInter]
        constructor
        · intro h o ho
          cases o with
          | none => exact absurd ho hs
          | some i => exact h i ((hTmem i).2 ho)
        · intro h i hi
          exact h (some i) ((hTmem i).1 hi)
      have hprod : ∏ i ∈ T, P (f (some i)) = ∏ o ∈ s, P (f o) := by
        have himg : T.image (fun i : ι => (some i : Option ι)) = s := by
          ext o
          constructor
          · intro ho
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
            exact (hTmem i).1 hi
          · intro ho
            cases o with
            | none => exact absurd ho hs
            | some i => exact Finset.mem_image.mpr ⟨i, (hTmem i).2 ho, rfl⟩
        rw [← himg, Finset.prod_image (Option.some_injective ι).injOn]
      rw [← hset, h1, hprod]
    exact h_s

private theorem condExp_ae_eq_zero_of_le_completionWithin [IsFiniteMeasure P] {𝓖 𝓕 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m)
    (hle : 𝓕 ≤ P.completionWithin 𝓖 h𝓖) {V : Ω → ℝ} (hV : Integrable V P)
    (hcond : P[V | 𝓖] =ᵐ[P] 0) : P[V | 𝓕] =ᵐ[P] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓕 hV (fun _ _ _ => integrable_zero _ _ _) (fun A hA _ => ?_)
    aestronglyMeasurable_zero).symm
  rw [show (∫ x in A, (0 : Ω → ℝ) x ∂P) = 0 from by
    simp only [Pi.zero_apply]
    exact integral_zero Ω ℝ]
  obtain ⟨B, hB, hAB⟩ := hle A hA
  rw [setIntegral_congr_set hAB, ← setIntegral_condExp h𝓖 hV hB]
  have hzero : ∫ x in B, (0 : Ω → ℝ) x ∂P = 0 := by
    simp only [Pi.zero_apply]
    exact integral_zero Ω ℝ
  exact hzero.symm.trans (setIntegral_congr_ae (h𝓖 B hB) (hcond.mono fun x hx _ => hx)).symm

private lemma ae_eq_of_condExp_indicator_eq_indicator [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    {D C : Set Ω} (hD : MeasurableSet[m] D) (hC : MeasurableSet[𝓖] C)
    (hcond : P⟦D | 𝓖⟧ =ᵐ[P] C.indicator (1 : Ω → ℝ)) : D =ᵐ[P] C := by
  have hC_m : MeasurableSet[m] C := h𝓖 C hC
  have hintD : Integrable (D.indicator (1 : Ω → ℝ)) P :=
    Kallenberg.Internal.Conditioning.integrable_indicator_one hD
  have hset_eq : ∀ E : Set Ω, MeasurableSet[𝓖] E →
      (P (D ∩ E)).toReal = (P (E ∩ C)).toReal := by
    intro E hE
    have hE_m : MeasurableSet[m] E := h𝓖 E hE
    have h1 : ∫ ω in E, (D.indicator (1 : Ω → ℝ)) ω ∂P = (P (D ∩ E)).toReal := by
      rw [setIntegral_indicator hD]
      simp only [Pi.one_apply]
      rw [setIntegral_const]
      simp [Measure.real, Set.inter_comm]
    have h2 : ∫ ω in E, (P⟦D | 𝓖⟧) ω ∂P = (P (E ∩ C)).toReal := by
      calc ∫ ω in E, (P⟦D | 𝓖⟧) ω ∂P
          = ∫ ω in E, C.indicator (1 : Ω → ℝ) ω ∂P :=
            setIntegral_congr_ae hE_m (hcond.mono fun ω hω _ => hω)
        _ = (P (E ∩ C)).toReal := by
            rw [setIntegral_indicator hC_m]
            simp only [Pi.one_apply]
            rw [setIntegral_const]
            simp [Measure.real]
    have h3 : ∫ ω in E, (P⟦D | 𝓖⟧) ω ∂P = ∫ ω in E, (D.indicator (1 : Ω → ℝ)) ω ∂P :=
      setIntegral_condExp h𝓖 hintD hE
    rw [h1] at h3
    exact h3.symm.trans h2
  have hDC : P (D ∩ C) = P C := by
    have h := hset_eq C hC
    simp only [Set.inter_self] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).1 h
  have hDcC : P (D ∩ Cᶜ) = 0 := by
    have h := hset_eq Cᶜ hC.compl
    have hright : (P (Cᶜ ∩ C)).toReal = 0 := by
      have hempty : Cᶜ ∩ C = (∅ : Set Ω) := by ext x; simp
      rw [hempty, measure_empty, ENNReal.toReal_zero]
    rw [hright] at h
    rw [ENNReal.toReal_eq_zero_iff] at h
    rcases h with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top P _)
  rw [ae_eq_set]
  constructor
  · have hDdiff : D \ C = D ∩ Cᶜ := by ext x; simp
    rw [hDdiff]
    exact hDcC
  · have hCD : P (C ∩ D) = P C := by rw [Set.inter_comm]; exact hDC
    have hnull : @NullMeasurableSet Ω m (C ∩ D) P := (hC_m.inter hD).nullMeasurableSet
    have h := measure_sdiff (s₁ := C) (s₂ := C ∩ D) Set.inter_subset_left hnull (measure_ne_top P (C ∩ D))
    have hset : C \ (C ∩ D) = C \ D := by ext x; simp
    rw [hset, hCD, tsub_self] at h
    exact h

end GeneralLemmas

/-- The σ-field of an array on `ℕ²` indexed by a pair. -/
@[instance_reducible]
private def arraySigma {Ω S : Type*} [MeasurableSpace S] (X : ℕ → ℕ → Ω → S) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) inferInstance

section Fiberwise
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]
  {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

private theorem ae_integral_indicator_mul_eq_zero
    (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    (hind : IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) P)
    (i j : ℕ) {B : Set S} (hB : MeasurableSet B) {h : I → ℝ} (hh_meas : Measurable h)
    (hh_bound : ∀ z, ‖h z‖ ≤ 1) (hh_int : ∫ z, h z ∂(volume : Measure I) = 0) :
    ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
      ∫ z, (B.indicator (1 : S → ℝ)) (f (p.1, p.2.1, p.2.2, z)) * h z ∂(volume : Measure I) = 0 := by
  classical
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let U : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I :=
    fun o => o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ => ζ t.1 t.2))
  have hU : IsUniformFamily U P := hX.isUniformFamily
  -- Step 1: W = (X, ζ) with coding g
  let g : I × I × I × I → S × I := fun p => (f p, p.2.2.2)
  let W : ℕ → ℕ → Ω → S × I := fun i j ω => (X i j ω, ζ i j ω)
  have hg_meas : Measurable g := hX.measurable.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hW : IsSeparateCoding W g α ξ η ζ P :=
    { measurable := hg_meas
      isUniformFamily := hX.isUniformFamily
      ae_eq := fun i j => (hX.ae_eq i j).mono fun ω h => by simp [W, g, h] }
  have hWm : ∀ i j, Measurable (W i j) := fun i j =>
    (hXm i j).prodMk (hU.measurable (some (.inr (.inr (i, j)))))
  -- Step 2: shell W ≤ completion of σ(X)
  have hG_eq : arraySigma X = ⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance :=
    MeasurableSpace.comap_process_pi (fun t : ℕ × ℕ => X t.1 t.2)
  have hG : arraySigma X ≤ m := by
    rw [hG_eq]
    exact iSup_le fun t => (hXm t.1 t.2).comap_le
  have hX_le_G : ∀ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance ≤ arraySigma X := by
    intro t
    rw [hG_eq]
    exact le_iSup (fun t : ℕ × ℕ => MeasurableSpace.comap (X t.1 t.2) inferInstance) t
  let N : ℕ × ℕ → MeasurableSpace Ω := fun t => MeasurableSpace.comap (ζ t.1 t.2) inferInstance
  have hN : ∀ t, N t ≤ m := fun t => (hU.measurable (some (.inr (.inr t)))).comap_le
  have hζ : IsUniformFamily (fun t : ℕ × ℕ => ζ t.1 t.2) P :=
    isUniformFamily_comp_of_injective hU (τ := fun t : ℕ × ℕ => some (.inr (.inr t)))
      fun a b hab => Sum.inr.inj (Sum.inr.inj (Option.some.inj hab))
  have hiN : iIndep N P := hζ.iIndepFun.iIndep
  have hindGZ : Indep (arraySigma X) (⨆ t, N t) P := by
    have h := (IndepFun_iff_Indep (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) => ζ t.1 t.2 ω) P).1 hind
    rw [MeasurableSpace.comap_process_pi (fun t : ℕ × ℕ => ζ t.1 t.2)] at h
    exact h
  have hM_ind : iIndep (fun o : Option (ℕ × ℕ) => o.elim (arraySigma X) N) P :=
    iIndep_option_elim_of_iIndep hindGZ hiN
  have hCI_sup : iCondIndepField (arraySigma X) (fun t => arraySigma X ⊔ N t) P :=
    iCondIndepField_sup_of_iIndep hG hN hM_ind
  have hindW : iCondIndepField (arraySigma X)
      (fun t : ℕ × ℕ => MeasurableSpace.comap (W t.1 t.2) inferInstance) P := by
    intro s A hA
    refine hCI_sup s A fun t ht => ?_
    have hle : MeasurableSpace.comap (W t.1 t.2) inferInstance ≤ arraySigma X ⊔ N t := by
      have hprod : W t.1 t.2 = fun ω => (X t.1 t.2 ω, ζ t.1 t.2 ω) := rfl
      rw [hprod]
      change MeasurableSpace.comap (fun ω => (X t.1 t.2 ω, ζ t.1 t.2 ω))
        (MeasurableSpace.prod (inferInstance : MeasurableSpace S) (inferInstance : MeasurableSpace I)) ≤
        arraySigma X ⊔ N t
      rw [MeasurableSpace.comap_prodMk]
      exact sup_le ((hX_le_G t).trans le_sup_left) le_sup_right
    exact hle (A t) (hA t ht)
  have hindW_fin : iCondIndepField (arraySigma X) (fun k : Fin 2 → ℕ =>
      MeasurableSpace.comap (finTwoArray W k) inferInstance) P :=
    iCondIndepField_comp_equiv (finTwoArrowEquiv ℕ) hindW
  have hSW_le_G : shellField (finTwoArray W) ≤ P.completionWithin (arraySigma X) hG :=
    shellField_le_completionWithin_of_iCondIndepField hG (fun k => hWm (k 0) (k 1)) hindW_fin
  have hSW_m : shellField (finTwoArray W) ≤ m := Kallenberg.shellField_le (fun k => hWm (k 0) (k 1))
  -- Step 3: setup V, F, Z, Wz
  let Z : Ω → I × I × I := fun ω => (α ω, ξ i ω, η j ω)
  let Wz : Ω → I := fun ω => ζ i j ω
  let F : (I × I × I) × I → ℝ := fun p =>
    (B.indicator (1 : S → ℝ)) (f (p.1.1, p.1.2.1, p.1.2.2, p.2)) * h p.2
  let V : Ω → ℝ := fun ω => F (Z ω, Wz ω)
  let V₀ : Ω → ℝ := fun ω => (B.indicator (1 : S → ℝ)) (X i j ω) * h (ζ i j ω)
  have hZ : Measurable Z :=
    (hU.measurable none).prodMk ((hU.measurable (some (.inl i))).prodMk (hU.measurable (some (.inr (.inl j)))))
  have hWz : Measurable Wz := hU.measurable (some (.inr (.inr (i, j))))
  have hF_meas : Measurable F := by
    have hm1 : Measurable (fun p : (I × I × I) × I => p.1.1) := measurable_fst.comp measurable_fst
    have hm2 : Measurable (fun p : (I × I × I) × I => p.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hm3 : Measurable (fun p : (I × I × I) × I => p.1.2.2) := measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hm4 : Measurable (fun p : (I × I × I) × I => p.2) := measurable_snd
    have hfmeas : Measurable (fun p : (I × I × I) × I => f (p.1.1, p.1.2.1, p.1.2.2, p.2)) :=
      hX.measurable.comp (hm1.prodMk (hm2.prodMk (hm3.prodMk hm4)))
    exact ((Measurable.indicator measurable_const hB).comp hfmeas).mul (hh_meas.comp measurable_snd)
  have hF_bound : ∀ p, ‖F p‖ ≤ 1 := by
    intro p
    simp only [F, Real.norm_eq_abs, abs_mul]
    have h1 : |(B.indicator (1 : S → ℝ)) (f (p.1.1, p.1.2.1, p.1.2.2, p.2))| ≤ 1 := by
      by_cases hp : f (p.1.1, p.1.2.1, p.1.2.2, p.2) ∈ B <;> simp [Set.indicator_of_mem, hp]
    have h2 : |h p.2| ≤ 1 := by simpa [Real.norm_eq_abs] using hh_bound p.2
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hV_ae : V =ᵐ[P] V₀ := by
    filter_upwards [hX.ae_eq i j] with ω hω
    simp only [V, V₀, F, Z, Wz, hω]
  have hV0_int : Integrable V₀ P := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω => ?_)
    · have hXij_m : Measurable (X i j) := hXm i j
      have hζij_m : Measurable (ζ i j) := hWz
      exact ((Measurable.indicator measurable_const hB).comp hXij_m |>.mul (hh_meas.comp hζij_m)).aestronglyMeasurable
    · simp only [V₀, Real.norm_eq_abs, abs_mul]
      have h1 : |(B.indicator (1 : S → ℝ)) (X i j ω)| ≤ 1 := by
        by_cases hp : X i j ω ∈ B <;> simp [Set.indicator_of_mem, hp]
      have h2 : |h (ζ i j ω)| ≤ 1 := by simpa [Real.norm_eq_abs] using hh_bound (ζ i j ω)
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hV_int : Integrable V P := hV0_int.congr hV_ae.symm
  -- Step 4: P[V | G] = 0
  have hXij_G : Measurable[arraySigma X] (X i j) := (comap_measurable (X i j)).mono (hX_le_G (i, j)) le_rfl
  have hgX_sm : StronglyMeasurable[arraySigma X] (fun ω => (B.indicator (1 : S → ℝ)) (X i j ω)) :=
    ((Measurable.indicator measurable_const hB).comp hXij_G).stronglyMeasurable
  have hgζ_meas : Measurable (fun ω => h (ζ i j ω)) := hh_meas.comp hWz
  have hgζ_sm : StronglyMeasurable[N (i, j)] (fun ω => h (ζ i j ω)) :=
    (hh_meas.comp (comap_measurable (ζ i j))).stronglyMeasurable
  have hgζ_int : Integrable (fun ω => h (ζ i j ω)) P :=
    Integrable.of_bound hgζ_meas.aestronglyMeasurable 1 (.of_forall fun ω => hh_bound _)
  have hindNG : Indep (N (i, j)) (arraySigma X) P :=
    (indep_of_indep_of_le_right hindGZ (le_iSup (fun t : ℕ × ℕ => N t) (i, j))).symm
  have hcondζ : P[fun ω => h (ζ i j ω) | arraySigma X] =ᵐ[P] fun _ => (0 : ℝ) := by
    have hce := condExp_indep_eq (m₁ := N (i, j)) (m₂ := arraySigma X) (m := m) (μ := P)
      (le_trans (le_iSup (fun t : ℕ × ℕ => N t) (i, j)) (iSup_le hN)) hG hgζ_sm hindNG
    refine hce.trans ?_
    filter_upwards with _
    have hlaw := (hζ.hasLaw (i, j)).integral_comp hh_meas.aestronglyMeasurable
    have hlaw' : ∫ x, h (ζ i j x) ∂P = ∫ z, h z ∂(volume : Measure I) := by
      simpa [Function.comp_def] using hlaw
    rw [hlaw', hh_int]
  have hcondG0 : P[V₀ | arraySigma X] =ᵐ[P] 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := arraySigma X) hgX_sm
      (by exact hV0_int) hgζ_int
    have h2 : (fun ω => (B.indicator (1 : S → ℝ)) (X i j ω) * (P[fun ω => h (ζ i j ω) | arraySigma X]) ω)
        =ᵐ[P] 0 := by
      filter_upwards [hcondζ] with ω hω
      simp [hω]
    exact h1.trans h2
  have hcondG : P[V | arraySigma X] =ᵐ[P] 0 :=
    (condExp_congr_ae hV_ae).trans hcondG0
  -- Step 5: P[V | shell W] = 0 and P[V | R ⊔ shell W] = 0
  have hV0_sm_W : StronglyMeasurable[⨆ t : ℕ × ℕ, MeasurableSpace.comap (W t.1 t.2) inferInstance] V₀ := by
    let Wsig : MeasurableSpace Ω := ⨆ t : ℕ × ℕ, MeasurableSpace.comap (W t.1 t.2) inferInstance
    have hWij_le : MeasurableSpace.comap (W i j) inferInstance ≤ Wsig :=
      le_iSup (fun t : ℕ × ℕ => MeasurableSpace.comap (W t.1 t.2) inferInstance) (i, j)
    have hWij_meas : Measurable[MeasurableSpace.comap (W i j) inferInstance] (W i j) := comap_measurable (W i j)
    have hX_W : Measurable[Wsig] (X i j) :=
      ((measurable_fst.comp hWij_meas).mono hWij_le le_rfl)
    have hζ_W : Measurable[Wsig] (ζ i j) :=
      ((measurable_snd.comp hWij_meas).mono hWij_le le_rfl)
    have hV0_meas : Measurable[Wsig] V₀ :=
      ((Measurable.indicator measurable_const hB).comp hX_W).mul (hh_meas.comp hζ_W)
    exact hV0_meas.stronglyMeasurable
  have hcondSW : P[V₀ | shellField (finTwoArray W)] =ᵐ[P] 0 :=
    condExp_ae_eq_zero_of_le_completionWithin hG hSW_m hSW_le_G hV0_int hcondG0
  have hV0_sm_W' : StronglyMeasurable[⨆ t : ℕ × ℕ, MeasurableSpace.comap (W t.1 t.2) inferInstance] V₀ := hV0_sm_W
  have hCI_W : CondIndepField (shellField (finTwoArray W)) (rowColumnField α ξ η)
      (⨆ t : ℕ × ℕ, MeasurableSpace.comap (W t.1 t.2) inferInstance) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_comm.1 (condIndepField_shellField_rowColumnField hWm hW))
  have hsup_le_m : rowColumnField α ξ η ⊔ shellField (finTwoArray W) ≤ m :=
    sup_le (Kallenberg.rowColumnField_le hX) hSW_m
  have hcond_sup : P[V₀ | rowColumnField α ξ η ⊔ shellField (finTwoArray W)] =ᵐ[P] 0 := by
    have h1 := condExp_sup_ae_eq_of_condIndepField (𝓖 := shellField (finTwoArray W)) (𝓕 := rowColumnField α ξ η)
      (𝓗 := ⨆ t : ℕ × ℕ, MeasurableSpace.comap (W t.1 t.2) inferInstance) (m := m)
      hSW_m (Kallenberg.rowColumnField_le hX) (iSup_le fun t => (hWm t.1 t.2).comap_le) hCI_W hV0_sm_W' hV0_int
    exact h1.trans hcondSW
  have hcond_supV : P[V | rowColumnField α ξ η ⊔ shellField (finTwoArray W)] =ᵐ[P] 0 :=
    (condExp_congr_ae (m := rowColumnField α ξ η ⊔ shellField (finTwoArray W)) hV_ae).trans hcond_sup
  have hcondR : P[V | rowColumnField α ξ η] =ᵐ[P] 0 := by
    have h1 := condExp_condExp_of_le (m₁ := rowColumnField α ξ η)
      (m₂ := rowColumnField α ξ η ⊔ shellField (finTwoArray W)) (m₀ := m) (μ := P)
      le_sup_left hsup_le_m (f := V)
    have h2 : P[P[V | rowColumnField α ξ η ⊔ shellField (finTwoArray W)] | rowColumnField α ξ η] =ᵐ[P] 0 :=
      (condExp_congr_ae (m := rowColumnField α ξ η) hcond_supV).trans (Filter.EventuallyEq.of_eq condExp_zero)
    exact h1.symm.trans h2
  -- Step 6: P[V | comap Z] = 0 and compute
  have hZ_le_R : MeasurableSpace.comap Z inferInstance ≤ rowColumnField α ξ η := by
    have hZeq : MeasurableSpace.comap Z inferInstance =
        MeasurableSpace.comap α inferInstance ⊔
          (MeasurableSpace.comap (ξ i) inferInstance ⊔ MeasurableSpace.comap (η j) inferInstance) := by
      change MeasurableSpace.comap (fun ω => (α ω, ξ i ω, η j ω))
        (MeasurableSpace.prod (inferInstance : MeasurableSpace I)
          (MeasurableSpace.prod (inferInstance : MeasurableSpace I) (inferInstance : MeasurableSpace I))) = _
      rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk]
    rw [hZeq]
    change _ ≤ rowColumnField α ξ η
    rw [show rowColumnField α ξ η = MeasurableSpace.comap α inferInstance ⊔
      (⨆ l, MeasurableSpace.comap (ξ l) inferInstance) ⊔
      (⨆ l, MeasurableSpace.comap (η l) inferInstance) from rfl]
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le ?_ ?_)
    · exact (le_iSup (fun l => MeasurableSpace.comap (ξ l) inferInstance) i).trans (le_sup_right.trans le_sup_left)
    · exact (le_iSup (fun l => MeasurableSpace.comap (η l) inferInstance) j).trans le_sup_right
  have hcondZ : P[V | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    have h1 := condExp_condExp_of_le (m₁ := MeasurableSpace.comap Z inferInstance)
      (m₂ := rowColumnField α ξ η) (m₀ := m) (μ := P)
      hZ_le_R (Kallenberg.rowColumnField_le hX) (f := V)
    have h2 : P[P[V | rowColumnField α ξ η] | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 :=
      (condExp_congr_ae (m := MeasurableSpace.comap Z inferInstance) hcondR).trans
        (Filter.EventuallyEq.of_eq condExp_zero)
    exact h1.symm.trans h2
  have hindZW : IndepFun Z Wz P := by
    have h := indepFun_triple_single_of_isUniformFamily hU
      (o0 := none) (o1 := some (.inl i)) (o2 := some (.inr (.inl j))) (o3 := some (.inr (.inr (i, j))))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    simpa [Z, Wz, U] using h
  have hWz_law : P.map Wz = (volume : Measure I) := by
    have := (hU.hasLaw (some (.inr (.inr (i, j))))).map_eq
    simpa [Wz, U] using this
  have hcond_formula : P[V | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun ω => ∫ z, F (Z ω, z) ∂(volume : Measure I) := by
    have h := condExp_comp_prodMk_ae_eq_of_indepFun hZ hWz hindZW hF_meas hF_bound
    have hVfun : (fun ω => F (Z ω, Wz ω)) = V := rfl
    rw [hVfun, hWz_law] at h
    exact h
  have hzeroP : ∀ᵐ ω ∂P, ∫ z, F (Z ω, z) ∂(volume : Measure I) = 0 := by
    filter_upwards [hcondZ, hcond_formula] with ω h1 h2
    rw [h2] at h1
    exact h1
  let ν : Measure (I × I × I) := (volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))
  have hZlaw : HasLaw Z ν P := by
    have hτ : Function.Injective (![none, some (.inl i), some (.inr (.inl j))] :
        Fin 3 → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    have h := hasLaw_triple_of_isUniformFamily hU hτ
    simpa [Z, ν, U] using h
  have hIntMeasu : Measurable (fun p : I × I × I => ∫ z, F (p, z) ∂(volume : Measure I)) :=
    (hF_meas.stronglyMeasurable.integral_prod_right').measurable
  have hq_meas : MeasurableSet {p : I × I × I | ∫ z, F (p, z) ∂(volume : Measure I) = 0} :=
    measurableSet_eq_fun hIntMeasu measurable_const
  have hzero_ae : ∀ᵐ p ∂ν, ∫ z, F (p, z) ∂(volume : Measure I) = 0 := by
    rw [← hZlaw.map_eq]
    exact (ae_map_iff hZ.aemeasurable hq_meas).2 hzeroP
  simpa [ν, F] using hzero_ae

end Fiberwise

section PiSystem

private lemma measure_eq_zero_or_one_of_forall_integral_indicator_zero {E : Set I} (hE : MeasurableSet E)
    {Pset : Set (Set I)} (hPpi : IsPiSystem Pset)
    (hPgen : MeasurableSpace.generateFrom Pset = (inferInstance : MeasurableSpace I))
    (horth : ∀ D ∈ Pset, ∫ z, E.indicator (1 : I → ℝ) z *
      (D.indicator (1 : I → ℝ) z - ((volume : Measure I) D).toReal) ∂(volume : Measure I) = 0) :
    (volume : Measure I) E = 0 ∨ (volume : Measure I) E = 1 := by
  classical
  have hDmeas : ∀ D ∈ Pset, MeasurableSet D := fun D hD => by
    have h : MeasurableSet[MeasurableSpace.generateFrom Pset] D := MeasurableSpace.measurableSet_generateFrom hD
    rwa [hPgen] at h
  have hint : ∀ D ∈ Pset, ∫ z, E.indicator (1 : I → ℝ) z *
      (D.indicator (1 : I → ℝ) z - ((volume : Measure I) D).toReal) ∂(volume : Measure I)
      = ((volume : Measure I) (E ∩ D)).toReal - ((volume : Measure I) D).toReal * ((volume : Measure I) E).toReal := by
    intro D hD
    have hm : MeasurableSet D := hDmeas D hD
    let f : I → ℝ := E.indicator (1 : I → ℝ)
    let g : I → ℝ := D.indicator (1 : I → ℝ)
    let c : ℝ := ((volume : Measure I) D).toReal
    have hf_int : Integrable f (volume : Measure I) :=
      Kallenberg.Internal.Conditioning.integrable_indicator_one hE
    have hfg_eq : (fun z => f z * g z) = (E ∩ D).indicator (1 : I → ℝ) := by
      funext z
      simp only [f, g, Set.indicator_apply, Pi.one_apply]
      by_cases hzE : z ∈ E <;> by_cases hzD : z ∈ D <;> simp [hzE, hzD]
    have hfg_int : Integrable (fun z => f z * g z) (volume : Measure I) := by
      rw [hfg_eq]
      exact Kallenberg.Internal.Conditioning.integrable_indicator_one (hE.inter hm)
    have hcf_int : Integrable (fun z => c * f z) (volume : Measure I) := hf_int.const_mul c
    have hpoint : (fun z => E.indicator (1 : I → ℝ) z *
        (D.indicator (1 : I → ℝ) z - c)) =
        fun z => f z * g z - c * f z := by
      funext z; ring
    rw [hpoint, integral_sub hfg_int hcf_int, integral_const_mul]
    rw [hfg_eq]
    have h1 : ∫ z, (E ∩ D).indicator (1 : I → ℝ) z ∂(volume : Measure I) =
        ((volume : Measure I) (E ∩ D)).toReal := by
      simpa [Measure.real] using integral_indicator_one (μ := (volume : Measure I)) (hE.inter hm)
    have h2 : ∫ z, f z ∂(volume : Measure I) = ((volume : Measure I) E).toReal := by
      simp only [f]
      simpa [Measure.real] using integral_indicator_one (μ := (volume : Measure I)) hE
    rw [h1, h2]
  have hmeas_eq : ∀ D ∈ Pset, (volume : Measure I) (E ∩ D) = (volume : Measure I) E * (volume : Measure I) D := by
    intro D hD
    have h1 := horth D hD
    rw [hint D hD] at h1
    have heq_real : ((volume : Measure I) (E ∩ D)).toReal =
        ((volume : Measure I) E * (volume : Measure I) D).toReal := by
      rw [ENNReal.toReal_mul, mul_comm]
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 heq_real
  let μ1 : Measure I := (volume : Measure I).restrict E
  let μ2 : Measure I := (volume : Measure I) E • (volume : Measure I)
  have hμ1fin : IsFiniteMeasure μ1 := inferInstance
  have hμ2fin : IsFiniteMeasure μ2 := Measure.smul_finite (volume : Measure I) (measure_ne_top _ E)
  have hμ : μ1 = μ2 := by
    refine ext_of_generate_finite Pset hPgen.symm hPpi (fun D hD => ?_) ?_
    · have hEW : (volume : Measure I) (E ∩ D) = (volume : Measure I) E * (volume : Measure I) D := hmeas_eq D hD
      simp only [μ1, μ2, Measure.restrict_apply (hDmeas D hD), Measure.smul_apply, smul_eq_mul]
      rw [Set.inter_comm, hEW, mul_comm]
    · simp only [μ1, μ2, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
        smul_eq_mul, measure_univ, mul_one]
  have hEE : (volume : Measure I) E = (volume : Measure I) E * (volume : Measure I) E := by
    have h := congrArg (fun μ : Measure I => μ E) hμ
    simp only [μ1, μ2, Measure.restrict_apply hE, Set.inter_self, Measure.smul_apply, smul_eq_mul] at h
    exact h
  have htoReal : ((volume : Measure I) E).toReal = ((volume : Measure I) E).toReal * ((volume : Measure I) E).toReal := by
    have h := congrArg ENNReal.toReal hEE
    rwa [ENNReal.toReal_mul] at h
  have hreal : ((volume : Measure I) E).toReal = 0 ∨ ((volume : Measure I) E).toReal = 1 := by
    have hx : ((volume : Measure I) E).toReal * (1 - ((volume : Measure I) E).toReal) = 0 := by linarith
    rcases mul_eq_zero.mp hx with h0 | h1
    · left; exact h0
    · right; linarith
  rcases hreal with h0 | h1
  · left
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h0' | htop
    · exact h0'
    · exact absurd htop (measure_ne_top _ E)
  · right
    exact (ENNReal.toReal_eq_one_iff _).1 h1

end PiSystem

section FiberwiseStatement
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]
  {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- Step for [kallenberg2021], Theorem 28.17 (vi): if a separately coded array `X` is independent of
its cell variables `ζ`, then for almost every `(a, x, y)`, the Lebesgue measure of
`{z : f (a, x, y, z) ∈ B}` is `0` or `1`. -/
theorem isSeparateCoding_ae_volume_preimage_eq_zero_or_one
    (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    (hind : IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) P)
    {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
      (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B} = 0 ∨
        (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B} = 1 := by
  classical
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let ν : Measure (I × I × I) := (volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))
  obtain ⟨Pset, hPcount, hPpi, hPgen⟩ := exists_countable_piSystem_generateFrom (I)
  have hPcountable : Countable Pset := hPcount.to_subtype
  have hPmeas : ∀ D ∈ Pset, MeasurableSet D := fun D hD => by
    have h : MeasurableSet[MeasurableSpace.generateFrom Pset] D := MeasurableSpace.measurableSet_generateFrom hD
    rwa [hPgen] at h
  let hD : Pset → I → ℝ := fun D z => (D.1.indicator (1 : I → ℝ)) z - ((volume : Measure I) D.1).toReal
  have hh_meas : ∀ D : Pset, Measurable (hD D) := fun D =>
    (Measurable.indicator measurable_const (hPmeas D.1 D.2)).sub measurable_const
  have hh_bound : ∀ D : Pset, ∀ z, ‖hD D z‖ ≤ 1 := by
    intro D z
    have hc0 : 0 ≤ ((volume : Measure I) D.1).toReal := ENNReal.toReal_nonneg
    have hc1 : ((volume : Measure I) D.1).toReal ≤ 1 := by
      have hvol_le : (volume : Measure I) D.1 ≤ (1 : ℝ≥0∞) := by
        simpa using measure_mono (μ := (volume : Measure I)) (Set.subset_univ D.1)
      have := ENNReal.toReal_mono (a := (volume : Measure I) D.1) (b := 1) (by simp) hvol_le
      simpa using this
    rw [Real.norm_eq_abs, abs_le]
    by_cases hz : z ∈ (D : Set I)
    · have hz' : (D.1.indicator (1 : I → ℝ)) z = 1 := Set.indicator_of_mem hz _
      simp only [hD, hz']
      constructor <;> linarith
    · have hz' : (D.1.indicator (1 : I → ℝ)) z = 0 := Set.indicator_of_notMem hz _
      simp only [hD, hz']
      constructor <;> linarith
  have hh_int : ∀ D : Pset, ∫ z, hD D z ∂(volume : Measure I) = 0 := by
    intro D
    have hDm : MeasurableSet (D : Set I) := hPmeas D.1 D.2
    have h1 : Integrable (D.1.indicator (1 : I → ℝ)) (volume : Measure I) :=
      Kallenberg.Internal.Conditioning.integrable_indicator_one hDm
    have h2 : Integrable (fun _ : I => ((volume : Measure I) D.1).toReal) (volume : Measure I) :=
      integrable_const _
    have hhD : hD D = fun z => (D.1.indicator (1 : I → ℝ)) z - ((volume : Measure I) D.1).toReal := rfl
    rw [hhD, integral_sub h1 h2, integral_indicator_one hDm, integral_const]
    simp [Measure.real, measure_univ]
  have hae_D : ∀ D : Pset, ∀ᵐ p ∂ν,
      ∫ z, (B.indicator (1 : S → ℝ)) (f (p.1, p.2.1, p.2.2, z)) * hD D z ∂(volume : Measure I) = 0 :=
    fun D => ae_integral_indicator_mul_eq_zero hXm hX hind 0 0 hB (hh_meas D) (hh_bound D) (hh_int D)
  have hae_all : ∀ᵐ p ∂ν, ∀ D : Pset,
      ∫ z, (B.indicator (1 : S → ℝ)) (f (p.1, p.2.1, p.2.2, z)) * hD D z ∂(volume : Measure I) = 0 :=
    ae_all_iff.2 hae_D
  filter_upwards [hae_all] with p hp
  let E : Set I := {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B}
  have hfp : Measurable (fun z : I => f (p.1, p.2.1, p.2.2, z)) := by
    refine hX.measurable.comp ?_
    exact (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hE : MeasurableSet E := hB.preimage hfp
  refine measure_eq_zero_or_one_of_forall_integral_indicator_zero hE hPpi hPgen ?_
  intro D hDmem
  have hpD := hp ⟨D, hDmem⟩
  have hpt : ∀ z : I, (B.indicator (1 : S → ℝ)) (f (p.1, p.2.1, p.2.2, z)) =
      E.indicator (1 : I → ℝ) z := by
    intro z
    by_cases hz : f (p.1, p.2.1, p.2.2, z) ∈ B <;>
      simp [E, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  simpa only [hpt, hD, Subtype.coe_mk] using hpD

end FiberwiseStatement

section MainTheorem
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]
  {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- [kallenberg2021], Theorem 28.17 (vi): `X` is measurable for its shell σ-field, up to null sets,
iff it is independent of `ζ`. -/
theorem isShellMeasurable_iff_indepFun (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsShellMeasurable X P ↔
      IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) P := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  constructor
  · -- Forward: IsShellMeasurable implies independence of the array and ζ
    intro hS
    rw [IndepFun_iff_Indep]
    have hR_le : rowColumnField α ξ η ≤ m := Kallenberg.rowColumnField_le hX
    have hind_R : Indep (rowColumnField α ξ η)
        (MeasurableSpace.comap (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) inferInstance) P :=
      indep_rowColumnField_comap hX
    have hS_le_R : shellField (finTwoArray X) ≤
        P.completionWithin (rowColumnField α ξ η) hR_le :=
      shellField_le_completionWithin_rowColumnField hX
    have hX_array_le_R : MeasurableSpace.comap (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) inferInstance ≤
        P.completionWithin (rowColumnField α ξ η) hR_le := by
      rw [MeasurableSpace.comap_process_pi (fun t : ℕ × ℕ => X t.1 t.2)]
      refine iSup_le fun t => ?_
      have hSm : shellField (finTwoArray X) ≤ m :=
        Kallenberg.shellField_le fun k => hXm (k 0) (k 1)
      have hXt_meas : Measurable[P.completionWithin (shellField (finTwoArray X)) hSm] (X t.1 t.2) :=
        (isShellMeasurable_iff_measurable_completionWithin (P := P) hXm).1 hS t.1 t.2
      have h1 : MeasurableSpace.comap (X t.1 t.2) inferInstance ≤
          P.completionWithin (shellField (finTwoArray X)) hSm := hXt_meas.comap_le
      refine h1.trans ?_
      rintro s ⟨C, hC, hCs⟩
      obtain ⟨B, hB, hCB⟩ := hS_le_R C hC
      exact ⟨B, hB, hCs.trans hCB⟩
    rw [Indep_iff]
    intro A B hA hB
    obtain ⟨C, hC, hAC⟩ := hX_array_le_R A hA
    have hCB : P (C ∩ B) = P C * P B := (Indep_iff _ _ P).1 hind_R C B hC hB
    have hAB_eq : A ∩ B =ᵐ[P] C ∩ B := by
      filter_upwards [hAC] with ω hω
      simp [hω]
    rw [measure_congr hAB_eq, measure_congr hAC, hCB]
  · -- Reverse: independence of the array and ζ implies IsShellMeasurable
    intro hind i j B hB
    let D0 : Set Ω := X i j ⁻¹' B
    have hD0_meas : MeasurableSet D0 := (hXm i j) hB
    -- Conditional probability of D0 given (α, ξ, η) equals the integral over the cell variable
    have hcond_D0 : P⟦D0 | rowColumnField α ξ η⟧ =ᵐ[P]
        fun ω => ∫ z : I, (B.indicator (fun _ : S => (1 : ℝ))) (f (α ω, ξ i ω, η j ω, z)) ∂(volume : Measure I) := by
      have h := condExp_biInter_preimage_ae_eq_prod_integral hX {(i, j)} (B := fun _ => B) (fun t ht => hB)
      simpa [D0] using h
    -- The fiberwise integral is 0 or 1 almost everywhere
    let q : I × I × I → ℝ := fun p =>
      ∫ z : I, (B.indicator (fun _ : S => (1 : ℝ))) (f (p.1, p.2.1, p.2.2, z)) ∂(volume : Measure I)
    let ν : Measure (I × I × I) :=
      (volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))
    have hae_measure := isSeparateCoding_ae_volume_preimage_eq_zero_or_one hXm hX hind hB
    have hq_ae : ∀ᵐ p ∂ν, q p = 0 ∨ q p = 1 := by
      filter_upwards [hae_measure] with p hp
      have hq_eq : q p =
          ((volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B}).toReal := by
        let E : Set I := {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B}
        have hE : MeasurableSet E := hB.preimage (hX.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
        have hpt : (fun z : I => (B.indicator (fun _ : S => (1 : ℝ))) (f (p.1, p.2.1, p.2.2, z))) =
            E.indicator (1 : I → ℝ) := by
          funext z
          by_cases hz : f (p.1, p.2.1, p.2.2, z) ∈ B <;>
            simp [E, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
        simp only [q]
        rw [hpt]
        simpa [Measure.real] using integral_indicator_one (μ := (volume : Measure I)) hE
      rw [hq_eq]
      rcases hp with h0 | h1
      · left; rw [h0]; simp
      · right; rw [h1]; simp
    let Z : Ω → I × I × I := fun ω => (α ω, ξ i ω, η j ω)
    have hZ : Measurable Z :=
      (hX.isUniformFamily.measurable none).prodMk
        ((hX.isUniformFamily.measurable (some (.inl i))).prodMk
          (hX.isUniformFamily.measurable (some (.inr (.inl j)))))
    have hτ : Function.Injective (![none, some (.inl i), some (.inr (.inl j))] :
        Fin 3 → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | cases hab
    have hZlaw : HasLaw Z ν P := by
      have h := hasLaw_triple_of_isUniformFamily hX.isUniformFamily hτ
      simpa [Z, ν] using h
    have hqP : ∀ᵐ ω ∂P, q (Z ω) = 0 ∨ q (Z ω) = 1 := by
      rw [← hZlaw.map_eq] at hq_ae
      exact ae_of_ae_map hZ.aemeasurable hq_ae
    have hcond_01 : ∀ᵐ ω ∂P, (P⟦D0 | rowColumnField α ξ η⟧) ω = 0 ∨
        (P⟦D0 | rowColumnField α ξ η⟧) ω = 1 := by
      filter_upwards [hcond_D0, hqP] with ω h1 h2
      rw [h1]
      exact h2
    -- D0 is almost surely equal to an event of σ(α, ξ, η)
    let cond : Ω → ℝ := fun ω => (P⟦D0 | rowColumnField α ξ η⟧) ω
    let C : Set Ω := {ω | cond ω = 1}
    have hC_R : MeasurableSet[rowColumnField α ξ η] C :=
      (stronglyMeasurable_condExp (m := rowColumnField α ξ η) (μ := P)).measurable
        (measurableSet_singleton 1)
    have hC_m : MeasurableSet C := (Kallenberg.rowColumnField_le hX) C hC_R
    have hcond_eq_ind : P⟦D0 | rowColumnField α ξ η⟧ =ᵐ[P] C.indicator (1 : Ω → ℝ) := by
      filter_upwards [hcond_01] with ω hω
      by_cases h1 : (P⟦D0 | rowColumnField α ξ η⟧) ω = 1
      · have hCω : ω ∈ C := by simp [C, cond, h1]
        rw [Set.indicator_of_mem hCω]
        exact h1
      · have h0 : (P⟦D0 | rowColumnField α ξ η⟧) ω = 0 := hω.resolve_right h1
        have hCω : ω ∉ C := by simp [C, cond, h0]
        rw [Set.indicator_of_notMem hCω]
        exact h0
    have hD0_C : D0 =ᵐ[P] C :=
      ae_eq_of_condExp_indicator_eq_indicator (Kallenberg.rowColumnField_le hX) hD0_meas hC_R hcond_eq_ind
    -- Use conditional independence of X and (α, ξ, η) given the shell σ-field
    have hCI : CondIndepField (shellField (finTwoArray X)) (rowColumnField α ξ η)
        (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) P :=
      (Kallenberg.Internal.Conditioning.condIndepField_comm.1 (condIndepField_shellField_rowColumnField hXm hX))
    have hS_m : shellField (finTwoArray X) ≤ m :=
      Kallenberg.shellField_le fun k => hXm (k 0) (k 1)
    have hR_m : rowColumnField α ξ η ≤ m := Kallenberg.rowColumnField_le hX
    have hXsig_m : (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
      iSup_le fun t => (hXm t.1 t.2).comap_le
    have h1_D0_sm : StronglyMeasurable[⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance]
        (D0.indicator (1 : Ω → ℝ)) := by
      have hsub : MeasurableSpace.comap (X i j) inferInstance ≤
          ⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance :=
        le_iSup (fun t : ℕ × ℕ => MeasurableSpace.comap (X t.1 t.2) inferInstance) (i, j)
      have hD0_sm : StronglyMeasurable[MeasurableSpace.comap (X i j) inferInstance]
          (D0.indicator (1 : Ω → ℝ)) :=
        ((Measurable.indicator measurable_const hB).comp (comap_measurable (X i j))).stronglyMeasurable
      exact hD0_sm.mono hsub
    have hint_D0 : Integrable (D0.indicator (1 : Ω → ℝ)) P :=
      Kallenberg.Internal.Conditioning.integrable_indicator_one hD0_meas
    have hcond_sup : P[D0.indicator (1 : Ω → ℝ) | rowColumnField α ξ η ⊔ shellField (finTwoArray X)] =ᵐ[P]
        P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)] :=
      condExp_sup_ae_eq_of_condIndepField (𝓖 := shellField (finTwoArray X)) (𝓕 := rowColumnField α ξ η)
        (𝓗 := ⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) (m := m)
        hS_m hR_m hXsig_m hCI h1_D0_sm hint_D0
    have hcond_self : P[D0.indicator (1 : Ω → ℝ) | rowColumnField α ξ η ⊔ shellField (finTwoArray X)] =ᵐ[P]
        D0.indicator (1 : Ω → ℝ) := by
      have hC_sm : StronglyMeasurable[rowColumnField α ξ η ⊔ shellField (finTwoArray X)]
          (C.indicator (1 : Ω → ℝ)) :=
        ((Measurable.indicator measurable_const hC_R).mono
          (le_sup_left : rowColumnField α ξ η ≤ rowColumnField α ξ η ⊔ shellField (finTwoArray X)) le_rfl).stronglyMeasurable
      have h1 := condExp_of_stronglyMeasurable (sup_le hR_m hS_m) hC_sm
        (Kallenberg.Internal.Conditioning.integrable_indicator_one (P := P) hC_m)
      have h2 : P[C.indicator (1 : Ω → ℝ) | rowColumnField α ξ η ⊔ shellField (finTwoArray X)] =ᵐ[P]
          D0.indicator (1 : Ω → ℝ) :=
        (Filter.EventuallyEq.of_eq h1).trans (indicator_ae_eq_of_ae_eq_set hD0_C).symm
      exact (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set hD0_C)).trans h2
    have hcond_S : P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)] =ᵐ[P]
        D0.indicator (1 : Ω → ℝ) := hcond_sup.symm.trans hcond_self
    refine ⟨{ω | (P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)]) ω = 1}, ?_, ?_⟩
    · exact (stronglyMeasurable_condExp (m := shellField (finTwoArray X)) (μ := P)).measurable
        (measurableSet_singleton 1)
    · change D0 =ᵐ[P] {ω | (P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)]) ω = 1}
      filter_upwards [hcond_S] with ω hω
      by_cases hD : ω ∈ D0
      · have h1 : (P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)]) ω = 1 := by
          rw [hω]
          simp [Set.indicator_of_mem hD]
        simp [hD, h1]
      · have h0 : (P[D0.indicator (1 : Ω → ℝ) | shellField (finTwoArray X)]) ω = 0 := by
          rw [hω]
          simp [Set.indicator_of_notMem hD]
        simp [hD, h0]

end MainTheorem

end Kallenberg.Internal.Exchangeability
