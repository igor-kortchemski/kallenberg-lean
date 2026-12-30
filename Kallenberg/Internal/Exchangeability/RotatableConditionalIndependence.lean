/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Conditional expectations and conditional independence, for the study of arrays

General facts, without any array in the statements:

* conditional expectations given an independent variable, given a completed σ-field, and given a
  supremum of σ-fields;
* conditional independence of families of σ-fields: reindexing, the trivial conditioning, blocks
  with a common part;
* representatives of an event in an intersection of σ-fields, countable π-systems, kernels of images
  by sections. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Conditional expectations -/

/-- If `Z` is independent of `W`, the conditional expectation of `F (Z, W)` given `Z` is the
integral of `F (Z, ·)` for the law of `W`. -/
theorem condExp_comp_prodMk_ae_eq_of_indepFun [IsProbabilityMeasure P] {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {Z : Ω → A} {W : Ω → E} (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W P)
    {F : A × E → ℝ} (hF : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1) :
    P[fun ω ↦ F (Z ω, W ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω ↦ ∫ w, F (Z ω, w) ∂P.map W := by
  have hint : Integrable F (P.map fun ω ↦ (Z ω, W ω)) := by
    have : IsProbabilityMeasure (P.map fun ω ↦ (Z ω, W ω)) := (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hW).aemeasurable).2 inferInstance
    exact .of_bound hF.aestronglyMeasurable 1 (.of_forall hF1)
  refine (condExp_prod_ae_eq_integral_condDistrib' hZ hW.aemeasurable hint).trans ?_
  filter_upwards [(Kallenberg.Internal.Conditioning.indepFun_iff_condDistrib_ae_eq_const hW hZ).1 hind.symm] with ω hω
  rw [hω]

/-- If `𝓖 ≤ 𝓕` and `𝓕` is contained in the completion of `𝓖`, the conditional expectations given `𝓕`
and `𝓖` are almost surely equal. -/
theorem condExp_ae_eq_of_le_completionWithin [IsProbabilityMeasure P] {𝓖 𝓕 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m)
    (hle : 𝓖 ≤ 𝓕) (hc : 𝓕 ≤ P.completionWithin 𝓖 h𝓖) {g : Ω → ℝ} (hg : Integrable g P) : P[g | 𝓕] =ᵐ[P] P[g | 𝓖] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓕 hg (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable).symm
  obtain ⟨B, hB, hAB⟩ := hc A hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB, setIntegral_condExp h𝓖 hg hB]

/-- If `𝓕` and `𝓗` are conditionally independent given `𝓖`, the conditional expectations given
`𝓕 ⊔ 𝓖` and given `𝓖` of an integrable `𝓗`-measurable function are almost surely equal. -/
theorem condExp_sup_ae_eq_of_condIndepField [IsProbabilityMeasure P] {𝓖 𝓕 𝓗 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m)
    (h𝓗 : 𝓗 ≤ m) (h : CondIndepField 𝓖 𝓕 𝓗 P) {g : Ω → ℝ} (hgm : StronglyMeasurable[𝓗] g) (hg : Integrable g P) :
    P[g | 𝓕 ⊔ 𝓖] =ᵐ[P] P[g | 𝓖] := by
  have h1 := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq h𝓗 h𝓖 h𝓕).1 (Kallenberg.Internal.Conditioning.condIndepField_comm.1 h)
  have hle : 𝓗 ⊔ 𝓖 ≤ m := sup_le h𝓗 h𝓖
  have hs : StronglyMeasurable[𝓕 ⊔ 𝓖] (P[g | 𝓖]) := stronglyMeasurable_condExp.mono le_sup_right
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le h𝓕 h𝓖) hg (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    hs.aestronglyMeasurable).symm
  refine Kallenberg.Internal.Conditioning.setIntegral_eq_of_forall_inter h𝓕 h𝓖 integrable_condExp hg (fun F G hF hG ↦ ?_) hA
  -- the integral on `F ∩ G` of a function measurable for `𝓗 ⊔ 𝓖` only depends on `P⟦F | 𝓖⟧`
  have key {u : Ω → ℝ} (hum : StronglyMeasurable[𝓗 ⊔ 𝓖] u) (hu : Integrable u P) :
      ∫ ω in F ∩ G, u ω ∂P = ∫ ω in G, (u * P⟦F | 𝓖⟧) ω ∂P := by
    have hFi : Integrable (F.indicator fun _ ↦ (1 : ℝ)) P := Kallenberg.Internal.Conditioning.integrable_indicator_one (h𝓕 F hF)
    have hui : Integrable (u * F.indicator fun _ ↦ (1 : ℝ)) P := by
      rw [mul_comm]
      exact Kallenberg.Internal.Conditioning.integrable_indicator_one_mul (h𝓕 F hF) hu
    have h2 : P[u * F.indicator (fun _ ↦ (1 : ℝ)) | 𝓗 ⊔ 𝓖] =ᵐ[P] u * P⟦F | 𝓖⟧ :=
      (condExp_mul_of_stronglyMeasurable_left hum hui hFi).trans ((h1 F hF).mono fun ω hω ↦ by simp only [Pi.mul_apply, hω])
    have hG' : MeasurableSet[𝓗 ⊔ 𝓖] G := (le_sup_right : 𝓖 ≤ 𝓗 ⊔ 𝓖) G hG
    rw [← setIntegral_congr_ae (h𝓖 G hG) (h2.mono fun ω hω _ ↦ hω), setIntegral_condExp hle hui hG', Set.inter_comm,
      ← setIntegral_indicator (h𝓕 F hF)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ F <;> simp [hω]
  have hgsm : StronglyMeasurable[𝓗 ⊔ 𝓖] g := hgm.mono le_sup_left
  have hpF : StronglyMeasurable[𝓖] (P⟦F | 𝓖⟧) := stronglyMeasurable_condExp
  have hb : ∀ᵐ ω ∂P, ‖(P⟦F | 𝓖⟧) ω‖ ≤ 1 := by
    have h0 : 0 ≤ᵐ[P] P⟦F | 𝓖⟧ := condExp_nonneg (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have h2 : P⟦F | 𝓖⟧ ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | 𝓖] :=
      condExp_mono (Kallenberg.Internal.Conditioning.integrable_indicator_one (h𝓕 F hF)) (integrable_const 1)
        (.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
    rw [condExp_const h𝓖] at h2
    filter_upwards [h0, h2] with ω h3 h4
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    exact h4
  have hgp : Integrable (g * P⟦F | 𝓖⟧) P := by
    have := hg.bdd_mul (hpF.mono h𝓖).aestronglyMeasurable hb
    rwa [mul_comm]
  rw [key (stronglyMeasurable_condExp.mono le_sup_right) integrable_condExp, key hgsm hg, ← setIntegral_condExp h𝓖 hgp hG]
  exact setIntegral_congr_ae (h𝓖 G hG) ((condExp_mul_of_stronglyMeasurable_right hpF hgp hg).symm.mono fun ω hω _ ↦ hω)

/-! ### Independence and conditional independence of families of σ-fields -/

/-- If `𝓐 ⊔ 𝓑` is independent of `𝓒` and `𝓐` of `𝓑`, then `𝓐` is independent of `𝓑 ⊔ 𝓒`. -/
theorem indep_sup_right_of_indep_sup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓐 𝓑 𝓒 : MeasurableSpace Ω} (hA : 𝓐 ≤ m) (hB : 𝓑 ≤ m) (hC : 𝓒 ≤ m)
    (h1 : Indep 𝓐 𝓑 P) (h2 : Indep (𝓐 ⊔ 𝓑) 𝓒 P) : Indep 𝓐 (𝓑 ⊔ 𝓒) P := by
  have h2' : Indep 𝓒 (𝓑 ⊔ 𝓐) P := by simpa [sup_comm] using h2.symm
  have h := Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup hC hB hA h2' h1.symm
  simpa [sup_comm] using h.symm

/-- Conditional independence of a family passes to the family reindexed by an equivalence. -/
theorem iCondIndepField_comp_equiv {ι κ : Type*} {𝓖 : MeasurableSpace Ω} {𝓗 : ι → MeasurableSpace Ω} (e : κ ≃ ι)
    (h : iCondIndepField 𝓖 𝓗 P) : iCondIndepField 𝓖 (fun k ↦ 𝓗 (e k)) P := by
  intro s A hA
  have h1 := h (s.map e.toEmbedding) (fun i ↦ A (e.symm i)) fun i hi ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    simpa using hA k hk
  have h2 : ⋂ i ∈ s.map e.toEmbedding, A (e.symm i) = ⋂ k ∈ s, A k := by
    ext ω
    simp only [Set.mem_iInter, Finset.forall_mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [h2] at h1
  simpa only [Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using h1

/-- Independent σ-fields are conditionally independent given the trivial σ-field. -/
theorem iCondIndepField_bot_of_iIndep {ι Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : ι → MeasurableSpace Ω} (h𝓕 : ∀ i, 𝓕 i ≤ m) (hind : iIndep 𝓕 P) :
    iCondIndepField ⊥ 𝓕 P := by
  intro s A hA
  have hAm : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => h𝓕 i _ (hA i hi)
  have hInterMeas : MeasurableSet (⋂ i ∈ s, A i) := Finset.measurableSet_biInter s hAm
  have hLeft : P⟦⋂ i ∈ s, A i | ⊥⟧ = fun _ => P.real (⋂ i ∈ s, A i) := by
    rw [condExp_bot]
    funext ω
    exact integral_indicator_one hInterMeas
  rw [hLeft]
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Finset.prod_apply]
  have hfactor : ∀ i ∈ s, (P⟦A i | ⊥⟧) ω = P.real (A i) := by
    intro i hi
    have hfun : P⟦A i | ⊥⟧ = fun _ => P.real (A i) := by
      rw [condExp_bot]
      funext x
      exact integral_indicator_one (hAm i hi)
    exact congrFun hfun ω
  have hprodreal : ∏ i ∈ s, P.real (A i) = (∏ i ∈ s, P (A i)).toReal := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => measureReal_def P (A i)
  rw [Finset.prod_congr rfl hfactor, hprodreal, measureReal_def, hind.meas_biInter hA]

/-- If `G` and the `N k` are independent, then `G ⊔ N k` and `G ⊔ ⨆ l ∈ s, N l` are conditionally
independent given `G`, for `k ∉ s`. -/
lemma condIndepField_block_of_iIndep {ι : Type*} [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    {N : ι → MeasurableSpace Ω} (hG : G ≤ m) (hN : ∀ k, N k ≤ m)
    (hind : iIndep (fun o : Option ι => o.elim G N) P)
    (s : Finset ι) (k : ι) (hk : k ∉ s) :
    CondIndepField G (G ⊔ N k) (G ⊔ ⨆ l ∈ s, N l) P := by
  classical
  let M : Option ι → MeasurableSpace Ω := fun o => o.elim G N
  let others : MeasurableSpace Ω := ⨆ l ∈ s, N l
  have hm : ∀ o, M o ≤ m := by
    intro o
    cases o with
    | none => exact hG
    | some l => exact hN l
  have hothers : others ≤ m := iSup₂_le fun l _ => hN l
  let S : Set (Option ι) := some '' (↑s : Set ι)
  let T : Set (Option ι) := {none, some k}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro o hoS hoT
    rcases hoS with ⟨l, hl, rfl⟩
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hoT
    rcases hoT with h | h
    · exact Option.some_ne_none l h
    · have hlk : l = k := Option.some.inj h
      exact hk (hlk ▸ hl)
  have hIndep := indep_iSup_of_disjoint (m := M) hm hind hST
  have hS_eq : (⨆ o ∈ S, M o) = others := by
    apply le_antisymm
    · refine iSup₂_le ?_
      rintro o ⟨l, hl, rfl⟩
      exact le_iSup₂ (f := fun l (_ : l ∈ s) => N l) l hl
    · refine iSup₂_le fun l hl => ?_
      exact le_iSup₂ (f := fun o (_ : o ∈ S) => M o) (some l) ⟨l, hl, rfl⟩
  have hT_eq : (⨆ o ∈ T, M o) = G ⊔ N k := by
    apply le_antisymm
    · refine iSup₂_le ?_
      rintro o ho
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
      rcases ho with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun o (_ : o ∈ T) => M o) none (by simp [T])
      · exact le_iSup₂ (f := fun o (_ : o ∈ T) => M o) (some k) (by simp [T])
  have hIndep' : Indep others (G ⊔ N k) P := by
    rw [← hS_eq, ← hT_eq]
    exact hIndep
  have hCN_rest : CondIndepField G (N k) others P :=
    condIndepField_of_indep_sup (hN k) hG hothers hIndep'
  have hCN_sup : CondIndepField G (N k) (G ⊔ others) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_iff_sup_right (hN k) hG hothers).1 hCN_rest
  have hcomm1 : CondIndepField G (G ⊔ others) (N k) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_comm (𝓕 := N k) (𝓗 := G ⊔ others)).1 hCN_sup
  have hsup : CondIndepField G (G ⊔ others) (G ⊔ N k) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_iff_sup_right (sup_le hG hothers) hG (hN k)).1 hcomm1
  exact (Kallenberg.Internal.Conditioning.condIndepField_comm (𝓕 := G ⊔ others) (𝓗 := G ⊔ N k)).mp hsup

/-- If `G` and the `N k` are independent, then the σ-fields `G ⊔ N k` are conditionally independent
given `G`. -/
theorem iCondIndepField_sup_of_iIndep {ι : Type*} [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    {N : ι → MeasurableSpace Ω} (hG : G ≤ m) (hN : ∀ k, N k ≤ m)
    (hind : iIndep (fun o : Option ι => o.elim G N) P) :
    iCondIndepField G (fun k => G ⊔ N k) P := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro A hA
      simp
      change P[(fun _ : Ω => (1 : ℝ)) | G] =ᵐ[P] (fun _ : Ω => (1 : ℝ))
      exact Filter.EventuallyEq.of_eq (condExp_const (μ := P) hG (1 : ℝ))
  | @insert k s hk ih =>
      intro A hA
      have hAk : MeasurableSet[G ⊔ N k] (A k) := hA k (Finset.mem_insert_self k s)
      have hA' : ∀ l ∈ s, MeasurableSet[G ⊔ N l] (A l) :=
        fun l hl => hA l (Finset.mem_insert_of_mem hl)
      let B : Set Ω := ⋂ l ∈ s, A l
      have hB : MeasurableSet[G ⊔ ⨆ l ∈ s, N l] B := by
        refine Finset.measurableSet_biInter s fun l hl => ?_
        have hle : G ⊔ N l ≤ G ⊔ ⨆ l' ∈ s, N l' :=
          sup_le_sup_left (le_iSup₂ (f := fun l' (_ : l' ∈ s) => N l') l hl) G
        exact hle (A l) (hA' l hl)
      have hblock := condIndepField_block_of_iIndep hG hN hind s k hk
      have hCI := hblock (A k) B hAk hB
      have hic := ih A hA'
      have hicB : P[B.indicator (fun ω => (1 : ℝ)) | G] =ᵐ[P]
          ∏ l ∈ s, P[(A l).indicator (fun ω => (1 : ℝ)) | G] := by
        simpa only [B] using hic
      rw [Finset.set_biInter_insert, Finset.prod_insert hk]
      filter_upwards [hCI, hicB] with ω h1 h2
      rw [Pi.mul_apply, h1, Pi.mul_apply, h2]

/-! ### Events, π-systems and kernels -/

/-- If the event `A` is almost surely equal to an event of each σ-field of an antitone sequence,
then it is almost surely equal to an event of the intersection of these σ-fields. -/
theorem exists_measurableSet_iInf_of_forall_ae_eq {F : ℕ → MeasurableSpace Ω}
    (hanti : Antitone F) {A : Set Ω} {B : ℕ → Set Ω}
    (hB : ∀ M, MeasurableSet[F M] (B M))
    (hAB : ∀ M, A =ᵐ[P] B M) :
    ∃ C, MeasurableSet[⨅ M, F M] C ∧ A =ᵐ[P] C := by
  classical
  let C : Set Ω := limsup B atTop
  refine ⟨C, ?_, ?_⟩
  · rw [MeasurableSpace.measurableSet_iInf]
    intro K
    have hC_repr : C = ⨅ N : ℕ, ⨆ M : ℕ, ⨆ (_ : N ≤ M), B M :=
      limsup_eq_iInf_iSup_of_nat
    have htail : (⨅ N : ℕ, ⨆ M : ℕ, ⨆ (_ : N ≤ M), B M) =
        ⨅ N : ℕ, ⨅ (_ : K ≤ N), ⨆ M : ℕ, ⨆ (_ : N ≤ M), B M := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      constructor
      · intro h N _
        exact h N
      · intro h N
        by_cases hKN : K ≤ N
        · exact h N hKN
        · have hK := h K le_rfl
          rcases hK with ⟨M, hKM, hBM⟩
          exact ⟨M, le_trans (le_of_lt (lt_of_not_ge hKN)) hKM, hBM⟩
    rw [hC_repr, htail]
    refine MeasurableSet.iInter fun N => ?_
    refine MeasurableSet.iInter fun hKN => ?_
    refine MeasurableSet.iUnion fun M => ?_
    by_cases hNM : N ≤ M
    · have hle : F M ≤ F K :=
        (hanti hNM).trans (hanti hKN)
      simpa [hNM] using hle (B M) (hB M)
    · simp [hNM]
  · have hforall : ∀ᵐ ω ∂P, ∀ M, (ω ∈ A ↔ ω ∈ B M) := by
      rw [ae_all_iff]
      intro M
      exact eventuallyEqSet_iff.mp (hAB M)
    have hC_eq : ∀ᵐ ω ∂P, (ω ∈ C ↔ ω ∈ A) := by
      filter_upwards [hforall] with ω hω
      constructor
      · intro hmem
        have hC_repr : ω ∈ C ↔ ∀ N, ∃ M, N ≤ M ∧ ω ∈ B M := by
          dsimp only [C]
          rw [limsup_eq_iInf_iSup_of_nat]
          simp only [Set.mem_iInter, Set.mem_iUnion, Set.iInf_eq_iInter, Set.iSup_eq_iUnion, ge_iff_le]
          constructor
          · intro h N
            rcases h N with ⟨M, hN, hM⟩
            exact ⟨M, hN, hM⟩
          · intro h N
            rcases h N with ⟨M, hN, hM⟩
            exact ⟨M, hN, hM⟩
        rcases (hC_repr.mp hmem) 0 with ⟨M, _, hBM⟩
        exact (hω M).2 hBM
      · intro hA
        have hC_repr : ω ∈ C ↔ ∀ N, ∃ M, N ≤ M ∧ ω ∈ B M := by
          dsimp only [C]
          rw [limsup_eq_iInf_iSup_of_nat]
          simp only [Set.mem_iInter, Set.mem_iUnion, Set.iInf_eq_iInter, Set.iSup_eq_iUnion, ge_iff_le]
          constructor
          · intro h N
            rcases h N with ⟨M, hN, hM⟩
            exact ⟨M, hN, hM⟩
          · intro h N
            rcases h N with ⟨M, hN, hM⟩
            exact ⟨M, hN, hM⟩
        rw [hC_repr]
        intro N
        exact ⟨N, le_rfl, (hω N).1 hA⟩
    exact eventuallyEqSet_iff.2 (hC_eq.mono fun ω h => h.symm)

/-- A countably generated measurable space has a countable π-system generating its σ-field. -/
lemma exists_countable_piSystem_generateFrom (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    ∃ P : Set (Set α), P.Countable ∧ IsPiSystem P ∧
      MeasurableSpace.generateFrom P = (inferInstance : MeasurableSpace α) := by
  classical
  let C : Set (Set α) := MeasurableSpace.countableGeneratingSet α
  have hCcount : C.Countable := MeasurableSpace.countable_countableGeneratingSet
  have : Countable C := hCcount.to_subtype
  let φ : Finset C → Set α := fun t => ⋂ x ∈ t, (x : Set α)
  let P : Set (Set α) := Set.range φ
  refine ⟨P, ?_, ?_, ?_⟩
  · exact Set.countable_range φ
  · rintro s1 ⟨t1, rfl⟩ s2 ⟨t2, rfl⟩ _
    refine ⟨t1 ∪ t2, ?_⟩
    ext x
    simp only [φ, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
    · rintro ⟨h1, h2⟩ a (ha | ha)
      · exact h1 a ha
      · exact h2 a ha
  · apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, rfl⟩
      exact Finset.measurableSet_biInter t fun x _ =>
        MeasurableSpace.measurableSet_countableGeneratingSet x.2
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
      refine MeasurableSpace.generateFrom_mono ?_
      intro c hc
      refine ⟨{⟨c, hc⟩}, ?_⟩
      ext z
      simp only [φ, Set.mem_iInter, Finset.mem_singleton]
      constructor
      · intro h; exact h ⟨c, hc⟩ rfl
      · intro h x hx; rw [hx]; exact h

/-- The images of `ν` by the sections `b ↦ F (a, b)` form a Markov kernel `κ`, and `μ ⊗ₘ κ` is the
law of `(a, F (a, b))`. -/
lemma exists_kernel_map_section {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {F : A × B → C} (hF : Measurable F) (ν : Measure B)
    [IsProbabilityMeasure ν] :
    ∃ κ : Kernel A C, IsMarkovKernel κ ∧ (∀ a, κ a = ν.map fun b ↦ F (a, b)) ∧
      ∀ μ : Measure A, IsProbabilityMeasure μ → μ ⊗ₘ κ = (μ.prod ν).map fun p ↦ (p.1, F p) := by
  have hs : ∀ a, Measurable fun b ↦ F (a, b) := fun a ↦ hF.comp measurable_prodMk_left
  have hm : Measurable fun a ↦ ν.map fun b ↦ F (a, b) := by
    have h1 : (fun a ↦ ν.map fun b ↦ F (a, b)) = fun a ↦ (ν.map (Prod.mk a)).map F := by
      funext a
      rw [Measure.map_map hF measurable_prodMk_left]
      rfl
    rw [h1]
    exact (Measure.measurable_map F hF).comp Measurable.map_prodMk_left
  let κ : Kernel A C := ⟨fun a ↦ ν.map fun b ↦ F (a, b), hm⟩
  have hκ : IsMarkovKernel κ := ⟨fun a ↦ (inferInstance : IsProbabilityMeasure (ν.map fun b ↦ F (a, b)))⟩
  refine ⟨κ, hκ, fun _ ↦ rfl, fun μ hμ ↦ ?_⟩
  ext s hs'
  have hp : Measurable fun p : A × B ↦ (p.1, F p) := measurable_fst.prodMk hF
  rw [Measure.compProd_apply hs', Measure.map_apply hp hs', Measure.prod_apply (hp hs')]
  refine lintegral_congr fun a ↦ ?_
  change (ν.map fun b ↦ F (a, b)) _ = _
  rw [Measure.map_apply (hs a) (measurable_prodMk_left hs')]
  rfl

/-- Independence of two σ-fields for a law can be read on any variable with this law. -/
theorem indep_comap_iff_of_map {F : Type*} {𝓐 𝓑 mF : MeasurableSpace F} {θ : Ω → F} (hθ : Measurable θ)
    (hA : 𝓐 ≤ mF) (hB : 𝓑 ≤ mF) :
    Indep (𝓐.comap θ) (𝓑.comap θ) P ↔ Indep 𝓐 𝓑 (P.map θ) := by
  rw [Indep_iff, Indep_iff]
  constructor
  · intro h a b ha hb
    rw [Measure.map_apply hθ ((hA a ha).inter (hB b hb)), Measure.map_apply hθ (hA a ha), Measure.map_apply hθ (hB b hb)]
    exact h _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · rintro h _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have := h a b ha hb
    rwa [Measure.map_apply hθ ((hA a ha).inter (hB b hb)), Measure.map_apply hθ (hA a ha), Measure.map_apply hθ (hB b hb)] at this

end Kallenberg.Internal.Exchangeability
