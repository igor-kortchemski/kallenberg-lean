/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.RandomWalk.RecurrenceCriteria

/-! # Auxiliary results ([kallenberg2021], 12.23, and transience)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-- [kallenberg2021], before Theorem 12.21: a walk in `ℝ` whose step law has a mean in
`[-∞, ∞] \ {0}` is transient, for any initial law, and the intensity of its occupation measure is
locally finite. So no integral below is infinite. -/
theorem isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞) (hne : μ.extMean ≠ 0) :
    IsTransientWalk X P ∧ (occupationIntensity X P).IsBoundedlyFinite := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hstep : HasLaw (Y 1) μ P := by
    simpa [Y] using hX.hasLaw_step
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  set B : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-x) ∂μ
  have hAB_ne : A ≠ B := by
    intro hAB
    rcases hmean with hA | hB
    · have hB' : B ≠ ∞ := hAB ▸ hA
      apply hne
      rw [Measure.extMean]
      change ((A : ℝ≥0∞) : EReal) - ((B : ℝ≥0∞) : EReal) = 0
      rw [hAB, ← EReal.coe_ennreal_toReal hB']
      simp
    · apply hne
      rw [Measure.extMean]
      change ((A : ℝ≥0∞) : EReal) - ((B : ℝ≥0∞) : EReal) = 0
      rw [hAB, ← EReal.coe_ennreal_toReal hB]
      simp
  have hlt : A < B ∨ B < A := lt_or_gt_of_ne hAB_ne
  have hlint_A : ∫⁻ ω, ENNReal.ofReal (Y 1 ω) ∂P = A := by
    simpa [A, Y] using hstep.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal x)
      ENNReal.measurable_ofReal.aemeasurable
  have hlint_B : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P = B := by
    simpa [B, Y] using hstep.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal (-x))
      (ENNReal.measurable_ofReal.comp measurable_neg).aemeasurable
  have hYtr : IsTransientWalk Y P := by
    rcases hlt with hAB | hBA
    · have hnegY : IsRandomWalk (fun n ω ↦ -Y n ω) P := isRandomWalk_neg hY
      have hcond : ∫⁻ ω, ENNReal.ofReal (-(fun n ω ↦ -Y n ω) 1 ω) ∂P <
          ∫⁻ ω, ENNReal.ofReal ((fun n ω ↦ -Y n ω) 1 ω) ∂P := by
        simp only
        have h1 : (fun ω ↦ ENNReal.ofReal (- -Y 1 ω)) = fun ω ↦ ENNReal.ofReal (Y 1 ω) := by
          funext ω; simp
        rw [h1, hlint_A, hlint_B]
        exact hAB
      have htrneg := (Kallenberg.ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hnegY hcond).2
      filter_upwards [htrneg] with ω hω
      simpa [norm_neg] using hω
    · have hcond : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (Y 1 ω) ∂P := by
        rw [hlint_A, hlint_B]
        exact hBA
      exact (Kallenberg.ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hY hcond).2
  have hsub := isTransientWalk_iff_sub_and_isBoundedlyFinite hX
  have hXtr : IsTransientWalk X P := hsub.1.2 hYtr
  exact ⟨hXtr, hsub.2 hXtr⟩

/-- Adding an independent variable at the head of an independent family keeps it independent. -/
private lemma node_iIndepFun_option_of_indep {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace E] [IsProbabilityMeasure P]
    {U : Ω → E} {V : ℕ → Ω → E}
    (hUV : IndepFun U (fun ω i => V i ω) P) (hV : iIndepFun V P) :
    iIndepFun (fun o : Option ℕ => fun ω => match o with | none => U ω | some i => V i ω) P := by
  classical
  let W : Option ℕ → Ω → E := fun o ω => match o with | none => U ω | some i => V i ω
  let pathV : Ω → (ℕ → E) := fun ω i => V i ω
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T s hs
  let S : Finset ℕ := T.preimage Option.some (by
    intro a _ b _ h
    exact Option.some_injective ℕ h)
  have hmem : ∀ i : ℕ, i ∈ S ↔ some i ∈ T := fun i => Finset.mem_preimage
  let C : Set (ℕ → E) := ⋂ i ∈ S, {v | v i ∈ s (some i)}
  have hCmeas : MeasurableSet C := by
    refine MeasurableSet.biInter (S.finite_toSet.countable) fun i hi => ?_
    exact (measurable_pi_apply i) (hs (some i) ((hmem i).1 hi))
  have hB : pathV ⁻¹' C = ⋂ i ∈ S, V i ⁻¹' s (some i) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, pathV, C]
  have hSprod : P (⋂ i ∈ S, V i ⁻¹' s (some i)) =
      ∏ i ∈ S, P (V i ⁻¹' s (some i)) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hV) S (fun i hi => hs (some i) ((hmem i).1 hi))
  let T' : Finset (Option ℕ) := T.erase none
  have hT'mem : ∀ o : Option ℕ, o ∈ T' ↔ ∃ i ∈ S, some i = o := by
    intro o
    constructor
    · intro ho
      have hoT : o ∈ T := Finset.mem_of_mem_erase ho
      have hone : o ≠ none := Finset.ne_of_mem_erase ho
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hone
      exact ⟨i, (hmem i).2 hoT, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      exact Finset.mem_erase.2 ⟨Option.some_ne_none i, (hmem i).1 hiS⟩
  have hT'inter : (⋂ o ∈ T', W o ⁻¹' s o) = ⋂ i ∈ S, V i ⁻¹' s (some i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i hi
      have hsi : some i ∈ T' := (hT'mem (some i)).2 ⟨i, hi, rfl⟩
      simpa [W] using h (some i) hsi
    · intro h o ho
      obtain ⟨i, hi, rfl⟩ := (hT'mem o).1 ho
      simpa [W] using h i hi
  have hT'prod : (∏ o ∈ T', P (W o ⁻¹' s o)) =
      ∏ i ∈ S, P (V i ⁻¹' s (some i)) := by
    refine Finset.prod_bij (fun o _ => match o with | some i => i | none => 0)
      ?_ ?_ ?_ ?_
    · intro o ho
      obtain ⟨i, hi, rfl⟩ := (hT'mem o).1 ho
      simpa using hi
    · intro a₁ ha₁ a₂ ha₂ h
      obtain ⟨i, -, rfl⟩ := (hT'mem a₁).1 ha₁
      obtain ⟨j, -, rfl⟩ := (hT'mem a₂).1 ha₂
      simpa using h
    · intro i hi
      exact ⟨some i, (hT'mem (some i)).2 ⟨i, hi, rfl⟩, rfl⟩
    · intro o ho
      obtain ⟨i, -, rfl⟩ := (hT'mem o).1 ho
      simp [W]
  by_cases hnone : none ∈ T
  · have hT_eq : T = insert none T' := (Finset.insert_erase hnone).symm
    have hInter : (⋂ o ∈ T, W o ⁻¹' s o) = W none ⁻¹' s none ∩ (pathV ⁻¹' C) := by
      rw [hT_eq, Finset.set_biInter_insert, hT'inter, hB]
    have hProd : (∏ o ∈ T, P (W o ⁻¹' s o)) =
        P (W none ⁻¹' s none) * ∏ i ∈ S, P (V i ⁻¹' s (some i)) := by
      rw [hT_eq, Finset.prod_insert (Finset.notMem_erase none T), hT'prod]
    rw [hInter, hProd]
    have hU := (indepFun_iff_measure_inter_preimage_eq_mul.1 hUV) (s none) C (hs none hnone) hCmeas
    rw [show W none ⁻¹' s none = U ⁻¹' s none from rfl, hU, hB, hSprod]
  · have hT'eq : T' = T := Finset.erase_eq_of_notMem hnone
    have hInter : (⋂ o ∈ T, W o ⁻¹' s o) = pathV ⁻¹' C := by
      rw [← hT'eq, hT'inter, hB]
    have hProd : (∏ o ∈ T, P (W o ⁻¹' s o)) =
        ∏ i ∈ S, P (V i ⁻¹' s (some i)) := by
      rw [← hT'eq, hT'prod]
    rw [hInter, hProd, hB, hSprod]

/-- Tail-sum formula for the integral over a superlevel set of a nonnegative integer-valued
function. -/
private lemma node_setLIntegral_nat_eq_tsum_measure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {g : Ω → ℕ} (hg : AEMeasurable g P) (K : ℕ) :
    ∫⁻ ω in {ω | K ≤ g ω}, (g ω : ℝ≥0∞) ∂P =
      ∑' k : ℕ, P {ω | max K (k + 1) ≤ g ω} := by
  have hS : NullMeasurableSet {ω | K ≤ g ω} P :=
    hg.nullMeasurableSet_preimage measurableSet_Ici
  rw [← lintegral_indicator₀ hS (fun ω => (g ω : ℝ≥0∞))]
  have hpt : ∀ ω, ({ω | K ≤ g ω}.indicator (fun ω => (g ω : ℝ≥0∞))) ω =
      ∑' k : ℕ, ({ω | max K (k + 1) ≤ g ω}.indicator (fun _ => (1 : ℝ≥0∞))) ω := by
    intro ω
    by_cases hK : K ≤ g ω
    · have hfun : (fun k : ℕ => ({ω | max K (k + 1) ≤ g ω}.indicator (fun _ => (1 : ℝ≥0∞))) ω)
          = fun k : ℕ => if k < g ω then (1 : ℝ≥0∞) else 0 := by
        funext k
        rw [Set.indicator_apply]
        by_cases hk : k < g ω
        · have hm : ω ∈ {ω | max K (k + 1) ≤ g ω} := by
            simp only [Set.mem_ofPred_eq]; omega
          rw [ite_eq_left hm, ite_eq_left hk]
        · have hm : ω ∉ {ω | max K (k + 1) ≤ g ω} := by
            simp only [Set.mem_ofPred_eq]; omega
          rw [ite_eq_right hm, ite_eq_right hk]
      have hleft : ({ω | K ≤ g ω}.indicator (fun ω => (g ω : ℝ≥0∞))) ω = (g ω : ℝ≥0∞) := by
        rw [Set.indicator_apply]
        have hmem : ω ∈ {ω | K ≤ g ω} := hK
        exact ite_eq_left hmem
      rw [hleft, hfun, tsum_eq_sum (s := Finset.range (g ω)) ?_]
      · have hsum : (∑ k ∈ Finset.range (g ω), (if k < g ω then (1 : ℝ≥0∞) else 0))
            = ∑ k ∈ Finset.range (g ω), (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ite_eq_left_iff]
          intro h; exact absurd (Finset.mem_range.1 hk) h
        rw [hsum]
        simp
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        exact ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hk))
    · have hleft : ({ω | K ≤ g ω}.indicator (fun ω => (g ω : ℝ≥0∞))) ω = 0 := by
        rw [Set.indicator_apply]
        have hmem : ω ∉ {ω | K ≤ g ω} := hK
        exact ite_eq_right hmem
      rw [hleft]
      symm
      rw [ENNReal.tsum_eq_zero]
      intro k
      have hbad : ω ∉ {ω | max K (k + 1) ≤ g ω} := by
        simp only [Set.mem_ofPred_eq]; omega
      rw [Set.indicator_apply]
      exact ite_eq_right hbad
  rw [lintegral_congr hpt, lintegral_tsum]
  · refine tsum_congr fun k => ?_
    have h := lintegral_indicator_one₀ (μ := P) (s := {ω | max K (k + 1) ≤ g ω}) ?_
    · simpa [Set.indicator] using h
    · exact hg.nullMeasurableSet_preimage measurableSet_Ici
  · intro k
    exact aemeasurable_const.indicator₀ (hg.nullMeasurableSet_preimage measurableSet_Ici)

/-- Uniform integrability from domination of the tail probabilities by an integrable integer-valued
variable. -/
private lemma node_uniformIntegrable_of_nat_tail_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {f : ι → Ω → ℕ} {g : Ω → ℕ}
    (hf : ∀ i, AEMeasurable (f i) P) (hg : AEMeasurable g P)
    (hint : Integrable (fun ω => (g ω : ℝ)) P)
    (hdom : ∀ i (k : ℕ), P {ω | k ≤ f i ω} ≤ P {ω | k ≤ g ω}) :
    UniformIntegrable (fun i ω => (f i ω : ℝ)) 1 P := by
  have hfl : ∀ i, AEStronglyMeasurable (fun ω => (f i ω : ℝ)) P := fun i =>
    ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp_aemeasurable (hf i)).aestronglyMeasurable
  have hgE_ae : AEMeasurable (fun ω => (g ω : ℝ≥0∞)) P :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable hg
  have hgE_int : ∫⁻ ω, (g ω : ℝ≥0∞) ∂P < ∞ := by
    have h := hint.lintegral_lt_top
    have heq : (fun ω => ENNReal.ofReal ((g ω : ℝ))) = fun ω => (g ω : ℝ≥0∞) := by
      funext ω; exact ENNReal.ofReal_natCast (g ω)
    rwa [heq] at h
  -- tail integrals of g tend to 0
  have hlim : Tendsto (fun K : ℕ => ∫⁻ ω in {ω | K ≤ g ω}, (g ω : ℝ≥0∞) ∂P) atTop (𝓝 0) := by
    let F : ℕ → Ω → ℝ≥0∞ := fun K =>
      ({ω | K ≤ g ω}.indicator (fun ω => (g ω : ℝ≥0∞)))
    have hF_meas : ∀ᶠ K : ℕ in atTop, AEMeasurable (F K) P :=
      Eventually.of_forall fun K =>
        hgE_ae.indicator₀ (hg.nullMeasurableSet_preimage measurableSet_Ici)
    have h_bound : ∀ᶠ K : ℕ in atTop, ∀ᵐ ω ∂P, F K ω ≤ (g ω : ℝ≥0∞) :=
      Eventually.of_forall fun K => Eventually.of_forall fun ω =>
        Set.indicator_le_self _ _ ω
    have h_lim : ∀ᵐ ω ∂P, Tendsto (fun K => F K ω) atTop (𝓝 (0 : ℝ≥0∞)) := by
      refine Eventually.of_forall fun ω => ?_
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
      filter_upwards [eventually_gt_atTop (g ω)] with K hK
      have hnot : ω ∉ {ω | K ≤ g ω} := by
        simp only [Set.mem_ofPred_eq, not_le]; exact hK
      simp [F, hnot]
    have hlimF : Tendsto (fun K : ℕ => ∫⁻ ω, F K ω ∂P) atTop (𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P)) :=
      tendsto_lintegral_filter_of_dominated_convergence' (μ := P)
        (F := F) (f := fun _ => (0 : ℝ≥0∞)) (bound := fun ω => (g ω : ℝ≥0∞))
        hF_meas h_bound hgE_int.ne h_lim
    simp only [lintegral_zero] at hlimF
    refine hlimF.congr' (Eventually.of_forall fun K => ?_)
    have h := lintegral_indicator₀ (μ := P) (s := {ω | K ≤ g ω})
      (hg.nullMeasurableSet_preimage measurableSet_Ici) (fun ω => (g ω : ℝ≥0∞))
    simpa [F] using h
  have hmain : ∀ ε > 0, ∃ C : ℝ≥0, ∀ i,
      eLpNorm ({ω | C ≤ ‖(f i ω : ℝ)‖₊}.indicator (fun ω => (f i ω : ℝ))) 1 P ≤ ε := by
    intro ε hε
    have hev : ∀ᶠ K : ℕ in atTop,
        ∫⁻ ω in {ω | K ≤ g ω}, (g ω : ℝ≥0∞) ∂P ≤ ε :=
      (ENNReal.tendsto_nhds_zero.1 hlim) ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    refine ⟨(K : ℝ≥0), fun i => ?_⟩
    let S : Set Ω := {ω | K ≤ f i ω}
    have hS : NullMeasurableSet S P :=
      (hf i).nullMeasurableSet_preimage measurableSet_Ici
    have hset : {ω | (K : ℝ≥0) ≤ ‖(f i ω : ℝ)‖₊} = S := by
      ext ω
      simp only [Set.mem_ofPred_eq, S, Real.nnnorm_natCast]
      exact Nat.cast_le
    rw [hset]
    have hsm : AEStronglyMeasurable (S.indicator (fun ω => (f i ω : ℝ))) P :=
      (hfl i).indicator₀ hS
    calc eLpNorm (S.indicator (fun ω => (f i ω : ℝ))) 1 P
        = ∫⁻ ω, ‖(S.indicator (fun ω => (f i ω : ℝ))) ω‖ₑ ∂P :=
          eLpNorm_one_eq_lintegral_enorm hsm
      _ = ∫⁻ ω, ENNReal.ofReal ‖(S.indicator (fun ω => (f i ω : ℝ))) ω‖ ∂P := by
          refine lintegral_congr fun ω => ?_
          simp [Real.enorm_eq_ofReal_abs]
      _ = ∫⁻ ω, S.indicator (fun ω => (f i ω : ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hmem : ω ∈ S
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
            simp
      _ = ∫⁻ ω in S, (f i ω : ℝ≥0∞) ∂P :=
          lintegral_indicator₀ hS (fun ω => (f i ω : ℝ≥0∞))
      _ = ∑' j : ℕ, P {ω | max K (j + 1) ≤ f i ω} :=
          node_setLIntegral_nat_eq_tsum_measure (hf i) K
      _ ≤ ∑' j : ℕ, P {ω | max K (j + 1) ≤ g ω} :=
          ENNReal.tsum_le_tsum fun j => hdom i (max K (j + 1))
      _ = ∫⁻ ω in {ω | K ≤ g ω}, (g ω : ℝ≥0∞) ∂P :=
          (node_setLIntegral_nat_eq_tsum_measure hg K).symm
      _ ≤ ε := hK K le_rfl
  exact uniformIntegrable_of le_rfl (by simp) (fun i => hfl i) hmain

/-- A translate of a bounded set is bounded. -/
private lemma node_isBounded_image_add {E : Type*} [NormedAddCommGroup E] {B : Set E}
    (hbdd : Bornology.IsBounded B) (x : E) :
    Bornology.IsBounded ((fun y : E => y + x) '' B) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R + ‖x‖)).subset ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y + x‖ ≤ ‖y‖ + ‖x‖ := norm_add_le y x
    _ ≤ R + ‖x‖ := by linarith

/-- First-entrance tail domination: the occupation of every translate of `B` is stochastically
dominated by the occupation of a fixed ball by the zero-start walk. -/
private lemma node_tail_bound_occupation_translate {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P)
    {B : Set E} (hB : MeasurableSet B) (hbdd : Bornology.IsBounded B) :
    ∃ D : Set E, MeasurableSet D ∧ Bornology.IsBounded D ∧ (0 : E) ∈ D ∧
      (∀ b1 ∈ B, ∀ b2 ∈ B, b1 - b2 ∈ D) ∧
      (∀ x (k : ℕ), 1 ≤ k →
        P {ω | (k : ℝ≥0∞) ≤ occupationMeasure X ω ((fun y => y + x) '' B)} ≤
          P {ω | (k : ℝ≥0∞) ≤ occupationMeasure (fun n ω => X n ω - X 0 ω) ω D}) := by
  classical
  -- measurable step laws and initial law
  obtain ⟨hX0law, ξ, hξi, hξlaw, hX0ind, hsum⟩ := (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum).1 hX
  let Um : Ω → E := (hX0law.aemeasurable).mk (X 0)
  let Vm : ℕ → Ω → E := fun n => (hξlaw n).aemeasurable.mk (ξ n)
  have hUm_eq : X 0 =ᵐ[P] Um := (hX0law.aemeasurable).ae_eq_mk
  have hVm_eq : ∀ n, ξ n =ᵐ[P] Vm n := fun n => (hξlaw n).aemeasurable.ae_eq_mk
  have hVm_eq_all : ∀ᵐ ω ∂P, ∀ n, ξ n ω = Vm n ω := ae_all_iff.2 hVm_eq
  let X'' : ℕ → Ω → E := fun n ω => Um ω + ∑ k ∈ Finset.range n, Vm k ω
  have hXX'' : ∀ᵐ ω ∂P, ∀ n, X n ω = X'' n ω := by
    filter_upwards [hsum, hUm_eq, hVm_eq_all] with ω hs hu hv
    intro n
    rw [hs n, hu]
    congr 1
    refine Finset.sum_congr rfl fun k _ => hv k
  have hoccXX'' : ∀ᵐ ω ∂P, occupationMeasure X ω = occupationMeasure X'' ω := by
    filter_upwards [hXX''] with ω hω
    simp only [occupationMeasure]
    congr 1
    funext n
    rw [hω n]
  have hXm : ∀ n, AEMeasurable (X n) P := by
    let Y0 : ℕ → Ω → E := fun n ω => X n ω - X 0 ω
    have hY0 : IsRandomWalk Y0 P := hX.isRandomWalk_sub
    intro n
    have hYn : AEMeasurable (fun ω => X n ω - X 0 ω) P :=
      Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY0 n
    have heq : X n =ᵐ[P] fun ω => X 0 ω + (X n ω - X 0 ω) :=
      Eventually.of_forall fun ω => by abel_nf
    exact (hX0law.aemeasurable.add hYn).congr heq.symm
  let Y : ℕ → Ω → E := fun n ω => X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hYrel : ∀ᵐ ω ∂P, ∀ n, Y n ω = X'' n ω - X'' 0 ω := by
    filter_upwards [hXX''] with ω hω n
    simp only [Y]
    rw [hω n, hω 0]
  -- independence of measurable versions
  have hUm_ind : IndepFun Um (fun ω n => Vm n ω) P := by
    refine hX0ind.congr hUm_eq ?_
    filter_upwards [hVm_eq_all] with ω hω
    funext n
    exact hω n
  have hVm_ind : iIndepFun Vm P :=
    (iIndepFun_congr (f := fun n ω => ξ n ω) (g := fun n ω => Vm n ω) hVm_eq).1 hξi
  let W : Option ℕ → Ω → E := fun o ω => match o with | none => Um ω | some i => Vm i ω
  have hWmeas : ∀ o, Measurable (W o) := by
    intro o
    cases o with
    | none => simpa [W, Um] using (hX0law.aemeasurable).measurable_mk
    | some i => simpa [W, Vm] using (hξlaw i).aemeasurable.measurable_mk
  have hWind : iIndepFun W P := node_iIndepFun_option_of_indep hUm_ind hVm_ind
  let mW : Option ℕ → MeasurableSpace Ω := fun o => MeasurableSpace.comap (W o) inferInstance
  have hmWle : ∀ o, mW o ≤ m := fun o => (hWmeas o).comap_le
  have hmi : iIndep mW P := hWind.iIndep
  -- the dominating set D
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  let rD : ℝ := 2 * max R 0 + 1
  let D : Set E := Metric.closedBall 0 rD
  have hDmeas : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDbdd : Bornology.IsBounded D := Metric.isBounded_closedBall
  have hD0 : (0 : E) ∈ D := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [rD]
    have : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    norm_num
    linarith
  have hBD : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 - b2 ∈ D := by
    intro b1 hb1 b2 hb2
    have h1 : ‖b1‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hb1
    have h2 : ‖b2‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hb2
    rw [Metric.mem_closedBall, dist_zero_right]
    have h3 : ‖b1 - b2‖ ≤ ‖b1‖ + ‖b2‖ := norm_sub_le b1 b2
    have hR0 : R ≤ max R 0 := le_max_left _ _
    have hpos : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    simp only [rD]
    linarith
  refine ⟨D, hDmeas, hDbdd, hD0, hBD, ?_⟩
  intro x k hk
  -- measurability of A_x
  let A : Set E := (fun y => y + x) '' B
  have hAmeas : MeasurableSet A := by
    rw [show A = (fun y => y + x) '' B from rfl, Set.image_add_right]
    exact (continuous_add_const (-x)).measurable hB
  -- past and tail filtrations for each time n
  let SPast : ℕ → Set (Option ℕ) := fun n o =>
    match o with | none => True | some i => i < n
  let STail : ℕ → Set (Option ℕ) := fun n o =>
    match o with | none => False | some i => n ≤ i
  let Past : ℕ → MeasurableSpace Ω := fun n => ⨆ o ∈ SPast n, mW o
  let Tail : ℕ → MeasurableSpace Ω := fun n => ⨆ o ∈ STail n, mW o
  have hPast_le (n : ℕ) : Past n ≤ m := iSup₂_le fun o _ => hmWle o
  have hTail_le (n : ℕ) : Tail n ≤ m := iSup₂_le fun o _ => hmWle o
  have hIndep (n : ℕ) : Indep (Past n) (Tail n) P := by
    refine indep_iSup_of_disjoint (S := SPast n) (T := STail n) hmWle hmi ?_
    rw [Set.disjoint_left]
    intro o ho1 ho2
    cases o with
    | none => exact ho2
    | some i =>
        have h1 : i < n := ho1
        have h2 : n ≤ i := ho2
        exact not_lt_of_ge h2 h1
  have hUm_Past (n : ℕ) : Measurable[Past n] Um := by
    rw [measurable_iff_comap_le]
    have hle : mW none ≤ Past n :=
      le_iSup₂ (f := fun o (_ : o ∈ SPast n) => mW o) none (by trivial)
    simpa [mW, W] using hle
  have hVm_Past (n i : ℕ) (hi : i < n) : Measurable[Past n] (Vm i) := by
    rw [measurable_iff_comap_le]
    have hle : mW (some i) ≤ Past n :=
      le_iSup₂ (f := fun o (_ : o ∈ SPast n) => mW o) (some i) (by
        have hmem : some i ∈ SPast n := hi
        exact hmem)
    simpa [mW, W] using hle
  have hX''_Past (n j : ℕ) (hj : j ≤ n) : Measurable[Past n] (X'' j) := by
    refine Measurable.add (m := Past n) (hUm_Past n) ?_
    refine Finset.measurable_sum (m := Past n) _ fun i hi => ?_
    exact hVm_Past n i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hVm_Tail (n i : ℕ) (hi : n ≤ i) : Measurable[Tail n] (Vm i) := by
    rw [measurable_iff_comap_le]
    have hle : mW (some i) ≤ Tail n :=
      le_iSup₂ (f := fun o (_ : o ∈ STail n) => mW o) (some i) (by
        have hmem : some i ∈ STail n := hi
        exact hmem)
    simpa [mW, W] using hle
  let Z : ℕ → ℕ → Ω → E := fun n j ω => X'' (n + j) ω - X'' n ω
  have hZ_Tail (n j : ℕ) : Measurable[Tail n] (Z n j) := by
    have hsumZ : Z n j = fun ω => ∑ i ∈ Finset.range j, Vm (n + i) ω := by
      funext ω
      simp only [Z, X'']
      rw [Finset.sum_range_add]
      abel_nf
    rw [hsumZ]
    refine Finset.measurable_sum (m := Tail n) _ fun i _ => ?_
    exact hVm_Tail n (n + i) (Nat.le_add_right n i)
  let T : ℕ → Set Ω := fun n => {ω | X'' n ω ∈ A ∧ ∀ j < n, X'' j ω ∉ A}
  have hT_Past (n : ℕ) : MeasurableSet[Past n] (T n) := by
    have heq : T n = (X'' n ⁻¹' A) ∩ ⋂ j ∈ Finset.range n, (X'' j ⁻¹' A)ᶜ := by
      ext ω
      simp [T, Finset.mem_range]
    rw [heq]
    refine MeasurableSet.inter ((hX''_Past n n le_rfl) hAmeas) ?_
    refine MeasurableSet.biInter (Set.to_countable _) fun j hj => ?_
    exact (((hX''_Past n j (Nat.le_of_lt (Finset.mem_range.1 hj))) hAmeas)).compl
  have hT_meas (n : ℕ) : MeasurableSet (T n) := hPast_le n (T n) (hT_Past n)
  let ζZ : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' j : ℕ, D.indicator (fun _ => (1 : ℝ≥0∞)) (Z n j ω)
  have hζZ_Tail (n : ℕ) : Measurable[Tail n] (ζZ n) := by
    let _ : MeasurableSpace Ω := Tail n
    refine Measurable.tsum fun j => ?_
    have hind : Measurable (D.indicator (fun _ : E => (1 : ℝ≥0∞))) :=
      Measurable.indicator (m := inferInstance) measurable_const hDmeas
    exact Measurable.comp hind (hZ_Tail n j)
  let F : ℕ → Set Ω := fun n => {ω | (k : ℝ≥0∞) ≤ ζZ n ω}
  have hF_Tail (n : ℕ) : MeasurableSet[Tail n] (F n) :=
    (hζZ_Tail n) measurableSet_Ici
  have hF_meas (n : ℕ) : MeasurableSet (F n) := hTail_le n (F n) (hF_Tail n)
  -- probability of the future event does not depend on n
  let occEvent : Set (ℕ → E) :=
    {z | (k : ℝ≥0∞) ≤ ∑' j : ℕ, D.indicator (fun _ => (1 : ℝ≥0∞)) (z j)}
  have hoccEvent_meas : MeasurableSet occEvent := by
    have hf : Measurable (fun z : ℕ → E => ∑' j : ℕ, D.indicator (fun _ => (1 : ℝ≥0∞)) (z j)) := by
      refine Measurable.tsum fun j => ?_
      have hset : MeasurableSet {z : ℕ → E | z j ∈ D} := (measurable_pi_apply j) hDmeas
      exact Measurable.indicator measurable_const hset
    exact hf measurableSet_Ici
  have hFprob (n : ℕ) : P (F n) = P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := by
    have hZpath : (fun ω j => Y (n + j) ω - Y n ω) =ᵐ[P] (fun ω j => Z n j ω) := by
      filter_upwards [hYrel] with ω hω
      funext j
      simp only [Z]
      rw [hω (n + j), hω n]
      abel_nf
    have hZident : IdentDistrib (fun ω j => Z n j ω) (fun ω j => Y j ω) P P :=
      Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (Kallenberg.Internal.RandomWalk.identDistrib_shift hY n)
        hZpath (EventuallyEq.refl _ _)
    have h1 : F n = (fun ω j => Z n j ω) ⁻¹' occEvent := by
      ext ω
      simp [F, ζZ, occEvent]
    have h2 : {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} =
        (fun ω j => Y j ω) ⁻¹' occEvent := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, occEvent]
      rw [occupationMeasure_apply_eq_tsum_indicator (X := Y) (D := D) ω hDmeas]
    rw [h1, h2]
    exact hZident.measure_mem_eq hoccEvent_meas
  -- pointwise domination on the first-hit event
  have hbound_T (n : ℕ) : ∀ ω ∈ T n, occupationMeasure X'' ω A ≤ ζZ n ω := by
    intro ω hω
    rw [occupationMeasure_apply_eq_tsum_indicator (X := X'') (D := A) ω hAmeas]
    dsimp [ζZ]
    rw [← ENNReal.summable.sum_add_tsum_nat_add'
      (f := fun m => A.indicator (fun _ => (1 : ℝ≥0∞)) (X'' m ω)) (k := n)]
    have h0 : (∑ m ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ≥0∞)) (X'' m ω)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hnot : X'' m ω ∉ A := hω.2 m (Finset.mem_range.1 hm)
      simp [Set.indicator, hnot]
    rw [h0, zero_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [Nat.add_comm j n]
    by_cases hmem : X'' (n + j) ω ∈ A
    · have hmemD : Z n j ω ∈ D := by
        obtain ⟨b1, hb1, hEq1⟩ := hmem
        obtain ⟨b0, hb0, hEq0⟩ := hω.1
        have hEq1' : X'' (n + j) ω = b1 + x := hEq1.symm
        have hEq0' : X'' n ω = b0 + x := hEq0.symm
        have hz : Z n j ω = b1 - b0 := by
          simp only [Z]
          rw [hEq1', hEq0']
          abel_nf
        rw [hz]
        exact hBD b1 hb1 b0 hb0
      simp [Set.indicator, hmemD, hmem]
    · simp [Set.indicator, hmem]
  let G : Set Ω := {ω | (k : ℝ≥0∞) ≤ occupationMeasure X'' ω A}
  have hG_sub : G ⊆ ⋃ n, T n ∩ F n := by
    intro ω hω
    have hex : ∃ m, X'' m ω ∈ A := by
      by_contra hno
      have hno' : ∀ m, X'' m ω ∉ A := fun m hm => hno ⟨m, hm⟩
      have hzero : occupationMeasure X'' ω A = 0 := by
        rw [occupationMeasure_apply_eq_tsum_indicator (X := X'') (D := A) ω hAmeas]
        simp [Set.indicator, hno']
      have hk1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
      have hbad : (1 : ℝ≥0∞) ≤ 0 := hk1.trans (by simpa [G, hzero] using hω)
      exact absurd hbad (by norm_num)
    classical
    let m0 := Nat.find hex
    have hm0 : X'' m0 ω ∈ A := Nat.find_spec hex
    have hm0min : ∀ j < m0, X'' j ω ∉ A := fun j hj => Nat.find_min hex hj
    have hmemT : ω ∈ T m0 := ⟨hm0, hm0min⟩
    have hmemF : ω ∈ F m0 := hω.trans (hbound_T m0 ω hmemT)
    exact Set.mem_iUnion.2 ⟨m0, hmemT, hmemF⟩
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have hTsum_le_one : (∑' n : ℕ, P (T n)) ≤ 1 := by
    have hU : P (⋃ n, T n) = ∑' n, P (T n) := measure_iUnion hT_disj hT_meas
    calc ∑' n : ℕ, P (T n) = P (⋃ n, T n) := hU.symm
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hPair_disj : Pairwise (Function.onFun Disjoint fun n => T n ∩ F n) :=
    fun i j hij => (hT_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hPair_meas : ∀ n, MeasurableSet (T n ∩ F n) := fun n => (hT_meas n).inter (hF_meas n)
  have hUnion_measure : P (⋃ n, T n ∩ F n) = ∑' n, P (T n ∩ F n) :=
    measure_iUnion hPair_disj hPair_meas
  have hFinal'' : P G ≤ P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := by
    calc P G ≤ P (⋃ n, T n ∩ F n) := measure_mono hG_sub
      _ = ∑' n, P (T n ∩ F n) := hUnion_measure
      _ = ∑' n, P (T n) * P (F n) := by
            refine tsum_congr fun n => ?_
            exact (Indep_iff _ _ _).1 (hIndep n) (T n) (F n) (hT_Past n) (hF_Tail n)
      _ = ∑' n, P (T n) * P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := by
            refine tsum_congr fun n => ?_
            rw [hFprob n]
      _ = (∑' n, P (T n)) * P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} :=
            ENNReal.tsum_mul_right
      _ ≤ 1 * P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := by
            gcongr
      _ = P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := one_mul _
  have hG_eq : P {ω | (k : ℝ≥0∞) ≤ occupationMeasure X ω A} =
      P {ω | (k : ℝ≥0∞) ≤ occupationMeasure X'' ω A} := by
    apply measure_congr
    filter_upwards [hoccXX''] with ω hω
    rw [hω]
  rw [hG_eq]
  exact hFinal''

/-- A finite occupation measure has a natural-number value. -/
private lemma node_exists_nat_of_lt_top {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {D : Set E} (hD : MeasurableSet D) {ω : Ω}
    (h : occupationMeasure X ω D < ∞) :
    ∃ N : ℕ, occupationMeasure X ω D = (N : ℝ≥0∞) := by
  have hcard : ({j : ℕ | X j ω ∈ D}.encard : ℝ≥0∞) < ⊤ := by
    simpa [Kallenberg.occupationMeasure_apply (Ω := Ω) (E := E) X ω hD] using h
  have hfin_enc : ({j : ℕ | X j ω ∈ D}.encard : ℕ∞) < ⊤ :=
    ENat.toENNReal_lt_top.mp hcard
  obtain ⟨N, hN⟩ := (Set.encard_lt_top_iff.mp hfin_enc).exists_encard_eq_coe
  refine ⟨N, ?_⟩
  rw [Kallenberg.occupationMeasure_apply (Ω := Ω) (E := E) X ω hD, hN]
  simp

/-- Comparing a natural number with the floor of the real value of a natural-valued `ℝ≥0∞`. -/
private lemma node_nat_le_floor_toReal_iff {a : ℝ≥0∞} {k : ℕ}
    (h : ∃ N : ℕ, a = (N : ℝ≥0∞)) :
    k ≤ ⌊a.toReal⌋₊ ↔ (k : ℝ≥0∞) ≤ a := by
  obtain ⟨N, rfl⟩ := h
  simp only [ENNReal.toReal_natCast, Nat.floor_natCast]
  exact_mod_cast Iff.rfl

/-- [kallenberg2021], Lemma 12.23: let `X` be a transient random walk in `ℝᵈ` with any initial law,
with occupation measure `ξ`, and let `B` be a bounded Borel set. Almost surely `ξ (B + x)` is finite
for all `x`, and the variables `ξ (B + x)`, `x ∈ ℝᵈ`, are uniformly integrable. -/
theorem uniformIntegrable_occupationMeasure_translate {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {μ ν : Measure E}
    (hX : IsRandomWalkFrom X μ ν P) (htr : IsTransientWalk X P)
    {B : Set E} (hB : MeasurableSet B) (hbdd : Bornology.IsBounded B) :
    (∀ᵐ ω ∂P, ∀ x, occupationMeasure X ω ((fun y ↦ y + x) '' B) < ∞) ∧
      (∀ x, AEStronglyMeasurable (fun ω ↦ (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) P) ∧
      UniformIntegrable (fun (x : E) ω ↦ (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) 1 P := by
  classical
  let Y : ℕ → Ω → E := fun n ω => X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have htrY : IsTransientWalk Y P :=
    ((isTransientWalk_iff_sub_and_isBoundedlyFinite hX).1).1 htr
  obtain ⟨D, hDmeas, hDbdd, hD0, hBD, htail⟩ :=
    node_tail_bound_occupation_translate hX hB hbdd
  -- a.e. finiteness
  have hfin : ∀ᵐ ω ∂P, ∀ x, occupationMeasure X ω ((fun y ↦ y + x) '' B) < ∞ := by
    filter_upwards [(Kallenberg.isTransientWalk_iff_ae_isBoundedlyFinite (X := X) (P := P)).1 htr]
      with ω hω x
    exact hω.measure_lt_top_of_isBounded (node_isBounded_image_add hbdd x)
  -- measurability
  have hXm : ∀ n, AEMeasurable (X n) P := by
    intro n
    have hYn : AEMeasurable (fun ω => X n ω - X 0 ω) P :=
      Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY n
    have heq : X n =ᵐ[P] fun ω => X 0 ω + (X n ω - X 0 ω) :=
      Eventually.of_forall fun ω => by abel_nf
    exact (hX.hasLaw_zero.aemeasurable.add hYn).congr heq.symm
  have hXocc : AEMeasurable (occupationMeasure X) P :=
    aemeasurable_occupationMeasure hXm
  have hAmeas (x : E) : MeasurableSet ((fun y ↦ y + x) '' B) := by
    rw [Set.image_add_right]
    exact (continuous_add_const (-x)).measurable hB
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun ω => (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) P := by
    intro x
    have hval : AEMeasurable (fun ω => occupationMeasure X ω ((fun y ↦ y + x) '' B)) P :=
      (Measure.measurable_coe (hAmeas x)).comp_aemeasurable hXocc
    exact (ENNReal.measurable_toReal.comp_aemeasurable hval).aestronglyMeasurable
  -- finiteness and integrability of the dominating occupation count
  have hYoccm : ∀ n, AEMeasurable (Y n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY n
  have hYocc : AEMeasurable (occupationMeasure Y) P :=
    aemeasurable_occupationMeasure hYoccm
  have hYocc_fin : ∀ᵐ ω ∂P, occupationMeasure Y ω D < ∞ := by
    filter_upwards [(Kallenberg.isTransientWalk_iff_ae_isBoundedlyFinite (X := Y) (P := P)).1 htrY]
      with ω hω
    exact hω.measure_lt_top_of_isBounded hDbdd
  have hYbf : (occupationIntensity Y P).IsBoundedlyFinite :=
    ((Kallenberg.isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hY).2).1 htrY
  have hYint_fin : ∫⁻ ω, occupationMeasure Y ω D ∂P < ∞ := by
    have hlint := (Kallenberg.lintegral_occupationIntensity (X := Y) (P := P) hYoccm).1
      (D.indicator (1 : E → ℝ≥0∞))
      (Measurable.indicator measurable_const hDmeas)
    have h1 : ∫⁻ x, (D.indicator (1 : E → ℝ≥0∞)) x ∂occupationIntensity Y P =
        (occupationIntensity Y P) D := by simpa using lintegral_indicator_one hDmeas
    have h2 : ∫⁻ ω, ∫⁻ x, (D.indicator (1 : E → ℝ≥0∞)) x ∂occupationMeasure Y ω ∂P =
        ∫⁻ ω, occupationMeasure Y ω D ∂P := by
      refine lintegral_congr fun ω => ?_
      simpa using lintegral_indicator_one (μ := occupationMeasure Y ω) hDmeas
    rw [h1, h2] at hlint
    rw [← hlint]
    exact hYbf.measure_lt_top_of_isBounded hDbdd
  -- integer-valued versions
  let A : E → Set E := fun x => (fun y => y + x) '' B
  let fNat : E → Ω → ℕ := fun x ω => ⌊(occupationMeasure X ω (A x)).toReal⌋₊
  let gNat : Ω → ℕ := fun ω => ⌊(occupationMeasure Y ω D).toReal⌋₊
  have hf_ae : ∀ x, AEMeasurable (fNat x) P := by
    intro x
    have hval : AEMeasurable (fun ω => (occupationMeasure X ω (A x)).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable
        ((Measure.measurable_coe (hAmeas x)).comp_aemeasurable hXocc)
    exact Nat.measurable_floor.comp_aemeasurable hval
  have hg_ae : AEMeasurable gNat P := by
    have hval : AEMeasurable (fun ω => (occupationMeasure Y ω D).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable
        ((Measure.measurable_coe hDmeas).comp_aemeasurable hYocc)
    exact Nat.measurable_floor.comp_aemeasurable hval
  have hg_int : Integrable (fun ω => (gNat ω : ℝ)) P := by
    have hEsm : AEStronglyMeasurable (fun ω => (gNat ω : ℝ)) P :=
      ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp_aemeasurable hg_ae).aestronglyMeasurable
    have hnonneg : 0 ≤ᵐ[P] (fun ω => (gNat ω : ℝ)) :=
      Eventually.of_forall fun ω => Nat.cast_nonneg _
    refine (lintegral_ofReal_ne_top_iff_integrable hEsm hnonneg).1 ?_
    have heq : ∫⁻ ω, ENNReal.ofReal ((gNat ω : ℝ)) ∂P =
        ∫⁻ ω, occupationMeasure Y ω D ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hYocc_fin] with ω hfinω
      obtain ⟨N, hN⟩ := node_exists_nat_of_lt_top (X := Y) (D := D) hDmeas hfinω
      simp [gNat, hN]
    rw [heq]
    exact hYint_fin.ne
  -- tail domination
  have hgNat_dom : ∀ (x : E) (k : ℕ), P {ω | k ≤ fNat x ω} ≤ P {ω | k ≤ gNat ω} := by
    intro x k
    by_cases hk : k = 0
    · subst k
      simp
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hsetX : {ω | k ≤ fNat x ω} =ᵐ[P]
        {ω | (k : ℝ≥0∞) ≤ occupationMeasure X ω (A x)} := by
      filter_upwards [hfin] with ω hωfin
      have hex := node_exists_nat_of_lt_top (X := X) (D := A x) (hAmeas x) (hωfin x)
      simp only [fNat]
      exact propext (node_nat_le_floor_toReal_iff hex)
    have hsetY : {ω | k ≤ gNat ω} =ᵐ[P]
        {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := by
      filter_upwards [hYocc_fin] with ω hωfin
      have hex := node_exists_nat_of_lt_top (X := Y) (D := D) hDmeas hωfin
      simp only [gNat]
      exact propext (node_nat_le_floor_toReal_iff hex)
    calc P {ω | k ≤ fNat x ω}
        = P {ω | (k : ℝ≥0∞) ≤ occupationMeasure X ω (A x)} := measure_congr hsetX
      _ ≤ P {ω | (k : ℝ≥0∞) ≤ occupationMeasure Y ω D} := htail x k hk1
      _ = P {ω | k ≤ gNat ω} := (measure_congr hsetY).symm
  have hUI_nat : UniformIntegrable (fun x ω => (fNat x ω : ℝ)) 1 P :=
    node_uniformIntegrable_of_nat_tail_le hf_ae hg_ae hg_int hgNat_dom
  have hUI : UniformIntegrable (fun (x : E) ω =>
      (occupationMeasure X ω ((fun y ↦ y + x) '' B)).toReal) 1 P := by
    refine hUI_nat.ae_eq ?_
    intro x
    filter_upwards [hfin] with ω hωfin
    obtain ⟨N, hN⟩ := node_exists_nat_of_lt_top (X := X) (D := A x) (hAmeas x) (hωfin x)
    simp only [fNat]
    rw [hN, ENNReal.toReal_natCast, Nat.floor_natCast]
  exact ⟨hfin, hmeas, hUI⟩

