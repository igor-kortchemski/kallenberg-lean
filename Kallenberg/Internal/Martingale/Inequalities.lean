/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Auxiliary results ([kallenberg2021], 9.16, 9.17)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.OptionalSampling`.

The maximum inequalities are proved first over a finite set of times, by induction on its largest
element, then over a countable set of times by monotone limits, with thresholds that increase to the
given level. The norm inequality follows from the maximum inequality by the layer-cake formula,
applied to `P` and to the measure of density `|M t|` with respect to `P`, and Hölder's inequality.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### Maximum inequalities over a finite set of times -/

section Finite

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  {𝓕 : Filtration ι m} {X : ι → Ω → ℝ}

private theorem measurableSet_exists_gt (hX : StronglyAdapted 𝓕 X) (a : ℝ) {u : ι} (F : Finset ι)
    (hF : ∀ t ∈ F, t ≤ u) : MeasurableSet[𝓕 u] {ω | ∃ t ∈ F, a < X t ω} := by
  have h : {ω | ∃ t ∈ F, a < X t ω} = ⋃ t ∈ F, {ω | a < X t ω} := by ext; simp
  rw [h]
  exact Finset.measurableSet_biUnion F fun t ht ↦
    𝓕.mono (hF t ht) _ ((hX t).measurable measurableSet_Ioi)

private theorem measurableSet_exists_lt (hX : StronglyAdapted 𝓕 X) (a : ℝ) {u : ι} (F : Finset ι)
    (hF : ∀ t ∈ F, t ≤ u) : MeasurableSet[𝓕 u] {ω | ∃ t ∈ F, X t ω < a} := by
  have h : {ω | ∃ t ∈ F, X t ω < a} = ⋃ t ∈ F, {ω | X t ω < a} := by ext; simp
  rw [h]
  exact Finset.measurableSet_biUnion F fun t ht ↦
    𝓕.mono (hF t ht) _ ((hX t).measurable measurableSet_Iio)

variable [IsFiniteMeasure P]

/-- [kallenberg2021], Theorem 9.16 (i), over a finite set of times and with a strict threshold: the
upper maximum inequality for a sub-martingale. -/
theorem mul_measureReal_exists_gt_le (hX : Submartingale X 𝓕 P) (a : ℝ) {u : ι} (F : Finset ι)
    (hF : ∀ t ∈ F, t ≤ u) :
    a * P.real {ω | ∃ t ∈ F, a < X t ω} ≤ ∫ ω in {ω | ∃ t ∈ F, a < X t ω}, X u ω ∂P := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert t F hlt ih =>
    have htu : t ≤ u := hF t (Finset.mem_insert_self t F)
    have hA := measurableSet_exists_gt hX.stronglyAdapted a F fun s hs ↦ (hlt s hs).le
    have ih := ih fun s hs ↦ hF s (Finset.mem_insert_of_mem hs)
    set A : Set Ω := {ω | ∃ s ∈ F, a < X s ω} with hAdef
    have hC : MeasurableSet[𝓕 t] (Aᶜ ∩ {ω | a < X t ω}) :=
      hA.compl.inter ((hX.stronglyAdapted t).measurable measurableSet_Ioi)
    have hCm := 𝓕.le t _ hC
    have hset : {ω | ∃ s ∈ insert t F, a < X s ω} = A ∪ (Aᶜ ∩ {ω | a < X t ω}) := by
      ext ω
      by_cases h : ω ∈ A
      · simp only [Set.mem_union, h, true_or, iff_true]
        obtain ⟨s, hs, hs'⟩ := h
        exact ⟨s, Finset.mem_insert_of_mem hs, hs'⟩
      · have h' : ¬ ∃ s ∈ F, a < X s ω := h
        simp only [Set.mem_union, h, false_or, Set.mem_inter_iff, Set.mem_compl_iff,
          not_false_eq_true, true_and, Set.mem_ofPred_eq, Finset.exists_mem_insert, h', or_false]
    have hdisj : Disjoint A (Aᶜ ∩ {ω | a < X t ω}) :=
      disjoint_compl_right.mono_right Set.inter_subset_left
    have h1 : a * P.real (Aᶜ ∩ {ω | a < X t ω}) ≤ ∫ ω in Aᶜ ∩ {ω | a < X t ω}, X t ω ∂P := by
      have : ∫ _ in Aᶜ ∩ {ω | a < X t ω}, a ∂P ≤ ∫ ω in Aᶜ ∩ {ω | a < X t ω}, X t ω ∂P :=
        setIntegral_mono_on (integrable_const a).integrableOn (hX.integrable t).integrableOn hCm
          fun ω hω ↦ le_of_lt hω.2
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have h2 := hX.setIntegral_le htu hC
    rw [hset, measureReal_union hdisj hCm, setIntegral_union hdisj hCm
      (hX.integrable u).integrableOn (hX.integrable u).integrableOn]
    linarith

/-- [kallenberg2021], proof of Theorem 9.16 (ii), over a finite set of times and with a strict
threshold: the lower maximum inequality for a sub-martingale. -/
theorem integral_add_mul_measureReal_exists_lt_le (hX : Submartingale X 𝓕 P) (a : ℝ) {v u : ι}
    (hvu : v ≤ u) (F : Finset ι) (hv : ∀ t ∈ F, v ≤ t) (hF : ∀ t ∈ F, t ≤ u) :
    ∫ ω, X v ω ∂P + a * P.real {ω | ∃ t ∈ F, X t ω < -a} ≤
      ∫ ω in {ω | ∃ t ∈ F, X t ω < -a}ᶜ, X u ω ∂P := by
  induction F using Finset.induction_on_max generalizing u with
  | empty =>
    have h := hX.setIntegral_le hvu MeasurableSet.univ
    simpa using h
  | insert t F hlt ih =>
    have htu : t ≤ u := hF t (Finset.mem_insert_self t F)
    have hB := measurableSet_exists_lt hX.stronglyAdapted (-a) F fun s hs ↦ (hlt s hs).le
    have ih := ih (hv t (Finset.mem_insert_self t F))
      (fun s hs ↦ hv s (Finset.mem_insert_of_mem hs)) fun s hs ↦ (hlt s hs).le
    set B : Set Ω := {ω | ∃ s ∈ F, X s ω < -a} with hBdef
    have hT : MeasurableSet[𝓕 t] {ω | X t ω < -a} :=
      (hX.stronglyAdapted t).measurable measurableSet_Iio
    have hC : MeasurableSet[𝓕 t] (Bᶜ ∩ {ω | X t ω < -a}) := hB.compl.inter hT
    have hD : MeasurableSet[𝓕 t] (Bᶜ \ {ω | X t ω < -a}) := hB.compl.diff hT
    have hCm := 𝓕.le t _ hC
    have hset : {ω | ∃ s ∈ insert t F, X s ω < -a} = B ∪ (Bᶜ ∩ {ω | X t ω < -a}) := by
      ext ω
      by_cases h : ω ∈ B
      · simp only [Set.mem_union, h, true_or, iff_true]
        obtain ⟨s, hs, hs'⟩ := h
        exact ⟨s, Finset.mem_insert_of_mem hs, hs'⟩
      · have h' : ¬ ∃ s ∈ F, X s ω < -a := h
        simp only [Set.mem_union, h, false_or, Set.mem_inter_iff, Set.mem_compl_iff,
          not_false_eq_true, true_and, Set.mem_ofPred_eq, Finset.exists_mem_insert, h', or_false]
    have hcompl : (B ∪ (Bᶜ ∩ {ω | X t ω < -a}))ᶜ = Bᶜ \ {ω | X t ω < -a} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint B (Bᶜ ∩ {ω | X t ω < -a}) :=
      disjoint_compl_right.mono_right Set.inter_subset_left
    have h1 : ∫ ω in Bᶜ ∩ {ω | X t ω < -a}, X t ω ∂P ≤ -a * P.real (Bᶜ ∩ {ω | X t ω < -a}) := by
      have : ∫ ω in Bᶜ ∩ {ω | X t ω < -a}, X t ω ∂P ≤ ∫ _ in Bᶜ ∩ {ω | X t ω < -a}, -a ∂P :=
        setIntegral_mono_on (hX.integrable t).integrableOn (integrable_const (-a)).integrableOn hCm
          fun ω hω ↦ le_of_lt hω.2
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have h2 := hX.setIntegral_le htu hD
    have h3 := integral_inter_add_sdiff (s := Bᶜ) (𝓕.le t _ hT) (hX.integrable t).integrableOn
    rw [hset, measureReal_union hdisj hCm, hcompl]
    linarith

/-- [kallenberg2021], proof of Theorem 9.16 (ii), over a finite set of times between `v` and `u` and
with a strict threshold: the maximum inequality for the absolute value of a sub-martingale. -/
theorem mul_measureReal_exists_abs_gt_le (hX : Submartingale X 𝓕 P) {a : ℝ} (ha : 0 ≤ a) {v u : ι}
    (hvu : v ≤ u) (F : Finset ι) (hv : ∀ t ∈ F, v ≤ t) (hF : ∀ t ∈ F, t ≤ u) :
    a * P.real {ω | ∃ t ∈ F, a < |X t ω|} ≤ 2 * ∫ ω, |X u ω| ∂P + ∫ ω, |X v ω| ∂P := by
  have h1 := mul_measureReal_exists_gt_le hX a F hF
  have h2 := integral_add_mul_measureReal_exists_lt_le hX a hvu F hv hF
  have hsub : {ω | ∃ t ∈ F, a < |X t ω|} ⊆
      {ω | ∃ t ∈ F, a < X t ω} ∪ {ω | ∃ t ∈ F, X t ω < -a} := by
    rintro ω ⟨t, ht, h⟩
    rcases lt_abs.1 h with h | h
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, by linarith⟩
  have h3 : P.real {ω | ∃ t ∈ F, a < |X t ω|} ≤
      P.real {ω | ∃ t ∈ F, a < X t ω} + P.real {ω | ∃ t ∈ F, X t ω < -a} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h4 (s : Set Ω) : ∫ ω in s, X u ω ∂P ≤ ∫ ω, |X u ω| ∂P :=
    (integral_mono (hX.integrable u).integrableOn (hX.integrable u).abs.integrableOn
      fun ω ↦ le_abs_self _).trans
      (setIntegral_le_integral (hX.integrable u).abs (Eventually.of_forall fun ω ↦ abs_nonneg _))
  have h5 : -∫ ω, X v ω ∂P ≤ ∫ ω, |X v ω| ∂P :=
    (neg_le_abs _).trans abs_integral_le_integral_abs
  have h6 := mul_le_mul_of_nonneg_left h3 ha
  have h7 := h4 {ω | ∃ t ∈ F, a < X t ω}
  have h8 := h4 {ω | ∃ t ∈ F, X t ω < -a}ᶜ
  linarith

end Finite

/-! ### Suprema over a countable set of times -/

section Countable

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}

omit [Countable ι] in
private theorem le_iSup_ereal_iff {f : ι → ℝ} {r : ℝ} {u : ι} :
    (r : EReal) ≤ ⨆ t ≤ u, (f t : EReal) ↔ ∀ a < r, ∃ t ≤ u, a < f t := by
  constructor
  · intro h a ha
    have h' := lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ha) h
    simp only [lt_iSup_iff, EReal.coe_lt_coe_iff, exists_prop] at h'
    exact h'
  · intro h
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨a, hba, har⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    obtain ⟨t, ht, hat⟩ := h a (EReal.coe_lt_coe_iff.1 har)
    exact (hba.trans (EReal.coe_lt_coe_iff.2 hat)).le.trans
      (le_iSup₂ (f := fun t (_ : t ≤ u) ↦ (f t : EReal)) t ht)

omit [Countable ι] in
private theorem le_iSup_enorm_iff {f : ι → ℝ} {r : ℝ≥0} {u : ι} :
    (r : ℝ≥0∞) ≤ ⨆ t ≤ u, ‖f t‖ₑ ↔ ∀ a < (r : ℝ), ∃ t ≤ u, a < |f t| := by
  constructor
  · intro h a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ⟨u, le_rfl, ha0.trans_le (abs_nonneg _)⟩
    · lift a to ℝ≥0 using ha0
      have h' := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ha)) h
      simp only [lt_iSup_iff, exists_prop] at h'
      obtain ⟨t, ht, hat⟩ := h'
      exact ⟨t, ht, by exact_mod_cast hat⟩
  · intro h
    refine ENNReal.le_of_forall_nnreal_lt fun b hb ↦ ?_
    obtain ⟨t, ht, hat⟩ := h b (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hb))
    refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ≤ u) ↦ ‖f t‖ₑ) t ht)
    have : b ≤ ‖f t‖₊ := NNReal.coe_le_coe.1 hat.le
    exact ENNReal.coe_le_coe.2 this

/-- The upper maximum inequality over all times up to `u`, with a strict threshold. -/
private theorem setIntegral_exists_gt_nonneg {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) (a : ℝ)
    (u : ι) :
    MeasurableSet {ω | ∃ t ≤ u, a < X t ω} ∧
      0 ≤ ∫ ω in {ω | ∃ t ≤ u, a < X t ω}, (X u ω - a) ∂P := by
  let E : Finset ι → Set Ω := fun F ↦ {ω | ∃ t ∈ F.filter (· ≤ u), a < X t ω}
  have hF (F : Finset ι) : ∀ t ∈ F.filter (· ≤ u), t ≤ u := fun t ht ↦ (Finset.mem_filter.1 ht).2
  have hE (F : Finset ι) : MeasurableSet (E F) :=
    𝓕.le u _ (measurableSet_exists_gt hX.stronglyAdapted a _ (hF F))
  have hmono : Monotone E := fun F G hFG ω ⟨t, ht, h⟩ ↦
    ⟨t, Finset.filter_subset_filter _ hFG ht, h⟩
  have hU : {ω | ∃ t ≤ u, a < X t ω} = ⋃ F, E F := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨{t}, t, by simp [ht], h⟩
    · rintro ⟨F, t, ht, h⟩
      exact ⟨t, hF F t ht, h⟩
  have hint : Integrable (fun ω ↦ X u ω - a) P := (hX.integrable u).sub (integrable_const a)
  rw [hU]
  refine ⟨MeasurableSet.iUnion hE, ?_⟩
  refine ge_of_tendsto' (tendsto_setIntegral_of_monotone hE hmono hint.integrableOn) fun F ↦ ?_
  have h := mul_measureReal_exists_gt_le hX a _ (hF F)
  rw [integral_sub (hX.integrable u).integrableOn (integrable_const a).integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm]
  exact sub_nonneg.2 h

/-- [kallenberg2021], Theorem 9.16 (i) (Bernstein, Lévy): for a sub-martingale indexed by a
countable set, `r P{sup_{t ≤ u} X t ≥ r} ≤ E(X u ; sup_{t ≤ u} X t ≥ r) ≤ E (X u)⁺`. The supremum is
taken in `EReal`, and every real `r` is allowed. -/
theorem mul_measureReal_iSup_ge_le {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) (r : ℝ) (u : ι) :
    r * P.real {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)} ≤
        ∫ ω in {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)}, X u ω ∂P ∧
      ∫ ω in {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)}, X u ω ∂P ≤ ∫ ω, max (X u ω) 0 ∂P := by
  constructor
  · let E : ℕ → Set Ω := fun n ↦ {ω | ∃ t ≤ u, r - 1 / ((n : ℝ) + 1) < X t ω}
    have hE (n : ℕ) : MeasurableSet (E n) := (setIntegral_exists_gt_nonneg hX _ u).1
    have hanti : Antitone E := fun n k hnk ω ⟨t, ht, h⟩ ↦
      ⟨t, ht, lt_of_le_of_lt (sub_le_sub_left (Nat.one_div_le_one_div hnk) r) h⟩
    have hI : {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)} = ⋂ n, E n := by
      ext ω
      simp only [Set.mem_ofPred_eq, le_iSup_ereal_iff, Set.mem_iInter]
      constructor
      · intro h n
        exact h _ (sub_lt_self r Nat.one_div_pos_of_nat)
      · intro h a ha
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ha)
        obtain ⟨t, ht, h'⟩ := h n
        exact ⟨t, ht, by linarith⟩
    have hint : Integrable (fun ω ↦ X u ω - r) P := (hX.integrable u).sub (integrable_const r)
    have hlim := tendsto_setIntegral_of_antitone hE hanti ⟨0, hint.integrableOn⟩
    have hlim0 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h0 : 0 ≤ ∫ ω in ⋂ n, E n, (X u ω - r) ∂P := by
      refine le_of_tendsto_of_tendsto' hlim0 hlim fun n ↦ ?_
      have h := (setIntegral_exists_gt_nonneg hX (r - 1 / ((n : ℝ) + 1)) u).2
      change 0 ≤ ∫ ω in E n, (X u ω - (r - 1 / ((n : ℝ) + 1))) ∂P at h
      rw [integral_sub (hX.integrable u).integrableOn (integrable_const _).integrableOn,
        setIntegral_const, smul_eq_mul] at h ⊢
      have h1 : P.real (E n) ≤ 1 := measureReal_le_one
      have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    rw [hI]
    rw [integral_sub (hX.integrable u).integrableOn (integrable_const r).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm] at h0
    exact sub_nonneg.1 h0
  · have hpos : Integrable (fun ω ↦ max (X u ω) 0) P := (hX.integrable u).pos_part
    exact (integral_mono (hX.integrable u).integrableOn hpos.integrableOn
      fun ω ↦ le_max_left _ _).trans
      (setIntegral_le_integral hpos (Eventually.of_forall fun ω ↦ le_max_right _ _))

/-- [kallenberg2021], Theorem 9.16 (ii) (Bernstein, Lévy): for a sub-martingale indexed by a
countable set, `r P{sup_t |X t| ≥ r} ≤ 3 sup_t E|X t|`, in `[0, ∞]`. -/
theorem mul_measure_iSup_enorm_ge_le {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) (r : ℝ≥0) :
    (r : ℝ≥0∞) * P {ω | (r : ℝ≥0∞) ≤ ⨆ t, ‖X t ω‖ₑ} ≤ 3 * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ∂P := by
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
  lift a to ℝ≥0 using ne_top_of_lt ha
  let E : Finset ι → Set Ω := fun F ↦ {ω | ∃ t ∈ F, (a : ℝ) < |X t ω|}
  have hmono : Monotone E := fun F G hFG ω ⟨t, ht, h⟩ ↦ ⟨t, hFG ht, h⟩
  have hsub : {ω | (r : ℝ≥0∞) ≤ ⨆ t, ‖X t ω‖ₑ} ⊆ ⋃ F, E F := by
    intro ω hω
    obtain ⟨t, ht⟩ := lt_iSup_iff.1 (lt_of_lt_of_le ha hω)
    exact Set.mem_iUnion.2 ⟨{t}, t, Finset.mem_singleton_self t, by exact_mod_cast ht⟩
  refine (mul_le_mul_right (hb.le.trans (measure_mono hsub)) _).trans ?_
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun F ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [E]
  have h := mul_measureReal_exists_abs_gt_le hX a.coe_nonneg
    (F.min'_le _ (F.max'_mem hne)) F (fun t ht ↦ F.min'_le t ht) fun t ht ↦ F.le_max' t ht
  have h' := ENNReal.ofReal_le_ofReal h
  have hE (t : ι) : ENNReal.ofReal (∫ ω, |X t ω| ∂P) = ∫⁻ ω, ‖X t ω‖ₑ ∂P :=
    ofReal_integral_norm_eq_lintegral_enorm (hX.integrable t)
  have hn (t : ι) : 0 ≤ ∫ ω, |X t ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
  rw [ENNReal.ofReal_mul a.coe_nonneg, ofReal_measureReal, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (mul_nonneg zero_le_two (hn _)) (hn _), ENNReal.ofReal_mul zero_le_two,
    hE, hE, ENNReal.ofReal_ofNat] at h'
  refine h'.trans ?_
  have h3 : (3 : ℝ≥0∞) = 2 + 1 := by norm_num
  rw [h3, add_mul, one_mul]
  exact add_le_add (mul_le_mul_right (le_iSup (fun t ↦ ∫⁻ ω, ‖X t ω‖ₑ ∂P) _) _)
    (le_iSup (fun t ↦ ∫⁻ ω, ‖X t ω‖ₑ ∂P) _)

end Countable

/-! ### From a maximum inequality to a norm inequality -/

section Norm

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If `c P{h ≥ c} ≤ E(g ; h ≥ c)` for all `c > 0`, then `E h ^ p ≤ q E(g h ^ (p - 1))`. -/
private theorem lintegral_rpow_le_of_mul_measure_le {h : Ω → ℝ} {g : Ω → ℝ≥0∞} {p q : ℝ}
    (hpq : p.HolderConjugate q) (h0 : ∀ ω, 0 ≤ h ω) (hh : Measurable h) (hg : Measurable g)
    (H : ∀ c : ℝ, 0 < c → ENNReal.ofReal c * P {ω | c ≤ h ω} ≤ ∫⁻ ω in {ω | c ≤ h ω}, g ω ∂P) :
    ∫⁻ ω, ENNReal.ofReal (h ω ^ p) ∂P ≤
      ENNReal.ofReal q * ∫⁻ ω, g ω * ENNReal.ofReal (h ω ^ (p - 1)) ∂P := by
  have hp1 : 0 < p - 1 := sub_pos.2 hpq.lt
  have hν : ∫⁻ ω, g ω * ENNReal.ofReal (h ω ^ (p - 1)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (h ω ^ (p - 1)) ∂(P.withDensity g) :=
    (lintegral_withDensity_eq_lintegral_mul P hg (hh.pow_const _).ennreal_ofReal).symm
  rw [hν, lintegral_rpow_eq_lintegral_meas_le_mul _ (Eventually.of_forall h0) hh.aemeasurable hpq.pos,
    lintegral_rpow_eq_lintegral_meas_le_mul _ (Eventually.of_forall h0) hh.aemeasurable hp1,
    ← mul_assoc, ← ENNReal.ofReal_mul hpq.symm.nonneg]
  have hq : q * (p - 1) = p := by
    have := hpq.mul_eq_add
    linarith
  rw [hq]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun c hc ↦ ?_) _
  have hc : 0 < c := hc
  have hpow : ENNReal.ofReal (c ^ (p - 1)) = ENNReal.ofReal c * ENNReal.ofReal (c ^ (p - 1 - 1)) := by
    rw [← ENNReal.ofReal_mul hc.le, Real.rpow_sub_one hc.ne' (p - 1), mul_div_cancel₀ _ hc.ne']
  have hset : MeasurableSet {ω | c ≤ h ω} := hh measurableSet_Ici
  rw [hpow, ← mul_assoc, withDensity_apply _ hset, mul_comm (P _)]
  exact mul_le_mul_left (H c hc) _

/-- If `S ≥ 0` satisfies the maximum inequality `c P{S ≥ c} ≤ E(g ; S ≥ c)` for all `c`, then
`‖S‖_p ≤ q ‖g‖_p` for conjugate exponents `p` and `q`. Both sides may be infinite. -/
theorem lintegral_rpow_le_of_forall_mul_measure_le [IsFiniteMeasure P] {S g : Ω → ℝ≥0∞} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hS : Measurable S) (hg : Measurable g)
    (H : ∀ c : ℝ≥0, (c : ℝ≥0∞) * P {ω | (c : ℝ≥0∞) ≤ S ω} ≤
      ∫⁻ ω in {ω | (c : ℝ≥0∞) ≤ S ω}, g ω ∂P) :
    (∫⁻ ω, S ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal q * (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) := by
  set G := (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) with hG
  -- The inequality for the truncated variables.
  have key (n : ℕ) : ∫⁻ ω, min (S ω) n ^ p ∂P ≤ (ENNReal.ofReal q * G) ^ p := by
    set f : Ω → ℝ≥0∞ := fun ω ↦ min (S ω) n with hf
    have hfm : Measurable f := hS.min measurable_const
    have hftop (ω : Ω) : f ω ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    have hpow (ω : Ω) {s : ℝ} (hs : 0 ≤ s) : ENNReal.ofReal ((f ω).toReal ^ s) = f ω ^ s := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs, ENNReal.ofReal_toReal (hftop ω)]
    have hp1 : 0 ≤ p - 1 := (sub_pos.2 hpq.lt).le
    have h1 := lintegral_rpow_le_of_mul_measure_le (P := P) hpq (h := fun ω ↦ (f ω).toReal)
      (fun ω ↦ ENNReal.toReal_nonneg) hfm.ennreal_toReal hg fun c hc ↦ by
        have hset : {ω | c ≤ (f ω).toReal} = {ω | ENNReal.ofReal c ≤ S ω ∧ ENNReal.ofReal c ≤ n} := by
          ext ω
          exact (ENNReal.ofReal_le_iff_le_toReal (hftop ω)).symm.trans le_min_iff
        rw [hset]
        by_cases hcn : ENNReal.ofReal c ≤ n
        · simp only [hcn, and_true]
          exact H c.toNNReal
        · simp [hcn]
    simp only [hpow _ hpq.nonneg, hpow _ hp1] at h1
    set I := ∫⁻ ω, f ω ^ p ∂P with hI
    have hItop : I ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
        ENNReal.rpow_le_rpow (min_le_right (S ω) (n : ℝ≥0∞)) hpq.nonneg)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg (ENNReal.natCast_ne_top n))
        (measure_ne_top _ _)
    have h2 : ∫⁻ ω, g ω * f ω ^ (p - 1) ∂P ≤ G * I ^ (1 / q) := by
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hg.aemeasurable
        (hfm.pow_const (p - 1)).aemeasurable
      simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj] using this
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0]; exact zero_le
    have hsplit : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hItop, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have h3 : I ^ (1 / p) * I ^ (1 / q) ≤ ENNReal.ofReal q * G * I ^ (1 / q) := by
      rw [hsplit, mul_assoc]
      exact h1.trans (mul_le_mul_right h2 _)
    have hq0 : 0 ≤ 1 / q := one_div_nonneg.2 hpq.symm.nonneg
    have h4 : I ^ (1 / p) ≤ ENNReal.ofReal q * G :=
      (ENNReal.mul_le_mul_iff_left (by simp [ENNReal.rpow_eq_zero_iff, hI0, hItop])
        (ENNReal.rpow_ne_top_of_nonneg hq0 hItop)).1 h3
    rw [one_div] at h4
    exact (ENNReal.rpow_inv_le_iff hpq.pos).1 h4
  rw [one_div, ENNReal.rpow_inv_le_iff hpq.pos]
  have hsup (ω : Ω) : S ω ^ p = ⨆ n : ℕ, min (S ω) n ^ p := by
    have h : S ω = ⨆ n : ℕ, min (S ω) n := by
      have := inf_iSup_eq (S ω) fun n : ℕ ↦ (n : ℝ≥0∞)
      rwa [ENNReal.iSup_natCast, inf_top_eq] at this
    conv_lhs => rw [h]
    exact (ENNReal.orderIsoRpow p hpq.pos).map_iSup _
  simp only [hsup]
  rw [lintegral_iSup (fun n ↦ (hS.min measurable_const).pow_const p) fun n k hnk ω ↦
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hnk)) hpq.nonneg]
  exact iSup_le key

end Norm

section Doob

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}

/-- [kallenberg2021], Theorem 9.17 (Doob): for a martingale indexed by a countable set and conjugate
exponents `p, q > 1`, `‖sup_{s ≤ t} |M s|‖_p ≤ q ‖M t‖_p`. Both sides may be infinite. The
hypothesis `1 < q`, which follows from the other two, is kept as in the book. -/
theorem eLpNorm_iSup_enorm_le {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) {p q : ℝ} (hp : 1 < p)
    (_hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) (t : ι) :
    eLpNorm (fun ω ↦ ⨆ s ≤ t, ‖M s ω‖ₑ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal q * eLpNorm (M t) (ENNReal.ofReal p) P := by
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp, hpq⟩
  have hMm (s : ι) : Measurable (M s) := (hM.stronglyMeasurable s).measurable.mono (𝓕.le s) le_rfl
  have hS : Measurable fun ω ↦ ⨆ s ≤ t, ‖M s ω‖ₑ :=
    Measurable.iSup fun s ↦ Measurable.iSup_Prop _ (hMm s).enorm
  have habs : Submartingale (fun s ω ↦ |M s ω|) 𝓕 P :=
    hM.submartingale.sup hM.neg.submartingale
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hconj.pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hS.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top (hMm t).aestronglyMeasurable,
    ENNReal.toReal_ofReal hconj.nonneg]
  simp only [enorm_eq_self]
  refine lintegral_rpow_le_of_forall_mul_measure_le hconj hS (hMm t).enorm fun c ↦ ?_
  have hset : {ω | (c : ℝ≥0∞) ≤ ⨆ s ≤ t, ‖M s ω‖ₑ} =
      {ω | ((c : ℝ) : EReal) ≤ ⨆ s ≤ t, ((|M s ω| : ℝ) : EReal)} := by
    ext ω
    exact le_iSup_enorm_iff.trans (le_iSup_ereal_iff (f := fun s ↦ |M s ω|)).symm
  have h := ENNReal.ofReal_le_ofReal (mul_measureReal_iSup_ge_le habs c t).1
  rw [hset]
  rw [ENNReal.ofReal_mul c.coe_nonneg, ofReal_measureReal, ENNReal.ofReal_coe_nnreal] at h
  exact h.trans (ofReal_integral_norm_eq_lintegral_enorm (hM.integrable t).integrableOn).le

end Doob

end Kallenberg.Internal.Martingale
