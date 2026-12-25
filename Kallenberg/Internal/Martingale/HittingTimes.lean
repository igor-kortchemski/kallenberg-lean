/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Kallenberg.Internal.Martingale.OptionalTimes

/-! # Auxiliary results ([kallenberg2021], 9.6, 9.8, 9.9)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.HittingTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### 9.6: hitting times -/

section Hitting

variable {Ω S : Type*} {m : MeasurableSpace Ω}

/-- The hitting time of `B` is less than `t` iff `B` is visited at a positive time less than `t`. -/
theorem hittingPos_lt_iff {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [Zero ι]
    {X : ι → Ω → S} {B : Set S} {ω : Ω} {t : WithTop ι} :
    hittingPos X B ω < t ↔ ∃ r : ι, 0 < r ∧ X r ω ∈ B ∧ (r : WithTop ι) < t := by
  constructor
  · intro h
    obtain ⟨_, ⟨r, ⟨hr0, hr⟩, rfl⟩, hrt⟩ := sInf_lt_iff.1 h
    exact ⟨r, hr0, hr, hrt⟩
  · rintro ⟨r, hr0, hr, hrt⟩
    exact lt_of_le_of_lt (sInf_le ⟨r, ⟨hr0, hr⟩, rfl⟩) hrt

/-- [kallenberg2021], Lemma 9.6 (i): on `ℕ`, the hitting time of a measurable set by an adapted
process is optional. -/
theorem isStoppingTime_hittingPos_nat [MeasurableSpace S] {𝓕 : Filtration ℕ m} {X : ℕ → Ω → S}
    (hX : Adapted 𝓕 X) {B : Set S} (hB : MeasurableSet B) :
    IsStoppingTime 𝓕 (hittingPos X B) := by
  intro n
  have h : {ω | hittingPos X B ω ≤ WithTop.some n} =
      ⋃ k : {k : ℕ // 0 < k ∧ k ≤ n}, X k.1 ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h
      have h1 : hittingPos X B ω < WithTop.some (n + 1) :=
        h.trans_lt (WithTop.coe_lt_coe.2 n.lt_succ_self)
      obtain ⟨r, hr0, hr, hrt⟩ := hittingPos_lt_iff.1 h1
      exact ⟨⟨r, hr0, Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hrt)⟩, hr⟩
    · rintro ⟨⟨k, hk0, hkn⟩, hk⟩
      exact (sInf_le ⟨k, ⟨hk0, hk⟩, rfl⟩ : hittingPos X B ω ≤ WithTop.some k).trans
        (WithTop.coe_le_coe.2 hkn)
  exact h ▸ MeasurableSet.iUnion fun k ↦ 𝓕.mono k.2.2 _ (hX k.1 hB)

/-- [kallenberg2021], Lemma 9.6 (ii): the hitting time of a closed set of a metric space by an
adapted process with continuous paths is weakly optional. -/
theorem isWeaklyOptional_hittingPos_of_isClosed [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} (hX : Adapted 𝓕 X)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {B : Set S} (hB : IsClosed B) :
    IsWeaklyOptional 𝓕 (hittingPos X B) := by
  intro t _
  have h : {ω | hittingPos X B ω < t} =
      ⋃ p : {p : ℚ × ℚ // 0 < Real.toNNReal p.1 ∧ Real.toNNReal p.2 < t},
        ⋂ n : ℕ, ⋃ q : {q : ℚ // Real.toNNReal p.1.1 ≤ Real.toNNReal q ∧
            Real.toNNReal q ≤ Real.toNNReal p.1.2},
          X (Real.toNNReal q.1) ⁻¹' {x | Metric.infEDist x B < ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    have hf : Continuous fun r : ℝ≥0 ↦ Metric.infEDist (X r ω) B :=
      Metric.continuous_infEDist.comp (hcont ω)
    constructor
    · intro h
      obtain ⟨r, hr0, hr, hrt⟩ := hittingPos_lt_iff.1 h
      obtain ⟨a, -, ha0, har⟩ := (NNReal.lt_iff_exists_rat_btwn 0 r).1 hr0
      obtain ⟨b, -, hrb, hbt⟩ := (NNReal.lt_iff_exists_rat_btwn r t).1 (WithTop.coe_lt_coe.1 hrt)
      refine ⟨⟨(a, b), ha0, hbt⟩, fun n ↦ ?_⟩
      have h0 : Metric.infEDist (X r ω) B < ((n : ℝ≥0∞) + 1)⁻¹ := by
        rw [Metric.infEDist_zero_of_mem hr]
        exact ENNReal.inv_pos.2 (by finiteness)
      have h1 : ∀ᶠ v in 𝓝[>] r, Metric.infEDist (X v ω) B < ((n : ℝ≥0∞) + 1)⁻¹ :=
        (hf.continuousWithinAt).eventually (gt_mem_nhds h0)
      obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hrb).1 h1
      obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn r (min w _)).1 (lt_min hw hrb)
      exact ⟨⟨q, (har.trans hq1).le, (hq2.trans_le (min_le_right _ _)).le⟩,
        hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩⟩
    · rintro ⟨⟨⟨a, b⟩, ha0, hbt⟩, h⟩
      obtain ⟨q₀, -⟩ := h 0
      obtain ⟨c, hc, hmin⟩ := (isCompact_Icc (a := Real.toNNReal a)
        (b := Real.toNNReal b)).exists_isMinOn ⟨_, q₀.2⟩ hf.continuousOn
      have hc0 : Metric.infEDist (X c ω) B = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
        obtain ⟨q, hq⟩ := h n
        refine absurd ((hmin q.2).trans_lt hq) (not_lt.2 (le_trans ?_ hn.le))
        exact ENNReal.inv_le_inv.2 le_self_add
      have hcB : X c ω ∈ B := by
        rw [← hB.closure_eq]
        exact Metric.mem_closure_iff_infEDist_zero.2 hc0
      exact hittingPos_lt_iff.2 ⟨c, ha0.trans_le hc.1, hcB,
        WithTop.coe_lt_coe.2 (hc.2.trans_lt hbt)⟩
  rw [h]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦
    𝓕.mono (q.2.2.trans p.2.2.le) _ (hX _ ?_)
  exact (isOpen_lt Metric.continuous_infEDist continuous_const).measurableSet

/-- [kallenberg2021], Lemma 9.6 (iii): the hitting time of a measurable open set of a topological
space by an adapted process with right-continuous paths is weakly optional. -/
theorem isWeaklyOptional_hittingPos_of_isOpen [TopologicalSpace S] [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {B : Set S} (hBm : MeasurableSet B)
    (hB : IsOpen B) : IsWeaklyOptional 𝓕 (hittingPos X B) := by
  intro t _
  have h : {ω | hittingPos X B ω < t} =
      ⋃ q : {q : ℚ // 0 < Real.toNNReal q ∧ Real.toNNReal q < t}, X (Real.toNNReal q.1) ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨r, hr0, hr, hrt⟩ := hittingPos_lt_iff.1 h
      have hrt' : r < t := WithTop.coe_lt_coe.1 hrt
      have h1 : ∀ᶠ v in 𝓝[>] r, X v ω ∈ B := (hrc ω r).eventually (hB.mem_nhds hr)
      obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hrt').1 h1
      obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn r (min w t)).1 (lt_min hw hrt')
      exact ⟨⟨q, hr0.trans hq1, hq2.trans_le (min_le_right _ _)⟩,
        hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩⟩
    · rintro ⟨⟨q, hq0, hqt⟩, hq⟩
      exact hittingPos_lt_iff.2 ⟨_, hq0, hq, WithTop.coe_lt_coe.2 hqt⟩
  rw [h]
  exact MeasurableSet.iUnion fun q ↦ 𝓕.mono q.2.2.le _ (hX _ hBm)

end Hitting

/-! ### 9.8: the augmented filtration -/

section Augmentation

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A σ-field that contains the null sets contains every set equal almost surely to one of its
events. -/
private theorem measurableSet_of_ae_eq {P : Measure Ω} {m' : MeasurableSpace Ω}
    (hnull : ∀ N : Set Ω, P N = 0 → MeasurableSet[m'] N) {A B : Set Ω} (hB : MeasurableSet[m'] B)
    (h : A =ᵐ[P] B) : MeasurableSet[m'] A := by
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  have h3 : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [h3]
  exact (hB.diff (hnull _ h2)).union (hnull _ h1)

/-- The completed filtration contains the null sets. -/
private theorem measurableSet_completed_of_null {ι : Type*} [Preorder ι] (𝓕 : Filtration ι m)
    (P : Measure Ω) (t : ι) (A : Set Ω) (hA : P A = 0) : MeasurableSet[𝓕.completed P t] A := by
  have h : A =ᵐ[P] (∅ : Set Ω) := ae_eq_empty.2 hA
  exact ⟨∅, @MeasurableSet.empty _ (𝓕 t), h⟩

/-- [kallenberg2021], before Lemma 9.8: the completed field `𝓕 t` is generated by `𝓕 t` and the null
sets of the completed space. -/
theorem completed_eq_generateFrom {ι : Type*} [Preorder ι] (𝓕 : Filtration ι m) (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ι) :
    (𝓕.completed P t : MeasurableSpace Ω) =
      MeasurableSpace.generateFrom ({A | MeasurableSet[𝓕 t] A} ∪ {A | P A = 0}) := by
  refine le_antisymm (fun A hA ↦ ?_) (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
  · obtain ⟨B, hB, h⟩ := hA
    exact measurableSet_of_ae_eq
      (fun N hN ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr hN))
      (MeasurableSpace.measurableSet_generateFrom (Or.inl hB)) h
  · rcases hA with hA | hA
    · exact ⟨A, hA, EventuallyEq.rfl⟩
    · exact measurableSet_completed_of_null 𝓕 P t A hA

/-- The events of the augmentation at `t` are those equal almost surely to an event of all the
`𝓕 u`, `u > t`. -/
private theorem measurableSet_augmentation_iff (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (t : ℝ≥0)
    (A : Set Ω) : MeasurableSet[𝓕.augmentation P t] A ↔
      ∃ B : Set Ω, (∀ u > t, MeasurableSet[𝓕 u] B) ∧ A =ᵐ[P] B := by
  have h (B : Set Ω) : MeasurableSet[𝓕.rightCont t] B ↔ ∀ u > t, MeasurableSet[𝓕 u] B := by
    rw [Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
  constructor
  · rintro ⟨B, hB, hAB⟩
    exact ⟨B, (h B).1 hB, hAB⟩
  · rintro ⟨B, hB, hAB⟩
    exact ⟨B, (h B).2 hB, hAB⟩

/-- [kallenberg2021], Lemma 9.8, formula (4), for the augmentation `𝓖`: the events of `𝓖 t` are
those equal almost surely to an event of `⋂_{u > t} 𝓕 u`, and `𝓖 t` is also the intersection over
`u > t` of the completed σ-fields of `𝓕 u`. -/
theorem augmentation_eq (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ≥0) :
    (∀ A : Set Ω, MeasurableSet[𝓕.augmentation P t] A ↔
        ∃ B : Set Ω, (∀ u > t, MeasurableSet[𝓕 u] B) ∧ A =ᵐ[P] B) ∧
      𝓕.augmentation P t = ⨅ u > t, 𝓕.completed P u := by
  refine ⟨measurableSet_augmentation_iff 𝓕 P t, le_antisymm (le_iInf₂ fun u hu A hA ↦ ?_)
    fun A hA ↦ ?_⟩
  · obtain ⟨B, hB, hAB⟩ := (measurableSet_augmentation_iff 𝓕 P t A).1 hA
    exact ⟨B, hB u hu, hAB⟩
  · simp only [MeasurableSpace.measurableSet_iInf] at hA
    have hpos (n : ℕ) : t < t + 1 / ((n : ℝ≥0) + 1) := lt_add_of_pos_right t (by positivity)
    have hA' (n : ℕ) : ∃ B : Set Ω, MeasurableSet[𝓕 (t + 1 / ((n : ℝ≥0) + 1))] B ∧
        (A : Set Ω) =ᵐ[P] B := hA _ (hpos n)
    choose B hB hAB using hA'
    suffices hlim : ∀ u > t, MeasurableSet[𝓕 u] (limsup B atTop) from
      (measurableSet_augmentation_iff 𝓕 P t A).2 ⟨limsup B atTop, hlim,
        (limsup_ae_eq_of_forall_ae_eq B fun n ↦ (hAB n).symm).symm⟩
    intro u hu
    obtain ⟨δ, rfl⟩ := exists_add_of_le hu.le
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos_of_lt_add_right hu)
    rw [← limsup_nat_add B k]
    refine @MeasurableSet.measurableSet_limsup _ (𝓕 (t + δ)) _ fun n ↦ 𝓕.mono ?_ _ (hB (n + k))
    gcongr
    refine le_trans ?_ hk.le
    gcongr
    simp

/-- [kallenberg2021], Lemma 9.8: the augmentation `𝓖` is the smallest extension of `𝓕` to the
completed space that is right-continuous and complete. -/
theorem augmentation_isLeast (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] :
    ((𝓕.augmentation P).IsRightContinuous ∧ (𝓕.augmentation P).IsCompleteFor P.completion ∧
      ∀ t A, MeasurableSet[𝓕 t] A → MeasurableSet[𝓕.augmentation P t] A) ∧
    ∀ 𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)),
      𝓗.IsRightContinuous → 𝓗.IsCompleteFor P.completion →
        (∀ t A, MeasurableSet[𝓕 t] A → MeasurableSet[𝓗 t] A) → 𝓕.augmentation P ≤ 𝓗 := by
  refine ⟨⟨⟨fun t ↦ ?_⟩, ⟨inferInstance, fun t A hA ↦ ?_⟩, fun t A hA ↦ ?_⟩,
    fun 𝓗 hrc hc hext t A hA ↦ ?_⟩
  · rw [Filtration.rightCont_eq, (augmentation_eq 𝓕 P t).2]
    refine le_iInf₂ fun u hu ↦ ?_
    obtain ⟨v, hv1, hv2⟩ := exists_between hu
    refine (iInf₂_le v hv1).trans ?_
    rw [(augmentation_eq 𝓕 P v).2]
    exact iInf₂_le u hv2
  · exact measurableSet_completed_of_null 𝓕.rightCont P t A hA
  · exact (measurableSet_augmentation_iff 𝓕 P t A).2
      ⟨A, fun u hu ↦ 𝓕.mono (le_of_lt hu) _ hA, EventuallyEq.rfl⟩
  · obtain ⟨B, hB, hAB⟩ := (measurableSet_augmentation_iff 𝓕 P t A).1 hA
    refine measurableSet_of_ae_eq (P := P) (hc.measurableSet_of_null t) ?_ hAB
    refine hrc.RC t _ ?_
    rw [Filtration.rightCont_eq]
    exact MeasurableSpace.measurableSet_iInf.2 fun u ↦
      MeasurableSpace.measurableSet_iInf.2 fun hu ↦ hext u B (hB u hu)

end Augmentation

/-! ### 9.9: random time change -/

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → ℝ≥0}

/-- For a right-continuous filtration, the events of the σ-field at an optional time can be tested
on the events `{τ < t}`. -/
theorem measurableSet_ambientSpace_iff_lt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (A : Set Ω) : MeasurableSet[hτ.ambientSpace] A ↔
      MeasurableSet[m] A ∧ ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  rw [← forall_measurableSet_rightCont_iff 𝓕 τ A, Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
  exact Iff.rfl

/-- For a right-continuous filtration, `A ∩ {τ < t} ∈ 𝓕 t` for all `t` when `A ∈ 𝓕_τ`. -/
private theorem measurableSet_inter_lt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : A ∩ {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp
    rw [h]
    exact @MeasurableSet.empty _ (𝓕 0)
  · exact ((measurableSet_ambientSpace_iff_lt hτ A).1 hA).2 t (pos_iff_ne_zero.2 ht)

/-- [kallenberg2021], Proposition 9.9 (i), second part: `s ↦ τ_s` is right-continuous for every `ω`,
and the filtration `𝓖` is right-continuous. -/
theorem isRightContinuous_inverseFiltration (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    (∀ ω, IsRightContinuous fun s : ℝ≥0 ↦ hittingPos X (Set.Ioi s) ω) ∧
      (inverseFiltration hX hrc).IsRightContinuous := by
  refine ⟨fun ω s ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ⟨fun s A hA ↦ ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact lt_of_lt_of_le ha (monotone_hittingPos_Ioi X ω (le_of_lt hu))
  · obtain ⟨r, hr0, hr, hra⟩ := hittingPos_lt_iff.1 ha
    filter_upwards [Ioo_mem_nhdsGT (Set.mem_Ioi.1 hr)] with u hu
    exact hittingPos_lt_iff.2 ⟨r, hr0, hu.2, hra⟩
  · rw [Filtration.rightCont_eq] at hA
    simp only [MeasurableSpace.measurableSet_iInf] at hA
    have hpos (n : ℕ) : s < s + 1 / ((n : ℝ≥0) + 1) := lt_add_of_pos_right s (by positivity)
    refine (measurableSet_ambientSpace_iff_lt (isStoppingTime_hittingPos_Ioi hX hrc s) A).2
      ⟨(hA _ (hpos 0)).1, fun t _ ↦ ?_⟩
    have h : A ∩ {ω | hittingPos X (Set.Ioi s) ω < t} =
        ⋃ n : ℕ, A ∩ {ω | hittingPos X (Set.Ioi (s + 1 / ((n : ℝ≥0) + 1))) ω < t} := by
      rw [← Set.inter_iUnion]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨r, hr0, hr, hrt⟩ := hittingPos_lt_iff.1 h
        obtain ⟨δ, hδ⟩ := exists_add_of_le (le_of_lt (Set.mem_Ioi.1 hr))
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos_of_lt_add_right (hδ ▸ Set.mem_Ioi.1 hr))
        refine ⟨n, hittingPos_lt_iff.2 ⟨r, hr0, ?_, hrt⟩⟩
        rw [Set.mem_Ioi, hδ]
        gcongr
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt (monotone_hittingPos_Ioi X ω (hpos n).le) hn
    rw [h]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_inter_lt (isStoppingTime_hittingPos_Ioi hX hrc _) (hA _ (hpos n)) t

omit m in
/-- The value of the process at a finite random time. -/
private theorem valueOrSup_of_eq_coe {τ : Ω → WithTop ℝ≥0} {ω : Ω} {r : ℝ≥0} (h : τ ω = r) :
    valueOrSup X τ ω = X r ω := by
  unfold valueOrSup
  rw [h]
  rfl

omit m in
/-- For a non-decreasing path, the value at a random time dominates the values before it. -/
private theorem le_valueOrSup {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hmono : Monotone fun t ↦ X t ω)
    {r : ℝ≥0} (h : (r : WithTop ℝ≥0) ≤ τ ω) : (X r ω : WithTop ℝ≥0) ≤ valueOrSup X τ ω := by
  cases hτ : τ ω with
  | top =>
    unfold valueOrSup
    rw [hτ]
    exact le_iSup (fun t : ℝ≥0 ↦ (X t ω : WithTop ℝ≥0)) r
  | coe v =>
    rw [valueOrSup_of_eq_coe hτ]
    rw [hτ] at h
    exact WithTop.coe_le_coe.2 (hmono (WithTop.coe_le_coe.1 h))

omit m in
/-- For a non-decreasing path, the value at a random time is at most a bound of all values. -/
private theorem valueOrSup_le {τ : Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0} (h : ∀ r, X r ω ≤ s) :
    valueOrSup X τ ω ≤ s := by
  cases hτ : τ ω with
  | top =>
    unfold valueOrSup
    rw [hτ]
    exact iSup_le fun t ↦ WithTop.coe_le_coe.2 (h t)
  | coe v =>
    rw [valueOrSup_of_eq_coe hτ]
    exact WithTop.coe_le_coe.2 (h v)

/-- [kallenberg2021], Proposition 9.9 (ii), eventwise: for `A ∈ 𝓕_τ` and every level `s`, the event
`A ∩ {X_τ ≤ s}` belongs to `𝓖 s`. -/
private theorem measurableSet_inter_valueOrSup_le (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hmono : ∀ ω, Monotone fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) (s : ℝ≥0) :
    MeasurableSet[inverseFiltration hX hrc s] (A ∩ {ω | valueOrSup X τ ω ≤ s}) := by
  have hσ := isStoppingTime_hittingPos_Ioi hX hrc s
  have hσlt (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | hittingPos X (Set.Ioi s) ω < t} := by
    simpa only [Set.univ_inter] using
      measurableSet_inter_lt hσ (@MeasurableSet.univ _ hσ.ambientSpace) t
  have hlt (t : ℝ≥0) : MeasurableSet[𝓕 t]
      (A ∩ {ω | valueOrSup X τ ω ≤ s} ∩ {ω | hittingPos X (Set.Ioi s) ω < t}) := by
    have h : A ∩ {ω | valueOrSup X τ ω ≤ s} ∩ {ω | hittingPos X (Set.Ioi s) ω < t} =
        {ω | hittingPos X (Set.Ioi s) ω < t} ∩ ⋂ n : ℕ, ⋃ q : {q : ℚ // Real.toNNReal q < t},
          A ∩ {ω | τ ω < (Real.toNNReal q.1 : ℝ≥0)} ∩
            X (Real.toNNReal q.1) ⁻¹' Set.Iio (s + 1 / ((n : ℝ≥0) + 1)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_Iio]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h3, fun n ↦ ?_⟩
        obtain ⟨r, -, hr, hrt⟩ := hittingPos_lt_iff.1 h3
        have h4 : τ ω < r := by
          by_contra hc
          exact absurd (WithTop.coe_le_coe.1 ((le_valueOrSup (hmono ω) (not_lt.1 hc)).trans h2))
            (not_le.2 hr)
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h4.ne_top
        have hvt : v < t := WithTop.coe_lt_coe.1 ((hv ▸ h4).trans hrt)
        rw [valueOrSup_of_eq_coe hv.symm, WithTop.coe_le_coe] at h2
        have h5 : ∀ᶠ u in 𝓝[>] v, X u ω < s + 1 / ((n : ℝ≥0) + 1) :=
          (hrc ω v).eventually (gt_mem_nhds (h2.trans_lt (lt_add_of_pos_right s (by positivity))))
        obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hvt).1 h5
        obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn v (min w t)).1 (lt_min hw hvt)
        exact ⟨⟨q, hq2.trans_le (min_le_right _ _)⟩, ⟨h1, hv ▸ WithTop.coe_lt_coe.2 hq1⟩,
          hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩⟩
      · rintro ⟨h3, h⟩
        obtain ⟨q₀, ⟨h1, h4⟩, -⟩ := h 0
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h4.ne_top
        refine ⟨⟨h1, ?_⟩, h3⟩
        rw [valueOrSup_of_eq_coe hv.symm, WithTop.coe_le_coe]
        by_contra! hc
        obtain ⟨δ, hδ⟩ := exists_add_of_le hc.le
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos_of_lt_add_right (hδ ▸ hc))
        obtain ⟨q, ⟨-, h5⟩, h6⟩ := h n
        rw [← hv, WithTop.coe_lt_coe] at h5
        have h7 : X v ω < s + 1 / ((n : ℝ≥0) + 1) := (hmono ω h5.le).trans_lt h6
        rw [hδ] at h7
        exact absurd (lt_of_add_lt_add_left h7) hn.le.not_gt
    rw [h]
    exact (hσlt t).inter (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦
      𝓕.mono q.2.le _ ((measurableSet_inter_lt hτ hA _).inter (hX _ measurableSet_Iio)))
  refine (measurableSet_ambientSpace_iff_lt hσ _).2 ⟨?_, fun t _ ↦ hlt t⟩
  have h : A ∩ {ω | valueOrSup X τ ω ≤ s} =
      (⋃ n : ℕ, A ∩ {ω | valueOrSup X τ ω ≤ s} ∩
        {ω | hittingPos X (Set.Ioi s) ω < ((n : ℝ≥0) : WithTop ℝ≥0)}) ∪
      A ∩ (⋃ n : ℕ, {ω | hittingPos X (Set.Ioi s) ω < ((n : ℝ≥0) : WithTop ℝ≥0)})ᶜ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : ∃ n : ℕ, hittingPos X (Set.Ioi s) ω < ((n : ℝ≥0) : WithTop ℝ≥0)
      · exact Or.inl (h3.imp fun n hn ↦ ⟨⟨h1, h2⟩, hn⟩)
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨n, h1, -⟩ | ⟨h1, h2⟩)
      · exact h1
      · refine ⟨h1, valueOrSup_le fun r ↦ ?_⟩
        by_contra! hc
        obtain ⟨n, hn⟩ := exists_nat_gt (r + 1)
        exact h2 ⟨n, hittingPos_lt_iff.2 ⟨r + 1, by positivity,
          hc.trans_le (hmono ω le_self_add), WithTop.coe_lt_coe.2 hn⟩⟩
  rw [h]
  exact (MeasurableSet.iUnion fun n : ℕ ↦ 𝓕.le _ _ (hlt n)).union
    (hA.1.inter (MeasurableSet.iUnion fun n : ℕ ↦ 𝓕.le _ _ (hσlt n)).compl)

/-- [kallenberg2021], Proposition 9.9 (ii): if `τ` is `𝓕`-optional, then `X_τ` is `𝓖`-optional and
`𝓕_τ ⊆ 𝓖_{X_τ}`. The book assumes `X` continuous; right-continuity is enough. -/
theorem isStoppingTime_valueOrSup (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hmono : ∀ ω, Monotone fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ h : IsStoppingTime (inverseFiltration hX hrc) (valueOrSup X τ),
      hτ.ambientSpace ≤ h.ambientSpace := by
  refine ⟨fun s ↦ ?_, fun A hA ↦ ⟨hA.1, measurableSet_inter_valueOrSup_le hX hrc hmono hτ hA⟩⟩
  simpa only [Set.univ_inter] using measurableSet_inter_valueOrSup_le hX hrc hmono hτ
    (@MeasurableSet.univ _ hτ.ambientSpace) s

/-- [kallenberg2021], Proposition 9.9 (iii): if `X` is strictly increasing, with jumps allowed, then
`𝓕_τ = 𝓖_{X_τ}` for every `𝓕`-optional time `τ`. -/
theorem ambientSpace_eq_valueOrSup (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hmono : ∀ ω, StrictMono fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ h : IsStoppingTime (inverseFiltration hX hrc) (valueOrSup X τ),
      hτ.ambientSpace = h.ambientSpace := by
  obtain ⟨h, hle⟩ := isStoppingTime_valueOrSup hX hrc (fun ω ↦ (hmono ω).monotone) hτ
  refine ⟨h, le_antisymm hle fun A hA ↦
    (measurableSet_ambientSpace_iff_lt hτ A).2 ⟨hA.1, fun u _ ↦ ?_⟩⟩
  have h1 : A ∩ {ω | τ ω < u} = ⋃ q : ℚ, A ∩ {ω | valueOrSup X τ ω ≤ (Real.toNNReal q : ℝ≥0)} ∩
      {ω | hittingPos X (Set.Ioi (Real.toNNReal q)) ω < u} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hωA, hω⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω.ne_top
      rw [← hr, WithTop.coe_lt_coe] at hω
      obtain ⟨v, hrv, hvu⟩ := exists_between hω
      obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (hmono ω hrv)
      refine ⟨q, ⟨hωA, ?_⟩, hittingPos_lt_iff.2
        ⟨v, zero_le.trans_lt hrv, hq2, WithTop.coe_lt_coe.2 hvu⟩⟩
      rw [valueOrSup_of_eq_coe hr.symm]
      exact WithTop.coe_le_coe.2 hq1.le
    · rintro ⟨q, ⟨hωA, h2⟩, h3⟩
      obtain ⟨r, -, hr, hru⟩ := hittingPos_lt_iff.1 h3
      refine ⟨hωA, lt_trans ?_ hru⟩
      by_contra hc
      exact absurd (WithTop.coe_le_coe.1
        ((le_valueOrSup (hmono ω).monotone (not_lt.1 hc)).trans h2)) (not_le.2 hr)
  rw [h1]
  refine MeasurableSet.iUnion fun q : ℚ ↦ ?_
  exact measurableSet_inter_lt (isStoppingTime_hittingPos_Ioi hX hrc _)
    (hA.2 (Real.toNNReal q)) u

/-- [kallenberg2021], after Proposition 9.9: if `X` is strictly increasing, then `𝓕 t = 𝓖_{X t}` for
every `t`. -/
theorem eq_ambientSpace_of_strictMono (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hmono : ∀ ω, StrictMono fun t ↦ X t ω)
    (t : ℝ≥0) :
    ∃ h : IsStoppingTime (inverseFiltration hX hrc) (fun ω ↦ (X t ω : WithTop ℝ≥0)),
      𝓕 t = h.ambientSpace := by
  obtain ⟨h1, h2⟩ := ambientSpace_const 𝓕 t
  obtain ⟨h3, h4⟩ := ambientSpace_eq_valueOrSup hX hrc hmono h1
  exact ⟨h3, h2.symm.trans h4⟩

end TimeChange

end Kallenberg.Internal.Martingale
