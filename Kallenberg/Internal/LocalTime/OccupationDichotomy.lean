/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
public import Kallenberg.Internal.LocalTime.RegenerativeLaws

/-! # Regenerative sets: Lebesgue measure zero, or full support

The event that a regenerative set `Ξ` has positive Lebesgue measure in every interval `[0, ε]` has
probability `0` or `1`. In the first case the Lebesgue measure of `Ξ` is `0`. In the second, the
support of Lebesgue measure on `Ξ` is the closure of `Ξ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

section Occupation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

/-- The germ event that the set has positive Lebesgue measure in every interval `[0, ε]`, in terms
of the entry process: see `entryTime_mem_immediateOccupationSet_iff`. The complement of the set is,
up to a countable set, the union of the intervals from a rational time to the next entry time. -/
def immediateOccupationSet : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | ∀ n : ℕ, 0 < lebesgueNNReal (Set.Iic ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) \ entryGap x)}

/-- The event `immediateOccupationSet` is measurable. -/
theorem measurableSet_immediateOccupationSet : MeasurableSet immediateOccupationSet := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hgap : MeasurableSet {p : (ℝ≥0 → WithTop ℝ≥0) × ℝ≥0 | p.2 ∈ entryGap p.1} := by
    have h : {p : (ℝ≥0 → WithTop ℝ≥0) × ℝ≥0 | p.2 ∈ entryGap p.1} = ⋃ q : {q : ℚ // 0 ≤ q},
        {p : (ℝ≥0 → WithTop ℝ≥0) × ℝ≥0 | Real.toNNReal q.1 ≤ p.2 ∧
          (p.2 : WithTop ℝ≥0) < p.1 (Real.toNNReal q.1)} := by
      ext p
      simp [entryGap]
    rw [h]
    refine MeasurableSet.iUnion fun q ↦ (measurableSet_le measurable_const measurable_snd).inter ?_
    exact measurableSet_lt (WithTop.measurable_coe.comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)
  have h : immediateOccupationSet = ⋂ n : ℕ, {x | 0 < lebesgueNNReal (Prod.mk x ⁻¹'
      ({p : (ℝ≥0 → WithTop ℝ≥0) × ℝ≥0 | p.2 ≤ (1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)} \
        {p : (ℝ≥0 → WithTop ℝ≥0) × ℝ≥0 | p.2 ∈ entryGap p.1}))} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const
    (measurable_measure_prodMk_left ((measurableSet_le measurable_snd measurable_const).diff hgap))

/-- A set that contains its limits from the right has positive Lebesgue measure in every interval
`[0, ε]` iff its entry process is in `immediateOccupationSet`. -/
theorem entryTime_mem_immediateOccupationSet_iff {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    entryTime C ∈ immediateOccupationSet ↔ ∀ ε : ℝ≥0, 0 < ε → 0 < lebesgueNNReal (C ∩ Set.Iic ε) := by
  have hn (n : ℕ) : lebesgueNNReal (Set.Iic ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) \ entryGap (entryTime C)) =
      lebesgueNNReal (C ∩ Set.Iic ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))) := lebesgueNNReal_Iic_diff_entryGap hC _
  constructor
  · intro h ε hε
    obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hε
    rw [← Nat.cast_add_one] at hlt
    refine lt_of_lt_of_le ((h n).trans_eq (hn n)) (measure_mono ?_)
    exact Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (le_of_lt hlt))
  · intro h n
    rw [hn n]
    exact h _ (by positivity)

private lemma lebesgueNNReal_shift_inter_Iic (C : Set ℝ≥0) (x ε : ℝ≥0) :
    lebesgueNNReal ({s | x + s ∈ C} ∩ Set.Iic ε) = lebesgueNNReal (C ∩ Set.Icc x (x + ε)) := by
  have h1 : {s | x + s ∈ C} ∩ Set.Iic ε = {s | s + x ∈ C ∩ Set.Iic (x + ε)} := by
    ext s
    simp [add_comm s x]
  have h2 : C ∩ Set.Icc x (x + ε) = C ∩ Set.Iic (x + ε) ∩ Set.Ici x := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_Ici]
    tauto
  rw [h1, h2, Kallenberg.Internal.ErgodicTheory.lebesgueNNReal_preimage_add]

/-- The first time after which the set has positive Lebesgue measure. -/
private noncomputable def firstOccupation (C : Set ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < lebesgueNNReal (C ∩ Set.Iic t)})

private lemma firstOccupation_lt_iff {C : Set ℝ≥0} {t : ℝ≥0} :
    firstOccupation C < t ↔ ∃ q : {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < t},
      0 < lebesgueNNReal (C ∩ Set.Iic (Real.toNNReal q.1)) := by
  constructor
  · intro h
    obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := sInf_lt_iff.mp h
    obtain ⟨q, hq0, hsq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn s t).mp (WithTop.coe_lt_coe.mp hst)
    exact ⟨⟨q, hq0, hqt⟩, lt_of_lt_of_le hs
      (measure_mono (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 (le_of_lt hsq))))⟩
  · rintro ⟨q, hq⟩
    exact lt_of_le_of_lt (sInf_le ⟨_, hq, rfl⟩) (WithTop.coe_lt_coe.mpr q.2.2)

private lemma measurable_occupation_of_indicator {Ω' : Type*} [MeasurableSpace Ω'] {t : ℝ≥0} {A : Ω' → Set ℝ≥0}
    (h : Measurable fun p : Set.Iic t × Ω' ↦ (A p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 : ℝ≥0)) :
    Measurable fun ω ↦ lebesgueNNReal (A ω ∩ Set.Iic t) := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hS : MeasurableSet {p : Set.Iic t × Ω' | (p.1 : ℝ≥0) ∈ A p.2} := by
    have heq : {p : Set.Iic t × Ω' | (p.1 : ℝ≥0) ∈ A p.2} =
        (fun p : Set.Iic t × Ω' ↦ (A p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 : ℝ≥0)) ⁻¹' {1} := by
      ext p
      by_cases hp : (p.1 : ℝ≥0) ∈ A p.2 <;> simp [hp]
    rw [heq]
    exact h (measurableSet_singleton 1)
  have hemb : MeasurableEmbedding (Prod.map ((↑) : Set.Iic t → ℝ≥0) (id : Ω' → Ω')) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Iic).prodMap MeasurableEmbedding.id
  have hmeas := measurable_measure_prodMk_right (μ := lebesgueNNReal) (hemb.measurableSet_image.2 hS)
  convert hmeas using 3 with ω
  ext s
  constructor
  · rintro ⟨hs, hst⟩
    exact ⟨(⟨s, hst⟩, ω), hs, rfl⟩
  · rintro ⟨⟨u, ω'⟩, hu, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hu, u.2⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Lebesgue measure of `Ξ ∩ [0, t]` is measurable for `𝓕 t`. -/
theorem measurable_lebesgueNNReal_inter_Iic (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ lebesgueNNReal (Ξ ω ∩ Set.Iic t) :=
  @measurable_occupation_of_indicator Ω (𝓕 t) t Ξ (hΞ.isProgressive t)

omit [IsProbabilityMeasure P] in
private lemma isStoppingTime_firstOccupation (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    IsStoppingTime 𝓕 fun ω ↦ firstOccupation (Ξ ω) := by
  have hw : IsWeaklyOptional 𝓕 fun ω ↦ firstOccupation (Ξ ω) := by
    intro t _
    have h : {ω | firstOccupation (Ξ ω) < t} = ⋃ q : {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < t},
        {ω | 0 < lebesgueNNReal (Ξ ω ∩ Set.Iic (Real.toNNReal q.1))} := by
      ext ω
      rw [Set.mem_iUnion]
      exact firstOccupation_lt_iff
    rw [h]
    exact MeasurableSet.iUnion fun q ↦
      𝓕.mono q.2.2.le _ (measurable_lebesgueNNReal_inter_Iic hΞ _ measurableSet_Ioi)
  have h := Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hw
  rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h

private lemma occupation_pos_of_firstOccupation_eq {C : Set ℝ≥0} {x : ℝ≥0} (hx : firstOccupation C = x)
    {ε : ℝ≥0} (hε : 0 < ε) : 0 < lebesgueNNReal (C ∩ Set.Icc x (x + ε)) := by
  have h1 : 0 < lebesgueNNReal (C ∩ Set.Iic (x + ε)) := by
    have hlt : firstOccupation C < ((x + ε : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hx]
      exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right x hε)
    obtain ⟨q, hq⟩ := firstOccupation_lt_iff.1 hlt
    exact lt_of_lt_of_le hq
      (measure_mono (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 q.2.2.le)))
  have h2 : lebesgueNNReal (C ∩ Set.Iio x) = 0 := by
    have hsub : C ∩ Set.Iio x ⊆ ⋃ q : {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < x},
        C ∩ Set.Iic (Real.toNNReal q.1) := by
      rintro s ⟨hsC, hsx⟩
      obtain ⟨q, hq0, hsq, hqx⟩ := (NNReal.lt_iff_exists_rat_btwn s x).mp hsx
      exact Set.mem_iUnion.2 ⟨⟨q, hq0, hqx⟩, hsC, le_of_lt hsq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
    by_contra hne
    exact lt_irrefl _ (hx ▸ firstOccupation_lt_iff.2 ⟨q, pos_iff_ne_zero.2 hne⟩)
  refine lt_of_lt_of_le h1 ?_
  calc lebesgueNNReal (C ∩ Set.Iic (x + ε))
      ≤ lebesgueNNReal ((C ∩ Set.Iio x) ∪ (C ∩ Set.Icc x (x + ε))) := by
        refine measure_mono fun s hs ↦ ?_
        rcases lt_or_ge s x with h | h
        · exact Or.inl ⟨hs.1, h⟩
        · exact Or.inr ⟨hs.1, h, hs.2⟩
    _ ≤ lebesgueNNReal (C ∩ Set.Iio x) + lebesgueNNReal (C ∩ Set.Icc x (x + ε)) := measure_union_le _ _
    _ = lebesgueNNReal (C ∩ Set.Icc x (x + ε)) := by rw [h2, zero_add]

private lemma mem_of_firstOccupation_eq {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    {x : ℝ≥0} (hx : firstOccupation C = x) : x ∈ C := by
  apply hC x
  rw [(nhdsGT_basis x).frequently_iff]
  intro u hxu
  obtain ⟨v, hxv, hvu⟩ := exists_between hxu
  have hpos := occupation_pos_of_firstOccupation_eq hx (tsub_pos_of_lt hxv)
  rw [add_tsub_cancel_of_le hxv.le] at hpos
  by_contra hno
  refine hpos.ne' (measure_mono_null (fun s hs ↦ ?_) (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton x))
  by_contra hsx
  exact hno ⟨s, ⟨lt_of_le_of_ne hs.2.1 (Ne.symm hsx), lt_of_le_of_lt hs.2.2 hvu⟩, hs.1⟩

private lemma lebesgueNNReal_eq_zero_of_firstOccupation_eq_top {C : Set ℝ≥0} (h : firstOccupation C = ⊤) :
    lebesgueNNReal C = 0 := by
  have hsub : C ⊆ ⋃ n : ℕ, C ∩ Set.Iic (n : ℝ≥0) := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact Set.mem_iUnion.2 ⟨n, hs, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  by_contra hne
  have hle : firstOccupation C ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := sInf_le ⟨_, pos_iff_ne_zero.2 hne, rfl⟩
  rw [h] at hle
  exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))

/-- Unless there is immediate occupation, the Lebesgue measure of `Ξ` is almost surely `0`. -/
private lemma ae_lebesgueNNReal_eq_zero (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hR : R immediateOccupationSet ≠ 1) :
    ∀ᵐ ω ∂P, lebesgueNNReal (Ξ ω) = 0 := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  set τ : Ω → WithTop ℝ≥0 := fun ω ↦ firstOccupation (Ξ ω) with hτdef
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_firstOccupation hΞ
  have hle : hτ.ambientSpace ≤ m := fun _ h ↦ h.1
  have hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = ((τ ω).untopD 0 : ℝ≥0) := by
    intro ω hne
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hx, WithTop.untopD_coe]
  have hmem : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (τ ω).untopD 0 ∈ Ξ ω ∧
      entryTime {s | (τ ω).untopD 0 + s ∈ Ξ ω} ∈ immediateOccupationSet := by
    filter_upwards [hΞ.mem_of_frequently] with ω hright hne
    have hx : firstOccupation (Ξ ω) = ((τ ω).untopD 0 : ℝ≥0) := hτσ ω hne
    refine ⟨mem_of_firstOccupation_eq hright hx, ?_⟩
    refine (entryTime_mem_immediateOccupationSet_iff (C := {s | (τ ω).untopD 0 + s ∈ Ξ ω})
      (rightClosed_add_shift hright _)).2 fun ε hε ↦ ?_
    rw [lebesgueNNReal_shift_inter_Iic]
    exact occupation_pos_of_firstOccupation_eq hx hε
  have hF : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hcongr : {ω | entryTime {s | (τ ω).untopD 0 + s ∈ Ξ ω} ∈ immediateOccupationSet ∧ τ ω ≠ ⊤}.indicator
      (fun _ ↦ (1 : ℝ)) =ᵐ[P] {ω | τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hmem] with ω hω
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact if_congr ⟨And.right, fun h ↦ ⟨(hω h).2, h⟩⟩ rfl rfl
  have hce : P[{ω | τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) | hτ.ambientSpace] =
      {ω | τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hle (Measurable.indicator measurable_const hF).stronglyMeasurable
      ((integrable_const (1 : ℝ)).indicator (hle _ hF))
  filter_upwards [hmem, hΞ.condProb_shift τ hτ (fun ω ↦ (τ ω).untopD 0) measurableSet_immediateOccupationSet hτσ,
    condExp_congr_ae (m := hτ.ambientSpace) hcongr] with ω h1 h2 h3
  by_cases h : τ ω = ⊤
  · exact lebesgueNNReal_eq_zero_of_firstOccupation_eq_top h
  · exfalso
    have h4 := (h2 h (h1 h).1).symm.trans h3
    rw [hce, Set.indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from h)] at h4
    exact hR ((ENNReal.toReal_eq_one_iff _).1 h4)

private lemma mem_support_restrict_of_occupation {C : Set ℝ≥0} {x : ℝ≥0}
    (h : ∀ ε : ℝ≥0, 0 < ε → 0 < lebesgueNNReal (C ∩ Set.Icc x (x + ε))) :
    x ∈ (lebesgueNNReal.restrict C).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨u, hxu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds hU : U ∈ 𝓝[≥] x)
  have hpos := h (u - x) (tsub_pos_of_lt hxu)
  rw [add_tsub_cancel_of_le (le_of_lt hxu)] at hpos
  refine lt_of_lt_of_le hpos ?_
  calc lebesgueNNReal (C ∩ Set.Icc x u) = lebesgueNNReal.restrict C (Set.Icc x u) := by
        rw [Measure.restrict_apply measurableSet_Icc, Set.inter_comm]
    _ ≤ lebesgueNNReal.restrict C U := measure_mono hu

/-- With immediate occupation, the support of Lebesgue measure on `Ξ` is almost surely the closure
of `Ξ`. -/
private lemma ae_support_eq_closure (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R immediateOccupationSet = 1) :
    ∀ᵐ ω ∂P, (lebesgueNNReal.restrict (Ξ ω)).support = closure (Ξ ω) := by
  have hq (q : ℚ) : ∀ᵐ ω ∂P, ∀ x : ℝ≥0, entryTime (Ξ ω) (Real.toNNReal q) = x →
      x ∈ (lebesgueNNReal.restrict (Ξ ω)).support := by
    have hτσ : ∀ ω, entryTime (Ξ ω) (Real.toNNReal q) ≠ ⊤ →
        entryTime (Ξ ω) (Real.toNNReal q) = ((entryTime (Ξ ω) (Real.toNNReal q)).untopD 0 : ℝ≥0) := by
      intro ω hne
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← hx, WithTop.untopD_coe]
    filter_upwards [ae_shift_event_of_measure_eq_one hΞ (isStoppingTime_entryTime h𝓕 hΞ (Real.toNNReal q)) hτσ
      measurableSet_immediateOccupationSet hR (ae_untopD_entryTime_mem hΞ _), hΞ.mem_of_frequently] with ω h1 hright x hx
    have h2 := h1 (by rw [hx]; exact WithTop.coe_ne_top)
    rw [hx, WithTop.untopD_coe] at h2
    refine mem_support_restrict_of_occupation fun ε hε ↦ ?_
    rw [← lebesgueNNReal_shift_inter_Iic]
    exact (entryTime_mem_immediateOccupationSet_iff (rightClosed_add_shift hright x)).1 h2 ε hε
  filter_upwards [ae_all_iff.2 hq, hΞ.zero_mem, hΞ.mem_of_frequently] with ω hω h0 hright
  refine Set.Subset.antisymm (Measure.support_restrict_subset.trans Set.inter_subset_left) ?_
  rw [← closure_entryTime_rat_eq hright h0]
  refine closure_minimal ?_ Measure.isClosed_support
  rintro x ⟨q, -, hx⟩
  exact hω q x hx

/-- Exactly one holds: almost surely `Ξ` has Lebesgue measure `0`, or almost surely the support of
Lebesgue measure on `Ξ` is the closure of `Ξ`. -/
theorem xor_ae_lebesgueNNReal_eq_zero_ae_support_eq_closure (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Xor (∀ᵐ ω ∂P, lebesgueNNReal (Ξ ω) = 0)
      (∀ᵐ ω ∂P, (lebesgueNNReal.restrict (Ξ ω)).support = closure (Ξ ω)) := by
  have hexcl : (∀ᵐ ω ∂P, lebesgueNNReal (Ξ ω) = 0) →
      ¬ ∀ᵐ ω ∂P, (lebesgueNNReal.restrict (Ξ ω)).support = closure (Ξ ω) := by
    intro h1 h2
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [h1, h2, hΞ.zero_mem] with ω h1 h2 h0
      rw [Measure.restrict_eq_zero.2 h1, Measure.support_zero] at h2
      exact (h2 ▸ subset_closure h0 : (0 : ℝ≥0) ∈ (∅ : Set ℝ≥0))
    exact hfalse.exists.elim fun _ h ↦ h
  by_cases hR : R immediateOccupationSet = 1
  · have h := ae_support_eq_closure h𝓕 hΞ hR
    exact Or.inr ⟨h, fun h' ↦ hexcl h' h⟩
  · have h := ae_lebesgueNNReal_eq_zero hΞ hR
    exact Or.inl ⟨h, hexcl h⟩

end Occupation

end Kallenberg.Internal.LocalTime
