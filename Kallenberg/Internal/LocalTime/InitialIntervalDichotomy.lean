/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.RegenerativeLaws

/-! # Regenerative sets: nowhere dense, or the closure of its interior

The event that a regenerative set `Ξ` contains an interval `[0, ε)` has probability `0` or `1`. By
regeneration at the entry times after rational times, `Ξ` is nowhere dense in the first case, and
has a dense interior in the second. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

section Deterministic

/-- The germ event that the set contains an interval `[0, ε)`, in terms of the entry process: see
`hasInitialInterval_iff_entryInitialInterval`. -/
def entryInitialIntervalSet : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | ∃ q : {q : ℚ // 0 < q}, ∀ r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1},
    x (Real.toNNReal r.1) ≤ (Real.toNNReal r.1 : WithTop ℝ≥0)}

/-- The event `entryInitialIntervalSet` is measurable. -/
theorem measurableSet_entryInitialIntervalSet : MeasurableSet entryInitialIntervalSet := by
  have h : MeasurableSet (⋃ q : {q : ℚ // 0 < q},
      ⋂ r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1},
        {x : ℝ≥0 → WithTop ℝ≥0 | x (Real.toNNReal r.1) ≤ (Real.toNNReal r.1 : WithTop ℝ≥0)}) := by
    refine MeasurableSet.iUnion (f := fun q : {q : ℚ // 0 < q} =>
      ⋂ r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1},
        {x : ℝ≥0 → WithTop ℝ≥0 | x (Real.toNNReal r.1) ≤ (Real.toNNReal r.1 : WithTop ℝ≥0)}) ?_
    intro q
    refine MeasurableSet.iInter (f := fun r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1} =>
      {x : ℝ≥0 → WithTop ℝ≥0 | x (Real.toNNReal r.1) ≤ (Real.toNNReal r.1 : WithTop ℝ≥0)}) ?_
    intro r
    exact measurableSet_le (measurable_pi_apply (Real.toNNReal r.1)) measurable_const
  convert h using 1
  ext x
  simp [entryInitialIntervalSet]

/-- A set that contains its limits from the right contains an interval `[0, ε)` iff its entry
process is in `entryInitialIntervalSet`. -/
theorem hasInitialInterval_iff_entryInitialInterval {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    (∃ ε : ℝ≥0, 0 < ε ∧ Set.Ico 0 ε ⊆ C) ↔
      (fun r : ℝ≥0 ↦ entryTime C r) ∈ entryInitialIntervalSet := by
  constructor
  · rintro ⟨ε, hεpos, hsub⟩
    obtain ⟨q, hqnonneg, hqpos, hqlt⟩ := (NNReal.lt_iff_exists_rat_btwn (0 : ℝ≥0) ε).mp hεpos
    have hqposQ : (0 : ℚ) < q := by
      have hR : (0 : ℝ) < (q : ℝ) := Real.toNNReal_pos.mp hqpos
      exact_mod_cast hR
    refine ⟨⟨q, hqposQ⟩, ?_⟩
    intro r
    let rnn : ℝ≥0 := Real.toNNReal r.1
    let qnn : ℝ≥0 := Real.toNNReal q
    have hrε : rnn < ε := by
      have hcoer : (rnn : ℝ) = (r.1 : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr r.2.1)
      have hcoeq : (qnn : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hqnonneg)
      have hle : (rnn : ℝ) ≤ (qnn : ℝ) := by
        rw [hcoer, hcoeq]
        exact_mod_cast r.2.2
      have hlt : (qnn : ℝ) < (ε : ℝ) := NNReal.coe_lt_coe.mpr hqlt
      exact NNReal.coe_lt_coe.mp (lt_of_le_of_lt hle hlt)
    have hmem : rnn ∈ C := hsub ⟨bot_le, hrε⟩
    have heq : entryTime C rnn = (rnn : WithTop ℝ≥0) :=
      (entryTime_mem_and_eq_self_iff hC rnn).2.mpr hmem
    change entryTime C rnn ≤ (rnn : WithTop ℝ≥0)
    rw [heq]
  · rintro ⟨q, hq⟩
    let ε : ℝ≥0 := Real.toNNReal q.1
    have hεpos : 0 < ε := by
      have hR : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
      exact Real.toNNReal_pos.mpr hR
    refine ⟨ε, hεpos, ?_⟩
    intro s hs
    apply hC s
    rw [(nhdsGT_basis s).frequently_iff]
    intro u hsu
    have hmin : s < min ε u := lt_min hs.2 hsu
    obtain ⟨r, hr0, hrs, hru⟩ := (NNReal.lt_iff_exists_rat_btwn s (min ε u)).mp hmin
    let rnn : ℝ≥0 := Real.toNNReal r
    have hrs' : s < rnn := hrs
    have hru' : rnn < min ε u := hru
    have hr_le_eps : rnn ≤ ε := (le_min_iff.mp hru'.le).1
    have hr_ge0 : (0 : ℚ) ≤ r := hr0
    have hr_le_q : r ≤ q.1 := by
      have hcoer : (rnn : ℝ) = (r : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr0)
      have hcoeq : (ε : ℝ) = (q.1 : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (le_of_lt q.2))
      have hleR : (rnn : ℝ) ≤ (ε : ℝ) := NNReal.coe_le_coe.mpr hr_le_eps
      rw [hcoer, hcoeq] at hleR
      exact_mod_cast hleR
    have hle_entry : entryTime C rnn ≤ (rnn : WithTop ℝ≥0) := hq ⟨r, ⟨hr_ge0, hr_le_q⟩⟩
    have heq : entryTime C rnn = (rnn : WithTop ℝ≥0) :=
      le_antisymm hle_entry (le_entryTime C rnn)
    have hrnnC : rnn ∈ C := (entryTime_mem_and_eq_self_iff hC rnn).2.mp heq
    exact ⟨rnn, ⟨hrs', hru'.trans_le (min_le_right _ _)⟩, hrnnC⟩

private lemma exists_lt_mem_of_mem_nhds {s : ℝ≥0} {O : Set ℝ≥0} (hO : O ∈ 𝓝 s)
    {u : ℝ≥0} (hsu : s < u) : ∃ v ∈ Set.Ioo s u, v ∈ O := by
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hO
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  have hδpos : 0 < δ := Real.toNNReal_pos.mpr (half_pos hεpos)
  have hδcoe : (δ : ℝ) = ε / 2 := Real.coe_toNNReal _ (half_pos hεpos).le
  have hmin : s < min u (s + δ) := lt_min hsu (lt_add_of_pos_right s hδpos)
  obtain ⟨v, hsv, hvmin⟩ := exists_between hmin
  have hvu : v < u := hvmin.trans_le (min_le_left _ _)
  have hvδ : v < s + δ := hvmin.trans_le (min_le_right _ _)
  have hvball : v ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    have hsvR : (s : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hsv.le
    have hvδR : (v : ℝ) < (s : ℝ) + (δ : ℝ) := NNReal.coe_lt_coe.mpr hvδ
    rw [abs_of_nonneg (sub_nonneg.mpr hsvR)]
    linarith
  exact ⟨v, ⟨hsv, hvu⟩, hball hvball⟩

private lemma interior_closure_subset_of_rightClosed {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    interior (closure C) ⊆ C := by
  intro s hs
  by_contra hnotC
  have hnotfreq : ¬ ∃ᶠ u in 𝓝[>] s, u ∈ C := fun hf => hnotC (hC s hf)
  have hev : ∀ᶠ u in 𝓝[>] s, u ∉ C := Filter.not_frequently.mp hnotfreq
  rw [(nhdsGT_basis s).eventually_iff] at hev
  obtain ⟨u, hsu, hu⟩ := hev
  have hIoo_compl : Set.Ioo s u ⊆ Cᶜ := by
    intro v hv hvC
    exact hu hv hvC
  have hclsub : closure C ⊆ (Set.Ioo s u)ᶜ := by
    apply closure_minimal ?_ isOpen_Ioo.isClosed_compl
    intro v hv hvIoo
    exact hIoo_compl hvIoo hv
  have hO : closure C ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
  obtain ⟨v, hvIoo, hvcl⟩ := exists_lt_mem_of_mem_nhds hO hsu
  exact hclsub hvcl hvIoo

private lemma right_interval_subset_of_mem_interior_closure {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {x : ℝ≥0}
    (hx : x ∈ interior (closure C)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ Set.Ico x (x + δ) ⊆ C := by
  have hO : closure C ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hO
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  have hδpos : 0 < δ := Real.toNNReal_pos.mpr (half_pos hεpos)
  have hδcoe : (δ : ℝ) = ε / 2 := Real.coe_toNNReal _ (half_pos hεpos).le
  refine ⟨δ, hδpos, ?_⟩
  intro y hy
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    have hxy : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.mpr hy.1
    have hyδ : (y : ℝ) < (x : ℝ) + (δ : ℝ) := NNReal.coe_lt_coe.mpr hy.2
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  have hyint : y ∈ interior (closure C) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyball) hball
  exact interior_closure_subset_of_rightClosed hC hyint

private lemma exists_rat_mem_interior_closure {C : Set ℝ≥0}
    (hne : (interior (closure C)).Nonempty) :
    ∃ q : ℚ, 0 ≤ q ∧ Real.toNNReal q ∈ interior (closure C) := by
  rcases hne with ⟨s, hs⟩
  by_cases hs0 : s = 0
  · refine ⟨0, le_rfl, ?_⟩
    simp only [Rat.cast_zero, Real.toNNReal_zero]
    rwa [hs0] at hs
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    have hO : interior (closure C) ∈ 𝓝 s := isOpen_interior.mem_nhds hs
    obtain ⟨l, u, hsIoo, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' (a := s) ⟨0, hspos⟩ ⟨s + 1, lt_add_one s⟩).mp hO
    have hls : l < s := hsIoo.1
    have hlt : max (0 : ℝ≥0) l < s := max_lt hspos hls
    obtain ⟨q, hq0, hqmax, hqlt⟩ :=
      (NNReal.lt_iff_exists_rat_btwn (max (0 : ℝ≥0) l) s).mp hlt
    refine ⟨q, hq0, ?_⟩
    apply hsub
    have hrl : l < Real.toNNReal q := lt_of_le_of_lt (le_max_right _ _) hqmax
    have hrs : Real.toNNReal q < s := hqlt
    exact ⟨hrl, hrs.trans hsIoo.2⟩

private lemma closure_interior_eq_of_entryTime_subset {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (h0 : 0 ∈ C)
    (hsub : ∀ (q : ℚ), 0 ≤ q → ∀ x : ℝ≥0,
      entryTime C (Real.toNNReal q) = (x : WithTop ℝ≥0) → x ∈ closure (interior C)) :
    closure (interior C) = closure C := by
  let S : Set ℝ≥0 := {x | ∃ q : ℚ, 0 ≤ q ∧ entryTime C (Real.toNNReal q) = (x : WithTop ℝ≥0)}
  have hSsub : S ⊆ closure (interior C) := by
    rintro x ⟨q, hq, hx⟩
    exact hsub q hq x hx
  have hclsub : closure S ⊆ closure (interior C) :=
    closure_minimal hSsub isClosed_closure
  have heq : closure S = closure C := closure_entryTime_rat_eq hC h0
  have hrev : closure C ⊆ closure (interior C) := by
    rwa [← heq]
  exact le_antisymm (closure_mono interior_subset) hrev

private lemma isNowhereDense_of_no_shifted_initialInterval {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    (hno : ∀ (q : ℚ), 0 ≤ q → ∀ x : ℝ≥0,
      entryTime C (Real.toNNReal q) = (x : WithTop ℝ≥0) →
      ¬ ∃ δ : ℝ≥0, 0 < δ ∧ Set.Ico x (x + δ) ⊆ C) :
    IsNowhereDense C := by
  rw [IsNowhereDense]
  by_contra hne
  have hnon : (interior (closure C)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨q, hq0, hqint⟩ := exists_rat_mem_interior_closure hnon
  let x : ℝ≥0 := Real.toNNReal q
  have hxC : x ∈ C := interior_closure_subset_of_rightClosed hC hqint
  have hxeq : entryTime C x = (x : WithTop ℝ≥0) :=
    (entryTime_mem_and_eq_self_iff hC x).2.mpr hxC
  have hri := right_interval_subset_of_mem_interior_closure hC hqint
  exact hno q hq0 x hxeq hri

private lemma not_isNowhereDense_and_closure_interior_eq {C : Set ℝ≥0} (h0 : 0 ∈ C) :
    ¬ (IsNowhereDense C ∧ closure (interior C) = closure C) := by
  rintro ⟨hnd, heq⟩
  rw [IsNowhereDense] at hnd
  have hsub : interior C ⊆ interior (closure C) := interior_mono subset_closure
  rw [hnd] at hsub
  have hint : interior C = ∅ := Set.Subset.antisymm hsub (Set.empty_subset _)
  have hcl : closure C = ∅ := by
    rw [← heq, hint, closure_empty]
  have h0cl : (0 : ℝ≥0) ∈ closure C := subset_closure h0
  rw [hcl] at h0cl
  exact h0cl

end Deterministic

section Random

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

/-- The germ event that `Ξ` contains an interval `[0, ε)` belongs to `𝓕 0`. -/
theorem measurableSet_entryInitialInterval_preimage (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    MeasurableSet[𝓕 0] {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈ entryInitialIntervalSet} := by
  apply measurableSet_zero_of_forall_pos
  intro t ht
  have hset_eq : {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈ entryInitialIntervalSet} =
      ⋃ q : {q : ℚ // 0 < q ∧ (q : ℝ) < t},
        ⋂ r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1},
          {ω | entryTime (Ξ ω) (Real.toNNReal r.1) ≤
            (Real.toNNReal r.1 : WithTop ℝ≥0)} := by
    ext ω
    simp only [entryInitialIntervalSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨q, hq⟩
      have hmin : (0 : ℝ) < min (q.1 : ℝ) (t : ℝ) :=
        lt_min (by exact_mod_cast q.2) ht
      obtain ⟨q', hq'0, hq'lt⟩ := exists_rat_btwn hmin
      have hq'pos : 0 < q' := by exact_mod_cast hq'0
      have hq'ltqR : (q' : ℝ) < (q.1 : ℝ) := lt_of_lt_of_le hq'lt (min_le_left _ _)
      have hq'ltq : q' < q.1 := by exact_mod_cast hq'ltqR
      have hq'ltt : (q' : ℝ) < t := lt_of_lt_of_le hq'lt (min_le_right _ _)
      refine ⟨⟨q', ⟨hq'pos, hq'ltt⟩⟩, ?_⟩
      intro r
      exact hq ⟨r.1, ⟨r.2.1, le_of_lt (lt_of_le_of_lt r.2.2 hq'ltq)⟩⟩
    · rintro ⟨q, hq⟩
      refine ⟨⟨q.1, q.2.1⟩, ?_⟩
      intro r
      exact hq ⟨r.1, r.2⟩
  rw [hset_eq]
  refine MeasurableSet.iUnion (f := fun q : {q : ℚ // 0 < q ∧ (q : ℝ) < t} =>
    ⋂ r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1},
      {ω | entryTime (Ξ ω) (Real.toNNReal r.1) ≤
        (Real.toNNReal r.1 : WithTop ℝ≥0)}) ?_
  intro q
  refine MeasurableSet.iInter (f := fun r : {r : ℚ // 0 ≤ r ∧ r ≤ q.1} =>
    {ω | entryTime (Ξ ω) (Real.toNNReal r.1) ≤
      (Real.toNNReal r.1 : WithTop ℝ≥0)}) ?_
  intro r
  have hqnn_lt : Real.toNNReal q.1 < t := by
    have hcoeq : ((Real.toNNReal q.1 : ℝ≥0) : ℝ) = (q.1 : ℝ) :=
      Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (le_of_lt q.2.1))
    have h1 : (Real.toNNReal q.1 : ℝ) < (t : ℝ) := by
      rw [hcoeq]
      exact q.2.2
    exact NNReal.coe_lt_coe.mp h1
  have hrle : Real.toNNReal r.1 ≤ Real.toNNReal q.1 := by
    apply Real.toNNReal_mono
    exact_mod_cast r.2.2
  have hrt : Real.toNNReal r.1 ≤ t := le_of_lt (lt_of_le_of_lt hrle hqnn_lt)
  exact 𝓕.mono hrt _
    (isStoppingTime_entryTime h𝓕 hΞ (Real.toNNReal r.1) (Real.toNNReal r.1))

private lemma closure_eq_of_transfer_initialInterval (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hR1 : R entryInitialIntervalSet = 1) :
    ∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω) := by
  have hgood : ∀ᵐ ω ∂P, 0 ∈ Ξ ω ∧ ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ Ξ ω) → t ∈ Ξ ω := by
    filter_upwards [hΞ.zero_mem, hΞ.mem_of_frequently] with ω h0 hright
    exact ⟨h0, hright⟩
  have hqae : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂P,
      entryTime (Ξ ω) (Real.toNNReal q.1) ≠ ⊤ →
        ∀ x : ℝ≥0, entryTime (Ξ ω) (Real.toNNReal q.1) = (x : WithTop ℝ≥0) →
          x ∈ closure (interior (Ξ ω)) := by
    intro q
    let r : ℝ≥0 := Real.toNNReal q.1
    let τ : Ω → WithTop ℝ≥0 := fun ω => entryTime (Ξ ω) r
    let σ : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
    have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_entryTime h𝓕 hΞ r
    have hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω := fun ω hne ↦ eq_coe_untopD hne
    have hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω := ae_untopD_entryTime_mem hΞ r
    have htr := ae_shift_event_of_measure_eq_one hΞ hτ hτσ measurableSet_entryInitialIntervalSet hR1 hFG
    filter_upwards [htr, hgood] with ω hω hgoodω hne x hx
    have hxmem : x ∈ Ξ ω := (entryTime_mem_and_eq_self_iff hgoodω.2 r).1 x hx
    have hσx : σ ω = x := by
      dsimp [σ, τ]
      rw [hx]
      exact WithTop.untopD_coe 0 x
    have hshift : (fun u : ℝ≥0 ↦ entryTime {s : ℝ≥0 | x + s ∈ Ξ ω} u) ∈
        entryInitialIntervalSet := by
      simpa [hσx] using hω hne
    have hCshift_right : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ {s : ℝ≥0 | x + s ∈ Ξ ω}) →
        t ∈ {s : ℝ≥0 | x + s ∈ Ξ ω} :=
      rightClosed_add_shift hgoodω.2 x
    have hinit := (hasInitialInterval_iff_entryInitialInterval hCshift_right).mpr hshift
    rcases hinit with ⟨ε, hεpos, hsub⟩
    have hsubset : Set.Ioo x (x + ε) ⊆ Ξ ω := by
      intro s hs
      have hxs : x ≤ s := hs.1.le
      let u : ℝ≥0 := s - x
      have hu0 : (0 : ℝ≥0) ≤ u := bot_le
      have huε : u < ε := by
        have hsR : (s : ℝ) < (x : ℝ) + (ε : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hs.2
          simpa [NNReal.coe_add] using this
        have hxle : (x : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hxs
        have hcoe : (u : ℝ) = (s : ℝ) - (x : ℝ) := by
          dsimp [u]
          exact NNReal.coe_sub hxs
        rw [← NNReal.coe_lt_coe, hcoe]
        linarith
      have huI : u ∈ Set.Ico 0 ε := ⟨hu0, huε⟩
      have hxu : x + u = s := add_tsub_cancel_of_le hxs
      have := hsub huI
      simpa [hxu] using this
    have hsubset_int : Set.Ioo x (x + ε) ⊆ interior (Ξ ω) :=
      interior_maximal hsubset isOpen_Ioo
    have hxcl : x ∈ closure (Set.Ioo x (x + ε)) := by
      have hne : x ≠ x + ε := ne_of_lt (lt_add_of_pos_right x hεpos)
      rw [closure_Ioo hne]
      exact ⟨le_rfl, (lt_add_of_pos_right x hεpos).le⟩
    exact closure_mono hsubset_int hxcl
  have hall := ae_all_iff.mpr hqae
  filter_upwards [hall, hgood] with ω hω hgoodω
  apply closure_interior_eq_of_entryTime_subset hgoodω.2 hgoodω.1
  intro q hq x hx
  exact hω ⟨q, hq⟩ (by rw [hx]; exact WithTop.coe_ne_top (a := x)) x hx

private lemma nowhereDense_of_transfer_no_initialInterval (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hR0 : R entryInitialIntervalSet = 0) :
    ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω) := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  have hRc : R entryInitialIntervalSetᶜ = 1 := by
    rw [prob_compl_eq_one_sub measurableSet_entryInitialIntervalSet, hR0, tsub_zero]
  have hgood : ∀ᵐ ω ∂P, 0 ∈ Ξ ω ∧ ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ Ξ ω) → t ∈ Ξ ω := by
    filter_upwards [hΞ.zero_mem, hΞ.mem_of_frequently] with ω h0 hright
    exact ⟨h0, hright⟩
  have hqae : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂P,
      entryTime (Ξ ω) (Real.toNNReal q.1) ≠ ⊤ →
        ∀ x : ℝ≥0, entryTime (Ξ ω) (Real.toNNReal q.1) = (x : WithTop ℝ≥0) →
          ¬ ∃ δ : ℝ≥0, 0 < δ ∧ Set.Ico x (x + δ) ⊆ Ξ ω := by
    intro q
    let r : ℝ≥0 := Real.toNNReal q.1
    let τ : Ω → WithTop ℝ≥0 := fun ω => entryTime (Ξ ω) r
    let σ : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
    have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_entryTime h𝓕 hΞ r
    have hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω := fun ω hne ↦ eq_coe_untopD hne
    have hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω := ae_untopD_entryTime_mem hΞ r
    have htr := ae_shift_event_of_measure_eq_one hΞ hτ hτσ measurableSet_entryInitialIntervalSet.compl hRc hFG
    filter_upwards [htr, hgood] with ω hω hgoodω hne x hx hinit
    rcases hinit with ⟨δ, hδpos, hsub⟩
    have hxmem : x ∈ Ξ ω := (entryTime_mem_and_eq_self_iff hgoodω.2 r).1 x hx
    have hσx : σ ω = x := by
      dsimp [σ, τ]
      rw [hx]
      exact WithTop.untopD_coe 0 x
    have hCshift_right : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ {s : ℝ≥0 | x + s ∈ Ξ ω}) →
        t ∈ {s : ℝ≥0 | x + s ∈ Ξ ω} :=
      rightClosed_add_shift hgoodω.2 x
    have hshift_init : ∃ ε : ℝ≥0, 0 < ε ∧ Set.Ico 0 ε ⊆ {s : ℝ≥0 | x + s ∈ Ξ ω} := by
      refine ⟨δ, hδpos, ?_⟩
      intro u hu
      have hxu : x + u ∈ Set.Ico x (x + δ) := by
        constructor
        · simp
        · have huR : (u : ℝ) < (δ : ℝ) := NNReal.coe_lt_coe.mpr hu.2
          rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add]
          linarith
      exact hsub hxu
    have hshift_mem : (fun u : ℝ≥0 ↦ entryTime {s : ℝ≥0 | x + s ∈ Ξ ω} u) ∈
        entryInitialIntervalSet :=
      (hasInitialInterval_iff_entryInitialInterval hCshift_right).mp hshift_init
    have hmemσ : (fun u : ℝ≥0 ↦ entryTime {s : ℝ≥0 | σ ω + s ∈ Ξ ω} u) ∈
        entryInitialIntervalSet := by
      simpa [hσx] using hshift_mem
    exact (hω hne) hmemσ
  have hall := ae_all_iff.mpr hqae
  filter_upwards [hall, hgood] with ω hω hgoodω
  apply isNowhereDense_of_no_shifted_initialInterval hgoodω.2
  intro q hq x hx
  exact hω ⟨q, hq⟩ (by rw [hx]; exact WithTop.coe_ne_top (a := x)) x hx

private lemma not_ae_isNowhereDense_and_closure_interior_eq
    (h0 : ∀ᵐ ω ∂P, 0 ∈ Ξ ω)
    (hnd : ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω))
    (heq : ∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω)) : False := by
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [h0, hnd, heq] with ω h0' h1 h2
    exact not_isNowhereDense_and_closure_interior_eq h0' ⟨h1, h2⟩
  have huniv : P (Set.univ : Set Ω) = 0 := by
    have hnull := ae_iff.mp hfalse
    convert hnull using 2
    ext ω
    simp
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- Exactly one holds: almost surely `Ξ` is nowhere dense, or almost surely the closure of the
interior of `Ξ` is the closure of `Ξ`. -/
theorem xor_ae_isNowhereDense_ae_closure_interior_eq (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Xor (∀ᵐ ω ∂P, IsNowhereDense (Ξ ω))
      (∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω)) := by
  let B : Set (ℝ≥0 → WithTop ℝ≥0) := entryInitialIntervalSet
  let A : Set Ω := {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈ B}
  have hAmeas : MeasurableSet[𝓕 0] A :=
    measurableSet_entryInitialInterval_preimage h𝓕 hΞ
  have hzeroone := entryProcess_zero_one hΞ measurableSet_entryInitialIntervalSet hAmeas
  have hE : Measurable fun ω : Ω ↦ (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) :=
    measurable_entryProcess h𝓕 hΞ
  have hlaw : R B = P A := by
    rw [entryProcess_law_eq_map h𝓕 hΞ, Measure.map_apply hE measurableSet_entryInitialIntervalSet]
    rfl
  rw [hlaw] at hzeroone
  rcases hzeroone with hP0 | hP1
  · left
    have hnd := nowhereDense_of_transfer_no_initialInterval h𝓕 hΞ (by rw [hlaw, hP0])
    exact ⟨hnd, fun hconj =>
      not_ae_isNowhereDense_and_closure_interior_eq hΞ.zero_mem hnd hconj⟩
  · right
    have heq := closure_eq_of_transfer_initialInterval h𝓕 hΞ (by rw [hlaw, hP1])
    exact ⟨heq, fun hnd =>
      not_ae_isNowhereDense_and_closure_interior_eq hΞ.zero_mem hnd heq⟩

end Random

end Kallenberg.Internal.LocalTime
