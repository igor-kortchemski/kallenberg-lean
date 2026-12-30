/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.RegenerativeLaws

/-! # Regenerative sets: locally finite, or without isolated points

The event that a regenerative set `Ξ` meets every interval `(0, ε)` has probability `0` or `1`. In
the first case the successive points of `Ξ` tend to infinity, so that `Ξ` is locally finite. In the
second, no point of `Ξ` is isolated. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

section Return

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

/-- The germ event that the set meets every interval `(0, ε)`, in terms of the entry process: see
`immediateReturn_iff_entryImmediateReturnSet`. -/
def entryImmediateReturnSet : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | ∀ k : ℕ, ∃ n : ℕ,
    x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ (((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}

/-- The event `entryImmediateReturnSet` is measurable. -/
theorem measurableSet_entryImmediateReturnSet :
    MeasurableSet entryImmediateReturnSet := by
  have h : MeasurableSet (⋂ k : ℕ, ⋃ n : ℕ,
      {x : ℝ≥0 → WithTop ℝ≥0 |
        x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ (((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}) := by
    refine MeasurableSet.iInter (f := fun k : ℕ => ⋃ n : ℕ,
      {x : ℝ≥0 → WithTop ℝ≥0 |
        x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ (((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}) ?_
    intro k
    refine MeasurableSet.iUnion (f := fun n : ℕ =>
      {x : ℝ≥0 → WithTop ℝ≥0 |
        x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ (((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}) ?_
    intro n
    exact measurableSet_le (measurable_pi_apply _) measurable_const
  convert h using 1
  ext x
  simp [entryImmediateReturnSet]

/-- A set that contains its limits from the right meets every interval `(0, ε)` iff its entry
process is in `entryImmediateReturnSet`. -/
theorem immediateReturn_iff_entryImmediateReturnSet {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    (∀ ε : ℝ≥0, 0 < ε → ∃ s ∈ C, 0 < s ∧ s < ε) ↔
      (fun r : ℝ≥0 ↦ entryTime C r) ∈ entryImmediateReturnSet := by
  constructor
  · intro h k
    have hδ : 0 < (1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) := by positivity
    obtain ⟨s, hsC, hs0, hslt⟩ := h _ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs0
    rw [← Nat.cast_add_one] at hn
    refine ⟨n, ?_⟩
    have hle : entryTime C ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ (s : WithTop ℝ≥0) := by
      apply sInf_le
      exact ⟨s, ⟨hn.le, hsC⟩, rfl⟩
    exact hle.trans (by exact (WithTop.coe_le_coe (α := ℝ≥0)).mpr hslt.le)
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [← Nat.cast_add_one] at hk
    obtain ⟨n, hn⟩ := h k
    let q : ℝ≥0 := (1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hqpos : 0 < q := by positivity
    have hne : entryTime C q ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt (WithTop.coe_lt_top ((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)))) hn
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
    have hxC : x ∈ C := (entryTime_mem_and_eq_self_iff hC q).1 x hx.symm
    have hxq : q ≤ x := (WithTop.coe_le_coe (α := ℝ≥0)).mp (hx ▸ le_entryTime C q)
    have hxle : x ≤ (1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) := (WithTop.coe_le_coe (α := ℝ≥0)).mp (hx ▸ hn)
    have hltx : (0 : ℝ≥0) < x := lt_of_lt_of_le hqpos hxq
    have hltε : x < ε := lt_of_le_of_lt hxle hk
    exact ⟨x, hxC, hltx, hltε⟩

/-- The germ event that `Ξ` meets every interval `(0, ε)` belongs to `𝓕 0`. -/
theorem measurableSet_entryImmediateReturn_preimage (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    MeasurableSet[𝓕 0] {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈
      entryImmediateReturnSet} := by
  apply measurableSet_zero_of_forall_pos
  intro t ht
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt ht
  rw [← Nat.cast_add_one] at hk0
  have hset_eq : {ω | (fun r : ℝ≥0 ↦ entryTime (Ξ ω) r) ∈ entryImmediateReturnSet} =
      ⋂ k : {k : ℕ // k0 ≤ k}, ⋃ n : ℕ,
        {ω | entryTime (Ξ ω) ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤
          (((1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)} := by
    ext ω
    simp only [entryImmediateReturnSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h k
      exact h k.1
    · intro h k
      by_cases hk : k0 ≤ k
      · exact h ⟨k, hk⟩
      · have hklt : k < k0 := not_le.mp hk
        obtain ⟨n, hn⟩ := h ⟨k0, le_rfl⟩
        refine ⟨n, ?_⟩
        have hle : ((1 : ℝ≥0) / ((k0 + 1 : ℕ) : ℝ≥0)) ≤ ((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) := by
          apply one_div_le_one_div_of_le (by positivity) ?_
          apply NNReal.coe_le_coe.mp
          exact_mod_cast (Nat.succ_le_succ hklt.le)
        exact hn.trans (by exact (WithTop.coe_le_coe (α := ℝ≥0)).mpr hle)
  rw [hset_eq]
  refine MeasurableSet.iInter (f := fun k : {k : ℕ // k0 ≤ k} => ⋃ n : ℕ,
    {ω | entryTime (Ξ ω) ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤
      (((1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}) ?_
  intro k
  refine MeasurableSet.iUnion (f := fun n : ℕ =>
    {ω | entryTime (Ξ ω) ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤
      (((1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0)) : WithTop ℝ≥0)}) ?_
  intro n
  have hkt : (1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0) ≤ t := by
    have hk0le : (1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0) ≤ (1 : ℝ≥0) / ((k0 + 1 : ℕ) : ℝ≥0) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply NNReal.coe_le_coe.mp
      exact_mod_cast (Nat.succ_le_succ k.2)
    exact hk0le.trans hk0.le
  exact 𝓕.mono hkt _
    (isStoppingTime_entryTime h𝓕 hΞ ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ((1 : ℝ≥0) / ((k.1 + 1 : ℕ) : ℝ≥0)))

private noncomputable def nextEntry (C : Set ℝ≥0) (r : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | r < (t : WithTop ℝ≥0) ∧ t ∈ C})

private noncomputable def pointSeq (C : Set ℝ≥0) : ℕ → WithTop ℝ≥0
  | 0 => 0
  | n + 1 => nextEntry C (pointSeq C n)

private lemma le_nextEntry (C : Set ℝ≥0) (r : WithTop ℝ≥0) : r ≤ nextEntry C r := by
  unfold nextEntry
  by_cases h : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | r < (t : WithTop ℝ≥0) ∧ t ∈ C}).Nonempty
  · refine le_sInf ?_
    rintro _ ⟨t, ⟨hrt, -⟩, rfl⟩
    exact hrt.le
  · rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty]
    exact le_top

private lemma mem_nextEntry_of_eq_coe {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {r : WithTop ℝ≥0} {t : ℝ≥0}
    (h : nextEntry C r = (t : WithTop ℝ≥0)) : t ∈ C := by
  by_contra htC
  apply htC
  apply hC t
  rw [(nhdsGT_basis t).frequently_iff]
  intro u htu
  have hlt : nextEntry C r < (u : WithTop ℝ≥0) := by
    rw [h]
    exact WithTop.coe_lt_coe.mpr htu
  unfold nextEntry at hlt
  obtain ⟨x, hxS, hxu⟩ := sInf_lt_iff.mp hlt
  obtain ⟨s, ⟨hrs, hsC⟩, rfl⟩ := hxS
  have hts : t ≤ s := by
    rw [← WithTop.coe_le_coe, ← h]
    exact sInf_le ⟨s, ⟨hrs, hsC⟩, rfl⟩
  have hne : t ≠ s := fun hts' => htC (hts' ▸ hsC)
  exact ⟨s, ⟨lt_of_le_of_ne hts hne, WithTop.coe_lt_coe.mp hxu⟩, hsC⟩

omit [𝓕.IsRightContinuous] in
private lemma isProgressive_stoppingTime_lt {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsProgressive 𝓕 fun t ω ↦
      ({p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)}).indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
  intro i
  let p1 : Set.Iic i × Ω → ℝ≥0 := fun p ↦ ((p.1 : Set.Iic i) : ℝ≥0)
  have hp1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] p1 :=
    measurable_subtype_coe.comp measurable_fst
  let Iq := {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < i}
  have hmeas : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Set.Iic i × Ω | τ p.2 < (p1 p : WithTop ℝ≥0)} := by
    have hset_eq : {p : Set.Iic i × Ω | τ p.2 < (p1 p : WithTop ℝ≥0)} =
        ⋃ q : Iq, {p : Set.Iic i × Ω | τ p.2 ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0) ∧
          ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0) < (p1 p : WithTop ℝ≥0)} := by
      ext p
      constructor
      · intro hp
        change τ p.2 < (p1 p : WithTop ℝ≥0) at hp
        have hfin : τ p.2 ≠ ⊤ := by
          intro htop
          rw [htop] at hp
          exact not_lt_of_ge le_top hp
        obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hpx : x < p1 p := by
          have hp' : (x : WithTop ℝ≥0) < (p1 p : WithTop ℝ≥0) := hx ▸ hp
          exact NNReal.coe_lt_coe.mp ((WithTop.coe_lt_coe (α := ℝ≥0)).mp hp')
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := NNReal.coe_nonneg x
        obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hpx)
        have hq0 : 0 ≤ q := by exact_mod_cast (le_trans hx0 hxq.le)
        let qnn : ℝ≥0 := Real.toNNReal q
        have hqcoe : (qnn : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hq0)
        have hxqnn : x ≤ qnn := NNReal.coe_le_coe.mp (by rw [hqcoe]; exact hxq.le)
        have hqnnp : qnn < p1 p := NNReal.coe_lt_coe.mp (by rw [hqcoe]; exact hqt)
        have hqlti : qnn < i := lt_of_lt_of_le hqnnp ((p.1 : Set.Iic i).2)
        have hτq : τ p.2 ≤ (qnn : WithTop ℝ≥0) := by
          rw [← hx]
          exact WithTop.coe_le_coe.mpr hxqnn
        have hqp : (qnn : WithTop ℝ≥0) < (p1 p : WithTop ℝ≥0) :=
          WithTop.coe_lt_coe.mpr hqnnp
        refine Set.mem_iUnion.2 ⟨⟨q, ⟨hq0, hqlti⟩⟩, ?_⟩
        simpa [qnn] using And.intro hτq hqp
      · intro hp
        rcases Set.mem_iUnion.1 hp with ⟨q, h1, h2⟩
        exact lt_of_le_of_lt h1 h2
    rw [hset_eq]
    refine MeasurableSet.iUnion (f := fun q : Iq =>
      {p : Set.Iic i × Ω | τ p.2 ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0) ∧
        ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0) < (p1 p : WithTop ℝ≥0)}) ?_
    intro q
    have h1 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
        {p : Set.Iic i × Ω | τ p.2 ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0)} := by
      have hτi : MeasurableSet[𝓕 i]
          {ω : Ω | τ ω ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0)} :=
        𝓕.mono q.2.2.le _ (hτ (Real.toNNReal q.1))
      exact hτi.preimage measurable_snd
    have h2 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
        {p : Set.Iic i × Ω | ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0) <
          (p1 p : WithTop ℝ≥0)} := by
      have hp1top : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
          fun p : Set.Iic i × Ω => (p1 p : WithTop ℝ≥0) := by
        apply measurable_of_Iic
        intro t
        cases t with
        | top =>
            have htop : Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by
              ext p
              simp
            have hset : ((fun p : Set.Iic i × Ω => (p1 p : WithTop ℝ≥0)) ⁻¹'
                Set.Iic (⊤ : WithTop ℝ≥0)) = Set.univ := by
              rw [htop, Set.preimage_univ]
            rw [hset]
            exact MeasurableSet.univ
        | coe r =>
            change MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
              {p : Set.Iic i × Ω | (p1 p : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)}
            have hset : {p : Set.Iic i × Ω | (p1 p : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
                {p : Set.Iic i × Ω | p1 p ≤ r} := by
              ext p
              exact WithTop.coe_le_coe
            rw [hset]
            exact hp1 measurableSet_Iic
      exact measurableSet_lt measurable_const hp1top
    exact h1.inter h2
  have hfun : (fun p : Set.Iic i × Ω =>
      ({p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)}).indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2))
      = ({p : Set.Iic i × Ω | τ p.2 < (p1 p : WithTop ℝ≥0)}).indicator (fun _ ↦ (1 : ℝ)) := by
    rfl
  rw [hfun]
  exact Measurable.indicator measurable_const hmeas

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isProgressive_pointSeq_entry (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ)
    (hσ : IsStoppingTime 𝓕 fun ω => pointSeq (Ξ ω) n) :
    IsProgressive 𝓕 fun t ω => ({p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0) ∧
      p.1 ∈ Ξ p.2}).indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
  classical
  have h1 := isProgressive_stoppingTime_lt hσ
  have h2 := hΞ.isProgressive
  have hmul : IsProgressive 𝓕 fun t ω =>
      (({p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0)}).indicator
        (fun _ ↦ (1 : ℝ)) (t, ω)) * ((Ξ ω).indicator (fun _ ↦ (1 : ℝ)) t) :=
    h1.mul h2
  convert hmul using 1
  ext t ω
  by_cases h : pointSeq (Ξ ω) n < (t : WithTop ℝ≥0) ∧ t ∈ Ξ ω
  · have hmem1 : (t, ω) ∈ {p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0) ∧
        p.1 ∈ Ξ p.2} := h
    have hmemA : (t, ω) ∈ {p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0)} := h.1
    have hmemB : (t, ω) ∈ {p : ℝ≥0 × Ω | p.2 = ω ∧ t ∈ Ξ ω} := ⟨rfl, h.2⟩
    rw [Set.indicator_of_mem hmem1]
    have hB : t ∈ Ξ ω := h.2
    rw [Set.indicator_of_mem hmemA]
    change (1 : ℝ) = (1 : ℝ) * (Ξ ω).indicator (fun _ ↦ (1 : ℝ)) t
    rw [Set.indicator_of_mem hB]
    norm_num
  · by_cases hlt : pointSeq (Ξ ω) n < (t : WithTop ℝ≥0)
    · have hm : t ∉ Ξ ω := fun hm => h ⟨hlt, hm⟩
      have hmemA : (t, ω) ∈ {p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0)} := hlt
      rw [Set.indicator_of_notMem (show (t, ω) ∉ {p : ℝ≥0 × Ω |
        pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ Ξ p.2} from h)]
      rw [Set.indicator_of_mem hmemA]
      change (0 : ℝ) = (1 : ℝ) * (Ξ ω).indicator (fun _ ↦ (1 : ℝ)) t
      rw [Set.indicator_of_notMem hm]
      norm_num
    · rw [Set.indicator_of_notMem (show (t, ω) ∉ {p : ℝ≥0 × Ω |
        pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ Ξ p.2} from h)]
      have hmemA : (t, ω) ∉ {p : ℝ≥0 × Ω | pointSeq (Ξ p.2) n < (p.1 : WithTop ℝ≥0)} := hlt
      rw [Set.indicator_of_notMem hmemA]
      norm_num

private lemma isStoppingTime_pointSeq (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) : ∀ n : ℕ,
    IsStoppingTime 𝓕 fun ω => pointSeq (Ξ ω) n
  | 0 => by
      simpa [pointSeq] using (isStoppingTime_const 𝓕 (0 : ℝ≥0))
  | n + 1 => by
      have ih := isStoppingTime_pointSeq h𝓕 hΞ n
      have hprog := isProgressive_pointSeq_entry hΞ n ih
      have hstop := Kallenberg.isStoppingTime_debut h𝓕 hprog
      convert hstop using 1
      ext ω
      simp [pointSeq, nextEntry, MeasureTheory.debut]

private lemma exists_rat_entryTime_eq_of_not_accPt {C : Set ℝ≥0} {t : ℝ≥0} (htC : t ∈ C) (htpos : 0 < t)
    (hnot : ¬ AccPt t (𝓟 C)) :
    ∃ q : ℚ, 0 ≤ q ∧ entryTime C (Real.toNNReal q) = (t : WithTop ℝ≥0) := by
  rw [accPt_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU, hUC⟩ := hnot
  obtain ⟨u, hut, hu⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, htpos⟩
  obtain ⟨q, hq0, -, -, hq⟩ := exists_rat_entryTime_eq_of_isolated_left htC hut
    fun s hs hsC ↦ hs.2.ne (hUC s ⟨hu ⟨hs.1, hs.2.le⟩, hsC⟩)
  exact ⟨q, hq0, hq⟩

private lemma accPt_of_right_germ {C : Set ℝ≥0} {t : ℝ≥0}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ t + s ∈ C) :
    AccPt t (𝓟 C) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  have hδpos : 0 < δ := Real.toNNReal_pos.mpr (half_pos hεpos)
  have hδcoe : (δ : ℝ) = ε / 2 := Real.coe_toNNReal _ (half_pos hεpos).le
  obtain ⟨s, hs0, hsδ, htsC⟩ := h δ hδpos
  refine ⟨t + s, ⟨?_, htsC⟩, ?_⟩
  · apply hball
    rw [Metric.mem_ball, NNReal.dist_eq]
    have hsRlt : (s : ℝ) < ε := by
      have hh := NNReal.coe_lt_coe.mpr hsδ
      rw [hδcoe] at hh
      linarith
    have hdist : |((t + s : ℝ≥0) : ℝ) - (t : ℝ)| = (s : ℝ) := by
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg s)]
    rw [hdist]
    exact hsRlt
  · intro hEq
    have hR := congrArg (fun x : ℝ≥0 => (x : ℝ)) hEq
    rw [NNReal.coe_add] at hR
    have hsR : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs0
    linarith

private lemma preperfect_of_transfer_immediateReturn (h𝓕 : 𝓕.IsCompleteFor P)
    (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hR1 : R entryImmediateReturnSet = 1) :
    ∀ᵐ ω ∂P, Preperfect (Ξ ω) := by
  have hgood : ∀ᵐ ω ∂P, 0 ∈ Ξ ω ∧ ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ Ξ ω) → t ∈ Ξ ω := by
    filter_upwards [hΞ.zero_mem, hΞ.mem_of_frequently] with ω h0 hright
    exact ⟨h0, hright⟩
  have hqae : ∀ q : {q : ℚ // 0 ≤ q}, ∀ᵐ ω ∂P,
      entryTime (Ξ ω) (Real.toNNReal q.1) ≠ ⊤ →
        ∀ x : ℝ≥0, entryTime (Ξ ω) (Real.toNNReal q.1) = (x : WithTop ℝ≥0) →
          (∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ x + s ∈ Ξ ω) := by
    intro q
    let r : ℝ≥0 := Real.toNNReal q.1
    let τ : Ω → WithTop ℝ≥0 := fun ω => entryTime (Ξ ω) r
    let σ : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
    have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_entryTime h𝓕 hΞ r
    have hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω := fun ω hne ↦ eq_coe_untopD hne
    have hFG : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → σ ω ∈ Ξ ω := ae_untopD_entryTime_mem hΞ r
    have htr := ae_shift_event_of_measure_eq_one hΞ hτ hτσ measurableSet_entryImmediateReturnSet hR1 hFG
    filter_upwards [htr, hgood] with ω hω hgoodω hne x hx
    have hxmem : x ∈ Ξ ω := (entryTime_mem_and_eq_self_iff hgoodω.2 r).1 x hx
    have hσx : σ ω = x := by
      dsimp [σ, τ]
      rw [hx]
      exact WithTop.untopD_coe 0 x
    have hshift : (fun u : ℝ≥0 => entryTime {s : ℝ≥0 | x + s ∈ Ξ ω} u) ∈
        entryImmediateReturnSet := by
      simpa [hσx] using hω hne
    have hCshift_right : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ {s : ℝ≥0 | x + s ∈ Ξ ω}) →
        t ∈ {s : ℝ≥0 | x + s ∈ Ξ ω} :=
      rightClosed_add_shift hgoodω.2 x
    have hpos := (immediateReturn_iff_entryImmediateReturnSet hCshift_right).mpr hshift
    intro ε hε
    obtain ⟨s, hsShift, hs0, hslt⟩ := hpos ε hε
    exact ⟨s, hs0, hslt, hsShift⟩
  have hall := ae_all_iff.mpr hqae
  filter_upwards [hall, hgood] with ω hω hgoodω t htC
  by_cases ht0 : t = 0
  · subst t
    have hq0 : Real.toNNReal ((0 : ℚ) : ℝ) = 0 := by norm_num
    have heq : entryTime (Ξ ω) (Real.toNNReal ((0 : ℚ) : ℝ)) = (0 : WithTop ℝ≥0) := by
      rw [hq0]
      exact (entryTime_mem_and_eq_self_iff hgoodω.2 0).2.mpr hgoodω.1
    have hgerm := hω ⟨(0 : ℚ), le_rfl⟩ (by rw [heq]; exact WithTop.coe_ne_top (a := 0)) 0 heq
    apply accPt_of_right_germ
    intro ε hε
    obtain ⟨s, hs0, hslt, hsC⟩ := hgerm ε hε
    exact ⟨s, hs0, hslt, by simpa using hsC⟩
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    by_contra hnotacc
    obtain ⟨q, hq0, hqeq⟩ := exists_rat_entryTime_eq_of_not_accPt htC htpos hnotacc
    have hgerm := hω ⟨q, hq0⟩ (by rw [hqeq]; exact WithTop.coe_ne_top (a := t)) t hqeq
    exact hnotacc (accPt_of_right_germ hgerm)

/-- The event that there is no return in `(0, δ)`, in terms of the entry process. -/
private def noReturnBeforeSet (δ : ℝ≥0) : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | ∀ n : ℕ, (δ : WithTop ℝ≥0) ≤ x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))}

private lemma measurableSet_noReturnBeforeSet (δ : ℝ≥0) : MeasurableSet (noReturnBeforeSet δ) := by
  have h : noReturnBeforeSet δ = ⋂ n : ℕ,
      {x : ℝ≥0 → WithTop ℝ≥0 | (δ : WithTop ℝ≥0) ≤ x ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))} := by
    ext x
    simp [noReturnBeforeSet]
  rw [h]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (measurable_pi_apply _)

/-- If the return is not immediate, there is a `δ > 0` such that with positive probability there is
no return before `δ`. -/
private lemma exists_noReturnBeforeSet_ne_zero [IsProbabilityMeasure R] (h : R entryImmediateReturnSet = 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ R (noReturnBeforeSet δ) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hcover : (Set.univ : Set (ℝ≥0 → WithTop ℝ≥0)) ⊆
      entryImmediateReturnSet ∪ ⋃ k : ℕ, noReturnBeforeSet ((1 : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) := by
    intro x _
    by_cases hx : x ∈ entryImmediateReturnSet
    · exact Or.inl hx
    · right
      simp only [entryImmediateReturnSet, Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hx
      obtain ⟨k, hk⟩ := hx
      exact Set.mem_iUnion.2 ⟨k, fun n ↦ (hk n).le⟩
  have hzero : R (Set.univ : Set (ℝ≥0 → WithTop ℝ≥0)) = 0 :=
    measure_mono_null hcover (measure_union_null h (measure_iUnion_null fun k ↦ hno _ (by positivity)))
  rw [measure_univ] at hzero
  exact one_ne_zero hzero

private lemma add_le_nextEntry {C : Set ℝ≥0} {x δ : ℝ≥0}
    (h : entryTime {s | x + s ∈ C} ∈ noReturnBeforeSet δ) :
    ((x + δ : ℝ≥0) : WithTop ℝ≥0) ≤ nextEntry C x := by
  refine le_sInf ?_
  rintro _ ⟨t, ⟨hxt, htC⟩, rfl⟩
  have hxt' : x < t := WithTop.coe_lt_coe.mp hxt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hxt')
  rw [← Nat.cast_add_one] at hn
  have hle : entryTime {s | x + s ∈ C} ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ≤ ((t - x : ℝ≥0) : WithTop ℝ≥0) := by
    refine sInf_le ⟨t - x, ⟨le_of_lt hn, ?_⟩, rfl⟩
    change x + (t - x) ∈ C
    rwa [add_tsub_cancel_of_le hxt'.le]
  have hδ : δ ≤ t - x := WithTop.coe_le_coe.mp ((h n).trans hle)
  refine WithTop.coe_le_coe.mpr ?_
  calc x + δ ≤ x + (t - x) := by gcongr
    _ = t := add_tsub_cancel_of_le hxt'.le

/-- A point of `C` before the `n`-th point of the sequence is an earlier point of the sequence. -/
private lemma exists_pointSeq_eq {C : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ C) :
    ∀ n : ℕ, (s : WithTop ℝ≥0) < pointSeq C n → ∃ i < n, pointSeq C i = s
  | 0 => fun h ↦ absurd h (not_lt_of_ge (WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ s)))
  | n + 1 => fun h ↦ by
      rcases lt_trichotomy (s : WithTop ℝ≥0) (pointSeq C n) with hlt | heq | hgt
      · obtain ⟨i, hi, his⟩ := exists_pointSeq_eq hs n hlt
        exact ⟨i, hi.trans (Nat.lt_succ_self n), his⟩
      · exact ⟨n, Nat.lt_succ_self n, heq.symm⟩
      · exact absurd h (not_lt_of_ge (sInf_le ⟨s, ⟨hgt, hs⟩, rfl⟩))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma ae_pointSeq_mem (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ) :
    ∀ᵐ ω ∂P, pointSeq (Ξ ω) n ≠ ⊤ → (pointSeq (Ξ ω) n).untopD 0 ∈ Ξ ω := by
  filter_upwards [hΞ.zero_mem, hΞ.mem_of_frequently] with ω h0 hright hne
  cases n with
  | zero => simpa [pointSeq] using h0
  | succ n =>
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hx, WithTop.untopD_coe]
    exact mem_nextEntry_of_eq_coe hright hx.symm

/-- If the return is not immediate, `Ξ` is almost surely locally finite. -/
private lemma finite_of_transfer_no_immediateReturn (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR0 : R entryImmediateReturnSet = 0) : ∀ᵐ ω ∂P, ∀ t, (Ξ ω ∩ Set.Iic t).Finite := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  obtain ⟨δ, hδ, hRδ⟩ := exists_noReturnBeforeSet_ne_zero hR0
  have h := ae_forall_exists_lt_of_shift_event hΞ (isStoppingTime_pointSeq h𝓕 hΞ) (fun _ _ ↦ le_nextEntry _ _) (ae_pointSeq_mem hΞ)
    (measurableSet_noReturnBeforeSet δ) hRδ hδ fun n ↦ ae_of_all _ fun ω x hx hω ↦ by
      change _ ≤ nextEntry (Ξ ω) (pointSeq (Ξ ω) n)
      rw [hx]
      exact add_le_nextEntry hω
  filter_upwards [h] with ω hω t
  obtain ⟨n, hn⟩ := hω t
  have hfin : (((↑) : ℝ≥0 → WithTop ℝ≥0) ⁻¹' (pointSeq (Ξ ω) '' Set.Iio n)).Finite :=
    ((Set.finite_Iio n).image _).preimage WithTop.coe_injective.injOn
  refine hfin.subset fun s hs ↦ ?_
  obtain ⟨i, hi, his⟩ := exists_pointSeq_eq hs.1 n (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) hn)
  exact ⟨i, hi, his⟩

/-- A locally finite set has no accumulation point. -/
theorem not_accPt_of_finite {C : Set ℝ≥0} (hC : ∀ t, (C ∩ Set.Iic t).Finite) (t : ℝ≥0) :
    ¬ AccPt t (𝓟 C) := by
  intro h
  rw [accPt_iff_nhds] at h
  have hclosed : IsClosed ((C ∩ Set.Iic (t + 1)) \ {t}) := ((hC (t + 1)).subset Set.sdiff_subset).isClosed
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hyC⟩, hyt⟩ := h (((C ∩ Set.Iic (t + 1)) \ {t})ᶜ ∩ Set.Iio (t + 1))
    (inter_mem (hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl) (Iio_mem_nhds (lt_add_one t)))
  exact hy1 ⟨⟨hyC, le_of_lt hy2⟩, hyt⟩

/-- The two cases of the second dichotomy: `Ξ` is almost surely locally finite, or almost surely
without isolated points. -/
theorem ae_finite_or_ae_preperfect (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    (∀ᵐ ω ∂P, ∀ t, (Ξ ω ∩ Set.Iic t).Finite) ∨ ∀ᵐ ω ∂P, Preperfect (Ξ ω) := by
  rcases entryProcess_zero_one hΞ measurableSet_entryImmediateReturnSet
    (measurableSet_entryImmediateReturn_preimage h𝓕 hΞ) with h0 | h1
  · exact Or.inl (finite_of_transfer_no_immediateReturn h𝓕 hΞ h0)
  · exact Or.inr (preperfect_of_transfer_immediateReturn h𝓕 hΞ h1)

omit [𝓕.IsRightContinuous] in
private lemma not_ae_not_accPt_and_preperfect (h0 : ∀ᵐ ω ∂P, 0 ∈ Ξ ω)
    (h1 : ∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω))) (h2 : ∀ᵐ ω ∂P, Preperfect (Ξ ω)) : False := by
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [h0, h1, h2] with ω h0 h1 h2
    exact h1 0 h0 (h2 0 h0)
  exact hfalse.exists.elim fun _ h ↦ h

/-- If almost surely all points of `Ξ` are isolated, then almost surely `Ξ` is locally finite. -/
theorem ae_finite_inter_Iic_of_ae_not_accPt (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (h : ∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω))) : ∀ᵐ ω ∂P, ∀ t, (Ξ ω ∩ Set.Iic t).Finite :=
  (ae_finite_or_ae_preperfect h𝓕 hΞ).resolve_right (not_ae_not_accPt_and_preperfect hΞ.zero_mem h)

/-- Exactly one holds: almost surely all points of `Ξ` are isolated, or almost surely none is. -/
theorem xor_ae_not_accPt_ae_preperfect (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Xor (∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω))) (∀ᵐ ω ∂P, Preperfect (Ξ ω)) := by
  rcases ae_finite_or_ae_preperfect h𝓕 hΞ with h | h
  · have h' : ∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω)) := by
      filter_upwards [h] with ω hω t _
      exact not_accPt_of_finite hω t
    exact Or.inl ⟨h', not_ae_not_accPt_and_preperfect hΞ.zero_mem h'⟩
  · exact Or.inr ⟨h, fun h' ↦ not_ae_not_accPt_and_preperfect hΞ.zero_mem h' h⟩

end Return

end Kallenberg.Internal.LocalTime
