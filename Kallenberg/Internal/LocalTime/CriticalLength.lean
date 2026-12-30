/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths

/-! # Auxiliary results: The threshold boundary and absorption

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionIntensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- If a gap is strictly longer than `h`, then it is strictly longer than `h + 1 / (n + 1)` for some
`n`. -/
private lemma exists_add_inv_lt_of_lt {s h : ℝ≥0} {g : ℝ≥0∞}
    (hlt : ((s + h : ℝ≥0) : ℝ≥0∞) < g) :
    ∃ n : ℕ, (((s + h) + 1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < g := by
  by_cases htop : g = ⊤
  · refine ⟨0, ?_⟩
    rw [htop]
    exact ENNReal.coe_lt_top
  · have hg : ((s + h : ℝ≥0) : ℝ≥0∞) < (g.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal htop]
      exact hlt
    have hsh_lt : s + h < g.toNNReal := ENNReal.coe_lt_coe.mp hg
    have hpos : 0 < g.toNNReal - (s + h) := tsub_pos_of_lt hsh_lt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    rw [← Nat.cast_add_one] at hn
    refine ⟨n, ?_⟩
    have hadd : (s + h) + 1 / ((n + 1 : ℕ) : ℝ≥0) < g.toNNReal := by
      calc
        (s + h) + 1 / ((n + 1 : ℕ) : ℝ≥0) = 1 / ((n + 1 : ℕ) : ℝ≥0) + (s + h) := add_comm _ _
        _ < (g.toNNReal - (s + h)) + (s + h) := add_lt_add_left hn (s + h)
        _ = (s + h) + (g.toNNReal - (s + h)) := add_comm _ _
        _ = g.toNNReal := add_tsub_cancel_of_le (le_of_lt hsh_lt)
    have hcoele : (((s + h) + 1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < (g.toNNReal : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr hadd
    rwa [ENNReal.coe_toNNReal htop] at hcoele

/-- Check of `criticalExcursionLength`: for `h > 0`, there are almost surely no excursions longer
than `h` if and only if the critical length is at most `h`. -/
theorem zero_count_iff_le {S : Type*} [TopologicalSpace S] {a : S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → CadlagPath S} {h : ℝ≥0} (hh : 0 < h) :
    (∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) ↔ criticalExcursionLength a X P ≤ (h : ℝ≥0∞) := by
  classical
  constructor
  · intro hzero
    exact sInf_le ⟨h, ⟨hh, hzero⟩, rfl⟩
  · intro hle
    have hlt_zero : ∀ {h' : ℝ≥0}, criticalExcursionLength a X P < (h' : ℝ≥0∞) →
        ∀ᵐ ω ∂P, (X ω).longExcursionCount a h' = 0 := by
      intro h' hlt
      obtain ⟨y, hy, hyh'⟩ := sInf_lt_iff.mp hlt
      rcases hy with ⟨k, ⟨hkpos, hkzero⟩, rfl⟩
      have hklt : k < h' := ENNReal.coe_lt_coe.mp hyh'
      filter_upwards [hkzero] with ω hω
      rw [longExcursionCount_eq_encard] at hω ⊢
      rw [Set.encard_eq_zero] at hω ⊢
      rw [Set.eq_empty_iff_forall_notMem] at hω ⊢
      intro s hs
      have hle_add : s + k ≤ s + h' := by
        simpa [add_comm] using add_le_add_left (le_of_lt hklt) s
      exact hω s ⟨hs.1, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle_add) hs.2⟩
    by_cases hlt : criticalExcursionLength a X P < (h : ℝ≥0∞)
    · exact hlt_zero hlt
    · have heq : criticalExcursionLength a X P = (h : ℝ≥0∞) := le_antisymm hle (le_of_not_gt hlt)
      have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P,
          (X ω).longExcursionCount a (h + 1 / ((n + 1 : ℕ) : ℝ≥0)) = 0 := by
        intro n
        apply hlt_zero
        rw [heq]
        exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right h (by positivity))
      have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
          (X ω).longExcursionCount a (h + 1 / ((n + 1 : ℕ) : ℝ≥0)) = 0 := ae_all_iff.mpr hstep
      filter_upwards [hall] with ω hω
      rw [longExcursionCount_eq_encard, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨n, hn⟩ := exists_add_inv_lt_of_lt (s := s) (h := h) hs.2
      have hmem : s ∈ longGapStarts ((X ω).timesAt a) (h + 1 / ((n + 1 : ℕ) : ℝ≥0)) := by
        refine ⟨hs.1, ?_⟩
        simpa [add_assoc] using hn
      have hzero_n := hω n
      rw [longExcursionCount_eq_encard, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at hzero_n
      exact hzero_n s hmem

/-- The right end of the gap after `s` in a set containing all times is at most `s`. -/
private lemma gapEnd_univ_le (s : ℝ≥0) : gapEnd (Set.univ : Set ℝ≥0) s ≤ (s : ℝ≥0∞) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases htop : ε = ⊤
  · rw [htop]
    exact le_top
  · let δ : ℝ≥0 := ε.toNNReal / 2
    have hεpos : 0 < ε.toNNReal := by
      rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal htop]
      exact hε
    have hδpos : 0 < δ := half_pos hεpos
    have hδlt : (δ : ℝ≥0∞) < ε := by
      have h1 : (δ : ℝ≥0∞) < (ε.toNNReal : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        dsimp [δ]
        exact half_lt_self hεpos
      rwa [ENNReal.coe_toNNReal htop] at h1
    have hmem : ((s + δ : ℝ≥0) : ℝ≥0∞) ∈
        (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | s < t ∧ t ∈ (Set.univ : Set ℝ≥0)} := by
      refine ⟨s + δ, ⟨lt_add_of_pos_right s hδpos, ?_⟩, rfl⟩
      exact Set.mem_univ (s + δ)
    have hle : gapEnd (Set.univ : Set ℝ≥0) s ≤ ((s + δ : ℝ≥0) : ℝ≥0∞) := sInf_le hmem
    calc
      gapEnd (Set.univ : Set ℝ≥0) s ≤ ((s + δ : ℝ≥0) : ℝ≥0∞) := hle
      _ = (s : ℝ≥0∞) + (δ : ℝ≥0∞) := ENNReal.coe_add s δ
      _ ≤ (s : ℝ≥0∞) + ε := le_of_lt (ENNReal.add_lt_add_left ENNReal.coe_ne_top hδlt)

/-- A constant path at `a` has no gaps. -/
private lemma gapStarts_timesAt_of_const {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} (hx : ∀ t, x.1 t = a) : gapStarts (x.timesAt a) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  have hC : x.timesAt a = Set.univ := by
    ext t
    simp [CadlagPath.timesAt, hx t]
  have hge : gapEnd (x.timesAt a) s ≤ (s : ℝ≥0∞) := by
    rw [hC]
    exact gapEnd_univ_le s
  exact not_lt_of_ge hge hs.2

/-- A constant path at `a` has no excursions longer than any threshold. -/
private lemma longExcursionCount_eq_zero_of_const {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} (hx : ∀ t, x.1 t = a) (h : ℝ≥0) :
    x.longExcursionCount a h = 0 := by
  rw [longExcursionCount_eq_encard, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro s hs
  have hgap : gapStarts (x.timesAt a) = ∅ := gapStarts_timesAt_of_const hx
  have hmem : s ∈ gapStarts (x.timesAt a) := hs.1
  rw [hgap] at hmem
  exact hmem

/-- If a path is almost surely constant at `a`, then the critical length is `0`. -/
private lemma criticalExcursionLength_eq_zero_of_ae_const {S : Type*} [TopologicalSpace S] {a : S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → CadlagPath S}
    (hX : ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a) :
    criticalExcursionLength a X P = 0 := by
  have hle : ∀ ε : ℝ≥0∞, 0 < ε → criticalExcursionLength a X P ≤ ε := by
    intro ε hε
    obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hrpos : 0 < r := ENNReal.coe_pos.mp hr0
    have hmem : (r : ℝ≥0∞) ∈
        (fun h : ℝ≥0 ↦ (h : ℝ≥0∞)) ''
          {h | 0 < h ∧ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0} := by
      refine ⟨r, ⟨hrpos, ?_⟩, rfl⟩
      filter_upwards [hX] with ω hω
      exact longExcursionCount_eq_zero_of_const hω r
    exact le_trans (sInf_le hmem) (le_of_lt hrε)
  have hzero : criticalExcursionLength a X P ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa using hle ε hε
  exact le_antisymm hzero bot_le

/-- Check of `criticalExcursionLength`: for a process starting at `a` in a T1 space, the critical
length is `0` if and only if the process is almost surely constant at `a`. -/
theorem critical_zero_iff_const {S : Type*} [TopologicalSpace S] [T1Space S] {a : S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → CadlagPath S}
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) :
    criticalExcursionLength a X P = 0 ↔ ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a := by
  constructor
  · intro hcrit
    have hzero_recip : ∀ n : ℕ, ∀ᵐ ω ∂P,
        (X ω).longExcursionCount a (1 / ((n + 1 : ℕ) : ℝ≥0)) = 0 := by
      intro n
      apply (zero_count_iff_le (h := 1 / ((n + 1 : ℕ) : ℝ≥0)) (by positivity)).mpr
      rw [hcrit]
      exact bot_le
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
        (X ω).longExcursionCount a (1 / ((n + 1 : ℕ) : ℝ≥0)) = 0 := ae_all_iff.mpr hzero_recip
    filter_upwards [h0, hall] with ω hω0 hωn
    let C : Set ℝ≥0 := (X ω).timesAt a
    have h0cl : (0 : ℝ≥0) ∈ closure C := subset_closure (show (0 : ℝ≥0) ∈ C from hω0)
    have hgap : gapStarts C = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro s hs
      have hslt : ((s + 0 : ℝ≥0) : ℝ≥0∞) < gapEnd C s := by
        simpa using hs.2
      obtain ⟨n, hn⟩ := exists_add_inv_lt_of_lt (s := s) (h := 0) hslt
      have hmem : s ∈ longGapStarts C (1 / ((n + 1 : ℕ) : ℝ≥0)) := by
        refine ⟨hs, ?_⟩
        simpa using hn
      have hz := hωn n
      rw [longExcursionCount_eq_encard, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at hz
      exact hz s hmem
    have hcompl := (compl_closure_eq_iUnion_gaps h0cl).1
    have hcompl' : (closure C)ᶜ = (∅ : Set ℝ≥0) := by
      simpa [hgap] using hcompl
    have hcluniv : closure C = Set.univ := Set.compl_empty_iff.mp hcompl'
    have hdense : Dense C := dense_iff_closure_eq.mpr hcluniv
    intro t
    have hfr : ∃ᶠ s in 𝓝[>] t, s ∈ C := by
      rw [(nhdsGT_basis t).frequently_iff]
      intro u htu
      obtain ⟨v, htv, hvu⟩ := exists_between htu
      obtain ⟨s, hsC, hsIoo⟩ := hdense.exists_mem_open isOpen_Ioo ⟨v, htv, hvu⟩
      exact ⟨s, hsIoo, hsC⟩
    have hmemS : (X ω).1 t ∈ ({a} : Set S) :=
      isClosed_singleton.mem_of_frequently_of_tendsto
        (by simpa [C, CadlagPath.timesAt] using hfr) ((X ω).2.isRightContinuous t)
    simpa using hmemS
  · intro hconst
    exact criticalExcursionLength_eq_zero_of_ae_const hconst

/-- Any excursion path is longer than `1 / (n + 1)` for some `n`. -/
private lemma excursionPaths_eq_iUnion_longExcursions {S : Type*} [TopologicalSpace S] {a : S} :
    excursionPaths a = ⋃ n : ℕ, longExcursions a (1 / ((n + 1 : ℕ) : ℝ≥0)) := by
  ext u
  simp only [Set.mem_iUnion, longExcursions, excursionPaths, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpos, htail⟩
    by_cases htop : u.excursionLength a = ⊤
    · refine ⟨0, ⟨⟨hpos, htail⟩, ?_⟩⟩
      rw [htop]
      exact ENNReal.coe_lt_top
    · let l : ℝ≥0 := (u.excursionLength a).toNNReal
      have hlco : (l : ℝ≥0∞) = u.excursionLength a := ENNReal.coe_toNNReal htop
      have hlpos : 0 < l := by
        rw [← ENNReal.coe_pos, hlco]
        exact hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlpos
      rw [← Nat.cast_add_one] at hn
      refine ⟨n, ⟨⟨hpos, htail⟩, ?_⟩⟩
      rw [← hlco]
      exact ENNReal.coe_lt_coe.mpr hn
  · rintro ⟨n, ⟨⟨hpos, htail⟩, _⟩⟩
    exact ⟨hpos, htail⟩

section ExcursionLawTargets

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

omit [IsProbabilityMeasure P] [BorelSpace S] in
/-- Check of `IsExcursionLaw`, absorbing case: the excursion law is `0` iff `X` almost surely never
leaves `a`. -/
theorem excursionLaw_eq_zero_iff (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) : ν = 0 ↔ ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a := by
  constructor
  · intro hν0
    have hcrit : criticalExcursionLength a X P = 0 := by
      by_contra hne
      have hpos : 0 < criticalExcursionLength a X P := lt_of_le_of_ne bot_le (Ne.symm hne)
      obtain ⟨r, hr0, hrlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
      have hrpos : 0 < r := ENNReal.coe_pos.mp hr0
      have hνD : ν (longExcursions a r) ≠ 0 := hν.measure_ne_zero r hrpos hrlt
      exact hνD (by simp [hν0])
    exact (critical_zero_iff_const h0).mp hcrit
  · intro hconst
    have hcrit : criticalExcursionLength a X P = 0 := (critical_zero_iff_const h0).mpr hconst
    have hzero_d : ∀ n : ℕ, ν (longExcursions a (1 / ((n + 1 : ℕ) : ℝ≥0))) = 0 := by
      intro n
      exact hν.measure_eq_zero _ (by positivity) (by rw [hcrit]; exact bot_le)
    have hD0 : ν (excursionPaths a) = 0 := by
      rw [excursionPaths_eq_iUnion_longExcursions]
      exact measure_iUnion_null_iff.mpr hzero_d
    have hcompl : ν (excursionPaths a)ᶜ = 0 := hν.measure_compl
    have hU : ν (Set.univ : Set (CadlagPath S)) = 0 := by
      have hsub : (Set.univ : Set (CadlagPath S)) ⊆ excursionPaths a ∪ (excursionPaths a)ᶜ := by
        intro x _
        by_cases h : x ∈ excursionPaths a
        · exact Or.inl h
        · exact Or.inr h
      have hle : ν (Set.univ : Set (CadlagPath S)) ≤ 0 := by
        calc
          ν (Set.univ : Set (CadlagPath S)) ≤ ν (excursionPaths a ∪ (excursionPaths a)ᶜ) :=
            measure_mono hsub
          _ ≤ ν (excursionPaths a) + ν (excursionPaths a)ᶜ := measure_union_le _ _
          _ = 0 := by rw [hD0, hcompl, add_zero]
      exact le_antisymm hle bot_le
    exact Measure.measure_univ_eq_zero.mp hU

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- [kallenberg2021], Lemma 29.10, without the convention of `IsExcursionLaw` for an absorbing
state: if `X` never leaves `a`, then `ĥ = 0`, and the conditions on `ν` for all `h ∈ (0, ĥ)` are
empty: they are satisfied by every measure `ν`, although the closure of `Ξ = ℝ₊` is perfect. So they
do not determine `ν` in this case, as soon as there are two excursion paths. -/
theorem hasLaw_cond_longExcursions_of_ae_eq_const (hX : ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a) (ν : Measure (CadlagPath S)) :
    criticalExcursionLength a X P = 0 ∧ ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P →
      ν (longExcursions a h) ≠ 0 ∧ ν (longExcursions a h) ≠ ∞ ∧
        HasLaw (fun ω ↦ (X ω).nthLongExcursion a h 0) (cond ν (longExcursions a h)) P := by
  have hcrit : criticalExcursionLength a X P = 0 := criticalExcursionLength_eq_zero_of_ae_const hX
  refine ⟨hcrit, ?_⟩
  intro h hh hlt
  rw [hcrit] at hlt
  exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ ((h : ℝ≥0) : ℝ≥0∞)) hlt).elim

end ExcursionLawTargets

end Kallenberg.Internal.LocalTime
