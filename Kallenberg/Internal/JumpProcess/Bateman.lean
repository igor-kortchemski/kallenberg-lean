/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Auxiliary results ([kallenberg2021], 13.6)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Poisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.JumpProcess

/-! ### Basic facts about simple point measures on `ℝ≥0` -/

/-- The interval `[0, t]` in `ℝ≥0` is bounded. -/
theorem isBounded_Iic_nnreal (t : ℝ≥0) : Bornology.IsBounded (Set.Iic t) :=
  (Metric.isBounded_closedBall (x := (0 : ℝ≥0)) (r := (t : ℝ))).subset fun x hx ↦ by
    rw [Metric.mem_closedBall, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg x.coe_nonneg, NNReal.coe_le_coe]
    exact hx

/-- The interval `[0, t)` in `ℝ≥0` is bounded. -/
theorem isBounded_Ico_nnreal (t : ℝ≥0) : Bornology.IsBounded (Set.Ico 0 t) :=
  (isBounded_Iic_nnreal t).subset (fun _ hx ↦ hx.2.le)

/-- A simple point measure is finite on `[0, t]`. -/
theorem isSimplePointMeasure_Iic_ne_top {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) (t : ℝ≥0) :
    η (Set.Iic t) ≠ ∞ := by
  obtain ⟨n, hn⟩ := hη.1 (Set.Iic t) measurableSet_Iic (isBounded_Iic_nnreal t)
  rw [hn]
  exact ENNReal.natCast_ne_top n

/-- A simple point measure is finite on `[0, t)`. -/
theorem isSimplePointMeasure_Ico_ne_top {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) (t : ℝ≥0) :
    η (Set.Ico 0 t) ≠ ∞ := by
  obtain ⟨n, hn⟩ := hη.1 (Set.Ico 0 t) measurableSet_Ico (isBounded_Ico_nnreal t)
  rw [hn]
  exact ENNReal.natCast_ne_top n

/-- For a simple point measure, `η (Iic t)` is the natural number of points in `[0, t]`. -/
noncomputable def pointCount (η : Measure ℝ≥0) (t : ℝ≥0) : ℕ := by
  classical
  exact if h : η.IsSimplePointMeasure then
    Classical.choose (h.1 (Set.Iic t) measurableSet_Iic (isBounded_Iic_nnreal t))
  else 0

/-- The natural count of a simple point measure is its value on `[0, t]`, coerced back to `ℝ≥0∞`. -/
theorem isSimplePointMeasure_coe_pointCount {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) (t : ℝ≥0) :
    (pointCount η t : ℝ≥0∞) = η (Set.Iic t) := by
  unfold pointCount
  by_cases h : η.IsSimplePointMeasure
  · rw [dite_eq_left h]
    exact (Classical.choose_spec (h.1 (Set.Iic t) measurableSet_Iic (isBounded_Iic_nnreal t))).symm
  · exact (h hη).elim

/-- `pointTime_le_iff` in terms of the natural number count `pointCount`. -/
theorem pointTime_le_iff_of_simple {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) (n : ℕ) (t : ℝ≥0) :
    pointTime η n ≤ (t : WithTop ℝ≥0) ↔ n ≤ pointCount η t := by
  refine pointTime_le_iff (N := fun t ↦ pointCount η t) (fun t ↦ ?_) n t
  exact isSimplePointMeasure_coe_pointCount hη t

/-- The `0`-th point time of any measure on `ℝ≥0` is `0`. -/
theorem pointTime_zero (η : Measure ℝ≥0) : pointTime η 0 = 0 := by
  unfold ProbabilityTheory.pointTime
  let S := (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | ((0 : ℕ) : ℝ≥0∞) ≤ η (Set.Iic t)}
  have hmem0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | ((0 : ℕ) : ℝ≥0∞) ≤ η (Set.Iic t)} := by simp
  have hmem : (0 : WithTop ℝ≥0) ∈ S := ⟨(0 : ℝ≥0), hmem0, rfl⟩
  have hle : sInf S ≤ (0 : WithTop ℝ≥0) := csInf_le (OrderBot.bddBelow _) hmem
  have hzero : (0 : WithTop ℝ≥0) ≤ sInf S := by
    rcases h : sInf S with _ | a
    · exact le_top
    · exact WithTop.coe_le_coe.mpr zero_le
  exact le_antisymm hle hzero

/-- If `η` is a simple point measure with infinitely many points, all its point times are finite. -/
theorem pointTime_ne_top_of_univ_eq_top {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    (hinf : η Set.univ = ∞) (n : ℕ) : pointTime η n ≠ ⊤ := by
  intro htop
  rcases eq_zero_or_pos n with rfl | hn
  · rw [pointTime_zero] at htop
    exact WithTop.coe_ne_top htop
  have hle : ∀ t : ℝ≥0, η (Set.Iic t) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
    intro t
    have hlt : ¬ n ≤ pointCount η t := by
      intro h
      have hτ : pointTime η n ≤ (t : WithTop ℝ≥0) := (pointTime_le_iff_of_simple hη n t).2 h
      rw [htop] at hτ
      exact not_le_of_gt (WithTop.coe_lt_top t) hτ
    have hlt' : pointCount η t < n := lt_of_not_ge hlt
    have hle' : pointCount η t ≤ n - 1 := Nat.le_sub_one_of_lt hlt'
    rw [← isSimplePointMeasure_coe_pointCount hη t]
    exact_mod_cast hle'
  have hunion : (Set.univ : Set ℝ≥0) = ⋃ k : ℕ, Set.Iic (k : ℝ≥0) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
    exact ⟨⌈(x : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (x : ℝ)⟩
  have hmono : Monotone (fun k : ℕ ↦ Set.Iic (k : ℝ≥0)) :=
    fun a b hab ↦ Set.Iic_subset_Iic.2 (by exact_mod_cast hab)
  have hmeasure : η Set.univ ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le fun k ↦ hle (k : ℝ≥0)
  rw [hinf] at hmeasure
  exact not_le_of_gt (ENNReal.coe_lt_top) hmeasure

-- (continuing in namespace Kallenberg.Internal.JumpProcess)

/-! ### The atom at `0` is excluded by stationary independent increments -/

/-- A convenient sequence tending to `0` in `ℝ≥0`. -/
private noncomputable def uSeq (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private theorem uSeq_pos (n : ℕ) : 0 < uSeq n := by
  unfold uSeq
  positivity

private theorem uSeq_antitone : Antitone uSeq := by
  intro m n hmn
  unfold uSeq
  exact one_div_le_one_div_of_le (a := (m : ℝ≥0) + 1) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1)

private theorem tendsto_uSeq : Tendsto uSeq atTop (𝓝 0) := by
  unfold uSeq
  rw [← NNReal.tendsto_coe]
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have h2 := tendsto_inv_atTop_zero.comp h
  refine h2.congr' ?_
  filter_upwards with n
  simp

private theorem iInter_Ico_s_add_uSeq (s : ℝ≥0) :
    (⋂ n : ℕ, Set.Ico s (s + uSeq n)) = {s} := by
  ext x
  constructor
  · intro hx
    have hsx : s ≤ x := (Set.mem_iInter.1 hx 0).1
    have hxle : x ≤ s := by
      by_contra h
      have hlt : s < x := lt_of_not_ge h
      have hpos : (0 : ℝ≥0) < x - s := tsub_pos_of_lt hlt
      have hev : ∀ᶠ n in atTop, uSeq n < x - s :=
        tendsto_uSeq.eventually (gt_mem_nhds hpos)
      obtain ⟨n, hn⟩ := hev.exists
      have hmem := (Set.mem_iInter.1 hx n).2
      have hle : s + uSeq n < s + (x - s) := add_lt_add_right hn s
      rw [add_tsub_cancel_of_le hsx] at hle
      exact (not_lt_of_ge hmem.le) hle
    exact Set.mem_singleton_iff.2 (le_antisymm hxle hsx)
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Set.mem_iInter.2 fun n ↦ ⟨le_rfl, lt_add_of_pos_right s (uSeq_pos n)⟩

private theorem iInter_Ico_zero_add_uSeq (s : ℝ≥0) :
    (⋂ n : ℕ, Set.Ico 0 (s + uSeq n)) = Set.Iic s := by
  ext x
  constructor
  · intro hx
    have hx0 : 0 ≤ x := (Set.mem_iInter.1 hx 0).1
    have hxs : x ≤ s := by
      by_contra h
      have hlt : s < x := lt_of_not_ge h
      have hpos : (0 : ℝ≥0) < x - s := tsub_pos_of_lt hlt
      have hev : ∀ᶠ n in atTop, uSeq n < x - s :=
        tendsto_uSeq.eventually (gt_mem_nhds hpos)
      obtain ⟨n, hn⟩ := hev.exists
      have hmem := (Set.mem_iInter.1 hx n).2
      have hle : s + uSeq n < s + (x - s) := add_lt_add_right hn s
      rw [add_tsub_cancel_of_le hlt.le] at hle
      exact (not_lt_of_ge hmem.le) hle
    exact hxs
  · intro hx
    exact Set.mem_iInter.2 fun n ↦ ⟨zero_le, lt_of_le_of_lt hx (lt_add_of_pos_right s (uSeq_pos n))⟩

/-- For a simple point measure, the event that `[0, s]` has no mass is the union over `n` of the
events that `[0, s + uSeq n)` has no mass. -/
private theorem simple_Iic_zero_iff_exists_Ico_zero {μ : Measure ℝ≥0} (hμ : μ.IsSimplePointMeasure)
    (s : ℝ≥0) : μ (Set.Iic s) = 0 ↔ ∃ n : ℕ, μ (Set.Ico 0 (s + uSeq n)) = 0 := by
  constructor
  · intro h0
    have hanti : Antitone (fun n : ℕ ↦ Set.Ico 0 (s + uSeq n)) :=
      fun m n hmn ↦ Set.Ico_subset_Ico_right (add_le_add_right (uSeq_antitone hmn) s)
    have hfin : ∃ n : ℕ, μ (Set.Ico 0 (s + uSeq n)) ≠ ∞ := by
      refine ⟨0, ?_⟩
      exact ne_top_of_le_ne_top (isSimplePointMeasure_Iic_ne_top hμ (s + uSeq 0))
        (measure_mono (fun x hx ↦ hx.2.le))
    have hInf : μ (Set.Iic s) = ⨅ n : ℕ, μ (Set.Ico 0 (s + uSeq n)) := by
      rw [← iInter_Ico_zero_add_uSeq s]
      exact hanti.measure_iInter (fun n ↦ measurableSet_Ico.nullMeasurableSet) hfin
    rw [h0] at hInf
    by_contra hnone
    push Not at hnone
    have hge : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ μ (Set.Ico 0 (s + uSeq n)) := by
      intro n
      obtain ⟨k, hk⟩ := hμ.1 (Set.Ico 0 (s + uSeq n)) measurableSet_Ico (isBounded_Ico_nnreal _)
      rw [hk]
      have hk0 : k ≠ 0 := by
        intro hkz
        exact hnone n (by rw [hk, hkz, Nat.cast_zero])
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
    have h1 : (1 : ℝ≥0∞) ≤ ⨅ n : ℕ, μ (Set.Ico 0 (s + uSeq n)) := le_iInf_iff.2 hge
    rw [← hInf] at h1
    exact one_ne_zero (le_antisymm h1 (zero_le : (0 : ℝ≥0∞) ≤ 1))
  · rintro ⟨n, hn⟩
    have hle : μ (Set.Iic s) ≤ μ (Set.Ico 0 (s + uSeq n)) :=
      measure_mono fun x hx ↦
        ⟨(zero_le : (0 : ℝ≥0) ≤ x),
          lt_of_le_of_lt (Set.mem_Iic.1 hx) (lt_add_of_pos_right s (uSeq_pos n))⟩
    rw [hn] at hle
    exact le_antisymm hle (zero_le : (0 : ℝ≥0∞) ≤ μ (Set.Iic s))

section StationaryIndep

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0}

/-- The map `ω ↦ ξ ω B` is measurable when `ξ` is measurable. -/
private theorem measurable_ξ_apply {B : Set ℝ≥0} (hξ : Measurable ξ) (hB : MeasurableSet B) :
    Measurable fun ω ↦ ξ ω B :=
  (Measure.measurable_coe hB).comp hξ

/-- The event `{ω | 1 ≤ ξ ω B}` is measurable. -/
private theorem measurableSet_one_le_ξ_apply {B : Set ℝ≥0} (hξ : Measurable ξ) (hB : MeasurableSet B) :
    MeasurableSet {ω | (1 : ℝ≥0∞) ≤ ξ ω B} :=
  measurableSet_le measurable_const (measurable_ξ_apply hξ hB)

omit [IsProbabilityMeasure P] in
/-- For a simple point measure, `ξ ω {s}` is the infimum of `ξ ω [s, s + uSeq n)`. -/
private theorem ae_pointTime_atom_eq_iInf_Ico
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ξ ω {s} = ⨅ n : ℕ, ξ ω (Set.Ico s (s + uSeq n)) := by
  filter_upwards [hs] with ω hω
  have hanti : Antitone (fun n : ℕ ↦ Set.Ico s (s + uSeq n)) :=
    fun m n hmn ↦ Set.Ico_subset_Ico_right (add_le_add_right (uSeq_antitone hmn) s)
  have hfin : ∃ n : ℕ, ξ ω (Set.Ico s (s + uSeq n)) ≠ ∞ := by
    refine ⟨0, ?_⟩
    exact ne_top_of_le_ne_top (isSimplePointMeasure_Iic_ne_top hω (s + uSeq 0))
      (measure_mono (fun x hx ↦ hx.2.le))
  have hInf : ξ ω (⋂ n : ℕ, Set.Ico s (s + uSeq n)) = ⨅ n : ℕ, ξ ω (Set.Ico s (s + uSeq n)) :=
    hanti.measure_iInter (fun n ↦ measurableSet_Ico.nullMeasurableSet) hfin
  rw [iInter_Ico_s_add_uSeq s] at hInf
  exact hInf

omit [IsProbabilityMeasure P] in
/-- The event `{ξ {s} = 1}` is almost surely the intersection of the events
`{1 ≤ ξ [s, s + uSeq n)}`. -/
private theorem ae_atom_eq_inter
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (s : ℝ≥0) :
    {ω | ξ ω {s} = 1} =ᵐ[P]
      {ω | ∀ n : ℕ, (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico s (s + uSeq n))} := by
  filter_upwards [hs, ae_pointTime_atom_eq_iInf_Ico hs s] with ω hω hinf
  apply propext
  constructor
  · intro h1
    have hle : (1 : ℝ≥0∞) ≤ ⨅ n : ℕ, ξ ω (Set.Ico s (s + uSeq n)) := by
      rw [← hinf, h1]
    exact le_iInf_iff.1 hle
  · intro h
    have h1 : (1 : ℝ≥0∞) ≤ ξ ω {s} := by
      rw [hinf]
      exact le_iInf_iff.2 h
    rcases hω.2 s with h0 | h1'
    · rw [h0] at h1
      exact (one_ne_zero (le_antisymm h1 (zero_le : (0 : ℝ≥0∞) ≤ 1))).elim
    · exact h1'

omit [IsProbabilityMeasure P] in
/-- The probability of an atom at `s` is the probability of the intersection of the events
`{1 ≤ ξ [s, s + uSeq n)}`. -/
private theorem prob_atom_eq_meas_inter (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (s : ℝ≥0) :
    P {ω | ξ ω {s} = 1} =
      P (⋂ n : ℕ, {ω | (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico s (s + uSeq n))}) := by
  let A : ℝ≥0 → ℕ → Set Ω := fun t n => {ω | (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico t (t + uSeq n))}
  have hAmeas : ∀ t n, MeasurableSet (A t n) :=
    fun t n => measurableSet_one_le_ξ_apply hξ measurableSet_Ico
  have hAanti : ∀ t, Antitone (A t) := by
    intro t m n hmn ω hω
    have hsub : Set.Ico t (t + uSeq n) ⊆ Set.Ico t (t + uSeq m) :=
      Set.Ico_subset_Ico_right (add_le_add_right (uSeq_antitone hmn) t)
    exact le_trans hω (measure_mono hsub)
  have hset : {ω | ∀ n : ℕ, (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico s (s + uSeq n))} = ⋂ n : ℕ, A s n := by
    ext ω
    simp [A]
  have hcongr := measure_congr (ae_atom_eq_inter hs s)
  rw [hset] at hcongr
  exact hcongr

/-- Under stationary independent increments, the probability of an atom at any `s` equals the
probability of an atom at `0`. -/
private theorem prob_atom_eq_prob_atom_zero (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P) (s : ℝ≥0) :
    P {ω | ξ ω {s} = 1} = P {ω | ξ ω {0} = 1} := by
  let A : ℝ≥0 → ℕ → Set Ω := fun t n => {ω | (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico t (t + uSeq n))}
  have hAmeas : ∀ t n, MeasurableSet (A t n) :=
    fun t n => measurableSet_one_le_ξ_apply hξ measurableSet_Ico
  have hAanti : ∀ t, Antitone (A t) := by
    intro t m n hmn ω hω
    have hsub : Set.Ico t (t + uSeq n) ⊆ Set.Ico t (t + uSeq m) :=
      Set.Ico_subset_Ico_right (add_le_add_right (uSeq_antitone hmn) t)
    exact le_trans hω (measure_mono hsub)
  have hcont : ∀ t : ℝ≥0, P (⋂ n : ℕ, A t n) = ⨅ n : ℕ, P (A t n) := by
    intro t
    exact (hAanti t).measure_iInter (fun n => (hAmeas t n).nullMeasurableSet)
      ⟨0, ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))⟩
  have hstat : ∀ n : ℕ, P (A s n) = P (A 0 n) := by
    intro n
    have hid := hB.stationary s (uSeq n)
    have hm := hid.measure_mem_eq (measurableSet_Ici (a := (1 : ℝ≥0∞)))
    simpa [A, Set.preimage, Set.mem_Ici] using hm
  calc
    P {ω | ξ ω {s} = 1} = P (⋂ n : ℕ, A s n) := prob_atom_eq_meas_inter hξ hs s
    _ = ⨅ n : ℕ, P (A s n) := hcont s
    _ = ⨅ n : ℕ, P (A 0 n) := by simp_rw [hstat]
    _ = P (⋂ n : ℕ, A 0 n) := (hcont 0).symm
    _ = P {ω | ξ ω {0} = 1} := (prob_atom_eq_meas_inter hξ hs 0).symm

/-- `uSeq` is injective. -/
private theorem uSeq_injective : Function.Injective uSeq := by
  intro m n h
  have hc := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  have h' : (((m : ℝ) + 1)⁻¹) = (((n : ℝ) + 1)⁻¹) := by
    simpa [uSeq, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast] using hc
  have hsum : ((m : ℝ) + 1) = ((n : ℝ) + 1) := inv_injective h'
  have hmn : (m : ℝ) = (n : ℝ) := by linarith
  exact_mod_cast hmn

/-- `uSeq` is strictly antitone. -/
private theorem uSeq_strictAnti : StrictAnti uSeq := by
  intro m n hmn
  unfold uSeq
  exact one_div_lt_one_div_of_lt (a := (m : ℝ≥0) + 1) (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hmn 1)

/-- `uSeq n` lies in `(0, 1]`. -/
private theorem uSeq_le_one (n : ℕ) : uSeq n ≤ 1 := by
  unfold uSeq
  have h : (1 : ℝ≥0) ≤ (n : ℝ≥0) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  calc (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 / 1 :=
        one_div_le_one_div_of_le (by norm_num) h
    _ = 1 := by norm_num

/-- A strictly increasing sequence in `[0, 1)` tending to `1`. -/
private noncomputable def vSeq (n : ℕ) : ℝ≥0 := 1 - uSeq n

private theorem vSeq_strictMono : StrictMono vSeq := by
  intro m n hmn
  exact tsub_lt_tsub_left_of_le (uSeq_le_one m) (uSeq_strictAnti hmn)

private theorem vSeq_mono : Monotone vSeq := vSeq_strictMono.monotone

private theorem vSeq_lt_one (n : ℕ) : vSeq n < 1 :=
  tsub_lt_self zero_lt_one (uSeq_pos n)

omit [IsProbabilityMeasure P] in
/-- Independence of the two pieces `[0, s)` and `[s, s + t)` of `[0, s + t)`. -/
private theorem indepFun_Ico_zero_s_Ico_s_add (hB : HasStationaryIndepMasses ξ P) (s t : ℝ≥0) :
    IndepFun (fun ω => ξ ω (Set.Ico 0 s)) (fun ω => ξ ω (Set.Ico s (s + t))) P := by
  let T : Fin 3 → ℝ≥0 := ![0, s, s + t]
  have hT : Monotone T := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i <;> simp [T]
  have h := (hB.indep 2 T hT).indepFun (by decide : (0 : Fin 2) ≠ (1 : Fin 2))
  simpa [T] using h

/-- An unbounded set of natural numbers contains a finite subset of any prescribed cardinality. -/
private theorem exists_finset_card_of_unbounded {A : Set ℕ} (hA : ∀ N : ℕ, ∃ n ∈ A, N ≤ n) (k : ℕ) :
    ∃ F : Finset ℕ, F.card = k ∧ ∀ n ∈ F, n ∈ A := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨F, hFcard, hFsub⟩ := ih
    obtain ⟨n, hnA, hnN⟩ := hA (F.sup id + 1)
    have hn_not_mem : n ∉ F := by
      intro hmem
      have hle : n ≤ F.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert n F, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hn_not_mem, hFcard]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxF
      · exact hnA
      · exact hFsub x hxF

/-- Under stationary independent increments, `ξ` has no atom at `0` almost surely. -/
theorem ae_singleton_zero_of_hasStationaryIndepMasses (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P) :
    ∀ᵐ ω ∂P, ξ ω {0} = 0 := by
  classical
  let p : ℝ≥0∞ := P {ω | ξ ω {0} = 1}
  have hprob_atoms := prob_atom_eq_prob_atom_zero hξ hs hB
  have hp0 : p = 0 := by
    by_contra hp
    have hp_pos : 0 < p := zero_lt_iff.mpr hp
    have h1p_lt : 1 - p < 1 := ENNReal.sub_lt_self (by simp) (by simp) hp
    let E : ℕ → Set Ω := fun n =>
      {ω | (1 : ℝ≥0∞) ≤ ξ ω (Set.Ico (vSeq n) (vSeq (n + 1)))}
    have hEmeas : ∀ n, MeasurableSet (E n) :=
      fun n => measurableSet_one_le_ξ_apply hξ measurableSet_Ico
    have hE_ge : ∀ n, p ≤ P (E n) := by
      intro n
      have hsub : {ω | ξ ω {vSeq n} = 1} ⊆ E n := by
        intro ω hω
        have hmem : vSeq n ∈ Set.Ico (vSeq n) (vSeq (n + 1)) :=
          ⟨le_rfl, vSeq_strictMono (Nat.lt_succ_self n)⟩
        calc (1 : ℝ≥0∞) = ξ ω {vSeq n} := hω.symm
          _ ≤ ξ ω (Set.Ico (vSeq n) (vSeq (n + 1))) :=
            measure_mono (Set.singleton_subset_iff.2 hmem)
      calc p = P {ω | ξ ω {vSeq n} = 1} := (hprob_atoms (vSeq n)).symm
        _ ≤ P (E n) := measure_mono hsub
    have hEc_le : ∀ n, P (E n)ᶜ ≤ 1 - p := by
      intro n
      have hfin : P (E n) ≠ ∞ :=
        ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
      calc P (E n)ᶜ = 1 - P (E n) := by
            rw [measure_compl (hEmeas n) hfin, measure_univ]
        _ ≤ 1 - p := tsub_le_tsub_left (hE_ge n) 1
    have hblock : ∀ (N m : ℕ),
        iIndepFun (fun (i : Fin (m + 1)) (ω : Ω) =>
          ξ ω (Set.Ico (vSeq (N + i.val)) (vSeq (N + i.val + 1)))) P := by
      intro N m
      let T : Fin (m + 2) → ℝ≥0 := fun i => vSeq (N + i.val)
      have hTma : Monotone T := by
        intro i j hij
        exact vSeq_mono (Nat.add_le_add_left (Fin.le_def.1 hij) N)
      have hT := hB.indep (m + 1) T hTma
      have hfun : (fun (i : Fin (m + 1)) (ω : Ω) => ξ ω (Set.Ico (T i.castSucc) (T i.succ))) =
          (fun (i : Fin (m + 1)) (ω : Ω) =>
            ξ ω (Set.Ico (vSeq (N + i.val)) (vSeq (N + i.val + 1)))) := by
        funext i ω
        congr 2
      rw [← hfun]
      exact hT
    have hpow : Tendsto (fun m : ℕ => (1 - p) ^ (m + 1)) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).2
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1p_lt)
    have htail_zero : ∀ N : ℕ, P {ω | ∀ n : ℕ, N ≤ n → ω ∉ E n} = 0 := by
      intro N
      let F : ℕ → Set Ω := fun m => ⋂ i : Fin (m + 1), (E (N + i.val))ᶜ
      have hFmeas : ∀ m, MeasurableSet (F m) :=
        fun m => MeasurableSet.iInter fun i => (hEmeas (N + i.val)).compl
      have hFbound : ∀ m, P (F m) ≤ (1 - p) ^ (m + 1) := by
        intro m
        have hprod : P (F m) = ∏ i : Fin (m + 1), P ((E (N + i.val))ᶜ) := by
          have hmeas : ∀ i : Fin (m + 1),
              MeasurableSet[MeasurableSpace.comap
                (fun ω => ξ ω (Set.Ico (vSeq (N + i.val)) (vSeq (N + i.val + 1))))
                inferInstance] ((E (N + i.val))ᶜ) := by
            intro i
            refine ⟨Set.Iio (1 : ℝ≥0∞), measurableSet_Iio, ?_⟩
            ext ω
            simp [E, not_le]
          have h := (hblock N m).meas_iInter (s := fun i : Fin (m + 1) => (E (N + i.val))ᶜ) hmeas
          simpa [F] using h
        rw [hprod]
        calc ∏ i : Fin (m + 1), P ((E (N + i.val))ᶜ)
            ≤ ∏ _i : Fin (m + 1), (1 - p) :=
              Finset.prod_le_prod (fun i _ => hEc_le (N + i.val))
          _ = (1 - p) ^ (m + 1) := by simp
      have hFanti : Antitone F := by
        intro m1 m2 hm ω hω
        simp only [F, Set.mem_iInter, Set.mem_compl_iff] at hω ⊢
        intro i
        exact hω ⟨i.val, by omega⟩
      have hBad_eq : {ω | ∀ n : ℕ, N ≤ n → ω ∉ E n} = ⋂ m : ℕ, F m := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, F, Set.mem_compl_iff]
        constructor
        · intro h m i
          exact h (N + i.val) (Nat.le_add_right N i.val)
        · intro h n hn
          obtain ⟨k, hk⟩ : ∃ k : ℕ, n = N + k := ⟨n - N, by omega⟩
          rw [hk]
          exact h k ⟨k, Nat.lt_succ_self k⟩
      rw [hBad_eq]
      have hInter : P (⋂ m : ℕ, F m) = ⨅ m : ℕ, P (F m) :=
        hFanti.measure_iInter (fun m => (hFmeas m).nullMeasurableSet)
          ⟨0, ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))⟩
      rw [hInter]
      by_contra hne
      have hpos : 0 < ⨅ m : ℕ, P (F m) := zero_lt_iff.mpr hne
      obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds hpos)).exists
      have hlt : (⨅ m : ℕ, P (F m)) < ⨅ m : ℕ, P (F m) :=
        lt_of_le_of_lt (iInf_le (fun m => P (F m)) m) (lt_of_le_of_lt (hFbound m) hm)
      exact (lt_irrefl _ hlt)
    have hinf_ae : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ E n := by
      rw [ae_all_iff]
      intro N
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (htail_zero N)] with ω hω
      by_contra h
      push Not at h
      exact hω (by simpa using h)
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hs, hinf_ae] with ω hω hUb
      obtain ⟨m, hm⟩ := hω.1 (Set.Iic 1) measurableSet_Iic (isBounded_Iic_nnreal 1)
      obtain ⟨F, hFcard, hF⟩ := exists_finset_card_of_unbounded
        (A := {n : ℕ | ω ∈ E n}) (fun N => by
          obtain ⟨n, hnN, hnE⟩ := hUb N
          exact ⟨n, hnE, hnN⟩) (m + 1)
      let J : ℕ → Set ℝ≥0 := fun n => Set.Ico (vSeq n) (vSeq (n + 1))
      have hpair : (↑F : Set ℕ).PairwiseDisjoint J := by
        intro a _ b _ hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hle : vSeq (a + 1) ≤ vSeq b := vSeq_mono (by omega)
          exact Set.disjoint_left.2 fun x hx hy =>
            lt_irrefl x (lt_of_lt_of_le hx.2 (le_trans hle hy.1))
        · have hle : vSeq (b + 1) ≤ vSeq a := vSeq_mono (by omega)
          exact (Set.disjoint_left.2 fun x hx hy =>
            lt_irrefl x (lt_of_lt_of_le hx.2 (le_trans hle hy.1))).symm
      have hsum_meas : ξ ω (⋃ n ∈ F, J n) = ∑ n ∈ F, ξ ω (J n) :=
        measure_biUnion_finset hpair (fun n _ => measurableSet_Ico)
      have hge : (m + 1 : ℝ≥0∞) ≤ ∑ n ∈ F, ξ ω (J n) := by
        have h1 : (m + 1 : ℝ≥0∞) = ∑ _n ∈ F, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, hFcard]
          simp
        rw [h1]
        exact Finset.sum_le_sum fun n hn => hF n hn
      have hsub : (⋃ n ∈ F, J n) ⊆ Set.Iic 1 := by
        intro x hx
        simp only [Set.mem_iUnion, J, Set.mem_Ico] at hx
        rcases hx with ⟨n, -, hx0, hx1⟩
        exact le_of_lt (lt_of_lt_of_le hx1 (vSeq_lt_one (n + 1)).le)
      have hle1 : (m + 1 : ℝ≥0∞) ≤ ξ ω (Set.Iic 1) := by
        calc (m + 1 : ℝ≥0∞) = ∑ n ∈ F, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, hFcard]
              simp
          _ ≤ ∑ n ∈ F, ξ ω (J n) := Finset.sum_le_sum fun n hn => hF n hn
          _ = ξ ω (⋃ n ∈ F, J n) := hsum_meas.symm
          _ ≤ ξ ω (Set.Iic 1) := measure_mono hsub
      rw [hm] at hle1
      have hnat : m + 1 ≤ m := by exact_mod_cast hle1
      omega
    have h0 : P Set.univ = 0 := by
      simpa using (ae_iff.1 hfalse : P {ω | ¬ False} = 0)
    have h1 : P Set.univ = 1 := measure_univ
    exact zero_ne_one (by rw [h0] at h1; exact h1)
  filter_upwards [hs, measure_eq_zero_iff_ae_notMem.1 (show P {ω | ξ ω {0} = 1} = 0 from hp0)]
    with ω hω hnot
  rcases hω.2 0 with h0 | h1
  · exact h0
  · exact (hnot h1).elim

/-! ### Measurability of point times and the rate formula -/

/-- `timeToENNReal x` is `∞` exactly when `x = ⊤`. -/
private theorem timeToENNReal_eq_top_iff {x : WithTop ℝ≥0} :
    timeToENNReal x = ∞ ↔ x = ⊤ := by
  rcases x with _ | a
  · change (∞ : ℝ≥0∞) = ∞ ↔ (⊤ : WithTop ℝ≥0) = ⊤
    exact iff_of_true rfl rfl
  · change (a : ℝ≥0∞) = ∞ ↔ (a : WithTop ℝ≥0) = ⊤
    exact iff_of_false ENNReal.coe_ne_top WithTop.coe_ne_top

/-- Comparing `timeToENNReal` with a finite bound. -/
private theorem timeToENNReal_le_coe_iff (x : WithTop ℝ≥0) (t : ℝ≥0) :
    timeToENNReal x ≤ (t : ℝ≥0∞) ↔ x ≤ (t : WithTop ℝ≥0) := by
  rcases x with _ | a
  · change (∞ : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    exact iff_of_false (not_le_of_gt ENNReal.coe_lt_top) (not_le_of_gt (WithTop.coe_lt_top t))
  · change (a : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔ (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    rw [ENNReal.coe_le_coe, WithTop.coe_le_coe]

/-- Comparing `timeToENNReal` from below with a finite bound. -/
private theorem coe_lt_timeToENNReal_iff (t : ℝ≥0) (x : WithTop ℝ≥0) :
    (t : ℝ≥0∞) < timeToENNReal x ↔ (t : WithTop ℝ≥0) < x := by
  rw [← not_le, ← not_le, timeToENNReal_le_coe_iff]

/-- Two elements of `ℝ≥0∞` with the same finite sublevel sets are equal. -/
private theorem ennreal_eq_of_forall_nnreal_le_iff {a b : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, a ≤ (t : ℝ≥0∞) ↔ b ≤ (t : ℝ≥0∞)) : a = b := by
  apply le_antisymm
  · by_contra hnot
    have hba : b < a := lt_of_not_ge hnot
    have hb_top : b ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hba le_top)
    have hle : a ≤ (b.toNNReal : ℝ≥0∞) := (h b.toNNReal).2 (by rw [ENNReal.coe_toNNReal hb_top])
    rw [ENNReal.coe_toNNReal hb_top] at hle
    exact hnot hle
  · by_contra hnot
    have hab : a < b := lt_of_not_ge hnot
    have ha_top : a ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hab le_top)
    have hle : b ≤ (a.toNNReal : ℝ≥0∞) := (h a.toNNReal).1 (by rw [ENNReal.coe_toNNReal ha_top])
    rw [ENNReal.coe_toNNReal ha_top] at hle
    exact hnot hle

omit [IsProbabilityMeasure P] in
/-- Point times are almost surely measurable as functions of the random measure. -/
private theorem aemeasurable_timeToENNReal_pointTime (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (n : ℕ) :
    AEMeasurable (fun ω => timeToENNReal (pointTime (ξ ω) n)) P := by
  classical
  rcases n with _ | m
  · have h0 : (fun ω => timeToENNReal (pointTime (ξ ω) 0)) = fun _ => (0 : ℝ≥0∞) := by
      funext ω
      simp [pointTime_zero]
      rfl
    rw [h0]
    exact measurable_const.aemeasurable
  · let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
    let σ : Ω → ℝ≥0∞ := fun ω =>
      ⨅ k : ℕ, if ((m + 1 : ℕ) : ℝ≥0∞) ≤ ξ ω (Set.Iic (d k)) then (d k : ℝ≥0∞) else ∞
    have hσm : Measurable σ := by
      refine Measurable.iInf fun k => ?_
      have hcond : MeasurableSet {ω | ((m + 1 : ℕ) : ℝ≥0∞) ≤ ξ ω (Set.Iic (d k))} :=
        measurableSet_le measurable_const (measurable_ξ_apply hξ measurableSet_Iic)
      exact Measurable.ite hcond measurable_const measurable_const
    have heq : (fun ω => timeToENNReal (pointTime (ξ ω) (m + 1))) =ᵐ[P] σ := by
      filter_upwards [hs] with ω hω
      have hN : ∀ t : ℝ≥0, ((pointCount (ξ ω) t : ℕ) : ℝ≥0∞) = ξ ω (Set.Iic t) :=
        isSimplePointMeasure_coe_pointCount hω
      have hm : Monotone (pointCount (ξ ω)) := monotone_of_natCast_eq hN
      have hj : IsPureJumpPath (pointCount (ξ ω)) := isPureJumpPath_of_natCast_eq hN
      have hσeq : σ ω =
          ⨅ k : ℕ, if m + 1 ≤ pointCount (ξ ω) (d k) then (d k : ℝ≥0∞) else ∞ := by
        unfold σ
        congr with k
        have hiff : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ξ ω (Set.Iic (d k)) ↔
            m + 1 ≤ pointCount (ξ ω) (d k) := by
          rw [← hN (d k)]
          exact Nat.cast_le
        by_cases hk : m + 1 ≤ pointCount (ξ ω) (d k)
        · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
        · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk]
      apply ennreal_eq_of_forall_nnreal_le_iff
      intro t
      rw [hσeq, iInf_dense_le_iff hm hj hd m t, timeToENNReal_le_coe_iff,
        pointTime_le_iff_of_simple hω (m + 1) t]
    exact hσm.aemeasurable.congr heq.symm

omit [IsProbabilityMeasure P] in
/-- The probability that a Poisson process has no point in `[0, t]`. -/
private theorem isPoissonProcess_Iic_zero_prob {c : ℝ≥0}
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (t : ℝ≥0) :
    P {ω | ξ ω (Set.Iic t) = 0} = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
  have h0 : ∀ᵐ ω ∂P, ξ ω {0} = 0 := by
    refine ae_apply_eq_zero_of_isPoissonProcess h (measurableSet_singleton 0) ?_
    rw [Measure.smul_apply, lebesgueNNReal_singleton, smul_zero]
  have hEq : {ω | ξ ω (Set.Iic t) = 0} =ᵐ[P] {ω | ξ ω (Set.Ioc 0 t) = 0} := by
    filter_upwards [h0] with ω hω0
    apply propext
    have hunion : Set.Iic t = {0} ∪ Set.Ioc 0 t := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hx
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr ⟨hpos, hx⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact zero_le
        · exact h2
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 t) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact lt_irrefl 0 (hx ▸ hy.1)
    have hmeas : ξ ω (Set.Iic t) = ξ ω {0} + ξ ω (Set.Ioc 0 t) := by
      rw [hunion, measure_union hdisj measurableSet_Ioc]
    rw [hmeas, hω0, zero_add]
  have hlaw := hasLaw_Ioc_of_isPoissonProcess h 0 t
  have hP0 : P {ω | ξ ω (Set.Ioc 0 t) = 0} =
      ((poissonMeasure (c * t)).map fun n : ℕ => (n : ℝ≥0∞)) {0} := by
    have hlaw' : HasLaw (fun ω => ξ ω (Set.Ioc 0 t))
        ((poissonMeasure (c * t)).map fun n : ℕ => (n : ℝ≥0∞)) P := by
      simpa using hlaw
    exact hlaw'.measure_eq (measurableSet_singleton 0)
  calc P {ω | ξ ω (Set.Iic t) = 0} = P {ω | ξ ω (Set.Ioc 0 t) = 0} := measure_congr hEq
    _ = ((poissonMeasure (c * t)).map fun n : ℕ => (n : ℝ≥0∞)) {0} := hP0
    _ = poissonMeasure (c * t) {0} := by
          rw [Measure.map_apply measurable_from_nat (measurableSet_singleton 0)]
          congr 1
          ext n
          simp
    _ = ENNReal.ofReal (Real.exp (-((c * t : ℝ≥0) : ℝ))) := by
          rw [poissonMeasure_singleton]
          simp
    _ = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
          congr 2

omit [IsProbabilityMeasure P] in
/-- The probability that the first point time of a Poisson process exceeds `t`. -/
private theorem isPoissonProcess_pointTime_one_gt_prob {c : ℝ≥0}
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (t : ℝ≥0) :
    P {ω | (t : ℝ≥0∞) < timeToENNReal (pointTime (ξ ω) 1)} =
      ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
  have hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure :=
    ae_isSimplePointMeasure_of_isPoissonProcess h
  have hEq : {ω | (t : ℝ≥0∞) < timeToENNReal (pointTime (ξ ω) 1)} =ᵐ[P]
      {ω | ξ ω (Set.Iic t) = 0} := by
    filter_upwards [hsimple] with ω hω
    apply propext
    constructor
    · intro hgt
      have hnot : ¬ pointTime (ξ ω) 1 ≤ (t : WithTop ℝ≥0) := by
        intro hle
        have hle' : timeToENNReal (pointTime (ξ ω) 1) ≤ (t : ℝ≥0∞) :=
          (timeToENNReal_le_coe_iff _ _).2 hle
        exact (not_lt_of_ge hle') hgt
      have hnot1 : ¬ 1 ≤ pointCount (ξ ω) t :=
        fun h1 => hnot ((pointTime_le_iff_of_simple hω 1 t).2 h1)
      have h0 : pointCount (ξ ω) t = 0 := by omega
      rw [← isSimplePointMeasure_coe_pointCount hω t, h0, Nat.cast_zero]
    · intro h0
      have hcount0 : pointCount (ξ ω) t = 0 := by
        have hcast : (pointCount (ξ ω) t : ℝ≥0∞) = 0 := by
          rw [isSimplePointMeasure_coe_pointCount hω t, h0]
        exact_mod_cast hcast
      have hnot : ¬ pointTime (ξ ω) 1 ≤ (t : WithTop ℝ≥0) := by
        rw [pointTime_le_iff_of_simple hω 1 t]
        omega
      have hgt' : (t : WithTop ℝ≥0) < pointTime (ξ ω) 1 := lt_of_not_ge hnot
      exact (coe_lt_timeToENNReal_iff t _).2 hgt'
  rw [measure_congr hEq]
  exact isPoissonProcess_Iic_zero_prob h t

omit [IsProbabilityMeasure P] in
/-- The first point time of a Poisson process of positive rate is almost surely finite. -/
private theorem ae_pointTime_one_ne_top_of_isPoissonProcess {c : ℝ≥0} (hc : 0 < c)
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    ∀ᵐ ω ∂P, pointTime (ξ ω) 1 ≠ ⊤ := by
  have hbound : ∀ n : ℕ, P {ω | pointTime (ξ ω) 1 = ⊤} ≤
      ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) := by
    intro n
    refine le_trans (measure_mono ?_) (le_of_eq (isPoissonProcess_pointTime_one_gt_prob h (n : ℝ≥0)))
    intro ω hω
    change pointTime (ξ ω) 1 = ⊤ at hω
    change (n : ℝ≥0∞) < timeToENNReal (pointTime (ξ ω) 1)
    rw [hω]
    exact ENNReal.coe_lt_top
  have hle : P {ω | pointTime (ξ ω) 1 = ⊤} ≤
      ⨅ n : ℕ, ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) := le_iInf hbound
  have hpow_eq : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) =
      (ENNReal.ofReal (Real.exp (-(c : ℝ)))) ^ n := by
    intro n
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hiInf0 : (⨅ n : ℕ, ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ))))) = 0 := by
    simp_rw [hpow_eq]
    have hlt : ENNReal.ofReal (Real.exp (-(c : ℝ))) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    apply le_antisymm ?_ zero_le
    by_contra hle0
    have hpos : 0 < ⨅ n : ℕ, (ENNReal.ofReal (Real.exp (-(c : ℝ)))) ^ n := lt_of_not_ge hle0
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
    exact (lt_irrefl _ (lt_of_le_of_lt (iInf_le (fun n => (ENNReal.ofReal (Real.exp (-(c : ℝ)))) ^ n) n) hn))
  have hP0 : P {ω | pointTime (ξ ω) 1 = ⊤} = 0 :=
    le_antisymm (by simpa [hiInf0] using hle) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP0] with ω hω
  exact hω

/-- Measurability of the exponential density. -/
private theorem measurable_exponentialPDF_nn (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- The exponential density times `x` has the expected explicit form. -/
private theorem exponentialPDF_toReal_mul {c : ℝ≥0} (hc : 0 < c) (x : ℝ) :
    (exponentialPDF (c : ℝ) x).toReal * x =
      if 0 < x then (c : ℝ) * (x * Real.exp (-((c : ℝ) * x))) else 0 := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    rw [exponentialPDF, ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hcR x)]
    unfold exponentialPDFReal gammaPDFReal
    rw [ite_eq_left hx.le]
    simp only [Real.Gamma_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    ring
  · rw [ite_eq_right hx]
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hxlt : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx0
      have hneg : ¬ 0 ≤ x := not_le.mpr hxlt
      rw [exponentialPDF, exponentialPDFReal, gammaPDFReal, ite_eq_right hneg]
      simp

/-- Rate of a stationary Poisson process: `c = (E τ_1)⁻¹`. -/
theorem rate_eq_inv_lintegral_pointTime {c : ℝ≥0} (hc : 0 < c)
    (hξ : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    (c : ℝ≥0∞) = (∫⁻ ω, timeToENNReal (pointTime (ξ ω) 1) ∂P)⁻¹ := by
  have hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure :=
    ae_isSimplePointMeasure_of_isPoissonProcess hξ
  have hfin : ∀ᵐ ω ∂P, pointTime (ξ ω) 1 ≠ ⊤ :=
    ae_pointTime_one_ne_top_of_isPoissonProcess hc hξ
  have hX_ae : AEMeasurable (fun ω => timeToENNReal (pointTime (ξ ω) 1)) P :=
    aemeasurable_timeToENNReal_pointTime hξ.measurable hsimple 1
  have hfinX : ∀ᵐ ω ∂P, timeToENNReal (pointTime (ξ ω) 1) ≠ ∞ := by
    filter_upwards [hfin] with ω hω
    simpa [timeToENNReal_eq_top_iff] using hω
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hcR
  let f : Ω → ℝ := fun ω => (timeToENNReal (pointTime (ξ ω) 1)).toReal
  have hf_ae : AEMeasurable f P :=
    ENNReal.measurable_toReal.comp_aemeasurable hX_ae
  have hf_eq : (fun ω => timeToENNReal (pointTime (ξ ω) 1)) =ᵐ[P]
      fun ω => ENNReal.ofReal (f ω) := by
    filter_upwards [hfinX] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  have hf_cdf : ∀ x : ℝ, (P.map f).real (Set.Iic x) = cdf (expMeasure c) x := by
    intro x
    rw [map_measureReal_apply_of_aemeasurable hf_ae measurableSet_Iic]
    change P.real {ω | f ω ≤ x} = cdf (expMeasure c) x
    by_cases hx : 0 ≤ x
    · let t : ℝ≥0 := Real.toNNReal x
      have ht : (t : ℝ) = x := Real.coe_toNNReal x hx
      have hset : {ω | f ω ≤ x} =ᵐ[P]
          ({ω | (t : ℝ≥0∞) < timeToENNReal (pointTime (ξ ω) 1)})ᶜ := by
        filter_upwards [hfinX] with ω hω
        have hX : timeToENNReal (pointTime (ξ ω) 1) ≠ ∞ := hω
        apply propext
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        have hle : timeToENNReal (pointTime (ξ ω) 1) ≤ (t : ℝ≥0∞) ↔
            f ω ≤ x := by
          change timeToENNReal (pointTime (ξ ω) 1) ≤ (t : ℝ≥0∞) ↔
            (timeToENNReal (pointTime (ξ ω) 1)).toReal ≤ x
          have ht' : (t : ℝ≥0∞) = ENNReal.ofReal x := by
            rw [← ht, ENNReal.ofReal_coe_nnreal]
          rw [ht']
          exact ENNReal.le_ofReal_iff_toReal_le hX hx
        exact hle.symm
      have hBmeas : NullMeasurableSet
          {ω | (t : ℝ≥0∞) < timeToENNReal (pointTime (ξ ω) 1)} P :=
        hX_ae.nullMeasurableSet_preimage measurableSet_Ioi
      have hProb : P {ω | f ω ≤ x} =
          1 - ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
        rw [measure_congr hset, prob_compl_eq_one_sub₀ hBmeas,
          isPoissonProcess_pointTime_one_gt_prob hξ t]
      have hexp_le : Real.exp (-((c : ℝ) * (t : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (by exact_mod_cast hc.le) t.coe_nonneg))
      have hreal : P.real {ω | f ω ≤ x} = 1 - Real.exp (-((c : ℝ) * x)) := by
        rw [measureReal_def, hProb]
        rw [ENNReal.toReal_sub_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hexp_le)
          (by simp)]
        rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le, ht]
      rw [hreal]
      have hcdf := cdf_expMeasure_eq hcR x
      rw [ite_eq_left hx] at hcdf
      exact hcdf.symm
    · have hempty : {ω | f ω ≤ x} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt (lt_of_lt_of_le (not_le.mp hx) (show (0 : ℝ) ≤ f ω from ENNReal.toReal_nonneg))
      rw [hempty, measureReal_empty]
      have hcdf := cdf_expMeasure_eq hcR x
      rw [ite_eq_right hx] at hcdf
      exact hcdf.symm
  have hmap_eq : P.map f = expMeasure c := by
    refine Measure.ext_of_Iic (P.map f) (expMeasure c) (fun x => ?_)
    have hfin1 : (P.map f) (Set.Iic x) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
    have hprob_univ : (expMeasure c) Set.univ = 1 :=
      (isProbabilityMeasure_expMeasure hcR).measure_univ
    have hfin2 : (expMeasure c) (Set.Iic x) ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [hprob_univ]; simp) (measure_mono (Set.subset_univ _))
    have hreal_eq : (P.map f).real (Set.Iic x) = (expMeasure c).real (Set.Iic x) := by
      rw [hf_cdf x, cdf_eq_real]
    rw [measureReal_def, measureReal_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp hreal_eq
  have hlaw : HasLaw f (expMeasure c) P := ⟨hf_ae, hmap_eq⟩
  have hexp_int : ∫ x, x ∂(expMeasure c) = (c : ℝ)⁻¹ := by
    change ∫ x, x ∂(volume.withDensity (exponentialPDF c)) = (c : ℝ)⁻¹
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDF_nn (c : ℝ)) ?_ (fun x => x)]
    · have hcongr : (fun x : ℝ => (exponentialPDF c x).toReal • x) =
          Set.indicator (Set.Ioi 0) (fun x : ℝ => (c : ℝ) * (x * Real.exp (-((c : ℝ) * x)))) := by
        funext x
        have h := exponentialPDF_toReal_mul hc x
        simpa [Set.indicator, smul_eq_mul, Set.mem_Ioi] using h
      rw [hcongr]
      have hIoi : IntegrableOn (fun x : ℝ => (c : ℝ) * (x * Real.exp (-((c : ℝ) * x))))
          (Set.Ioi 0) volume := by
        change Integrable (fun x : ℝ => (c : ℝ) * (x * Real.exp (-((c : ℝ) * x))))
          (volume.restrict (Set.Ioi 0))
        have hbase' : Integrable (fun x : ℝ => x * Real.exp (-((c : ℝ) * x)))
            (volume.restrict (Set.Ioi 0)) := by
          simpa [Real.rpow_one, IntegrableOn] using
            integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (c : ℝ)) (by norm_num) one_pos hcR
        simpa [mul_assoc] using hbase'.const_mul (c : ℝ)
      rw [integral_indicator measurableSet_Ioi]
      have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (c : ℝ))
        (by norm_num) hcR
      have hGamma2 : Real.Gamma 2 = 1 := by simp
      have hval' : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-((c : ℝ) * x)) =
          (1 / (c : ℝ)) ^ 2 := by
        have h := hval
        rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num] at h
        simp only [Real.rpow_one, hGamma2, mul_one] at h
        simpa using h
      rw [integral_const_mul, hval']
      have hcne : (c : ℝ) ≠ 0 := hcR.ne'
      field_simp [hcne]
    · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top
  have hInt_meas : Integrable (fun x : ℝ => x) (expMeasure c) := by
    change Integrable id (volume.withDensity (exponentialPDF c))
    rw [integrable_withDensity_iff_integrable_smul' (measurable_exponentialPDF_nn (c : ℝ))
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ => (exponentialPDF c x).toReal • id x) =
        Set.indicator (Set.Ioi 0) (fun x : ℝ => (c : ℝ) * (x * Real.exp (-((c : ℝ) * x)))) := by
      funext x
      have h := exponentialPDF_toReal_mul hc x
      simpa [Set.indicator, smul_eq_mul, Set.mem_Ioi] using h
    rw [hcongr]
    exact (integrable_indicator_iff measurableSet_Ioi).2
      (by
        change Integrable (fun x : ℝ => (c : ℝ) * (x * Real.exp (-((c : ℝ) * x))))
          (volume.restrict (Set.Ioi 0))
        have hbase' : Integrable (fun x : ℝ => x * Real.exp (-((c : ℝ) * x)))
            (volume.restrict (Set.Ioi 0)) := by
          simpa [Real.rpow_one, IntegrableOn] using
            integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (c : ℝ)) (by norm_num) one_pos hcR
        simpa [mul_assoc] using hbase'.const_mul (c : ℝ))
  have hint_P : ∫ ω, f ω ∂P = (c : ℝ)⁻¹ := by
    rw [hlaw.integral_eq, hexp_int]
  have hInt_P : Integrable f P := hlaw.integrable hInt_meas
  have hlin : ∫⁻ ω, timeToENNReal (pointTime (ξ ω) 1) ∂P =
      ENNReal.ofReal (∫ ω, f ω ∂P) := by
    calc ∫⁻ ω, timeToENNReal (pointTime (ξ ω) 1) ∂P
        = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := lintegral_congr_ae hf_eq
      _ = ENNReal.ofReal (∫ ω, f ω ∂P) := by
            rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_P
              (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  rw [hlin, hint_P]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hcoef : ENNReal.ofReal ((c : ℝ)⁻¹) = (c : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_coe_nnreal]
  rw [hcoef, inv_inv]

end StationaryIndep

section StationaryIndepQ

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0}

/-- `q(t) = P(ξ [0, t) = 0)`. -/
private noncomputable def qProb (ξ : Ω → Measure ℝ≥0) (P : Measure Ω) (t : ℝ≥0) : ℝ≥0∞ :=
  P {ω | ξ ω (Set.Ico 0 t) = 0}

private theorem qProb_zero : qProb ξ P 0 = 1 := by
  unfold qProb
  have h : {ω | ξ ω (Set.Ico 0 0) = 0} = Set.univ := by
    ext ω
    simp
  rw [h, measure_univ]

omit [IsProbabilityMeasure P] in
private theorem qProb_add (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hB : HasStationaryIndepMasses ξ P) (s t : ℝ≥0) :
    qProb ξ P (s + t) = qProb ξ P s * qProb ξ P t := by
  unfold qProb
  let A : Set Ω := {ω | ξ ω (Set.Ico 0 s) = 0}
  let B : Set Ω := {ω | ξ ω (Set.Ico s (s + t)) = 0}
  have hE : {ω | ξ ω (Set.Ico 0 (s + t)) = 0} =ᵐ[P] A ∩ B := by
    filter_upwards [hs] with ω hω
    apply propext
    have hunion : Set.Ico 0 (s + t) = Set.Ico 0 s ∪ Set.Ico s (s + t) := by
      ext x
      simp only [Set.mem_Ico, Set.mem_union]
      constructor
      · intro h
        rcases lt_or_ge x s with hx | hx
        · exact Or.inl ⟨h.1, hx⟩
        · exact Or.inr ⟨hx, h.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_le (le_add_right le_rfl)⟩
        · exact ⟨le_trans zero_le h1, h2⟩
    have hdisj : Disjoint (Set.Ico 0 s) (Set.Ico s (s + t)) := by
      refine Set.disjoint_left.2 fun x hx hy => ?_
      exact (not_lt_of_ge hy.1) hx.2
    have hmeas : ξ ω (Set.Ico 0 (s + t)) =
        ξ ω (Set.Ico 0 s) + ξ ω (Set.Ico s (s + t)) := by
      rw [hunion, measure_union hdisj measurableSet_Ico]
    rw [hmeas]
    constructor
    · intro h
      have hA : ξ ω (Set.Ico 0 s) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← h]
        exact le_self_add
      have hB : ξ ω (Set.Ico s (s + t)) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← h]
        exact le_add_self
      exact ⟨hA, hB⟩
    · rintro ⟨hA, hB⟩
      rw [hA, hB, add_zero]
  have hP : qProb ξ P (s + t) = P (A ∩ B) := by
    unfold qProb
    exact measure_congr hE
  have hind := indepFun_Ico_zero_s_Ico_s_add hB s t
  have hAm : MeasurableSet[MeasurableSpace.comap (fun ω => ξ ω (Set.Ico 0 s)) inferInstance]
      ((fun ω => ξ ω (Set.Ico 0 s)) ⁻¹' {0}) :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hBm : MeasurableSet[MeasurableSpace.comap (fun ω => ξ ω (Set.Ico s (s + t))) inferInstance]
      ((fun ω => ξ ω (Set.Ico s (s + t))) ⁻¹' {0}) :=
    ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hInter : A ∩ B =
      (fun ω => ξ ω (Set.Ico 0 s)) ⁻¹' {0} ∩
        (fun ω => ξ ω (Set.Ico s (s + t))) ⁻¹' {0} := by
    ext ω
    simp [A, B]
  have hPAB : P (A ∩ B) = P A * P B := by
    rw [hInter]
    exact hind.meas_inter hAm hBm
  have hPB : P B = qProb ξ P t := by
    have hid := hB.stationary s t
    have hm := hid.measure_mem_eq (measurableSet_singleton 0)
    simpa [B, qProb, Set.preimage] using hm
  calc qProb ξ P (s + t) = P (A ∩ B) := hP
    _ = P A * P B := hPAB
    _ = qProb ξ P s * qProb ξ P t := by rw [hPB]; rfl

omit [IsProbabilityMeasure P] in
private theorem qProb_antitone : Antitone (qProb ξ P) := by
  intro s t hst
  unfold qProb
  refine measure_mono ?_
  intro ω hω
  exact measure_mono_null (Set.Ico_subset_Ico_right hst) hω

omit [IsProbabilityMeasure P] in
private theorem prob_Iic_zero_eq_iSup_qProb (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (s : ℝ≥0) :
    P {ω | ξ ω (Set.Iic s) = 0} = ⨆ n : ℕ, qProb ξ P (s + uSeq n) := by
  let E : ℕ → Set Ω := fun n => {ω | ξ ω (Set.Ico 0 (s + uSeq n)) = 0}
  have hEm : Monotone E := by
    intro m n hmn ω hω
    have hsub : Set.Ico 0 (s + uSeq n) ⊆ Set.Ico 0 (s + uSeq m) :=
      Set.Ico_subset_Ico_right (add_le_add_right (uSeq_antitone hmn) s)
    exact measure_mono_null hsub hω
  have hunion : (⋃ n : ℕ, E n) =ᵐ[P] {ω | ξ ω (Set.Iic s) = 0} := by
    filter_upwards [hs] with ω hω
    apply propext
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨n, hn⟩
      exact (simple_Iic_zero_iff_exists_Ico_zero hω s).2 ⟨n, hn⟩
    · intro h0
      rcases (simple_Iic_zero_iff_exists_Ico_zero hω s).1 h0 with ⟨n, hn⟩
      exact ⟨n, hn⟩
  calc P {ω | ξ ω (Set.Iic s) = 0} = P (⋃ n : ℕ, E n) := (measure_congr hunion).symm
    _ = ⨆ n : ℕ, P (E n) := hEm.measure_iUnion
    _ = ⨆ n : ℕ, qProb ξ P (s + uSeq n) := rfl

private theorem qProb_tendsto_one (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P) :
    Tendsto (fun n : ℕ => qProb ξ P (uSeq n)) atTop (𝓝 1) := by
  have hno0 : ∀ᵐ ω ∂P, ξ ω {0} = 0 :=
    ae_singleton_zero_of_hasStationaryIndepMasses hξ hs hB
  have hP0 : P {ω | ξ ω (Set.Iic 0) = 0} = 1 := by
    have hIic : Set.Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    have hEq : {ω | ξ ω (Set.Iic 0) = 0} =ᵐ[P] Set.univ := by
      filter_upwards [hno0] with ω hω
      apply propext
      simp [hIic, hω]
    rw [measure_congr hEq, measure_univ]
  have hsup := prob_Iic_zero_eq_iSup_qProb hs 0
  rw [hP0] at hsup
  have hmono : Monotone (fun n : ℕ => qProb ξ P (uSeq n)) := by
    intro m n hmn
    have := qProb_antitone (ξ := ξ) (P := P) (uSeq_antitone hmn)
    simpa [zero_add] using this
  have ht := tendsto_atTop_iSup hmono
  have hsup' : (⨆ n : ℕ, qProb ξ P (uSeq n)) = 1 := by
    simpa [zero_add] using hsup.symm
  rwa [hsup'] at ht

private theorem qProb_pos (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P)
    {t : ℝ≥0} (_ht : 0 < t) : 0 < qProb ξ P t := by
  obtain ⟨n0, hn0⟩ : ∃ n0, 0 < qProb ξ P (uSeq n0) := by
    by_contra h
    push Not at h
    have hzero : ∀ n, qProb ξ P (uSeq n) = 0 := fun n => le_antisymm (h n) zero_le
    have hlim := qProb_tendsto_one hξ hs hB
    have hzero_lim : Tendsto (fun n : ℕ => qProb ξ P (uSeq n)) atTop (𝓝 0) := by
      simp [hzero]
    have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique hlim hzero_lim
    exact one_ne_zero h10
  have hq_nat : ∀ (m : ℕ) (u : ℝ≥0), qProb ξ P ((m : ℝ≥0) * u) = (qProb ξ P u) ^ m := by
    intro m u
    induction m with
    | zero => simp [qProb_zero]
    | succ m ih =>
        have hm : ((m + 1 : ℕ) : ℝ≥0) * u = (m : ℝ≥0) * u + u := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rw [hm, qProb_add hs hB, ih, pow_succ]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t ≤ (m : ℝ≥0) * uSeq n0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (uSeq n0 : ℝ))
    refine ⟨m, ?_⟩
    have huR : (0 : ℝ) < (uSeq n0 : ℝ) := by exact_mod_cast uSeq_pos n0
    have : (t : ℝ) ≤ (m : ℝ) * (uSeq n0 : ℝ) := by
      rw [div_lt_iff₀ huR] at hm
      nlinarith
    exact_mod_cast this
  have hle_q : qProb ξ P ((m : ℝ≥0) * uSeq n0) ≤ qProb ξ P t :=
    qProb_antitone (ξ := ξ) (P := P) hm
  rw [hq_nat m (uSeq n0)] at hle_q
  have hpow_pos : 0 < (qProb ξ P (uSeq n0)) ^ m := ENNReal.pow_pos hn0 m
  exact lt_of_lt_of_le hpow_pos hle_q

private theorem ae_singleton_zero_all (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ξ ω {s} = 0 := by
  have h0 : ∀ᵐ ω ∂P, ξ ω {0} = 0 :=
    ae_singleton_zero_of_hasStationaryIndepMasses hξ hs hB
  have hp0 : P {ω | ξ ω {0} = 1} = 0 := by
    have hEq : {ω | ξ ω {0} = 1} =ᵐ[P] ∅ := by
      filter_upwards [h0] with ω hω
      apply propext
      simp [hω]
    rw [measure_congr hEq, measure_empty]
  have hps : P {ω | ξ ω {s} = 1} = 0 := by
    rw [prob_atom_eq_prob_atom_zero hξ hs hB s, hp0]
  filter_upwards [hs, measure_eq_zero_iff_ae_notMem.1 hps] with ω hω hnot
  rcases hω.2 s with hzero | hone
  · exact hzero
  · exact (hnot hone).elim

end StationaryIndepQ

section StationaryIndepExp

/-- A monotone additive function on `[0, ∞)` is linear. -/
private theorem add_mono_eq_mul {g : ℝ → ℝ} (h0 : g 0 = 0)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y)
    (hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g x ≤ g y) {t : ℝ} (ht : 0 ≤ t) :
    g t = t * g 1 := by
  have hnat : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → g ((n : ℝ) * x) = (n : ℝ) * g x := by
    intro n
    induction n with
    | zero =>
        intro x _
        simp [h0]
    | succ n ih =>
        intro x hx
        have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
        calc g (((n + 1 : ℕ) : ℝ) * x)
            = g ((n : ℝ) * x + x) := by
                congr 1
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          _ = g ((n : ℝ) * x) + g x := hadd _ _ hnx hx
          _ = (n : ℝ) * g x + g x := by rw [ih x hx]
          _ = ((n + 1 : ℕ) : ℝ) * g x := by push_cast; ring
  have hrat : ∀ (k n : ℕ), 0 < n → g ((k : ℝ) / n) = ((k : ℝ) / n) * g 1 := by
    intro k n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnne : (n : ℝ) ≠ 0 := hnR.ne'
    have hmul : (n : ℝ) * g ((k : ℝ) / n) = (k : ℝ) * g 1 := by
      calc (n : ℝ) * g ((k : ℝ) / n)
          = g ((n : ℝ) * ((k : ℝ) / n)) :=
              (hnat n ((k : ℝ) / n) (div_nonneg (Nat.cast_nonneg k) hnR.le)).symm
        _ = g (k : ℝ) := by
            congr 1
            field_simp
        _ = (k : ℝ) * g 1 := by
            simpa using hnat k (1 : ℝ) zero_le_one
    calc g ((k : ℝ) / n) = ((k : ℝ) * g 1) / (n : ℝ) := by
          rw [eq_div_iff hnne, mul_comm]
          exact hmul
      _ = ((k : ℝ) / n) * g 1 := by ring
  by_cases ht0 : t = 0
  · subst ht0
    simp [h0]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let r : ℕ → ℝ := fun n => (⌊t * (n : ℝ)⌋₊ : ℝ) / n
  let c : ℕ → ℝ := fun n => (⌈t * (n : ℝ)⌉₊ : ℝ) / n
  have hr_tendsto : Tendsto r atTop (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [r, Function.comp_def] using h
  have hc_tendsto : Tendsto c atTop (𝓝 t) := by
    have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [c, Function.comp_def] using h
  have hbound : ∀ᶠ n : ℕ in atTop, g (r n) ≤ g t ∧ g t ≤ g (c n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hr_nonneg : 0 ≤ r n := div_nonneg (Nat.cast_nonneg _) hnR.le
    have hr_le : r n ≤ t := by
      dsimp [r]
      rw [div_le_iff₀ hnR]
      exact Nat.floor_le (mul_nonneg ht hnR.le)
    have ht_le_c : t ≤ c n := by
      dsimp [c]
      rw [le_div_iff₀ hnR]
      exact Nat.le_ceil _
    exact ⟨hmono (r n) t hr_nonneg hr_le, hmono t (c n) ht ht_le_c⟩
  have hgr_tendsto : Tendsto (fun n : ℕ => g (r n)) atTop (𝓝 (t * g 1)) := by
    have htend : Tendsto (fun n : ℕ => r n * g 1) atTop (𝓝 (t * g 1)) :=
      hr_tendsto.mul_const (g 1)
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := by omega
    dsimp [r]
    exact (hrat (⌊t * (n : ℝ)⌋₊) n hnpos).symm
  have hgc_tendsto : Tendsto (fun n : ℕ => g (c n)) atTop (𝓝 (t * g 1)) := by
    have htend : Tendsto (fun n : ℕ => c n * g 1) atTop (𝓝 (t * g 1)) :=
      hc_tendsto.mul_const (g 1)
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := by omega
    dsimp [c]
    exact (hrat (⌈t * (n : ℝ)⌉₊) n hnpos).symm
  have hgt_tend : Tendsto (fun _ : ℕ => g t) atTop (𝓝 (g t)) := tendsto_const_nhds
  exact tendsto_nhds_unique hgt_tend
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hgr_tendsto hgc_tendsto
      (hbound.mono fun _ hn => hn.1) (hbound.mono fun _ hn => hn.2))

end StationaryIndepExp

section StationaryIndepQExp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0}

/-- Under stationary independent increments, `q(t) = P(ξ[0,t)=0)` is an exponential `e^{-ct}`
with a positive rate `c`. -/
private theorem exists_qProb_eq_exp (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P)
    (hne : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ t : ℝ≥0,
      qProb ξ P t = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
  have hq_le_one : ∀ t : ℝ≥0, qProb ξ P t ≤ 1 := by
    intro t
    calc qProb ξ P t = P {ω | ξ ω (Set.Ico 0 t) = 0} := rfl
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hq_fin : ∀ t : ℝ≥0, qProb ξ P t ≠ ∞ :=
    fun t => ne_top_of_le_ne_top (by simp) (hq_le_one t)
  have hq_pos_enn : ∀ t : ℝ≥0, 0 < qProb ξ P t := by
    intro t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
    · rw [ht0.symm, qProb_zero]
      simp
    · exact qProb_pos hξ hs hB htpos
  have hq_real_pos : ∀ t : ℝ≥0, 0 < (qProb ξ P t).toReal :=
    fun t => ENNReal.toReal_pos (ne_of_gt (hq_pos_enn t)) (hq_fin t)
  let g : ℝ → ℝ := fun t =>
    if 0 ≤ t then -Real.log (qProb ξ P (Real.toNNReal t)).toReal else 0
  have hg0 : g 0 = 0 := by
    simp [g, qProb_zero]
  have hg_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y := by
    intro x y hx hy
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    have hto : Real.toNNReal (x + y) = Real.toNNReal x + Real.toNNReal y := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy,
        Real.coe_toNNReal _ hxy]
    have hprod := qProb_add (ξ := ξ) (P := P) hs hB (Real.toNNReal x) (Real.toNNReal y)
    unfold g
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hxy]
    have hreal_mul : (qProb ξ P (Real.toNNReal (x + y))).toReal =
        (qProb ξ P (Real.toNNReal x)).toReal *
          (qProb ξ P (Real.toNNReal y)).toReal := by
      rw [hto, hprod, ENNReal.toReal_mul]
    rw [hreal_mul, Real.log_mul (ne_of_gt (hq_real_pos _)) (ne_of_gt (hq_real_pos _))]
    ring
  have hg_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g x ≤ g y := by
    intro x y hx hxy
    have hy : 0 ≤ y := le_trans hx hxy
    have hto_le : Real.toNNReal x ≤ Real.toNNReal y := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]
      exact hxy
    have hqle : qProb ξ P (Real.toNNReal y) ≤ qProb ξ P (Real.toNNReal x) :=
      qProb_antitone (ξ := ξ) (P := P) hto_le
    have hreal_le : (qProb ξ P (Real.toNNReal y)).toReal ≤
        (qProb ξ P (Real.toNNReal x)).toReal :=
      ENNReal.toReal_mono (hq_fin _) hqle
    have hlog := Real.log_le_log (hq_real_pos (Real.toNNReal y)) hreal_le
    unfold g
    rw [ite_eq_left hx, ite_eq_left hy]
    linarith
  have hg1_nonneg : 0 ≤ g 1 := by
    have hq1le : (qProb ξ P 1).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) (hq_le_one 1)
      simpa using h
    have hlog : Real.log (qProb ξ P 1).toReal ≤ 0 :=
      Real.log_nonpos (hq_real_pos 1).le hq1le
    unfold g
    rw [ite_eq_left zero_le_one, Real.toNNReal_one]
    linarith
  let c : ℝ≥0 := Real.toNNReal (g 1)
  have hcR : (c : ℝ) = g 1 := Real.coe_toNNReal (g 1) hg1_nonneg
  have hg_lin : ∀ t : ℝ, 0 ≤ t → g t = t * g 1 :=
    fun t ht => add_mono_eq_mul hg0 hg_add hg_mono ht
  have hq_eq : ∀ t : ℝ≥0,
      qProb ξ P t = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) := by
    intro t
    have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
    have hto : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
    have hlog : -Real.log (qProb ξ P t).toReal = g (t : ℝ) := by
      unfold g
      rw [ite_eq_left ht, hto]
    have hg := hg_lin (t : ℝ) ht
    have hexp : Real.exp (-((c : ℝ) * (t : ℝ))) = (qProb ξ P t).toReal := by
      rw [hcR]
      have harg : -(g 1 * (t : ℝ)) = -g (t : ℝ) := by
        rw [hg]; ring
      rw [harg, ← hlog]
      simp only [neg_neg]
      exact Real.exp_log (hq_real_pos t)
    rw [hexp, ENNReal.ofReal_toReal (hq_fin t)]
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) zero_le
    have hcR0 : (c : ℝ) = 0 := by rw [hc_eq]; rfl
    have hq_one : ∀ n : ℕ, qProb ξ P (n : ℝ≥0) = 1 := by
      intro n
      have h := hq_eq (n : ℝ≥0)
      rw [h, hcR0, zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    have hae_Ico : ∀ᵐ ω ∂P, ∀ n : ℕ, ξ ω (Set.Ico 0 (n : ℝ≥0)) = 0 := by
      rw [ae_all_iff]
      intro n
      have hmeas : MeasurableSet {ω | ξ ω (Set.Ico 0 (n : ℝ≥0)) = 0} := by
        have h := measurable_ξ_apply (B := Set.Ico 0 (n : ℝ≥0)) hξ measurableSet_Ico
        exact h (measurableSet_singleton 0)
      exact (mem_ae_iff_prob_eq_one hmeas).2 (hq_one n)
    have hae_atoms : ∀ᵐ ω ∂P, ∀ n : ℕ, ξ ω {(n : ℝ≥0)} = 0 := by
      rw [ae_all_iff]
      intro n
      exact ae_singleton_zero_all hξ hs hB (n : ℝ≥0)
    have hξzero : ∀ᵐ ω ∂P, ξ ω = 0 := by
      filter_upwards [hae_Ico, hae_atoms] with ω hIco hno
      have hIic : ∀ n : ℕ, ξ ω (Set.Iic (n : ℝ≥0)) = 0 := by
        intro n
        have hunion : Set.Iic (n : ℝ≥0) = Set.Ico 0 (n : ℝ≥0) ∪ {(n : ℝ≥0)} := by
          ext x
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
          constructor
          · intro hx
            rcases eq_or_lt_of_le hx with h | h
            · exact Or.inr h
            · exact Or.inl ⟨zero_le, h⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact h2.le
            · exact le_rfl
        have hdisj : Disjoint (Set.Ico 0 (n : ℝ≥0)) {(n : ℝ≥0)} := by
          rw [Set.disjoint_left]
          intro x hx hy
          exact (not_lt_of_ge hx.2.le) (hy ▸ hx.2)
        rw [hunion, measure_union hdisj (measurableSet_singleton (n : ℝ≥0)), hIco n, hno n, add_zero]
      have huniv : (Set.univ : Set ℝ≥0) = ⋃ n : ℕ, Set.Iic (n : ℝ≥0) := by
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
        exact ⟨⌈(x : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (x : ℝ)⟩
      have hmono : Monotone (fun n : ℕ => Set.Iic (n : ℝ≥0)) :=
        fun a b hab => Set.Iic_subset_Iic.2 (by exact_mod_cast hab)
      have hUniv : ξ ω Set.univ = 0 := by
        rw [huniv, hmono.measure_iUnion]
        simp [hIic]
      refine Measure.ext fun B _ => ?_
      exact le_antisymm (le_trans (measure_mono (Set.subset_univ _)) (le_of_eq hUniv)) zero_le
    exact hne hξzero
  exact ⟨c, hc_pos, hq_eq⟩

end StationaryIndepQExp

section StationaryIndepBinomial

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- For an independent family of natural-valued variables, the sum of all but the last is
independent of the last variable. -/
private theorem indepFun_sum_castSucc_last {N : ℕ} {Y : Fin (N + 1) → Ω → ℕ}
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) :
    IndepFun (fun ω => ∑ i : Fin N, Y i.castSucc ω) (Y (Fin.last N)) P := by
  let S : Set (Fin (N + 1)) := {i | i ≠ Fin.last N}
  let T : Set (Fin (N + 1)) := {Fin.last N}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hi hT
    exact hi hT
  have hset := hind.indepFun_set S T hdisj hmeas
  let φ : (S → ℕ) → ℕ := fun v =>
    ∑ i : Fin N, v ⟨i.castSucc, by simp [S, Fin.castSucc_ne_last]⟩
  let ψ : (T → ℕ) → ℕ := fun v => v ⟨Fin.last N, rfl⟩
  have hφ : Measurable φ :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := hset.comp hφ hψ
  convert hcomp using 1
  · ext ω
    simp [φ]
  · ext ω
    simp [ψ]

/-- The binomial probability formula for a finite independent family of Bernoulli variables. -/
private theorem prob_sum_bernoulli {N : ℕ} {Y : Fin N → Ω → ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hval : ∀ᵐ ω ∂P, ∀ i, Y i ω = 0 ∨ Y i ω = 1)
    (h1 : ∀ i, P {ω | Y i ω = 1} = ENNReal.ofReal p)
    (h0 : ∀ i, P {ω | Y i ω = 0} = ENNReal.ofReal (1 - p)) (k : ℕ) :
    P {ω | ∑ i, Y i ω = k} =
      ENNReal.ofReal ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
  induction N generalizing k with
  | zero =>
      rcases k with _ | k
      · have h : {ω | ∑ i : Fin 0, Y i ω = 0} = Set.univ := by
          ext ω
          simp
        rw [h, measure_univ]
        norm_num
      · have h : {ω | ∑ i : Fin 0, Y i ω = k + 1} = ∅ := by
          ext ω
          simp
        rw [h, measure_empty]
        simp
  | succ N ih =>
      let Z : Ω → ℕ := fun ω => ∑ i : Fin N, Y i.castSucc ω
      let W : Ω → ℕ := fun ω => Y (Fin.last N) ω
      have hZmeas : Measurable Z :=
        Finset.measurable_sum _ fun i _ => hmeas i.castSucc
      have hWmeas : Measurable W := hmeas (Fin.last N)
      have hZW : IndepFun Z W P := indepFun_sum_castSucc_last hmeas hind
      have hW0 : P {ω | W ω = 0} = ENNReal.ofReal (1 - p) := h0 (Fin.last N)
      have hW1 : P {ω | W ω = 1} = ENNReal.ofReal p := h1 (Fin.last N)
      have hWval : ∀ᵐ ω ∂P, W ω = 0 ∨ W ω = 1 :=
        hval.mono fun ω hω => hω (Fin.last N)
      have hsum_eq : ∀ ω, ∑ i : Fin (N + 1), Y i ω = Z ω + W ω := by
        intro ω
        simpa [Z, W] using Fin.sum_univ_castSucc (fun i => Y i ω)
      have hZ_indep : ∀ (a b : ℕ),
          P ({ω | Z ω = a} ∩ {ω | W ω = b}) =
            P {ω | Z ω = a} * P {ω | W ω = b} := by
        intro a b
        refine hZW.meas_inter ?_ ?_
        · exact ⟨{a}, measurableSet_singleton a, rfl⟩
        · exact ⟨{b}, measurableSet_singleton b, rfl⟩
      rcases k with _ | k
      · -- `k = 0`
        have hset : {ω | ∑ i : Fin (N + 1), Y i ω = 0} =
            {ω | Z ω = 0} ∩ {ω | W ω = 0} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hsum_eq]
          constructor
          · intro h
            exact Nat.add_eq_zero_iff.1 h
          · rintro ⟨hz, hw⟩
            rw [hz, hw, add_zero]
        have hih0 : P {ω | Z ω = 0} =
            ENNReal.ofReal ((N.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (N - 0)) := by
          refine ih (Y := fun i : Fin N => Y i.castSucc)
            (hmeas := fun i => hmeas i.castSucc)
            (hind := hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective N))
            (hval := hval.mono fun ω hω i => hω i.castSucc)
            (h1 := fun i => by simpa using h1 i.castSucc)
            (h0 := fun i => by simpa using h0 i.castSucc) 0
        have h1mp_nonneg : 0 ≤ 1 - p := by linarith
        rw [hset, hZ_indep 0 0, hih0, hW0]
        have hA_nonneg : 0 ≤ (N.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (N - 0) :=
          mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (pow_nonneg hp0 _))
            (pow_nonneg h1mp_nonneg _)
        rw [← ENNReal.ofReal_mul hA_nonneg]
        congr 1
        norm_num
        rw [pow_succ]
      · -- `k + 1`
        let A : Set Ω := {ω | Z ω = k + 1} ∩ {ω | W ω = 0}
        let B : Set Ω := {ω | Z ω = k} ∩ {ω | W ω = 1}
        have hset : {ω | ∑ i : Fin (N + 1), Y i ω = k + 1} =ᵐ[P] A ∪ B := by
          filter_upwards [hWval] with ω hω
          apply propext
          simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, Set.mem_inter_iff, hsum_eq]
          constructor
          · intro h
            rcases hω with hw | hw
            · left
              refine ⟨?_, hw⟩
              rw [hw, add_zero] at h
              exact h
            · right
              refine ⟨?_, hw⟩
              rw [hw] at h
              omega
          · rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
            · rw [hz, hw, add_zero]
            · rw [hz, hw]
        have hdisj : Disjoint A B := by
          rw [Set.disjoint_left]
          intro ω hA hB
          have h0w : W ω = 0 := hA.2
          have h1w : W ω = 1 := hB.2
          exact Nat.zero_ne_one (h0w.symm.trans h1w)
        have hAmeas : MeasurableSet A :=
          (hZmeas (measurableSet_singleton (k + 1))).inter (hWmeas (measurableSet_singleton 0))
        have hBmeas : MeasurableSet B :=
          (hZmeas (measurableSet_singleton k)).inter (hWmeas (measurableSet_singleton 1))
        have hprob : P {ω | ∑ i : Fin (N + 1), Y i ω = k + 1} =
            P {ω | Z ω = k + 1} * P {ω | W ω = 0} +
              P {ω | Z ω = k} * P {ω | W ω = 1} := by
          rw [measure_congr hset, measure_union hdisj hBmeas, hZ_indep k 1, hZ_indep (k + 1) 0]
        have hih1 : P {ω | Z ω = k + 1} =
            ENNReal.ofReal ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) := by
          refine ih (Y := fun i : Fin N => Y i.castSucc)
            (hmeas := fun i => hmeas i.castSucc)
            (hind := hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective N))
            (hval := hval.mono fun ω hω i => hω i.castSucc)
            (h1 := fun i => by simpa using h1 i.castSucc)
            (h0 := fun i => by simpa using h0 i.castSucc) (k + 1)
        have hihk : P {ω | Z ω = k} =
            ENNReal.ofReal ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
          refine ih (Y := fun i : Fin N => Y i.castSucc)
            (hmeas := fun i => hmeas i.castSucc)
            (hind := hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective N))
            (hval := hval.mono fun ω hω i => hω i.castSucc)
            (h1 := fun i => by simpa using h1 i.castSucc)
            (h0 := fun i => by simpa using h0 i.castSucc) k
        rw [hprob, hW0, hW1, hih1, hihk]
        have h1mp_nonneg : 0 ≤ 1 - p := by linarith
        have hA_nonneg : 0 ≤ (N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) :=
          mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (pow_nonneg hp0 _))
            (pow_nonneg h1mp_nonneg _)
        have hB_nonneg : 0 ≤ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) :=
          mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (pow_nonneg hp0 _))
            (pow_nonneg h1mp_nonneg _)
        rw [← ENNReal.ofReal_mul hA_nonneg, ← ENNReal.ofReal_mul hB_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg hA_nonneg h1mp_nonneg) (mul_nonneg hB_nonneg hp0)]
        congr 1
        by_cases hkN : k + 1 ≤ N
        · have hsub1 : N - (k + 1) + 1 = N - k := by omega
          have hsub2 : N + 1 - (k + 1) = N - k := by omega
          have hpow1 : (1 - p) ^ (N - (k + 1)) * (1 - p) = (1 - p) ^ (N - k) := by
            rw [← pow_succ, hsub1]
          have hpow2 : p ^ k * (1 - p) ^ (N - k) * p = p ^ (k + 1) * (1 - p) ^ (N - k) := by
            rw [pow_succ]
            ring
          rw [Nat.choose_succ_succ, Nat.cast_add, hsub2]
          have hAeq : ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) * (1 - p)
              = (N.choose (k + 1) : ℝ) * (p ^ (k + 1) * (1 - p) ^ (N - k)) := by
            calc ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1))) * (1 - p)
                = (N.choose (k + 1) : ℝ) * p ^ (k + 1) *
                    ((1 - p) ^ (N - (k + 1)) * (1 - p)) := by ring
              _ = (N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - k) := by rw [hpow1]
              _ = (N.choose (k + 1) : ℝ) * (p ^ (k + 1) * (1 - p) ^ (N - k)) := by ring
          have hBeq : ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * p
              = (N.choose k : ℝ) * (p ^ (k + 1) * (1 - p) ^ (N - k)) := by
            calc ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * p
                = (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k) * p) := by ring
              _ = (N.choose k : ℝ) * (p ^ (k + 1) * (1 - p) ^ (N - k)) := by rw [hpow2]
          rw [hAeq, hBeq]
          ring
        · by_cases hkeq : k = N
          · rw [hkeq]
            have hch0 : (N.choose (N + 1) : ℝ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)
            rw [hch0]
            simp
            rw [pow_succ]
          · have hgt : N < k := by omega
            have hch1 : (N.choose (k + 1) : ℝ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
            have hch2 : (N.choose k : ℝ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt hgt
            have hch3 : ((N + 1).choose (k + 1) : ℝ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
            rw [hch1, hch2, hch3]
            ring

end StationaryIndepBinomial

/-- The Poisson limit of the binomial probabilities, in `ℝ≥0∞`. -/
private theorem tendsto_binomial_poisson_ofReal {p : ℕ → ℝ} {r : ℝ}
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n.choose k : ℝ) * p n ^ k * (1 - p n) ^ (n - k)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial))) :=
  ENNReal.tendsto_ofReal (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hlim)

section StationaryIndepToPoisson

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0}

/-- The number of occupied subintervals in the uniform partition of `[0, t)` into `N` pieces. -/
private noncomputable def occupiedIntervals (η : Measure ℝ≥0) (t : ℝ≥0) (N : ℕ) : ℕ :=
  ∑ k : Fin N,
    if η (Set.Ico (((k : ℕ) : ℝ≥0) * (t / (N : ℝ≥0)))
        ((((k : ℕ) : ℝ≥0) + 1) * (t / (N : ℝ≥0)))) = 0
    then 0 else 1

omit [IsProbabilityMeasure P] in
/-- The number of occupied subintervals can only decrease the total mass. -/
private theorem occupiedIntervals_cast_le_Ico {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    (t : ℝ≥0) (N : ℕ) :
    (occupiedIntervals η t N : ℝ≥0∞) ≤ η (Set.Ico 0 t) := by
  classical
  by_cases hN : N = 0
  · subst hN
    simp [occupiedIntervals]
  have hNpos : 0 < (N : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let step : ℝ≥0 := t / (N : ℝ≥0)
  let I : Fin N → Set ℝ≥0 := fun k =>
    Set.Ico (((k : ℕ) : ℝ≥0) * step) ((((k : ℕ) : ℝ≥0) + 1) * step)
  have hNstep : (N : ℝ≥0) * step = t := by
    dsimp [step]
    exact mul_div_cancel₀ t (by exact_mod_cast hN)
  have hI_sub : ∀ k : Fin N, I k ⊆ Set.Ico 0 t := by
    intro k x hx
    have hlast : ((((k : ℕ) : ℝ≥0) + 1) * step) ≤ (N : ℝ≥0) * step := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    exact ⟨(zero_le : (0 : ℝ≥0) ≤ x), lt_of_lt_of_le hx.2 (hlast.trans_eq hNstep)⟩
  have hterm : ∀ k : Fin N,
      (if η (I k) = 0 then (0 : ℝ≥0∞) else 1) ≤ η (I k) := by
    intro k
    obtain ⟨n, hn⟩ := hη.1 (I k) measurableSet_Ico
      ((isBounded_Ico_nnreal t).subset (hI_sub k))
    by_cases h0 : η (I k) = 0
    · simp [h0]
    · have hn0 : n ≠ 0 := by
        intro h
        apply h0
        rw [hn, h]
        simp
      have h1 : (1 : ℝ≥0∞) ≤ η (I k) := by
        rw [hn]
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      simp [h0, h1]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) I := by
    intro i _ j _ hij
    change Disjoint (I i) (I j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((((i : ℕ) : ℝ≥0) + 1) * step) ≤ ((j : ℕ) : ℝ≥0) * step := by
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (not_lt_of_ge hxj.1) (lt_of_lt_of_le hxi.2 hle)
    · have hle : ((((j : ℕ) : ℝ≥0) + 1) * step) ≤ ((i : ℕ) : ℝ≥0) * step := by
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact (not_lt_of_ge hxi.1) (lt_of_lt_of_le hxj.2 hle)
  have hsub : (⋃ k : Fin N, I k) ⊆ Set.Ico 0 t :=
    Set.iUnion_subset hI_sub
  have hunion : η (⋃ k : Fin N, I k) = ∑ k : Fin N, η (I k) := by
    have h := measure_biUnion_finset (μ := η) hdisj (f := I)
      (fun k _ => measurableSet_Ico)
    simpa using h
  calc (occupiedIntervals η t N : ℝ≥0∞)
      = ∑ k : Fin N, (if η (I k) = 0 then (0 : ℝ≥0∞) else 1) := by
        simp [occupiedIntervals, I, step]
    _ ≤ ∑ k : Fin N, η (I k) := Finset.sum_le_sum (fun k _ => hterm k)
    _ = η (⋃ k : Fin N, I k) := hunion.symm
    _ ≤ η (Set.Ico 0 t) := measure_mono hsub

/-- The `k`-th positive point time, with `⊤` replaced by `0`. -/
private noncomputable def pointVal (η : Measure ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (pointTime η (k + 1)).untopD 0

omit [IsProbabilityMeasure P] in
/-- When finite, a point time is the coercion of `pointVal`. -/
private theorem pointTime_eq_coe_pointVal {η : Measure ℝ≥0} {k : ℕ}
    (hk : pointTime η (k + 1) ≠ ⊤) :
    pointTime η (k + 1) = (pointVal η k : WithTop ℝ≥0) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hk
  rw [pointVal, ← hs, WithTop.untopD_coe]

omit [IsProbabilityMeasure P] in
/-- A lower point time is finite if a higher one is. -/
private theorem pointTime_ne_top_of_le {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    {n k : ℕ} (hk : pointTime η k ≠ ⊤) (hnk : n ≤ k) : pointTime η n ≠ ⊤ := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hk
  have hcount : k ≤ pointCount η s := by
    have hle : pointTime η k ≤ (s : WithTop ℝ≥0) := by rw [hs]
    exact (pointTime_le_iff_of_simple hη k s).1 hle
  have hle' : pointTime η n ≤ (s : WithTop ℝ≥0) :=
    (pointTime_le_iff_of_simple hη n s).2 (hnk.trans hcount)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle'

omit [IsProbabilityMeasure P] in
/-- The positive point times are strictly increasing while finite. -/
private theorem pointVal_strictMono_of_finite {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    {i j : ℕ} (hj : pointTime η (j + 1) ≠ ⊤) (hij : i < j) :
    pointVal η i < pointVal η j := by
  have hadj : ∀ k, pointTime η (k + 2) ≠ ⊤ → pointVal η k < pointVal η (k + 1) := by
    intro k hk
    have h1 : pointTime η (k + 1) ≠ ⊤ := pointTime_ne_top_of_le hη hk (by omega)
    have hstrict := (pointTime_spec hη).2 (k + 1) (by omega) h1
    rw [pointTime_eq_coe_pointVal h1, pointTime_eq_coe_pointVal hk] at hstrict
    exact WithTop.coe_lt_coe.1 hstrict
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | heq
    · have hj' : pointTime η (j + 1) ≠ ⊤ := pointTime_ne_top_of_le hη hj (by omega)
      have hj2 : pointTime η (j + 2) ≠ ⊤ := hj
      exact (ih hj' hlt).trans (hadj j hj2)
    · subst heq
      exact hadj i hj

omit [IsProbabilityMeasure P] in
/-- The mass of `[0, t)` is the number of positive point times strictly below `t`. -/
private theorem measure_Ico_eq_card_pointVal_lt {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    (t : ℝ≥0) :
    η (Set.Ico 0 t) =
      ((Finset.filter (fun k => pointVal η k < t) (Finset.range (pointCount η t))).card : ℝ≥0∞) := by
  classical
  let M := pointCount η t
  have hneq : ∀ k < M, pointTime η (k + 1) ≠ ⊤ := by
    intro k hk
    have hle : pointTime η (k + 1) ≤ (t : WithTop ℝ≥0) :=
      (pointTime_le_iff_of_simple hη (k + 1) t).2 (by omega)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let f : ℕ → ℝ≥0∞ := fun n =>
    Set.indicator {n : ℕ | pointTime η (n + 1) ≠ ⊤}
      (fun m => Measure.dirac (pointVal η m) (Set.Ico 0 t)) n
  have hsum : η (Set.Ico 0 t) = ∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
      Measure.dirac (pointVal η n.1) (Set.Ico 0 t) := by
    have hηsum : η = Measure.sum (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
        Measure.dirac (pointVal η n.1)) := (pointTime_spec hη).1
    calc η (Set.Ico 0 t)
        = (Measure.sum (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
            Measure.dirac (pointVal η n.1))) (Set.Ico 0 t) :=
          congrArg (fun μ => μ (Set.Ico 0 t)) hηsum
      _ = ∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
            Measure.dirac (pointVal η n.1) (Set.Ico 0 t) :=
          Measure.sum_apply (s := Set.Ico 0 t)
            (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
              Measure.dirac (pointVal η n.1)) measurableSet_Ico
  have htsum_nat : (∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
      Measure.dirac (pointVal η n.1) (Set.Ico 0 t)) = ∑' n : ℕ, f n := by
    dsimp [f]
    exact tsum_subtype (s := {n : ℕ | pointTime η (n + 1) ≠ ⊤})
      (f := fun m => Measure.dirac (pointVal η m) (Set.Ico 0 t))
  have hzero : ∀ n : ℕ, M ≤ n → f n = 0 := by
    intro n hn
    dsimp [f]
    by_cases hfin : pointTime η (n + 1) ≠ ⊤
    · have hnot : ¬ pointTime η (n + 1) ≤ (t : WithTop ℝ≥0) := by
        rw [pointTime_le_iff_of_simple hη]
        omega
      have hlt : (t : WithTop ℝ≥0) < pointTime η (n + 1) := lt_of_not_ge hnot
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
      have hts : t < s := by
        rw [← hs] at hlt
        exact WithTop.coe_lt_coe.1 hlt
      have hpv : pointVal η n = s := by
        rw [pointVal, ← hs, WithTop.untopD_coe]
      have hmem : n ∈ {n : ℕ | pointTime η (n + 1) ≠ ⊤} := hfin
      rw [Set.indicator_of_mem hmem, hpv, Measure.dirac_apply' _ measurableSet_Ico]
      have hsnot : s ∉ Set.Ico 0 t := fun h => (not_lt_of_ge h.2.le) hts
      simp [Set.indicator_of_notMem hsnot]
    · have hnotmem : n ∉ {n : ℕ | pointTime η (n + 1) ≠ ⊤} := hfin
      rw [Set.indicator_of_notMem hnotmem]
  have htsum_fin : (∑' n : ℕ, f n) = ∑ n ∈ Finset.range M, f n := by
    refine tsum_eq_sum (s := Finset.range M) ?_
    intro n hn
    exact hzero n (by simp only [Finset.mem_range, not_lt] at hn; exact hn)
  have hsum_fin : ∑ n ∈ Finset.range M, f n =
      ∑ n ∈ Finset.range M, (if pointVal η n < t then (1 : ℝ≥0∞) else 0) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnM : n < M := Finset.mem_range.1 hn
    have hfin : pointTime η (n + 1) ≠ ⊤ := hneq n hnM
    dsimp [f]
    rw [Set.indicator_of_mem (show n ∈ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from hfin),
      Measure.dirac_apply' _ measurableSet_Ico]
    change Set.indicator (Set.Ico 0 t) 1 (pointVal η n) = _
    by_cases hlt : pointVal η n < t
    · have hmem : pointVal η n ∈ Set.Ico 0 t := ⟨(zero_le : (0 : ℝ≥0) ≤ pointVal η n), hlt⟩
      simp [hlt]
    · have hnotmem : pointVal η n ∉ Set.Ico 0 t := fun h => hlt h.2
      simp [hlt]
  have hgsum : ∑ n ∈ Finset.range M,
      (if pointVal η n < t then (1 : ℝ≥0∞) else 0) =
      ((Finset.filter (fun k => pointVal η k < t) (Finset.range M)).card : ℝ≥0∞) := by
    rw [Finset.sum_boole]
  calc η (Set.Ico 0 t) = ∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
        Measure.dirac (pointVal η n.1) (Set.Ico 0 t) := hsum
    _ = ∑' n : ℕ, f n := htsum_nat
    _ = ∑ n ∈ Finset.range M, f n := htsum_fin
    _ = ∑ n ∈ Finset.range M, (if pointVal η n < t then (1 : ℝ≥0∞) else 0) := hsum_fin
    _ = ((Finset.filter (fun k => pointVal η k < t) (Finset.range (pointCount η t))).card : ℝ≥0∞) := hgsum

/-- A finite positive point time carries unit mass. -/
private theorem measure_singleton_pointVal {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) {k : ℕ}
    (hk : pointTime η (k + 1) ≠ ⊤) :
    η {pointVal η k} = 1 := by
  classical
  have hsum : η = Measure.sum (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
      Measure.dirac (pointVal η n.1)) := (pointTime_spec hη).1
  let g : ℕ → ℝ≥0∞ := fun n =>
    Set.indicator {n : ℕ | pointTime η (n + 1) ≠ ⊤}
      (fun m => Measure.dirac (pointVal η m) {pointVal η k}) n
  have h1 : η {pointVal η k} = ∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
      Measure.dirac (pointVal η n.1) {pointVal η k} := by
    calc η {pointVal η k}
        = (Measure.sum (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
            Measure.dirac (pointVal η n.1))) {pointVal η k} :=
          congrArg (fun μ : Measure ℝ≥0 => μ {pointVal η k}) hsum
      _ = ∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
            Measure.dirac (pointVal η n.1) {pointVal η k} :=
          Measure.sum_apply (s := {pointVal η k})
            (fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
              Measure.dirac (pointVal η n.1)) (measurableSet_singleton _)
  have h2 : (∑' n : {n : ℕ // pointTime η (n + 1) ≠ ⊤},
      Measure.dirac (pointVal η n.1) {pointVal η k}) = ∑' n : ℕ, g n := by
    dsimp [g]
    exact tsum_subtype (s := {n : ℕ | pointTime η (n + 1) ≠ ⊤})
      (f := fun m => Measure.dirac (pointVal η m) {pointVal η k})
  have hg_zero : ∀ n : ℕ, n ≠ k → g n = 0 := by
    intro n hnk
    dsimp [g]
    by_cases hfin : pointTime η (n + 1) ≠ ⊤
    · have hne_val : pointVal η n ≠ pointVal η k := by
        rcases lt_or_gt_of_ne hnk with hlt | hgt
        · exact ne_of_lt (pointVal_strictMono_of_finite hη hk hlt)
        · exact ne_of_gt (pointVal_strictMono_of_finite hη hfin hgt)
      rw [Set.indicator_of_mem (show n ∈ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from hfin),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [hne_val]
    · rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from hfin)]
  have h3 : (∑' n : ℕ, g n) = g k := tsum_eq_single k hg_zero
  have h4 : g k = 1 := by
    dsimp [g]
    rw [Set.indicator_of_mem (show k ∈ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from hk),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [h1, h2, h3, h4]

omit [IsProbabilityMeasure P] in
/-- A finite set of real numbers has a positive lower bound on its positive pairwise gaps. -/
private theorem exists_pos_lt_sub_of_finset (A : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → δ < y - x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δs, hδspos, hδs⟩ := ih
    by_cases hs : s.Nonempty
    · let B : Finset ℝ := s.image (fun x => |a - x|)
      have hB : B.Nonempty := hs.image _
      obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (fun x => x) hB
      have hbpos : 0 < b := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        have hne : a ≠ x := fun h => ha (h ▸ hx)
        exact abs_pos.2 (sub_ne_zero.2 hne)
      let δ := min δs b / 2
      have hδpos : 0 < δ := div_pos (lt_min hδspos hbpos) two_pos
      have hδ_b : δ < b := by
        have hb_le : min δs b ≤ b := min_le_right _ _
        dsimp [δ]
        linarith
      have hδ_s : δ < δs := by
        have hs_le : min δs b ≤ δs := min_le_left _ _
        dsimp [δ]
        linarith
      refine ⟨δ, hδpos, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hxa | hxs
      · rcases Finset.mem_insert.1 hy with hya | hys
        · rw [hxa, hya] at hxy
          exact (lt_irrefl a hxy).elim
        · have hb_le : b ≤ |a - y| := hmin (|a - y|) (Finset.mem_image.2 ⟨y, hys, rfl⟩)
          have hxy' : a < y := by rwa [hxa] at hxy
          have heq : |a - y| = y - a := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxy'.le)]
            ring
          rw [hxa]
          linarith
      · rcases Finset.mem_insert.1 hy with hya | hys
        · have hb_le : b ≤ |a - x| := hmin (|a - x|) (Finset.mem_image.2 ⟨x, hxs, rfl⟩)
          have hxy' : x < a := by rwa [hya] at hxy
          have heq : |a - x| = a - x := abs_of_pos (sub_pos.mpr hxy')
          rw [hya]
          linarith
        · exact hδ_s.trans (hδs x hxs y hys hxy)
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      subst hs_empty
      refine ⟨1, one_pos, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
      rw [hx, hy] at hxy
      exact (lt_irrefl a hxy).elim

omit [IsProbabilityMeasure P] in
/-- For a simple point measure, the number of occupied subintervals of a fine uniform
partition equals the mass of `[0, t)` eventually. -/
private theorem exists_forall_Ico_le_occupiedIntervals {η : Measure ℝ≥0}
    (hη : η.IsSimplePointMeasure) (t : ℝ≥0) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (η (Set.Ico 0 t)).toNNReal ≤ occupiedIntervals η t N := by
  classical
  let M := pointCount η t
  let S := Finset.filter (fun k => pointVal η k < t) (Finset.range M)
  have hcard : (η (Set.Ico 0 t)).toNNReal = (S.card : ℝ≥0) := by
    dsimp [S, M]
    rw [measure_Ico_eq_card_pointVal_lt hη t, ENNReal.toNNReal_natCast]
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨1, fun N _ => ?_⟩
    have hS0 : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 ?_
      intro k hk
      have hlt : pointVal η k < 0 := (Finset.mem_filter.1 hk).2
      exact (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ pointVal η k)) hlt
    rw [hcard, hS0]
    simp
  have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
  let A : Finset ℝ := S.image (fun k => (pointVal η k : ℝ))
  obtain ⟨δ, hδpos, hδgap⟩ := exists_pos_lt_sub_of_finset A
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / δ)
  have hfrac_pos : 0 < (t : ℝ) / δ := div_pos htR hδpos
  have hN0R : (0 : ℝ) < (N0 : ℝ) := lt_trans hfrac_pos hN0
  have hN0pos : 0 < N0 := by exact_mod_cast hN0R
  refine ⟨N0, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le hN0pos hN
  let step : ℝ≥0 := t / (N : ℝ≥0)
  have hstep_pos : 0 < step := by
    dsimp [step]
    exact div_pos htpos (by exact_mod_cast hNpos)
  have hstepR : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
  have hstep_lt : (step : ℝ) < δ := by
    dsimp [step]
    have hN0_mul : (t : ℝ) < (N0 : ℝ) * δ := (div_lt_iff₀ hδpos).1 hN0
    have hN0_div : (t : ℝ) / (N0 : ℝ) < δ :=
      (div_lt_iff₀ hN0R).2 (by linarith)
    calc (t : ℝ) / ((N : ℝ≥0) : ℝ) ≤ (t : ℝ) / (N0 : ℝ) :=
          div_le_div_of_nonneg_left htR.le hN0R (by exact_mod_cast hN)
      _ < δ := hN0_div
  have hNstep : (N : ℝ≥0) * step = t := by
    dsimp [step]
    exact mul_div_cancel₀ t (by exact_mod_cast (ne_of_gt hNpos))
  have hNstepR : (N : ℝ) * (step : ℝ) = (t : ℝ) := by
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) hNstep
    simpa [NNReal.coe_mul, NNReal.coe_natCast] using this
  have hfin : ∀ k < M, pointTime η (k + 1) ≠ ⊤ := by
    intro k hk
    have hle : pointTime η (k + 1) ≤ (t : WithTop ℝ≥0) :=
      (pointTime_le_iff_of_simple hη (k + 1) t).2 (by omega)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let φ : ℕ → Fin N := fun k =>
    if hk : k ∈ S then
      ⟨⌊(pointVal η k : ℝ) / (step : ℝ)⌋₊, by
        have hxlt : (pointVal η k : ℝ) < (t : ℝ) := by
          exact_mod_cast (Finset.mem_filter.1 hk).2
        have hq_lt : (pointVal η k : ℝ) / (step : ℝ) < (N : ℝ) := by
          rw [div_lt_iff₀ hstepR]
          calc (pointVal η k : ℝ) < (t : ℝ) := hxlt
            _ = (N : ℝ) * (step : ℝ) := hNstepR.symm
        have hq_nonneg : 0 ≤ (pointVal η k : ℝ) / (step : ℝ) :=
          div_nonneg (by positivity) hstepR.le
        exact (Nat.floor_lt hq_nonneg).2 hq_lt⟩
    else ⟨0, hNpos⟩
  have hφ_val : ∀ k ∈ S, (φ k : ℕ) = ⌊(pointVal η k : ℝ) / (step : ℝ)⌋₊ := by
    intro k hk
    dsimp [φ]
    rw [dite_eq_left hk]
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro i hi j hj hφij
    by_contra hij
    have hiM : i < M := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hjM : j < M := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hfloors : ⌊(pointVal η i : ℝ) / (step : ℝ)⌋₊ =
        ⌊(pointVal η j : ℝ) / (step : ℝ)⌋₊ := by
      have hval : (φ i : ℕ) = (φ j : ℕ) := congrArg Fin.val hφij
      rwa [hφ_val i hi, hφ_val j hj] at hval
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hxlt : (pointVal η i : ℝ) < (pointVal η j : ℝ) := by
        exact_mod_cast pointVal_strictMono_of_finite hη (hfin j hjM) hlt
      have hδ_in : δ < (pointVal η j : ℝ) - (pointVal η i : ℝ) :=
        hδgap _ (Finset.mem_image.2 ⟨i, hi, rfl⟩) _
          (Finset.mem_image.2 ⟨j, hj, rfl⟩) hxlt
      let m := ⌊(pointVal η i : ℝ) / (step : ℝ)⌋₊
      have hfloor_j : ⌊(pointVal η j : ℝ) / (step : ℝ)⌋₊ = m := hfloors.symm
      have hxi_le : (m : ℝ) * (step : ℝ) ≤ (pointVal η i : ℝ) := by
        have hq_nonneg : 0 ≤ (pointVal η i : ℝ) / (step : ℝ) :=
          div_nonneg (by positivity) hstepR.le
        have hle := Nat.floor_le hq_nonneg
        dsimp [m]
        exact (le_div_iff₀ hstepR).1 hle
      have hj_lt : (pointVal η j : ℝ) < ((m : ℝ) + 1) * (step : ℝ) := by
        have hltq := Nat.lt_floor_add_one ((pointVal η j : ℝ) / (step : ℝ))
        rw [hfloor_j] at hltq
        rw [div_lt_iff₀ hstepR] at hltq
        linarith
      have hgap_lt : (pointVal η j : ℝ) - (pointVal η i : ℝ) < (step : ℝ) := by
        linarith
      linarith [hstep_lt, hδ_in, hgap_lt]
    · have hxlt : (pointVal η j : ℝ) < (pointVal η i : ℝ) := by
        exact_mod_cast pointVal_strictMono_of_finite hη (hfin i hiM) hgt
      have hδ_in : δ < (pointVal η i : ℝ) - (pointVal η j : ℝ) :=
        hδgap _ (Finset.mem_image.2 ⟨j, hj, rfl⟩) _
          (Finset.mem_image.2 ⟨i, hi, rfl⟩) hxlt
      let m := ⌊(pointVal η j : ℝ) / (step : ℝ)⌋₊
      have hfloor_i : ⌊(pointVal η i : ℝ) / (step : ℝ)⌋₊ = m := hfloors
      have hxj_le : (m : ℝ) * (step : ℝ) ≤ (pointVal η j : ℝ) := by
        have hq_nonneg : 0 ≤ (pointVal η j : ℝ) / (step : ℝ) :=
          div_nonneg (by positivity) hstepR.le
        have hle := Nat.floor_le hq_nonneg
        dsimp [m]
        exact (le_div_iff₀ hstepR).1 hle
      have hi_lt : (pointVal η i : ℝ) < ((m : ℝ) + 1) * (step : ℝ) := by
        have hltq := Nat.lt_floor_add_one ((pointVal η i : ℝ) / (step : ℝ))
        rw [hfloor_i] at hltq
        rw [div_lt_iff₀ hstepR] at hltq
        linarith
      have hgap_lt : (pointVal η i : ℝ) - (pointVal η j : ℝ) < (step : ℝ) := by
        linarith
      linarith [hstep_lt, hδ_in, hgap_lt]
  have hImg_card : (S.image φ).card = S.card := Finset.card_image_of_injOn hφ_inj
  let I : Fin N → Set ℝ≥0 := fun k =>
    Set.Ico (((k : ℕ) : ℝ≥0) * step) ((((k : ℕ) : ℝ≥0) + 1) * step)
  have hterm_one : ∀ j ∈ S.image φ,
      (if η (I j) = 0 then (0 : ℕ) else 1) = 1 := by
    intro j hj
    obtain ⟨k, hkS, hkφ⟩ := Finset.mem_image.1 hj
    have hkM : k < M := Finset.mem_range.1 (Finset.mem_filter.1 hkS).1
    have hfl : ⌊(pointVal η k : ℝ) / (step : ℝ)⌋₊ = (j : ℕ) := by
      have hval : (φ k : ℕ) = (j : ℕ) := congrArg Fin.val hkφ
      rwa [hφ_val k hkS] at hval
    have hmem : pointVal η k ∈ I j := by
      have hq_nonneg : 0 ≤ (pointVal η k : ℝ) / (step : ℝ) :=
        div_nonneg (by positivity) hstepR.le
      have hle_real : (j : ℝ) * (step : ℝ) ≤ (pointVal η k : ℝ) :=
        (le_div_iff₀ hstepR).1 (by simpa [hfl] using Nat.floor_le hq_nonneg)
      have hlt_real : (pointVal η k : ℝ) < ((j : ℝ) + 1) * (step : ℝ) :=
        (div_lt_iff₀ hstepR).1 (by
          have hltq := Nat.lt_floor_add_one ((pointVal η k : ℝ) / (step : ℝ))
          rwa [hfl] at hltq)
      constructor
      · rw [← NNReal.coe_le_coe]
        simpa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] using hle_real
      · rw [← NNReal.coe_lt_coe]
        simpa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] using hlt_real
    have hnonzero : η (I j) ≠ 0 := by
      intro hzero
      have hle : η {pointVal η k} ≤ η (I j) :=
        measure_mono (Set.singleton_subset_iff.2 hmem)
      rw [measure_singleton_pointVal hη (hfin k hkM), hzero] at hle
      exact one_ne_zero (le_antisymm hle zero_le)
    simp [hnonzero]
  have hsum_nat : occupiedIntervals η t N =
      ∑ j : Fin N, (if η (I j) = 0 then (0 : ℕ) else 1) := by
    simp [occupiedIntervals, I, step]
  have hle_occ : S.card ≤ occupiedIntervals η t N := by
    calc S.card = (S.image φ).card := hImg_card.symm
      _ = ∑ j ∈ S.image φ, 1 := by simp
      _ = ∑ j ∈ S.image φ, (if η (I j) = 0 then (0 : ℕ) else 1) := by
          refine Finset.sum_congr rfl (fun j hj => (hterm_one j hj).symm)
      _ ≤ ∑ j : Fin N, (if η (I j) = 0 then (0 : ℕ) else 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      _ = occupiedIntervals η t N := hsum_nat.symm
  rw [hcard]
  exact_mod_cast hle_occ

omit [IsProbabilityMeasure P] in
/-- `(1 - exp (-x)) / x` tends to `1` at `0`. -/
private theorem tendsto_one_sub_exp_neg_div_zero :
    Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hneg_nhds : Tendsto (fun x : ℝ => -x) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc0 : Tendsto (fun x : ℝ => -x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      exact hc0.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      change -x ≠ 0
      exact neg_ne_zero.mpr (by simpa using hx)
  have hcomp : Tendsto ((fun t : ℝ => t⁻¹ • (Real.exp (0 + t) - Real.exp 0)) ∘ fun x => -x)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using h.comp hneg_nhds
  refine hcomp.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := by simpa using hx
  simp only [Function.comp_apply, zero_add, Real.exp_zero, smul_eq_mul]
  field_simp [hxne]
  ring

/-- The Bernoulli parameter of the `N`-th uniform partition of `[0, t)`. -/
private noncomputable def bernoulliParam (c t : ℝ≥0) (N : ℕ) : ℝ :=
  1 - Real.exp (-((c : ℝ) * (t : ℝ) / (N : ℝ)))

omit [IsProbabilityMeasure P] in
/-- The Bernoulli parameter satisfies `N p_N → c t`. -/
private theorem tendsto_nat_mul_bernoulliParam (c t : ℝ≥0) :
    Tendsto (fun N : ℕ => (N : ℝ) * bernoulliParam c t N) atTop (𝓝 ((c : ℝ) * (t : ℝ))) := by
  let R : ℝ := (c : ℝ) * (t : ℝ)
  have hRnonneg : 0 ≤ R := mul_nonneg (by positivity) (by positivity)
  by_cases hR0 : R = 0
  · have hp : ∀ N : ℕ, bernoulliParam c t N = 0 := by
      intro N
      dsimp [bernoulliParam]
      change 1 - Real.exp (-(R / (N : ℝ))) = 0
      rw [hR0]
      simp
    have hzero : Tendsto (fun N : ℕ => (N : ℝ) * bernoulliParam c t N) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hp]
      simp
    simpa [R, hR0] using hzero
  have hRpos : 0 < R := lt_of_le_of_ne hRnonneg (Ne.symm hR0)
  have hx_tend : Tendsto (fun N : ℕ => R / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat R
  have hx_ne : ∀ᶠ N : ℕ in atTop, R / (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact div_ne_zero hRpos.ne' hNpos.ne'
  have hx_within : Tendsto (fun N : ℕ => R / (N : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend hx_ne
  have hq := tendsto_one_sub_exp_neg_div_zero.comp hx_within
  have hqR : Tendsto (fun N : ℕ => R * ((1 - Real.exp (-(R / (N : ℝ)))) / (R / (N : ℝ))))
      atTop (𝓝 ((c : ℝ) * (t : ℝ))) := by
    simpa [R, mul_one] using hq.const_mul R
  refine hqR.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hRNne : R / (N : ℝ) ≠ 0 := div_ne_zero hRpos.ne' hNpos
  dsimp [bernoulliParam]
  change R * ((1 - Real.exp (-(R / (N : ℝ)))) / (R / (N : ℝ))) =
    (N : ℝ) * (1 - Real.exp (-(R / (N : ℝ))))
  field_simp [hRNne]

omit [IsProbabilityMeasure P] in
private theorem bernoulliParam_nonneg (c t : ℝ≥0) (N : ℕ) : 0 ≤ bernoulliParam c t N := by
  dsimp [bernoulliParam]
  have hR : 0 ≤ (c : ℝ) * (t : ℝ) / (N : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)
  have hexp_le : Real.exp (-((c : ℝ) * (t : ℝ) / (N : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR)
  linarith

omit [IsProbabilityMeasure P] in
private theorem bernoulliParam_le_one (c t : ℝ≥0) (N : ℕ) : bernoulliParam c t N ≤ 1 := by
  dsimp [bernoulliParam]
  have hpos : 0 < Real.exp (-((c : ℝ) * (t : ℝ) / (N : ℝ))) := Real.exp_pos _
  linarith

omit [IsProbabilityMeasure P] in
/-- For a simple point measure, the number of occupied subintervals eventually equals
the mass of `[0, t)`. -/
private theorem eventually_occupiedIntervals_eq_of_simple {η : Measure ℝ≥0}
    (hη : η.IsSimplePointMeasure) (t : ℝ≥0) :
    ∃ N0 : ℕ, ∀ N ≥ N0, (occupiedIntervals η t N : ℝ≥0∞) = η (Set.Ico 0 t) := by
  obtain ⟨N0, hN0⟩ := exists_forall_Ico_le_occupiedIntervals hη t
  refine ⟨N0, fun N hN => ?_⟩
  have hfin : η (Set.Ico 0 t) ≠ ∞ := isSimplePointMeasure_Ico_ne_top hη t
  have hle1 : (occupiedIntervals η t N : ℝ≥0∞) ≤ η (Set.Ico 0 t) :=
    occupiedIntervals_cast_le_Ico hη t N
  have hle2 : η (Set.Ico 0 t) ≤ (occupiedIntervals η t N : ℝ≥0∞) := by
    have h := ENNReal.coe_toNNReal hfin
    rw [← h]
    exact_mod_cast hN0 N hN
  exact le_antisymm hle1 hle2

omit [IsProbabilityMeasure P] in
/-- The number of occupied subintervals is measurable. -/
private theorem measurable_occupiedIntervals (hξ : Measurable ξ) (t : ℝ≥0) (N : ℕ) :
    Measurable (fun ω => occupiedIntervals (ξ ω) t N) := by
  classical
  unfold occupiedIntervals
  refine Finset.measurable_sum _ (fun k _ => ?_)
  have hm : Measurable (fun ω => ξ ω (Set.Ico (((k : ℕ) : ℝ≥0) * (t / (N : ℝ≥0)))
      ((((k : ℕ) : ℝ≥0) + 1) * (t / (N : ℝ≥0))))) :=
    measurable_ξ_apply (B := _) hξ measurableSet_Ico
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const measurable_const

/-- The number of occupied subintervals in a uniform partition has a binomial law under
stationary independent increments. -/
private theorem hasLaw_occupiedIntervals (hξ : Measurable ξ)
    (hB : HasStationaryIndepMasses ξ P) (c : ℝ≥0)
    (hq : ∀ t : ℝ≥0, qProb ξ P t = ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))))
    (t : ℝ≥0) (N : ℕ) (k : ℕ) :
    P {ω | occupiedIntervals (ξ ω) t N = k} =
      ENNReal.ofReal ((N.choose k : ℝ) * (bernoulliParam c t N) ^ k *
        (1 - bernoulliParam c t N) ^ (N - k)) := by
  classical
  let step : ℝ≥0 := t / (N : ℝ≥0)
  let Z : Fin N → Ω → ℝ≥0∞ := fun i ω =>
    ξ ω (Set.Ico (((i : ℕ) : ℝ≥0) * step) ((((i : ℕ) : ℝ≥0) + 1) * step))
  let Y : Fin N → Ω → ℕ := fun i ω => if Z i ω = 0 then 0 else 1
  have hstep_mul : (c : ℝ) * (step : ℝ) = (c : ℝ) * (t : ℝ) / (N : ℝ) := by
    dsimp [step]
    push_cast
    ring
  have hp_exp : 1 - bernoulliParam c t N = Real.exp (-((c : ℝ) * (step : ℝ))) := by
    rw [bernoulliParam, hstep_mul]
    ring
  have hZ_meas : ∀ i, Measurable (Z i) := fun i =>
    measurable_ξ_apply (B := _) hξ measurableSet_Ico
  have hY_meas : ∀ i, Measurable (Y i) := by
    intro i
    dsimp [Y]
    exact Measurable.ite (hZ_meas i (measurableSet_singleton 0))
      measurable_const measurable_const
  have hZ0 : ∀ i : Fin N, P {ω | Z i ω = 0} =
      ENNReal.ofReal (Real.exp (-((c : ℝ) * (step : ℝ)))) := by
    intro i
    have hstat := hB.stationary (((i : ℕ) : ℝ≥0) * step) step
    have harg : Set.Ico (((i : ℕ) : ℝ≥0) * step) ((((i : ℕ) : ℝ≥0) + 1) * step) =
        Set.Ico (((i : ℕ) : ℝ≥0) * step) (((i : ℕ) : ℝ≥0) * step + step) := by
      congr 1
      ring
    have hset : {ω | Z i ω = 0} =
        (fun ω => ξ ω (Set.Ico (((i : ℕ) : ℝ≥0) * step) (((i : ℕ) : ℝ≥0) * step + step))) ⁻¹' {0} := by
      ext ω
      simp [Z, harg, Set.preimage]
    have hm := hstat.measure_mem_eq (measurableSet_singleton (0 : ℝ≥0∞))
    rw [hset, hm]
    exact hq step
  have hY0 : ∀ i : Fin N, P {ω | Y i ω = 0} =
      ENNReal.ofReal (Real.exp (-((c : ℝ) * (step : ℝ)))) := by
    intro i
    have hset : {ω | Y i ω = 0} = {ω | Z i ω = 0} := by
      ext ω
      dsimp [Y]
      by_cases h : Z i ω = 0 <;> simp [h]
    rw [hset, hZ0 i]
  have hY1 : ∀ i : Fin N, P {ω | Y i ω = 1} =
      ENNReal.ofReal (bernoulliParam c t N) := by
    intro i
    have hset : {ω | Y i ω = 1} = {ω | Y i ω = 0}ᶜ := by
      ext ω
      dsimp [Y]
      by_cases h : Z i ω = 0 <;> simp [h]
    rw [hset, prob_compl_eq_one_sub (s := {ω | Y i ω = 0})
      (hY_meas i (measurableSet_singleton 0)), hY0 i]
    have hpos : 0 ≤ Real.exp (-((c : ℝ) * (step : ℝ))) := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpos]
    congr 1
    linarith [hp_exp]
  have hZ_indep : iIndepFun Z P := by
    let T : Fin (N + 1) → ℝ≥0 := fun i => ((i : ℕ) : ℝ≥0) * step
    have hTmono : Monotone T := by
      intro i j hij
      dsimp [T]
      gcongr
      exact Fin.le_def.1 hij
    have h := hB.indep N T hTmono
    have hTeq : (fun (i : Fin N) (ω : Ω) => ξ ω (Set.Ico (T i.castSucc) (T i.succ))) = Z := by
      funext i ω
      dsimp [Z, T]
      congr 2
      push_cast
      ring
    rw [hTeq] at h
    exact h
  have hg : Measurable (fun x : ℝ≥0∞ => if x = 0 then (0 : ℕ) else 1) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hY_indep : iIndepFun Y P := by
    have hcomp := hZ_indep.comp
      (fun _ => fun x : ℝ≥0∞ => if x = 0 then (0 : ℕ) else 1) (fun _ => hg)
    simpa [Y, Function.comp_def] using hcomp
  have hval : ∀ᵐ ω ∂P, ∀ i : Fin N, Y i ω = 0 ∨ Y i ω = 1 := by
    refine ae_of_all _ fun ω i => ?_
    dsimp [Y]
    by_cases h : Z i ω = 0 <;> simp [h]
  have hsum_eq : ∀ ω : Ω, occupiedIntervals (ξ ω) t N = ∑ i : Fin N, Y i ω := by
    intro ω
    simp [occupiedIntervals, Y, Z, step]
  have h0 : ∀ i : Fin N, P {ω | Y i ω = 0} =
      ENNReal.ofReal (1 - bernoulliParam c t N) := by
    intro i
    rw [hp_exp]
    exact hY0 i
  have hprob := prob_sum_bernoulli (hp0 := bernoulliParam_nonneg c t N)
    (hp1 := bernoulliParam_le_one c t N) (hmeas := hY_meas) (hind := hY_indep)
    (hval := hval) (h1 := hY1) (h0 := h0) k
  have hset : {ω | occupiedIntervals (ξ ω) t N = k} =
      {ω | ∑ i : Fin N, Y i ω = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hsum_eq ω]
  rw [hset]
  exact hprob

/-- The probabilities that the number of occupied subintervals equals `k` converge to the
probability that the mass of `[0, t)` equals `k`. -/
private theorem tendsto_prob_occupiedIntervals (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (t : ℝ≥0) (k : ℕ) :
    Tendsto (fun N : ℕ => P {ω | occupiedIntervals (ξ ω) t N = k}) atTop
      (𝓝 (P {ω | ξ ω (Set.Ico 0 t) = (k : ℝ≥0∞)})) := by
  classical
  let A : Set Ω := {ω | ξ ω (Set.Ico 0 t) = (k : ℝ≥0∞)}
  let As : ℕ → Set Ω := fun N => {ω | occupiedIntervals (ξ ω) t N = k}
  have hA_mble : MeasurableSet A :=
    (measurable_ξ_apply (B := Set.Ico 0 t) hξ measurableSet_Ico) (measurableSet_singleton _)
  have hAs_mble : ∀ N, MeasurableSet (As N) := fun N =>
    (measurable_occupiedIntervals hξ t N) (measurableSet_singleton k)
  have h_lim : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∈ As N ↔ ω ∈ A := by
    filter_upwards [hs] with ω hω
    obtain ⟨N0, hN0⟩ := eventually_occupiedIntervals_eq_of_simple hω t
    filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    change occupiedIntervals (ξ ω) t N = k ↔ ξ ω (Set.Ico 0 t) = (k : ℝ≥0∞)
    have heq : (occupiedIntervals (ξ ω) t N : ℝ≥0∞) = ξ ω (Set.Ico 0 t) := hN0 N hN
    constructor
    · intro h
      rw [← heq, h]
    · intro h
      have hcast : (occupiedIntervals (ξ ω) t N : ℝ≥0∞) = (k : ℝ≥0∞) := by
        rw [heq, h]
      exact_mod_cast hcast
  exact tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA_mble hAs_mble h_lim

/-- Two measures on `ℝ≥0∞` supported on the natural numbers with the same singleton masses
are equal. -/
private theorem measure_eq_of_singleton_natCast {μ ν : Measure ℝ≥0∞}
    (hμ : μ (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = 0)
    (hν : ν (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = 0)
    (hsingle : ∀ k : ℕ, μ {(k : ℝ≥0∞)} = ν {(k : ℝ≥0∞)}) :
    μ = ν := by
  classical
  let S : Set ℝ≥0∞ := Set.range (Nat.cast : ℕ → ℝ≥0∞)
  have hSm : MeasurableSet S := by
    rw [show S = ⋃ k : ℕ, {((k : ℕ) : ℝ≥0∞)} by ext x; simp [S, Set.mem_range]]
    exact MeasurableSet.iUnion fun k : ℕ => measurableSet_singleton (k : ℝ≥0∞)
  refine Measure.ext fun B hB => ?_
  have hμ_supp : μ (B \ S) = 0 := measure_mono_null (fun x hx => hx.2) hμ
  have hν_supp : ν (B \ S) = 0 := measure_mono_null (fun x hx => hx.2) hν
  have hUnionB : B ∩ S = ⋃ k : ℕ, B ∩ {((k : ℕ) : ℝ≥0∞)} := by
    ext x
    constructor
    · rintro ⟨hxB, k, rfl⟩
      exact Set.mem_iUnion.2 ⟨k, hxB, rfl⟩
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hxB, rfl⟩ := hx
      exact ⟨hxB, k, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => B ∩ {((k : ℕ) : ℝ≥0∞)}) := by
    intro k l hkl
    change Disjoint (B ∩ {((k : ℕ) : ℝ≥0∞)}) (B ∩ {((l : ℕ) : ℝ≥0∞)})
    rw [Set.disjoint_left]
    intro x hk hl
    have hk' : x = (k : ℝ≥0∞) := hk.2
    have hl' : x = (l : ℝ≥0∞) := hl.2
    exact hkl (Nat.cast_injective (hk'.symm.trans hl'))
  have hμ_part : μ (B ∩ S) = ∑' k : ℕ, μ (B ∩ {((k : ℕ) : ℝ≥0∞)}) := by
    rw [hUnionB, measure_iUnion hdisj (fun k => hB.inter (measurableSet_singleton _))]
  have hν_part : ν (B ∩ S) = ∑' k : ℕ, ν (B ∩ {((k : ℕ) : ℝ≥0∞)}) := by
    rw [hUnionB, measure_iUnion hdisj (fun k => hB.inter (measurableSet_singleton _))]
  have hdecomp : B = (B ∩ S) ∪ (B \ S) := by
    ext x
    constructor
    · intro hxB
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxB, hxS⟩
      · exact Or.inr ⟨hxB, hxS⟩
    · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
  have hμ_eq_inter : μ B = μ (B ∩ S) := by
    calc μ B = μ ((B ∩ S) ∪ (B \ S)) := congrArg μ hdecomp
      _ = μ (B ∩ S) + μ (B \ S) :=
          measure_union (Set.disjoint_left.2 fun x hx h => h.2 hx.2) (hB.diff hSm)
      _ = μ (B ∩ S) := by rw [hμ_supp, add_zero]
  have hν_eq_inter : ν B = ν (B ∩ S) := by
    calc ν B = ν ((B ∩ S) ∪ (B \ S)) := congrArg ν hdecomp
      _ = ν (B ∩ S) + ν (B \ S) :=
          measure_union (Set.disjoint_left.2 fun x hx h => h.2 hx.2) (hB.diff hSm)
      _ = ν (B ∩ S) := by rw [hν_supp, add_zero]
  rw [hμ_eq_inter, hν_eq_inter, hμ_part, hν_part]
  refine tsum_congr fun k => ?_
  by_cases hkB : ((k : ℕ) : ℝ≥0∞) ∈ B
  · have hset : B ∩ {((k : ℕ) : ℝ≥0∞)} = {((k : ℕ) : ℝ≥0∞)} := by
      ext x
      simp [hkB]
    rw [hset, hsingle k]
  · have hset : B ∩ {((k : ℕ) : ℝ≥0∞)} = ∅ := by
      ext x
      simp [hkB]
    rw [hset, measure_empty, measure_empty]

/-- Stationary independent increments with a nonzero process give a stationary Poisson process. -/
private theorem exists_isPoissonProcess_of_hasStationaryIndepMasses (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hB : HasStationaryIndepMasses ξ P)
    (hne : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  classical
  obtain ⟨c, hc, hq⟩ := exists_qProb_eq_exp hξ hs hB hne
  refine ⟨c, hc, ?_⟩
  rw [isPoissonProcess_iff_increments hξ hc]
  refine ⟨hs, hB, fun t => ?_⟩
  let f : Ω → ℝ≥0∞ := fun ω => ξ ω (Set.Ico 0 t)
  have hf_meas : Measurable f := measurable_ξ_apply (B := Set.Ico 0 t) hξ measurableSet_Ico
  let S : Set ℝ≥0∞ := Set.range (Nat.cast : ℕ → ℝ≥0∞)
  have hSmeas : MeasurableSet S := by
    rw [show S = ⋃ k : ℕ, {((k : ℕ) : ℝ≥0∞)} by ext x; simp [S, Set.mem_range]]
    exact MeasurableSet.iUnion fun k : ℕ => measurableSet_singleton (k : ℝ≥0∞)
  have hμ_supp : (P.map f) Sᶜ = 0 := by
    rw [Measure.map_apply hf_meas hSmeas.compl]
    have hae : ∀ᵐ ω ∂P, f ω ∈ S := by
      filter_upwards [hs] with ω hω
      obtain ⟨m, hm⟩ := hω.1 (Set.Ico 0 t) measurableSet_Ico (isBounded_Ico_nnreal t)
      exact ⟨m, hm.symm⟩
    have hpre : f ⁻¹' Sᶜ = {ω | ¬ f ω ∈ S} := by
      ext ω
      simp [Set.preimage]
    rw [hpre]
    exact ae_iff.1 hae
  have hν_supp : ((poissonMeasure (c * t)).map (Nat.cast : ℕ → ℝ≥0∞)) Sᶜ = 0 := by
    rw [Measure.map_apply measurable_from_nat hSmeas.compl]
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Sᶜ = ∅ := by
      ext n
      simp [S]
    rw [hpre, measure_empty]
  have h_single : ∀ k : ℕ, (P.map f) {(k : ℝ≥0∞)} =
      ((poissonMeasure (c * t)).map (Nat.cast : ℕ → ℝ≥0∞)) {(k : ℝ≥0∞)} := by
    intro k
    let R : ℝ := (c : ℝ) * (t : ℝ)
    have hbin_tend : Tendsto (fun N : ℕ => P {ω | occupiedIntervals (ξ ω) t N = k}) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-R) * R ^ k / k.factorial))) := by
      have htend := tendsto_binomial_poisson_ofReal (p := fun N => bernoulliParam c t N) (r := R)
        (tendsto_nat_mul_bernoulliParam c t) k
      refine htend.congr' ?_
      filter_upwards with N
      exact (hasLaw_occupiedIntervals hξ hB c hq t N k).symm
    have hconv := tendsto_prob_occupiedIntervals hξ hs t k
    have hprob : P {ω | ξ ω (Set.Ico 0 t) = (k : ℝ≥0∞)} =
        ENNReal.ofReal (Real.exp (-R) * R ^ k / k.factorial) :=
      tendsto_nhds_unique hconv hbin_tend
    have hRHS : ((poissonMeasure (c * t)).map (Nat.cast : ℕ → ℝ≥0∞)) {(k : ℝ≥0∞)} =
        ENNReal.ofReal (Real.exp (-R) * R ^ k / k.factorial) := by
      rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
      have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {((k : ℕ) : ℝ≥0∞)} = {k} := by
        ext n
        simp [Nat.cast_inj]
      rw [hpre, poissonMeasure_singleton]
      congr 1
    rw [Measure.map_apply hf_meas (measurableSet_singleton _)]
    have hpre : f ⁻¹' {((k : ℕ) : ℝ≥0∞)} = {ω | ξ ω (Set.Ico 0 t) = (k : ℝ≥0∞)} := rfl
    rw [hpre]
    exact hprob.trans hRHS.symm
  have hmap : P.map f = (poissonMeasure (c * t)).map (Nat.cast : ℕ → ℝ≥0∞) :=
    measure_eq_of_singleton_natCast hμ_supp hν_supp h_single
  exact ⟨hf_meas.aemeasurable, hmap⟩

end StationaryIndepToPoisson

/-! ### Points of a measure with infinitely many points -/

section GoodMeasures

/-- A simple point measure with infinitely many points, none of them at `0`. -/
private structure IsGoodMeasure (η : Measure ℝ≥0) : Prop where
  simple : η.IsSimplePointMeasure
  ne_top : ∀ n, pointTime η n ≠ ⊤
  zero : η {0} = 0

/-- The `n`-th point time, as a finite number. -/
private noncomputable def timeVal (η : Measure ℝ≥0) (n : ℕ) : ℝ≥0 := (pointTime η n).untopD 0

variable {η : Measure ℝ≥0}

/-- The point times are finite, hence given by `timeVal`. -/
private theorem IsGoodMeasure.coe_timeVal (h : IsGoodMeasure η) (n : ℕ) :
    (timeVal η n : WithTop ℝ≥0) = pointTime η n := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h.ne_top n)
  rw [timeVal, ← hs, WithTop.untopD_coe]

/-- `τ_n ≤ t` iff there are at least `n` points in `[0, t]`. -/
private theorem IsGoodMeasure.timeVal_le_iff (h : IsGoodMeasure η) (n : ℕ) (t : ℝ≥0) :
    timeVal η n ≤ t ↔ (n : ℝ≥0∞) ≤ η (Set.Iic t) := by
  rw [← isSimplePointMeasure_coe_pointCount h.simple, Nat.cast_le, ← pointTime_le_iff_of_simple h.simple,
    ← h.coe_timeVal, WithTop.coe_le_coe]

private theorem timeVal_zero (η : Measure ℝ≥0) : timeVal η 0 = 0 := by
  rw [timeVal, pointTime_zero]
  rfl

private theorem pointSpacing_eq_timeVal (η : Measure ℝ≥0) (n : ℕ) :
    pointSpacing η n = (timeVal η (n + 1) : ℝ) - timeVal η n := rfl

/-- The point times are strictly increasing, from `τ_0 = 0` on. -/
private theorem IsGoodMeasure.timeVal_lt_succ (h : IsGoodMeasure η) (n : ℕ) :
    timeVal η n < timeVal η (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [timeVal_zero, ← not_le, h.timeVal_le_iff]
    have h0 : Set.Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [h0, h.zero]
    simp
  · have h1 := (pointTime_spec h.simple).2 n hn (h.ne_top n)
    rw [← h.coe_timeVal, ← h.coe_timeVal] at h1
    exact WithTop.coe_lt_coe.1 h1

private theorem IsGoodMeasure.timeVal_mono (h : IsGoodMeasure η) : Monotone (timeVal η) :=
  monotone_nat_of_le_succ fun n ↦ (h.timeVal_lt_succ n).le

private theorem IsGoodMeasure.Iio_ne_top (h : IsGoodMeasure η) (t : ℝ≥0) : η (Set.Iio t) ≠ ∞ :=
  ne_top_of_le_ne_top (isSimplePointMeasure_Iic_ne_top h.simple t) (measure_mono Set.Iio_subset_Iic_self)

/-- `τ_{n+1} < u` iff there are at least `n + 1` points in `[0, u)`. -/
private theorem IsGoodMeasure.timeVal_succ_lt_iff (h : IsGoodMeasure η) (n : ℕ) (u : ℝ≥0) :
    timeVal η (n + 1) < u ↔ ((n + 1 : ℕ) : ℝ≥0∞) ≤ η (Set.Iio u) := by
  constructor
  · intro hu
    exact ((h.timeVal_le_iff _ _).1 le_rfl).trans (measure_mono fun x hx ↦ lt_of_le_of_lt hx hu)
  · intro hu
    rcases eq_zero_or_pos u with rfl | hpos
    · have h0 : Set.Iio (0 : ℝ≥0) = ∅ := by
        ext x
        simp
      rw [h0, measure_empty] at hu
      simp at hu
    · obtain ⟨v, hv, -, hv'⟩ := exists_lt_forall_natCast_eq (isSimplePointMeasure_coe_pointCount h.simple) hpos
      rw [hv', isSimplePointMeasure_coe_pointCount h.simple, ← h.timeVal_le_iff] at hu
      exact hu.trans_lt hv

private theorem measure_Iio_add (η : Measure ℝ≥0) (u s : ℝ≥0) :
    η (Set.Iio (u + s)) = η (Set.Iio u) + η (Set.Ico u (u + s)) := by
  rw [← Set.Iio_union_Ico_eq_Iio (le_self_add : u ≤ u + s), measure_union ?_ measurableSet_Ico]
  exact Set.disjoint_left.2 fun x hx hy ↦ (lt_of_lt_of_le hx hy.1).false

/-- If the next point comes more than `s` after `τ_n`, an interval inside `(τ_n, τ_n + s]` is empty.
-/
private theorem IsGoodMeasure.Ico_eq_zero (h : IsGoodMeasure η) {n : ℕ} {u r s : ℝ≥0}
    (hu : timeVal η n < u) (hr : u + r ≤ timeVal η n + s) (hs : timeVal η n + s < timeVal η (n + 1)) :
    η (Set.Ico u (u + r)) = 0 := by
  have h1 : (n : ℝ≥0∞) ≤ η (Set.Iio u) :=
    ((h.timeVal_le_iff _ _).1 le_rfl).trans (measure_mono fun x hx ↦ lt_of_le_of_lt hx hu)
  have h2 : η (Set.Iio (u + r)) ≤ n := by
    refine (measure_mono fun x hx ↦ (le_of_lt hx).trans hr :
      _ ≤ η (Set.Iic (timeVal η n + s))).trans ?_
    rw [← not_le, h.timeVal_le_iff, ← isSimplePointMeasure_coe_pointCount h.simple, Nat.cast_le] at hs
    rw [← isSimplePointMeasure_coe_pointCount h.simple, Nat.cast_le]
    omega
  rw [measure_Iio_add] at h2
  have h3 : (n : ℝ≥0∞) + η (Set.Ico u (u + r)) ≤ n + 0 := by
    rw [add_zero]
    exact (add_le_add_left h1 _).trans h2
  exact le_antisymm ((ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top n)).1 h3) zero_le

/-- If an interval `[u, u + s)` just after `τ_n` is empty, the next point is close to `τ_n`, or more
than `s` later. -/
private theorem IsGoodMeasure.lt_or_le_of_Ico_eq_zero (h : IsGoodMeasure η) {n : ℕ} {u s d : ℝ≥0}
    (hu : timeVal η n < u) (hd : u ≤ timeVal η n + d) (h0 : η (Set.Ico u (u + s)) = 0) :
    timeVal η n + s < timeVal η (n + 1) ∨ timeVal η (n + 1) ≤ timeVal η n + d := by
  by_contra! hcon
  have h1 : ¬ timeVal η (n + 1) < u := not_lt.2 (hd.trans hcon.2.le)
  have h2 : timeVal η (n + 1) < u + s := hcon.1.trans_lt (by gcongr)
  rw [h.timeVal_succ_lt_iff] at h1 h2
  rw [measure_Iio_add, h0, add_zero] at h2
  exact h1 h2

end GoodMeasures

/-! ### Infinitely many points, and a version without exceptional points -/

section Version

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}

/-- A Poisson variable of large mean is large. -/
private theorem tendsto_poissonMeasure_le (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ poissonMeasure (c * n) {j | j ≤ k}) atTop (𝓝 0) := by
  have h1 : ∀ n : ℕ, poissonMeasure (c * n) {j | j ≤ k} =
      ∑ j ∈ Finset.range (k + 1), poissonMeasure (c * n) {j} := fun n ↦ by
    rw [sum_measure_singleton]
    congr 1
    ext j
    simp
  have h2 : Tendsto (fun n : ℕ ↦ ((c * n : ℝ≥0) : ℝ)) atTop atTop := by
    push_cast
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (NNReal.coe_pos.2 hc)
  simp_rw [h1]
  rw [← Finset.sum_const_zero (s := Finset.range (k + 1))]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simp_rw [poissonMeasure_singleton]
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp h2).div_const (j.factorial : ℝ)
  rw [zero_div] at h3
  have h4 := ENNReal.tendsto_ofReal h3
  rw [ENNReal.ofReal_zero] at h4
  refine h4.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- A stationary Poisson process of positive rate has infinitely many points. -/
private theorem ae_univ_eq_top_of_isPoissonProcess (hc : 0 < c) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    ∀ᵐ ω ∂P, ξ ω Set.univ = ∞ := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P, ¬ ξ ω Set.univ ≤ k := by
    intro k
    refine ae_iff.2 (le_antisymm (ge_of_tendsto' (tendsto_poissonMeasure_le hc k) fun n ↦ ?_) zero_le)
    have hl := hasLaw_Ico_of_isPoissonProcess h 0 n
    rw [tsub_zero] at hl
    have hs : MeasurableSet {x : ℝ≥0∞ | x ≤ k} := measurableSet_Iic
    have h1 : P {ω | ξ ω (Set.Ico 0 (n : ℝ≥0)) ≤ k} = poissonMeasure (c * n) {j | j ≤ k} := by
      rw [hl.measure_eq (p := fun x ↦ x ≤ k) hs, Measure.map_apply measurable_from_nat hs]
      congr 1
      ext j
      simp
    rw [← h1]
    refine measure_mono fun ω hω ↦ ?_
    exact (measure_mono (Set.subset_univ _)).trans (not_not.1 hω)
  filter_upwards [ae_all_iff.2 key] with ω hω
  by_contra hne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
  exact hω k hk.le

/-- A stationary Poisson process is almost surely equal to a random measure with only good values.
-/
private theorem exists_good_version (hc : 0 < c) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    ∃ ξ' : Ω → Measure ℝ≥0, Measurable ξ' ∧ (∀ ω, IsGoodMeasure (ξ' ω)) ∧ ξ' =ᵐ[P] ξ := by
  classical
  have hae : ∀ᵐ ω ∂P, IsGoodMeasure (ξ ω) := by
    filter_upwards [ae_isSimplePointMeasure_of_isPoissonProcess h, ae_univ_eq_top_of_isPoissonProcess hc h,
      ae_apply_eq_zero_of_isPoissonProcess h (measurableSet_singleton 0)
        (by rw [Measure.smul_apply, lebesgueNNReal_singleton, smul_zero])] with ω h1 h2 h3
    exact ⟨h1, pointTime_ne_top_of_univ_eq_top h1 h2, h3⟩
  obtain ⟨ω₀, h₀⟩ := hae.exists
  let N : Set Ω := toMeasurable P {ω | ¬ IsGoodMeasure (ξ ω)}
  have hN : P N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hae
  refine ⟨fun ω ↦ if ω ∈ N then ξ ω₀ else ξ ω,
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const h.measurable, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · simpa [hω] using h₀
    · have h1 : IsGoodMeasure (ξ ω) := by
        by_contra hcon
        exact hω (subset_toMeasurable _ _ hcon)
      simpa [hω] using h1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    exact ite_eq_right hω

end Version

/-! ### The points as a function of the spacings -/

section Reconstruction

/-- The number of partial sums of `g` in `[0, t]`. -/
private noncomputable def renewalCount (g : ℕ → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ, if ∑ i ∈ Finset.range (n + 1), g i ≤ t then 1 else 0

private theorem measurable_renewalCount : Measurable renewalCount := by
  refine measurable_pi_iff.2 fun t ↦ Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const
    measurable_const
  exact measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const

/-- The distribution function of a simple point measure with infinitely many points is given by its
spacings. -/
private theorem renewalCount_pointSpacing {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure)
    (hne : ∀ n, pointTime η n ≠ ⊤) (t : ℝ≥0) :
    renewalCount (fun n ↦ pointSpacing η n) t = η (Set.Iic t) := by
  rw [← isSimplePointMeasure_coe_pointCount hη, ← tsum_ite_succ_le, renewalCount]
  refine tsum_congr fun n ↦ ?_
  have h1 : ∑ i ∈ Finset.range (n + 1), pointSpacing η i = timeVal η (n + 1) := by
    simp_rw [pointSpacing_eq_timeVal]
    rw [Finset.sum_range_sub (fun i ↦ (timeVal η i : ℝ)), timeVal_zero, NNReal.coe_zero, sub_zero]
  have h2 : (timeVal η (n + 1) : WithTop ℝ≥0) = pointTime η (n + 1) := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hne (n + 1))
    rw [timeVal, ← hs, WithTop.untopD_coe]
  have h3 : ∑ i ∈ Finset.range (n + 1), pointSpacing η i ≤ t ↔ n + 1 ≤ pointCount η t := by
    rw [h1, NNReal.coe_le_coe, ← pointTime_le_iff_of_simple hη, ← h2, WithTop.coe_le_coe]
  simp only [h3]

end Reconstruction

/-! ### The past of a point, and the next spacing -/

section Spacings

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}

/-- The number of points in `[0, t)`, as a real process. -/
private noncomputable def countBefore (ξ : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := (ξ ω (Set.Iio t)).toReal

omit [IsProbabilityMeasure P] in
private theorem measurable_countBefore (hξ : Measurable ξ) (t : ℝ≥0) : Measurable (countBefore ξ t) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Iio).comp hξ)

omit m in
private theorem countBefore_sub {ω : Ω} (h : IsGoodMeasure (ξ ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    countBefore ξ t ω - countBefore ξ s ω = (ξ ω (Set.Ico s t)).toReal := by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  rw [countBefore, countBefore, measure_Iio_add, ENNReal.toReal_add (h.Iio_ne_top s)
    (ne_top_of_le_ne_top (h.Iio_ne_top (s + r)) (measure_mono fun x hx ↦ hx.2)), add_sub_cancel_left]

omit [IsProbabilityMeasure P] in
private theorem hasIndepIncrements_countBefore (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) : HasIndepIncrements (countBefore ξ) P := by
  intro n t ht
  have h1 := (iIndepFun_Ico_of_isPoissonProcess h ht).comp (fun _ ↦ ENNReal.toReal)
    fun _ ↦ ENNReal.measurable_toReal
  refine h1.congr fun i ↦ ae_of_all _ fun ω ↦ ?_
  exact (countBefore_sub (hg ω) (ht i.castSucc_le_succ)).symm

omit [IsProbabilityMeasure P] in
/-- The probability that a Poisson process has no point in `[u, u + s)`. -/
private theorem prob_Ico_eq_zero (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (u s : ℝ≥0) :
    P {ω | ξ ω (Set.Ico u (u + s)) = 0} = ENNReal.ofReal (Real.exp (-((c : ℝ) * s))) := by
  have hl := hasLaw_Ico_of_isPoissonProcess h u (u + s)
  rw [add_tsub_cancel_left] at hl
  have h1 : P {ω | ξ ω (Set.Ico u (u + s)) = 0} =
      ((poissonMeasure (c * s)).map fun n : ℕ ↦ (n : ℝ≥0∞)) {0} := hl.measure_eq (measurableSet_singleton 0)
  have h2 : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [h1, Measure.map_apply measurable_from_nat (measurableSet_singleton 0), h2, poissonMeasure_singleton]
  simp

/-- An event of the past of `u` is independent of the absence of points in `[u, u + s)`. -/
private theorem prob_inter_Ico_eq_zero (hξ : Measurable ξ) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) {G : Set Ω} {u : ℝ≥0}
    (hG : MeasurableSet[Filtration.induced (countBefore ξ) (measurable_countBefore hξ) u] G) (s : ℝ≥0) :
    P (G ∩ {ω | ξ ω (Set.Ico u (u + s)) = 0}) = P G * ENNReal.ofReal (Real.exp (-((c : ℝ) * s))) := by
  have h0 : ∀ᵐ ω ∂P, countBefore ξ 0 ω = 0 := ae_of_all _ fun ω ↦ by
    have h0 : Set.Iio (0 : ℝ≥0) = ∅ := by
      ext x
      simp
    rw [countBefore, h0, measure_empty, ENNReal.toReal_zero]
  have h1 := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements
    (measurable_countBefore hξ) h0 (hasIndepIncrements_countBefore h hg)
  have h2 := (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h1).2 u (u + s) le_self_add
  have h3 : MeasurableSet[MeasurableSpace.comap (fun ω ↦ countBefore ξ (u + s) ω - countBefore ξ u ω)
      inferInstance] {ω | ξ ω (Set.Ico u (u + s)) = 0} := by
    refine ⟨{0}, measurableSet_singleton 0, ?_⟩
    ext ω
    have hfin : ξ ω (Set.Ico u (u + s)) ≠ ∞ :=
      ne_top_of_le_ne_top ((hg ω).Iio_ne_top (u + s)) (measure_mono fun x hx ↦ hx.2)
    change countBefore ξ (u + s) ω - countBefore ξ u ω = 0 ↔ ξ ω (Set.Ico u (u + s)) = 0
    rw [countBefore_sub (hg ω) le_self_add, ENNReal.toReal_eq_zero_iff]
    exact or_iff_left hfin
  rw [← prob_Ico_eq_zero h u s, Set.inter_comm, (Indep_iff _ _ _).1 h2 _ _ h3 hG, mul_comm]

omit [IsProbabilityMeasure P] in
/-- The point times, stopped at `u`, are determined by the past of `u`. -/
private theorem measurable_min_timeVal (hξ : Measurable ξ) (hg : ∀ ω, IsGoodMeasure (ξ ω)) (n : ℕ) (u : ℝ≥0) :
    Measurable[Filtration.induced (countBefore ξ) (measurable_countBefore hξ) u]
      fun ω ↦ min (timeVal (ξ ω) n) u := by
  rcases n with _ | n
  · simp_rw [timeVal_zero]
    exact measurable_const
  · refine measurable_of_Iio fun v ↦ ?_
    rcases lt_or_ge u v with huv | hvu
    · have h1 : (fun ω ↦ min (timeVal (ξ ω) (n + 1)) u) ⁻¹' Set.Iio v = Set.univ := by
        ext ω
        simp [huv]
      rw [h1]
      exact MeasurableSet.univ
    · have h1 : (fun ω ↦ min (timeVal (ξ ω) (n + 1)) u) ⁻¹' Set.Iio v =
          countBefore ξ v ⁻¹' Set.Ici ((n + 1 : ℕ) : ℝ) := by
        ext ω
        rw [Set.mem_preimage, Set.mem_Iio, min_lt_iff, or_iff_left (not_lt.2 hvu),
          (hg ω).timeVal_succ_lt_iff, Set.mem_preimage, Set.mem_Ici, countBefore,
          ← ENNReal.ofReal_le_iff_le_toReal ((hg ω).Iio_ne_top v), ENNReal.ofReal_natCast]
      rw [h1]
      have h2 : Measurable[Filtration.induced (countBefore ξ) (measurable_countBefore hξ) u] (countBefore ξ v) :=
        (comap_measurable _).mono (le_iSup₂ (f := fun s (_ : s ≤ u) ↦
          MeasurableSpace.comap (countBefore ξ s) inferInstance) v hvu) le_rfl
      exact h2 measurableSet_Ici

omit [IsProbabilityMeasure P] in
private theorem measurable_timeVal (hξ : Measurable ξ) (hg : ∀ ω, IsGoodMeasure (ξ ω)) (n : ℕ) :
    Measurable fun ω ↦ timeVal (ξ ω) n := by
  rcases n with _ | n
  · simp_rw [timeVal_zero]
    exact measurable_const
  · refine measurable_of_Iio fun v ↦ ?_
    have h1 : (fun ω ↦ timeVal (ξ ω) (n + 1)) ⁻¹' Set.Iio v =
        {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ ξ ω (Set.Iio v)} := by
      ext ω
      exact (hg ω).timeVal_succ_lt_iff n v
    rw [h1]
    exact measurableSet_le measurable_const ((Measure.measurable_coe measurableSet_Iio).comp hξ)

omit [IsProbabilityMeasure P] in
private theorem measurable_pointSpacing (hξ : Measurable ξ) (hg : ∀ ω, IsGoodMeasure (ξ ω)) (n : ℕ) :
    Measurable fun ω ↦ pointSpacing (ξ ω) n := by
  simp_rw [pointSpacing_eq_timeVal]
  exact (measurable_timeVal hξ hg _).coe_nnreal_real.sub (measurable_timeVal hξ hg _).coe_nnreal_real

omit [IsProbabilityMeasure P] in
/-- An event on the first `k` spacings is determined by the past of `u`, when `τ_k < u`. -/
private theorem measurableSet_spacings_inter (hξ : Measurable ξ) (hg : ∀ ω, IsGoodMeasure (ξ ω)) {A : ℕ → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) (a u : ℝ≥0) :
    MeasurableSet[Filtration.induced (countBefore ξ) (measurable_countBefore hξ) u]
      ({ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} ∩ {ω | a ≤ timeVal (ξ ω) k ∧ timeVal (ξ ω) k < u}) := by
  let T : ℕ → Ω → ℝ≥0 := fun n ω ↦ min (timeVal (ξ ω) n) u
  have hT : ∀ n, Measurable[Filtration.induced (countBefore ξ) (measurable_countBefore hξ) u] (T n) := fun n ↦
    measurable_min_timeVal hξ hg n u
  have h1 : {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} ∩ {ω | a ≤ timeVal (ξ ω) k ∧ timeVal (ξ ω) k < u} =
      (⋂ i : ℕ, ⋂ _ : i < k, (fun ω ↦ (T (i + 1) ω : ℝ) - T i ω) ⁻¹' A i) ∩ T k ⁻¹' Set.Ico a u := by
    ext ω
    have hlt : timeVal (ξ ω) k < u ↔ T k ω < u := by simp [T]
    have hex : ∀ i ≤ k, timeVal (ξ ω) k < u → T i ω = timeVal (ξ ω) i := fun i hi hu ↦
      min_eq_left (((hg ω).timeVal_mono hi).trans hu.le)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i hi ↦ ?_, ?_, hlt.1 h3⟩
      · rw [hex _ hi h3, hex _ hi.le h3]
        exact h1 i hi
      · rwa [hex _ le_rfl h3]
    · rintro ⟨h1, h2, h3⟩
      have h3' := hlt.2 h3
      refine ⟨fun i hi ↦ ?_, ?_, h3'⟩
      · have h4 := h1 i hi
        rwa [hex _ hi h3', hex _ hi.le h3'] at h4
      · rwa [hex _ le_rfl h3'] at h2
  rw [h1]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_)
    (hT k measurableSet_Ico)
  exact ((hT (i + 1)).coe_nnreal_real.sub (hT i).coe_nnreal_real) (hA i)

/-- Let `σ` be the first point after `τ_k` of the grid of mesh `d`. The absence of points in
`[σ, σ + s)` is independent of the first `k` spacings. -/
private theorem prob_grid (hξ : Measurable ξ) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) {d : ℝ≥0}
    (hd : 0 < d) (s : ℝ≥0) :
    P ({ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} ∩ {ω | ξ ω (Set.Ico ((⌊timeVal (ξ ω) k / d⌋₊ + 1) * d)
      ((⌊timeVal (ξ ω) k / d⌋₊ + 1) * d + s)) = 0}) =
      P {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} * ENNReal.ofReal (Real.exp (-((c : ℝ) * s))) := by
  let G : Set Ω := {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i}
  let J : Ω → ℕ := fun ω ↦ ⌊timeVal (ξ ω) k / d⌋₊
  let 𝓕 := Filtration.induced (countBefore ξ) (measurable_countBefore hξ)
  have hD : ∀ j : ℕ, J ⁻¹' {j} = {ω | j * d ≤ timeVal (ξ ω) k ∧ timeVal (ξ ω) k < (j + 1) * d} := fun j ↦ by
    ext ω
    change ⌊timeVal (ξ ω) k / d⌋₊ = j ↔ _
    rw [Nat.floor_eq_iff zero_le, le_div_iff₀ hd, div_lt_iff₀ hd]
    rfl
  have hm : ∀ j : ℕ, MeasurableSet[𝓕 ((j + 1) * d)] (G ∩ J ⁻¹' {j}) := fun j ↦ by
    rw [hD]
    exact measurableSet_spacings_inter hξ hg hA k _ _
  have hsplit : ∀ S : Set Ω, (∀ j, MeasurableSet (S ∩ J ⁻¹' {j})) → P S = ∑' j, P (S ∩ J ⁻¹' {j}) := by
    intro S hS
    rw [← measure_iUnion (fun i j hij ↦ ?_) hS]
    · congr 1
      ext ω
      simp
    · refine Set.disjoint_left.2 fun ω hi hj ↦ hij ?_
      exact hi.2.symm.trans hj.2
  have hpiece : ∀ j : ℕ, (G ∩ {ω | ξ ω (Set.Ico ((⌊timeVal (ξ ω) k / d⌋₊ + 1) * d)
      ((⌊timeVal (ξ ω) k / d⌋₊ + 1) * d + s)) = 0}) ∩ J ⁻¹' {j} =
      (G ∩ J ⁻¹' {j}) ∩ {ω | ξ ω (Set.Ico ((j + 1) * d) ((j + 1) * d + s)) = 0} := fun j ↦ by
    ext ω
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3' : ⌊timeVal (ξ ω) k / d⌋₊ = j := h3
      refine ⟨⟨h1, h3⟩, ?_⟩
      rw [Set.mem_ofPred_eq, h3'] at h2
      exact h2
    · rintro ⟨⟨h1, h3⟩, h2⟩
      have h3' : ⌊timeVal (ξ ω) k / d⌋₊ = j := h3
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [Set.mem_ofPred_eq, h3']
      exact h2
  change P (G ∩ _) = P G * _
  rw [hsplit (G ∩ _) fun j ↦ ?_, hsplit G fun j ↦ 𝓕.le _ _ (hm j), ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun j ↦ ?_
    rw [hpiece]
    exact prob_inter_Ico_eq_zero hξ h hg (hm j) s
  · rw [hpiece]
    exact (𝓕.le _ _ (hm j)).inter
      (((Measure.measurable_coe measurableSet_Ico).comp hξ) (measurableSet_singleton 0))

private theorem lt_grid (t : ℝ≥0) {d : ℝ≥0} (hd : 0 < d) : t < (⌊t / d⌋₊ + 1) * d :=
  (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one _)

private theorem grid_le (t : ℝ≥0) {d : ℝ≥0} (hd : 0 < d) : (⌊t / d⌋₊ + 1) * d ≤ t + d := by
  rw [add_mul, one_mul]
  exact add_le_add_left ((le_div_iff₀ hd).1 (Nat.floor_le zero_le)) _

/-- The tail of the next spacing, together with an event on the first `k` spacings. -/
private theorem prob_inter_lt_timeVal_succ (hξ : Measurable ξ) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) (s : ℝ≥0) :
    P ({ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} ∩ {ω | timeVal (ξ ω) k + s < timeVal (ξ ω) (k + 1)}) =
      P {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} * ENNReal.ofReal (Real.exp (-((c : ℝ) * s))) := by
  let G : Set Ω := {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i}
  change P (G ∩ _) = P G * _
  refine le_antisymm ?_ ?_
  · rcases eq_zero_or_pos s with rfl | hs
    · simpa using measure_mono Set.inter_subset_left
    · have hlim : Tendsto (fun n ↦ P G * ENNReal.ofReal (Real.exp (-((c : ℝ) * (s - uSeq n : ℝ≥0))))) atTop
          (𝓝 (P G * ENNReal.ofReal (Real.exp (-((c : ℝ) * s))))) := by
        refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (Or.inr (measure_ne_top P G))
        have h1 : Tendsto (fun n ↦ s - uSeq n) atTop (𝓝 s) := by
          simpa using tendsto_const_nhds.sub tendsto_uSeq (a := s)
        have h2 : Tendsto (fun n ↦ ((s - uSeq n : ℝ≥0) : ℝ)) atTop (𝓝 s) := NNReal.tendsto_coe.2 h1
        exact (Real.continuous_exp.tendsto _).comp (h2.const_mul (c : ℝ)).neg
      refine ge_of_tendsto hlim ?_
      filter_upwards [tendsto_uSeq.eventually (gt_mem_nhds hs)] with n hn
      rw [← prob_grid hξ h hg hA k (uSeq_pos n)]
      refine measure_mono fun ω hω ↦ ⟨hω.1, (hg ω).Ico_eq_zero (lt_grid _ (uSeq_pos n)) ?_ hω.2⟩
      refine (add_le_add_left (grid_le _ (uSeq_pos n)) _).trans (le_of_eq ?_)
      rw [add_assoc, add_tsub_cancel_of_le hn.le]
  · have hlim : Tendsto (fun n ↦ P {ω | timeVal (ξ ω) (k + 1) ≤ timeVal (ξ ω) k + uSeq n}) atTop (𝓝 0) := by
      have h1 : ⋂ n, {ω | timeVal (ξ ω) (k + 1) ≤ timeVal (ξ ω) k + uSeq n} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
        rw [Set.mem_iInter] at hω
        have h2 : Tendsto (fun n ↦ timeVal (ξ ω) k + uSeq n) atTop (𝓝 (timeVal (ξ ω) k)) := by
          simpa using tendsto_const_nhds.add tendsto_uSeq (a := timeVal (ξ ω) k)
        exact absurd (ge_of_tendsto' h2 hω) (not_le.2 ((hg ω).timeVal_lt_succ k))
      have h2 := tendsto_measure_iInter_atTop (μ := P)
        (s := fun n ↦ {ω | timeVal (ξ ω) (k + 1) ≤ timeVal (ξ ω) k + uSeq n})
        (fun n ↦ (measurableSet_le (measurable_timeVal hξ hg _)
          ((measurable_timeVal hξ hg _).add_const _)).nullMeasurableSet)
        (fun a b hab ω (hω : timeVal (ξ ω) (k + 1) ≤ timeVal (ξ ω) k + uSeq b) ↦
          hω.trans (add_le_add_right (uSeq_antitone hab) _)) ⟨0, measure_ne_top _ _⟩
      rwa [h1, measure_empty] at h2
    have hlim' := (tendsto_const_nhds (x := P (G ∩ {ω | timeVal (ξ ω) k + s < timeVal (ξ ω) (k + 1)}))).add hlim
    rw [add_zero] at hlim'
    refine ge_of_tendsto' hlim' fun n ↦ ?_
    rw [← prob_grid hξ h hg hA k (uSeq_pos n)]
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rcases (hg ω).lt_or_le_of_Ico_eq_zero (lt_grid _ (uSeq_pos n)) (grid_le _ (uSeq_pos n)) hω.2 with h1 | h1
    · exact Or.inl ⟨hω.1, h1⟩
    · exact Or.inr h1

/-- The exponential law of the half-lines `(-∞, a]`. -/
private theorem expMeasure_Iic {r : ℝ} (hr : 0 < r) (a : ℝ) :
    expMeasure r (Set.Iic a) = if 0 ≤ a then ENNReal.ofReal (1 - Real.exp (-(r * a))) else 0 := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]
  split_ifs <;> simp

/-- The next spacing is exponential, and independent of the first `k` spacings. -/
private theorem prob_inter_pointSpacing (hc : 0 < c) (hξ : Measurable ξ)
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    P ({ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} ∩ {ω | pointSpacing (ξ ω) k ∈ B}) =
      P {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} * expMeasure c B := by
  have hcR : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  let G : Set Ω := {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i}
  let γ : Ω → ℝ := fun ω ↦ pointSpacing (ξ ω) k
  have hγ : Measurable γ := measurable_pointSpacing hξ hg k
  have key : (P.restrict G).map γ = P G • expMeasure c := by
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    rw [Measure.map_apply hγ measurableSet_Iic, Measure.restrict_apply (hγ measurableSet_Iic),
      Measure.smul_apply, smul_eq_mul, expMeasure_Iic hcR]
    split_ifs with ha
    · lift a to ℝ≥0 using ha
      have hm : MeasurableSet {ω | timeVal (ξ ω) k + a < timeVal (ξ ω) (k + 1)} :=
        measurableSet_lt ((measurable_timeVal hξ hg _).add_const _) (measurable_timeVal hξ hg _)
      have h2 : γ ⁻¹' Set.Iic (a : ℝ) ∩ G = G \ {ω | timeVal (ξ ω) k + a < timeVal (ξ ω) (k + 1)} := by
        ext ω
        have h3 : γ ω ≤ a ↔ ¬ timeVal (ξ ω) k + a < timeVal (ξ ω) (k + 1) := by
          rw [not_lt]
          change (timeVal (ξ ω) (k + 1) : ℝ) - timeVal (ξ ω) k ≤ a ↔ _
          rw [sub_le_iff_le_add', ← NNReal.coe_add, NNReal.coe_le_coe]
        rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, h3]
        exact and_comm
      have h4 : P (G \ {ω | timeVal (ξ ω) k + a < timeVal (ξ ω) (k + 1)}) =
          P G - P (G ∩ {ω | timeVal (ξ ω) k + a < timeVal (ξ ω) (k + 1)}) :=
        ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by rw [add_comm]; exact measure_inter_add_sdiff G hm)
      rw [h2, h4, prob_inter_lt_timeVal_succ hξ h hg hA k a, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
        ENNReal.ofReal_one, ENNReal.mul_sub fun _ _ ↦ measure_ne_top _ _, mul_one]
    · have h2 : γ ⁻¹' Set.Iic a ∩ G = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ha ?_
        have h3 : (timeVal (ξ ω) (k + 1) : ℝ) - timeVal (ξ ω) k ≤ a := hω.1
        have h4 := NNReal.coe_lt_coe.2 ((hg ω).timeVal_lt_succ k)
        linarith
      rw [h2, measure_empty, mul_zero]
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ B) key
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply hγ hB, Measure.restrict_apply (hγ hB), Set.inter_comm] at h1
  exact h1

/-- The joint law of the first `k` spacings. -/
private theorem prob_forall_lt_pointSpacing (hc : 0 < c) (hξ : Measurable ξ)
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P)
    (hg : ∀ ω, IsGoodMeasure (ξ ω)) {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    P {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} = ∏ i ∈ Finset.range k, expMeasure c (A i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, ← prob_inter_pointSpacing hc hξ h hg hA k (hA k)]
    congr 1
    ext ω
    exact Nat.forall_lt_succ_right

/-- The spacings are i.i.d. exponential, for a Poisson process with only good values. -/
private theorem iid_pointSpacing_of_good (hc : 0 < c) (hξ : Measurable ξ)
    (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (hg : ∀ ω, IsGoodMeasure (ξ ω)) :
    (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P := by
  classical
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.2 hc)
  have hlaw : ∀ n {B : Set ℝ}, MeasurableSet B →
      P ((fun ω ↦ pointSpacing (ξ ω) n) ⁻¹' B) = expMeasure c B := fun n B hB ↦ by
    have h1 := prob_inter_pointSpacing hc hξ h hg (A := fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ) n hB
    simp only [Set.mem_univ, implies_true, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at h1
    exact h1
  refine ⟨fun n ↦ ⟨(measurable_pointSpacing hξ hg n).aemeasurable, ?_⟩, ?_⟩
  · ext B hB
    rw [Measure.map_apply (measurable_pointSpacing hξ hg n) hB, hlaw n hB]
  · refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hS ↦ ?_
    let A : ℕ → Set ℝ := fun i ↦ if i ∈ S then sets i else Set.univ
    have hAS : ∀ i ∈ S, A i = sets i := fun i hi ↦ ite_eq_left hi
    have hAn : ∀ i ∉ S, A i = Set.univ := fun i hi ↦ ite_eq_right hi
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦ by
      by_cases hi : i ∈ S
      · rw [hAS i hi]
        exact hS i hi
      · rw [hAn i hi]
        exact MeasurableSet.univ
    obtain ⟨k, hk⟩ := S.exists_nat_subset_range
    have h1 : ⋂ i ∈ S, (fun ω ↦ pointSpacing (ξ ω) i) ⁻¹' sets i =
        {ω | ∀ i < k, pointSpacing (ξ ω) i ∈ A i} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hω i _
        by_cases hi : i ∈ S
        · rw [hAS i hi]
          exact hω i hi
        · rw [hAn i hi]
          exact Set.mem_univ _
      · intro hω i hi
        rw [← hAS i hi]
        exact hω i (Finset.mem_range.1 (hk hi))
    rw [h1, prob_forall_lt_pointSpacing hc hξ h hg hA, ← Finset.prod_subset hk fun i _ hi ↦ by
      rw [hAn i hi, measure_univ]]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hlaw i (hS i hi), hAS i hi]

end Spacings

/-! ### Poisson processes and i.i.d. exponential spacings -/

section Bateman

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}

/-- The points of a stationary Poisson process are finite, with i.i.d. exponential spacings. -/
theorem iid_pointSpacing_of_isPoissonProcess (hc : 0 < c) (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧
      (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P := by
  obtain ⟨ξ', hξ', hg, heq⟩ := exists_good_version hc h
  have hid : IdentDistrib ξ' ξ P P := ⟨hξ'.aemeasurable, h.measurable.aemeasurable, Measure.map_congr heq⟩
  obtain ⟨h1, h2⟩ := iid_pointSpacing_of_good hc hξ' (isPoissonProcess_of_identDistrib hξ' hid h) hg
  have hsp : ∀ n, (fun ω ↦ pointSpacing (ξ' ω) n) =ᵐ[P] fun ω ↦ pointSpacing (ξ ω) n := fun n ↦ by
    filter_upwards [heq] with ω hω
    rw [hω]
  refine ⟨?_, fun n ↦ (h1 n).congr (hsp n).symm, h2.congr hsp⟩
  filter_upwards [heq] with ω hω
  rw [← hω]
  exact (hg ω).ne_top

/-- A simple point process with infinitely many points and i.i.d. exponential spacings is a
stationary Poisson process. -/
theorem isPoissonProcess_of_iid_pointSpacing (hξ : Measurable ξ) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hfin : ∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) (hc : 0 < c)
    (hlaw : ∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P)
    (hind : iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P) : IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.2 hc)
  have := sigmaFinite_lebesgueNNReal
  obtain ⟨Ω₀, _, P₀, η, _, hη⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (c • lebesgueNNReal)
  obtain ⟨hfin', hlaw', hind'⟩ := iid_pointSpacing_of_isPoissonProcess hc hη
  have hs' := ae_isSimplePointMeasure_of_isPoissonProcess hη
  have h1 := hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.2 fun n ↦ (hlaw n).aemeasurable)
  have h2 := hind'.hasLaw_infinitePi hlaw' (aemeasurable_pi_iff.2 fun n ↦ (hlaw' n).aemeasurable)
  have h3 : IdentDistrib (fun ω n ↦ pointSpacing (ξ ω) n) (fun ω n ↦ pointSpacing (η ω) n) P P₀ :=
    ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩
  have h4 := h3.comp measurable_renewalCount
  have hmξ : Measurable fun ω (t : ℝ≥0) ↦ ξ ω (Set.Iic t) :=
    measurable_pi_iff.2 fun t ↦ (Measure.measurable_coe measurableSet_Iic).comp hξ
  have hmη : Measurable fun ω (t : ℝ≥0) ↦ η ω (Set.Iic t) :=
    measurable_pi_iff.2 fun t ↦ (Measure.measurable_coe measurableSet_Iic).comp hη.measurable
  have h5 : (fun ω (t : ℝ≥0) ↦ ξ ω (Set.Iic t)) =ᵐ[P] renewalCount ∘ fun ω n ↦ pointSpacing (ξ ω) n := by
    filter_upwards [hs, hfin] with ω h6 h7
    exact funext fun t ↦ (renewalCount_pointSpacing h6 h7 t).symm
  have h6 : (fun ω (t : ℝ≥0) ↦ η ω (Set.Iic t)) =ᵐ[P₀] renewalCount ∘ fun ω n ↦ pointSpacing (η ω) n := by
    filter_upwards [hs', hfin'] with ω h6 h7
    exact funext fun t ↦ (renewalCount_pointSpacing h6 h7 t).symm
  have h7 : IdentDistrib (fun ω (t : ℝ≥0) ↦ ξ ω (Set.Iic t)) (fun ω (t : ℝ≥0) ↦ η ω (Set.Iic t)) P P₀ :=
    ⟨hmξ.aemeasurable, hmη.aemeasurable,
      (Measure.map_congr h5).trans (h4.map_eq.trans (Measure.map_congr h6).symm)⟩
  refine isPoissonProcess_of_identDistrib hξ (identDistrib_of_monotone_family (U := Set.Iic)
    (fun _ _ hst ↦ Set.Iic_subset_Iic.2 hst) (borel_eq_generateFrom_Iic _) ?_ hξ hη.measurable ?_ ?_ h7) hη
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · filter_upwards [hs] with ω hω n using isSimplePointMeasure_Iic_ne_top hω n
  · filter_upwards [hs'] with ω hω n using isSimplePointMeasure_Iic_ne_top hω n

/-! ### Bateman's theorem -/

/-- [kallenberg2021], Theorem 13.6 (Bateman), without assuming that there are infinitely many
points. In (ii) the process without points is excluded, and in (iii) the points are assumed to be
finite. -/
theorem stationaryPoisson_tfae_of_ne_zero (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    [∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess ξ (c • lebesgueNNReal) P,
      HasStationaryIndepMasses ξ P ∧ ¬ ∀ᵐ ω ∂P, ξ ω = 0,
      (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧
        ∃ c : ℝ, 0 < c ∧ (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
          iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨c, hc, h⟩
    refine ⟨((isPoissonProcess_iff_increments hξ hc).1 h).2.1, fun h0 ↦ ?_⟩
    obtain ⟨ω, h1, h2⟩ := (h0.and (ae_univ_eq_top_of_isPoissonProcess hc h)).exists
    rw [h1] at h2
    simp at h2
  tfae_have 2 → 1 := fun ⟨h1, h2⟩ ↦ exists_isPoissonProcess_of_hasStationaryIndepMasses hξ hs h1 h2
  tfae_have 1 → 3 := by
    rintro ⟨c, hc, h⟩
    obtain ⟨h1, h2, h3⟩ := iid_pointSpacing_of_isPoissonProcess hc h
    exact ⟨h1, c, NNReal.coe_pos.2 hc, h2, h3⟩
  tfae_have 3 → 1 := by
    rintro ⟨hfin, c, hc, h1, h2⟩
    lift c to ℝ≥0 using hc.le
    have hc' : 0 < c := NNReal.coe_pos.1 hc
    exact ⟨c, hc', isPoissonProcess_of_iid_pointSpacing hξ hs hfin hc' h1 h2⟩
  tfae_finish

/-- [kallenberg2021], Theorem 13.6 (Bateman): for a simple point process on `ℝ≥0` with infinitely
many points, equivalent are: (i) it is a stationary Poisson process, of some positive rate; (ii) it
has stationary, independent increments; (iii) its spacings are i.i.d., exponentially distributed. -/
theorem stationaryPoisson_tfae (hξ : Measurable ξ) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hinf : ∀ᵐ ω ∂P, ξ ω Set.univ = ∞) :
    [∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess ξ (c • lebesgueNNReal) P,
      HasStationaryIndepMasses ξ P,
      ∃ c : ℝ, 0 < c ∧ (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
        iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P].TFAE := by
  have hne : ¬ ∀ᵐ ω ∂P, ξ ω = 0 := fun h0 ↦ by
    obtain ⟨ω, h1, h2⟩ := (h0.and hinf).exists
    rw [h1] at h2
    simp at h2
  have hfin : ∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤ := by
    filter_upwards [hs, hinf] with ω h1 h2 using pointTime_ne_top_of_univ_eq_top h1 h2
  have h := stationaryPoisson_tfae_of_ne_zero hξ hs
  tfae_have 1 ↔ 2 := (h.out 1 2).trans (and_iff_left hne)
  tfae_have 1 ↔ 3 := (h.out 1 3).trans (and_iff_right hfin)
  tfae_finish

end Bateman

end Kallenberg.Internal.JumpProcess
