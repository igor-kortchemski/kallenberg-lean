/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EndLimit
-- `import all` for the private `measurableSet_tendsto_atTop_ereal_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.EndLimit
-- `import all` for the private `eval_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedLaw
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Reflection and convergence

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ} {x l r : ℝ}

/-- A subset of `ℝ` whose interior is a bounded open interval has that interval's closure as its own
closure. -/
private lemma closure_eq_Icc_of_interior_eq_Ioo (hI : I.OrdConnected) (hne : (interior I).Nonempty)
    {l r : ℝ} (hint : interior I = Set.Ioo l r) : l < r ∧ closure I = Set.Icc l r := by
  have hlr : l < r := by
    obtain ⟨y, hy⟩ := hne
    rw [hint] at hy
    exact hy.1.trans hy.2
  refine ⟨hlr, ?_⟩
  have hconv : Convex ℝ I := hI.convex
  have h1 : closure (interior I) = closure I :=
    hconv.closure_interior_eq_closure_of_nonempty_interior hne
  rw [hint, closure_Ioo (ne_of_lt hlr)] at h1
  exact h1.symm

/-- A reflecting endpoint of a regular diffusion is not singular for a time-change measure. -/
private lemma not_mem_singularitySet_of_isReflectingPoint
    (hP : IsRegularDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    (hl_mem : l ∈ closure I \ interior I) (hl : IsReflectingPoint P (l : EReal)) :
    l ∉ ν.singularitySet := by
  have hnot_abs : ¬ IsAbsorbingPoint P (l : EReal) :=
    (isReflectingPoint_iff_not_isAbsorbingPoint hP (l : EReal)).1.mp hl
  intro hsing
  exact hnot_abs ((EdgeBehavior.behavior hP hv hl_mem).1.mpr hsing)

/-- For a continuous path in the extended line, being eventually equal to a finite point is
measurable. -/
private lemma measurableSet_eventually_eq_atTop_ereal_coe (l : ℝ) :
    MeasurableSet {u : ContinuousPath EReal | ∀ᶠ t in atTop, u.1 t = (l : EReal)} := by
  let A : ℕ → Set (ContinuousPath EReal) := fun N =>
    {u | ∀ q : ℚ≥0, (N : ℝ≥0) ≤ (q : ℝ≥0) → u.1 (q : ℝ≥0) = (l : EReal)}
  have hA_meas : ∀ N, MeasurableSet (A N) := by
    intro N
    have heq : A N = ⋂ q : ℚ≥0,
        {u : ContinuousPath EReal | (N : ℝ≥0) ≤ (q : ℝ≥0) → u.1 (q : ℝ≥0) = (l : EReal)} := by
      ext u
      simp [A]
    rw [heq]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : (N : ℝ≥0) ≤ (q : ℝ≥0)
    · simp only [hq, true_implies]
      have hev : Measurable fun u : ContinuousPath EReal => u.1 (q : ℝ≥0) :=
        (measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe
      exact hev (measurableSet_singleton (l : EReal))
    · have hset : {u : ContinuousPath EReal | (N : ℝ≥0) ≤ (q : ℝ≥0) →
          u.1 (q : ℝ≥0) = (l : EReal)} = Set.univ := by
        ext u
        simp [hq]
      rw [hset]
      exact MeasurableSet.univ
  have heq : {u : ContinuousPath EReal | ∀ᶠ t in atTop, u.1 t = (l : EReal)} = ⋃ N : ℕ, A N := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · intro hN
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hN
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, fun q hq => ha (q : ℝ≥0) (le_trans hN hq)⟩
    · rintro ⟨N, hN⟩
      rw [Filter.eventually_atTop]
      refine ⟨(N : ℝ≥0), fun t ht => ?_⟩
      let S : Set ℝ≥0 := {t : ℝ≥0 | u.1 t = (l : EReal)}
      have hSclosed : IsClosed S := isClosed_singleton.preimage u.2
      have htS : t ∈ S := by
        rw [← hSclosed.closure_eq]
        rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 hU
        have hm_lt : max (N : ℝ) ((t : ℝ) - δ / 2) < (t : ℝ) + δ / 2 := by
          have hNt : (N : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
          refine max_lt ?_ ?_
          · linarith
          · linarith
        obtain ⟨q₀, hq₁, hq₂⟩ := exists_rat_btwn hm_lt
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hq0R : (0 : ℝ) ≤ (q₀ : ℝ) := (hN0.trans (le_max_left _ _)).trans hq₁.le
        have hq0 : (0 : ℚ) ≤ q₀ := by exact_mod_cast hq0R
        let q : ℚ≥0 := ⟨q₀, hq0⟩
        have hqR : ((q : ℝ≥0) : ℝ) = (q₀ : ℝ) := rfl
        have hq_ge : (N : ℝ≥0) ≤ (q : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, hqR]
          exact (le_max_left _ _).trans hq₁.le
        refine ⟨(q : ℝ≥0), ?_, ?_⟩
        · apply hδball
          rw [Metric.mem_ball, NNReal.dist_eq, hqR, abs_lt]
          constructor
          · have : (t : ℝ) - δ / 2 < (q₀ : ℝ) := (le_max_right _ _).trans_lt hq₁
            linarith
          · linarith
        · exact hN q hq_ge
      exact htS
  rw [heq]
  exact MeasurableSet.iUnion hA_meas

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1)`, for a bounded interval with endpoints `l < r`:
if `l` is reflecting and `r` is inaccessible, then `X_t → r` almost surely. -/
theorem ae_tendsto_of_isReflectingPoint_of_not_isAccessiblePoint {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto ω.1 atTop (𝓝 (r : EReal)) := by
  obtain ⟨hlr, hcl⟩ := closure_eq_Icc_of_interior_eq_Ioo hP.ordConnected hP.nonempty_interior hI
  have hl_mem_cl : l ∈ closure I := by rw [hcl]; exact ⟨le_rfl, hlr.le⟩
  have hl_not_int : l ∉ interior I := by rw [hI]; exact fun h => (lt_irrefl l) h.1
  have hl_end : l ∈ closure I \ interior I := ⟨hl_mem_cl, hl_not_int⟩
  have hr_mem_cl : r ∈ closure I := by rw [hcl]; exact ⟨hlr.le, le_rfl⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_isSpeedMeasure hP hs
  have hv : IsTimeChangeMeasure I P ν := hν.toIsTimeChangeMeasure
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  have hfact := SpeedSupport.facts hbase
  have hl_not_sing : l ∉ ν.singularitySet :=
    not_mem_singularitySet_of_isReflectingPoint hP hv hl_end hl
  have hr_not_mem : (r : EReal) ∉ ((↑) '' I : Set EReal) := by
    rintro ⟨y, hyI, hyr⟩
    have hyr' : y = r := EReal.coe_injective hyr
    obtain ⟨x₀, hx₀⟩ := hP.nonempty_interior
    exact hr ⟨x₀, hx₀, hP.measure_firstHitTime_ne_zero x₀ hx₀ r (hyr' ▸ hyI)⟩
  have hr_abs : IsAbsorbingPoint P (r : EReal) := hP.ae_eq_of_notMem (r : EReal) hr_not_mem
  have hd : ∀ y : ℝ, (y : EReal) = (⊥ : EReal) ∨ (y : EReal) = (r : EReal) →
      y ∈ closure I ∧ IsAbsorbingPoint P (y : EReal) := by
    intro y hy
    rcases hy with hbot | hr'
    · exact absurd hbot (EReal.coe_ne_bot y)
    · have hyr : y = r := EReal.coe_injective hr'
      rw [hyr]
      exact ⟨hr_mem_cl, hr_abs⟩
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (⊥ : EReal) (r : EReal) := by
    intro y hysing hyIoo
    have hycl : y ∈ closure I := hfact.2.2.2.1 hysing
    rw [hcl] at hycl
    have hy_lt_r : y < r := EReal.coe_lt_coe_iff.1 hyIoo.2
    rcases hycl.1.eq_or_lt with hyl_eq | hyl_lt
    · rw [← hyl_eq] at hysing
      exact hl_not_sing hysing
    · have hyint : y ∈ interior I := by rw [hI]; exact ⟨hyl_lt, hy_lt_r⟩
      exact Set.disjoint_left.1 hfact.2.2.1 hyint hysing
  obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
  have hterm := EndLimit.terminal hP hv (x := x) (a := (⊥ : EReal)) (b := (r : EReal))
    bot_le (by rw [hcl] at hx; exact EReal.coe_le_coe_iff.2 hx.2) hd hc hW
  have haeW : ∀ᵐ w ∂W x, Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (r : EReal)) := by
    filter_upwards [hterm, BrownianLevels.start hW x] with w hterm hlevel
    dsimp only at hterm
    have hH_fin : firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal)) < ⊤ := by
      obtain ⟨t, ht⟩ := hlevel.2.2 r
      have hle : firstHitTime (r : EReal) (fun q => (w.1 q : EReal)) ≤ (t : WithTop ℝ≥0) := by
        unfold firstHitTime
        exact sInf_le ⟨t, by simp [ht], rfl⟩
      exact (min_le_right _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
    have hHne : firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal)) ≠ ⊤ :=
      ne_of_lt hH_fin
    have htend := (hterm hHne).1
    obtain ⟨s, hsH⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hs_untop : (firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal))).untopD 0 = s := by
      rw [← hsH, WithTop.untopD_coe]
    have hval : (w.1 s : EReal) = (⊥ : EReal) ∨ (w.1 s : EReal) = (r : EReal) :=
      TraceExit.eval_pair (a := (⊥ : EReal)) (b := (r : EReal))
        (u := fun t : ℝ≥0 => (w.1 t : EReal)) (continuous_coe_real_ereal.comp w.2)
        (t := s) (h := hsH.symm)
    have hval_r : w.1 s = r := by
      rcases hval with h | h
      · exact absurd h (EReal.coe_ne_bot (w.1 s))
      · exact EReal.coe_injective h
    rwa [hs_untop, hval_r] at htend
  have hlaw := NaturalClock.law hv hbase hW hx
  have hmeas := measurableSet_tendsto_atTop_ereal_coe r
  rw [hlaw]
  exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hmeas).2 haeW

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1]`, for a bounded interval with endpoints `l < r`:
if `l` is reflecting and `r` is accessible and absorbing, then almost surely `X_t = r` for all large
`t`. -/
theorem OneMirror.right {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x l r : ℝ}
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hi : interior I = Set.Ioo l r)
    (hl : IsReflectingPoint P l) (hr : IsAbsorbingPoint P r) (hx : x ∈ closure I)
    (ha : IsAccessiblePoint I P r) :
    ∀ᵐ w ∂P (x : EReal), ∀ᶠ t in atTop, w.1 t = (r : EReal) := by
  obtain ⟨hlr, hcl⟩ := closure_eq_Icc_of_interior_eq_Ioo hp.ordConnected hp.nonempty_interior hi
  have hl_mem_cl : l ∈ closure I := by rw [hcl]; exact ⟨le_rfl, hlr.le⟩
  have hl_not_int : l ∉ interior I := by rw [hi]; exact fun h => (lt_irrefl l) h.1
  have hl_end : l ∈ closure I \ interior I := ⟨hl_mem_cl, hl_not_int⟩
  have hr_mem_cl : r ∈ closure I := by rw [hcl]; exact ⟨hlr.le, le_rfl⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_isSpeedMeasure hp hs
  have hv : IsTimeChangeMeasure I P ν := hν.toIsTimeChangeMeasure
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  have hfact := SpeedSupport.facts hbase
  have hl_not_sing : l ∉ ν.singularitySet :=
    not_mem_singularitySet_of_isReflectingPoint hp hv hl_end hl
  have hd : ∀ y : ℝ, (y : EReal) = (⊥ : EReal) ∨ (y : EReal) = (r : EReal) →
      y ∈ closure I ∧ IsAbsorbingPoint P (y : EReal) := by
    intro y hy
    rcases hy with hbot | hr'
    · exact absurd hbot (EReal.coe_ne_bot y)
    · have hyr : y = r := EReal.coe_injective hr'
      rw [hyr]
      exact ⟨hr_mem_cl, hr⟩
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (⊥ : EReal) (r : EReal) := by
    intro y hysing hyIoo
    have hycl : y ∈ closure I := hfact.2.2.2.1 hysing
    rw [hcl] at hycl
    have hy_lt_r : y < r := EReal.coe_lt_coe_iff.1 hyIoo.2
    rcases hycl.1.eq_or_lt with hyl_eq | hyl_lt
    · rw [← hyl_eq] at hysing
      exact hl_not_sing hysing
    · have hyint : y ∈ interior I := by rw [hi]; exact ⟨hyl_lt, hy_lt_r⟩
      exact Set.disjoint_left.1 hfact.2.2.1 hyint hysing
  obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
  have hterm := EndLimit.terminal hp hv (x := x) (a := (⊥ : EReal)) (b := (r : EReal))
    bot_le (by rw [hcl] at hx; exact EReal.coe_le_coe_iff.2 hx.2) hd hc hW
  have haeW : ∀ᵐ w ∂W x, ∀ᶠ t in atTop, (TraceContinuity.changed ν w).1 t = (r : EReal) := by
    filter_upwards [hterm, BrownianLevels.start hW x] with w hterm hlevel
    dsimp only at hterm
    have hH_fin : firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal)) < ⊤ := by
      obtain ⟨t, ht⟩ := hlevel.2.2 r
      have hle : firstHitTime (r : EReal) (fun q => (w.1 q : EReal)) ≤ (t : WithTop ℝ≥0) := by
        unfold firstHitTime
        exact sInf_le ⟨t, by simp [ht], rfl⟩
      exact (min_le_right _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
    have hHne : firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal)) ≠ ⊤ :=
      ne_of_lt hH_fin
    have hevent := (hterm hHne).2
    obtain ⟨s, hsH⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hs_untop : (firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal))).untopD 0 = s := by
      rw [← hsH, WithTop.untopD_coe]
    have hval : (w.1 s : EReal) = (⊥ : EReal) ∨ (w.1 s : EReal) = (r : EReal) :=
      TraceExit.eval_pair (a := (⊥ : EReal)) (b := (r : EReal))
        (u := fun t : ℝ≥0 => (w.1 t : EReal)) (continuous_coe_real_ereal.comp w.2)
        (t := s) (h := hsH.symm)
    have hval_r : w.1 s = r := by
      rcases hval with h | h
      · exact absurd h (EReal.coe_ne_bot (w.1 s))
      · exact EReal.coe_injective h
    have hwe : w.1 ((firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal))).untopD 0) = r := by
      rw [hs_untop]
      exact hval_r
    have hacc : IsAccessiblePoint I P
        (w.1 ((firstHitTimePair (⊥ : EReal) (r : EReal) (fun t => (w.1 t : EReal))).untopD 0) : EReal) := by
      rw [hwe]
      exact ha
    have hfin := hevent hacc
    rwa [hwe] at hfin
  have hlaw := NaturalClock.law hv hbase hW hx
  have hmeas := measurableSet_eventually_eq_atTop_ereal_coe r
  rw [hlaw]
  exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hmeas).2 haeW

end Kallenberg.Internal.OneDimensionalDiffusions
