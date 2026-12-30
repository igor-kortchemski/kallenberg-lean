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
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
-- `import all` for the private `firstHitTime_lt_iff_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.FiniteGreen
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianGreen
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Order.Real

/-! # Auxiliary results: Two inaccessible ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {W : Kernel ℝ (ContinuousPath ℝ)} {x l r : ℝ}

/-! ### Elementary facts on the interval and its endpoints -/

/-- A regular diffusion has a nonempty interior, so `(l, r)` is nonempty. -/
private lemma lt_of_interior_eq_Ioo (hP : IsRegularDiffusion I P) (hi : interior I = Set.Ioo l r) :
    l < r := by
  obtain ⟨z, hz⟩ := hP.nonempty_interior
  rw [hi] at hz
  exact hz.1.trans hz.2

/-- An order-connected set with nonempty interior `(l, r)` is contained in `[l, r]`. -/
private lemma subset_Icc_of_interior_eq_Ioo (hI : I.OrdConnected) (hne : (interior I).Nonempty)
    (hi : interior I = Set.Ioo l r) : I ⊆ Set.Icc l r := by
  intro y hy
  obtain ⟨z, hzint⟩ := hne
  have hzI : z ∈ I := interior_subset hzint
  have hz : l < z ∧ z < r := by rwa [hi] at hzint
  constructor
  · by_contra hyl
    have hyl' : y < l := not_le.1 hyl
    have hsub : Set.Ioo y z ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hI.out hy hzI)
    let w : ℝ := (y + l) / 2
    have hyw : y < w := by dsimp [w]; linarith
    have hwl : w < l := by dsimp [w]; linarith
    have hwz : w < z := hwl.trans hz.1
    have hwint : w ∈ interior I := interior_maximal hsub isOpen_Ioo ⟨hyw, hwz⟩
    rw [hi] at hwint
    exact (not_lt_of_ge hwint.1.le) hwl
  · by_contra hyr
    have hyr' : r < y := not_le.1 hyr
    have hsub : Set.Ioo z y ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hI.out hzI hy)
    let w : ℝ := (r + y) / 2
    have hzw : z < w := by dsimp [w]; linarith
    have hwr : r < w := by dsimp [w]; linarith
    have hwy : w < y := by dsimp [w]; linarith
    have hwint : w ∈ interior I := interior_maximal hsub isOpen_Ioo ⟨hzw, hwy⟩
    rw [hi] at hwint
    exact (not_lt_of_ge hwint.2.le) hwr

/-- The closure of an order-connected set with interior `(l, r)` is `[l, r]`. -/
private lemma closure_eq_Icc_of_interior_eq_Ioo (hI : I.OrdConnected) (hne : (interior I).Nonempty)
    (hi : interior I = Set.Ioo l r) : closure I = Set.Icc l r := by
  have hlr : l < r := by
    obtain ⟨z, hz⟩ := hne
    rw [hi] at hz
    exact hz.1.trans hz.2
  apply Set.Subset.antisymm
  · exact closure_minimal (subset_Icc_of_interior_eq_Ioo hI hne hi) isClosed_Icc
  · rw [← closure_Ioo hlr.ne, ← hi]
    exact closure_mono interior_subset

/-- An inaccessible finite endpoint of the interval is absorbing. -/
private lemma isAbsorbingPoint_of_not_isAccessiblePoint (hP : IsRegularDiffusion I P) {e : ℝ}
    (he : ¬ IsAccessiblePoint I P (e : EReal)) : IsAbsorbingPoint P (e : EReal) := by
  have hnotI : e ∉ I := by
    intro heI
    obtain ⟨x0, hx0⟩ := hP.nonempty_interior
    exact he ⟨x0, hx0, hP.measure_firstHitTime_ne_zero x0 hx0 e heI⟩
  have hnotco : (e : EReal) ∉ ((↑) '' I : Set EReal) := by
    rintro ⟨y, hyI, hye⟩
    exact hnotI (EReal.coe_injective hye ▸ hyI)
  exact hP.ae_eq_of_notMem (e : EReal) hnotco

/-! ### Measurability of limiting events -/

/-- Eventual membership in a closed set for a continuous nonnegative-time path can be tested at the
nonnegative rational times after a cutoff. -/
private lemma eventually_mem_iff_nnrat {S : Type*} [TopologicalSpace S]
    {u : ℝ≥0 → S} (hu : Continuous u) {C : Set S} (hC : IsClosed C) :
    (∀ᶠ t in atTop, u t ∈ C) ↔ ∃ N : ℕ, ∀ q : ℚ≥0, (N : ℝ≥0) ≤ (q : ℝ≥0) → u (q : ℝ≥0) ∈ C := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge a
    exact ⟨N, fun q hq ↦ ha (q : ℝ≥0) (hN.trans hq)⟩
  · rintro ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨(N : ℝ≥0), fun t ht ↦ ?_⟩
    have hclosed : IsClosed {t : ℝ≥0 | u t ∈ C} := hC.preimage hu
    have ht_closure : t ∈ closure {s : ℝ≥0 | u s ∈ C} := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      let a : ℝ := max (N : ℝ) ((t : ℝ) - ε / 2)
      have halt : a < (t : ℝ) + ε / 2 := by
        have hNt : (N : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
        dsimp [a]
        exact max_lt (by linarith) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn halt
      have hq0R : 0 ≤ (q : ℝ) := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hai : (N : ℝ) ≤ a := le_max_left _ _
        exact le_of_lt (lt_of_le_of_lt (hN0.trans hai) hq1)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
      let qn : ℚ≥0 := ⟨q, hq0⟩
      have hqR : ((qn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
      have hq1' : (t : ℝ) - ε / 2 < (q : ℝ) := by
        have := le_max_right (N : ℝ) ((t : ℝ) - ε / 2)
        linarith
      refine ⟨(qn : ℝ≥0), ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, NNReal.dist_eq, hqR, abs_lt]
        have := le_max_right (N : ℝ) ((t : ℝ) - ε / 2)
        have hq2' : (q : ℝ) < (t : ℝ) + ε / 2 := hq2
        constructor <;> linarith
      · apply hN qn
        rw [← NNReal.coe_le_coe, hqR]
        have hNcast : ((N : ℝ≥0) : ℝ) = (N : ℝ) := by simp
        have := le_max_left (N : ℝ) ((t : ℝ) - ε / 2)
        linarith
    rw [hclosed.closure_eq] at ht_closure
    exact ht_closure

/-- Eventual membership in a closed set for a continuous path in a T1 space is measurable. -/
private lemma measurableSet_eventually_mem {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {C : Set S} (hC : IsClosed C) :
    MeasurableSet {u : ContinuousPath S | ∀ᶠ t in atTop, u.1 t ∈ C} := by
  have heq : {u : ContinuousPath S | ∀ᶠ t in atTop, u.1 t ∈ C} =
      ⋃ N : ℕ, ⋂ q : ℚ≥0, {u : ContinuousPath S | (N : ℝ≥0) ≤ (q : ℝ≥0) → u.1 (q : ℝ≥0) ∈ C} := by
    ext u
    simpa using eventually_mem_iff_nnrat u.2 hC
  rw [heq]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun q ↦ ?_
  by_cases hq : (N : ℝ≥0) ≤ (q : ℝ≥0)
  · simp only [hq, true_implies]
    have hm : Measurable fun u : ContinuousPath S ↦ u.1 (q : ℝ≥0) :=
      (measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe
    exact hm hC.measurableSet
  · have hset : {u : ContinuousPath S | (N : ℝ≥0) ≤ (q : ℝ≥0) → u.1 (q : ℝ≥0) ∈ C} = Set.univ := by
      ext u
      simp [hq]
    rw [hset]
    exact MeasurableSet.univ

/-- Eventual equality to a finite point for a continuous path in the extended line is measurable. -/
private lemma measurableSet_eventuallyEq_atTop_coe (e : ℝ) :
    MeasurableSet {u : ContinuousPath EReal | ∀ᶠ t in atTop, u.1 t = (e : EReal)} := by
  have h := measurableSet_eventually_mem (S := EReal) (C := ({(e : EReal)} : Set EReal)) isClosed_singleton
  simpa using h

/-- The two forms of the limit event at a finite endpoint are both measurable. -/
private lemma measurableSet_limEvent (e : ℝ) :
    MeasurableSet {u : ContinuousPath EReal |
      if IsAccessiblePoint I P (e : EReal) then ∀ᶠ t in atTop, u.1 t = (e : EReal)
        else Tendsto u.1 atTop (𝓝 (e : EReal))} := by
  by_cases h : IsAccessiblePoint I P (e : EReal)
  · have heq : {u : ContinuousPath EReal | if IsAccessiblePoint I P (e : EReal) then
        ∀ᶠ t in atTop, u.1 t = (e : EReal) else Tendsto u.1 atTop (𝓝 (e : EReal))} =
        {u : ContinuousPath EReal | ∀ᶠ t in atTop, u.1 t = (e : EReal)} := by
      ext u
      simp [h]
    rw [heq]
    exact measurableSet_eventuallyEq_atTop_coe e
  · have heq : {u : ContinuousPath EReal | if IsAccessiblePoint I P (e : EReal) then
        ∀ᶠ t in atTop, u.1 t = (e : EReal) else Tendsto u.1 atTop (𝓝 (e : EReal))} =
        {u : ContinuousPath EReal | Tendsto u.1 atTop (𝓝 (e : EReal))} := by
      ext u
      simp [h]
    rw [heq]
    exact measurableSet_tendsto_atTop_ereal_coe e

/-! ### Hitting times of real paths -/

/-- The first hitting time of a real level by a continuous real path is measurable. -/
private lemma measurable_firstHitTime_real (y : ℝ) :
    Measurable fun w : ContinuousPath ℝ ↦ firstHitTime y w.1 := by
  have h := (HitEvents.stop (S := ℝ) (D := {y}) isClosed_singleton).measurable'
  convert h using 1
  funext w
  simp [firstHitTime, debut]

/-- The event that a real path reaches one level before another is measurable. -/
private lemma measurableSet_firstHitTime_lt_real (a b : ℝ) :
    MeasurableSet {w : ContinuousPath ℝ | firstHitTime a w.1 < firstHitTime b w.1} :=
  measurableSet_lt (measurable_firstHitTime_real a) (measurable_firstHitTime_real b)

/-! ### Terminal event and limiting probabilities -/

/-- If a path has a limit `e'` that is either accessible and eventually attained or inaccessible,
then its terminal event at `e` is equivalent to `e' = e`. -/
private lemma limEvent_iff_of_terminal {e e' : ℝ} {u : ℝ≥0 → EReal}
    (htend : Tendsto u atTop (𝓝 (e' : EReal)))
    (heq : IsAccessiblePoint I P (e' : EReal) → ∀ᶠ t in atTop, u t = (e' : EReal)) :
    (if IsAccessiblePoint I P (e : EReal) then ∀ᶠ t in atTop, u t = (e : EReal)
      else Tendsto u atTop (𝓝 (e : EReal))) ↔ e' = e := by
  by_cases hacc : IsAccessiblePoint I P (e : EReal)
  · rw [ite_eq_left hacc]
    constructor
    · intro h
      have hte : Tendsto u atTop (𝓝 (e : EReal)) := tendsto_nhds_of_eventually_eq h
      exact EReal.coe_injective (tendsto_nhds_unique htend hte)
    · intro he'
      subst e'
      exact heq hacc
  · rw [ite_eq_right hacc]
    constructor
    · intro hte
      exact EReal.coe_injective (tendsto_nhds_unique htend hte)
    · intro he'
      subst e'
      exact htend

/-- For a Brownian motion started in `[l, r]`, the probabilities of hitting `l` before `r` and `r`
before `l` are `(r - x)/(r - l)` and `(x - l)/(r - l)`. -/
private lemma brownian_hit_probabilities (hW : IsRealBrownianFamily W) (hlr : l < r) (hxl : l ≤ x) (hxr : x ≤ r) :
    (W x) {w : ContinuousPath ℝ | firstHitTime l w.1 < firstHitTime r w.1} =
        ENNReal.ofReal ((r - x) / (r - l)) ∧
      (W x) {w : ContinuousPath ℝ | firstHitTime r w.1 < firstHitTime l w.1} =
        ENNReal.ofReal ((x - l) / (r - l)) := by
  have : IsProbabilityMeasure (W x) :=
    (isTranslationFamily_of_isRealBrownianFamily hW).isMarkovKernel.isProbabilityMeasure x
  let A_r : Set (ContinuousPath ℝ) := {w | firstHitTime r w.1 < firstHitTime l w.1}
  let A_l : Set (ContinuousPath ℝ) := {w | firstHitTime l w.1 < firstHitTime r w.1}
  have hAr_meas : MeasurableSet A_r := measurableSet_firstHitTime_lt_real r l
  have hup : (W x).real A_r = (x - l) / (r - l) := FiniteGreen.upper hW hlr hxl hxr
  have hAr_eq : (W x) A_r = ENNReal.ofReal ((x - l) / (r - l)) := by
    rw [← ofReal_measureReal (measure_ne_top (W x) A_r), hup]
  refine ⟨?_, hAr_eq⟩
  have hAl_compl : A_l =ᵐ[W x] A_rᶜ := by
    filter_upwards [BrownianLevels.start hW x] with w hstart
    have hfin : firstHitTime l w.1 < ⊤ := by
      obtain ⟨t, ht⟩ := hstart.2.2 l
      have hmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s | w.1 s = l} :=
        ⟨t, ht, rfl⟩
      exact (sInf_le hmem).trans_lt (WithTop.coe_lt_top t)
    have hne : firstHitTime l w.1 ≠ firstHitTime r w.1 := by
      intro heq
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
      have hrt : firstHitTime r w.1 = (t : WithTop ℝ≥0) := by
        rw [← heq]
        exact ht.symm
      have hwl : w.1 t = l := ((firstHitTime_eq_coe_iff w.2 l t).1 ht.symm).1
      have hwr : w.1 t = r := ((firstHitTime_eq_coe_iff w.2 r t).1 hrt).1
      exact hlr.ne (hwl.symm.trans hwr)
    apply propext
    change (firstHitTime l w.1 < firstHitTime r w.1) ↔ ¬ (firstHitTime r w.1 < firstHitTime l w.1)
    constructor
    · exact not_lt_of_gt
    · intro hnot
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne
  have hreal_Al : (W x).real A_l = (W x).real A_rᶜ := measureReal_congr hAl_compl
  have hcompl : (W x).real A_r + (W x).real A_rᶜ = (W x).real Set.univ :=
    measureReal_add_measureReal_compl hAr_meas
  have huniv : (W x).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have hArc : (W x).real A_rᶜ = 1 - (x - l) / (r - l) := by
    linarith
  have hAl_real : (W x).real A_l = (r - x) / (r - l) := by
    rw [hreal_Al, hArc]
    field_simp [show r - l ≠ 0 by linarith]
    ring
  rw [← ofReal_measureReal (measure_ne_top (W x) A_l), hAl_real]

/-- General form of the two-endpoint splitting in [kallenberg2021], Theorem 33.15, case `(0, 1)`,
for a bounded interval `(l, r)` with both endpoints absorbing: for each endpoint `e`, the limit
event at `e` has the exit probability of `[l, r]`. -/
theorem SplitLimit.split (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    (hi : interior I = Set.Ioo l r) (hl : IsAbsorbingPoint P l) (hr : IsAbsorbingPoint P r)
    (hx : x ∈ closure I) : ∀ e ∈ ({l, r} : Set ℝ),
      P (x : EReal) {ω | if IsAccessiblePoint I P e then ∀ᶠ t in atTop, ω.1 t = e
        else Tendsto ω.1 atTop (𝓝 (e : EReal))} =
      ENNReal.ofReal (if e = l then (r - x) / (r - l) else (x - l) / (r - l)) := by
  intro e he
  have hlr : l < r := lt_of_interior_eq_Ioo hp hi
  have hcl : closure I = Set.Icc l r :=
    closure_eq_Icc_of_interior_eq_Ioo hp.ordConnected hp.nonempty_interior hi
  have hxIcc : l ≤ x ∧ x ≤ r := by
    have hx' := hx
    rw [hcl] at hx'
    exact ⟨hx'.1, hx'.2⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_isSpeedMeasure hp hs
  have hv : IsTimeChangeMeasure I P ν := hν.toIsTimeChangeMeasure
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
  have hlaw : P (x : EReal) = (W x).map (TraceContinuity.changed ν) :=
    NaturalClock.law hv hbase hW hx
  have hd : ∀ y : ℝ, (y : EReal) = (l : EReal) ∨ (y : EReal) = (r : EReal) →
      y ∈ closure I ∧ IsAbsorbingPoint P (y : EReal) := by
    intro y hy
    rcases hy with hyl | hyr
    · have hy_eq : y = l := EReal.coe_injective hyl
      subst y
      exact ⟨by rw [hcl]; exact ⟨le_rfl, hlr.le⟩, hl⟩
    · have hy_eq : y = r := EReal.coe_injective hyr
      subst y
      exact ⟨by rw [hcl]; exact ⟨hlr.le, le_rfl⟩, hr⟩
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (l : EReal) (r : EReal) := by
    intro y hySing hyIoo
    have hyint : y ∈ interior I := by
      rw [hi]
      exact ⟨EReal.coe_lt_coe_iff.1 hyIoo.1, EReal.coe_lt_coe_iff.1 hyIoo.2⟩
    exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hyint hySing
  have hterm := EndLimit.terminal hp hv (EReal.coe_le_coe_iff.2 hxIcc.1) (EReal.coe_le_coe_iff.2 hxIcc.2) hd hc hW
  have hae : ∀ᵐ w ∂W x,
      (let H := firstHitTimePair (l : EReal) (r : EReal) (fun t => (w.1 t : EReal))
       H < ⊤ ∧
       (H ≠ ⊤ → Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (w.1 (H.untopD 0) : EReal)) ∧
          (IsAccessiblePoint I P (w.1 (H.untopD 0) : EReal) → ∀ᶠ t in atTop,
            (TraceContinuity.changed ν w).1 t = (w.1 (H.untopD 0) : EReal))) ∧
       (w.1 (H.untopD 0) = l ∨ w.1 (H.untopD 0) = r)) := by
    filter_upwards [hterm, BrownianLevels.start hW x] with w hw hstart
    let H := firstHitTimePair (l : EReal) (r : EReal) (fun t => (w.1 t : EReal))
    have hHlt : H < ⊤ := by
      obtain ⟨t, ht⟩ := hstart.2.2 l
      have hle : firstHitTime (l : EReal) (fun t => (w.1 t : EReal)) ≤ (t : WithTop ℝ≥0) :=
        sInf_le ⟨t, by simpa using ht, rfl⟩
      exact (min_le_left _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
    refine ⟨hHlt, hw, ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hHlt)
    have hHt : H = (t : WithTop ℝ≥0) := ht.symm
    have hval := TraceExit.eval_pair (a := (l : EReal)) (b := (r : EReal))
      (u := fun s : ℝ≥0 => (w.1 s : EReal)) (continuous_coe_real_ereal.comp w.2) (t := t) hHt
    have hHuntop : H.untopD 0 = t := by rw [hHt, WithTop.untopD_coe]
    rw [hHuntop]
    rcases hval with h | h
    · left
      exact EReal.coe_injective h
    · right
      exact EReal.coe_injective h
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he : e = l ∨ e = r) with hel | her
  · subst e
    -- endpoint `l`
    have hif : (if l = l then (r - x) / (r - l) else (x - l) / (r - l)) = (r - x) / (r - l) := by
      rw [ite_eq_left rfl]
    rw [hif]
    let E_l : Set (ContinuousPath EReal) := {ω | if IsAccessiblePoint I P (l : EReal) then
      ∀ᶠ t in atTop, ω.1 t = (l : EReal) else Tendsto ω.1 atTop (𝓝 (l : EReal))}
    let A_l : Set (ContinuousPath ℝ) := {w | firstHitTime l w.1 < firstHitTime r w.1}
    have hE_meas : MeasurableSet E_l := measurableSet_limEvent (P := P) (I := I) l
    have hmap : P (x : EReal) E_l = (W x) ((TraceContinuity.changed ν) ⁻¹' E_l) := by
      rw [hlaw, Measure.map_apply (TraceContinuity.meas ν) hE_meas]
    have hcongr : (TraceContinuity.changed ν) ⁻¹' E_l =ᵐ[W x] A_l := by
      filter_upwards [hae] with w hw
      rcases hw with ⟨hHlt, hterm_w, hval⟩
      let H := firstHitTimePair (l : EReal) (r : EReal) (fun t => (w.1 t : EReal))
      have htend := (hterm_w (ne_of_lt hHlt)).1
      have heq := (hterm_w (ne_of_lt hHlt)).2
      have hiff1 : (TraceContinuity.changed ν w ∈ E_l) ↔ w.1 (H.untopD 0) = l := by
        exact limEvent_iff_of_terminal (P := P) (I := I) htend heq
      have hiff2 : w.1 (H.untopD 0) = l ↔ w ∈ A_l := by
        change w.1 (H.untopD 0) = l ↔ firstHitTime l w.1 < firstHitTime r w.1
        have hpair_eq : H = firstHitTimePair l r w.1 := by
          dsimp [H]
          simp only [firstHitTimePair, BrownianGreen.firstHitTime_coe]
        have hrealH : firstHitTimePair l r w.1 < ⊤ := by rwa [← hpair_eq]
        have hpair_comm : firstHitTimePair r l w.1 = firstHitTimePair l r w.1 := by
          simp only [firstHitTimePair, min_comm]
        have hiff : firstHitTime l w.1 < firstHitTime r w.1 ↔
            firstHitTimePair l r w.1 < ⊤ ∧ w.1 ((firstHitTimePair l r w.1).untopD 0) = l := by
          have h := firstHitTime_lt_iff_pair (u := w.1) (a := r) (b := l) w.2 (ne_of_gt hlr)
          rwa [hpair_comm] at h
        rw [hiff]
        simp only [hrealH, true_and]
        rw [← hpair_eq]
      rw [Set.mem_preimage]
      exact propext (hiff1.trans hiff2)
    have hprob := (brownian_hit_probabilities hW hlr hxIcc.1 hxIcc.2).1
    calc P (x : EReal) E_l = (W x) ((TraceContinuity.changed ν) ⁻¹' E_l) := hmap
      _ = (W x) A_l := measure_congr hcongr
      _ = ENNReal.ofReal ((r - x) / (r - l)) := hprob
  · subst e
    -- endpoint `r`
    have hif : (if r = l then (r - x) / (r - l) else (x - l) / (r - l)) = (x - l) / (r - l) := by
      rw [ite_eq_right (ne_of_gt hlr)]
    rw [hif]
    let E_r : Set (ContinuousPath EReal) := {ω | if IsAccessiblePoint I P (r : EReal) then
      ∀ᶠ t in atTop, ω.1 t = (r : EReal) else Tendsto ω.1 atTop (𝓝 (r : EReal))}
    let A_r : Set (ContinuousPath ℝ) := {w | firstHitTime r w.1 < firstHitTime l w.1}
    have hE_meas : MeasurableSet E_r := measurableSet_limEvent (P := P) (I := I) r
    have hmap : P (x : EReal) E_r = (W x) ((TraceContinuity.changed ν) ⁻¹' E_r) := by
      rw [hlaw, Measure.map_apply (TraceContinuity.meas ν) hE_meas]
    have hcongr : (TraceContinuity.changed ν) ⁻¹' E_r =ᵐ[W x] A_r := by
      filter_upwards [hae] with w hw
      rcases hw with ⟨hHlt, hterm_w, hval⟩
      let H := firstHitTimePair (l : EReal) (r : EReal) (fun t => (w.1 t : EReal))
      have htend := (hterm_w (ne_of_lt hHlt)).1
      have heq := (hterm_w (ne_of_lt hHlt)).2
      have hiff1 : (TraceContinuity.changed ν w ∈ E_r) ↔ w.1 (H.untopD 0) = r := by
        exact limEvent_iff_of_terminal (P := P) (I := I) htend heq
      have hiff2 : w.1 (H.untopD 0) = r ↔ w ∈ A_r := by
        change w.1 (H.untopD 0) = r ↔ firstHitTime r w.1 < firstHitTime l w.1
        have hpair_eq : H = firstHitTimePair l r w.1 := by
          dsimp [H]
          simp only [firstHitTimePair, BrownianGreen.firstHitTime_coe]
        have hrealH : firstHitTimePair l r w.1 < ⊤ := by rwa [← hpair_eq]
        rw [firstHitTime_lt_iff_pair (u := w.1) (a := l) (b := r) w.2 (ne_of_lt hlr)]
        simp only [hrealH, true_and]
        rw [← hpair_eq]
      rw [Set.mem_preimage]
      exact propext (hiff1.trans hiff2)
    have hprob := (brownian_hit_probabilities hW hlr hxIcc.1 hxIcc.2).2
    calc P (x : EReal) E_r = (W x) ((TraceContinuity.changed ν) ⁻¹' E_r) := hmap
      _ = (W x) A_r := measure_congr hcongr
      _ = ENNReal.ofReal ((x - l) / (r - l)) := hprob

/-- [kallenberg2021], Theorem 33.15, case `(0, 1)`, for a bounded interval with endpoints `l < r`:
if both are inaccessible, then `X_t → l` or `X_t → r`, with the probabilities `(r - x) / (r - l)`
and `(x - l) / (r - l)`. -/
theorem measure_tendsto_of_not_isAccessiblePoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : ¬ IsAccessiblePoint I P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ} (hx : x ∈ closure I) :
    P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (l : EReal))} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (r : EReal))} = ENNReal.ofReal ((x - l) / (r - l)) := by
  have hl' : IsAbsorbingPoint P (l : EReal) := isAbsorbingPoint_of_not_isAccessiblePoint hP hl
  have hr' : IsAbsorbingPoint P (r : EReal) := isAbsorbingPoint_of_not_isAccessiblePoint hP hr
  have hsplit := SplitLimit.split hP hs hI hl' hr' hx
  constructor
  · have h := hsplit l (by simp)
    have heq : {ω : ContinuousPath EReal | if IsAccessiblePoint I P (l : EReal) then
        ∀ᶠ t in atTop, ω.1 t = (l : EReal) else Tendsto ω.1 atTop (𝓝 (l : EReal))} =
        {ω : ContinuousPath EReal | Tendsto ω.1 atTop (𝓝 (l : EReal))} := by
      ext ω
      simp [hl]
    have hif : (if l = l then (r - x) / (r - l) else (x - l) / (r - l)) = (r - x) / (r - l) := by
      rw [ite_eq_left rfl]
    rw [heq, hif] at h
    exact h
  · have h := hsplit r (by simp)
    have hlr : l < r := lt_of_interior_eq_Ioo hP hI
    have heq : {ω : ContinuousPath EReal | if IsAccessiblePoint I P (r : EReal) then
        ∀ᶠ t in atTop, ω.1 t = (r : EReal) else Tendsto ω.1 atTop (𝓝 (r : EReal))} =
        {ω : ContinuousPath EReal | Tendsto ω.1 atTop (𝓝 (r : EReal))} := by
      ext ω
      simp [hr]
    have hif : (if r = l then (r - x) / (r - l) else (x - l) / (r - l)) = (x - l) / (r - l) := by
      rw [ite_eq_right (ne_of_gt hlr)]
    rw [heq, hif] at h
    exact h

end Kallenberg.Internal.OneDimensionalDiffusions
