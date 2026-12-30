/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
-- `import all` for the private `green_decomposition`, `green_left_eq_zero`, `green_right_eq_zero`
import all Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
import Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
-- `import all` for the private `intervalGreenFunction_coe`, `measurable_intervalGreenFunction_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Extend means to included endpoints

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open OccupationRows InteriorSpeed

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {m : Measure ℝ} {a b x e : ℝ}

namespace EndpointMeans

/-- The Green function of a finite interval is symmetric in its two space variables. -/
private lemma intervalGreenFunction_comm (a b x y : ℝ) :
    intervalGreenFunction (a : EReal) (b : EReal) x y =
      intervalGreenFunction (a : EReal) (b : EReal) y x := by
  rw [OccupationRows.intervalGreenFunction_coe, OccupationRows.intervalGreenFunction_coe]
  simp only [min_comm x y, max_comm x y]

/-- The Green function started at the left endpoint vanishes identically. -/
private lemma intervalGreenFunction_left_start_eq_zero {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    intervalGreenFunction (a : EReal) (b : EReal) a y = 0 := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · rw [intervalGreenFunction_comm]
    exact InteriorSpeed.green_left_eq_zero a b y hlt
  · subst b
    simp [intervalGreenFunction]

/-- The Green function started at the right endpoint vanishes identically. -/
private lemma intervalGreenFunction_right_start_eq_zero {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    intervalGreenFunction (a : EReal) (b : EReal) b y = 0 := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · rw [intervalGreenFunction_comm]
    exact InteriorSpeed.green_right_eq_zero a b y hlt
  · subst b
    simp [intervalGreenFunction]

/-- The map from extended nonnegative times to `[0, ∞]` is monotone. -/
private lemma timeToENNReal_mono : Monotone timeToENNReal := by
  intro s t hst
  induction s using WithTop.recTopCoe with
  | top =>
      have ht : t = ⊤ := le_antisymm le_top hst
      subst t
      rfl
  | coe a =>
      induction t using WithTop.recTopCoe with
      | top => exact le_top
      | coe b => exact ENNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 hst)

/-- A point strictly between two points of `I` belongs to the interior of `I`. -/
private lemma mem_interior_of_lt_between (hp : IsRegularDiffusion I P) {u v y : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huy : u < y) (hyv : y < v) : y ∈ interior I := by
  obtain ⟨lo, hi, -, -, himg, hclR, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have hu_mem : (u : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure hu
    rw [hclR] at h
    exact h
  have hv_mem : (v : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure hv
    rw [hclR] at h
    exact h
  have hy_mem : (y : EReal) ∈ Set.Ioo lo hi := by
    have hu_lt_y : (u : EReal) < (y : EReal) := EReal.coe_lt_coe_iff.2 huy
    have hy_lt_v : (y : EReal) < (v : EReal) := EReal.coe_lt_coe_iff.2 hyv
    exact ⟨lt_of_le_of_lt hu_mem.1 hu_lt_y, lt_of_lt_of_le hy_lt_v hv_mem.2⟩
  have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
    rw [himg]
    exact hy_mem
  obtain ⟨z, hz, hzy⟩ := hy_int
  rwa [EReal.coe_injective hzy] at hz

/-- If a finite boundary point of `I` lies to the left of an interior point, every interior point is
to its right. -/
private lemma interior_gt_of_left_boundary {e z : ℝ}
    (hp : IsRegularDiffusion I P) (he : e ∈ I \ interior I) (hz : z ∈ interior I) (hez : e < z) :
    ∀ y ∈ interior I, e < y := by
  obtain ⟨lo, hi, -, -, himg, hclR, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have hz_ioo : (z : EReal) ∈ Set.Ioo lo hi := by
    rw [← himg]
    exact ⟨z, hz, rfl⟩
  have he_Icc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure he.1
    rw [hclR] at h
    exact h
  have hnot_lo : ¬ lo < (e : EReal) := by
    intro hlt
    have he_lt_hi : (e : EReal) < hi :=
      lt_trans (EReal.coe_lt_coe_iff.2 hez) hz_ioo.2
    apply he.2
    have he_int : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨hlt, he_lt_hi⟩
    obtain ⟨y, hy, hye⟩ := he_int
    rwa [EReal.coe_injective hye] at hy
  have he_lo : (e : EReal) = lo := le_antisymm (le_of_not_gt hnot_lo) he_Icc.1
  intro y hy
  have hy_ioo : (y : EReal) ∈ Set.Ioo lo hi := by
    rw [← himg]
    exact ⟨y, hy, rfl⟩
  have hlt : lo < (y : EReal) := hy_ioo.1
  rw [← he_lo] at hlt
  exact EReal.coe_lt_coe_iff.1 hlt

/-- If a finite boundary point of `I` lies to the right of an interior point, every interior point
is to its left. -/
private lemma interior_lt_of_right_boundary {e z : ℝ}
    (hp : IsRegularDiffusion I P) (he : e ∈ I \ interior I) (hz : z ∈ interior I) (hze : z < e) :
    ∀ y ∈ interior I, y < e := by
  obtain ⟨lo, hi, -, -, himg, hclR, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have hz_ioo : (z : EReal) ∈ Set.Ioo lo hi := by
    rw [← himg]
    exact ⟨z, hz, rfl⟩
  have he_Icc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := subset_closure he.1
    rw [hclR] at h
    exact h
  have hnot_hi : ¬ (e : EReal) < hi := by
    intro hlt
    have hlo_e : lo < (e : EReal) :=
      lt_trans hz_ioo.1 (EReal.coe_lt_coe_iff.2 hze)
    apply he.2
    have he_int : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨hlo_e, hlt⟩
    obtain ⟨y, hy, hye⟩ := he_int
    rwa [EReal.coe_injective hye] at hy
  have he_hi : (e : EReal) = hi := le_antisymm he_Icc.2 (le_of_not_gt hnot_hi)
  intro y hy
  have hy_ioo : (y : EReal) ∈ Set.Ioo lo hi := by
    rw [← himg]
    exact ⟨y, hy, rfl⟩
  have hlt : (y : EReal) < hi := hy_ioo.2
  rw [← he_hi] at hlt
  exact EReal.coe_lt_coe_iff.1 hlt

/-- A smaller interval containing the starting point is exited no later than a larger one. -/
private lemma firstHitTimePair_le_of_interval_subset {w : ContinuousPath EReal} {x a₁ a₂ b₂ b₁ : ℝ}
    (h0 : w.1 0 = (x : EReal)) (ha₁ : a₁ ≤ a₂) (ha₂ : a₂ ≤ x) (hb₂ : x ≤ b₂) (hb₁ : b₂ ≤ b₁) :
    firstHitTimePair (a₂ : EReal) (b₂ : EReal) w.1 ≤
      firstHitTimePair (a₁ : EReal) (b₁ : EReal) w.1 := by
  have hleft : firstHitTime (a₂ : EReal) w.1 ≤ firstHitTime (a₁ : EReal) w.1 := by
    refine HitEvents.cross w ?_
    rw [h0, Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 (ha₁.trans ha₂)), Set.mem_Icc]
    exact ⟨EReal.coe_le_coe_iff.2 ha₁, EReal.coe_le_coe_iff.2 ha₂⟩
  have hright : firstHitTime (b₂ : EReal) w.1 ≤ firstHitTime (b₁ : EReal) w.1 := by
    refine HitEvents.cross w ?_
    rw [h0, Set.uIcc_of_le (EReal.coe_le_coe_iff.2 (hb₂.trans hb₁)), Set.mem_Icc]
    exact ⟨EReal.coe_le_coe_iff.2 hb₂, EReal.coe_le_coe_iff.2 hb₁⟩
  exact min_le_min hleft hright

/-- The distance from a left endpoint is bounded by a constant times the Green function between the
endpoint and an opposite barrier, on the segment adjacent to the endpoint. -/
private lemma enorm_le_const_mul_green_left {e x b y : ℝ}
    (hex : e < x) (hxb : x < b) (hey : e < y) (hyx : y < x) :
    ‖y - e‖ₑ ≤ ENNReal.ofReal ((b - e) / (2 * (b - x))) *
      intervalGreenFunction (e : EReal) (b : EReal) x y := by
  have hbe : 0 < b - e := sub_pos.2 (hex.trans hxb)
  have hbx : 0 < b - x := sub_pos.2 hxb
  have hpre : 0 ≤ (b - e) / (2 * (b - x)) := by positivity
  have hgreen : intervalGreenFunction (e : EReal) (b : EReal) x y =
      ENNReal.ofReal (2 * (b - x) * (y - e) / (b - e)) := by
    rw [OccupationRows.intervalGreenFunction_coe, min_eq_right hyx.le, max_eq_left hyx.le]
    congr 1
    ring
  have hnorm : ‖y - e‖ₑ = ENNReal.ofReal (y - e) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 hey.le)]
  rw [hnorm, hgreen, ← ENNReal.ofReal_mul hpre]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : (b - e) / (2 * (b - x)) * (2 * (b - x) * (y - e) / (b - e)) = y - e := by
    field_simp [hbe.ne', hbx.ne']
  linarith

/-- The distance from a right endpoint is bounded by a constant times the Green function between an
opposite barrier and the endpoint, on the segment adjacent to the endpoint. -/
private lemma enorm_le_const_mul_green_right {a x e y : ℝ}
    (hax : a < x) (hxe : x < e) (hxy : x < y) (hye : y < e) :
    ‖y - e‖ₑ ≤ ENNReal.ofReal ((e - a) / (2 * (x - a))) *
      intervalGreenFunction (a : EReal) (e : EReal) x y := by
  have hea : 0 < e - a := sub_pos.2 (hax.trans hxe)
  have hxa : 0 < x - a := sub_pos.2 hax
  have hpre : 0 ≤ (e - a) / (2 * (x - a)) := by positivity
  have hgreen : intervalGreenFunction (a : EReal) (e : EReal) x y =
      ENNReal.ofReal (2 * (x - a) * (e - y) / (e - a)) := by
    rw [OccupationRows.intervalGreenFunction_coe, min_eq_left hxy.le, max_eq_right hxy.le]
  have hnorm : ‖y - e‖ₑ = ENNReal.ofReal (e - y) := by
    rw [Real.enorm_eq_ofReal_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hye.le)]
  rw [hnorm, hgreen, ← ENNReal.ofReal_mul hpre]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : (e - a) / (2 * (x - a)) * (2 * (x - a) * (e - y) / (e - a)) = e - y := by
    field_simp [hea.ne', hxa.ne']
  linarith

/-- Along shrinking intervals with endpoints tending to the full barriers, the exit times increase
to the full exit time, hence the same holds after applying `timeToENNReal`. -/
private lemma timeToENNReal_firstHitTimePair_iSup {w : ContinuousPath EReal} {a x b : ℝ}
    {A B : ℕ → ℝ}
    (hax : a < x) (hxb : x < b) (h0 : w.1 0 = (x : EReal))
    (hAb : ∀ n, a < A n ∧ A n < x)
    (hBb : ∀ n, x < B n ∧ B n < b)
    (hAlim : Tendsto A atTop (𝓝 a)) (hBlim : Tendsto B atTop (𝓝 b)) :
    (⨆ n, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1)) =
      timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) := by
  let τ : ℕ → WithTop ℝ≥0 := fun n => firstHitTimePair (A n : EReal) (B n : EReal) w.1
  let τlim : WithTop ℝ≥0 := firstHitTimePair (a : EReal) (b : EReal) w.1
  have hτle : ∀ n, τ n ≤ τlim := by
    intro n
    refine firstHitTimePair_le_of_interval_subset h0 ?_ ?_ ?_ ?_
    · exact (hAb n).1.le
    · exact (hAb n).2.le
    · exact (hBb n).1.le
    · exact (hBb n).2.le
  have hcofinal : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τlim → ∃ n, (t : WithTop ℝ≥0) < τ n := by
    intro t ht
    have hxIcc : w.1 0 ∈ Set.Icc (a : EReal) (b : EReal) := by
      rw [h0]
      exact ⟨EReal.coe_le_coe_iff.2 hax.le, EReal.coe_le_coe_iff.2 hxb.le⟩
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, w.1 s ∈ Set.Ioo (a : EReal) (b : EReal) := by
      intro s hs
      have hst : (s : WithTop ℝ≥0) < τlim :=
        lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) ht
      exact HitEvents.inside w hxIcc hst
    let f : ℝ≥0 → ℝ := fun s => (w.1 s).toReal
    have hfcont : ContinuousOn f (Set.Icc (0 : ℝ≥0) t) := by
      refine EReal.continuousOn_toReal.comp w.2.continuousOn ?_
      intro s hs
      have h := hmem s hs
      change w.1 s ∈ ({⊥, ⊤} : Set EReal)ᶜ
      rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne_bot_of_gt h.1, ne_top_of_lt h.2⟩
    have hneIcc : (Set.Icc (0 : ℝ≥0) t).Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨m, ham, hmle⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_forall_le'
      hfcont (fun s hs => by
        have h := hmem s hs
        have hcoe : ((f s : ℝ) : EReal) = w.1 s :=
          EReal.coe_toReal (ne_top_of_lt h.2) (ne_bot_of_gt h.1)
        have hlt : (a : EReal) < (f s : EReal) := by
          rw [hcoe]
          exact h.1
        exact EReal.coe_lt_coe_iff.1 hlt)
    obtain ⟨sM, hsM, hMmax⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn hneIcc hfcont
    have hMb : f sM < b := by
      have h := hmem sM hsM
      have hcoe : ((f sM : ℝ) : EReal) = w.1 sM :=
        EReal.coe_toReal (ne_top_of_lt h.2) (ne_bot_of_gt h.1)
      have hlt : (f sM : EReal) < (b : EReal) := by
        rw [hcoe]
        exact h.2
      exact EReal.coe_lt_coe_iff.1 hlt
    have hAev : ∀ᶠ n in atTop, A n < m :=
      hAlim.eventually (isOpen_Iio.mem_nhds ham)
    have hBev : ∀ᶠ n in atTop, f sM < B n :=
      hBlim.eventually (isOpen_Ioi.mem_nhds hMb)
    obtain ⟨n, hnA, hnB⟩ := (hAev.and hBev).exists
    refine ⟨n, ?_⟩
    have hnoA : ∀ s : ℝ≥0, s ≤ t → w.1 s ≠ (A n : EReal) := by
      intro s hst hEq
      have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨by positivity, hst⟩
      have hmemI := hmem s hsIcc
      have hle : A n < f s := lt_of_lt_of_le hnA (hmle s hsIcc)
      have hcoe : ((f s : ℝ) : EReal) = w.1 s :=
        EReal.coe_toReal (ne_top_of_lt hmemI.2) (ne_bot_of_gt hmemI.1)
      have hlt : (A n : EReal) < w.1 s := by
        rw [← hcoe]
        exact EReal.coe_lt_coe_iff.2 hle
      exact (ne_of_lt hlt) hEq.symm
    have hnoB : ∀ s : ℝ≥0, s ≤ t → w.1 s ≠ (B n : EReal) := by
      intro s hst hEq
      have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨by positivity, hst⟩
      have hmemI := hmem s hsIcc
      have hle : f s ≤ f sM := hMmax hsIcc
      have hltf : f s < B n := lt_of_le_of_lt hle hnB
      have hcoe : ((f s : ℝ) : EReal) = w.1 s :=
        EReal.coe_toReal (ne_top_of_lt hmemI.2) (ne_bot_of_gt hmemI.1)
      have hlt : w.1 s < (B n : EReal) := by
        rw [← hcoe]
        exact EReal.coe_lt_coe_iff.2 hltf
      exact (ne_of_lt hlt) hEq
    have hgtA : (t : WithTop ℝ≥0) < firstHitTime (A n : EReal) w.1 := by
      by_contra hle
      have hle' : firstHitTime (A n : EReal) w.1 ≤ (t : WithTop ℝ≥0) := le_of_not_gt hle
      cases hhit : firstHitTime (A n : EReal) w.1 with
      | top =>
          rw [hhit] at hle'
          exact (not_le_of_gt (WithTop.coe_lt_top t)) hle'
      | coe s =>
          have hsval : w.1 s = (A n : EReal) :=
            ((firstHitTime_eq_coe_iff w.2 (A n : EReal) s).1 hhit).1
          have hst : s ≤ t := by
            have h := hle'
            rw [hhit] at h
            exact WithTop.coe_le_coe.1 h
          exact hnoA s hst hsval
    have hgtB : (t : WithTop ℝ≥0) < firstHitTime (B n : EReal) w.1 := by
      by_contra hle
      have hle' : firstHitTime (B n : EReal) w.1 ≤ (t : WithTop ℝ≥0) := le_of_not_gt hle
      cases hhit : firstHitTime (B n : EReal) w.1 with
      | top =>
          rw [hhit] at hle'
          exact (not_le_of_gt (WithTop.coe_lt_top t)) hle'
      | coe s =>
          have hsval : w.1 s = (B n : EReal) :=
            ((firstHitTime_eq_coe_iff w.2 (B n : EReal) s).1 hhit).1
          have hst : s ≤ t := by
            have h := hle'
            rw [hhit] at h
            exact WithTop.coe_le_coe.1 h
          exact hnoB s hst hsval
    exact lt_min hgtA hgtB
  have hsupτ : (⨆ n, τ n) = τlim := by
    apply le_antisymm
    · exact iSup_le hτle
    · refine le_of_forall_lt ?_
      intro c hc
      obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hc)
      obtain ⟨n, hn⟩ := hcofinal t hc
      exact hn.trans_le (le_iSup τ n)
  obtain ⟨eOrder, heOrder⟩ := TimeValues.time_iso
  calc
    (⨆ n, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1))
        = ⨆ n, eOrder (τ n) := by simp only [τ, heOrder]
    _ = eOrder (⨆ n, τ n) := (eOrder.map_iSup τ).symm
    _ = timeToENNReal (⨆ n, τ n) := heOrder _
    _ = timeToENNReal τlim := by rw [hsupτ]

end EndpointMeans

/-- For a regular diffusion in `I` and an interior speed measure `m`, the mean exit time from
`[a, b]` is the integral of the Green function against `m`, also when the endpoints belong to `I`.
-/
theorem meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc (hp : IsRegularDiffusion I P) (hm : Interior I P m)
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.Icc a b) :
    meanExitTime P a b x = ∫⁻ y, intervalGreenFunction a b x y ∂m := by
  classical
  have hI : x ∈ I := hp.ordConnected.out ha hb hx
  by_cases hxa : x = a
  · subst x
    have hab : a ≤ b := hx.2
    have hpair : ∀ᵐ w ∂P (a : EReal),
        firstHitTimePair (a : EReal) (b : EReal) w.1 = 0 :=
      BoundedExit.ae_firstHitTimePair_eq_zero_of_left hp.toIsDiffusion (a : EReal) (b : EReal)
    have hcongr : (fun w : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1)) =ᵐ[P (a : EReal)]
        fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hpair] with w hw
      rw [hw]
      rfl
    rw [meanExitTime, lintegral_congr_ae hcongr]
    have hint : (∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) a y ∂m) = 0 := by
      have hzero : (fun y : ℝ => intervalGreenFunction (a : EReal) (b : EReal) a y) = fun _ => 0 := by
        funext y
        exact EndpointMeans.intervalGreenFunction_left_start_eq_zero hab y
      rw [hzero]
      simp
    rw [hint]
    simp
  by_cases hxb : x = b
  · subst x
    have hab : a ≤ b := hx.1
    have hpair : ∀ᵐ w ∂P (b : EReal),
        firstHitTimePair (a : EReal) (b : EReal) w.1 = 0 := by
      filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero hp.toIsDiffusion (b : EReal)] with w hw
      simp only [firstHitTimePair, hw, min_zero]
    have hcongr : (fun w : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1)) =ᵐ[P (b : EReal)]
        fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hpair] with w hw
      rw [hw]
      rfl
    rw [meanExitTime, lintegral_congr_ae hcongr]
    have hint : (∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) b y ∂m) = 0 := by
      have hzero : (fun y : ℝ => intervalGreenFunction (a : EReal) (b : EReal) b y) = fun _ => 0 := by
        funext y
        exact EndpointMeans.intervalGreenFunction_right_start_eq_zero hab y
      rw [hzero]
      simp
    rw [hint]
    simp
  have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
  have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
  let A : ℕ → ℝ := fun n => a + (x - a) / ((n : ℝ) + 2)
  let B : ℕ → ℝ := fun n => b - (b - x) / ((n : ℝ) + 2)
  have hx_ab : 0 < x - a := sub_pos.2 hax
  have hb_x : 0 < b - x := sub_pos.2 hxb'
  have hA_between : ∀ n : ℕ, a < A n ∧ A n < x := by
    intro n
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < (x - a) / ((n : ℝ) + 2) := div_pos hx_ab hden
    have hfrac_lt : (x - a) / ((n : ℝ) + 2) < x - a := by
      rw [div_lt_iff₀ hden]
      have hlt : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      nlinarith
    constructor
    · dsimp only [A]
      linarith
    · dsimp only [A]
      linarith
  have hB_between : ∀ n : ℕ, x < B n ∧ B n < b := by
    intro n
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < (b - x) / ((n : ℝ) + 2) := div_pos hb_x hden
    have hfrac_lt : (b - x) / ((n : ℝ) + 2) < b - x := by
      rw [div_lt_iff₀ hden]
      have hlt : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      nlinarith
    constructor
    · dsimp only [B]
      linarith
    · dsimp only [B]
      linarith
  have hA_succ : ∀ n : ℕ, A (n + 1) < A n := by
    intro n
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hfrac : (x - a) / ((n : ℝ) + 3) < (x - a) / ((n : ℝ) + 2) :=
      div_lt_div_of_pos_left hx_ab hden (by linarith)
    have hcast : (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 := by push_cast; ring
    dsimp only [A]
    rw [hcast]
    linarith [hfrac]
  have hB_succ : ∀ n : ℕ, B n < B (n + 1) := by
    intro n
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hfrac : (b - x) / ((n : ℝ) + 3) < (b - x) / ((n : ℝ) + 2) :=
      div_lt_div_of_pos_left hb_x hden (by linarith)
    have hcast : (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 := by push_cast; ring
    dsimp only [B]
    rw [hcast]
    linarith [hfrac]
  have hA_anti : Antitone A := antitone_nat_of_succ_le (fun n => (hA_succ n).le)
  have hB_mono : Monotone B := monotone_nat_of_le_succ (fun n => (hB_succ n).le)
  have hA_lim : Tendsto A atTop (𝓝 a) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hfrac := hden.const_div_atTop (x - a)
    simpa [A] using tendsto_const_nhds.add hfrac
  have hB_lim : Tendsto B atTop (𝓝 b) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hfrac := hden.const_div_atTop (b - x)
    simpa [B] using tendsto_const_nhds.sub hfrac
  have hA_int : ∀ n : ℕ, A n ∈ interior I := fun n =>
    EndpointMeans.mem_interior_of_lt_between hp ha hI (hA_between n).1 (hA_between n).2
  have hB_int : ∀ n : ℕ, B n ∈ interior I := fun n =>
    EndpointMeans.mem_interior_of_lt_between hp hI hb (hB_between n).1 (hB_between n).2
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y => intervalGreenFunction (A n : EReal) (B n : EReal) x y
  let G : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (a : EReal) (b : EReal) x y
  have hgmeas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    exact OccupationRows.measurable_intervalGreenFunction_coe (A n) (B n) x
  have hg_succ : ∀ n : ℕ, g n ≤ g (n + 1) := by
    intro n y
    have hdec := InteriorSpeed.green_decomposition (a := A (n + 1)) (b := B (n + 1))
      (c := A n) (d := B n) (x := x) (y := y)
      (hA_succ n) ((hA_between n).2.trans (hB_between n).1) (hB_succ n)
      ⟨(hA_between n).2, (hB_between n).1⟩
    dsimp only [g]
    rw [hdec]
    calc
      intervalGreenFunction (A n : EReal) (B n : EReal) x y
          ≤ intervalGreenFunction (A n : EReal) (B n : EReal) x y +
              ENNReal.ofReal ((B n - x) / (B n - A n)) *
                intervalGreenFunction (A (n + 1) : EReal) (B (n + 1) : EReal) (A n) y :=
            le_add_right le_rfl
      _ ≤ _ := le_add_right le_rfl
  have hgmono : Monotone g := monotone_nat_of_le_succ hg_succ
  have hG_tendsto : ∀ y : ℝ, Tendsto (fun n => g n y) atTop (𝓝 (G y)) := by
    intro y
    have hmin : Tendsto (fun n => min x y - A n) atTop (𝓝 (min x y - a)) :=
      tendsto_const_nhds.sub hA_lim
    have hmax : Tendsto (fun n => B n - max x y) atTop (𝓝 (b - max x y)) :=
      hB_lim.sub tendsto_const_nhds
    have hnum : Tendsto (fun n => 2 * (min x y - A n) * (B n - max x y)) atTop
        (𝓝 (2 * (min x y - a) * (b - max x y))) :=
      (tendsto_const_nhds.mul hmin).mul hmax
    have hden : Tendsto (fun n => B n - A n) atTop (𝓝 (b - a)) := hB_lim.sub hA_lim
    have hne : b - a ≠ 0 := sub_ne_zero.2 (hax.trans hxb').ne'
    have hF : Tendsto (fun n => 2 * (min x y - A n) * (B n - max x y) / (B n - A n)) atTop
        (𝓝 (2 * (min x y - a) * (b - max x y) / (b - a))) :=
      hnum.div hden hne
    have hof := ENNReal.tendsto_ofReal hF
    simpa only [g, G, OccupationRows.intervalGreenFunction_coe] using hof
  have hG_sup : ∀ y : ℝ, (⨆ n, g n y) = G y := by
    intro y
    have hT : Tendsto (fun n => g n y) atTop (𝓝 (⨆ n, g n y)) :=
      tendsto_atTop_iSup (fun m n hmn => hgmono hmn y)
    exact tendsto_nhds_unique hT (hG_tendsto y)
  have hmeasτ : ∀ n : ℕ, Measurable (fun w : ContinuousPath EReal =>
      timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1)) := fun n =>
    Kallenberg.Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit_pair (A n : EReal) (B n : EReal)).measurable' measurableSet_Ioi
  have happrox : ∀ n : ℕ, ∀ᵐ w ∂P (x : EReal),
      timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1) ≤
        timeToENNReal (firstHitTimePair (A (n + 1) : EReal) (B (n + 1) : EReal) w.1) := by
    intro n
    filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw0
    have hτle : firstHitTimePair (A n : EReal) (B n : EReal) w.1 ≤
        firstHitTimePair (A (n + 1) : EReal) (B (n + 1) : EReal) w.1 := by
      refine EndpointMeans.firstHitTimePair_le_of_interval_subset hw0 ?_ ?_ ?_ ?_
      · exact (hA_succ n).le
      · exact (hA_between n).2.le
      · exact (hB_between n).1.le
      · exact (hB_succ n).le
    exact EndpointMeans.timeToENNReal_mono hτle
  have hsup_time : ∀ᵐ w ∂P (x : EReal),
      (⨆ n, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1)) =
        timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) := by
    filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw0
    exact EndpointMeans.timeToENNReal_firstHitTimePair_iSup hax hxb' hw0
      hA_between hB_between hA_lim hB_lim
  have hinner : ∀ n : ℕ,
      (∫⁻ w, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1) ∂P (x : EReal)) =
        ∫⁻ y, g n y ∂m := by
    intro n
    change meanExitTime P (A n : EReal) (B n : EReal) x = ∫⁻ y, g n y ∂m
    have hrow := hm.2.2 (A n) (hA_int n) (B n) (hB_int n) x
      ⟨(hA_between n).2, (hB_between n).1⟩
    have htot := (OccupationRows.total hp ⟨(hA_between n).2, (hB_between n).1⟩).1
    rw [← htot, hrow, withDensity_apply _ MeasurableSet.univ]
    simp [g, Measure.restrict_univ]
  calc
    meanExitTime P a b x
        = ∫⁻ w, timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) ∂P (x : EReal) := rfl
    _ = ∫⁻ w, ⨆ n, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1) ∂P (x : EReal) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsup_time] with w hw
        exact hw.symm
    _ = ⨆ n, ∫⁻ w, timeToENNReal (firstHitTimePair (A n : EReal) (B n : EReal) w.1) ∂P (x : EReal) :=
        lintegral_iSup_ae hmeasτ happrox
    _ = ⨆ n, ∫⁻ y, g n y ∂m := iSup_congr hinner
    _ = ∫⁻ y, ⨆ n, g n y ∂m := (lintegral_iSup hgmeas hgmono).symm
    _ = ∫⁻ y, G y ∂m := lintegral_congr hG_sup

/-- At a finite endpoint `e` of `I` outside its interior, the first moment of the interior speed
measure is finite on some neighbourhood of `e`. -/
theorem exists_lintegral_enorm_sub_lt_top_of_mem_diff_interior (hp : IsRegularDiffusion I P) (hm : Interior I P m)
    (he : e ∈ I \ interior I) :
    ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂m) < ∞ := by
  classical
  obtain ⟨z, hz⟩ := hp.nonempty_interior
  have hzI : z ∈ I := interior_subset hz
  have hez : e ≠ z := fun h => he.2 (h ▸ hz)
  have hae_int : ∀ᵐ y ∂m, y ∈ interior I := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ∈ interior I} = (interior I)ᶜ := by ext y; rfl
    rw [hset]
    exact hm.2.1
  rcases lt_or_gt_of_ne hez with helt | hzlt
  · -- the endpoint is on the left of the interior
    let x : ℝ := (e + z) / 2
    have hex : e < x := by dsimp only [x]; linarith
    have hxz : x < z := by dsimp only [x]; linarith
    have hxIcc : x ∈ Set.Icc e z := ⟨hex.le, hxz.le⟩
    have hori : ∀ y ∈ interior I, e < y :=
      EndpointMeans.interior_gt_of_left_boundary hp he hz helt
    let U : Set ℝ := Set.Iio x
    have hU : U ∈ 𝓝 e := isOpen_Iio.mem_nhds hex
    have hmean_fin : meanExitTime P e z x ≠ ∞ := by
      obtain ⟨C, hC⟩ := (exists_meanExitTime_le hp he.1 hzI).1
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x hxIcc)
    have hall := meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc hp hm he.1 hzI hxIcc
    let C : ℝ≥0∞ := ENNReal.ofReal ((z - e) / (2 * (z - x)))
    have hmono : (∫⁻ y in U, ‖y - e‖ₑ ∂m) ≤
        ∫⁻ y in U, C * intervalGreenFunction (e : EReal) (z : EReal) x y ∂m := by
      refine setLIntegral_mono_ae' measurableSet_Iio ?_
      filter_upwards [hae_int] with y hyint hyU
      exact EndpointMeans.enorm_le_const_mul_green_left hex hxz (hori y hyint) hyU
    refine ⟨U, hU, ?_⟩
    calc
      (∫⁻ y in U, ‖y - e‖ₑ ∂m)
          ≤ ∫⁻ y in U, C * intervalGreenFunction (e : EReal) (z : EReal) x y ∂m := hmono
      _ = C * ∫⁻ y in U, intervalGreenFunction (e : EReal) (z : EReal) x y ∂m := by
          rw [lintegral_const_mul C (OccupationRows.measurable_intervalGreenFunction_coe e z x)]
      _ ≤ C * ∫⁻ y, intervalGreenFunction (e : EReal) (z : EReal) x y ∂m := by
          exact mul_le_mul_right (setLIntegral_le_lintegral U _) C
      _ = C * meanExitTime P e z x := by rw [hall]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hmean_fin)
  · -- the endpoint is on the right of the interior
    let x : ℝ := (z + e) / 2
    have hzx : z < x := by dsimp only [x]; linarith
    have hxe : x < e := by dsimp only [x]; linarith
    have hxIcc : x ∈ Set.Icc z e := ⟨hzx.le, hxe.le⟩
    have hori : ∀ y ∈ interior I, y < e :=
      EndpointMeans.interior_lt_of_right_boundary hp he hz hzlt
    let U : Set ℝ := Set.Ioi x
    have hU : U ∈ 𝓝 e := isOpen_Ioi.mem_nhds hxe
    have hmean_fin : meanExitTime P z e x ≠ ∞ := by
      obtain ⟨C, hC⟩ := (exists_meanExitTime_le hp hzI he.1).1
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x hxIcc)
    have hall := meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc hp hm hzI he.1 hxIcc
    let C : ℝ≥0∞ := ENNReal.ofReal ((e - z) / (2 * (x - z)))
    have hmono : (∫⁻ y in U, ‖y - e‖ₑ ∂m) ≤
        ∫⁻ y in U, C * intervalGreenFunction (z : EReal) (e : EReal) x y ∂m := by
      refine setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards [hae_int] with y hyint hyU
      exact EndpointMeans.enorm_le_const_mul_green_right hzx hxe hyU (hori y hyint)
    refine ⟨U, hU, ?_⟩
    calc
      (∫⁻ y in U, ‖y - e‖ₑ ∂m)
          ≤ ∫⁻ y in U, C * intervalGreenFunction (z : EReal) (e : EReal) x y ∂m := hmono
      _ = C * ∫⁻ y in U, intervalGreenFunction (z : EReal) (e : EReal) x y ∂m := by
          rw [lintegral_const_mul C (OccupationRows.measurable_intervalGreenFunction_coe z e x)]
      _ ≤ C * ∫⁻ y, intervalGreenFunction (z : EReal) (e : EReal) x y ∂m := by
          exact mul_le_mul_right (setLIntegral_le_lintegral U _) C
      _ = C * meanExitTime P z e x := by rw [hall]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hmean_fin)

end Internal.OneDimensionalDiffusions
end Kallenberg
