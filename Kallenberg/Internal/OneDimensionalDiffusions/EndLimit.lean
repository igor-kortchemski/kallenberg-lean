/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.SpeedLaw
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
-- `import all` for the private `ae_occupation`, `guarded`, `iSup_guarded`, `lintegral_guarded`, `lintegral_mul_swap`, `measurable_iSup_guarded`
import all Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
-- `import all` for the private `eval_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
-- `import all` for the private `timeToENNReal_lt_top_iff`
import all Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.Internal.OneDimensionalDiffusions.DensityChecks
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Auxiliary results: Convergence at a half-line end

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ} {x : ℝ}

/-- An interior point of a regular diffusion is not absorbing. -/
private lemma not_isAbsorbingPoint_of_mem_interior (hp : IsRegularDiffusion I P) {y : ℝ}
    (hy : y ∈ interior I) : ¬ IsAbsorbingPoint P (y : EReal) := by
  intro habs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  let z : ℝ := y + ε / 2
  have hz : z ∈ interior I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : z - y = ε / 2 := by dsimp [z]; ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith)
  have hzneq : z ≠ y := by dsimp [z]; linarith
  have hpos := hp.measure_firstHitTime_ne_zero y hy z (interior_subset hz)
  have hzero : P (y : EReal) {ω : ContinuousPath EReal | firstHitTime (z : EReal) ω.1 < ⊤} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [habs] with ω hω hlt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hlt)
    have hzr : ω.1 r = (z : EReal) := ((firstHitTime_eq_coe_iff ω.2 (z : EReal) r).1 hr.symm).1
    have hyr : ω.1 r = (y : EReal) := hω r
    exact hzneq (EReal.coe_injective (hzr.symm.trans hyr))
  exact hpos hzero

/-- Real bound behind the Green function estimate at the left endpoint. -/
private lemma green_real_le_left {e x B y : ℝ} (hex : e ≤ x) (hxB : x ≤ B) :
    2 * (min x y - e) * (B - max x y) / (B - e) ≤ 2 * |y - e| := by
  by_cases hden : B = e
  · have hxe : x = e := le_antisymm (hden ▸ hxB) hex
    rw [hxe, hden]
    simp
  · have hdenpos : 0 < B - e :=
      lt_of_le_of_ne (sub_nonneg.2 (hex.trans hxB)) (Ne.symm (sub_ne_zero.mpr hden))
    rw [div_le_iff₀ hdenpos]
    by_cases hy1 : y < e
    · have hmin : min x y = y := min_eq_right (hy1.le.trans hex)
      have hmax : max x y = x := max_eq_left (hy1.le.trans hex)
      rw [hmin, hmax]
      have hL : 2 * (y - e) * (B - x) ≤ 0 := by
        have : (y - e) * (B - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
      have hR : 0 ≤ 2 * |y - e| * (B - e) :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hdenpos.le
      linarith
    · push Not at hy1
      by_cases hy2 : B < y
      · have hmin : min x y = x := min_eq_left (hxB.trans hy2.le)
        have hmax : max x y = y := max_eq_right (hxB.trans hy2.le)
        rw [hmin, hmax]
        have hL : 2 * (x - e) * (B - y) ≤ 0 := by
          have : (x - e) * (B - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          nlinarith
        have hR : 0 ≤ 2 * |y - e| * (B - e) :=
          mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hdenpos.le
        linarith
      · push Not at hy2
        have hmin0 : 0 ≤ min x y - e := by
          have : e ≤ min x y := le_min hex hy1
          linarith
        have hmin : min x y - e ≤ y - e := by
          have := min_le_right x y
          linarith
        have hmax0 : 0 ≤ B - max x y := by
          have : max x y ≤ B := max_le hxB hy2
          linarith
        have hmax : B - max x y ≤ B - e := by
          have : e ≤ max x y := hex.trans (le_max_left x y)
          linarith
        have habs : |y - e| = y - e := abs_of_nonneg (by linarith)
        rw [habs]
        have hprod : (min x y - e) * (B - max x y) ≤ (y - e) * (B - e) :=
          mul_le_mul hmin hmax hmax0 (by linarith)
        nlinarith

/-- Real bound behind the Green function estimate at the right endpoint. -/
private lemma green_real_le_right {A e x y : ℝ} (hAx : A ≤ x) (hxe : x ≤ e) :
    2 * (min x y - A) * (e - max x y) / (e - A) ≤ 2 * |y - e| := by
  by_cases hden : e = A
  · have hxe' : x = e := le_antisymm hxe (hden ▸ hAx)
    rw [hxe', hden]
    simp
  · have hdenpos : 0 < e - A :=
      lt_of_le_of_ne (sub_nonneg.2 (hAx.trans hxe)) (Ne.symm (sub_ne_zero.mpr hden))
    rw [div_le_iff₀ hdenpos]
    by_cases hy1 : y < A
    · have hmin : min x y = y := min_eq_right (hy1.le.trans hAx)
      have hmax : max x y = x := max_eq_left (hy1.le.trans hAx)
      rw [hmin, hmax]
      have hL : 2 * (y - A) * (e - x) ≤ 0 := by
        have : (y - A) * (e - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        nlinarith
      have hR : 0 ≤ 2 * |y - e| * (e - A) :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hdenpos.le
      linarith
    · push Not at hy1
      by_cases hy2 : e < y
      · have hmin : min x y = x := min_eq_left (hxe.trans hy2.le)
        have hmax : max x y = y := max_eq_right (hxe.trans hy2.le)
        rw [hmin, hmax]
        have hL : 2 * (x - A) * (e - y) ≤ 0 := by
          have : (x - A) * (e - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          nlinarith
        have hR : 0 ≤ 2 * |y - e| * (e - A) :=
          mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hdenpos.le
        linarith
      · push Not at hy2
        have hmin0 : 0 ≤ min x y - A := by
          have : A ≤ min x y := le_min hAx hy1
          linarith
        have hmin : min x y - A ≤ e - A := by
          have : min x y ≤ e := (min_le_left x y).trans hxe
          linarith
        have hmax0 : 0 ≤ e - max x y := by
          have : max x y ≤ e := max_le hxe hy2
          linarith
        have hmax : e - max x y ≤ e - y := by
          have := le_max_right x y
          linarith
        have habs : |y - e| = e - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        rw [habs]
        have hprod : (min x y - A) * (e - max x y) ≤ (e - A) * (e - y) :=
          mul_le_mul hmin hmax hmax0 (by linarith)
        nlinarith

/-- The Green function of an interval with a finite left endpoint is bounded by twice the distance
to that endpoint. -/
private lemma intervalGreenFunction_le_left {a b : EReal} {x : ℝ} (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b)
    {e : ℝ} (he : (e : EReal) = a) (y : ℝ) :
    intervalGreenFunction a b x y ≤ 2 * ‖y - e‖ₑ := by
  rw [← he] at ha ⊢
  rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot e)]
  have he_le_x : e ≤ x := EReal.coe_le_coe_iff.1 ha
  by_cases hbt : b = ⊤
  · rw [hbt]
    simp only [ite_true, EReal.toReal_coe]
    have hmin : min x y - e ≤ |y - e| := by
      have h1 : min x y - e ≤ y - e := by
        have := min_le_right x y
        linarith
      exact h1.trans (le_abs_self _)
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hb_ne_bot : b ≠ ⊥ := by
      intro h
      rw [h] at hb
      exact (not_le_of_gt (EReal.bot_lt_coe x)) hb
    rw [ite_eq_right hbt]
    have hb_coe : (b.toReal : EReal) = b := EReal.coe_toReal hbt hb_ne_bot
    have hx_le_B : x ≤ b.toReal := by
      rw [← EReal.coe_le_coe_iff]
      rwa [hb_coe]
    simp only [EReal.toReal_coe]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (green_real_le_left he_le_x hx_le_B)

/-- The Green function of an interval with a finite right endpoint is bounded by twice the distance
to that endpoint. -/
private lemma intervalGreenFunction_le_right {a b : EReal} {x : ℝ} (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b)
    {e : ℝ} (he : (e : EReal) = b) (y : ℝ) :
    intervalGreenFunction a b x y ≤ 2 * ‖y - e‖ₑ := by
  rw [← he] at hb ⊢
  rw [intervalGreenFunction]
  have hx_le_e : x ≤ e := EReal.coe_le_coe_iff.1 hb
  by_cases hat : a = ⊥
  · rw [hat]
    simp only [ite_true, EReal.coe_ne_top e, ite_false, EReal.toReal_coe]
    have hle : 2 * (e - max x y) ≤ 2 * |y - e| := by
      have h1 : e - max x y ≤ e - y := by
        have := le_max_right x y
        linarith
      have h2 : e - y ≤ |y - e| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [ite_eq_right hat, ite_eq_right (EReal.coe_ne_top e)]
    have ha_ne_top : a ≠ ⊤ := by
      intro h
      rw [h] at ha
      exact (not_le_of_gt (EReal.coe_lt_top x)) ha
    have ha_coe : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top hat
    have hA_le_x : a.toReal ≤ x := by
      rw [← EReal.coe_le_coe_iff]
      rwa [ha_coe]
    simp only [EReal.toReal_coe]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (green_real_le_right hA_le_x hx_le_e)

/-- The Green function of an interval is bounded by twice the distance to either finite endpoint. -/
private lemma intervalGreenFunction_le_enorm_of_endpoint {a b : EReal} {x : ℝ}
    (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b) {e : ℝ}
    (he : (e : EReal) = a ∨ (e : EReal) = b) (y : ℝ) :
    intervalGreenFunction a b x y ≤ 2 * ‖y - e‖ₑ := by
  rcases he with he | he
  · exact intervalGreenFunction_le_left ha hb he y
  · exact intervalGreenFunction_le_right ha hb he y

/-- Outside an open neighborhood of a finite barrier, the stopped occupation density has finite
integral when the stopped range avoids the singular set there. -/
private lemma lintegral_occDensity_compl_lt_top {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w)
    {s : ℝ≥0} {U : Set ℝ} (hU : IsOpen U)
    (hK : ∀ y ∈ w.1 '' Set.Iic s, y ∉ U → y ∉ ν.singularitySet) :
    ∫⁻ y in Uᶜ, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν < ∞ := by
  classical
  have hKc : IsCompact (w.1 '' Set.Iic s) := by
    rw [show Set.Iic s = Set.Icc (0 : ℝ≥0) s by ext u; simp]
    exact isCompact_Icc.image w.2
  have hKUc : IsCompact (w.1 '' Set.Iic s \ U) := by
    have hclosed : IsClosed ((w.1 '' Set.Iic s) ∩ Uᶜ) := hKc.isClosed.inter hU.isClosed_compl
    have hsub : (w.1 '' Set.Iic s) ∩ Uᶜ ⊆ w.1 '' Set.Iic s := Set.inter_subset_left
    rw [Set.sdiff_eq]
    exact IsCompact.of_isClosed_subset hKc hclosed hsub
  have hchoice : ∀ x : ℝ, ∃ ε : ℝ, 0 < ε ∧
      (x ∈ w.1 '' Set.Iic s \ U → ν (Set.Ioo (x - ε) (x + ε)) < ∞) := by
    intro x
    by_cases hx : x ∈ w.1 '' Set.Iic s \ U
    · have hxns : x ∉ ν.singularitySet := hK x hx.1 hx.2
      have hnot : ¬ ∀ ε : ℝ, 0 < ε → ν (Set.Ioo (x - ε) (x + ε)) = ∞ := by
        intro h
        exact hxns ((mem_singularitySet_iff_and_isClosed ν).1 x |>.2 h)
      push Not at hnot
      obtain ⟨ε, hε, hne⟩ := hnot
      exact ⟨ε, hε, fun _ => lt_top_iff_ne_top.2 hne⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  let εf : ℝ → ℝ := fun x => Classical.choose (hchoice x)
  have hεpos : ∀ x, 0 < εf x := fun x => (Classical.choose_spec (hchoice x)).1
  have hεfin : ∀ x, x ∈ w.1 '' Set.Iic s \ U → ν (Set.Ioo (x - εf x) (x + εf x)) < ∞ :=
    fun x hx => (Classical.choose_spec (hchoice x)).2 hx
  let V : ℝ → Set ℝ := fun x => Set.Ioo (x - εf x) (x + εf x)
  have hVnhds : ∀ x ∈ w.1 '' Set.Iic s \ U, V x ∈ 𝓝 x := fun x _ =>
    isOpen_Ioo.mem_nhds ⟨by linarith [hεpos x], by linarith [hεpos x]⟩
  obtain ⟨T, hTK, hcover⟩ := hKUc.elim_nhds_subcover V hVnhds
  have hTfin : ∀ x ∈ T, ν (V x) < ∞ := fun x hx => hεfin x (hTK x hx)
  obtain ⟨M, hM⟩ := Internal.LocalTime.exists_bound_occDensity hw s
  have hUnion_meas : MeasurableSet (⋃ x ∈ T, V x) :=
    T.measurableSet_biUnion fun x _ => isOpen_Ioo.measurableSet
  have hpoint : ∀ y : ℝ, (Uᶜ).indicator (fun y => ENNReal.ofReal (Internal.LocalTime.occDensity y s w)) y ≤
      (⋃ x ∈ T, V x).indicator (fun _ => ENNReal.ofReal M) y := by
    intro y
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_notMem (by simp [hyU])]
      exact zero_le
    · rw [Set.indicator_of_mem (by simp [hyU])]
      by_cases hyK : y ∈ w.1 '' Set.Iic s
      · have hycov : y ∈ ⋃ x ∈ T, V x := hcover ⟨hyK, hyU⟩
        rw [Set.indicator_of_mem hycov]
        exact ENNReal.ofReal_le_ofReal (hM y s le_rfl)
      · rw [Internal.LocalTime.occDensity_eq_zero_of_not_mem_image hw hyK]
        simp
  calc
    ∫⁻ y in Uᶜ, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν
        = ∫⁻ y, (Uᶜ).indicator (fun y => ENNReal.ofReal (Internal.LocalTime.occDensity y s w)) y ∂ν := by
            rw [lintegral_indicator hU.measurableSet.compl]
      _ ≤ ∫⁻ y, (⋃ x ∈ T, V x).indicator (fun _ => ENNReal.ofReal M) y ∂ν := lintegral_mono hpoint
      _ = ∫⁻ y in ⋃ x ∈ T, V x, ENNReal.ofReal M ∂ν := by rw [lintegral_indicator hUnion_meas]
      _ = ENNReal.ofReal M * ν (⋃ x ∈ T, V x) := setLIntegral_const _ _
      _ < ∞ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          refine lt_of_le_of_lt (measure_biUnion_finset_le T V) ?_
          exact (WithTop.sum_lt_top (s := T) (f := fun x => ν (V x))).2 fun x hx => hTfin x hx

/-- Once the clock has reached a singular level, its inverse stays fixed at that time for all later
levels. -/
private lemma inv_eq_of_singular {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) {s : ℝ≥0}
    (hsing : ∀ r : ℝ≥0, s < r → levelClock ν Internal.LocalTime.occDensity r w = ∞)
    {t : ℝ≥0} (ht : levelClock ν Internal.LocalTime.occDensity s w ≤ t) :
    ClockInverse.inv ν t w = (s : WithTop ℝ≥0) := by
  rw [ClockInverse.eq ν hw t]
  unfold inverseRate debut
  set T : Set ℝ≥0 := {r : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity r w}
  have hset : {r : ℝ≥0 | (r, w) ∈ {p : ℝ≥0 × ContinuousPath ℝ | (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity p.1 p.2}} = T := by
    ext r
    simp [T]
  rw [hset]
  have hmem (r : ℝ≥0) (hr : s < r) : r ∈ T := by
    change (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity r w
    rw [hsing r hr]
    exact ENNReal.coe_lt_top
  have hTne : T.Nonempty := ⟨s + 1, hmem (s + 1) (lt_add_one s)⟩
  have hbdd : BddBelow T := ⟨0, fun r _ => zero_le⟩
  have hcoe : sInf T = s := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt fun c hc => ?_
      obtain ⟨r, hsr, hrc⟩ := exists_between hc
      exact lt_of_le_of_lt (csInf_le hbdd (hmem r hsr)) hrc
    · refine le_csInf hTne fun r hr => ?_
      by_contra h
      have hrs : r < s := lt_of_not_ge h
      have hrT : (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity r w := hr
      exact (lt_irrefl (t : ℝ≥0∞)) (hrT.trans_le ((ClockGrowth.levelClock_mono ν hw hrs.le).trans ht))
  rw [← WithTop.coe_sInf' hTne hbdd, hcoe]

/-- At a finite first exit time, the guarded occupation density has supremum equal to the occupation
density at the exit time. -/
private lemma iSup_guarded_eq_of_eq_coe {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w)
    {H : WithTop ℝ≥0} {s : ℝ≥0} (hH : H = (s : WithTop ℝ≥0)) (y : ℝ) :
    (⨆ n : ℕ, ExitPotential.guarded H n w y) = ENNReal.ofReal (Internal.LocalTime.occDensity y s w) := by
  rw [ExitPotential.iSup_guarded hw H y, hH]
  refine le_antisymm (iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal (Internal.LocalTime.occDensity_mono hw y (WithTop.coe_le_coe.1 hr)))
    (le_iSup₂_of_le s le_rfl le_rfl)

/-- Almost surely, the occupation time of the time-changed path before its first exit, spent in an
open set `U` with finite first moment relative to a finite endpoint of the exit interval, is finite.
-/
private lemma ae_integral_indicator_lt_top
    (h : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W)
    {a b : EReal} (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b)
    (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I)
    {e : ℝ} (he : (e : EReal) = a ∨ (e : EReal) = b)
    {U : Set ℝ} (hU : IsOpen U)
    (hmom : (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞) :
    ∀ᵐ w ∂W x,
      (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (TraceContinuity.changed ν w).1},
        (U.indicator (fun _ : ℝ => (1 : ℝ≥0∞))) ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal) < ∞ := by
  let f : ℝ → ℝ≥0∞ := U.indicator fun _ => (1 : ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hU.measurableSet
  let G : ContinuousPath ℝ → ℝ → ℝ≥0∞ := fun w y =>
    ⨆ n : ℕ, ExitPotential.guarded (firstHitTimePair a b (fun t => (w.1 t : EReal))) n w y
  have hG : Measurable (Function.uncurry G) := ExitPotential.measurable_iSup_guarded a b
  have hGmul : Measurable (Function.uncurry fun w y => G w y * f y) :=
    hG.mul (hf.comp measurable_snd)
  have hsf : SFinite ν := (SpeedSupport.facts h).1
  have hprob : IsProbabilityMeasure (W x) := (hw x).isGaussianProcess.isProbabilityMeasure
  have hinner : Measurable fun w : ContinuousPath ℝ => ∫⁻ y, G w y * f y ∂ν :=
    Measurable.lintegral_prod_right hGmul
  have hFin : ∫⁻ w, ∫⁻ y, G w y * f y ∂ν ∂W x < ∞ := by
    calc
      ∫⁻ w, ∫⁻ y, G w y * f y ∂ν ∂W x
          = ∫⁻ y, (∫⁻ w, G w y ∂W x) * f y ∂ν := by
              exact ExitPotential.lintegral_mul_swap (μ := W x) (ρ := ν) hG hf
        _ = ∫⁻ y, intervalGreenFunction a b x y * f y ∂ν := by
              refine lintegral_congr fun y => ?_
              rw [ExitPotential.lintegral_guarded hw ha hb y]
        _ ≤ ∫⁻ y, (2 * ‖y - e‖ₑ) * f y ∂ν := by
              refine lintegral_mono fun y => ?_
              exact mul_le_mul_left (intervalGreenFunction_le_enorm_of_endpoint ha hb he y) (f y)
        _ = ∫⁻ y in U, 2 * ‖y - e‖ₑ ∂ν := by
              have hfun : (fun y => (2 * ‖y - e‖ₑ) * f y) = U.indicator (fun y => 2 * ‖y - e‖ₑ) := by
                funext y
                by_cases hy : y ∈ U
                · simp [f, hy, Set.indicator_of_mem]
                · simp [f, hy, Set.indicator_of_notMem]
              rw [hfun, lintegral_indicator hU.measurableSet]
        _ = 2 * ∫⁻ y in U, ‖y - e‖ₑ ∂ν := by
              rw [lintegral_const_mul' 2 (fun y => ‖y - e‖ₑ) ENNReal.ofNat_ne_top]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hmom
  have hae : ∀ᵐ w ∂W x, (∫⁻ y, G w y * f y ∂ν) < ∞ :=
    ae_lt_top hinner (ne_of_lt hFin)
  have hocc := ExitPotential.ae_occupation h hw ha hb hc hd hf
  filter_upwards [hae, hocc] with w hwfin hwo
  change (∫⁻ t in _, f ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal) < ∞
  rw [hwo]
  exact hwfin

/-- If a finite endpoint `e` of the exit interval is accessible, then almost surely, on paths whose
Brownian motion exits at `e`, the time-changed exit time is finite. -/
private lemma ae_timeToENNReal_lt_top_of_accessible
    (hp : IsRegularDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    (hw : IsRealBrownianFamily W)
    {a b : EReal} (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b)
    (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I ∧ IsAbsorbingPoint P y)
    {e : ℝ} (he : (e : EReal) = a ∨ (e : EReal) = b) (he_cl : e ∈ closure I)
    (he_acc : IsAccessiblePoint I P (e : EReal)) :
    ∀ᵐ w ∂W x,
      firstHitTimePair a b (fun t => (w.1 t : EReal)) ≠ ⊤ →
      w.1 ((firstHitTimePair a b (fun t => (w.1 t : EReal))).untopD 0) = e →
      timeToENNReal (firstHitTimePair a b (TraceContinuity.changed ν w).1) < ∞ := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  have habs : IsAbsorbingPoint P (e : EReal) := (hd e he).2
  have hnotint : e ∉ interior I := fun h => not_isAbsorbingPoint_of_mem_interior hp h habs
  have he_end : e ∈ closure I \ interior I := ⟨he_cl, hnotint⟩
  have hbeh := EdgeBehavior.behavior hp hv he_end
  obtain ⟨U0, hU0mem, hU0fin⟩ := hbeh.2.1 he_acc
  obtain ⟨U, hUsub, hUopen, heU⟩ := mem_nhds_iff.1 hU0mem
  have hUfin : (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞ :=
    lt_of_le_of_lt (lintegral_mono_set hUsub) hU0fin
  let f : ℝ → ℝ≥0∞ := U.indicator fun _ => (1 : ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hUopen.measurableSet
  have hgood := Internal.LocalTime.ae_isOccGood hw x
  have hinv := ClockGrowth.finite hw (SpeedSupport.facts hbase).2.1 x
  have h0 := (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x
  have hdcl : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I := fun y hy => (hd y hy).1
  have hexit := TraceExit.exit hbase hw ha hb hc hdcl
  have hintU := ae_integral_indicator_lt_top hbase hw ha hb hc hdcl he hUopen hUfin
  have hocc := ExitPotential.ae_occupation hbase hw ha hb hc hdcl hf
  filter_upwards [hgood, hinv, h0, hexit, hintU, hocc] with w hgood hinv h0 hexit hintU hocc
  dsimp only at hexit hintU hocc
  intro hH hwe
  let H : WithTop ℝ≥0 := firstHitTimePair a b (fun t => (w.1 t : EReal))
  let T : WithTop ℝ≥0 := firstHitTimePair a b (TraceContinuity.changed ν w).1
  change H ≠ ⊤ at hH
  change w.1 (H.untopD 0) = e at hwe
  have hTime : timeToENNReal T =
      ⨆ (r : ℝ≥0) (_ : (r : WithTop ℝ≥0) < H), levelClock ν Internal.LocalTime.occDensity r w := hexit.1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hH
  have hs_untop : H.untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
  have hwe' : w.1 s = e := by rwa [hs_untop] at hwe
  have hTime' : timeToENNReal T =
      ⨆ (r : ℝ≥0) (_ : r < s), levelClock ν Internal.LocalTime.occDensity r w := by
    rw [hTime, ← hs]
    simp only [WithTop.coe_lt_coe]
  have hAs : levelClock ν Internal.LocalTime.occDensity s w = timeToENNReal T := by
    rw [ClockGrowth.levelClock_left ν hgood s, ← hTime']
  have hGUfin : (∫⁻ y, (⨆ n : ℕ, ExitPotential.guarded H n w y) * f y ∂ν) < ∞ := by
    rw [show (∫⁻ y, (⨆ n : ℕ, ExitPotential.guarded H n w y) * f y ∂ν) =
        (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < T},
          f ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal) from hocc.symm]
    exact hintU
  have hIntU_y : (∫⁻ y in U, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν) < ∞ := by
    have hGUeq : (∫⁻ y, (⨆ n : ℕ, ExitPotential.guarded H n w y) * f y ∂ν) =
        ∫⁻ y in U, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν := by
      have hfun : (fun y => (⨆ n : ℕ, ExitPotential.guarded H n w y) * f y) =
          U.indicator (fun y => ENNReal.ofReal (Internal.LocalTime.occDensity y s w)) := by
        funext y
        by_cases hy : y ∈ U
        · simp only [f, Set.indicator_of_mem hy, mul_one]
          exact iSup_guarded_eq_of_eq_coe hgood hs.symm y
        · simp only [f, Set.indicator_of_notMem hy, mul_zero]
      rw [hfun, lintegral_indicator hUopen.measurableSet]
    rw [← hGUeq]
    exact hGUfin
  have hK : ∀ y ∈ w.1 '' Set.Iic s, y ∉ U → y ∉ ν.singularitySet := by
    rintro y ⟨r, hras, rfl⟩ hyU hySing
    by_cases hrs : r < s
    · have hHlt : ((r : ℝ≥0) : WithTop ℝ≥0) < H := by
        rw [← hs]
        exact WithTop.coe_lt_coe.2 hrs
      have hstart : (((⟨fun t => (w.1 t : EReal), continuous_coe_real_ereal.comp w.2⟩ :
          ContinuousPath EReal).1 0) ∈ Set.Icc a b) := by
        change (w.1 0 : EReal) ∈ Set.Icc a b
        rw [h0]
        exact ⟨ha, hb⟩
      have hinside : (w.1 r : EReal) ∈ Set.Ioo a b :=
        HitEvents.inside ⟨fun t => (w.1 t : EReal), continuous_coe_real_ereal.comp w.2⟩ hstart hHlt
      exact hc (w.1 r) hySing hinside
    · have hle : r ≤ s := hras
      have heq : r = s := le_antisymm hle (le_of_not_gt hrs)
      rw [heq] at hyU
      rw [hwe'] at hyU
      exact hyU heU
  have hIntUc : (∫⁻ y in Uᶜ, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν) < ∞ :=
    lintegral_occDensity_compl_lt_top (ν := ν) hgood hUopen hK
  have hsplit : levelClock ν Internal.LocalTime.occDensity s w =
      (∫⁻ y in U, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν) +
        (∫⁻ y in Uᶜ, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν) := by
    rw [levelClock]
    exact (lintegral_add_compl (fun y => ENNReal.ofReal (Internal.LocalTime.occDensity y s w))
      hUopen.measurableSet).symm
  rw [← hAs, hsplit]
  exact ENNReal.add_lt_top.2 ⟨hIntU_y, hIntUc⟩

namespace EndLimit

/-- At the first hit of two endpoints of an interval by a Brownian path, the time-changed path
converges to the Brownian position at this hit, and it eventually stays there if this endpoint is
accessible for the diffusion. -/
theorem terminal (hp : IsRegularDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    {a b : EReal} (ha : a ≤ (x : EReal)) (hb : (x : EReal) ≤ b)
    (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I ∧ IsAbsorbingPoint P y)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b)
    (hw : IsRealBrownianFamily W) :
    ∀ᵐ w ∂W x,
      let H := firstHitTimePair a b (fun t => (w.1 t : EReal))
      H ≠ ⊤ → Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (w.1 (H.untopD 0) : EReal)) ∧
        (IsAccessiblePoint I P (w.1 (H.untopD 0)) → ∀ᶠ t in atTop, (TraceContinuity.changed ν w).1 t = (w.1 (H.untopD 0) : EReal)) := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  have hdcl : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I := fun y hy => (hd y hy).1
  have hgood := Internal.LocalTime.ae_isOccGood hw x
  have hinv := ClockGrowth.finite hw (SpeedSupport.facts hbase).2.1 x
  have h0 := (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x
  have hAfter := SingularDebut.afterHit hw ν x
  have hExit := TraceExit.exit hbase hw ha hb hc hdcl
  have hfin_of (e : ℝ) (he : (e : EReal) = a ∨ (e : EReal) = b) :
      ∀ᵐ w ∂W x, e ∈ closure I → IsAccessiblePoint I P (e : EReal) →
        firstHitTimePair a b (fun t => (w.1 t : EReal)) ≠ ⊤ →
        w.1 ((firstHitTimePair a b (fun t => (w.1 t : EReal))).untopD 0) = e →
        timeToENNReal (firstHitTimePair a b (TraceContinuity.changed ν w).1) < ∞ := by
    by_cases hcl : e ∈ closure I
    · by_cases hacc : IsAccessiblePoint I P (e : EReal)
      · filter_upwards [ae_timeToENNReal_lt_top_of_accessible hp hv hw ha hb hc hd he hcl hacc] with w hw'
        intro _ _ hR hS
        exact hw' hR hS
      · filter_upwards [] with w _ hacc' _ _
        exact absurd hacc' hacc
    · filter_upwards [] with w hcl' _ _ _
      exact absurd hcl' hcl
  have hFinA : ∀ᵐ w ∂W x, (a.toReal : EReal) = a → a.toReal ∈ closure I →
      IsAccessiblePoint I P (a.toReal : EReal) →
      firstHitTimePair a b (fun t => (w.1 t : EReal)) ≠ ⊤ →
      w.1 ((firstHitTimePair a b (fun t => (w.1 t : EReal))).untopD 0) = a.toReal →
      timeToENNReal (firstHitTimePair a b (TraceContinuity.changed ν w).1) < ∞ := by
    by_cases haco : (a.toReal : EReal) = a
    · filter_upwards [hfin_of a.toReal (Or.inl haco)] with w hw'
      intro _ hP hQ hR hS
      exact hw' hP hQ hR hS
    · filter_upwards [] with w haco'
      exact absurd haco' haco
  have hFinB : ∀ᵐ w ∂W x, (b.toReal : EReal) = b → b.toReal ∈ closure I →
      IsAccessiblePoint I P (b.toReal : EReal) →
      firstHitTimePair a b (fun t => (w.1 t : EReal)) ≠ ⊤ →
      w.1 ((firstHitTimePair a b (fun t => (w.1 t : EReal))).untopD 0) = b.toReal →
      timeToENNReal (firstHitTimePair a b (TraceContinuity.changed ν w).1) < ∞ := by
    by_cases hbco : (b.toReal : EReal) = b
    · filter_upwards [hfin_of b.toReal (Or.inr hbco)] with w hw'
      intro _ hP hQ hR hS
      exact hw' hP hQ hR hS
    · filter_upwards [] with w hbco'
      exact absurd hbco' hbco
  filter_upwards [hgood, hinv, h0, hAfter, hExit, hFinA, hFinB] with w hgood hinv h0 hAfter hExit hFinA hFinB
  dsimp only at hExit
  dsimp only
  intro hHne
  let H : WithTop ℝ≥0 := firstHitTimePair a b (fun t => (w.1 t : EReal))
  let T : WithTop ℝ≥0 := firstHitTimePair a b (TraceContinuity.changed ν w).1
  change H ≠ ⊤ at hHne
  have hTime : timeToENNReal T =
      ⨆ (r : ℝ≥0) (_ : (r : WithTop ℝ≥0) < H), levelClock ν Internal.LocalTime.occDensity r w := hExit.1
  have hExitT : H ≠ ⊤ →
      Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (w.1 (H.untopD 0) : EReal)) ∨ T ≠ ⊤ := hExit.2.1
  let e : ℝ := w.1 (H.untopD 0)
  have he : (e : EReal) = a ∨ (e : EReal) = b := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hs_untop : H.untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
    have hpair := TraceExit.eval_pair (a := a) (b := b)
      (u := fun t : ℝ≥0 => (w.1 t : EReal)) (continuous_coe_real_ereal.comp w.2)
      (t := s) (h := hs.symm)
    have heq : e = w.1 s := by simp only [e, hs_untop]
    rwa [heq]
  have hhe := hd e he
  have hcl_e : e ∈ closure I := hhe.1
  have habs_e : IsAbsorbingPoint P (e : EReal) := hhe.2
  have hnotint_e : e ∉ interior I := fun h => not_isAbsorbingPoint_of_mem_interior hp h habs_e
  have he_end : e ∈ closure I \ interior I := ⟨hcl_e, hnotint_e⟩
  have hSing : e ∈ ν.singularitySet := (EdgeBehavior.behavior hp hv he_end).1.1 habs_e
  have hTne_of_acc : IsAccessiblePoint I P (e : EReal) → T ≠ ⊤ := by
    intro hacc
    have hfin : timeToENNReal T < ∞ := by
      rcases he with hea | heb
      · have ha_ne_bot : a ≠ ⊥ := by rw [← hea]; exact EReal.coe_ne_bot e
        have ha_ne_top : a ≠ ⊤ := by rw [← hea]; exact EReal.coe_ne_top e
        have ha_coe : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top ha_ne_bot
        have hatr : a.toReal = e := EReal.coe_injective (ha_coe.trans hea.symm)
        have hclA : a.toReal ∈ closure I := by rwa [hatr]
        have haccA : IsAccessiblePoint I P (a.toReal : EReal) := by rwa [hatr]
        have hweA : w.1 (H.untopD 0) = a.toReal := by rw [hatr]
        exact hFinA ha_coe hclA haccA hHne hweA
      · have hb_ne_bot : b ≠ ⊥ := by rw [← heb]; exact EReal.coe_ne_bot e
        have hb_ne_top : b ≠ ⊤ := by rw [← heb]; exact EReal.coe_ne_top e
        have hb_coe : (b.toReal : EReal) = b := EReal.coe_toReal hb_ne_top hb_ne_bot
        have hbtr : b.toReal = e := EReal.coe_injective (hb_coe.trans heb.symm)
        have hclB : b.toReal ∈ closure I := by rwa [hbtr]
        have haccB : IsAccessiblePoint I P (b.toReal : EReal) := by rwa [hbtr]
        have hweB : w.1 (H.untopD 0) = b.toReal := by rw [hbtr]
        exact hFinB hb_coe hclB haccB hHne hweB
    exact lt_top_iff_ne_top.1 ((timeToENNReal_lt_top_iff T).1 hfin)
  by_cases hTtop : T = ⊤
  · refine ⟨?_, ?_⟩
    · rcases hExitT hHne with htend | hTne
      · exact htend
      · exact absurd hTtop hTne
    · intro hacc
      exact absurd hTtop (hTne_of_acc hacc)
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hs_untop : H.untopD 0 = s := by rw [← hs, WithTop.untopD_coe]
    have hwe : w.1 s = e := by simp only [e, hs_untop]
    have hTime' : timeToENNReal T =
        ⨆ (r : ℝ≥0) (_ : r < s), levelClock ν Internal.LocalTime.occDensity r w := by
      rw [hTime, ← hs]
      simp only [WithTop.coe_lt_coe]
    have hAs : levelClock ν Internal.LocalTime.occDensity s w = timeToENNReal T := by
      rw [ClockGrowth.levelClock_left ν hgood s, ← hTime']
    have hAs_fin : levelClock ν Internal.LocalTime.occDensity s w < ∞ := by
      rw [hAs]
      exact (timeToENNReal_lt_top_iff T).2 (lt_top_iff_ne_top.2 hTtop)
    have hsing : ∀ r : ℝ≥0, s < r → levelClock ν Internal.LocalTime.occDensity r w = ∞ := by
      intro r hsr
      exact hAfter s r hsr (by rwa [hwe])
    let t0 : ℝ≥0 := (levelClock ν Internal.LocalTime.occDensity s w).toNNReal
    have hcoet : (t0 : ℝ≥0∞) = levelClock ν Internal.LocalTime.occDensity s w :=
      ENNReal.coe_toNNReal hAs_fin.ne
    have hevent : ∀ᶠ t in atTop, (TraceContinuity.changed ν w).1 t = (e : EReal) := by
      filter_upwards [eventually_ge_atTop t0] with t ht
      have htA : levelClock ν Internal.LocalTime.occDensity s w ≤ (t : ℝ≥0∞) := by
        rw [← hcoet]
        exact ENNReal.coe_le_coe.2 ht
      have hinv_eq : ClockInverse.inv ν t w = (s : WithTop ℝ≥0) :=
        inv_eq_of_singular hgood hsing htA
      rw [TraceContinuity.changed_apply hbase hgood hinv t, hinv_eq, WithTop.untopD_coe, hwe]
    refine ⟨tendsto_nhds_of_eventually_eq hevent, fun _ => hevent⟩

end EndLimit

/-- Convergence of a continuous path in the extended line to a finite point is measurable. -/
private lemma measurableSet_tendsto_atTop_ereal_coe (l : ℝ) :
    MeasurableSet {u : ContinuousPath EReal | Tendsto u.1 atTop (𝓝 (l : EReal))} := by
  let lo : ℕ → ℝ := fun n => l - ((n : ℝ) + 1)⁻¹
  let hi : ℕ → ℝ := fun n => l + ((n : ℝ) + 1)⁻¹
  let A : ℕ → ℕ → Set (ContinuousPath EReal) := fun n N =>
    {u | ∀ q : ℚ≥0, N ≤ (q : ℝ≥0) → u.1 (q : ℝ≥0) ∈ Set.Icc (lo n : EReal) (hi n : EReal)}
  have hA_meas : ∀ n N, MeasurableSet (A n N) := by
    intro n N
    have heq : A n N = ⋂ q : ℚ≥0, {u : ContinuousPath EReal | N ≤ (q : ℝ≥0) →
        u.1 (q : ℝ≥0) ∈ Set.Icc (lo n : EReal) (hi n : EReal)} := by
      ext u
      simp [A]
    rw [heq]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : N ≤ (q : ℝ≥0)
    · simp only [hq, true_implies]
      have hev : Measurable fun u : ContinuousPath EReal => u.1 (q : ℝ≥0) :=
        (measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe
      exact hev isClosed_Icc.measurableSet
    · have : {u : ContinuousPath EReal | N ≤ (q : ℝ≥0) →
          u.1 (q : ℝ≥0) ∈ Set.Icc (lo n : EReal) (hi n : EReal)} = Set.univ := by
        ext u
        simp [hq]
      rw [this]
      exact MeasurableSet.univ
  have heq : {u : ContinuousPath EReal | Tendsto u.1 atTop (𝓝 (l : EReal))} =
      ⋂ n : ℕ, ⋃ N : ℕ, A n N := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, A]
    constructor
    · intro htend n
      have hIcc_mem : Set.Icc (lo n : EReal) (hi n : EReal) ∈ 𝓝 (l : EReal) := by
        rw [EReal.nhds_coe, Filter.mem_map]
        have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Icc (lo n : EReal) (hi n : EReal) = Set.Icc (lo n) (hi n) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Icc, EReal.coe_le_coe_iff]
        rw [hpre]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        have hlo : lo n < l := by dsimp [lo]; linarith
        have hhi : l < hi n := by dsimp [hi]; linarith
        exact Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) Set.Ioo_subset_Icc_self
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (htend hIcc_mem)
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, fun q hq => ha (q : ℝ≥0) (le_trans hN hq)⟩
    · intro hE
      rw [Filter.tendsto_def]
      intro O hO
      have hW : ((↑) : ℝ → EReal) ⁻¹' O ∈ 𝓝 l := by
        rw [EReal.nhds_coe, Filter.mem_map] at hO
        exact hO
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hE n
      refine Filter.eventually_atTop.2 ⟨(N : ℝ≥0), fun t ht => ?_⟩
      have hIcc : u.1 t ∈ Set.Icc (lo n : EReal) (hi n : EReal) := by
        let S : Set ℝ≥0 := {t : ℝ≥0 | u.1 t ∈ Set.Icc (lo n : EReal) (hi n : EReal)}
        have hSclosed : IsClosed S := isClosed_Icc.preimage u.2
        have htS : t ∈ S := by
          rw [← hSclosed.closure_eq]
          rw [mem_closure_iff_nhds]
          intro U hU
          obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 hU
          have hm_lt : max (max (N : ℝ) ((t : ℝ) - δ / 2)) 0 < (t : ℝ) + δ / 2 := by
            have hNt : (N : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
            have h0t : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
            refine max_lt (max_lt ?_ ?_) ?_
            · linarith
            · linarith
            · linarith
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hm_lt
          have hr0R : (0 : ℝ) ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr1)
          have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast hr0R
          let q : ℚ≥0 := ⟨r, hr0⟩
          have hqR : ((q : ℝ≥0) : ℝ) = (r : ℝ) := rfl
          refine ⟨(q : ℝ≥0), ?_, ?_⟩
          · apply hδball
            rw [Metric.mem_ball, NNReal.dist_eq, hqR, abs_lt]
            have h1 : (t : ℝ) - δ / 2 < (r : ℝ) :=
              lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hr1
            have h2 : (r : ℝ) < (t : ℝ) + δ / 2 := hr2
            constructor <;> linarith
          · refine hN q ?_
            rw [← NNReal.coe_le_coe, hqR]
            exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr1.le
        exact htS
      have hne_bot : u.1 t ≠ ⊥ := by
        intro h
        have h1 := hIcc.1
        rw [h] at h1
        exact (not_le_of_gt (EReal.bot_lt_coe (lo n))) h1
      have hne_top : u.1 t ≠ ⊤ := by
        intro h
        have h2 := hIcc.2
        rw [h] at h2
        exact (not_le_of_gt (EReal.coe_lt_top (hi n))) h2
      have hx_lo : lo n ≤ (u.1 t).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact hIcc.1
      have hx_hi : (u.1 t).toReal ≤ hi n := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact hIcc.2
      have hmem_ball : (u.1 t).toReal ∈ Metric.ball l ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        have hlo : lo n = l - ((n : ℝ) + 1)⁻¹ := rfl
        have hhi : hi n = l + ((n : ℝ) + 1)⁻¹ := rfl
        have hn' : ((n : ℝ) + 1)⁻¹ < ε := by
          rw [show ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 1) by rw [one_div]]
          exact hn
        constructor
        · rw [hlo] at hx_lo; linarith
        · rw [hhi] at hx_hi; linarith
      have hxO : (u.1 t).toReal ∈ ((↑) : ℝ → EReal) ⁻¹' O := hball hmem_ball
      rw [Set.mem_preimage] at hxO
      rwa [EReal.coe_toReal hne_top hne_bot] at hxO
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N => hA_meas n N

/-- An order-connected subset of `ℝ` whose interior is `(l, ∞)` has closure `[l, ∞)`. -/
private lemma closure_eq_Ici_of_interior_eq_Ioi {I : Set ℝ} (hI : I.OrdConnected) {l : ℝ}
    (hint : interior I = Set.Ioi l) : closure I = Set.Ici l := by
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_Ici
    intro x hx
    by_contra hxnot
    have hxlt : x < l := lt_of_not_ge hxnot
    have hyint : l + 1 ∈ interior I := by rw [hint]; exact Set.mem_Ioi.2 (lt_add_one l)
    have hyI : l + 1 ∈ I := interior_subset hyint
    let ε : ℝ := min (l - x) 1 / 2
    have hε : 0 < ε := by
      have hlx : 0 < l - x := sub_pos.2 hxlt
      have : 0 < min (l - x) 1 := lt_min hlx one_pos
      dsimp [ε]
      linarith
    let z : ℝ := l - ε
    have hxz : x < z := by
      have hle : min (l - x) 1 ≤ l - x := min_le_left _ _
      dsimp [z, ε]
      linarith
    have hzlt : z < l + 1 := by
      dsimp [z]
      linarith [hε]
    have hIoo_sub : Set.Ioo x (l + 1) ⊆ interior I := by
      refine isOpen_Ioo.subset_interior_iff.2 ?_
      intro w hw
      exact hI.out hx hyI ⟨hw.1.le, hw.2.le⟩
    have hzint : z ∈ interior I := hIoo_sub ⟨hxz, hzlt⟩
    rw [hint] at hzint
    have hlt : l < z := hzint
    dsimp [z] at hlt
    linarith
  · calc
      Set.Ici l = closure (Set.Ioi l) := (closure_Ioi l).symm
      _ ⊆ closure I := closure_mono (by rw [← hint]; exact interior_subset)

/-- [kallenberg2021], Theorem 33.15, case `(0, ∞)`, for a half-line `(l, ∞)`: if `l` is
inaccessible, then `X_t → l` almost surely. -/
theorem ae_tendsto_of_not_isAccessiblePoint_halfLine (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : ¬ IsAccessiblePoint I P l) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto ω.1 atTop (𝓝 (l : EReal)) := by
  obtain ⟨ν, hν, -⟩ := existsUnique_isSpeedMeasure hP hs
  have hv : IsTimeChangeMeasure I P ν := hν.toIsTimeChangeMeasure
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
  have hcl : closure I = Set.Ici l := closure_eq_Ici_of_interior_eq_Ioi hP.ordConnected hI
  have hl_mem_cl : l ∈ closure I := by
    rw [hcl]
    exact le_rfl
  have hl_not_mem : l ∉ I := by
    intro hlI
    obtain ⟨y, hy⟩ := hP.nonempty_interior
    exact hl ⟨y, hy, hP.measure_firstHitTime_ne_zero y hy l hlI⟩
  have hl_abs : IsAbsorbingPoint P (l : EReal) := by
    have hnmem : (l : EReal) ∉ ((↑) '' I : Set EReal) := by
      rintro ⟨y, hyI, hy⟩
      have hyl : y = l := EReal.coe_injective hy
      exact hl_not_mem (hyl ▸ hyI)
    exact hP.ae_eq_of_notMem (l : EReal) hnmem
  by_cases hxl : x = l
  · have hnmem : (x : EReal) ∉ ((↑) '' I : Set EReal) := by
      rintro ⟨y, hyI, hy⟩
      have hyx : y = x := EReal.coe_injective hy
      exact hl_not_mem (hxl ▸ hyx ▸ hyI)
    filter_upwards [hP.ae_eq_of_notMem (x : EReal) hnmem] with ω hω
    have hconst : ω.1 = fun _ : ℝ≥0 => (l : EReal) := by
      funext t
      rw [hω t, hxl]
    rw [hconst]
    exact tendsto_const_nhds
  · have hx_ge : l ≤ x := by
      have := hx
      rw [hcl] at this
      exact this
    have hlx : l < x := lt_of_le_of_ne hx_ge (Ne.symm hxl)
    obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
    have hterm := EndLimit.terminal hP hv
      (a := (l : EReal)) (b := ⊤) (EReal.coe_le_coe_iff.2 hx_ge) le_top
      (by
        intro y hy
        rcases hy with hyl | hytop
        · have hy_eq : y = l := EReal.coe_injective hyl
          rw [hy_eq]
          exact ⟨hl_mem_cl, hl_abs⟩
        · exact absurd hytop (EReal.coe_ne_top y))
      (by
        intro y hySing hyIoo
        have hyl : l < y := EReal.coe_lt_coe_iff.1 hyIoo.1
        have hyint : y ∈ interior I := by rw [hI]; exact hyl
        exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hyint hySing)
      hW
    have haeW : ∀ᵐ w ∂W x,
        Tendsto (TraceContinuity.changed ν w).1 atTop (𝓝 (l : EReal)) := by
      filter_upwards [hterm, BrownianLevels.start hW x] with w hterm hlevel
      dsimp only at hterm
      have hH_fin : firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal)) < ⊤ := by
        obtain ⟨t, ht⟩ := hlevel.2.2 l
        have hle : firstHitTime (l : EReal) (fun q => (w.1 q : EReal)) ≤ (t : WithTop ℝ≥0) := by
          unfold firstHitTime
          exact sInf_le ⟨t, by simp [ht], rfl⟩
        exact (min_le_left _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
      have hHne : firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal)) ≠ ⊤ := ne_of_lt hH_fin
      have htend := (hterm hHne).1
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hHne
      have hs_untop : (firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal))).untopD 0 = s := by
        rw [← hs, WithTop.untopD_coe]
      have hval : (w.1 s : EReal) = (l : EReal) ∨ (w.1 s : EReal) = ⊤ :=
        TraceExit.eval_pair (a := (l : EReal)) (b := ⊤)
          (u := fun t : ℝ≥0 => (w.1 t : EReal)) (continuous_coe_real_ereal.comp w.2)
          (t := s) (h := hs.symm)
      have hval_l : w.1 s = l := by
        rcases hval with h | h
        · exact EReal.coe_injective h
        · exact absurd h (EReal.coe_ne_top (w.1 s))
      rwa [hs_untop, hval_l] at htend
    have hlaw := NaturalClock.law hv hbase hW hx
    have hmeas := measurableSet_tendsto_atTop_ereal_coe l
    rw [hlaw]
    exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hmeas).2 haeW

end Kallenberg.Internal.OneDimensionalDiffusions
