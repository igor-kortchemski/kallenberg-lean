/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: Harmonic exit coordinates

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: the values
of the stopped process `scaledExitProcess` before and after the exit, its adaptedness, its terminal
value, and its representation as the conditional expectation of the terminal value when the exit
probabilities are affine functions of `p`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The terminal value of the stopped process `scaledExitProcess p a b`: it is `p b` if the path
reaches `b` before `a`, and `p a` otherwise. -/
noncomputable def ScaleCriterion.exitValue (p : ℝ → ℝ) (a b : ℝ) (w : ContinuousPath EReal) : ℝ :=
  p a + (p b - p a) * {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}.indicator (fun _ ↦ (1 : ℝ)) w

/-- After the first hitting time of the two barriers, the stopped process is equal to its terminal
value. -/
theorem ScaleCriterion.scaledExitProcess_of_le (p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (w : ContinuousPath EReal) {t : ℝ≥0}
    (ht : firstHitTimePair (a : EReal) b w.1 ≤ t) : scaledExitProcess p a b t w = ScaleCriterion.exitValue p a b w := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  rw [scaledExitProcess, stoppedProcess_eq_of_ge (τ := fun w : ContinuousPath EReal ↦ firstHitTimePair (a : EReal) b w.1) ht, ← hr,
    show (r : WithTop ℝ≥0).untopA = r from rfl, ScaleCriterion.exitValue]
  by_cases h : firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1
  · rw [firstHitTimePair, min_eq_right h.le] at hr
    rw [((firstHitTime_eq_coe_iff w.2 _ r).1 hr.symm).1, Set.indicator_of_mem (by exact h), EReal.toReal_coe, min_self, max_eq_right hab]
    ring
  · rw [firstHitTimePair, min_eq_left (not_lt.1 h)] at hr
    rw [((firstHitTime_eq_coe_iff w.2 _ r).1 hr.symm).1, Set.indicator_of_notMem (by exact h), EReal.toReal_coe, min_eq_right hab, max_self]
    ring

/-- Before the first hitting time of the two barriers, a path started between them is at a real
state strictly between them, and the stopped process is the value of `p` at this state. -/
theorem ScaleCriterion.scaledExitProcess_of_lt (p : ℝ → ℝ) {a b : ℝ} (w : ContinuousPath EReal) (hw : w.1 0 ∈ Set.Icc (a : EReal) b) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < firstHitTimePair (a : EReal) b w.1) :
    ∃ y ∈ Set.Ioo a b, w.1 t = (y : EReal) ∧ scaledExitProcess p a b t w = p y := by
  have h1 := HitEvents.inside w hw ht
  have h2 : ((w.1 t).toReal : EReal) = w.1 t := EReal.coe_toReal (ne_top_of_lt h1.2) (ne_bot_of_gt h1.1)
  rw [← h2] at h1
  have h3 : (w.1 t).toReal ∈ Set.Ioo a b := ⟨EReal.coe_lt_coe_iff.1 h1.1, EReal.coe_lt_coe_iff.1 h1.2⟩
  refine ⟨(w.1 t).toReal, h3, h2.symm, ?_⟩
  rw [scaledExitProcess, stoppedProcess_eq_of_le (τ := fun w : ContinuousPath EReal ↦ firstHitTimePair (a : EReal) b w.1) ht.le,
    min_eq_right h3.2.le, max_eq_right h3.1.le]

/-- At the time `0` the stopped process, for a path started at `x` in `[a, b]`, is equal to `p x`.
-/
theorem ScaleCriterion.scaledExitProcess_zero (p : ℝ → ℝ) {a b x : ℝ} (hx : x ∈ Set.Icc a b) (w : ContinuousPath EReal)
    (hw : w.1 0 = (x : EReal)) : scaledExitProcess p a b 0 w = p x := by
  rw [scaledExitProcess, stoppedProcess_eq_of_le (by exact zero_le), hw, EReal.toReal_coe, min_eq_right hx.2, max_eq_right hx.1]

/-- The stopped process and its terminal value are bounded, if `p` is nondecreasing on `[a, b]`. -/
private lemma norm_scaledExitProcess_le {p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hp : MonotoneOn p (Set.Icc a b)) (t : ℝ≥0)
    (w : ContinuousPath EReal) : ‖scaledExitProcess p a b t w‖ ≤ max |p a| |p b| := by
  have h (z : ℝ) : max a (min b z) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  exact abs_le_max_abs_abs (hp (Set.left_mem_Icc.2 hab) (h _) (h _).1) (hp (h _) (Set.right_mem_Icc.2 hab) (h _).2)

/-- If `p` is continuous on `[a, b]`, the stopped process is adapted to the right-continuous
filtration of the paths. -/
theorem ScaleCriterion.stronglyAdapted (h : IsDiffusion I P) {p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hp : ContinuousOn p (Set.Icc a b)) :
    StronglyAdapted (Filtration.pathRightCont Continuous) (scaledExitProcess p a b) := by
  intro t
  have h0 : StronglyAdapted (Filtration.pathRightCont (S := EReal) Continuous) fun t (w : ContinuousPath EReal) ↦ w.1 t :=
    fun t ↦ ((Restart.family h).adapted t).stronglyMeasurable
  have h1 := (h0.stoppedProcess (fun w ↦ w.2) (HitEvents.hit_pair (a : EReal) b) t).measurable
  have h2 : Measurable fun z : EReal ↦ (⟨max a (min b z.toReal), le_max_left _ _, max_le hab (min_le_left _ _)⟩ : Set.Icc a b) :=
    (measurable_const.max (measurable_const.min measurable_ereal_toReal)).subtype_mk
  exact ((continuousOn_iff_continuous_domRestrict.1 hp).measurable.comp (h2.comp h1)).stronglyMeasurable

/-- The terminal value of the stopped process is measurable. -/
theorem ScaleCriterion.measurable_exitValue (p : ℝ → ℝ) (a b : ℝ) : Measurable (ScaleCriterion.exitValue p a b) :=
  measurable_const.add (measurable_const.mul (measurable_const.indicator (CrossingLaw.measurableSet_firstHitTime_lt _ _)))

/-- The terminal value of the stopped process is integrable under every finite measure. -/
theorem ScaleCriterion.integrable_exitValue (p : ℝ → ℝ) (a b : ℝ) (μ : Measure (ContinuousPath EReal)) [IsFiniteMeasure μ] :
    Integrable (ScaleCriterion.exitValue p a b) μ :=
  (integrable_const _).add (((integrable_const _).indicator (CrossingLaw.measurableSet_firstHitTime_lt _ _)).const_mul _)

/-- The mean of the terminal value of the stopped process, in terms of the probability to reach `b`
before `a`. -/
theorem ScaleCriterion.integral_exitValue (p : ℝ → ℝ) (a b : ℝ) (μ : Measure (ContinuousPath EReal)) [IsProbabilityMeasure μ] :
    ∫ w, ScaleCriterion.exitValue p a b w ∂μ =
      p a + (p b - p a) * μ.real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} := by
  have hA := CrossingLaw.measurableSet_firstHitTime_lt (a : EReal) b
  unfold ScaleCriterion.exitValue
  rw [integral_add (integrable_const _) (((integrable_const _).indicator hA).const_mul _), integral_const_mul, integral_indicator_const _ hA]
  simp

/-- If `p` is a scale function of a regular diffusion, then the probability to reach `b` before `a`
from `x` is `(p x - p a) / (p b - p a)`. -/
theorem ScaleCriterion.measureReal_eq_of_isScaleFunction (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hp : IsScaleFunction I P p) {a b x : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (P (x : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} = (p x - p a) / (p b - p a) := by
  have := hP.isMarkovKernel
  have hM := hp.martingale a ha b hb x hx
  have hmono : MonotoneOn p (Set.Icc a b) := hp.strictMonoOn.monotoneOn.mono (hP.ordConnected.out ha hb)
  have h0 : ∀ n : ℕ, ∫ w, scaledExitProcess p a b (n : ℝ≥0) w ∂P (x : EReal) = p x := fun n ↦ by
    have h1 := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [← h1, integral_congr_ae (g := fun _ ↦ p x)]
    · simp
    · filter_upwards [hP.ae_eval_zero x] with w hw using ScaleCriterion.scaledExitProcess_zero p hx w hw
  have hlim : Tendsto (fun n : ℕ ↦ ∫ w, scaledExitProcess p a b (n : ℝ≥0) w ∂P (x : EReal)) atTop
      (𝓝 (∫ w, ScaleCriterion.exitValue p a b w ∂P (x : EReal))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max |p a| |p b|) (fun n ↦ (hM.integrable _).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ (norm_scaledExitProcess_le hab.le hmono _)) ?_
    filter_upwards [CrossingLaw.ae_firstHitTimePair_lt_top hP ha hb (Set.Icc_subset_uIcc hx)] with w hw
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw.ne
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    refine (ScaleCriterion.scaledExitProcess_of_le p hab.le w ?_).symm
    rw [← hr]
    exact WithTop.coe_le_coe.2 (hn.trans (by exact_mod_cast hm))
  simp only [h0] at hlim
  have h2 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [ScaleCriterion.integral_exitValue] at h2
  rw [eq_div_iff (sub_ne_zero.2 (hp.strictMonoOn ha hb hab).ne')]
  linarith

/-- If the probabilities to reach `b` before `a` are given by `p`, continuous and nondecreasing on
`[a, b]`, then the stopped process is the conditional expectation of its terminal value. -/
theorem ScaleCriterion.scaledExitProcess_ae_eq_condExp (hP : IsDiffusion I P) {p : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hc : ContinuousOn p (Set.Icc a b)) (hm : MonotoneOn p (Set.Icc a b))
    (hf : ∀ y ∈ Set.Icc a b, p y =
      p a + (p b - p a) * (P (y : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1})
    (hx : x ∈ Set.Icc a b) (t : ℝ≥0) :
    scaledExitProcess p a b t =ᵐ[P (x : EReal)] (P (x : EReal))[ScaleCriterion.exitValue p a b | Filtration.pathRightCont Continuous t] := by
  have := hP.isMarkovKernel
  have hF := Restart.family hP
  have hle := (Filtration.pathRightCont (S := EReal) Continuous).le t
  have hA := CrossingLaw.measurableSet_firstHitTime_lt (a : EReal) b
  have hadapt := ScaleCriterion.stronglyAdapted hP hab hc t
  have hint : Integrable (scaledExitProcess p a b t) (P (x : EReal)) :=
    Integrable.of_bound (hadapt.mono hle).aestronglyMeasurable _ (ae_of_all _ (norm_scaledExitProcess_le hab hm t))
  have hYint := ScaleCriterion.integrable_exitValue p a b (P (x : EReal))
  have hH : MeasurableSet[Filtration.pathRightCont Continuous t] {w : ContinuousPath EReal | firstHitTimePair (a : EReal) b w.1 ≤ t} :=
    HitEvents.hit_pair (a : EReal) b t
  have hstart : ∀ᵐ w ∂P (x : EReal), w.1 0 ∈ Set.Icc (a : EReal) b := by
    filter_upwards [hP.ae_eval_zero x] with w hw
    rw [hw]
    exact ⟨EReal.coe_le_coe_iff.2 hx.1, EReal.coe_le_coe_iff.2 hx.2⟩
  -- the conditional expectation of the terminal value of the path shifted by `t`
  have hshift : (P (x : EReal))[fun w : ContinuousPath EReal ↦ ScaleCriterion.exitValue p a b (w.shift t) |
      Filtration.pathRightCont Continuous t] =ᵐ[P (x : EReal)] fun w ↦ p a + (p b - p a) * (P (w.1 t)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} := by
    have hi : Integrable (((fun w : ContinuousPath EReal ↦ w.shift t) ⁻¹'
        {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}).indicator fun _ ↦ (1 : ℝ)) (P (x : EReal)) :=
      (integrable_const _).indicator (hF.measurable_shift t hA)
    have h1 := condExp_add (integrable_const (p a)) (hi.const_mul (p b - p a)) (Filtration.pathRightCont Continuous t)
    have h2 := condExp_smul (μ := P (x : EReal)) (p b - p a) (((fun w : ContinuousPath EReal ↦ w.shift t) ⁻¹'
        {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}).indicator fun _ ↦ (1 : ℝ)) (Filtration.pathRightCont Continuous t)
    refine h1.trans ?_
    filter_upwards [h2, hF.condProb_shift x t hA] with w hw2 hw3
    rw [Pi.add_apply, condExp_const hle]
    refine congrArg (p a + ·) (Eq.trans hw2 ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    exact congrArg _ hw3
  have hYs : Integrable (fun w ↦ ScaleCriterion.exitValue p a b (w.shift t)) (P (x : EReal)) :=
    (integrable_const _).add (((integrable_const _).indicator (hF.measurable_shift t hA)).const_mul _)
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hYint (fun _ _ _ ↦ hint.integrableOn) (fun G hG _ ↦ ?_) hadapt.aestronglyMeasurable
  rw [← integral_inter_add_sdiff (hle _ hH) hint.integrableOn, ← integral_inter_add_sdiff (hle _ hH) hYint.integrableOn]
  congr 1
  · exact setIntegral_congr_fun (hle _ (hG.inter hH)) fun w hw ↦ ScaleCriterion.scaledExitProcess_of_le p hab w hw.2
  · have hGH := hG.diff hH
    calc ∫ w in G \ {w | firstHitTimePair (a : EReal) b w.1 ≤ t}, scaledExitProcess p a b t w ∂P (x : EReal)
        = ∫ w in G \ {w | firstHitTimePair (a : EReal) b w.1 ≤ t},
            ((P (x : EReal))[fun w : ContinuousPath EReal ↦ ScaleCriterion.exitValue p a b (w.shift t) |
              Filtration.pathRightCont Continuous t]) w ∂P (x : EReal) := by
          refine setIntegral_congr_ae (hle _ hGH) ?_
          filter_upwards [hstart, hshift] with w hw hws hwG
          obtain ⟨y, hy, hwy, he⟩ := ScaleCriterion.scaledExitProcess_of_lt p w hw (not_le.1 hwG.2)
          rw [hws, he, hwy]
          exact hf y (Set.Ioo_subset_Icc_self hy)
      _ = ∫ w in G \ {w | firstHitTimePair (a : EReal) b w.1 ≤ t}, ScaleCriterion.exitValue p a b (w.shift t) ∂P (x : EReal) :=
          setIntegral_condExp hle hYs hGH
      _ = ∫ w in G \ {w | firstHitTimePair (a : EReal) b w.1 ≤ t}, ScaleCriterion.exitValue p a b w ∂P (x : EReal) := by
          refine setIntegral_congr_fun (hle _ hGH) fun w hw ↦ ?_
          have ht : (t : WithTop ℝ≥0) < firstHitTimePair (a : EReal) b w.1 := not_le.1 hw.2
          obtain ⟨hta, htb⟩ := lt_min_iff.1 ht
          have hiff : w.shift t ∈ {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} ↔
              w ∈ {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} := by
            change firstHitTime (b : EReal) (w.shift t).1 < firstHitTime (a : EReal) (w.shift t).1 ↔
              firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1
            rw [HitEvents.residual w (a : EReal) t hta.le, HitEvents.residual w (b : EReal) t htb.le]
            exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).symm
          simp only [ScaleCriterion.exitValue, Set.indicator_apply, hiff]

/-- A real function on an interval is continuous if it is continuous on the compact intervals with
endpoints in the interval. -/
theorem ScaleCriterion.continuousOn_of_compact_subintervals {p : ℝ → ℝ} (h : ∀ a ∈ I, ∀ b ∈ I, a < b → ContinuousOn p (Set.Icc a b)) :
    ContinuousOn p I := by
  intro y hy
  have hl : ContinuousWithinAt p (I ∩ Set.Iic y) y := by
    by_cases hc : ∃ a ∈ I, a < y
    · obtain ⟨a, ha, hay⟩ := hc
      refine (h a ha y hy hay y (Set.right_mem_Icc.2 hay.le)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hay)] with z hz hz'
      exact ⟨le_of_lt hz', hz.2⟩
    · push Not at hc
      exact continuousWithinAt_singleton.mono fun z hz ↦ le_antisymm hz.2 (hc z hz.1)
  have hr : ContinuousWithinAt p (I ∩ Set.Ici y) y := by
    by_cases hc : ∃ b ∈ I, y < b
    · obtain ⟨b, hb, hyb⟩ := hc
      refine (h y hy b hb hyb y (Set.left_mem_Icc.2 hyb.le)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hyb)] with z hz hz'
      exact ⟨hz.2, le_of_lt hz'⟩
    · push Not at hc
      exact continuousWithinAt_singleton.mono fun z hz ↦ le_antisymm (hc z hz.1) hz.2
  exact (hl.union hr).mono fun z hz ↦ (le_total z y).imp (fun h ↦ ⟨hz, h⟩) fun h ↦ ⟨hz, h⟩

/-- [kallenberg2021], Theorem 33.7 (ii): a nondecreasing function `p` on `I` is a scale function of
a regular diffusion iff `P_x {τ_b < τ_a} = (p(x) - p(a)) / (p(b) - p(a))` for all `a < b` in `I` and
all `x ∈ [a, b]`. For `x = b` the formula forces `p(a) ≠ p(b)`, since in Lean a quotient by `0` is
`0`; so `p` is strictly increasing in both conditions. -/
theorem isScaleFunction_iff_forall_measure_firstHitTime_lt (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hp : MonotoneOn p I) :
    IsScaleFunction I P p ↔ ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ x ∈ Set.Icc a b,
      (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} = (p x - p a) / (p b - p a) := by
  have := hP.isMarkovKernel
  refine ⟨fun h a ha b hb hab x hx ↦ ScaleCriterion.measureReal_eq_of_isScaleFunction hP h ha hb hab hx, fun h ↦ ?_⟩
  have hlt : StrictMonoOn p I := by
    intro a ha b hb hab
    refine lt_of_le_of_ne (hp ha hb hab.le) fun e ↦ ?_
    have h1 := (continuousOn_and_strictMonoOn_measure_firstHitTime_lt hP ha hb).2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) hab
    simp only [h a ha b hb hab a (Set.left_mem_Icc.2 hab.le), h a ha b hb hab b (Set.right_mem_Icc.2 hab.le), e, sub_self, div_zero,
      lt_irrefl] at h1
  have hf : ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ y ∈ Set.Icc a b, p y =
      p a + (p b - p a) * (P (y : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} := by
    intro a ha b hb hab y hy
    rw [h a ha b hb hab y hy, mul_div_cancel₀ _ (sub_ne_zero.2 (hlt ha hb hab).ne')]
    ring
  have hc : ∀ a ∈ I, ∀ b ∈ I, a < b → ContinuousOn p (Set.Icc a b) := fun a ha b hb hab ↦
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_and_strictMonoOn_measure_firstHitTime_lt hP ha hb).1)).congr
      (hf a ha b hb hab)
  refine ⟨ScaleCriterion.continuousOn_of_compact_subintervals hc, hlt, fun a ha b hb x hx ↦ ?_⟩
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · have he : scaledExitProcess p a a = fun _ _ ↦ p a := by
      funext t w
      rw [scaledExitProcess, max_eq_left (min_le_left _ _)]
    rw [he]
    exact martingale_const _ _ _
  · have key := ScaleCriterion.scaledExitProcess_ae_eq_condExp hP.toIsDiffusion hab.le (hc a ha b hb hab) (hp.mono (hP.ordConnected.out ha hb))
      (hf a ha b hb hab) hx
    refine ⟨ScaleCriterion.stronglyAdapted hP.toIsDiffusion hab.le (hc a ha b hb hab), fun s t hst ↦ ?_⟩
    exact (condExp_congr_ae (key t)).trans ((condExp_condExp_of_le ((Filtration.pathRightCont Continuous).mono hst)
      ((Filtration.pathRightCont Continuous).le t)).trans (key s).symm)

end Kallenberg.Internal.OneDimensionalDiffusions
