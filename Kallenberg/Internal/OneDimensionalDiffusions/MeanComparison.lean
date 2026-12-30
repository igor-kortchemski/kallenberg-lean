/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundaryLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.IntegratedExit
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.OneDimensionalDiffusions.IntegratedExit
public import Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
-- `import all` for the private `coe_image_uIcc`
import all Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
public import Kallenberg.Internal.OneDimensionalDiffusions.SpaceMaximum
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Auxiliary results: Maximum principle for equality of laws

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`: two regular
diffusions on natural scale in the same interval, with the same mean exit times and the same
behavior at the ends, are equal. The time integrals of the means of a continuous function of the
state are compared by a maximum principle. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open StateContinuity IntegratedExit BoundaryLimit

variable {I : Set ℝ} {P Q : Kernel EReal (ContinuousPath EReal)}

namespace MeanComparison

/-! ### The laws of the paths are determined by the means of the continuous functions of the state
-/

/-- Under a law of a diffusion the coordinate process has the transition kernels given by the
diffusion. -/
private lemma hasTransitionKernels (h : IsDiffusion I P) (x : EReal) :
    HasTransitionKernels (fun t (w : ContinuousPath EReal) ↦ w.1 t) (Filtration.pathRightCont Continuous)
      (fun s t ↦ P.map fun w : ContinuousPath EReal ↦ w.1 (t - s)) (P x) := by
  have := h.isMarkovKernel
  have hP := Restart.family h
  refine ⟨hP.adapted, fun s t _ ↦ Kernel.IsMarkovKernel.map _ (TimeValues.measurable_continuousPath_eval_EReal (t - s)), fun s t hst B hB ↦ ?_⟩
  have hB' : MeasurableSet {w : ContinuousPath EReal | w.1 (t - s) ∈ B} := TimeValues.measurable_continuousPath_eval_EReal _ hB
  have h1 := hP.condProb_shift x s hB'
  have h2 : ContinuousPath.shift s ⁻¹' {w : ContinuousPath EReal | w.1 (t - s) ∈ B} = (fun w : ContinuousPath EReal ↦ w.1 t) ⁻¹' B := by
    ext w
    change w.1 (t - s + s) ∈ B ↔ w.1 t ∈ B
    rw [tsub_add_cancel_of_le hst]
  rw [h2] at h1
  filter_upwards [h1] with w hw
  rw [hw, Measure.real, Measure.real, Kernel.map_apply' _ (TimeValues.measurable_continuousPath_eval_EReal _) _ hB]
  rfl

/-- Two diffusions with the same means of the continuous functions of the state, at all times and
from all states, are equal. -/
private lemma eq_of_obs_eq (hp : IsDiffusion I P) (hq : IsDiffusion I Q)
    (h : ∀ (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal), obs P f t x = obs Q f t x) : P = Q := by
  have := hp.isMarkovKernel
  have := hq.isMarkovKernel
  have hK (t : ℝ≥0) : (P.map fun w : ContinuousPath EReal ↦ w.1 t) = Q.map fun w : ContinuousPath EReal ↦ w.1 t := by
    refine Kernel.ext fun x ↦ ?_
    rw [Kernel.map_apply _ (TimeValues.measurable_continuousPath_eval_EReal t), Kernel.map_apply _ (TimeValues.measurable_continuousPath_eval_EReal t)]
    have := Measure.isFiniteMeasure_map (P x) (fun w : ContinuousPath EReal ↦ w.1 t)
    have := Measure.isFiniteMeasure_map (Q x) (fun w : ContinuousPath EReal ↦ w.1 t)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact h f.toContinuousMap t x
  refine Kernel.ext fun x ↦ TimeValues.inj ?_
  have h1 := hasTransitionKernels hp x
  have h2 := hasTransitionKernels hq x
  simp only [← hK] at h2
  refine map_path_eq_of_hasTransitionKernels h1 h2 ?_
  have h0 {R : Kernel EReal (ContinuousPath EReal)} (hR : IsDiffusion I R) :
      (R x).map (fun w : ContinuousPath EReal ↦ w.1 ⊥) = Measure.dirac x := by
    have := hR.isMarkovKernel
    have h3 : (fun w : ContinuousPath EReal ↦ w.1 ⊥) =ᵐ[R x] fun _ ↦ x := hR.ae_eval_zero x
    rw [Measure.map_congr h3, Measure.map_const, measure_univ, one_smul]
  exact (h0 hp).trans (h0 hq).symm

/-! ### Regularity of the integrated mean -/

/-- The integrated mean is Lipschitz in the time, uniformly in the starting point. -/
private lemma lipschitz_U [IsMarkovKernel P] (f : C(EReal, ℝ)) (x : EReal) : LipschitzWith ‖f‖₊ fun t : ℝ≥0 ↦ U P f t x := by
  have key {s t : ℝ≥0} (hst : s ≤ t) : dist (U P f t x) (U P f s x) ≤ ‖f‖ * (t - s : ℝ) := by
    have hi (r : ℝ≥0) : IntegrableOn (fun u ↦ obs P f u x) (Set.Iic r) lebesgueNNReal := by
      have := isFiniteMeasure_Iic r
      exact Integrable.of_bound (continuous_obs f x).measurable.aestronglyMeasurable ‖f‖ (ae_of_all _ fun u ↦ norm_obs_le f u x)
    have hu : ∫ u in Set.Iic t, obs P f u x ∂lebesgueNNReal =
        ∫ u in Set.Iic s, obs P f u x ∂lebesgueNNReal + ∫ u in Set.Ioc s t, obs P f u x ∂lebesgueNNReal := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hi s) ((hi t).mono_set Set.Ioc_subset_Iic_self),
        Set.Iic_union_Ioc_eq_Iic hst]
    have hm := Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc s t
    have hb := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc s t) (C := ‖f‖)
      (f := fun u ↦ obs P f u x) (by rw [hm]; exact tsub_le_self.trans_lt ENNReal.coe_lt_top) fun u _ ↦ norm_obs_le f u x
    rw [Measure.real, hm, ← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub hst] at hb
    rw [dist_eq_norm, U, U, hu, add_sub_cancel_left]
    exact hb
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [coe_nnnorm, NNReal.dist_eq]
  rcases le_total s t with hst | hst
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
    exact key hst
  · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
    exact key hst

/-- The integrated mean vanishes at the time `0`. -/
private lemma U_zero (f : C(EReal, ℝ)) (x : EReal) : U P f 0 x = 0 := by
  have h : lebesgueNNReal (Set.Iic (0 : ℝ≥0)) = 0 := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; rfl
  rw [U, Measure.restrict_eq_zero.2 h, integral_zero_measure]

/-- The integrated mean over `[0, t]` is at most `t` times the norm of the function. -/
private lemma abs_U_le [IsMarkovKernel P] (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) : |U P f t x| ≤ ‖f‖ * t := by
  have h := (lipschitz_U (P := P) f x).dist_le_mul t 0
  rwa [U_zero, dist_zero_right, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg, coe_nnnorm,
    Real.norm_eq_abs] at h

/-- The integrated mean is jointly continuous in the finite starting point of the closure of `I` and
in the time. -/
private lemma continuousOn_U (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (f : C(EReal, ℝ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ U P f p.2.toNNReal (p.1 : EReal)) (closure I ×ˢ Set.Ici 0) := by
  have := hp.isMarkovKernel
  have h1 (t : ℝ≥0) : ContinuousOn (U P f t) ((↑) '' closure I) := by
    have := isFiniteMeasure_Iic t
    exact continuousOn_of_dominated (F := fun (z : EReal) (s : ℝ≥0) ↦ obs P f s z) (bound := fun _ ↦ ‖f‖)
      (fun z _ ↦ (continuous_obs f z).measurable.aestronglyMeasurable) (fun z _ ↦ ae_of_all _ fun s ↦ norm_obs_le f s z)
      (integrable_const _) (ae_of_all _ fun s ↦ cont hp hs f s)
  have h2 : ContinuousOn (fun p : EReal × ℝ≥0 ↦ U P f p.2 p.1) (((↑) '' closure I) ×ˢ Set.univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ‖f‖₊ (fun z _ ↦ (lipschitz_U f z).lipschitzOnWith) fun t _ ↦ h1 t
  exact h2.comp (f := fun p : ℝ × ℝ ↦ ((p.1 : EReal), p.2.toNNReal))
    ((continuous_coe_real_ereal.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨⟨p.1, hp.1, rfl⟩, trivial⟩

/-! ### Bounds for the increment of the integrated mean -/

/-- If the increment of the function under the transition of duration `t` is at least `c` along the
path before the optional time `τ`, then the increment of the integrated mean up to `τ` is at least
`c` times the mean of `τ`. -/
private lemma le_increment (hp : IsRegularDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞) {c : ℝ}
    (hc : ∀ᵐ w ∂P x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ w → c ≤ obs P f t (w.1 s) - f (w.1 s)) :
    c * (∫⁻ w, timeToENNReal (τ w) ∂P x).toReal ≤ (∫ w, U P f t (w.1 ((τ w).untopD 0)) ∂P x) - U P f t x := by
  have := hp.isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hD := measurableSet_before ht
  have hm : Measurable fun w ↦ timeToENNReal (τ w) := by
    simp only [← Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    exact measurable_measure_prodMk_left (ν := lebesgueNNReal) hD
  have hfin := ae_lt_top hm hf.ne
  have hk : Measurable fun z : ContinuousPath EReal × ℝ≥0 ↦ obs P f t (z.1.1 z.2) - f (z.1.1 z.2) :=
    ((measurable_obs f t).comp (TimeValues.joint.comp measurable_swap)).sub ((measurable_joint f).comp measurable_swap)
  have hkC (y : EReal) : ‖obs P f t y - f y‖ ≤ ‖f‖ + ‖f‖ := norm_sub_le_of_le (norm_obs_le f t _) (f.norm_coe_le_norm _)
  have hmeas : AEStronglyMeasurable
      (fun w ↦ ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, (obs P f t (w.1 s) - f (w.1 s)) ∂lebesgueNNReal) (P x) := by
    have h1 := (hk.indicator hD).stronglyMeasurable.integral_prod_right' (ν := lebesgueNNReal)
    refine h1.aestronglyMeasurable.congr (ae_of_all _ fun w ↦ ?_)
    exact integral_indicator (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ w))
  have hτi : Integrable (fun w ↦ (timeToENNReal (τ w)).toReal) (P x) := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf.ne
  have hint : Integrable
      (fun w ↦ ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, (obs P f t (w.1 s) - f (w.1 s)) ∂lebesgueNNReal) (P x) := by
    refine Integrable.mono' (hτi.const_mul (‖f‖ + ‖f‖)) hmeas ?_
    filter_upwards [hfin] with w hw
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w})
      (by rw [Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]; exact hw) fun s _ ↦ hkC (w.1 s)
    rwa [Measure.real, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt] at h1
  rw [identity hp f t x ht hf, ← integral_toReal hm.aemeasurable hfin, ← integral_const_mul]
  refine integral_mono_ae (hτi.const_mul c) hint ?_
  filter_upwards [hfin, hc] with w hw hcw
  have hfw : lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} < ∞ := by rwa [Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
  have h1 : ∫ _ in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, c ∂lebesgueNNReal = c * (timeToENNReal (τ w)).toReal := by
    rw [setIntegral_const, Measure.real, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt, smul_eq_mul, mul_comm]
  change c * (timeToENNReal (τ w)).toReal ≤ _
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_const hfw.ne) ?_ (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ w)) fun s hs ↦ hcw s hs
  have : IsFiniteMeasure (lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}) := isFiniteMeasure_restrict.2 hfw.ne
  exact Integrable.of_bound (hk.comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ fun s ↦ hkC (w.1 s))

/-- The mean of the opposite function is the opposite of the mean. -/
private lemma obs_neg (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) : obs P (-f : C(EReal, ℝ)) t x = -obs P f t x :=
  integral_neg _

/-- The integrated mean of the opposite function is the opposite of the integrated mean. -/
private lemma U_neg (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) : U P (-f) t x = -U P f t x := by
  simp only [U, obs_neg]
  exact integral_neg _

/-- The version of `le_increment` for an upper bound. -/
private lemma increment_le (hp : IsRegularDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞) {c : ℝ}
    (hc : ∀ᵐ w ∂P x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ w → obs P f t (w.1 s) - f (w.1 s) ≤ c) :
    (∫ w, U P f t (w.1 ((τ w).untopD 0)) ∂P x) - U P f t x ≤ c * (∫⁻ w, timeToENNReal (τ w) ∂P x).toReal := by
  have h := le_increment hp (-f) t x ht hf (c := -c) (by
    filter_upwards [hc] with w hw s hs
    have h1 := hw s hs
    rw [obs_neg, ContinuousMap.neg_apply]
    linarith)
  simp only [U_neg, integral_neg] at h
  linarith

/-- An optional time which is almost surely positive has a positive mean. -/
private lemma mean_pos [IsMarkovKernel P] (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (h : ∀ᵐ w ∂P x, 0 < τ w) : 0 < ∫⁻ w, timeToENNReal (τ w) ∂P x := by
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hm : Measurable fun w ↦ timeToENNReal (τ w) := by
    simp only [← Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    exact measurable_measure_prodMk_left (ν := lebesgueNNReal) (measurableSet_before ht)
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [lintegral_eq_zero_iff hm] at h0
  obtain ⟨w, hw, hw'⟩ := (h.and h0).exists
  have h1 : timeToENNReal (τ w) = 0 := hw'
  cases hτ : τ w with
  | top => rw [hτ] at h1; exact ENNReal.top_ne_zero h1
  | coe s =>
    rw [hτ] at h1 hw
    exact (WithTop.coe_pos.1 hw).ne' (ENNReal.coe_eq_zero.1 h1)

/-- The comparison of the increments of the integrated means of two diffusions, up to an optional
time with the same mean for both. -/
private lemma lt_increment_sub (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal)
    {τ : ContinuousPath EReal → WithTop ℝ≥0} (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞) (he : (∫⁻ w, timeToENNReal (τ w) ∂P x) = ∫⁻ w, timeToENNReal (τ w) ∂Q x)
    (h0 : ∀ᵐ w ∂P x, 0 < τ w) {c d : ℝ} (hdc : d < c)
    (hc : ∀ᵐ w ∂P x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ w → c ≤ obs P f t (w.1 s) - f (w.1 s))
    (hd : ∀ᵐ w ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ w → obs Q f t (w.1 s) - f (w.1 s) ≤ d) :
    U P f t x - U Q f t x < (∫ w, U P f t (w.1 ((τ w).untopD 0)) ∂P x) - ∫ w, U Q f t (w.1 ((τ w).untopD 0)) ∂Q x := by
  have := hp.isMarkovKernel
  have h1 := le_increment hp f t x ht hf hc
  have h2 := increment_le hq f t x ht (he ▸ hf) hd
  rw [← he] at h2
  have h3 := mul_lt_mul_of_pos_right hdc (ENNReal.toReal_pos (mean_pos x ht h0).ne' hf.ne)
  linarith

/-! ### The two cases of a contact point -/

/-- A path which does not start at a state hits it at a positive time. -/
private lemma firstHitTime_pos (w : ContinuousPath EReal) {y : EReal} (hy : w.1 0 ≠ y) : 0 < firstHitTime y w.1 :=
  pos_iff_ne_zero.2 fun h ↦ hy ((firstHitTime_eq_coe_iff w.2 y 0).1 h).1

/-- The mean of a function of the state at the exit of `[a, b]`, for a diffusion on natural scale.
-/
private lemma integral_exit (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hx : x ∈ Set.Icc a b) (h : EReal → ℝ) :
    ∫ w, h (w.1 ((firstHitTimePair (a : EReal) b w.1).untopD 0)) ∂P (x : EReal) = h a + (h b - h a) * ((x - a) / (b - a)) := by
  have := hp.isMarkovKernel
  have h1 := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs ha hb hab hx
  simp only [id_eq] at h1
  rw [← h1, ← ScaleCriterion.integral_exitValue (fun y : ℝ ↦ h y) a b]
  refine integral_congr_ae ?_
  filter_upwards [CrossingLaw.ae_firstHitTimePair_lt_top hp ha hb (Set.Icc_subset_uIcc hx)] with w hw
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw.ne
  rw [← hr, WithTop.untopD_coe, ScaleCriterion.exitValue]
  by_cases hE : firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1
  · rw [firstHitTimePair, min_eq_right hE.le] at hr
    rw [((firstHitTime_eq_coe_iff w.2 _ r).1 hr.symm).1, Set.indicator_of_mem (by exact hE)]
    ring
  · rw [firstHitTimePair, min_eq_left (not_lt.1 hE)] at hr
    rw [((firstHitTime_eq_coe_iff w.2 _ r).1 hr.symm).1, Set.indicator_of_notMem (by exact hE)]
    ring

/-- There is no affine upper contact, with a positive derivative in time, at an interior point. -/
private lemma not_contact_interior (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (hs : IsOnNaturalScale I P)
    (ht : IsOnNaturalScale I Q) (hm : Match I P Q) (f : C(EReal, ℝ)) (t : ℝ≥0) {x : ℝ} (hx : x ∈ interior I) {c d m : ℝ} (hdc : d < c)
    (hev : ∀ᶠ y : ℝ in 𝓝[closure I] x, (c ≤ obs P f t y - f y ∧ obs Q f t y - f y ≤ d) ∧
      U P f t y - U Q f t y ≤ U P f t x - U Q f t x + m * (y - x)) : False := by
  have hnhds : closure I ∈ 𝓝 x := mem_of_superset (mem_interior_iff_mem_nhds.1 hx) subset_closure
  rw [nhdsWithin_eq_nhds.2 hnhds] at hev
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev.and (isOpen_interior.mem_nhds hx))
  rw [Real.closedBall_eq_Icc] at hsub
  have hab : x - ε < x + ε := by linarith
  have haS := hsub (Set.left_mem_Icc.2 hab.le)
  have hbS := hsub (Set.right_mem_Icc.2 hab.le)
  have hxab : x ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have haI := interior_subset haS.2
  have hbI := interior_subset hbS.2
  have hin {R : Kernel EReal (ContinuousPath EReal)} (hR : IsDiffusion I R) : ∀ᵐ w ∂R (x : EReal), ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) < firstHitTimePair ((x - ε : ℝ) : EReal) ((x + ε : ℝ) : EReal) w.1 →
        ∃ y : ℝ, w.1 s = (y : EReal) ∧ y ∈ Set.Icc (x - ε) (x + ε) := by
    filter_upwards [hR.ae_eval_zero x] with w hw s hsτ
    obtain ⟨y, hy, hwy, -⟩ := ScaleCriterion.scaledExitProcess_of_lt id w
      (by rw [hw]; exact ⟨EReal.coe_le_coe_iff.2 hxab.1.le, EReal.coe_le_coe_iff.2 hxab.2.le⟩) hsτ
    exact ⟨y, hwy, Set.Ioo_subset_Icc_self hy⟩
  have hfin : meanExitTime P ((x - ε : ℝ) : EReal) ((x + ε : ℝ) : EReal) x < ∞ := by
    obtain ⟨C, hC⟩ := (exists_meanExitTime_le hp haI hbI).1
    exact (hC x (Set.Ioo_subset_Icc_self hxab)).trans_lt ENNReal.coe_lt_top
  have key := lt_increment_sub hp hq f t (x : EReal) (HitEvents.hit_pair ((x - ε : ℝ) : EReal) ((x + ε : ℝ) : EReal)) hfin
    (hm.1 _ haS.2 _ hbS.2 x hxab) (by
      filter_upwards [hp.ae_eval_zero x] with w hw
      refine lt_min (firstHitTime_pos w ?_) (firstHitTime_pos w ?_) <;> rw [hw] <;> refine EReal.coe_injective.ne ?_ <;> linarith) hdc (by
      filter_upwards [hin hp.toIsDiffusion] with w hw s hsτ
      obtain ⟨y, hwy, hy⟩ := hw s hsτ
      rw [hwy]
      exact (hsub hy).1.1.1) (by
      filter_upwards [hin hq.toIsDiffusion] with w hw s hsτ
      obtain ⟨y, hwy, hy⟩ := hw s hsτ
      rw [hwy]
      exact (hsub hy).1.1.2)
  rw [integral_exit hp hs haI hbI hab (Set.Ioo_subset_Icc_self hxab), integral_exit hq ht haI hbI hab (Set.Ioo_subset_Icc_self hxab)] at key
  have hhalf : (x - (x - ε)) / (x + ε - (x - ε)) = 1 / 2 := by
    have : x + ε - (x - ε) = 2 * ε := by ring
    rw [this]
    field_simp
    ring
  rw [hhalf] at key
  have h1 := haS.1.2
  have h2 := hbS.1.2
  have h3 : m * (x - ε - x) + m * (x + ε - x) = 0 := by ring
  linarith

/-- There is no upper contact by a constant, with a positive derivative in time, at a reflecting
end. -/
private lemma not_contact_end (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (hm : Match I P Q) (f : C(EReal, ℝ)) (t : ℝ≥0)
    {x : ℝ} (hx : x ∈ closure I \ interior I) (hr : IsReflectingPoint P (x : EReal)) {c d : ℝ} (hdc : d < c)
    (hev : ∀ᶠ y : ℝ in 𝓝[closure I] x, (c ≤ obs P f t y - f y ∧ obs Q f t y - f y ≤ d) ∧
      U P f t y - U Q f t y ≤ U P f t x - U Q f t x) : False := by
  have hxI : x ∈ I := by
    obtain ⟨z, hz, hzx⟩ := (isReflectingPoint_iff_not_isAbsorbingPoint hp (x : EReal)).2 hr
    rwa [EReal.coe_injective hzx] at hz
  have hconv : Convex ℝ I := hp.ordConnected.convex
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hxcl : x ∈ closure (interior I) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hp.nonempty_interior]
    exact hx.1
  obtain ⟨b, hb, hxb⟩ := Metric.mem_closure_iff.1 hxcl ε hε
  have hne : x ≠ b := fun h ↦ hx.2 (h ▸ hb)
  have hbI := interior_subset hb
  have huI : Set.uIcc x b ⊆ {y : ℝ | (c ≤ obs P f t y - f y ∧ obs Q f t y - f y ≤ d) ∧
      U P f t y - U Q f t y ≤ U P f t x - U Q f t x} := by
    intro y hy
    refine hsub ⟨?_, subset_closure (hp.ordConnected.uIcc_subset hxI hbI hy)⟩
    exact (convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) (by rwa [Metric.mem_ball, dist_comm]) hy
  obtain ⟨lo, hi, -, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := hint ▸ ⟨b, hb, rfl⟩
  have hxe : (x : EReal) = lo ∨ (x : EReal) = hi := by
    have h1 : (x : EReal) ∈ intervalEndpoints I := by
      refine ⟨subset_closure ⟨x, hxI, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzx⟩
      exact hx.2 (by rwa [EReal.coe_injective hzx] at hz)
    rw [hends] at h1
    simpa using h1
  have hin {R : Kernel EReal (ContinuousPath EReal)} (hR : IsDiffusion I R) : ∀ᵐ w ∂R (x : EReal), ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) < firstHitTime (b : EReal) w.1 → ∃ y : ℝ, w.1 s = (y : EReal) ∧ y ∈ Set.uIcc x b := by
    filter_upwards [hR.ae_eval_zero x, hR.ae_mem_closure x hxI] with w hw hwcl s hsτ
    have h1 : w.1 s ∈ Set.Icc lo hi := by
      rw [← hcl]
      exact hwcl s
    have h2 : (b : EReal) ∉ Set.uIcc (x : EReal) (w.1 s) := fun h ↦
      hsτ.not_ge ((HitEvents.cross w (by rwa [hw])).trans (HitEvents.firstHitTime_le rfl))
    have h3 : w.1 s ∈ Set.uIcc (x : EReal) b := by
      rcases hxe with h | h
      · rw [h, Set.uIcc_of_le h1.1] at h2
        rw [h, Set.uIcc_of_le hbIoo.1.le]
        exact ⟨h1.1, not_lt.1 fun h4 ↦ h2 ⟨hbIoo.1.le, h4.le⟩⟩
      · rw [h, Set.uIcc_of_ge h1.2] at h2
        rw [h, Set.uIcc_of_ge hbIoo.2.le]
        exact ⟨not_lt.1 fun h4 ↦ h2 ⟨h4.le, hbIoo.2.le⟩, h1.2⟩
    rw [← coe_image_uIcc] at h3
    obtain ⟨y, hy, hyw⟩ := h3
    exact ⟨y, hyw.symm, hy⟩
  have hfin : (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (x : EReal)) < ∞ := by
    obtain ⟨C, hC⟩ := ReflectPassage.mean hp hx hr hbI hne
    exact (hC x Set.left_mem_uIcc).trans_lt ENNReal.coe_lt_top
  have he := (hm.2 x hx).2 hr b hb
  have hexit {R : Kernel EReal (ContinuousPath EReal)} (hR : IsDiffusion I R)
      (hRf : (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂R (x : EReal)) < ∞) (h : EReal → ℝ) :
      ∫ w, h (w.1 ((firstHitTime (b : EReal) w.1).untopD 0)) ∂R (x : EReal) = h b := by
    have := hR.isMarkovKernel
    have h1 : ∀ᵐ w ∂R (x : EReal), h (w.1 ((firstHitTime (b : EReal) w.1).untopD 0)) = h b := by
      filter_upwards [ae_ne_top (x : EReal) (HitEvents.hit (b : EReal)) hRf] with w hw
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
      rw [← hr, WithTop.untopD_coe, ((firstHitTime_eq_coe_iff w.2 _ r).1 hr.symm).1]
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have key := lt_increment_sub hp hq f t (x : EReal) (HitEvents.hit (b : EReal)) hfin he (by
      filter_upwards [hp.ae_eval_zero x] with w hw
      refine firstHitTime_pos w ?_
      rw [hw]
      exact EReal.coe_injective.ne hne) hdc (by
      filter_upwards [hin hp.toIsDiffusion] with w hw s hsτ
      obtain ⟨y, hwy, hy⟩ := hw s hsτ
      rw [hwy]
      exact (huI hy).1.1) (by
      filter_upwards [hin hq.toIsDiffusion] with w hw s hsτ
      obtain ⟨y, hwy, hy⟩ := hw s hsτ
      rw [hwy]
      exact (huI hy).1.2)
  rw [hexit hp.toIsDiffusion hfin, hexit hq.toIsDiffusion (he ▸ hfin)] at key
  exact absurd (huI Set.right_mem_uIcc).2 (not_le.2 key)

/-! ### The comparison -/

/-- The mean of a function of the state from an absorbing state. -/
private lemma obs_of_absorbing [IsMarkovKernel P] {x : EReal} (h : IsAbsorbingPoint P x) (f : C(EReal, ℝ)) (t : ℝ≥0) :
    obs P f t x = f x := by
  have h1 : ∀ᵐ w ∂P x, f (w.1 t) = f x := by
    filter_upwards [h] with w hw
    rw [hw t]
  rw [obs, integral_congr_ae h1, integral_const, probReal_univ, one_smul]

/-- One inequality between the integrated means of two matched diffusions. -/
private lemma U_le (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (hs : IsOnNaturalScale I P) (ht : IsOnNaturalScale I Q)
    (hm : Match I P Q) (f : C(EReal, ℝ)) {x : ℝ} (hx : x ∈ closure I) {t : ℝ} (h0 : 0 < t) :
    U P f t.toNNReal x ≤ U Q f t.toNNReal x := by
  have := hp.isMarkovKernel
  have := hq.isMarkovKernel
  by_contra! hlt
  obtain ⟨y, hy, r, hr, -, hG, m, hm0, hev⟩ := SpaceMaximum.contact (J := closure I) isClosed_closure
    hp.ordConnected.convex.closure.ordConnected
    (F := fun y s ↦ U P f s.toNNReal y - U Q f s.toNNReal y) (G := fun y s ↦ obs P f s.toNNReal y - obs Q f s.toNNReal y)
    ((continuousOn_U hp hs f).sub (continuousOn_U hq ht f)) (fun T ↦ by
      refine ⟨‖f‖ * T + ‖f‖ * T, ?_⟩
      rintro _ ⟨⟨z, s⟩, ⟨-, hs0, hsT⟩, rfl⟩
      have h1 := (abs_le.1 (abs_U_le (P := P) f s.toNNReal z)).2
      have h2 := (abs_le.1 (abs_U_le (P := Q) f s.toNNReal z)).1
      rw [Real.coe_toNNReal s hs0] at h1 h2
      have h3 : ‖f‖ * s ≤ ‖f‖ * T := mul_le_mul_of_nonneg_left hsT (norm_nonneg f)
      change U P f s.toNNReal z - U Q f s.toNNReal z ≤ _
      linarith) (fun z _ ↦ by simp [U_zero]) (fun z _ s hs0 ↦ (derivative P f z hs0).sub (derivative Q f z hs0))
    ⟨x, hx, t, h0, sub_pos.2 hlt⟩
  -- a constant strictly between the two increments, with margins near the contact point
  have hcont {R : Kernel EReal (ContinuousPath EReal)} (hR : IsRegularDiffusion I R) (hRs : IsOnNaturalScale I R) :
      Tendsto (fun z : ℝ ↦ obs R f r.toNNReal z - f z) (𝓝[closure I] y) (𝓝 (obs R f r.toNNReal y - f y)) :=
    (((cont hR hRs f r.toNNReal).comp continuous_coe_real_ereal.continuousOn (Set.mapsTo_image _ _)).sub
      (f.continuous.comp continuous_coe_real_ereal).continuousOn) y hy
  obtain ⟨e, he1, he2⟩ := exists_between (show obs Q f r.toNNReal y - f y < obs P f r.toNNReal y - f y by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_between he2
  have hev' : ∀ᶠ z : ℝ in 𝓝[closure I] y, (c ≤ obs P f r.toNNReal z - f z ∧ obs Q f r.toNNReal z - f z ≤ e) ∧
      U P f r.toNNReal z - U Q f r.toNNReal z ≤ U P f r.toNNReal y - U Q f r.toNNReal y + m * (z - y) := by
    filter_upwards [(hcont hp hs).eventually_const_lt hc2, (hcont hq ht).eventually_lt_const he1, hev] with z h1 h2 h3
    exact ⟨⟨h1.le, h2.le⟩, h3⟩
  by_cases hyI : y ∈ interior I
  · exact not_contact_interior hp hq hs ht hm f r.toNNReal hyI hc1 hev'
  · by_cases ha : IsAbsorbingPoint P (y : EReal)
    · rw [obs_of_absorbing ha, obs_of_absorbing ((hm.2 y ⟨hy, hyI⟩).1.1 ha), sub_self] at hG
      exact lt_irrefl _ hG
    · have hconv : Convex ℝ I := hp.ordConnected.convex
      have hm1 : m = 0 := hm0 fun h ↦ hyI (by
        rwa [hconv.interior_closure_eq_interior_of_nonempty_interior hp.nonempty_interior] at h)
      simp only [hm1, zero_mul, add_zero] at hev'
      exact not_contact_end hp hq hm f r.toNNReal ⟨hy, hyI⟩
        ((isReflectingPoint_iff_not_isAbsorbingPoint hp (y : EReal)).1.2 ha) hc1 hev'

/-- The matching relation is symmetric. -/
private lemma match_symm (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (hm : Match I P Q) : Match I Q P := by
  refine ⟨fun a ha b hb x hx ↦ (hm.1 a ha b hb x hx).symm, fun e he ↦ ⟨(hm.2 e he).1.symm, fun hr b hb ↦ ((hm.2 e he).2 ?_ b hb).symm⟩⟩
  exact (isReflectingPoint_iff_not_isAbsorbingPoint hp (e : EReal)).1.2 fun ha ↦
    (isReflectingPoint_iff_not_isAbsorbingPoint hq (e : EReal)).1.1 hr ((hm.2 e he).1.1 ha)

/-- Two regular diffusions on natural scale in the same interval, with the same mean exit times from
the bounded intervals inside, the same absorbing finite ends, and the same mean passage times from
the reflecting ends, are equal. -/
theorem equal (hp : IsRegularDiffusion I P) (hq : IsRegularDiffusion I Q) (hs : IsOnNaturalScale I P) (ht : IsOnNaturalScale I Q)
    (hm : Match I P Q) : P = Q := by
  have := hp.isMarkovKernel
  have := hq.isMarkovKernel
  refine eq_of_obs_eq hp.toIsDiffusion hq.toIsDiffusion fun f t x ↦ ?_
  by_cases hx : x ∈ ((↑) '' I : Set EReal)
  · obtain ⟨x, hxI, rfl⟩ := hx
    rcases eq_or_ne t 0 with rfl | ht0
    · have h0 {R : Kernel EReal (ContinuousPath EReal)} (hR : IsDiffusion I R) : obs R f 0 (x : EReal) = f x := by
        have := hR.isMarkovKernel
        have h1 : ∀ᵐ w ∂R (x : EReal), f (w.1 0) = f x := by
          filter_upwards [hR.ae_eval_zero x] with w hw
          rw [hw]
        rw [obs, integral_congr_ae h1, integral_const, probReal_univ, one_smul]
      rw [h0 hp.toIsDiffusion, h0 hq.toIsDiffusion]
    · have hpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      have h1 := derivative P f x hpos
      have h2 := derivative Q f x hpos
      have h3 : (fun r : ℝ ↦ U P f r.toNNReal (x : EReal)) =ᶠ[𝓝 (t : ℝ)] fun r : ℝ ↦ U Q f r.toNNReal (x : EReal) := by
        filter_upwards [Ioi_mem_nhds hpos] with r hr
        exact le_antisymm (U_le hp hq hs ht hm f (subset_closure hxI) hr)
          (U_le hq hp ht hs (match_symm hp hq hm) f (subset_closure hxI) hr)
      have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
      rwa [Real.toNNReal_coe] at h4
  · rw [obs_of_absorbing (hp.ae_eq_of_notMem x hx), obs_of_absorbing (hq.ae_eq_of_notMem x hx)]

end MeanComparison
end Internal.OneDimensionalDiffusions
end Kallenberg
