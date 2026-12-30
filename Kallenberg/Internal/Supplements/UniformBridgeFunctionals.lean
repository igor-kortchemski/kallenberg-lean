/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Mathlib.Probability.HasLaw
import Kallenberg.Internal.Supplements.BrownianBridge
import Kallenberg.Internal.Supplements.BridgePathProperties
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Auxiliary results ([kallenberg2021], 14.17)

Lemmas for the proofs of the statements of `Kallenberg.Brownian.BridgeExtrema`.

A path `f` on `[0, 1]` with `f 0 = f 1` is seen as a function on the circle. The path shifted by `u`
is `t ↦ f (u + t) - f u`, with `u + t` taken modulo `1`. The law of a Brownian bridge is invariant
under each shift, so the law of a functional of the bridge may be computed by an average over `u`,
for a fixed path. For the occupation time of `(0, ∞)` and for the time of the maximum, this average
is the uniform law. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Supplements

/-! ### Rotations of the unit interval -/

/-- The representative in `[0, 1)` of a point of the circle, as a point of `[0, 1]`. -/
private noncomputable def circleToI (x : UnitAddCircle) : I :=
  ⟨AddCircle.equivIco 1 0 x, (AddCircle.equivIco 1 0 x).2.1, by
    simpa using (AddCircle.equivIco 1 0 x).2.2.le⟩

private lemma coe_circleToI (a : ℝ) : (circleToI (a : UnitAddCircle) : ℝ) = Int.fract a := by
  have h := AddCircle.coe_equivIco_mk_apply (1 : ℝ) a
  rw [div_one, mul_one] at h
  exact h

private lemma circleToI_mk (x : UnitAddCircle) : (((circleToI x : I) : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

private lemma circleToI_coe {t : I} (ht : t ≠ 1) : circleToI ((t : ℝ) : UnitAddCircle) = t :=
  Subtype.ext ((coe_circleToI _).trans
    (Int.fract_eq_self.2 ⟨t.2.1, unitInterval.lt_one_iff_ne_one.2 ht⟩))

private lemma measurable_circleToI : Measurable circleToI :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable).subtype_mk

private lemma measurePreserving_coe_circle :
    MeasurePreserving (fun t : I ↦ ((t : ℝ) : UnitAddCircle)) volume volume := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact h.comp unitInterval.measurePreserving_coe

private lemma measurePreserving_circleToI : MeasurePreserving circleToI volume volume := by
  refine ⟨measurable_circleToI, ?_⟩
  rw [← measurePreserving_coe_circle.map_eq,
    Measure.map_map measurable_circleToI measurePreserving_coe_circle.measurable]
  have h : circleToI ∘ (fun t : I ↦ ((t : ℝ) : UnitAddCircle)) =ᵐ[volume] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) 1)]
      with t ht
    exact circleToI_coe ht
  rw [Measure.map_congr h, Measure.map_id]

/-- The rotation `t ↦ u + t` modulo `1` preserves Lebesgue measure on `[0, 1]`. -/
private lemma measurePreserving_rotation (x : UnitAddCircle) :
    MeasurePreserving (fun t : I ↦ circleToI (x + (t : ℝ))) volume volume :=
  measurePreserving_circleToI.comp ((measurePreserving_add_left volume x).comp measurePreserving_coe_circle)

/-- The reflection `u ↦ x - u` modulo `1` preserves Lebesgue measure on `[0, 1]`. -/
private lemma measurePreserving_reflection (x : UnitAddCircle) :
    MeasurePreserving (fun u : I ↦ circleToI (x - (u : ℝ))) volume volume :=
  measurePreserving_circleToI.comp
    ((Measure.measurePreserving_sub_left volume x).comp measurePreserving_coe_circle)

/-! ### The rank of a value of a path without flat levels -/

/-- If all level sets of a continuous function `g` on `[0, 1]` met at almost every time are null,
then the measure of the set where `g` exceeds `g u` is uniform on `[0, 1]`, for `u` uniform. -/
private lemma map_measureReal_lt_eq {g : I → ℝ} (hg : Continuous g)
    (h : ∀ᵐ u : I, volume {s : I | g s = g u} = 0) :
    (volume : Measure I).map (fun u ↦ volume.real {s : I | g u < g s}) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have hall (c : ℝ) : volume {s : I | g s = c} = 0 := by
    by_contra hc
    refine hc (measure_mono_null (fun u hu ↦ ?_) (ae_iff.1 h))
    have hu' : g u = c := hu
    simpa only [mem_ofPred_eq, hu'] using hc
  let H : ℝ → ℝ := fun x ↦ volume.real {s : I | x < g s}
  have hms (x : ℝ) : MeasurableSet {s : I | x < g s} := measurableSet_lt measurable_const hg.measurable
  have hanti : Antitone H := fun x y hxy ↦ measureReal_mono fun s (hs : y < g s) ↦ hxy.trans_lt hs
  have hHint : H = fun x ↦ ∫ s : I, {s : I | x < g s}.indicator (fun _ ↦ (1 : ℝ)) s := by
    funext x
    rw [integral_indicator_const _ (hms x), smul_eq_mul, mul_one]
  have hHc : Continuous H := by
    rw [hHint]
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ 1)
      (Eventually.of_forall fun y ↦ (measurable_const.indicator (hms y)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ fun s ↦ ?_) (integrable_const _) ?_
    · by_cases hs : y < g s <;> simp [indicator, hs]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hall x)] with s hs
      rcases lt_or_gt_of_ne (show g s ≠ x from hs) with h1 | h1
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [lt_mem_nhds h1] with y hy
        simp [indicator, hy.le]
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [gt_mem_nhds h1] with y hy
        simp [indicator, hy]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hC' (s : I) : |g s| ≤ C := hC s (mem_univ s)
  have hex {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∃ c, H c = a := by
    refine mem_range_of_exists_le_of_exists_ge hHc ⟨C, ?_⟩ ⟨-C - 1, ?_⟩
    · have : {s : I | C < g s} = ∅ := by
        ext s
        simpa using (abs_le.1 (hC' s)).2
      simpa [H, this] using h0
    · have : {s : I | -C - 1 < g s} = univ := by
        ext s
        have := (abs_le.1 (hC' s)).1
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        linarith
      simpa [H, this] using h1
  have hmeas : Measurable fun u ↦ H (g u) := (hHc.comp hg).measurable
  have hval {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : volume.real {u : I | H (g u) ≤ a} = a := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
    · rcases le_or_gt (a + ε) 1 with h2 | h2
      · obtain ⟨c, hc⟩ := hex (by linarith : 0 ≤ a + ε) h2
        rw [← hc]
        refine measureReal_mono fun u hu ↦ ?_
        by_contra hcu
        have h3 := hanti (not_lt.1 hcu)
        have h4 : H (g u) ≤ a := hu
        linarith
      · exact measureReal_le_one.trans h2.le
    · obtain ⟨c, hc⟩ := hex h0 h1
      conv_lhs => rw [← hc]
      refine measureReal_mono fun u (hu : c < g u) ↦ ?_
      exact (hanti hu.le).trans hc.le
  change (volume : Measure I).map (fun u ↦ H (g u)) = _
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  change _ = volume.restrict I (Iic a)
  rw [← unitInterval.measurePreserving_coe.map_eq, Measure.map_apply hmeas measurableSet_Iic,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  change volume {u : I | H (g u) ≤ a} = volume {t : I | (t : ℝ) ≤ a}
  rcases lt_or_ge a 0 with h0 | h0
  · have e1 : {u : I | H (g u) ≤ a} = ∅ := by
      ext u
      simpa using h0.trans_le measureReal_nonneg
    have e2 : {t : I | (t : ℝ) ≤ a} = ∅ := by
      ext t
      simpa using h0.trans_le t.2.1
    rw [e1, e2]
  rcases le_or_gt a 1 with h1 | h1
  · have e2 : {t : I | (t : ℝ) ≤ a} = Iic ⟨a, h0, h1⟩ := rfl
    rw [e2, unitInterval.volume_Iic, ← ofReal_measureReal, hval h0 h1]
  · have e1 : {u : I | H (g u) ≤ a} = univ := by
      ext u
      simpa using (measureReal_le_one (μ := (volume : Measure I))).trans h1.le
    have e2 : {t : I | (t : ℝ) ≤ a} = univ := by
      ext t
      simpa using t.2.2.trans h1.le
    rw [e1, e2]

/-! ### Shifted paths -/

/-- The path `f` minus an affine function, chosen so that the difference vanishes at `0` and at `1`.
-/
private noncomputable def tieDown (f : C(I, ℝ)) (t : I) : ℝ := f t - f 0 - t * (f 1 - f 0)

private lemma tieDown_eq {f : C(I, ℝ)} (h0 : f 0 = 0) (h1 : f 1 = 0) (t : I) : tieDown f t = f t := by
  simp [tieDown, h0, h1]

private lemma continuous_tieDown_circleToI (f : C(I, ℝ)) :
    Continuous fun x : UnitAddCircle ↦ tieDown f (circleToI x) := by
  have hc : Continuous (tieDown f) := by
    unfold tieDown
    fun_prop
  have h : (fun x : UnitAddCircle ↦ tieDown f (circleToI x)) =
      AddCircle.liftIco 1 0 fun x : ℝ ↦ tieDown f (projIcc 0 1 zero_le_one x) := by
    funext x
    exact congrArg (tieDown f) (projIcc_val zero_le_one (circleToI x)).symm
  rw [h]
  refine AddCircle.liftIco_zero_continuous ?_ (hc.comp continuous_projIcc).continuousOn
  rw [projIcc_left, projIcc_right]
  change tieDown f 0 = tieDown f 1
  simp [tieDown]

/-- The path `t ↦ f (u + t) - f u`, with `u + t` modulo `1`, for a path `f` that vanishes at `0` and
at `1`. In general an affine function is first subtracted from `f`. -/
private noncomputable def shiftPath (u : I) (f : C(I, ℝ)) : C(I, ℝ) where
  toFun t := tieDown f (circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ))) - tieDown f (circleToI (u : ℝ))
  continuous_toFun := by
    refine Continuous.sub ((continuous_tieDown_circleToI f).comp ?_) continuous_const
    exact continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

private lemma apply_circleToI {f : C(I, ℝ)} (h0 : f 0 = 0) (h1 : f 1 = 0) (u : I) :
    f (circleToI (u : ℝ)) = f u := by
  by_cases hu : u = 1
  · have h : circleToI ((u : ℝ) : UnitAddCircle) = 0 := Subtype.ext (by
      rw [coe_circleToI, hu]
      simp)
    rw [h, hu, h0, h1]
  · rw [circleToI_coe hu]

private lemma shiftPath_apply {f : C(I, ℝ)} (h0 : f 0 = 0) (h1 : f 1 = 0) (u t : I) :
    shiftPath u f t = f (circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ))) - f u := by
  change tieDown f _ - tieDown f _ = _
  rw [tieDown_eq h0 h1, tieDown_eq h0 h1, apply_circleToI h0 h1]

private lemma measurable_shiftPath : Measurable fun p : C(I, ℝ) × I ↦ shiftPath p.2 p.1 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_
  have hev : Measurable fun q : C(I, ℝ) × I ↦ tieDown q.1 q.2 := by
    refine Continuous.measurable ?_
    unfold tieDown
    fun_prop
  have hu : Measurable fun p : C(I, ℝ) × I ↦ ((p.2 : ℝ) : UnitAddCircle) :=
    AddCircle.measurable_mk'.comp (measurable_subtype_coe.comp measurable_snd)
  exact (hev.comp (measurable_fst.prodMk (measurable_circleToI.comp (hu.add_const _)))).sub
    (hev.comp (measurable_fst.prodMk (measurable_circleToI.comp hu)))

/-! ### Invariance of the law of the bridge -/

section Bridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}

/-- A process almost surely equal, at each time, to a pre-Brownian bridge is one too. -/
private lemma isPreBrownianBridgeReal_congr {Y : I → Ω → ℝ} (hX : IsPreBrownianBridgeReal X P)
    (h : ∀ t, X t =ᵐ[P] Y t) : IsPreBrownianBridgeReal Y P where
  isGaussianProcess := hX.isGaussianProcess.congr h
  integral_eval t := by rw [← integral_congr_ae (h t), hX.integral_eval]
  covariance_eval s t := by
    rw [← hX.covariance_eval s t, covariance, covariance, integral_congr_ae (h s), integral_congr_ae (h t)]
    refine integral_congr_ae ?_
    filter_upwards [h s, h t] with ω h1 h2
    rw [h1, h2]

/-- A pre-Brownian bridge almost surely vanishes at `0` and at `1`. -/
private lemma ae_bridge_ends [IsProbabilityMeasure P] (hX : IsPreBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, X 0 ω = 0 ∧ X 1 ω = 0 := by
  have key (t : I) (ht : (t : ℝ) - t * t = 0) : ∀ᵐ ω ∂P, X t ω = 0 := by
    have hG := hX.isGaussianProcess.hasGaussianLaw_eval t
    have hv : Var[X t; P] = 0 := by
      rw [← covariance_self hG.aemeasurable, hX.covariance_eval, min_self, ht]
    filter_upwards [ae_eq_integral_of_variance_eq_zero hG.memLp_two hv] with ω hω
    rw [hω, hX.integral_eval]
  exact (key 0 (by simp)).and (key 1 (by simp))

/-- The two possible values of `u + t` modulo `1`. -/
private lemma coe_circleToI_add (u t : I) :
    let v : ℝ := circleToI (u : ℝ)
    let a : ℝ := circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ))
    (v + t < 1 ∧ a = v + t) ∨ (1 ≤ v + t ∧ a = v + t - 1) := by
  intro v a
  have hv0 : 0 ≤ v := (circleToI (u : ℝ)).2.1
  have hv1 : v < 1 := by
    simp only [v, coe_circleToI]
    exact Int.fract_lt_one _
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ha : a = Int.fract (v + t) := by
    rw [← coe_circleToI, AddCircle.coe_add, circleToI_mk]
  rw [ha]
  rcases lt_or_ge (v + t) 1 with h | h
  · exact Or.inl ⟨h, Int.fract_eq_self.2 ⟨by linarith, h⟩⟩
  · exact Or.inr ⟨h, Int.fract_eq_iff.2 ⟨by linarith, by linarith, 1, by simp⟩⟩

/-- The increments `X (u + t) - X u` of a pre-Brownian bridge, with `u + t` modulo `1`, are a
pre-Brownian bridge. -/
private lemma isPreBrownianBridgeReal_rotation [IsProbabilityMeasure P] (hX : IsPreBrownianBridgeReal X P)
    (u : I) :
    IsPreBrownianBridgeReal (fun t ω ↦ X (circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ))) ω -
      X (circleToI (u : ℝ)) ω) P := by
  classical
  have h2 (t : I) : MemLp (X t) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨hX.isGaussianProcess.of_isGaussianProcess fun t ↦
    ⟨{circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ)), circleToI (u : ℝ)},
      ContinuousLinearMap.proj ⟨circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ)), by simp⟩ -
        ContinuousLinearMap.proj ⟨circleToI (u : ℝ), by simp⟩, fun ω ↦ by simp⟩, fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [integral_sub ((h2 _).integrable one_le_two) ((h2 _).integrable one_le_two), hX.integral_eval,
      hX.integral_eval, sub_zero]
  · rw [covariance_fun_sub_fun_sub (h2 _) (h2 _) (h2 _) (h2 _)]
    simp only [hX.covariance_eval]
    have hs := coe_circleToI_add u s
    have ht := coe_circleToI_add u t
    have hv0 : (0 : ℝ) ≤ circleToI (u : ℝ) := (circleToI (u : ℝ)).2.1
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only at hs ht
    generalize (circleToI (((u : ℝ) : UnitAddCircle) + (s : ℝ)) : ℝ) = a at *
    generalize (circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ)) : ℝ) = b at *
    generalize (circleToI (u : ℝ) : ℝ) = v at *
    generalize (s : ℝ) = s at *
    generalize (t : ℝ) = t at *
    rcases hs with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> rcases ht with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;>
      simp only [min_def] <;> split_ifs <;> linarith

/-- A Brownian bridge is almost surely equal to a random variable with values in the continuous
functions. -/
private lemma exists_continuousMap_version (hX : IsBrownianBridgeReal X P) :
    ∃ F : Ω → C(I, ℝ), Measurable F ∧ ∀ᵐ ω ∂P, ∀ t, F ω t = X t ω := by
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    exists_measurable_continuous_version hX.isGaussianProcess.aemeasurable hX.cont
  exact ⟨fun ω ↦ ⟨(Y · ω), hYc ω⟩, ContinuousMap.measurable_iff_eval.2 hYm, hYX⟩

/-- Two Brownian bridges with values in the continuous functions have the same law. -/
private lemma map_eq_map_of_bridge [IsProbabilityMeasure P] {F G : Ω → C(I, ℝ)} (hF : Measurable F)
    (hG : Measurable G) (hFb : IsPreBrownianBridgeReal (fun t ω ↦ F ω t) P)
    (hGb : IsPreBrownianBridgeReal (fun t ω ↦ G ω t) P) : P.map F = P.map G := by
  have hF' : Measurable fun ω t ↦ F ω t := measurable_pi_iff.2 (ContinuousMap.measurable_iff_eval.1 hF)
  have hG' : Measurable fun ω t ↦ G ω t := measurable_pi_iff.2 (ContinuousMap.measurable_iff_eval.1 hG)
  have h := identDistrib_path_of_forall_finset hF'.aemeasurable hG'.aemeasurable
    (identDistrib_restrict_of_covariance_eq hFb.isGaussianProcess hGb.isGaussianProcess hFb.integral_eval
      hGb.integral_eval fun s t ↦ by rw [hFb.covariance_eval, hGb.covariance_eval])
  have hcomap : (ContinuousMap.measurableSpace : MeasurableSpace C(I, ℝ)) =
      MeasurableSpace.comap (fun (f : C(I, ℝ)) (t : I) ↦ f t) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  ext s hs
  have hs' := hs
  rw [hcomap] at hs'
  obtain ⟨B, hB, rfl⟩ := hs'
  have h1 := congrArg (fun μ : Measure (I → ℝ) ↦ μ B) h.map_eq
  simp only [Measure.map_apply hF' hB, Measure.map_apply hG' hB] at h1
  rw [Measure.map_apply hF hs, Measure.map_apply hG hs]
  exact h1

/-- The shifted paths of a Brownian bridge form a Brownian bridge. -/
private lemma isBrownianBridgeReal_shiftPath [IsProbabilityMeasure P] {F : Ω → C(I, ℝ)}
    (hF : IsPreBrownianBridgeReal (fun t ω ↦ F ω t) P) (u : I) :
    IsBrownianBridgeReal (fun t ω ↦ shiftPath u (F ω) t) P where
  toIsPreBrownianBridgeReal := by
    refine isPreBrownianBridgeReal_congr (isPreBrownianBridgeReal_rotation hF u) fun t ↦ ?_
    filter_upwards [ae_bridge_ends hF] with ω hω
    rw [shiftPath_apply hω.1 hω.2, apply_circleToI hω.1 hω.2]
  cont := ae_of_all _ fun ω ↦ (shiftPath u (F ω)).continuous

/-- If, for almost every path, the value of `Φ` at the path shifted by a uniform time has law `μ`,
then so has the value of `Φ` at the bridge. -/
private lemma hasLaw_of_ae_map_shiftPath [IsProbabilityMeasure P] {F : Ω → C(I, ℝ)} (hF : Measurable F)
    (hFb : IsPreBrownianBridgeReal (fun t ω ↦ F ω t) P) {Φ : C(I, ℝ) → ℝ} (hΦ : Measurable Φ)
    {μ : Measure ℝ} (h : ∀ᵐ ω ∂P, (volume : Measure I).map (fun u ↦ Φ (shiftPath u (F ω))) = μ) :
    HasLaw (fun ω ↦ Φ (F ω)) μ P := by
  refine ⟨(hΦ.comp hF).aemeasurable, ?_⟩
  ext B hB
  have hjoint : Measurable fun p : Ω × I ↦ Φ (shiftPath p.2 (F p.1)) :=
    hΦ.comp (measurable_shiftPath.comp ((hF.comp measurable_fst).prodMk measurable_snd))
  let E : Set (Ω × I) := {p | Φ (shiftPath p.2 (F p.1)) ∈ B}
  have hE : MeasurableSet E := hjoint hB
  have hu (u : I) : P ((fun ω ↦ (ω, u)) ⁻¹' E) = P.map (fun ω ↦ Φ (F ω)) B := by
    have hs : Measurable fun ω ↦ shiftPath u (F ω) :=
      measurable_shiftPath.comp (hF.prodMk measurable_const)
    have h1 := congrArg (fun ν : Measure C(I, ℝ) ↦ ν (Φ ⁻¹' B)) (map_eq_map_of_bridge hs hF
      (isBrownianBridgeReal_shiftPath hFb u).toIsPreBrownianBridgeReal hFb)
    simp only [Measure.map_apply hs (hΦ hB), Measure.map_apply hF (hΦ hB)] at h1
    have h2 : Measurable fun ω ↦ Φ (F ω) := hΦ.comp hF
    rw [Measure.map_apply h2 hB]
    exact h1
  have h1 : P.prod (volume : Measure I) E = P.map (fun ω ↦ Φ (F ω)) B := by
    rw [Measure.prod_apply_symm hE]
    simp only [hu, lintegral_const, measure_univ, mul_one]
  rw [← h1, Measure.prod_apply hE]
  have h2 : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' E) = μ B := by
    filter_upwards [h] with ω hω
    have h3 : Measurable fun u : I ↦ Φ (shiftPath u (F ω)) := hjoint.comp measurable_prodMk_left
    rw [← hω, Measure.map_apply h3 hB]
    rfl
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

/-! ### The occupation time -/

private lemma measurable_occupation : Measurable fun f : C(I, ℝ) ↦ volume.real {t : I | 0 < f t} := by
  have h : MeasurableSet {p : C(I, ℝ) × I | 0 < p.1 p.2} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  exact (measurable_measure_prodMk_left h).ennreal_toReal

private lemma measurable_zeroSet : Measurable fun f : C(I, ℝ) ↦ volume {t : I | f t = 0} := by
  have h : MeasurableSet {p : C(I, ℝ) × I | p.1 p.2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  exact measurable_measure_prodMk_left h

/-- [kallenberg2021], Proposition 14.17, the variable `τ₁`: for a Brownian bridge, the Lebesgue
measure of the set of times `t ∈ [0, 1]` with `X t > 0` is uniformly distributed on `[0, 1]`. -/
theorem hasLaw_volume_pos_bridge [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    HasLaw (fun ω ↦ volume.real {t : I | 0 < X t ω}) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  obtain ⟨F, hF, hFX⟩ := exists_continuousMap_version hX
  have hFb : IsPreBrownianBridgeReal (fun t ω ↦ F ω t) P :=
    isPreBrownianBridgeReal_congr hX.toIsPreBrownianBridgeReal fun t ↦ hFX.mono fun ω h ↦ (h t).symm
  have hnull : ∀ᵐ ω ∂P, ∀ᵐ u : I, volume {t : I | shiftPath u (F ω) t = 0} = 0 := by
    refine (Measure.ae_ae_comm ?_).2 (ae_of_all _ fun u ↦
      ae_volume_levelSet_bridge_eq_zero (isBrownianBridgeReal_shiftPath hFb u) 0)
    exact (measurable_zeroSet.comp (measurable_shiftPath.comp
      ((hF.comp measurable_fst).prodMk measurable_snd))) (measurableSet_singleton 0)
  refine (hasLaw_of_ae_map_shiftPath hF hFb measurable_occupation ?_).congr ?_
  · filter_upwards [hnull, ae_bridge_ends hFb] with ω h1 h2
    have hc := (F ω).continuous
    have hlt (u : I) : volume.real {t : I | 0 < shiftPath u (F ω) t} =
        volume.real {s : I | F ω u < F ω s} := by
      have hm : MeasurableSet {s : I | F ω u < F ω s} := (isOpen_lt continuous_const hc).measurableSet
      rw [measureReal_def, measureReal_def,
        ← (measurePreserving_rotation ((u : ℝ) : UnitAddCircle)).measure_preimage hm.nullMeasurableSet]
      simp only [shiftPath_apply h2.1 h2.2, sub_pos, preimage_ofPred_eq]
    simp only [hlt]
    refine map_measureReal_lt_eq hc ?_
    filter_upwards [h1] with u hu
    have hm : MeasurableSet {s : I | F ω s = F ω u} := (isClosed_eq hc continuous_const).measurableSet
    rw [← (measurePreserving_rotation ((u : ℝ) : UnitAddCircle)).measure_preimage hm.nullMeasurableSet]
    simpa only [shiftPath_apply h2.1 h2.2, sub_eq_zero, preimage_ofPred_eq] using hu
  · filter_upwards [hFX] with ω hω
    simp only [hω]

/-! ### The time of the maximum -/

private lemma eq_iSup_iff {f : I → ℝ} (hf : Continuous f) (t : I) : f t = ⨆ s, f s ↔ ∀ s, f s ≤ f t := by
  have hb : BddAbove (range f) := (isCompact_range hf).bddAbove
  exact ⟨fun h s ↦ h ▸ le_ciSup hb s, fun h ↦ le_antisymm (le_ciSup hb t) (ciSup_le h)⟩

/-- [kallenberg2021], Proposition 14.17, supplement: almost surely, the maximum of a Brownian bridge
over `[0, 1]` is attained, and at one time only. At this time `t` the value is the supremum of the
path, and it is strictly larger than the values at all other times. -/
theorem ae_exists_forall_ne_lt_bridge [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∃ t : I, X t ω = ⨆ s, X s ω ∧ ∀ s, s ≠ t → X s ω < X t ω := by
  filter_upwards [hX.cont, ae_forall_isLocalExtr_bridge_ne hX] with ω hc h
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have ht' : ∀ s, X s ω ≤ X t ω := isMaxOn_univ_iff.1 ht
  refine ⟨t, (eq_iSup_iff hc t).2 ht', fun s hs ↦ (ht' s).lt_of_ne fun heq ↦ ?_⟩
  have hs' : IsMaxOn (fun r ↦ X r ω) univ s := isMaxOn_univ_iff.2 fun r ↦ (ht' r).trans heq.ge
  exact h s t hs (Or.inr (hs'.isLocalMax univ_mem)) (Or.inr (ht.isLocalMax univ_mem)) heq

/-- The first time at which a continuous path takes its maximum is a measurable function of the
path. -/
private lemma measurable_argmax :
    Measurable fun f : C(I, ℝ) ↦ sInf ((fun t : I ↦ (t : ℝ)) '' {t : I | f t = ⨆ s, f s}) := by
  refine measurable_of_Iic fun a ↦ ?_
  have hcl : IsClosed {p : C(I, ℝ) × I | (p.2 : ℝ) ≤ a ∧ ∀ s, p.1 s ≤ p.1 p.2} := by
    have hc : Continuous fun p : C(I, ℝ) × I ↦ (p.2 : ℝ) := by fun_prop
    have h2 : IsClosed {p : C(I, ℝ) × I | ∀ s, p.1 s ≤ p.1 p.2} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_le (by fun_prop) (by fun_prop)
    exact (isClosed_le hc continuous_const).inter h2
  convert (isClosedMap_fst_of_compactSpace _ hcl).measurableSet using 1
  ext f
  have hK : IsCompact ((fun t : I ↦ (t : ℝ)) '' {t : I | f t = ⨆ s, f s}) :=
    (isClosed_eq f.continuous continuous_const).isCompact.image continuous_subtype_val
  constructor
  · intro hf
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
    have hne : ((fun t : I ↦ (t : ℝ)) '' {t : I | f t = ⨆ s, f s}).Nonempty :=
      ⟨t, t, (eq_iSup_iff f.continuous t).2 (isMaxOn_univ_iff.1 ht), rfl⟩
    obtain ⟨r, hr, hr'⟩ := hK.sInf_mem hne
    exact ⟨(f, r), ⟨hr'.trans_le hf, (eq_iSup_iff f.continuous r).1 hr⟩, rfl⟩
  · rintro ⟨⟨g, r⟩, ⟨hr, hr'⟩, rfl⟩
    exact (csInf_le hK.bddBelow ⟨r, (eq_iSup_iff g.continuous r).2 hr', rfl⟩).trans hr

/-- If the path `f` takes its maximum at the time `T` only, then the path shifted by `u` takes it
for the first time at `T - u` modulo `1`. -/
private lemma argmax_shiftPath {f : C(I, ℝ)} (h0 : f 0 = 0) (h1 : f 1 = 0) {T : I}
    (hT : ∀ s, s ≠ T → f s < f T) (u : I) :
    sInf ((fun t : I ↦ (t : ℝ)) '' {t : I | shiftPath u f t = ⨆ s, shiftPath u f s}) =
      circleToI (((T : ℝ) : UnitAddCircle) - (u : ℝ)) := by
  have hT1 : T ≠ 1 := by
    rintro rfl
    have := hT 0 zero_ne_one
    rw [h0, h1] at this
    exact lt_irrefl _ this
  have hle (s : I) : f s ≤ f T := by
    by_cases hs : s = T
    · rw [hs]
    · exact (hT s hs).le
  have hadd : ((u : ℝ) : UnitAddCircle) +
      ((circleToI (((T : ℝ) : UnitAddCircle) - (u : ℝ)) : I) : ℝ) = ((T : ℝ) : UnitAddCircle) := by
    rw [circleToI_mk, add_sub_cancel]
  refine IsLeast.csInf_eq ⟨⟨_, ?_, rfl⟩, ?_⟩
  · refine (eq_iSup_iff (shiftPath u f).continuous _).2 fun s ↦ ?_
    rw [shiftPath_apply h0 h1, shiftPath_apply h0 h1, hadd, circleToI_coe hT1]
    exact sub_le_sub_right (hle _) _
  · rintro _ ⟨t, ht, rfl⟩
    have h2 := (eq_iSup_iff (shiftPath u f).continuous t).1 ht
      (circleToI (((T : ℝ) : UnitAddCircle) - (u : ℝ)))
    rw [shiftPath_apply h0 h1, shiftPath_apply h0 h1, hadd, circleToI_coe hT1, sub_le_sub_iff_right] at h2
    have h3 : circleToI (((u : ℝ) : UnitAddCircle) + (t : ℝ)) = T := by
      by_contra hne
      exact (hT _ hne).not_ge h2
    have h4 : ((T : ℝ) : UnitAddCircle) - (u : ℝ) = (t : ℝ) := by
      rw [← h3, circleToI_mk, add_sub_cancel_left]
    change ((circleToI (((T : ℝ) : UnitAddCircle) - (u : ℝ)) : I) : ℝ) ≤ t
    rw [h4, coe_circleToI, ← Int.self_sub_floor]
    exact sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.2 t.2.1))

/-- [kallenberg2021], Proposition 14.17, the variable `τ₂`: for a Brownian bridge, the first time in
`[0, 1]` at which the path takes its maximum over `[0, 1]` is uniformly distributed on `[0, 1]`. The
infimum is taken in `ℝ`. Almost surely the set of such times is not empty: see
`ae_exists_forall_ne_lt_bridge`. -/
theorem hasLaw_sInf_eq_iSup_bridge [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    HasLaw (fun ω ↦ sInf ((fun t : I ↦ (t : ℝ)) '' {t : I | X t ω = ⨆ s, X s ω}))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  obtain ⟨F, hF, hFX⟩ := exists_continuousMap_version hX
  have hFb : IsPreBrownianBridgeReal (fun t ω ↦ F ω t) P :=
    isPreBrownianBridgeReal_congr hX.toIsPreBrownianBridgeReal fun t ↦ hFX.mono fun ω h ↦ (h t).symm
  refine (hasLaw_of_ae_map_shiftPath hF hFb measurable_argmax ?_).congr ?_
  · filter_upwards [ae_bridge_ends hFb, ae_exists_forall_ne_lt_bridge hX, hFX] with ω h1 h2 h3
    obtain ⟨T, -, hT⟩ := h2
    simp only [← h3] at hT
    simp only [argmax_shiftPath h1.1 h1.2 hT]
    exact (unitInterval.measurePreserving_coe.comp
      (measurePreserving_reflection ((T : ℝ) : UnitAddCircle))).map_eq
  · filter_upwards [hFX] with ω hω
    simp only [hω]

end Bridge

end Kallenberg.Internal.Supplements
