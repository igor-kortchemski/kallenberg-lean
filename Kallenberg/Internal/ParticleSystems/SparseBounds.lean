/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.SparseCover
public import Kallenberg.Internal.ParticleSystems.PalmLimits

import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-! # Auxiliary results: Two estimates relating hits to retained mass

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.SparseBounds

open Kallenberg.Internal.ParticleSystems.PalmLimits

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- The volume of the ball of radius `r` in `ℝ^d`. -/
noncomputable def ballVolume (d : ℕ) (r : ℝ) := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)

/-- For any measure `μ` on `ℝ^d`, the integral over centers of the mass of the ball of radius `R`
is `ballVolume d R` times the total mass. -/
private lemma lintegral_ball_eq (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (R : ℝ) :
    ∫⁻ x, μ (Metric.ball x R) = ballVolume d R * μ Set.univ := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ μ (Metric.ball x R)) =
      fun x ↦ ∫⁻ y, (if dist y x < R then (1 : ℝ≥0∞) else 0) ∂μ := by
    funext x
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ if dist y x < R then (1 : ℝ≥0∞) else 0) =
        (Metric.ball x R).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
      funext y
      by_cases h : dist y x < R
      · have hy : y ∈ Metric.ball x R := by rwa [Metric.mem_ball]
        simp [h, hy]
      · have hy : y ∉ Metric.ball x R := by rwa [Metric.mem_ball]
        simp [h, hy]
    rw [hfun]
    exact (lintegral_indicator_one Metric.isOpen_ball.measurableSet).symm
  rw [h1, lintegral_lintegral_swap (μ := volume) (ν := μ)]
  · have h2 : ∀ y : EuclideanSpace ℝ (Fin d),
        (fun x : EuclideanSpace ℝ (Fin d) ↦ if dist y x < R then (1 : ℝ≥0∞) else 0) =
        (Metric.ball y R).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
      intro y
      funext x
      by_cases h : dist y x < R
      · have hx : x ∈ Metric.ball y R := Metric.mem_ball.mpr (by rwa [dist_comm])
        simp [h, hx]
      · have hx : x ∉ Metric.ball y R := by
          rw [Metric.mem_ball, dist_comm]; exact h
        simp [h, hx]
    calc ∫⁻ y, ∫⁻ x, (if dist y x < R then (1 : ℝ≥0∞) else 0) ∂volume ∂μ
        = ∫⁻ y, ballVolume d R ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [h2 y, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
            Measure.addHaar_ball_center volume y R]
          rfl
      _ = ballVolume d R * μ Set.univ := lintegral_const _
  · have hF : Function.uncurry (fun x y : EuclideanSpace ℝ (Fin d) =>
        if dist y x < R then (1 : ℝ≥0∞) else 0) =
        ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.2 p.1 < R}.indicator
          (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := by
      funext p
      by_cases hp : dist p.2 p.1 < R <;> simp [Function.uncurry, Set.indicator, hp]
    rw [hF]
    exact ((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 : ℝ≥0∞)).indicator
        (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).aemeasurable

/-- The integral over centers of the truncated mass of the ball of radius `r` is `ballVolume d r`
times the truncated total mass. -/
private lemma lintegral_sparsePart_ball (χ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite χ]
    (r : ℝ) (k : ℕ) :
    ∫⁻ x, χ.sparsePart r k (Metric.ball x r) = ballVolume d r * χ.sparsePart r k Set.univ := by
  have : SFinite (χ.sparsePart r k) := by
    unfold Measure.sparsePart
    infer_instance
  exact lintegral_ball_eq (χ.sparsePart r k) r

/-- Almost everywhere under `volume.prod Q`, the second coordinate is a boundedly finite measure. -/
private lemma ae_isBoundedlyFinite_snd_prod {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    [SFinite Q] (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) :
    ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Q), p.2.IsBoundedlyFinite := by
  have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) |
      p.2.IsBoundedlyFinite} :=
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d))).preimage
      (measurable_snd : Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        Measure (EuclideanSpace ℝ (Fin d)) ↦ p.2)
  change ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Q),
    p ∈ {p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) | p.2.IsBoundedlyFinite}
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
  refine ae_of_all _ fun _ => ?_
  filter_upwards [hQ] with χ hχ
  exact hχ

/-- Almost everywhere under `Q.prod volume`, the first coordinate is a boundedly finite measure. -/
private lemma ae_isBoundedlyFinite_fst_prod {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) :
    ∀ᵐ p ∂(Q.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))), p.1.IsBoundedlyFinite := by
  have hs : MeasurableSet {p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.1.IsBoundedlyFinite} :=
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d))).preimage
      (measurable_fst : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ p.1)
  change ∀ᵐ p ∂(Q.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    p ∈ {p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) | p.1.IsBoundedlyFinite}
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
  filter_upwards [hQ] with χ hχ
  exact ae_of_all _ fun _ => hχ

/-- The mass of the ball `B(x, R)` under `evalKernelVersion` is a measurable function of the pair
`(χ, x)`. -/
private lemma measurable_evalKernelVersion_ball_prod (R : ℝ) :
    Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.1
        (Metric.ball p.2 R) :=
  (Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball (S := EuclideanSpace ℝ (Fin d))).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- The indicator of the event that the ball `B(x, R)` has positive mass is a.e. measurable under
`Q.prod volume`. -/
private lemma aemeasurable_ball_indicator_prod {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) (R : ℝ) :
    AEMeasurable (fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      if (0 : ℝ≥0∞) < p.1 (Metric.ball p.2 R) then (1 : ℝ≥0∞) else 0)
      (Q.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hmeas : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      if (0 : ℝ≥0∞) < Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.1
        (Metric.ball p.2 R) then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_evalKernelVersion_ball_prod R))
      measurable_const measurable_const
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [ae_isBoundedlyFinite_fst_prod hQ] with p hp
  rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hp]

/-- The indicator of the event that the ball `B(x, R)` has positive mass is a.e. measurable under
`volume.prod Q`. -/
private lemma aemeasurable_ball_indicator_prod' {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    [SFinite Q] (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) (R : ℝ) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      if (0 : ℝ≥0∞) < p.2 (Metric.ball p.1 R) then (1 : ℝ≥0∞) else 0)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Q) := by
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      if (0 : ℝ≥0∞) < Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.2
        (Metric.ball p.1 R) then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const
      ((Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball
        (S := EuclideanSpace ℝ (Fin d))).comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))))
      measurable_const measurable_const
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [ae_isBoundedlyFinite_snd_prod hQ] with p hp
  rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hp]

/-- `evalKernelVersion` is boundedly finite. -/
private lemma isBoundedlyFinite_evalKernelVersion (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) μ).IsBoundedlyFinite := by
  change (μ.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))).IsBoundedlyFinite
  infer_instance

/-- The truncated total mass of a measure depends almost everywhere measurably on the measure. -/
private lemma aemeasurable_sparsePart_univ {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) (r : ℝ) (k : ℕ) :
    AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦ χ.sparsePart r k Set.univ) Q := by
  let F : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p =>
    if Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.1
        (Metric.ball p.2 r) ≤ (k : ℝ≥0∞) then 1 else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_le (measurable_evalKernelVersion_ball_prod r) measurable_const)
      measurable_const measurable_const
  let ξ : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun χ ↦ Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) χ
  have hξ : Measurable ξ :=
    Kernel.measurable (Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)))
  have hmeas : Measurable fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ y, F (χ, y) ∂(Kallenberg.Internal.PalmMeasures.evalKernelComap ξ hξ χ) :=
    Kallenberg.Internal.PalmMeasures.measurable_lintegral_evalKernelComap hξ hF
  have hcomap : ∀ χ : Measure (EuclideanSpace ℝ (Fin d)),
      Kallenberg.Internal.PalmMeasures.evalKernelComap ξ hξ χ =
        Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) χ := by
    intro χ
    exact Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite
      (isBoundedlyFinite_evalKernelVersion χ)
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [hQ] with χ hχ
  rw [hcomap χ]
  have heval : Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) χ = χ :=
    Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hχ
  have hFval : ∀ y : EuclideanSpace ℝ (Fin d),
      F (χ, y) = if χ (Metric.ball y r) ≤ (k : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 := by
    intro y
    simp only [F, heval]
  rw [heval, lintegral_congr hFval]
  have hχmeas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball y r) := by
    have h := (Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball
      (S := EuclideanSpace ℝ (Fin d))).comp
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (χ, (y, r)))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    simpa only [Function.comp_def, heval] using h
  have hSmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y r) ≤ (k : ℝ≥0∞)} :=
    measurableSet_le hχmeas measurable_const
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        if χ (Metric.ball y r) ≤ (k : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) =
      {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y r) ≤ (k : ℝ≥0∞)}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
    funext y
    by_cases hy : χ (Metric.ball y r) ≤ (k : ℝ≥0∞) <;> simp [Set.indicator, hy]
  rw [hfun, lintegral_indicator_one hSmeas]
  exact Measure.restrict_apply_univ _

/-- For a σ-finite measure `χ`, the mass of the ball of radius `r` is a measurable function of its
center. -/
private lemma measurable_ball_measure (χ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite χ] (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball x r) := by
  have h := Measurable.lintegral_prod_left' (μ := χ)
    (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      if dist p.1 p.2 < r then (1 : ℝ≥0∞) else 0)
    (Measurable.ite (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const)
      measurable_const measurable_const)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball x r)) =
      fun x ↦ ∫⁻ y, (if dist y x < r then (1 : ℝ≥0∞) else 0) ∂χ := by
    funext x
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) => if dist y x < r then (1 : ℝ≥0∞) else 0) =
        (Metric.ball x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
      funext y
      by_cases hy : dist y x < r <;> simp [hy, Metric.mem_ball]
    rw [hfun, lintegral_indicator_one Metric.isOpen_ball.measurableSet]
  rw [heq]
  exact h

/-- For a fixed measure `χ`, the integral over centers of the mass of the balls of radius `r` with
more than `k` points is at most `ballVolume d r` times the mass of the centers whose doubled ball
has more than `k` points. -/
private lemma lintegral_excess_ball_le (χ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite χ]
    (r : ℝ) (k : ℕ) :
    ∫⁻ x, χ (Metric.ball x r) * (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
        ∂volume ≤
      ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) | (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} := by
  have hχball : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball x r) :=
    measurable_ball_measure χ r
  have hχball2 : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball y (2 * r)) :=
    measurable_ball_measure χ (2 * r)
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      χ (Metric.ball x r) * (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) =
      ∫⁻ y, (if dist y x < r then (1 : ℝ≥0∞) else 0) *
        (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) ∂χ := by
    intro x
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) =>
          (if dist y x < r then (1 : ℝ≥0∞) else 0) *
            (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)) =
        (Metric.ball x r).indicator
          (fun _ => (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)) := by
      funext y
      by_cases hy : dist y x < r
      · have hy' : y ∈ Metric.ball x r := by rwa [Metric.mem_ball]
        rw [ite_eq_left hy, one_mul, Set.indicator_of_mem hy']
      · have hy' : y ∉ Metric.ball x r := by rwa [Metric.mem_ball]
        rw [ite_eq_right hy, zero_mul, Set.indicator_of_notMem hy']
    rw [hfun, lintegral_indicator_const Metric.isOpen_ball.measurableSet, mul_comm]
  calc ∫⁻ x, χ (Metric.ball x r) * (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
        ∂volume
      = ∫⁻ x, ∫⁻ y, (if dist y x < r then (1 : ℝ≥0∞) else 0) *
          (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) ∂χ ∂volume :=
        lintegral_congr hrew
    _ = ∫⁻ y, ∫⁻ x, (if dist y x < r then (1 : ℝ≥0∞) else 0) *
          (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) ∂volume ∂χ := by
        rw [lintegral_lintegral_swap (μ := volume) (ν := χ)]
        have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            if dist p.2 p.1 < r then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
            measurable_const measurable_const
        have h2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            if (k : ℝ≥0∞) < χ (Metric.ball p.1 r) then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_lt measurable_const (hχball.comp measurable_fst))
            measurable_const measurable_const
        exact (h1.mul h2).aemeasurable
    _ ≤ ∫⁻ y, ∫⁻ x, (if dist y x < r then (1 : ℝ≥0∞) else 0) *
          (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0) ∂volume ∂χ := by
        refine lintegral_mono fun y => lintegral_mono fun x => ?_
        by_cases hxy : dist y x < r
        · rw [ite_eq_left hxy]
          by_cases hk : (k : ℝ≥0∞) < χ (Metric.ball x r)
          · have hmono : χ (Metric.ball x r) ≤ χ (Metric.ball y (2 * r)) :=
              measure_mono (Metric.ball_subset_ball' (by rw [dist_comm]; linarith))
            have hlt : (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) := lt_of_lt_of_le hk hmono
            rw [ite_eq_left hk, ite_eq_left hlt]
          · rw [ite_eq_right hk]
            simp
        · rw [ite_eq_right hxy]
          simp
    _ = ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) | (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} := by
        have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
            (fun x : EuclideanSpace ℝ (Fin d) =>
              (if dist y x < r then (1 : ℝ≥0∞) else 0) *
                (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0)) =
            (Metric.ball y r).indicator
              (fun _ => (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0)) := by
          intro y
          funext x
          by_cases hx : dist y x < r
          · have hx' : x ∈ Metric.ball y r := by rwa [Metric.mem_ball, dist_comm]
            rw [ite_eq_left hx, one_mul, Set.indicator_of_mem hx']
          · have hx' : x ∉ Metric.ball y r := by rwa [Metric.mem_ball, dist_comm]
            rw [ite_eq_right hx, zero_mul, Set.indicator_of_notMem hx']
        calc ∫⁻ y, ∫⁻ x, (if dist y x < r then (1 : ℝ≥0∞) else 0) *
              (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0) ∂volume ∂χ
            = ∫⁻ y, ballVolume d r * (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0)
                ∂χ := by
              refine lintegral_congr fun y => ?_
              rw [hinner y, lintegral_indicator_const Metric.isOpen_ball.measurableSet,
                Measure.addHaar_ball_center volume y r, mul_comm]
              rfl
          _ = ballVolume d r * ∫⁻ y,
                (if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0) ∂χ := by
              have h2 : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
                  if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0 :=
                Measurable.ite (measurableSet_lt measurable_const hχball2) measurable_const
                  measurable_const
              rw [lintegral_const_mul'' (ballVolume d r) h2.aemeasurable]
          _ = ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) |
                (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} := by
              congr 1
              have h2 : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
                  if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0 :=
                Measurable.ite (measurableSet_lt measurable_const hχball2) measurable_const
                  measurable_const
              have hind : (fun y : EuclideanSpace ℝ (Fin d) =>
                    if (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) then (1 : ℝ≥0∞) else 0) =
                  {y : EuclideanSpace ℝ (Fin d) |
                    (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))}.indicator
                    (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
                funext y
                by_cases hy : (k : ℝ≥0∞) < χ (Metric.ball y (2 * r)) <;>
                  simp [Set.indicator, hy]
              rw [hind, lintegral_indicator_one
                (measurableSet_lt measurable_const hχball2)]

/-- For a point measure `χ`, a ball of radius `r` with positive mass either has a retained atom or
its doubled ball contains more than `k` points. -/
private lemma indicator_ball_le_sparsePart_add {χ : Measure (EuclideanSpace ℝ (Fin d))}
    (hbf : χ.IsBoundedlyFinite) (hpt : χ.IsPointMeasure) {r : ℝ} {k : ℕ} (hk : 0 < k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) ≤
      χ.sparsePart r k (Metric.ball x r) + χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹ := by
  by_cases hpos : (0 : ℝ≥0∞) < χ (Metric.ball x r)
  · rw [ite_eq_left hpos]
    obtain ⟨ι, hι, s, hs⟩ :=
      Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
    have hsum : (0 : ℝ≥0∞) < ∑' i, Measure.dirac (s i) (Metric.ball x r) := by
      rw [← Measure.sum_apply _ Metric.isOpen_ball.measurableSet, hs]
      exact hpos
    obtain ⟨i, hi⟩ : ∃ i, 0 < Measure.dirac (s i) (Metric.ball x r) := by
      by_contra h
      push Not at h
      have h0 : ∑' j, Measure.dirac (s j) (Metric.ball x r) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun j => le_antisymm (h j) zero_le
      rw [h0] at hsum
      exact lt_irrefl _ hsum
    have hsmem : s i ∈ Metric.ball x r := by
      by_contra h
      have h0 : Measure.dirac (s i) (Metric.ball x r) = 0 := by
        rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem h]
      exact (ne_of_gt hi) h0
    have hdist : dist (s i) x < r := Metric.mem_ball.mp hsmem
    by_cases hle : χ (Metric.ball (s i) r) ≤ (k : ℝ≥0∞)
    · have hsub : ({s i} : Set (EuclideanSpace ℝ (Fin d))) ⊆
          Metric.ball x r ∩ {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y r) ≤ (k : ℝ≥0∞)} := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hsmem, hle⟩
      have hle1 : χ {s i} ≤ χ.sparsePart r k (Metric.ball x r) := by
        rw [Measure.sparsePart, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        exact measure_mono hsub
      have hone : (1 : ℝ≥0∞) ≤ χ {s i} := by
        have hmeas : MeasurableSet ({s i} : Set (EuclideanSpace ℝ (Fin d))) :=
          measurableSet_singleton (s i)
        rw [← hs, Measure.sum_apply _ hmeas]
        calc (1 : ℝ≥0∞) = Measure.dirac (s i) {s i} := by simp
          _ ≤ ∑' j, Measure.dirac (s j) {s i} :=
              ENNReal.le_tsum (f := fun j => Measure.dirac (s j) {s i}) i
      exact le_trans (le_trans hone hle1) (le_add_right le_rfl)
    · have hle' : (k : ℝ≥0∞) < χ (Metric.ball (s i) r) := not_le.mp hle
      have hsub : Metric.ball (s i) r ⊆ Metric.ball x (2 * r) :=
        Metric.ball_subset_ball' (by linarith)
      have hlt : (k : ℝ≥0∞) < χ (Metric.ball x (2 * r)) :=
        lt_of_lt_of_le hle' (measure_mono hsub)
      have h1 : (1 : ℝ≥0∞) ≤ χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹ := by
        have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
        have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
        calc (1 : ℝ≥0∞) = (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) :=
              (ENNReal.inv_mul_cancel hk0 hkt).symm
          _ ≤ (k : ℝ≥0∞)⁻¹ * χ (Metric.ball x (2 * r)) := by gcongr
          _ = χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹ := mul_comm _ _
      exact le_trans h1 (le_add_left le_rfl)
  · rw [ite_eq_right hpos]
    exact zero_le

/-- [kallenberg2021], proof of Theorem 30.20: the mean retained mass in balls of radius `r` is at
most a constant times `k` times the mean number of balls of radius `r` that the cluster hits. -/
theorem lower (hk : IsClusterKernel ν) (hc : IsCriticalCluster ν) (r : ℝ) :
    ∃ C : ℕ, ∀ n k : ℕ, ballVolume d r * truncatedMean ν r n k ≤ (C : ℝ≥0∞) * k * clusterHitIntegral ν n r := by
  obtain ⟨C, hC⟩ := exists_sparsePart_ball_le d
  refine ⟨C, fun n k => ?_⟩
  have hiter := clusterIterate_add hk hc
  have hkern : IsClusterKernel (clusterIterate ν n) := (hiter.1 n).1
  have hprob : IsProbabilityMeasure (clusterIterate ν n 0) :=
    hkern.isMarkovKernel.isProbabilityMeasure 0
  have : IsProbabilityMeasure (clusterIterate ν n 0) := hprob
  have hQ : ∀ᵐ χ ∂clusterIterate ν n 0, χ.IsBoundedlyFinite := hkern.ae_isBoundedlyFinite 0
  have hstep1 : ballVolume d r * truncatedMean ν r n k =
      ∫⁻ χ, ∫⁻ x, χ.sparsePart r k (Metric.ball x r) ∂volume ∂clusterIterate ν n 0 := by
    rw [truncatedMean, ← lintegral_const_mul'' (ballVolume d r) (aemeasurable_sparsePart_univ hQ r k)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQ] with χ hχ
    have : SigmaFinite χ := Measure.sigmaFinite_of_isBoundedlyFinite χ
    exact (lintegral_sparsePart_ball χ r k).symm
  have hstep2 : ∫⁻ χ, ∫⁻ x, χ.sparsePart r k (Metric.ball x r) ∂volume ∂clusterIterate ν n 0 ≤
      ∫⁻ χ, ∫⁻ x, ((C : ℝ≥0∞) * (k : ℝ≥0∞)) *
        (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 := by
    refine lintegral_mono fun χ => lintegral_mono fun x => ?_
    by_cases hpos : (0 : ℝ≥0∞) < χ (Metric.ball x r)
    · rw [ite_eq_left hpos, mul_one]
      exact hC χ r k x
    · have hzero : χ (Metric.ball x r) = 0 := le_antisymm (le_of_not_gt hpos) zero_le
      have hsub : χ.sparsePart r k (Metric.ball x r) ≤ χ (Metric.ball x r) := by
        rw [Measure.sparsePart, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        exact measure_mono Set.inter_subset_left
      rw [ite_eq_right hpos, mul_zero]
      exact le_trans hsub (le_of_eq hzero)
  have hstep3 : ∫⁻ χ, ∫⁻ x, ((C : ℝ≥0∞) * (k : ℝ≥0∞)) *
        (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 =
      (C : ℝ≥0∞) * (k : ℝ≥0∞) * clusterHitIntegral ν n r := by
    have hcongr : ∫⁻ χ, ∫⁻ x, ((C : ℝ≥0∞) * (k : ℝ≥0∞)) *
          (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
            ∂volume ∂clusterIterate ν n 0 =
        ∫⁻ χ, ((C : ℝ≥0∞) * (k : ℝ≥0∞)) *
          (∫⁻ x, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
            ∂volume) ∂clusterIterate ν n 0 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hQ] with χ hχ
      have : SigmaFinite χ := Measure.sigmaFinite_of_isBoundedlyFinite χ
      have hχmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball x r) :=
        measurable_ball_measure χ r
      have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
          if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) volume :=
        (Measurable.ite (measurableSet_lt measurable_const hχmeas) measurable_const
          measurable_const).aemeasurable
      rw [lintegral_const_mul'' ((C : ℝ≥0∞) * (k : ℝ≥0∞)) hmeas]
    rw [hcongr]
    have hinner_ae : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        ∫⁻ x, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume) (clusterIterate ν n 0) :=
      AEMeasurable.lintegral_prod_right (aemeasurable_ball_indicator_prod hQ r)
    rw [lintegral_const_mul'' ((C : ℝ≥0∞) * (k : ℝ≥0∞)) hinner_ae]
    congr 1
    rw [lintegral_lintegral_swap (μ := clusterIterate ν n 0) (ν := volume)]
    · rw [show clusterHitIntegral ν n r =
          ∫⁻ x, clusterIterate ν n 0 {χ | (0 : ℝ≥0∞) < χ (Metric.ball x r)} from rfl]
      refine lintegral_congr fun x => ?_
      have hS : MeasurableSet {χ : Measure (EuclideanSpace ℝ (Fin d)) |
          (0 : ℝ≥0∞) < χ (Metric.ball x r)} :=
        measurableSet_lt measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
      have hfun : (fun χ : Measure (EuclideanSpace ℝ (Fin d)) =>
            if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) =
          {χ : Measure (EuclideanSpace ℝ (Fin d)) |
            (0 : ℝ≥0∞) < χ (Metric.ball x r)}.indicator
              (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
        funext χ
        by_cases hχ : (0 : ℝ≥0∞) < χ (Metric.ball x r) <;> simp [Set.indicator, hχ]
      rw [hfun, lintegral_indicator_one hS]
    · exact aemeasurable_ball_indicator_prod hQ r
  calc ballVolume d r * truncatedMean ν r n k
      = ∫⁻ χ, ∫⁻ x, χ.sparsePart r k (Metric.ball x r) ∂volume ∂clusterIterate ν n 0 := hstep1
    _ ≤ ∫⁻ χ, ∫⁻ x, ((C : ℝ≥0∞) * (k : ℝ≥0∞)) *
        (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 := hstep2
    _ = (C : ℝ≥0∞) * (k : ℝ≥0∞) * clusterHitIntegral ν n r := hstep3

/-- For a σ-finite measure `χ`, the truncated mass of the ball of radius `r` is a measurable
function of its center. -/
private lemma measurable_sparsePart_ball_measure (χ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite χ] (r : ℝ) (k : ℕ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ χ.sparsePart r k (Metric.ball x r) := by
  have hχball : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball y r) :=
    measurable_ball_measure χ r
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p =>
    (if χ (Metric.ball p.1 r) ≤ (k : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) *
      (if dist p.1 p.2 < r then (1 : ℝ≥0∞) else 0)
  have hχball' : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      χ (Metric.ball p.1 r) := hχball.comp measurable_fst
  have hG : Measurable G :=
    (Measurable.ite (measurableSet_le hχball' measurable_const) measurable_const
      measurable_const).mul
      (Measurable.ite (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const)
        measurable_const measurable_const)
  have h := Measurable.lintegral_prod_left' (μ := χ) hG
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ χ.sparsePart r k (Metric.ball x r)) =
      fun x ↦ ∫⁻ y, G (y, x) ∂χ := by
    funext x
    have hSmeas : MeasurableSet (Metric.ball x r ∩
        {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y r) ≤ (k : ℝ≥0∞)}) :=
      (Metric.isOpen_ball.measurableSet).inter (measurableSet_le hχball measurable_const)
    calc χ.sparsePart r k (Metric.ball x r)
        = χ (Metric.ball x r ∩ {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y r) ≤ (k : ℝ≥0∞)}) := by
          rw [Measure.sparsePart, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      _ = ∫⁻ y, (Metric.ball x r ∩ {y : EuclideanSpace ℝ (Fin d) |
              χ (Metric.ball y r) ≤ (k : ℝ≥0∞)}).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y ∂χ :=
          (lintegral_indicator_one hSmeas).symm
      _ = ∫⁻ y, G (y, x) ∂χ := by
          refine lintegral_congr fun y => ?_
          by_cases h1 : dist y x < r <;>
            by_cases h2 : χ (Metric.ball y r) ≤ (k : ℝ≥0∞) <;>
            simp [G, Set.indicator, h1, h2, Metric.mem_ball]
  rw [heq]
  exact h

/-- [kallenberg2021], proof of Theorem 30.20: the mean number of balls of radius `r` that the
cluster hits is at most the mean retained mass at radius `r` plus the cost `ballVolume d (2 r) / k`
of the balls with more than `k` points in their double. -/
theorem upper (hk : IsClusterKernel ν) (hc : IsCriticalCluster ν) {r : ℝ} (n k : ℕ)
    (hk' : 0 < k) :
    clusterHitIntegral ν n r ≤ ballVolume d r * truncatedMean ν r n k + ballVolume d (2 * r) / k := by
  have hiter := clusterIterate_add hk hc
  have hkern : IsClusterKernel (clusterIterate ν n) := (hiter.1 n).1
  have hcrit : IsCriticalCluster (clusterIterate ν n) := (hiter.1 n).2.1
  have hprob : IsProbabilityMeasure (clusterIterate ν n 0) :=
    hkern.isMarkovKernel.isProbabilityMeasure 0
  have : IsProbabilityMeasure (clusterIterate ν n 0) := hprob
  have hQbf : ∀ᵐ χ ∂clusterIterate ν n 0, χ.IsBoundedlyFinite := hkern.ae_isBoundedlyFinite 0
  have hQpt : ∀ᵐ χ ∂clusterIterate ν n 0, χ.IsPointMeasure := hkern.ae_isPointMeasure 0
  have h1 : clusterHitIntegral ν n r =
      ∫⁻ χ, ∫⁻ x, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
        ∂volume ∂clusterIterate ν n 0 := by
    rw [show clusterHitIntegral ν n r =
        ∫⁻ x, clusterIterate ν n 0 {χ | (0 : ℝ≥0∞) < χ (Metric.ball x r)} from rfl]
    have hA : ∀ x : EuclideanSpace ℝ (Fin d),
        clusterIterate ν n 0 {χ | (0 : ℝ≥0∞) < χ (Metric.ball x r)} =
        ∫⁻ χ, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂clusterIterate ν n 0 := by
      intro x
      have hS : MeasurableSet {χ : Measure (EuclideanSpace ℝ (Fin d)) |
          (0 : ℝ≥0∞) < χ (Metric.ball x r)} :=
        measurableSet_lt measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
      have hfun : (fun χ : Measure (EuclideanSpace ℝ (Fin d)) =>
            if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0) =
          {χ : Measure (EuclideanSpace ℝ (Fin d)) |
            (0 : ℝ≥0∞) < χ (Metric.ball x r)}.indicator
              (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
        funext χ
        by_cases hχ : (0 : ℝ≥0∞) < χ (Metric.ball x r) <;> simp [Set.indicator, hχ]
      rw [hfun, lintegral_indicator_one hS]
    rw [lintegral_congr hA, lintegral_lintegral_swap (μ := volume) (ν := clusterIterate ν n 0)]
    exact aemeasurable_ball_indicator_prod' hQbf r
  have h2 : ∫⁻ χ, ∫⁻ x, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
        ∂volume ∂clusterIterate ν n 0 ≤
      ∫⁻ χ, ∫⁻ x, (χ.sparsePart r k (Metric.ball x r) +
        χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹) ∂volume ∂clusterIterate ν n 0 := by
    refine lintegral_mono_ae ?_
    filter_upwards [hQbf, hQpt] with χ hχbf hχpt
    exact lintegral_mono fun x => indicator_ball_le_sparsePart_add hχbf hχpt hk' x
  have h3 : ∫⁻ χ, ∫⁻ x, (χ.sparsePart r k (Metric.ball x r) +
        χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹) ∂volume ∂clusterIterate ν n 0 =
      ballVolume d r * truncatedMean ν r n k + ballVolume d (2 * r) / k := by
    have hcongr : ∫⁻ χ, ∫⁻ x, (χ.sparsePart r k (Metric.ball x r) +
          χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹) ∂volume ∂clusterIterate ν n 0 =
        ∫⁻ χ, (ballVolume d r * χ.sparsePart r k Set.univ +
          ballVolume d (2 * r) * χ Set.univ * (k : ℝ≥0∞)⁻¹) ∂clusterIterate ν n 0 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hQbf] with χ hχbf
      have : SigmaFinite χ := Measure.sigmaFinite_of_isBoundedlyFinite χ
      have hmeas1 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
          χ.sparsePart r k (Metric.ball x r) :=
        measurable_sparsePart_ball_measure χ r k
      rw [lintegral_add_left hmeas1]
      congr 1
      · exact lintegral_sparsePart_ball χ r k
      · have hkinv : ((k : ℝ≥0∞)⁻¹) ≠ ∞ :=
          ENNReal.inv_ne_top.mpr (by exact_mod_cast ne_of_gt hk')
        rw [lintegral_mul_const' (k : ℝ≥0∞)⁻¹ (fun x => χ (Metric.ball x (2 * r))) hkinv,
          lintegral_ball_eq χ (2 * r)]
    rw [hcongr]
    have hAemeas1 : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        ballVolume d r * χ.sparsePart r k Set.univ) (clusterIterate ν n 0) :=
      (aemeasurable_sparsePart_univ hQbf r k).const_mul (ballVolume d r)
    rw [lintegral_add_left' hAemeas1]
    congr 1
    · rw [lintegral_const_mul'' (ballVolume d r) (aemeasurable_sparsePart_univ hQbf r k), truncatedMean]
    · have hχuniv : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦ χ Set.univ)
          (clusterIterate ν n 0) :=
        (Measure.measurable_coe MeasurableSet.univ).aemeasurable
      have hcongr2 : (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
            ballVolume d (2 * r) * χ Set.univ * (k : ℝ≥0∞)⁻¹) =
          fun χ => (ballVolume d (2 * r) * (k : ℝ≥0∞)⁻¹) * χ Set.univ := by
        funext χ
        rw [mul_right_comm (ballVolume d (2 * r)) (χ Set.univ) (k : ℝ≥0∞)⁻¹]
      rw [hcongr2, lintegral_const_mul'' (ballVolume d (2 * r) * (k : ℝ≥0∞)⁻¹) hχuniv, hcrit 0, mul_one,
        div_eq_mul_inv]
  calc clusterHitIntegral ν n r
      = ∫⁻ χ, ∫⁻ x, (if (0 : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 := h1
    _ ≤ ∫⁻ χ, ∫⁻ x, (χ.sparsePart r k (Metric.ball x r) +
        χ (Metric.ball x (2 * r)) * (k : ℝ≥0∞)⁻¹) ∂volume ∂clusterIterate ν n 0 := h2
    _ = ballVolume d r * truncatedMean ν r n k + ballVolume d (2 * r) / k := h3

/-- The excess mass `χ B_x^r 1{χ B_x^r > k}` is a.e. measurable under `volume.prod Q`. -/
private lemma aemeasurable_excess_prod' {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    [SFinite Q] (hQ : ∀ᵐ χ ∂Q, χ.IsBoundedlyFinite) (r : ℝ) (k : ℕ) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      p.2 (Metric.ball p.1 r) *
        (if (k : ℝ≥0∞) < p.2 (Metric.ball p.1 r) then (1 : ℝ≥0∞) else 0))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Q) := by
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.2
        (Metric.ball p.1 r) :=
    (Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball
      (S := EuclideanSpace ℝ (Fin d))).comp
      (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.2
        (Metric.ball p.1 r) *
        (if (k : ℝ≥0∞) < Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.2
          (Metric.ball p.1 r) then (1 : ℝ≥0∞) else 0) :=
    h1.mul (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const measurable_const)
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [ae_isBoundedlyFinite_snd_prod hQ] with p hp
  rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hp]

/-- [kallenberg2021], proof of Theorem 30.20: the mean mass of the balls of radius `r` that the
cluster overloads with more than `k` points is at most `ballVolume d r` times the probability that a
point of the Palm tree is not retained at radius `2 r`. -/
theorem tail (hk : IsClusterKernel ν) (hc : IsCriticalCluster ν) {r : ℝ} (n k : ℕ) :
    (∫⁻ x, ∫⁻ χ in {χ : Measure (EuclideanSpace ℝ (Fin d)) | (k : ℝ≥0∞) < χ (Metric.ball x r)},
        χ (Metric.ball x r) ∂clusterIterate ν n 0) ≤ ballVolume d r * (1 - truncatedMean ν (2 * r) n k) := by
  have hiter := clusterIterate_add hk hc
  have hkern : IsClusterKernel (clusterIterate ν n) := (hiter.1 n).1
  have hcrit : IsCriticalCluster (clusterIterate ν n) := (hiter.1 n).2.1
  have hfin := (hiter.1 n).2.2 0
  have hproc : ∀ᵐ χ ∂clusterIterate ν n 0, χ.IsBoundedlyFinite := hkern.ae_isBoundedlyFinite 0
  have hprob : IsProbabilityMeasure (clusterIterate ν n 0) :=
    hkern.isMarkovKernel.isProbabilityMeasure 0
  have : IsProbabilityMeasure (clusterIterate ν n 0) := hprob
  have h1 : (∫⁻ x, ∫⁻ χ in {χ | (k : ℝ≥0∞) < χ (Metric.ball x r)}, χ (Metric.ball x r)
        ∂clusterIterate ν n 0) =
      ∫⁻ x, ∫⁻ χ, χ (Metric.ball x r) *
        (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂clusterIterate ν n 0 ∂volume := by
    refine lintegral_congr fun x => ?_
    have hS : MeasurableSet {χ : Measure (EuclideanSpace ℝ (Fin d)) |
        (k : ℝ≥0∞) < χ (Metric.ball x r)} :=
      measurableSet_lt measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun χ => ?_
    by_cases hχ : (k : ℝ≥0∞) < χ (Metric.ball x r) <;> simp [Set.indicator, hχ]
  have h2 : ∫⁻ x, ∫⁻ χ, χ (Metric.ball x r) *
        (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂clusterIterate ν n 0 ∂volume =
      ∫⁻ χ, ∫⁻ x, χ (Metric.ball x r) *
        (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 := by
    rw [lintegral_lintegral_swap (μ := volume) (ν := clusterIterate ν n 0)]
    exact aemeasurable_excess_prod' hproc r k
  have h3 : ∫⁻ χ, ∫⁻ x, χ (Metric.ball x r) *
        (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
          ∂volume ∂clusterIterate ν n 0 ≤
      ∫⁻ χ, ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) |
        (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} ∂clusterIterate ν n 0 := by
    refine lintegral_mono_ae ?_
    filter_upwards [hproc] with χ hχ
    have : SigmaFinite χ := Measure.sigmaFinite_of_isBoundedlyFinite χ
    exact lintegral_excess_ball_le χ r k
  have h4 : ∫⁻ χ, ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) |
        (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} ∂clusterIterate ν n 0 =
      ballVolume d r * (1 - truncatedMean ν (2 * r) n k) := by
    have hcongr : ∀ᵐ χ ∂clusterIterate ν n 0,
        χ {y : EuclideanSpace ℝ (Fin d) | (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} =
          χ Set.univ - χ.sparsePart (2 * r) k Set.univ := by
      filter_upwards [hproc, hfin] with χ hχbf hχfin
      have : SigmaFinite χ := Measure.sigmaFinite_of_isBoundedlyFinite χ
      have : IsFiniteMeasure χ := hχfin
      have hχball2 : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ χ (Metric.ball y (2 * r)) :=
        measurable_ball_measure χ (2 * r)
      have hSmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) |
          χ (Metric.ball y (2 * r)) ≤ (k : ℝ≥0∞)} :=
        measurableSet_le hχball2 measurable_const
      have hcompl : {y : EuclideanSpace ℝ (Fin d) | (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} =
          {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y (2 * r)) ≤ (k : ℝ≥0∞)}ᶜ := by
        ext y
        simp [not_le]
      rw [hcompl, measure_compl hSmeas (measure_lt_top χ _).ne]
      congr 1
      exact (Measure.restrict_apply_univ (μ := χ)
        {y : EuclideanSpace ℝ (Fin d) | χ (Metric.ball y (2 * r)) ≤ (k : ℝ≥0∞)}).symm
    have hAemeas1 : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦ χ Set.univ)
        (clusterIterate ν n 0) :=
      (Measure.measurable_coe MeasurableSet.univ).aemeasurable
    have hAemeas2 : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        χ.sparsePart (2 * r) k Set.univ) (clusterIterate ν n 0) :=
      aemeasurable_sparsePart_univ hproc (2 * r) k
    have hsub_ae : (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦ χ.sparsePart (2 * r) k Set.univ)
        ≤ᵐ[clusterIterate ν n 0] fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦ χ Set.univ := by
      filter_upwards with χ
      rw [Measure.sparsePart, Measure.restrict_apply_univ]
      exact measure_mono (Set.subset_univ _)
    have hfin_int : ∫⁻ χ, χ.sparsePart (2 * r) k Set.univ ∂clusterIterate ν n 0 ≠ ∞ := by
      have hle : ∫⁻ χ, χ.sparsePart (2 * r) k Set.univ ∂clusterIterate ν n 0 ≤
          ∫⁻ χ, χ Set.univ ∂clusterIterate ν n 0 := lintegral_mono_ae hsub_ae
      rw [hcrit 0] at hle
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    calc ∫⁻ χ, ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) |
          (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} ∂clusterIterate ν n 0
        = ∫⁻ χ, ballVolume d r * (χ Set.univ - χ.sparsePart (2 * r) k Set.univ)
            ∂clusterIterate ν n 0 := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcongr] with χ hχ
          rw [hχ]
      _ = ballVolume d r * ∫⁻ χ, (χ Set.univ - χ.sparsePart (2 * r) k Set.univ)
            ∂clusterIterate ν n 0 := by
          have hAemeas_diff : AEMeasurable (fun χ : Measure (EuclideanSpace ℝ (Fin d)) ↦
              χ Set.univ - χ.sparsePart (2 * r) k Set.univ) (clusterIterate ν n 0) :=
            hAemeas1.sub hAemeas2
          rw [lintegral_const_mul'' (ballVolume d r) hAemeas_diff]
      _ = ballVolume d r * (∫⁻ χ, χ Set.univ ∂clusterIterate ν n 0 -
            ∫⁻ χ, χ.sparsePart (2 * r) k Set.univ ∂clusterIterate ν n 0) := by
          congr 1
          rw [lintegral_sub' hAemeas2 hfin_int hsub_ae]
      _ = ballVolume d r * (1 - truncatedMean ν (2 * r) n k) := by
          rw [hcrit 0]
          rfl
  calc (∫⁻ x, ∫⁻ χ in {χ | (k : ℝ≥0∞) < χ (Metric.ball x r)}, χ (Metric.ball x r)
        ∂clusterIterate ν n 0)
      = ∫⁻ x, ∫⁻ χ, χ (Metric.ball x r) *
          (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
            ∂clusterIterate ν n 0 ∂volume := h1
    _ = ∫⁻ χ, ∫⁻ x, χ (Metric.ball x r) *
          (if (k : ℝ≥0∞) < χ (Metric.ball x r) then (1 : ℝ≥0∞) else 0)
            ∂volume ∂clusterIterate ν n 0 := h2
    _ ≤ ∫⁻ χ, ballVolume d r * χ {y : EuclideanSpace ℝ (Fin d) |
          (k : ℝ≥0∞) < χ (Metric.ball y (2 * r))} ∂clusterIterate ν n 0 := h3
    _ = ballVolume d r * (1 - truncatedMean ν (2 * r) n k) := h4

end Kallenberg.Internal.ParticleSystems.SparseBounds
