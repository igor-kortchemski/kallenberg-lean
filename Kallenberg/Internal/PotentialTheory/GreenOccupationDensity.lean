/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.JumpProcess.Points
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: The Green function is the occupation density

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledDensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The Green function is jointly measurable in its two variables. -/
theorem measurable_greenFunction {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      greenFunction Q D p.1 p.2 := by
  have hDens : Measurable fun q : ℝ≥0 × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (killedDensity Q D q.1 q.2.1 q.2.2) :=
    (measurable_killedDensity hQ hD).ennreal_ofReal
  have h1 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦
      (q.2, q.1) :=
    measurable_snd.prodMk measurable_fst
  have hcomp := hDens.comp h1
  change Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦
      (fun q0 : ℝ≥0 × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (killedDensity Q D q0.1 q0.2.1 q0.2.2)) (q.2, q.1) at hcomp
  have h2 := hcomp.lintegral_prod_right' (ν := lebesgueNNReal)
  change Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t p.1 p.2) ∂lebesgueNNReal
  exact h2

/-- The Green potential of an s-finite measure is measurable in the starting point. -/
theorem measurable_greenPotential {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    Measurable (greenPotential Q D μ) := by
  have h := (measurable_greenFunction hQ hD).lintegral_prod_right' (ν := μ)
  change Measurable fun x : EuclideanSpace ℝ (Fin d) =>
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        greenFunction Q D p.1 p.2) (x, y) ∂μ at h
  change Measurable fun x : EuclideanSpace ℝ (Fin d) =>
    ∫⁻ y : EuclideanSpace ℝ (Fin d), greenFunction Q D x y ∂μ
  exact h

/-- [kallenberg2021], before Theorem 34.8: the Green function is the occupation density of the
killed process. -/
theorem lintegral_lintegral_lt_domainExitTime_eq_greenPotential {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 t) ∂lebesgueNNReal ∂Q x =
        ∫⁻ y, greenFunction Q D x y * f y ∧
      greenPotential Q D (volume.withDensity f) x = ∫⁻ y, greenFunction Q D x y * f y := by
  have hProb : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  refine ⟨?_, ?_⟩
  · -- The inner restricted integral as an indicator integral.
    let F : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0 → ℝ≥0∞ := fun ω t =>
      {t' : ℝ≥0 | (t' : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun t' ↦ f (ω.1 t')) t
    have hinner : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
        ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 t) ∂lebesgueNNReal =
          ∫⁻ t, F ω t ∂lebesgueNNReal := by
      intro ω
      have hset : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
        measurableSet_lt WithTop.measurable_coe measurable_const
      exact (lintegral_indicator hset (fun t ↦ f (ω.1 t))).symm
    rw [lintegral_congr hinner]
    -- Joint measurability of the indicator integrand.
    have heval : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ p.2.1 p.1 :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (fun ω ↦ ω.2) (fun t ↦ Internal.LocalTime.measurable_continuousPath_eval t)
    have hF : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ F p.1 p.2 := by
      have hSet : MeasurableSet {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 |
          (p.2 : WithTop ℝ≥0) < domainExitTime D p.1} :=
        measurableSet_lt (WithTop.measurable_coe.comp measurable_snd)
          ((measurable_domainExitTime hD).comp measurable_fst)
      have hfg : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ f (p.1.1 p.2) :=
        hf.comp (heval.comp measurable_swap)
      have hEq : (fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ F p.1 p.2) =
          {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 |
            (p.2 : WithTop ℝ≥0) < domainExitTime D p.1}.indicator
            (fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ f (p.1.1 p.2)) := by
        funext p
        simp [F, Set.indicator]
      rw [hEq]
      exact hfg.indicator hSet
    -- Swap the integrals by Tonelli.
    have hF_ae : AEMeasurable (Function.uncurry F) ((Q x).prod lebesgueNNReal) :=
      hF.aemeasurable
    rw [lintegral_lintegral_swap (μ := Q x) (ν := lebesgueNNReal) (f := F) hF_ae]
    -- For `t ≠ 0`, the inner integral is the killed transition of the density.
    have hae : ∀ᵐ t ∂lebesgueNNReal, t ≠ 0 := by
      rw [ae_iff]
      have hset : {t : ℝ≥0 | ¬ t ≠ 0} = {0} := by ext t; simp
      rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0]
    -- Second Tonelli step in `(t, y)` and pulling out `f y`.
    let G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t y ↦
      ENNReal.ofReal (killedDensity Q D t x y) * f y
    have hDens_ty : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (killedDensity Q D p.1 x p.2) := by
      have h1 : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          (p.1, (x, p.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      have hcomp := (measurable_killedDensity hQ hD).comp h1
      have h0 : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          killedDensity Q D p.1 x p.2 := by
        change Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          (fun q : ℝ≥0 × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            killedDensity Q D q.1 q.2.1 q.2.2) (p.1, (x, p.2))
        exact hcomp
      exact h0.ennreal_ofReal
    have hG : Measurable (Function.uncurry G) := by
      change Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (killedDensity Q D p.1 x p.2) * f p.2
      exact hDens_ty.mul (hf.comp measurable_snd)
    have hG_ae : AEMeasurable (Function.uncurry G) (lebesgueNNReal.prod volume) :=
      hG.aemeasurable
    have hstep1 : (∫⁻ t, ∫⁻ ω, F ω t ∂Q x ∂lebesgueNNReal) =
        ∫⁻ t, ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y ∂volume ∂lebesgueNNReal := by
      refine lintegral_congr_ae (hae.mono fun t ht ↦ ?_)
      have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hset : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (t : WithTop ℝ≥0) < domainExitTime D ω} :=
        measurable_domainExitTime hD measurableSet_Ioi
      have hpt : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ F ω t) =
          {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ f (ω.1 t)) := by
        funext ω
        simp [F, Set.indicator]
      change ∫⁻ ω, F ω t ∂Q x =
        ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y
      rw [hpt, lintegral_indicator hset (fun ω ↦ f (ω.1 t))]
      exact killedTransitionENNReal_eq_lintegral hQ hD htpos hf hx
    have hstep2 : (∫⁻ t, ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y ∂volume ∂lebesgueNNReal) =
        ∫⁻ y, (∫⁻ t, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal) * f y ∂volume := by
      change (∫⁻ t, ∫⁻ y, G t y ∂volume ∂lebesgueNNReal) =
        ∫⁻ y, (∫⁻ t, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal) * f y ∂volume
      rw [lintegral_lintegral_swap (μ := lebesgueNNReal) (ν := volume) (f := G) hG_ae]
      refine lintegral_congr fun y ↦ ?_
      have hmeas_y : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (killedDensity Q D t x y) := by
        have h1y : Measurable fun t : ℝ≥0 ↦ (t, y) := measurable_id.prodMk measurable_const
        have h0y := hDens_ty.comp h1y
        change Measurable fun t : ℝ≥0 ↦
          (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (killedDensity Q D p.1 x p.2)) (t, y)
        exact h0y
      change ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t x y) * f y ∂lebesgueNNReal = _
      exact lintegral_mul_const (f y) hmeas_y
    rw [hstep1, hstep2]
    rfl
  · -- The Green potential of the density `f` is the integral against `f`.
    change ∫⁻ y, greenFunction Q D x y ∂(volume.withDensity f) =
      ∫⁻ y, greenFunction Q D x y * f y
    have hGx : Measurable (greenFunction Q D x) :=
      (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul volume hf hGx]
    exact lintegral_congr fun y ↦ mul_comm (f y) (greenFunction Q D x y)

end Kallenberg.Internal.PotentialTheory
