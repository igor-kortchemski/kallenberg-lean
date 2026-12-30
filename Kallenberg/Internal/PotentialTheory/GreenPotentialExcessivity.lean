/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Green potentials of measures are excessive

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SuperharmonicFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The positive half-line is almost all of `ℝ≥0` for Lebesgue measure. -/
private lemma ae_Ioi_zero_lebesgueNNReal :
    (Set.Ioi (0 : ℝ≥0)) =ᵐ[lebesgueNNReal] Set.univ := by
  rw [ae_eq_univ]
  have hcompl : (Set.Ioi (0 : ℝ≥0))ᶜ = {0} := by
    ext s
    simp
  rw [hcompl]
  exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0

/-- The killed density is measurable in its time variable, for fixed endpoints. -/
private lemma measurable_killedDensity_time (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun s : ℝ≥0 => killedDensity Q D s x y := by
  have hF : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D p.1 p.2.1 p.2.2 := measurable_killedDensity hQ hD
  have h : Measurable fun s : ℝ≥0 => (s, (x, y)) := measurable_id.prodMk measurable_const
  have hcomp : Measurable ((fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D p.1 p.2.1 p.2.2) ∘ fun s : ℝ≥0 => (s, (x, y))) := hF.comp h
  exact hcomp

/-- Step for the excessivity of Green potentials: for `t ≥ 0`, `x ∈ D` and every `y`, the killed
transition operator applied to the Green function `g(·, y)` is the tail integral of the killed
density: `T_t g(·, y)(x) = ∫_{s > t} p_s^D(x, y) ds`. -/
theorem killedTransitionENNReal_greenFunction (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
      (fun z ↦ greenFunction Q D z y) x =
      ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
  · rw [← ht0]
    have hprob : IsProbabilityMeasure (Q x) :=
      (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    have hae0 : ∀ᵐ ω ∂Q x, ω.1 0 = x :=
      (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x
    have hpos : ∀ᵐ ω ∂Q x, (0 : WithTop ℝ≥0) < domainExitTime D ω := by
      filter_upwards [hae0] with ω hω
      have hx0 : ω.1 0 ∈ D := hω ▸ hx
      exact (lt_domainExitTime_iff hD hx0 0).2 fun s hs => by
        have hs0 : s = 0 := le_antisymm hs (zero_le : (0 : ℝ≥0) ≤ s)
        rwa [hs0]
    have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (0 : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt measurable_const (measurable_domainExitTime hD)
    have hzero : ∫⁻ ω in {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (0 : WithTop ℝ≥0) < domainExitTime D ω},
          greenFunction Q D (ω.1 0) y ∂Q x = greenFunction Q D x y := by
      rw [← lintegral_indicator hS]
      have hcongr : ∫⁻ ω, {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (0 : WithTop ℝ≥0) < domainExitTime D ω}.indicator
            (fun ω ↦ greenFunction Q D (ω.1 0) y) ω ∂Q x = ∫⁻ _, greenFunction Q D x y ∂Q x := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae0, hpos] with ω hω0 hωpos
        have hmem : ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (0 : WithTop ℝ≥0) < domainExitTime D ω} := hωpos
        rw [Set.indicator_of_mem hmem, hω0]
      rw [hcongr, lintegral_const, measure_univ, mul_one]
    change ∫⁻ ω in {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (0 : WithTop ℝ≥0) < domainExitTime D ω}, greenFunction Q D (ω.1 0) y ∂Q x =
      ∫⁻ s in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal
    rw [hzero, greenFunction]
    rw [setLIntegral_congr ae_Ioi_zero_lebesgueNNReal]
    simp
  · by_cases hy : y ∈ D
    · have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D z y) :=
        (measurable_greenFunction hQ hD).comp (measurable_id.prodMk measurable_const)
      rw [killedTransitionENNReal_eq_lintegral hQ hD htpos hg_meas hx]
      have htime (z : EuclideanSpace ℝ (Fin d)) :
          Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (killedDensity Q D s z y) :=
        (measurable_killedDensity_time hQ hD z y).ennreal_ofReal
      have hΦ_meas : Measurable (Function.uncurry fun z : EuclideanSpace ℝ (Fin d) ↦ fun s : ℝ≥0 ↦
          ENNReal.ofReal (killedDensity Q D t x z) * ENNReal.ofReal (killedDensity Q D s z y)) := by
        have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
            ENNReal.ofReal (killedDensity Q D t x p.1) :=
          ((measurable_killedDensity_right hQ hD t x).comp measurable_fst).ennreal_ofReal
        have h2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
            ENNReal.ofReal (killedDensity Q D p.2 p.1 y) :=
          ((measurable_killedDensity hQ hD).comp
            (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).ennreal_ofReal
        exact h1.mul h2
      calc
        ∫⁻ z, ENNReal.ofReal (killedDensity Q D t x z) *
            (∫⁻ s, ENNReal.ofReal (killedDensity Q D s z y) ∂lebesgueNNReal) ∂volume
            = ∫⁻ z, ∫⁻ s, ENNReal.ofReal (killedDensity Q D t x z) *
                ENNReal.ofReal (killedDensity Q D s z y) ∂lebesgueNNReal ∂volume := by
              refine lintegral_congr fun z => ?_
              exact (lintegral_const_mul _ (htime z)).symm
        _ = ∫⁻ s, ∫⁻ z, ENNReal.ofReal (killedDensity Q D t x z) *
                ENNReal.ofReal (killedDensity Q D s z y) ∂volume ∂lebesgueNNReal := by
              exact lintegral_lintegral_swap (μ := volume) (ν := lebesgueNNReal)
                (f := fun z s ↦ ENNReal.ofReal (killedDensity Q D t x z) *
                  ENNReal.ofReal (killedDensity Q D s z y)) hΦ_meas.aemeasurable
        _ = ∫⁻ s, ENNReal.ofReal (killedDensity Q D (s + t) x y) ∂lebesgueNNReal := by
              have hne : ∀ᵐ s ∂lebesgueNNReal, s ≠ 0 := by
                rw [ae_iff]
                have hset : {s : ℝ≥0 | ¬ s ≠ 0} = {0} := by ext s; simp
                rw [hset]
                exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
              refine lintegral_congr_ae (hne.mono fun s hs => ?_)
              have hspos : 0 < s := pos_iff_ne_zero.mpr hs
              have hint : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
                  killedDensity Q D t x z * killedDensity Q D s z y :=
                integrable_killedDensity_mul hQ hD htpos hspos x y
              have hnn : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ killedDensity Q D t x z * killedDensity Q D s z y :=
                fun z ↦ mul_nonneg (killedDensity_nonneg hQ hD htpos x z) (killedDensity_nonneg hQ hD hspos z y)
              calc
                ∫⁻ z, ENNReal.ofReal (killedDensity Q D t x z) * ENNReal.ofReal (killedDensity Q D s z y) ∂volume
                    = ∫⁻ z, ENNReal.ofReal (killedDensity Q D t x z * killedDensity Q D s z y) ∂volume := by
                      refine lintegral_congr fun z => ?_
                      exact (ENNReal.ofReal_mul (killedDensity_nonneg hQ hD htpos x z)).symm
                _ = ENNReal.ofReal (∫ z, killedDensity Q D t x z * killedDensity Q D s z y ∂volume) :=
                      (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
                _ = ENNReal.ofReal (killedDensity Q D (t + s) x y) := by
                      rw [← killedDensity_add hQ hD htpos hspos x y]
                _ = ENNReal.ofReal (killedDensity Q D (s + t) x y) := by
                      rw [add_comm t s]
        _ = ∫⁻ u in Set.Ici t, ENNReal.ofReal (killedDensity Q D u x y) ∂lebesgueNNReal :=
              Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right
                ((measurable_killedDensity_time hQ hD x y).ennreal_ofReal) t
        _ = ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal := by
              refine setLIntegral_congr ?_
              rw [ae_eq_set]
              constructor
              · have hsub : (Set.Ici t : Set ℝ≥0) \ Set.Ioi t ⊆ {t} := by
                  intro u hu
                  have htu : t ≤ u := hu.1
                  have hut : u ≤ t := not_lt.mp hu.2
                  exact le_antisymm hut htu
                exact measure_mono_null hsub (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton t)
              · have hempty : (Set.Ioi t : Set ℝ≥0) \ Set.Ici t = ∅ := by
                  rw [Set.eq_empty_iff_forall_notMem]
                  intro u hu
                  exact hu.2 (le_of_lt hu.1)
                rw [hempty]; simp
    · have hgy0 : ∀ z : EuclideanSpace ℝ (Fin d), greenFunction Q D z y = 0 := by
        intro z
        rw [greenFunction]
        exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s => by
        change ENNReal.ofReal (killedDensity Q D s z y) = (0 : ℝ≥0∞)
        rw [killedDensity_of_notMem_right (t := s) z hy, ENNReal.ofReal_zero])
      have hT0 : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (fun z ↦ greenFunction Q D z y) x = 0 := by
        change ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω},
            greenFunction Q D (ω.1 t) y ∂Q x = 0
        simp [hgy0]
      rw [hT0]
      symm
      rw [show (∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal)
          = ∫⁻ s, (Set.Ioi t).indicator
              (fun s => ENNReal.ofReal (killedDensity Q D s x y)) s ∂lebesgueNNReal from
            (lintegral_indicator measurableSet_Ioi _).symm]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s => ?_)
      simp [killedDensity_of_notMem_right (t := s) x hy]

/-- The killed transition operator applied to the Green potential is the integral of its action
on the Green function. -/
private lemma killedTransitionENNReal_greenPotential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (t : ℝ≥0)
    {x : EuclideanSpace ℝ (Fin d)} :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D μ) x =
      ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun z ↦ greenFunction Q D z y) x ∂μ := by
  have hprob : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have heval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t :=
    Internal.LocalTime.measurable_continuousPath_eval t
  have hgreen : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      greenFunction Q D p.1 p.2 := measurable_greenFunction hQ hD
  have hmap : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) => (p.1.1 t, p.2) :=
    (heval.comp measurable_fst).prodMk measurable_snd
  have hjoint : Measurable ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      greenFunction Q D p.1 p.2) ∘ fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) => (p.1.1 t, p.2)) :=
    hgreen.comp hmap
  have hF : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) =>
      S.indicator (fun ω => greenFunction Q D (ω.1 t) p.2) p.1 := by
    have hinds : MeasurableSet (S ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      hS.prod MeasurableSet.univ
    have h := hjoint.indicator hinds
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ S
    · simp [Set.indicator, hp]
    · simp [Set.indicator, hp]
  have hstep : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      S.indicator (fun ω => ∫⁻ y, greenFunction Q D (ω.1 t) y ∂μ) ω =
        ∫⁻ y, S.indicator (fun ω => greenFunction Q D (ω.1 t) y) ω ∂μ := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      refine lintegral_congr fun y => ?_
      rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      symm
      refine lintegral_eq_zero_of_ae_eq_zero (μ := μ)
        (f := fun y => S.indicator (fun ω => greenFunction Q D (ω.1 t) y) ω) ?_
      exact ae_of_all _ fun y => Set.indicator_of_notMem hω _
  calc
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D μ) x
        = ∫⁻ ω in S, greenPotential Q D μ (ω.1 t) ∂Q x := rfl
    _ = ∫⁻ ω, S.indicator (fun ω => greenPotential Q D μ (ω.1 t)) ω ∂Q x := by
          rw [lintegral_indicator hS]
    _ = ∫⁻ ω, ∫⁻ y, S.indicator (fun ω => greenFunction Q D (ω.1 t) y) ω ∂μ ∂Q x := by
          refine lintegral_congr fun ω => ?_
          change S.indicator (fun ω => ∫⁻ y, greenFunction Q D (ω.1 t) y ∂μ) ω = _
          exact hstep ω
    _ = ∫⁻ y, ∫⁻ ω, S.indicator (fun ω => greenFunction Q D (ω.1 t) y) ω ∂Q x ∂μ := by
          refine lintegral_lintegral_swap (μ := Q x) (ν := μ)
            (f := fun ω y => S.indicator (fun ω => greenFunction Q D (ω.1 t) y) ω) ?_
          exact hF.aemeasurable
    _ = ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
            (fun z ↦ greenFunction Q D z y) x ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [killedTransitionENNReal]
          exact lintegral_indicator hS _

/-- The Green potential is the double integral of the killed density. -/
private lemma greenPotential_eq_lintegral_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (x : EuclideanSpace ℝ (Fin d)) :
    greenPotential Q D μ x =
      ∫⁻ s, (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂μ) ∂lebesgueNNReal := by
  have hk : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D q.1 q.2.1 q.2.2 := measurable_killedDensity hQ hD
  have hmap : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => (p.2, (x, p.1)) :=
    measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
  have hcomp : Measurable ((fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D q.1 q.2.1 q.2.2) ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
        (p.2, (x, p.1))) :=
    hk.comp hmap
  have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (killedDensity Q D p.2 x p.1) := hcomp.ennreal_ofReal
  calc
    greenPotential Q D μ x = ∫⁻ y, greenFunction Q D x y ∂μ := rfl
    _ = ∫⁻ y, ∫⁻ s, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [greenFunction]
    _ = ∫⁻ s, ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂μ ∂lebesgueNNReal := by
          exact lintegral_lintegral_swap (μ := μ) (ν := lebesgueNNReal)
            (f := fun y s => ENNReal.ofReal (killedDensity Q D s x y)) hjoint.aemeasurable

/-- The killed transition operator applied to the Green potential is the tail integral of the
density of the potential. -/
private lemma killedTransitionENNReal_greenPotential_eq_setLIntegral (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (t : ℝ≥0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D μ) x =
      ∫⁻ s in Set.Ioi t,
        (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂μ) ∂lebesgueNNReal := by
  rw [killedTransitionENNReal_greenPotential hQ hD μ t (x := x)]
  have hstep : ∀ y : EuclideanSpace ℝ (Fin d),
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun z ↦ greenFunction Q D z y) x =
        ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal :=
    fun y => killedTransitionENNReal_greenFunction hQ hD t hx y
  simp_rw [hstep]
  have hS : MeasurableSet (Set.Ioi t) := measurableSet_Ioi
  have hk : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D q.1 q.2.1 q.2.2 := measurable_killedDensity hQ hD
  have hmap : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => (p.2, (x, p.1)) :=
    measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
  have hcomp : Measurable ((fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      killedDensity Q D q.1 q.2.1 q.2.2) ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
        (p.2, (x, p.1))) :=
    hk.comp hmap
  have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (killedDensity Q D p.2 x p.1) := hcomp.ennreal_ofReal
  have hF_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      (Set.Ioi t).indicator (fun s => ENNReal.ofReal (killedDensity Q D s x p.1)) p.2 := by
    have h := hjoint.indicator (MeasurableSet.univ.prod hS)
    convert h using 1
    funext p
    by_cases hp : p.2 ∈ Set.Ioi t
    · simp [Set.indicator, hp]
    · simp [Set.indicator, hp]
  calc
    ∫⁻ y, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal ∂μ
        = ∫⁻ y, ∫⁻ s, (Set.Ioi t).indicator
            (fun s => ENNReal.ofReal (killedDensity Q D s x y)) s ∂lebesgueNNReal ∂μ := by
          refine lintegral_congr fun y => ?_
          exact (lintegral_indicator hS _).symm
    _ = ∫⁻ s, ∫⁻ y, (Set.Ioi t).indicator
            (fun s => ENNReal.ofReal (killedDensity Q D s x y)) s ∂μ ∂lebesgueNNReal := by
          exact lintegral_lintegral_swap (μ := μ) (ν := lebesgueNNReal)
            (f := fun y s => (Set.Ioi t).indicator
              (fun s => ENNReal.ofReal (killedDensity Q D s x y)) s) hF_meas.aemeasurable
    _ = ∫⁻ s in Set.Ioi t,
            (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂μ) ∂lebesgueNNReal := by
          rw [← lintegral_indicator hS]
          refine lintegral_congr fun s => ?_
          by_cases hs : s ∈ Set.Ioi t
          · rw [Set.indicator_of_mem hs]
            exact lintegral_congr fun y => Set.indicator_of_mem hs _
          · rw [Set.indicator_of_notMem hs]
            exact lintegral_eq_zero_of_ae_eq_zero (μ := μ)
              (f := fun y => (Set.Ioi t).indicator
                (fun s => ENNReal.ofReal (killedDensity Q D s x y)) s)
              (ae_of_all _ fun y => Set.indicator_of_notMem hs _)

/-- [kallenberg2021], before Theorem 34.24, the basic example of an excessive function: the
Green potential of a measure on `D`. The book asks that the potential be finite, because its
functions are finite. This is also a check of `IsExcessiveOn`. -/
theorem isExcessiveOn_greenPotential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    IsExcessiveOn Q (greenPotential Q D μ) D := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurable_greenPotential hQ hD μ).comp measurable_subtype_coe
  · intro t x hx
    rw [killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD μ t hx,
      greenPotential_eq_lintegral_killedDensity hQ hD μ x]
    exact setLIntegral_le_lintegral _ _
  · intro x hx
    let F : ℝ≥0 → ℝ≥0∞ := fun t =>
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D μ) x
    let h : ℝ≥0 → ℝ≥0∞ := fun s =>
      ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂μ
    change Tendsto F (𝓝[>] 0) (𝓝 (greenPotential Q D μ x))
    have hF_eq : ∀ t, F t = ∫⁻ s in Set.Ioi t, h s ∂lebesgueNNReal :=
      fun t => killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD μ t hx
    have hG_eq : greenPotential Q D μ x = ∫⁻ s, h s ∂lebesgueNNReal :=
      greenPotential_eq_lintegral_killedDensity hQ hD μ x
    have hanti : Antitone F := by
      intro t₁ t₂ ht
      rw [hF_eq t₁, hF_eq t₂]
      exact lintegral_mono_set (fun s hs => lt_of_le_of_lt ht hs)
    have hF_le_G : ∀ t : ℝ≥0, F t ≤ greenPotential Q D μ x := by
      intro t
      rw [hF_eq t, hG_eq]
      exact setLIntegral_le_lintegral _ _
    have hlimF := hanti.tendsto_nhdsGT (0 : ℝ≥0)
    have hsup_le : sSup (F '' Set.Ioi (0 : ℝ≥0)) ≤ greenPotential Q D μ x := by
      refine sSup_le ?_
      rintro _ ⟨t, _, rfl⟩
      exact hF_le_G t
    have hmeas_h : Measurable h := by
      have hk : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          killedDensity Q D q.1 q.2.1 q.2.2 := measurable_killedDensity hQ hD
      have hmap : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (p.1, (x, p.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      have hcomp : Measurable ((fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          killedDensity Q D q.1 q.2.1 q.2.2) ∘ fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
            (p.1, (x, p.2))) :=
        hk.comp hmap
      have hjoint : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (killedDensity Q D p.1 x p.2) := hcomp.ennreal_ofReal
      exact hjoint.lintegral_prod_right' (ν := μ)
    let tn : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
    have htn_pos : ∀ n : ℕ, 0 < tn n := fun n => by
      dsimp [tn]
      positivity
    have htn_tendsto : Tendsto tn atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine h1.congr fun n => ?_
      simp [tn]
    have htn_anti : Antitone tn := by
      intro n m hnm
      dsimp [tn]
      gcongr
    let f : ℕ → ℝ≥0 → ℝ≥0∞ := fun n => (Set.Ioi (tn n)).indicator h
    have hF_tn : ∀ n : ℕ, F (tn n) = ∫⁻ s, f n s ∂lebesgueNNReal := by
      intro n
      rw [hF_eq (tn n)]
      exact (lintegral_indicator measurableSet_Ioi h).symm
    have hf_meas : ∀ n : ℕ, AEMeasurable (f n) lebesgueNNReal := fun n =>
      (hmeas_h.indicator measurableSet_Ioi).aemeasurable
    have h_mono : ∀ᵐ s ∂lebesgueNNReal, Monotone fun n => f n s := by
      refine ae_of_all _ fun s n m hnm => ?_
      dsimp [f]
      by_cases hs : tn n < s
      · have hmem : s ∈ Set.Ioi (tn n) := hs
        have hsm : tn m < s := lt_of_le_of_lt (htn_anti hnm) hs
        have hmems : s ∈ Set.Ioi (tn m) := hsm
        rw [Set.indicator_of_mem hmem h, Set.indicator_of_mem hmems h]
      · have hmem : s ∉ Set.Ioi (tn n) := hs
        rw [Set.indicator_of_notMem hmem h]
        exact zero_le
    have h_tendsto_ae : ∀ᵐ s ∂lebesgueNNReal,
        Tendsto (fun n : ℕ => f n s) atTop (𝓝 ((Set.Ioi (0 : ℝ≥0)).indicator h s)) := by
      refine ae_of_all _ fun s => ?_
      by_cases hs : (0 : ℝ≥0) < s
      · have hev : ∀ᶠ n : ℕ in atTop, tn n < s := htn_tendsto.eventually (Iio_mem_nhds hs)
        have heq : (fun n : ℕ => f n s) =ᶠ[atTop] fun _ => h s :=
          hev.mono fun n hn => by
            dsimp [f]
            have hmem : s ∈ Set.Ioi (tn n) := hn
            exact Set.indicator_of_mem hmem h
        have hmem0 : s ∈ Set.Ioi (0 : ℝ≥0) := hs
        rw [Set.indicator_of_mem hmem0 h]
        exact Tendsto.congr' heq.symm (tendsto_const_nhds (x := h s))
      · have hzero : s = 0 := le_antisymm (le_of_not_gt hs) (zero_le : (0 : ℝ≥0) ≤ s)
        subst hzero
        have hf0 : ∀ n : ℕ, f n 0 = 0 := fun n => by
          dsimp [f]
          have hmem : (0 : ℝ≥0) ∉ Set.Ioi (tn n) := by
            rw [Set.mem_Ioi]
            exact not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ tn n)
          rw [Set.indicator_of_notMem hmem h]
        have hmem0 : (0 : ℝ≥0) ∉ Set.Ioi (0 : ℝ≥0) := by
          rw [Set.mem_Ioi]
          exact not_lt.mpr (le_refl (0 : ℝ≥0))
        rw [Set.indicator_of_notMem hmem0 h]
        exact Tendsto.congr' (Filter.Eventually.of_forall fun n => (hf0 n).symm) tendsto_const_nhds
    have hlim_lintegral : Tendsto (fun n : ℕ => ∫⁻ s, f n s ∂lebesgueNNReal) atTop
        (𝓝 (∫⁻ s, (Set.Ioi (0 : ℝ≥0)).indicator h s ∂lebesgueNNReal)) :=
      lintegral_tendsto_of_tendsto_of_monotone hf_meas h_mono h_tendsto_ae
    have hlim_value : ∫⁻ s, (Set.Ioi (0 : ℝ≥0)).indicator h s ∂lebesgueNNReal =
        greenPotential Q D μ x := by
      rw [lintegral_indicator measurableSet_Ioi h, hG_eq,
        setLIntegral_congr ae_Ioi_zero_lebesgueNNReal]
      simp
    have hlim_lintegral' : Tendsto (fun n : ℕ => ∫⁻ s, f n s ∂lebesgueNNReal) atTop
        (𝓝 (greenPotential Q D μ x)) := by
      simpa only [hlim_value] using hlim_lintegral
    have hF_seq : Tendsto (fun n : ℕ => F (tn n)) atTop (𝓝 (greenPotential Q D μ x)) := by
      simpa only [hF_tn] using hlim_lintegral'
    have hsup_ge : greenPotential Q D μ x ≤ sSup (F '' Set.Ioi (0 : ℝ≥0)) := by
      refine le_of_tendsto hF_seq (Filter.Eventually.of_forall fun n => ?_)
      exact le_sSup ⟨tn n, htn_pos n, rfl⟩
    have hsup_eq : sSup (F '' Set.Ioi (0 : ℝ≥0)) = greenPotential Q D μ x :=
      le_antisymm hsup_le hsup_ge
    simpa only [hsup_eq] using hlimF

end Kallenberg.Internal.PotentialTheory
