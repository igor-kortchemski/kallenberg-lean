/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.FunctionalConvergence.SquareRootLaw
public import Kallenberg.Internal.FunctionalConvergence.RiccatiIntegral
import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
import Kallenberg.StochasticCalculus.MartingaleIntegral
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.BrownianCalculus.RealExponentialMartingale
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations

/-! # Auxiliary results: Conditional Laplace law of the diffusion

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.SquareRootTransform

/-- A lemma used for [kallenberg2021], Theorem 13.20: for a solution of `dZ = Z^{1/2} dB` started
from a nonnegative value, the conditional Laplace transform of `Z_t` given `𝓕_s` is
`exp (-(a / (1 + a (t - s) / 2)) Z_s)`. -/
theorem condExp_laplace_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hz : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) F P B Z)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) {s t : ℝ≥0} (hst : s ≤ t) {a : ℝ} (ha : 0 < a) :
    P[fun ω ↦ Real.exp (-a * Z ω t 0) | F s] =ᵐ[P]
      fun ω ↦ Real.exp (-(a / (1 + a * ((t : ℝ) - s) / 2)) * Z ω s 0) := by
  have hP : IsProbabilityMeasure P :=
    Kallenberg.Internal.LargeDeviations.isProbabilityMeasure_of_isBrownianVec hz.isFiltrationBrownianVec.isBrownianVec
  have hmeas_sqrt : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hmeas_zero : Measurable fun _ : ℝ ↦ (0 : ℝ) := measurable_const
  obtain ⟨hFrc, hFc, hFB, hAdapt, -, J, hJ, hSol⟩ :=
    (Kallenberg.Internal.StochasticEquations.isSDESolution_scalar_iff hmeas_sqrt hmeas_zero).1 hz
  have hFrcInstance : F.IsRightContinuous := hFrc
  set X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z ω t 0 with hXdef
  have hcontX : ∀ ω, Continuous fun t ↦ X t ω := fun ω ↦
    (continuous_apply (0 : Fin 1)).comp (Z ω).continuous
  have hnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω := by
    filter_upwards [Kallenberg.Internal.FunctionalConvergence.ae_forall_nonneg_of_isSDESolution_sqrt hz h0] with ω hω t
    exact hω t
  have hXJ : Indistinguishable P X (fun t ω ↦ J t ω + X 0 ω) := by
    filter_upwards [hSol] with ω hω t
    have ht := hω t
    simp only [X] at ht ⊢
    rw [ht]
    simp [add_comm]
  have hXJ' : Indistinguishable P (fun t ω ↦ J t ω + X 0 ω) X := hXJ.symm
  have hB00 : IsCovariation F P (fun t ω ↦ (B ω t).ofLp 0) (fun t ω ↦ (B ω t).ofLp 0)
      (fun t _ ↦ (t : ℝ)) := by
    simpa using
      (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hFc hFB).2 0 0
  have hJJ0 : IsCovariation F P J J
      (finiteVariationIntegral (fun t ω ↦ Real.sqrt (X t ω) * Real.sqrt (X t ω)) (fun t _ ↦ (t : ℝ))) :=
    Kallenberg.isCovariation_isStochasticIntegral hFc hJ hJ hB00
  have hVeq : Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ Real.sqrt (X t ω) * Real.sqrt (X t ω)) (fun t _ ↦ (t : ℝ)))
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, (Real.sqrt (X s ω) ^ 2) ∂lebesgueNNReal) := by
    filter_upwards with ω t
    simpa only [sq] using
      (Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral
        (V := fun s ω ↦ Real.sqrt (X s ω) * Real.sqrt (X s ω)) t ω)
  have hJJ1 : IsCovariation F P J J
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, (Real.sqrt (X s ω) ^ 2) ∂lebesgueNNReal) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hFc hJJ0 (Indistinguishable.refl P _)
      (Indistinguishable.refl P _) hVeq
  have hVeq2 : Indistinguishable P
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, (Real.sqrt (X s ω) ^ 2) ∂lebesgueNNReal)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) := by
    filter_upwards [hnonneg] with ω hω t
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact Real.sq_sqrt (hω s)
  have hJJ : IsCovariation F P J J (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hFc hJJ1 (Indistinguishable.refl P _)
      (Indistinguishable.refl P _) hVeq2
  have hξ : Measurable[F 0] (fun ω ↦ X 0 ω) := by
    exact (measurable_pi_apply (0 : Fin 1)).comp (hAdapt 0)
  have hJclm : IsContinuousLocalMartingale F P J := hJ.isContinuousLocalMartingale
  have hξclm : IsContinuousLocalMartingale F P (fun _ ↦ X 0) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (𝓕 := F) (P := P) hξ).1
  have hJaddclm : IsContinuousLocalMartingale F P (fun t ω ↦ J t ω + X 0 ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add hFc hJclm hξclm
  have hJJadd : IsCovariation F P (fun t ω ↦ J t ω + X 0 ω) (fun t ω ↦ J t ω + X 0 ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) :=
    Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial hFc hJclm hJclm hJJ hξ hξ
  have hXclm : IsContinuousLocalMartingale F P X :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr hFc hJaddclm hXJ'
  have hq : IsCovariation F P X X (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hFc hJJadd hXJ' hXJ' (Indistinguishable.refl P _)
  obtain ⟨M, Q, hMclm, hQcov, hweight⟩ :=
    Kallenberg.Internal.FunctionalConvergence.RiccatiIntegral.weight hFc hXclm hcontX hq t ha
  let E : ℝ≥0 → Ω → ℝ := realExponential M Q
  have hEclm : IsContinuousLocalMartingale F P E :=
    Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_realExponential hFc hMclm hQcov
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime F τ := isStoppingTime_const F t
  have hEstop : IsContinuousLocalMartingale F P (stoppedProcess E τ) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess hFc hEclm hτ
  have hbound : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, |stoppedProcess E τ u ω| ≤ 1 := by
    filter_upwards [hnonneg, hweight] with ω hnon hwt u
    have hmin : stoppedProcess E τ u ω = E (min u t) ω := by
      simp only [stoppedProcess, τ, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    rw [hmin]
    have hwt' := hwt (min u t) (min_le_right u t)
    have hdenpos : 0 < 1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2 := by
      have hle : ((min u t : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast min_le_right u t
      have := mul_nonneg ha.le (sub_nonneg.2 hle)
      linarith
    have hp : 0 < a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2) := div_pos ha hdenpos
    have hexp_le : -(a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2)) * X (min u t) ω ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hp.le) (hnon (min u t))
    have hExp_eq : E (min u t) ω =
        Real.exp (-(a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2)) * X (min u t) ω) := by
      simp only [E, MeasureTheory.realExponential]
      rw [hwt']
    rw [hExp_eq]
    have hpos : 0 < Real.exp (-(a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2)) * X (min u t) ω) :=
      Real.exp_pos _
    have hle1 : Real.exp (-(a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2)) * X (min u t) ω) ≤ 1 := by
      calc
        Real.exp (-(a / (1 + a * ((t : ℝ) - ((min u t : ℝ≥0) : ℝ)) / 2)) * X (min u t) ω)
            ≤ Real.exp 0 := Real.exp_le_exp.2 hexp_le
        _ = 1 := Real.exp_zero
    rw [abs_of_pos hpos]
    exact hle1
  have hEmart : Martingale (stoppedProcess E τ) F P :=
    Kallenberg.Internal.StochasticCalculus.martingale_of_isLocalMartingale_of_bounded hEstop.toIsLocalMartingale hbound
  have hstop_t : stoppedProcess E τ t = E t := by
    funext ω
    simp only [stoppedProcess, τ, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    simp only [min_self]
  have hstop_s : stoppedProcess E τ s = E s := by
    funext ω
    simp only [stoppedProcess, τ, Kallenberg.Internal.StochasticCalculus.untopA_min_coe, min_eq_left hst]
  have hEt : P[E t | F s] =ᵐ[P] E s := by
    have h := hEmart.condExp_ae_eq hst
    rwa [hstop_t, hstop_s] at h
  have hEt_ae : E t =ᵐ[P] fun ω ↦ Real.exp (-a * X t ω) := by
    filter_upwards [hweight] with ω hω
    simp only [E, MeasureTheory.realExponential]
    rw [hω t le_rfl]
    congr 1
    have ht0 : (t : ℝ) - (t : ℝ) = 0 := sub_self _
    rw [ht0]
    simp
  have hEs_ae : E s =ᵐ[P] fun ω ↦
      Real.exp (-(a / (1 + a * ((t : ℝ) - (s : ℝ)) / 2)) * X s ω) := by
    filter_upwards [hweight] with ω hω
    simp only [E, MeasureTheory.realExponential]
    rw [hω s hst]
  have hmain : P[fun ω ↦ Real.exp (-a * X t ω) | F s] =ᵐ[P] E s :=
    (condExp_congr_ae hEt_ae.symm).trans hEt
  filter_upwards [hmain, hEs_ae] with ω hω hω'
  rw [hω, hω']

end Kallenberg.Internal.FunctionalConvergence.SquareRootTransform
