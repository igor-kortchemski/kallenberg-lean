/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private `isFiltrationBrownianReal_of_isCompleteInducedFiltration`
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private `ae_ae_of_ae_prod_swap`
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Changing a Brownian integrand on a null set

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

/-- If two integrands agree almost everywhere in time almost surely and their terminal variables
agree almost surely, then a terminal integral representation for the first integrand transfers to
the second. -/
theorem TerminalChange.change_row {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {U V : ℝ≥0 → Ω → ℝ} {x y : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) x) (hv : IsStronglyProgressive 𝓕 V)
    (e : ∀ᵐ t ∂lebesgueNNReal, U t =ᵐ[P] V t) (ex : x =ᵐ[P] y) : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B)
    (fun _ ↦ V) y := by
  let terminalChangeProbability : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let terminalChangeSigmaFinite : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨hcomp, hrc, hfil⟩ :=
    Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  let terminalChangeRightContinuous : 𝓕.IsRightContinuous := hrc
  obtain ⟨hBclm, hBcov⟩ := isCovariation_brownian hB hfil.hasIndepFutureIncrements
  have hcov_ind : Indistinguishable P (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (covariation 𝓕 P B B) :=
    (isCovariation_covariation hcomp hBclm hBclm).2 _ hBcov
  obtain ⟨J, hJ, hlim⟩ := h
  have hU_prog : IsStronglyProgressive 𝓕 U := (hJ ()).integrand.isStronglyProgressive
  have hU_m : Measurable (Function.uncurry U) := IsStronglyProgressive.measurable_uncurry hU_prog
  have hV_m : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hv
  have hS : MeasurableSet {p : ℝ≥0 × Ω | U p.1 p.2 = V p.1 p.2} := by
    simpa only [Function.uncurry] using measurableSet_eq_fun hU_m hV_m
  have he_prod : ∀ᵐ p ∂(lebesgueNNReal.prod P), U p.1 p.2 = V p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae hS).2 e
  have hUV_ae : ∀ᵐ ω ∂P, (fun t : ℝ≥0 ↦ U t ω) =ᵐ[lebesgueNNReal] (fun t : ℝ≥0 ↦ V t ω) := by
    filter_upwards [ae_ae_of_ae_prod_swap he_prod] with ω hω
    exact hω
  have hU_integrand : IsMartingaleIntegrand 𝓕 P B U := (hJ ()).integrand
  have hV_integrand : IsMartingaleIntegrand 𝓕 P B V := by
    refine ⟨hv, ?_⟩
    filter_upwards [hU_integrand.lt_top, hcov_ind, hUV_ae] with ω hUω hcω hUVω t
    have hpath : (fun s : ℝ≥0 ↦ covariation 𝓕 P B B s ω) = fun s : ℝ≥0 ↦ (s : ℝ) := by
      funext s
      exact (hcω s).symm
    rw [increasingIntegral, hpath, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
    have hcongr : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal =
        ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hUVω] with s hs
      rw [hs]
    rw [hcongr]
    have hU' := hUω t
    rw [increasingIntegral, hpath, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal] at hU'
    exact hU'
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P B B t ω), U s ω = V s ω := by
    filter_upwards [hcov_ind, hUV_ae] with ω hcω hUVω
    have hpath : pathMeasure (fun t : ℝ≥0 ↦ covariation 𝓕 P B B t ω) =
        pathMeasure (fun t : ℝ≥0 ↦ (t : ℝ)) := by
      congr 1
      funext t
      exact (hcω t).symm
    rw [hpath, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
    exact hUVω
  have hJ' : IsStochasticIntegral 𝓕 P B V (J ()) :=
    (Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr_ae hcomp hU_integrand hV_integrand hvv).1 (hJ ())
  refine ⟨fun _ ↦ J (), fun _ ↦ hJ', ?_⟩
  filter_upwards [hlim, ex] with ω hω hxy
  simpa [hxy] using hω

end Kallenberg.Internal.MalliavinCalculus
