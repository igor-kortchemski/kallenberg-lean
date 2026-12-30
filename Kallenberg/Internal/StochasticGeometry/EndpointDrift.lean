/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.BridgeRegression

import Kallenberg.Internal.StochasticGeometry.LineConnection
import Kallenberg.Internal.StochasticGeometry.LineMetric
import Kallenberg.Internal.StochasticGeometry.CircleVersions
import Kallenberg.Internal.StochasticGeometry.RateProblem
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.StochasticCalculus.IntegrationByParts
import Kallenberg.StochasticCalculus.Ito
import Kallenberg.StochasticCalculus.SemimartingaleIntegral
import Kallenberg.StochasticCalculus.MartingaleIntegral
import Kallenberg.Internal.StochasticCalculus.Zero
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
import Kallenberg.Martingale.HittingTimes

/-! # Auxiliary results: Integrable drift through time one

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open BridgeRegression

namespace EndpointDrift

/-- A tangent vector of the line, as a real number. -/
private def tangReal {x : ℝ} (u : TangentSpace 𝓘(ℝ, ℝ) x) : ℝ := u

/-- The bridge drift `β` is strongly progressive when the past is enlarged from time `0` by `W 1`.
-/
private lemma isStronglyProgressive_beta {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓗 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted 𝓗 W) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hW1 : Measurable[𝓗 0] (W 1)) :
    IsStronglyProgressive 𝓗 (β W) := by
  intro t
  have hWstrong : StronglyAdapted 𝓗 W := fun s => (hW s).stronglyMeasurable
  have hWprog : IsStronglyProgressive 𝓗 W := hWstrong.isStronglyProgressive_of_continuous hWc
  have hW1t : Measurable[𝓗 t] (W 1) :=
    hW1.mono (𝓗.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
  have hW1prog : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓗 t)]
      fun p : Set.Iic t × Ω => W 1 p.2 :=
    (hW1t.comp measurable_snd).stronglyMeasurable
  have hden_meas : Measurable[Subtype.instMeasurableSpace.prod (𝓗 t)]
      fun p : Set.Iic t × Ω => (1 : ℝ) - ((p.1 : ℝ≥0) : ℝ) :=
    measurable_const.sub
      (NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst))
  have hden : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓗 t)]
      fun p : Set.Iic t × Ω => (1 : ℝ) - ((p.1 : ℝ≥0) : ℝ) :=
    hden_meas.stronglyMeasurable
  have hquot : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓗 t)]
      fun p : Set.Iic t × Ω => (W 1 p.2 - W p.1 p.2) / (1 - ((p.1 : ℝ≥0) : ℝ)) :=
    (hW1prog.sub (hWprog t)).div hden
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓗 t)]
      {p : Set.Iic t × Ω | (p.1 : ℝ≥0) < 1} :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
  have hite : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓗 t)]
      fun p : Set.Iic t × Ω =>
        if (p.1 : ℝ≥0) < 1 then (W 1 p.2 - W p.1 p.2) / (1 - ((p.1 : ℝ≥0) : ℝ)) else 0 :=
    StronglyMeasurable.ite hset hquot stronglyMeasurable_const
  convert hite using 1
  funext p
  rw [BridgeRegression.β]

/-- The covariance of a Brownian motion is the identity clock, in any two complete right-continuous
filtrations. -/
private lemma isSemimartingaleCovariation_time_of_isFiltrationBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 𝓗 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] [𝓗.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (h𝓗 : 𝓗.IsCompleteFor P)
    {W : ℝ≥0 → Ω → ℝ} (hW𝓕 : IsFiltrationBrownianReal 𝓕 P W)
    (hW𝓗 : IsContinuousSemimartingale 𝓗 P W) :
    IsSemimartingaleCovariation 𝓗 P W W (fun t _ ↦ (t : ℝ)) := by
  have hsmall := Kallenberg.isCovariation_brownian hW𝓕.isBrownianReal hW𝓕.hasIndepFutureIncrements
  have hSem𝓕 : IsSemimartingaleCovariation 𝓕 P W W (fun (t : ℝ≥0) _ ↦ (t : ℝ)) :=
    ⟨W, fun _ _ ↦ 0, W, fun _ _ ↦ 0,
      Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hsmall.1,
      Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hsmall.1, hsmall.2⟩
  obtain ⟨C, hC⟩ := (Kallenberg.exists_isSemimartingaleCovariation_and_unique h𝓗 hW𝓗 hW𝓗).1
  have hInd : (fun (t : ℝ≥0) _ ↦ (t : ℝ)) ≡ᵐ[P] C :=
    Kallenberg.isSemimartingaleCovariation_congr_filtration h𝓕 h𝓗 hSem𝓕 hC
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓗 hC
    (Indistinguishable.refl P W) (Indistinguishable.refl P W) hInd.symm

/-- The lower integral of `df(β)` along a continuous path is finite, for a smooth `f`. -/
private lemma lintegral_mvfderiv_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (W : ℝ≥0 → Ω → ℝ) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hInt : ∀ᵐ ω ∂P, Integrable (fun t ↦ β W t ω) lebesgueNNReal)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖mvfderiv 𝓘(ℝ, ℝ) f (W s ω) (β W s ω)‖ₑ ∂lebesgueNNReal < ⊤ := by
  have hder : Continuous (deriv (f : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).2.continuous
  filter_upwards [hInt] with ω hω t
  have hK : IsCompact ((fun s : ℝ≥0 => W s ω) '' Set.Icc 0 t) := isCompact_Icc.image (hWc ω)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hder.continuousOn
  let C : ℝ := max C0 0
  have hCbd : ∀ x ∈ (fun s : ℝ≥0 => W s ω) '' Set.Icc 0 t, ‖deriv (f : ℝ → ℝ) x‖ ≤ C :=
    fun x hx => (hC0 x hx).trans (le_max_left _ _)
  have hbound : ∀ s ∈ Set.Ioc 0 t,
      ‖mvfderiv 𝓘(ℝ, ℝ) f (W s ω) (β W s ω)‖ₑ ≤ ENNReal.ofReal C * ‖β W s ω‖ₑ := by
    intro s hs
    have hmem : W s ω ∈ (fun s : ℝ≥0 => W s ω) '' Set.Icc 0 t := ⟨s, ⟨le_of_lt hs.1, hs.2⟩, rfl⟩
    rw [LineMetric.mvfderiv_real, enorm_mul]
    refine mul_le_mul_left ?_ (‖β W s ω‖ₑ)
    rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hCbd _ hmem)
  calc
    ∫⁻ s in Set.Ioc 0 t, ‖mvfderiv 𝓘(ℝ, ℝ) f (W s ω) (β W s ω)‖ₑ ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal C * ‖β W s ω‖ₑ ∂lebesgueNNReal := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hbound s hs
    _ = ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ‖β W s ω‖ₑ ∂lebesgueNNReal := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          exact (setLIntegral_le_lintegral _ _).trans_lt hω.hasFiniteIntegral

/-- If `f` is smooth and `β W` is integrable on every interval, then `df(W) β W` is too. -/
private lemma integrableOn_mul_beta {Ω : Type*}
    {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {g : ℝ → ℝ} (hg : Continuous g) {ω : Ω} {t : ℝ≥0}
    (hβ : IntegrableOn (fun s ↦ β W s ω) (Set.Ioc 0 t) lebesgueNNReal) :
    IntegrableOn (fun s ↦ g (W s ω) * β W s ω) (Set.Ioc 0 t) lebesgueNNReal := by
  have hK : IsCompact ((fun s : ℝ≥0 => W s ω) '' Set.Icc 0 t) := isCompact_Icc.image (hWc ω)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let C : ℝ := max C0 0
  have hCbd : ∀ x ∈ (fun s : ℝ≥0 => W s ω) '' Set.Icc 0 t, ‖g x‖ ≤ C :=
    fun x hx => (hC0 x hx).trans (le_max_left _ _)
  refine hβ.bdd_mul (c := C) ((hg.comp (hWc ω)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hCbd _ ⟨s, ⟨le_of_lt hs.1, hs.2⟩, rfl⟩

/-- The Hessian of a smooth function on the line is the second derivative integral. -/
private lemma isManifoldCovariation_hessian_flat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 m} [𝓗.IsRightContinuous]
    (h𝓗 : 𝓗.IsCompleteFor P)
    {W : ℝ≥0 → Ω → ℝ} (hWsm : IsManifoldSemimartingale 𝓘(ℝ, ℝ) 𝓗 P W)
    (hWadapted : Adapted 𝓗 W) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hWcov : IsSemimartingaleCovariation 𝓗 P W W fun t _ ↦ (t : ℝ))
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓗 P W (fun x ↦ (flatConnection ℝ).hessian f x)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal := by
  let idFun : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  obtain ⟨α, hα⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothOneForm_eq_mvfderiv (I := 𝓘(ℝ, ℝ)) (S := ℝ) idFun
  obtain ⟨bId, hbId_all⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm α α
  have hbId : ∀ x, bId x = tensorForm 𝓘(ℝ, ℝ) (⇑α) (⇑α) x := fun x => (hbId_all x).1
  have hbId_apply : ∀ x u v, bId x u v = α x u * α x v := fun x => (hbId_all x).2
  have hIdCov_raw : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓗 P W
      (tensorForm 𝓘(ℝ, ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x)
        (fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x)) (fun t _ ↦ (t : ℝ)) := by
    rw [isManifoldCovariation_tensorForm_iff h𝓗 hWsm idFun idFun]
    simpa [idFun] using hWcov
  have hbId_eq : (⇑bId : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) =
      tensorForm 𝓘(ℝ, ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x)
        (fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x) := by
    funext x
    rw [hbId x]
    simp [tensorForm, hα]
  have hIdCov : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓗 P W bId (fun t _ ↦ (t : ℝ)) := by
    rw [← hbId_eq] at hIdCov_raw
    exact hIdCov_raw
  have hf2 : ContDiff ℝ ∞ (deriv (deriv (f : ℝ → ℝ))) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).2).2
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨deriv (deriv (f : ℝ → ℝ)), hf2.contMDiff⟩
  have hid : ∀ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x),
      mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x u = tangReal u := by
    intro x u
    let u' : ℝ := u
    change mvfderiv 𝓘(ℝ, ℝ) (idFun : ℝ → ℝ) x u' = tangReal u
    change mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x u' = u'
    rw [LineMetric.mvfderiv_real (id : ℝ → ℝ) x u']
    simp
  have hb_eq : (fun x ↦ (flatConnection ℝ).hessian f x) = (fun x ↦ g x • bId x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hreal : (flatConnection ℝ).hessian f x u v =
        deriv (deriv (f : ℝ → ℝ)) x * (tangReal u * tangReal v) := by
      simpa [tangReal] using LineConnection.real_eval f x u v
    have hsmul_bId : (g x • bId x) u v = (g : ℝ → ℝ) x * (bId x u v) := by
      rw [smul_apply, smul_apply, smul_eq_mul]
    have hbId_val : bId x u v = tangReal u * tangReal v := by
      rw [hbId_apply x u v, hα x, hid x u, hid x v]
    calc
      (flatConnection ℝ).hessian f x u v = deriv (deriv (f : ℝ → ℝ)) x * (tangReal u * tangReal v) := hreal
      _ = (g : ℝ → ℝ) x * (bId x u v) := by rw [hbId_val]; rfl
      _ = (g x • bId x) u v := hsmul_bId.symm
  have hgprog : IsStronglyProgressive 𝓗 (fun t ω ↦ deriv (deriv (f : ℝ → ℝ)) (W t ω)) := by
    have hstrong : StronglyAdapted 𝓗 (fun t ω ↦ deriv (deriv (f : ℝ → ℝ)) (W t ω)) := fun t =>
      (hf2.continuous.measurable.comp (hWadapted t)).stronglyMeasurable
    exact hstrong.isStronglyProgressive_of_continuous (fun ω => hf2.continuous.comp (hWc ω))
  have hVadapt : Adapted 𝓗
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal) :=
    fun t => (Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hgprog t).measurable
  have hVind : Indistinguishable P
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal)
      (finiteVariationIntegral (fun t ω ↦ (g : ℝ → ℝ) (W t ω)) (fun t _ ↦ (t : ℝ))) := by
    refine .of_forall fun ω t => ?_
    exact (Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral
      (V := fun t ω ↦ (g : ℝ → ℝ) (W t ω)) t ω).symm
  have hsmul : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓗 P W (fun x ↦ g x • bId x)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal) :=
    (isManifoldCovariation_smul_iff h𝓗 hIdCov g _).2 ⟨hVadapt, hVind⟩
  rw [← hb_eq] at hsmul
  exact hsmul

/-- If `f` is smooth and the bridge drift is integrable along a path, then Itô's formula gives a
continuous local martingale after subtracting the second-derivative bracket and the drift integral.
-/
private lemma isContinuousLocalMartingale_ito_bridge {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓗 : Filtration ℝ≥0 m} [𝓗.IsRightContinuous]
    (h𝓗 : 𝓗.IsCompleteFor P)
    {W : ℝ≥0 → Ω → ℝ}
    (hWdec : IsContinuousSemimartingaleDecomposition 𝓗 P W
      (fun t ω ↦ W t ω - ∫ s in Set.Ioc 0 t, β W s ω ∂lebesgueNNReal)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, β W s ω ∂lebesgueNNReal))
    (hWcov : IsSemimartingaleCovariation 𝓗 P W W (fun t _ ↦ (t : ℝ)))
    (hWadapted : Adapted 𝓗 W) (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (hIntOn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ β W s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    IsContinuousLocalMartingale 𝓗 P fun t ω ↦
      f (W t ω) - (∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal) / 2 -
        ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, ℝ) f (W s ω) (β W s ω) ∂lebesgueNNReal := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - ∫ s in Set.Ioc 0 t, β W s ω ∂lebesgueNNReal
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, β W s ω ∂lebesgueNNReal
  let df : ℝ≥0 → Ω → ℝ := fun t ω ↦ deriv (f : ℝ → ℝ) (W t ω)
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, deriv (deriv (f : ℝ → ℝ)) (W s ω) ∂lebesgueNNReal
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, ℝ) f (W s ω) (β W s ω) ∂lebesgueNNReal
  have hf1 : ContDiff ℝ ∞ (deriv (f : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).2
  have hf2 : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contMDiff.contDiff.of_le (by simp)
  have hdf_adapted : Adapted 𝓗 df := fun t =>
    (hf1.continuous.measurable.comp (hWadapted t))
  have hdf_cont : ∀ ω, Continuous fun t ↦ df t ω := fun ω =>
    hf1.continuous.comp (hWc ω)
  have hWsm : IsContinuousSemimartingale 𝓗 P W := ⟨M, A, hWdec⟩
  have hdf_strong : StronglyAdapted 𝓗 df := fun t => (hdf_adapted t).stronglyMeasurable
  have hdfprog : IsStronglyProgressive 𝓗 df := hdf_strong.isStronglyProgressive_of_continuous hdf_cont
  have hSemInt : IsSemimartingaleIntegrand 𝓗 P W df :=
    (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleIntegral_of_continuous h𝓗 hWsm hdf_adapted).1 hdf_cont
  obtain ⟨I, hI⟩ :=
    (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleIntegral_of_continuous h𝓗 hWsm hdf_adapted).2 (.of_forall hdf_cont)
  have hIto := Kallenberg.Internal.StochasticCalculus.ito_formula_real h𝓗 hf2 hI hWcov
  have hM_local : IsContinuousLocalMartingale 𝓗 P M := hWdec.isContinuousLocalMartingale
  have hQcov : IsCovariation 𝓗 P M M (covariation 𝓗 P M M) :=
    (Kallenberg.isCovariation_covariation h𝓗 hM_local hM_local).1
  have hpair := (Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegrand_iff h𝓗 hWdec hQcov hdfprog).1.mp hSemInt
  have hMInt : IsMartingaleIntegrand 𝓗 P M df := hpair.1
  have hVInt : IsVariationIntegrand 𝓗 P A df := hpair.2
  obtain ⟨IM, hIM, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓗 hM_local hMInt
  have hIM_local : IsContinuousLocalMartingale 𝓗 P IM := hIM.isContinuousLocalMartingale
  have hI_eq : IsSemimartingaleIntegral 𝓗 P W df (fun t ω ↦ IM t ω + finiteVariationIntegral df A t ω) :=
    (Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_iff h𝓗 hWdec hIM hVInt).1
  have hI_ind : Indistinguishable P I (fun t ω ↦ IM t ω + finiteVariationIntegral df A t ω) :=
    Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_unique h𝓗 hI hI_eq
  have hB_ind : Indistinguishable P (finiteVariationIntegral df A) B := by
    filter_upwards [hIntOn] with ω hω t
    have hu : IntegrableOn (fun s ↦ df s ω * β W s ω) (Set.Ioc 0 t) lebesgueNNReal :=
      integrableOn_mul_beta hWc hf1.continuous (hω t)
    have hpath : pathIntegral (fun s ↦ df s ω) (fun s ↦ A s ω) t =
        ∫ s in Set.Ioc 0 t, df s ω * β W s ω ∂lebesgueNNReal :=
      Kallenberg.Internal.BrownianCalculus.pathIntegral_density (a := fun s ↦ β W s ω) (u := fun s ↦ df s ω) hω hu
    rw [MeasureTheory.finiteVariationIntegral, hpath]
    refine integral_congr_ae (.of_forall fun s => ?_)
    exact (LineMetric.mvfderiv_real (f : ℝ → ℝ) (W s ω) (β W s ω)).symm
  have hItoV : Indistinguishable P (fun t ω ↦ f (W t ω))
      (fun t ω ↦ f (W 0 ω) + I t ω + 1 / 2 * V t ω) := by
    filter_upwards [hIto] with ω h t
    rw [h t, Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral t ω]
  have hIndist : Indistinguishable P
      (fun t ω ↦ f (W t ω) - V t ω / 2 - B t ω)
      (fun t ω ↦ f (W 0 ω) + IM t ω) := by
    filter_upwards [hItoV, hI_ind, hB_ind] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]
    ring
  have hconst_meas : Measurable[𝓗 0] (fun ω ↦ (f : ℝ → ℝ) (W 0 ω)) :=
    (f.contMDiff.continuous.measurable.comp (hWadapted 0))
  have hconst : IsContinuousLocalMartingale 𝓗 P (fun _ ω ↦ (f : ℝ → ℝ) (W 0 ω)) :=
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓗) hconst_meas).1
  have hsum : IsContinuousLocalMartingale 𝓗 P (fun t ω ↦ (f : ℝ → ℝ) (W 0 ω) + IM t ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓗 hconst hIM_local
  exact Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓗 hsum hIndist.symm

set_option linter.style.haveILetI false in
/-- The bridge drift of a real Brownian motion enlarged at time zero by its endpoint is a local
drift through time one, and the covariation remains the identity clock. -/
theorem example_space :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 𝓗 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓗.IsRightContinuous ∧ 𝓗.IsCompleteFor P ∧ IsFiltrationBrownianReal 𝓕 P W ∧
        (∀ ω, Continuous fun t ↦ W t ω) ∧ IsStronglyProgressive 𝓗 (β W) ∧
        (∀ᵐ ω ∂P, Integrable (fun t ↦ β W t ω) lebesgueNNReal) ∧
        IsLocalDrift (flatConnection ℝ) 𝓗 P W (β W) ∧
        IsSemimartingaleCovariation 𝓗 P W W (fun t _ ↦ (t : ℝ)) := by
  obtain ⟨Ω, m₀, P₀, B, hP₀, hBm, hB0, hBc, hBvec⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω 0
  have hWm : ∀ t, Measurable (W t) := fun t =>
    (ContinuousLinearMap.measurable (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)).comp (hBm t)
  have hWc : ∀ ω, Continuous fun t ↦ W t ω := fun ω =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous.comp (hBc ω)
  have hWbrown : IsBrownianReal W P₀ := hBvec.isBrownianReal 0
  obtain ⟨𝓗₀, h𝓗₀adapt, h𝓗₀1, h𝓗₀int, h𝓗₀mart⟩ :=
    BridgeRegression.raw W hWm hWc hWbrown
  let 𝓕₀ : Filtration ℝ≥0 m₀ := Filtration.induced B hBm
  letI hP₀prob : IsProbabilityMeasure P₀ := hP₀
  have hPuniv : P₀.completion Set.univ = 1 := by
    change P₀ Set.univ = 1
    exact measure_univ
  haveI hPprob : IsProbabilityMeasure P₀.completion := ⟨hPuniv⟩
  let W' : ℝ≥0 → NullMeasurableSpace Ω P₀ → ℝ := W
  have hWc' : ∀ ω : NullMeasurableSpace Ω P₀, Continuous fun t ↦ W' t ω := by
    intro ω; simpa [W'] using hWc ω
  have h𝓕rc : (𝓕₀.augmentation P₀).IsRightContinuous :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓕₀ P₀).1.1
  have h𝓕complete : (𝓕₀.augmentation P₀).IsCompleteFor P₀.completion :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓕₀ P₀).1.2.1
  have h𝓗rc : (𝓗₀.augmentation P₀).IsRightContinuous :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓗₀ P₀).1.1
  have h𝓗complete : (𝓗₀.augmentation P₀).IsCompleteFor P₀.completion :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓗₀ P₀).1.2.1
  haveI h𝓕rcI : (𝓕₀.augmentation P₀).IsRightContinuous := h𝓕rc
  haveI h𝓗rcI : (𝓗₀.augmentation P₀).IsRightContinuous := h𝓗rc
  have h𝓗₀le : ∀ t, 𝓗₀ t ≤ 𝓗₀.augmentation P₀ t := fun t =>
    (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓗₀ P₀).1.2.2 t
  have hWadapted𝓗 : Adapted (𝓗₀.augmentation P₀) W' := fun t =>
    (h𝓗₀adapt t).mono (h𝓗₀le t) le_rfl
  have hW1𝓗 : Measurable[𝓗₀.augmentation P₀ 0] (W' 1) := h𝓗₀1.mono (h𝓗₀le 0) le_rfl
  have hβprog : IsStronglyProgressive (𝓗₀.augmentation P₀) (β W') :=
    isStronglyProgressive_beta hWadapted𝓗 hWc' hW1𝓗
  have hIntP : ∀ᵐ ω ∂P₀.completion, Integrable (fun t ↦ β W' t ω) lebesgueNNReal := by
    change ∀ᵐ ω ∂P₀, Integrable (fun t ↦ β W t ω) lebesgueNNReal
    exact h𝓗₀int
  have hIntOn : ∀ᵐ ω ∂P₀.completion, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ β W' s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hIntP] with ω hω t
    exact hω.integrableOn
  have hF₀vec : IsFiltrationBrownianVec 𝓕₀ P₀ B :=
    (Kallenberg.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced (𝓕 := 𝓕₀) (P := P₀)).2 hBm hBvec
  have hFvec : IsFiltrationBrownianVec (𝓕₀.augmentation P₀) P₀.completion B :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hF₀vec
  have hFbrown : IsFiltrationBrownianReal (𝓕₀.augmentation P₀) P₀.completion W' := by
    change IsFiltrationBrownianReal (𝓕₀.augmentation P₀) P₀.completion (fun t ω ↦ B t ω 0)
    exact (Kallenberg.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced
      (𝓕 := 𝓕₀.augmentation P₀) (P := P₀.completion) (B := B)).1 hFvec 0
  have hMcont : ∀ᵐ ω ∂P₀.completion, Continuous fun t ↦ W' t ω - ∫ s in Set.Ioc 0 t, β W' s ω ∂lebesgueNNReal := by
    filter_upwards [hIntP] with ω hω
    exact (hWc' ω).sub (Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc (fun t => hω.integrableOn))
  letI hP₀prob' : IsProbabilityMeasure P₀ := hP₀
  have hMart : Martingale (fun t ω ↦ W' t ω - ∫ s in Set.Ioc 0 t, β W' s ω ∂lebesgueNNReal)
      (𝓗₀.augmentation P₀) P₀.completion :=
    Kallenberg.Internal.StochasticEquations.martingale_augmentation_of_continuous (P := P₀) h𝓗₀mart hMcont
  have hMloc : IsContinuousLocalMartingale (𝓗₀.augmentation P₀) P₀.completion
      (fun t ω ↦ W' t ω - ∫ s in Set.Ioc 0 t, β W' s ω ∂lebesgueNNReal) :=
    ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hMart, hMcont⟩
  have hWdec : IsContinuousSemimartingaleDecomposition (𝓗₀.augmentation P₀) P₀.completion W'
      (fun t ω ↦ W' t ω - ∫ s in Set.Ioc 0 t, β W' s ω ∂lebesgueNNReal)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, β W' s ω ∂lebesgueNNReal) :=
    RateProblem.decomposition hWadapted𝓗 hβprog hIntOn hMloc
  have hWsem : IsContinuousSemimartingale (𝓗₀.augmentation P₀) P₀.completion W' := ⟨_, _, hWdec⟩
  have hWsm : IsManifoldSemimartingale 𝓘(ℝ, ℝ) (𝓗₀.augmentation P₀) P₀.completion W' := by
    refine ⟨?_, ?_⟩
    · exact .of_forall hWc'
    · intro f
      exact CircleVersions.semimartingale_comp h𝓗complete hWsem f.contMDiff.contDiff
  have hWcov : IsSemimartingaleCovariation (𝓗₀.augmentation P₀) P₀.completion W' W' (fun (t : ℝ≥0) _ ↦ (t : ℝ)) :=
    isSemimartingaleCovariation_time_of_isFiltrationBrownianReal h𝓕complete h𝓗complete hFbrown hWsem
  have hIsLocalDrift : IsLocalDrift (flatConnection ℝ) (𝓗₀.augmentation P₀) P₀.completion W' (β W') := by
    refine ⟨hWsm, ?_, ?_, ?_⟩
    · intro f
      have hf1 : ContDiff ℝ ∞ (deriv (f : ℝ → ℝ)) := (contDiff_infty_iff_deriv.1 f.contMDiff.contDiff).2
      have hder_prog : IsStronglyProgressive (𝓗₀.augmentation P₀) (fun t ω ↦ deriv (f : ℝ → ℝ) (W' t ω)) := by
        have hstrong : StronglyAdapted (𝓗₀.augmentation P₀) (fun t ω ↦ deriv (f : ℝ → ℝ) (W' t ω)) := fun t =>
          (hf1.continuous.measurable.comp (hWadapted𝓗 t)).stronglyMeasurable
        exact hstrong.isStronglyProgressive_of_continuous (fun ω => hf1.continuous.comp (hWc' ω))
      simpa only [LineMetric.mvfderiv_real] using hder_prog.mul hβprog
    · intro f
      exact lintegral_mvfderiv_lt_top W' hWc' hIntP f
    · intro f
      refine ⟨_, isManifoldCovariation_hessian_flat h𝓗complete hWsm hWadapted𝓗 hWc' hWcov f, ?_⟩
      exact isContinuousLocalMartingale_ito_bridge h𝓗complete hWdec hWcov hWadapted𝓗 hWc' hIntOn f
  exact ⟨NullMeasurableSpace Ω P₀, inferInstance, P₀.completion, 𝓕₀.augmentation P₀, 𝓗₀.augmentation P₀, W',
    hPprob, h𝓗rc, h𝓗complete, hFbrown, hWc', hβprog, hIntP, hIsLocalDrift, hWcov⟩

end EndpointDrift

end Kallenberg.Internal.StochasticGeometry
