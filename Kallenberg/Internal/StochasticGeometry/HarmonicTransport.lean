/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.BrownianGenerators
import Kallenberg.StochasticGeometry.ManifoldFoundations
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.BrownianExistence
import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
import Kallenberg.Internal.StochasticGeometry.ClockRecovery
import Kallenberg.Internal.StochasticGeometry.IsotropicClock
import Kallenberg.Internal.StochasticGeometry.TraceTensor
import Kallenberg.Internal.StochasticGeometry.TraceBasis
-- `import all` for the private `ae_eq_of_map_eq_dirac`
import all Kallenberg.Internal.StochasticGeometry.EuclideanLaws
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Trace pullback and testing at the initial point

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty
open Kallenberg.Internal.StochasticCalculus

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

private local instance harmonicTransportIsFiniteMeasureOnCompactsLebesgueNNReal :
    IsFiniteMeasureOnCompacts lebesgueNNReal :=
  Kallenberg.Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal

private lemma harmonicMap_isConnectionMartingale_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S']
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {D' : HessianConnection I' S'}
    {φ : C^∞⟮I, S; I', S'⟯} (hφ : IsHarmonicMap ρ D D' φ)
    {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) :
    IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω) := by
  classical
  have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
  have hpull := isManifoldCovariation_pullback_iff h𝓕 hX φ
  refine ⟨hpull.1, fun f ↦ ?_⟩
  obtain ⟨T, hT⟩ := (isIsotropicMartingale_iff_exists_isTraceClock h𝓕 ρ hM.isConnectionMartingale).1 hM
  let g : C^∞⟮I, S; ℝ⟯ := f.comp φ
  obtain ⟨Vg, hVg, hMg⟩ := hM.isConnectionMartingale.exists_covariation g
  obtain ⟨_, b, hb⟩ := exists_smoothForm_eq_pullback (I := I) (S := S) (I' := I') (S' := S') φ
    (0 : SmoothOneForm I' S') (D'.hessian f)
  let Wb : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T
  have hWb_cov : IsManifoldCovariation I 𝓕 P M b Wb := hT.isManifoldCovariation b
  have hb_eq : (fun x : S ↦ b x) = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) :=
    funext fun x ↦ (hb x).1
  have hWb_pull : IsManifoldCovariation I 𝓕 P M
      (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y)) Wb := by
    rw [← hb_eq]
    exact hWb_cov
  have hW_img : IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (M t ω)) (D'.hessian f) Wb :=
    (hpull.2 (D'.hessian f) Wb).mp hWb_pull
  let Vgtrace : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian g (M s ω))) T
  have hVgtrace : IsManifoldCovariation I 𝓕 P M (D.hessian g) Vgtrace := by
    simpa only [Vgtrace] using hT.isManifoldCovariation (D.hessian g)
  have hVgtrace_Vg : Indistinguishable P Vgtrace Vg :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian g)).2 Vg Vgtrace hVg).1 hVgtrace).2
  have htrace_eq : ∀ y : S, metricTrace ρ y (D.hessian g y) = metricTrace ρ y (b y) := by
    intro y
    rw [show metricTrace ρ y (b y) =
        metricTrace ρ y (pullbackBilinearForm I I' φ (fun z ↦ D'.hessian f z) y) from by
      rw [(hb y).1]]
    simpa only [metricLaplacian] using hφ f y
  have hVgtrace_Wb : Vgtrace = Wb := by
    funext t ω
    simp only [Vgtrace, Wb, finiteVariationIntegral]
    exact pathIntegral_congr (fun s ↦ T s ω) fun s _ _ ↦ htrace_eq (M s ω)
  have hVg_Wb : Indistinguishable P Vg Wb := by
    have h1 : Indistinguishable P Vgtrace Wb := by
      filter_upwards with ω t
      rw [hVgtrace_Wb]
    exact hVgtrace_Vg.symm.trans h1
  have hMg' : IsContinuousLocalMartingale 𝓕 P
      fun t ω ↦ f (φ (M t ω)) - Wb t ω / 2 := by
    refine IsContinuousLocalMartingale.congr h𝓕 hMg ?_
    filter_upwards [hVg_Wb] with ω hω t
    change f (φ (M t ω)) - Vg t ω / 2 = f (φ (M t ω)) - Wb t ω / 2
    rw [hω t]
  exact ⟨Wb, hW_img, hMg'⟩

private lemma harmonicMap_iff_martingale_before
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S']
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {D' : HessianConnection I' S'}
    {φ : C^∞⟮I, S; I', S'⟯}
    (h : ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ M : ℝ≥0 → Ω → S, IsIsotropicMartingale ρ D 𝓕 P M →
        IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω))
    {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ : Ω → WithTop ℝ≥0} {B : ℝ≥0 → Ω → S} (hB : IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B) :
    IsConnectionMartingaleBefore D' 𝓕 P ζ fun t ω ↦ φ (B t ω) := by
  rcases hB with ⟨σ, hσ, hBσ⟩
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  have hk := h Ω m P 𝓕 h𝓕 (stoppedProcess B (σ k)) (hBσ k).1
  simpa only [stoppedProcess_comp] using hk

private lemma metricTrace_eq_zero_of_finrank_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (ρ : SmoothRiemannianMetric I S) (hE : Module.finrank ℝ E = 0) (x : S)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    metricTrace ρ x b = 0 := by
  have hsub : Subsingleton (TangentSpace I x) := (Module.finrank_zero_iff (R := ℝ) (M := E)).1 hE
  rw [show b = 0 from ContinuousLinearMap.ext fun u ↦ by
      rw [Subsingleton.elim u 0, map_zero, map_zero], ← TraceTensor.apply, map_zero]

private lemma traceClock_indistinguishable_stopped_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsTraceClock ρ 𝓕 P M T)
    (hE : 0 < Module.finrank ℝ E) {τ : Ω → WithTop ℝ≥0}
    (hCov : IsManifoldCovariation I 𝓕 P M ρ.inner
      (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) τ)) :
    Indistinguishable P T (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) := by
  obtain ⟨V, hV, hTV⟩ := (IsIsotropicMartingale_isTraceClock_iff_isRateProcess h𝓕 hE hM T).1 hT
  have hX := hM.isConnectionMartingale.isManifoldSemimartingale
  have hV' : IsManifoldCovariation I 𝓕 P M ρ.toSmoothBilinearForm V := by
    simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using hV
  have hCov' : IsManifoldCovariation I 𝓕 P M ρ.toSmoothBilinearForm
      (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) τ) := by
    simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using hCov
  have hCV : Indistinguishable P
      (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) τ) V :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX ρ.toSmoothBilinearForm).2 V _ hV').1 hCov').2
  have hn : ((Module.finrank ℝ E : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  filter_upwards [hTV, hCV] with ω hTVω hCVω t
  rw [hTVω t, ← hCVω t]
  change ((Module.finrank ℝ E : ℝ) * (((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : ℝ)) /
      ((Module.finrank ℝ E : ℕ) : ℝ) = (((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) : ℝ)
  exact mul_div_cancel_left₀ _ hn

private lemma source_image_compensation_indistinguishable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S']
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {D' : HessianConnection I' S'}
    {φ : C^∞⟮I, S; I', S'⟯} (f : C^∞⟮I', S'; ℝ⟯) (b : SmoothBilinearForm I S)
    (hb : ∀ x : S, b x = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x)
    {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M)
    (hφM : IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω))
    {T : ℝ≥0 → Ω → ℝ} (hT : IsTraceClock ρ 𝓕 P M T) :
    Indistinguishable P
      (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian (f.comp φ) (M s ω))) T)
      (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T) := by
  classical
  have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
  let Vg : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian (f.comp φ) (M s ω))) T
  let Vb : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T
  have hVg_trace : IsManifoldCovariation I 𝓕 P M (D.hessian (f.comp φ)) Vg := by
    simpa only [Vg] using hT.isManifoldCovariation (D.hessian (f.comp φ))
  have hVb_trace : IsManifoldCovariation I 𝓕 P M b Vb := by
    simpa only [Vb] using hT.isManifoldCovariation b
  obtain ⟨V, hV, hLMg⟩ := hM.isConnectionMartingale.exists_covariation (f.comp φ)
  obtain ⟨W, hW, hLMf⟩ := hφM.exists_covariation f
  have hVg_V : Indistinguishable P Vg V :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian (f.comp φ))).2 V Vg hV).1 hVg_trace).2
  have hb_eq : (fun x : S ↦ b x) = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) :=
    funext fun x ↦ hb x
  have hVb_pull : IsManifoldCovariation I 𝓕 P M
      (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y)) Vb := by
    rw [← hb_eq]
    exact hVb_trace
  have hVb_img : IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (M t ω)) (D'.hessian f) Vb :=
    ((isManifoldCovariation_pullback_iff h𝓕 hX φ).2 (D'.hessian f) Vb).mp hVb_pull
  have hVb_W : Indistinguishable P Vb W :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hW.isManifoldSemimartingale (D'.hessian f)).2 W Vb hW).1 hVb_img).2
  have hDiffLM : IsContinuousLocalMartingale 𝓕 P
      fun t ω ↦ (f (φ (M t ω)) - W t ω / 2) - ((f.comp φ) (M t ω) - V t ω / 2) :=
    IsContinuousLocalMartingale.sub h𝓕 hLMf hLMg
  have hVarVW : HasLocallyFiniteVariation P fun t ω ↦ V t ω - W t ω :=
    hasLocallyFiniteVariation_sub hV.hasLocallyFiniteVariation hW.hasLocallyFiniteVariation
  have hDiffInd : Indistinguishable P
      (fun t ω ↦ (f (φ (M t ω)) - W t ω / 2) - ((f.comp φ) (M t ω) - V t ω / 2))
      (fun t ω ↦ (V t ω - W t ω) / 2) := by
    filter_upwards with ω t
    change f (φ (M t ω)) - W t ω / 2 - (f (φ (M t ω)) - V t ω / 2) =
      (V t ω - W t ω) / 2
    ring
  have hVarHalf : HasLocallyFiniteVariation P fun t ω ↦ (V t ω - W t ω) / 2 := by
    refine hasLocallyFiniteVariation_congr
      (hasLocallyFiniteVariation_const_mul hVarVW (1 / 2)) ?_
    filter_upwards with ω t
    ring
  have hDiffVar : HasLocallyFiniteVariation P
      fun t ω ↦ (f (φ (M t ω)) - W t ω / 2) - ((f.comp φ) (M t ω) - V t ω / 2) :=
    hasLocallyFiniteVariation_congr hVarHalf hDiffInd.symm
  have hConst := (hasLocallyFiniteVariation_iff_ae_const h𝓕 hDiffLM).1 hDiffVar
  have hVW : Indistinguishable P V W := by
    filter_upwards [hConst, hV.zero, hW.zero] with ω hconstω hV0 hW0
    intro t
    have ht := hconstω t
    change f (φ (M t ω)) - W t ω / 2 - (f (φ (M t ω)) - V t ω / 2) =
      f (φ (M 0 ω)) - W 0 ω / 2 - (f (φ (M 0 ω)) - V 0 ω / 2) at ht
    rw [hV0, hW0] at ht
    simp only [zero_div, sub_zero] at ht
    linarith
  exact hVg_V.trans (hVW.trans hVb_W.symm)

private lemma eq_zero_of_integral_Ioc_eq_zero
    {g : ℝ≥0 → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hgcont : ContinuousOn g (Set.Icc 0 c))
    (hint : ∀ t : ℝ≥0, t ≤ c → ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal = 0) :
    g 0 = 0 := by
  by_contra hne
  have hmeasure_fin : ∀ t : ℝ≥0, lebesgueNNReal (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
    intro t
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hε : 0 < -g 0 / 2 := by linarith
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousOn_iff.1 hgcont) 0 ⟨le_rfl, hc.le⟩ (-g 0 / 2) hε
    let t : ℝ≥0 := min c (Real.toNNReal (δ / 2))
    have hδnn : (0 : ℝ≥0) < Real.toNNReal (δ / 2) :=
      Real.toNNReal_pos.mpr (half_pos hδ)
    have htpos : 0 < t := lt_min hc hδnn
    have htc : t ≤ c := min_le_left _ _
    have hsign : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, g s ≤ g 0 / 2 := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) c := ⟨hs.1.le, hs.2.trans htc⟩
      have hdist_s : dist s 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
        have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
        have htle : (t : ℝ) ≤ (Real.toNNReal (δ / 2) : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        have hto : (Real.toNNReal (δ / 2) : ℝ) = δ / 2 :=
          Real.coe_toNNReal _ (le_of_lt (half_pos hδ))
        linarith
      have hdist := hclose s hsIcc hdist_s
      rw [Real.dist_eq] at hdist
      have hlt := (abs_lt.1 hdist).2
      linarith
    have hgint : IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal :=
      ((hgcont.mono (Set.Icc_subset_Icc le_rfl htc)).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ g 0 / 2) (Set.Ioc 0 t) lebesgueNNReal :=
      integrableOn_const (C := g 0 / 2) (hs := hmeasure_fin t)
    have hmono : ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal ≤
        ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal :=
      setIntegral_mono_on hgint hconst_int measurableSet_Ioc hsign
    have hconstval : ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal = (t : ℝ) * (g 0 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
    have hnegint : ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal < 0 := by
      rw [hconstval]
      exact mul_neg_of_pos_of_neg htR (by linarith)
    have hzero := hint t htc
    linarith
  · have hε : 0 < g 0 / 2 := by linarith
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousOn_iff.1 hgcont) 0 ⟨le_rfl, hc.le⟩ (g 0 / 2) hε
    let t : ℝ≥0 := min c (Real.toNNReal (δ / 2))
    have hδnn : (0 : ℝ≥0) < Real.toNNReal (δ / 2) :=
      Real.toNNReal_pos.mpr (half_pos hδ)
    have htpos : 0 < t := lt_min hc hδnn
    have htc : t ≤ c := min_le_left _ _
    have hsign : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, (g 0 / 2) ≤ g s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) c := ⟨hs.1.le, hs.2.trans htc⟩
      have hdist_s : dist s 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
        have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
        have htle : (t : ℝ) ≤ (Real.toNNReal (δ / 2) : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        have hto : (Real.toNNReal (δ / 2) : ℝ) = δ / 2 :=
          Real.coe_toNNReal _ (le_of_lt (half_pos hδ))
        linarith
      have hdist := hclose s hsIcc hdist_s
      rw [Real.dist_eq] at hdist
      have hlt := (abs_lt.1 hdist).1
      linarith
    have hgint : IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal :=
      ((hgcont.mono (Set.Icc_subset_Icc le_rfl htc)).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ g 0 / 2) (Set.Ioc 0 t) lebesgueNNReal :=
      integrableOn_const (C := g 0 / 2) (hs := hmeasure_fin t)
    have hmono : ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal ≤
        ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal :=
      setIntegral_mono_on hconst_int hgint measurableSet_Ioc hsign
    have hconstval : ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal = (t : ℝ) * (g 0 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
    have hposint : 0 < ∫ s in Set.Ioc 0 t, (g 0 / 2) ∂lebesgueNNReal := by
      rw [hconstval]
      positivity
    have hzero := hint t htc
    linarith

private lemma ae_trace_integral_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    {φ : C^∞⟮I, S; I', S'⟯} (f : C^∞⟮I', S'; ℝ⟯) (b : SmoothBilinearForm I S)
    {M : ℝ≥0 → Ω → S} {T : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hMcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hT_stop : Indistinguishable P T (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ))
    (hComp : Indistinguishable P
      (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian (f.comp φ) (M s ω))) T)
      (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T)) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ≥0), τ ω = (c : WithTop ℝ≥0) → ∀ t : ℝ≥0, t ≤ c →
      ∫ s in Set.Ioc 0 t,
        (metricTrace ρ (M s ω) (D.hessian (f.comp φ) (M s ω)) -
          metricTrace ρ (M s ω) (b (M s ω))) ∂lebesgueNNReal = 0 := by
  filter_upwards [hMcont, hT_stop, hComp] with ω hMcontω hTω hCompω c hτc t htc
  have hTpath : ∀ s : ℝ≥0, T s ω = (((min s c : ℝ≥0)) : ℝ) := by
    intro s
    have h := hTω s
    rw [h]
    simp only [stoppedProcess, hτc, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
  let vg : ℝ≥0 → ℝ := fun s ↦ metricTrace ρ (M s ω) (D.hessian (f.comp φ) (M s ω))
  let vb : ℝ≥0 → ℝ := fun s ↦ metricTrace ρ (M s ω) (b (M s ω))
  have hVg : pathIntegral vg (fun s ↦ T s ω) t = ∫ s in Set.Ioc 0 t, vg s ∂lebesgueNNReal := by
    rw [show (fun s ↦ T s ω) = fun s ↦ (fun r : ℝ≥0 ↦ (r : ℝ)) (min s c) from
      funext fun s ↦ hTpath s]
    rw [pathIntegral_stop (x := fun r : ℝ≥0 ↦ (r : ℝ))
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous vg c t]
    rw [min_eq_left htc]
    exact Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq vg t
  have hVb : pathIntegral vb (fun s ↦ T s ω) t = ∫ s in Set.Ioc 0 t, vb s ∂lebesgueNNReal := by
    rw [show (fun s ↦ T s ω) = fun s ↦ (fun r : ℝ≥0 ↦ (r : ℝ)) (min s c) from
      funext fun s ↦ hTpath s]
    rw [pathIntegral_stop (x := fun r : ℝ≥0 ↦ (r : ℝ))
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous vb c t]
    rw [min_eq_left htc]
    exact Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq vb t
  have hComp_eq : (∫ s in Set.Ioc 0 t, vg s ∂lebesgueNNReal) =
      ∫ s in Set.Ioc 0 t, vb s ∂lebesgueNNReal := by
    have h := hCompω t
    simp only [finiteVariationIntegral] at h
    rw [← hVg, ← hVb]
    exact h
  have hcont_vg : Continuous vg :=
    (TraceTensor.smooth ρ (D.hessian (f.comp φ))).continuous.comp hMcontω
  have hcont_vb : Continuous vb :=
    (TraceTensor.smooth ρ b).continuous.comp hMcontω
  have hIvg : IntegrableOn vg (Set.Ioc 0 t) lebesgueNNReal :=
    (hcont_vg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hIvb : IntegrableOn vb (Set.Ioc 0 t) lebesgueNNReal :=
    (hcont_vb.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [integral_sub hIvg hIvb, hComp_eq, sub_self]

private lemma metricLaplacian_eq_of_martingale_before
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S']
    (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (D' : HessianConnection I' S')
    (φ : C^∞⟮I, S; I', S'⟯)
    (h : ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), (∀ᵐ ω ∂P, 0 < ζ ω) →
        IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B →
          IsConnectionMartingaleBefore D' 𝓕 P ζ fun t ω ↦ φ (B t ω))
    (f : C^∞⟮I', S'; ℝ⟯) (x : S) :
    metricLaplacian ρ D (f.comp φ) x =
      metricTrace ρ x (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hpos
  · have hL : metricLaplacian ρ D (f.comp φ) x = 0 := by
      rw [metricLaplacian]
      exact metricTrace_eq_zero_of_finrank_zero ρ hzero x _
    have hR : metricTrace ρ x (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x) = 0 :=
      metricTrace_eq_zero_of_finrank_zero ρ hzero x _
    rw [hL, hR]
  let hmeas : MeasurableSpace S := borel S
  have hborel : BorelSpace S := ⟨rfl⟩
  obtain ⟨Ω, m, P, 𝓕, ζ, B, hPprob, hrc, h𝓕, hζpos, hB, -, hP0⟩ :=
    BrownianExistence.exists_before.{w} (ρ := ρ) (D := D) (ν := Measure.dirac x)
  let harmonicTransportP : IsProbabilityMeasure P := hPprob
  let harmonicTransportRightContinuous : 𝓕.IsRightContinuous := hrc
  have hφBefore : IsConnectionMartingaleBefore D' 𝓕 P ζ fun t ω ↦ φ (B t ω) :=
    h Ω m P 𝓕 h𝓕 ζ B hζpos hB
  rcases hB with ⟨σ, hσ, hBσ⟩
  have hImg : ∀ k, IsConnectionMartingale D' 𝓕 P
      (fun t ω ↦ φ (stoppedProcess B (σ k) t ω)) := by
    intro k
    have hk := (BeforeCriterion.changeStops h𝓕 hσ).1 hφBefore k
    simpa only [stoppedProcess_comp] using hk
  let g : C^∞⟮I, S; ℝ⟯ := f.comp φ
  obtain ⟨_, b, hb⟩ := exists_smoothForm_eq_pullback (I := I) (S := S) (I' := I') (S' := S') φ
    (0 : SmoothOneForm I' S') (D'.hessian f)
  have hAllInt : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ (c : ℝ≥0),
      σ k ω = (c : WithTop ℝ≥0) → ∀ t : ℝ≥0, t ≤ c →
      ∫ s in Set.Ioc 0 t,
        (metricTrace ρ (stoppedProcess B (σ k) s ω)
            (D.hessian (g) (stoppedProcess B (σ k) s ω)) -
          metricTrace ρ (stoppedProcess B (σ k) s ω)
            (b (stoppedProcess B (σ k) s ω))) ∂lebesgueNNReal = 0 := by
    refine ae_all_iff.2 fun k ↦ ?_
    let Mk : ℝ≥0 → Ω → S := stoppedProcess B (σ k)
    have hMk : IsIsotropicMartingale ρ D 𝓕 P Mk := (hBσ k).1
    have hMkCov : IsManifoldCovariation I 𝓕 P Mk ρ.inner
        (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) (σ k)) := (hBσ k).2
    obtain ⟨T, hT⟩ := (isIsotropicMartingale_iff_exists_isTraceClock h𝓕 ρ hMk.isConnectionMartingale).1 hMk
    have hComp := source_image_compensation_indistinguishable h𝓕 (D := D) (D' := D') (φ := φ)
      f b (fun y ↦ (hb y).1) hMk (hImg k) hT
    have hTstop := traceClock_indistinguishable_stopped_id h𝓕 hMk hT hpos hMkCov
    have hMcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Mk t ω :=
      hMk.isConnectionMartingale.isManifoldSemimartingale.continuous
    simpa only [Mk, g] using
      ae_trace_integral_zero (𝓕 := 𝓕) (ρ := ρ) (D := D) (φ := φ)
        f b hMcont hTstop hComp
  have hstart : ∀ᵐ ω ∂P, B 0 ω = x := by
    have hadapt0 : Adapted 𝓕 (stoppedProcess B (σ 0)) :=
      IsManifoldSemimartingale_adapted
        ((hBσ 0).1).isConnectionMartingale.isManifoldSemimartingale
    have hmeas0 : Measurable (B 0) := by
      have h0 : Measurable (stoppedProcess B (σ 0) 0) :=
        (hadapt0 0).mono (𝓕.le 0) le_rfl
      have hzero : (stoppedProcess B (σ 0) 0 : Ω → S) = B 0 :=
        funext fun ω ↦ stoppedProcess_zero_time B (σ 0) ω
      simpa only [hzero] using h0
    exact EuclideanLaws.ae_eq_of_map_eq_dirac hmeas0 hP0
  have hContStops : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Continuous fun t ↦ stoppedProcess B (σ k) t ω := by
    refine ae_all_iff.2 fun k ↦ ?_
    exact ((hBσ k).1).isConnectionMartingale.isManifoldSemimartingale.continuous
  have hEvents : ∀ᵐ ω ∂P,
      (∀ k : ℕ, ∀ (c : ℝ≥0), σ k ω = (c : WithTop ℝ≥0) → ∀ t : ℝ≥0, t ≤ c →
        ∫ s in Set.Ioc 0 t,
          (metricTrace ρ (stoppedProcess B (σ k) s ω)
              (D.hessian g (stoppedProcess B (σ k) s ω)) -
            metricTrace ρ (stoppedProcess B (σ k) s ω)
              (b (stoppedProcess B (σ k) s ω))) ∂lebesgueNNReal = 0) ∧
        B 0 ω = x ∧
        (∀ k : ℕ, Continuous fun t ↦ stoppedProcess B (σ k) t ω) ∧
        0 < ζ ω ∧
        Tendsto (fun n ↦ σ n ω) atTop (𝓝 (ζ ω)) ∧
        (0 < ζ ω → ∀ n, σ n ω < ζ ω) :=
    hAllInt.and (hstart.and (hContStops.and (hζpos.and (hσ.tendsto.and hσ.lt))))
  have hGoal : ∀ᵐ ω ∂P, metricLaplacian ρ D (f.comp φ) x =
      metricTrace ρ x (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x) := by
    filter_upwards [hEvents] with ω h
    rcases h with ⟨hIntω, hstartω, hContω, hζposω, hTendω, hLtω⟩
    have hev : ∀ᶠ n : ℕ in atTop, (0 : WithTop ℝ≥0) < σ n ω :=
      hTendω.eventually (isOpen_Ioi.mem_nhds hζposω)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hσpos : (0 : WithTop ℝ≥0) < σ N ω := hN N le_rfl
    have hσlt : σ N ω < ζ ω := hLtω hζposω N
    have hne_top : σ N ω ≠ ⊤ := (lt_of_lt_of_le hσlt le_top).ne
    let c : ℝ≥0 := (σ N ω).untopA
    have hcoe : σ N ω = (c : WithTop ℝ≥0) := by
      rw [show c = (σ N ω).untopA from rfl, WithTop.untopA_eq_untop hne_top, WithTop.coe_untop]
    have hcpos : 0 < c := by
      have : (0 : WithTop ℝ≥0) < (c : WithTop ℝ≥0) := by simpa [hcoe] using hσpos
      exact WithTop.coe_lt_coe.mp this
    let δ : S → ℝ := fun y ↦
      metricTrace ρ y (D.hessian g y) - metricTrace ρ y (b y)
    have hδcont : Continuous δ := by
      have h1 : Continuous fun y : S ↦ metricTrace ρ y (D.hessian g y) :=
        (TraceTensor.smooth ρ (D.hessian g)).continuous
      have h2 : Continuous fun y : S ↦ metricTrace ρ y (b y) :=
        (TraceTensor.smooth ρ b).continuous
      exact h1.sub h2
    have hpathcont : ContinuousOn (fun s : ℝ≥0 ↦ δ (stoppedProcess B (σ N) s ω))
        (Set.Icc 0 c) :=
      (hδcont.comp (hContω N)).continuousOn
    have hintδ : ∀ t : ℝ≥0, t ≤ c →
        ∫ s in Set.Ioc 0 t, δ (stoppedProcess B (σ N) s ω) ∂lebesgueNNReal = 0 := by
      intro t ht
      have h := hIntω N c hcoe t ht
      simpa only [δ, g] using h
    have hδpath0 : δ (stoppedProcess B (σ N) 0 ω) = 0 :=
      eq_zero_of_integral_Ioc_eq_zero hcpos hpathcont hintδ
    have hδx : δ x = 0 := by
      rw [← hstartω, ← stoppedProcess_zero_time B (σ N) ω]
      exact hδpath0
    rw [metricLaplacian]
    have hδx' : metricTrace ρ x (D.hessian (f.comp φ) x) -
        metricTrace ρ x (b x) = 0 := by
      simpa only [δ, g] using hδx
    rw [← (hb x).1]
    linarith
  exact eventually_const.mp hGoal

/-- [kallenberg2021], Theorem 35.24, with the Brownian motions in (ii) allowed a positive lifetime:
harmonicity of `φ`, the martingale property of `φ(B)` before the lifetime, and the martingale
property of `φ(M)` for every isotropic martingale `M` are equivalent. -/
theorem isHarmonicMap_tfae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
    [SecondCountableTopology S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] [T2Space S']
    [SecondCountableTopology S'] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) :
    [IsHarmonicMap ρ D D' φ,
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), (∀ᵐ ω ∂P, 0 < ζ ω) → IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B →
          IsConnectionMartingaleBefore D' 𝓕 P ζ fun t ω ↦ φ (B t ω),
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ M : ℝ≥0 → Ω → S, IsIsotropicMartingale ρ D 𝓕 P M → IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω)].TFAE := by
  tfae_have 1 → 3 := fun hφ Ω m P _ 𝓕 _ h𝓕 M hM ↦
    harmonicMap_isConnectionMartingale_comp h𝓕 (D := D) (D' := D') (φ := φ) hφ (M := M) hM
  tfae_have 3 → 2 := fun h3 Ω m P _ 𝓕 _ h𝓕 ζ B hζpos hB ↦
    harmonicMap_iff_martingale_before (Ω := Ω) (m := m) (P := P) (𝓕 := 𝓕)
      (ρ := ρ) (D := D) (D' := D') (φ := φ) (h := h3) h𝓕 (ζ := ζ) (B := B) hB
  tfae_have 2 → 1 := fun h2 f x ↦
    metricLaplacian_eq_of_martingale_before ρ D D' φ h2 f x
  tfae_finish

end Kallenberg.Internal.StochasticGeometry
