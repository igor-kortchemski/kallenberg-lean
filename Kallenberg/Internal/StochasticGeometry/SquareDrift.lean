/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticGeometry.BracketAlgebra
import Kallenberg.Internal.StochasticGeometry.BracketVersions
import Kallenberg.Internal.StochasticGeometry.ChartDrift

/-! # Auxiliary results: Square identity along a process

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

private lemma partialDeriv_square_fin_one (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ z 0 * z 0) y = 2 * y 0 := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) proj0 y := proj0.hasFDerivAt
  have hmul : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0 * z 0)
      (y 0 • proj0 + y 0 • proj0) y :=
    hproj.mul hproj
  rw [partialDeriv, hmul.fderiv]
  simp [proj0, Pi.single_eq_same]
  ring

private lemma partialDeriv_partialDeriv_square_fin_one (y : Fin 1 → ℝ) :
    partialDeriv (0 : Fin 1)
      (partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ z 0 * z 0)) y = 2 := by
  have hfun : partialDeriv (0 : Fin 1) (fun z : Fin 1 → ℝ ↦ z 0 * z 0) =
      fun z : Fin 1 → ℝ ↦ 2 * z 0 := by
    funext z
    exact partialDeriv_square_fin_one z
  rw [hfun]
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) proj0 y := proj0.hasFDerivAt
  have hmul : HasFDerivAt (fun z : Fin 1 → ℝ ↦ 2 * z 0) ((2 : ℝ) • proj0) y :=
    hproj.const_mul (2 : ℝ)
  rw [partialDeriv, hmul.fderiv]
  simp [proj0, Pi.single_eq_same]

/-- [kallenberg2021], Lemma 35.4 (ii): let `D : f ↦ ∇f` be any map from the smooth functions to the
bilinear forms, and `X` a semimartingale in `S` such that `f(X) - ½ ∇f[X]` is a continuous local
martingale for every smooth `f`, as in (5). Then `∇f²[X] = 2 (f ∇f)[X] + 2 (df ⊗ df)[X]` almost
surely, at all times together, for every `f`. -/
theorem indistinguishable_covariation_hessian_mul_self {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [T2Space S] [SecondCountableTopology S]
    (h𝓕 : 𝓕.IsCompleteFor P) (D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hD : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ V, IsManifoldCovariation I 𝓕 P X (D f) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2)
    (f : C^∞⟮I, S; ℝ⟯) {V V₂ Q : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X (D f) V) (hV₂ : IsManifoldCovariation I 𝓕 P X (D (f * f)) V₂)
    (hQ : IsManifoldCovariation I 𝓕 P X (tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I f x) Q) :
    Indistinguishable P V₂ fun t ω ↦ 2 * finiteVariationIntegral (fun s ω ↦ f (X s ω)) V t ω + 2 * Q t ω := by
  classical
  obtain ⟨Vd, hVd, hMd⟩ := hD f
  obtain ⟨V2d, hV2d, hM2d⟩ := hD (f * f)
  have hV_Vd : Indistinguishable P V Vd :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D f)).2 Vd V hVd).mp hV).2
  have hV2d_V₂ : Indistinguishable P V2d V₂ :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D (f * f))).2 V₂ V2d hV₂).mp hV2d).2
  have hMd' : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2 := by
    have hsub : Indistinguishable P (fun t ω ↦ f (X t ω) - Vd t ω / 2)
        (fun t ω ↦ f (X t ω) - V t ω / 2) := by
      filter_upwards [hV_Vd.symm] with ω hω t
      rw [hω t]
    exact IsContinuousLocalMartingale.congr h𝓕 hMd hsub
  have hM2d' : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (f * f) (X t ω) - V₂ t ω / 2 := by
    have hsub : Indistinguishable P (fun t ω ↦ (f * f) (X t ω) - V2d t ω / 2)
        (fun t ω ↦ (f * f) (X t ω) - V₂ t ω / 2) := by
      filter_upwards [hV2d_V₂] with ω hω t
      rw [hω t]
    exact IsContinuousLocalMartingale.congr h𝓕 hM2d hsub
  let Y : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ ↦ f (X t ω)
  let M₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X t ω) - V t ω / 2
  let A₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω / 2
  let M₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ (f * f) (X t ω) - V₂ t ω / 2
  let A₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ V₂ t ω / 2
  have hA₁ad : Adapted 𝓕 A₁ := fun t ↦ (hV.adapted t).div_const 2
  have hM₁ad : Adapted 𝓕 M₁ := hMd'.toIsLocalMartingale.stronglyAdapted.adapted
  have hA₂ad : Adapted 𝓕 A₂ := fun t ↦ (hV₂.adapted t).div_const 2
  have hM₂ad : Adapted 𝓕 M₂ := hM2d'.toIsLocalMartingale.stronglyAdapted.adapted
  have hfXad : Adapted 𝓕 (fun t ω ↦ f (X t ω)) := by
    have hsum : Adapted 𝓕 (fun t ω ↦ M₁ t ω + A₁ t ω) := hM₁ad.add hA₁ad
    have heq : (fun t ω ↦ M₁ t ω + A₁ t ω) = fun t ω ↦ f (X t ω) := by
      funext t ω
      simp only [M₁, A₁]
      ring
    rwa [heq] at hsum
  have hf2ad : Adapted 𝓕 (fun t ω ↦ (f * f) (X t ω)) := by
    have hsum : Adapted 𝓕 (fun t ω ↦ M₂ t ω + A₂ t ω) := hM₂ad.add hA₂ad
    have heq : (fun t ω ↦ M₂ t ω + A₂ t ω) = fun t ω ↦ (f * f) (X t ω) := by
      funext t ω
      simp only [M₂, A₂]
      ring
    rwa [heq] at hsum
  have hdec₁ : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) M₁ A₁ :=
    {
    adapted := hfXad
    isContinuousLocalMartingale := hMd'
    adapted_variation := hA₁ad
    continuous_variation := by
      filter_upwards [hV.continuous] with ω hc
      exact hc.div_const 2
    zero_variation := by
      filter_upwards [hV.zero] with ω h0
      simp [A₁, h0]
    hasLocallyFiniteVariation := by
      simpa [A₁, div_eq_mul_inv, mul_comm] using
        hasLocallyFiniteVariation_const_mul (P := P) hV.hasLocallyFiniteVariation (1 / 2 : ℝ)
    indistinguishable := by
      filter_upwards with ω t
      simp only [M₁, A₁]
      ring }
  have hdec₂ : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ (f * f) (X t ω)) M₂ A₂ :=
    {
    adapted := hf2ad
    isContinuousLocalMartingale := hM2d'
    adapted_variation := hA₂ad
    continuous_variation := by
      filter_upwards [hV₂.continuous] with ω hc
      exact hc.div_const 2
    zero_variation := by
      filter_upwards [hV₂.zero] with ω h0
      simp [A₂, h0]
    hasLocallyFiniteVariation := by
      simpa [A₂, div_eq_mul_inv, mul_comm] using
        hasLocallyFiniteVariation_const_mul (P := P) hV₂.hasLocallyFiniteVariation (1 / 2 : ℝ)
    indistinguishable := by
      filter_upwards with ω t
      simp only [M₂, A₂]
      ring }
  have hQsem : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω)) Q :=
    (Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_tensorForm_iff h𝓕 hX f f Q).mp hQ
  let A : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ ↦ A₁
  let C : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ ↦ Q
  let sq : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0 * y 0
  have hsq : ContDiffOn ℝ ∞ sq Set.univ := by
    have hproj : ContDiff ℝ ∞ (fun y : Fin 1 → ℝ ↦ y 0) :=
      contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
    exact (hproj.mul hproj).contDiffOn
  have hd : ∀ i : Fin 1, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ Y t ω i)
      M₁ A₁ := by
    intro i
    fin_cases i
    simpa [Y] using hdec₁
  have hc : ∀ i j : Fin 1, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i)
      (fun t ω ↦ Y t ω j) (C i j) := by
    intro i j
    fin_cases i
    fin_cases j
    simpa [Y, C] using hQsem
  let Dfun : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (∑ i : Fin 1, finiteVariationIntegral (fun s ω ↦ partialDeriv i sq (Y s ω)) (A i) t ω) +
      1 / 2 * ∑ i : Fin 1, ∑ j : Fin 1,
        finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j sq) (Y s ω)) (C i j) t ω
  obtain ⟨L, hL⟩ := ChartDrift.drift h𝓕 (d := 1) (Y := Y) (M := fun _ ↦ M₁) (A := A) (C := C)
    hd hc isOpen_univ (ae_of_all P (fun ω t ↦ Set.mem_univ (Y t ω))) hsq
  have hproc : Indistinguishable P (fun t ω ↦ sq (Y t ω)) (fun t ω ↦ (f * f) (X t ω)) := by
    filter_upwards with ω t
    simp [sq, Y]
  have hLsq : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ (f * f) (X t ω)) L Dfun :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hL hproc
      (Indistinguishable.refl P _) (Indistinguishable.refl P _)
  have huniq : Indistinguishable P A₂ Dfun :=
    (isContinuousSemimartingaleDecomposition_unique h𝓕 hdec₂ hLsq).2
  have hDfun_eq : Indistinguishable P Dfun
      (fun t ω ↦ finiteVariationIntegral (fun s ω ↦ f (X s ω)) V t ω + Q t ω) := by
    filter_upwards [hV.hasLocallyFiniteVariation, hV.continuous, hQ.hasLocallyFiniteVariation,
      hQ.continuous, hQ.zero] with ω hVv hVc hQv hQc hQ0 t
    simp only [Dfun, A, C, Fin.sum_univ_one]
    have hpd1 : (fun s ω ↦ partialDeriv (0 : Fin 1) sq (Y s ω)) =
        fun s ω ↦ 2 * f (X s ω) := by
      funext s ω
      rw [partialDeriv_square_fin_one]
    have hpd2 : (fun s ω ↦ partialDeriv (0 : Fin 1)
        (partialDeriv (0 : Fin 1) sq) (Y s ω)) = fun _ _ ↦ (2 : ℝ) := by
      funext s ω
      exact partialDeriv_partialDeriv_square_fin_one (Y s ω)
    have hfirst : finiteVariationIntegral (fun s ω ↦ 2 * f (X s ω)) A₁ t ω =
        finiteVariationIntegral (fun s ω ↦ f (X s ω)) V t ω := by
      simp only [finiteVariationIntegral, A₁]
      have hhalf : (fun s : ℝ≥0 ↦ V s ω / 2) = fun s ↦ (1 / 2 : ℝ) * V s ω := by
        funext s
        ring
      rw [hhalf, pathIntegral_const_mul 2 (fun s ↦ f (X s ω))
        (fun s ↦ (1 / 2 : ℝ) * V s ω) t]
      rw [pathIntegral_const_mul_integrator (1 / 2 : ℝ) (fun s ↦ f (X s ω))
        hVv hVc.isRightContinuous t]
      ring
    have hsecond : finiteVariationIntegral (fun _ _ ↦ (2 : ℝ)) Q t ω = 2 * Q t ω := by
      simp only [finiteVariationIntegral]
      have hc2 : pathIntegral (fun _ : ℝ≥0 ↦ (2 : ℝ)) (fun s ↦ Q s ω) t =
          2 * pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) (fun s ↦ Q s ω) t := by
        simpa only [mul_one] using
          pathIntegral_const_mul 2 (fun _ : ℝ≥0 ↦ (1 : ℝ)) (fun s ↦ Q s ω) t
      rw [hc2, (pathIntegral_spec hQv hQc.isRightContinuous).2.1 t, hQ0]
      ring
    rw [hpd1, hpd2, hfirst, hsecond]
    ring
  filter_upwards [huniq, hDfun_eq] with ω hω hω' t
  have h1 := hω t
  have h2 := hω' t
  have hV2 : V₂ t ω = 2 * A₂ t ω := by
    simp only [A₂]
    ring
  rw [hV2, h1, h2]
  ring

end Kallenberg.Internal.StochasticGeometry
