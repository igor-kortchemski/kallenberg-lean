/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.TraceTensor
public import Kallenberg.Internal.StochasticGeometry.SmoothDiffusion
import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
import Kallenberg.Internal.StochasticGeometry.ProjectionDiffusion
import Kallenberg.Internal.StochasticGeometry.TraceBasis
import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Auxiliary results: Maximal Brownian motion in a small universe

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianGenerators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

omit [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- A smooth bilinear form agreeing with `df ⊗ df` has metric trace equal to the squared norm of the
gradient of `f`. -/
private lemma exists_tensor_square (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) :
    ∃ q : SmoothBilinearForm I S,
      (fun x ↦ q x) = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) ∧
      ∀ x, TraceTensor.tr ρ x (q x) = ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) := by
  obtain ⟨α, hα⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  obtain ⟨q, hq⟩ := Kallenberg.exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S) α α
  have hαfun : (⇑α) = fun x ↦ mvfderiv I f x := funext hα
  have hqform : (fun x ↦ q x) = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) := by
    funext x
    rw [(hq x).1, hαfun]
  refine ⟨q, hqform, fun x ↦ ?_⟩
  rw [show q x = tensorForm I (fun y ↦ mvfderiv I f y) (fun y ↦ mvfderiv I f y) x from congrFun hqform x]
  rw [TraceTensor.apply]
  exact TraceTensor.square ρ f x

/-- For smooth rates with zero drift and diffusion tensor the trace of the metric, a maximal
solution is a Brownian motion before its lifetime. -/
theorem BrownianExistence.before {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S)
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S}
    (h : IsMaximalRateSolution D (fun _ ↦ 0) (TraceTensor.tr ρ) 𝓕 P ζ X) :
    IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ X := by
  have hconnBefore : IsConnectionMartingaleBefore D 𝓕 P ζ X := by
    rcases h.isLocalDriftBefore with ⟨σ, hσ, hσd⟩
    refine ⟨σ, hσ, fun n ↦ ⟨(hσd n).1, fun f ↦ ?_⟩⟩
    rcases (hσd n).2 f with ⟨-, -, V, hV, hM⟩
    refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM (.of_forall fun ω t => ?_)⟩
    beta_reduce
    have hfun : ∀ s : ℝ≥0,
        (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω then
          mvfderiv I f (X s ω) ((fun _ _ => 0) s ω) else 0) = 0 := by
      intro s
      by_cases hc : (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω
      · rw [ite_eq_left hc]
        simp
      · rw [ite_eq_right hc]
    simp only [hfun, integral_zero, sub_zero]
  rcases h.isLocalDiffusionRateBefore with ⟨-, τ, hτ, hτd⟩
  have hconnStops : ∀ k, IsConnectionMartingale D 𝓕 P (stoppedProcess X (τ k)) :=
    fun k ↦ (BeforeCriterion.changeStops h𝓕 hτ).1 hconnBefore k
  have hiso : ∀ k, IsIsotropicMartingale ρ D 𝓕 P (stoppedProcess X (τ k)) := by
    intro k
    refine ⟨hconnStops k, fun f g hfg ↦ ?_⟩
    let Xk : ℝ≥0 → Ω → S := stoppedProcess X (τ k)
    have hXk : IsManifoldSemimartingale I 𝓕 P Xk := (hconnStops k).isManifoldSemimartingale
    obtain ⟨qf, hqf, hqftr⟩ := exists_tensor_square ρ f
    obtain ⟨qg, hqg, hqgtr⟩ := exists_tensor_square ρ g
    let Vf : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t,
      (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
        TraceTensor.tr ρ (X s ω) (qf (X s ω)) else 0) ∂lebesgueNNReal
    let Vg : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t,
      (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
        TraceTensor.tr ρ (X s ω) (qg (X s ω)) else 0) ∂lebesgueNNReal
    have hVf : IsManifoldCovariation I 𝓕 P Xk (fun x ↦ qf x) Vf := (hτd k qf).2.2
    have hVg : IsManifoldCovariation I 𝓕 P Xk (fun x ↦ qg x) Vg := (hτd k qg).2.2
    have hVind : Indistinguishable P Vf Vg := by
      filter_upwards with ω t
      simp only [Vf, Vg]
      congr 1
      funext s
      by_cases hc : (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω
      · rw [ite_eq_left hc, ite_eq_left hc, hqftr (X s ω), hqgtr (X s ω), hfg (X s ω)]
      · rw [ite_eq_right hc, ite_eq_right hc]
    have hVf_tf : IsManifoldCovariation I 𝓕 P Xk
        (tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x)) Vf := by
      rw [← hqf]
      exact hVf
    have hVf_g : IsManifoldCovariation I 𝓕 P Xk (fun x ↦ qg x) Vf :=
      ((exists_isManifoldCovariation_and_unique h𝓕 hXk qg).2 Vg Vf hVg).2 ⟨hVf.adapted, hVind⟩
    have hVf_tg : IsManifoldCovariation I 𝓕 P Xk
        (tensorForm I (fun x ↦ mvfderiv I g x) (fun x ↦ mvfderiv I g x)) Vf := by
      rw [← hqg]
      exact hVf_g
    exact ⟨Vf,
      (isManifoldCovariation_tensorForm_iff h𝓕 hXk f f Vf).1 hVf_tf,
      (isManifoldCovariation_tensorForm_iff h𝓕 hXk g g Vf).1 hVf_tg⟩
  have hbracket : ∀ k, IsManifoldCovariation I 𝓕 P (stoppedProcess X (τ k)) ρ.inner
      (stoppedProcess (fun t _ ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) (τ k)) := by
    intro k
    let Xk : ℝ≥0 → Ω → S := stoppedProcess X (τ k)
    let T : ℝ≥0 → Ω → ℝ := stoppedProcess (fun t _ ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) (τ k)
    let Vρ : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t,
      (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
        TraceTensor.tr ρ (X s ω) (ρ.toSmoothBilinearForm (X s ω)) else 0) ∂lebesgueNNReal
    have hVρ0 : IsManifoldCovariation I 𝓕 P Xk (fun x ↦ ρ.toSmoothBilinearForm x) Vρ :=
      (hτd k ρ.toSmoothBilinearForm).2.2
    have hVρ : IsManifoldCovariation I 𝓕 P Xk ρ.inner Vρ := by
      simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using hVρ0
    have hlt : ∀ᵐ ω ∂P, ∀ (j : ℕ) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ j ω →
        (s : WithTop ℝ≥0) < ζ ω :=
      ProjectionDiffusion.lt_of_le hτ
    have hmask_eq : Indistinguishable P T Vρ := by
      filter_upwards [hlt] with ω hltω t
      have hintegrand : ∀ s : ℝ≥0,
          (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
            TraceTensor.tr ρ (X s ω) (ρ.toSmoothBilinearForm (X s ω)) else 0) =
          (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
            (Module.finrank ℝ E : ℝ) else 0) := by
        intro s
        by_cases hc : (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω
        · rw [ite_eq_left hc, ite_eq_left hc, TraceTensor.apply]
          simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using metricTrace_inner ρ (X s ω)
        · rw [ite_eq_right hc, ite_eq_right hc]
      have hV : Vρ t ω = ∫ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ τ k ω then
            (Module.finrank ℝ E : ℝ) else 0) ∂lebesgueNNReal := by
        simp only [Vρ]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hintegrand s
      have hmask := ProjectionDiffusion.setIntegral_mask (fun _ : ℝ≥0 ↦ (Module.finrank ℝ E : ℝ)) t
        (c := τ k ω) (z := ζ ω) (fun s hs hsle ↦ hltω k s hs hsle)
      have hV' : Vρ t ω =
          ∫ s in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ k ω)).untopA,
            (Module.finrank ℝ E : ℝ) ∂lebesgueNNReal := hV.trans hmask.symm
      have hvol : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) (min (t : WithTop ℝ≥0) (τ k ω)).untopA) =
          ((min (t : WithTop ℝ≥0) (τ k ω)).untopA : ℝ≥0∞) := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      have hint : (∫ s in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ k ω)).untopA,
            (Module.finrank ℝ E : ℝ) ∂lebesgueNNReal) =
          (Module.finrank ℝ E : ℝ) * (((min (t : WithTop ℝ≥0) (τ k ω)).untopA : ℝ≥0) : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
        simp [mul_comm]
      have hTval : T t ω = (Module.finrank ℝ E : ℝ) * (((min (t : WithTop ℝ≥0) (τ k ω)).untopA : ℝ≥0) : ℝ) := rfl
      exact hTval.trans (hV'.trans hint).symm
    have hTstrong : StronglyAdapted 𝓕 T := by
      have hbase : StronglyAdapted 𝓕 (fun t : ℝ≥0 ↦ fun _ : Ω ↦
          (Module.finrank ℝ E : ℝ) * (t : ℝ)) :=
        stronglyAdapted_const' 𝓕 (fun t : ℝ≥0 ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ))
      exact stronglyAdapted_stoppedProcess_of_rc h𝓕 hbase
        (Filter.Eventually.of_forall fun _ ↦ (continuous_const.mul continuous_subtype_val).isRightContinuous)
        (hτ.isStoppingTime k)
    have hXk : IsManifoldSemimartingale I 𝓕 P Xk := (hconnStops k).isManifoldSemimartingale
    have hcov : IsManifoldCovariation I 𝓕 P Xk ρ.inner T :=
      ((exists_isManifoldCovariation_and_unique h𝓕 hXk ρ.toSmoothBilinearForm).2 Vρ T hVρ).2
        ⟨hTstrong.adapted, hmask_eq⟩
    simpa [Xk, T] using hcov
  exact ⟨τ, hτ, fun k ↦ ⟨hiso k, hbracket k⟩⟩

/-- Brownian motions with a lifetime exist in every Riemannian manifold, for every initial law, up
to an explosion time. -/
theorem BrownianExistence.exists_before [MeasurableSpace S] [BorelSpace S] (ρ : SmoothRiemannianMetric I S)
    (D : HessianConnection I S) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ (∀ᵐ ω ∂P, 0 < ζ ω) ∧
      IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B ∧ IsManifoldExplosionTime P ζ B ∧
        P.map (B 0) = ν := by
  borelize (OnePoint S)
  obtain ⟨Ω, m, P, 𝓕, ζ, X, hP, hr, h𝓕, hX, h0⟩ :=
    SmoothDiffusion.exists_maximal.{w} D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
      (TraceTensor.tr ρ) (TraceTensor.smooth ρ)
      (fun x b hb ↦ TraceTensor.positive ρ x b hb) ν
  refine ⟨Ω, m, P, 𝓕, ζ, X, hP, hr, h𝓕, hX.pos, BrownianExistence.before h𝓕 ρ D hX, hX.isManifoldExplosionTime, h0⟩

/-- [kallenberg2021], Corollary 35.23 and Theorem 35.24 (ii): Brownian motions with a lifetime exist
in every Riemannian manifold, for every initial law, up to an explosion time. -/
theorem exists_isManifoldBrownianMotionBefore [MeasurableSpace S] [BorelSpace S]
    (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ (∀ᵐ ω ∂P, 0 < ζ ω) ∧
      IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B ∧ IsManifoldExplosionTime P ζ B ∧
        P.map (B 0) = ν := by
  exact BrownianExistence.exists_before.{0} ρ D ν

end Helpers

end Kallenberg.Internal.StochasticGeometry
