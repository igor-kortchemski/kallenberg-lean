/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeConstruction
-- opened for the private lemma `isFiltrationBrownianReal_ite`
import all Kallenberg.Internal.BrownianCalculus.BrownianBridgeConstruction
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticGeometry.AngleEquation
import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
public import Kallenberg.Internal.StochasticGeometry.CircleBend
public import Kallenberg.Internal.StochasticGeometry.CircleFrame
public import Kallenberg.Internal.StochasticGeometry.CircleSolution
public import Kallenberg.Internal.StochasticGeometry.CorrectedDrift
public import Kallenberg.Internal.StochasticGeometry.FlatIsotropy
-- opened for the private lemmas `exists_smooth_coefficients_euclidean` and `euclideanSingleTangent_eq`
import all Kallenberg.Internal.StochasticGeometry.FlatIsotropy
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Anisotropic Brownian projection onto the circle

For a real Brownian motion `W`, the process `(W, 0)` is a continuous local martingale of the plane.
The projection driven by this process and started at `e^{iπ/4}` has drift `½ sin θ cos θ ∂_θ`, which
is nonzero at its starting point. The projection is therefore not a martingale for the induced
connection. See `Kallenberg.StochasticGeometry.ProjectedCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace AnisotropicCircle

/-- The complex plane has dimension `1 + 1` over `ℝ`, the form used by Mathlib for the unit circle
as a sphere. -/
local instance anisotropicCircleFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-! ### Time integrals of continuous functions -/

/-- The time integrals of a continuous function that is positive at time `0` are not all `0`. -/
private lemma not_forall_integral_eq_zero {g : ℝ≥0 → ℝ} (hg : Continuous g) (h0 : 0 < g 0) :
    ¬ ∀ t : ℝ≥0, ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal = 0 := by
  intro h
  have hae : g =ᵐ[lebesgueNNReal] fun _ ↦ 0 :=
    PrimitiveTests.unique (Kallenberg.Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal hg)
      (Kallenberg.Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal continuous_const) fun t ↦ by
        rw [h t, integral_zero]
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually (lt_mem_nhds h0))
  let t : ℝ≥0 := ⟨ρ / 2, by positivity⟩
  have ht : 0 < t := NNReal.coe_pos.1 (half_pos hρ)
  have hnull : lebesgueNNReal (Set.Ioc 0 t) = 0 := by
    refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.1 hae)
    have hst : (s : ℝ) ≤ ρ / 2 := NNReal.coe_le_coe.2 hs.2
    refine (hρs ?_).ne'
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    linarith
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero, ENNReal.coe_eq_zero] at hnull
  exact ht.ne' hnull

/-! ### The Brownian motion -/

/-- There is a filtered probability space, with a right-continuous and complete filtration, that
carries a real Brownian motion whose paths are all continuous and start at `0`. -/
private lemma exists_brownian :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianReal 𝓕 P W ∧ ∀ ω, (Continuous fun t ↦ W t ω) ∧ W 0 ω = 0 := by
  let _ : (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)).IsRightContinuous := ⟨le_top⟩
  obtain ⟨Ω, m, P, 𝓕, π, B, hP, hext, hB, -⟩ :=
    Kallenberg.exists_isStandardExtensionBy_brownian (P := Measure.dirac ()) (𝓕 := ⊤) 1
  have h𝓕 := hext.isCompleteFor
  have hb := Kallenberg.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced.1 hB 0
  let N : Set Ω := {ω | ¬ ((Continuous fun t ↦ B t ω 0) ∧ B 0 ω 0 = 0)}
  have hN : P N = 0 := ae_iff.1 (hb.isBrownianReal.cont.and hb.isBrownianReal.eval_zero_ae_eq_zero)
  classical
  refine ⟨Ω, m, P, 𝓕, fun t ω ↦ if ω ∈ N then 0 else B t ω 0, hP, hext.isRightContinuous, h𝓕, ?_, fun ω ↦ ?_⟩
  · convert Internal.BrownianCalculus.isFiltrationBrownianReal_ite h𝓕 hb hN
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact ⟨continuous_const, trivial⟩
    · simp only [hω, ite_false]
      exact not_not.1 hω

/-! ### The process `(W, 0)` of the plane -/

section Driver

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- The covariations of the coordinates of `(W, 0)`: `t` for the first coordinate with itself, `0`
otherwise. -/
private def bracket (Ω : Type*) (i j : Fin 2) : ℝ≥0 → Ω → ℝ := if i = 0 ∧ j = 0 then fun t _ ↦ (t : ℝ) else fun _ _ ↦ 0

/-- The coordinates of `(W, 0)` are continuous local martingales. -/
private lemma coord_martingale {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) : ∀ i : Fin 2,
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) i :=
  Fin.forall_fin_two.2 ⟨(Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements).1,
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ 0) measurable_const).1⟩

/-- The covariations of the coordinates of `(W, 0)`. -/
private lemma coord_bracket {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) (i j : Fin 2) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) i)
      (fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) j) (bracket Ω i j) := by
  obtain ⟨hM, hC⟩ := Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements
  obtain ⟨-, h00, h0⟩ := Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ 0) measurable_const
  refine ⟨_, _, _, _, Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (coord_martingale hW i),
    Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (coord_martingale hW j), ?_⟩
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simpa [bracket] using hC
  · simpa [bracket] using Internal.StochasticCalculus.isCovariation_comm.1 (h0 W hM)
  · simpa [bracket] using h0 W hM
  · simpa [bracket] using h00

variable [𝓕.IsRightContinuous]

/-- The process `(W, 0)` is a continuous local martingale. -/
private lemma driver_martingale (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) :=
  (Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).2 (coord_martingale hW)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A local drift `0` means that the process is a martingale for the connection, and conversely. -/
private lemma isLocalDrift_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} :
    IsLocalDrift D 𝓕 P X (fun _ _ ↦ 0) ↔ IsConnectionMartingale D 𝓕 P X := by
  constructor
  · intro h
    refine ⟨h.isManifoldSemimartingale, fun f ↦ ?_⟩
    obtain ⟨V, hV, hM⟩ := h.exists_covariation f
    exact ⟨V, hV, by simpa only [map_zero, integral_zero, sub_zero] using hM⟩
  · intro h
    refine ⟨h.isManifoldSemimartingale, fun f ↦ ?_, fun f ↦ .of_forall fun ω t ↦ ?_, fun f ↦ ?_⟩
    · simp only [map_zero]
      exact isStronglyProgressive_const 𝓕 (0 : ℝ)
    · simp only [map_zero, enorm_zero, lintegral_zero]
      exact ENNReal.zero_lt_top
    · obtain ⟨V, hV, hM⟩ := h.exists_covariation f
      exact ⟨V, hV, by simpa only [map_zero, integral_zero, sub_zero] using hM⟩

/-- The process `(W, 0)` has the constant diffusion rate `b ↦ b(e₀, e₀)`, where `e₀` is the first
unit vector, if all paths of `W` are continuous. -/
private lemma driver_rate (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) (hc : ∀ ω, Continuous fun t ↦ W t ω) :
    ∃ K, IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓕 P (fun t ω ↦ (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2))) K := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) e)
  have hX := ((isConnectionMartingale_flatConnection_euclideanSpace_iff h𝓕).2 (driver_martingale h𝓕 hW)).isManifoldSemimartingale
  -- the rate of every smooth form is a continuous adapted process
  have hb : ∀ b : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ b x e e := by
    intro b
    obtain ⟨a, ha, -⟩ := exists_smooth_coefficients_euclidean b
    have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ b x e e) = a 0 0 := by
      funext x
      rw [ha 0 0 x, euclideanSingleTangent_eq x 0]
    rw [h]
    exact (a 0 0).contMDiff.continuous
  have hp : Continuous fun r : ℝ ↦ (!₂[r, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hbc : ∀ (b : SmoothBilinearForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) (ω : Ω),
      Continuous fun t ↦ b (!₂[W t ω, 0] : EuclideanSpace ℝ (Fin 2)) e e := fun b ω ↦ ((hb b).comp hp).comp (hc ω)
  refine ⟨fun _ _ ↦ L, hX, fun t ω b b' h ↦ h e e, fun b ↦ ?_, fun b ↦ .of_forall fun ω t ↦ ?_, fun b ↦ ?_⟩
  · refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦ ?_) (hbc b)
    exact (((hb b).comp hp).measurable.comp (hW.hasIndepFutureIncrements.adapted t)).stronglyMeasurable
  · exact (Kallenberg.Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal (hbc b ω) t).2
  · have h := FlatIsotropy.isManifoldCovariation_sum h𝓕 hX b (coord_bracket hW)
    convert h using 3 with t ω
    simp only [Fin.sum_univ_two, bracket, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right, add_zero,
      Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral]
    rfl

end Driver

/-! ### The imaginary part on the circle -/

/-- The imaginary part, as a smooth function on the circle. -/
private noncomputable def imPart : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z ↦ (z : ℂ).im, Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞))⟩

/-- The derivative of the imaginary part is the imaginary part of the derivative of the inclusion.
-/
private lemma mvfderiv_imPart (x : Circle) (u : TangentSpace (𝓡 1) x) :
    mvfderiv (𝓡 1) imPart x u = (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u).im := by
  have hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.imCLM (x : ℂ) :=
    (Complex.imCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have h : (imPart : Circle → ℝ) = Complex.imCLM ∘ fun z : Circle ↦ (z : ℂ) := rfl
  rw [h, mvfderiv_comp_apply x hT hf u]
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- The differential of the imaginary part at the tangential correction for the first unit vector is
`cos² θ sin θ` at the point `e^{iθ}`. -/
private lemma imPart_correction (x : Circle) :
    mvfderiv (𝓡 1) imPart x (tangentialCorrection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1)) = (x : ℂ).re ^ 2 * (x : ℂ).im := by
  rw [mvfderiv_imPart, tangentialCorrection_circle]
  simp
  ring

/-- The projection of `(W, 0)` onto the circle, started at `e^{iπ/4}`, is not a martingale for the
induced connection. -/
private lemma not_isConnectionMartingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W)
    (hc : ∀ ω, (Continuous fun t ↦ W t ω) ∧ W 0 ω = 0) {D : HessianConnection (𝓡 1) Circle}
    (hD : D.IsInducedBy fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) :
    ¬ IsConnectionMartingale D 𝓕 P fun t ω ↦ Circle.exp (AngleEquation.angle (W t ω)) := by
  intro h
  have h1 := (IsStratonovichProjectionBefore_exists_covariation_of_isContinuousLocalMartingale h𝓕 CircleFrame.planeEmbedding hD
    (driver_martingale h𝓕 hW) (coord_bracket hW) (CircleSolution.project h𝓕 hW).isStratonovichProjectionBefore).2.1
      ((Kallenberg.isConnectionMartingaleBefore_top_iff h𝓕).2 h) imPart
  obtain ⟨ω, hω⟩ := h1.exists
  let g : ℝ≥0 → ℝ := fun t ↦ Real.cos (AngleEquation.angle (W t ω)) ^ 2 * Real.sin (AngleEquation.angle (W t ω))
  have hg : Continuous g := by
    have ha : Continuous fun t ↦ AngleEquation.angle (W t ω) := AngleEquation.smooth.continuous.comp (hc ω).1
    exact ((Real.continuous_cos.comp ha).pow 2).mul (Real.continuous_sin.comp ha)
  have hg0 : 0 < g 0 := by
    simp only [g, (hc ω).2, AngleEquation.initial, Real.cos_pi_div_four, Real.sin_pi_div_four]
    positivity
  refine not_forall_integral_eq_zero hg hg0 fun t ↦ ?_
  have h2 := hω t (WithTop.coe_lt_top t)
  simp only [Fin.sum_univ_two, bracket, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right, add_zero,
    Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral, imPart_correction, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h2
  exact h2

end AnisotropicCircle

open AnisotropicCircle in
/-- On a filtered probability space satisfying the usual conditions, a real Brownian motion `W`
gives a continuous local martingale `X = (W, 0)` in the plane. The unit-circle projection `Y` driven
by `X`, with `Y_0 = e^{iπ/4}` almost surely, is defined for all times and is not a martingale for
the induced connection. The drift rate of `X` is `0`, and `X` has diffusion rates. The angle of `Y`
has drift rate `½ sin θ cos θ`, and `0` is not a local drift of `Y`. This gives a counterexample for
[kallenberg2021], Lemma 35.3 (ii) and Corollary 35.17 (ii), for the reading in which the tangential
projection of the ambient drift gives the entire drift. -/
theorem exists_isMaximalProjection_and_not_isConnectionMartingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (Y : ℝ≥0 → Ω → Circle)
      (D : HessianConnection (𝓡 1) Circle), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsContinuousLocalMartingale 𝓕 P X ∧
        IsBrownianReal (fun t ω ↦ X t ω 0) P ∧ (∀ t ω, X t ω 1 = 0) ∧ IsLocalDrift (flatConnection (EuclideanSpace ℝ (Fin 2))) 𝓕 P X (fun _ _ ↦ 0) ∧
          (∃ K, IsLocalDiffusionRate 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓕 P X K) ∧ D.IsInducedBy (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) ∧
            IsMaximalProjection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) 𝓕 P (fun _ ↦ ⊤) X Y ∧ (∀ᵐ ω ∂P, Y 0 ω = Circle.exp (Real.pi / 4)) ∧
              ¬ IsConnectionMartingale D 𝓕 P Y ∧ ¬ IsLocalDrift D 𝓕 P Y (fun _ _ ↦ 0) := by
  obtain ⟨Ω, m, P, 𝓕, W, hP, hrc, h𝓕, hW, hc⟩ := exists_brownian
  obtain ⟨D, hD, -⟩ := existsUnique_isInducedBy CircleFrame.planeEmbedding.isImmersion
  have hn := not_isConnectionMartingale h𝓕 hW hc hD
  have hM := driver_martingale h𝓕 hW
  refine ⟨Ω, m, P, 𝓕, fun t ω ↦ !₂[W t ω, 0], fun t ω ↦ Circle.exp (AngleEquation.angle (W t ω)), D, hP, hrc, h𝓕, hM, hW.isBrownianReal,
    fun _ _ ↦ rfl, isLocalDrift_zero_iff.2 ((isConnectionMartingale_flatConnection_euclideanSpace_iff h𝓕).2 hM), driver_rate h𝓕 hW fun ω ↦ (hc ω).1, hD, CircleSolution.project h𝓕 hW,
    .of_forall fun ω ↦ ?_, hn, fun h ↦ hn (isLocalDrift_zero_iff.1 h)⟩
  simp only [(hc ω).2, AngleEquation.initial]

end Kallenberg.Internal.StochasticGeometry
