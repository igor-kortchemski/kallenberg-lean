/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra

/-! # Auxiliary results: Angular integrals and circle brackets

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProcessChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### The velocity of the exponential map of the circle -/

/-- The velocity at time `r` of the curve `s ↦ e^{is}` in the circle. -/
noncomputable def CircleVersions.velocity (r : ℝ) : TangentSpace (𝓡 1) (Circle.exp r) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp r (1 : ℝ)

/-- The chain rule along `s ↦ e^{is}`: the derivative of `g(e^{is})` at `r` is `dg` evaluated on the
velocity. -/
theorem CircleVersions.hasDerivAt_comp_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Circle → F} {r : ℝ}
    (hg : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) g (Circle.exp r)) :
    HasDerivAt (fun s : ℝ ↦ g (Circle.exp s)) (mvfderiv (𝓡 1) g (Circle.exp r) (CircleVersions.velocity r)) r := by
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp r :=
    (contMDiff_circleExp (m := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (g ∘ Circle.exp) r := (hg.comp r he).differentiableAt
  have h1 := mvfderiv_comp_apply r hg he (1 : ℝ)
  rw [mvfderiv_eq_fderiv] at h1
  have h2 : deriv (g ∘ Circle.exp) r = mvfderiv (𝓡 1) g (Circle.exp r) (CircleVersions.velocity r) := h1
  rw [← h2]
  exact hd.hasDerivAt

/-- The velocity of `s ↦ e^{is}` at `r` is `i e^{ir}`, as a complex number. -/
theorem CircleVersions.mvfderiv_coe_velocity (r : ℝ) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (Circle.exp r) (CircleVersions.velocity r) = Complex.I * (Circle.exp r : ℂ) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    haveI := finrank_real_complex_fact'
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
  have h1 := CircleVersions.hasDerivAt_comp_exp (r := r) (hc.contMDiffAt.mdifferentiableAt (by simp))
  have h2 : HasDerivAt (fun s : ℝ ↦ (Circle.exp s : ℂ)) (Complex.I * (Circle.exp r : ℂ)) r := by
    have h3 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) r := Complex.ofRealCLM.hasDerivAt.mul_const _
    have h4 := h3.cexp
    simp only [Circle.coe_exp]
    convert h4 using 1
    ring
  exact h1.unique h2

/-- The number `i e^{ir}` has norm one. -/
private lemma inner_velocity (r : ℝ) :
    inner ℝ (Complex.I * (Circle.exp r : ℂ)) (Complex.I * (Circle.exp r : ℂ)) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, Circle.norm_coe]
  norm_num

/-- A smooth function on the circle, composed with `s ↦ e^{is}`, is smooth on the line. -/
theorem CircleVersions.contDiff_comp_exp (f : C^∞⟮𝓡 1, Circle; ℝ⟯) : ContDiff ℝ ∞ fun s : ℝ ↦ f (Circle.exp s) :=
  (f.contMDiff.comp (contMDiff_circleExp (m := ∞))).contDiff

/-- The derivative of `f(e^{is})` at `r` is `df` evaluated on the velocity, for a smooth function
`f` on the circle. -/
theorem CircleVersions.deriv_comp_exp (f : C^∞⟮𝓡 1, Circle; ℝ⟯) (r : ℝ) :
    deriv (fun s : ℝ ↦ f (Circle.exp s)) r = mvfderiv (𝓡 1) f (Circle.exp r) (CircleVersions.velocity r) :=
  (CircleVersions.hasDerivAt_comp_exp (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))).deriv

/-! ### Scalar rules in one variable -/

/-- The partial derivative of a function of one variable, seen as a function on `ℝ^1`. -/
private lemma partialDeriv_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Fin 1 → ℝ) :
    partialDeriv 0 (fun y : Fin 1 → ℝ ↦ φ (y 0)) x = deriv φ (x 0) := by
  have h1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have h2 := (hφ.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x h1
  rw [partialDeriv, show (fun y : Fin 1 → ℝ ↦ φ (y 0)) = φ ∘ fun y ↦ y 0 from rfl, h2.fderiv]
  simp

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A smooth function on `ℝ`, seen on `ℝ^1`. -/
private lemma contDiff_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ φ (y 0) :=
  hφ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff

/-- A smooth function of a continuous semimartingale is a continuous semimartingale. -/
theorem CircleVersions.semimartingale_comp (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : IsContinuousSemimartingale 𝓕 P fun t ω ↦ φ (Y t ω) :=
  isContinuousSemimartingale_comp h𝓕 (X := fun t ω (_ : Fin 1) ↦ Y t ω) (fun _ ↦ hY) ((contDiff_one hφ).of_le (by simp))

/-- The covariation of a smooth function of `Y` in one variable: `[φ(Y), Z] = φ'(Y) · [Y, Z]`. -/
theorem CircleVersions.covariation_comp (h𝓕 : 𝓕.IsCompleteFor P) {Y Z C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P Y Z C)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ φ (Y t ω)) Z (finiteVariationIntegral (fun t ω ↦ deriv φ (Y t ω)) C) := by
  obtain ⟨M, A, N, B, hY, hZ, -⟩ := id hC
  have h1 := isSemimartingaleCovariation_comp h𝓕 (X := fun t ω (_ : Fin 1) ↦ Y t ω) (fun _ ↦ ⟨M, A, hY⟩)
    ((contDiff_one hφ).of_le (by simp)) ⟨N, B, hZ⟩ (C := fun _ ↦ C) fun _ ↦ hC
  simpa only [Fin.sum_univ_one, partialDeriv_one hφ] using h1

/-- The covariation of two smooth functions of `Y`: `[φ(Y), ψ(Y)] = (φ' ψ')(Y) · [Y]`, for every
version of the left side. -/
theorem CircleVersions.covariation_comp_comp (h𝓕 : 𝓕.IsCompleteFor P) {Y C D : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P Y Y C) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hD : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ φ (Y t ω)) (fun t ω ↦ ψ (Y t ω)) D) :
    Indistinguishable P D (finiteVariationIntegral (fun t ω ↦ deriv φ (Y t ω) * deriv ψ (Y t ω)) C) := by
  obtain ⟨M, A, -, -, hY', -, -⟩ := id hC
  have hY : IsContinuousSemimartingale 𝓕 P Y := ⟨M, A, hY'⟩
  have h1 := CircleVersions.covariation_comp h𝓕
    (isSemimartingaleCovariation_comm.1 (CircleVersions.covariation_comp h𝓕 hC hψ)) hφ
  have hc : ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → ∀ᵐ ω ∂P, Continuous fun t ↦ deriv χ (Y t ω) := fun {χ} hχ ↦ by
    filter_upwards [IsContinuousSemimartingale.continuous hY] with ω hω
    exact (hχ.continuous_deriv (by simp)).comp hω
  exact ((exists_isSemimartingaleCovariation_and_unique h𝓕 (CircleVersions.semimartingale_comp h𝓕 hY hφ)
    (CircleVersions.semimartingale_comp h𝓕 hY hψ)).2 _ _ hD h1).trans
      (FiniteBracket.association (StochasticEquations.IsSemimartingaleCovariation.continuous hC)
        (StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC) (hc hψ) (hc hφ))

/-- The Fisk–Stratonovich chain rule in one variable: `∫ A ∘ d(φ(Y)) = ∫ A φ'(Y) ∘ dY`. -/
theorem CircleVersions.stratonovich_comp (h𝓕 : 𝓕.IsCompleteFor P) {Y A G : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hA : IsContinuousSemimartingale 𝓕 P A) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hG : IsStratonovichIntegral 𝓕 P Y (fun t ω ↦ A t ω * deriv φ (Y t ω)) G) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ φ (Y t ω)) A G := by
  have h1 := FiniteFisk.chain h𝓕 (Y := fun t ω (_ : Fin 1) ↦ Y t ω) (fun _ ↦ hY) (contDiff_one hφ) hA (G := fun _ ↦ G)
    fun i ↦ by
      rw [Subsingleton.elim i 0]
      simpa only [partialDeriv_one hφ] using hG
  simpa only [Fin.sum_univ_one] using h1

/-- For a real continuous semimartingale `Y`, the process `e^{iY}` is a semimartingale in the
circle. -/
theorem CircleVersions.isManifoldSemimartingale_exp (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsContinuousSemimartingale 𝓕 P Y) : IsManifoldSemimartingale (𝓡 1) 𝓕 P fun t ω ↦ Circle.exp (Y t ω) := by
  refine ⟨?_, fun f ↦ CircleVersions.semimartingale_comp h𝓕 hY (CircleVersions.contDiff_comp_exp f)⟩
  filter_upwards [IsContinuousSemimartingale.continuous hY] with ω hω
  exact Circle.exp.continuous.comp hω

/-! ### The two checks on the circle -/

/-- Check of `IsManifoldCovariation` on the circle: for `X = e^{iY}` and the metric `b` of the
circle, `b[X] = [Y]`. -/
theorem isManifoldCovariation_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P Y Y C)
    {b : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ}
    (hb : ∀ x u v, b x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v)) :
    IsManifoldCovariation (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) b C := by
  obtain ⟨M, A, -, -, hY', -, -⟩ := id hC
  have hY : IsContinuousSemimartingale 𝓕 P Y := ⟨M, A, hY'⟩
  have hX := CircleVersions.isManifoldSemimartingale_exp h𝓕 hY
  have cC := StochasticEquations.IsSemimartingaleCovariation.continuous hC
  have vC := StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC
  refine ⟨hX, StochasticEquations.IsSemimartingaleCovariation.adapted hC, cC,
    StochasticEquations.IsSemimartingaleCovariation.zero_time hC, vC, fun N k a f g D hk hD ↦ ?_⟩
  have h1 : ∀ r : ℝ, k (Circle.exp r) = ∑ i, a i (Circle.exp r) *
      (deriv (fun s : ℝ ↦ f i (Circle.exp s)) r * deriv (fun s : ℝ ↦ g i (Circle.exp s)) r) := by
    intro r
    have h := hk (Circle.exp r) (CircleVersions.velocity r) (CircleVersions.velocity r)
    rw [hb, CircleVersions.mvfderiv_coe_velocity, inner_velocity, mul_one] at h
    simpa only [CircleVersions.deriv_comp_exp] using h
  have h2 := fun i ↦ CircleVersions.covariation_comp_comp h𝓕 hC (CircleVersions.contDiff_comp_exp (f i))
    (CircleVersions.contDiff_comp_exp (g i)) (hD i)
  filter_upwards [ae_all_iff.2 h2, cC, vC, IsContinuousSemimartingale.continuous hY] with ω e1 e2 e3 e4 t
  have ca : ∀ i, Continuous fun s ↦ a i (Circle.exp (Y s ω)) := fun i ↦
    (a i).contMDiff.continuous.comp (Circle.exp.continuous.comp e4)
  have cd : ∀ q : C^∞⟮𝓡 1, Circle; ℝ⟯, Continuous fun s ↦ deriv (fun s : ℝ ↦ q (Circle.exp s)) (Y s ω) := fun q ↦
    ((CircleVersions.contDiff_comp_exp q).continuous_deriv (by simp)).comp e4
  have hi : ∀ {v : ℝ≥0 → ℝ}, Continuous v → IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ C s ω) := fun hv ↦
    let _ := isLocallyFiniteMeasure_pathVariationMeasure fun s ↦ C s ω
    hv.integrableOn_Ioc
  simp only [finiteVariationIntegral, h1] at e1 ⊢
  rw [pathIntegral_finset_sum Finset.univ (v := fun i s ↦ a i (Circle.exp (Y s ω)) *
      (deriv (fun s : ℝ ↦ f i (Circle.exp s)) (Y s ω) * deriv (fun s : ℝ ↦ g i (Circle.exp s)) (Y s ω))) e3 e2.isRightContinuous
    fun i _ ↦ hi ((ca i).mul ((cd (f i)).mul (cd (g i))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun s ↦ D i s ω) = _ from funext (e1 i)]
  refine (pathIntegral_pathIntegral e3 e2.isRightContinuous ?_ ?_).symm
  · intro s
    let _ := isLocallyFiniteMeasure_pathVariationMeasure fun s ↦ C s ω
    exact ((cd (f i)).mul (cd (g i))).integrableOn_Ioc
  · exact hi ((ca i).mul ((cd (f i)).mul (cd (g i))))

/-- Check of `IsManifoldStratonovichIntegral` on the circle, for a form that is not a differential
`df`: for `X = e^{iY}`, the integral of the angular form `dθ` along `X` is `Y - Y_0`. -/
theorem isManifoldStratonovichIntegral_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    {α : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ] ℝ}
    (hα : ∀ x u, α x u = inner ℝ (Complex.I * (x : ℂ)) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u)) :
    IsManifoldStratonovichIntegral (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) α fun t ω ↦ Y t ω - Y 0 ω := by
  have hX := CircleVersions.isManifoldSemimartingale_exp h𝓕 hY
  refine ⟨hX, (FiniteFisk.semimartingales h𝓕 (FiskAlgebra.one h𝓕 hY)).2.2, .of_forall fun ω ↦ sub_self _,
    fun N k a h J hk hJ ↦ ?_⟩
  have h1 : ∀ r : ℝ, ∑ i, a i (Circle.exp r) * deriv (fun s : ℝ ↦ h i (Circle.exp s)) r = k (Circle.exp r) := by
    intro r
    have h2 := hk (Circle.exp r) (CircleVersions.velocity r)
    rw [hα, CircleVersions.mvfderiv_coe_velocity, inner_velocity, mul_one] at h2
    simpa only [CircleVersions.deriv_comp_exp] using h2.symm
  have h3 : ∀ i, IsStratonovichIntegral 𝓕 P Y
      (fun t ω ↦ a i (Circle.exp (Y t ω)) * deriv (fun s : ℝ ↦ h i (Circle.exp s)) (Y t ω)) (J i) := by
    intro i
    have hc := CircleVersions.contDiff_comp_exp (h i)
    have hc' : ContDiff ℝ ∞ (deriv fun s : ℝ ↦ h i (Circle.exp s)) := (contDiff_infty_iff_deriv.1 hc).2
    have hA := hX.isContinuousSemimartingale (a i)
    obtain ⟨G, hG⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕
      (FiniteFisk.mul h𝓕 hA (CircleVersions.semimartingale_comp h𝓕 hY hc')) hY).1
    exact FiskAlgebra.congr h𝓕 hG (Indistinguishable.refl P _) (Indistinguishable.refl P _)
      (FiniteFisk.unique h𝓕 (CircleVersions.stratonovich_comp h𝓕 hY hA hc hG) (hJ i))
  refine (FiniteFisk.centered_iff h𝓕 hY (hX.isContinuousSemimartingale k) _).2 ?_
  simpa only [h1] using FiskAlgebra.sumRight h𝓕 hY h3

end Scalar

end Kallenberg.Internal.StochasticGeometry
