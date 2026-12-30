/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.Paths
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.Internal.StochasticGeometry.BracketAssignment
-- opened for the private lemma `exists_smoothBilinearForm_eq_mvfderiv_mul`
import all Kallenberg.Internal.StochasticGeometry.BracketAssignment
-- opened for the private lemmas `partialDeriv_square_fin_one` and `partialDeriv_partialDeriv_square_fin_one`
import all Kallenberg.Internal.StochasticGeometry.SquareDrift
import Kallenberg.Internal.StochasticGeometry.BracketVersions
import Kallenberg.Internal.StochasticGeometry.ChartDrift
import Kallenberg.Internal.StochasticGeometry.FormBundles

/-! # Auxiliary results: Brackets from the product problem

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Real processes with an absolutely continuous drift -/

section Real

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The paths of a progressive process are almost surely integrable on bounded time intervals if
their lower integrals are finite. -/
private lemma ae_integrableOn {v : ℝ≥0 → Ω → ℝ} (hv : IsStronglyProgressive 𝓕 v)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖v s ω‖ₑ ∂lebesgueNNReal < ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ v s ω) (Set.Ioc 0 t) lebesgueNNReal := by
  filter_upwards [h] with ω hω t
  exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hv ω) (hω t)

/-- If `Y - ∫ v ds` is a continuous local martingale, this is the canonical decomposition of `Y`. -/
theorem RateProblem.decomposition {Y v : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y) (hv : IsStronglyProgressive 𝓕 v)
    (hi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ v s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hM : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ Y t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) :
    IsContinuousSemimartingaleDecomposition 𝓕 P Y (fun t ω ↦ Y t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal where
  adapted := hY
  isContinuousLocalMartingale := hM
  adapted_variation := fun t ↦ (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hv t).measurable
  continuous_variation := by
    filter_upwards [hi] with ω hω using continuous_integral_Ioc hω
  zero_variation := .of_forall fun ω ↦ by simp
  hasLocallyFiniteVariation := by
    filter_upwards [hi] with ω hω using locallyBoundedVariationOn_integral_Ioc hω
  indistinguishable := .of_forall fun ω t ↦ by ring

/-- If `Y` has the drift rate `v` and `Y²` has the drift rate `2 Y v + q`, then `[Y] = ∫ q ds`. -/
theorem RateProblem.covariation_self [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {Y M N v w q : ℝ≥0 → Ω → ℝ}
    (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y M fun t ω ↦ ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal)
    (hYY : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ Y t ω * Y t ω) N
      fun t ω ↦ ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal)
    (hv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ v s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hw : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ w s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ q s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (h : ∀ t ω, w t ω = 2 * Y t ω * v t ω + q t ω) :
    IsSemimartingaleCovariation 𝓕 P Y Y fun t ω ↦ ∫ s in Set.Ioc 0 t, q s ω ∂lebesgueNNReal := by
  obtain ⟨Q, hQ⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 ⟨_, _, hY⟩ ⟨_, _, hY⟩).1
  have hsq : ContDiffOn ℝ ∞ (fun y : Fin 1 → ℝ ↦ y 0 * y 0) Set.univ :=
    ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)).contDiffOn
  obtain ⟨L, hL⟩ := ChartDrift.drift h𝓕 (d := 1) (Y := fun t ω _ ↦ Y t ω) (M := fun _ ↦ M)
    (A := fun _ t ω ↦ ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) (C := fun _ _ ↦ Q)
    (fun _ ↦ hY) (fun _ _ ↦ hQ) isOpen_univ (.of_forall fun _ _ ↦ Set.mem_univ _) hsq
  have hQd := isContinuousSemimartingaleDecomposition_of_covariation hQ
  refine isSemimartingaleCovariation_congr h𝓕 hQ (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards [(isContinuousSemimartingaleDecomposition_unique h𝓕 hYY hL).2, hv, hw, hq,
    hQd.hasLocallyFiniteVariation, hQd.continuous_variation, hQd.zero_variation] with ω hu hv hw hq hQv hQc hQ0 t
  have hvY : IntegrableOn (fun s ↦ (2 * Y s ω) * v s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    refine ((hw t).sub (hq t)).congr (.of_forall fun s ↦ ?_)
    simp only [Pi.sub_apply, h s ω]
    ring
  have h1 : finiteVariationIntegral (fun s ω ↦ 2 * Y s ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) t ω =
        ∫ s in Set.Ioc 0 t, (2 * Y s ω) * v s ω ∂lebesgueNNReal := pathIntegral_density hv hvY
  have h2 : finiteVariationIntegral (fun _ _ ↦ (2 : ℝ)) Q t ω = 2 * Q t ω := by
    have h3 := pathIntegral_const_mul 2 (fun _ ↦ (1 : ℝ)) (fun s ↦ Q s ω) t
    simp only [mul_one] at h3
    rw [finiteVariationIntegral, h3, (pathIntegral_spec hQv hQc.isRightContinuous).2.1 t, hQ0, sub_zero]
  have h4 := hu t
  simp only [Fin.sum_univ_one, partialDeriv_square_fin_one, partialDeriv_partialDeriv_square_fin_one, h1, h2] at h4
  have h5 : ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal =
      (∫ s in Set.Ioc 0 t, (2 * Y s ω) * v s ω ∂lebesgueNNReal) + ∫ s in Set.Ioc 0 t, q s ω ∂lebesgueNNReal := by
    rw [← integral_add hvY (hq t)]
    exact integral_congr_ae (.of_forall fun s ↦ h s ω)
  linarith

end Real

/-! ### Tensors of differentials -/

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The generator `½ ⟨c, ∇f⟩ + df(a)` applied to a square, for a tensor `c` and a vector `a` at one
point. -/
private lemma generator_mul_self (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) (x : S) (a : TangentSpace I x)
    (c : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) {b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ u v, b u v = mvfderiv I f x u * mvfderiv I f x v) :
    1 / 2 * c (D.hessian (f * f) x) + mvfderiv I (f * f : C^∞⟮I, S; ℝ⟯) x a =
      2 * f x * (1 / 2 * c (D.hessian f x) + mvfderiv I f x a) + c b := by
  have h1 : D.hessian (f * f) x = (2 * f x) • D.hessian f x + (2 : ℝ) • b := by
    ext u v
    simp only [add_apply, smul_apply, smul_eq_mul, hb]
    exact D.hessian_mul_self f x u v
  have h2 : mvfderiv I (f * f : C^∞⟮I, S; ℝ⟯) x a = 2 * f x * mvfderiv I f x a := by
    rw [ContMDiffMap.coe_mul, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp)) (f.contMDiff.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [IsManifold I ∞ S] in
/-- Polarization of the squares `d(f ± g) ⊗ d(f ± g)` under a symmetric tensor at one point. -/
private lemma polarization (f g : C^∞⟮I, S; ℝ⟯) (x : S)
    (c : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → c b' = c b)
    {b b' p q : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ u v, b u v = mvfderiv I f x u * mvfderiv I g x v)
    (hb' : ∀ u v, b' u v = mvfderiv I g x u * mvfderiv I f x v)
    (hp : ∀ u v, p u v = mvfderiv I (f + g : C^∞⟮I, S; ℝ⟯) x u * mvfderiv I (f + g : C^∞⟮I, S; ℝ⟯) x v)
    (hq : ∀ u v, q u v = mvfderiv I (f - g : C^∞⟮I, S; ℝ⟯) x u * mvfderiv I (f - g : C^∞⟮I, S; ℝ⟯) x v) :
    (c p - c q) / 4 = c b := by
  have h1 : p - q = (2 : ℝ) • b + (2 : ℝ) • b' := by
    ext u v
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hb, hb', hp, hq, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp)),
      mvfderiv_sub (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]
    ring
  have h2 : c b' = c b := hc b b' fun u v ↦ by
    rw [hb, hb']
    ring
  rw [← map_sub, h1, map_add, map_smul, map_smul, h2, smul_eq_mul]
  ring

end Tensor

/-! ### The martingale problem and the rates -/

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- For a solution of the local martingale problem with the rates `A` and `C`,
`[f(X)] = ∫ ⟨C, df ⊗ df⟩ ds`. -/
private lemma covariation_self_of_solution (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : IsRateMartingaleProblemSolution D 𝓕 P X A C) (f : C^∞⟮I, S; ℝ⟯) {b : SmoothBilinearForm I S}
    (hb : ∀ (x : S) (u v : TangentSpace I x), b x u v = mvfderiv I f x u * mvfderiv I f x v) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω))
      fun t ω ↦ ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal := by
  have hprog : ∀ g : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕
      fun t ω ↦ 1 / 2 * C t ω (D.hessian g (X t ω)) + mvfderiv I g (X t ω) (A t ω) := fun g t ↦
    ((h.isStronglyProgressive_diffusion (D.hessian g) t).const_mul (1 / 2)).add (h.isStronglyProgressive_drift g t)
  have hint : ∀ g : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn
      (fun s ↦ 1 / 2 * C s ω (D.hessian g (X s ω)) + mvfderiv I g (X s ω) (A s ω)) (Set.Ioc 0 t) lebesgueNNReal := fun g ↦ by
    filter_upwards [ae_integrableOn (h.isStronglyProgressive_diffusion (D.hessian g)) (h.lintegral_diffusion_lt_top _),
      ae_integrableOn (h.isStronglyProgressive_drift g) (h.lintegral_drift_lt_top g)] with ω h1 h2 t
    exact ((h1 t).const_mul (1 / 2)).add (h2 t)
  have hdec := fun g : C^∞⟮I, S; ℝ⟯ ↦ RateProblem.decomposition
    (IsContinuousSemimartingale.adapted (h.isManifoldSemimartingale.isContinuousSemimartingale g)) (hprog g) (hint g)
    (h.isContinuousLocalMartingale g)
  exact RateProblem.covariation_self h𝓕 (hdec f) (hdec (f * f)) (hint f) (hint (f * f))
    (ae_integrableOn (h.isStronglyProgressive_diffusion b) (h.lintegral_diffusion_lt_top b))
    fun t ω ↦ generator_mul_self D f (X t ω) (A t ω) (C t ω) (hb (X t ω))

/-- For a solution of the local martingale problem with the rates `A` and `C`, the processes
`∫ ⟨C, b⟩ ds` are versions of `b[X]`. -/
theorem RateProblem.isManifoldCovariation (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : IsRateMartingaleProblemSolution D 𝓕 P X A C) (b : SmoothBilinearForm I S) :
    IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) fun t ω ↦ ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal := by
  have hint := fun b : SmoothBilinearForm I S ↦
    ae_integrableOn (h.isStronglyProgressive_diffusion b) (h.lintegral_diffusion_lt_top b)
  refine (isCovariationAssignment_iff h𝓕 h.isManifoldSemimartingale
    fun b t ω ↦ ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal).1 ⟨fun b ↦ ?_, fun b b' ↦ ?_, fun f g b hb ↦ ?_, fun f b b' hb ↦ ?_⟩ b
  · filter_upwards [hint b] with ω hω using locallyBoundedVariationOn_integral_Ioc hω
  · filter_upwards [hint b, hint b'] with ω h1 h2 t
    rw [← integral_add (h1 t) (h2 t)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    exact map_add (C s ω) (b (X s ω)) (b' (X s ω))
  · obtain ⟨b', hb'⟩ := BracketAssignment.exists_smoothBilinearForm_eq_mvfderiv_mul g f
    obtain ⟨p, hp⟩ := BracketAssignment.exists_smoothBilinearForm_eq_mvfderiv_mul (f + g) (f + g)
    obtain ⟨q, hq⟩ := BracketAssignment.exists_smoothBilinearForm_eq_mvfderiv_mul (f - g) (f - g)
    refine isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_polarization h𝓕
      (covariation_self_of_solution h𝓕 h (f + g) hp) (covariation_self_of_solution h𝓕 h (f - g) hq))
      (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
    filter_upwards [hint p, hint q] with ω h1 h2 t
    rw [← integral_sub (h1 t) (h2 t), ← integral_div]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    refine polarization f g (X s ω) (C s ω) (h.symm s ω) (fun u v ↦ ?_) (hb' _) (hp _) (hq _)
    rw [hb]
    simp [tensorForm]
  · have he : ∀ s ω, C s ω (b' (X s ω)) = f (X s ω) * C s ω (b (X s ω)) := fun s ω ↦ by
      rw [hb, map_smul, smul_eq_mul]
    filter_upwards [hint b, hint b'] with ω h1 h2 t
    simp only [he] at h2 ⊢
    exact (pathIntegral_density h1 (h2 t)).symm

/-- [kallenberg2021], Theorem 35.15 (iii), first formula: a semimartingale with the local drift `A`
and the local diffusion rates `C` solves the local martingale problem (10) with these rates. The
converse is also true. -/
theorem isLocalDrift_and_isLocalDiffusionRate_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} :
    (IsLocalDrift D 𝓕 P X A ∧ IsLocalDiffusionRate I 𝓕 P X C) ↔ IsRateMartingaleProblemSolution D 𝓕 P X A C := by
  constructor
  · rintro ⟨hA, hC⟩
    refine ⟨hA.isManifoldSemimartingale, hC.symm, hA.isStronglyProgressive, hC.isStronglyProgressive, hA.lintegral_lt_top,
      hC.lintegral_lt_top, fun f ↦ ?_⟩
    obtain ⟨V, hV, hM⟩ := hA.exists_covariation f
    have hu := (((exists_isManifoldCovariation_and_unique h𝓕 hA.isManifoldSemimartingale (D.hessian f)).2 _ _
      (hC.isManifoldCovariation (D.hessian f))).1 hV).2
    refine IsContinuousLocalMartingale.congr h𝓕 hM ?_
    filter_upwards [hu, ae_integrableOn (hC.isStronglyProgressive (D.hessian f)) (hC.lintegral_lt_top _),
      ae_integrableOn (hA.isStronglyProgressive f) (hA.lintegral_lt_top f)] with ω hω h1 h2 t
    rw [integral_add ((h1 t).const_mul (1 / 2)) (h2 t), integral_const_mul, hω t]
    ring
  · intro h
    have hcov := RateProblem.isManifoldCovariation h𝓕 h
    refine ⟨⟨h.isManifoldSemimartingale, h.isStronglyProgressive_drift, h.lintegral_drift_lt_top, fun f ↦
      ⟨_, hcov (D.hessian f), ?_⟩⟩, ⟨h.isManifoldSemimartingale, h.symm, h.isStronglyProgressive_diffusion,
        h.lintegral_diffusion_lt_top, hcov⟩⟩
    refine IsContinuousLocalMartingale.congr h𝓕 (h.isContinuousLocalMartingale f) ?_
    filter_upwards [ae_integrableOn (h.isStronglyProgressive_diffusion (D.hessian f)) (h.lintegral_diffusion_lt_top _),
      ae_integrableOn (h.isStronglyProgressive_drift f) (h.lintegral_drift_lt_top f)] with ω h1 h2 t
    rw [integral_add ((h1 t).const_mul (1 / 2)) (h2 t), integral_const_mul]
    ring

end Problem

end Kallenberg.Internal.StochasticGeometry
