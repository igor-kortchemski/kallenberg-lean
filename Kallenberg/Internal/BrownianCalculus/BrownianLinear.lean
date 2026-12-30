/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Brownian.GaussianProcesses
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Linear functionals of filtration Brownian motion

Coordinates and continuous linear functionals of filtration Brownian vectors, their Gaussian laws,
and covariation under scalar multiplication. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A coordinate of an `𝓕`-Brownian motion in `ℝ^d` is a real `𝓕`-Brownian motion. -/
lemma isFiltrationBrownianReal_coord {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) (i : Fin d) :
    IsFiltrationBrownianReal 𝓕 P fun t ω ↦ B t ω i := by
  have hp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  refine ⟨hB.isBrownianVec.isBrownianReal i, fun t ↦ hp.comp (hB.hasIndepFutureIncrements.adapted t), fun s ↦ ?_⟩
  refine indep_of_indep_of_le_left (hB.hasIndepFutureIncrements.indep s) ?_
  have hΦ : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) ↦ y t i :=
    measurable_pi_iff.2 fun t ↦ hp.comp (measurable_pi_apply t)
  have e : (fun ω (t : ℝ≥0) ↦ B (s + t) ω i - B s ω i) =
      (fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) ↦ y t i) ∘ fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hΦ.comap_le

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Scaling both arguments of a covariation. -/
theorem isCovariation_const_mul {M N V : ℝ≥0 → Ω → ℝ} (h : IsCovariation 𝓕 P M N V)
    (a b : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ a * M t ω) (fun t ω ↦ b * N t ω) (fun t ω ↦ a * b * V t ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.continuous] with ω hω
    exact continuous_const.mul hω
  · filter_upwards [h.zero] with ω hω
    rw [hω, mul_zero]
  · exact Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_const_mul h.hasLocallyFiniteVariation (a * b)
  · have hm := IsLocalMartingale.const_mul h.isLocalMartingale (a * b)
    convert hm using 1
    funext t ω
    ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous linear image of a process with independent future increments has independent future
increments. -/
theorem hasIndepFutureIncrements_brownian_linear {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : HasIndepFutureIncrements B 𝓕 P)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    HasIndepFutureIncrements (fun t ω ↦ L (B t ω)) 𝓕 P where
  adapted t := L.continuous.measurable.comp (hB.adapted t)
  indep s := by
    let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → ℝ) := fun y t ↦ L (y t)
    have hΦ : Measurable Φ :=
      measurable_pi_iff.mpr fun t ↦ L.continuous.measurable.comp (measurable_pi_apply t)
    have hcomp : (fun ω (t : ℝ≥0) ↦ L (B (s + t) ω) - L (B s ω)) =
        Φ ∘ (fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω) := by
      funext ω t
      simp [Φ, map_sub]
    have hle : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ L (B (s + t) ω) - L (B s ω)) inferInstance ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω) inferInstance := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hΦ.comap_le
    exact indep_of_indep_of_le_left (hB.indep s) hle

omit [𝓕.IsRightContinuous] in
/-- A filtration Brownian motion in `ℝ^d` is a Gaussian process. -/
theorem isGaussianProcess_of_isFiltrationBrownianVec {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) :
    IsGaussianProcess B P := by
  have hBv := Kallenberg.isBrownianVec_iff.mp hB.isBrownianVec
  refine Kallenberg.Internal.Brownian.isGaussianProcess_of_hasIndepIncrements
    (fun t ↦ (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl) ?_ hBv.2.2 hBv.1
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianVec.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
  exact PiLp.ext fun i ↦ hω i

omit [𝓕.IsRightContinuous] in
/-- A normalised sum or difference of two distinct coordinates of a filtration Brownian vector is a
filtration Brownian motion. -/
theorem isFiltrationBrownianReal_pair_linear {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B)
    (i j : Fin d) (hij : i ≠ j) (ε : ℝ) (hε : ε * ε = 1) :
    IsFiltrationBrownianReal 𝓕 P (fun t ω ↦ (B t ω i + ε * B t ω j) / Real.sqrt 2) := by
  let s : ℝ := Real.sqrt 2
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    s⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) i + ε • EuclideanSpace.proj (𝕜 := ℝ) j)
  have hL : ∀ x : EuclideanSpace ℝ (Fin d), L x = (x i + ε * x j) / s := by
    intro x
    simp [L, PiLp.proj_apply, div_eq_inv_mul]
    ring
  let C : ℝ≥0 → Ω → ℝ := fun t ω ↦ (B t ω i + ε * B t ω j) / s
  have hC_L : ∀ t ω, C t ω = L (B t ω) := fun t ω ↦ (hL (B t ω)).symm
  have hGB : IsGaussianProcess B P := isGaussianProcess_of_isFiltrationBrownianVec hB
  have hGC : IsGaussianProcess C P :=
    (hGB.comp_left (fun _ : ℝ≥0 ↦ L)).congr fun t ↦ .of_forall fun ω ↦ (hC_L t ω).symm
  have hBi : IsBrownianReal (fun t ω ↦ B t ω i) P := hB.isBrownianVec.isBrownianReal i
  have hBj : IsBrownianReal (fun t ω ↦ B t ω j) P := hB.isBrownianVec.isBrownianReal j
  have hmem_i (u : ℝ≥0) : MemLp (fun ω ↦ B u ω i) 2 P :=
    ((IsPreBrownianReal.isGaussianProcess hBi.toIsPreBrownianReal).hasGaussianLaw_eval u).memLp_two
  have hmem_j (u : ℝ≥0) : MemLp (fun ω ↦ B u ω j) 2 P :=
    ((IsPreBrownianReal.isGaussianProcess hBj.toIsPreBrownianReal).hasGaussianLaw_eval u).memLp_two
  have hmean : ∀ t, P[C t] = 0 := by
    intro t
    have hint_i : Integrable (fun ω ↦ B t ω i) P := hBi.integrable_eval t
    have hint_j : Integrable (fun ω ↦ B t ω j) P := hBj.integrable_eval t
    have hfun : C t = fun ω ↦ (B t ω i + ε * B t ω j) * s⁻¹ := by
      funext ω
      simp [C, div_eq_mul_inv]
    rw [hfun, integral_mul_const, integral_add hint_i (hint_j.const_mul ε), integral_const_mul,
      hBi.integral_eval t, hBj.integral_eval t]
    ring
  have hcov : ∀ u v, u ≤ v → cov[C u, C v; P] = u := by
    intro u v huv
    have hC_u : C u = fun ω ↦ s⁻¹ * (B u ω i + ε * B u ω j) := by
      funext ω
      simp [C, div_eq_mul_inv, mul_comm]
    have hC_v : C v = fun ω ↦ s⁻¹ * (B v ω i + ε * B v ω j) := by
      funext ω
      simp [C, div_eq_mul_inv, mul_comm]
    have h_indep_ij : (fun ω ↦ B u ω i) ⟂ᵢ[P] (fun ω ↦ B v ω j) :=
      (hB.isBrownianVec.iIndepFun.indepFun hij).comp (measurable_pi_apply u) (measurable_pi_apply v)
    have h_indep_ji : (fun ω ↦ B u ω j) ⟂ᵢ[P] (fun ω ↦ B v ω i) :=
      (hB.isBrownianVec.iIndepFun.indepFun hij.symm).comp (measurable_pi_apply u) (measurable_pi_apply v)
    have hcov_ij : cov[fun ω ↦ B u ω i, fun ω ↦ B v ω j; P] = 0 :=
      IndepFun.covariance_eq_zero h_indep_ij (hmem_i u) (hmem_j v)
    have hcov_ji : cov[fun ω ↦ B u ω j, fun ω ↦ B v ω i; P] = 0 :=
      IndepFun.covariance_eq_zero h_indep_ji (hmem_j u) (hmem_i v)
    have hcov_ii : cov[fun ω ↦ B u ω i, fun ω ↦ B v ω i; P] = (u : ℝ) := by
      rw [hBi.covariance_eval u v, min_eq_left huv]
    have hcov_jj : cov[fun ω ↦ B u ω j, fun ω ↦ B v ω j; P] = (u : ℝ) := by
      rw [hBj.covariance_eval u v, min_eq_left huv]
    have hpair_cov :
        cov[fun ω ↦ B u ω i + ε * B u ω j, fun ω ↦ B v ω i + ε * B v ω j; P] = 2 * (u : ℝ) := by
      have hX : (fun ω ↦ B u ω i + ε * B u ω j) =
          (fun ω ↦ B u ω i) + ε • (fun ω ↦ B u ω j) := by
        funext ω
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hY : (fun ω ↦ B v ω i + ε * B v ω j) =
          (fun ω ↦ B v ω i) + ε • (fun ω ↦ B v ω j) := by
        funext ω
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hX, hY]
      rw [covariance_add_left (hmem_i u) ((hmem_j u).const_smul ε)
        ((hmem_i v).add ((hmem_j v).const_smul ε))]
      rw [covariance_add_right (hmem_i u) (hmem_i v) ((hmem_j v).const_smul ε)]
      rw [covariance_add_right ((hmem_j u).const_smul ε) (hmem_i v) ((hmem_j v).const_smul ε)]
      rw [covariance_smul_left ε, covariance_smul_left ε, covariance_smul_right ε,
        covariance_smul_right ε]
      have hε' : ε * (ε * (u : ℝ)) = (u : ℝ) := by rw [← mul_assoc, hε, one_mul]
      rw [hcov_ii, hcov_ij, hcov_ji, hcov_jj, hε']
      ring
    have hcoef : s⁻¹ * (s⁻¹ * (2 * (u : ℝ))) = (u : ℝ) := by
      rw [← hs2]
      field_simp [hs_ne]
    rw [hC_u, hC_v, covariance_const_mul_left, covariance_const_mul_right, hpair_cov]
    exact hcoef
  have hcont_B : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω :=
    (Kallenberg.isBrownianVec_iff.mp hB.isBrownianVec).2.2
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := by
    filter_upwards [hcont_B] with ω hω
    have hfun : (fun t ↦ C t ω) = fun t ↦ L (B t ω) := funext fun t ↦ hC_L t ω
    rw [hfun]
    exact L.continuous.comp hω
  have hrealC : IsBrownianReal C P :=
    ⟨IsGaussianProcess.isPreBrownianReal_of_covariance hGC hmean hcov, hcont⟩
  have hfilC : HasIndepFutureIncrements C 𝓕 P := by
    have hfilL := hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements L
    refine { adapted := fun t ↦ ?_, indep := fun s ↦ ?_ }
    · have h := hfilL.adapted t
      convert h using 1
      funext ω
      exact hC_L t ω
    · have hfun : (fun ω (t : ℝ≥0) ↦ C (s + t) ω - C s ω) =
          (fun ω (t : ℝ≥0) ↦ L (B (s + t) ω) - L (B s ω)) := by
        funext ω t
        rw [hC_L (s + t) ω, hC_L s ω]
      rw [hfun]
      exact hfilL.indep s
  exact ⟨hrealC, hfilC⟩

end Kallenberg.Internal.BrownianCalculus
