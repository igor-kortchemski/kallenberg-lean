/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Mathlib.Analysis.Asymptotics.Defs

/-! # Auxiliary results: Smooth substitution on continuous paths

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section PathSubstitution

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private noncomputable def evalPathLinearMap (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B)) :
    C(Set.Icc (-2 : ℝ) 2, A) →ₗ[ℝ] C(Set.Icc (-2 : ℝ) 2, B) :=
  { toFun := fun h =>
      ⟨fun t => φ t (h t), φ.continuous.clm_apply h.continuous⟩
    map_add' := fun h₁ h₂ => by
      ext t
      simp
    map_smul' := fun c h => by
      ext t
      simp }

private theorem evalPathLinearMap_bound (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B))
    (h : C(Set.Icc (-2 : ℝ) 2, A)) :
    ‖evalPathLinearMap φ h‖ ≤ ‖φ‖ * ‖h‖ := by
  rw [ContinuousMap.norm_le (f := evalPathLinearMap φ h) (C := ‖φ‖ * ‖h‖) (by positivity)]
  intro t
  calc ‖evalPathLinearMap φ h t‖ = ‖φ t (h t)‖ := rfl
    _ ≤ ‖φ t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm (φ t) (h t)
    _ ≤ ‖φ‖ * ‖h‖ := by
      gcongr
      · exact ContinuousMap.norm_coe_le_norm φ t
      · exact ContinuousMap.norm_coe_le_norm h t

private noncomputable def evalPathCLM (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B)) :
    C(Set.Icc (-2 : ℝ) 2, A) →L[ℝ] C(Set.Icc (-2 : ℝ) 2, B) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(Set.Icc (-2 : ℝ) 2, A)) (F := C(Set.Icc (-2 : ℝ) 2, B))
    (σ := RingHom.id ℝ) (evalPathLinearMap φ) ‖φ‖ (evalPathLinearMap_bound φ)

private theorem evalPathCLM_apply (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B))
    (h : C(Set.Icc (-2 : ℝ) 2, A)) (t : Set.Icc (-2 : ℝ) 2) :
    evalPathCLM φ h t = φ t (h t) := rfl

private theorem evalPathCLM_norm_le (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B)) :
    ‖evalPathCLM φ‖ ≤ ‖φ‖ := by
  rw [evalPathCLM]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

private noncomputable def pathEvalLinearMap :
    C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B) →ₗ[ℝ]
      (C(Set.Icc (-2 : ℝ) 2, A) →L[ℝ] C(Set.Icc (-2 : ℝ) 2, B)) :=
  { toFun := evalPathCLM
    map_add' := fun φ₁ φ₂ => by
      ext h t
      simp [evalPathCLM_apply]
    map_smul' := fun c φ => by
      ext h t
      simp [evalPathCLM_apply] }

private noncomputable def pathEvalCLM :
    C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B) →L[ℝ]
      (C(Set.Icc (-2 : ℝ) 2, A) →L[ℝ] C(Set.Icc (-2 : ℝ) 2, B)) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B))
    (F := C(Set.Icc (-2 : ℝ) 2, A) →L[ℝ] C(Set.Icc (-2 : ℝ) 2, B))
    (σ := RingHom.id ℝ) (pathEvalLinearMap (A := A) (B := B)) 1 fun φ => by
      calc ‖pathEvalLinearMap φ‖ = ‖evalPathCLM φ‖ := rfl
        _ ≤ ‖φ‖ := evalPathCLM_norm_le φ
        _ = 1 * ‖φ‖ := by rw [one_mul]

private theorem pathEvalCLM_apply (φ : C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B))
    (h : C(Set.Icc (-2 : ℝ) 2, A)) (t : Set.Icc (-2 : ℝ) 2) :
    pathEvalCLM φ h t = φ t (h t) := by
  change pathEvalLinearMap φ h t = φ t (h t)
  exact evalPathCLM_apply φ h t

end PathSubstitution

section PathSubstitutionContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

private theorem pathSubstitution_hasFDerivAt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf_diff : Differentiable ℝ f) (hDf : Continuous (fderiv ℝ f))
    (u : C(Set.Icc (-2 : ℝ) 2, A)) :
    HasFDerivAt
      (fun u : C(Set.Icc (-2 : ℝ) 2, A) =>
        (⟨fun t => f (u t), hf_diff.continuous.comp u.continuous⟩ : C(Set.Icc (-2 : ℝ) 2, B)))
      (pathEvalCLM (A := A) (B := B)
        ⟨fun t => fderiv ℝ f (u t), hDf.comp u.continuous⟩)
      u := by
  let I := Set.Icc (-2 : ℝ) 2
  let Df : A → (A →L[ℝ] B) := fderiv ℝ f
  have hDf_cont : Continuous Df := hDf
  have hf_continuous : Continuous f := hf_diff.continuous
  let T : C(I, A) → C(I, B) := fun v => ⟨fun t => f (v t), hf_continuous.comp v.continuous⟩
  let Dfu : C(I, A →L[ℝ] B) := ⟨fun t => Df (u t), hDf_cont.comp u.continuous⟩
  change HasFDerivAt T (pathEvalCLM Dfu) u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let R : ℝ := ‖u‖ + 1
  have hcompact : IsCompact (Metric.closedBall (0 : A) R) := isCompact_closedBall (0 : A) R
  have hDf_uc : UniformContinuousOn Df (Metric.closedBall (0 : A) R) :=
    hcompact.uniformContinuousOn_of_continuous hDf_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hDf_uc
  obtain ⟨δ, hδpos, hδ⟩ := hDf_uc c hc
  let r : ℝ := min 1 δ
  have hrpos : 0 < r := lt_min zero_lt_one hδpos
  have hball : Metric.ball (0 : C(I, A)) r ∈ 𝓝 (0 : C(I, A)) :=
    Metric.ball_mem_nhds 0 hrpos
  filter_upwards [hball] with h hh
  have hh_norm_lt_r : ‖h‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hh_rδ : r ≤ δ := min_le_right _ _
  have hh_r1 : r ≤ 1 := min_le_left _ _
  have hnorm_le : ‖T (u + h) - T u - pathEvalCLM Dfu h‖ ≤ c * ‖h‖ := by
    rw [ContinuousMap.norm_le (f := T (u + h) - T u - pathEvalCLM Dfu h)
      (C := c * ‖h‖) (by positivity)]
    intro t
    have hpt : (T (u + h) - T u - pathEvalCLM Dfu h) t =
        f (u t + h t) - f (u t) - Df (u t) (h t) := by
      simp only [T, Dfu, ContinuousMap.sub_apply, ContinuousMap.add_apply]
      rw [pathEvalCLM_apply]
      rfl
    rw [hpt]
    let x : A := u t
    let y : A := u t + h t
    have hx_closed : x ∈ Metric.closedBall (0 : A) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖u t‖ ≤ ‖u‖ := ContinuousMap.norm_coe_le_norm u t
      simp only [x, R]
      linarith
    have hy_ball_r : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x = h t := by simp [x, y]
      rw [hyx]
      exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm h t) hh_norm_lt_r
    have hx_ball_r : x ∈ Metric.ball x r := Metric.mem_ball_self hrpos
    have hbound : ∀ z ∈ Metric.ball x r, ‖Df z - Df x‖ ≤ c := by
      intro z hz
      have hzx_lt : dist z x < r := by simpa [Metric.mem_ball] using hz
      have hz_closed : z ∈ Metric.closedBall (0 : A) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz_le : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
          calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        have hzx_norm : ‖z - x‖ = dist z x := by rw [dist_eq_norm]
        have hx_le : ‖x‖ ≤ ‖u‖ := ContinuousMap.norm_coe_le_norm u t
        have hdist_lt : dist z x < 1 := lt_of_lt_of_le hzx_lt hh_r1
        simp only [x, R] at hx_le ⊢
        linarith
      have hlt : dist (Df z) (Df x) < c :=
        hδ z hz_closed x hx_closed (lt_of_lt_of_le hzx_lt hh_rδ)
      have hnorm_lt : ‖Df z - Df x‖ < c := by
        simpa [dist_eq_norm] using hlt
      exact le_of_lt hnorm_lt
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (s := Metric.ball x r) (φ := Df x) (C := c)
      (fun z _ => hf_diff z) hbound (convex_ball x r) hx_ball_r hy_ball_r
    have hyx : y - x = h t := by simp [x, y]
    rw [hyx] at hmv
    calc ‖f (u t + h t) - f (u t) - Df (u t) (h t)‖
        = ‖f y - f x - Df x (h t)‖ := rfl
      _ ≤ c * ‖h t‖ := hmv
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h t) hc.le
  exact hnorm_le

private theorem pathSubstitution_contDiff_nat (m : ℕ) :
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B}
      (hf : ContDiff ℝ (m : WithTop ℕ∞) f),
      ContDiff ℝ (m : WithTop ℕ∞) (fun u : C(Set.Icc (-2 : ℝ) 2, A) =>
        (⟨fun t => f (u t), hf.continuous.comp u.continuous⟩ : C(Set.Icc (-2 : ℝ) 2, B))) := by
  induction m with
  | zero =>
      intro B _ _ f hf
      have h0 : ContDiff ℝ (0 : WithTop ℕ∞)
          (fun u : C(Set.Icc (-2 : ℝ) 2, A) =>
            (⟨fun t => f (u t), hf.continuous.comp u.continuous⟩ : C(Set.Icc (-2 : ℝ) 2, B))) := by
        rw [contDiff_zero]
        let g : C(A, B) := ⟨f, hf.continuous⟩
        have h := ContinuousMap.continuous_postcomp (X := Set.Icc (-2 : ℝ) 2) (Y := A) (Z := B) g
        refine h.congr ?_
        intro u
        ext t
        rfl
      simpa using h0
  | succ m ih =>
      intro B _ _ f hf
      have hf_succ : ContDiff ℝ (((m : ℕ∞) : WithTop ℕ∞) + 1) f := by
        simpa using hf
      rw [contDiff_succ_iff_fderiv] at hf_succ
      obtain ⟨hf_diff, -, hf_deriv⟩ := hf_succ
      have hDf : Continuous (fderiv ℝ f) := hf_deriv.continuous
      let T : C(Set.Icc (-2 : ℝ) 2, A) → C(Set.Icc (-2 : ℝ) 2, B) :=
        fun u => ⟨fun t => f (u t), hf_diff.continuous.comp u.continuous⟩
      let S : C(Set.Icc (-2 : ℝ) 2, A) → C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B) :=
        fun u => ⟨fun t => fderiv ℝ f (u t), hDf.comp u.continuous⟩
      have hS : ContDiff ℝ (m : WithTop ℕ∞) S :=
        ih (B := A →L[ℝ] B) hf_deriv
      have hfderiv_eq : fderiv ℝ T = fun u => pathEvalCLM (A := A) (B := B) (S u) := by
        funext u
        exact (pathSubstitution_hasFDerivAt hf_diff hDf u).fderiv
      apply (contDiff_succ_iff_fderiv (𝕜 := ℝ) (f := T) (n := ((m : ℕ∞) : WithTop ℕ∞))).mpr
      refine ⟨?_, ?_, ?_⟩
      · intro u
        exact (pathSubstitution_hasFDerivAt hf_diff hDf u).differentiableAt
      · intro hm
        simp at hm
      · rw [hfderiv_eq]
        exact (ContinuousLinearMap.contDiff (𝕜 := ℝ)
          (E := C(Set.Icc (-2 : ℝ) 2, A →L[ℝ] B))
          (F := C(Set.Icc (-2 : ℝ) 2, A) →L[ℝ] C(Set.Icc (-2 : ℝ) 2, B))
          (n := (m : WithTop ℕ∞)) (pathEvalCLM (A := A) (B := B))).comp hS

private theorem pathSubstitution_contDiff_infty {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : C(Set.Icc (-2 : ℝ) 2, A) =>
      (⟨fun t => f (u t), hf.continuous.comp u.continuous⟩ : C(Set.Icc (-2 : ℝ) 2, B))) := by
  rw [contDiff_iff_forall_nat_le]
  intro m hm
  exact pathSubstitution_contDiff_nat m (hf.of_le (WithTop.coe_le_coe.mpr hm))

end PathSubstitutionContDiff

/-- Smoothness of substitution on continuous paths: if `f : A → B` is `C^∞`, then
`u ↦ (t ↦ f (u t))` is `C^∞` from `C(Set.Icc (-2 : ℝ) 2, A)` to `C(Set.Icc (-2 : ℝ) 2, B)`. -/
theorem PathSubstitution.smooth {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : C(Set.Icc (-2 : ℝ) 2, A) ↦
      (⟨fun t ↦ f (u t), hf.continuous.comp u.continuous⟩ : C(Set.Icc (-2 : ℝ) 2, B))) :=
  pathSubstitution_contDiff_infty (A := A) (B := B) hf

end Kallenberg.Internal.StochasticGeometry
