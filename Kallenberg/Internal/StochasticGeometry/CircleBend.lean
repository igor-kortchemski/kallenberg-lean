/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.CircleFrame
public import Kallenberg.Internal.StochasticGeometry.TangentLift

/-! # Auxiliary results: Circle projection derivative

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

local instance circleBendFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- On the unit circle, the squared real and imaginary parts of a point sum to `1`. -/
private lemma norm_sq_circle (x : Circle) : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe x
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The plane vector `(re, im)` of a point of the unit circle has squared norm `1`. -/
private lemma inner_plane_self (x : Circle) :
    inner ℝ (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2))
      (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) = 1 := by
  have h : (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) =
      CircleFrame.planeIsometry x := (CircleFrame.planeIsometry_apply x).symm
  rw [h, CircleFrame.planeIsometry.inner_map_map, real_inner_self_eq_norm_sq, Circle.norm_coe]
  norm_num

/-- The orthogonal projection onto the tangent space of the circle in the plane is
`w ↦ w - ⟪r, w⟫ r`, where `r = (re, im)` is the point of the circle. -/
private lemma starProjection_circle_tangent (x : Circle) (w : EuclideanSpace ℝ (Fin 2)) :
    (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection w =
      w - inner ℝ (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) w •
        (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
  let φ : Circle → EuclideanSpace ℝ (Fin 2) := fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]
  let r : EuclideanSpace ℝ (Fin 2) := !₂[(x : ℂ).re, (x : ℂ).im]
  let K := embeddedTangentSpace (𝓡 1) φ x
  have hr_self : inner ℝ r r = 1 := inner_plane_self x
  have hrange : (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x).range = (ℝ ∙ (x : ℂ))ᗮ :=
    range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) ?_ ?_
  · let v : EuclideanSpace ℝ (Fin 2) := w - inner ℝ r w • r
    let z : ℂ := CircleFrame.planeIsometry.symm v
    have hz_orth : z ∈ (ℝ ∙ (x : ℂ))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hφ_eq : CircleFrame.planeIsometry x = r := (CircleFrame.planeIsometry_apply x).symm
      have hz_eq : CircleFrame.planeIsometry z = v := CircleFrame.planeIsometry.apply_symm_apply v
      have hinner : inner ℝ (x : ℂ) z = inner ℝ r v := by
        rw [← hφ_eq, ← hz_eq, CircleFrame.planeIsometry.inner_map_map]
      rw [hinner]
      dsimp [v]
      rw [inner_sub_right, inner_smul_right, hr_self]
      ring
    have hz_range : z ∈ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x).range := by
      rw [hrange]; exact hz_orth
    rcases hz_range with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    show mvfderiv (𝓡 1) φ x u = v
    have hvel : mvfderiv (𝓡 1) φ x u =
        CircleFrame.planeIsometry (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) :=
      CircleFrame.planeEmbedding_velocity x u
    have hu' : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u = z := hu
    rw [hvel, hu']
    exact CircleFrame.planeIsometry.apply_symm_apply v
  · intro y hy
    have hy_inner : inner ℝ r y = 0 := by
      rcases hy with ⟨u, rfl⟩
      change inner ℝ r (mvfderiv (𝓡 1) φ x u) = 0
      have hvel : mvfderiv (𝓡 1) φ x u =
          CircleFrame.planeIsometry (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) :=
        CircleFrame.planeEmbedding_velocity x u
      rw [hvel]
      have hr_eq : r = CircleFrame.planeIsometry x := (CircleFrame.planeIsometry_apply x).symm
      have hinner : inner ℝ r (CircleFrame.planeIsometry (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u)) =
          inner ℝ (x : ℂ) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) := by
        rw [hr_eq, CircleFrame.planeIsometry.inner_map_map]
      rw [hinner]
      have hmem : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u ∈ (ℝ ∙ (x : ℂ))ᗮ := by
        rw [← hrange]
        exact ⟨u, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hmem
    have hv : w - (w - inner ℝ r w • r) = inner ℝ r w • r := by abel
    rw [hv, inner_smul_left, hy_inner, mul_zero]

/-- The orthogonal projection onto the tangent space of the circle maps the first unit vector
`e₀` to `e₀ - re • (re, im)`. -/
private lemma starProjection_circle_single_zero (x : Circle) :
    (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 - (x : ℂ).re •
        (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
  rw [starProjection_circle_tangent, EuclideanSpace.inner_single_right]
  simp

/-- The orthogonal projection onto the tangent space of the circle maps the first unit vector
`e₀` to `-im • (-im, re)`. -/
private lemma starProjection_circle_single_zero_eq (x : Circle) :
    (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (EuclideanSpace.single 0 1) =
      (-(x : ℂ).im : ℝ) • (!₂[-(x : ℂ).im, (x : ℂ).re] : EuclideanSpace ℝ (Fin 2)) := by
  rw [starProjection_circle_single_zero]
  have hnorm := norm_sq_circle x
  ext i
  fin_cases i <;> simp <;> nlinarith

/-- The plane isometry sends `i x` to the unit tangent vector `(-im, re)` at `x`. -/
private lemma planeIsometry_I_mul (x : Circle) :
    CircleFrame.planeIsometry (Complex.I * (x : ℂ)) =
      (!₂[-(x : ℂ).im, (x : ℂ).re] : EuclideanSpace ℝ (Fin 2)) := by
  rw [CircleFrame.planeIsometry_apply]
  have hre : (Complex.I * (x : ℂ)).re = -(x : ℂ).im := by
    rw [mul_comm, Complex.mul_I_re]
  have him : (Complex.I * (x : ℂ)).im = (x : ℂ).re := by
    rw [mul_comm, Complex.mul_I_im]
  simp [hre, him]

/-- The orthogonal projection onto the tangent space of the circle kills the radial vector
`(re, im)`. -/
private lemma starProjection_circle_plane (x : Circle) :
    (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [starProjection_circle_tangent]
  have hr_self := inner_plane_self x
  rw [hr_self, one_smul, sub_self]

/-- The derivative of `y ↦ e₀ - re(y) • (re(y), im(y))` at `x` in the direction `u`. -/
private lemma mvfderiv_projection_e0 (x : Circle) (u : TangentSpace (𝓡 1) x) :
    mvfderiv (𝓡 1) (fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
      (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2))) x u =
    -(((x : ℂ).re : ℝ) • mvfderiv (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x u) -
      (mvfderiv (𝓡 1) (fun y : Circle ↦ (y : ℂ).re) x u) •
        (!₂[(x : ℂ).re, (x : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
  let φ : Circle → EuclideanSpace ℝ (Fin 2) := fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]
  let a : Circle → ℝ := fun y ↦ (y : ℂ).re
  have hφ_diff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x := by
    have h : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ :=
      CircleFrame.planeEmbedding.contMDiff
    exact h.mdifferentiableAt (by simp)
  have ha_diff : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) a x := by
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun y : Circle ↦ (y : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
    have hre : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Complex.reCLM :=
      Complex.reCLM.contDiff.contMDiff
    exact (hre.comp hcoe).mdifferentiableAt (by simp)
  have hEq : (fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
      (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2))) =
      (fun _ : Circle ↦ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) - (a • φ) := rfl
  rw [hEq, mvfderiv_sub mdifferentiableAt_const (ha_diff.smul hφ_diff)]
  rw [sub_apply, mvfderiv_const, zero_apply, zero_sub]
  rw [mvfderiv_smul ha_diff hφ_diff]
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [neg_add]
  rfl

/-- After applying the tangential projection, the derivative of `y ↦ P_y e₀` in the direction
`u` is `-re` times the tangential projection of `dφ_x u`. -/
private lemma starProjection_circle_projection_e0_deriv (x : Circle) (u : TangentSpace (𝓡 1) x) :
    (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (mvfderiv (𝓡 1) (fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
          (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2))) x u) =
      -((x : ℂ).re : ℝ) • (embeddedTangentSpace (𝓡 1)
        (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (mvfderiv (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x u) := by
  rw [mvfderiv_projection_e0 x u]
  simp only [map_sub, map_neg, map_smul, starProjection_circle_plane, smul_zero, sub_zero, neg_smul]

/-- The image under `dφ` of `tangentialCorrection` for `v = w = e₀` is the tangential projection
of the derivative of `y ↦ P_y e₀`. -/
private lemma mvfderiv_tangentialCorrection_circle (x : Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x
        (tangentialCorrection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) =
      (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x).starProjection
        (mvfderiv (𝓡 1) (fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
          (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2))) x
          (tangentialProjection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x
            (EuclideanSpace.single 0 1))) := by
  have hφ_imm : IsImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) :=
    CircleFrame.planeEmbedding.isImmersion
  have hfun : (fun y : Circle ↦ (embeddedTangentSpace (𝓡 1)
      (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) y).starProjection (EuclideanSpace.single 0 1)) =
      fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
        (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
    funext y
    exact starProjection_circle_single_zero y
  rw [tangentialCorrection, hfun]
  exact (Kallenberg.Internal.StochasticGeometry.mvfderiv_tangentialProjection hφ_imm x).1 _

/-- The matrix of the orthogonal projection onto the tangent space of the unit circle at `x`:
its `(i, j)` entry is the product of the `i`-th and `j`-th coordinates of the unit tangent vector
`(-im, re)`. -/
theorem CircleBend.matrix (x : Circle) (i j : Fin 2) :
    tangentProjectionMatrix (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x i j =
      (!₂[-(x : ℂ).im, (x : ℂ).re] : EuclideanSpace ℝ (Fin 2)) i *
      (!₂[-(x : ℂ).im, (x : ℂ).re] : EuclideanSpace ℝ (Fin 2)) j := by
  have hnorm := norm_sq_circle x
  fin_cases i <;> fin_cases j <;>
    simp [tangentProjectionMatrix, starProjection_circle_tangent, EuclideanSpace.inner_single_right,
      PiLp.single_apply] <;>
    nlinarith

/-- Check of `tangentialCorrection` on the circle, at the point `e^{iθ}`: for `v = w` the first unit
vector of `ℝ²` it is `sin θ cos θ ∂_θ`. It is not `0` in general. -/
theorem tangentialCorrection_circle (x : Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x
        (tangentialCorrection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) =
      ((x : ℂ).re * (x : ℂ).im : ℝ) • (Complex.I * (x : ℂ)) := by
  let φ : Circle → EuclideanSpace ℝ (Fin 2) := fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let T : EuclideanSpace ℝ (Fin 2) := !₂[-(x : ℂ).im, (x : ℂ).re]
  let u : TangentSpace (𝓡 1) x := tangentialProjection (𝓡 1) φ x e₀
  have hφ_imm : IsImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ :=
    CircleFrame.planeEmbedding.isImmersion
  have hplane : mvfderiv (𝓡 1) φ x (tangentialCorrection (𝓡 1) φ x e₀ e₀) =
      ((x : ℂ).re * (x : ℂ).im : ℝ) • T := by
    rw [show tangentialCorrection (𝓡 1) φ x e₀ e₀ =
        tangentialCorrection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) from rfl]
    rw [mvfderiv_tangentialCorrection_circle x]
    change (embeddedTangentSpace (𝓡 1) φ x).starProjection
      (mvfderiv (𝓡 1) (fun y : Circle ↦ EuclideanSpace.single 0 1 - (y : ℂ).re •
        (!₂[(y : ℂ).re, (y : ℂ).im] : EuclideanSpace ℝ (Fin 2))) x u) = _
    rw [starProjection_circle_projection_e0_deriv x u]
    have hPdφ : (embeddedTangentSpace (𝓡 1) φ x).starProjection
        (mvfderiv (𝓡 1) φ x u) = (-(x : ℂ).im : ℝ) • T := by
      rw [show mvfderiv (𝓡 1) φ x u =
          (embeddedTangentSpace (𝓡 1) φ x).starProjection e₀ from
        (Kallenberg.Internal.StochasticGeometry.mvfderiv_tangentialProjection hφ_imm x).1 e₀]
      rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
      exact starProjection_circle_single_zero_eq x
    rw [hPdφ, smul_smul]
    congr 1
    ring
  have htransport := CircleFrame.planeEmbedding_velocity x
    (tangentialCorrection (𝓡 1) φ x e₀ e₀)
  have hgoal : CircleFrame.planeIsometry (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x
      (tangentialCorrection (𝓡 1) φ x e₀ e₀)) =
      CircleFrame.planeIsometry (((x : ℂ).re * (x : ℂ).im : ℝ) • (Complex.I * (x : ℂ))) := by
    rw [← htransport, hplane, map_smul, planeIsometry_I_mul]
  exact CircleFrame.planeIsometry.injective hgoal

end Kallenberg.Internal.StochasticGeometry
