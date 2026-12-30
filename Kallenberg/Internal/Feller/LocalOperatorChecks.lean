/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Auxiliary results: checks: smooth functions with compact support, local operators

Lemmas for the proofs of the statements of `Kallenberg.Feller.Diffusion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty ContDiff

namespace Kallenberg.Internal.Feller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a finite-dimensional real normed space, any compact set admits a smooth cutoff function with
values in `[0, 1]`, compact support, and equal to `1` on an open neighbourhood of the set. -/
theorem exists_smooth_cutoff [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hC.isBounded
  set R : ℝ := max r 0
  let b : ContDiffBump (0 : E) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x => b.nonneg, fun x => b.le_one,
    Metric.ball (0 : E) (R + 1), Metric.isOpen_ball, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ r := by
      have := hr hx
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact lt_of_le_of_lt (h1.trans (le_max_left r 0)) (by linarith)
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ R + 1
    simpa [dist_zero_right] using (Metric.mem_ball.mp hx).le

/-- Check of `smoothCompactSupport`: on a finite-dimensional space, the class `Ĉ^∞` is dense in
`C₀(E)`. -/
theorem dense_smoothCompactSupport [FiniteDimensional ℝ E] :
    Dense (smoothCompactSupport E : Set C₀(E, ℝ)) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu_smooth, hu_close⟩ :=
    (ZeroAtInftyContinuousMap.uniformContinuous f).exists_contDiff_dist_le (show 0 < ε / 4 by positivity)
  have hinfty : f ⁻¹' Metric.ball (0 : ℝ) (ε / 4) ∈ cocompact E :=
    zero_at_infty f (Metric.ball_mem_nhds (0 : ℝ) (by positivity))
  rcases mem_cocompact.mp hinfty with ⟨K, hK, hKsub⟩
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_nonneg, hχ_le_one, U, hU_open, hKsubU, hχ_one⟩ :=
    exists_smooth_cutoff hK
  let g₀ : E → ℝ := fun y => χ y * u y
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := hχ_smooth.mul hu_smooth
  have hg₀_cs : HasCompactSupport g₀ := hχ_cs.mul_right (f' := u)
  have hg₀_cont : Continuous g₀ := hg₀_smooth.continuous
  let g : C₀(E, ℝ) :=
    { toContinuousMap := ⟨g₀, hg₀_cont⟩
      zero_at_infty' := hg₀_cs.is_zero_at_infty }
  have hg_smooth : g ∈ smoothCompactSupport E := by
    refine ⟨?_, ?_⟩
    · simpa [g] using hg₀_smooth
    · simpa [g] using hg₀_cs
  refine ⟨g, hg_smooth, ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖f - g‖ ≤ 3 / 4 * ε := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity : (0 : ℝ) ≤ 3 / 4 * ε)).2
    intro y
    simp only [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.coe_sub, Pi.sub_apply,
      Real.norm_eq_abs]
    change |f y - g₀ y| ≤ 3 / 4 * ε
    by_cases hyK : y ∈ K
    · have hχy : χ y = 1 := hχ_one y (hKsubU hyK)
      have h1 : g₀ y = u y := by simp [g₀, hχy]
      rw [h1, abs_sub_comm, ← Real.dist_eq]
      exact (hu_close y).le.trans (by linarith)
    · have hycomp : y ∈ Kᶜ := hyK
      have hfy : dist (f y) 0 < ε / 4 := by
        have := hKsub hycomp
        simpa [Metric.mem_ball, dist_zero_right] using this
      have hfy' : |f y| < ε / 4 := by
        simpa [Real.dist_eq, sub_zero] using hfy
      have huy : |u y| < ε / 2 := by
        have h1 : |u y - f y| < ε / 4 := by
          have := hu_close y
          rwa [Real.dist_eq] at this
        calc |u y| = |(u y - f y) + f y| := by ring_nf
          _ ≤ |u y - f y| + |f y| := abs_add_le _ _
          _ < ε / 2 := by linarith
      have hgy : |g₀ y| ≤ |u y| := by
        simp only [g₀, abs_mul, abs_of_nonneg (hχ_nonneg y)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ_le_one y)
      calc |f y - g₀ y| ≤ |f y| + |g₀ y| := abs_sub _ _
        _ ≤ |f y| + |u y| := by linarith
        _ ≤ 3 / 4 * ε := by linarith
  have hlt : ‖f - g‖ < ε := by
    calc ‖f - g‖ ≤ 3 / 4 * ε := hbound
      _ < ε := by linarith
  exact hlt

/-- Check of `IsLocalOnSmooth`: if the domain contains `Ĉ^∞`, then `A` is local on `Ĉ^∞` iff
`A f(x)` depends only on the values of `f ∈ Ĉ^∞` near `x`. -/
theorem isLocalOnSmooth_iff {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : smoothCompactSupport E ≤ A.domain) :
    A.IsLocalOnSmooth ↔ ∀ (f g : smoothCompactSupport E) (x : E), (∀ᶠ y in 𝓝 x, f.1 y = g.1 y) →
      A ⟨f, hA f.2⟩ x = A ⟨g, hA g.2⟩ x := by
  constructor
  · intro hloc f g x hfg
    let u : A.domain := ⟨f, hA f.2⟩
    let v : A.domain := ⟨g, hA g.2⟩
    let w : A.domain := ⟨f - g, hA (f - g).2⟩
    have hw : w = u - v := by
      apply Subtype.ext
      rfl
    have hw_smooth : (w : C₀(E, ℝ)) ∈ smoothCompactSupport E := (f - g).2
    have hw_zero : ∀ᶠ y in 𝓝 x, (w : C₀(E, ℝ)) y = 0 := by
      filter_upwards [hfg] with y hy
      simp [w, hy]
    have h0 : A w x = 0 := hloc w x hw_smooth hw_zero
    rw [hw, LinearPMap.map_sub] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  · intro H f x hf_smooth hf_zero
    let u : smoothCompactSupport E := ⟨f, hf_smooth⟩
    let g : smoothCompactSupport E := 0
    have hu_eq : (⟨u, hA u.2⟩ : A.domain) = f := by
      apply Subtype.ext
      rfl
    have hg_zero : (⟨g, hA g.2⟩ : A.domain) = 0 := by
      apply Subtype.ext
      rfl
    have hfg : ∀ᶠ y in 𝓝 x, u.1 y = g.1 y := by
      filter_upwards [hf_zero] with y hy
      simpa [u, g] using hy
    have h := H u g x hfg
    rw [hu_eq, hg_zero, LinearPMap.map_zero] at h
    simpa using h

/-- Check of `IsLocalOnSmooth`: multiples of the identity are local, and the translation
`f ↦ f(· + v)` is not, for `v ≠ 0` in a finite-dimensional space. -/
theorem isLocalOnSmooth_examples [FiniteDimensional ℝ E] (c : ℝ) {v : E} (hv : v ≠ 0) {A : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ)}
    (hA : ∀ f x, A f x = f (x + v)) :
    ((c • LinearMap.id : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ)).toPMap ⊤).IsLocalOnSmooth ∧ ¬ (A.toPMap ⊤).IsLocalOnSmooth := by
  constructor
  · intro f x _ hf_zero
    have hf0 : (f : C₀(E, ℝ)) x = 0 := hf_zero.self_of_nhds
    change (c • (f : C₀(E, ℝ))) x = 0
    simp [hf0]
  · intro hloc
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let b : ContDiffBump v :=
      { rIn := ‖v‖ / 4, rOut := ‖v‖ / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
    let g : C₀(E, ℝ) :=
      { toContinuousMap := ⟨b, (b.contDiff (n := ⊤)).continuous⟩
        zero_at_infty' := b.hasCompactSupport.is_zero_at_infty }
    have hg_smooth : g ∈ smoothCompactSupport E := by
      refine ⟨?_, ?_⟩
      · simpa [g] using b.contDiff
      · simpa [g] using b.hasCompactSupport
    have hg_zero : ∀ᶠ y in 𝓝 (0 : E), g y = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < ‖v‖ / 2 by positivity)] with y hy
      have hdist : b.rOut ≤ dist y v := by
        change ‖v‖ / 2 ≤ dist y v
        have h2 : ‖y‖ < ‖v‖ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have h1 : dist y v = ‖v - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [h1]
        linarith [norm_sub_norm_le v y]
      have hb0 : b y = 0 := b.zero_of_le_dist hdist
      simpa [g] using hb0
    have h1 : A g 0 = 0 := by
      simpa using hloc ⟨g, Submodule.mem_top⟩ 0 hg_smooth hg_zero
    have h2 : A g 0 = g v := by
      have := hA g 0
      rwa [zero_add] at this
    have h3 : g v = 1 := by
      have hvb : v ∈ Metric.closedBall v b.rIn := Metric.mem_closedBall_self b.rIn_pos.le
      simpa [g] using b.one_of_mem_closedBall hvb
    rw [h2, h3] at h1
    exact one_ne_zero h1

open scoped Laplacian in
/-- Check of `ellipticOperator`: for `a` the identity matrix, `b = 0` and `c = 0`, it is half the
Laplacian. -/
theorem ellipticOperator_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) f x = 1 / 2 * (Δ f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [ellipticOperator, Matrix.one_apply, EuclideanSpace.basisFun_apply]

end Kallenberg.Internal.Feller
