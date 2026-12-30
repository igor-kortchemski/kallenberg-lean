/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.ConeBoundaryRegularity
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Internal.Brownian.LawOfIteratedLogarithm

/-! # Auxiliary results: The half-space: two solutions of the same Dirichlet problem

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-- A continuous linear map on a finite-dimensional inner product space is harmonic. -/
theorem harmonicOnNhd_continuousLinearMap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (s : Set E) :
    InnerProductSpace.HarmonicOnNhd L s := by
  intro x _
  refine ⟨L.contDiff.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
  have h : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (L : E → F) (stdOrthonormalBasis ℝ E)]
  simp [iteratedFDeriv_two_apply, h]

/-- Almost surely, a real Brownian motion exceeds every given level at some positive time. -/
theorem ae_exists_pos_lt_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a : ℝ) : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ a < B t ω := by
  have hlog : Tendsto (fun t : ℝ≥0 ↦ Real.log (Real.log t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have hnorm : Tendsto (fun t : ℝ≥0 ↦ √(2 * t * Real.log (Real.log t))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos).atTop_mul_atTop₀ hlog)
  filter_upwards [Kallenberg.Internal.Brownian.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
  have hlt : ((1 / 2 : ℝ) : EReal) < limsup (fun t : ℝ≥0 ↦
      ((B t ω / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop := by
    rw [hω.2, ← EReal.coe_one]
    exact EReal.coe_lt_coe_iff.2 (by norm_num)
  obtain ⟨t, h1, h2, h3, h4⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
    ((hnorm.eventually_ge_atTop (2 * a)).and
      ((hnorm.eventually_gt_atTop 0).and (eventually_gt_atTop (0 : ℝ≥0))))).exists
  have h5 := (lt_div_iff₀ h3).1 (EReal.coe_lt_coe_iff.1 h1)
  exact ⟨t, h4, by linarith⟩

section HalfSpace

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- The boundary of the half-space `{x₀ > 0}` is contained in the hyperplane `{x₀ = 0}`. -/
theorem apply_zero_eq_zero_of_mem_frontier_half_space [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier {x : EuclideanSpace ℝ (Fin d) | 0 < x 0}) : x 0 = 0 :=
  (frontier_lt_subset_eq continuous_const (by fun_prop) hx).symm

/-- The half-space `{x₀ > 0}` has a regular boundary. -/
theorem hasRegularBoundary_half_space [NeZero d] (hQ : IsBrownianFamily Q) :
    HasRegularBoundary Q {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} := by
  intro a ha
  have ha0 := apply_zero_eq_zero_of_mem_frontier_half_space ha
  refine isRegularBoundaryPoint_of_sphericalCone hQ ha (a := -EuclideanSpace.single 0 1) (c := 1 / 2)
    (by norm_num) (by simp; norm_num) (Eventually.of_forall fun y hy hyD ↦ ?_)
  have h1 : 1 / 2 * ‖y - a‖ ≤ inner ℝ (y - a) (-EuclideanSpace.single 0 1) := hy
  have h2 : (0 : ℝ) < y 0 := hyD
  rw [inner_neg_right, EuclideanSpace.inner_single_right] at h1
  simp only [PiLp.sub_apply, ha0, sub_zero, one_mul, conj_trivial] at h1
  linarith [norm_nonneg (y - a)]

/-- Brownian motion leaves the half-space `{x₀ > 0}` almost surely, from every starting point. -/
theorem ae_domainExitTime_half_space_lt_top [NeZero d] (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, domainExitTime {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} ω < ⊤ := by
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  filter_upwards [ae_exists_pos_lt_of_isBrownianReal ((hQ x).isBrownianReal 0).neg (x 0)] with ω ⟨t, ht, hω⟩
  refine Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht, ?_, WithTop.coe_lt_top t⟩
  simp only [Pi.neg_apply, PiLp.sub_apply] at hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  linarith

/-- Check of `IsDirichletSolution`, and of the word "bounded" in [kallenberg2021], Theorem 34.5
(ii): the half-space `D = {x₀ > 0}` has a regular boundary and Brownian motion leaves it almost
surely, but `0` and `x₀` are both solutions of the Dirichlet problem `(D, 0)`. -/
theorem isDirichletSolution_zero_and_coordinate_half_space [NeZero d] (hQ : IsBrownianFamily Q) :
    HasRegularBoundary Q {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, domainExitTime {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} ω < ⊤) ∧
      IsDirichletSolution {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsDirichletSolution {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} (fun _ ↦ 0) (fun x ↦ x 0) :=
  ⟨hasRegularBoundary_half_space hQ, ae_domainExitTime_half_space_lt_top hQ,
    ⟨InnerProductSpace.harmonicOnNhd_const 0, continuousOn_const, fun _ _ ↦ rfl⟩,
    ⟨harmonicOnNhd_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) _, by fun_prop,
      fun _ hx ↦ apply_zero_eq_zero_of_mem_frontier_half_space hx⟩⟩

end HalfSpace

end Kallenberg.Internal.PotentialTheory
