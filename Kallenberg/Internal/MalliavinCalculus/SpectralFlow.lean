/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.Internal.MalliavinCalculus.SpectralPieces
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Auxiliary results: Composition and strong continuity

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

section SpectralFlow

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

private theorem chaosProjection_apply_apply (hζ : IsIsonormal ζ P) (n k : ℕ) (x : IsonormalL2 ζ P) :
    isonormalChaosProjection hζ n (isonormalChaosProjection hζ k x) =
      if k = n then isonormalChaosProjection hζ k x else 0 := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have := hζ.hasOrthogonalProjection_homogeneousChaos
  by_cases hkn : k = n
  · subst hkn
    rw [ite_eq_left rfl]
    exact (Submodule.starProjection_eq_self_iff
      (K := (isonormalHomogeneousChaos hζ k).toSubmodule)).mpr
      ((SpectralPieces.parts hζ x).1 k)
  · rw [ite_eq_right hkn]
    have hxmem : isonormalChaosProjection hζ k x ∈ isonormalHomogeneousChaos hζ k :=
      (SpectralPieces.parts hζ x).1 k
    have hxamb : (isonormalChaosProjection hζ k x : Lp ℝ 2 P) ∈ homogeneousChaos hζ k := hxmem
    obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ k
      (isonormalChaosProjection hζ k x : Lp ℝ 2 P)).mp hxamb
    apply Subtype.ext
    rw [SpectralPieces.coe hζ n (isonormalChaosProjection hζ k x), hf,
      AmbientProjection.action hζ n k f, ite_eq_right hkn]
    simp

/-- The homogeneous chaos projection of the Ornstein--Uhlenbeck semigroup multiplies the
projection of order `n` by `exp (-(n * t))`. -/
theorem SpectralFlow.project (hζ : IsIsonormal ζ P) (t : ℝ≥0) (n : ℕ) (x : IsonormalL2 ζ P) :
    isonormalChaosProjection hζ n (ornsteinUhlenbeckSemigroup hζ t x) =
      Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x := by
  have hflow := SpectralPieces.flow hζ t x
  have hmap := hflow.mapL (isonormalChaosProjection hζ n)
  have hterm : ∀ k : ℕ,
      isonormalChaosProjection hζ n
          (Real.exp (-(k * t : ℝ)) • isonormalChaosProjection hζ k x) =
        if k = n then Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x else 0 := by
    intro k
    rw [map_smul, chaosProjection_apply_apply hζ n k x]
    split_ifs with hkn
    · subst hkn
      rfl
    · simp
  have hsum : HasSum (fun k : ℕ ↦
        if k = n then Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x else 0)
      (isonormalChaosProjection hζ n (ornsteinUhlenbeckSemigroup hζ t x)) := by
    simpa only [hterm] using hmap
  have hsingle : HasSum (fun k : ℕ ↦
        if k = n then Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x else 0)
      (Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x) := by
    simpa using (hasSum_single n
      (f := fun k : ℕ ↦
        if k = n then Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x else 0)
      (fun k hk ↦ ite_eq_right hk))
  exact hsum.unique hsingle

/-- Parseval's identity for the chaos decomposition: the squared norms of the chaos projections of
`x` sum to `‖x‖ ^ 2`. -/
theorem SpectralFlow.parseval (hζ : IsIsonormal ζ P) (x : IsonormalL2 ζ P) :
    HasSum (fun n : ℕ ↦ ‖isonormalChaosProjection hζ n x‖ ^ 2) (‖x‖ ^ 2) := by
  have hmem : ∀ n : ℕ, isonormalChaosProjection hζ n x ∈ isonormalHomogeneousChaos hζ n :=
    (SpectralPieces.parts hζ x).1
  have hnorm : Tendsto (fun s : Finset ℕ ↦ ‖∑ n ∈ s, isonormalChaosProjection hζ n x‖)
      atTop (𝓝 ‖x‖) := (SpectralPieces.parts hζ x).2.norm
  have hsq : Tendsto (fun s : Finset ℕ ↦ ‖∑ n ∈ s, isonormalChaosProjection hζ n x‖ ^ 2)
      atTop (𝓝 (‖x‖ ^ 2)) := hnorm.pow 2
  have hnorm_sum : ∀ s : Finset ℕ,
      ‖∑ n ∈ s, isonormalChaosProjection hζ n x‖ ^ 2 =
        ∑ n ∈ s, ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
    intro s
    exact hζ.orthogonalFamily_homogeneousChaos.norm_sum
      (fun n ↦ ⟨isonormalChaosProjection hζ n x, hmem n⟩) s
  simpa [HasSum, SummationFilter.unconditional] using hsq.congr hnorm_sum

private theorem eq_of_forall_isonormalChaosProjection_eq (hζ : IsIsonormal ζ P)
    {x y : IsonormalL2 ζ P}
    (h : ∀ n : ℕ, isonormalChaosProjection hζ n x = isonormalChaosProjection hζ n y) :
    x = y := by
  have hx : HasSum (fun n : ℕ ↦ isonormalChaosProjection hζ n x) x :=
    (SpectralPieces.parts hζ x).2
  have hy : HasSum (fun n : ℕ ↦ isonormalChaosProjection hζ n y) y :=
    (SpectralPieces.parts hζ y).2
  have hx' : HasSum (fun n : ℕ ↦ isonormalChaosProjection hζ n y) x := by
    simpa only [h] using hx
  exact (hy.unique hx').symm

private theorem norm_sub_ornsteinUhlenbeckSemigroup_sq (hζ : IsIsonormal ζ P) (t : ℝ≥0)
    (x : IsonormalL2 ζ P) :
    ‖x - ornsteinUhlenbeckSemigroup hζ t x‖ ^ 2 =
      ∑' n : ℕ, (1 - Real.exp (-(n * t : ℝ))) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
  have hterm : ∀ n : ℕ,
      ‖isonormalChaosProjection hζ n (x - ornsteinUhlenbeckSemigroup hζ t x)‖ ^ 2 =
        (1 - Real.exp (-(n * t : ℝ))) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
    intro n
    have hlin : isonormalChaosProjection hζ n (x - ornsteinUhlenbeckSemigroup hζ t x) =
        (1 - Real.exp (-(n * t : ℝ))) • isonormalChaosProjection hζ n x := by
      rw [map_sub, SpectralFlow.project hζ t n x, sub_smul, one_smul]
    rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hparse := SpectralFlow.parseval hζ (x - ornsteinUhlenbeckSemigroup hζ t x)
  rw [← hparse.tsum_eq]
  exact tsum_congr hterm

end SpectralFlow

section Target

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], after Theorem 21.23: the operators `T_t` form a contraction semigroup on
`L²(ζ)`. It is strongly continuous at `0`. -/
theorem ornsteinUhlenbeckSemigroup_isContractionSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ornsteinUhlenbeckSemigroup hζ 0 = ContinuousLinearMap.id ℝ (IsonormalL2 ζ P) ∧
      (∀ s t, ornsteinUhlenbeckSemigroup hζ (s + t) =
        ornsteinUhlenbeckSemigroup hζ s ∘L ornsteinUhlenbeckSemigroup hζ t) ∧
      (∀ t, ‖ornsteinUhlenbeckSemigroup hζ t‖ ≤ 1) ∧
      ∀ ξ, Tendsto (fun t ↦ ornsteinUhlenbeckSemigroup hζ t ξ) (𝓝 0) (𝓝 ξ) := by
  have hzero : ornsteinUhlenbeckSemigroup hζ 0 = ContinuousLinearMap.id ℝ (IsonormalL2 ζ P) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change ornsteinUhlenbeckSemigroup hζ 0 x = x
    have hflow : HasSum (fun n : ℕ ↦ isonormalChaosProjection hζ n x)
        (ornsteinUhlenbeckSemigroup hζ 0 x) := by
      simpa using SpectralPieces.flow hζ 0 x
    exact ((SpectralPieces.parts hζ x).2.unique hflow).symm
  have hcomp : ∀ s t : ℝ≥0, ornsteinUhlenbeckSemigroup hζ (s + t) =
      ornsteinUhlenbeckSemigroup hζ s ∘L ornsteinUhlenbeckSemigroup hζ t := by
    intro s t
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change ornsteinUhlenbeckSemigroup hζ (s + t) x =
      ornsteinUhlenbeckSemigroup hζ s (ornsteinUhlenbeckSemigroup hζ t x)
    refine eq_of_forall_isonormalChaosProjection_eq hζ fun n ↦ ?_
    rw [SpectralFlow.project hζ (s + t) n x,
      SpectralFlow.project hζ s n (ornsteinUhlenbeckSemigroup hζ t x),
      SpectralFlow.project hζ t n x, smul_smul]
    congr 1
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbound : ∀ t : ℝ≥0, ‖ornsteinUhlenbeckSemigroup hζ t‖ ≤ 1 := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [one_mul]
    have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
    have := hζ.hasOrthogonalProjection_homogeneousChaos
    have h := hζ.orthogonalFamily_homogeneousChaos.norm_tsum_smul_starProjection_le
      (Real.abs_exp_neg_natCast_mul_le_one t) x
    simpa [ornsteinUhlenbeckSemigroup, isonormalChaosProjection] using h
  have hcont : ∀ ξ : IsonormalL2 ζ P,
      Tendsto (fun t : ℝ≥0 ↦ ornsteinUhlenbeckSemigroup hζ t ξ) (𝓝 0) (𝓝 ξ) := by
    intro ξ
    have hsum : Summable (fun n : ℕ ↦ ‖isonormalChaosProjection hζ n ξ‖ ^ 2) :=
      (SpectralFlow.parseval hζ ξ).summable
    have hlim : ∀ n : ℕ,
        Tendsto (fun t : ℝ≥0 ↦ (1 - Real.exp (-(n * t : ℝ))) ^ 2 *
          ‖isonormalChaosProjection hζ n ξ‖ ^ 2) (𝓝 0) (𝓝 0) := by
      intro n
      have h_exp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(n * t : ℝ))) (𝓝 0) (𝓝 1) := by
        have hcont_exp : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(n * t : ℝ))) := by
          refine Real.continuous_exp.comp ?_
          have h1 : Continuous (fun t : ℝ≥0 ↦ (n : ℝ) * (t : ℝ)) :=
            continuous_const.mul continuous_subtype_val
          exact h1.neg
        simpa using hcont_exp.tendsto (0 : ℝ≥0)
      have h1 : Tendsto (fun t : ℝ≥0 ↦ (1 - Real.exp (-(n * t : ℝ))) ^ 2) (𝓝 0) (𝓝 0) := by
        have hsub : Tendsto (fun t : ℝ≥0 ↦ 1 - Real.exp (-(n * t : ℝ))) (𝓝 0) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub h_exp
        simpa using hsub.pow 2
      simpa using h1.mul_const (‖isonormalChaosProjection hζ n ξ‖ ^ 2)
    have hdom : ∀ᶠ (t : ℝ≥0) in 𝓝 (0 : ℝ≥0), ∀ n : ℕ,
        ‖(1 - Real.exp (-(n * t : ℝ))) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2‖ ≤
          ‖isonormalChaosProjection hζ n ξ‖ ^ 2 := by
      filter_upwards with t n
      have hexp_pos : 0 < Real.exp (-(n * t : ℝ)) := Real.exp_pos _
      have hexp_le_one : Real.exp (-(n * t : ℝ)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by
          have hnt : 0 ≤ (n : ℝ) * (t : ℝ) := by positivity
          linarith)
      have hc_nonneg : 0 ≤ 1 - Real.exp (-(n * t : ℝ)) := by linarith
      have hc_le_one : 1 - Real.exp (-(n * t : ℝ)) ≤ 1 := by linarith
      have hf_nonneg : 0 ≤ (1 - Real.exp (-(n * t : ℝ))) ^ 2 *
          ‖isonormalChaosProjection hζ n ξ‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc_nonneg hc_le_one)
    have htann := tendsto_tsum_of_dominated_convergence
      (𝓕 := 𝓝 (0 : ℝ≥0))
      (f := fun (t : ℝ≥0) (n : ℕ) ↦ (1 - Real.exp (-(n * t : ℝ))) ^ 2 *
        ‖isonormalChaosProjection hζ n ξ‖ ^ 2)
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (bound := fun (n : ℕ) ↦ ‖isonormalChaosProjection hζ n ξ‖ ^ 2)
      hsum hlim hdom
    have htann' : Tendsto (fun t : ℝ≥0 ↦ ∑' n : ℕ,
        (1 - Real.exp (-(n * t : ℝ))) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      simpa using htann
    have hsq : Tendsto (fun t : ℝ≥0 ↦ ‖ξ - ornsteinUhlenbeckSemigroup hζ t ξ‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      refine Tendsto.congr' (Eventually.of_forall fun t ↦ ?_) htann'
      exact (norm_sub_ornsteinUhlenbeckSemigroup_sq hζ t ξ).symm
    have hnorm : Tendsto (fun t : ℝ≥0 ↦ ‖ξ - ornsteinUhlenbeckSemigroup hζ t ξ‖)
        (𝓝 0) (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using hnorm
  exact ⟨hzero, hcomp, hbound, hcont⟩

end Target

end Kallenberg.Internal.MalliavinCalculus
