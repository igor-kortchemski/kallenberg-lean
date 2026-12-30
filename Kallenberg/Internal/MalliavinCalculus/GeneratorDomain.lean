/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.HermiteMode
public import Kallenberg.Internal.MalliavinCalculus.SpectralFlow
import all Kallenberg.Internal.MalliavinCalculus.SpectralFlow -- private `chaosProjection_apply_apply`
import Kallenberg.WienerChaos.GaussianProcessCompleteness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.LinearPMap

/-! # Auxiliary results: Weighted domain and spectral graph

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianTransitions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projection of a difference quotient of the Ornstein--Uhlenbeck semigroup is the scalar
factor `t⁻¹ (exp (-(n t)) - 1)` times the projection. -/
private theorem chaosProjection_diffQuotient {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (t : ℝ≥0)
    (n : ℕ) (x : IsonormalL2 ζ P) :
    isonormalChaosProjection hζ n ((t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x)) =
      ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) •
        isonormalChaosProjection hζ n x := by
  rw [map_smul, map_sub, SpectralFlow.project hζ t n x]
  rw [show Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n x -
      isonormalChaosProjection hζ n x =
      (Real.exp (-(n * t : ℝ)) - 1) • isonormalChaosProjection hζ n x from by
    rw [sub_smul, one_smul]]
  rw [smul_smul]

/-- For a positive time `t`, the scalar factor `t⁻¹ (exp (-(n t)) - 1)` lies between `-n` and
`0`. -/
private theorem scalar_bounds (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    -(n : ℝ) ≤ (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) ∧
      (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) ≤ 0 := by
  have htpos : (0 : ℝ) < (t : ℝ) := ht
  have htne : (t : ℝ) ≠ 0 := ne_of_gt htpos
  have hle1 : Real.exp (-(n * t : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by
      have hnt : 0 ≤ (n : ℝ) * (t : ℝ) := by positivity
      linarith)
  have hge : -(n : ℝ) * (t : ℝ) ≤ Real.exp (-(n * t : ℝ)) - 1 := by
    have := Real.add_one_le_exp (-(n * t : ℝ))
    linarith
  have hle0 : Real.exp (-(n * t : ℝ)) - 1 ≤ 0 := by linarith
  have hinv : 0 ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt htpos)
  constructor
  · have h := mul_le_mul_of_nonneg_right hge hinv
    calc -(n : ℝ) = (-(n : ℝ) * (t : ℝ)) * (t : ℝ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ htne, mul_one]
      _ ≤ (Real.exp (-(n * t : ℝ)) - 1) * (t : ℝ)⁻¹ := h
      _ = (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) := by ring
  · have h := mul_le_mul_of_nonneg_right hle0 hinv
    calc (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)
        = (Real.exp (-(n * t : ℝ)) - 1) * (t : ℝ)⁻¹ := by ring
      _ ≤ 0 * (t : ℝ)⁻¹ := h
      _ = 0 := by ring

/-- At every nonnegative time, the shifted scalar factor `t⁻¹ (exp (-(n t)) - 1) + n` has
absolute value at most `n`. -/
private theorem abs_scalar_add_le (n : ℕ) (t : ℝ≥0) :
    |(t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)| ≤ (n : ℝ) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | ht
  · rw [← h]
    simp only [NNReal.coe_zero, inv_zero, mul_zero, neg_zero, Real.exp_zero, sub_self,
      zero_add]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
  · obtain ⟨hlo, hhi⟩ := scalar_bounds n ht
    have h0 : 0 ≤ (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ) := by linarith
    have h1 : (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ) ≤ (n : ℝ) := by linarith
    rw [abs_of_nonneg h0]
    exact h1

/-- The graph of the Ornstein--Uhlenbeck generator is characterized by the action of the generator
on each homogeneous chaos: the projection of the image is `-n` times the projection. -/
theorem GeneratorDomain.graph {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (x y : IsonormalL2 ζ P) :
    (x, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      ∀ n : ℕ, isonormalChaosProjection hζ n y = -(n : ℝ) • isonormalChaosProjection hζ n x := by
  constructor
  · intro hxy n
    rw [mem_graph_ornsteinUhlenbeckGenerator_iff_tendsto hζ x y] at hxy
    have hmap : Tendsto (fun t : ℝ≥0 ↦
        isonormalChaosProjection hζ n
          ((t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x)))
        (𝓝[>] 0) (𝓝 (isonormalChaosProjection hζ n y)) :=
      ((isonormalChaosProjection hζ n).continuous.tendsto y).comp hxy
    have hlim : Tendsto (fun t : ℝ≥0 ↦
        ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) •
          isonormalChaosProjection hζ n x)
        (𝓝[>] 0) (𝓝 ((-(n : ℝ)) • isonormalChaosProjection hζ n x)) :=
      (HermiteMode.slope n).smul_const _
    have hlim' := hlim.congr' (Eventually.of_forall fun t ↦
      (chaosProjection_diffQuotient hζ t n x).symm)
    exact tendsto_nhds_unique hmap hlim'
  · intro hny
    rw [mem_graph_ornsteinUhlenbeckGenerator_iff_tendsto hζ x y]
    have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
    have hbound : Summable fun n : ℕ ↦
        (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
      refine ((SpectralFlow.parseval hζ y).summable).congr (fun n ↦ ?_)
      rw [hny n, norm_smul, mul_pow, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
    have hsq : ∀ t : ℝ≥0,
        ‖(t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) - y‖ ^ 2 =
          ∑' n : ℕ, ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
            ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
      intro t
      have hproj : ∀ n : ℕ,
          isonormalChaosProjection hζ n
              ((t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) - y) =
            ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) •
              isonormalChaosProjection hζ n x := by
        intro n
        rw [map_sub, chaosProjection_diffQuotient hζ t n x, hny n]
        rw [show ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) •
              isonormalChaosProjection hζ n x -
              (-(n : ℝ)) • isonormalChaosProjection hζ n x =
            (((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1)) - -(n : ℝ)) •
              isonormalChaosProjection hζ n x from by
          rw [sub_smul]]
        congr 1
        ring
      have hparse := SpectralFlow.parseval hζ
        ((t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) - y)
      rw [← hparse.tsum_eq]
      exact tsum_congr fun n => by
        rw [hproj n, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hlim : ∀ n : ℕ,
        Tendsto (fun t : ℝ≥0 ↦
          ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
            ‖isonormalChaosProjection hζ n x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      intro n
      have h1 : Tendsto (fun t : ℝ≥0 ↦
          (t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h := (HermiteMode.slope n).add_const (n : ℝ)
        simpa using h
      simpa using (h1.pow 2).mul_const (‖isonormalChaosProjection hζ n x‖ ^ 2)
    have hdom : ∀ᶠ (t : ℝ≥0) in 𝓝[>] (0 : ℝ≥0), ∀ n : ℕ,
        ‖((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
            ‖isonormalChaosProjection hζ n x‖ ^ 2‖ ≤
          (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2 := by
      filter_upwards with t n
      have habs := abs_scalar_add_le n t
      have hsqle : ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 ≤
          (n : ℝ) ^ 2 := by
        rw [← sq_abs ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hnn : 0 ≤ ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
          ‖isonormalChaosProjection hζ n x‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hsqle (by positivity)
    have htann := tendsto_tsum_of_dominated_convergence
      (𝓕 := 𝓝[>] (0 : ℝ≥0))
      (f := fun (t : ℝ≥0) (n : ℕ) ↦
        ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
          ‖isonormalChaosProjection hζ n x‖ ^ 2)
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (bound := fun (n : ℕ) ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2)
      hbound hlim hdom
    have hsq_tendsto : Tendsto (fun t : ℝ≥0 ↦
        ‖(t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) - y‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have htann' : Tendsto (fun t : ℝ≥0 ↦
          ∑' n : ℕ, ((t : ℝ)⁻¹ * (Real.exp (-(n * t : ℝ)) - 1) + (n : ℝ)) ^ 2 *
            ‖isonormalChaosProjection hζ n x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using htann
      exact htann'.congr' (Eventually.of_forall fun t => (hsq t).symm)
    have hnorm : Tendsto (fun t : ℝ≥0 ↦
        ‖(t : ℝ)⁻¹ • (ornsteinUhlenbeckSemigroup hζ t x - x) - y‖)
        (𝓝[>] 0) (𝓝 0) := by
      have hsqrt := hsq_tendsto.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hnorm

/-- The domain of the Ornstein--Uhlenbeck generator consists of the variables whose chaos
projections have summable squared norms weighted by `n²`. -/
theorem GeneratorDomain.domain {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain ↔
      Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2 := by
  constructor
  · intro hξ
    let xd : (ornsteinUhlenbeckGenerator hζ).domain := ⟨ξ, hξ⟩
    have hmem : (ξ, ornsteinUhlenbeckGenerator hζ xd) ∈ (ornsteinUhlenbeckGenerator hζ).graph :=
      LinearPMap.mem_graph (ornsteinUhlenbeckGenerator hζ) xd
    have hny := (GeneratorDomain.graph hζ ξ (ornsteinUhlenbeckGenerator hζ xd)).mp hmem
    refine ((SpectralFlow.parseval hζ (ornsteinUhlenbeckGenerator hζ xd)).summable).congr
      (fun n ↦ ?_)
    have hny' : isonormalChaosProjection hζ n (ornsteinUhlenbeckGenerator hζ xd) =
        -(n : ℝ) • isonormalChaosProjection hζ n ξ := hny n
    rw [hny', norm_smul, mul_pow, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
  · intro hsum
    have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
    let v : ∀ n : ℕ, (isonormalHomogeneousChaos hζ n).toSubmodule :=
      fun n ↦ ⟨(-(n : ℝ)) • isonormalChaosProjection hζ n ξ,
        (isonormalHomogeneousChaos hζ n).toSubmodule.smul_mem (-(n : ℝ))
          ((SpectralPieces.parts hζ ξ).1 n)⟩
    have hsumm_v : Summable fun n : ℕ ↦
        ((isonormalHomogeneousChaos hζ n).toSubmodule.subtypeₗᵢ) (v n) := by
      refine (hζ.orthogonalFamily_homogeneousChaos.summable_iff_norm_sq_summable v).2 ?_
      refine hsum.congr (fun n ↦ ?_)
      have hnorm : ‖v n‖ = (n : ℝ) * ‖isonormalChaosProjection hζ n ξ‖ := by
        change ‖(-(n : ℝ)) • isonormalChaosProjection hζ n ξ‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [hnorm, mul_pow]
    have hsumm : Summable fun n : ℕ ↦
        (-(n : ℝ)) • isonormalChaosProjection hζ n ξ := by
      simpa [v] using hsumm_v
    let y : IsonormalL2 ζ P := ∑' n : ℕ, (-(n : ℝ)) • isonormalChaosProjection hζ n ξ
    have hy : ∀ k : ℕ,
        isonormalChaosProjection hζ k y = -(k : ℝ) • isonormalChaosProjection hζ k ξ := by
      intro k
      have hhas : HasSum (fun n : ℕ ↦ (-(n : ℝ)) • isonormalChaosProjection hζ n ξ) y :=
        hsumm.hasSum
      have hmap := hhas.mapL (isonormalChaosProjection hζ k)
      have hterm : ∀ n : ℕ,
          isonormalChaosProjection hζ k ((-(n : ℝ)) • isonormalChaosProjection hζ n ξ) =
            if n = k then (-(n : ℝ)) • isonormalChaosProjection hζ n ξ else 0 := by
        intro n
        rw [map_smul, chaosProjection_apply_apply hζ k n ξ]
        by_cases hnk : n = k
        · simp [hnk]
        · simp [hnk]
      have hsingle : HasSum (fun n : ℕ ↦
          if n = k then (-(n : ℝ)) • isonormalChaosProjection hζ n ξ else 0)
          ((-(k : ℝ)) • isonormalChaosProjection hζ k ξ) := by
        simpa using (hasSum_single k
          (f := fun n : ℕ ↦ if n = k then (-(n : ℝ)) • isonormalChaosProjection hζ n ξ else 0)
          (fun n hn ↦ ite_eq_right hn))
      have hmap' : HasSum (fun n : ℕ ↦
          if n = k then (-(n : ℝ)) • isonormalChaosProjection hζ n ξ else 0)
          (isonormalChaosProjection hζ k y) := by
        simpa only [hterm] using hmap
      exact hmap'.unique hsingle
    have hgraph : (ξ, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph :=
      (GeneratorDomain.graph hζ ξ y).mpr hy
    exact LinearPMap.mem_domain_of_mem_graph hgraph

/-- [kallenberg2021], Theorem 21.24 (i): domain criterion for the Ornstein--Uhlenbeck generator
by the squared norms of the chaos projections, weighted by `n²`. -/
theorem mem_domain_ornsteinUhlenbeckGenerator_iff_summable {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain ↔
      Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2 :=
  GeneratorDomain.domain hζ ξ

end

end Kallenberg.Internal.MalliavinCalculus
