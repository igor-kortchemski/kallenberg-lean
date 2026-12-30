/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.GeneratorDomain
import Mathlib.LinearAlgebra.LinearPMap

/-! # Auxiliary results: Generator expansion and Parseval

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianTransitions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.24 (ii) and (iii): for `ξ` in the domain, each `J_n ξ` is in the
domain, with `L (J_n ξ) = -n J_n ξ`; the series of the `L (J_n ξ)` converges to `L ξ` in `L²`, and
the squared norms add up. The sums start at `n = 0`, where the term is zero. -/
theorem hasSum_ornsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ : (ornsteinUhlenbeckGenerator hζ).domain) :
    ∃ hJ : ∀ n, isonormalChaosProjection hζ n ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain,
      (∀ n, ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩ = -(n : ℝ) • isonormalChaosProjection hζ n ξ) ∧
      HasSum (fun n ↦ ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩) (ornsteinUhlenbeckGenerator hζ ξ) ∧
      HasSum (fun n : ℕ ↦ -(n : ℝ) • isonormalChaosProjection hζ n ξ) (ornsteinUhlenbeckGenerator hζ ξ) ∧
      HasSum (fun n ↦ ‖ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩‖ ^ 2) (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) ∧
      HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2)
        (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) := by
  let x : IsonormalL2 ζ P := ξ
  have hparts : ∀ n : ℕ, isonormalChaosProjection hζ n x ∈ isonormalHomogeneousChaos hζ n :=
    (isonormalChaosProjection_mem_and_hasSum hζ x).1
  have hJ : ∀ n : ℕ, isonormalChaosProjection hζ n x ∈ (ornsteinUhlenbeckGenerator hζ).domain :=
    fun n ↦ LinearPMap.mem_domain_of_mem_graph
      (HermiteMode.mode hζ n (isonormalChaosProjection hζ n x) (hparts n))
  have heig : ∀ n : ℕ, ornsteinUhlenbeckGenerator hζ
      ⟨isonormalChaosProjection hζ n x, hJ n⟩ =
      -(n : ℝ) • isonormalChaosProjection hζ n x := by
    intro n
    exact ((LinearPMap.image_iff (hJ n)).mpr
      (HermiteMode.mode hζ n (isonormalChaosProjection hζ n x) (hparts n))).symm
  have hmem : (x, ornsteinUhlenbeckGenerator hζ ξ) ∈ (ornsteinUhlenbeckGenerator hζ).graph :=
    LinearPMap.mem_graph (ornsteinUhlenbeckGenerator hζ) ξ
  have hgraph : ∀ n : ℕ, isonormalChaosProjection hζ n (ornsteinUhlenbeckGenerator hζ ξ) =
      -(n : ℝ) • isonormalChaosProjection hζ n x :=
    (GeneratorDomain.graph hζ x (ornsteinUhlenbeckGenerator hζ ξ)).mp hmem
  have hsum_neg : HasSum (fun n : ℕ ↦ -(n : ℝ) • isonormalChaosProjection hζ n x)
      (ornsteinUhlenbeckGenerator hζ ξ) :=
    ((isonormalChaosProjection_mem_and_hasSum hζ (ornsteinUhlenbeckGenerator hζ ξ)).2).congr_fun
      (fun n ↦ (hgraph n).symm)
  have hsum_image : HasSum (fun n ↦ ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩)
      (ornsteinUhlenbeckGenerator hζ ξ) :=
    hsum_neg.congr_fun (fun n ↦ heig n)
  have hsum_sq : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n x‖ ^ 2)
      (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) := by
    refine (SpectralFlow.parseval hζ (ornsteinUhlenbeckGenerator hζ ξ)).congr_fun (fun n ↦ ?_)
    rw [hgraph n, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      mul_pow]
  have hsum_image_sq : HasSum (fun n ↦ ‖ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩‖ ^ 2)
      (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) := by
    refine hsum_sq.congr_fun (fun n ↦ ?_)
    rw [heig n, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      mul_pow]
  exact ⟨hJ, heig, hsum_image, hsum_neg, hsum_image_sq, hsum_sq⟩

end

end Kallenberg.Internal.MalliavinCalculus
