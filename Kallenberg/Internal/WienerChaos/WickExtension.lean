/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.WienerChaos.GramLift
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.TensorPermutations
public import Kallenberg.Internal.WienerChaos.WickMean
public import Kallenberg.Internal.WienerChaos.WickMoments
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # Auxiliary results: Unique extension and factorial norm

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. The Wick product
extends uniquely to a continuous linear map on the completed tensor power, and the squared norm of
the extension is `n!` times the squared norm of the symmetrized tensor. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pairing of two symmetrized pure tensors is the normalized sum over all cross-pairings. -/
private theorem factorial_mul_inner_symmetrization {n : ℕ} (h k : Fin n → H) :
    (n.factorial : ℝ) * inner ℝ (symmetrization (pureTensor h)) (symmetrization (pureTensor k)) =
      ∑ p : Equiv.Perm (Fin n), ∏ i, inner ℝ (h i) (k (p i)) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hproj : inner ℝ (symmetrization (pureTensor h)) (symmetrization (pureTensor k)) =
      inner ℝ (pureTensor h) (symmetrization (pureTensor k)) := by
    have hidem : symmetrization (symmetrization (pureTensor k)) = symmetrization (pureTensor k) :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    exact (Submodule.inner_starProjection_left_eq_right _ _ _).trans (by
      exact congrArg (inner ℝ (pureTensor h)) hidem)
  rw [hproj, symmetrization_pureTensor k, real_inner_smul_right, mul_inv_cancel_left₀ hfac,
    inner_sum]
  exact Finset.sum_congr rfl fun p _ ↦ PureSpan.inner_pure h (k ∘ p)

/-- The Gram identity between the classes of Wick products and the symmetrized pure tensors. -/
private theorem inner_toLp_wickProduct {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    (h k : Fin n → H) :
    inner ℝ ((WickMean.moments hζ h ENNReal.ofNat_ne_top).toLp (wickProduct ζ h) : Lp ℝ 2 P)
        ((WickMean.moments hζ k ENNReal.ofNat_ne_top).toLp (wickProduct ζ k) : Lp ℝ 2 P) =
      (n.factorial : ℝ) *
        inner ℝ (symmetrization (pureTensor h)) (symmetrization (pureTensor k)) := by
  rw [factorial_mul_inner_symmetrization, ← WickMoments.integral_mul_eq_sum_perm hζ h k,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WickMean.moments hζ h (p := 2) ENNReal.ofNat_ne_top).coeFn_toLp,
    (WickMean.moments hζ k (p := 2) ENNReal.ofNat_ne_top).coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]
  exact mul_comm _ _

/-- Existence of a continuous linear extension of the Wick product with its norm identity. -/
private theorem exists_extension {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) :
    ∃ J : HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P,
      (∀ h : Fin n → H, J (pureTensor h) =ᵐ[P] wickProduct ζ h) ∧
        ∀ f, ‖J f‖ ^ 2 = n.factorial * ‖symmetrization f‖ ^ 2 := by
  obtain ⟨J, hJ, hnorm⟩ := GramLift.extend (fun h : Fin n → H ↦ pureTensor h)
    (fun h ↦ ((WickMean.moments hζ h ENNReal.ofNat_ne_top).toLp (wickProduct ζ h) : Lp ℝ 2 P))
    symmetrization n.factorial (Nat.cast_nonneg _) (PureSpan.dense H n)
    (inner_toLp_wickProduct hζ)
  refine ⟨J, fun h ↦ ?_, hnorm⟩
  rw [hJ h]
  exact MemLp.coeFn_toLp _

/-- Two continuous linear maps on the completed tensor power which both represent the Wick products
on pure tensors are equal. -/
theorem WickExtension.eq_of_spec {ζ : H → Ω → ℝ} {n : ℕ}
    {J K : HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P}
    (hj : ∀ h : Fin n → H, J (pureTensor h) =ᵐ[P] wickProduct ζ h)
    (hk : ∀ h : Fin n → H, K (pureTensor h) =ᵐ[P] wickProduct ζ h) : J = K := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (PureSpan.dense H n)) ?_
  rintro _ ⟨h, rfl⟩
  exact Lp.ext ((hj h).trans (hk h).symm)

/-- The Wick product extends uniquely to the completed tensor power. -/
theorem IsIsonormal_existsUnique_wickProduct_extension {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (n : ℕ) :
    ∃! J : HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P,
      ∀ h : Fin n → H, J (pureTensor h) =ᵐ[P] wickProduct ζ h := by
  obtain ⟨J, hJ, -⟩ := exists_extension hζ n
  exact ⟨J, hJ, fun K hK ↦ WickExtension.eq_of_spec hK hJ⟩

/-- The squared norm of a continuous linear extension of the Wick product is `n!` times the squared
norm of the symmetrized tensor. -/
theorem WickExtension.norm_sq_of_spec {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ)
    (J : HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P)
    (hj : ∀ h : Fin n → H, J (pureTensor h) =ᵐ[P] wickProduct ζ h) (f : HilbertTensorPower H n) :
    ‖J f‖ ^ 2 = n.factorial * ‖symmetrization f‖ ^ 2 := by
  obtain ⟨K, hK, hnorm⟩ := exists_extension hζ n
  rw [WickExtension.eq_of_spec hj hK]
  exact hnorm f

end Kallenberg.Internal.WienerChaos
