/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeTransformations
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Auxiliary results: checks for the drivers and the jump measure; limits of second moments

The file contains checks of the definitions `IsBrownianBridgeVec`, `IsIndepMatrixTransform` and
`bridgeJumpMeasure`, and two facts on sequences of vectors of `ℝᵈ`: the quadratic form of the matrix
of their second moments, and the limit of these matrices for a triangular array. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsBrownianBridgeVec`: if `W` is a Brownian motion in `ℝᵈ`, then `W_t - t W_1` is a
Brownian bridge in `ℝᵈ`. -/
theorem isBrownianBridgeVec_of_isBrownianVec {ι : Type*} {W : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hW : IsBrownianVec W P) :
    IsBrownianBridgeVec (fun (t : unitInterval) ω ↦ W (unitInterval.toNNReal t) ω - (t : ℝ) • W 1 ω) P := by
  have : IsProbabilityMeasure P := hW.iIndepFun.isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · intro i
    have h := Kallenberg.isBrownianBridgeReal_sub_mul (P := P) (W := fun t ω ↦ W t ω i) (hW.isBrownianReal i)
    convert h using 3
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · have hcomp := hW.iIndepFun.comp
      (fun (_ : ι) (w : ℝ≥0 → ℝ) (t : unitInterval) ↦ w (unitInterval.toNNReal t) - (t : ℝ) * w 1)
      (fun _ ↦ measurable_pi_iff.2 fun t ↦
        (measurable_pi_apply (unitInterval.toNNReal t)).sub
          (measurable_const.mul (measurable_pi_apply 1)))
    refine hcomp.congr fun i ↦ ?_
    filter_upwards with ω
    funext t
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Check of `IsIndepMatrixTransform`: the equation `X t = σ (G t)` in coordinates,
`X_t^i = ∑_k σ^i_k G_t^k`. -/
theorem isIndepMatrixTransform_iff_sum_mul {T : Type*} {d : ℕ} {X G : T → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} :
    IsIndepMatrixTransform X σ G P ↔ Measurable σ ∧ IndepFun σ (fun ω t ↦ G t ω) P ∧
      ∀ i t, ∀ᵐ ω ∂P, X t ω i = ∑ k, σ ω i k * G t ω k := by
  constructor
  · rintro ⟨hmeas, hindep, hae⟩
    refine ⟨hmeas, hindep, fun i t ↦ ?_⟩
    filter_upwards [hae t] with ω hω
    rw [hω]
    exact toEuclideanLin_apply_eq_sum _ _ i
  · rintro ⟨hmeas, hindep, hcoord⟩
    refine ⟨hmeas, hindep, fun t ↦ ?_⟩
    filter_upwards [ae_all_iff.2 fun i ↦ hcoord i t] with ω hω
    ext i
    rw [hω i, toEuclideanLin_apply_eq_sum]

/-- Check of `bridgeJumpMeasure`: the mass at `0` is `σ²`, the mass at `x ≠ 0` is `x²` times the
number of the `j` with `β_j = x`, and the total mass is `σ² + ∑_j β_j²`. -/
theorem bridgeJumpMeasure_singleton_and_univ (σ : ℝ) (β : ℕ → ℝ) :
    bridgeJumpMeasure σ β {0} = ENNReal.ofReal (σ ^ 2) ∧
      (∀ x : ℝ, x ≠ 0 → bridgeJumpMeasure σ β {x} = ENNReal.ofReal (x ^ 2) * ((Set.encard {j | β j = x} : ℕ∞) : ℝ≥0∞)) ∧
        bridgeJumpMeasure σ β Set.univ = ENNReal.ofReal (σ ^ 2) + ∑' j, ENNReal.ofReal (β j ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bridgeJumpMeasure
    rw [Measure.add_apply, Measure.smul_apply, Measure.sum_apply_of_countable]
    simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
    have hzero : (∑' j : ℕ, ENNReal.ofReal (β j ^ 2) • (if β j = 0 then (1 : ℝ≥0∞) else 0)) = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun j ↦ ?_
      by_cases h : β j = 0
      · simp [h]
      · simp [h]
    rw [hzero]
    simp
  · intro x hx
    unfold bridgeJumpMeasure
    rw [Measure.add_apply, Measure.smul_apply, Measure.sum_apply_of_countable]
    simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
    have h0 : (if (0 : ℝ) = x then (1 : ℝ≥0∞) else 0) = 0 := by simp [Ne.symm hx]
    rw [h0, smul_zero, zero_add]
    have hterm : ∀ j : ℕ, ENNReal.ofReal (β j ^ 2) • (if β j = x then (1 : ℝ≥0∞) else 0) =
        {j | β j = x}.indicator (fun _ ↦ ENNReal.ofReal (x ^ 2)) j := by
      intro j
      by_cases h : β j = x
      · simp [h]
      · simp [h]
    simp_rw [hterm]
    rw [← tsum_subtype, ENNReal.tsum_set_const, mul_comm]
  · unfold bridgeJumpMeasure
    rw [Measure.add_apply, Measure.smul_apply, Measure.sum_apply_of_countable]
    simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_univ,
      ite_true, Pi.one_apply, smul_eq_mul, mul_one]

/-! ### The matrix of the second moments of a sequence of vectors -/

/-- The products of two coordinates of the terms of a square summable sequence of vectors are
summable. -/
theorem summable_coord_mul_coord {d : ℕ} {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Summable fun j ↦ ‖b j‖ ^ 2) (i l : Fin d) :
    Summable fun j ↦ b j i * b j l := by
  refine Summable.of_norm_bounded hb fun j ↦ ?_
  rw [norm_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le (b j) i) (PiLp.norm_apply_le (b j) l) (norm_nonneg _) (norm_nonneg _)

/-- The quadratic form of the matrix `∑ j, b j (b j)ᵀ` of a square summable sequence `b` of vectors
is `x ↦ ∑ j, ⟪x, b j⟫²`. -/
theorem hasSum_sq_inner {d : ℕ} {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Summable fun j ↦ ‖b j‖ ^ 2) (x : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun j ↦ (inner ℝ x (b j)) ^ 2) (inner ℝ x (Matrix.toEuclideanLin (Matrix.of fun i l ↦ ∑' j, b j i * b j l) x)) := by
  simp only [inner_toEuclideanLin_self_eq_sum, Matrix.of_apply]
  have h := hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := Finset.univ) fun l _ ↦
    ((summable_coord_mul_coord hb i l).hasSum.mul_left (x i)).mul_right (x l)
  refine h.congr_fun fun j ↦ ?_
  have hin : inner ℝ x (b j) = ∑ i, x i * b j i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hin, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- If rows `b n` of vectors in `ℝᵈ` have finite support, converge pointwise to `b₀`, and their
second-moment matrices `∑'_j b n j b n jᵀ` converge entrywise to `C`, then `∑_j ‖b₀ j‖² < ∞`
and `C - ∑_j b₀ j b₀ jᵀ` is positive semidefinite. -/
theorem summable_norm_sq_and_posSemidef_of_tendsto_coeffs {d : ℕ}
    (b : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (b₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ)
    (hb_fin : ∀ n, ∃ N, ∀ j ≥ N, b n j = 0)
    (hb_lim : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (hC : ∀ i k, Tendsto (fun n => ∑' j, b n j i * b n j k) atTop (𝓝 (C i k))) :
    Summable (fun j => ‖b₀ j‖ ^ 2) ∧
      (C - Matrix.of fun i k => ∑' j, b₀ j i * b₀ j k).PosSemidef := by
  have hbsum (n : ℕ) : Summable fun j ↦ ‖b n j‖ ^ 2 := by
    obtain ⟨N, hN⟩ := hb_fin n
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    rw [hN j (by simpa using hj)]
    simp
  -- the quadratic form of `C` bounds the partial sums of the squares
  have hle (x : EuclideanSpace ℝ (Fin d)) (J : Finset ℕ) :
      ∑ j ∈ J, (inner ℝ x (b₀ j)) ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin C x) := by
    have h1 : Tendsto (fun n ↦ ∑ j ∈ J, (inner ℝ x (b n j)) ^ 2) atTop (𝓝 (∑ j ∈ J, (inner ℝ x (b₀ j)) ^ 2)) :=
      tendsto_finsetSum _ fun j _ ↦ (tendsto_const_nhds.inner (hb_lim j)).pow 2
    have h2 : Tendsto (fun n ↦ inner ℝ x (Matrix.toEuclideanLin (Matrix.of fun i l ↦ ∑' j, b n j i * b n j l) x)) atTop
        (𝓝 (inner ℝ x (Matrix.toEuclideanLin C x))) := by
      simp only [inner_toEuclideanLin_self_eq_sum, Matrix.of_apply]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun l _ ↦ ((hC i l).const_mul _).mul_const _
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ sum_le_hasSum J (fun j _ ↦ sq_nonneg _) (hasSum_sq_inner (hbsum n) x)
  have hs : Summable fun j ↦ ‖b₀ j‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    refine summable_sum fun i _ ↦ summable_of_sum_le (fun j ↦ sq_nonneg _)
      (c := inner ℝ (EuclideanSpace.single i 1) (Matrix.toEuclideanLin C (EuclideanSpace.single i 1))) fun J ↦ ?_
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (hle (EuclideanSpace.single i 1) J)
    simp [EuclideanSpace.inner_single_left]
  refine ⟨hs, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i k ↦ ?_) fun x ↦ ?_⟩
  · have hC' : C k i = C i k := tendsto_nhds_unique (hC k i) ((hC i k).congr fun n ↦ tsum_congr fun j ↦ mul_comm _ _)
    simp only [Matrix.sub_apply, Matrix.of_apply, star_trivial, hC', mul_comm (b₀ _ k)]
  · have h : 0 ≤ inner ℝ (WithLp.toLp 2 x)
        (Matrix.toEuclideanLin (C - Matrix.of fun i k ↦ ∑' j, b₀ j i * b₀ j k) (WithLp.toLp 2 x)) := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]
      exact sub_nonneg.2 (hasSum_le_of_sum_le (hasSum_sq_inner hs _) (hle _))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h

end Kallenberg.Internal.Exchangeability
