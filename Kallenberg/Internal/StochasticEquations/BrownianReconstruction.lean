/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.CanonicalWeakSolutions
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.StochasticEquations.MeasurableStochasticIntegrals
public import Kallenberg.Internal.StochasticEquations.SolutionSpaceTransfer
public import Kallenberg.Internal.StochasticEquations.WienerMeasure
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths
public import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks
public import Kallenberg.BrownianCalculus.TimeChange
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Topology.Instances.Matrix
public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # The driving Brownian motion as a functional of the law, the path and a randomization

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`.

* `regularizedInverse`, `exists_rowProjection`: the regularized inverses of a rectangular matrix,
  and the projection on its row space.
* `isFiltrationBrownianVec_of_orthonormal_rows`, `exists_isStochasticIntegral_of_rows`: rotations of
  a Brownian motion, and integrals for them.
* `exists_isSemimartingaleIntegral_solution`: integrals with respect to a solution of a stochastic
  equation.
* `exists_measurable_functional_of_tendsto`: limits of such integrals are measurable functions of
  the law and the path of the solution.
* `isSDESolution_joinPath`: a solution and an independent Brownian motion solve one equation, with
  block coefficients.
* `exists_rotation_functional`, `exists_model_functional`: the driving Brownian motion on an
  extension, as a functional.
* `exists_measurable_brownian_of_isLocalMartingaleProblemLaw`: the target. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open Kallenberg.Internal.StochasticCalculus (measurable_section_of_isStronglyProgressive)
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Regularized inverses of rectangular matrices -/

section RegularizedInverse

open Matrix

variable {d r : ℕ}

/-- The regularized inverse `V' (V V' + ε 1)⁻¹` of a rectangular matrix `V`. -/
noncomputable def regularizedInverse (ε : ℝ) (V : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin r) (Fin d) ℝ :=
  Vᵀ * (V * Vᵀ + ε • 1)⁻¹

private lemma isUnit_det_regularizedSquare {ε : ℝ} (hε : 0 < ε) (V : Matrix (Fin d) (Fin r) ℝ) : IsUnit (V * Vᵀ + ε • 1).det := by
  have h1 : (V * Vᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.posSemidef_self_mul_conjTranspose V : (V * Vᴴ).PosSemidef)
  have h2 : (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hε)
  exact isUnit_iff_ne_zero.2 h2.det_pos.ne'

private lemma regularized_energy {ε : ℝ} (hε : 0 < ε) (V : Matrix (Fin d) (Fin r) ℝ) (y : Fin d → ℝ) :
    ∃ u : Fin d → ℝ, regularizedInverse ε V *ᵥ y = Vᵀ *ᵥ u ∧
      (Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u) + ε * (u ⬝ᵥ u) = y ⬝ᵥ u := by
  refine ⟨(V * Vᵀ + ε • 1)⁻¹ *ᵥ y, by rw [regularizedInverse, Matrix.mulVec_mulVec], ?_⟩
  have h1 : (V * Vᵀ + ε • 1) *ᵥ ((V * Vᵀ + ε • 1)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_regularizedSquare hε V), Matrix.one_mulVec]
  generalize (V * Vᵀ + ε • 1)⁻¹ *ᵥ y = u at h1 ⊢
  rw [← h1, Matrix.add_mulVec, add_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma sq_le_dotProduct_self {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : x k ^ 2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun k ↦ x k * x k) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k)

private lemma dotProduct_le_weighted {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : Fin n → ℝ) : x ⬝ᵥ y ≤ ε * (y ⬝ᵥ y) + (4 * ε)⁻¹ * (x ⬝ᵥ x) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h : ε * (y k * y k) + (4 * ε)⁻¹ * (x k * x k) - x k * y k = ε * (y k - (2 * ε)⁻¹ * x k) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hε.le (sq_nonneg (y k - (2 * ε)⁻¹ * x k))]

private lemma regularizedInverse_mulVec_sq_le {ε : ℝ} (hε : 0 < ε) (V : Matrix (Fin d) (Fin r) ℝ) (y : Fin d → ℝ) (k : Fin r) :
    (regularizedInverse ε V *ᵥ y) k ^ 2 ≤ (4 * ε)⁻¹ * (y ⬝ᵥ y) := by
  obtain ⟨u, hu, h⟩ := regularized_energy hε V y
  rw [hu]
  linarith [sq_le_dotProduct_self (Vᵀ *ᵥ u) k, dotProduct_le_weighted hε y u]

/-- The entries of the regularized inverse are bounded, by a constant that does not depend on the
matrix. -/
theorem abs_regularizedInverse_le {ε : ℝ} (hε : 0 < ε) (V : Matrix (Fin d) (Fin r) ℝ) (k : Fin r) (i : Fin d) :
    |regularizedInverse ε V k i| ≤ 1 + (4 * ε)⁻¹ := by
  have h := regularizedInverse_mulVec_sq_le hε V (Pi.single i 1) k
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Pi.single_eq_same, mul_one] at h
  have h0 : 0 < (4 * ε)⁻¹ := by positivity
  change (regularizedInverse ε V k i) ^ 2 ≤ _ at h
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

/-- The entries of `G V`, for the regularized inverse `G` of `V`, are bounded by `1`. -/
theorem abs_regularizedInverse_mul_le_one {ε : ℝ} (hε : 0 < ε) (V : Matrix (Fin d) (Fin r) ℝ) (k l : Fin r) :
    |(regularizedInverse ε V * V) k l| ≤ 1 := by
  obtain ⟨u, hu, h⟩ := regularized_energy hε V (V *ᵥ Pi.single l 1)
  have h1 : (regularizedInverse ε V * V) k l = (Vᵀ *ᵥ u) k := by
    rw [← hu, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  have h2 : (V *ᵥ Pi.single l 1) ⬝ᵥ u = (Pi.single l 1 : Fin r → ℝ) ⬝ᵥ (Vᵀ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h2, single_one_dotProduct] at h
  have h3 : 0 ≤ ε * (u ⬝ᵥ u) := mul_nonneg hε.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have h4 := sq_le_dotProduct_self (Vᵀ *ᵥ u) k
  have h5 := sq_le_dotProduct_self (Vᵀ *ᵥ u) l
  rw [h1]
  exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one

/-- The regularized inverse is a continuous function of the matrix. -/
theorem continuous_regularizedInverse {ε : ℝ} (hε : 0 < ε) :
    Continuous (regularizedInverse ε : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin r) (Fin d) ℝ) := by
  have hB : Continuous fun V : Matrix (Fin d) (Fin r) ℝ ↦ V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by fun_prop
  refine continuous_id.matrix_transpose.matrix_mul (continuous_iff_continuousAt.2 fun V ↦ ?_)
  refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) hB.continuousAt
  simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ (isUnit_det_regularizedSquare hε V).ne_zero

private lemma exists_normal_equation (V : Matrix (Fin d) (Fin r) ℝ) (w : Fin r → ℝ) : ∃ u : Fin d → ℝ, (V * Vᵀ) *ᵥ u = V *ᵥ w := by
  have h1 : LinearMap.range (V * Vᵀ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Vᵀ *ᵥ u, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  have h2 := Submodule.eq_of_le_of_finrank_eq h1 (Matrix.rank_self_mul_transpose V)
  have h3 : V *ᵥ w ∈ LinearMap.range (V * Vᵀ).mulVecLin := h2 ▸ ⟨w, rfl⟩
  exact h3

private lemma tendsto_regularizedInverse_mul (V : Matrix (Fin d) (Fin r) ℝ) (w : Fin r → ℝ) (u : Fin d → ℝ)
    (hu : (V * Vᵀ) *ᵥ u = V *ᵥ w) (k : Fin r) :
    Tendsto (fun n : ℕ ↦ ((regularizedInverse (1 / ((n : ℝ) + 1)) V * V) *ᵥ w) k) atTop (𝓝 ((Vᵀ *ᵥ u) k)) := by
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h1 (n : ℕ) : ((regularizedInverse (1 / ((n : ℝ) + 1)) V * V) *ᵥ w) k =
      (Vᵀ *ᵥ u) k - 1 / ((n : ℝ) + 1) * (regularizedInverse (1 / ((n : ℝ) + 1)) V *ᵥ u) k := by
    have h2 : V *ᵥ w = (V * Vᵀ + (1 / ((n : ℝ) + 1)) • 1) *ᵥ u - (1 / ((n : ℝ) + 1)) • u := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, add_sub_cancel_right]
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, regularizedInverse, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_det_regularizedSquare (hε n) V), Matrix.mul_one, Matrix.mulVec_smul]
    rfl
  simp only [h1]
  have h3 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * (regularizedInverse (1 / ((n : ℝ) + 1)) V *ᵥ u) k) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1) * (u ⬝ᵥ u))) atTop (𝓝 0) := by
      have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u ⬝ᵥ u)
      rw [zero_mul] at h5
      simpa using h5.sqrt
    refine squeeze_zero_norm (fun n ↦ ?_) h4
    refine Real.abs_le_sqrt ?_
    have h6 := regularizedInverse_mulVec_sq_le (hε n) V u k
    have h7 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h0 := hε n
    generalize 1 / ((n : ℝ) + 1) = ε at h6 h0 ⊢
    rw [mul_pow]
    calc ε ^ 2 * _ ≤ ε ^ 2 * ((4 * ε)⁻¹ * (u ⬝ᵥ u)) := by gcongr
      _ = ε * (u ⬝ᵥ u) / 4 := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg h0.le h7]
  simpa using h3.const_sub ((Vᵀ *ᵥ u) k)

/-- The orthogonal projection of `ℝ^r` on the row space of a matrix `V`, as the limit of `G V` for
the regularized inverses `G` of `V`. The function `V ↦ P` is measurable, `P = P' = P²` and
`V P = V`. -/
theorem exists_rowProjection (d r : ℕ) :
    ∃ p : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ, Measurable p ∧
      (∀ V k l, Tendsto (fun n : ℕ ↦ (regularizedInverse (1 / ((n : ℝ) + 1)) V * V) k l) atTop (𝓝 (p V k l))) ∧
        (∀ V, (p V)ᵀ = p V) ∧ (∀ V, p V * p V = p V) ∧ ∀ V, V * p V = V := by
  choose u hu using fun (V : Matrix (Fin d) (Fin r) ℝ) (l : Fin r) ↦ exists_normal_equation V (Pi.single l 1)
  let p : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ := fun V ↦ Matrix.of fun k l ↦ (Vᵀ *ᵥ u V l) k
  have hp (V k l) : Tendsto (fun n : ℕ ↦ (regularizedInverse (1 / ((n : ℝ) + 1)) V * V) k l) atTop (𝓝 (p V k l)) := by
    have h := tendsto_regularizedInverse_mul V (Pi.single l 1) (u V l) (hu V l) k
    simp only [Matrix.mulVec_single_one] at h
    exact h
  have hpc (V l) : p V *ᵥ Pi.single l 1 = Vᵀ *ᵥ u V l := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hVp (V) : V * p V = V := by
    refine Matrix.ext_of_mulVec_single fun l ↦ ?_
    rw [← Matrix.mulVec_mulVec, hpc, Matrix.mulVec_mulVec, hu]
  have hpt (V) : (p V)ᵀ = p V := by
    ext k l
    refine tendsto_nhds_unique (hp V l k) ((hp V k l).congr fun n ↦ ?_)
    have h1 : (regularizedInverse (1 / ((n : ℝ) + 1)) V * V)ᵀ = regularizedInverse (1 / ((n : ℝ) + 1)) V * V := by
      rw [regularizedInverse, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_assoc]
    exact (congrFun (congrFun h1 l) k).trans rfl
  refine ⟨p, ?_, hp, hpt, fun V ↦ ?_, hVp⟩
  · refine measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun l ↦ ?_
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) V ↦ (regularizedInverse (1 / ((n : ℝ) + 1)) V * V) k l) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun V ↦ hp V k l)
    exact (((continuous_regularizedInverse (by positivity)).matrix_mul continuous_id).matrix_elem k l).measurable
  · refine Matrix.ext_of_mulVec_single fun l ↦ ?_
    rw [← Matrix.mulVec_mulVec, hpc]
    ext k
    have h1 := tendsto_regularizedInverse_mul V (Vᵀ *ᵥ u V l) (u V l) (by rw [Matrix.mulVec_mulVec]) k
    refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ (hp V k j).mul_const ((Vᵀ *ᵥ u V l) j)) h1

end RegularizedInverse

/-! ### Stochastic integrals: sums, chain rule, rotations of a Brownian motion -/

section Integrals

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isSemimartingaleIntegrand_of_isMartingaleIntegrand {M V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsMartingaleIntegrand 𝓕 P M V) : IsSemimartingaleIntegrand 𝓕 P M V :=
  ⟨M, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hM, hV,
    Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive hV.isStronglyProgressive⟩

private lemma isSemimartingaleIntegral_of_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) : IsSemimartingaleIntegral 𝓕 P M V I :=
  ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕).1 M hI.integrator hI.integrand).2 hI

/-- Used for [kallenberg2021], Lemma 32.8; a case of [kallenberg2021], Lemma 18.14, for continuous
local martingales: if `Y = V · M` and `Z = (U V) · M`, then `Z = U · Y`. -/
theorem isStochasticIntegral_chain (h𝓕 : 𝓕.IsCompleteFor P) {M U V Y Z : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U)
    (hY : IsStochasticIntegral 𝓕 P M V Y) (hZ : IsStochasticIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) Z) :
    IsStochasticIntegral 𝓕 P Y U Z := by
  have hYc := hY.isContinuousLocalMartingale
  have h := Kallenberg.isSemimartingaleIntegral_chain_rule h𝓕 hU
    (isSemimartingaleIntegrand_of_isMartingaleIntegrand hY.integrator hY.integrand) (isSemimartingaleIntegral_of_isStochasticIntegral h𝓕 hY)
  have h1 := h.1.2 (isSemimartingaleIntegrand_of_isMartingaleIntegrand hY.integrator hZ.integrand)
  have h2 := (h.2 h1 Z).2 (isSemimartingaleIntegral_of_isStochasticIntegral h𝓕 hZ)
  have h3 := ((Kallenberg.isSemimartingaleIntegrand_iff h𝓕 (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hYc)
    (Kallenberg.isCovariation_covariation h𝓕 hYc hYc).1 hU).1.1 h1).1
  exact ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕).1 Y hYc h3).1 h2

/-- The integral is linear in the integrator: finite sums. -/
theorem isStochasticIntegral_sum_integrator (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (s : Finset ι) {M I : ι → ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) (h : ∀ i, IsStochasticIntegral 𝓕 P (M i) V (I i)) :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ ∑ i ∈ s, M i t ω) V fun t ω ↦ ∑ i ∈ s, I i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Kallenberg.Internal.BrownianCalculus.isStochasticIntegral_zero_integrator h𝓕 hV
  | insert a s ha ih =>
    have h1 := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrator h𝓕 (h a) ih 1 1
    simpa only [one_mul, Finset.sum_insert ha] using h1

/-- The integral is linear in the integrand: finite sums. -/
theorem isStochasticIntegral_sum_integrand (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Nonempty ι] (s : Finset ι) {M : ℝ≥0 → Ω → ℝ}
    {V I : ι → ℝ≥0 → Ω → ℝ} (h : ∀ i, IsStochasticIntegral 𝓕 P M (V i) (I i)) :
    IsStochasticIntegral 𝓕 P M (fun t ω ↦ ∑ i ∈ s, V i t ω) fun t ω ↦ ∑ i ∈ s, I i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have i := Classical.arbitrary ι
    simpa using Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (h i) (h i) 0 0
  | insert a s ha ih =>
    have h1 := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (h a) ih 1 1
    simpa only [one_mul, Finset.sum_insert ha] using h1

/-- The integral does not change if an initial value is added to the integrator. -/
theorem isStochasticIntegral_add_initial (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ)
    (hV : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ M t ω + ξ ω) V) (hI : IsStochasticIntegral 𝓕 P M V I) :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω + ξ ω) V I := by
  have h1 : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω + ξ ω :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hI.integrator
      (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) hξ).1
  refine ⟨h1, hV, hI.isContinuousLocalMartingale, hI.zero, fun N C hN hC ↦ hI.isCovariation N C hN ?_⟩
  have h2 := Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial_left h𝓕 h1 hN hC (ξ := fun ω ↦ -ξ ω) hξ.neg
  simpa only [add_neg_cancel_right] using h2

/-- If `V` is an integrand of a Brownian coordinate and `U` is progressive with `|U| ≤ C`, then
`U V` is an integrand. -/
private lemma isMartingaleIntegrand_mul (h𝓕 : 𝓕.IsCompleteFor P) {W U V : ℝ≥0 → Ω → ℝ} (hW : IsContinuousLocalMartingale 𝓕 P W)
    (hWc : IsCovariation 𝓕 P W W fun t _ ↦ (t : ℝ)) (hU : IsStronglyProgressive 𝓕 U) {C : ℝ} (hC : ∀ t ω, |U t ω| ≤ C)
    (hV : IsMartingaleIntegrand 𝓕 P W V) : IsMartingaleIntegrand 𝓕 P W fun t ω ↦ U t ω * V t ω := by
  obtain ⟨h1, h2⟩ := (isMartingaleIntegrand_iff_of_isCovariation_coe h𝓕 hW hWc).1 hV
  refine (isMartingaleIntegrand_iff_of_isCovariation_coe h𝓕 hW hWc).2 ⟨hU.mul h1, ?_⟩
  filter_upwards [h2] with ω hω t
  calc ∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ ^ 2 ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal C ^ 2 * ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
        refine lintegral_mono fun s ↦ ?_
        rw [enorm_mul, mul_pow, Real.enorm_eq_ofReal_abs (U s ω)]
        gcongr
        exact hC s ω
    _ = ENNReal.ofReal C ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) (hω t)

/-- Used for [kallenberg2021], Lemma 32.8, after [kallenberg2021], Theorem 19.3 (Lévy), for
integrals: let `W` be a Brownian motion in `ℝ^n` and `R` a progressive process of matrices with
orthonormal rows, `R R' = 1`. Then the process `B^k = ∑_j R^k_j · W^j` is a Brownian motion. -/
theorem isFiltrationBrownianVec_of_orthonormal_rows (h𝓕 : 𝓕.IsCompleteFor P) {r n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hWW : ∀ i j, IsCovariation 𝓕 P (W i) (W j) fun t _ ↦ if i = j then (t : ℝ) else 0) {R K : Fin r → Fin n → ℝ≥0 → Ω → ℝ}
    (hR1 : ∀ k j t ω, |R k j t ω| ≤ 1) (hRR : ∀ k l t ω, ∑ j, R k j t ω * R l j t ω = if k = l then 1 else 0)
    (hK : ∀ k j, IsStochasticIntegral 𝓕 P (W j) (R k j) (K k j)) :
    IsFiltrationBrownianVec 𝓕 P fun t ω ↦ (WithLp.toLp 2 fun k ↦ ∑ j, K k j t ω : EuclideanSpace ℝ (Fin r)) := by
  have hKc (k j) := (hK k j).isContinuousLocalMartingale
  have h0 := Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hS (k : Fin r) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ ∑ j, K k j t ω :=
    (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h𝓕 (hKc k) h0.1
      (fun j ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (h0.2.2 _ (hKc k j))) Finset.univ).1
  have h1 (k l : Fin r) (i j : Fin n) := Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 (hK k i) (hK l j) (hWW i j)
  have h2 (k l : Fin r) (i : Fin n) := Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1
    (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h𝓕 (hKc l) (hKc k i)
      (fun j ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (h1 k l i j)) Finset.univ).2
  have h3 (k l : Fin r) := (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h𝓕 (hKc k) (hS l) (h2 k l) Finset.univ).2
  have hcov (k l : Fin r) : IsCovariation 𝓕 P (fun t ω ↦ ∑ j, K k j t ω) (fun t ω ↦ ∑ j, K l j t ω)
      fun t _ ↦ if k = l then (t : ℝ) else 0 := by
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (h3 k l) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun ω t ↦ ?_)
    have h4 (i : Fin n) : ∑ j, finiteVariationIntegral (fun t ω ↦ R k i t ω * R l j t ω) (fun t _ ↦ if i = j then (t : ℝ) else 0) t ω =
        ∫ s in Set.Ioc 0 t, R k i s ω * R l i s ω ∂lebesgueNNReal := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      · simp only [ite_true]
        exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral t ω
      · simp only [finiteVariationIntegral, ite_eq_right hj.symm, Kallenberg.Internal.Semimartingales.pathIntegral_const_integrator]
    have h5 (i : Fin n) : IntegrableOn (fun s ↦ R k i s ω * R l i s ω) (Set.Ioc 0 t) lebesgueNNReal := by
      refine Measure.integrableOn_of_bounded (M := 1) ?_
        ((measurable_section_of_isStronglyProgressive (hK k i).integrand.isStronglyProgressive ω).mul
        (measurable_section_of_isStronglyProgressive (hK l i).integrand.isStronglyProgressive ω)).aestronglyMeasurable (.of_forall fun s ↦ ?_)
      · rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      · rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hR1 k i s ω) (hR1 l i s ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [h4]
    rw [← integral_finsetSum _ fun i _ ↦ h5 i]
    simp only [hRR]
    rw [← Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq]
    split_ifs
    · rw [(Kallenberg.Internal.StochasticCalculus.pathIntegral_spec Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe.isRightContinuous).2.1 t]
      simp
    · simp [pathIntegral]
  have hBc : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (WithLp.toLp 2 fun k ↦ ∑ j, K k j t ω : EuclideanSpace ℝ (Fin r)) :=
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).2 hS
  refine (Kallenberg.isFiltrationBrownianVec_iff_isCovariation h𝓕 hBc.continuous ?_).2 ⟨hBc.toIsLocalMartingale, hcov⟩
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ (hK k j).zero] with ω hω
  ext k
  simp [hω]

/-- Integrals for the Brownian motion `B^k = ∑_j R^k_j · W^j` of
`isFiltrationBrownianVec_of_orthonormal_rows`: if `V^k` are integrands of the coordinates of `W`,
then `∑_k V^k · B^k = ∑_j (∑_k V^k R^k_j) · W^j`. -/
theorem exists_isStochasticIntegral_of_rows (h𝓕 : 𝓕.IsCompleteFor P) {r n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsContinuousLocalMartingale 𝓕 P (W j)) (hWW : ∀ j, IsCovariation 𝓕 P (W j) (W j) fun t _ ↦ (t : ℝ))
    {R K : Fin r → Fin n → ℝ≥0 → Ω → ℝ} {C : ℝ} (hR1 : ∀ k j t ω, |R k j t ω| ≤ C)
    (hK : ∀ k j, IsStochasticIntegral 𝓕 P (W j) (R k j) (K k j)) {V : Fin r → ℝ≥0 → Ω → ℝ} (hV : ∀ k j, IsMartingaleIntegrand 𝓕 P (W j) (V k))
    (hVp : ∀ k, IsStronglyProgressive 𝓕 (V k)) :
    ∃ J : Fin r → ℝ≥0 → Ω → ℝ, (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ ∑ j, K k j t ω) (V k) (J k)) ∧
      ∀ L : Fin n → ℝ≥0 → Ω → ℝ, (∀ j, IsStochasticIntegral 𝓕 P (W j) (fun t ω ↦ ∑ k, V k t ω * R k j t ω) (L j)) →
        ∀ᵐ ω ∂P, ∀ t, ∑ k, J k t ω = ∑ j, L j t ω := by
  have hT (k : Fin r) (j : Fin n) : IsMartingaleIntegrand 𝓕 P (W j) fun t ω ↦ V k t ω * R k j t ω := by
    have h := isMartingaleIntegrand_mul h𝓕 (hW j) (hWW j) (hK k j).integrand.isStronglyProgressive (hR1 k j) (hV k j)
    simpa only [mul_comm] using h
  choose T hT _ using fun k j ↦ Kallenberg.exists_isStochasticIntegral h𝓕 (hW j) (hT k j)
  refine ⟨fun k t ω ↦ ∑ j, T k j t ω, fun k ↦ isStochasticIntegral_sum_integrator h𝓕 _ (hVp k) fun j ↦
    isStochasticIntegral_chain h𝓕 (hVp k) (hK k j) (hT k j), fun L hL ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have h1 (j : Fin n) : Indistinguishable P (L j) fun _ _ ↦ 0 := by
      have h2 := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (hL j) (hL j) 0 0
      refine Kallenberg.isStochasticIntegral_unique h𝓕 (hL j) ?_
      simpa using h2
    filter_upwards [ae_all_iff.2 h1] with ω h t
    simp [h _ t]
  · have h1 (j : Fin n) := Kallenberg.isStochasticIntegral_unique h𝓕 (isStochasticIntegral_sum_integrand h𝓕 Finset.univ fun k ↦ hT k j) (hL j)
    filter_upwards [ae_all_iff.2 h1] with ω h t
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ h j t

end Integrals

/-! ### Integrals with respect to a solution -/

section Solution

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
  {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Let `X` solve the equation `(σ, b)`, and let `f` be a bounded progressive process in `ℝ^d`. Then
`∑_i f_i · X^i = ∑_j (∑_i f_i σ^i_j(X)) · B^j + ∑_i ∫ f_i b^i(s, X) ds`. -/
theorem exists_isSemimartingaleIntegral_solution (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X) {f : Fin d → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i, IsStronglyProgressive 𝓕 (f i)) {C : ℝ} (hC : ∀ i t ω, |f i t ω| ≤ C) :
    ∃ Y : Fin d → ℝ≥0 → Ω → ℝ, (∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (f i) (Y i)) ∧
      ∀ L : Fin r → ℝ≥0 → Ω → ℝ, (∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ ∑ i, f i t ω * σ t (X ω) i j) (L j)) →
        ∀ᵐ ω ∂P, ∀ t, ∑ i, Y i t ω = ∑ j, L j t ω + ∑ i, ∫ s in Set.Ioc 0 t, f i s ω * b s (X ω) i ∂lebesgueNNReal := by
  obtain ⟨hRC, h𝓕, hB, hXa, hfin, J, hJ, heq⟩ := (isSDESolution_iff hσ hb).1 hX
  obtain ⟨hBc, hBB⟩ := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB
  have hBB' (j : Fin r) : IsCovariation 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ B ω t j) fun t _ ↦ (t : ℝ) := by
    simpa only [ite_true] using hBB j j
  have hbp (i : Fin d) : IsStronglyProgressive 𝓕 fun t ω ↦ b t (X ω) i :=
    isStronglyProgressive_comp_of_isProgressiveFunctional (hb.apply (f := fun v : Fin d → ℝ ↦ v i) (continuous_apply i)) hXa
  have hbi : ∀ᵐ ω ∂P, ∀ t i, IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hfin] with ω hω t i
    refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (hbp i) ω)
      (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hω t))
    exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ‖b s (X ω) i‖ₑ) (Finset.mem_univ i)).trans le_add_self
  have h0 (i : Fin d) : Measurable[𝓕 0] fun ω ↦ X ω 0 i := (measurable_pi_apply i).comp (hXa 0)
  -- the integrals for the martingale parts
  have hTi (i : Fin d) (j : Fin r) := isMartingaleIntegrand_mul h𝓕 (hBc j) (hBB' j) (hf i) (hC i) (hJ i j).integrand
  choose T hT _ using fun i j ↦ Kallenberg.exists_isStochasticIntegral h𝓕 (hBc j) (hTi i j)
  have hI (i : Fin d) : IsStochasticIntegral 𝓕 P (fun t ω ↦ ∑ j, J i j t ω) (f i) fun t ω ↦ ∑ j, T i j t ω :=
    isStochasticIntegral_sum_integrator h𝓕 _ (hf i) fun j ↦ isStochasticIntegral_chain h𝓕 (hf i) (hJ i j) (hT i j)
  have hMc (i : Fin d) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ ∑ j, J i j t ω + X ω 0 i :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 (hI i).integrator
      (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (h0 i)).1
  have hI' (i : Fin d) := isStochasticIntegral_add_initial h𝓕 (h0 i) (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕
    (hMc i) (hf i) (.of_forall fun ω _ ↦ ⟨C, fun s _ ↦ hC i s ω⟩)) (hI i)
  -- the decomposition of the coordinates
  have hprim (ω : Ω) (hω : ∀ t i, IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) lebesgueNNReal) (i : Fin d) :
      (Continuous fun t ↦ ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal) ∧
        LocallyBoundedVariationOn (fun t ↦ ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal) Set.univ := by
    have hv' : ∀ t, IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) (pathVariationMeasure (fun s : ℝ≥0 ↦ (s : ℝ))) := by
      simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using fun t ↦ hω t i
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral]
    exact ⟨Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe hv',
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe.isRightContinuous hv'⟩
  have hdec (i : Fin d) : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ ∑ j, J i j t ω + X ω 0 i)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal :=
    { adapted := fun t ↦ (measurable_pi_apply i).comp (hXa t)
      isContinuousLocalMartingale := hMc i
      adapted_variation := adapted_integral_comp hXa (isStronglyProgressive_coordinate hb i)
      continuous_variation := hbi.mono fun ω hω ↦ (hprim ω hω i).1
      zero_variation := .of_forall fun ω ↦ by simp
      hasLocallyFiniteVariation := hbi.mono fun ω hω ↦ (hprim ω hω i).2
      indistinguishable := heq.mono fun ω hω t ↦ (hω t i).trans (by ring) }
  have hvar (i : Fin d) := Kallenberg.Internal.StochasticCalculus.isVariationIntegrand_of_bounded (hdec i).continuous_variation
    (hdec i).hasLocallyFiniteVariation (hf i) (.of_forall fun ω _ ↦ ⟨C, fun s _ ↦ hC i s ω⟩)
  refine ⟨_, fun i ↦ (Kallenberg.isSemimartingaleIntegral_iff h𝓕 (hdec i) (hI' i) (hvar i)).1, fun L hL ↦ ?_⟩
  have hTL : ∀ᵐ ω ∂P, ∀ j t, ∑ i, T i j t ω = L j t ω := by
    refine ae_all_iff.2 fun j ↦ ?_
    rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · have h2 := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (hL j) (hL j) 0 0
      refine Kallenberg.isStochasticIntegral_unique h𝓕 ?_ (hL j)
      simpa using h2
    · exact Kallenberg.isStochasticIntegral_unique h𝓕 (isStochasticIntegral_sum_integrand h𝓕 Finset.univ fun i ↦ hT i j) (hL j)
  filter_upwards [hTL, hbi] with ω h1 h2 t
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ h1 j t
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Kallenberg.Internal.BrownianCalculus.pathIntegral_density (fun t ↦ h2 t i) ?_
    refine Integrable.bdd_mul (c := C) (h2 t i) (measurable_section_of_isStronglyProgressive (hf i) ω).aestronglyMeasurable
      (.of_forall fun s ↦ hC i s ω)

end Solution

/-! ### A path functional: the integral of the drift -/

section DriftFunctional

variable {d : ℕ}

/-- The integral `∫_0^t g(s, x) ds` of a real progressive functional is given by a measurable map
into the space of continuous paths, on the set of the paths `x` for which it exists. -/
theorem exists_measurable_integral_functional {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} (hg : IsProgressiveFunctional g) :
    ∃ D : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ), Measurable D ∧
      ∀ x, (∀ t, IntegrableOn (fun s ↦ g s x) (Set.Ioc 0 t) lebesgueNNReal) → ∀ t, D x t = ∫ s in Set.Ioc 0 t, g s x ∂lebesgueNNReal := by
  classical
  have hgm : StronglyMeasurable fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ g p.2 p.1 := hg.stronglyMeasurable_uncurry.comp_measurable measurable_swap
  have hgs (x) : Measurable fun s ↦ g s x := hg.stronglyMeasurable_uncurry.measurable.comp (measurable_id.prodMk measurable_const)
  let S : Set C(ℝ≥0, Fin d → ℝ) := {x | ∀ n : ℕ, ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g s x‖ₑ ∂lebesgueNNReal < ∞}
  have hS : MeasurableSet S := by
    have h : S = ⋂ n : ℕ, {x | ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g s x‖ₑ ∂lebesgueNNReal < ∞} := by
      ext x
      simp [S]
    rw [h]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt (Measurable.lintegral_prod_right' hgm.measurable.enorm) measurable_const
  have hSi (x) (hx : x ∈ S) (t : ℝ≥0) : IntegrableOn (fun s ↦ g s x) (Set.Ioc 0 t) lebesgueNNReal := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (hgs x)
      ((lintegral_mono_set (Set.Ioc_subset_Ioc_right hn)).trans_lt (hx n))
  have hc (x) (hx : x ∈ S) : Continuous fun t ↦ ∫ s in Set.Ioc 0 t, g s x ∂lebesgueNNReal := by
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral]
    refine Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe ?_
    simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using hSi x hx
  refine ⟨fun x ↦ if h : x ∈ S then ⟨_, hc x h⟩ else 0, ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_, fun x hx t ↦ ?_⟩
  · have h : (fun x ↦ (if h : x ∈ S then (⟨_, hc x h⟩ : C(ℝ≥0, ℝ)) else 0) t) =
        S.indicator fun x ↦ ∫ s in Set.Ioc 0 t, g s x ∂lebesgueNNReal := by
      funext x
      by_cases hx : x ∈ S
      · rw [dite_eq_left hx, Set.indicator_of_mem hx]
        rfl
      · rw [dite_eq_right hx, Set.indicator_of_notMem hx]
        rfl
    rw [h]
    exact hgm.integral_prod_right'.measurable.indicator hS
  · have h : x ∈ S := fun n ↦ (hx n).2
    simp only [dite_eq_left h]
    rfl

end DriftFunctional

/-! ### Limits of integrals as functionals of the law and the path -/

section LimitFunctional

private lemma tendstoInMeasure_runningSup_sum {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} (s : Finset ι)
    {Z : ι → ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (h : ∀ i, TendstoInMeasure P (fun n ↦ runningSup (Z i n) t) atTop fun _ ↦ 0) :
    TendstoInMeasure P (fun n ↦ runningSup (fun u ω ↦ ∑ i ∈ s, Z i n u ω) t) atTop fun _ ↦ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have h0 (n : ℕ) : {ω : Ω | ε ≤ edist (runningSup (fun (u : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), Z i n u ω) t ω) 0} = ∅ := by
      ext ω
      simp [runningSup, hε.ne']
    simp only [h0, measure_empty, tendsto_const_nhds]
  | insert a s ha ih =>
    refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ ?_)
      (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add (h a) ih)
    refine le_of_eq_of_le (Kallenberg.Internal.StochasticCalculus.runningSup_congr fun u ↦ ?_)
      (Kallenberg.Internal.StochasticCalculus.runningSup_add_le _ _ t ω)
    simp only [Pi.add_apply, Finset.sum_insert ha]

/-- Step for [kallenberg2021], Lemma 32.8, the functional: let `Z` solve the equation `(S, β)`, with
the Brownian motion `W`. If the bounded integrands `f_n` satisfy `|∑_i f_n^i S^i_j| ≤ 1` and
`∑_i f_n^i S^i_j → R_j`, then the process `∑_j R_j(Z) · W^j`, which is the limit of the processes
`∑_i f_n^i(Z) · Z^i - ∫ ∑_i f_n^i β^i(s, Z) ds`, is a measurable function of the law of `Z` and of
`Z`. The function is the same for all solutions. -/
theorem exists_measurable_functional_of_tendsto {D N : ℕ} {S : ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → Matrix (Fin D) (Fin N) ℝ}
    {β : ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → Fin D → ℝ} (hS : IsProgressiveFunctional S) (hβ : IsProgressiveFunctional β)
    {f : ℕ → ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → Fin D → ℝ} (hf : ∀ n, IsProgressiveFunctional (f n)) {C : ℕ → ℝ}
    (hC : ∀ n t z i, |f n t z i| ≤ C n) (h1 : ∀ n t z j, |∑ i, f n t z i * S t z i j| ≤ 1)
    {R : ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → Fin N → ℝ}
    (hR : ∀ t z j, Tendsto (fun n ↦ ∑ i, f n t z i * S t z i j) atTop (𝓝 (R t z j))) :
    ∃ H : ProbabilityMeasure C(ℝ≥0, Fin D → ℝ) × C(ℝ≥0, Fin D → ℝ) → C(ℝ≥0, ℝ), Measurable H ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin N)))
        (Z : Ω → C(ℝ≥0, Fin D → ℝ)) (μ : ProbabilityMeasure C(ℝ≥0, Fin D → ℝ)) (K : Fin N → ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P →
          IsSDESolution S β 𝓕 P W Z → P.map Z = μ →
            (∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ W ω t j) (fun t ω ↦ R t (Z ω) j) (K j)) →
              ∀ᵐ ω ∂P, ∀ t, ∑ j, K j t ω = H (μ, Z ω) t := by
  have hfi (n : ℕ) (i : Fin D) : IsProgressiveFunctional fun t z ↦ f n t z i :=
    (hf n).apply (f := fun v : Fin D → ℝ ↦ v i) (continuous_apply i)
  have hβi (i : Fin D) : IsProgressiveFunctional fun t z ↦ β t z i := hβ.apply (f := fun v : Fin D → ℝ ↦ v i) (continuous_apply i)
  have hSi (i : Fin D) (j : Fin N) : IsProgressiveFunctional fun t z ↦ S t z i j :=
    hS.apply (f := fun M : Matrix (Fin D) (Fin N) ℝ ↦ M i j) (continuous_id.matrix_elem i j)
  have hg (n : ℕ) : IsProgressiveFunctional fun t z ↦ ∑ i, f n t z i * β t z i :=
    IsStronglyProgressive.finsetSum fun i _ ↦ IsStronglyProgressive.mul (hfi n i) (hβi i)
  have hfS (n : ℕ) (j : Fin N) : IsProgressiveFunctional fun t z ↦ ∑ i, f n t z i * S t z i j :=
    IsStronglyProgressive.finsetSum fun i _ ↦ IsStronglyProgressive.mul (hfi n i) (hSi i j)
  choose F hFm hF using fun n ↦ exists_measurable_functional_isSemimartingaleIntegral.{u} hS hβ (hf n)
  choose A hAm hA using fun n ↦ exists_measurable_integral_functional (hg n)
  obtain ⟨H, hHm, hH⟩ := exists_measurable_limit_functional.{u, 0} (fun n p ↦ F n p - A n p.2) fun n ↦
    ContinuousMap.measurable_iff_eval.2 fun t ↦ ((measurable_eval t).comp (hFm n)).sub ((measurable_eval t).comp ((hAm n).comp measurable_snd))
  refine ⟨H, hHm, fun Ω m P 𝓕 W Z μ K hP hZ hμ hK ↦ ?_⟩
  obtain ⟨hRC, h𝓕, hW, hZa, hfin, -⟩ := (isSDESolution_iff hS hβ).1 hZ
  have hWc := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hW).1
  have hZm : Measurable Z := measurable_of_adapted_eval hZa
  -- the approximating integrals
  have hp {g : ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → ℝ} (hg : IsProgressiveFunctional g) : IsStronglyProgressive 𝓕 fun t ω ↦ g t (Z ω) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hg hZa
  choose L hL _ using fun (n : ℕ) (j : Fin N) ↦ Kallenberg.exists_isStochasticIntegral h𝓕 (hWc j)
    (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hWc j) (hp (hfS n j))
      (.of_forall fun ω _ ↦ ⟨1, fun s _ ↦ h1 n s (Z ω) j⟩))
  have hFL (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (F n (μ, Z ω) - A n (Z ω)) t = ∑ j, L n j t ω := by
    obtain ⟨Y, hY, hYL⟩ := exists_isSemimartingaleIntegral_solution hS hβ hZ (f := fun i t ω ↦ f n t (Z ω) i) (fun i ↦ hp (hfi n i))
      fun i t ω ↦ hC n t (Z ω) i
    filter_upwards [hYL (L n) (hL n), hF n Ω m P 𝓕 W Z μ Y hP hZ hμ hY, hfin] with ω h2 h3 h4 t
    have h5 (i : Fin D) (t : ℝ≥0) : IntegrableOn (fun s ↦ f n s (Z ω) i * β s (Z ω) i) (Set.Ioc 0 t) lebesgueNNReal := by
      have h6 : IntegrableOn (fun s ↦ β s (Z ω) i) (Set.Ioc 0 t) lebesgueNNReal := by
        refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (hp (hβi i)) ω)
          (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (h4 t))
        exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ‖β s (Z ω) i‖ₑ) (Finset.mem_univ i)).trans le_add_self
      exact Integrable.bdd_mul (c := C n) h6 (measurable_section_of_isStronglyProgressive (hp (hfi n i)) ω).aestronglyMeasurable
        (.of_forall fun s ↦ hC n s (Z ω) i)
    rw [ContinuousMap.sub_apply, ← h3 t, h2 t, hA n (Z ω) (fun t ↦ integrable_finsetSum _ fun i _ ↦ h5 i t) t,
      integral_finsetSum _ fun i _ ↦ h5 i t, add_sub_cancel_right]
  -- a version of the limit with continuous paths
  have hKc (j : Fin N) := (hK j).isContinuousLocalMartingale
  have h0 := Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hKs : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ ∑ j, K j t ω :=
    (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h𝓕 hKc h0.1
      (fun j ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (h0.2.2 _ (hKc j))) Finset.univ).1
  obtain ⟨K', hK'a, hK'c, hKK'⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hKs.stronglyAdapted hKs.continuous
  have hlim (t : ℝ≥0) := tendstoInMeasure_runningSup_sum (P := P) Finset.univ (Z := fun j n u ω ↦ L n j u ω - K j u ω) (t := t) fun j ↦
    (Kallenberg.tendstoInMeasure_runningSup_integral h𝓕 (X := fun t ω ↦ W ω t j) (U := fun _ _ ↦ 1)
      (isSemimartingaleIntegrand_of_isMartingaleIntegrand (hWc j) (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hWc j)
        (isStronglyProgressive_const 𝓕 (1 : ℝ)) (.of_forall fun _ _ ↦ ⟨1, fun _ _ ↦ by simp⟩)))
      (hK j).integrand.isStronglyProgressive (fun n ↦ hp (hfS n j)) (.of_forall fun ω s ↦ hR s (Z ω) j)
      (.of_forall fun ω n s ↦ h1 n s (Z ω) j)).2.2 _ _ (isSemimartingaleIntegral_of_isStochasticIntegral h𝓕 (hK j))
      (fun n ↦ isSemimartingaleIntegral_of_isStochasticIntegral h𝓕 (hL n j)) t
  have hfinal := hH Ω m P Z μ (fun ω ↦ ⟨fun t ↦ K' t ω, hK'c ω⟩) hZm hμ
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hK'a t).measurable.mono (𝓕.le t) le_rfl) fun t ↦ by
      refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ ?_) (hlim t)
      filter_upwards [hFL n, hKK'] with ω h2 h3
      refine le_of_eq (iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_)
      change ‖(F n (μ, Z ω) - A n (Z ω)) s - K' s ω‖ₑ = _
      rw [h2 s, ← h3 s, ← Finset.sum_sub_distrib]
  filter_upwards [hfinal, hKK'] with ω h2 h3 t
  rw [h2, h3 t]
  rfl

end LimitFunctional

/-! ### Joint paths and block coefficients -/

section Blocks

open Matrix

variable {d r : ℕ}

/-- The first `d` coordinates of a path in `ℝ^{d + r}`. -/
def leftPath (z : C(ℝ≥0, Fin (d + r) → ℝ)) : C(ℝ≥0, Fin d → ℝ) :=
  ⟨fun t i ↦ z t (Fin.castAdd r i), continuous_pi fun _ ↦ (continuous_apply _).comp z.continuous⟩

/-- The path `(x, y)` in `ℝ^{d + r}`, for a path `x` in `ℝ^d` and a path `y` in `ℝ^r`. -/
def joinPath (p : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) : C(ℝ≥0, Fin (d + r) → ℝ) :=
  ⟨fun t ↦ Fin.append (p.1 t) (p.2 t).ofLp, continuous_pi fun i ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply i).comp p.1.continuous
    · simp only [Fin.append_right]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp p.2.continuous⟩

/-- The first `d` coordinates of the path `(x, y)` are those of `x`. -/
theorem joinPath_castAdd (p : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) (i : Fin d) :
    joinPath p t (Fin.castAdd r i) = p.1 t i := Fin.append_left _ _ i

/-- The last `r` coordinates of the path `(x, y)` are those of `y`. -/
theorem joinPath_natAdd (p : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) (k : Fin r) :
    joinPath p t (Fin.natAdd d k) = p.2 t k := Fin.append_right _ _ k

/-- The path `x` is the first component of the path `(x, y)`. -/
theorem leftPath_joinPath (p : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) : leftPath (joinPath p) = p.1 := by
  ext t i
  exact joinPath_castAdd p t i

/-- The path `(x, y)` is a measurable function of `x` and `y`. -/
theorem measurable_joinPath : Measurable (joinPath : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin (d + r) → ℝ)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_pi_iff.2 fun i ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · simp only [joinPath_castAdd]
    exact (measurable_pi_apply i).comp ((measurable_eval t).comp measurable_fst)
  · simp only [joinPath_natAdd]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp ((measurable_eval t).comp measurable_snd)

private lemma measurable_matrix_of_apply {α : Type*} {mα : MeasurableSpace α} {g : α → Matrix (Fin d) (Fin r) ℝ}
    (h : ∀ i j, Measurable fun a ↦ g a i j) : Measurable g := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ h i j

/-- A progressive functional of the first `d` coordinates is progressive. -/
theorem isProgressiveFunctional_leftPath {F : Type*} [TopologicalSpace F] {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → F} (hg : IsProgressiveFunctional g) :
    IsProgressiveFunctional fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ g t (leftPath z) :=
  isStronglyProgressive_comp_of_isProgressiveFunctional hg fun t ↦
    measurable_pi_of_measurable_apply fun i ↦ (measurable_pi_apply (Fin.castAdd r i)).comp (measurable_eval_evalFiltration t)

/-- A measurable function of a progressive functional with values in a space of matrices is
progressive. -/
theorem isProgressiveFunctional_comp_measurable {D : ℕ} {F : Type*} [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [OpensMeasurableSpace F] {g : ℝ≥0 → C(ℝ≥0, Fin D → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    (hg : IsProgressiveFunctional g) {φ : Matrix (Fin d) (Fin r) ℝ → F} (hφ : Measurable φ) :
    IsProgressiveFunctional fun t z ↦ φ (g t z) := by
  intro t
  have h : Measurable[Subtype.instMeasurableSpace.prod (evalFiltration (Fin D → ℝ) t)]
      fun p : Set.Iic t × C(ℝ≥0, Fin D → ℝ) ↦ g p.1 p.2 :=
    measurable_matrix_of_apply fun i j ↦
      ((hg.apply (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j) (continuous_id.matrix_elem i j)) t).measurable
  exact (hφ.comp h).stronglyMeasurable

/-- The matrix with the diagonal blocks `V` and `1`. -/
def blockMatrix (V : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin (d + r)) (Fin (r + r)) ℝ :=
  Fin.append (fun i ↦ Fin.append (V i) 0) fun k ↦ Fin.append 0 ((1 : Matrix (Fin r) (Fin r) ℝ) k)

private lemma blockMatrix_11 (V : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) : blockMatrix V (Fin.castAdd r i) (Fin.castAdd r j) = V i j :=
  (congrFun (Fin.append_left _ _ i) _).trans (Fin.append_left _ _ j)

private lemma blockMatrix_12 (V : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) : blockMatrix V (Fin.castAdd r i) (Fin.natAdd r j) = 0 :=
  (congrFun (Fin.append_left _ _ i) _).trans (Fin.append_right _ _ j)

private lemma blockMatrix_21 (V : Matrix (Fin d) (Fin r) ℝ) (k : Fin r) (j : Fin r) : blockMatrix V (Fin.natAdd d k) (Fin.castAdd r j) = 0 :=
  (congrFun (Fin.append_right _ _ k) _).trans (Fin.append_left _ _ j)

private lemma blockMatrix_22 (V : Matrix (Fin d) (Fin r) ℝ) (k : Fin r) (j : Fin r) :
    blockMatrix V (Fin.natAdd d k) (Fin.natAdd r j) = if k = j then 1 else 0 :=
  ((congrFun (Fin.append_right _ _ k) _).trans (Fin.append_right _ _ j)).trans Matrix.one_apply

private lemma continuous_blockMatrix : Continuous (blockMatrix : Matrix (Fin d) (Fin r) ℝ → _) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i <;> refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simpa only [blockMatrix_11, id] using continuous_id.matrix_elem i j
  · simpa only [blockMatrix_12] using continuous_const
  · simpa only [blockMatrix_21] using continuous_const
  · simpa only [blockMatrix_22] using continuous_const

private lemma continuous_append_zero : Continuous fun v : Fin d → ℝ ↦ (Fin.append v 0 : Fin (d + r) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · simpa only [Fin.append_left] using continuous_apply i
  · simpa only [Fin.append_right] using continuous_const

/-- For a symmetric projection `p`, the matrix `(p, 1 - p)` has orthonormal rows, and its entries
are bounded by `1`. -/
private lemma append_projection {p : Matrix (Fin r) (Fin r) ℝ} (h1 : pᵀ = p) (h2 : p * p = p) :
    (∀ k l, ∑ j, (Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j * (Fin.append (p l) ((1 - p) l) : Fin (r + r) → ℝ) j =
      if k = l then 1 else 0) ∧ ∀ k j, |(Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j| ≤ 1 := by
  have h3 (k l : Fin r) : ∑ j, (Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j * (Fin.append (p l) ((1 - p) l) : Fin (r + r) → ℝ) j =
      if k = l then 1 else 0 := by
    have h4 : p * pᵀ + (1 - p) * (1 - p)ᵀ = 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2]
      simp
    have h5 := congrFun (congrFun h4 k) l
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply] at h5
    rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right, Matrix.transpose_apply] using h5
  refine ⟨h3, fun k j ↦ ?_⟩
  have h4 := h3 k k
  rw [ite_eq_left rfl] at h4
  have h5 := Finset.single_le_sum (f := fun j ↦ (Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j *
    (Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
  rw [h4] at h5
  exact abs_le_of_sq_le_sq (by rw [sq, one_pow]; exact h5) zero_le_one

/-- The integrand `(G, q)` composed with the block matrix is `(G V, q)`. -/
private lemma sum_append_mul_blockMatrix (V : Matrix (Fin d) (Fin r) ℝ) (G : Matrix (Fin r) (Fin d) ℝ) (q : Matrix (Fin r) (Fin r) ℝ) (k : Fin r)
    (j : Fin (r + r)) : ∑ i, (Fin.append (G k) (q k) : Fin (d + r) → ℝ) i * blockMatrix V i j = (Fin.append ((G * V) k) (q k) : Fin (r + r) → ℝ) j := by
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [Fin.append_left, blockMatrix_11, blockMatrix_21, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mul_apply]
  · simp only [Fin.append_left, Fin.append_right, blockMatrix_12, blockMatrix_22, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- If `V p = V`, then `V (p, 1 - p) = (V, 0)`. -/
private lemma sum_mul_append (V : Matrix (Fin d) (Fin r) ℝ) {p : Matrix (Fin r) (Fin r) ℝ} (h : V * p = V) (i : Fin d) (j : Fin (r + r)) :
    ∑ k, V i k * (Fin.append (p k) ((1 - p) k) : Fin (r + r) → ℝ) j = (Fin.append (V i) 0 : Fin (r + r) → ℝ) j := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [Fin.append_left]
    exact (Matrix.mul_apply).symm.trans (congrFun (congrFun h i) j)
  · simp only [Fin.append_right]
    refine (Matrix.mul_apply (M := V) (N := 1 - p)).symm.trans ?_
    rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
    rfl

end Blocks

/-! ### Brownian motions: pull-back and pairs -/

section PullbackBrownian

/-- Let `W` be a Brownian motion for `𝓡` under the law of `π`. Then `W ∘ π` is a Brownian motion for
the filtration `π⁻¹ 𝓡`. -/
theorem isFiltrationBrownianVec_comap {Ω T : Type*} {m : MeasurableSpace Ω} {mT : MeasurableSpace T} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓡 : Filtration ℝ≥0 mT} {r : ℕ} {π : Ω → T} (hπ : Measurable π) {W : ℝ≥0 → T → EuclideanSpace ℝ (Fin r)}
    (hB : IsFiltrationBrownianVec 𝓡 (P.map π) W) : IsFiltrationBrownianVec (𝓡.comap π hπ) P fun t ω ↦ W t (π ω) := by
  have hprob : IsProbabilityMeasure (P.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hBa := hB.hasIndepFutureIncrements.adapted
  have hBm (t : ℝ≥0) : Measurable (W t) := (hBa t).mono (𝓡.le t) le_rfl
  refine ⟨Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving ⟨hπ, rfl⟩ hBm hB.isBrownianVec, fun t A hA ↦ ⟨_, hBa t hA, rfl⟩,
    fun s ↦ ?_⟩
  rw [Indep_iff]
  rintro _ _ ⟨S, hS, rfl⟩ ⟨A, hA, rfl⟩
  have hm : Measurable fun y (t : ℝ≥0) ↦ W (s + t) y - W s y := measurable_pi_iff.2 fun t ↦ (hBm _).sub (hBm _)
  have h := (Indep_iff _ _ _).1 (hB.hasIndepFutureIncrements.indep s) _ _ ⟨S, hS, rfl⟩ hA
  rw [Measure.map_apply hπ ((hm hS).inter (𝓡.le s _ hA)), Measure.map_apply hπ (hm hS), Measure.map_apply hπ (𝓡.le s _ hA)] at h
  exact h

/-- Used for [kallenberg2021], Lemma 32.8, after [kallenberg2021], Theorem 19.3 (Lévy): two Brownian
motions for the same filtration with covariations `0` form one Brownian motion. -/
theorem isFiltrationBrownianVec_append {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {r : ℕ} {B Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} (hB : IsFiltrationBrownianVec 𝓕 P B)
    (hY : IsFiltrationBrownianVec 𝓕 P Y) (hBY : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ Y t ω j) fun _ _ ↦ 0) :
    IsFiltrationBrownianVec 𝓕 P fun t ω ↦ (WithLp.toLp 2 (Fin.append (B t ω).ofLp (Y t ω).ofLp) : EuclideanSpace ℝ (Fin (r + r))) := by
  obtain ⟨hBc, hBB⟩ := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB
  obtain ⟨hYc, hYY⟩ := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hY
  have hc : IsContinuousLocalMartingale 𝓕 P
      fun t ω ↦ (WithLp.toLp 2 (Fin.append (B t ω).ofLp (Y t ω).ofLp) : EuclideanSpace ℝ (Fin (r + r))) := by
    refine (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).2 fun i ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [Fin.append_left] using hBc i
    · simpa only [Fin.append_right] using hYc i
  refine (Kallenberg.isFiltrationBrownianVec_iff_isCovariation h𝓕 hc.continuous ?_).2 ⟨hc.toIsLocalMartingale, fun i j ↦ ?_⟩
  · filter_upwards [Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hB.isBrownianVec,
      Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hY.isBrownianVec] with ω h1 h2
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · refine (Fin.append_left _ _ i).trans ?_
      rw [h1]
      rfl
    · refine (Fin.append_right _ _ i).trans ?_
      rw [h2]
      rfl
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simpa only [Fin.append_left, Fin.castAdd_inj] using hBB i j
    · have h : Fin.castAdd r i ≠ Fin.natAdd r j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simpa only [Fin.append_left, Fin.append_right, h, ite_false] using hBY i j
    · have h : Fin.natAdd r i ≠ Fin.castAdd r j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simpa only [Fin.append_left, Fin.append_right, h, ite_false] using Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (hBY j i)
    · simpa only [Fin.append_right, Fin.natAdd_inj] using hYY i j

end PullbackBrownian

/-! ### The joint equation -/

section JointEquation

variable {d r : ℕ}

/-- The path `(b, y)` in `ℝ^{r + r}`, for two paths `b` and `y` in `ℝ^r`. -/
def pairPath (b y : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) : C(ℝ≥0, EuclideanSpace ℝ (Fin (r + r))) :=
  ⟨fun t ↦ WithLp.toLp 2 (Fin.append (b t).ofLp (y t).ofLp), (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [Fin.append_left]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp b.continuous
    · simp only [Fin.append_right]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp y.continuous)⟩

private lemma pairPath_castAdd (b y : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) (j : Fin r) : pairPath b y t (Fin.castAdd r j) = b t j :=
  Fin.append_left _ _ j

private lemma pairPath_natAdd (b y : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) (j : Fin r) : pairPath b y t (Fin.natAdd r j) = y t j :=
  Fin.append_right _ _ j

variable {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The block coefficients `diag (σ, 1)` and `(b, 0)` are progressive. -/
theorem isProgressiveFunctional_block (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) :
    (IsProgressiveFunctional fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ blockMatrix (σ t (leftPath z))) ∧
      IsProgressiveFunctional fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ (Fin.append (b t (leftPath z)) 0 : Fin (d + r) → ℝ) :=
  ⟨(isProgressiveFunctional_leftPath hσ).apply continuous_blockMatrix, (isProgressiveFunctional_leftPath hb).apply continuous_append_zero⟩

/-- Let `(X, B)` solve the equation `(σ, b)`, and let `Y` be a Brownian motion for the same
filtration with `[B^i, Y^j] = 0`. Then `(X, Y)` solves, with the Brownian motion `(B, Y)`, the
equation with the coefficients `diag (σ, 1)` and `(b, 0)`. -/
theorem isSDESolution_joinPath (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {B Y : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) (hY : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ Y ω t)
    (hBY : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B ω t i) (fun t ω ↦ Y ω t j) fun _ _ ↦ 0) :
    IsSDESolution (fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ blockMatrix (σ t (leftPath z)))
      (fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ (Fin.append (b t (leftPath z)) 0 : Fin (d + r) → ℝ)) 𝓕 P (fun ω ↦ pairPath (B ω) (Y ω))
        fun ω ↦ joinPath (X ω, Y ω) := by
  obtain ⟨hS, hβ⟩ := isProgressiveFunctional_block hσ hb
  obtain ⟨hRC, h𝓕, hB, hXa, hfin, J, hJ, heq⟩ := (isSDESolution_iff hσ hb).1 hX
  have hW : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ pairPath (B ω) (Y ω) t := isFiltrationBrownianVec_append h𝓕 hB hY hBY
  have hWc := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hW).1
  have hYa := hY.hasIndepFutureIncrements.adapted
  -- the integrals of the constants `1` and `0`
  have hone (j : Fin (r + r)) : IsStochasticIntegral 𝓕 P (fun t ω ↦ pairPath (B ω) (Y ω) t j) (fun _ _ ↦ (1 : ℝ))
      fun t ω ↦ pairPath (B ω) (Y ω) t j - pairPath (B ω) (Y ω) 0 j :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕).1 _ (hWc j)
      (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hWc j) (isStronglyProgressive_const 𝓕 (1 : ℝ))
        (.of_forall fun _ _ ↦ ⟨1, fun _ _ ↦ by simp⟩))).1
      (Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_one h𝓕
        ⟨_, _, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hWc j)⟩)
  have hzero (j : Fin (r + r)) : IsStochasticIntegral 𝓕 P (fun t ω ↦ pairPath (B ω) (Y ω) t j) (fun _ _ ↦ (0 : ℝ)) fun _ _ ↦ 0 := by
    simpa using Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (hone j) (hone j) 0 0
  let J' : Fin (d + r) → Fin (r + r) → ℝ≥0 → Ω → ℝ := Fin.append (fun i ↦ Fin.append (J i) fun _ _ _ ↦ 0)
    fun k ↦ Fin.append (fun _ _ _ ↦ 0) fun j t ω ↦ if k = j then Y ω t j - Y ω 0 j else 0
  have hJ11 (i : Fin d) (j : Fin r) : J' (Fin.castAdd r i) (Fin.castAdd r j) = J i j :=
    (congrFun (Fin.append_left _ _ i) _).trans (Fin.append_left _ _ j)
  have hJ12 (i : Fin d) (j : Fin r) : J' (Fin.castAdd r i) (Fin.natAdd r j) = fun _ _ ↦ 0 :=
    (congrFun (Fin.append_left _ _ i) _).trans (Fin.append_right _ _ j)
  have hJ21 (k : Fin r) (j : Fin r) : J' (Fin.natAdd d k) (Fin.castAdd r j) = fun _ _ ↦ 0 :=
    (congrFun (Fin.append_right _ _ k) _).trans (Fin.append_left _ _ j)
  have hJ22 (k : Fin r) (j : Fin r) : J' (Fin.natAdd d k) (Fin.natAdd r j) = fun t ω ↦ if k = j then Y ω t j - Y ω 0 j else 0 :=
    (congrFun (Fin.append_right _ _ k) _).trans (Fin.append_right _ _ j)
  refine (isSDESolution_iff hS hβ).2 ⟨hRC, h𝓕, hW, fun t ↦ measurable_pi_of_measurable_apply fun i ↦ ?_, ?_, J', fun i j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [joinPath_castAdd]
      exact (measurable_pi_apply i).comp (hXa t)
    · simp only [joinPath_natAdd]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (hYa t)
  · filter_upwards [hfin] with ω hω t
    have h1 (s : ℝ≥0) : ∑ i, ∑ j, ‖blockMatrix (σ s (leftPath (joinPath (X ω, Y ω)))) i j‖ₑ ^ 2 +
        ∑ i, ‖(Fin.append (b s (leftPath (joinPath (X ω, Y ω)))) 0 : Fin (d + r) → ℝ) i‖ₑ =
          (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) + ∑ k : Fin r, ∑ j : Fin r, ‖if k = j then (1 : ℝ) else 0‖ₑ ^ 2 := by
      simp only [Fin.sum_univ_add, leftPath_joinPath, blockMatrix_11, blockMatrix_12, blockMatrix_21, blockMatrix_22, Fin.append_left,
        Fin.append_right, Pi.zero_apply, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
        zero_add]
      exact add_right_comm _ _ _
    simp only [h1]
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine ENNReal.add_lt_top.2 ⟨hω t, ENNReal.mul_lt_top ?_ ?_⟩
    · refine ENNReal.sum_lt_top.2 fun k _ ↦ ENNReal.sum_lt_top.2 fun j _ ↦ ?_
      split_ifs <;> simp
    · rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
  · simp only [leftPath_joinPath]
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i <;> refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [hJ11, blockMatrix_11, pairPath_castAdd]
      exact hJ i j
    · simp only [hJ12, blockMatrix_12]
      exact hzero _
    · simp only [hJ21, blockMatrix_21]
      exact hzero _
    · simp only [hJ22, blockMatrix_22]
      by_cases h : k = j
      · simp only [h, ite_true]
        have h1 := hone (Fin.natAdd r j)
        simp only [pairPath_natAdd] at h1 ⊢
        exact h1
      · simp only [h, ite_false]
        exact hzero _
  · filter_upwards [heq] with ω hω t i
    simp only [leftPath_joinPath]
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [Fin.sum_univ_add, hJ11, hJ12, joinPath_castAdd, Fin.append_left, Finset.sum_const_zero, add_zero]
      exact hω t i
    · simp only [Fin.sum_univ_add, hJ21, hJ22, joinPath_natAdd, Fin.append_right, Finset.sum_const_zero, zero_add, Pi.zero_apply,
        integral_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

/-- Step for [kallenberg2021], Lemma 32.8, the rotation: there is a progressive functional `R` with
values in the matrices with orthonormal rows, such that `σ R = (σ, 0)`. For the solutions `Z` of the
equation with the coefficients `diag (σ, 1)` and `(b, 0)`, with the Brownian motion `W`, the process
`(∑_j R^k_j(Z) · W^j)_k` is a measurable function of the law of `Z` and of `Z`. -/
theorem exists_rotation_functional (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) :
    ∃ (R : ℝ≥0 → C(ℝ≥0, Fin (d + r) → ℝ) → Fin r → Fin (r + r) → ℝ)
      (H : ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ) × C(ℝ≥0, Fin (d + r) → ℝ) → C(ℝ≥0, EuclideanSpace ℝ (Fin r))), Measurable H ∧
        (∀ k j, IsProgressiveFunctional fun t z ↦ R t z k j) ∧ (∀ t z k j, |R t z k j| ≤ 1) ∧
          (∀ t z k l, ∑ j, R t z k j * R t z l j = if k = l then 1 else 0) ∧
            (∀ t z i j, ∑ k, σ t (leftPath z) i k * R t z k j = blockMatrix (σ t (leftPath z)) (Fin.castAdd r i) j) ∧
              ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin (r + r))))
                (Z : Ω → C(ℝ≥0, Fin (d + r) → ℝ)) (μ : ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ)) (K : Fin r → Fin (r + r) → ℝ≥0 → Ω → ℝ),
                IsProbabilityMeasure P → IsSDESolution (fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ blockMatrix (σ t (leftPath z)))
                  (fun t (z : C(ℝ≥0, Fin (d + r) → ℝ)) ↦ (Fin.append (b t (leftPath z)) 0 : Fin (d + r) → ℝ)) 𝓕 P W Z → P.map Z = μ →
                    (∀ k j, IsStochasticIntegral 𝓕 P (fun t ω ↦ W ω t j) (fun t ω ↦ R t (Z ω) k j) (K k j)) →
                      ∀ᵐ ω ∂P, ∀ t k, ∑ j, K k j t ω = H (μ, Z ω) t k := by
  obtain ⟨p, hpm, hplim, hpt, hpp, hVp⟩ := exists_rowProjection d r
  obtain ⟨hS, hβ⟩ := isProgressiveFunctional_block hσ hb
  have hpe (k l : Fin r) : Measurable fun V ↦ p V k l := (measurable_pi_apply l).comp ((measurable_pi_apply k).comp hpm)
  have hqe (k l : Fin r) : Measurable fun V ↦ (1 - p V) k l := measurable_const.sub (hpe k l)
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let R : ℝ≥0 → C(ℝ≥0, Fin (d + r) → ℝ) → Fin r → Fin (r + r) → ℝ := fun t z k ↦
    Fin.append (p (σ t (leftPath z)) k) ((1 - p (σ t (leftPath z))) k)
  let f : Fin r → ℕ → ℝ≥0 → C(ℝ≥0, Fin (d + r) → ℝ) → Fin (d + r) → ℝ := fun k n t z ↦
    Fin.append (regularizedInverse (1 / ((n : ℝ) + 1)) (σ t (leftPath z)) k) ((1 - p (σ t (leftPath z))) k)
  have hf (k : Fin r) (n : ℕ) : IsProgressiveFunctional (f k n) := by
    refine isProgressiveFunctional_comp_measurable (isProgressiveFunctional_leftPath hσ)
      (φ := fun V ↦ (Fin.append (regularizedInverse (1 / ((n : ℝ) + 1)) V k) ((1 - p V) k) : Fin (d + r) → ℝ)) ?_
    refine measurable_pi_iff.2 fun i ↦ Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) i
    · simp only [Fin.append_left]
      exact ((continuous_regularizedInverse (hε n)).matrix_elem k i).measurable
    · simp only [Fin.append_right]
      exact hqe k l
  have hR (k : Fin r) (j : Fin (r + r)) : IsProgressiveFunctional fun t z ↦ R t z k j := by
    refine isProgressiveFunctional_comp_measurable (isProgressiveFunctional_leftPath hσ)
      (φ := fun V ↦ (Fin.append (p V k) ((1 - p V) k) : Fin (r + r) → ℝ) j) ?_
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
    · simp only [Fin.append_left]
      exact hpe k l
    · simp only [Fin.append_right]
      exact hqe k l
  have hproj (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + r) → ℝ)) := append_projection (hpt (σ t (leftPath z))) (hpp (σ t (leftPath z)))
  have hq1 (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + r) → ℝ)) (k l : Fin r) : |(1 - p (σ t (leftPath z))) k l| ≤ 1 := by
    have h := (hproj t z).2 k (Fin.natAdd r l)
    rwa [Fin.append_right] at h
  have key (k : Fin r) := exists_measurable_functional_of_tendsto.{u} hS hβ (hf k) (C := fun n ↦ 1 + (4 * (1 / ((n : ℝ) + 1)))⁻¹)
    (fun n t z i ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) i
      · simp only [f, Fin.append_left]
        exact abs_regularizedInverse_le (hε n) _ k i
      · simp only [f, Fin.append_right]
        exact (hq1 t z k l).trans (le_add_of_nonneg_right (by positivity)))
    (fun n t z j ↦ by
      rw [sum_append_mul_blockMatrix]
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
      · simp only [Fin.append_left]
        exact abs_regularizedInverse_mul_le_one (hε n) _ k l
      · simp only [Fin.append_right]
        exact hq1 t z k l)
    (R := fun t z j ↦ R t z k j) (fun t z j ↦ by
      simp only [f, sum_append_mul_blockMatrix]
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
      · simp only [R, Fin.append_left]
        exact hplim _ k l
      · simp only [R, Fin.append_right]
        exact tendsto_const_nhds)
  choose H hHm hH using key
  let H' : ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ) × C(ℝ≥0, Fin (d + r) → ℝ) → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun q ↦
    ⟨fun t ↦ WithLp.toLp 2 fun k ↦ H k q t, (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ (H k q).continuous)⟩
  refine ⟨R, H', ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_, hR, fun t z k j ↦ (hproj t z).2 k j, fun t z k l ↦ (hproj t z).1 k l,
    fun t z i j ↦ ?_, fun Ω m P 𝓕 W Z μ K hP hZ hμ hK ↦ ?_⟩
  · exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun k ↦ (measurable_eval t).comp (hHm k))
  · refine (sum_mul_append _ (hVp _) i j).trans ?_
    exact (congrFun (Fin.append_left (fun i ↦ (Fin.append (σ t (leftPath z) i) 0 : Fin (r + r) → ℝ)) _ i) j).symm
  · filter_upwards [ae_all_iff.2 fun k ↦ hH k Ω m P 𝓕 W Z μ (K k) hP hZ hμ (hK k)] with ω hω t k
    exact hω k t

end JointEquation

/-! ### The model on an extension -/

section Model

/-- For a complete filtration, an `𝓕`-Brownian motion is indistinguishable from one with continuous
paths for every `ω`. -/
private lemma exists_path_isFiltrationBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {r : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} (hB : IsFiltrationBrownianVec 𝓕 P B) :
    ∃ B' : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)), IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B' ω t) ∧ ∀ᵐ ω ∂P, ∀ t, B t ω = B' ω t := by
  obtain ⟨D, hD, hDc, hBD⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
    (fun t ↦ (hB.hasIndepFutureIncrements.adapted t).stronglyMeasurable) ((Kallenberg.isBrownianVec_iff (P := P)).1 hB.isBrownianVec).2.2
  exact ⟨fun ω ↦ ⟨fun t ↦ D t ω, hDc ω⟩,
    isFiltrationBrownianVec_of_indistinguishable hB (fun t ↦ (hD t).measurable) (hBD.mono fun ω hω t ↦ (hω t).symm), hBD⟩

private lemma measurable_path_of_isFiltrationBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {r : ℕ}
    {Y : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (h : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ Y ω t) : Measurable Y :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ (h.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl

/-- The σ-field generated by a random path is the one generated by its values. -/
private lemma indepFun_path {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω} {r : ℕ}
    {Y : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {ξ : Ω → S} (h : IndepFun (fun ω (t : ℝ≥0) ↦ Y ω t) ξ P) : IndepFun Y ξ P := by
  refine indep_of_indep_of_le_left h (Measurable.comap_le ?_)
  exact measurable_of_measurable_eval fun t ↦ (measurable_pi_apply t).comp (comap_measurable fun ω (t : ℝ≥0) ↦ Y ω t)

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Step for [kallenberg2021], Lemma 32.8, the construction on one space for each law: there is a
measurable function `H` such that every solution `Q` of the local martingale problem for `(σ σ', b)`
is the law of the path `X` of a solution `(X, B)` of the equation `(σ, b)` where, for a Brownian
motion `Y` independent of `X`, the path `B` is the value of `H` at the law of `(X, Y)` and at
`(X, Y)`. -/
theorem exists_model_functional (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) :
    ∃ H : ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ) × C(ℝ≥0, Fin (d + r) → ℝ) → C(ℝ≥0, EuclideanSpace ℝ (Fin r)), Measurable H ∧
      ∀ Q : Measure C(ℝ≥0, Fin d → ℝ), IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q →
        ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B Y : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
          (X : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P ∧ IsSDESolution σ b 𝓕 P B X ∧ P.map X = Q ∧ Measurable Y ∧
            IsBrownianVec (fun t ω ↦ Y ω t) P ∧ IndepFun X Y P ∧
              ∀ μ : ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ), P.map (fun ω ↦ joinPath (X ω, Y ω)) = μ →
                ∀ᵐ ω ∂P, B ω = H (μ, joinPath (X ω, Y ω)) := by
  obtain ⟨R, H, hHm, hRp, hR1, hRR, hσR, hH⟩ := exists_rotation_functional.{0} hσ hb
  refine ⟨H, hHm, fun Q hQ ↦ ?_⟩
  obtain ⟨Ω₀, m₀, P₀, 𝓕₀, B₀, X₀, hP₀, hX₀, hlaw⟩ := isWeakSolutionLaw_of_isLocalMartingaleProblemLaw hσ hb hQ
  obtain ⟨hRC₀, h𝓕₀, hB₀, hXa₀, -, -⟩ := (isSDESolution_iff hσ hb).1 hX₀
  have hXm₀ : Measurable X₀ := measurable_of_adapted_eval hXa₀
  have hBm₀ : Measurable B₀ := measurable_path_of_isFiltrationBrownianVec hB₀
  obtain ⟨Ω, m, P, 𝓕, π, Y₀, hP, hext, hY₀, hind⟩ :=
    Kallenberg.Internal.BrownianCalculus.exists_isStandardExtensionBy_brownian (P := P₀) (𝓕 := 𝓕₀) r
  have hRC := hext.isRightContinuous
  have h𝓕 := hext.isCompleteFor
  have hπ := hext.measurePreserving
  obtain ⟨Y, hY, hYY₀⟩ := exists_path_isFiltrationBrownianVec h𝓕 hY₀
  have hYm : Measurable Y := measurable_path_of_isFiltrationBrownianVec hY
  let X : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ X₀ (π ω)
  let B₁ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ B₀ (π ω)
  have hXa : Adapted 𝓕 fun t ω ↦ X ω t := fun t ↦ (hXa₀ t).comp (Measurable.of_comap_le (hext.isStandardExtension.le t))
  have hX : IsSDESolution σ b 𝓕 P B₁ X := by
    refine IsSDESolution.of_map_eq hσ hb hX₀ hRC h𝓕 (isFiltrationBrownianVec_comp_of_isStandardExtensionBy hext hB₀) hXa ?_
    rw [← hπ.map_eq, Measure.map_map (hXm₀.prodMk hBm₀) hπ.measurable]
    rfl
  have hB₀c := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕₀ hB₀).1
  have hBY (i j : Fin r) : IsCovariation 𝓕 P (fun t ω ↦ B₁ ω t i) (fun t ω ↦ Y ω t j) fun _ _ ↦ 0 := by
    have h1 := Kallenberg.Internal.BrownianCalculus.isCovariation_zero_of_indep h𝓕₀ hext (hB₀c i)
      (Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced.1 hY₀ j)
      (hind.comp (φ := fun (f : ℝ≥0 → EuclideanSpace ℝ (Fin r)) t ↦ f t j) (ψ := id)
        (Measurable.of_eval fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (measurable_pi_apply t)) measurable_id)
    exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 h1 (.of_forall fun _ _ ↦ rfl)
      (hYY₀.mono fun ω hω t ↦ congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) (hω t)) (.of_forall fun _ _ ↦ rfl)
  -- the joint solution and the rotated Brownian motion
  let Z : Ω → C(ℝ≥0, Fin (d + r) → ℝ) := fun ω ↦ joinPath (X ω, Y ω)
  have hZ := isSDESolution_joinPath hσ hb hX hY hBY
  obtain ⟨hS, hβ⟩ := isProgressiveFunctional_block hσ hb
  obtain ⟨-, -, hW, hZa, -, L, hL, hLeq⟩ := (isSDESolution_iff hS hβ).1 hZ
  obtain ⟨hWc, hWW⟩ := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hW
  have hWW' (j : Fin (r + r)) : IsCovariation 𝓕 P (fun t ω ↦ pairPath (B₁ ω) (Y ω) t j) (fun t ω ↦ pairPath (B₁ ω) (Y ω) t j)
      fun t _ ↦ (t : ℝ) := by
    simpa only [ite_true] using hWW j j
  choose K hK _ using fun (k : Fin r) (j : Fin (r + r)) ↦ Kallenberg.exists_isStochasticIntegral h𝓕 (hWc j)
    (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hWc j)
      (isStronglyProgressive_comp_of_isProgressiveFunctional (hRp k j) hZa) (.of_forall fun ω _ ↦ ⟨1, fun s _ ↦ hR1 s (Z ω) k j⟩))
  have hK₁ := isFiltrationBrownianVec_of_orthonormal_rows h𝓕 hWW (R := fun k j t ω ↦ R t (Z ω) k j) (fun k j t ω ↦ hR1 t (Z ω) k j)
    (fun k l t ω ↦ hRR t (Z ω) k l) hK
  obtain ⟨B, hB, hKB⟩ := exists_path_isFiltrationBrownianVec h𝓕 hK₁
  have hKB' (k : Fin r) : Indistinguishable P (fun t ω ↦ ∑ j, K k j t ω) fun t ω ↦ B ω t k :=
    hKB.mono fun ω hω t ↦ congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v k) (hω t)
  -- `(X, B)` is a solution
  obtain ⟨-, -, -, -, hfin, -⟩ := (isSDESolution_iff hσ hb).1 hX
  have hσp (i : Fin d) (k : Fin r) : IsStronglyProgressive 𝓕 fun t ω ↦ σ t (X ω) i k :=
    isStronglyProgressive_comp_of_isProgressiveFunctional
      (hσ.apply (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i k) (continuous_id.matrix_elem i k)) hXa
  have hσi (i : Fin d) (k : Fin r) (j : Fin (r + r)) :
      IsMartingaleIntegrand 𝓕 P (fun t ω ↦ pairPath (B₁ ω) (Y ω) t j) fun t ω ↦ σ t (X ω) i k := by
    refine (isMartingaleIntegrand_iff_of_isCovariation_coe h𝓕 (hWc j) (hWW' j)).2 ⟨hσp i k, ?_⟩
    filter_upwards [hfin] with ω hω t
    refine (lintegral_mono fun s ↦ ?_).trans_lt (hω t)
    exact ((Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦ ‖σ s (X ω) i k‖ₑ ^ 2) (Finset.mem_univ k)).trans
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ∑ k, ‖σ s (X ω) i k‖ₑ ^ 2) (Finset.mem_univ i))).trans le_self_add
  choose J hJ hJL using fun i : Fin d ↦ exists_isStochasticIntegral_of_rows h𝓕 hWc hWW' (R := fun k j t ω ↦ R t (Z ω) k j) (C := 1)
    (fun k j t ω ↦ hR1 t (Z ω) k j) hK (hσi i) (hσp i)
  have hXB : IsSDESolution σ b 𝓕 P B X := by
    refine (isSDESolution_iff hσ hb).2 ⟨hRC, h𝓕, hB, hXa, hfin, J, fun i k ↦ ?_, ?_⟩
    · exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr h𝓕 (hJ i k) (hKB' k) (.of_forall fun _ _ ↦ rfl)
    · have h1 (i : Fin d) := hJL i (L (Fin.castAdd r i)) fun j ↦ by
        have h2 (t : ℝ≥0) (ω : Ω) : ∑ k, σ t (X ω) i k * R t (Z ω) k j = blockMatrix (σ t (leftPath (Z ω))) (Fin.castAdd r i) j := by
          have h3 := hσR t (Z ω) i j
          rw [show leftPath (Z ω) = X ω from leftPath_joinPath _] at h3 ⊢
          exact h3
        simp only [h2]
        exact hL _ j
      filter_upwards [hLeq, ae_all_iff.2 h1] with ω h2 h3 t i
      have h4 := h2 t (Fin.castAdd r i)
      simp only [joinPath_castAdd, leftPath_joinPath, Fin.append_left] at h4
      rw [h3 i t]
      exact h4
  -- independence
  have hYX : IndepFun Y X P := by
    refine indepFun_path ?_
    have h1 : IndepFun (fun ω t ↦ Y₀ t ω) X P := hind.comp (φ := id) (ψ := X₀) measurable_id hXm₀
    exact h1.congr (hYY₀.mono fun ω hω ↦ funext hω) EventuallyEq.rfl
  refine ⟨Ω, m, P, 𝓕, B, Y, X, hP, hXB, ?_, hYm, hY.isBrownianVec, hYX.symm, fun μ hμ ↦ ?_⟩
  · rw [← hlaw, ← hπ.map_eq, Measure.map_map hXm₀ hπ.measurable]
    rfl
  · filter_upwards [hH Ω m P 𝓕 _ Z μ K hP hZ hμ hK, hKB] with ω h1 h2
    ext t k
    rw [← h1 t k, ← h2 t]

end Model

/-! ### The driving Brownian motion as a functional -/

section Driving

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- For a fixed probability measure `W`, the law of `(x, y)` under `Q ⊗ W` is a measurable function
of `Q`. -/
private lemma exists_measurable_jointLaw (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure W] :
    ∃ ν : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin (d + r) → ℝ), Measurable ν ∧
      ∀ Q, (ν Q : Measure C(ℝ≥0, Fin (d + r) → ℝ)) = ((Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W).map joinPath := by
  have hp (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) :
      IsProbabilityMeasure (((Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W).map (joinPath (d := d) (r := r))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_joinPath.aemeasurable).2 inferInstance
  refine ⟨fun Q ↦ ⟨_, hp Q⟩, Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_), fun Q ↦ rfl⟩
  have h1 (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) : ((Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W).map joinPath s =
      ∫⁻ x, W (Prod.mk x ⁻¹' (joinPath (d := d) (r := r) ⁻¹' s)) ∂(Q : Measure C(ℝ≥0, Fin d → ℝ)) := by
    rw [Measure.map_apply measurable_joinPath hs, Measure.prod_apply (measurable_joinPath hs)]
  simp only [h1]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left (measurable_joinPath hs))).comp measurable_subtype_coe

/-- [kallenberg2021], Lemma 32.8: for progressive `σ` and `b` there is a measurable map `F` such
that, if the law `Q` of `X` solves the local martingale problem for `(σ σ', b)` and `ϑ` is uniform
on `[0, 1]` and independent of `X`, then `B = F(Q, X, ϑ)` is a Brownian motion and `(X, B)` solves
the equation `(σ, b)`, for the augmentation of the filtration generated by `X` and `B`. -/
theorem exists_measurable_brownian_of_isLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) :
    ∃ (F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) × unitInterval → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
      (hF : Measurable F), ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → C(ℝ≥0, Fin d → ℝ)) (ϑ : Ω → unitInterval)
        (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (hX : Measurable X) (hϑ : Measurable ϑ), IsProbabilityMeasure P →
          IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q → P.map X = Q → HasLaw ϑ volume P → IndepFun X ϑ P →
            IsBrownianVec (fun t ω ↦ F (Q, X ω, ϑ ω) t) P ∧
              IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b
                (((evalFiltration (Fin d → ℝ)).comap X hX ⊔ (evalFiltration (EuclideanSpace ℝ (Fin r))).comap
                  (fun ω ↦ F (Q, X ω, ϑ ω)) (hF.comp (measurable_const.prodMk (hX.prodMk hϑ)))).augmentation P)
                P.completion (fun ω ↦ F (Q, X ω, ϑ ω)) X := by
  obtain ⟨H, hHm, hH⟩ := exists_model_functional hσ hb
  obtain ⟨W, ⟨hWp, hW⟩, hWu⟩ := existsUnique_isBrownianVec_eval r
  obtain ⟨ν, hνm, hν⟩ := exists_measurable_jointLaw (d := d) W
  have hstd : StandardBorelSpace C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  obtain ⟨h, hhm, hhW⟩ := W.exists_measurable_map_eq
  let F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) × unitInterval → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) :=
    fun q ↦ H (ν q.1, joinPath (q.2.1, h q.2.2))
  have hF : Measurable F := hHm.comp ((hνm.comp measurable_fst).prodMk (measurable_joinPath.comp
    ((measurable_fst.comp measurable_snd).prodMk (hhm.comp (measurable_snd.comp measurable_snd)))))
  refine ⟨F, hF, fun Ω m P X ϑ Q hX hϑ hP hQ hXQ hϑu hind ↦ ?_⟩
  obtain ⟨Ω₀, m₀, P₀, 𝓕₀, B₀, Y₀, X₀, hP₀, hsol, hlaw, hYm₀, hY₀, hind₀, hB₀⟩ := hH Q hQ
  have hBrown₀ := hsol.isFiltrationBrownianVec
  have hXm₀ : Measurable X₀ := measurable_of_adapted_eval hsol.adapted
  have hBm₀ : Measurable B₀ := measurable_path_of_isFiltrationBrownianVec hBrown₀
  have hBm : Measurable fun ω ↦ F (Q, X ω, ϑ ω) := hF.comp (measurable_const.prodMk (hX.prodMk hϑ))
  let π : Ω → C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ (X ω, F (Q, X ω, ϑ ω))
  have hπ : Measurable π := hX.prodMk hBm
  have hhϑ : Measurable fun ω ↦ h (ϑ ω) := hhm.comp hϑ
  -- the laws of `(X, h(ϑ))` and of the pair `(X₀, Y₀)` of the model are `Q ⊗ W`
  have h1 : P.map (fun ω ↦ (X ω, h (ϑ ω))) = (Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W := by
    have h2 : IndepFun X (fun ω ↦ h (ϑ ω)) P := hind.comp (φ := id) (ψ := h) measurable_id hhm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hhϑ.aemeasurable).1 h2, hXQ, ← hhW, ← hϑu.map_eq,
      Measure.map_map hhm hϑ]
    rfl
  have h2 : P₀.map (fun ω ↦ (X₀ ω, Y₀ ω)) = (Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W := by
    have h3 : P₀.map Y₀ = W := hWu _ ⟨(Measure.isProbabilityMeasure_map_iff hYm₀.aemeasurable).2 hP₀, (isBrownianVec_eval_map_iff hYm₀).2 hY₀⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm₀.aemeasurable hYm₀.aemeasurable).1 hind₀, hlaw, h3]
  -- the laws of `(X, B)` and of `(X₀, B₀)` agree
  let G : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) :=
    fun q ↦ (q.1, H (ν Q, joinPath q))
  have hG : Measurable G := measurable_fst.prodMk (hHm.comp (measurable_const.prodMk measurable_joinPath))
  have h3 : P₀.map (fun ω ↦ (X₀ ω, B₀ ω)) = ((Q : Measure C(ℝ≥0, Fin d → ℝ)).prod W).map G := by
    have h4 := hB₀ (ν Q) (by
      rw [hν, ← h2, Measure.map_map measurable_joinPath (hXm₀.prodMk hYm₀)]
      rfl)
    rw [← h2, Measure.map_map hG (hXm₀.prodMk hYm₀)]
    exact Measure.map_congr (h4.mono fun ω hω ↦ Prod.ext rfl hω)
  have hjoint : P.map π = P₀.map fun ω ↦ (X₀ ω, B₀ ω) := by
    rw [h3, ← h1, Measure.map_map hG (hX.prodMk hhϑ)]
    rfl
  -- `B` is a Brownian motion for the filtration generated by `X` and `B`
  have h5 : IsFiltrationBrownianVec (pathPairFiltration d r) (P.map π) fun t y ↦ y.2 t := by
    rw [hjoint]
    exact (isFiltrationBrownianVec_map (hXm₀.prodMk hBm₀) (comap_pathPairFiltration_le hsol.adapted
      hBrown₀.hasIndepFutureIncrements.adapted) (W := fun t y ↦ y.2 t) (adapted_pathPairFiltration d r).2
      (ae_of_all _ fun y ↦ y.2.continuous) hBrown₀).1
  let 𝓡 : Filtration ℝ≥0 m := (evalFiltration (Fin d → ℝ)).comap X hX ⊔
    (evalFiltration (EuclideanSpace ℝ (Fin r))).comap (fun ω ↦ F (Q, X ω, ϑ ω)) hBm
  have h6 : (pathPairFiltration d r).comap π hπ = 𝓡 := by
    ext t : 2
    change (MeasurableSpace.comap Prod.fst (evalFiltration (Fin d → ℝ) t) ⊔
      MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)).comap π =
        (evalFiltration (Fin d → ℝ) t).comap X ⊔ (evalFiltration (EuclideanSpace ℝ (Fin r)) t).comap fun ω ↦ F (Q, X ω, ϑ ω)
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  have h7 : IsFiltrationBrownianVec 𝓡 P fun t ω ↦ F (Q, X ω, ϑ ω) t := h6 ▸ isFiltrationBrownianVec_comap hπ h5
  refine ⟨h7.isBrownianVec, ?_⟩
  have hPc : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨⟨hRC, h𝓡, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓡 P
  refine IsSDESolution.of_map_eq (P' := P.completion) hσ hb hsol hRC h𝓡 (Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation h7)
    (fun t A hA ↦ hle t _ ?_) ?_
  · have h8 : MeasurableSet[𝓡 t] (X ⁻¹' ((fun x ↦ x t) ⁻¹' A)) :=
      (le_sup_left : (evalFiltration (Fin d → ℝ) t).comap X ≤ 𝓡 t) _ ⟨_, measurable_eval_evalFiltration t hA, rfl⟩
    exact h8
  · exact (Kallenberg.Internal.BrownianCalculus.map_completion_eq P hπ.aemeasurable).trans hjoint

end Driving

end Kallenberg.Internal.StochasticEquations
