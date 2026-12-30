/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.TensorDerivatives
public import Kallenberg.WienerChaos.ChaosExpansion

/-! # Definitions: Ornstein–Uhlenbeck fields, semigroup, generator and second derivatives

[kallenberg2021], 21.23 to 21.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

/-! ### Orthogonal projections on an orthogonal family of subspaces -/

section OrthogonalFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : ℕ → Submodule ℝ E}
  [∀ n, (F n).HasOrthogonalProjection]

/-- Bessel's inequality for the orthogonal projections on pairwise orthogonal subspaces. -/
theorem OrthogonalFamily.sum_norm_sq_starProjection_le
    (hF : OrthogonalFamily ℝ (fun n ↦ F n) fun n ↦ (F n).subtypeₗᵢ) (x : E) (s : Finset ℕ) :
    ∑ n ∈ s, ‖(F n).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ‖∑ n ∈ s, (F n).starProjection x‖ ^ 2 = ∑ n ∈ s, ‖(F n).starProjection x‖ ^ 2 :=
    hF.norm_sum (fun n ↦ ⟨(F n).starProjection x, (F n).starProjection_apply_mem x⟩) s
  have h2 : inner ℝ (∑ n ∈ s, (F n).starProjection x) x = ∑ n ∈ s, ‖(F n).starProjection x‖ ^ 2 := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun n _ ↦ (F n).re_inner_starProjection_eq_normSq x
  have h3 := real_inner_le_norm (∑ n ∈ s, (F n).starProjection x) x
  rw [h2, ← h1] at h3
  rw [← h1]
  nlinarith [norm_nonneg (∑ n ∈ s, (F n).starProjection x), norm_nonneg x,
    sq_nonneg (‖∑ n ∈ s, (F n).starProjection x‖ - ‖x‖)]

/-- Multiplying the orthogonal projections of `x` by coefficients in `[-1, 1]` gives a summable
family. -/
theorem OrthogonalFamily.summable_smul_starProjection [CompleteSpace E]
    (hF : OrthogonalFamily ℝ (fun n ↦ F n) fun n ↦ (F n).subtypeₗᵢ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (x : E) :
    Summable fun n ↦ c n • (F n).starProjection x := by
  let y : ∀ n, F n := fun n ↦ ⟨c n • (F n).starProjection x, (F n).smul_mem _ ((F n).starProjection_apply_mem x)⟩
  refine (hF.summable_iff_norm_sq_summable y).2 ?_
  change Summable fun n ↦ ‖c n • (F n).starProjection x‖ ^ 2
  refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun n ↦ by positivity) fun s ↦ ?_
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hF.sum_norm_sq_starProjection_le x s)
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (hc n))

/-- Multiplying the orthogonal projections of `x` by coefficients in `[-1, 1]` does not increase the
norm. -/
theorem OrthogonalFamily.norm_tsum_smul_starProjection_le [CompleteSpace E]
    (hF : OrthogonalFamily ℝ (fun n ↦ F n) fun n ↦ (F n).subtypeₗᵢ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (x : E) :
    ‖∑' n, c n • (F n).starProjection x‖ ≤ ‖x‖ := by
  refine le_of_tendsto (hF.summable_smul_starProjection hc x).hasSum.norm (Eventually.of_forall fun s ↦ ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  let y : ∀ n, F n := fun n ↦ ⟨c n • (F n).starProjection x, (F n).smul_mem _ ((F n).starProjection_apply_mem x)⟩
  have h1 : ‖∑ n ∈ s, c n • (F n).starProjection x‖ ^ 2 = ∑ n ∈ s, ‖c n • (F n).starProjection x‖ ^ 2 :=
    hF.norm_sum y s
  rw [h1]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hF.sum_norm_sq_starProjection_le x s)
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (hc n))

end OrthogonalFamily

/-! ### Definitions -/

namespace ProbabilityTheory

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], before Theorem 21.23: `X` is a standard Ornstein--Uhlenbeck field on `H`, at
the times `t ≥ 0`. It is a real field `X t h`, jointly Gaussian in `(t, h)` and centered, with
covariance `E (X_s h) (X_t k) = e^{-|t - s|} ⟨h, k⟩`. It is not a process with values in `H`: if `H`
has infinite dimension, no random element of `H` has the coordinates `X t h`. Nothing is assumed on
the paths. The book's times range over `ℝ`; restricting them to `t ≥ 0` gives such a field, see
`Kallenberg.exists_ornsteinUhlenbeckField_extension`. -/
structure IsOrnsteinUhlenbeckField (X : ℝ≥0 → H → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess (fun p : ℝ≥0 × H ↦ X p.1 p.2) P
  integral_eval : ∀ t h, ∫ ω, X t h ω ∂P = 0
  covariance_eval : ∀ s t h k, cov[X s h, X t k; P] = Real.exp (-|(t : ℝ) - s|) * inner ℝ h k

/-- The homogeneous chaoses are pairwise orthogonal in `L²(ζ)`. -/
theorem IsIsonormal.orthogonalFamily_homogeneousChaos {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    OrthogonalFamily ℝ (fun n ↦ (isonormalHomogeneousChaos hζ n).toSubmodule)
      fun n ↦ (isonormalHomogeneousChaos hζ n).toSubmodule.subtypeₗᵢ :=
  haveI := completeSpace_isonormalL2 ζ P
  (Kallenberg.isonormalHomogeneousChaos_isHilbertSum hζ).OrthogonalFamily

/-- The homogeneous chaos of order `n` is a closed subspace of a complete space, so it has an
orthogonal projection. -/
theorem IsIsonormal.hasOrthogonalProjection_homogeneousChaos {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) :
    (isonormalHomogeneousChaos hζ n).toSubmodule.HasOrthogonalProjection :=
  haveI := completeSpace_isonormalL2 ζ P
  haveI : CompleteSpace (isonormalHomogeneousChaos hζ n).toSubmodule :=
    (isonormalHomogeneousChaos hζ n).isClosed.completeSpace_coe
  inferInstance

/-- [kallenberg2021], after Theorem 14.26: the chaos projection `J_n`, that is the orthogonal
projection of `L²(ζ)` on the homogeneous chaos of order `n`, as an operator on `L²(ζ)`. -/
def isonormalChaosProjection {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) :
    IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P :=
  haveI := hζ.hasOrthogonalProjection_homogeneousChaos n
  (isonormalHomogeneousChaos hζ n).toSubmodule.starProjection

/-- The factors `e^{-n t}` are in `[-1, 1]`. -/
theorem _root_.Real.abs_exp_neg_natCast_mul_le_one (t : ℝ≥0) (n : ℕ) : |Real.exp (-(n * t : ℝ))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The Ornstein--Uhlenbeck semigroup of [kallenberg2021], Theorem 21.23, is `T_t = ∑ e^{-n t} J_n`
on `L²(ζ)` for `t ≥ 0`. The sum converges in `L²` at each `ξ`. At `t = 0` it does not converge in
operator norm if `H` is nonzero. Suppose that each `ζ h` is measurable and that `X` is an
Ornstein--Uhlenbeck field with `X_0 h = ζ h` almost surely for each `h`. Then
`T_t (f ∘ ζ) = E (f ∘ X_t | ζ)`, see
`Kallenberg.isOrnsteinUhlenbeckTransition_iff_eq_ornsteinUhlenbeckSemigroup`. Such a field may
require an extension of the probability space. -/
def ornsteinUhlenbeckSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (t : ℝ≥0) :
    IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P :=
  haveI := completeSpace_isonormalL2 ζ P
  haveI := hζ.hasOrthogonalProjection_homogeneousChaos
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' n : ℕ, Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ
      map_add' := fun ξ η ↦ by
        simp only [map_add, smul_add]
        exact (hζ.orthogonalFamily_homogeneousChaos.summable_smul_starProjection
          (Real.abs_exp_neg_natCast_mul_le_one t) ξ).tsum_add
          (hζ.orthogonalFamily_homogeneousChaos.summable_smul_starProjection
            (Real.abs_exp_neg_natCast_mul_le_one t) η)
      map_smul' := fun c ξ ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c]
        exact (hζ.orthogonalFamily_homogeneousChaos.summable_smul_starProjection
          (Real.abs_exp_neg_natCast_mul_le_one t) ξ).tsum_const_smul c }
    1 fun ξ ↦ by
      rw [one_mul]
      exact hζ.orthogonalFamily_homogeneousChaos.norm_tsum_smul_starProjection_le
        (Real.abs_exp_neg_natCast_mul_le_one t) ξ

/-- [kallenberg2021], before Theorem 21.23: the operators `T_t` on `L²(ζ)` are the transition
operators of the field `X`, that is `T_t (f ∘ ζ) = E (f ∘ X_t | ζ)` almost surely, for every time
`t ≥ 0` and every measurable function `f` on `ℝ^H`, with the product σ-field, such that `f ∘ ζ`
represents an element of `L²(ζ)`. It is meant for a field `X` with `X_0 = ζ`. That `P` is a
probability measure, that the σ-field of `ζ` is a part of that of the space, and that `f ∘ X_t` is
square integrable are parts of the definition: without them the conditional expectation could have
the default value `0`. -/
def IsOrnsteinUhlenbeckTransition (ζ : H → Ω → ℝ) (X : ℝ≥0 → H → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0 → IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P) : Prop :=
  IsProbabilityMeasure P ∧ processMeasurableSpace ζ ≤ m ∧
    ∀ (t : ℝ≥0) (f : (H → ℝ) → ℝ), Measurable f → ∀ ξ : IsonormalL2 ζ P,
      (ξ : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ f (fun h ↦ ζ h ω)) →
        MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P ∧
          (T t ξ : Lp ℝ 2 P) =ᵐ[P] P[fun ω ↦ f (fun h ↦ X t h ω) | processMeasurableSpace ζ]

/-- [kallenberg2021], Theorem 21.24: the generator `L` of the Ornstein--Uhlenbeck semigroup on
`L²(ζ)`, with its domain. The domain is the set of `ξ` for which `t⁻¹ (T_t ξ - ξ)` converges in `L²`
as `t ↓ 0`, and `L ξ` is the limit. -/
def ornsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    IsonormalL2 ζ P →ₗ.[ℝ] IsonormalL2 ζ P :=
  semigroupGenerator (ornsteinUhlenbeckSemigroup hζ)

/-- The graph of the generator `L`, for random variables: `ξ` represents an element of the domain of
`L`, and `η` represents its image. In particular both are square integrable and almost surely equal
to variables measurable for `ζ`. -/
def HasOrnsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ η : Ω → ℝ) : Prop :=
  ∃ x y : IsonormalL2 ζ P, (x : Lp ℝ 2 P) =ᵐ[P] ξ ∧ (y : Lp ℝ 2 P) =ᵐ[P] η ∧
    (x, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph

end
end ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Membership of `ξ` in the domain `𝒟_{2,p}` of the second Malliavin derivative is defined
recursively, as in [kallenberg2021], before Theorem 21.7. The first derivative is `U = D ξ`, and the
derivative of the `H`-valued element `U` is `W = D (D ξ)`, with values in the completed tensor
product `H ⊗ H`. The first factor carries the last differentiation. For an isonormal process and
`1 ≤ p < ∞`, this gives the recursive Hilbert-valued derivative, with `L^p` norms of
Hilbert-space-valued random elements. No identification with `L^p` of a product measure is used. At
other `p`, the same two clauses define a relation between `ξ`, `U` and `W`. -/
def HasSecondMalliavinDerivative (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞) (ξ : Ω → ℝ) (U : Ω → H)
    (W : Ω → UniformSpace.Completion (H ⊗[ℝ] H)) : Prop :=
  HasMalliavinDerivative ζ P p ξ U ∧ HasMalliavinDerivativeHilbertValued ζ P p U W

end MeasureTheory
