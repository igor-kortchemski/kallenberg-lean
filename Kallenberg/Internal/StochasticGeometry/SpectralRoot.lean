/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.QuadraticBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Auxiliary results: Lipschitz bound in two eigenbases

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`.

The positive square root of a smooth, compactly supported field of positive semidefinite matrices is
Lipschitz. The increment of the root is written in the eigenbasis of the root at one point and the
eigenbasis of the root at the other point, where `QuadraticBound.mixed` bounds each entry. -/

@[expose] public section

open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace SpectralRoot

/-- Left action of a symmetric matrix on one of its eigenvectors. -/
private lemma dotProduct_mulVec_eigen {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {u : Fin d → ℝ} {α : ℝ} (hu : S.mulVec u = α • u) (v : Fin d → ℝ) :
    dotProduct u (S.mulVec v) = α * dotProduct u v := by
  have hsymm : S.IsSymm := by simpa using hS
  have hT : S.transpose = S := hsymm
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hu, smul_dotProduct, smul_eq_mul]

/-- Every entry of a matrix is bounded by `d²` times a bound for its entries in two orthonormal
bases. -/
private lemma abs_entry_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (b c : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {B : ℝ}
    (hB : ∀ k l, |dotProduct (b k : Fin d → ℝ) (M.mulVec (c l : Fin d → ℝ))| ≤ B)
    (i j : Fin d) : |M i j| ≤ (d : ℝ) ^ 2 * B := by
  have hM : M i j = ∑ k, ∑ l, b k i * (c l j *
      dotProduct (b k : Fin d → ℝ) (M.mulVec (c l : Fin d → ℝ))) := by
    have hsingle : ∀ (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i : Fin d),
        (Pi.single i 1 : Fin d → ℝ) = ∑ k, e k i • (e k : Fin d → ℝ) := fun e i ↦ by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ (z : Fin d → ℝ))
        (e.sum_repr' (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.inner_single_right] at h
      funext j
      have hj := congrFun h j
      simpa [Pi.single_apply] using hj.symm
    have h : M i j = dotProduct (Pi.single i 1) (M.mulVec (Pi.single j 1)) := by simp
    rw [h, hsingle b i, hsingle c j, sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hcoord : ∀ (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (k i : Fin d),
      |e k i| ≤ 1 := fun e k i ↦
    (PiLp.norm_apply_le (e k) i).trans (e.orthonormal.1 k).le
  rw [hM]
  calc
    |∑ k, ∑ l, b k i * (c l j * dotProduct (b k : Fin d → ℝ) (M.mulVec (c l : Fin d → ℝ)))|
        ≤ ∑ _k : Fin d, ∑ _l : Fin d, B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul, abs_mul]
          refine (mul_le_of_le_one_left (by positivity) (hcoord b k i)).trans ?_
          exact (mul_le_of_le_one_left (abs_nonneg _) (hcoord c l j)).trans (hB k l)
    _ = (d : ℝ) ^ 2 * B := by simp; ring

/-- The scalar step: `p` is the entry of the increment of the root for eigenvalues `α` and `β`,
and `(α + β) * p` is the entry of the increment of the original matrix. -/
private lemma abs_entry_root_le {α β p t C N : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 < C)
    (hN : 0 ≤ N) (hp : p = (α - β) * t) (ht : |t| ≤ 1)
    (hA : |(α + β) * p| ≤ C * N * (α + β + N)) : |p| ≤ (1 + 2 * C) * N := by
  have hCN : 0 ≤ C * N := by positivity
  rcases le_or_gt (α + β) N with h | h
  · have h1 : |p| ≤ |α - β| := by
      rw [hp, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ht
    have h2 : |α - β| ≤ α + β := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have hpos : 0 < α + β := hN.trans_lt h
    rw [abs_mul, abs_of_pos hpos] at hA
    have h3 : (α + β) * |p| ≤ (α + β) * (2 * C * N) := by
      have h4 : C * N * (α + β + N) ≤ C * N * (2 * (α + β)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCN
      linarith
    have h5 := le_of_mul_le_mul_left h3 hpos
    linarith

/-- Entrywise bound for the difference of two positive semidefinite roots, given a mixed estimate
for the difference of their squares. -/
private lemma abs_sub_entry_le {d : ℕ} {S T : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N)
    (h : ∀ u v : Fin d → ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |dotProduct u ((S * S - T * T).mulVec v)| ≤
        C * N * (Real.sqrt (dotProduct u ((S * S).mulVec u)) +
          Real.sqrt (dotProduct v ((T * T).mulVec v)) + N)) (i j : Fin d) :
    |S i j - T i j| ≤ (d : ℝ) ^ 2 * ((1 + 2 * C) * N) := by
  refine abs_entry_le (S - T) hS.isHermitian.eigenvectorBasis hT.isHermitian.eigenvectorBasis
    (fun k l ↦ ?_) i j
  have hα := hS.eigenvalues_nonneg k
  have hβ := hT.eigenvalues_nonneg l
  have hSu := hS.isHermitian.mulVec_eigenvectorBasis k
  have hTv := hT.isHermitian.mulVec_eigenvectorBasis l
  have hu1 := hS.isHermitian.eigenvectorBasis.orthonormal.1 k
  have hv1 := hT.isHermitian.eigenvectorBasis.orthonormal.1 l
  have huu : dotProduct (hS.isHermitian.eigenvectorBasis k : Fin d → ℝ)
      (hS.isHermitian.eigenvectorBasis k : Fin d → ℝ) = 1 := by
    have h := real_inner_self_eq_norm_sq (hS.isHermitian.eigenvectorBasis k)
    rw [hu1, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa using h
  have hvv : dotProduct (hT.isHermitian.eigenvectorBasis l : Fin d → ℝ)
      (hT.isHermitian.eigenvectorBasis l : Fin d → ℝ) = 1 := by
    have h := real_inner_self_eq_norm_sq (hT.isHermitian.eigenvectorBasis l)
    rw [hv1, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa using h
  have hmix := h _ _
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (PiLp.norm_apply_le _ i).trans hu1.le)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (PiLp.norm_apply_le _ i).trans hv1.le)
  have ht : |dotProduct (hS.isHermitian.eigenvectorBasis k : Fin d → ℝ)
      (hT.isHermitian.eigenvectorBasis l : Fin d → ℝ)| ≤ 1 := by
    have h' := abs_real_inner_le_norm (hT.isHermitian.eigenvectorBasis l) (hS.isHermitian.eigenvectorBasis k)
    rw [hu1, hv1, one_mul, EuclideanSpace.inner_eq_star_dotProduct] at h'
    simpa using h'
  generalize hS.isHermitian.eigenvalues k = α at *
  generalize hT.isHermitian.eigenvalues l = β at *
  generalize (hS.isHermitian.eigenvectorBasis k : Fin d → ℝ) = u at *
  generalize (hT.isHermitian.eigenvectorBasis l : Fin d → ℝ) = v at *
  have hleft : ∀ w, dotProduct u (S.mulVec w) = α * dotProduct u w :=
    dotProduct_mulVec_eigen hS.isHermitian hSu
  have hp : dotProduct u ((S - T).mulVec v) = (α - β) * dotProduct u v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hleft, hTv, dotProduct_smul, smul_eq_mul]
    ring
  have hTT : (T * T).mulVec v = (β * β) • v := by
    rw [← Matrix.mulVec_mulVec, hTv, Matrix.mulVec_smul, hTv, smul_smul]
  have hSS : ∀ w, dotProduct u ((S * S).mulVec w) = α * α * dotProduct u w := fun w ↦ by
    rw [← Matrix.mulVec_mulVec, hleft, hleft, mul_assoc]
  have hq : dotProduct u ((S * S - T * T).mulVec v) =
      (α + β) * dotProduct u ((S - T).mulVec v) := by
    rw [hp, Matrix.sub_mulVec, dotProduct_sub, hSS, hTT, dotProduct_smul, smul_eq_mul]
    ring
  rw [hq, hSS, hTT, dotProduct_smul, huu, hvv, smul_eq_mul, mul_one, mul_one,
    Real.sqrt_mul_self hα, Real.sqrt_mul_self hβ] at hmix
  exact abs_entry_root_le hα hβ hC hN hp ht hmix

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix has a positive semidefinite square root, chosen so that the
zero matrix has root zero. -/
private lemma exists_root (d : ℕ) :
    ∃ r : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ, r 0 = 0 ∧
      ∀ M, M.PosSemidef → (r M).PosSemidef ∧ r M * r M = M :=
  ⟨CFC.sqrt, CFC.sqrt_zero, fun M hM ↦
    ⟨Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M), CFC.sqrt_mul_sqrt_self M hM.nonneg⟩⟩

/-- A smooth, compactly supported field of positive semidefinite matrices has a compactly supported
square root with Lipschitz entries, with one Lipschitz constant for all entries. The rank of the
matrices may vary. -/
theorem root {d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (hk : HasCompactSupport A)
    (hp : ∀ x, (A x).PosSemidef) :
    ∃ (R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (K : ℝ≥0),
      (∀ x, R x * (R x).transpose = A x) ∧ HasCompactSupport R ∧
        ∀ i j, LipschitzWith K fun x ↦ R x i j := by
  obtain ⟨C, hC, hmixed⟩ := QuadraticBound.mixed A ha hk hp
  obtain ⟨r, hr0, hr⟩ := exists_root d
  have hK : 0 ≤ (d : ℝ) ^ 2 * (1 + 2 * C) := by positivity
  refine ⟨fun x ↦ r (A x), ⟨_, hK⟩, fun x ↦ ?_, hk.comp_left hr0, fun i j ↦ ?_⟩
  · have hsymm : (r (A x)).IsSymm := by simpa using (hr _ (hp x)).1.isHermitian
    have hT : (r (A x)).transpose = r (A x) := hsymm
    change r (A x) * (r (A x)).transpose = A x
    rw [hT, (hr _ (hp x)).2]
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |r (A x) i j - r (A y) i j| ≤ (d : ℝ) ^ 2 * (1 + 2 * C) * ‖x - y‖
    rw [mul_assoc]
    refine abs_sub_entry_le (hr _ (hp x)).1 (hr _ (hp y)).1 hC (norm_nonneg _) ?_ i j
    rw [(hr _ (hp x)).2, (hr _ (hp y)).2]
    exact fun u v hu hv ↦ hmixed x y u v hu hv

end SpectralRoot

end Kallenberg.Internal.StochasticGeometry
