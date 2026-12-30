/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GermHessian
-- opened for the private lemma `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Convex tests on one neighborhood

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`.

The main result `ConvexJets.tests` gives one neighborhood of a point and a countable family of
convex functions on it, whose first and second derivatives in given coordinates approach, at every
point, those of a coordinate function of either sign that is affine to second order. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Algebra of the test functions -/

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- The test function `s h_k + (s/2) ∑ a_{ij} h_i h_j + δ R + C R²`, with `R = ∑ h_i²`. -/
private noncomputable def testFn (h : Fin n → A) (k : Fin n) (a : Fin n → Fin n → ℝ) (s δ C : ℝ) : A :=
  s • h k + (s / 2) • ∑ i, ∑ j, a i j • (h i * h j) + δ • ∑ i, h i * h i +
    C • ((∑ i, h i * h i) * ∑ i, h i * h i)

/-- First derivative of the test function. -/
private lemma deriv_testFn (ev : A →ₐ[ℝ] ℝ) (d : A →ₗ[ℝ] ℝ) (hd : ∀ a b, d (a * b) = ev a * d b + ev b * d a)
    (h : Fin n → A) (k : Fin n) (a : Fin n → Fin n → ℝ) (s δ C : ℝ) :
    d (testFn h k a s δ C) = s * d (h k) + s / 2 * ∑ i, ∑ j, a i j * (ev (h i) * d (h j) + ev (h j) * d (h i)) +
      δ * (2 * ∑ i, ev (h i) * d (h i)) + C * (2 * (∑ i, ev (h i) * ev (h i)) * (2 * ∑ i, ev (h i) * d (h i))) := by
  have hR : d (∑ i, h i * h i) = 2 * ∑ i, ev (h i) * d (h i) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd]; ring
  have hE : ev (∑ i, h i * h i) = ∑ i, ev (h i) * ev (h i) := by simp
  have hQ : d (∑ i, ∑ j, a i j • (h i * h j)) = ∑ i, ∑ j, a i j * (ev (h i) * d (h j) + ev (h j) * d (h i)) := by
    simp only [map_sum, map_smul, hd, smul_eq_mul]
  simp only [testFn, map_add, map_smul, smul_eq_mul, hQ, hR, hd (∑ i, h i * h i), hE]
  ring

/-- Second derivative of the test function. -/
private lemma hess_testFn (ev : A →ₐ[ℝ] ℝ) (d d' L : A →ₗ[ℝ] ℝ) (hd : ∀ a b, d (a * b) = ev a * d b + ev b * d a)
    (hd' : ∀ a b, d' (a * b) = ev a * d' b + ev b * d' a)
    (hL : ∀ a b, L (a * b) = ev a * L b + ev b * L a + (d a * d' b + d' a * d b))
    (h : Fin n → A) (k : Fin n) (a : Fin n → Fin n → ℝ) (s δ C : ℝ) :
    L (testFn h k a s δ C) = s * L (h k) +
      s / 2 * ∑ i, ∑ j, a i j * (ev (h i) * L (h j) + ev (h j) * L (h i) + (d (h i) * d' (h j) + d' (h i) * d (h j))) +
      δ * (2 * ∑ i, (ev (h i) * L (h i) + d (h i) * d' (h i))) +
      C * (2 * (∑ i, ev (h i) * ev (h i)) * (2 * ∑ i, (ev (h i) * L (h i) + d (h i) * d' (h i))) +
        2 * ((2 * ∑ i, ev (h i) * d (h i)) * (2 * ∑ i, ev (h i) * d' (h i)))) := by
  have hR : ∀ e : A →ₗ[ℝ] ℝ, (∀ a b, e (a * b) = ev a * e b + ev b * e a) →
      e (∑ i, h i * h i) = 2 * ∑ i, ev (h i) * e (h i) := by
    intro e he
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [he]; ring
  have hE : ev (∑ i, h i * h i) = ∑ i, ev (h i) * ev (h i) := by simp
  have hLR : L (∑ i, h i * h i) = 2 * ∑ i, (ev (h i) * L (h i) + d (h i) * d' (h i)) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hL]; ring
  have hQ : L (∑ i, ∑ j, a i j • (h i * h j)) =
      ∑ i, ∑ j, a i j * (ev (h i) * L (h j) + ev (h j) * L (h i) + (d (h i) * d' (h j) + d' (h i) * d (h j))) := by
    simp only [map_sum, map_smul, hL, smul_eq_mul]
  simp only [testFn, map_add, map_smul, smul_eq_mul, hQ, hLR, hL (∑ i, h i * h i), hR d hd, hR d' hd', hE]
  ring

/-- A quadratic form with coefficients at most `κ` is at most `κ n |ξ|²`. -/
private lemma abs_quad_le {b : Fin n → Fin n → ℝ} {κ : ℝ} (hb : ∀ i j, |b i j| ≤ κ) (ξ : Fin n → ℝ) :
    |∑ i, ∑ j, b i j * (ξ i * ξ j)| ≤ κ * n * ∑ i, ξ i * ξ i := by
  have h1 : ∀ i j, |b i j * (ξ i * ξ j)| ≤ κ * ((ξ i * ξ i + ξ j * ξ j) / 2) := by
    intro i j
    rw [abs_mul]
    refine mul_le_mul (hb i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hb i j))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ i - ξ j), sq_nonneg (ξ i + ξ j)]
  calc |∑ i, ∑ j, b i j * (ξ i * ξ j)| ≤ ∑ i, ∑ j, κ * ((ξ i * ξ i + ξ j * ξ j) / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h1 i j))
    _ = κ * n * ∑ i, ξ i * ξ i := by
        have e1 : ∀ i, ∑ j, κ * ((ξ i * ξ i + ξ j * ξ j) / 2) = κ / 2 * (n * (ξ i * ξ i)) + κ / 2 * ∑ j, ξ j * ξ j := by
          intro i
          simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ e1 i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Lower bound of the second derivative of the test function in one direction. Here `η` are the
values of the `h_i`, `ξ` their derivatives, `b` the symbols at the current point and `a` the symbols
at the center. -/
private lemma testFn_nonneg {a : Fin n → Fin n → ℝ} {b : Fin n → Fin n → Fin n → ℝ} {η ξ : Fin n → ℝ} {k : Fin n} {s δ C M κ t : ℝ}
    (hs : s = 1 ∨ s = -1) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (ha : ∀ i j, |a i j| ≤ M) (hb : ∀ k i j, |b k i j| ≤ M) (hab : ∀ i j, |a i j - b k i j| ≤ κ) (hη : ∀ i, |η i| ≤ t)
    (ht2 : 2 * (n * (t * (M * n))) ≤ 1)
    (hmain : κ * n + n * (n * (M * (t * (M * n)))) ≤ δ + C * (2 * ∑ i, η i * η i)) :
    let g : Fin n → ℝ := fun l ↦ -∑ i, ∑ j, b l i j * (ξ i * ξ j)
    0 ≤ s * g k +
      s / 2 * ∑ i, ∑ j, a i j * (η i * g j + η j * g i + (ξ i * ξ j + ξ i * ξ j)) +
      δ * (2 * ∑ i, (η i * g i + ξ i * ξ i)) +
      C * (2 * (∑ i, η i * η i) * (2 * ∑ i, (η i * g i + ξ i * ξ i)) +
        2 * ((2 * ∑ i, η i * ξ i) * (2 * ∑ i, η i * ξ i))) := by
  intro g
  set N := ∑ i, ξ i * ξ i with hN
  set R := ∑ i, η i * η i with hR
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hg : ∀ l, |g l| ≤ M * n * N := fun l ↦ by
    simp only [g, abs_neg]
    exact abs_quad_le (hb l) ξ
  have hηg : ∀ i j, |η i * g j| ≤ t * (M * n * N) := fun i j ↦ by
    rw [abs_mul]
    exact mul_le_mul (hη i) (hg j) (abs_nonneg _) ht
  -- the second derivative of `R`
  have h1 : |∑ i, η i * g i| ≤ n * (t * (M * n * N)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hηg i i).trans ?_)
    simp
  have h2 : N ≤ 2 * ∑ i, (η i * g i + ξ i * ξ i) := by
    rw [Finset.sum_add_distrib, ← hN]
    have := (abs_le.1 h1).1
    nlinarith [mul_le_mul_of_nonneg_right ht2 hN0]
  -- the error term
  have h3 : |∑ i, ∑ j, (a i j - b k i j) * (ξ i * ξ j)| ≤ κ * n * N := abs_quad_le hab ξ
  have h4 : |∑ i, ∑ j, a i j * ((η i * g j + η j * g i) / 2)| ≤ n * (n * (M * (t * (M * n * N)))) := by
    have h5 : ∀ i j, |a i j * ((η i * g j + η j * g i) / 2)| ≤ M * (t * (M * n * N)) := fun i j ↦ by
      rw [abs_mul]
      refine mul_le_mul (ha i j) ?_ (abs_nonneg _) hM
      have e1 := abs_le.1 (hηg i j)
      have e2 := abs_le.1 (hηg j i)
      rw [abs_le]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h5 i j)).trans ?_)
    simp
  have h6 : s * g k + s / 2 * ∑ i, ∑ j, a i j * (η i * g j + η j * g i + (ξ i * ξ j + ξ i * ξ j)) =
      s * (∑ i, ∑ j, (a i j - b k i j) * (ξ i * ξ j) + ∑ i, ∑ j, a i j * ((η i * g j + η j * g i) / 2)) := by
    simp only [g, sub_mul, Finset.sum_sub_distrib]
    rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div, ← mul_add]
    congr 1
    rw [neg_add_eq_sub, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h7 : -((κ * n + n * (n * (M * (t * (M * n))))) * N) ≤
      s * (∑ i, ∑ j, (a i j - b k i j) * (ξ i * ξ j) + ∑ i, ∑ j, a i j * ((η i * g j + η j * g i) / 2)) := by
    have e1 := abs_le.1 h3
    have e2 := abs_le.1 h4
    rcases hs with rfl | rfl <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  have h8 := mul_le_mul_of_nonneg_right hmain hN0
  have h9 := mul_le_mul_of_nonneg_left h2 hδ
  have h10 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (mul_nonneg zero_le_two hR0))
  have h11 : 0 ≤ C * (2 * ((2 * ∑ i, η i * ξ i) * (2 * ∑ i, η i * ξ i))) :=
    mul_nonneg hC (mul_nonneg zero_le_two (mul_self_nonneg _))
  rw [h6]
  linarith

end Algebra

/-! ### Calculus on the manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A smooth function is differentiable. -/
private lemma mdiff (f : C^∞⟮I, S; ℝ⟯) (x : S) : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  f.contMDiff.mdifferentiableAt (by simp)

/-- The value at a point, as a homomorphism of algebras. -/
private noncomputable def evalAt (x : S) : C^∞⟮I, S; ℝ⟯ →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : S ↦ ℝ) x).comp ContMDiffMap.coeFnAlgHom

private lemma evalAt_apply (x : S) (f : C^∞⟮I, S; ℝ⟯) : evalAt x f = f x := rfl

/-- The derivative in the direction of a tangent vector, as a linear map. -/
private noncomputable def derivAt (x : S) (u : TangentSpace I x) : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] ℝ where
  toFun f := mvfderiv I f x u
  map_add' f g := by
    have h : mvfderiv I (⇑(f + g)) x = mvfderiv I f x + mvfderiv I g x := by
      simpa using mvfderiv_add (I := I) (F := ℝ) (mdiff f x) (mdiff g x)
    rw [h]
    rfl
  map_smul' c f := by
    have h1 : (⇑(c • f) : S → ℝ) = (fun _ ↦ c) * ⇑f := rfl
    have h := mvfderiv_mul (I := I) (𝕜 := ℝ) (f := fun _ : S ↦ c) (g := f) (x := x) mdifferentiableAt_const (mdiff f x)
    rw [h1, h, mvfderiv_const]
    simp

private lemma derivAt_apply (x : S) (u : TangentSpace I x) (f : C^∞⟮I, S; ℝ⟯) : derivAt x u f = mvfderiv I f x u := rfl

private lemma derivAt_mul (x : S) (u : TangentSpace I x) (f g : C^∞⟮I, S; ℝ⟯) :
    derivAt x u (f * g) = evalAt x f * derivAt x u g + evalAt x g * derivAt x u f := by
  have h := mvfderiv_mul (I := I) (𝕜 := ℝ) (mdiff f x) (mdiff g x)
  simp only [derivAt_apply, evalAt_apply]
  rw [show (⇑(f * g) : S → ℝ) = ⇑f * ⇑g from rfl, h]
  rfl

private lemma derivAt_one (x : S) (u : TangentSpace I x) : derivAt x u (1 : C^∞⟮I, S; ℝ⟯) = 0 := by
  have h := derivAt_mul x u (1 : C^∞⟮I, S; ℝ⟯) 1
  rw [one_mul, map_one (evalAt (I := I) x)] at h
  linarith

variable [IsManifold I ∞ S]

/-- The connection form at a point applied to two tangent vectors, as a linear map. -/
private noncomputable def hessAt (D : HessianConnection I S) (x : S) (u v : TangentSpace I x) : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] ℝ where
  toFun f := D.hessian f x u v
  map_add' f g := by simp [map_add]
  map_smul' c f := by simp [map_smul]

private lemma hessAt_apply (D : HessianConnection I S) (x : S) (u v : TangentSpace I x) (f : C^∞⟮I, S; ℝ⟯) :
    hessAt D x u v f = D.hessian f x u v := rfl

private lemma hessAt_mul (D : HessianConnection I S) (x : S) (u v : TangentSpace I x) (f g : C^∞⟮I, S; ℝ⟯) :
    hessAt D x u v (f * g) = evalAt x f * hessAt D x u v g + evalAt x g * hessAt D x u v f +
      (derivAt x u f * derivAt x v g + derivAt x v f * derivAt x u g) :=
  GermHessian.mul D f g x u v

private lemma hessAt_one (D : HessianConnection I S) (x : S) (u v : TangentSpace I x) :
    hessAt D x u v (1 : C^∞⟮I, S; ℝ⟯) = 0 := by
  have h := hessAt_mul D x u v 1 1
  rw [one_mul, map_one (evalAt (I := I) x), derivAt_one, derivAt_one] at h
  linarith

omit [IsManifold I ∞ S] in
/-- The first and second partial derivatives of a smooth function are continuous at the points of
the domain of the coordinates. -/
private lemma continuousAt_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (i j : Fin n) :
    ContinuousAt (z.coordDeriv i f) x ∧ ContinuousAt (z.coordDeriv i (z.coordDeriv j f)) x := by
  let e := z.toOpenPartialHomeomorph
  let F : (Fin n → ℝ) → ℝ := fun y ↦ f (e.symm y)
  have hF : ContDiffOn ℝ ∞ F e.target := (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm).contDiffOn
  have hpart : ∀ (l : Fin n) (G : (Fin n → ℝ) → ℝ), ContDiffOn ℝ ∞ G e.target → ContDiffOn ℝ ∞ (partialDeriv l G) e.target := by
    intro l G hG
    exact (hG.fderiv_of_isOpen e.open_target (by simp)).clm_apply contDiffOn_const
  have hcomp : ∀ G : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ G e.target → ContinuousAt (fun y ↦ G (e y)) x := by
    intro G hG
    exact (hG.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))).comp (e.continuousAt hx)
  refine ⟨hcomp _ (hpart i F hF), ?_⟩
  have hc : ContDiffOn ℝ ∞ (fun y ↦ z.coordDeriv j f (e.symm y)) e.target := by
    refine (hpart j F hF).congr fun y hy ↦ ?_
    simp only [LocalCoordinates.coordDeriv]
    rw [show z.toOpenPartialHomeomorph (e.symm y) = y from e.right_inv hy]
  exact hcomp _ (hpart i _ hc)

variable [FiniteDimensional ℝ E] [T2Space S]

/-- One convex test function: on a neighborhood `U` where the symbols are at most `M` and the
coordinates vary by at most a small `t`, for every center `p` in `U` there is a smooth function
convex on `U` whose derivatives at `p` are prescribed up to `2 δ`. -/
private lemma exists_test (D : HessianConnection I S) {n : ℕ} (z : LocalCoordinates I S n) {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hg : z.IsChristoffelSymbol D.hessian Γ) {U : Set S} (hUo : IsOpen U) (hU : U ⊆ z.source) {F : Fin n → C^∞⟮I, S; ℝ⟯}
    (hF : ∀ q ∈ U, ∀ i, F i q = z q i) {M t : ℝ} (hM0 : 0 ≤ M) (hM : ∀ q ∈ U, ∀ k i j, |Γ k i j q| ≤ M) (ht0 : 0 < t)
    (ht : 2 * (n * (t * (M * n))) ≤ 1) (hη : ∀ p ∈ U, ∀ q ∈ U, ∀ i, |z q i - z p i| ≤ t) {p : S} (hp : p ∈ U) (k : Fin n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : C^∞⟮I, S; ℝ⟯, D.IsConvexOn f U ∧ (∀ i, z.coordDeriv i f p = if i = k then s else 0) ∧
      ∀ i j, z.coordDeriv i (z.coordDeriv j f) p = s * Γ k i j p + if i = j then 2 * δ else 0 := by
  let e := z.toOpenPartialHomeomorph
  let h : Fin n → C^∞⟮I, S; ℝ⟯ := fun i ↦ F i - z p i • (1 : C^∞⟮I, S; ℝ⟯)
  have hev : ∀ q ∈ U, ∀ i, evalAt q (h i) = z q i - z p i := by
    intro q hq i
    rw [map_sub, map_smul, map_one, evalAt_apply, hF q hq i, smul_eq_mul, mul_one]
  have hd : ∀ q (u : TangentSpace I q) i, derivAt q u (h i) = derivAt q u (F i) := by
    intro q u i
    rw [map_sub, map_smul, derivAt_one, smul_zero, sub_zero]
  have hL : ∀ q (u v : TangentSpace I q) i, hessAt D q u v (h i) = hessAt D q u v (F i) := by
    intro q u v i
    rw [map_sub, map_smul, hessAt_one, smul_zero, sub_zero]
  have hgerm : ∀ q ∈ U, ∀ i, ∀ᶠ y in 𝓝 q, F i y = z y i := fun q hq i ↦ by
    filter_upwards [hUo.mem_nhds hq] with y hy using hF y hy i
  have hdz : ∀ q ∈ U, ∀ (u : TangentSpace I q) i, mvfderiv I (fun y ↦ z y i) q u = derivAt q u (F i) := fun q hq u i ↦ by
    rw [derivAt_apply, mvfderiv_congr_of_eventuallyEq (hgerm q hq i)]
  have hframe : ∀ q ∈ U, ∀ l i j, hessAt D q (z.coordVector i q) (z.coordVector j q) (F l) = -Γ l i j q := fun q hq l i j ↦ by
    rw [(LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hg (hU hq) l).2 (F l) (hgerm q hq l) i j, neg_neg, hessAt_apply]
  have hquad : ∀ q ∈ U, ∀ (u : TangentSpace I q) l,
      hessAt D q u u (F l) = -∑ i, ∑ j, Γ l i j q * (derivAt q u (F i) * derivAt q u (F j)) := by
    intro q hq u l
    rw [hessAt_apply, eq_sum_apply_coordVector z (hU hq) (D.hessian (F l) q) u u, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdz q hq u i, hdz q hq u j, ← hessAt_apply, hframe q hq l i j]
    ring
  -- a neighborhood of `p` where the symbols vary little
  set K : ℝ := n + n * (n * (M * (M * n))) with hK
  have hK0 : 0 ≤ K := by positivity
  set τ : ℝ := δ / (K + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτK : τ * K ≤ δ := by
    have : τ * (K + 1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hcont : ∀ i j, ∀ᶠ w in 𝓝 (z p), |Γ k i j (e.symm w) - Γ k i j p| < τ := by
    intro i j
    have h1 : ContinuousAt e.symm (e p) := e.continuousAt_symm (e.map_source (hU hp))
    have h2 : ContinuousAt (Γ k i j) (e.symm (e p)) := by
      rw [e.left_inv (hU hp)]
      exact (hg.contMDiffOn k i j).continuousOn.continuousAt (e.open_source.mem_nhds (hU hp))
    have h3 : Tendsto (fun w ↦ Γ k i j (e.symm w)) (𝓝 (e p)) (𝓝 (Γ k i j p)) := by
      have h4 := (ContinuousAt.comp h2 h1).tendsto
      simpa only [Function.comp_def, e.left_inv (hU hp)] using h4
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 h3) τ hτ0
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hcont i j)
  set c := min r τ with hc
  have hc0 : 0 < c := lt_min hr0 hτ0
  set B : ℝ := 2 * M * n + n * (n * (M * (t * (M * n)))) with hB
  have hB0 : 0 ≤ B := by positivity
  set C : ℝ := B / (2 * c ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  let f := testFn h k (fun i j ↦ Γ k i j p) s δ C
  have hhess : ∀ q (u v : TangentSpace I q), hessAt D q u v f = _ := fun q u v ↦
    hess_testFn (evalAt q) (derivAt q u) (derivAt q v) (hessAt D q u v) (derivAt_mul q u) (derivAt_mul q v) (hessAt_mul D q u v)
      h k (fun i j ↦ Γ k i j p) s δ C
  have hder : ∀ q (u : TangentSpace I q), derivAt q u f = _ := fun q u ↦
    deriv_testFn (evalAt q) (derivAt q u) (derivAt_mul q u) h k (fun i j ↦ Γ k i j p) s δ C
  -- values at the center
  have hframe1 : ∀ i j, derivAt p (z.coordVector i p) (F j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [← hdz p hp, (mvfderiv_coordVector z (hU hp) i).1 j]
  have hd1 : ∀ i, z.coordDeriv i f p = if i = k then s else 0 := by
    intro i
    rw [← (mvfderiv_coordVector z (hU hp) i).2 f (mdiff f p), ← derivAt_apply, hder]
    simp [hev p hp, hd, hframe1]
  have hd2 : ∀ i j, z.coordDeriv i (z.coordDeriv j f) p = s * Γ k i j p + if i = j then 2 * δ else 0 := by
    intro i j
    have h1 := hg.apply_coordVector f p (hU hp) i j
    rw [← hessAt_apply, hhess] at h1
    simp only [hev p hp, hd, hL, hframe1, hframe p hp, hd1, sub_self, zero_mul, zero_add, mul_zero, add_zero, mul_add,
      Finset.sum_add_distrib, Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    rw [hg.symm k j i p (hU hp)] at h1
    split_ifs at h1 ⊢ <;> linarith
  refine ⟨f, ⟨f.contMDiff.contMDiffOn, ?_⟩, hd1, hd2⟩
  intro g q hq hgf u
  rw [HessianConnection_hessian_congr D hgf, ← hessAt_apply, hhess]
  simp only [hev q hq, hd, hL, hquad q hq]
  have hdiff : ∀ i j, |Γ k i j p - Γ k i j q| ≤ 2 * M := fun i j ↦ by
    have e1 := abs_le.1 (hM p hp k i j)
    have e2 := abs_le.1 (hM q hq k i j)
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  by_cases hfar : c ^ 2 ≤ ∑ i, (z q i - z p i) * (z q i - z p i)
  · refine testFn_nonneg (M := M) (κ := 2 * M) (t := t) (b := fun l i j ↦ Γ l i j q) hs hδ.le hC0 hM0 ht0.le
      (hM p hp k) (hM q hq) hdiff (hη p hp q hq) ht ?_
    have h1 : C * (2 * c ^ 2) = B := div_mul_cancel₀ _ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hfar hC0
    linarith
  · push Not at hfar
    have hclose : ∀ i, |z q i - z p i| < c := fun i ↦ by
      refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ hfar) hc0.le
      rw [sq]
      exact Finset.single_le_sum (f := fun i ↦ (z q i - z p i) * (z q i - z p i)) (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have hdist : dist (z q) (z p) < r := by
      refine (dist_pi_lt_iff hr0).2 fun i ↦ ?_
      rw [Real.dist_eq]
      exact (hclose i).trans_le (min_le_left _ _)
    have hsmall : ∀ i j, |Γ k i j p - Γ k i j q| ≤ τ := fun i j ↦ by
      have h1 := hr hdist i j
      rw [show e.symm (z q) = q from e.left_inv (hU hq)] at h1
      rw [abs_sub_comm]
      exact h1.le
    have hmin : min τ t ≤ τ := min_le_left _ _
    have hmin' : min τ t ≤ t := min_le_right _ _
    have hmin0 : 0 ≤ min τ t := (lt_min hτ0 ht0).le
    refine testFn_nonneg (M := M) (κ := τ) (t := min τ t) (b := fun l i j ↦ Γ l i j q) hs hδ.le hC0 hM0 hmin0
      (hM p hp k) (hM q hq) hsmall (fun i ↦ le_min ((hclose i).le.trans (min_le_right _ _)) (hη p hp q hq i)) ?_ ?_
    · refine le_trans ?_ ht
      gcongr
    · have h1 : (n : ℝ) * (n * (M * (min τ t * (M * n)))) ≤ n * (n * (M * (τ * (M * n)))) := by gcongr
      have h2 : 0 ≤ C * (2 * ∑ i, (z q i - z p i) * (z q i - z p i)) :=
        mul_nonneg hC0 (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
      have h3 : τ * n + n * (n * (M * (τ * (M * n)))) = τ * K := by rw [hK]; ring
      linarith

end Manifold

/-- Convex tests on one neighborhood: near every point there are one open set `U` and a countable
family of smooth functions, convex on `U`, such that at every point `y` of `U` the first and second
partial derivatives of members of the family come arbitrarily close to `± δ_{ik}` and
`± Γ^k_{ij}(y)`. -/
theorem ConvexJets.tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    [T2Space S] [SecondCountableTopology S] (D : HessianConnection I S) (x : S) {n : ℕ} (z : LocalCoordinates I S n)
    (hx : x ∈ z.source) {Γ : Fin n → Fin n → Fin n → S → ℝ} (hg : z.IsChristoffelSymbol D.hessian Γ) :
    ∃ (U : Set S) (T : Set (C^∞⟮I, S; ℝ⟯)), IsOpen U ∧ x ∈ U ∧ U ⊆ z.source ∧ T.Countable ∧ (∀ f ∈ T, D.IsConvexOn f U) ∧
      ∀ y ∈ U, ∀ k : Fin n, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ ε : ℝ, 0 < ε → ∃ f ∈ T,
        (∀ i, |z.coordDeriv i f y - (if i = k then s else 0)| < ε) ∧
          ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - s * Γ k i j y| < ε := by
  have hso : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  have hzc : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff.comp_contMDiffOn z.contMDiffOn
  have hΓc : ∀ k i j, ∀ y ∈ z.source, ContinuousAt (Γ k i j) y := fun k i j y hy ↦
    (hg.contMDiffOn k i j).continuousOn.continuousAt (hso.mem_nhds hy)
  choose F hF using fun i ↦ exists_contMDiffMap_eventuallyEq I hso (hzc i) hx
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le fun a : Fin n × Fin n × Fin n ↦ |Γ a.1 a.2.1 a.2.2 x|
  set M := max M₀ 0 + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  set t : ℝ := 1 / (2 * (n * (M * n)) + 1) with htdef
  have ht0 : 0 < t := by positivity
  have ht : 2 * (n * (t * (M * n))) ≤ 1 := by
    have h1 : t * (2 * (n * (M * n)) + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hN : ∀ᶠ q in 𝓝 x, q ∈ z.source ∧ (∀ i, F i q = z q i) ∧ (∀ k i j, |Γ k i j q| < M) ∧ ∀ i, |z q i - z x i| < t / 2 := by
    refine Eventually.and (hso.mem_nhds hx) ((eventually_all.2 hF).and (Eventually.and ?_ ?_))
    · refine eventually_all.2 fun k ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      refine (hΓc k i j x hx).abs.tendsto.eventually_lt_const ?_
      have h1 := hM₀ (k, i, j)
      have h2 := le_max_left M₀ 0
      simp only at h1
      linarith
    · refine eventually_all.2 fun i ↦ ?_
      have h1 : ContinuousAt (fun q ↦ |z q i - z x i|) x :=
        (((hzc i).continuousOn.continuousAt (hso.mem_nhds hx)).sub continuousAt_const).abs
      refine h1.tendsto.eventually_lt_const ?_
      simpa using ht0
  obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.1 hN
  have hU : U ⊆ z.source := fun q hq ↦ (hUN hq).1
  have hη : ∀ p ∈ U, ∀ q ∈ U, ∀ i, |z q i - z p i| ≤ t := fun p hp q hq i ↦ by
    have e1 := abs_lt.1 ((hUN hp).2.2.2 i)
    have e2 := abs_lt.1 ((hUN hq).2.2.2 i)
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  -- a countable family for one index, one sign and one tolerance
  have key : ∀ (k : Fin n) (s : ℝ), (s = 1 ∨ s = -1) → ∀ ε : ℝ, 0 < ε → ∃ T : Set (C^∞⟮I, S; ℝ⟯), T.Countable ∧
      (∀ f ∈ T, D.IsConvexOn f U) ∧ ∀ y ∈ U, ∃ f ∈ T, (∀ i, |z.coordDeriv i f y - (if i = k then s else 0)| < ε) ∧
        ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - s * Γ k i j y| < ε := by
    intro k s hs ε hε
    have hone : ∀ p ∈ U, ∃ f : C^∞⟮I, S; ℝ⟯, D.IsConvexOn f U ∧
        {y | (∀ i, |z.coordDeriv i f y - (if i = k then s else 0)| < ε) ∧
          ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - s * Γ k i j y| < ε} ∈ 𝓝[U] p := by
      intro p hp
      obtain ⟨f, hf, h1, h2⟩ := exists_test D z hg hUo hU (fun q hq ↦ (hUN hq).2.1) hM0
        (fun q hq k i j ↦ ((hUN hq).2.2.1 k i j).le) ht0 ht hη hp k hs (δ := ε / 4) (by positivity)
      refine ⟨f, hf, mem_nhdsWithin_of_mem_nhds ?_⟩
      refine Filter.Eventually.and (eventually_all.2 fun i ↦ ?_) (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)
      · refine ((continuousAt_coordDeriv z f (hU hp) i i).1.sub continuousAt_const).abs.tendsto.eventually_lt_const ?_
        simpa [h1 i] using hε
      · refine ((continuousAt_coordDeriv z f (hU hp) i j).2.sub
          (continuousAt_const.mul (hΓc k i j p (hU hp)))).abs.tendsto.eventually_lt_const ?_
        change |z.coordDeriv i (z.coordDeriv j f) p - s * Γ k i j p| < ε
        rw [h2 i j, add_sub_cancel_left]
        split_ifs
        · rw [abs_of_pos (by positivity)]
          linarith
        · simpa using hε
    choose! f hf hfU using hone
    obtain ⟨v, hvU, hv, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hfU
    refine ⟨f '' v, hv.image f, ?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hf p (hvU hp)
    · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 (hcov hy)
      exact ⟨f p, ⟨p, hp, rfl⟩, hyp⟩
  have key' : ∀ a : Fin n × Bool × ℕ, ∃ T : Set (C^∞⟮I, S; ℝ⟯), T.Countable ∧ (∀ f ∈ T, D.IsConvexOn f U) ∧ ∀ y ∈ U, ∃ f ∈ T,
      (∀ i, |z.coordDeriv i f y - (if i = a.1 then (if a.2.1 then 1 else -1) else 0)| < 1 / ((a.2.2 : ℝ) + 1)) ∧
        ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - (if a.2.1 then 1 else -1) * Γ a.1 i j y| < 1 / ((a.2.2 : ℝ) + 1) := fun a ↦
    key a.1 (if a.2.1 then 1 else -1) (by cases a.2.1 <;> simp) _ (by positivity)
  choose T hTc hTconv hT using key'
  refine ⟨U, ⋃ a, T a, hUo, hxU, hU, Set.countable_iUnion hTc, fun f hf ↦ ?_, fun y hy k s hs ε hε ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hf
    exact hTconv a f ha
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ℝ) else -1) = s := by
      rcases hs with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨f, hf, h1, h2⟩ := hT (k, b, m) y hy
    simp only [hb] at h1 h2
    exact ⟨f, Set.mem_iUnion.2 ⟨_, hf⟩, fun i ↦ (h1 i).trans hm, fun i j ↦ (h2 i j).trans hm⟩

end Kallenberg.Internal.StochasticGeometry
