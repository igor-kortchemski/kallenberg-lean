/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Feller processes: the second-order Taylor polynomial of a smooth function

The polynomial `f x + f'(x) (y - x) + ½ f''(x) (y - x, y - x)`, its first two derivatives at `x`,
its form in coordinates on `ℝ^d`, and the bound `o(‖y - x‖²)` for a smooth function with zero value
and zero first two derivatives at `x`. Used for [kallenberg2021], Theorem 17.24. -/

@[expose] public section

open scoped Topology ContDiff

namespace Kallenberg.Internal.Feller

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous bilinear form associated with the second derivative of `f` at `x`. -/
noncomputable def taylorQuadratic (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearEquiv.toContinuousLinearMap
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv).comp
    ((iteratedFDeriv ℝ 2 f x).curryLeft)

/-- The values of `taylorQuadratic` are those of the second iterated derivative. -/
theorem taylorQuadratic_apply (f : E → ℝ) (x v w : E) :
    taylorQuadratic f x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
  simp [taylorQuadratic, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]

/-- The second-order Taylor polynomial of `f` at `x`. -/
noncomputable def taylorPolynomial (f : E → ℝ) (x : E) : E → ℝ := fun y =>
  f x + fderiv ℝ f x (y - x) + (1 / 2 : ℝ) * taylorQuadratic f x (y - x) (y - x)

private noncomputable def taylorSecondDerivative (B : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E)).comp
      (ContinuousLinearMap.precompR E B)) +
    ((ContinuousLinearMap.precompL E B) (ContinuousLinearMap.id ℝ E)))

private lemma taylorSecondDerivative_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v h : E) :
    taylorSecondDerivative B v h = (1 / 2 : ℝ) * (B v h + B h v) := by
  simp [taylorSecondDerivative, mul_add]

private lemma fderiv_taylorPolynomial (f : E → ℝ) (x y : E) :
    fderiv ℝ (taylorPolynomial f x) y =
      fderiv ℝ f x + taylorSecondDerivative (taylorQuadratic f x) (y - x) := by
  have hdiff : HasFDerivAt (fun z : E => z - x) (ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).sub_const x
  have hlin : HasFDerivAt (fun z : E => fderiv ℝ f x (z - x)) (fderiv ℝ f x) y := by
    have := (fderiv ℝ f x).hasFDerivAt.comp y hdiff
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using this
  have hquad : HasFDerivAt (fun z : E => taylorQuadratic f x (z - x) (z - x))
      (((ContinuousLinearMap.precompR E (taylorQuadratic f x)) (y - x))
          (ContinuousLinearMap.id ℝ E) +
       ((ContinuousLinearMap.precompL E (taylorQuadratic f x))
          (ContinuousLinearMap.id ℝ E)) (y - x)) y :=
    (taylorQuadratic f x).hasFDerivAt_of_bilinear hdiff hdiff
  have hhalf : HasFDerivAt (fun z : E => (1 / 2 : ℝ) * taylorQuadratic f x (z - x) (z - x))
      ((1 / 2 : ℝ) • (((ContinuousLinearMap.precompR E (taylorQuadratic f x)) (y - x))
          (ContinuousLinearMap.id ℝ E) +
       ((ContinuousLinearMap.precompL E (taylorQuadratic f x))
          (ContinuousLinearMap.id ℝ E)) (y - x))) y :=
    hquad.const_mul (1 / 2 : ℝ)
  have hconst : HasFDerivAt (fun _ : E => f x) (0 : E →L[ℝ] ℝ) y :=
    hasFDerivAt_const (f x) y
  have hsum := (hconst.add hlin).add hhalf
  have hfun : taylorPolynomial f x =
      (((fun _ : E => f x) + fun z => fderiv ℝ f x (z - x)) +
        fun z => (1 / 2 : ℝ) * taylorQuadratic f x (z - x) (z - x)) := by
    funext z
    simp [taylorPolynomial, add_assoc]
  rw [hfun]
  simpa [taylorSecondDerivative, mul_add] using hsum.fderiv

private lemma hasFDerivAt_affine_add (L : E →L[ℝ] ℝ) (C : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y : E => L + C (y - x)) C x := by
  have hdiff : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hlin : HasFDerivAt (fun y : E => C (y - x)) C x := by
    have := C.hasFDerivAt.comp x hdiff
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using this
  have hconst : HasFDerivAt (fun _ : E => L) (0 : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hasFDerivAt_const L x
  convert hconst.add hlin using 1
  ext y
  simp

/-- The Taylor polynomial of a smooth function `f` at `x` has the same second derivative at `x` as
`f`. -/
theorem hasFDerivAt_fderiv_taylorPolynomial (f : E → ℝ) (x : E) (hf : ContDiff ℝ ∞ f) :
    HasFDerivAt (fderiv ℝ (taylorPolynomial f x)) (fderiv ℝ (fderiv ℝ f) x) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hCeq : taylorSecondDerivative (taylorQuadratic f x) = fderiv ℝ (fderiv ℝ f) x := by
    ext v h
    have h1 : taylorQuadratic f x v h = fderiv ℝ (fderiv ℝ f) x v h := by
      rw [taylorQuadratic_apply]
      exact iteratedFDeriv_two_apply f x ![v, h]
    have h2 : taylorQuadratic f x h v = fderiv ℝ (fderiv ℝ f) x v h := by
      have h2a : taylorQuadratic f x h v = fderiv ℝ (fderiv ℝ f) x h v := by
        rw [taylorQuadratic_apply]
        exact iteratedFDeriv_two_apply f x ![h, v]
      rw [h2a, hsymm.eq h v]
    calc taylorSecondDerivative (taylorQuadratic f x) v h
        = (1 / 2 : ℝ) * (taylorQuadratic f x v h + taylorQuadratic f x h v) :=
          taylorSecondDerivative_apply _ v h
      _ = fderiv ℝ (fderiv ℝ f) x v h := by
          rw [h1, h2]
          ring
  have hfun : fderiv ℝ (taylorPolynomial f x) =
      fun y : E => fderiv ℝ f x + taylorSecondDerivative (taylorQuadratic f x) (y - x) := by
    funext y
    exact fderiv_taylorPolynomial f x y
  rw [hfun, hCeq]
  exact hasFDerivAt_affine_add (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) x

/-- The Taylor polynomial is smooth. -/
theorem contDiff_taylorPolynomial (f : E → ℝ) (x : E) : ContDiff ℝ ∞ (taylorPolynomial f x) := by
  unfold taylorPolynomial taylorQuadratic
  fun_prop

/-- The Taylor polynomial of `f` at `x` has the same first derivative at `x` as `f`. -/
theorem hasFDerivAt_taylorPolynomial (f : E → ℝ) (x : E) :
    HasFDerivAt (taylorPolynomial f x) (fderiv ℝ f x) x := by
  have h : HasFDerivAt (taylorPolynomial f x) (fderiv ℝ (taylorPolynomial f x) x) x :=
    (contDiff_taylorPolynomial f x).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
  rwa [fderiv_taylorPolynomial, sub_self, map_zero, add_zero] at h

/-- A smooth function whose value and first two derivatives vanish at `x` is `o(‖y - x‖²)` as `y`
tends to `x`. -/
theorem isLittleO_sq_of_smooth_fderiv_eq_zero {f : E → ℝ} {x : E} (hf : ContDiff ℝ ∞ f)
    (hf0 : f x = 0)
    (hdf0 : fderiv ℝ f x = 0)
    (hddf0 : fderiv ℝ (fderiv ℝ f) x = 0) :
    f =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  let g : E → E →L[ℝ] ℝ := fderiv ℝ f
  have hg_smooth : ContDiff ℝ ∞ g := by
    simpa [g] using hf.fderiv_right (m := ∞) (by simp)
  have hddf_eq : fderiv ℝ g x = 0 := by simpa [g] using hddf0
  have hdfg_cont : Continuous (fderiv ℝ g) := hg_smooth.continuous_fderiv (by simp)
  have hsmall1 : fderiv ℝ g =o[𝓝 x] fun y => ‖y - x‖ ^ 0 := by
    change fderiv ℝ g =o[𝓝 x] fun _ : E => (1 : ℝ)
    refine (Asymptotics.isLittleO_one_iff
      (f := (fderiv ℝ g : E → (E →L[ℝ] (E →L[ℝ] ℝ)))) ℝ).mpr ?_
    have := hdfg_cont.tendsto x
    simpa [hddf_eq] using this
  have hsmall1' : fderiv ℝ g =o[𝓝[Set.univ] x] fun y => ‖y - x‖ ^ 0 := by
    rwa [nhdsWithin_univ]
  have hderiv1 : ∀ y ∈ (Set.univ : Set E), HasFDerivWithinAt g (fderiv ℝ g y) Set.univ y := by
    intro y _
    exact (hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hfirst := Convex.isLittleO_pow_succ (s := (Set.univ : Set E)) convex_univ (Set.mem_univ x)
    (n := 0) hderiv1 hsmall1'
  have hg_little : g =o[𝓝 x] fun y => ‖y - x‖ := by
    rw [nhdsWithin_univ] at hfirst
    simpa [hdf0, g] using hfirst
  have hderiv2 : ∀ y ∈ (Set.univ : Set E), HasFDerivWithinAt f (g y) Set.univ y := by
    intro y _
    exact (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hg_little' : g =o[𝓝[Set.univ] x] fun y => ‖y - x‖ ^ 1 := by
    rw [nhdsWithin_univ]
    simpa using hg_little
  have hsecond := Convex.isLittleO_pow_succ (s := (Set.univ : Set E)) convex_univ (Set.mem_univ x)
    (n := 1) hderiv2 hg_little'
  rw [nhdsWithin_univ] at hsecond
  simpa [hf0] using hsecond

end Normed

section Coordinates

variable {d : ℕ}

private lemma euclidean_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma clm_apply_eq_sum_single
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euclidean_sum_single v]
  simp [map_sum, map_smul]

private lemma clm2_apply_eq_sum_single
    (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    Q v w = ∑ i, ∑ j, v i * w j * Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  conv_lhs => rw [euclidean_sum_single v]
  simp only [map_sum, map_smul]
  rw [sum_apply]
  simp only [smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Q (EuclideanSpace.single i 1) w =
      ∑ j, w j * Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    clm_apply_eq_sum_single (Q (EuclideanSpace.single i 1)) w
  rw [h]
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Taylor polynomial on `ℝ^d`, written with the partial derivatives. -/
theorem taylorPolynomial_eq_coord (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    taylorPolynomial f x = fun y =>
      f x + (∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) * (y i - x i)) +
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
            ((y i - x i) * (y j - x j)) := by
  funext y
  let v : EuclideanSpace ℝ (Fin d) := y - x
  change f x + fderiv ℝ f x v + (1 / 2 : ℝ) * taylorQuadratic f x v v = _
  rw [clm_apply_eq_sum_single (fderiv ℝ f x) v,
      clm2_apply_eq_sum_single (taylorQuadratic f x) v v]
  simp_rw [taylorQuadratic_apply]
  change f x + (∑ i, (y i - x i) * fderiv ℝ f x (EuclideanSpace.single i 1)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, (y i - x i) * (y j - x j) *
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = _
  have hS1 : (∑ i, (y i - x i) * fderiv ℝ f x (EuclideanSpace.single i 1)) =
      ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) * (y i - x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hS2 : (∑ i, ∑ j, (y i - x i) * (y j - x j) *
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      ∑ i, ∑ j, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
        ((y i - x i) * (y j - x j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hS1, hS2]

end Coordinates

end Kallenberg.Internal.Feller
