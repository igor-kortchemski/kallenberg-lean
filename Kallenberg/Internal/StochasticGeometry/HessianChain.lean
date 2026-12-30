/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.SmoothFactor

/-! # Auxiliary results: The full Hessian chain rule

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- A finite sum of smooth real functions is evaluated pointwise as the sum of their values. -/
private lemma smooth_sum_apply (n : ℕ) (F : Fin n → C^∞⟮I, S; ℝ⟯) (y : S) :
    (∑ i, F i) y = ∑ i, F i y := by
  have h := map_sum (ContMDiffMap.coeFnAddMonoidHom (I := I) (N := S) (I' := 𝓘(ℝ, ℝ))
    (G := ℝ) (n := ∞)) F Finset.univ
  have h' : ⇑(∑ i, F i) = ∑ i, (F i : S → ℝ) := by
    change (ContMDiffMap.coeFnAddMonoidHom (∑ i, F i) : S → ℝ) =
      ∑ i, (ContMDiffMap.coeFnAddMonoidHom (F i) : S → ℝ)
    exact h
  exact (congrFun h' y).trans (Finset.sum_apply _ _ _)

omit [IsManifold I ∞ S] in
/-- The derivative of a smooth composite `smoothComp φ hφ f` in a direction `w` is
`∑ j, ∂_j φ (f x) * df^j(w)`. -/
private lemma mvfderiv_smoothComp {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (f : Fin n → C^∞⟮I, S; ℝ⟯) (x : S) (w : TangentSpace I x) :
    mvfderiv I (smoothComp φ hφ f : S → ℝ) x w =
      ∑ j, partialDeriv j φ (fun k => f k x) * mvfderiv I (f j) x w := by
  let F : S → (Fin n → ℝ) := fun y k => f k y
  have hF_smooth : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ F :=
    contMDiff_pi_module_iff.2 fun k => (f k).contMDiff
  have hF_md : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) F x :=
    hF_smooth.mdifferentiableAt (by decide)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) φ (F x) :=
    hφ.contMDiff.mdifferentiableAt (by decide)
  have hcomp := mvfderiv_comp (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I) (x := x)
    (g := φ) (f := F) (hg := hφ_md) (hf := hF_md)
  have hcompw := congrArg (fun L => L w) hcomp
  change mvfderiv I (φ ∘ F) x w = _
  rw [hcompw]
  change mvfderiv 𝓘(ℝ, Fin n → ℝ) φ (F x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) F x w) = _
  rw [mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  set τ : Fin n → ℝ := (NormedSpace.fromTangentSpace (F x)).toContinuousLinearMap
      (mfderiv I 𝓘(ℝ, Fin n → ℝ) F x w) with hτ
  change fderiv ℝ φ (F x) τ = _
  rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv (F x) τ]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (τ j)]
  congr 1
  have hproj : ContDiff ℝ ∞ (fun z : Fin n → ℝ => z j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff
  have hproj_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (fun z : Fin n → ℝ => z j) (F x) :=
    hproj.contMDiff.mdifferentiableAt (by decide)
  have hcompj := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I) (x := x)
    (g := fun z : Fin n → ℝ => z j) (f := F) (hg := hproj_md) (hf := hF_md) (v := w)
  have hfj : ((fun z : Fin n → ℝ => z j) ∘ F) = (f j : S → ℝ) := rfl
  rw [hfj] at hcompj
  rw [hcompj]
  have hproj_deriv : mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun u : Fin n → ℝ => u j) (F x) =
      ContinuousLinearMap.proj j := by
    ext v
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x j))
      ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (fun u : Fin n → ℝ => u j) (F x)) v) = v j
    have h : (fun u : Fin n → ℝ => u j) =
        (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) := rfl
    rw [h, ContinuousLinearMap.mfderiv_eq]
    rfl
  rw [hproj_deriv]
  rfl

omit [IsManifold I ∞ S] in
/-- The two mixed second-order sums in the chain rule add up to the full second partial sum. -/
private lemma sum_second_partials_symm {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : Fin n → ℝ) (U V : Fin n → ℝ) :
    (∑ i, ∑ j, (partialDeriv j (partialDeriv i φ) a / 2) * (U i * V j)) +
      (∑ i, ∑ j, (partialDeriv j (partialDeriv i φ) a / 2) * (V i * U j)) =
    ∑ i, ∑ j, partialDeriv i (partialDeriv j φ) a * (U i * V j) := by
  have hsymm : ∀ i j, partialDeriv j (partialDeriv i φ) a =
      partialDeriv i (partialDeriv j φ) a := by
    intro i j
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) a := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
      exact (h1.differentiable (by simp)) a
    rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv i j hfd,
        Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv j i hfd]
    have hsym : IsSymmSndFDerivAt ℝ φ a := by
      apply hφ.contDiffAt.isSymmSndFDerivAt
      simp
    exact (IsSymmSndFDerivAt.eq hsym (Pi.single j 1) (Pi.single i 1))
  have hS1 : (∑ i, ∑ j, (partialDeriv j (partialDeriv i φ) a / 2) * (U i * V j)) =
      ∑ i, ∑ j, (partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm i j]
  have hS2 : (∑ i, ∑ j, (partialDeriv j (partialDeriv i φ) a / 2) * (V i * U j)) =
      ∑ i, ∑ j, (partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (V j) (U i)]
  rw [hS1, hS2]
  calc
    (∑ i, ∑ j, (partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j)) +
        (∑ i, ∑ j, (partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j))
      = ∑ i, ∑ j,
          ((partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j) +
            (partialDeriv i (partialDeriv j φ) a / 2) * (U i * V j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, partialDeriv i (partialDeriv j φ) a * (U i * V j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring

/-- Constant smooth real functions annihilate every Hessian connection. -/
private lemma hessian_const (D : HessianConnection I S) (c : ℝ) (x : S) (u v : TangentSpace I x) :
    D.hessian (⟨fun _ : S => c, contMDiff_const⟩ : C^∞⟮I, S; ℝ⟯) x u v = 0 := by
  have hone : D.hessian (1 : C^∞⟮I, S; ℝ⟯) x u v = 0 := by
    have hH := D.hessian_mul_self (1 : C^∞⟮I, S; ℝ⟯) x u v
    have h1 : (1 : C^∞⟮I, S; ℝ⟯) * 1 = 1 := one_mul 1
    have hval : (1 : C^∞⟮I, S; ℝ⟯) x = (1 : ℝ) := rfl
    have hd0 : mvfderiv I (1 : C^∞⟮I, S; ℝ⟯) x = 0 := by
      change mvfderiv I (fun _ : S => (1 : ℝ)) x = 0
      exact mvfderiv_const 1
    have hd1 : mvfderiv I (1 : C^∞⟮I, S; ℝ⟯) x u = 0 := congrArg (fun L => L u) hd0
    have hd2 : mvfderiv I (1 : C^∞⟮I, S; ℝ⟯) x v = 0 := congrArg (fun L => L v) hd0
    rw [h1, hval, hd1, hd2] at hH
    norm_num at hH
    linarith
  have hcst : (⟨fun _ : S => c, contMDiff_const⟩ : C^∞⟮I, S; ℝ⟯) =
      c • (1 : C^∞⟮I, S; ℝ⟯) := by
    apply ContMDiffMap.coe_injective
    funext y
    change c = ((c • (1 : C^∞⟮I, S; ℝ⟯)) : S → ℝ) y
    rw [Pi.smul_apply, ContMDiffMap.coe_one, Pi.one_apply]
    simp
  rw [hcst]
  change D.hessian (c • (1 : C^∞⟮I, S; ℝ⟯)) x u v = 0
  rw [D.hessian.map_smul]
  change c * D.hessian (1 : C^∞⟮I, S; ℝ⟯) x u v = 0
  rw [hone, mul_zero]

/-- [kallenberg2021], Theorem 35.5: the chain rule for a connection. For smooth functions
`f^1, …, f^n` on `S` and a smooth function `φ` on `ℝ^n`,
`∇(φ ∘ f) = ∑_i (∂_i φ ∘ f) ∇f^i + ∑_{i,j} (∂²_{ij} φ ∘ f) (df^i ⊗ df^j)`. The number `n` need not
be the dimension of `S`. No separation, dimension or boundary condition on `S` is needed. -/
theorem HessianConnection_hessian_smoothComp (D : HessianConnection I S) {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (f : Fin n → C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    D.hessian (smoothComp φ hφ f) x u v =
      ∑ i, partialDeriv i φ (fun k ↦ f k x) * D.hessian (f i) x u v +
      ∑ i, ∑ j, partialDeriv i (partialDeriv j φ) (fun k ↦ f k x) *
        (mvfderiv I (f i) x u * mvfderiv I (f j) x v) := by
  let a : Fin n → ℝ := fun k => f k x
  obtain ⟨h, hh_smooth, hφ_eq, hh_val, hh_deriv⟩ := SmoothFactor.factor hφ a
  let H : Fin n → C^∞⟮I, S; ℝ⟯ := fun i => smoothComp (h i) (hh_smooth i) f
  let c0 : C^∞⟮I, S; ℝ⟯ := ⟨fun _ : S => φ a, contMDiff_const⟩
  let ci : Fin n → C^∞⟮I, S; ℝ⟯ := fun i => ⟨fun _ : S => a i, contMDiff_const⟩
  have hdecomp : smoothComp φ hφ f = c0 + ∑ i, (f i - ci i) * H i := by
    ext y
    rw [ContMDiffMap.coe_add, Pi.add_apply,
      smooth_sum_apply n (fun i => (f i - ci i) * H i) y]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sub, Pi.sub_apply]
    simp only [c0, ci, H, smoothComp, ContMDiffMap.coeFn_mk]
    rw [hφ_eq (fun k => f k y)]
  let L : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] ℝ :=
    { toFun := fun g => D.hessian g x u v
      map_add' := by intro g₁ g₂; simp [map_add]
      map_smul' := by intro r g; simp [map_smul] }
  have hterm : ∀ i : Fin n,
      L ((f i - ci i) * H i) =
        partialDeriv i φ a * D.hessian (f i) x u v +
          (mvfderiv I (f i) x u * ∑ j, partialDeriv j (h i) a * mvfderiv I (f j) x v +
           mvfderiv I (f i) x v * ∑ j, partialDeriv j (h i) a * mvfderiv I (f j) x u) := by
    intro i
    let g : C^∞⟮I, S; ℝ⟯ := f i - ci i
    have hgx : g x = 0 := by
      change f i x - a i = 0
      simp [a]
    have hHx : (H i) x = partialDeriv i φ a := by
      change h i (fun k => f k x) = partialDeriv i φ a
      rw [← hh_val i]
    have hg_hess : D.hessian g x u v = D.hessian (f i) x u v := by
      change D.hessian (f i - ci i) x u v = D.hessian (f i) x u v
      rw [map_sub]
      change D.hessian (f i) x u v - D.hessian (ci i) x u v = D.hessian (f i) x u v
      rw [hessian_const D (a i) x u v, sub_zero]
    have hmd_fi : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i : S → ℝ) x :=
      (f i).contMDiff.mdifferentiableAt (by decide)
    have hmd_ci : MDifferentiableAt I 𝓘(ℝ, ℝ) (ci i : S → ℝ) x := by
      have hci_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : S => a i) := contMDiff_const
      exact hci_smooth.mdifferentiableAt (by decide)
    have hci_const : mvfderiv I (ci i : S → ℝ) x = 0 := by
      change mvfderiv I (fun _ : S => a i) x = 0
      exact mvfderiv_const (a i)
    have hg_mv : mvfderiv I (g : S → ℝ) x = mvfderiv I (f i) x := by
      change mvfderiv I ((f i : S → ℝ) - (ci i : S → ℝ)) x = _
      rw [mvfderiv_sub hmd_fi hmd_ci, hci_const, sub_zero]
    have hHg : ∀ w : TangentSpace I x, mvfderiv I (H i : S → ℝ) x w =
        ∑ j, partialDeriv j (h i) a * mvfderiv I (f j) x w := fun w =>
      mvfderiv_smoothComp (hh_smooth i) f x w
    change D.hessian (g * H i) x u v = _
    rw [GermHessian.mul D g (H i) x u v]
    rw [hgx, zero_mul, zero_add, hHx, hg_hess]
    have hgu : mvfderiv I (g : S → ℝ) x u = mvfderiv I (f i) x u :=
      congrArg (fun T => T u) hg_mv
    have hgv : mvfderiv I (g : S → ℝ) x v = mvfderiv I (f i) x v :=
      congrArg (fun T => T v) hg_mv
    rw [hgu, hgv, hHg v, hHg u]
  have hL : L (smoothComp φ hφ f) = ∑ i, L ((f i - ci i) * H i) := by
    rw [hdecomp, map_add, map_sum]
    have hc0 : L c0 = 0 := hessian_const D (φ a) x u v
    simp [hc0]
  change L (smoothComp φ hφ f) = _
  rw [hL, Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_add_distrib]
  congr 1
  have hB : ∀ i : Fin n,
      (mvfderiv I (f i) x u * ∑ j, partialDeriv j (h i) a * mvfderiv I (f j) x v +
       mvfderiv I (f i) x v * ∑ j, partialDeriv j (h i) a * mvfderiv I (f j) x u) =
      (∑ j, (partialDeriv j (partialDeriv i φ) a / 2) *
          (mvfderiv I (f i) x u * mvfderiv I (f j) x v)) +
      (∑ j, (partialDeriv j (partialDeriv i φ) a / 2) *
          (mvfderiv I (f i) x v * mvfderiv I (f j) x u)) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hh_deriv i j]
    ring
  rw [Finset.sum_congr rfl fun i _ => hB i]
  rw [Finset.sum_add_distrib]
  exact sum_second_partials_symm hφ a
    (fun i => mvfderiv I (f i) x u) (fun j => mvfderiv I (f j) x v)

namespace HessianChain

/-- [kallenberg2021], Theorem 35.5 in the unary case: the Hessian chain rule for `h ∘ f`, with
ordinary derivative coefficients. -/
theorem hessian_comp_deriv (D : HessianConnection I S)
    (h : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    D.hessian (h.comp f) x u v =
      deriv h (f x) * D.hessian f x u v +
        deriv (deriv h) (f x) * (mvfderiv I f x u * mvfderiv I f x v) := by
  let φ : (Fin 1 → ℝ) → ℝ := fun y => h (y 0)
  have hφ : ContDiff ℝ ∞ φ :=
    (h.contMDiff.contDiff).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiff
  let f1 : Fin 1 → C^∞⟮I, S; ℝ⟯ := fun _ => f
  have hcomp : smoothComp φ hφ f1 = h.comp f := by
    ext y
    rfl
  have hpartial : ∀ y : Fin 1 → ℝ, partialDeriv 0 φ y = deriv h (y 0) := by
    intro y
    have hφ_diff : DifferentiableAt ℝ φ y := hφ.differentiable (by simp) y
    rw [(Kallenberg.Internal.StochasticCalculus.partialDeriv_spec (f := φ)).1 y 0 hφ_diff]
    have hfun : (fun t : ℝ => φ (Function.update y 0 t)) = h := by
      funext t
      simp [φ, Function.update]
    rw [hfun]
  have hpartial2 : ∀ y : Fin 1 → ℝ,
      partialDeriv 0 (partialDeriv 0 φ) y = deriv (deriv h) (y 0) := by
    intro y
    have hfun : partialDeriv 0 φ = fun z : Fin 1 → ℝ => deriv h (z 0) := funext hpartial
    rw [hfun]
    have hproj_cont : ContDiff ℝ ∞ (fun z : Fin 1 → ℝ => z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiff
    have hproj : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => z 0) y :=
      hproj_cont.differentiable (by simp) y
    have hderiv_cont : ContDiff ℝ ∞ (deriv h) :=
      (contDiff_infty_iff_deriv.mp h.contMDiff.contDiff).2
    have hGdiff : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => deriv h (z 0)) y := by
      simpa only [Function.comp_def] using
        (hderiv_cont.differentiable (by simp) (y 0)).comp y hproj
    rw [(Kallenberg.Internal.StochasticCalculus.partialDeriv_spec
      (f := fun z : Fin 1 → ℝ => deriv h (z 0))).1 y 0 hGdiff]
    have hcomp' : (fun t : ℝ => deriv h ((Function.update y 0 t) 0)) = deriv h := by
      funext t
      simp [Function.update]
    rw [hcomp']
  rw [← hcomp, HessianConnection_hessian_smoothComp D hφ f1 x u v]
  simp [f1, hpartial, hpartial2]

end HessianChain

end Kallenberg.Internal.StochasticGeometry
