/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
public import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Auxiliary results: Torsion free Hessian construction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The derivative of a smooth function along a vector field that is smooth at a point is smooth at
that point. -/
theorem HessianFromCov.contMDiffAt_deriv (f : C^∞⟮I, S; ℝ⟯) {V : ∀ y : S, TangentSpace I y} {x : S}
    (hV : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv I f y (V y)) x := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  have h := (α.contMDiff x).clm_bundle_apply (E₁ := (TangentSpace I : S → Type _)) (E₂ := fun _ : S ↦ ℝ) (v := V) hV
  rw [Bundle.contMDiffAt_section] at h
  simpa [hα] using h

/-- The derivative of a smooth function along a vector field that is differentiable at a point is
differentiable at that point. -/
theorem HessianFromCov.mdifferentiableAt_deriv (f : C^∞⟮I, S; ℝ⟯) {V : ∀ y : S, TangentSpace I y} {x : S}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv I f y (V y)) x := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  have h := ((α.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply (E₁ := (TangentSpace I : S → Type _))
    (E₂ := fun _ : S ↦ ℝ) (v := V) hV
  rw [mdifferentiableAt_section] at h
  simpa [hα] using h

end Pairing

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative along a vector field, read in a parametrization with invertible derivative. -/
private lemma deriv_param {ψ : E → S} {y : E} (hψ : (mfderiv 𝓘(ℝ, E) I ψ y).IsInvertible) {g : S → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (ψ y)) (V : ∀ p : S, TangentSpace I p) :
    mvfderiv I g (ψ y) (V (ψ y)) = fderiv ℝ (fun w ↦ g (ψ w)) y (VectorField.mpullback 𝓘(ℝ, E) I ψ V y) := by
  have h1 := mvfderiv_comp_apply y hg (mdifferentiableAt_of_isInvertible_mfderiv hψ)
    (VectorField.mpullback 𝓘(ℝ, E) I ψ V y)
  have h2 : mfderiv 𝓘(ℝ, E) I ψ y (VectorField.mpullback 𝓘(ℝ, E) I ψ V y) = V (ψ y) :=
    (hψ.inverse_apply_eq.1 rfl).symm
  rw [h2, mvfderiv_eq_fderiv] at h1
  exact h1.symm

variable [IsManifold I ∞ S] [CompleteSpace E]

/-- The commutator formula, at a point of the image of a smooth parametrization. -/
private lemma commutator_param {ψ : E → S} {T : Set E} (hT : IsOpen T) (hψ : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ T)
    (hinv : ∀ y ∈ T, (mfderiv 𝓘(ℝ, E) I ψ y).IsInvertible) {y : E} (hy : y ∈ T) (f : C^∞⟮I, S; ℝ⟯)
    {U V : ∀ p : S, TangentSpace I p}
    (hU : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, U p⟩ : TangentBundle I S)) (ψ y))
    (hV : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, V p⟩ : TangentBundle I S)) (ψ y)) :
    mvfderiv I (fun p ↦ mvfderiv I f p (V p)) (ψ y) (U (ψ y)) - mvfderiv I (fun p ↦ mvfderiv I f p (U p)) (ψ y) (V (ψ y)) =
      mvfderiv I f (ψ y) (VectorField.mlieBracket I U V (ψ y)) := by
  have : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 S := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hψy : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ y := hψ.contMDiffAt (hT.mem_nhds hy)
  have hf : ∀ p, MDifferentiableAt I 𝓘(ℝ, ℝ) f p := fun p ↦ f.contMDiff.mdifferentiableAt (by simp)
  let F : E → ℝ := fun w ↦ f (ψ w)
  have hF : ContDiffAt ℝ ∞ F y := (f.contMDiff.contMDiffAt.comp y hψy).contDiffAt
  let P : (∀ p : S, TangentSpace I p) → E → E := fun W w ↦ VectorField.mpullback 𝓘(ℝ, E) I ψ W w
  have hdiff : ∀ {W : ∀ p : S, TangentSpace I p},
      MDifferentiableAt I I.tangent (fun p ↦ (⟨p, W p⟩ : TangentBundle I S)) (ψ y) → DifferentiableAt ℝ (P W) y := by
    intro W hW
    have h := MDifferentiableAt.mpullback_vectorField hW hψy (hinv y hy) (by simp)
    exact MDifferentiableAt.differentiableAt
      (((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero).comp y h)
  have hsecond : ∀ {W : ∀ p : S, TangentSpace I p} (Z : ∀ p : S, TangentSpace I p),
      MDifferentiableAt I I.tangent (fun p ↦ (⟨p, W p⟩ : TangentBundle I S)) (ψ y) →
        mvfderiv I (fun p ↦ mvfderiv I f p (W p)) (ψ y) (Z (ψ y)) = fderiv ℝ (fun w ↦ fderiv ℝ F w (P W w)) y (P Z y) := by
    intro W Z hW
    have hev : (fun w ↦ mvfderiv I f (ψ w) (W (ψ w))) =ᶠ[𝓝 y] fun w ↦ fderiv ℝ F w (P W w) := by
      filter_upwards [hT.mem_nhds hy] with w hw
      exact deriv_param (hinv w hw) (hf _) W
    exact (deriv_param (hinv y hy) (HessianFromCov.mdifferentiableAt_deriv f hW) Z).trans
      (congrArg (fun L : E →L[ℝ] ℝ ↦ L (P Z y)) hev.fderiv_eq)
  have hbr : VectorField.mpullback 𝓘(ℝ, E) I ψ (VectorField.mlieBracket I U V) y = VectorField.lieBracket ℝ (P U) (P V) y := by
    rw [VectorField.mpullback_mlieBracket hU hV hψy (by simp), ← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact congrFun VectorField.lieBracketWithin_univ y
  rw [hsecond U hV, hsecond V hU, deriv_param (hinv y hy) (hf _) (VectorField.mlieBracket I U V)]
  exact (VectorField.fderiv_apply_lieBracket hF (by simp) (hdiff hV) (hdiff hU)).symm.trans
    (congrArg (fun e : E ↦ fderiv ℝ F y e) hbr.symm)

/-- The Lie bracket of two vector fields acts on smooth functions as their commutator:
`U(V f) - V(U f) = [U, V] f`. -/
theorem HessianFromCov.commutator [BoundarylessManifold I S] (f : C^∞⟮I, S; ℝ⟯) {U V : ∀ p : S, TangentSpace I p} {x : S}
    (hU : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, U p⟩ : TangentBundle I S)) x)
    (hV : MDifferentiableAt I I.tangent (fun p ↦ (⟨p, V p⟩ : TangentBundle I S)) x) :
    mvfderiv I (fun p ↦ mvfderiv I f p (V p)) x (U x) - mvfderiv I (fun p ↦ mvfderiv I f p (U p)) x (V x) =
      mvfderiv I f x (VectorField.mlieBracket I U V x) := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have key : ∀ (ψ : E → S) (T : Set E), IsOpen T → ContMDiffOn 𝓘(ℝ, E) I ∞ ψ T →
      (∀ y ∈ T, (mfderiv 𝓘(ℝ, E) I ψ y).IsInvertible) → ∀ y ∈ T, ψ y = x →
        mvfderiv I (fun p ↦ mvfderiv I f p (V p)) x (U x) - mvfderiv I (fun p ↦ mvfderiv I f p (U p)) x (V x) =
          mvfderiv I f x (VectorField.mlieBracket I U V x) := by
    intro ψ T hT hψ hinv y hy hyx
    subst hyx
    exact commutator_param hT hψ hinv hy f hU hV
  refine key (extChartAt I x).symm (interior (extChartAt I x).target) isOpen_interior
    ((contMDiffOn_extChartAt_symm x).mono interior_subset) ?_ (extChartAt I x x) ?_ (extChartAt_to_inv x)
  · intro y hy
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (interior_subset hy)
    rwa [mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hy) (extChartAt_target_subset_range x))] at h
  · exact (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint

end Commutator

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- For a covariant derivative `D` and a smooth function `f`, the expression `u(V f) - (D_u V) f` at
a point `x` is a bilinear form in `u` and `V(x)`. -/
theorem HessianFromCov.tensor (cov : CovariantDerivative I E (TangentSpace I : S → Type _)) (f : C^∞⟮I, S; ℝ⟯) (x : S) :
    ∃ B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, ∀ V : ∀ y : S, TangentSpace I y,
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x → ∀ u : TangentSpace I x,
        B u (V x) = mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  let Φ : (∀ y : S, TangentSpace I y) → (∀ y : S, TangentSpace I y) → ℝ := fun U V ↦
    mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x (U x) - mvfderiv I f x (cov V x (U x))
  have h1 : ∀ V, MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x →
      TensorialAt I E (Φ · V) x := fun V _ ↦
    { smul := fun {g U} _ _ ↦ by
        simp only [Φ, Pi.smul_apply', map_smul, smul_eq_mul]
        ring
      add := fun {U U'} _ _ ↦ by
        simp only [Φ, Pi.add_apply, map_add]
        ring }
  have h2 : ∀ U, MDifferentiableAt I I.tangent (fun y ↦ (⟨y, U y⟩ : TangentBundle I S)) x →
      TensorialAt I E (Φ U) x := fun U _ ↦
    { smul := fun {g V} hg hV ↦ by
        have hd : mvfderiv I (fun y ↦ mvfderiv I f y ((g • V) y)) x =
            g x • mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x + mvfderiv I f x (V x) • mvfderiv I g x := by
          rw [← mvfderiv_fun_mul hg (HessianFromCov.mdifferentiableAt_deriv f hV)]
          congr 1
          funext y
          simp
        simp only [Φ]
        rw [hd, cov.isCovariantDerivativeOnUniv.leibniz hV hg]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
        ring
      add := fun {V V'} hV hV' ↦ by
        have hd : mvfderiv I (fun y ↦ mvfderiv I f y ((V + V') y)) x =
            mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x + mvfderiv I (fun y ↦ mvfderiv I f y (V' y)) x := by
          rw [← mvfderiv_fun_add (HessianFromCov.mdifferentiableAt_deriv f hV) (HessianFromCov.mdifferentiableAt_deriv f hV')]
          congr 1
          funext y
          simp
        simp only [Φ]
        rw [hd, cov.isCovariantDerivativeOnUniv.add hV hV']
        simp only [add_apply, map_add]
        ring }
  refine ⟨TensorialAt.mkHom₂ Φ x h1 h2, fun V hV u ↦ ?_⟩
  have h := TensorialAt.mkHom₂_apply h1 h2 (FiberBundle.mdifferentiableAt_extend I E u) hV
  simpa [Φ] using h

variable [T2Space S]

/-- A vector field that is smooth near a point agrees near this point with a global smooth vector
field. -/
theorem HessianFromCov.extend_field {V : ∀ y : S, TangentSpace I y} {x : S}
    (hV : ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) z) :
    ∃ W : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ᶠ y in 𝓝 x, W y = V y := by
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hV
  obtain ⟨q, -, hq, -, hq1⟩ := SmoothCutoff.cutoff I isCompact_singleton hNo (Set.singleton_subset_iff.2 hxN)
  have hs := ContMDiffOn.smul_section_of_tsupport (F := E) (V := (TangentSpace I : S → Type _)) (s := V) (ψ := (q : S → ℝ))
    q.contMDiff.contMDiffOn hNo hq fun z hz ↦ (hN z hz).contMDiffWithinAt
  rw [nhdsSet_singleton] at hq1
  refine ⟨⟨(q : S → ℝ) • V, hs⟩, ?_⟩
  filter_upwards [hq1] with y hy
  change q y • V y = V y
  rw [hy, one_smul]

/-- For a smooth covariant derivative `D` and a smooth function `f`, the expression
`u(V f) - (D_u V) f` defines a smooth bilinear form. -/
theorem HessianFromCov.smooth_form (cov : CovariantDerivative I E (TangentSpace I : S → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (f : C^∞⟮I, S; ℝ⟯) :
    ∃ b : SmoothBilinearForm I S, ∀ (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) (u : TangentSpace I x),
      b x u (V x) = mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := by
  choose B hB using HessianFromCov.tensor cov f
  have hsec : ∀ (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) (u : TangentSpace I x),
      B x u (V x) = mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - mvfderiv I f x (cov V x u) := fun V x u ↦
    hB x V ((V.contMDiff x).mdifferentiableAt (by simp)) u
  obtain ⟨b, hb⟩ := FrameCalculus.exists_smoothBilinearForm_eq B fun x v w hv hw ↦ by
    obtain ⟨W, hW⟩ := HessianFromCov.extend_field hw
    let g : C^∞⟮I, S; ℝ⟯ := ⟨fun y ↦ mvfderiv I f y (W y), fun y ↦ HessianFromCov.contMDiffAt_deriv f (W.contMDiff y)⟩
    have hcov : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, cov W y (v y)⟩ : TangentBundle I S)) x := by
      have h := (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := ∞)).contMDiff
        (σ := W) (by simpa using W.contMDiff.contMDiffOn)
      exact (h.contMDiffAt univ_mem).clm_bundle_apply hv.self_of_nhds
    refine ((HessianFromCov.contMDiffAt_deriv g hv.self_of_nhds).sub (HessianFromCov.contMDiffAt_deriv f hcov)).congr_of_eventuallyEq ?_
    filter_upwards [hW] with y hy
    rw [← hy]
    exact hsec W y (v y)
  exact ⟨b, fun V x u ↦ by rw [hb]; exact hsec V x u⟩

/-- Two bilinear forms are equal at a point if they agree there when the second argument is a smooth
vector field. -/
private lemma form_ext_field {x : S} {b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (u : TangentSpace I x), b u (V x) = b' u (V x)) : b = b' := by
  ext u v
  obtain ⟨V, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x v
  exact h V u

end Hessian

section Associated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- Check of `HessianConnection.IsAssociated`: a smooth covariant derivative of Mathlib without
torsion is associated with exactly one connection of the book. -/
theorem existsUnique_isAssociated [T2Space S] (cov : CovariantDerivative I E (TangentSpace I : S → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (h : cov.torsion = 0) : ∃! D : HessianConnection I S, D.IsAssociated cov := by
  choose b hb using HessianFromCov.smooth_form cov
  have hd : ∀ (f : C^∞⟮I, S; ℝ⟯) (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv I f y (V y)) x := fun f V x ↦
    HessianFromCov.mdifferentiableAt_deriv f ((V.contMDiff x).mdifferentiableAt (by simp))
  have hmul : ∀ (f g : C^∞⟮I, S; ℝ⟯) (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) (u : TangentSpace I x),
      b (f * g) x u (V x) = f x * b g x u (V x) + g x * b f x u (V x) +
        (mvfderiv I f x u * mvfderiv I g x (V x) + mvfderiv I g x u * mvfderiv I f x (V x)) := by
    intro f g V x u
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
    have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := g.contMDiff.mdifferentiableAt (by simp)
    have h1 : (fun y ↦ mvfderiv I (⇑(f * g)) y (V y)) =
        fun y ↦ f y * mvfderiv I g y (V y) + g y * mvfderiv I f y (V y) := by
      funext y
      rw [ContMDiffMap.coe_mul, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]
      simp
    have h2 : mvfderiv I (fun y ↦ f y * mvfderiv I g y (V y) + g y * mvfderiv I f y (V y)) x =
        (f x • mvfderiv I (fun y ↦ mvfderiv I g y (V y)) x + mvfderiv I g x (V x) • mvfderiv I f x) +
          (g x • mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x + mvfderiv I f x (V x) • mvfderiv I g x) :=
      (mvfderiv_add (hf.mul (hd g V x)) (hg.mul (hd f V x))).trans
        (congrArg₂ (· + ·) (mvfderiv_mul hf (hd g V x)) (mvfderiv_mul hg (hd f V x)))
    rw [hb, hb, hb, h1, h2, ContMDiffMap.coe_mul, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let D : HessianConnection I S :=
    { hessian :=
        { toFun := b
          map_add' := fun f g ↦ by
            ext1 x
            refine form_ext_field fun V u ↦ ?_
            have h1 : (fun y ↦ mvfderiv I (⇑(f + g)) y (V y)) = fun y ↦ mvfderiv I f y (V y) + mvfderiv I g y (V y) := by
              funext y
              rw [ContMDiffMap.coe_add, mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]
              simp
            change b (f + g) x u (V x) = b f x u (V x) + b g x u (V x)
            rw [hb, hb, hb, h1, mvfderiv_fun_add (hd f V x) (hd g V x), ContMDiffMap.coe_add, mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]
            simp only [add_apply]
            ring
          map_smul' := fun c f ↦ by
            ext1 x
            refine form_ext_field fun V u ↦ ?_
            have h0 : ∀ y, mvfderiv I (⇑(c • f)) y = c • mvfderiv I f y := fun y ↦ by
              have h := mvfderiv_smul (I := I) (x := y) (a := fun _ : S ↦ c) (g := (f : S → ℝ)) mdifferentiableAt_const
                (f.contMDiff.mdifferentiableAt (by simp))
              rw [mvfderiv_const] at h
              refine h.trans ?_
              ext v
              simp
            have h1 : mvfderiv I (fun y ↦ mvfderiv I (⇑(c • f)) y (V y)) x = c • mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x := by
              have h2 : (fun y ↦ mvfderiv I (⇑(c • f)) y (V y)) = fun y ↦ c * mvfderiv I f y (V y) := by
                funext y
                rw [h0]
                simp
              rw [h2, mvfderiv_fun_mul mdifferentiableAt_const (hd f V x), mvfderiv_const]
              simp
            change b (c • f) x u (V x) = c * b f x u (V x)
            rw [hb, hb, h1, h0]
            simp only [smul_apply, smul_eq_mul]
            ring }
      symm := fun f x u v ↦ by
        obtain ⟨U, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x u
        obtain ⟨V, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x v
        have hU := (U.contMDiff x).mdifferentiableAt (by simp)
        have hV := (V.contMDiff x).mdifferentiableAt (by simp)
        have h1 := HessianFromCov.commutator f hU hV
        rw [← cov.torsion_eq_zero_iff.1 h hU hV, map_sub] at h1
        change b f x (U x) (V x) = b f x (V x) (U x)
        rw [hb, hb]
        linarith
      hessian_mul_self := fun f x u v ↦ by
        obtain ⟨V, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq x v
        change b (f * f) x u (V x) = 2 * f x * b f x u (V x) + _
        rw [hmul]
        ring }
  refine ⟨D, fun f V x u ↦ hb f V x u, fun D' hD' ↦ ?_⟩
  apply HessianConnection.ext
  ext1 f
  ext1 x
  exact form_ext_field fun V u ↦ (hD' f V x u).trans (hb f V x u).symm

end Associated

end Kallenberg.Internal.StochasticGeometry
