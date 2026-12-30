/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FlatMetric
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.LineMetric
public import Kallenberg.Internal.StochasticGeometry.NormalSymbols
public import Kallenberg.Internal.StochasticGeometry.StraightLines
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Auxiliary results: Straightening a different connection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The coordinate `y ↦ e^{y - x}` on the line, with values in the positive half-line. -/
noncomputable def WrongNormals.expChart (x : ℝ) : LocalCoordinates 𝓘(ℝ, ℝ) ℝ 1 where
  toOpenPartialHomeomorph :=
    { toFun := fun y _ ↦ Real.exp (y - x)
      invFun := fun w ↦ Real.log (w 0) + x
      source := Set.univ
      target := {w | 0 < w 0}
      map_source' := fun y _ ↦ Real.exp_pos (y - x)
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun y _ ↦ by simp
      right_inv' := fun w hw ↦ by
        funext i
        rw [Subsingleton.elim i 0, add_sub_cancel_right]
        exact Real.exp_log hw
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (continuous_apply 0)
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := ContinuousOn.add
        (ContinuousOn.log (continuous_apply 0).continuousOn fun _ hw ↦ ne_of_gt hw) continuousOn_const }
  contMDiffOn := by
    refine contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn ?_)
    exact contDiff_pi.2 fun _ ↦ Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
  contMDiffOn_symm := by
    refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.add ?_ contDiffOn_const)
    have h : ContDiff ℝ ∞ fun w : Fin 1 → ℝ ↦ w 0 := contDiff_pi.1 contDiff_id 0
    exact h.contDiffOn.log fun _ hw ↦ ne_of_gt hw

/-- The coordinate `y ↦ e^{y - x}` is defined on the whole line. -/
theorem WrongNormals.expChart_source (x : ℝ) : (WrongNormals.expChart x).source = Set.univ := rfl

/-- The value of the coordinate `y ↦ e^{y - x}`. -/
theorem WrongNormals.expChart_apply (x y : ℝ) (i : Fin 1) : WrongNormals.expChart x y i = Real.exp (y - x) := rfl

/-- The derivative of `y ↦ e^{y - x}`. -/
private lemma deriv_exp_sub (x : ℝ) : (deriv fun y : ℝ ↦ Real.exp (y - x)) = fun y ↦ Real.exp (y - x) := by
  funext y
  simp

/-- The coordinate vector of the coordinate `y ↦ e^{y - x}` at the center `x` is the unit vector. -/
theorem WrongNormals.expChart_coordVector (x : ℝ) (i : Fin 1) : (WrongNormals.expChart x).coordVector i x = (1 : ℝ) := by
  have h := (mvfderiv_coordVector (WrongNormals.expChart x) (Set.mem_univ x) i).1 i
  rw [ite_eq_left rfl] at h
  let v : ℝ := (WrongNormals.expChart x).coordVector i x
  have h1 : deriv (fun y ↦ Real.exp (y - x)) x * v = 1 := (LineMetric.mvfderiv_real (fun y ↦ Real.exp (y - x)) x v).symm.trans h
  have h2 : deriv (fun y ↦ Real.exp (y - x)) x = 1 := by
    rw [congrFun (deriv_exp_sub x) x, sub_self, Real.exp_zero]
  rw [h2, one_mul] at h1
  exact h1

/-- The coordinate `y ↦ e^{y - x}` is orthonormal at the center `x` for the Euclidean metric. -/
theorem WrongNormals.expChart_metricMatrix (x : ℝ) : (WrongNormals.expChart x).metricMatrix (euclideanMetric ℝ) x = 1 := by
  ext i j
  rw [Subsingleton.elim j i, Matrix.one_apply_eq]
  change (euclideanMetric ℝ).inner x ((WrongNormals.expChart x).coordVector i x) ((WrongNormals.expChart x).coordVector i x) = 1
  rw [WrongNormals.expChart_coordVector]
  change inner ℝ (1 : ℝ) (1 : ℝ) = 1
  simp

/-- A smooth real curve on an open interval with zero second derivative is a uniform motion. -/
theorem WrongNormals.affine_of_deriv_deriv_eq_zero {u : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hu : ContDiffOn ℝ ∞ u J) (h0 : ∀ t ∈ J, deriv (deriv u) t = 0) : ∃ a c : ℝ, ∀ t ∈ J, u t = a + t • c := by
  refine (isGeodesicOn_flatConnection_iff hJ hJ' u).1 ((GeodesicFlow.openAffine (flatConnection ℝ) hJ hJ').2
    ⟨contMDiffOn_iff_contDiffOn.2 hu, fun t ht g ↦ ?_⟩)
  have hg : ContDiff ℝ ∞ g := g.contMDiff.contDiff
  have hg' : Differentiable ℝ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)
  have hud : ∀ s ∈ J, HasDerivAt u (deriv u s) s := fun s hs ↦
    ((hu.contDiffAt (hJ.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hudd : HasDerivAt (deriv u) 0 t := by
    have h := (((hu.deriv_of_isOpen (m := ∞) hJ (by simp)).contDiffAt (hJ.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    rwa [h0 t ht] at h
  have h1 : deriv (fun s ↦ g (u s)) =ᶠ[𝓝 t] fun s ↦ deriv g (u s) * deriv u s := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact ((hg.differentiable (by simp) (u s)).hasDerivAt.comp s (hud s hs)).deriv
  have h2 : HasDerivAt (fun s ↦ deriv g (u s) * deriv u s) (deriv (deriv g) (u t) * deriv u t * deriv u t + deriv g (u t) * 0) t :=
    ((hg' (u t)).hasDerivAt.comp t (hud t ht)).mul hudd
  have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) u t (1 : ℝ) = deriv u t := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [h1.deriv_eq, h2.deriv, hv]
  refine Eq.trans ?_ (LineConnection.real_eval g (u t) (deriv u t) (deriv u t)).symm
  ring

/-- For the connection `∇f = f'' - f'` on the line, all geodesics are uniform motions in the
coordinate `y ↦ e^{y - x}`. -/
theorem WrongNormals.expChart_geodesic {D : HessianConnection 𝓘(ℝ, ℝ) ℝ}
    (hD : ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ), D.hessian f x u v = (deriv (deriv f) x - deriv f x) * (u * v))
    (x : ℝ) {γ : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ} (hγ : IsGeodesicOn D γ J) (ht₀ : t₀ ∈ J) :
    ∃ c : Fin 1 → ℝ, ∀ t ∈ J, WrongNormals.expChart x (γ t) = WrongNormals.expChart x (γ t₀) + (t - t₀) • c := by
  obtain ⟨hc, hA⟩ := (GeodesicFlow.openAffine D hγ.1 hγ.2.1).1 hγ
  have he : ContDiff ℝ ∞ fun y : ℝ ↦ Real.exp (y - x) := Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
  let e : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨fun y ↦ Real.exp (y - x), he.contMDiff⟩
  have hz : ∀ t ∈ J, deriv (deriv fun s ↦ Real.exp (γ s - x)) t = 0 := fun t ht ↦ by
    refine (hA t ht e).trans ((hD e (γ t) _ _).trans ?_)
    change (deriv (deriv fun y : ℝ ↦ Real.exp (y - x)) (γ t) - deriv (fun y : ℝ ↦ Real.exp (y - x)) (γ t)) * _ = 0
    rw [deriv_exp_sub, deriv_exp_sub, sub_self, zero_mul]
  obtain ⟨a, c, hac⟩ := WrongNormals.affine_of_deriv_deriv_eq_zero hγ.1 hγ.2.1 (he.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hc)) hz
  refine ⟨fun _ ↦ c, fun t ht ↦ funext fun i ↦ ?_⟩
  have h1 : Real.exp (γ t - x) = a + t * c := hac t ht
  have h2 : Real.exp (γ t₀ - x) = a + t₀ * c := hac t₀ ht₀
  rw [Pi.add_apply, Pi.smul_apply, WrongNormals.expChart_apply, WrongNormals.expChart_apply, h1, h2, smul_eq_mul]
  ring

/-- The connection `∇f = f'' - f'` on the line is not the Riemannian connection of the Euclidean
metric. -/
theorem WrongNormals.not_isRiemannianConnection {D : HessianConnection 𝓘(ℝ, ℝ) ℝ}
    (hD : ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ), D.hessian f x u v = (deriv (deriv f) x - deriv f x) * (u * v)) :
    ¬ D.IsRiemannianConnection (euclideanMetric ℝ) := by
  intro h
  rw [isRiemannianConnection_euclideanMetric_iff] at h
  let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨fun y ↦ y, contMDiff_id⟩
  have h1 := hD f 0 1 1
  rw [h] at h1
  have h2 := (LineConnection.real_eval f 0 1 1).symm.trans h1
  have h3 : deriv f = fun _ ↦ 1 := funext fun y ↦ deriv_id y
  rw [h3] at h2
  norm_num at h2

/-- Condition (i) of [kallenberg2021], Theorem 35.21, does not characterize the Riemannian
connection if normal coordinates are defined with the geodesics of the connection `D` itself. On `ℝ`
with the Euclidean metric there is a `D`, namely `∇f = f'' - f'`, that is not the Riemannian
connection, although around every point `x` there are coordinates that are normal in this sense, and
in all of them the Christoffel symbol is `0` at `x`. -/
theorem exists_not_isRiemannianConnection_and_christoffelSymbol_eq_zero :
    ∃ (D : HessianConnection 𝓘(ℝ, ℝ) ℝ) (N : LocalCoordinates 𝓘(ℝ, ℝ) ℝ 1 → ℝ → Prop),
      (∀ z x, N z x ↔ x ∈ z.source ∧ z.metricMatrix (euclideanMetric ℝ) x = 1 ∧
        ∀ (γ : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ), IsGeodesicOn D γ J → t₀ ∈ J → γ t₀ = x → Set.MapsTo γ J z.source →
          ∃ c : Fin 1 → ℝ, ∀ t ∈ J, z (γ t) = z x + (t - t₀) • c) ∧
        ¬ D.IsRiemannianConnection (euclideanMetric ℝ) ∧ (∀ x, ∃ z, N z x) ∧
          ∀ x z Γ, N z x → z.IsChristoffelSymbol D.hessian Γ → ∀ k i j, Γ k i j x = 0 := by
  obtain ⟨D, hD, -⟩ := existsUnique_hessianConnection_real (Γ := fun _ ↦ 1) contDiff_const
  simp only [one_mul] at hD
  refine ⟨D, fun z x ↦ x ∈ z.source ∧ z.metricMatrix (euclideanMetric ℝ) x = 1 ∧
    ∀ (γ : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ), IsGeodesicOn D γ J → t₀ ∈ J → γ t₀ = x → Set.MapsTo γ J z.source →
      ∃ c : Fin 1 → ℝ, ∀ t ∈ J, z (γ t) = z x + (t - t₀) • c, fun _ _ ↦ Iff.rfl,
    WrongNormals.not_isRiemannianConnection hD, fun x ↦ ?_, fun x z Γ hN hΓ ↦ NormalSymbols.vanish D hN.1 hΓ hN.2.2⟩
  refine ⟨WrongNormals.expChart x, Set.mem_univ x, WrongNormals.expChart_metricMatrix x, fun γ J t₀ hγ ht₀ hx _ ↦ ?_⟩
  rw [← hx]
  exact WrongNormals.expChart_geodesic hD _ hγ ht₀

end Kallenberg.Internal.StochasticGeometry
