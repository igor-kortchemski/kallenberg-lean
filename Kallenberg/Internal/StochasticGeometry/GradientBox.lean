/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.GradientFlow
public import Kallenberg.Internal.StochasticGeometry.RadialCoordinates
import Kallenberg.StochasticGeometry.ConnectionCalculus
import Kallenberg.Internal.StochasticGeometry.CovFromHessian
-- `import all` for the private `mvfderiv_eq_mfderiv`
import all Kallenberg.Internal.StochasticGeometry.CoordinateFrame
-- `import all` for the private `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
import Kallenberg.Internal.StochasticGeometry.GradientField
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
-- `import all` for the private `exists_inverse`
import all Kallenberg.Internal.StochasticGeometry.RadialCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results: First integrals of a gradient

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

end Basic

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n : ℕ}

/-- The coordinates of the derivative of local coordinates are the derivatives of the coordinate
functions. -/
private lemma mvfderiv_apply_coord (z : LocalCoordinates I S n) {y : S} (hy : y ∈ z.source)
    (v : TangentSpace I y) (k : Fin n) :
    (mvfderiv I z y v) k = mvfderiv I (fun y ↦ z y k) y v := by
  have hz : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) z y :=
    (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  let proj : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hproj : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) proj (z y) := proj.mdifferentiableAt
  have hfun : (fun y ↦ z y k) = proj ∘ z := rfl
  rw [hfun, mvfderiv_comp_apply y hproj hz v, mvfderiv_eq_fderiv, proj.fderiv]
  rfl

/-- The derivative in coordinates of a function composed with the inverse of local coordinates. -/
private lemma fderiv_fcoord_apply_mfderiv_z (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯)
    {y : S} (hy : y ∈ z.source) (u : TangentSpace I y) :
    fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q))
        (z y) (mvfderiv I z y u) = mvfderiv I f y u := by
  let e := z.toOpenPartialHomeomorph
  have hse : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I e.symm (e y) :=
    (z.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt
      (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) y :=
    f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact hf
  let v : TangentSpace 𝓘(ℝ, Fin n → ℝ) (e y) := mvfderiv I z y u
  have hcomp := mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, Fin n → ℝ))
    (f := e.symm) (g := (f : S → ℝ)) (e y) hf' hse v
  rw [e.left_inv hy] at hcomp
  have hcomp' : mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun q ↦ f (e.symm q)) (e y) v =
      mvfderiv I f y ((mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e y)) v) := hcomp
  have hinv : (mfderiv 𝓘(ℝ, Fin n → ℝ) I e.symm (e y)) (mvfderiv I z y u) = u := by
    have h1 := (CoordinateFrame.mvfderiv_isInvertible z hy).inverse_apply_eq (x := u)
      (y := mvfderiv I z y u)
    rw [CoordinateFrame.mvfderiv_inverse_eq z hy] at h1
    exact h1.2 rfl
  have hgoal : mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun q ↦ f (e.symm q)) (e y) v =
      fderiv ℝ (fun q ↦ f (e.symm q)) (e y) (mvfderiv I z y u) := by
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [← hgoal, hcomp', hinv]

/-- The gradient of a smooth function, pushed into local coordinates. -/
private noncomputable def coordField (z : LocalCoordinates I S n)
    (u : ∀ y : S, TangentSpace I y) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun q ↦ mvfderiv I z (z.toOpenPartialHomeomorph.symm q) (u (z.toOpenPartialHomeomorph.symm q))

/-- The derivative of a smooth function along a vector field, in local coordinates. -/
private noncomputable def coordDenom (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯)
    (u : ∀ y : S, TangentSpace I y) : (Fin n → ℝ) → ℝ :=
  fun q ↦ mvfderiv I f (z.toOpenPartialHomeomorph.symm q) (u (z.toOpenPartialHomeomorph.symm q))

/-- A smooth function of the local coordinates. -/
private noncomputable def coordFunc (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯) :
    (Fin n → ℝ) → ℝ :=
  fun q ↦ f (z.toOpenPartialHomeomorph.symm q)

section GradCoord

variable [IsManifold I ∞ S]

/-- The coordinate representation of a smooth vector field is smooth on the target of the
coordinates. -/
private lemma contDiffOn_coordField (z : LocalCoordinates I S n)
    (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    ContDiffOn ℝ ∞ (coordField z u) z.toOpenPartialHomeomorph.target := by
  rw [contDiffOn_pi]
  intro k
  have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ mvfderiv I (fun y ↦ z y k) y (u y)) z.source := by
    intro y hy
    have hu : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, u y⟩ : TangentBundle I S)) y :=
      u.contMDiff y
    exact (CovFromHessian.contMDiffAt_apply
      ((contMDiffOn_coord z k).contMDiffAt
        (z.toOpenPartialHomeomorph.open_source.mem_nhds hy)) hu).contMDiffWithinAt
  have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞
      ((fun y ↦ mvfderiv I (fun y ↦ z y k) y (u y)) ∘
        z.toOpenPartialHomeomorph.symm) z.toOpenPartialHomeomorph.target :=
    hcomp.comp z.contMDiffOn_symm
      (fun q hq ↦ z.toOpenPartialHomeomorph.map_target hq)
  rw [contMDiffOn_iff_contDiffOn] at h1
  refine h1.congr ?_
  intro q hq
  simp only [Function.comp_apply, coordField]
  exact mvfderiv_apply_coord z (z.toOpenPartialHomeomorph.map_target hq)
    (u (z.toOpenPartialHomeomorph.symm q)) k

/-- The derivative of a smooth function along a smooth vector field is smooth in local
coordinates. -/
private lemma contDiffOn_coordDenom (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯)
    (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    ContDiffOn ℝ ∞ (coordDenom z f u) z.toOpenPartialHomeomorph.target := by
  have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv I f y (u y)) z.source := by
    intro y _
    exact (CovFromHessian.contMDiffAt_apply f.contMDiff.contMDiffAt
      (u.contMDiff y)).contMDiffWithinAt
  have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞
      ((fun y ↦ mvfderiv I f y (u y)) ∘ z.toOpenPartialHomeomorph.symm)
      z.toOpenPartialHomeomorph.target :=
    hcomp.comp z.contMDiffOn_symm
      (fun q hq ↦ z.toOpenPartialHomeomorph.map_target hq)
  rw [contMDiffOn_iff_contDiffOn] at h1
  exact h1

omit [IsManifold I ∞ S] in
/-- A smooth function read in local coordinates is smooth on the target of the coordinates. -/
private lemma contDiffOn_coordFunc (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯) :
    ContDiffOn ℝ ∞ (coordFunc z f) z.toOpenPartialHomeomorph.target := by
  have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞
      (f ∘ z.toOpenPartialHomeomorph.symm) z.toOpenPartialHomeomorph.target :=
    f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm
  rw [contMDiffOn_iff_contDiffOn] at h1
  exact h1

omit [IsManifold I ∞ S] in
/-- The derivative of a smooth function in coordinates applied to the coordinate field is its
derivative along the original vector field. -/
private lemma fderiv_coordFunc_apply_coordField (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯)
    (u : ∀ y : S, TangentSpace I y) {q : Fin n → ℝ}
    (hq : q ∈ z.toOpenPartialHomeomorph.target) :
    fderiv ℝ (coordFunc z f) q (coordField z u q) = coordDenom z f u q := by
  have hzq : z (z.toOpenPartialHomeomorph.symm q) = q :=
    z.toOpenPartialHomeomorph.right_inv hq
  have h1 := fderiv_fcoord_apply_mfderiv_z z f
    (z.toOpenPartialHomeomorph.map_target hq) (u (z.toOpenPartialHomeomorph.symm q))
  rw [hzq] at h1
  exact h1

section Metric

variable [FiniteDimensional ℝ E]

/-- The coordinate denominator of the gradient is the squared norm of the gradient. -/
private lemma coordDenom_metricGradient_eq_inner (ρ : SmoothRiemannianMetric I S)
    (f : C^∞⟮I, S; ℝ⟯) (z : LocalCoordinates I S n) {y : S} (hy : y ∈ z.source) :
    coordDenom z f (fun y ↦ metricGradient ρ f y) (z y) =
      ρ.inner y (metricGradient ρ f y) (metricGradient ρ f y) := by
  dsimp only [coordDenom]
  rw [z.toOpenPartialHomeomorph.left_inv hy]
  exact ((eq_metricGradient_iff ρ (f : S → ℝ) y (metricGradient ρ f y)).1 rfl
    (metricGradient ρ f y)).symm

/-- At a noncritical point, the coordinate denominator of the gradient is positive. -/
private lemma coordDenom_metricGradient_pos (ρ : SmoothRiemannianMetric I S)
    (f : C^∞⟮I, S; ℝ⟯) (z : LocalCoordinates I S n) {y : S} (hy : y ∈ z.source)
    (h : metricGradient ρ f y ≠ 0) :
    0 < coordDenom z f (fun y ↦ metricGradient ρ f y) (z y) := by
  rw [coordDenom_metricGradient_eq_inner ρ f z hy]
  exact ρ.pos y (metricGradient ρ f y) h

end Metric

end GradCoord

/-- A smooth vector field on a ball around `p` extends to a globally smooth vector field on `ℝⁿ`
that agrees with it on the half-ball. -/
private lemma exists_contDiff_eqOn_ball {n : ℕ} {W : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hW : ContDiffOn ℝ ∞ W (Metric.ball p r)) :
    ∃ V : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ ∞ V ∧
      ∀ q ∈ Metric.ball p (r / 2), V q = W q := by
  classical
  have hK : IsCompact (Metric.closedBall p (r / 2)) := isCompact_closedBall p (r / 2)
  have hKU : Metric.closedBall p (r / 2) ⊆ Metric.ball p r := by
    intro q hq
    rw [Metric.mem_closedBall] at hq
    rw [Metric.mem_ball]
    linarith
  have hWk : ∀ k : Fin n, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q ↦ W q k) (Metric.ball p r) := fun k ↦
    contMDiffOn_iff_contDiffOn.2 ((contDiffOn_pi.1 hW) k)
  choose g hg using fun k ↦
    SmoothCutoff.extend (𝓘(ℝ, Fin n → ℝ)) hK Metric.isOpen_ball hKU (hWk k)
  let V : (Fin n → ℝ) → (Fin n → ℝ) := fun q k ↦ g k q
  refine ⟨V, ?_, ?_⟩
  · rw [contDiff_pi]
    intro k
    exact (g k).contMDiff.contDiff
  · intro q hq
    ext k
    have hqK : q ∈ Metric.closedBall p (r / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (Metric.mem_ball.1 hq)
    obtain ⟨U, _, hKU', hUsub⟩ := eventually_nhdsSet_iff_exists.1 (hg k)
    exact hUsub q (hKU' hqK)

end Charts

section Bounds

variable {n : ℕ}

/-- The operator norm bound that keeps `(s α v, p + P v)` inside a ball around `(0, p)`. -/
private lemma dist_flow_param_lt {ε : ℝ}
    (α : (Fin n → ℝ) →L[ℝ] ℝ) (P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (p v : Fin n → ℝ)
    (hbound : (1 + ‖α‖ + ‖P‖) * ‖v‖ < ε) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, dist ((s * α v), p + P v) (0, p) < ε := by
  intro s hs
  rw [Prod.dist_eq]
  have h1 : dist (s * α v) 0 < ε := by
    rw [Real.dist_eq, sub_zero]
    have hsabs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    have ha : |α v| ≤ ‖α‖ * ‖v‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm α v
    calc |s * α v| = |s| * |α v| := abs_mul _ _
      _ ≤ 1 * (‖α‖ * ‖v‖) := mul_le_mul hsabs ha (abs_nonneg _) zero_le_one
      _ ≤ (1 + ‖α‖ + ‖P‖) * ‖v‖ := by
        have hα : 0 ≤ ‖α‖ := norm_nonneg _
        have hP : 0 ≤ ‖P‖ := norm_nonneg _
        have hv : 0 ≤ ‖v‖ := norm_nonneg _
        nlinarith
      _ < ε := hbound
  have h2 : dist (p + P v) p < ε := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hP : ‖P v‖ ≤ ‖P‖ * ‖v‖ := ContinuousLinearMap.le_opNorm P v
    have hα : 0 ≤ ‖α‖ := norm_nonneg _
    have hv : 0 ≤ ‖v‖ := norm_nonneg _
    have : ‖P‖ * ‖v‖ ≤ (1 + ‖α‖ + ‖P‖) * ‖v‖ := by nlinarith
    linarith
  exact max_lt h1 h2

end Bounds

section FlowDerivative

variable {n : ℕ}

/-- The section through two directions of the flow, `v ↦ F (α v, p + P v)`, has derivative the
identity at `0` when `F (0, q) = q` locally and the first partial derivative at `(0, p)` is `w`,
provided `P v = v - α v • w`. -/
private lemma hasFDerivAt_flowCompose
    {F : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {p w : Fin n → ℝ}
    {α : (Fin n → ℝ) →L[ℝ] ℝ} {P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hF_diff : DifferentiableAt ℝ F (0, p))
    (hF_t : HasDerivAt (fun t : ℝ ↦ F (t, p)) w 0)
    (hF_q : ∀ᶠ q in 𝓝 p, F (0, q) = q)
    (hP : ∀ v, P v = v - α v • w) :
    HasFDerivAt (fun v ↦ F (α v, p + P v)) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 := by
  let L := fderiv ℝ F (0, p)
  have hL : HasFDerivAt F L (0, p) := hF_diff.hasFDerivAt
  have hcomp_t : HasFDerivAt (fun t : ℝ ↦ F (t, p))
      (L.comp (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ))) 0 :=
    hL.comp 0 (hasFDerivAt_prodMk_left (0 : ℝ) p)
  have hcomp_t' : HasFDerivAt (fun t : ℝ ↦ F (t, p))
      (ContinuousLinearMap.toSpanSingleton ℝ w) 0 := by
    rw [hasFDerivAt_iff_hasDerivAt]
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hF_t
  have hL_inl : L.comp (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ w := hcomp_t.unique hcomp_t'
  have hL_one : L (1, 0) = w := by
    have h := congrArg (fun T : ℝ →L[ℝ] (Fin n → ℝ) => T 1) hL_inl
    simpa using h
  have hcomp_q : HasFDerivAt (fun q : Fin n → ℝ ↦ F (0, q))
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) p :=
    hL.comp p (hasFDerivAt_prodMk_right (0 : ℝ) p)
  have hcomp_q' : HasFDerivAt (fun q : Fin n → ℝ ↦ F (0, q))
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq hF_q
  have hL_inr : L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := hcomp_q.unique hcomp_q'
  have hL_zero : ∀ u : Fin n → ℝ, L (0, u) = u := by
    intro u
    have h := congrArg (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T u) hL_inr
    simpa using h
  have hL_eq : ∀ (t : ℝ) (u : Fin n → ℝ), L (t, u) = t • w + u := by
    intro t u
    have hsplit : (t, u) = t • ((1 : ℝ), (0 : Fin n → ℝ)) + ((0 : ℝ), u) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hL_one, hL_zero u]
  let φ : (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun v ↦ (α v, p + P v)
  have hφ : HasFDerivAt φ (α.prod P) 0 :=
    (α.hasFDerivAt).prodMk ((P.hasFDerivAt).const_add p)
  have hcomp : HasFDerivAt (fun v ↦ F (α v, p + P v)) (L.comp (α.prod P)) 0 := by
    have hL_φ : HasFDerivAt F L (α 0, p + P 0) := by
      rw [map_zero, map_zero, add_zero]
      exact hL
    simpa [φ, Function.comp_def] using hL_φ.comp 0 hφ
  have hcomp_id : L.comp (α.prod P) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change L (α v, P v) = v
    rw [hL_eq (α v) (P v), hP v]
    abel
  exact hcomp.congr_fderiv hcomp_id

end FlowDerivative

section NormalizedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- Near a noncritical point of a smooth function, the gradient divided by its squared norm
extends to a globally smooth unit-time vector field in coordinates. -/
private lemma exists_normalized_field (z : LocalCoordinates I S (Module.finrank ℝ E))
    (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯)
    (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) {x : S} (hx : x ∈ z.source)
    (h : metricGradient ρ f x ≠ 0) (hu : ∀ y, u y = metricGradient ρ f y) :
    ∃ (V : (Fin (Module.finrank ℝ E) → ℝ) → (Fin (Module.finrank ℝ E) → ℝ)) (R : ℝ),
      ContDiff ℝ ∞ V ∧ 0 < R ∧
        Metric.ball (z x) R ⊆ z.toOpenPartialHomeomorph.target ∧
        ∀ q ∈ Metric.ball (z x) R,
          coordDenom z f u q ≠ 0 ∧
            V q = (coordDenom z f u q)⁻¹ • coordField z u q ∧
            fderiv ℝ (coordFunc z f) q (V q) = 1 := by
  classical
  let n := Module.finrank ℝ E
  let e := z.toOpenPartialHomeomorph
  let p : Fin n → ℝ := z x
  have hp_tgt : p ∈ e.target := e.map_source hx
  have hp_symm : e.symm p = x := e.left_inv hx
  have hD_smooth : ContDiffOn ℝ ∞ (coordDenom z f u) e.target := contDiffOn_coordDenom z f u
  have hG_smooth : ContDiffOn ℝ ∞ (coordField z u) e.target := contDiffOn_coordField z u
  let V0 : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun q ↦ (coordDenom z f u q)⁻¹ • coordField z u q
  let U0 : Set (Fin n → ℝ) := e.target ∩ {q | coordDenom z f u q ≠ 0}
  have hU0_open : IsOpen U0 := by
    have h1 : IsOpen (e.target ∩ (coordDenom z f u) ⁻¹' {r : ℝ | r ≠ 0}) :=
      hD_smooth.continuousOn.isOpen_inter_preimage e.open_target isOpen_ne
    simpa [U0, Set.preimage] using h1
  have hDp_pos : 0 < coordDenom z f u p := by
    have h1 := coordDenom_metricGradient_pos ρ f z hx h
    have hu' : (⇑u : (y : S) → TangentSpace I y) = (fun y ↦ metricGradient ρ f y) := funext hu
    rw [hu']
    exact h1
  have hpU0 : p ∈ U0 := ⟨hp_tgt, ne_of_gt hDp_pos⟩
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hU0_open p hpU0
  have hV0_smooth : ContDiffOn ℝ ∞ V0 U0 := by
    have h1 : ContDiffOn ℝ ∞ (coordDenom z f u)⁻¹ U0 :=
      (hD_smooth.mono Set.inter_subset_left).inv
        (fun q hq ↦ hq.2)
    exact h1.smul (hG_smooth.mono Set.inter_subset_left)
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    exists_contDiff_eqOn_ball hr0 (hV0_smooth.mono hball)
  refine ⟨V, r0 / 2, hV_smooth, half_pos hr0, ?_, ?_⟩
  · exact fun q hq ↦ (hball (Metric.ball_subset_ball (by linarith) hq)).1
  · intro q hq
    have hqU0 : q ∈ U0 := hball (Metric.ball_subset_ball (by linarith) hq)
    have hDq : coordDenom z f u q ≠ 0 := hqU0.2
    have hVq : V q = (coordDenom z f u q)⁻¹ • coordField z u q :=
      hV_eq q hq
    refine ⟨hDq, hVq, ?_⟩
    rw [hVq]
    have hlin := fderiv_coordFunc_apply_coordField z f u hqU0.1
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [hlin]
    exact inv_mul_cancel₀ hDq

end NormalizedField

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

set_option linter.unusedSectionVars false in
/-- Near a regular point of `f`, a box in which `f` is one coordinate, `q` is smooth, the gradient
is tangent to the level sets of `q`, and `(f, q)` is injective. -/
theorem GradientBox.box (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) (x : S)
    (h : metricGradient ρ f x ≠ 0) :
    ∃ (U : Set S) (q : S → Fin (Module.finrank ℝ E) → ℝ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ q U ∧ q x = 0 ∧
      (∀ y ∈ U, mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) q y (metricGradient ρ f y) = 0) ∧
      Function.Injective (fun y : U ↦ (f y, q y)) ∧
      ∀ u, mvfderiv I f x u = 0 →
        mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) q x u = 0 → u = 0 := by
  classical
  let n := Module.finrank ℝ E
  obtain ⟨z, hx⟩ := (Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source (I := I) x).1
  let e := z.toOpenPartialHomeomorph
  let p : Fin n → ℝ := z x
  have hp_tgt : p ∈ e.target := e.map_source hx
  have hp_symm : e.symm p = x := e.left_inv hx
  obtain ⟨u, hu⟩ := exists_smoothVectorField_eq_metricGradient (I := I) (S := S) ρ f
  obtain ⟨V, R1, hV_smooth, hR1_pos, hB1_subset, hV_ball⟩ :=
    exists_normalized_field z ρ f u hx h hu
  let α : (Fin n → ℝ) →L[ℝ] ℝ := fderiv ℝ (coordFunc z f) p
  let w : Fin n → ℝ := V p
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin n → ℝ) - α.smulRight w
  have hP_apply : ∀ v : Fin n → ℝ, P v = v - α v • w := by
    intro v
    simp [P]
  have hp_ball : p ∈ Metric.ball p R1 := Metric.mem_ball_self hR1_pos
  have hαw : α w = 1 := by
    have h1 := (hV_ball p hp_ball).2.2
    simpa [α, w] using h1
  have hPw : P w = 0 := by
    rw [hP_apply, hαw]
    simp
  -- the flow
  obtain ⟨F, hF_ev⟩ := GradientFlow.flow V hV_smooth p
  obtain ⟨δ_flow, hδ_flow_pos, hF_ball⟩ := Metric.eventually_nhds_iff_ball.1 hF_ev
  have hF0p_dist : dist ((0 : ℝ), p) ((0 : ℝ), p) < δ_flow := by
    simpa [Prod.dist_eq] using hδ_flow_pos
  have hF0p_good := hF_ball ((0 : ℝ), p) hF0p_dist
  have hF0p : F (0, p) = p := hF0p_good.2.1
  have hF_cont : ContinuousAt F (0, p) := hF0p_good.1.continuousAt
  obtain ⟨δ_run, hδ_run_pos, hδ_run⟩ := Metric.continuousAt_iff.1 hF_cont R1 hR1_pos
  let ε := min δ_flow δ_run
  have hε_pos : 0 < ε := lt_min hδ_flow_pos hδ_run_pos
  have hε_flow : ∀ z, dist z (0, p) < ε →
      ContDiffAt ℝ ∞ F z ∧ F (0, z.2) = z.2 ∧
        HasDerivAt (fun t : ℝ ↦ F (t, z.2)) (V (F z)) z.1 ∧ F z ∈ Metric.ball p R1 := by
    intro z hz
    have hz1 : dist z (0, p) < δ_flow := lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 : dist z (0, p) < δ_run := lt_of_lt_of_le hz (min_le_right _ _)
    refine ⟨(hF_ball z hz1).1, (hF_ball z hz1).2.1, (hF_ball z hz1).2.2, ?_⟩
    have h1 := hδ_run hz2
    rwa [hF0p] at h1
  have hF_q : ∀ᶠ q in 𝓝 p, F (0, q) = q := by
    filter_upwards [Metric.ball_mem_nhds p hδ_flow_pos] with q hq
    have hq' : dist ((0 : ℝ), q) ((0 : ℝ), p) < δ_flow := by
      simpa [Prod.dist_eq] using hq
    exact (hF_ball ((0 : ℝ), q) hq').2.1
  have hF_t : HasDerivAt (fun t : ℝ ↦ F (t, p)) (V p) 0 := by
    have h1 := hF0p_good.2.2
    simpa [hF0p] using h1
  have hF_diff0 : DifferentiableAt ℝ F (0, p) := hF0p_good.1.differentiableAt (by simp)
  let gfun : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ F (α v, p + P v)
  have hg_deriv : HasFDerivAt gfun (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 :=
    hasFDerivAt_flowCompose hF_diff0 hF_t hF_q hP_apply
  have hg0 : gfun 0 = p := by
    simp [gfun, hF0p]
  -- smoothness of `gfun` on a small ball and its inverse
  let r_pre : ℝ := ε / (2 * (1 + ‖α‖ + ‖P‖))
  have hM_pos : 0 < 2 * (1 + ‖α‖ + ‖P‖) := by
    have hα : 0 ≤ ‖α‖ := norm_nonneg _
    have hP : 0 ≤ ‖P‖ := norm_nonneg _
    positivity
  have hr_pre_pos : 0 < r_pre := div_pos hε_pos hM_pos
  have hg_smooth_pre : ContDiffOn ℝ ∞ gfun (Metric.ball (0 : Fin n → ℝ) r_pre) := by
    intro v hv
    have hvnorm : ‖v‖ < r_pre := by simpa [dist_eq_norm] using Metric.mem_ball.1 hv
    have hbound : (1 + ‖α‖ + ‖P‖) * ‖v‖ < ε := by
      have hpos : 0 < 1 + ‖α‖ + ‖P‖ := by positivity
      calc (1 + ‖α‖ + ‖P‖) * ‖v‖
          < (1 + ‖α‖ + ‖P‖) * (ε / (2 * (1 + ‖α‖ + ‖P‖))) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    have hdist := dist_flow_param_lt α P p v hbound 1 (by constructor <;> norm_num)
    have hdist' : dist (α v, p + P v) (0, p) < ε := by simpa using hdist
    have hF_good := hε_flow (α v, p + P v) hdist'
    have hφ_smooth : ContDiff ℝ ∞ (fun v : Fin n → ℝ ↦ (α v, p + P v)) :=
      α.contDiff.prodMk (contDiff_const.add P.contDiff)
    have h1 : ContDiffAt ℝ ∞ gfun v := by
      simpa [gfun, Function.comp_def] using (hF_good.1.comp v hφ_smooth.contDiffAt)
    exact h1.contDiffWithinAt
  obtain ⟨r_inv, inv, hr_inv_pos, hball_inv_pre, hinv_tgt, hinv_symm, hinv_deriv0,
    hinv_smooth, hinv_symm_smooth⟩ :=
    exists_inverse Metric.isOpen_ball (Metric.mem_ball_self hr_pre_pos) hg_smooth_pre hg_deriv
  have hinv_deriv : HasFDerivAt inv (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p := by
    simpa [hg0] using hinv_deriv0
  have h0_inv_tgt : (0 : Fin n → ℝ) ∈ inv.target := by
    rw [hinv_tgt]
    exact Metric.mem_ball_self hr_inv_pos
  have hp_inv_src : p ∈ inv.source := by
    have h := inv.map_target h0_inv_tgt
    rwa [hinv_symm 0, hg0] at h
  have hinv_p : inv p = 0 := by
    have h := inv.right_inv h0_inv_tgt
    rwa [hinv_symm 0, hg0] at h
  let r_small : ℝ := min (r_inv / 2) (ε / (2 * (1 + ‖α‖ + ‖P‖)))
  have hr_small_pos : 0 < r_small := lt_min (half_pos hr_inv_pos) (div_pos hε_pos hM_pos)
  have hr_small_lt_inv : r_small < r_inv :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_inv_pos)
  have hr_small_bound : r_small ≤ ε / (2 * (1 + ‖α‖ + ‖P‖)) := min_le_right _ _
  have hsmall_tgt : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, v ∈ inv.target := by
    intro v hv
    rw [hinv_tgt, Metric.mem_ball]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hv) (le_of_lt hr_small_lt_inv)
  have hsmall_bound : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, (1 + ‖α‖ + ‖P‖) * ‖v‖ < ε := by
    intro v hv
    have hvnorm : ‖v‖ < r_small := by simpa [dist_eq_norm] using Metric.mem_ball.1 hv
    have hpos : 0 < 1 + ‖α‖ + ‖P‖ := by positivity
    calc (1 + ‖α‖ + ‖P‖) * ‖v‖
        < (1 + ‖α‖ + ‖P‖) * r_small := by gcongr
      _ ≤ (1 + ‖α‖ + ‖P‖) * (ε / (2 * (1 + ‖α‖ + ‖P‖))) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hsmall_param : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dist ((s * α v), p + P v) (0, p) < ε :=
    fun v hv s hs ↦ dist_flow_param_lt α P p v (hsmall_bound v hv) s hs
  have hsmall_g_in_B1 : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, gfun v ∈ Metric.ball p R1 := by
    intro v hv
    have hdist := hsmall_param v hv 1 (by constructor <;> norm_num)
    have hdist' : dist (α v, p + P v) (0, p) < ε := by simpa using hdist
    have hB := (hε_flow (α v, p + P v) hdist').2.2.2
    simpa [gfun] using hB
  have hsmall_P_in_B1 : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, p + P v ∈ Metric.ball p R1 := by
    intro v hv
    have hdist := hsmall_param v hv 0 (by constructor <;> norm_num)
    have hdist' : dist ((0 : ℝ), p + P v) (0, p) < ε := by simpa using hdist
    have hF0 := (hε_flow ((0 : ℝ), p + P v) hdist').2.1
    have hB := (hε_flow ((0 : ℝ), p + P v) hdist').2.2.2
    simpa [hF0] using hB
  have hsmall_inv_g : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small, inv (gfun v) = v := by
    intro v hv
    have h := inv.right_inv (hsmall_tgt v hv)
    rwa [hinv_symm v] at h
  -- the unit-time integration formula
  have h_integral : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small,
      coordFunc z f (gfun v) = coordFunc z f (p + P v) + α v := by
    intro v hv
    let ψ : ℝ → Fin n → ℝ := fun s ↦ F (s * α v, p + P v)
    have hψ_in_B1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ s ∈ Metric.ball p R1 := by
      intro s hs
      have hdist := hsmall_param v hv s hs
      exact (hε_flow ((s * α v), p + P v) hdist).2.2.2
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ coordFunc z f (ψ s)) (α v) s := by
      intro s hs
      have hdist := hsmall_param v hv s hs
      have hF_s := hε_flow ((s * α v), p + P v) hdist
      have hψ_deriv : HasDerivAt ψ ((α v) • V (ψ s)) s := by
        have hscal : HasDerivAt (fun s : ℝ ↦ s * α v) (α v) s := by
          simpa using (hasDerivAt_id s).mul_const (α v)
        have h1 := HasDerivAt.scomp s (hF_s.2.2.1) hscal
        simpa [ψ, Function.comp_def] using h1
      have hB1 : ψ s ∈ Metric.ball p R1 := hψ_in_B1 s hs
      have hcoord_diff : DifferentiableAt ℝ (coordFunc z f) (ψ s) := by
        have hc : ContDiffAt ℝ ∞ (coordFunc z f) (ψ s) :=
          (contDiffOn_coordFunc z f).contDiffAt
            (z.toOpenPartialHomeomorph.open_target.mem_nhds (hB1_subset hB1))
        exact hc.differentiableAt (by simp)
      have hcomp := HasFDerivAt.comp_hasDerivAt s hcoord_diff.hasFDerivAt hψ_deriv
      have hval : (fderiv ℝ (coordFunc z f) (ψ s)) ((α v) • V (ψ s)) = α v := by
        rw [ContinuousLinearMap.map_smul, smul_eq_mul]
        have hV1 : fderiv ℝ (coordFunc z f) (ψ s) (V (ψ s)) = 1 := (hV_ball (ψ s) hB1).2.2
        rw [hV1, mul_one]
      simpa [Function.comp_def, hval] using hcomp
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ coordFunc z f (ψ s)) (f' := fun _ ↦ α v)
      (by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        exact hderiv s hs)
      (intervalIntegrable_const (c := α v))
    have hval : ∫ s in (0 : ℝ)..1, α v = α v := by simp
    rw [hval] at hFTC
    have hψ1 : ψ 1 = gfun v := by simp [ψ, gfun]
    have hψ0 : ψ 0 = p + P v := by
      have hdist0 := hsmall_param v hv 0 (by constructor <;> norm_num)
      have hdist0' : dist ((0 : ℝ), p + P v) (0, p) < ε := by simpa using hdist0
      simpa [ψ] using (hε_flow ((0 : ℝ), p + P v) hdist0').2.1
    rw [hψ1, hψ0] at hFTC
    linarith
  -- the derivative of the inverse along the normalized field
  have h_inv_deriv_V : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) r_small,
      fderiv ℝ inv (gfun v) (V (gfun v)) = w := by
    intro v hv
    have hdist := hsmall_param v hv 1 (by constructor <;> norm_num)
    have hdist' : dist (α v, p + P v) (0, p) < ε := by simpa using hdist
    have hF_good := hε_flow (α v, p + P v) hdist'
    have hψ_deriv : HasDerivAt (fun s : ℝ ↦ gfun (v + s • w)) (V (gfun v)) 0 := by
      have hline : ∀ s : ℝ, gfun (v + s • w) = F (α v + s, p + P v) := by
        intro s
        simp [gfun, map_add, map_smul, hαw, hPw, smul_eq_mul]
      have hscal : HasDerivAt (fun s : ℝ ↦ α v + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (α v)
      have hF' : HasDerivAt (fun t : ℝ ↦ F (t, p + P v))
          (V (F (α v + 0, p + P v))) (α v + 0) := by
        simpa using hF_good.2.2.1
      have h1 := HasDerivAt.scomp (0 : ℝ) hF' hscal
      have h1' : HasDerivAt (fun s : ℝ ↦ F (α v + s, p + P v)) (V (gfun v)) 0 := by
        simpa [gfun, Function.comp_def] using h1
      have heq : (fun s : ℝ ↦ gfun (v + s • w)) =
          (fun s : ℝ ↦ F (α v + s, p + P v)) := funext hline
      rwa [heq]
    have hcurve : HasDerivAt (fun s : ℝ ↦ v + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hinv_g_src : gfun v ∈ inv.source := by
      have h := inv.map_target (hsmall_tgt v hv)
      rwa [hinv_symm v] at h
    have hinv_diff : DifferentiableAt ℝ inv (gfun v) := by
      have hc : ContDiffAt ℝ ∞ inv (gfun v) :=
        hinv_smooth.contDiffAt (inv.open_source.mem_nhds hinv_g_src)
      exact hc.differentiableAt (by simp)
    have hinv_deriv_at : HasFDerivAt inv (fderiv ℝ inv (gfun v)) (gfun (v + (0 : ℝ) • w)) := by
      simpa using hinv_diff.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv_deriv_at hψ_deriv
    have heq_ev : (fun s : ℝ ↦ inv (gfun (v + s • w))) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ v + s • w) := by
      have hball_nhds : Metric.ball (0 : Fin n → ℝ) r_small ∈
          𝓝 ((fun s : ℝ ↦ v + s • w) 0) := by
        simpa using Metric.isOpen_ball.mem_nhds hv
      have hcont : ContinuousAt (fun s : ℝ ↦ v + s • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      filter_upwards [hcont.eventually_mem hball_nhds] with s hs
      exact hsmall_inv_g (v + s • w) hs
    have hcomp' : HasDerivAt (fun s : ℝ ↦ inv (gfun (v + s • w)))
        (fderiv ℝ inv (gfun v) (V (gfun v))) 0 := by
      simpa [Function.comp_def] using hcomp
    have hcomp'' : HasDerivAt (fun s : ℝ ↦ v + s • w)
        (fderiv ℝ inv (gfun v) (V (gfun v))) 0 :=
      hcomp'.congr_of_eventuallyEq heq_ev.symm
    exact hcomp''.unique hcurve
  -- the neighborhood `U` of `x` and the projection `q`
  obtain ⟨ρ0, hρ0_pos, hρ0_sub⟩ := Metric.mem_nhds_iff.1 (inv.open_source.mem_nhds hp_inv_src)
  have hinv_cont : ContinuousAt inv p := by
    have hc : ContDiffAt ℝ ∞ inv p :=
      hinv_smooth.contDiffAt (inv.open_source.mem_nhds hp_inv_src)
    exact hc.continuousAt
  obtain ⟨ρ1, hρ1_pos, hρ1⟩ := Metric.continuousAt_iff.1 hinv_cont r_small hr_small_pos
  let ρU := min (min ρ1 ρ0) R1
  have hρU_pos : 0 < ρU := lt_min (lt_min hρ1_pos hρ0_pos) hR1_pos
  have hρU_le_R1 : ρU ≤ R1 := min_le_right _ _
  have hρU_le_ρ1 : ρU ≤ ρ1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρU_le_ρ0 : ρU ≤ ρ0 := le_trans (min_le_left _ _) (min_le_right _ _)
  let U : Set S := z.source ∩ z ⁻¹' (Metric.ball p ρU)
  let q : S → Fin n → ℝ := fun y ↦ P (inv (z y))
  have hU_open : IsOpen U := by
    simpa [U, LocalCoordinates.source] using
      z.toOpenPartialHomeomorph.isOpen_inter_preimage (Metric.isOpen_ball (x := p) (ε := ρU))
  have hxU : x ∈ U := ⟨hx, Metric.mem_ball_self hρU_pos⟩
  have hq_smooth : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ q U := by
    have hz_smooth : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (z : S → Fin n → ℝ) U :=
      z.contMDiffOn.mono Set.inter_subset_left
    have hinv_smooth' : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ inv inv.source :=
      contMDiffOn_iff_contDiffOn.2 hinv_smooth
    have hU_maps : Set.MapsTo (z : S → Fin n → ℝ) U inv.source := by
      intro y hy
      exact hρ0_sub (lt_of_lt_of_le (Metric.mem_ball.1 hy.2) hρU_le_ρ0)
    have hcomp : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (inv ∘ (z : S → Fin n → ℝ)) U :=
      hinv_smooth'.comp hz_smooth hU_maps
    have hP_smooth : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (P : (Fin n → ℝ) → Fin n → ℝ) := P.contMDiff
    have hcomp' := hP_smooth.comp_contMDiffOn hcomp
    simpa [q, Function.comp_def] using hcomp'
  have hqx : q x = 0 := by
    simp [q, p, hinv_p]
  -- the gradient is tangent to the level sets of `q`
  have hq_grad : ∀ y ∈ U,
      mfderiv I 𝓘(ℝ, Fin n → ℝ) q y (metricGradient ρ f y) = 0 := by
    intro y hy
    have hgoal_eq : mvfderiv I q y (metricGradient ρ f y) =
        mfderiv I 𝓘(ℝ, Fin n → ℝ) q y (metricGradient ρ f y) :=
      congrArg (fun L => L (metricGradient ρ f y))
        (mvfderiv_eq_mfderiv (I := I) (g := q) y)
    have hzy_ball : z y ∈ Metric.ball p ρU := hy.2
    have hzy_B1 : z y ∈ Metric.ball p R1 :=
      Metric.ball_subset_ball hρU_le_R1 hzy_ball
    have hzy_inv_src : z y ∈ inv.source :=
      hρ0_sub (lt_of_lt_of_le (Metric.mem_ball.1 hzy_ball) hρU_le_ρ0)
    have hv_small : inv (z y) ∈ Metric.ball (0 : Fin n → ℝ) r_small := by
      have h := hρ1 (lt_of_lt_of_le (Metric.mem_ball.1 hzy_ball) hρU_le_ρ1)
      rwa [hinv_p] at h
    have hz_diff : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (z : S → Fin n → ℝ) y :=
      (z.contMDiffOn.contMDiffAt
        (z.toOpenPartialHomeomorph.open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hinv_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) inv (z y) :=
      mdifferentiableAt_iff_differentiableAt.2
        ((hinv_smooth.contDiffAt (inv.open_source.mem_nhds hzy_inv_src)).differentiableAt
          (by simp))
    have hcomp_diff : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ)
        (inv ∘ (z : S → Fin n → ℝ)) y := hinv_diff.comp y hz_diff
    have hP_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (P : (Fin n → ℝ) → Fin n → ℝ) (inv (z y)) := P.mdifferentiableAt
    have h1 : mvfderiv I q y (metricGradient ρ f y) =
        P (mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) y (metricGradient ρ f y)) := by
      change mvfderiv I (P ∘ (inv ∘ (z : S → Fin n → ℝ))) y (metricGradient ρ f y) =
        P (mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) y (metricGradient ρ f y))
      have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I)
        (f := (inv ∘ (z : S → Fin n → ℝ))) (g := (P : (Fin n → ℝ) → Fin n → ℝ))
        y hP_diff hcomp_diff (metricGradient ρ f y)
      rw [hc, mvfderiv_eq_fderiv, P.fderiv, ← mvfderiv_eq_mfderiv]
      rfl
    have h2 : mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) y (metricGradient ρ f y) =
        fderiv ℝ inv (z y) (mvfderiv I (z : S → Fin n → ℝ) y (metricGradient ρ f y)) := by
      have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I)
        (f := (z : S → Fin n → ℝ)) (g := inv) y hinv_diff hz_diff (metricGradient ρ f y)
      rw [hc, mvfderiv_eq_fderiv, ← mvfderiv_eq_mfderiv]
      rfl
    have h3 : mvfderiv I (z : S → Fin n → ℝ) y (metricGradient ρ f y) =
        coordField z u (z y) := by
      dsimp only [coordField]
      rw [z.toOpenPartialHomeomorph.left_inv hy.1, hu y]
    have h4 : coordField z u (z y) = coordDenom z f u (z y) • V (z y) := by
      have hV := (hV_ball (z y) hzy_B1).2.1
      have hne := (hV_ball (z y) hzy_B1).1
      rw [hV, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hg_v : gfun (inv (z y)) = z y := by
      have h := inv.left_inv hzy_inv_src
      rwa [hinv_symm] at h
    have h5 : fderiv ℝ inv (z y) (coordField z u (z y)) =
        coordDenom z f u (z y) • w := by
      rw [h4, ContinuousLinearMap.map_smul]
      have hval := h_inv_deriv_V (inv (z y)) hv_small
      rw [hg_v] at hval
      rw [hval]
    have hmv : mvfderiv I q y (metricGradient ρ f y) = 0 := by
      rw [h1, h2, h3, h5]
      simp [hPw]
    exact hgoal_eq.symm.trans hmv
  -- injectivity of `(f, q)` on `U`
  have hinj : Function.Injective (fun y : U ↦ (f y, q y)) := by
    intro y1 y2 h12
    have hf_eq : f (y1 : S) = f (y2 : S) := congrArg Prod.fst h12
    have hq_eq : q (y1 : S) = q (y2 : S) := congrArg Prod.snd h12
    let v1 : Fin n → ℝ := inv (z (y1 : S))
    let v2 : Fin n → ℝ := inv (z (y2 : S))
    have hv1_ball : v1 ∈ Metric.ball (0 : Fin n → ℝ) r_small := by
      have h := hρ1 (lt_of_lt_of_le (Metric.mem_ball.1 y1.2.2) hρU_le_ρ1)
      rwa [hinv_p] at h
    have hv2_ball : v2 ∈ Metric.ball (0 : Fin n → ℝ) r_small := by
      have h := hρ1 (lt_of_lt_of_le (Metric.mem_ball.1 y2.2.2) hρU_le_ρ1)
      rwa [hinv_p] at h
    have hz1_inv_src : z (y1 : S) ∈ inv.source :=
      hρ0_sub (lt_of_lt_of_le (Metric.mem_ball.1 y1.2.2) hρU_le_ρ0)
    have hz2_inv_src : z (y2 : S) ∈ inv.source :=
      hρ0_sub (lt_of_lt_of_le (Metric.mem_ball.1 y2.2.2) hρU_le_ρ0)
    have hg1 : gfun v1 = z (y1 : S) := by
      have h := inv.left_inv hz1_inv_src
      rwa [hinv_symm] at h
    have hg2 : gfun v2 = z (y2 : S) := by
      have h := inv.left_inv hz2_inv_src
      rwa [hinv_symm] at h
    have hFcoord1 : coordFunc z f (z (y1 : S)) = f (y1 : S) := by
      dsimp only [coordFunc]
      rw [z.toOpenPartialHomeomorph.left_inv y1.2.1]
    have hFcoord2 : coordFunc z f (z (y2 : S)) = f (y2 : S) := by
      dsimp only [coordFunc]
      rw [z.toOpenPartialHomeomorph.left_inv y2.2.1]
    have hint1 := h_integral v1 hv1_ball
    have hint2 := h_integral v2 hv2_ball
    rw [hg1] at hint1
    rw [hg2] at hint2
    have hP_eq : P v1 = P v2 := by
      simpa [q, v1, v2] using hq_eq
    have hPeq' : P v1 = P v2 := hP_eq
    have hfeq1 : coordFunc z f (p + P v1) + α v1 = coordFunc z f (p + P v2) + α v2 := by
      rw [← hint1, ← hint2, hFcoord1, hFcoord2, hf_eq]
    rw [hP_eq] at hfeq1
    have hα_eq : α v1 = α v2 := by linarith
    have hv_eq : v1 = v2 := by
      calc v1 = P v1 + α v1 • w := by
            rw [hP_apply v1]
            abel
        _ = P v2 + α v2 • w := by rw [hPeq', hα_eq]
        _ = v2 := by
            rw [hP_apply v2]
            abel
    have hz_eq : z (y1 : S) = z (y2 : S) := by
      rw [← hg1, ← hg2, hv_eq]
    apply Subtype.ext
    calc (y1 : S) = z.toOpenPartialHomeomorph.symm (z (y1 : S)) :=
          (z.toOpenPartialHomeomorph.left_inv y1.2.1).symm
      _ = z.toOpenPartialHomeomorph.symm (z (y2 : S)) := by rw [hz_eq]
      _ = (y2 : S) := z.toOpenPartialHomeomorph.left_inv y2.2.1
  -- the kernel assertion at `x`
  have hkernel : ∀ u, mvfderiv I f x u = 0 →
      mfderiv I 𝓘(ℝ, Fin n → ℝ) q x u = 0 → u = 0 := by
    intro u hfu hqu
    let v : Fin n → ℝ := mvfderiv I z x u
    have hfv : fderiv ℝ (coordFunc z f) p v = mvfderiv I f x u := by
      change fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q)) p v = mvfderiv I f x u
      simpa [p, v] using fderiv_fcoord_apply_mfderiv_z z f hx u
    have hfv0 : fderiv ℝ (coordFunc z f) p v = 0 := by rw [hfv, hfu]
    have hq_x : mfderiv I 𝓘(ℝ, Fin n → ℝ) q x u = P v := by
      have hgoal_eq : mvfderiv I q x u = mfderiv I 𝓘(ℝ, Fin n → ℝ) q x u :=
        congrArg (fun L => L u) (mvfderiv_eq_mfderiv (I := I) (g := q) x)
      have hx_z_src : x ∈ z.source := hx
      have hz_diff : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (z : S → Fin n → ℝ) x :=
        (z.contMDiffOn.contMDiffAt
          (z.toOpenPartialHomeomorph.open_source.mem_nhds hx_z_src)).mdifferentiableAt (by simp)
      have hinv_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) inv p :=
        mdifferentiableAt_iff_differentiableAt.2
          ((hinv_smooth.contDiffAt (inv.open_source.mem_nhds hp_inv_src)).differentiableAt
            (by simp))
      have hcomp_diff : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (inv ∘ (z : S → Fin n → ℝ)) x :=
        hinv_diff.comp x hz_diff
      have hP_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
          (P : (Fin n → ℝ) → Fin n → ℝ) (inv (z x)) := P.mdifferentiableAt
      have h1 : mvfderiv I q x u =
          P (mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) x u) := by
        change mvfderiv I (P ∘ (inv ∘ (z : S → Fin n → ℝ))) x u =
          P (mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) x u)
        have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I)
          (f := (inv ∘ (z : S → Fin n → ℝ))) (g := (P : (Fin n → ℝ) → Fin n → ℝ))
          x hP_diff hcomp_diff u
        rw [hc, mvfderiv_eq_fderiv, P.fderiv, ← mvfderiv_eq_mfderiv]
        rfl
      have h2 : mvfderiv I (inv ∘ (z : S → Fin n → ℝ)) x u =
          fderiv ℝ inv (z x) (mvfderiv I (z : S → Fin n → ℝ) x u) := by
        have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := I)
          (f := (z : S → Fin n → ℝ)) (g := inv) x hinv_diff hz_diff u
        rw [hc, mvfderiv_eq_fderiv, ← mvfderiv_eq_mfderiv]
        rfl
      have hz_eq : z x = p := rfl
      have hz_u : mvfderiv I (z : S → Fin n → ℝ) x u = v := rfl
      have hinv_fderiv : fderiv ℝ inv p = ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
        hinv_deriv.fderiv
      have hmv : mvfderiv I q x u = P v := by
        rw [h1, h2, hz_eq, hz_u, hinv_fderiv]
        rfl
      exact hgoal_eq.symm.trans hmv
    have hPv0 : P v = 0 := hq_x.symm.trans hqu
    have hv_eq : v = α v • w := by
      have h := hP_apply v
      rw [hPv0] at h
      exact sub_eq_zero.1 h.symm
    have hαv0 : α v = 0 := by
      have h1 : fderiv ℝ (coordFunc z f) p (α v • w) = 0 := by
        rw [← hv_eq, hfv0]
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at h1
      have hw1 : fderiv ℝ (coordFunc z f) p w = 1 := (hV_ball p hp_ball).2.2
      rw [hw1, mul_one] at h1
      exact h1
    have hv0 : v = 0 := by
      rw [hv_eq, hαv0, zero_smul]
    have hu0 : mvfderiv I z x u = 0 := hv0
    obtain ⟨A, hA⟩ := CoordinateFrame.mvfderiv_isInvertible z hx
    have hAu0 : A u = 0 := by
      have h : (A : TangentSpace I x →L[ℝ] Fin n → ℝ) u = 0 := by
        rw [hA]
        exact hu0
      exact h
    have hAu0' : A u = A 0 := by simpa using hAu0
    exact A.injective hAu0'
  exact ⟨U, q, hU_open, hxU, hq_smooth, hqx, hq_grad, hinj, hkernel⟩

end Box

end Kallenberg.Internal.StochasticGeometry
