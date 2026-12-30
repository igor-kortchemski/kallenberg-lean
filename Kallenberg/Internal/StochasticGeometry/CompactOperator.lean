/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.DenseJets
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.GermHessian
-- `import all` for the private `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian

/-! # Auxiliary results: Locality, smoothness and compact support

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.CompactOperator

open DenseJets

section Extension

variable {S : Type*} [TopologicalSpace S]

/-- The extension by `0` at `∞` of a continuous function with compact support is continuous on
`OnePoint S`. -/
theorem continuous_elim [T2Space S] {g : S → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous fun y : OnePoint S ↦ y.elim 0 g := by
  rw [continuous_iff_continuousAt]
  intro y
  induction y using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty.2 fun s h0 ↦ ⟨tsupport g, isClosed_tsupport g, hs, fun x hx ↦ ?_⟩
    change g x ∈ s
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact mem_of_mem_nhds h0
  | coe x => exact OnePoint.continuousAt_coe.2 hg.continuousAt

/-- The increment `f(p_t) - f(p_0) - ∫_0^t g(p_r) dr` along a path `p` in `S ∪ {∞}`, where `f` and
`g` are extended by `0` at `∞`. -/
noncomputable def inc (f g : S → ℝ) (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) : ℝ :=
  (p t).elim 0 f - (p 0).elim 0 f - ∫ r in Set.Ioc 0 t, (p r).elim 0 g ∂lebesgueNNReal

/-- The increment vanishes at time `0`. -/
@[simp]
theorem inc_zero (f g : S → ℝ) (p : C(ℝ≥0, OnePoint S)) : inc f g 0 p = 0 := by
  simp [inc]

end Extension

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The function `df(a)` is smooth for a smooth vector field `a` and a smooth function `f`. -/
theorem contMDiff_mvfderiv_apply (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ mvfderiv I f x (a x) := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) f
  intro x
  have h := (α.contMDiff x).clm_bundle_apply (E₁ := (TangentSpace I : S → Type _)) (E₂ := fun _ : S ↦ ℝ) (v := a) (a.contMDiff x)
  rw [Bundle.contMDiffAt_section] at h
  simpa [hα] using h

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Calculus of the operator `f ↦ ½ c(∇f) + df(a)` with smooth coefficients: it gives smooth
functions, it does not enlarge the support, and its value at a point depends only on the function
near that point. -/
theorem calculus (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (op D a c f) ∧ tsupport (op D a c f) ⊆ tsupport f ∧
      ∀ g : C^∞⟮I, S; ℝ⟯, ∀ x, (f : S → ℝ) =ᶠ[𝓝 x] g → op D a c f x = op D a c g x := by
  have hloc : ∀ g : C^∞⟮I, S; ℝ⟯, ∀ x, (f : S → ℝ) =ᶠ[𝓝 x] g → op D a c f x = op D a c g x := by
    intro g x h
    rw [op, op, HessianConnection_hessian_congr D h, mvfderiv_congr_of_eventuallyEq h]
  refine ⟨(contMDiff_const.mul (hc (D.hessian f))).add (contMDiff_mvfderiv_apply a f), ?_, hloc⟩
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hxf
  refine hx ?_
  have h0 : (f : S → ℝ) =ᶠ[𝓝 x] (0 : C^∞⟮I, S; ℝ⟯) := notMem_tsupport_iff_eventuallyEq.1 hxf
  have hz : mvfderiv I ((0 : C^∞⟮I, S; ℝ⟯) : S → ℝ) x = 0 := mvfderiv_const (0 : ℝ)
  rw [hloc 0 x h0, op, map_zero, hz]
  simp

/-- The operator preserves compact supports. -/
theorem hasCompactSupport_op (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯)
    (hf : HasCompactSupport f) : HasCompactSupport (op D a c f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (calculus D a c hc f).2.1

/-- For a smooth `f` with compact support, the image of `f` by the operator, extended by `0` at `∞`,
is continuous on `OnePoint S`. -/
theorem continuous_elim_op (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯)
    (hf : HasCompactSupport f) : Continuous fun y : OnePoint S ↦ y.elim 0 (op D a c f) :=
  continuous_elim (calculus D a c hc f).1.continuous (hasCompactSupport_op D a c hc f hf)

end Calculus

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace (OnePoint S)]

/-- The random path `Y` in `S ∪ {∞}` solves the martingale problem of the operator
`f ↦ ½ c(∇f) + df(a)` for all times: it is adapted, almost surely absorbed at `∞`, and the
increments `inc` of the smooth functions with compact support are martingales. -/
def Full (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Y : Ω → C(ℝ≥0, OnePoint S)) : Prop :=
  Adapted 𝓕 (fun t ω ↦ Y ω t) ∧ (∀ᵐ ω ∂P, IsFellerPath (Y ω)) ∧
    ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f → Martingale (fun t ω ↦ inc f (op D a c f) t (Y ω)) 𝓕 P

end Problem

end Kallenberg.Internal.StochasticGeometry.CompactOperator
