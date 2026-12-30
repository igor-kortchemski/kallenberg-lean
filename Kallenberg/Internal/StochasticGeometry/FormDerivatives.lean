/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives
import Kallenberg.Internal.StochasticGeometry.LocalFlows
import Kallenberg.Internal.StochasticGeometry.CovFromHessian
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.FrameCalculus
import Kallenberg.Internal.StochasticGeometry.HessianFromCov
import Kallenberg.Internal.StochasticGeometry.LieRules
import Kallenberg.Internal.StochasticGeometry.LieTensor
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # Auxiliary results: Lie derivatives of forms along flows

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.VectorFieldsAndForms`. -/

@[expose] public section

open Filter Manifold
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Families of linear maps tested on moving vectors -/

section LinearMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Let `P t` be continuous linear maps on a finite-dimensional space. If every vector `w` is the
value at `0` of a curve `X` that is differentiable at `0`, such that `P t (X t)` is differentiable
at `0`, then `P` is differentiable at `0`. -/
theorem FormDerivatives.exists_hasDerivAt {P : ℝ → E →L[ℝ] G}
    (h : ∀ w : E, ∃ (X : ℝ → E) (X' : E) (c : G), X 0 = w ∧ HasDerivAt X X' 0 ∧ HasDerivAt (fun t ↦ P t (X t)) c 0) :
    ∃ P' : E →L[ℝ] G, HasDerivAt P P' 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose X X' c hX0 hX hc using h
  let e := Module.finBasis ℝ E
  let l : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (e.coord i)
  have hl : ∀ w, ∑ i, l i w • e i = w := fun w ↦ e.sum_repr w
  let B : ℝ → E →L[ℝ] E := fun t ↦ ∑ i, (l i).smulRight (X (e i) t)
  have hB : HasDerivAt B (∑ i, (l i).smulRight (X' (e i))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ ((ContinuousLinearMap.smulRightL ℝ E E (l i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hX (e i)))
  have hB0 : B 0 = ContinuousLinearMap.id ℝ E := by
    ext w
    simpa [B, hX0] using hl w
  have hC : HasDerivAt (fun t ↦ ∑ i, (l i).smulRight (P t (X (e i) t))) (∑ i, (l i).smulRight (c (e i))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ ((ContinuousLinearMap.smulRightL ℝ E G (l i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc (e i)))
  obtain ⟨hinv, hB'⟩ := LocalFlows.hasDerivAt_inverse hB0 hB
  refine ⟨_, (hC.clm_comp hB').congr_of_eventuallyEq ?_⟩
  filter_upwards [hinv] with t ht
  have h1 : ∑ i, (l i).smulRight (P t (X (e i) t)) = (P t).comp (B t) := by
    ext w
    simp [B]
  rw [h1]
  ext w
  simp [ht.self_apply_inverse]

end LinearMaps

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### Smooth one-forms -/

omit [FiniteDimensional ℝ E] in
/-- The value of a smooth one-form on a smooth vector field is a smooth function. -/
theorem FormDerivatives.contMDiffAt_apply (α : SmoothOneForm I S) (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ α y (v y)) x :=
  (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial S ℝ) x).1
    (ContMDiff.clm_bundle_apply (b := id) (E₁ := TangentSpace I) (E₂ := Bundle.Trivial S ℝ)
      (F₁ := E) (F₂ := ℝ) (ϕ := fun x ↦ α x) (v := fun x ↦ v x) α.contMDiff v.contMDiff x)

/-- A family of linear forms on the tangent spaces whose value on every smooth vector field is a
smooth function is a smooth one-form. -/
theorem FormDerivatives.exists_smoothOneForm_eq [T2Space S] (β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ)
    (h : ∀ v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y ↦ β y (v y)) :
    ∃ β' : SmoothOneForm I S, ∀ x, β' x = β x := by
  refine ⟨⟨β, fun x₀ ↦ ?_⟩, fun _ ↦ rfl⟩
  rw [Bundle.contMDiffAt_section]
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let basis := Module.finBasis ℝ E
  let l : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (basis.coord i)
  have hloc : ∀ i, ∀ᶠ z in 𝓝 x₀, ContMDiffAt I I.tangent ∞ (fun y : S ↦ (⟨y, e.localFrame basis i y⟩ : TangentBundle I S)) z := fun i ↦ by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with z hz
    exact contMDiffAt_localFrame_of_mem (I := I) (n := ∞) (e := e) (b := basis) i hz
  choose V hV using fun i ↦ HessianFromCov.extend_field (hloc i)
  have hR : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y ↦ ∑ i, β y (V i y) • l i) x₀ :=
    ContMDiffAt.sum fun i _ ↦ (h (V i) x₀).smul contMDiffAt_const
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀, eventually_all.2 hV] with y hy hVy
  have h1 : (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, β y⟩).2 = (β y).comp (e.symmL ℝ y) := by
    rw [hom_trivializationAt_apply]
    dsimp only
    rw [ContinuousLinearMap.inCoordinates]
    ext u
    simp [Bundle.Trivial.continuousLinearMapAt_trivialization, e]
  rw [h1]
  have h2 : ∀ i, V i y = e.symmL ℝ y (basis i) := fun i ↦ by
    rw [hVy i]
    simp [Bundle.Trivialization.basisAt, Module.Basis.map_apply, hy]
  ext w
  have h3 : w = ∑ i, l i w • basis i := (basis.sum_repr w).symm
  conv_lhs => rw [h3]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, h2]
  rfl

/-! ### The derivative of a pull-back by a flow -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At the time `0` a flow fixes the point `x`, and its derivative at `x` is the identity. -/
private lemma flow_zero {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) :
    F 0 x = x ∧ (mfderiv I I (F 0) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have hc : ContinuousAt (fun y : S ↦ ((0 : ℝ), y)) x := by fun_prop
  have h : F 0 =ᶠ[𝓝 x] id := by
    filter_upwards [hc.eventually hF] with y hy using hy.2.1
  exact ⟨h.self_of_nhds, (h.mfderiv_eq (I := I) (I' := I)).trans mfderiv_id⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At the time `0` the pull-back of a field by a flow is the field. -/
private lemma mpullback_zero {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) (v : ∀ y : S, TangentSpace I y) :
    VectorField.mpullback I I (F 0) v x = v x := by
  have key : ∀ (a : S) (A : E →L[ℝ] E), a = x → A = ContinuousLinearMap.id ℝ E → A.inverse (v a : E) = v x := by
    rintro _ _ rfl rfl
    rw [ContinuousLinearMap.inverse_id]
    rfl
  exact key _ _ (flow_zero hF).1 (flow_zero hF).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At the time `0` the pull-back of a one-form by a flow is the form. -/
private lemma pullbackOneForm_zero {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F)
    (α : ∀ y : S, TangentSpace I y →L[ℝ] ℝ) : pullbackOneForm I I (F 0) α x = α x := by
  have key : ∀ (a : S) (A : E →L[ℝ] E), a = x → A = ContinuousLinearMap.id ℝ E → (α a : E →L[ℝ] ℝ).comp A = α x := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ (flow_zero hF).1 (flow_zero hF).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At the time `0` the pull-back of a bilinear form by a flow is the form. -/
private lemma pullbackBilinearForm_zero {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F)
    (b : ∀ y : S, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) : pullbackBilinearForm I I (F 0) b x = b x := by
  have key : ∀ (a : S) (A : E →L[ℝ] E), a = x → A = ContinuousLinearMap.id ℝ E →
      (A.precomp ℝ).comp ((b a : E →L[ℝ] E →L[ℝ] ℝ).comp A) = b x := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ (flow_zero hF).1 (flow_zero hF).2

variable [BoundarylessManifold I S] [T2Space S]

/-- The derivative at `x` of a flow `F t` of a smooth field is invertible for small `t`. -/
theorem FormDerivatives.eventually_isInvertible (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) {x : S} {F : ℝ → S → S}
    (hF : IsLocalFlowAt (fun y ↦ u y) x F) : ∀ᶠ t in 𝓝 (0 : ℝ), (mfderiv I I (F t) x).IsInvertible := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine .of_forall fun t ↦ ?_
    have h : ∀ A : E →L[ℝ] E, A.IsInvertible := fun A ↦ ContinuousLinearMap.IsInvertible.of_inverse (g := 0)
      (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _) (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    exact h (mfderiv I I (F t) x)
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    obtain ⟨v, hv⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x w
    have h := (hasDerivAt_mpullback_mlieBracket_and_commutator u v x).1 F hF
    have h0 : VectorField.mpullback I I (F 0) (fun y ↦ v y) x = w := (mpullback_zero hF _).trans hv
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (VectorField.mpullback I I (F t) (fun y ↦ v y) x : E) ≠ 0 := by
      refine (HasDerivAt.continuousAt (F := E) h).eventually_ne ?_
      rw [h0]
      exact hw
    filter_upwards [hne] with t ht
    by_contra hcon
    refine ht ?_
    rw [VectorField.mpullback_apply, ContinuousLinearMap.inverse_of_not_isInvertible hcon]
    rfl

/-- The pull-back of a smooth one-form by a flow of a smooth field is differentiable at the time
`0`, and the derivative is given on all smooth fields by the formula of the Lie derivative. -/
theorem FormDerivatives.exists_hasDerivAt_pullbackOneForm (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (α : SmoothOneForm I S) {x : S} {F : ℝ → S → S}
    (hF : IsLocalFlowAt (fun y ↦ u y) x F) :
    ∃ β : TangentSpace I x →L[ℝ] ℝ, HasDerivAt (fun t ↦ pullbackOneForm I I (F t) (fun y ↦ α y) x) β 0 ∧
      ∀ v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
        β (v x) = mvfderiv I (fun y ↦ α y (v y)) x (u x) - α x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) := by
  let P : ℝ → E →L[ℝ] ℝ := fun t ↦ pullbackOneForm I I (F t) (fun y ↦ α y) x
  let X (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) : ℝ → E := fun t ↦ VectorField.mpullback I I (F t) (fun y ↦ v y) x
  have hX (v) : HasDerivAt (X v) (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) 0 :=
    (hasDerivAt_mpullback_mlieBracket_and_commutator u v x).1 F hF
  have hX0 (v) : X v 0 = v x := mpullback_zero hF _
  have hPX (v) : HasDerivAt (fun t ↦ P t (X v t)) (mvfderiv I (fun y ↦ α y (v y)) x (u x)) 0 := by
    refine (IsLocalFlowAt_hasDerivAt_comp hF ((FormDerivatives.contMDiffAt_apply α v x).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [FormDerivatives.eventually_isInvertible u hF] with t ht
    exact congrArg (α (F t x)) (ht.self_apply_inverse _)
  obtain ⟨β, hβ⟩ : ∃ β : E →L[ℝ] ℝ, HasDerivAt P β 0 := FormDerivatives.exists_hasDerivAt fun w ↦ by
    obtain ⟨v, hv⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x w
    exact ⟨X v, _, _, (hX0 v).trans hv, hX v, hPX v⟩
  have hP0 : P 0 = α x := pullbackOneForm_zero hF _
  refine ⟨β, hβ, fun v ↦ ?_⟩
  have h := (hPX v).unique (hβ.clm_apply (hX v))
  rw [hX0, hP0] at h
  exact eq_sub_of_add_eq h.symm

/-- The pull-back of a smooth bilinear form by a flow of a smooth field is differentiable at the
time `0`, and the derivative is given on all smooth fields by the formula of the Lie derivative. -/
theorem FormDerivatives.exists_hasDerivAt_pullbackBilinearForm (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) {x : S}
    {F : ℝ → S → S} (hF : IsLocalFlowAt (fun y ↦ u y) x F) :
    ∃ β : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, HasDerivAt (fun t ↦ pullbackBilinearForm I I (F t) (fun y ↦ b y) x) β 0 ∧
      ∀ v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
        β (v x) (w x) = lieDerivativeBilinearForm (fun y ↦ u y) (fun y ↦ b y) (fun y ↦ v y) (fun y ↦ w y) x := by
  let P : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t ↦ pullbackBilinearForm I I (F t) (fun y ↦ b y) x
  let X (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) : ℝ → E := fun t ↦ VectorField.mpullback I I (F t) (fun y ↦ v y) x
  have hX (v) : HasDerivAt (X v) (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) 0 :=
    (hasDerivAt_mpullback_mlieBracket_and_commutator u v x).1 F hF
  have hX0 (v) : X v 0 = v x := mpullback_zero hF _
  have hPX (v w) : HasDerivAt (fun t ↦ P t (X v t) (X w t)) (mvfderiv I (fun y ↦ b y (v y) (w y)) x (u x)) 0 := by
    refine (IsLocalFlowAt_hasDerivAt_comp hF
      ((LieTensor.contMDiffAt_apply b (v.contMDiff x) (w.contMDiff x)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [FormDerivatives.eventually_isInvertible u hF] with t ht
    exact congrArg₂ (fun a c ↦ b (F t x) a c) (ht.self_apply_inverse _) (ht.self_apply_inverse _)
  obtain ⟨β, hβ⟩ : ∃ β : E →L[ℝ] E →L[ℝ] ℝ, HasDerivAt P β 0 := FormDerivatives.exists_hasDerivAt fun a ↦ by
    obtain ⟨v, hv⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x a
    obtain ⟨γ, hγ⟩ : ∃ γ : E →L[ℝ] ℝ, HasDerivAt (fun t ↦ P t (X v t)) γ 0 := FormDerivatives.exists_hasDerivAt fun c ↦ by
      obtain ⟨w, hw⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x c
      exact ⟨X w, _, _, (hX0 w).trans hw, hX w, hPX v w⟩
    exact ⟨X v, _, _, (hX0 v).trans hv, hX v, hγ⟩
  have hP0 : P 0 = b x := pullbackBilinearForm_zero hF _
  refine ⟨β, hβ, fun v w ↦ ?_⟩
  have h := (hPX v w).unique ((hβ.clm_apply (hX v)).clm_apply (hX w))
  rw [hX0, hX0, hP0] at h
  have h' : mvfderiv I (fun y ↦ b y (v y) (w y)) x (u x) =
      (β : E →L[ℝ] E →L[ℝ] ℝ) (v x) (w x) + b x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) (w x) +
        b x (v x) (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ w y) x) := h
  exact eq_sub_of_add_eq (eq_sub_of_add_eq ((add_right_comm _ _ _).trans h'.symm))

/-! ### The targets -/

/-- [kallenberg2021], Theorem A7.4 (iii): a smooth form `α` has a Lie derivative along a smooth
vector field `u`, which is again a smooth form, and the Lie derivative is the only form `β` with
`⟨β, v⟩ = u ⟨α, v⟩ - ⟨α, [u, v]⟩` for every smooth vector field `v`. By (i) and (ii) the right-hand
side is `𝓛_u ⟨α, v⟩ - ⟨α, 𝓛_u v⟩`. -/
theorem exists_isLieDerivativeOneForm_and_iff (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (α : SmoothOneForm I S) :
    (∃ β : SmoothOneForm I S, IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ α x) fun x ↦ β x) ∧
      ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ α x) β ↔
        ∀ (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
          β x (v x) = mvfderiv I (fun y ↦ α y (v y)) x (u x) - α x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) := by
  have key : ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ α x) β ↔
      ∀ (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
        β x (v x) = mvfderiv I (fun y ↦ α y (v y)) x (u x) - α x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) := by
    refine fun β ↦ ⟨fun h v x ↦ ?_, fun h x F hF ↦ ?_⟩
    · obtain ⟨F, hF⟩ := exists_isLocalFlowAt u x
      obtain ⟨γ, hγ, hγv⟩ := FormDerivatives.exists_hasDerivAt_pullbackOneForm u α hF
      rw [← hγv v, HasDerivAt.unique (F := E →L[ℝ] ℝ) (h x F hF) hγ]
    · obtain ⟨γ, hγ, hγv⟩ := FormDerivatives.exists_hasDerivAt_pullbackOneForm u α hF
      have e : β x = γ := by
        ext w
        obtain ⟨v, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x w
        rw [h, hγv]
      rwa [e]
  refine ⟨?_, key⟩
  choose F hF using exists_isLocalFlowAt (I := I) u
  choose γ hγ hγv using fun x ↦ FormDerivatives.exists_hasDerivAt_pullbackOneForm u α (hF x)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) S := by simpa using ‹IsManifold I ∞ S›
  have : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨β, hβ⟩ := FormDerivatives.exists_smoothOneForm_eq γ fun v x ↦ by
    simp only [hγv]
    let B : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ := ⟨fun y ↦ VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) y,
      fun y ↦ ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (u.contMDiff y) (v.contMDiff y) (by simp)⟩
    exact (CovFromHessian.contMDiffAt_apply (FormDerivatives.contMDiffAt_apply α v x) (u.contMDiff x)).sub (FormDerivatives.contMDiffAt_apply α B x)
  exact ⟨β, (key _).2 fun v x ↦ by rw [hβ, hγv]⟩

/-- [kallenberg2021], Theorem A7.4 (iv): a smooth bilinear form `b` has a Lie derivative along a
smooth vector field `u`, which is again a smooth bilinear form, and the Lie derivative is the only
bilinear form `β` with `β(v, w) = u (b(v, w)) - b([u, v], w) - b(v, [u, w])` for all smooth vector
fields `v` and `w`. The right-hand side is the number `lieDerivativeBilinearForm u b v w x`; by (i)
and (ii) it is `𝓛_u (b(v, w)) - b(𝓛_u v, w) - b(v, 𝓛_u w)`. -/
theorem exists_isLieDerivativeBilinearForm_and_iff (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) :
    (∃ β : SmoothBilinearForm I S, IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) fun x ↦ β x) ∧
      ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) β ↔
        ∀ (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S), β x (v x) (w x) = lieDerivativeBilinearForm (fun y ↦ u y) (fun y ↦ b y) (fun y ↦ v y) (fun y ↦ w y) x := by
  have key : ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) β ↔
      ∀ (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
        β x (v x) (w x) = lieDerivativeBilinearForm (fun y ↦ u y) (fun y ↦ b y) (fun y ↦ v y) (fun y ↦ w y) x := by
    refine fun β ↦ ⟨fun h v w x ↦ ?_, fun h x F hF ↦ ?_⟩
    · obtain ⟨F, hF⟩ := exists_isLocalFlowAt u x
      obtain ⟨γ, hγ, hγv⟩ := FormDerivatives.exists_hasDerivAt_pullbackBilinearForm u b hF
      rw [← hγv v w, HasDerivAt.unique (F := E →L[ℝ] E →L[ℝ] ℝ) (h x F hF) hγ]
    · obtain ⟨γ, hγ, hγv⟩ := FormDerivatives.exists_hasDerivAt_pullbackBilinearForm u b hF
      have e : β x = γ := by
        ext a c
        obtain ⟨v, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x a
        obtain ⟨w, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x c
        rw [h, hγv]
      rwa [e]
  obtain ⟨β, hβ⟩ := exists_smoothBilinearForm_eq_lieDerivative u b
  exact ⟨⟨β, (key _).2 hβ⟩, key⟩

/-- Check of `IsLieDerivativeOneForm`: the Lie derivative commutes with the differential:
`𝓛_u (df) = d(u f)`. -/
theorem isLieDerivativeOneForm_mvfderiv (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (f : C^∞⟮I, S; ℝ⟯) :
    IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I (fun y ↦ mvfderiv I f y (u y)) x := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
  have h := ((exists_isLieDerivativeOneForm_and_iff u α).2 fun x ↦ mvfderiv I (fun y ↦ mvfderiv I f y (u y)) x).2 fun v x ↦ by
    simp only [hα]
    rw [(hasDerivAt_mpullback_mlieBracket_and_commutator u v x).2 f]
    ring
  simpa only [hα] using h

/-- [kallenberg2021], Corollary A7.5: `𝓛_{f u} b = f 𝓛_u b + df ⊗ b(u, ·) + b(·, u) ⊗ df`, an
equality of bilinear forms: if `β` is the Lie derivative of `b` along `u`, then the right-hand side,
with `β` for `𝓛_u b`, is the Lie derivative of `b` along `f u`, and it is the only one. The equality
is written at all pairs of tangent vectors `(v, w)`, where the last two terms are `df(v) b(u, w)`
and `b(v, u) df(w)`. For the numbers `lieDerivativeBilinearForm` this is
`Kallenberg.lieDerivativeBilinearForm_smul`. -/
theorem IsLieDerivativeBilinearForm_smul_iff (f : C^∞⟮I, S; ℝ⟯) (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S)
    {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) β)
    (β' : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsLieDerivativeBilinearForm (fun x ↦ f x • u x) (fun x ↦ b x) β' ↔
      ∀ (x : S) (v w : TangentSpace I x), β' x v w = f x * β x v w + mvfderiv I f x v * b x (u x) w + b x v (u x) * mvfderiv I f x w := by
  let fu : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ := ⟨fun x ↦ f x • u x, f.contMDiff.smul_section u.contMDiff⟩
  have h1 := ((exists_isLieDerivativeBilinearForm_and_iff u b).2 β).1 hβ
  refine ((exists_isLieDerivativeBilinearForm_and_iff fu b).2 β').trans ⟨fun h x a c ↦ ?_, fun h v w x ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x a
    obtain ⟨w, rfl⟩ := FrameCalculus.exists_contMDiffSection_eq (I := I) x c
    rw [h v w x, h1 v w x]
    exact lieDerivativeBilinearForm_smul f u v w b x
  · rw [h x, h1 v w x]
    exact (lieDerivativeBilinearForm_smul f u v w b x).symm

end Forms

end Kallenberg.Internal.StochasticGeometry
