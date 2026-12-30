/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Kallenberg.Internal.StochasticGeometry.GradientFlow
import Kallenberg.Internal.StochasticGeometry.HessianFromCov
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Auxiliary results: Local flows and the bracket as a derivative

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.VectorFieldsAndForms`. -/

@[expose] public section

open Filter Manifold
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Flows on a normed space -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a smooth map `Φ (t, y)` that is the flow of a field `U` near `(0, p)`, the field is
`U y = ∂_t Φ (0, y)` near `p`. -/
private lemma field_eq {Φ : ℝ × E → E} {U : E → E} {p : E}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ ∞ Φ z ∧ Φ (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ Φ (t, z.2)) (U (Φ z)) z.1) :
    U =ᶠ[𝓝 p] fun y ↦ fderiv ℝ Φ (0, y) (1, 0) := by
  have hc : ContinuousAt (fun y : E ↦ ((0 : ℝ), y)) p := by fun_prop
  filter_upwards [hc.eventually h] with y hy
  have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : E)) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
  have h2 := (hy.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := h2.unique hy.2.2
  rw [show Φ (0, y) = y from hy.2.1] at h3
  exact h3.symm

/-- A field that has a smooth flow near a point is smooth at this point. -/
theorem LocalFlows.contDiffAt_field {Φ : ℝ × E → E} {U : E → E} {p : E}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ ∞ Φ z ∧ Φ (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ Φ (t, z.2)) (U (Φ z)) z.1) :
    ContDiffAt ℝ ∞ U p := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ Φ) ((0 : ℝ), p) := h.self_of_nhds.1.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y : E ↦ fderiv ℝ Φ (0, y)) p :=
    ContDiffAt.comp p (g := fderiv ℝ Φ) (f := fun y : E ↦ ((0 : ℝ), y)) h1 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h2.clm_apply contDiffAt_const).congr_of_eventuallyEq (field_eq h)

/-- The coordinate lemma for the derivatives of a flow. If `Φ (t, y)` is a smooth flow of the field
`U` near `(0, p)`, let `A t` be the derivative of `Φ (t, ·)` at `p`. Then `A 0 = 1`, and `A` has at
`0` the derivative `DU(p)`. -/
theorem LocalFlows.hasDerivAt_fderiv {Φ : ℝ × E → E} {U : E → E} {p : E}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ ∞ Φ z ∧ Φ (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ Φ (t, z.2)) (U (Φ z)) z.1) :
    fderiv ℝ (fun y ↦ Φ (0, y)) p = ContinuousLinearMap.id ℝ E ∧
      HasDerivAt (fun t ↦ fderiv ℝ (fun y ↦ Φ (t, y)) p) (fderiv ℝ U p) 0 := by
  have hc : ContinuousAt (fun y : E ↦ ((0 : ℝ), y)) p := by fun_prop
  have hc' : ContinuousAt (fun t : ℝ ↦ (t, p)) 0 := by fun_prop
  refine ⟨?_, ?_⟩
  · have h1 : (fun y ↦ Φ (0, y)) =ᶠ[𝓝 p] id := by
      filter_upwards [hc.eventually h] with y hy using hy.2.1
    rw [h1.fderiv_eq, fderiv_id]
  · have h0 : ContDiffAt ℝ ∞ Φ ((0 : ℝ), p) := h.self_of_nhds.1
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ Φ) ((0 : ℝ), p) := h0.fderiv_right (by simp)
    have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ ↦ (t, p)) ((1 : ℝ), (0 : E)) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)
    have h4 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (t, p)) (fderiv ℝ (fderiv ℝ Φ) (0, p) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h3
    have h5 := h4.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ E))
    have h6 : (fun t ↦ fderiv ℝ (fun y ↦ Φ (t, y)) p) =ᶠ[𝓝 0] fun t ↦ (fderiv ℝ Φ (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      filter_upwards [hc'.eventually h] with t ht
      have h7 := (ht.1.differentiableAt (by simp)).hasFDerivAt
      exact (HasFDerivAt.comp p h7 (hasFDerivAt_prodMk_right t p)).fderiv
    refine (h5.congr_of_eventuallyEq h6).congr_deriv ?_
    rw [(field_eq h).fderiv_eq]
    have h8 : HasFDerivAt (fun y : E ↦ fderiv ℝ Φ (0, y)) ((fderiv ℝ (fderiv ℝ Φ) (0, p)).comp (ContinuousLinearMap.inr ℝ ℝ E)) p :=
      HasFDerivAt.comp p h2 (hasFDerivAt_prodMk_right (0 : ℝ) p)
    have h9 := h8.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) p)
    rw [h9.fderiv]
    ext w
    have hs := h0.isSymmSndFDerivAt (by simp)
    simpa using hs.eq (1, 0) (0, w)

/-- A field on a finite-dimensional space that is smooth near a point has a smooth flow near this
point. -/
theorem LocalFlows.exists_flow [FiniteDimensional ℝ E] {U : E → E} {p : E} (hU : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) :
    ∃ Φ : ℝ × E → E, ∀ᶠ z in 𝓝 ((0 : ℝ), p),
      ContDiffAt ℝ ∞ Φ z ∧ Φ (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ Φ (t, z.2)) (U (Φ z)) z.1 := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hU
  have hg : ∀ i, ∃ g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯, ∀ᶠ y in 𝓝 p, g y = e (U y) i := fun i ↦ by
    refine exists_contMDiffMap_eventuallyEq 𝓘(ℝ, E) hNo (fun y hy ↦ ContMDiffAt.contMDiffWithinAt ?_) hpN
    exact ((contDiffAt_pi.1 (e.contDiff.contDiffAt.comp y (hN y hy))) i).contMDiffAt
  choose g hg using hg
  let W : (Fin (Module.finrank ℝ E) → ℝ) → Fin (Module.finrank ℝ E) → ℝ := fun z i ↦ g i (e.symm z)
  have hW : ContDiff ℝ ∞ W := contDiff_pi.2 fun i ↦ (g i).contMDiff.contDiff.comp e.symm.contDiff
  have hWU : ∀ᶠ y in 𝓝 p, W (e y) = e (U y) := by
    filter_upwards [eventually_all.2 hg] with y hy
    funext i
    change g i (e.symm (e y)) = _
    rw [e.symm_apply_apply, hy i]
  obtain ⟨F, hF⟩ := GradientFlow.flow W hW (e p)
  have hc : ContinuousAt (fun z : ℝ × E ↦ (z.1, e z.2)) ((0 : ℝ), p) := by fun_prop
  have hF' : ∀ᶠ z : ℝ × E in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ ∞ F (z.1, e z.2) ∧ F (0, e z.2) = e z.2 ∧
      HasDerivAt (fun t ↦ F (t, e z.2)) (W (F (z.1, e z.2))) z.1 := hc.eventually hF
  have hΦ : ContinuousAt (fun z : ℝ × E ↦ e.symm (F (z.1, e z.2))) ((0 : ℝ), p) :=
    e.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := F) hF.self_of_nhds.1.continuousAt hc)
  have hΦ0 : e.symm (F (0, e p)) = p := by
    rw [show F (0, e p) = e p from hF.self_of_nhds.2.1, e.symm_apply_apply]
  refine ⟨fun z ↦ e.symm (F (z.1, e z.2)), ?_⟩
  filter_upwards [hF', hΦ.eventually (p := fun y ↦ W (e y) = e (U y)) (by simpa only [hΦ0] using hWU)] with z hz hz'
  refine ⟨?_, ?_, ?_⟩
  · exact e.symm.contDiff.contDiffAt.comp z (ContDiffAt.comp z (g := F) hz.1
      (contDiffAt_fst.prodMk (e.contDiff.contDiffAt.comp z contDiffAt_snd)))
  · rw [hz.2.1, e.symm_apply_apply]
  · refine (e.symm.hasFDerivAt.comp_hasDerivAt z.1 hz.2.2).congr_deriv ?_
    rw [e.apply_symm_apply] at hz'
    change e.symm (W (F (z.1, e z.2))) = _
    rw [hz', e.symm_apply_apply]

/-- If a family `A t` of continuous linear maps has `A 0 = 1` and the derivative `A'` at `0`, then
`A t` is invertible for small `t`, and the inverses have the derivative `-A'` at `0`. -/
theorem LocalFlows.hasDerivAt_inverse [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} (h0 : A 0 = ContinuousLinearMap.id ℝ E)
    (h : HasDerivAt A A' 0) : (∀ᶠ t in 𝓝 0, (A t).IsInvertible) ∧ HasDerivAt (fun t ↦ (A t).inverse) (-A') 0 := by
  have hinv : (A 0).IsInvertible := by
    rw [h0]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  refine ⟨h.continuousAt.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hinv), ?_⟩
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
  rw [show ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = A 0 from h0.symm] at h1
  have h2 := h1.comp_hasDerivAt (0 : ℝ) h
  have h3 : (fun t ↦ (A t).inverse) = Ring.inverse ∘ A := by
    funext t
    exact (congrFun ContinuousLinearMap.ringInverse_eq_inverse (A t)).symm
  rw [h3]
  refine h2.congr_deriv ?_
  ext w
  simp

private lemma hasDerivAt_of_hasMFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {t : ℝ} {f' : ℝ →L[ℝ] G}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, G) f t f') : HasDerivAt f (f' 1) t := by
  have h' : HasFDerivAt f f' t := h.hasFDerivAt
  exact h'.hasDerivAt

private lemma inverse_comp₃{M A : E →L[ℝ] E} (hM : M.IsInvertible) (hA : A.IsInvertible) (L : E →L[ℝ] E) (w : E) :
    (M.comp (A.comp L)).inverse w = L.inverse (A.inverse (M.inverse w)) := by
  rw [hM.inverse_comp_of_left, hA.inverse_comp_of_left]
  rfl

end NormedSpace

/-! ### Flows on a manifold, read in a chart -/

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

private lemma pullbackOneForm_congr (α : ∀ y : S, TangentSpace I y →L[ℝ] ℝ) {a b : S} (hab : a = b) {A B : E →L[ℝ] E} (hAB : A = B) (w : E) :
    (α a : E →L[ℝ] ℝ) (A w) = (α b : E →L[ℝ] ℝ) (B w) := by
  subst hab hAB
  rfl

private lemma pullbackBilinearForm_congr (β : ∀ y : S, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) {a b : S} (hab : a = b) {A B : E →L[ℝ] E}
    (hAB : A = B) (w w' : E) : (β a : E →L[ℝ] E →L[ℝ] ℝ) (A w) (A w') = (β b : E →L[ℝ] E →L[ℝ] ℝ) (B w) (B w') := by
  subst hab hAB
  rfl

private lemma field_congr (v : ∀ y : S, TangentSpace I y) {a b : S} (hab : a = b) {A B : E →L[ℝ] E} (hAB : A = B) :
    A.inverse (v a : E) = B.inverse (v b : E) := by
  subst hab hAB
  rfl

variable [IsManifold I ∞ S]

private lemma contMDiffAt_symm {x : S} {y : E} (hy : y ∈ interior (extChartAt I x).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1 hy)

private lemma isInvertible_symm {x : S} {y : E} (hy : y ∈ interior (extChartAt I x).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).IsInvertible := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (interior_subset hy)
  rwa [mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hy) (extChartAt_target_subset_range x))] at h

/-- A vector field read in the chart at `x`: the image of `V s` by the derivative of the chart is
the pull-back of `V` by the inverse chart. -/
theorem LocalFlows.mfderiv_extChartAt_eq_mpullback (V : ∀ y : S, TangentSpace I y) {x s : S} (hs : s ∈ (extChartAt I x).source)
    (hs' : extChartAt I x s ∈ interior (extChartAt I x).target) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) s (V s) : E) = VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x s) := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ interior (extChartAt I x).target, (extChartAt I x).symm y = s := ⟨_, hs', (extChartAt I x).left_inv hs⟩
  rw [(extChartAt I x).right_inv (interior_subset hy)]
  have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (interior_subset hy)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hy) (extChartAt_target_subset_range x))] at h1
  have h2 : mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V y) = V ((extChartAt I x).symm y) :=
    ((isInvertible_symm hy).inverse_apply_eq.1 rfl).symm
  rw [← h2]
  exact DFunLike.congr_fun h1 (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V y)

/-- A vector field that is smooth at a point of a chart is smooth in this chart. -/
theorem LocalFlows.contDiffAt_mpullback [CompleteSpace E] {V : ∀ y : S, TangentSpace I y} {x : S} {y : E} (hy : y ∈ interior (extChartAt I x).target)
    (hV : ContMDiffAt I I.tangent ∞ (fun z ↦ (⟨z, V z⟩ : TangentBundle I S)) ((extChartAt I x).symm y)) :
    ContDiffAt ℝ ∞ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V z : E)) y := by
  have : IsManifold I (∞ + 1) S := by simpa using ‹IsManifold I ∞ S›
  have h := ContMDiffAt.mpullback_vectorField_preimage (m := ∞) hV (contMDiffAt_symm hy) (isInvertible_symm hy) (by simp)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.1 h

variable [BoundarylessManifold I S]

omit [IsManifold I ∞ S] in
/-- On a manifold without boundary, the image of a point is in the interior of the target of the
chart at this point. -/
theorem LocalFlows.mem_interior_target (x : S) : extChartAt I x x ∈ interior (extChartAt I x).target :=
  (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint

omit [IsManifold I ∞ S] in
private lemma eventually_chart {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) :
    ∀ᶠ p : ℝ × S in 𝓝 (0, x), p.2 ∈ (extChartAt I x).source ∧ F p.1 p.2 ∈ (extChartAt I x).source ∧
      extChartAt I x (F p.1 p.2) ∈ interior (extChartAt I x).target := by
  have h0 := hF.self_of_nhds
  have hc : ContinuousAt (fun q : ℝ × S ↦ F q.1 q.2) (0, x) := h0.1.continuousAt
  have hx : F 0 x = x := h0.2.1
  have h1 : ∀ᶠ s in 𝓝 (F 0 x), s ∈ (extChartAt I x).source ∧ extChartAt I x s ∈ interior (extChartAt I x).target := by
    rw [hx]
    exact (show ∀ᶠ s in 𝓝 x, s ∈ (extChartAt I x).source from extChartAt_source_mem_nhds x).and
      ((continuousAt_extChartAt x).eventually (isOpen_interior.mem_nhds (LocalFlows.mem_interior_target x)))
  exact (continuousAt_snd.eventually (show ∀ᶠ s in 𝓝 x, s ∈ (extChartAt I x).source from extChartAt_source_mem_nhds x)).and (hc.eventually h1)

/-- A flow of a vector field, read in the chart at `x`, is a flow of the field read in this chart.
-/
theorem LocalFlows.chart_flow {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), extChartAt I x x),
      ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ extChartAt I x (F q.1 ((extChartAt I x).symm q.2))) z ∧
        extChartAt I x (F 0 ((extChartAt I x).symm z.2)) = z.2 ∧
          HasDerivAt (fun t ↦ extChartAt I x (F t ((extChartAt I x).symm z.2)))
            (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm u (extChartAt I x (F z.1 ((extChartAt I x).symm z.2)))) z.1 := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hc : Tendsto (fun z : ℝ × E ↦ (z.1, (extChartAt I x).symm z.2)) (𝓝 ((0 : ℝ), extChartAt I x x)) (𝓝 ((0 : ℝ), x)) := by
    have h : ContinuousAt (fun z : ℝ × E ↦ (z.1, (extChartAt I x).symm z.2)) ((0 : ℝ), extChartAt I x x) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := (extChartAt I x).symm) (continuousAt_extChartAt_symm x) continuousAt_snd)
    simpa only [ContinuousAt, extChartAt_to_inv] using h
  have hT : ∀ᶠ z : ℝ × E in 𝓝 ((0 : ℝ), extChartAt I x x), z.2 ∈ interior (extChartAt I x).target :=
    continuousAt_snd.eventually (isOpen_interior.mem_nhds (LocalFlows.mem_interior_target x))
  filter_upwards [hc.eventually hF, hc.eventually (eventually_chart hF), hT] with z hz hz' hzT
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : ℝ × E ↦ (q.1, (extChartAt I x).symm q.2)) z :=
      contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp z (contMDiffAt_symm hzT) contDiffAt_snd.contMDiffAt)
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) (F z.1 ((extChartAt I x).symm z.2)) :=
      contMDiffAt_extChartAt' (by simpa using hz'.2.1)
    exact (ContMDiffAt.comp z (g := extChartAt I x) h2 (ContMDiffAt.comp z hz.1 h1)).contDiffAt
  · rw [hz.2.1]
    exact (extChartAt I x).right_inv (interior_subset hzT)
  · have h1 := (mdifferentiableAt_extChartAt (I := I) (x := x) (y := F z.1 ((extChartAt I x).symm z.2)) (by simpa using hz'.2.1)).hasMFDerivAt
    refine (hasDerivAt_of_hasMFDerivAt (G := E) (HasMFDerivAt.comp z.1 h1 hz.2.2)).congr_deriv ?_
    refine Eq.trans ?_ (LocalFlows.mfderiv_extChartAt_eq_mpullback u hz'.2.1 hz'.2.2)
    change mfderiv I 𝓘(ℝ, E) (extChartAt I x) _ ((1 : ℝ) • u _) = _
    rw [one_smul]

/-- The curve `F t x`, read in the chart at `x`, has at `t = 0` the derivative `U`, the value at `x`
of the field read in this chart. -/
theorem LocalFlows.hasDerivAt_chart {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) :
    HasDerivAt (fun t ↦ extChartAt I x (F t x)) (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm u (extChartAt I x x)) 0 := by
  have hx : F 0 x = x := hF.self_of_nhds.2.1
  let U : E → E := fun y ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm u y
  have h : HasDerivAt (fun t ↦ extChartAt I x (F t ((extChartAt I x).symm (extChartAt I x x))))
      (U (extChartAt I x (F 0 ((extChartAt I x).symm (extChartAt I x x))))) 0 := (LocalFlows.chart_flow hF).self_of_nhds.2.2
  rw [extChartAt_to_inv, hx] at h
  exact h

/-- The derivative at `x` of a flow `F t`, for small `t`, in the chart at `x`. With `q t` the point
`F t x` and `A t` the derivative of `F t`, both read in the chart, and `L` the derivative of the
chart at `x`: the pull-back by `F t` of a one-form, of a bilinear form and of a vector field is
computed from `A t` and from the form, or the field, read in the chart at the point `q t`. -/
theorem LocalFlows.eventually_pullback_eq {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ (α : ∀ y : S, TangentSpace I y →L[ℝ] ℝ) (w : TangentSpace I x), pullbackOneForm I I (F t) α x w =
        pullbackOneForm 𝓘(ℝ, E) I (extChartAt I x).symm α (extChartAt I x (F t x))
          (fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) (extChartAt I x x) (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x w))) ∧
      (∀ (b : ∀ y : S, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (w w' : TangentSpace I x), pullbackBilinearForm I I (F t) b x w w' =
        pullbackBilinearForm 𝓘(ℝ, E) I (extChartAt I x).symm b (extChartAt I x (F t x))
          (fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) (extChartAt I x x) (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x w))
          (fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) (extChartAt I x x) (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x w'))) ∧
      ((fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) (extChartAt I x x)).IsInvertible →
        ∀ v : ∀ y : S, TangentSpace I y, VectorField.mpullback I I (F t) v x =
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x).inverse
            ((fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) (extChartAt I x x)).inverse
              (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm v (extChartAt I x (F t x))))) := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hc : ContinuousAt (fun t : ℝ ↦ (t, x)) 0 := by fun_prop
  have hc' : ContinuousAt (fun t : ℝ ↦ (t, extChartAt I x x)) 0 := by fun_prop
  filter_upwards [hc.eventually (eventually_chart hF).eventually_nhds, hc'.eventually (LocalFlows.chart_flow hF)] with t ht ht'
  have hq := ht.self_of_nhds
  let Φ : E → E := fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))
  have hΦx : Φ (extChartAt I x x) = extChartAt I x (F t x) := by
    change extChartAt I x (F t ((extChartAt I x).symm (extChartAt I x x))) = _
    rw [extChartAt_to_inv]
  have hcy : ContinuousAt (fun y : S ↦ (t, y)) x := by fun_prop
  have hev : F t =ᶠ[𝓝 x] fun y ↦ (extChartAt I x).symm (Φ (extChartAt I x y)) := by
    filter_upwards [hcy.eventually ht] with y hy
    change F t y = (extChartAt I x).symm (extChartAt I x (F t ((extChartAt I x).symm (extChartAt I x y))))
    rw [(extChartAt I x).left_inv hy.1, (extChartAt I x).left_inv hy.2.1]
  have h1 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x) x (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) :=
    (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (extChartAt I x x)) (extChartAt I x x) := by
    have h3 : DifferentiableAt ℝ (fun q : ℝ × E ↦ extChartAt I x (F q.1 ((extChartAt I x).symm q.2))) (t, extChartAt I x x) :=
      ht'.1.differentiableAt (by simp)
    exact (DifferentiableAt.comp (extChartAt I x x) h3 ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
  have hT : Φ (extChartAt I x x) ∈ interior (extChartAt I x).target := by
    rw [hΦx]
    exact hq.2.2
  have h4 : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm (Φ (extChartAt I x x)) (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (Φ (extChartAt I x x))) :=
    ((contMDiffAt_symm hT).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := (HasMFDerivAt.comp x h4 (HasMFDerivAt.comp x h2.hasMFDerivAt h1)).mfderiv
  have h6 := hev.mfderiv_eq (I := I) (I' := I)
  have hD : (mfderiv I I (F t) x : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (Φ (extChartAt I x x)) : E →L[ℝ] E).comp
        ((fderiv ℝ Φ (extChartAt I x x)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x : E →L[ℝ] E)) := h6.trans h5
  have hval : F t x = (extChartAt I x).symm (Φ (extChartAt I x x)) := hev.self_of_nhds
  rw [← hΦx]
  refine ⟨fun α w ↦ ?_, fun b w w' ↦ ?_, fun hA v ↦ ?_⟩
  · exact pullbackOneForm_congr α hval hD w
  · exact pullbackBilinearForm_congr b hval hD w w'
  · refine (field_congr v hval hD).trans ?_
    have hM : (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (Φ (extChartAt I x x)) : E →L[ℝ] E).IsInvertible := isInvertible_symm hT
    exact inverse_comp₃ (E := E) hM hA (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) _

end Charts

/-! ### The targets -/

section Targets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Check of `IsLocalFlowAt`: a smooth vector field on a manifold without boundary has a flow near
every point. So the conditions of `IsLieDerivativeOneForm` and `IsLieDerivativeBilinearForm`, on all
flows of the field, are not empty. -/
theorem exists_isLocalFlowAt [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    ∃ F : ℝ → S → S, IsLocalFlowAt (fun y ↦ u y) x F := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hTn := isOpen_interior.mem_nhds (LocalFlows.mem_interior_target (I := I) x)
  let U : E → E := fun y ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (fun y ↦ u y) y
  have hU : ∀ᶠ y in 𝓝 (extChartAt I x x), ContDiffAt ℝ ∞ U y := by
    filter_upwards [hTn] with y hy
    exact LocalFlows.contDiffAt_mpullback hy (u.contMDiff _)
  obtain ⟨Φ, hΦ⟩ := LocalFlows.exists_flow hU
  have hc : ContinuousAt (fun q : ℝ × S ↦ (q.1, extChartAt I x q.2)) ((0 : ℝ), x) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := extChartAt I x) (continuousAt_extChartAt x) continuousAt_snd)
  have hΦT : ∀ᶠ z in 𝓝 ((0 : ℝ), extChartAt I x x), Φ z ∈ interior (extChartAt I x).target := by
    refine hΦ.self_of_nhds.1.continuousAt.eventually ?_
    rw [show Φ (0, extChartAt I x x) = extChartAt I x x from hΦ.self_of_nhds.2.1]
    exact hTn
  refine ⟨fun t y ↦ (extChartAt I x).symm (Φ (t, extChartAt I x y)), ?_⟩
  filter_upwards [hc.eventually hΦ, hc.eventually hΦT,
    continuousAt_snd.eventually (show ∀ᶠ s in 𝓝 x, s ∈ (extChartAt I x).source from extChartAt_source_mem_nhds x)] with q hq hqT hqs
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun p : ℝ × S ↦ (p.1, extChartAt I x p.2)) q :=
      contMDiffAt_fst.prodMk_space (ContMDiffAt.comp q (contMDiffAt_extChartAt' (by simpa using hqs)) contMDiffAt_snd)
    exact ContMDiffAt.comp q (contMDiffAt_symm hqT) (ContMDiffAt.comp q hq.1.contMDiffAt h1)
  · rw [hq.2.1]
    exact (extChartAt I x).left_inv hqs
  · have h1 := ((contMDiffAt_symm (I := I) hqT).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := HasMFDerivAt.comp q.1 h1 hq.2.2.hasFDerivAt.hasMFDerivAt
    refine HasMFDerivAt.congr_mfderiv h2 ?_
    ext
    change mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm _ ((1 : ℝ) • U (Φ (q.1, extChartAt I x q.2))) = (1 : ℝ) • u _
    rw [one_smul, one_smul]
    exact ((isInvertible_symm hqT).inverse_apply_eq.1 rfl).symm

/-- Check of `IsLocalFlowAt`: on a normed space, the translations `y ↦ y + t c` are the flow of the
constant field `c`. -/
theorem isLocalFlowAt_add_smul (c x : E) : IsLocalFlowAt (I := 𝓘(ℝ, E)) (fun _ : E ↦ c) x fun t y ↦ y + t • c := by
  refine .of_forall fun p ↦ ⟨?_, by simp, ?_⟩
  · exact contMDiffAt_snd.add (contMDiffAt_fst.smul contMDiffAt_const)
  · have h : HasDerivAt (fun t : ℝ ↦ p.2 + t • c) ((1 : ℝ) • c) p.1 := ((hasDerivAt_id p.1).smul_const c).const_add p.2
    rw [one_smul] at h
    exact h.hasFDerivAt.hasMFDerivAt

/-- [kallenberg2021], Theorem A7.4 (i): the Lie derivative of a function `f` along `u` is
`𝓛_u f = u f`: if `F` is a flow of `u` near `x`, then `f (F t x)` has the derivative `df(u)` at
`t = 0`. -/
theorem IsLocalFlowAt_hasDerivAt_comp {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) {f : S → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    HasDerivAt (fun t ↦ f (F t x)) (mvfderiv I f x (u x)) 0 := by
  have h0 := hF.self_of_nhds
  have hx : F 0 x = x := h0.2.1
  have key : ∀ s, s = x → MDifferentiableAt I 𝓘(ℝ, ℝ) f s ∧ mvfderiv I f s (u s) = mvfderiv I f x (u x) := by
    rintro _ rfl
    exact ⟨hf, rfl⟩
  obtain ⟨h1, h2⟩ := key _ hx
  rw [← h2]
  refine (hasDerivAt_of_hasMFDerivAt (G := ℝ) (HasMFDerivAt.comp (0 : ℝ) h1.hasMFDerivAt h0.2.2)).congr_deriv ?_
  change mvfderiv I f (F 0 x) ((1 : ℝ) • u (F 0 x)) = _
  rw [one_smul]

/-- [kallenberg2021], Theorem A7.4 (ii): the Lie derivative of a vector field `v` along `u` is the
bracket `𝓛_u v = [u, v]`, and this is the commutator `u v - v u`. The first part says that `[u, v]`
at `x` is the derivative at `t = 0` of the pull-back of `v` by a flow `F t` of `u`, that is, of the
vectors `(d(F t))⁻¹ v(F t x)` at `x`. The second part is `[u, v] f = u (v f) - v (u f)` for every
smooth function `f`. -/
theorem hasDerivAt_mpullback_mlieBracket_and_commutator [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] (u v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    (∀ F : ℝ → S → S, IsLocalFlowAt (fun y ↦ u y) x F →
      HasDerivAt (fun t ↦ VectorField.mpullback I I (F t) (fun y ↦ v y) x) (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) 0) ∧
      ∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) =
        mvfderiv I (fun y ↦ mvfderiv I f y (v y)) x (u x) - mvfderiv I (fun y ↦ mvfderiv I f y (u y)) x (v x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  have hu : ∀ y, MDifferentiableAt I I.tangent (fun p ↦ (⟨p, u p⟩ : TangentBundle I S)) y := fun y ↦ (u.contMDiff y).mdifferentiableAt (by simp)
  have hv : ∀ y, MDifferentiableAt I I.tangent (fun p ↦ (⟨p, v p⟩ : TangentBundle I S)) y := fun y ↦ (v.contMDiff y).mdifferentiableAt (by simp)
  refine ⟨fun F hF ↦ ?_, fun f ↦ (HessianFromCov.commutator f (hu x) (hv x)).symm⟩
  have hT := LocalFlows.mem_interior_target (I := I) x
  let U : E → E := fun y ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (fun y ↦ u y) y
  let V : E → E := fun y ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (fun y ↦ v y) y
  let p : E := extChartAt I x x
  let A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun y ↦ extChartAt I x (F t ((extChartAt I x).symm y))) p
  let q : ℝ → E := fun t ↦ extChartAt I x (F t x)
  let L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) x
  have hflow := LocalFlows.chart_flow hF
  have hx : F 0 x = x := hF.self_of_nhds.2.1
  have hq0 : q 0 = p := congrArg (extChartAt I x) hx
  have hq : HasDerivAt q (U p) 0 := LocalFlows.hasDerivAt_chart hF
  obtain ⟨hA0, hA⟩ : A 0 = ContinuousLinearMap.id ℝ E ∧ HasDerivAt A (fderiv ℝ U p) 0 :=
    LocalFlows.hasDerivAt_fderiv (Φ := fun q : ℝ × E ↦ extChartAt I x (F q.1 ((extChartAt I x).symm q.2))) hflow
  obtain ⟨hinv, hA'⟩ := LocalFlows.hasDerivAt_inverse hA0 hA
  have hV : HasFDerivAt V (fderiv ℝ V p) (q 0) := by
    rw [hq0]
    exact ((LocalFlows.contDiffAt_mpullback hT (v.contMDiff _)).differentiableAt (by simp)).hasFDerivAt
  have hd := hA'.clm_apply (hV.comp_hasDerivAt (0 : ℝ) hq)
  have hd' : HasDerivAt (fun t ↦ L.inverse ((A t).inverse (V (q t)))) (L.inverse (VectorField.lieBracket ℝ U V p)) 0 := by
    refine (L.inverse.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv (congrArg L.inverse ?_)
    simp only [Function.comp_apply, hq0, hA0, ContinuousLinearMap.inverse_id, VectorField.lieBracket, neg_apply, ContinuousLinearMap.id_apply]
    abel
  have hbr : L (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) = VectorField.lieBracket ℝ U V p := by
    refine (LocalFlows.mfderiv_extChartAt_eq_mpullback (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y)) (mem_extChartAt_source x) hT).trans ?_
    rw [VectorField.mpullback_mlieBracket (hu _) (hv _) (contMDiffAt_symm hT) (by simp), ← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact congrFun VectorField.lieBracketWithin_univ p
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)
  have hval : L.inverse (VectorField.lieBracket ℝ U V p) = VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x :=
    hL.inverse_apply_eq.2 hbr.symm
  rw [hval] at hd'
  refine HasDerivAt.congr_of_eventuallyEq (F := E) hd' ?_
  filter_upwards [LocalFlows.eventually_pullback_eq hF, hinv] with t ht ht'
  exact ht.2.2 ht' _

end Targets

end Kallenberg.Internal.StochasticGeometry
