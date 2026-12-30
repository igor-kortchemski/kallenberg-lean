/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.PathSubstitution
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Auxiliary results: Smooth endpoint map at rest

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The compact interval of times on which the paths are defined. -/
local notation3 "𝕋" => Set.Icc (-2 : ℝ) 2

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Integration of continuous paths from time zero -/

section Paths

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private noncomputable def clampTime (t : ℝ) : 𝕋 := Set.projIcc (-2 : ℝ) 2 (by norm_num) t

private theorem continuous_clampTime : Continuous clampTime := continuous_projIcc (h := by norm_num)

private theorem clampTime_of_mem {t : ℝ} (ht : t ∈ 𝕋) : clampTime t = ⟨t, ht⟩ :=
  Set.projIcc_of_mem _ ht

private noncomputable def primitive (h : C(𝕋, A)) (t : ℝ) : A := ∫ s in (0 : ℝ)..t, h (clampTime s)

omit [NormedSpace ℝ A] in
private theorem continuous_clamped(h : C(𝕋, A)) : Continuous fun s : ℝ ↦ h (clampTime s) :=
  h.continuous.comp continuous_clampTime

private theorem primitive_zero (h : C(𝕋, A)) : primitive h 0 = 0 := intervalIntegral.integral_same

private theorem norm_primitive_le (h : C(𝕋, A)) {t : ℝ} (ht : t ∈ 𝕋) : ‖primitive h t‖ ≤ 2 * ‖h‖ := by
  have h1 : ‖primitive h t‖ ≤ ‖h‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ h.norm_coe_le_norm _
  have h2 : |t - 0| ≤ 2 := by
    rw [sub_zero, abs_le]
    exact ht
  nlinarith [norm_nonneg h]

private theorem primitive_add (h k : C(𝕋, A)) (t : ℝ) : primitive (h + k) t = primitive h t + primitive k t :=
  intervalIntegral.integral_add ((continuous_clamped h).intervalIntegrable _ _)
    ((continuous_clamped k).intervalIntegrable _ _)

private theorem primitive_smul (c : ℝ) (h : C(𝕋, A)) (t : ℝ) : primitive (c • h) t = c • primitive h t :=
  intervalIntegral.integral_smul c _

variable [CompleteSpace A]

private theorem hasDerivAt_primitive (h : C(𝕋, A)) (t : ℝ) : HasDerivAt (primitive h) (h (clampTime t)) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_clamped h).intervalIntegrable _ _)
    (continuous_clamped h).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_clamped h).continuousAt

private theorem continuous_primitive (h : C(𝕋, A)) : Continuous (primitive h) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_primitive h t).continuousAt

/-- The operator `J` of integration from time zero. -/
private noncomputable def primPath (h : C(𝕋, A)) : C(𝕋, A) :=
  ⟨fun t ↦ primitive h t, (continuous_primitive h).comp continuous_subtype_val⟩

private theorem norm_primPath_le (h : C(𝕋, A)) : ‖primPath h‖ ≤ 2 * ‖h‖ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ norm_primitive_le h t.2

private theorem primPath_add (h k : C(𝕋, A)) : primPath (h + k) = primPath h + primPath k :=
  ContinuousMap.ext fun t ↦ primitive_add h k t

private theorem primPath_smul (c : ℝ) (h : C(𝕋, A)) : primPath (c • h) = c • primPath h :=
  ContinuousMap.ext fun t ↦ primitive_smul c h t

/-- The increment of the pair (position, velocity) with initial velocity `v` and acceleration `h`.
-/
private noncomputable def motion (x : A × C(𝕋, A)) (t : ℝ) : A × A :=
  (t • x.1 + primitive (primPath x.2) t, x.1 + primitive x.2 t)

private theorem continuous_motion (x : A × C(𝕋, A)) : Continuous (motion x) :=
  ((continuous_id.smul continuous_const).add (continuous_primitive _)).prodMk
    (continuous_const.add (continuous_primitive _))

private noncomputable def motionLinear : (A × C(𝕋, A)) →ₗ[ℝ] C(𝕋, A × A) where
  toFun x := ⟨fun t ↦ motion x t, (continuous_motion x).comp continuous_subtype_val⟩
  map_add' x y := by
    ext t : 1
    simp only [motion, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.fst_add, Prod.snd_add, primPath_add,
      primitive_add, Prod.mk_add_mk, smul_add]
    congr 1 <;> abel
  map_smul' c x := by
    ext t : 1
    simp only [motion, ContinuousMap.coe_mk, ContinuousMap.smul_apply, Prod.smul_fst, Prod.smul_snd, primPath_smul,
      primitive_smul, Prod.smul_mk, smul_add, RingHom.id_apply, smul_comm c]

private theorem motionLinear_bound (x : A × C(𝕋, A)) : ‖motionLinear x‖ ≤ 6 * ‖x‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  have h1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  have h3 := norm_primitive_le x.2 t.2
  have h4 := norm_primitive_le (primPath x.2) t.2
  have h5 := norm_primPath_le x.2
  have h6 : ‖(t : ℝ) • x.1‖ ≤ 2 * ‖x.1‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 t.2) (norm_nonneg _)
  change ‖motion x t‖ ≤ _
  refine max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
  · linarith
  · linarith [norm_nonneg x]

private noncomputable def motionCLM : (A × C(𝕋, A)) →L[ℝ] C(𝕋, A × A) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := A × C(𝕋, A)) (F := C(𝕋, A × A)) (σ := RingHom.id ℝ)
    motionLinear 6 motionLinear_bound

private theorem motionCLM_apply (x : A × C(𝕋, A)) (t : 𝕋) : motionCLM x t = motion x t := rfl

private theorem motion_zero_time (x : A × C(𝕋, A)) : motion x 0 = (0, x.1) := by
  simp [motion, primitive_zero]

private theorem hasDerivAt_motion (x : A × C(𝕋, A)) {t : ℝ} (ht : t ∈ 𝕋) :
    HasDerivAt (motion x) ((motion x t).2, x.2 ⟨t, ht⟩) t := by
  have h1 := ((hasDerivAt_id t).smul_const x.1).add (hasDerivAt_primitive (primPath x.2) t)
  have h2 := (hasDerivAt_primitive x.2 t).const_add x.1
  rw [clampTime_of_mem ht] at h1 h2
  rw [one_smul] at h1
  exact h1.prodMk h2

end Paths

/-! ### Solutions near an equilibrium -/

section Flow

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
/-- The derivative of a substitution operator at a constant path vanishes if the derivative of the
function vanishes at the constant. -/
private theorem hasFDerivAt_substitution_const {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {N : B → A}
    (hN : ContDiff ℝ ∞ N) {b : B} (hb : HasFDerivAt N (0 : B →L[ℝ] A) b) :
    HasFDerivAt (fun u : C(𝕋, B) ↦ (⟨fun t ↦ N (u t), hN.continuous.comp u.continuous⟩ : C(𝕋, A)))
      (0 : C(𝕋, B) →L[ℝ] C(𝕋, A)) (ContinuousMap.const 𝕋 b) := by
  have h1 := ((PathSubstitution.smooth hN).differentiable (by simp) (ContinuousMap.const 𝕋 b)).hasFDerivAt
  convert h1 using 1
  ext u t
  have h2 := (ContinuousMap.evalCLM ℝ t : C(𝕋, A) →L[ℝ] A).hasFDerivAt.comp _ h1
  have h3 : HasFDerivAt (fun u : C(𝕋, B) ↦ N (u t)) ((0 : B →L[ℝ] A) ∘L (ContinuousMap.evalCLM ℝ t : C(𝕋, B) →L[ℝ] B))
      (ContinuousMap.const 𝕋 b) :=
    HasFDerivAt.comp (g := N) (ContinuousMap.const 𝕋 b) hb (ContinuousMap.evalCLM ℝ t : C(𝕋, B) →L[ℝ] B).hasFDerivAt
  exact congrArg (fun T : C(𝕋, B) →L[ℝ] A ↦ T u) (h3.unique h2)

/-- For the second order equation `y'' = N (y, y')` with `N` smooth, `N (p, 0) = 0` and zero
derivative of `N` at `(p, 0)`, the solutions that start at `p` with small velocity exist on
`(-2, 2)`, and their position at time `1` is a smooth function of the velocity, with derivative the
identity at `0`. -/
private theorem exists_flow {N : A × A → A} (hN : ContDiff ℝ ∞ N) {p : A} (h0 : N (p, 0) = 0)
    (h0' : HasFDerivAt N (0 : A × A →L[ℝ] A) (p, 0)) {O : Set A} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ (U : Set A) (w : A → ℝ → A × A), IsOpen U ∧ 0 ∈ U ∧
      (∀ v ∈ U, w v 0 = (p, v) ∧ ∀ t ∈ Set.Ioo (-2 : ℝ) 2, (w v t).1 ∈ O ∧
        HasDerivAt (w v) ((w v t).2, N (w v t)) t) ∧
      (∀ t, w 0 t = (p, 0)) ∧ ContDiffOn ℝ ∞ (fun v ↦ (w v 1).1) U ∧
      HasFDerivAt (fun v ↦ (w v 1).1) (ContinuousLinearMap.id ℝ A) 0 := by
  let P := A × C(𝕋, A)
  let c : C(𝕋, A × A) := ContinuousMap.const 𝕋 (p, 0)
  let T : C(𝕋, A × A) → C(𝕋, A) := fun u ↦ ⟨fun t ↦ N (u t), hN.continuous.comp u.continuous⟩
  let F : P → P := fun x ↦ (x.1, x.2 - T (c + motionCLM x))
  have hT : ContDiff ℝ ∞ T := PathSubstitution.smooth hN
  have hF : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (contDiff_snd.sub (hT.comp (contDiff_const.add
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := C(𝕋, A × A)) motionCLM))))
  have hF0 : F 0 = 0 := by
    refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change (0 : A) - N ((p, 0) + motionCLM (0 : P) t) = 0
    rw [map_zero, ContinuousMap.zero_apply, add_zero, h0, sub_zero]
  have hF0' : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) 0 := by
    have h1 : HasFDerivAt (fun x : P ↦ c + motionCLM x) (motionCLM : P →L[ℝ] C(𝕋, A × A)) 0 :=
      motionCLM.hasFDerivAt.const_add c
    have h2 : HasFDerivAt T (0 : C(𝕋, A × A) →L[ℝ] C(𝕋, A)) (c + motionCLM (0 : P)) := by
      rw [map_zero, add_zero]
      exact hasFDerivAt_substitution_const hN h0'
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : P))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : P))).sub (h2.comp (0 : P) h1))
    exact HasFDerivAt.congr_fderiv h3 (ContinuousLinearMap.ext fun x ↦ Prod.ext rfl (sub_zero x.2))
  let e : OpenPartialHomeomorph P P := hF.contDiffAt.toOpenPartialHomeomorph F hF0' (by simp)
  have heF : ∀ x, e x = F x := fun x ↦ rfl
  have he0 : (0 : P) ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source hF0' (by simp)
  have he0' : (0 : P) ∈ e.target := by
    have h := e.map_source he0
    rwa [heF, hF0] at h
  have hs0 : e.symm 0 = 0 := by
    have h := e.left_inv he0
    rwa [heF, hF0] at h
  -- the open set of paths in the plateau, and the open set of points with invertible derivative
  let W : Set P := {x | (fderiv ℝ F x).IsInvertible} ∩ {x | Set.MapsTo (c + motionCLM x) Set.univ (O ×ˢ Set.univ)}
  have hW : IsOpen W := by
    refine IsOpen.inter ?_ ?_
    · exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hF.continuous_fderiv (by simp))
    · exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (hO.prod isOpen_univ)).preimage
        (continuous_const.add motionCLM.continuous)
  have h0W : (0 : P) ∈ W := by
    refine ⟨?_, fun t _ ↦ ?_⟩
    · change (fderiv ℝ F 0).IsInvertible
      rw [hF0'.fderiv]
      exact ContinuousLinearMap.isInvertible_equiv
    · rw [map_zero, add_zero]
      exact ⟨hp, Set.mem_univ _⟩
  let V : Set P := e.target ∩ e.symm ⁻¹' W
  have hV : IsOpen V := e.symm.isOpen_inter_preimage hW
  have h0V : (0 : P) ∈ V := ⟨he0', by rw [Set.mem_preimage, hs0]; exact h0W⟩
  have hsV : ContDiffOn ℝ ∞ e.symm V := fun a ha ↦ by
    obtain ⟨f', hf'⟩ := ha.2.1
    have h : HasFDerivAt e (f' : P →L[ℝ] P) (e.symm a) := by
      rw [hf']
      exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm ha.1 h hF.contDiffAt).contDiffWithinAt
  let ι : A →L[ℝ] P := ContinuousLinearMap.inl ℝ A C(𝕋, A)
  let σ : A → P := fun v ↦ e.symm (ι v)
  have hσ0 : σ 0 = 0 := by
    change e.symm (ι 0) = 0
    rw [map_zero, hs0]
  let w : A → ℝ → A × A := fun v t ↦ (c + motionCLM (σ v)) (clampTime t)
  have hw : ∀ v, ∀ t ∈ 𝕋, w v t = (p, 0) + motion (σ v) t := fun v t ht ↦ by
    change (p, 0) + motion (σ v) (clampTime t) = _
    rw [clampTime_of_mem ht]
  have hσ1 : ∀ v ∈ ι ⁻¹' V, (σ v).1 = v ∧ (σ v).2 = T (c + motionCLM (σ v)) := fun v hv ↦ by
    have h : F (σ v) = ι v := e.right_inv hv.1
    exact ⟨congrArg Prod.fst h, sub_eq_zero.1 (congrArg Prod.snd h)⟩
  -- the position at time one as a continuous affine function of `σ v`
  have hone : (1 : ℝ) ∈ 𝕋 := by constructor <;> norm_num
  let Λ : P →L[ℝ] A := ContinuousLinearMap.fst ℝ A A ∘L (ContinuousMap.evalCLM ℝ (⟨1, hone⟩ : 𝕋) : C(𝕋, A × A) →L[ℝ] A × A) ∘L motionCLM
  have hΛ : (fun v ↦ (w v 1).1) = fun v ↦ p + Λ (σ v) := by
    funext v
    rw [hw v 1 hone]
    rfl
  refine ⟨ι ⁻¹' V, w, hV.preimage ι.continuous, ?_, fun v hv ↦ ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩, fun t ↦ ?_, ?_, ?_⟩
  · rw [Set.mem_preimage, map_zero]
    exact h0V
  · rw [hw v 0 (by constructor <;> norm_num), motion_zero_time, (hσ1 v hv).1]
    simp
  · exact (hv.2.2 (Set.mem_univ (clampTime t))).1
  · have ht' : t ∈ 𝕋 := Set.Ioo_subset_Icc_self ht
    have h1 : w v =ᶠ[𝓝 t] fun s ↦ (p, 0) + motion (σ v) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hw v s (Set.Ioo_subset_Icc_self hs)
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have h2 := (hasDerivAt_motion (σ v) ht').const_add ((p, 0) : A × A)
    convert h2 using 1
    refine Prod.ext ?_ ?_
    · rw [hw v t ht']
      simp
    · change N (w v t) = (σ v).2 ⟨t, ht'⟩
      rw [(hσ1 v hv).2, hw v t ht']
      rfl
  · change (p, 0) + motionCLM (σ 0) (clampTime t) = (p, 0)
    rw [hσ0, map_zero, ContinuousMap.zero_apply, add_zero]
  · rw [hΛ]
    exact contDiffOn_const.add (Λ.contDiff.comp_contDiffOn (hsV.comp ι.contDiff.contDiffOn fun v hv ↦ hv))
  · rw [hΛ]
    have h1 : HasFDerivAt e.symm (((ContinuousLinearEquiv.refl ℝ P).symm : P ≃L[ℝ] P) : P →L[ℝ] P) (ι 0) := by
      rw [map_zero]
      exact e.hasFDerivAt_symm he0' (by rw [hs0]; exact hF0')
    have h2 := (Λ.hasFDerivAt.comp (0 : A) (h1.comp (0 : A) ι.hasFDerivAt)).const_add p
    refine HasFDerivAt.congr_fderiv h2 (ContinuousLinearMap.ext fun v ↦ ?_)
    change (1 : ℝ) • v + primitive (primPath (0 : C(𝕋, A))) 1 = v
    have h3 : primPath (0 : C(𝕋, A)) = 0 := by
      have h := primPath_smul (0 : ℝ) (0 : C(𝕋, A))
      rwa [zero_smul, zero_smul] at h
    have h4 : primitive (0 : C(𝕋, A)) 1 = 0 := by
      have h := primitive_smul (0 : ℝ) (0 : C(𝕋, A)) 1
      rwa [zero_smul, zero_smul] at h
    rw [h3, h4, one_smul, add_zero]

end Flow

/-! ### The endpoint map in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
variable [BoundarylessManifold I S]
variable {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The endpoint map at rest:in a chart `z` with smooth coefficients `Γ`, the solutions `w v` of the
equation of geodesics that start at `p` with velocity `v` in a neighbourhood `U` of `0` exist on
`(-2, 2)` and stay in the chart, the solution with velocity `0` is constant, and the position at
time `1` is a smooth function of `v` on `U`, whose derivative at `0` is the identity. -/
theorem VelocityFlow.endpoint (z : LocalCoordinates I S n)
    (hΓ : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source)
    {p : Fin n → ℝ} (hp : p ∈ z.toOpenPartialHomeomorph.target) :
    let A := Fin n → ℝ
    ∃ (U : Set A) (w : A → ℝ → A × A), IsOpen U ∧ 0 ∈ U ∧
      (∀ v ∈ U, w v 0 = (p, v) ∧ ∀ t ∈ Set.Ioo (-2 : ℝ) 2,
        (w v t).1 ∈ z.toOpenPartialHomeomorph.target ∧
        HasDerivAt (w v) (GeodesicFlow.field z Γ (w v t)) t) ∧
      (∀ t, w 0 t = (p, 0)) ∧ ContDiffOn ℝ ∞ (fun v ↦ (w v 1).1) U ∧
      HasFDerivAt (fun v ↦ (w v 1).1) (ContinuousLinearMap.id ℝ A) 0 := by
  intro A
  have hG : ∀ k i j, ∃ g : A → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 p, g y = Γ k i j (z.toOpenPartialHomeomorph.symm y) := fun k i j ↦ by
    obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, A) z.toOpenPartialHomeomorph.open_target
      ((hΓ k i j).comp z.contMDiffOn_symm fun y hy ↦ z.toOpenPartialHomeomorph.map_target hy) hp
    exact ⟨g, g.contMDiff.contDiff, hg⟩
  choose G hGs hGe using hG
  have hev : ∀ᶠ y in 𝓝 p, y ∈ z.toOpenPartialHomeomorph.target ∧
      ∀ k i j, G k i j y = Γ k i j (z.toOpenPartialHomeomorph.symm y) :=
    (z.toOpenPartialHomeomorph.open_target.eventually_mem hp).and
      (eventually_all.2 fun k ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hGe k i j)
  obtain ⟨O, hOsub, hO, hpO⟩ := eventually_nhds_iff.1 hev
  let N : A × A → A := fun w k ↦ -∑ i, ∑ j, G k i j w.1 * w.2 i * w.2 j
  have hv : ∀ i, ContDiff ℝ ∞ fun w : A × A ↦ w.2 i := fun i ↦ contDiff_pi.1 contDiff_snd i
  have hN : ContDiff ℝ ∞ N := contDiff_pi.2 fun k ↦ ContDiff.neg <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((hGs k i j).comp contDiff_fst).mul (hv i)).mul (hv j)
  have hz : ∀ i, ((p, 0) : A × A).2 i = 0 := fun _ ↦ rfl
  have hN0 : N (p, 0) = 0 := funext fun k ↦ neg_eq_zero.2 <|
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (hz j)
  have hN0' : HasFDerivAt N (0 : A × A →L[ℝ] A) (p, 0) := by
    refine hasFDerivAt_pi'.2 fun k ↦ ?_
    have h1 : ∀ i j, HasFDerivAt (fun w : A × A ↦ G k i j w.1 * w.2 i * w.2 j) (0 : A × A →L[ℝ] ℝ) (p, 0) := fun i j ↦ by
      have h2 := ((((hGs k i j).comp contDiff_fst).mul (hv i)).differentiable (by simp) ((p, 0) : A × A)).hasFDerivAt.mul
        ((hv j).differentiable (by simp) ((p, 0) : A × A)).hasFDerivAt
      refine HasFDerivAt.congr_fderiv h2 ?_
      rw [hz i, hz j, mul_zero, zero_smul, zero_smul, add_zero]
    have h3 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h1 i j).neg
    convert h3 using 1
    simp
  obtain ⟨U, w, hU, h0U, hw, hw0, hs, hd⟩ := exists_flow hN hN0 hN0' hO hpO
  refine ⟨U, w, hU, h0U, fun v hvU ↦ ⟨(hw v hvU).1, fun t ht ↦ ?_⟩, hw0, hs, hd⟩
  obtain ⟨h1, h2⟩ := (hw v hvU).2 t ht
  refine ⟨(hOsub _ h1).1, ?_⟩
  convert h2 using 1
  refine Prod.ext rfl (funext fun k ↦ ?_)
  simp only [GeodesicFlow.field, N, (hOsub _ h1).2]

end Chart

end Kallenberg.Internal.StochasticGeometry
