/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.VelocityFlow
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.StochasticGeometry.VelocityFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Auxiliary results: Dependence of short flows on the initial point

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter
open scoped Topology

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The compact interval of times on which the paths are defined. -/
local notation3 "𝕋" => Set.Icc (-2 : ℝ) 2

namespace Kallenberg.Internal.StochasticGeometry

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The path `s ↦ g (c s)`, with the time `c s` clamped to the interval. -/
private noncomputable def scalePath (c : ℝ) (g : C(𝕋, A)) : C(𝕋, A) :=
  ⟨fun s ↦ g (clampTime (c * s)),
    (continuous_clamped g).comp (continuous_const.mul continuous_subtype_val)⟩

private theorem mul_mem_time {c : ℝ} (hc : |c| ≤ 1) {s : ℝ} (hs : s ∈ 𝕋) : c * s ∈ 𝕋 := by
  refine abs_le.1 ?_
  rw [abs_mul]
  calc |c| * |s| ≤ 1 * 2 := mul_le_mul hc (abs_le.2 hs) (abs_nonneg _) zero_le_one
    _ = 2 := one_mul 2

private theorem smul_primitive_scalePath {c : ℝ} (g : C(𝕋, A)) {s : ℝ} (hs : s ∈ 𝕋) :
    c • primitive (scalePath c g) s = primitive g (c * s) := by
  have h1 : primitive (scalePath c g) s = ∫ u in (0 : ℝ)..s, g (clampTime (c * u)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ 𝕋 := Set.uIcc_subset_Icc (by constructor <;> norm_num) hs hu
    change g (clampTime (c * (clampTime u : ℝ))) = g (clampTime (c * u))
    rw [clampTime_of_mem hu']
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := s) (fun u ↦ g (clampTime u)) c
  rw [h1, h2, mul_zero]
  rfl

variable [CompleteSpace A]

private noncomputable def primLinear : C(𝕋, A) →ₗ[ℝ] C(𝕋, A) where
  toFun := primPath
  map_add' := primPath_add
  map_smul' := primPath_smul

private noncomputable def primCLM : C(𝕋, A) →L[ℝ] C(𝕋, A) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(𝕋, A)) (F := C(𝕋, A)) (σ := RingHom.id ℝ)
    primLinear 2 norm_primPath_le

/-- The shear `(τ, η, χ) ↦ (τ, η, χ - τ w)`. -/
private noncomputable def shear (w : C(𝕋, A)) : (ℝ × A × C(𝕋, A)) ≃L[ℝ] (ℝ × A × C(𝕋, A)) :=
  let fstL := ContinuousLinearMap.fst ℝ ℝ (A × C(𝕋, A))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (A × C(𝕋, A))
  let midL := (ContinuousLinearMap.fst ℝ A C(𝕋, A)).comp sndL
  let lastL := (ContinuousLinearMap.snd ℝ A C(𝕋, A)).comp sndL
  ContinuousLinearEquiv.equivOfInverse
    (fstL.prod (midL.prod (lastL - fstL.smulRight w)))
    (fstL.prod (midL.prod (lastL + fstL.smulRight w)))
    (fun x ↦ Prod.ext rfl (Prod.ext rfl (sub_add_cancel x.2.2 (x.1 • w))))
    (fun x ↦ Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right x.2.2 (x.1 • w))))

end

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

private theorem exists_smooth_flow {V : A → A} (hV : ContDiff ℝ ∞ V) (p : A) :
    ∃ F : ℝ × A → A, ∀ᶠ z in 𝓝 ((0 : ℝ), p),
      ContDiffAt ℝ ∞ F z ∧ F (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ F (t, z.2)) (V (F z)) z.1 := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let P := ℝ × A × C(𝕋, A)
  let T : C(𝕋, A) → C(𝕋, A) := fun u ↦ ⟨fun t ↦ V (u t), hV.continuous.comp u.continuous⟩
  have hT : ContDiff ℝ ∞ T := PathSubstitution.smooth hV
  let G : P → P := fun x ↦ (x.1, x.2.1, x.2.2 - x.1 • primCLM (T x.2.2))
  let a₀ : P := (0, p, ContinuousMap.const 𝕋 p)
  have hJ : ContDiff ℝ ∞ fun x : P ↦ primCLM (T x.2.2) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(𝕋, A)) (F := C(𝕋, A)) primCLM).comp
      (hT.comp (contDiff_snd.comp contDiff_snd))
  have hG : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.smul hJ)))
  have hG0 : G a₀ = a₀ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ContinuousMap.const 𝕋 p - (0 : ℝ) • primCLM (T (ContinuousMap.const 𝕋 p)) = _
    rw [zero_smul, sub_zero]
  let w : C(𝕋, A) := primCLM (T (ContinuousMap.const 𝕋 p))
  have hG0' : HasFDerivAt G ((shear w : P ≃L[ℝ] P) : P →L[ℝ] P) a₀ := by
    have h1 := (hJ.differentiable (by simp) a₀).hasFDerivAt
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := a₀)).smul h1
    have h3 := hasFDerivAt_snd (𝕜 := ℝ) (p := a₀)
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := a₀.2)).comp a₀ h3
    have h5 := (hasFDerivAt_snd (𝕜 := ℝ) (p := a₀.2)).comp a₀ h3
    have h6 := (hasFDerivAt_fst (𝕜 := ℝ) (p := a₀)).prodMk (h4.prodMk (h5.sub h2))
    refine HasFDerivAt.congr_fderiv h6 (ContinuousLinearMap.ext fun x ↦ Prod.ext rfl (Prod.ext rfl ?_))
    change x.2.2 - ((0 : ℝ) • (fderiv ℝ (fun x : P ↦ primCLM (T x.2.2)) a₀ x) + x.1 • w) = x.2.2 - x.1 • w
    rw [zero_smul, zero_add]
  let e : OpenPartialHomeomorph P P := hG.contDiffAt.toOpenPartialHomeomorph G hG0' (by simp)
  have he0 : a₀ ∈ e.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hG0' (by simp)
  have he0' : a₀ ∈ e.target := by
    have h : G a₀ ∈ e.target := e.map_source he0
    rwa [hG0] at h
  have hs0 : e.symm a₀ = a₀ := by
    have h : e.symm (G a₀) = a₀ := e.left_inv he0
    rwa [hG0] at h
  have hinv : IsOpen {x : P | (fderiv ℝ G x).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hG.continuous_fderiv (by simp))
  have hinv0 : a₀ ∈ {x : P | (fderiv ℝ G x).IsInvertible} := by
    change (fderiv ℝ G a₀).IsInvertible
    rw [hG0'.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (e.open_source.mem_nhds he0) (hinv.mem_nhds hinv0))
  -- the initial data of the inversion
  let constL : A →L[ℝ] C(𝕋, A) := ContinuousLinearMap.const ℝ 𝕋
  let ι : ℝ × A → P := fun z ↦ (z.1, z.2, constL z.2)
  have hι : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.prodMk (constL.contDiff.comp contDiff_snd))
  have hι0 : ι (0, p) = a₀ := rfl
  let σ : ℝ × A → P := fun z ↦ e.symm (ι z)
  have hσc : ContinuousAt σ (0, p) :=
    ContinuousAt.comp (g := e.symm) (e.symm.continuousAt he0') hι.continuous.continuousAt
  have hσ0 : σ (0, p) = a₀ := hs0
  have hgood : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ι z ∈ e.target ∧ σ z ∈ Metric.ball a₀ r :=
    (hι.continuous.continuousAt.eventually (e.open_target.mem_nhds he0')).and
      (hσc.eventually (by rw [hσ0]; exact Metric.ball_mem_nhds _ hr))
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  -- the equation of the solution paths
  have hsol : ∀ z ∈ Metric.ball ((0 : ℝ), p) ρ, G (σ z) = ι z := fun z hz ↦ e.right_inv (hgood z hz).1
  have hone : (1 : ℝ) ∈ 𝕋 := by constructor <;> norm_num
  let F : ℝ × A → A := fun z ↦ (σ z).2.2 ⟨1, hone⟩
  have hpath : ∀ z ∈ Metric.ball ((0 : ℝ), p) ρ, ∀ s : 𝕋,
      (σ z).2.2 s = z.2 + z.1 • primitive (T (σ z).2.2) s := fun z hz s ↦ by
    have h1 : (σ z).1 = z.1 := congrArg Prod.fst (hsol z hz)
    have h2 : (σ z).2.2 - (σ z).1 • primCLM (T (σ z).2.2) = constL z.2 :=
      congrArg (fun x : P ↦ x.2.2) (hsol z hz)
    rw [h1] at h2
    have h3 := DFunLike.congr_fun (sub_eq_iff_eq_add.1 h2) s
    exact h3
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hbox : ∀ t : ℝ, |t| ≤ δ → ∀ y ∈ Metric.ball p ρ, (t, y) ∈ Metric.ball ((0 : ℝ), p) ρ := fun t ht y hy ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ hy
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt (half_lt_self hρ)
  -- each short solution is a rescaling of the solution of time `δ`
  have hscale : ∀ t : ℝ, |t| ≤ δ → ∀ y ∈ Metric.ball p ρ,
      (σ (t, y)).2.2 = scalePath (t / δ) (σ (δ, y)).2.2 := fun t ht y hy ↦ by
    have hz := hbox t ht y hy
    have hz' := hbox δ (abs_of_pos hδ).le y hy
    have hc : |t / δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hδ]
      exact (div_le_one hδ).2 ht
    set k := (σ (δ, y)).2.2 with hk
    have hkball : dist k (ContinuousMap.const 𝕋 p) < r :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hgood _ hz').2
    have hσ1 : (σ (t, y)).1 = t := congrArg Prod.fst (hsol _ hz)
    have hσ2 : (σ (t, y)).2.1 = y := congrArg (fun x : P ↦ x.2.1) (hsol _ hz)
    have hball := (hgood _ hz).2
    have hmem : ((t, y, scalePath (t / δ) k) : P) ∈ Metric.ball a₀ r := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq] at hball ⊢
      rw [hσ1, hσ2] at hball
      refine max_lt ((le_max_left _ _).trans_lt hball) (max_lt
        (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hball) ?_)
      refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).2 fun s ↦ ?_) hkball
      exact ContinuousMap.dist_apply_le_dist (f := k) (g := ContinuousMap.const 𝕋 p) (clampTime (t / δ * s))
    have hGk : G (t, y, scalePath (t / δ) k) = ι (t, y) := by
      refine Prod.ext rfl (Prod.ext rfl (sub_eq_iff_eq_add.2 (ContinuousMap.ext fun s ↦ ?_)))
      change k (clampTime (t / δ * s)) = y + t • primitive (scalePath (t / δ) (T k)) s
      have h1 := hpath _ hz' (clampTime (t / δ * s))
      rw [← hk] at h1
      rw [h1, clampTime_of_mem (mul_mem_time hc s.2)]
      change y + δ • primitive (T k) (t / δ * s) = _
      rw [← smul_primitive_scalePath (T k) s.2, smul_smul, mul_div_cancel₀ t hδ.ne']
    have hinj : σ (t, y) = (t, y, scalePath (t / δ) k) :=
      e.injOn (hrs hball).1 (hrs hmem).1 ((hsol _ hz).trans hGk.symm)
    exact congrArg (fun x : P ↦ x.2.2) hinj
  refine ⟨F, ?_⟩
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), p) hδ] with z hz
  obtain ⟨t, y⟩ := z
  rw [Metric.mem_ball, Prod.dist_eq] at hz
  have ht : |t| < δ := by
    have h : dist t 0 < δ := (le_max_left _ _).trans_lt hz
    rwa [Real.dist_eq, sub_zero] at h
  have hy : y ∈ Metric.ball p ρ := ((le_max_right _ _).trans_lt hz).trans (half_lt_self hρ)
  have hzρ := hbox t ht.le y hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f', hf'⟩ := (hrs (hgood _ hzρ).2).2
    have h : HasFDerivAt e (f' : P →L[ℝ] P) (e.symm (ι (t, y))) := by
      rw [hf']
      exact (hG.differentiable (by simp) _).hasFDerivAt
    have h1 : ContDiffAt ℝ ∞ σ (t, y) :=
      ContDiffAt.comp (t, y) (e.contDiffAt_symm (hgood _ hzρ).1 h hG.contDiffAt) hι.contDiffAt
    let ev : C(𝕋, A) →L[ℝ] A := ContinuousMap.evalCLM ℝ (⟨1, hone⟩ : 𝕋)
    exact ev.contDiff.contDiffAt.comp (t, y) (contDiffAt_snd.comp (t, y) (contDiffAt_snd.comp (t, y) h1))
  · have h := hpath (0, y) (hbox 0 (by rw [abs_zero]; exact hδ.le) y hy) ⟨1, hone⟩
    rwa [zero_smul, add_zero] at h
  · set k := (σ (δ, y)).2.2 with hk
    have hF : ∀ u : ℝ, |u| < δ → F (u, y) = k (clampTime (u / δ)) := fun u hu ↦ by
      change (σ (u, y)).2.2 ⟨1, hone⟩ = _
      rw [hscale u hu.le y hy]
      change k (clampTime (u / δ * 1)) = _
      rw [mul_one]
    have hF' : ∀ u : ℝ, |u| < δ → F (u, y) = y + δ • primitive (T k) (u / δ) := fun u hu ↦ by
      have hu' : u / δ ∈ 𝕋 := by
        rw [← mul_one (u / δ)]
        refine mul_mem_time ?_ hone
        rw [abs_div, abs_of_pos hδ]
        exact (div_le_one hδ).2 hu.le
      rw [hF u hu, clampTime_of_mem hu']
      exact hpath _ (hbox δ (abs_of_pos hδ).le y hy) ⟨u / δ, hu'⟩
    have h1 : HasDerivAt (fun u : ℝ ↦ u / δ) (1 / δ) t := (hasDerivAt_id t).div_const δ
    have h2 := (((hasDerivAt_primitive (T k) (t / δ)).scomp t h1).const_smul δ).const_add y
    have h3 : (fun u ↦ F (u, y)) =ᶠ[𝓝 t] fun u ↦ y + δ • primitive (T k) (u / δ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
      exact hF' u hu
    refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
    rw [smul_smul, mul_one_div_cancel hδ.ne', one_smul]
    change V (k (clampTime (t / δ))) = V (F (t, y))
    rw [hF t ht]

/-- Smooth dependence of short flows on the initial point: for a smooth vector field `V` on `ℝⁿ` and
a point `p`, there is a map `F` such that at all `(t, y)` near `(0, p)`, `F` is smooth,
`F (0, y) = y`, and the time derivative of `F` at `(t, y)` is `V (F (t, y))`. -/
theorem GradientFlow.flow {n : ℕ} (V : (Fin n → ℝ) → Fin n → ℝ) (hV : ContDiff ℝ ∞ V) (p : Fin n → ℝ) :
    ∃ F : ℝ × (Fin n → ℝ) → Fin n → ℝ, ∀ᶠ z in 𝓝 ((0 : ℝ), p),
      ContDiffAt ℝ ∞ F z ∧ F (0, z.2) = z.2 ∧ HasDerivAt (fun t ↦ F (t, z.2)) (V (F z)) z.1 :=
  exists_smooth_flow hV p

end Kallenberg.Internal.StochasticGeometry
