/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.BrownianGenerators
import Kallenberg.Internal.StochasticGeometry.LineConnection
import Kallenberg.Internal.StochasticGeometry.IsometricHessian
import Kallenberg.StochasticCalculus.PathsAndSteps
import Kallenberg.StochasticCalculus.LocalMartingales

/-! # Auxiliary results: No global Brownian motion in the interval

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} {D : HessianConnection 𝓘(ℝ, ℝ) U}

/-- For the interval inclusion and the flat connection, the Hessian of a smooth square is twice the
pullback of the Euclidean metric. -/
theorem BoundedMotion.hessian_square_eq_two_smul
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩)
    (q : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (hq : ∀ x, q x = x ^ 2) (x : U) :
    D.hessian (q.comp ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) x = 2 • ρ.inner x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  let a : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u
  let b : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x v
  change D.hessian (q.comp ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) x u v = (2 • ρ.inner x) u v
  rw [hD q x]
  change (flatConnection ℝ).hessian q (x : ℝ) a b = (2 • ρ.inner x) u v
  have hreal : (flatConnection ℝ).hessian q (x : ℝ) a b = deriv (deriv (q : ℝ → ℝ)) (x : ℝ) * (a * b) :=
    LineConnection.real_eval q (x : ℝ) a b
  have hqfun : (q : ℝ → ℝ) = fun y => y ^ 2 := funext hq
  have hderiv : deriv (deriv (q : ℝ → ℝ)) (x : ℝ) = 2 := by
    rw [hqfun]
    have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
      funext y
      rw [deriv_pow_field]
      norm_num
    rw [h1]
    have h2 : deriv (fun y : ℝ => 2 * y) = fun _ => 2 := by
      funext y
      simp
    rw [h2]
  have hinner : ρ.inner x u v = a * b := by
    have h := IsometricHessian.inner_eq (ρ := ρ) (φ := ((↑) : U → ℝ)) (F := ℝ) hρ x u v
    rw [h]
    change inner ℝ a b = a * b
    rw [Real.inner_apply]
  rw [hreal, hderiv]
  simp only [smul_apply, hinner]
  ring

section BoundedMotionInterval

variable {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} {D : HessianConnection 𝓘(ℝ, ℝ) U}
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsManifoldBrownianMotion` on an open subset: in the interval `(0, 1)`, with the
Euclidean metric and the flat connection, there is no Brownian motion defined for all times. -/
theorem not_isManifoldBrownianMotion_Ioo (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) (B : ℝ≥0 → Ω → U) :
    ¬ IsManifoldBrownianMotion ρ D 𝓕 P B := by
  intro hB
  let i : C^∞⟮𝓘(ℝ, ℝ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩
  let q : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ :=
    ⟨fun y : ℝ => y ^ 2, (contDiff_id.pow 2).contMDiff⟩
  have hq : ∀ x : ℝ, q x = x ^ 2 := fun _ => rfl
  let ρb : SmoothBilinearForm 𝓘(ℝ, ℝ) U := ρ.toSmoothBilinearForm
  let V : ℝ≥0 → Ω → ℝ := fun t _ => Module.finrank ℝ ℝ * (t : ℝ)
  have hV : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P B ρb V := hB.isManifoldCovariation
  let two : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯ := ⟨fun _ => (2 : ℝ), contMDiff_const⟩
  obtain ⟨W, hWcov, hWmart⟩ :=
    hB.isIsotropicMartingale.isConnectionMartingale.exists_covariation (q.comp i)
  have hhess : ∀ x : U, D.hessian (q.comp i) x = 2 • ρ.inner x :=
    fun x => BoundedMotion.hessian_square_eq_two_smul hρ hD q hq x
  have hWcov' : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P B (fun x : U => two x • ρb x) W := by
    have hfun : (fun x : U => D.hessian (q.comp i) x) = fun x : U => two x • ρb x := by
      funext x
      have h := hhess x
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 (ρ.inner x)] at h
      simpa [two, ρb, Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using h
    rw [hfun] at hWcov
    exact hWcov
  have hsmul := (isManifoldCovariation_smul_iff h𝓕 hV two W).1 hWcov'
  have hV_eq : ∀ (t : ℝ≥0) (ω : Ω), V t ω = (t : ℝ) := by
    intro t ω
    simp [V, Module.finrank_self]
  have hFV : Indistinguishable P (finiteVariationIntegral (fun t ω => two (B t ω)) V)
      (fun t ω => (2 : ℝ) * (t : ℝ)) := by
    filter_upwards [hV.hasLocallyFiniteVariation, hV.continuous, hV.zero] with ω hvar hcont hzero t
    have hrc : IsRightContinuous fun s => V s ω := hcont.isRightContinuous
    have hpath : finiteVariationIntegral (fun s ω => two (B s ω)) V t ω = 2 * (t : ℝ) := by
      unfold finiteVariationIntegral
      have hconst : (fun s : ℝ≥0 => two (B s ω)) = fun s => (2 : ℝ) * (fun _ : ℝ≥0 => (1 : ℝ)) s := by
        funext s
        simp [two]
      rw [hconst, Kallenberg.Internal.StochasticCalculus.pathIntegral_const_mul 2 (fun _ : ℝ≥0 => (1 : ℝ))
        (fun s => V s ω) t]
      rw [(Kallenberg.pathIntegral_spec hvar hrc).2.1 t, hzero, sub_zero, hV_eq t ω]
    exact hpath
  have hWind : Indistinguishable P W (fun t ω => (2 : ℝ) * (t : ℝ)) :=
    hsmul.2.trans hFV
  let M : ℝ≥0 → Ω → ℝ := fun t ω => (B t ω : ℝ) ^ 2 - (t : ℝ)
  have hMmart : IsContinuousLocalMartingale 𝓕 P M := by
    refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hWmart ?_
    filter_upwards [hWind] with ω hω t
    have hqB : (q.comp i) (B t ω) = (B t ω : ℝ) ^ 2 := by
      change q (B t ω : ℝ) = (B t ω : ℝ) ^ 2
      exact hq (B t ω : ℝ)
    rw [hqB, hω t]
    change (B t ω : ℝ) ^ 2 - (2 * (t : ℝ)) / 2 = (B t ω : ℝ) ^ 2 - (t : ℝ)
    ring
  let τ : Ω → WithTop ℝ≥0 := fun _ => (2 : ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 (2 : ℝ≥0)
  have hrcM : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    hMmart.continuous.mono fun ω h => h.isRightContinuous
  have hLoc : IsLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isLocalMartingale_stoppedProcess h𝓕 hMmart.toIsLocalMartingale hrcM hτ
  have hbound : ∀ᵐ ω ∂P, ∀ t, |stoppedProcess M τ t ω| ≤ 2 := by
    filter_upwards with ω t
    have hx : ∀ s : ℝ≥0, (B s ω : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun s => by
      have hmem : (B s ω : ℝ) ∈ (U : Set ℝ) := (B s ω).2
      rwa [hU] at hmem
    by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le ht]
      have hbt := hx t
      have ht2 : (t : ℝ) ≤ 2 := by
        have ht' : (t : WithTop ℝ≥0) ≤ ((2 : ℝ≥0) : WithTop ℝ≥0) := by simpa [τ] using ht
        have hle : t ≤ (2 : ℝ≥0) := WithTop.coe_le_coe.mp ht'
        exact_mod_cast hle
      have hb0 : 0 ≤ (B t ω : ℝ) := le_of_lt hbt.1
      have hb1 : (B t ω : ℝ) ≤ 1 := le_of_lt hbt.2
      have hsq0 : 0 ≤ (B t ω : ℝ) ^ 2 := sq_nonneg _
      have hsq1 : (B t ω : ℝ) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
      have ht0 : (0 : ℝ) ≤ t := t.2
      rw [abs_le]
      dsimp [M]
      constructor <;> nlinarith
    · have hge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_ge ht
      rw [stoppedProcess_eq_of_ge hge]
      have hτval : (τ ω).untopA = (2 : ℝ≥0) := by
        change (((2 : ℝ≥0) : WithTop ℝ≥0)).untopA = (2 : ℝ≥0)
        rw [WithTop.untopA_eq_untop (by simp), WithTop.untop_coe]
      rw [hτval]
      have hbt := hx 2
      have hb0 : 0 ≤ (B 2 ω : ℝ) := le_of_lt hbt.1
      have hb1 : (B 2 ω : ℝ) ≤ 1 := le_of_lt hbt.2
      have hsq0 : 0 ≤ (B 2 ω : ℝ) ^ 2 := sq_nonneg _
      have hsq1 : (B 2 ω : ℝ) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
      rw [abs_le]
      dsimp [M]
      constructor <;> nlinarith
  have hMart : Martingale (stoppedProcess M τ) 𝓕 P :=
    martingale_of_isLocalMartingale_of_bounded hLoc hbound
  have hset := hMart.setIntegral_eq (i := (0 : ℝ≥0)) (j := (2 : ℝ≥0)) (by norm_num) MeasurableSet.univ
  simp only [setIntegral_univ] at hset
  have hstop0 : stoppedProcess M τ (0 : ℝ≥0) = fun ω => (B 0 ω : ℝ) ^ 2 := by
    funext ω
    rw [stoppedProcess_eq_of_le (by simp [τ])]
    simp [M]
  have hstop2 : stoppedProcess M τ (2 : ℝ≥0) = fun ω => (B 2 ω : ℝ) ^ 2 - 2 := by
    funext ω
    rw [stoppedProcess_eq_of_le (by simp [τ])]
    simp [M]
  have hint_eq : ∫ ω, (B 0 ω : ℝ) ^ 2 ∂P = ∫ ω, ((B 2 ω : ℝ) ^ 2 - 2) ∂P := by
    rw [hstop0, hstop2] at hset
    simpa using hset
  have hint2_int : Integrable (fun ω => (B 2 ω : ℝ) ^ 2 - 2) P := by
    simpa [hstop2] using hMart.integrable (2 : ℝ≥0)
  have h0_nonneg : 0 ≤ ∫ ω, (B 0 ω : ℝ) ^ 2 ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards with ω
    exact sq_nonneg _
  have h2_le : ∫ ω, ((B 2 ω : ℝ) ^ 2 - 2) ∂P ≤ -1 := by
    have hle : (fun ω => ((B 2 ω : ℝ) ^ 2 - 2)) ≤ᵐ[P] fun _ => (-1 : ℝ) := by
      filter_upwards with ω
      have hmem : (B 2 ω : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hmem : (B 2 ω : ℝ) ∈ (U : Set ℝ) := (B 2 ω).2
        rwa [hU] at hmem
      have hb0 : 0 ≤ (B 2 ω : ℝ) := le_of_lt hmem.1
      have hb1 : (B 2 ω : ℝ) ≤ 1 := le_of_lt hmem.2
      have hsq1 : (B 2 ω : ℝ) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
      nlinarith
    have hint := integral_mono_ae hint2_int (integrable_const (-1 : ℝ)) hle
    simpa using hint
  linarith

end BoundedMotionInterval

end Kallenberg.Internal.StochasticGeometry

