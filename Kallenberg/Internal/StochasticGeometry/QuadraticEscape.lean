/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.ScalarFlows
public import Kallenberg.Internal.StochasticGeometry.CubicEntrance
import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Finite-time blow-up

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DeterministicDiffusions`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

set_option backward.isDefEq.respectTransparency false in
/-- The smooth vector field `x ↦ x²` on the line, as a section of the tangent bundle. -/
private noncomputable def quadraticField :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ := by
  refine ⟨fun x : ℝ => (x ^ 2 : ℝ), ?_⟩
  intro x
  rw [Bundle.contMDiffAt_section]
  have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x ^ 2) x :=
    ((contDiff_id.pow 2).contMDiff).contMDiffAt
  convert h using 1
  funext y
  simp [trivializationAt_model_space_apply]

/-- [kallenberg2021], Corollary 35.18 (ii): there is no rate-problem law for the rates `a(x) = x²`
and `c = 0` starting from `1`. -/
theorem exists_smooth_rates_not_isRateProblemLaw :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯, (∀ x : ℝ, a x = x ^ 2) ∧
      ∀ Q : Measure (ℝ≥0 → ℝ), IsRateProblemLaw (flatConnection ℝ) a (fun _ ↦ 0) Q →
        Q.map (fun y ↦ y 0) ≠ Measure.dirac 1 := by
  refine ⟨quadraticField, fun x => rfl, ?_⟩
  intro Q hQ hQ0
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcompl, hsol, hXmeas, hmap⟩ := hQ
  let quadraticEscapeProbability : IsProbabilityMeasure P := hP
  let quadraticEscapeRightContinuous : 𝓕.IsRightContinuous := hrc
  have hX0meas : Measurable fun ω => X 0 ω :=
    (measurable_pi_apply (0 : ℝ≥0)).comp hXmeas
  have hQeval : Q.map (fun y : ℝ≥0 → ℝ => y 0) = P.map fun ω => X 0 ω := by
    rw [← hmap, Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hXmeas]
    rfl
  have hPmap : P.map (fun ω => X 0 ω) = Measure.dirac 1 := by
    rw [← hQeval]
    exact hQ0
  have hpre : P ((fun ω => X 0 ω) ⁻¹' {1}) = 1 := by
    have h := congrArg (fun μ : Measure ℝ => μ {1}) hPmap
    rw [Measure.map_apply hX0meas (measurableSet_singleton (1 : ℝ))] at h
    simpa [Measure.dirac_apply] using h
  have hset : MeasurableSet ((fun ω => X 0 ω) ⁻¹' {1}) :=
    hX0meas (measurableSet_singleton (1 : ℝ))
  have haeX0 : ∀ᵐ ω ∂P, X 0 ω = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hset).2 hpre
  have hode : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, quadraticField (X s ω) ∂lebesgueNNReal :=
    CubicEntrance.ode (a := quadraticField) hcompl hsol
  have hodeSq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, (X s ω) ^ 2 ∂lebesgueNNReal := by
    filter_upwards [hode] with ω hω t
    have hω' := hω t
    have hfun : (fun s : ℝ≥0 => quadraticField (X s ω)) = fun s : ℝ≥0 => (X s ω) ^ 2 := by
      funext s
      rfl
    rwa [hfun] at hω'
  have hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω :=
    hsol.isManifoldSemimartingale.continuous
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hcont, haeX0, hodeSq] with ω hcontω hX0ω hodeω
    exact ScalarFlows.escape (fun t => X t ω) hcontω hX0ω hodeω
  have hPzero : P = 0 := by simpa using hfalse
  have hPuniv : P Set.univ = 1 := measure_univ
  rw [hPzero] at hPuniv
  simp at hPuniv

end Kallenberg.Internal.StochasticGeometry
