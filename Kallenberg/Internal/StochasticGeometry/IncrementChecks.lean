/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions

/-! # Auxiliary results: Circle and filtration checks

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `IsContinuousLeftLevyProcess` on the circle: if `B` is a real Brownian motion, then
`e^{iB}` is a Lévy process in the circle. -/
theorem isContinuousLeftLevyProcess_circleExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    IsContinuousLeftLevyProcess (fun t ω ↦ Circle.exp (B t ω)) 𝓕 P := by
  have _ : IsProbabilityMeasure P :=
    (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hmeas : Measurable (Circle.exp : ℝ → Circle) := Circle.exp.continuous.measurable
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro t
      exact hmeas.comp (hB.hasIndepFutureIncrements.adapted t)
    · intro s t hst
      have hstat := hB.hasIndepFutureIncrements.indep s
      let Z : Ω → (ℝ≥0 → ℝ) := fun ω r ↦ B (s + r) ω - B s ω
      let hZ : (ℝ≥0 → ℝ) → Circle := fun f ↦ Circle.exp (f (t - s))
      have hhZ : Measurable hZ := hmeas.comp (measurable_pi_apply (t - s))
      have heq : (fun ω ↦ (Circle.exp (B s ω))⁻¹ * Circle.exp (B t ω)) = hZ ∘ Z := by
        funext ω
        simp only [hZ, Z, Function.comp_apply]
        rw [add_tsub_cancel_of_le hst]
        rw [Circle.exp_sub (B t ω) (B s ω), div_eq_mul_inv]
        exact mul_comm _ _
      refine indep_of_indep_of_le_left hstat ?_
      exact MeasurableSpace.comap_le_comap_of_eq_comp hZ hhZ heq
  · intro s t h
    have hBstat : HasStationaryIncrements B P :=
      (Kallenberg.isBrownianReal_iff.1 hB.isBrownianReal).2.1
    have hcomp := (hBstat s t h).comp hmeas
    have hq : ∀ r : ℝ≥0, (fun ω ↦ (Circle.exp (B r ω))⁻¹ * Circle.exp (B (r + h) ω)) =
        (fun ω ↦ Circle.exp (B (r + h) ω - B r ω)) := by
      intro r
      funext ω
      rw [Circle.exp_sub (B (r + h) ω) (B r ω), div_eq_mul_inv]
      exact mul_comm _ _
    rw [hq s, hq t]
    simpa only [Function.comp_def] using hcomp
  · filter_upwards [hB.isBrownianReal.cont] with ω hω
    exact Circle.exp.continuous.comp hω

/-- Check of `IsContinuousLeftLevyProcess`: a Lévy process for a filtration is one for every smaller
filtration to which it is adapted, such as the filtration induced by the process. -/
theorem IsContinuousLeftLevyProcess_mono {Ω G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    {𝓕 𝓖 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) (h : 𝓖 ≤ 𝓕) (h𝓖 : Adapted 𝓖 X) :
    IsContinuousLeftLevyProcess X 𝓖 P := by
  refine ⟨?_, hX.hasStationaryLeftIncrements, hX.continuous⟩
  refine ⟨h𝓖, ?_⟩
  intro s t hst
  exact indep_of_indep_of_le_right (hX.hasFilteredIndepIncrements.indep hst) (h s)

/-- Check of `HasStationaryLeftIncrements`: for a commutative group written additively it is
`HasStationaryIncrements`. The group in multiplicative notation has the same σ-field. -/
theorem hasStationaryLeftIncrements_ofAdd_iff {Ω G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddCommGroup G] [mG : MeasurableSpace G]
    {X : ℝ≥0 → Ω → G} :
    letI : MeasurableSpace (Multiplicative G) := mG
    HasStationaryLeftIncrements (fun t ω ↦ Multiplicative.ofAdd (X t ω)) P ↔ HasStationaryIncrements X P := by
  let : MeasurableSpace (Multiplicative G) := mG
  have hm_ofAdd : Measurable (Multiplicative.ofAdd : G → Multiplicative G) := measurable_id
  have hm_toAdd : Measurable (Multiplicative.toAdd : Multiplicative G → G) := measurable_id
  constructor
  · intro h s t hst
    have hcomp := (h s t hst).comp hm_toAdd
    simp only [Function.comp_def] at hcomp
    have hq : ∀ r : ℝ≥0, (fun ω ↦ Multiplicative.toAdd ((Multiplicative.ofAdd (X r ω))⁻¹ *
        Multiplicative.ofAdd (X (r + hst) ω))) = (fun ω ↦ X (r + hst) ω - X r ω) := by
      intro r
      funext ω
      calc
        Multiplicative.toAdd ((Multiplicative.ofAdd (X r ω))⁻¹ * Multiplicative.ofAdd (X (r + hst) ω))
            = Multiplicative.toAdd (Multiplicative.ofAdd (-X r ω) * Multiplicative.ofAdd (X (r + hst) ω)) := by
                rw [ofAdd_neg]
        _ = Multiplicative.toAdd (Multiplicative.ofAdd (-X r ω + X (r + hst) ω)) := by rw [ofAdd_add]
        _ = -X r ω + X (r + hst) ω := by rw [toAdd_ofAdd]
        _ = X (r + hst) ω - X r ω := by abel
    rw [hq s, hq t] at hcomp
    simpa only [Function.comp_def] using hcomp
  · intro h s t hst
    have hcomp := (h s t hst).comp hm_ofAdd
    simp only [Function.comp_def] at hcomp
    have hq : ∀ r : ℝ≥0, (fun ω ↦ Multiplicative.ofAdd (X (r + hst) ω - X r ω)) =
        (fun ω ↦ (Multiplicative.ofAdd (X r ω))⁻¹ * Multiplicative.ofAdd (X (r + hst) ω)) := by
      intro r
      funext ω
      calc
        Multiplicative.ofAdd (X (r + hst) ω - X r ω)
            = Multiplicative.ofAdd (-X r ω + X (r + hst) ω) := by
                congr 1; abel
        _ = Multiplicative.ofAdd (-X r ω) * Multiplicative.ofAdd (X (r + hst) ω) := by rw [ofAdd_add]
        _ = (Multiplicative.ofAdd (X r ω))⁻¹ * Multiplicative.ofAdd (X (r + hst) ω) := by rw [ofAdd_neg]
    rw [hq s, hq t] at hcomp
    simpa only [Function.comp_def] using hcomp

end Kallenberg.Internal.StochasticGeometry
