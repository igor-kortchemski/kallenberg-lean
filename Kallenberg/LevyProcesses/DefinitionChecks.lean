/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.Internal.LevyProcesses.ProcessDefinitionChecks

/-! # Checks of Lévy process definitions

[kallenberg2021], Chapter 16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Check of `Measure.clock` and `Measure.inverseClock`: for the measure `c λ` on `ℝ₊`, with
`c > 0`, the clock is `c t` and the inverse clock is `t / c`. -/
theorem clock_and_inverseClock_smul_lebesgue {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    Measure.clock (c • lebesgueNNReal) t = c * t ∧ Measure.inverseClock (c • lebesgueNNReal) t = t / c := by
  exact Kallenberg.Internal.LevyProcesses.clock_and_inverseClock_smul_lebesgue hc t

/-- Check of `IsContinuousInProbability` and `IsCadlagInProbability`: a process with `X_0 = 0` and
with stationary, independent increments is a Lévy process iff it is continuous in probability. A
process that is continuous in probability is right-continuous with left limits in probability. -/
theorem isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) P) :
    (IsLevyProcess X P ↔ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
        IsContinuousInProbability X P) ∧
      (IsContinuousInProbability X P → IsCadlagInProbability X P) := by
  exact Kallenberg.Internal.LevyProcesses.isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability hX

/-- Check of `symmetrizedLaw`: if `ξ` and `ξ'` are independent with the same law, then it is the law
of `ξ - ξ'`. -/
theorem map_sub_eq_symmetrizedLaw [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] {ξ ξ' : Ω → E}
    (h : IdentDistrib ξ ξ' P P) (hindep : IndepFun ξ ξ' P) :
    P.map (fun ω ↦ ξ ω - ξ' ω) = symmetrizedLaw (P.map ξ) := by
  exact Kallenberg.Internal.LevyProcesses.map_sub_eq_symmetrizedLaw h hindep

/-- Check of `JumpVector`: a set of jumps is bounded iff it keeps away from `0`. -/
theorem _root_.MeasureTheory.JumpVector.isBounded_iff (B : Set (JumpVector E)) :
    Bornology.IsBounded B ↔ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, r ≤ ‖x.val‖ := by
  exact Kallenberg.Internal.LevyProcesses.JumpVector_isBounded_iff B

/-- Check of `jumpPointMeasure`: the path `v 1 {t ≥ s}`, with `s > 0` and `v ≠ 0`, has one jump, `v`
at the time `s`. -/
theorem jumpPointMeasure_indicator {s : ℝ≥0} (hs : 0 < s) {v : E} (hv : v ≠ 0) :
    jumpPointMeasure ((Set.Ici s).indicator fun _ ↦ v) = Measure.dirac (s, (⟨v, hv⟩ : JumpVector E)) := by
  exact Kallenberg.Internal.LevyProcesses.jumpPointMeasure_indicator hs hv

/-- Check of `jumpMeasure`: for a process with almost surely right-continuous paths with left
limits, the jump point process is, up to a null set, a measurable marked point process on
`(0, ∞) × (E \ {0})`. -/
theorem exists_isMarkedPointProcess_ae_eq_jumpMeasure [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ η : Ω → Measure (ℝ≥0 × JumpVector E), IsMarkedPointProcess η P ∧ (∀ ω, η ω ({0} ×ˢ Set.univ) = 0) ∧
      ∀ᵐ ω ∂P, η ω = jumpMeasure X ω := by
  exact Kallenberg.Internal.LevyProcesses.exists_isMarkedPointProcess_ae_eq_jumpMeasure hX hcadlag

/-- Check of `levyIntensity`: the mass of a rectangle. -/
theorem levyIntensity_prod (ν : Measure E) [SFinite ν] [MeasurableSingletonClass E] {A : Set ℝ≥0}
    {B : Set E} (hB : MeasurableSet B) (h0 : (0 : E) ∉ B) :
    levyIntensity ν (A ×ˢ (JumpVector.val ⁻¹' B)) = lebesgueNNReal A * ν B := by
  exact Kallenberg.Internal.LevyProcesses.levyIntensity_prod ν hB h0

variable [NormedSpace ℝ E]

/-- Check of `Measure.IsJumpIntensity`: for a Lévy measure `ν`, the measure `λ ⊗ ν` has no fixed
sites, is finite on bounded sets, and satisfies condition (3) of Chapter 16 of [kallenberg2021]. -/
theorem isJumpIntensity_levyIntensity {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    (levyIntensity ν).fixedSites = ∅ ∧ (levyIntensity ν).IsBoundedlyFinite ∧ (levyIntensity ν).IsJumpIntensity := by
  exact Kallenberg.Internal.LevyProcesses.isJumpIntensity_levyIntensity hν

/-- Check of `Measure.siteMean` and `Measure.siteSpread`: for a process with one jump `ξ`, possibly
`0`, at a fixed time `s > 0`, they are the truncated mean `E (ξ ; |ξ| ≤ 1)` and the number
`Var (ξ ; |ξ| ≤ 1) + P(|ξ| > 1)`. -/
theorem siteMean_and_siteSpread_bind_jumpMeasure [IsProbabilityMeasure P] {d : ℕ} {s : ℝ≥0} (hs : 0 < s)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) :
    (P.bind (jumpMeasure fun t ω ↦ (Set.Ici s).indicator (fun _ ↦ ξ ω) t)).siteMean s = truncMeanOf ξ P 1 ∧
      (P.bind (jumpMeasure fun t ω ↦ (Set.Ici s).indicator (fun _ ↦ ξ ω) t)).siteSpread s =
        unitTruncVariance ξ P + P {ω | 1 < ‖ξ ω‖} := by
  exact Kallenberg.Internal.LevyProcesses.siteMean_and_siteSpread_bind_jumpMeasure hs hξ

/-- Check of `IsCompensatedJumpIntegral`: if there are no fixed sites, the elementary integrals are
the processes `Y^r` before Proposition 16.4 of [kallenberg2021], with the jumps `|x| > r`, and the
limit is as `r → 0`. -/
theorem isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty {Z : ℝ≥0 → Ω → E}
    {η : Ω → Measure (ℝ≥0 × JumpVector E)} (h : (P.bind η).fixedSites = ∅) :
    IsCompensatedJumpIntegral Z η P ↔ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) ∧ ∀ t, TendstoInMeasure P
      (fun (r : ℝ) ω ↦ compensatedJumpSum (η ω) (P.bind η) (jumpsAbove E r) t) (𝓝[>] 0) (Z t) := by
  exact Kallenberg.Internal.LevyProcesses.isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty h

/-- Check of `IsContinuousGaussianAdditive`: a linear image of a Brownian motion is a continuous,
centered Gaussian process with independent increments. -/
theorem isContinuousGaussianAdditive_of_isBrownianVec [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (σ' : Matrix (Fin d) (Fin d) ℝ) :
    IsContinuousGaussianAdditive (fun t ω ↦ Matrix.toEuclideanLin σ' (B t ω)) P := by
  exact Kallenberg.Internal.LevyProcesses.isContinuousGaussianAdditive_of_isBrownianVec hB σ'

/-- Check of `IsExtendedSubordinator`: a subordinator with almost surely non-decreasing,
right-continuous paths is an extended subordinator, with killing rate `0`. -/
theorem isExtendedSubordinator_of_isSubordinator [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) :
    IsExtendedSubordinator (fun t ω ↦ ENNReal.ofReal (Y t ω)) P := by
  exact Kallenberg.Internal.LevyProcesses.isExtendedSubordinator_of_isSubordinator hY hmono hright

/-- Check of `IsStrictlyStable`: a Brownian motion is strictly `2`-stable. The process `t` is
strictly `1`-stable. -/
theorem isStrictlyStable_two_of_isBrownianReal [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsStrictlyStable B 2 P ∧ IsStrictlyStable (fun t (_ : Ω) ↦ (t : ℝ)) 1 P := by
  exact Kallenberg.Internal.LevyProcesses.isStrictlyStable_two_of_isBrownianReal hB

/-- Check of `stableLevyMeasure`: it is a Lévy measure iff `0 < p < 2`, apart from the zero measure.
-/
theorem isLevyMeasure_stableLevyMeasure_iff (p : ℝ) {cpos cneg : ℝ≥0} (hc : 0 < cpos ∨ 0 < cneg) :
    (stableLevyMeasure p cpos cneg).IsLevyMeasure ↔ 0 < p ∧ p < 2 := by
  exact Kallenberg.Internal.LevyProcesses.isLevyMeasure_stableLevyMeasure_iff p hc

/-- Check of `Measure.randomizedClock`: for a measure without atoms it is `μ (0, t]`, for all
weights. For a unit mass at `s` with weight `ρ_s = 1 - u`, it is `0` before `s` and `-log u` from
`s` on, where `-log u` is `∞` for `u ≤ 0`. -/
theorem randomizedClock_of_diffuse_and_dirac {μ : Measure ℝ≥0} (hμ : ∀ s, μ {s} = 0) (ρ : ℝ≥0 → ℝ) {s : ℝ≥0} (hs : 0 < s)
    {u : ℝ} (hρ : ρ s = 1 - u) (t : ℝ≥0) :
    Measure.randomizedClock μ ρ t = μ (Set.Ioc 0 t) ∧
      Measure.randomizedClock (Measure.dirac s) ρ t = if s ≤ t then ENNReal.negLog u else 0 := by
  exact Kallenberg.Internal.LevyProcesses.randomizedClock_of_diffuse_and_dirac hμ ρ hs hρ t

end Checks

end Kallenberg

