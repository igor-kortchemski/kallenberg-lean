/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion

import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.InfinitelyDivisible.LevyKhinchin
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.Internal.LevyProcesses.EuclideanLine
import Kallenberg.LevyProcesses.StableProcesses
public import Kallenberg.Internal.LevyProcesses.BrownianPassageTimes
import all Kallenberg.Internal.LevyProcesses.BrownianPassageTimes
import Kallenberg.Internal.LocalTime.BrownianSupport
import Kallenberg.Internal.LocalTime.ExcursionKilling
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Identify the half-stable measure

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

private lemma stableLevyMeasure_half_map_ofReal (c : ℝ≥0) :
    (stableLevyMeasure (1 / 2) c 0).map ENNReal.ofReal =
      (lebesgueNNReal.withDensity fun r : ℝ≥0 ↦
        ENNReal.ofReal ((c : ℝ) * (r : ℝ) ^ (-(3 / 2) : ℝ))).map ((↑) : ℝ≥0 → ℝ≥0∞) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((c : ℝ) * x ^ (-(3 / 2) : ℝ))
  let F : ℝ≥0 → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((c : ℝ) * (r : ℝ) ^ (-(3 / 2) : ℝ))
  rw [Kallenberg.Internal.LevyProcesses.stableLevyMeasure_half_eq, restrict_Ioi_eq_restrict_Ici]
  ext A hA
  have hpre : MeasurableSet (ENNReal.ofReal ⁻¹' A) := ENNReal.measurable_ofReal hA
  have hpreCoe : MeasurableSet (((↑) : ℝ≥0 → ℝ≥0∞) ⁻¹' A) := measurable_coe_nnreal_ennreal hA
  rw [Measure.map_apply ENNReal.measurable_ofReal hA, withDensity_apply _ hpre,
    Measure.restrict_restrict hpre, ← setLIntegral_indicator (t := Set.Ici (0 : ℝ)) hpre g]
  rw [Measure.map_apply measurable_coe_nnreal_ennreal hA, withDensity_apply _ hpreCoe,
    ← lintegral_indicator hpreCoe,
    Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral_toNNReal]
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  have hcoe : ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal x hx0]
  have hFx : F x.toNNReal = g x := by
    simp only [F, g]
    rw [Real.coe_toNNReal x hx0]
  change (ENNReal.ofReal ⁻¹' A).indicator g x =
    (ENNReal.ofNNReal ⁻¹' A).indicator F x.toNNReal
  by_cases hmem : ENNReal.ofReal x ∈ A
  · have hmemCoe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ∈ A := by rwa [hcoe]
    rw [Set.indicator_of_mem (Set.mem_preimage.2 hmem),
      Set.indicator_of_mem (Set.mem_preimage.2 hmemCoe), hFx]
  · have hmemCoe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ∉ A := by rwa [hcoe]
    rw [Set.indicator_of_notMem (fun h ↦ hmem (Set.mem_preimage.1 h)),
      Set.indicator_of_notMem (fun h ↦ hmemCoe (Set.mem_preimage.1 h))]

private lemma excursionLength_restrict_toReal_eq_stableLevyMeasure
    {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) :
    (ν.map (CadlagPath.excursionLength 0)) {∞} = 0 ∧
      (((ν.map (CadlagPath.excursionLength 0)).restrict {∞}ᶜ).map ENNReal.toReal) =
        stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0 := by
  rcases hν with ⟨Ω, m, P, 𝓕, X, L, c, hP, h𝓕rc, h𝓕, hX, hL, hEL⟩
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hEL.exists_isExcursionPointProcess
  let : IsProbabilityMeasure P := hP
  let : 𝓕.IsRightContinuous := h𝓕rc
  have : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  let F : Ω → WithTop ℝ≥0 := firstExitTime B (Set.Iic (1 : ℝ))
  let Inv : Ω → WithTop ℝ≥0 := inverseRate L (((1 : ℝ≥0) : ℝ))
  let T : ℝ≥0 → Ω' → ℝ≥0∞ := fun s ω ↦ timeToENNReal (inverseRate L (s : ℝ) (π ω))
  let ρ : Measure ℝ≥0∞ := ν.map (CadlagPath.excursionLength 0)
  let g : WithTop ℝ≥0 → ℝ := fun x ↦ (((x.untopD 0 : ℝ≥0) : ℝ))
  have h0 : ∀ᵐ ω ∂P, (X ω).1 0 = 0 := hX.isBrownianReal.eval_zero_ae_eq_zero
  have hchar := Kallenberg.Internal.LocalTime.hasExtendedSubordinatorCharacteristics_inverseRate h0 hEL hξ
  obtain ⟨hρ0, Y, ζ, q, hρq, hk, hYchar⟩ := hchar
  have hstable := Kallenberg.Internal.LevyProcesses.isSubordinator_firstExitTime_of_isBrownianReal
    (B := B) hX.isBrownianReal (T := fun r ↦ firstExitTime B (Set.Iic (r : ℝ))) (fun r ↦ rfl)
  have hfinB : ∀ᵐ ω ∂P, F ω ≠ ⊤ := hstable.1.mono fun ω hω ↦ hω.1 1
  have hdist0 : IdentDistrib (inverseRate L (1 : ℝ)) F P P :=
    Kallenberg.Internal.LocalTime.inverse_one_law h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL
  have hdist : IdentDistrib Inv F P P := by
    simpa [Inv] using hdist0
  have hInvFin : ∀ᵐ ω ∂P, Inv ω ≠ ⊤ :=
    hdist.symm.ae_snd ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl) hfinB
  have hInvFin' : ∀ᵐ ω ∂P', Inv (π ω) ≠ ⊤ :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hInvFin
  have hT1fin : ∀ᵐ ω ∂P', T 1 ω ≠ ∞ := by
    filter_upwards [hInvFin'] with ω hω
    change timeToENNReal (Inv (π ω)) ≠ ∞
    cases h : Inv (π ω) with
    | top => exact absurd h hω
    | coe t => exact ENNReal.coe_ne_top
  have hgt1 : ∀ᵐ ω ∂P', ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    filter_upwards [hT1fin, hk.ae_eq] with ω hfin haeq
    by_contra hnot
    have hle : ζ ω ≤ ((1 : ℝ≥0) : ℝ≥0∞) := le_of_not_gt hnot
    have htop : T 1 ω = ∞ := (haeq 1).2 hle
    exact hfin htop
  have hmeasure : P' {ω | ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω} = 1 := by
    have hrestr : P'.restrict {ω | ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω} = P' := by
      apply Measure.restrict_eq_self_of_ae_mem
      exact hgt1
    calc P' {ω | ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω}
        = (P'.restrict {ω | ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω}) Set.univ := by
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ = P' Set.univ := congrArg (fun μ ↦ μ Set.univ) hrestr
      _ = 1 := measure_univ
  have hof : ENNReal.ofReal (Real.exp (-(q * (1 : ℝ≥0)))) = 1 := by
    rw [← hk.measure_lt 1]
    exact hmeasure
  have hexp : Real.exp (-(q * (1 : ℝ≥0))) = 1 := ENNReal.ofReal_eq_one.1 hof
  have hqreal : (q : ℝ) = 0 := by
    have h := (Real.exp_eq_one_iff (-(q * (1 : ℝ≥0)))).1 hexp
    simpa using h
  have hq0 : q = 0 := NNReal.coe_eq_zero.mp hqreal
  have hρtop : ρ {∞} = 0 := by
    change (ν.map (CadlagPath.excursionLength 0)) {∞} = 0
    rw [hρq, hq0]
    simp
  have hg : Measurable g := measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)
  have hπ := hξ.measurePreserving
  have hmapInvPi : P'.map (Inv ∘ π) = P.map Inv := by
    have hcomp : (P'.map π).map Inv = P'.map (Inv ∘ π) := by
      refine AEMeasurable.map_map_of_aemeasurable ?_ hπ.measurable.aemeasurable
      rw [hπ.map_eq]
      exact hdist.aemeasurable_fst
    rw [← hcomp, hπ.map_eq]
  have hdistLift : IdentDistrib (Inv ∘ π) F P' P :=
    ⟨hdist.aemeasurable_fst.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving,
      hdist.aemeasurable_snd, hmapInvPi.trans hdist.map_eq⟩
  have habit : IdentDistrib (g ∘ (Inv ∘ π)) (g ∘ F) P' P := hdistLift.comp hg
  have hUgF : P'.map (fun ω ↦ (((Inv (π ω)).untopD 0 : ℝ≥0) : ℝ)) =
      P.map (fun ω ↦ (((F ω).untopD 0 : ℝ≥0) : ℝ)) := by
    simpa [g, Function.comp_def] using habit.map_eq
  have hYeq : Y 1 =ᵐ[P'] (g ∘ (Inv ∘ π)) := by
    filter_upwards [hgt1, hk.ae_eq, hInvFin', hk.isSubordinator.nonneg 1] with ω hζ haeq hfin hnonneg
    have hT1 : T 1 ω = ENNReal.ofReal (Y 1 ω) := (haeq 1).1 hζ
    have hT1coe : T 1 ω = (((Inv (π ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) := by
      change timeToENNReal (Inv (π ω)) = _
      cases h : Inv (π ω) with
      | top => exact absurd h hfin
      | coe t => rfl
    have heq : ENNReal.ofReal (Y 1 ω) = (((Inv (π ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) :=
      hT1.symm.trans hT1coe
    have hcoe : (((Inv (π ω)).untopD 0 : ℝ≥0) : ℝ) = Y 1 ω := by
      have hof' : ENNReal.ofReal ((((Inv (π ω)).untopD 0 : ℝ≥0) : ℝ)) =
          ENNReal.ofReal (Y 1 ω) := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact heq.symm
      exact (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) hnonneg).1 hof'
    simpa [g, Function.comp_def] using hcoe.symm
  have hYlaw : P'.map (Y 1) = P.map (fun ω ↦ (((F ω).untopD 0 : ℝ≥0) : ℝ)) := by
    calc P'.map (Y 1) = P'.map (g ∘ (Inv ∘ π)) := Measure.map_congr hYeq
      _ = P.map (fun ω ↦ (((F ω).untopD 0 : ℝ≥0) : ℝ)) := hUgF
  have hchar_rho : HasNonnegCharacteristics (P.map (fun ω ↦ (((F ω).untopD 0 : ℝ≥0) : ℝ))) c
      ((ρ.restrict {∞}ᶜ).map ENNReal.toReal) := by
    rw [hYlaw] at hYchar
    exact hYchar
  have hstable_char : HasNonnegCharacteristics (P.map (fun ω ↦ (((F ω).untopD 0 : ℝ≥0) : ℝ))) 0
      (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0) := hstable.2.2.2
  rcases hchar_rho with ⟨Tρ, hTρdrift, hTρlevy, hTρorth⟩
  rcases hstable_char with ⟨Ts, hTsdrift, hTslevy, hTsorth⟩
  have hTeq : Tρ = Ts := ProbabilityTheory.HasOrthantCharacteristics.unique hTρorth hTsorth
  have hlevy_map : ((ρ.restrict {∞}ᶜ).map ENNReal.toReal).map toEuclideanOne =
      (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0).map toEuclideanOne := by
    rw [← hTρlevy, hTeq, hTslevy]
  have hρreal := Kallenberg.Internal.LevyProcesses.measurableEmbedding_toEuclideanOne.map_injective hlevy_map
  exact ⟨hρtop, hρreal⟩

/-- [kallenberg2021], proof of Theorem 29.15, check of the constant `(2 π)^{-1/2}`: the law of the
length under the normalized excursion law `ν` has the density `(2 π)^{-1/2} r^{-3/2}` on `(0, ∞)`.
This is the Lévy measure of Theorem 16.12. -/
theorem map_excursionLength_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) :
    ν.map (CadlagPath.excursionLength 0) =
      (lebesgueNNReal.withDensity fun r ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))).map ((↑) : ℝ≥0 → ℝ≥0∞) := by
  let ρ : Measure ℝ≥0∞ := ν.map (CadlagPath.excursionLength 0)
  have h := excursionLength_restrict_toReal_eq_stableLevyMeasure hν
  have hρtop : ρ {∞} = 0 := h.1
  have hρrestrict : ρ.restrict {∞}ᶜ = ρ := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact measure_eq_zero_iff_ae_notMem.1 hρtop
  have hρreal : ρ.map ENNReal.toReal =
      stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0 := by
    have h2ρ : (ρ.restrict {∞}ᶜ).map ENNReal.toReal =
        stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0 := h.2
    rwa [hρrestrict] at h2ρ
  have hρ_toReal_eq_ofReal : ρ.map (ENNReal.ofReal ∘ ENNReal.toReal) = ρ := by
    calc ρ.map (ENNReal.ofReal ∘ ENNReal.toReal) = ρ.map id := by
          apply Measure.map_congr
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρtop] with x hx
          exact ENNReal.ofReal_toReal (by simpa using hx)
      _ = ρ := Measure.map_id
  have hρ_ofReal : ρ = (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0).map ENNReal.ofReal := by
    calc ρ = ρ.map (ENNReal.ofReal ∘ ENNReal.toReal) := hρ_toReal_eq_ofReal.symm
      _ = (ρ.map ENNReal.toReal).map ENNReal.ofReal :=
          (Measure.map_map ENNReal.measurable_ofReal ENNReal.measurable_toReal).symm
      _ = (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0).map ENNReal.ofReal := by
          rw [hρreal]
  have hc : (((√(2 * Real.pi))⁻¹.toNNReal : ℝ≥0) : ℝ) = (√(2 * Real.pi))⁻¹ :=
    Real.coe_toNNReal _ (by positivity)
  have hmap := stableLevyMeasure_half_map_ofReal ((√(2 * Real.pi))⁻¹.toNNReal)
  simpa [ρ, hc] using hρ_ofReal.trans hmap

end Kallenberg.Internal.LocalTime
