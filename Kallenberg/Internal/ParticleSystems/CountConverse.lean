/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.Basic
import Kallenberg.PointProcesses.DefinitionChecks

/-! # Auxiliary results: Continuity sets and scalar Poisson necessity

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.CountConverse

variable {S Ω Ω' : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S} {ζ : Ω' → Measure S} {lam : Measure S}
  [lam.IsBoundedlyFinite]

/-- If the counts of a null array of point processes on a bounded measurable set `B` converge in
distribution to the counts of a Poisson process with boundedly finite intensity `lam`, then the
single-hit and multiple-hit probabilities have the Poisson limits. -/
theorem counts (hn : IsNullRandomMeasureArray ξ P) (hx : ∀ n j, IsPointProcess (ξ n j) P)
    (hz : IsPoissonProcess ζ lam P') {B : Set S} (hm : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hd : TendstoInDistribution (fun n ω ↦ (Measure.sum fun j ↦ ξ n j ω) B) atTop (fun ω ↦ ζ ω B) (fun _ ↦ P) P') :
    Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω B = 1}) atTop (𝓝 (lam B)) := by
  let X : (n : ℕ) → ι n → Ω → ℕ := fun n j ω ↦ ⌊(ξ n j ω B).toReal⌋₊
  let Y : Ω' → ℕ := fun ω ↦ ⌊(ζ ω B).toReal⌋₊
  -- Each term is, almost surely, the natural number giving its mass on `B`.
  have hX_eq : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω B = ((X n j ω : ℕ) : ℝ≥0∞) := by
    intro n j
    filter_upwards [(hx n j).ae_isPointMeasure] with ω hω
    obtain ⟨k, hk⟩ := hω B hm hb
    have hXk : X n j ω = k := by simp [X, hk]
    rw [hk, hXk]
  -- The array of integer masses on `B` is a null array in the sense of Chapter 6.
  have hX_meas : ∀ n j, Measurable (fun ω ↦ ((X n j ω : ℕ) : ℝ)) := by
    intro n j
    have h1 : Measurable (fun ω ↦ ⌊(ξ n j ω B).toReal⌋₊) :=
      Measurable.nat_floor (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hm).comp (hx n j).measurable))
    exact (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp h1
  have hX_indep : ∀ n, iIndepFun (fun j ω ↦ ((X n j ω : ℕ) : ℝ)) P := by
    intro n
    have hg : Measurable (fun μ : Measure S ↦ (⌊(μ B).toReal⌋₊ : ℝ)) := by
      have h1 : Measurable (fun μ : Measure S ↦ ⌊(μ B).toReal⌋₊) :=
        Measurable.nat_floor (ENNReal.measurable_toReal.comp (Measure.measurable_coe hm))
      exact (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp h1
    exact (hn.iIndepFun_row n).comp (fun _ ↦ fun μ : Measure S ↦ (⌊(μ B).toReal⌋₊ : ℝ)) (fun _ ↦ hg)
  have hX_li : ∀ n j, ∫⁻ ω, min ‖((X n j ω : ℕ) : ℝ)‖ₑ 1 ∂P = ∫⁻ ω, min (ξ n j ω B) 1 ∂P := by
    intro n j
    refine lintegral_congr_ae ?_
    filter_upwards [hX_eq n j] with ω hω
    rw [hω]
    congr 1
    rw [← ENNReal.toReal_natCast, Real.enorm_toReal (by simp)]
  have hX_null : IsNullArray (fun n j ω ↦ ((X n j ω : ℕ) : ℝ)) P := by
    refine ⟨hX_meas, hX_indep, ?_⟩
    have hbase := hn.tendsto_iSup_lintegral B hm hb
    have hfun : (fun n ↦ ⨆ j, ∫⁻ ω, min ‖((X n j ω : ℕ) : ℝ)‖ₑ 1 ∂P) =
        (fun n ↦ ⨆ j, ∫⁻ ω, min (ξ n j ω B) 1 ∂P) := by
      funext n
      exact iSup_congr (hX_li n)
    rwa [hfun]
  -- The law of the Poisson counts on `B`, read as natural numbers.
  have hlam_fin : lam B ≠ ∞ := ne_of_lt ((Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := lam) hb))
  let g : ℝ≥0∞ → ℕ := fun x ↦ ⌊x.toReal⌋₊
  have hg : Measurable g := Measurable.nat_floor ENNReal.measurable_toReal
  have hcast : Measurable (fun n : ℕ ↦ (n : ℝ≥0∞)) := measurable_of_countable _
  have hg_law : HasLaw g (poissonMeasure (lam B).toNNReal)
      ((poissonMeasure (lam B).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg hcast]
    have hcomp : g ∘ (fun n : ℕ ↦ (n : ℝ≥0∞)) = id := by
      funext n
      simp [g]
    rw [hcomp, Measure.map_id]
  have hlawY : HasLaw Y (poissonMeasure (lam B).toNNReal) P' :=
    hg_law.comp (hz.hasLaw_apply B hm hlam_fin)
  have hY_meas : Measurable Y :=
    (Measurable.nat_floor (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hm).comp hz.measurable)))
  -- Rewrite the convergence in distribution of the row counts.
  have hXY : ∀ n, (fun ω ↦ (Measure.sum fun j ↦ ξ n j ω) B) =ᵐ[P]
      (fun ω ↦ ∑' j, ((X n j ω : ℕ) : ℝ≥0∞)) := by
    intro n
    have hrow : ∀ᵐ ω ∂P, ∀ j : ι n, ξ n j ω B = ((X n j ω : ℕ) : ℝ≥0∞) :=
      ae_all_iff.2 (hX_eq n)
    filter_upwards [hrow] with ω hω
    rw [Measure.sum_apply _ hm]
    exact tsum_congr hω
  have hz_pt : IsPointProcess ζ P' := isPointProcess_of_isPoissonProcess hz
  have hZT : (fun ω ↦ ζ ω B) =ᵐ[P'] (fun ω ↦ ((Y ω : ℕ) : ℝ≥0∞)) := by
    filter_upwards [hz_pt.ae_isPointMeasure] with ω hω
    obtain ⟨k, hk⟩ := hω B hm hb
    have hYk : Y ω = k := by simp [Y, hk]
    rw [hk, hYk]
  have hd' : TendstoInDistribution (fun n ω ↦ ∑' j, ((X n j ω : ℕ) : ℝ≥0∞)) atTop
      (fun ω ↦ ((Y ω : ℕ) : ℝ≥0∞)) (fun _ ↦ P) P' :=
    TendstoInDistribution.congr hXY hZT hd
  -- Apply Theorem 6.7 to the integer array.
  obtain ⟨h1, h2⟩ := (Kallenberg.tendstoInDistribution_poisson_iff (ξ := X) hX_null hY_meas hlawY).1 hd'
  -- Transport the two probabilities back to the extended masses.
  have hZ1 : ∀ n, ∑' j, P {ω | 1 < ξ n j ω B} = ∑' j, P {ω | 1 < X n j ω} := by
    intro n
    refine tsum_congr fun j ↦ ?_
    refine measure_congr ?_
    filter_upwards [hX_eq n j] with ω hω
    rw [hω]
    have hlt : (1 : ℝ≥0∞) < ((X n j ω : ℕ) : ℝ≥0∞) ↔ 1 < X n j ω := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact_mod_cast Iff.rfl
    exact propext hlt
  have hZ2 : ∀ n, ∑' j, P {ω | ξ n j ω B = 1} = ∑' j, P {ω | X n j ω = 1} := by
    intro n
    refine tsum_congr fun j ↦ ?_
    refine measure_congr ?_
    filter_upwards [hX_eq n j] with ω hω
    rw [hω]
    have heq : ((X n j ω : ℕ) : ℝ≥0∞) = 1 ↔ X n j ω = 1 := by
      rw [← ENNReal.coe_natCast, ENNReal.coe_eq_one]
      exact_mod_cast Iff.rfl
    exact propext heq
  refine ⟨?_, ?_⟩
  · have hfun : (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) =
        (fun n ↦ ∑' j, P {ω | 1 < X n j ω}) := funext hZ1
    rwa [hfun]
  · have hfun : (fun n ↦ ∑' j, P {ω | ξ n j ω B = 1}) =
        (fun n ↦ ∑' j, P {ω | X n j ω = 1}) := funext hZ2
    rw [hfun]
    simpa only [ENNReal.coe_toNNReal hlam_fin] using h2

end Kallenberg.Internal.ParticleSystems.CountConverse
