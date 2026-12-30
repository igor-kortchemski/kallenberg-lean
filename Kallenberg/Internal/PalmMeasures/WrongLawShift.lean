/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.CircleLattice
import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: Positive shift misses the Palm atom

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- A counterexample for the reading of [kallenberg2021], Theorem 31.8 (ii), with the shift `θ_x`,
even under joint ergodicity. In the example of `exists_not_tendstoInMeasure_average_vadd_point`, the
averaged law of `η` with `θ_x` has no mass at `0` for every weight function, and the modified Palm
law of `η` is unit mass at `0`. Thus `ν_n`, the averaged law given by its integrals, does not
converge to that law in total variation. -/
theorem exists_not_tendsto_etvDist_average_vadd_point :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧
        ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) × T → _)
          (P.map fun ω ↦ (ξ ω, η ω)) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧
        ∀ (p : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ≥0) (ν : ℕ → Measure T), (∀ n, IsWeightFunction (p n)) →
          (∀ n, ∀ f : T → ℝ≥0∞, Measurable f →
            ∫⁻ t, f t ∂ν n = ∫⁻ ω, (∫⁻ x, p n x ∂ξ ω)⁻¹ * ∫⁻ x, p n x * f (x +ᵥ η ω) ∂ξ ω ∂P) →
          ¬ Tendsto (fun n ↦ etvDist (ν n) ((modifiedPalmDistribution ξ η P).map Prod.snd)) atTop (𝓝 0) := by
  classical
  obtain ⟨T, mT, hSB, hAct, hMV, ξ, η, hprob, hrand, hη, _, herg, hsample, hpalm, _, _, hae⟩ :=
    CircleLattice.exampleLaw
  let wrongLawShiftMeasurableSpace : MeasurableSpace T := mT
  let wrongLawShiftStandardBorel : StandardBorelSpace T := hSB
  let wrongLawShiftAddAction : AddAction (EuclideanSpace ℝ (Fin 1)) T := hAct
  let wrongLawShiftMeasurableVAdd : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T := hMV
  let P : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞ := by
    filter_upwards [hsample] with ω hω
    rw [hω]
    exact ⟨by simp, by simp⟩
  refine ⟨T, mT, hSB, hAct, hMV, ℝ, inferInstance, P, ξ, η, ?_⟩
  refine ⟨hprob, hrand, hη, herg, hpos, ?_⟩
  intro p ν _ hν
  have hν_singleton : ∀ n, ν n {η 0} = 0 := by
    intro n
    let f : T → ℝ≥0∞ := ({η 0} : Set T).indicator (1 : T → ℝ≥0∞)
    have hfm : Measurable f := by
      dsimp only [f]
      exact measurable_const.indicator (measurableSet_singleton (η 0))
    have hf_eq : f = ({η 0} : Set T).indicator (1 : T → ℝ≥0∞) := rfl
    have hleft : ν n {η 0} = ∫⁻ t, f t ∂ν n := by
      rw [hf_eq, lintegral_indicator_one (measurableSet_singleton (η 0))]
    rw [hleft, hν n f hfm]
    have hcongr : (fun ω ↦ (∫⁻ x, p n x ∂ξ ω)⁻¹ *
        ∫⁻ x, p n x * f (x +ᵥ η ω) ∂ξ ω) =ᵐ[P] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hae] with ω hω
      have hzero : ∫⁻ x, p n x * f (x +ᵥ η ω) ∂ξ ω = 0 := by
        have hg : (fun x ↦ p n x * f (x +ᵥ η ω)) =ᵐ[ξ ω] fun _ ↦ (0 : ℝ≥0∞) := by
          filter_upwards [hω] with x hx
          have hx' : x +ᵥ η ω ∉ ({η 0} : Set T) := by
            simpa using hx
          have hf0 : f (x +ᵥ η ω) = 0 := by
            dsimp only [f]
            exact Set.indicator_of_notMem hx' (1 : T → ℝ≥0∞)
          rw [hf0, mul_zero]
        rw [lintegral_congr_ae hg]
        simp
      rw [hzero, mul_zero]
    exact (lintegral_congr_ae hcongr).trans (by simp)
  have hν_univ : ∀ n, ν n Set.univ ≤ 1 := by
    intro n
    have h := hν n (fun _ : T ↦ (1 : ℝ≥0∞)) measurable_const
    calc
      ν n Set.univ = ∫⁻ t, (1 : ℝ≥0∞) ∂ν n := (lintegral_one (μ := ν n)).symm
      _ = ∫⁻ ω, (∫⁻ x, p n x ∂ξ ω)⁻¹ * ∫⁻ x, p n x * (1 : ℝ≥0∞) ∂ξ ω ∂P := h
      _ = ∫⁻ ω, (∫⁻ x, p n x ∂ξ ω)⁻¹ * ∫⁻ x, p n x ∂ξ ω ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            have hB : ∫⁻ x, p n x * (1 : ℝ≥0∞) ∂ξ ω = ∫⁻ x, p n x ∂ξ ω :=
              lintegral_congr fun x ↦ by simp
            rw [hB]
      _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ ENNReal.inv_mul_le_one _
      _ = 1 := by rw [lintegral_one, hprob.measure_univ]
  have hdirac : (modifiedPalmDistribution ξ η P).map Prod.snd = Measure.dirac (η 0) := by
    rw [hpalm]
    simpa using Measure.map_dirac' measurable_snd (ξ 0, η 0)
  have hdist_ge_one : ∀ n, (1 : ℝ≥0∞) ≤
      etvDist (ν n) ((modifiedPalmDistribution ξ η P).map Prod.snd) := by
    intro n
    have wrongLawShiftFiniteMeasure : IsFiniteMeasure (ν n) :=
      ⟨lt_of_le_of_lt (hν_univ n) ENNReal.one_lt_top⟩
    rw [hdirac]
    calc
      (1 : ℝ≥0∞) = (Measure.dirac (η 0)) {η 0} := by simp
      _ ≤ (ν n) {η 0} + etvDist (Measure.dirac (η 0)) (ν n) :=
            Kallenberg.Internal.Measure.apply_le_add_etvDist (measurableSet_singleton (η 0))
      _ = etvDist (Measure.dirac (η 0)) (ν n) := by rw [hν_singleton n, zero_add]
      _ = etvDist (ν n) (Measure.dirac (η 0)) := etvDist_comm _ _
  intro hlim
  have hlt : ∀ᶠ n in atTop, etvDist (ν n) ((modifiedPalmDistribution ξ η P).map Prod.snd) < 1 :=
    (tendsto_order.1 hlim).2 1 (by simp)
  obtain ⟨n, hn⟩ := hlt.exists
  exact (not_lt_of_ge (hdist_ge_one n)) hn

end Kallenberg.Internal.PalmMeasures
