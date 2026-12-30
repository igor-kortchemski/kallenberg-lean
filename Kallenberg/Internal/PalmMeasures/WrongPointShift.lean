/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.CircleLattice
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Positive shift fails for the circle mark

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- A counterexample for the reading of [kallenberg2021], Theorem 31.6 (ii), with the shift `θ_x` in
the point averages, even under joint ergodicity. Take the circle `T = ℝ/ℤ`, let `η` be uniform on
`T`, and let `ξ` count the real numbers in the class `η`, as in
`exists_isModifiedPalmVersion_forall_not_identDistrib_vadd`. Let `f` be the indicator of `{0}`. At a
point `x` of `ξ`, the class of `x + η` is `2 η`, which is almost surely not `0`, so the point
average is almost surely `0` for every weight function `p_n`. The modified Palm version has
`η' = 0`, so `E f(η') = 1`. -/
theorem exists_not_tendstoInMeasure_average_vadd_point :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T) (f : T → ℝ),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧
        ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) × T → _)
          (P.map fun ω ↦ (ξ ω, η ω)) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ Measurable f ∧ (∀ t, |f t| ≤ 1) ∧
        ∀ p : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ≥0, (∀ n, IsWeightFunction (p n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (x +ᵥ η ω) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
            fun _ ↦ ∫ z, f z.2 ∂(modifiedPalmDistribution ξ η P) := by
  classical
  obtain ⟨T, mT, hSB, hAct, hMV, ξ, η, hprob, hrand, hηm, _hstat, herg, hsample, hpalm, _hver, _hatom, hae⟩ :=
    CircleLattice.exampleLaw
  let nodeMeasurableSpaceT : MeasurableSpace T := mT
  let nodeStandardBorelSpaceT : StandardBorelSpace T := hSB
  let nodeAddActionT : AddAction (EuclideanSpace ℝ (Fin 1)) T := hAct
  let nodeMeasurableVAdd₂T : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T := hMV
  let P : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico 0 1)
  let f : T → ℝ := Set.indicator ({η 0} : Set T) fun _ ↦ (1 : ℝ)
  have hfmeas : Measurable f := by
    dsimp [f]
    exact measurable_const.indicator (measurableSet_singleton (η 0))
  refine ⟨T, mT, hSB, hAct, hMV, ℝ, inferInstance, P, ξ, η, f, ?_, ?_, ?_, ?_, ?_, hfmeas, ?_, ?_⟩
  · exact hprob
  · exact hrand
  · exact hηm
  · exact herg
  · filter_upwards [hsample] with ω hω
    rw [hω]
    norm_num
  · intro t
    dsimp [f]
    by_cases ht : t = η 0
    · rw [Set.indicator_of_mem (by simpa using ht), abs_one]
    · rw [Set.indicator_of_notMem (by simpa using ht), abs_zero]
      norm_num
  · intro p _hp hconv
    have hint : (∫ z, f z.2 ∂(modifiedPalmDistribution ξ η P)) = 1 := by
      rw [hpalm]
      have hfm : StronglyMeasurable (fun z : Measure (EuclideanSpace ℝ (Fin 1)) × T ↦ f z.2) :=
        (hfmeas.comp measurable_snd).stronglyMeasurable
      rw [integral_dirac' _ _ hfm]
      dsimp [f]
      exact Set.indicator_of_mem (Set.mem_singleton (η 0)) _
    rw [hint] at hconv
    obtain ⟨ns, _hns_strict, hns⟩ := hconv.exists_seq_tendsto_ae
    have hboth : ∀ᵐ ω ∂P, (∀ᵐ x ∂ξ ω, x +ᵥ η ω ≠ η 0) ∧
        Tendsto (fun i ↦ ⨍ x, f (x +ᵥ η ω) ∂(ξ ω).withDensity fun x ↦ (p (ns i) x : ℝ≥0∞)) atTop (𝓝 (1 : ℝ)) :=
      hae.and hns
    obtain ⟨ω₀, hω₀_supp, hω₀_tendsto⟩ := hboth.exists
    have havg_zero : ∀ (q : EuclideanSpace ℝ (Fin 1) → ℝ≥0),
        (⨍ x, f (x +ᵥ η ω₀) ∂((ξ ω₀).withDensity fun x ↦ (q x : ℝ≥0∞))) = 0 := by
      intro q
      have h_ae : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x +ᵥ η ω₀)) =ᵐ[ξ ω₀] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hω₀_supp] with x hx
        dsimp [f]
        exact Set.indicator_of_notMem (by simpa using hx) _
      have h_ae' : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x +ᵥ η ω₀)) =ᵐ[(ξ ω₀).withDensity fun x ↦ (q x : ℝ≥0∞)] (fun _ ↦ (0 : ℝ)) :=
        (withDensity_absolutelyContinuous (ξ ω₀) fun x ↦ (q x : ℝ≥0∞)).ae_eq h_ae
      rw [average_congr h_ae', average_zero]
    have hzero : (fun i : ℕ ↦ ⨍ x, f (x +ᵥ η ω₀) ∂(ξ ω₀).withDensity fun x ↦ (p (ns i) x : ℝ≥0∞)) = fun _ ↦ (0 : ℝ) := by
      funext i
      exact havg_zero (p (ns i))
    rw [hzero] at hω₀_tendsto
    exact one_ne_zero (tendsto_nhds_unique hω₀_tendsto tendsto_const_nhds)

end Kallenberg.Internal.PalmMeasures
