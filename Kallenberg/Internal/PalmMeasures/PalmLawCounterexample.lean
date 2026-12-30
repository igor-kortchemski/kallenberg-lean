/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmKernelBasic
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # A counterexample for the Palm law at one point

Proof of the counterexample to Theorem 31.9 (ii), stated in
`Kallenberg.PalmMeasures.LocalPalmApproximation`: for the unit mass at a uniform point `U`, the Palm
law at `s` is the unit mass at `δ_s`, while the conditional laws given that `U` is in a small set
are diffuse. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- [kallenberg2021], Theorem 31.9 (ii), counterexample: if `ξ = δ_U`, with `U` uniform on `[0, 1]`,
then the total variation between the conditional law of `1_B ξ` given `ξ B = 1` and the Palm law of
`1_B ξ` at `s` is `2`, for almost every `s` and for all the sets `B ∋ s` of any dissection system.
The two laws are mutually singular: only the second one gives mass to the measures with an atom at
`s`. -/
theorem etvDist_cond_palmKernel_dirac_eq_two {I : ℕ → ℕ → Set ℝ} (hI : IsDissectionSystem I) {κ : Kernel ℝ (BoundedlyFiniteMeasure ℝ)}
    (hκ : IsPalmKernel κ (volume.restrict (Set.Icc 0 1)) (fun ω : ℝ ↦ Measure.dirac ω) (fun ω ↦ (Measure.dirac ω).boundedlyFiniteVersion)
      (volume.restrict (Set.Icc 0 1))) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ n j, s ∈ I n j →
      etvDist ((volume.restrict (Set.Icc (0 : ℝ) 1))[|{ω | Measure.dirac ω (I n j) = 1}].map fun ω ↦ (Measure.dirac ω).restrict (I n j))
        ((κ s).map fun μ : BoundedlyFiniteMeasure ℝ ↦ (μ : Measure ℝ).restrict (I n j)) = 2 := by
  have standardBorelTarget : StandardBorelSpace (BoundedlyFiniteMeasure ℝ) := standardBorelSpace_boundedlyFiniteMeasure
  have hversion : Measurable fun ω : ℝ ↦ (Measure.dirac ω).boundedlyFiniteVersion :=
    Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp Measure.measurable_dirac
  have hnull : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ n j, s ∈ I n j → volume.restrict (Set.Icc (0 : ℝ) 1) (I n j) ≠ 0 := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases h : volume.restrict (Set.Icc (0 : ℝ) 1) (I n j) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs hmem using absurd hmem hs
    · exact Eventually.of_forall fun _ _ ↦ h
  filter_upwards [ae_eq_dirac_of_isPalmKernel_dirac hversion hκ, hnull] with s hs hpos n j hsj
  have hB : MeasurableSet (I n j) := hI.measurableSet n j
  have hrestrict := Internal.InfinitelyDivisible.measurable_restrict_measure hB
  have hfirst : Measurable fun ω : ℝ ↦ (Measure.dirac ω).restrict (I n j) := hrestrict.comp Measure.measurable_dirac
  have hevent : {ω : ℝ | Measure.dirac ω (I n j) = 1} = I n j := by
    ext ω
    by_cases hω : ω ∈ I n j <;> simp [hω]
  have hsecond : (κ s).map (fun μ : BoundedlyFiniteMeasure ℝ ↦ (μ : Measure ℝ).restrict (I n j)) = Measure.dirac (Measure.dirac s) := by
    classical
    have hcoe : Measurable fun μ : BoundedlyFiniteMeasure ℝ ↦ (μ : Measure ℝ).restrict (I n j) :=
      hrestrict.comp BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    rw [hs, Measure.map_dirac' hcoe]
    exact congrArg Measure.dirac <| (congrArg (fun μ : Measure ℝ ↦ μ.restrict (I n j)) (Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac s)).trans
      ((restrict_dirac' hB).trans (ite_eq_left hsj))
  rw [hevent, hsecond]
  have probabilityCond : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1))[|I n j] := cond_isProbabilityMeasure (hpos n j hsj)
  have hatom : MeasurableSet {μ : Measure ℝ | μ {s} ≠ 0} :=
    (Measure.measurable_coe (measurableSet_singleton s)) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hsing : (volume.restrict (Set.Icc (0 : ℝ) 1))[|I n j].map (fun ω ↦ (Measure.dirac ω).restrict (I n j)) ⟂ₘ
      Measure.dirac (Measure.dirac s) := by
    refine ⟨{μ | μ {s} ≠ 0}, hatom, ?_, ?_⟩
    · rw [Measure.map_apply hfirst hatom]
      refine measure_mono_null (t := {s}) (fun ω hω ↦ ?_) (cond_absolutelyContinuous (measure_singleton s))
      by_contra hne
      refine hω (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq ?_) bot_le)
      rw [Measure.dirac_apply' ω (measurableSet_singleton s), Set.indicator_of_notMem hne]
    · rw [Measure.dirac_apply' _ hatom.compl]
      simp
  rw [etvDist_of_mutuallySingular hsing, Measure.map_apply hfirst MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ,
    one_add_one_eq_two]

end Kallenberg.Internal.PalmMeasures
