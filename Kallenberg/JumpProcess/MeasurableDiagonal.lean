/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BackwardEquation
public import Kallenberg.JumpProcess.DiagonalJumpProcesses

/-! # Optional rate kernels on spaces with a measurable diagonal

[kallenberg2021], 13.9.

The backward equation of Theorem 13.9 is proved from a rate kernel with an optional first jump. Such
a kernel is obtained here from a pure jump-type family on every measurable space whose diagonal is
measurable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe v

namespace Kallenberg

/-- Around [kallenberg2021], Theorem 13.9: if the diagonal of `S × S` is measurable, the rate kernel
of a pure jump-type family is a rate kernel with an optional first jump. On standard Borel spaces,
see `Kallenberg.hasOptionalRateKernel_of_hasRateKernel`. -/
theorem hasOptionalRateKernel_of_hasRateKernel_of_measurableEq {S : Type v} [MeasurableSpace S]
    [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) : HasOptionalRateKernel.{v, v} μ α := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  have hXm := Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S)
  have hsing : ∀ x : S, MeasurableSet ({x} : Set S) := measurableSet_singleton
  refine ⟨hQ.isTransitionSemigroup, fun x => ?_⟩
  refine ⟨PureJumpPath S, inferInstance, Q x,
    Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) hXm,
    fun t y => y.1 t, fun y => jumpTime y.1 1, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
      (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) (μ := fun s t => μ (t - s)) hXm ?_
    simpa using (hQ.isPathLaw x).hasTransitionKernels
  · have h1 : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
      have : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = ((Q x).map fun y => y.1 0) {x}ᶜ := by
        rw [Measure.map_apply (hXm 0) (hsing x).compl]; rfl
      rw [this, Kallenberg.Internal.JumpProcess.map_apply_zero_of_isPureJumpFamily hQ x,
        Measure.dirac_apply' _ (hsing x).compl]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
    exact ⟨not_not.1 hy, y.2, rfl⟩
  · have hXad : Adapted (Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) hXm)
        (fun t y => y.1 t) := (Kallenberg.Internal.Markov.Filtration_induced_le_iff hXm).1 le_rfl
    exact Kallenberg.Internal.JumpProcess.isStoppingTime_jumpTime_of_measurableEq hXad (fun y => y.2) 1
  · intro B hB
    rw [hαeq x B hB]
    simp only [holdingRate]
    congr 2
    ext y
    constructor
    · rintro ⟨t, ht, hyt⟩
      refine ⟨by rw [ht]; exact WithTop.coe_ne_top, ?_⟩
      rw [show (jumpTime y.1 1).untopD (0 : ℝ≥0) = t by rw [ht]; exact WithTop.untopD_coe 0 t]
      exact hyt
    · rintro ⟨hne, hmem⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
      refine ⟨t, ht.symm, ?_⟩
      rwa [show (jumpTime y.1 1).untopD (0 : ℝ≥0) = t by rw [← ht]; exact WithTop.untopD_coe 0 t] at hmem

end Kallenberg
