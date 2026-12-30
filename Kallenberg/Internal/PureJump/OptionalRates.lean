/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.OptionalJumpDefinitions
public import Kallenberg.Internal.JumpProcess.Paths

/-! # Optional rate kernels from rate kernels on standard Borel spaces

The canonical path laws on `PureJumpPath S` supply the optional realizations required by
`HasOptionalRateKernel`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe v

namespace Kallenberg.Internal.PureJump

/-- The natural filtration of the coordinate process on `PureJumpPath S`. -/
private noncomputable def coordinateFiltration (S : Type*) [MeasurableSpace S] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
  Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
    Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply

/-- The coordinate process on `PureJumpPath S` has transition kernels `μ` under the path law `Q x`,
for its induced filtration. -/
private theorem hasTransitionKernels_coordinateFiltration
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
      (coordinateFiltration S) (fun s t => μ (t - s)) (Q x) := by
  have : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
    (μ := fun s t => μ (t - s))
    (fun t => Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S) t) ?_
  have h := (hQ.isPathLaw x).hasTransitionKernels
  simpa [coordinateFiltration] using h

/-- Under `P_x`, a path of pure jump type starts at `x` almost surely. -/
private theorem ae_apply_zero_eq_of_isPureJumpFamily_of_standardBorel
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) : ∀ᵐ y ∂Q x, y.1 0 = x := by
  have hcomp : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
    have h1 : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} =
        ((Q x).map fun y => y.1 0) {x}ᶜ := by
      rw [Measure.map_apply (Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S) 0)
        (measurableSet_singleton x).compl]
      rfl
    rw [h1, Kallenberg.Internal.JumpProcess.map_apply_zero_of_isPureJumpFamily hQ x]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcomp] with y hy
  exact not_not.1 hy

/-- On a standard Borel space, the library's canonical-path rate-kernel notion supplies the optional
realizations required by `HasOptionalRateKernel`. -/
theorem hasOptionalRateKernel_of_hasRateKernel {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) : HasOptionalRateKernel.{v, v} μ α := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  refine ⟨hQ.isTransitionSemigroup, fun x => ?_⟩
  let Ω := PureJumpPath S
  let m : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Q x
  let 𝓕 : Filtration ℝ≥0 m := coordinateFiltration S
  let X : ℝ≥0 → Ω → S := fun t y => y.1 t
  let τ : Ω → WithTop ℝ≥0 := fun y => jumpTime y.1 1
  refine ⟨Ω, m, P, 𝓕, X, τ, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact hasTransitionKernels_coordinateFiltration hQ x
  · filter_upwards [ae_apply_zero_eq_of_isPureJumpFamily_of_standardBorel hQ x] with y hy
    exact ⟨hy, y.2, rfl⟩
  · have hXad : Adapted 𝓕 X :=
      (Kallenberg.Internal.Markov.Filtration_induced_le_iff
        (fun t => Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S) t)).1 le_rfl
    simpa [τ, X] using Kallenberg.Internal.JumpProcess.isStoppingTime_jumpTime hXad (fun y => y.2) 1
  · intro B hB
    rw [hαeq x B hB]
    have hset : {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} =
        {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤ ∧
          y.1 ((jumpTime y.1 1).untopD 0) ∈ B} := by
      ext y
      constructor
      · rintro ⟨t, ht, hyt⟩
        refine ⟨?_, ?_⟩
        · rw [ht]
          exact WithTop.coe_ne_top
        · have hun : (jumpTime y.1 1).untopD (0 : ℝ≥0) = t := by
            rw [ht]
            exact WithTop.untopD_coe (0 : ℝ≥0) t
          rwa [hun]
      · rintro ⟨hne, hmem⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        refine ⟨t, ht.symm, ?_⟩
        have hun : (jumpTime y.1 1).untopD (0 : ℝ≥0) = t := by
          rw [← ht]
          exact WithTop.untopD_coe (0 : ℝ≥0) t
        rwa [hun] at hmem
    rw [hset]
    simp only [holdingRate, Ω, P, τ, X]

end Kallenberg.Internal.PureJump
