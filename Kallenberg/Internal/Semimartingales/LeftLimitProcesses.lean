/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Compensator.PredictableTimes

/-! # The process of left limits

Measurability and regularity of the left-continuous process `X₋` of the left limits of a process
`X`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Indistinguishable processes have indistinguishable processes of left limits. -/
theorem indistinguishable_leftLimProcess {E : Type*} [TopologicalSpace E]
    {X Y : ℝ≥0 → Ω → E} (hXY : Indistinguishable P X Y) :
    Indistinguishable P (leftLimProcess X) (leftLimProcess Y) := by
  filter_upwards [hXY] with ω hω
  intro t
  have hfun : (fun s ↦ X s ω) = fun s ↦ Y s ω := funext hω
  simp only [leftLimProcess, hfun]

/-- The left limit at a time `t > 0` is `𝓕 t`-strongly measurable if the variables up to time `t`
are and the left limit exists for every outcome. -/
theorem stronglyMeasurable_leftLim_apply {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ≥0 → Ω → E} {t : ℝ≥0} (ht : 0 < t)
    (hY : ∀ s ≤ t, StronglyMeasurable[𝓕 t] (Y s))
    (hlim : Tendsto (fun s ↦ Y s) (𝓝[<] t)
      (𝓝 (fun ω ↦ Function.leftLim (fun s ↦ Y s ω) t))) :
    StronglyMeasurable[𝓕 t] (fun ω ↦ Function.leftLim (fun s ↦ Y s ω) t) := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  let f : ℝ≥0 → Ω → E := fun s ↦ if hs : s ≤ t then Y s else Y 0
  have hf : ∀ s, StronglyMeasurable[𝓕 t] (f s) := by
    intro s
    by_cases hs : s ≤ t
    · simpa [f, hs] using hY s hs
    · simpa [f, hs] using hY 0 zero_le
  have hlim' : Tendsto f (𝓝[<] t)
      (𝓝 (fun ω ↦ Function.leftLim (fun s ↦ Y s ω) t)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := le_of_lt hs
    simp [f, hst]
  exact stronglyMeasurable_of_tendsto (𝓝[<] t) hf hlim'

/-- A càdlàg process adapted to a filtration has a strongly adapted left-limit process. -/
theorem stronglyAdapted_leftLimProcess {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ≥0 → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω) :
    StronglyAdapted 𝓕 (leftLimProcess Y) := by
  intro t
  by_cases ht : t = 0
  · subst t
    have hfun : leftLimProcess Y 0 = Y 0 := by
      funext ω
      exact leftLim_eq_of_isBot (f := fun s ↦ Y s ω) (a := (0 : ℝ≥0)) (fun b ↦ bot_le)
    rw [hfun]
    exact hY 0
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    exact stronglyMeasurable_leftLim_apply (𝓕 := 𝓕) htpos
      (fun s hs ↦ hY.stronglyMeasurable_le hs)
      (tendsto_pi_nhds.2 fun ω ↦ (hYcad ω).tendsto_nhdsLT_leftLim t)

/-- The left-limit process of a càdlàg process is left-continuous. -/
theorem isLeftContinuous_leftLimProcess {E : Type*} [TopologicalSpace E] [T3Space E]
    {Y : ℝ≥0 → Ω → E} (hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω) :
    ∀ ω, IsLeftContinuous fun t ↦ leftLimProcess Y t ω := by
  intro ω t
  exact continuousWithinAt_Iio_iff_Iic.mpr
    (continuousWithinAt_leftLim_Iic ((hYcad ω).tendsto_nhdsLT_leftLim t))

/-- For a càdlàg process, the left-limit process is strongly predictable. -/
theorem isStronglyPredictable_leftLimProcess {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [T3Space E]
    {Y : ℝ≥0 → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω) :
    IsStronglyPredictable 𝓕 (leftLimProcess Y) :=
  Kallenberg.isStronglyPredictable_of_isLeftContinuous
    (stronglyAdapted_leftLimProcess hY hYcad) (isLeftContinuous_leftLimProcess hYcad)

end Kallenberg.Internal.Semimartingales
