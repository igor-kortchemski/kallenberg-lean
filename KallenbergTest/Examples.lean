/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import Kallenberg

/-! # Short uses of the library

Each example starts from a theorem of the library and derives a familiar consequence. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- Optional stopping: a nonnegative right-continuous martingale has the same mean at time `0` and at
a bounded optional time, in the form of the inequality `X 0 ≤ E (X τ | 𝓕_0)`. -/
example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hb : IsAEBoundedTime P τ) :
    ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X τ ω ∂P := by
  have h0 : IsStoppingTime 𝓕 (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 0
  obtain ⟨hint, hle⟩ := Kallenberg.submartingale_stoppedValue_min_le_condExp hX hrc h0 hτ hb
  have hmin : stoppedValue X (fun ω ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)) = X 0 := by
    ext ω; simp [stoppedValue]
  rw [hmin] at hle
  have hm : h0.ambientSpace ≤ m := fun A hA ↦ hA.1
  calc ∫ ω, X 0 ω ∂P ≤ ∫ ω, (P[stoppedValue X τ | h0.ambientSpace]) ω ∂P :=
        integral_mono_ae (hX.integrable 0) integrable_condExp hle
    _ = ∫ ω, stoppedValue X τ ω ∂P := integral_condExp hm

/-- Skorohod's coupling: convergence in distribution in a separable metric space is almost sure
convergence of suitable copies. -/
example {S : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace.SeparableSpace S] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} {Z : Ω → S} (hX : ∀ n, Measurable (X n))
    (hZ : Measurable Z) (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Y : ℕ → Ω' → S) (W : Ω' → S),
      (∀ n, IdentDistrib (Y n) (X n) P' P) ∧ IdentDistrib W Z P' P ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω)) := by
  obtain ⟨Ω', mΩ', P', -, Y, W, -, -, hW, hY, hlim⟩ := Kallenberg.skorohodDudley X Z hX hZ h
  exact ⟨Ω', mΩ', P', Y, W, hY, hW, hlim⟩

/-- The library's conditional independence of σ-fields agrees with Mathlib's on a standard Borel
space. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (𝓖 𝓕 𝓗 : MeasurableSpace Ω) (hG : 𝓖 ≤ mΩ) (hF : 𝓕 ≤ mΩ) (hH : 𝓗 ≤ mΩ) :
    CondIndep 𝓖 𝓕 𝓗 hG P ↔ CondIndepField 𝓖 𝓕 𝓗 P :=
  condIndep_iff 𝓖 𝓕 𝓗 hG hF hH P
