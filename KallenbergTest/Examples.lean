/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import Kallenberg

/-! # Short uses of the library

Each example uses the library, sometimes with Mathlib, to obtain a familiar fact. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Optional stopping: `E X_0 ≤ E X_τ` for a real submartingale `X` with almost surely right-continuous
paths, for a right-continuous filtration, and an optional time `τ` bounded almost surely by a constant. -/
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

/-- A finite Markov chain that is irreducible and aperiodic has exactly one invariant distribution: by
the convergence theorem, the transition probabilities would otherwise all tend to `0`, while they have
sum `1`. -/
example {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] (hκ : κ.IsIrreducibleChain)
    (haper : ∀ i, κ.IsAperiodicState i) : ∃! ν : Measure S, κ.IsInvariantDistribution ν := by
  rcases Kallenberg.convergence_dichotomy hκ haper with ⟨⟨ν, hν, huniq, -⟩, -⟩ | ⟨⟨-, h0⟩, -⟩
  · exact ⟨ν, hν, huniq⟩
  · obtain ⟨i⟩ := ‹Nonempty S›
    have hsum : Tendsto (fun n ↦ ∑ j, (κ ^ n) i {j}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ h0 i j
    have hone (n : ℕ) : ∑ j, (κ ^ n) i {j} = 1 := by
      have := (Kernel.isTransitionSemigroup_pow κ).isMarkovKernel n
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    simp only [hone] at hsum
    exact absurd (tendsto_nhds_unique hsum tendsto_const_nhds) (by simp)

/-- A Bienaymé process with at most one child per individual on average dies out, unless every individual
has exactly one child: almost surely, the generations are empty from some time on. -/
example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℕ} (hX : IsBienaymeProcess X ν 𝓕 P)
    (hν : ν {1} ≠ 1) (hmean : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = 0 := by
  filter_upwards [(Kallenberg.ae_tendsto_zero_iff hX hν).2 hmean] with ω hω
  simpa using hω

/-- A Brownian motion spends at most a quarter of the time between `0` and `1` above zero with
probability `1/3`, by the arcsine law. -/
example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    P.real {ω | volume.real {t : unitInterval | 0 < B (unitInterval.toNNReal t) ω} ≤ 1 / 4} = 1 / 3 := by
  have hlaw := Kallenberg.hasLaw_volume_pos_arcsineLaw hB
  have := Kallenberg.cdf_arcsineLaw.1
  have hset := hlaw.map_eq ▸ Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_Iic (a := (1 / 4 : ℝ)))
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hcdf := Kallenberg.cdf_arcsineLaw.2 (1 / 4)
  rw [cdf_eq_real, hsqrt, harcsin, measureReal_def, hset] at hcdf
  rw [measureReal_def]
  refine hcdf.trans ?_
  field_simp
  norm_num
