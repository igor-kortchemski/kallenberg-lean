/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.StochasticCalculus.MartingaleIntegral

/-! # Integration against the zero martingale -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The zero process is a continuous local martingale. -/
theorem isContinuousLocalMartingale_zero [IsProbabilityMeasure P] :
    IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
  (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕)
    (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1

/-- A strongly progressive process belongs to `L(0)`. -/
theorem isVariationIntegrand_zero_of_stronglyProgressive {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
  refine ⟨hV, ?_⟩
  filter_upwards with ω t
  rw [Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_const 0]
  simp

/-- A strongly progressive process is a martingale integrand for the zero integrator. -/
theorem isMartingaleIntegrand_zero_integrator [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    IsMartingaleIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
  have hzero : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousLocalMartingale_zero (𝓕 := 𝓕) (P := P)
  have hcov0 : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕)
      (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.1
  have hind : Indistinguishable P (covariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)))
      (fun _ _ ↦ (0 : ℝ)) :=
    ((Kallenberg.Internal.StochasticCalculus.isCovariation_covariation h𝓕 hzero hzero).2 _ hcov0).symm
  refine ⟨hV, ?_⟩
  filter_upwards [hind] with ω hω t
  simp only [MeasureTheory.increasingIntegral]
  have hpath : (fun s ↦ covariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) s ω) = fun _ ↦ 0 := by
    funext s
    exact hω s
  rw [hpath, Kallenberg.Internal.StochasticCalculus.pathMeasure_const 0]
  simp

/-- The zero process is a stochastic integral against the zero integrator. -/
theorem isStochasticIntegral_zero_integrator [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) := by
  have hzero : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousLocalMartingale_zero (𝓕 := 𝓕) (P := P)
  have hconst := Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕)
    (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  refine ⟨hzero, isMartingaleIntegrand_zero_integrator h𝓕 hV, hzero, ?_, ?_⟩
  · filter_upwards with ω
    rfl
  · intro N C hN hC
    have h0N : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) N (fun _ _ ↦ (0 : ℝ)) := hconst.2.2 N hN
    have hCN : Indistinguishable P C (fun _ _ ↦ (0 : ℝ)) :=
      Kallenberg.Internal.StochasticCalculus.isCovariation_unique h𝓕 hzero hN hC h0N
    have hFV : Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ (0 : ℝ)) := by
      filter_upwards [hCN] with ω hω t
      simp only [finiteVariationIntegral]
      rw [show (fun s ↦ C s ω) = fun s ↦ (0 : ℝ) from funext hω]
      exact Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right V t ω
    exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 h0N (Indistinguishable.refl P _)
      (Indistinguishable.refl P N) hFV.symm

end Kallenberg.Internal.BrownianCalculus
