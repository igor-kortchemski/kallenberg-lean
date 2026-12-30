/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundedImage
public import Kallenberg.Internal.OneDimensionalDiffusions.CycleRewards
public import Kallenberg.Internal.OneDimensionalDiffusions.EscapeTest
public import Kallenberg.Internal.OneDimensionalDiffusions.GapEstimate
public import Kallenberg.Internal.OneDimensionalDiffusions.InvariantLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.LimitMass
public import Kallenberg.Internal.OneDimensionalDiffusions.Meeting
public import Kallenberg.Internal.OneDimensionalDiffusions.MeetingRestart
public import Kallenberg.Internal.OneDimensionalDiffusions.PositiveReturn
public import Kallenberg.Internal.OneDimensionalDiffusions.ProductStopping
public import Kallenberg.Internal.OneDimensionalDiffusions.RatioLimitLaw
public import Kallenberg.Internal.OneDimensionalDiffusions.ShiftDistance
public import Kallenberg.Internal.OneDimensionalDiffusions.StationarySpeed

/-! # Recurrence, ratio limits, strong ergodicity and invariant distributions

[kallenberg2021], 33.14, 33.17 to 33.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- Check of `IsNullRecurrentDiffusion`: on a natural scale, a regular, recurrent diffusion is
null-recurrent iff `|X_t| → ∞` in probability, as in the book. -/
theorem isNullRecurrentDiffusion_iff_tendsto (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hr : IsRecurrentDiffusion I P) :
    IsNullRecurrentDiffusion I P ↔ ∀ x ∈ I, ∀ r : ℝ, Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isNullRecurrentDiffusion_iff_tendsto hP hs hr

/-- Check of `IsErgodicDiffusion`: the limit is a probability measure. -/
theorem isProbabilityMeasure_of_isErgodicDiffusion (hP : IsRegularDiffusion I P) {ν : Measure ℝ} (h : IsErgodicDiffusion I P ν) :
    IsProbabilityMeasure ((ν I)⁻¹ • ν) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isProbabilityMeasure_of_isErgodicDiffusion hP h

end Checks

/-! ### 33.14, 33.15: ratio ergodic theorem, long-time behavior -/

section Ergodic

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Theorem 33.14 (Derman, Motoo and Watanabe): let `X` be a regular, recurrent
diffusion in `I`, on a natural scale, with speed measure `ν`. If `f, g ≥ 0` are measurable with
`ν f < ∞` and `ν g > 0`, then `∫_0^t f(X_s) ds / ∫_0^t g(X_s) ds → ν f / ν g` as `t → ∞`, almost
surely under `P_x`, for every `x ∈ I`. The quotients are in `[0, ∞]`. If `ν g = ∞` the limit is `0`.
-/
theorem ae_tendsto_lintegral_div_lintegral (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hνf : ∫⁻ y, f y ∂ν ≠ ∞) (hνg : ∫⁻ y, g y ∂ν ≠ 0) {x : ℝ} (hx : x ∈ I) :
    ∀ᵐ ω ∂P (x : EReal), Tendsto (fun t : ℝ≥0 ↦ (∫⁻ s in Set.Iic t, f (ω.1 s).toReal ∂lebesgueNNReal) /
      ∫⁻ s in Set.Iic t, g (ω.1 s).toReal ∂lebesgueNNReal) atTop (𝓝 ((∫⁻ y, f y ∂ν) / ∫⁻ y, g y ∂ν)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.ae_tendsto_lintegral_div_lintegral hP hr hν hf hg hνf hνg hx

end Ergodic

/-! ### 33.17 to 33.19: strong ergodicity, invariant laws, positive recurrence -/

section Invariant

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Lemma 33.17: a regular, recurrent diffusion, on any scale, is strongly
ergodic: for any two initial laws `μ₁` and `μ₂` on `I`, the distance in total variation between the
laws of the shifted path `θ_t X` under `P_{μ₁}` and `P_{μ₂}` tends to `0` as `t → ∞`. -/
theorem isStronglyErgodic_of_isRecurrentDiffusion (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) :
    IsStronglyErgodic ContinuousPath.shift
      (P.comap (fun x : I ↦ ((x : ℝ) : EReal)) (measurable_coe_real_ereal.comp measurable_subtype_coe)) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isStronglyErgodic_of_isRecurrentDiffusion hP hr

/-- [kallenberg2021], Lemma 33.18: a regular, positive-recurrent diffusion, on any scale, has an
invariant distribution. Here null recurrence is defined by the compact subsets of `I`; see
`exists_isRecurrentDiffusion_forall_not_isInvariantDiffusionLaw` for the definition by `|X_t| → ∞`.
-/
theorem exists_isInvariantDiffusionLaw (hP : IsRegularDiffusion I P) (hr : IsPositiveRecurrentDiffusion I P) :
    ∃ π : Measure ℝ, IsInvariantDiffusionLaw I P π := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isInvariantDiffusionLaw hP hr

/-- A counterexample for [kallenberg2021], Lemma 33.18, without a natural-scale condition, for the
reading in which null recurrence means that `|X_t| → ∞` in probability. The image of Brownian motion
under the logistic function `x ↦ 1 / (1 + e^{-x})` is a regular, recurrent diffusion in `(0, 1)`
with no invariant distribution. For every starting point in `(0, 1)`, `|X_t|` does not tend to
infinity in probability. -/
theorem exists_isRecurrentDiffusion_forall_not_isInvariantDiffusionLaw :
    ∃ P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Ioo 0 1) P ∧ IsRecurrentDiffusion (Set.Ioo 0 1) P ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ¬ ∀ r : ℝ, Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) atTop (𝓝 0)) ∧
        ∀ π : Measure ℝ, ¬ IsInvariantDiffusionLaw (Set.Ioo 0 1) P π := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.exists_isRecurrentDiffusion_forall_not_isInvariantDiffusionLaw

/-- [kallenberg2021], Lemma 33.19: for a regular, recurrent diffusion in `I`, on a natural scale,
with speed measure `ν`, the following are equivalent: (i) `ν I < ∞`; (ii) the diffusion is
positive-recurrent; (iii) it has an invariant distribution. -/
theorem tfae_isPositiveRecurrentDiffusion (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    [ν I < ∞, IsPositiveRecurrentDiffusion I P, ∃ π : Measure ℝ, IsInvariantDiffusionLaw I P π].TFAE := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.tfae_isPositiveRecurrentDiffusion hP hr hν

/-- [kallenberg2021], Lemma 33.19, last assertion: an invariant distribution of a regular, recurrent
diffusion in `I`, on a natural scale, with speed measure `ν`, is equal to `ν / ν I`. With
`tfae_isPositiveRecurrentDiffusion`, `ν / ν I` is the unique invariant distribution if `ν I < ∞`. -/
theorem eq_smul_of_isInvariantDiffusionLaw (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {π : Measure ℝ} (hπ : IsInvariantDiffusionLaw I P π) : π = (ν I)⁻¹ • ν := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.eq_smul_of_isInvariantDiffusionLaw hP hr hν hπ

end Invariant

end Kallenberg
