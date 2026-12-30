/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels

/-! # Auxiliary results: One null set for all functions

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ItoTanaka`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A chosen convex decomposition `g - k` of a function `f`, when one exists, and a default pair
otherwise. -/
private noncomputable def convexDecomp (f : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := by
  classical
  exact if h : ∃ g k : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ k ∧ ∀ x, f x = g x - k x then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else
    (fun _ ↦ 0, fun _ ↦ 0)

/-- The chosen convex decomposition has the required properties. -/
private lemma convexDecomp_spec {f : ℝ → ℝ}
    (h : ∃ g k : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ k ∧ ∀ x, f x = g x - k x) :
    ConvexOn ℝ Set.univ (convexDecomp f).1 ∧ ConvexOn ℝ Set.univ (convexDecomp f).2 ∧
      ∀ x, f x = (convexDecomp f).1 x - (convexDecomp f).2 x := by
  unfold convexDecomp
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- The candidate integral `J f` defined from a chosen convex decomposition of `f`. -/
private noncomputable def itoJ (X : ℝ≥0 → Ω → ℝ) (L : ℝ → ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if h : ∃ g k : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ k ∧ ∀ x, f x = g x - k x then
    f (X t ω) - f (X 0 ω) -
      1 / 2 * (∫ x, L x t ω ∂(convexDecomp_spec h).1.secondDerivMeasure -
        ∫ x, L x t ω ∂(convexDecomp_spec h).2.1.secondDerivMeasure)
  else 0

/-- The integral `itoJ` is independent of the chosen decomposition of `f`, since the
second-derivative measure of a difference of convex functions is independent of the decomposition.
-/
private lemma itoJ_eq_of_decomp {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ} {f g k : ℝ → ℝ}
    {t : ℝ≥0} {ω : Ω}
    (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hf : ∀ x, f x = g x - k x)
    (hint : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ], Integrable (fun x ↦ L x t ω) μ) :
    itoJ X L f t ω = f (X t ω) - f (X 0 ω) -
      1 / 2 * (∫ x, L x t ω ∂hg.secondDerivMeasure - ∫ x, L x t ω ∂hk.secondDerivMeasure) := by
  have hex : ∃ g k : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ k ∧ ∀ x, f x = g x - k x :=
    ⟨g, k, hg, hk, hf⟩
  let hg₀ : ConvexOn ℝ Set.univ (convexDecomp f).1 := (convexDecomp_spec hex).1
  let hk₀ : ConvexOn ℝ Set.univ (convexDecomp f).2 := (convexDecomp_spec hex).2.1
  have hf₀ : ∀ x, f x = (convexDecomp f).1 x - (convexDecomp f).2 x := (convexDecomp_spec hex).2.2
  have hμ : hg₀.secondDerivMeasure + hk.secondDerivMeasure =
      hg.secondDerivMeasure + hk₀.secondDerivMeasure :=
    secondDerivMeasure_add_eq_add_of_sub_eq_sub hg₀ hk₀ hg hk (by
      intro x
      rw [← hf₀ x, hf x])
  have hL1 : Integrable (fun x ↦ L x t ω) hg₀.secondDerivMeasure := by
    have := isLocallyFiniteMeasure_secondDerivMeasure hg₀
    exact hint _
  have hL2 : Integrable (fun x ↦ L x t ω) hk.secondDerivMeasure := by
    have := isLocallyFiniteMeasure_secondDerivMeasure hk
    exact hint _
  have hL3 : Integrable (fun x ↦ L x t ω) hg.secondDerivMeasure := by
    have := isLocallyFiniteMeasure_secondDerivMeasure hg
    exact hint _
  have hL4 : Integrable (fun x ↦ L x t ω) hk₀.secondDerivMeasure := by
    have := isLocallyFiniteMeasure_secondDerivMeasure hk₀
    exact hint _
  have hInt : ∫ x, L x t ω ∂hg₀.secondDerivMeasure + ∫ x, L x t ω ∂hk.secondDerivMeasure =
      ∫ x, L x t ω ∂hg.secondDerivMeasure + ∫ x, L x t ω ∂hk₀.secondDerivMeasure := by
    rw [← integral_add_measure hL1 hL2, ← integral_add_measure hL3 hL4, hμ]
  rw [itoJ, dite_eq_left hex]
  linarith

/-- [kallenberg2021], Theorem 29.5 (ii), with one null set for all functions: there are versions
`J f` of the integrals `f'(X-) · X`, for all the differences `f` of two convex functions, such that
the formula holds outside one null set for all `f` and all `t` together. -/
theorem exists_isSemimartingaleIntegral_and_ito_tanaka_formula (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∃ J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ,
      (∀ f g k : ℝ → ℝ, ConvexOn ℝ Set.univ g → ConvexOn ℝ Set.univ k → (∀ x, f x = g x - k x) →
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Iio (X t ω)) (X t ω)) (J f)) ∧
      ∀ᵐ ω ∂P, ∀ (f g k : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k), (∀ x, f x = g x - k x) →
        ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
          J f t ω + 1 / 2 * (∫ x, L x t ω ∂hg.secondDerivMeasure - ∫ x, L x t ω ∂hk.secondDerivMeasure) := by
  let J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ := fun f t ω ↦ itoJ X L f t ω
  refine ⟨J, ?_, ?_⟩
  · intro f g k hg hk hf
    dsimp only [J]
    have hX : IsContinuousSemimartingale 𝓕 P X :=
      isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL
    have hmeas : Measurable (fun x : ℝ ↦ derivWithin f (Set.Iio x) x) := by
      rw [show f = fun y ↦ g y - k y from funext hf]
      exact measurable_leftDeriv_sub_of_convexOn hg hk
    have hbdd : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |derivWithin f (Set.Iio x) x| ≤ C := by
      intro r
      rw [show f = fun y ↦ g y - k y from funext hf]
      exact exists_abs_leftDeriv_sub_le_of_convexOn hg hk r
    obtain ⟨I, hI⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX hmeas hbdd
    have hformula := ito_tanaka_formula h𝓕 hL hg hk hf hI
    refine IsSemimartingaleIntegral.congr h𝓕 hI (Indistinguishable.refl P X) ?_
    filter_upwards [hformula,
      ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField h𝓕 hL] with ω hω hint t
    have hInt : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ], Integrable (fun x ↦ L x t ω) μ :=
      fun μ _ ↦ (hint μ).1 t
    have hJ := itoJ_eq_of_decomp (X := X) hg hk hf hInt
    rw [hJ]
    linarith [hω t]
  · filter_upwards [ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField h𝓕 hL] with ω hint
    intro f g k hg hk hf t
    dsimp only [J]
    have hInt : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ], Integrable (fun x ↦ L x t ω) μ :=
      fun μ _ ↦ (hint μ).1 t
    rw [itoJ_eq_of_decomp (X := X) hg hk hf hInt]
    ring

end Stochastic

end Kallenberg.Internal.LocalTime
