/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.AnalyticBranches
public import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.AdaptedContinuousLift
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting

/-! # Auxiliary results: the logarithm of an isotropic complex local martingale

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

/-- [kallenberg2021], Theorem 19.5 (ii): an isotropic complex continuous local martingale which
almost surely avoids zero has an adapted continuous logarithm, and every such logarithm is isotropic
with the rate obtained by multiplying the original rate by the inverse squared modulus. -/
theorem isComplexIsotropicWithRate_log {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) (hZ0 : ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ 0) :
    (∃ L : ℝ≥0 → Ω → ℂ, Adapted 𝓕 L ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ L t ω) ∧ ∀ᵐ ω ∂P, ∀ t, Complex.exp (L t ω) = Z t ω) ∧
      ∀ L : ℝ≥0 → Ω → ℂ, Adapted 𝓕 L → (∀ᵐ ω ∂P, Continuous fun t ↦ L t ω) →
        (∀ᵐ ω ∂P, ∀ t, Complex.exp (L t ω) = Z t ω) →
          IsComplexIsotropicWithRate 𝓕 P L (finiteVariationIntegral (fun t ω ↦ (‖Z t ω‖ ^ 2)⁻¹) C) := by
  have hZa : Adapted 𝓕 Z := hZ.isContinuousLocalMartingale.stronglyAdapted.adapted
  have hexp : IsLocalHomeomorph Complex.exp := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    have hpre : Complex.exp ⁻¹' ({0}ᶜ : Set ℂ) = Set.univ := by
      ext z
      simp [Complex.exp_ne_zero]
    rw [← hpre]
    exact Complex.isCoveringMapOn_exp.isLocalHomeomorphOn
  have hx₀ : Measurable[𝓕 0] (fun ω ↦ Complex.log (Z 0 ω)) :=
    Complex.measurable_log.comp (hZa 0)
  have hlift : ∀ᵐ ω ∂P, ∃ y : ℝ≥0 → ℂ, Continuous y ∧ y 0 = Complex.log (Z 0 ω) ∧
      ∀ t, Complex.exp (y t) = Z t ω := by
    filter_upwards [hZ.isContinuousLocalMartingale.continuous, hZ0] with ω hZc hZ0ω
    let f : C(ℝ, ℂ) := ⟨fun s ↦ Z s.toNNReal ω, hZc.comp continuous_real_toNNReal⟩
    have he : Complex.exp (Complex.log (Z 0 ω)) = f 0 := by
      simpa [f] using Complex.exp_log (hZ0ω 0)
    have hs : ∀ s, f s ∈ ({0}ᶜ : Set ℂ) := fun s ↦ hZ0ω s.toNNReal
    obtain ⟨y, ⟨hy₀, hyZ⟩, -⟩ :=
      Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f he hs
    refine ⟨fun t ↦ y t, y.continuous.comp continuous_subtype_val, ?_, ?_⟩
    · simpa using hy₀
    · intro t
      have h := congrFun hyZ (t : ℝ)
      simpa [f] using h
  constructor
  · obtain ⟨L, hLa, hLc, -, hLZ⟩ := exists_adapted_lift h𝓕 hZa hexp hx₀ hlift
    exact ⟨L, hLa, hLc, hLZ⟩
  · intro L hLa hLc hLZ
    have hcomp := isComplexIsotropicWithRate_comp_of_hasAnalyticBranches h𝓕 hZ
      Complex.continuous_exp hasAnalyticBranches_subtype_and_exp.2 hLa hLc hLZ
    change IsComplexIsotropicWithRate 𝓕 P L
      (finiteVariationIntegral (fun t ω ↦ ‖(Complex.exp (L t ω))⁻¹‖ ^ 2) C) at hcomp
    have hrate : Indistinguishable P
        (finiteVariationIntegral (fun t ω ↦ ‖(Complex.exp (L t ω))⁻¹‖ ^ 2) C)
        (finiteVariationIntegral (fun t ω ↦ (‖Z t ω‖ ^ 2)⁻¹) C) := by
      filter_upwards [hLZ] with ω hLZω t
      simp only [finiteVariationIntegral]
      apply Kallenberg.Internal.StochasticCalculus.pathIntegral_congr
      intro s _ _
      simp [hLZω s, norm_inv, inv_pow]
    exact
      { hcomp with
        isCovariation_re := Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hcomp.isCovariation_re
          (Indistinguishable.refl P _) (Indistinguishable.refl P _) hrate
        isCovariation_im := Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hcomp.isCovariation_im
          (Indistinguishable.refl P _) (Indistinguishable.refl P _) hrate
        isCovariation_re_im := hcomp.isCovariation_re_im }

end Kallenberg.Internal.BrownianCalculus
