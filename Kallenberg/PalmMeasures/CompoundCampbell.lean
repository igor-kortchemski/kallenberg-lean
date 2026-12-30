/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.MixedLawLaplaceFunctionals
public import Kallenberg.Internal.PalmMeasures.DeletionEnumerationInvariance
public import Kallenberg.Internal.PalmMeasures.MeasurablePointDeletions
public import Kallenberg.Internal.PalmMeasures.CompoundCampbellSigmaFiniteness
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure
public import Kallenberg.Internal.PalmMeasures.GibbsKernelExistence
public import Kallenberg.Internal.PalmMeasures.PapangelouGibbsRelation
public import Kallenberg.Internal.PalmMeasures.PoissonVoidProbabilityChecks

/-! # Compound Campbell measures and point process kernels

[kallenberg2021], 31.10, 31.14, 31.16, 31.17, 31.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksGibbs

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- Check of `mixedPoissonLaw`, [kallenberg2021], formula (6) of Chapter 31: the Laplace functional
is `φ(λ(1 - e^{-f}))`, with `φ(t) = ∫ e^{-ta} m(da)`. -/
theorem lintegral_expNeg_mixedPoissonLaw {lam : Measure S} (hlam : lam.IsBoundedlyFinite) (m : Measure ℝ≥0)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂(mixedPoissonLaw lam m) =
      ∫⁻ a, ENNReal.ofReal (ENNReal.expNeg (a * ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂lam)) ∂m := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_expNeg_mixedPoissonLaw hlam m hf

omit [Bornology S] [LocalizedSpace S] in
/-- Check of `mixedBinomialLaw`, [kallenberg2021], formula (6) of Chapter 31: the Laplace functional
is `∑ₙ m{n} (μ e^{-f})ⁿ`. For `μ = λ / ‖λ‖` this is `φ(λ(1 - e^{-f}))`, with
`φ(t) = ∑ₙ m{n} (1 - t / ‖λ‖)ⁿ`. -/
theorem lintegral_expNeg_mixedBinomialLaw (μ : Measure S) [IsProbabilityMeasure μ] (m : Measure ℕ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ν, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂ν)) ∂(mixedBinomialLaw μ m) =
      ∫⁻ n, (∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂μ) ^ n ∂m := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_expNeg_mixedBinomialLaw μ m hf

/-- Check of `Measure.finiteDeletions`: it can be computed with any enumeration of the points. -/
theorem finiteDeletions_sum_dirac [StandardBorelSpace S] {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).finiteDeletions = Measure.deletionsOfAtoms σ := by
  exact Kallenberg.Internal.PalmMeasures.finiteDeletions_sum_dirac σ hσ

/-- Check of `Measure.deletionsOfAtoms`, [kallenberg2021], before Theorem 31.14: the removed points
are given by the factorial measures,
`∑_{μ' ≤ μ} f(μ') = ∑ₙ (n!)⁻¹ ∫ f(δ_{x_1} + ⋯ + δ_{x_n}) μ^{(n)}(dx)`. -/
theorem lintegral_fst_deletionsOfAtoms {ι : Type*} [Countable ι] (σ : ι → S) {f : BoundedlyFiniteMeasure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.1 ∂(Measure.deletionsOfAtoms σ) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x, f (∑ i, Measure.dirac (x i)).boundedlyFiniteVersion ∂(Measure.factorialOfAtoms σ n) := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_fst_deletionsOfAtoms σ hf

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}

/-- Check of `compoundCampbellMeasure`: the map `Measure.finiteDeletions` is measurable along a
point process, so the integral that defines the compound Campbell measure is not a default value. -/
theorem aemeasurable_finiteDeletions [StandardBorelSpace S] (hξ : IsPointProcess ξ P) : AEMeasurable (fun ω ↦ (ξ ω).finiteDeletions) P := by
  exact Kallenberg.Internal.PalmMeasures.aemeasurable_finiteDeletions hξ

/-- Check of `compoundCampbellMeasure`: it is σ-finite when `P` is a finite measure. -/
theorem sigmaFinite_compoundCampbellMeasure [StandardBorelSpace S] [IsFiniteMeasure P] (hξ : IsPointProcess ξ P) :
    SigmaFinite (compoundCampbellMeasure ξ P) := by
  exact Kallenberg.Internal.PalmMeasures.sigmaFinite_compoundCampbellMeasure hξ

/-- Check of `compoundCampbellMeasure` and `reducedCampbellMeasure`: when one point is removed, the
compound Campbell measure is the image of the reduced one under `(s, μ) ↦ (δ_s, μ)`. -/
theorem restrict_compoundCampbellMeasure_eq_map_reducedCampbellMeasure [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    (compoundCampbellMeasure ξ P).restrict {z | (z.1 : Measure S) Set.univ = 1} =
      (reducedCampbellMeasure ξ P).map fun z ↦ ((Measure.dirac z.1).boundedlyFiniteVersion, z.2) := by
  exact Kallenberg.Internal.PalmMeasures.restrict_compoundCampbellMeasure_eq_map_reducedCampbellMeasure hξ

/-- [kallenberg2021], before Theorem 31.14: a Gibbs kernel exists, and it is unique up to a null set
for the law of `ξ`. -/
theorem exists_isGibbsKernel_and_ae_eq [StandardBorelSpace S] [IsProbabilityMeasure P] (hξ : IsPointProcess ξ P) :
    (∃ G, IsGibbsKernel G ξ P) ∧
      ∀ G G', IsGibbsKernel G ξ P → IsGibbsKernel G' ξ P →
        ∀ᵐ ω ∂P, G (ξ ω).boundedlyFiniteVersion = G' (ξ ω).boundedlyFiniteVersion := by
  exact Kallenberg.Internal.PalmMeasures.exists_isGibbsKernel_and_ae_eq hξ

/-- [kallenberg2021], before Theorem 31.16: a Papangelou kernel exists, and the kernels obtained
from it and from a Gibbs kernel agree: the restriction of `Γ` to the measures of mass `1` is the
image of `γ` under `s ↦ δ_s`. -/
theorem exists_isPapangelouKernel_and_restrict_gibbsKernel [StandardBorelSpace S] [IsProbabilityMeasure P] (hξ : IsPointProcess ξ P) :
    (∃ g, IsPapangelouKernel g ξ P) ∧
      ∀ G g, IsGibbsKernel G ξ P → IsPapangelouKernel g ξ P → ∀ᵐ ω ∂P,
        (G (ξ ω).boundedlyFiniteVersion).restrict {μ | (μ : Measure S) Set.univ = 1} =
          (g (ξ ω).boundedlyFiniteVersion).map fun s ↦ (Measure.dirac s).boundedlyFiniteVersion := by
  exact Kallenberg.Internal.PalmMeasures.exists_isPapangelouKernel_and_restrict_gibbsKernel hξ

/-- [kallenberg2021], before Theorem 31.19: reduced, compound Palm kernels exist, for a supporting
measure `ν` with the null sets of the first marginal of the compound Campbell measure. -/
theorem exists_isReducedPalmKernel [StandardBorelSpace S] [IsProbabilityMeasure P] (hξ : IsPointProcess ξ P) :
    ∃ ν Q, IsReducedPalmKernel Q ν ξ P ∧ ν ≪ (compoundCampbellMeasure ξ P).fst ∧ (compoundCampbellMeasure ξ P).fst ≪ ν := by
  exact Kallenberg.Internal.PalmMeasures.exists_isReducedPalmKernel hξ

/-- Check of `condVoidProb` and `HasPosCondVoidProb`, [kallenberg2021], before Theorem 31.17: a
Poisson process with an intensity that is finite on bounded sets satisfies condition (Σ), since
`P(ξ B = 0 | 1_{Bᶜ} ξ) = e^{-λ B}`. A process with a fixed point does not satisfy it. -/
theorem condVoidProb_poisson_and_not_hasPosCondVoidProb_dirac [IsProbabilityMeasure P] {lam : Measure S} (hlam : lam.IsBoundedlyFinite)
    (hξ : IsPoissonProcess ξ lam P) :
    (∀ B, MeasurableSet B → condVoidProb ξ B P =ᵐ[P] fun _ ↦ ENNReal.ofReal (ENNReal.expNeg (lam B))) ∧ HasPosCondVoidProb ξ P ∧
      ∀ s : S, ¬ HasPosCondVoidProb (fun _ : Ω ↦ Measure.dirac s) P := by
  exact Kallenberg.Internal.PalmMeasures.condVoidProb_poisson_and_not_hasPosCondVoidProb_dirac hlam hξ

end ChecksGibbs

end Kallenberg

