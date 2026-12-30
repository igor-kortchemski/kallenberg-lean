/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ParticleSystems.DenseCarrier
public import Kallenberg.Internal.ParticleSystems.LaplaceError
public import Kallenberg.Internal.ParticleSystems.LocalScatter
public import Kallenberg.Internal.ParticleSystems.SingleArrival
public import Kallenberg.Internal.ParticleSystems.SmallArrivals
public import Kallenberg.Internal.ParticleSystems.StrongPowers
public import Kallenberg.Internal.ParticleSystems.SymmetricIncrement
public import Kallenberg.Internal.ParticleSystems.TransformVariation
public import Kallenberg.Internal.ParticleSystems.VagueScatter
public import Kallenberg.Internal.ParticleSystems.WeakPowers
public import Kallenberg.ParticleSystems.MotionLaws

/-! # Independent displacements and convolution powers

[kallenberg2021], 30.13, 30.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace Kallenberg

open AffineSubspace Submodule

/-! ### Independent displacements of a stationary point process, 30.13 -/

section Scattering

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {d : ℕ}
  [NeZero d] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {ξ' : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ζ η : Ω' → Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.13 (i) (Dobrushin). Let `ξ` be a stationary point process on
`ℝ^d`, `d ≥ 1`, whose sample intensity `ξ̄` is almost surely finite. For each `n`, let `ξ'_n` be
obtained from `ξ` by moving the points independently, with displacements of law `ν_n`, and let `ζ`
be a Cox process directed by a random measure with the law of `ξ̄ λ^d`. If the `ν_n` are weakly
asymptotically invariant with respect to Lebesgue measure, then `ξ'_n → ζ` in distribution for the
vague topology. When `d = 0`, the displacements leave all points at their original positions. The
point-process condition on `ξ` and the probability-measure condition on the `ν_n` are part of `hξ'`.
-/
theorem tendstoInLawVague_of_isKernelTransform_displacementKernel (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hξ' : ∀ n, IsKernelTransform (ξ' n) ξ (displacementKernel (ν n)) P) (hζ : IsCoxProcess ζ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hν : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop) :
    TendstoInLawVague ξ' atTop ζ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_of_isKernelTransform_displacementKernel hξ hfin hξ' hζ hη hν

/-- [kallenberg2021], Corollary 30.13 (ii) (Dobrushin): under the same hypotheses, if the `ν_n` are
asymptotically invariant, then `ξ'_n → ζ` in distribution, locally in total variation: for every
bounded Borel set `B`, the laws of the restrictions to `B` converge in total variation. -/
theorem tendstoInLawLocalTotalVariation_of_isKernelTransform_displacementKernel (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hξ' : ∀ n, IsKernelTransform (ξ' n) ξ (displacementKernel (ν n)) P) (hζ : IsCoxProcess ζ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    TendstoInLawLocalTotalVariation ξ' atTop ζ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawLocalTotalVariation_of_isKernelTransform_displacementKernel hξ hfin hξ' hζ hη hν

end Scattering

/-! ### Convolution powers, 30.14 -/

section ConvolutionPowers

variable {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]

/-- [kallenberg2021], Theorem 30.14 (i) (Maruyama). The convolution powers of a probability measure
`μ` on `ℝ^d` are weakly asymptotically invariant with respect to Lebesgue measure if and only if `μ`
is non-lattice, that is, if and only if no translate of a proper **closed** subgroup has full
measure. For a counterexample involving a proper dense subgroup, see
`exists_addSubgroup_ne_top_and_isWeaklyAsymptoticallyInvariant_convPower`. -/
theorem isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice :
    Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop ↔ IsNonLattice μ := by
  exact Kallenberg.Internal.ParticleSystems.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice μ

/-- [kallenberg2021], Theorem 30.14 (ii) (Maruyama): the convolution powers of a probability measure
`μ` on `ℝ^d` are asymptotically invariant iff one of them, of order `n ≥ 1`, is not singular with
respect to Lebesgue measure. -/
theorem isAsymptoticallyInvariant_convPower_iff_exists_not_mutuallySingular :
    Measure.IsAsymptoticallyInvariant (fun n : ℕ ↦ μ.convPower n) atTop ↔ ∃ n : ℕ, 0 < n ∧ ¬ (μ.convPower n).MutuallySingular volume := by
  exact Kallenberg.Internal.ParticleSystems.isAsymptoticallyInvariant_convPower_iff_exists_not_mutuallySingular μ

/-- A counterexample for the reading of [kallenberg2021], Theorem 30.14 (i), in which the subgroup
need not be closed. There is a probability measure on `ℝ` carried by a proper measurable subgroup
whose convolution powers are weakly asymptotically invariant with respect to Lebesgue measure. An
example is the uniform law on `{0, 1, √2}`, carried by the countable dense subgroup `ℤ + √2 ℤ`. -/
theorem exists_addSubgroup_ne_top_and_isWeaklyAsymptoticallyInvariant_convPower :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (H : AddSubgroup (EuclideanSpace ℝ (Fin 1))), IsProbabilityMeasure μ ∧ H ≠ ⊤ ∧
      MeasurableSet (H : Set (EuclideanSpace ℝ (Fin 1))) ∧ μ H = 1 ∧
        Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop := by
  exact Kallenberg.Internal.ParticleSystems.exists_addSubgroup_ne_top_and_isWeaklyAsymptoticallyInvariant_convPower

end ConvolutionPowers

end Kallenberg
