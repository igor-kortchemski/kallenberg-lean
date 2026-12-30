/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.MarkKernels
public import Kallenberg.Internal.ParticleSystems.MomentMeasure
public import Kallenberg.Internal.ParticleSystems.ParticleMotion

/-! # Displacement kernels, free motion and second moment measures

[kallenberg2021], 30.13 to 30.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace Kallenberg

open AffineSubspace Submodule

/-! ### Checks of the definitions: displacements, moving points, second moments -/

section MotionChecks

/-- Check of `displacementKernel`: its value at `x` is the law of `x + γ`, for `γ` of law `ν`. -/
theorem displacementKernel_apply {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E] (ν : Measure E) [SFinite ν] (x : E) :
    displacementKernel ν x = ν.map (x + ·) := by
  exact Kallenberg.Internal.ParticleSystems.displacementKernel_apply ν x

/-- Check of `displacementKernel`: it is a probability kernel iff `ν` is a probability measure. So a
`ν`-transform exists only for a probability measure `ν`, and the theorems on these transforms need
not assume it. -/
theorem isMarkovKernel_displacementKernel_iff {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {ν : Measure E} :
    IsMarkovKernel (displacementKernel ν) ↔ IsProbabilityMeasure ν := by
  exact Kallenberg.Internal.ParticleSystems.isMarkovKernel_displacementKernel_iff

/-- The kernel that attaches marks of law `μ` is a probability kernel iff `μ` is a probability
measure. So the law of the velocities, or of the marks, is a probability measure as soon as there is
a randomization. -/
theorem isMarkovKernel_randomizationKernel_const_iff {S T : Type*} [Nonempty S] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure T} :
    IsMarkovKernel (randomizationKernel (Kernel.const S μ)) ↔ IsProbabilityMeasure μ := by
  exact Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff

variable {d : ℕ}

/-- Check of `Measure.freeMotion` and `Measure.positionsAt`: the motions form a one-parameter group,
and the positions at time `t` are the first coordinates of the particles at time `t`. -/
theorem freeMotion_spec (ζ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ζ.freeMotion 0 = ζ ∧ (∀ s t : ℝ, (ζ.freeMotion s).freeMotion t = ζ.freeMotion (s + t)) ∧ ∀ t : ℝ, ζ.positionsAt t = (ζ.freeMotion t).fst := by
  exact Kallenberg.Internal.ParticleSystems.freeMotion_spec ζ

/-- Check of `IsSpaceTimeStationary`: in space-time `E × ℝ`, the particle `(x, v)` is the line of
the points `(x + r v, r)`. The shift by `(h, -s)` maps it to the line of the particle
`(x + s v + h, v)`. -/
theorem image_spaceTime_shift_line {E : Type*} [AddCommGroup E] [Module ℝ E] (x v h : E) (s : ℝ) :
    (fun q : E × ℝ ↦ (q.1 + h, q.2 - s)) '' {q | q.1 = x + q.2 • v} = {q | q.1 = (x + s • v + h) + q.2 • v} := by
  exact Kallenberg.Internal.ParticleSystems.image_spaceTime_shift_line x v h s

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Corollary 30.16 (iii), consequence for the positions: if the line process is
space-time stationary, then the family of the positions at all times has a law that is invariant
under the shifts in time and in space. -/
theorem _root_.ProbabilityTheory.IsSpaceTimeStationary.identDistrib_positionsAt
    {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hζ : IsSpaceTimeStationary ζ P) (h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IdentDistrib (fun ω (t : ℝ) ↦ ((ζ ω).positionsAt (s + t)).translate h) (fun ω (t : ℝ) ↦ (ζ ω).positionsAt t) P P := by
  exact Kallenberg.Internal.ParticleSystems.IsSpaceTimeStationary_identDistrib_positionsAt hζ h s

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {η : Ω → Measure S}

/-- Check of `secondMomentMeasure`: `E η² f = E ∫∫ f(x, y) η(dx) η(dy)`. -/
theorem lintegral_secondMomentMeasure (hη : IsRandomMeasure η P) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(secondMomentMeasure η P) = ∫⁻ ω, ∫⁻ x, ∫⁻ y, f (x, y) ∂η ω ∂η ω ∂P := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_secondMomentMeasure hη hf

/-- Check of `secondMomentMeasure`: `E η²` is finite on bounded sets iff `E (η B)² < ∞` for every
bounded measurable set `B`. -/
theorem isBoundedlyFinite_secondMomentMeasure_iff (hη : IsRandomMeasure η P) :
    (secondMomentMeasure η P).IsBoundedlyFinite ↔ ∀ B, MeasurableSet B → Bornology.IsBounded B → ∫⁻ ω, η ω B ^ 2 ∂P < ∞ := by
  exact Kallenberg.Internal.ParticleSystems.isBoundedlyFinite_secondMomentMeasure_iff hη

end MotionChecks

end Kallenberg
