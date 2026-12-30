/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ParticleSystems.DiffuseVelocities
public import Kallenberg.Internal.ParticleSystems.FixedIntensity
public import Kallenberg.Internal.ParticleSystems.PositionKernel
public import Kallenberg.Internal.ParticleSystems.PositionTightness
public import Kallenberg.Internal.ParticleSystems.RecoverIntensity
public import Kallenberg.Internal.ParticleSystems.ReturnDisplacements
public import Kallenberg.Internal.ParticleSystems.StationaryLines
public import Kallenberg.Internal.ParticleSystems.VelocityLimits
public import Kallenberg.ParticleSystems.InvariantScattering

/-! # Particles that move with constant velocities

[kallenberg2021], 30.15, 30.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace Kallenberg

open AffineSubspace Submodule

/-! ### Constant velocities, 30.15 and 30.16 -/

section ConstantVelocities

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.15, the link with Corollary 30.13: let `ξ` be a stationary point
process on `ℝ^d` with an almost surely finite sample intensity, and let `ζ` attach to its points
independent velocities of law `μ`. Then the positions at time `t` form a transform of `ξ`, for
independent displacements with the law of `t γ`, where `γ` has the law `μ`. In particular they are
almost surely locally finite. -/
theorem isKernelTransform_positionsAt (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) (t : ℝ) :
    IsKernelTransform (fun ω ↦ (ζ ω).positionsAt t) ξ (displacementKernel (μ.map (t • ·))) P := by
  exact Kallenberg.Internal.ParticleSystems.isKernelTransform_positionsAt hξ hfin hζ t

/-- [kallenberg2021], Corollary 30.15 (i): let `ξ` be a stationary point process on `ℝ^d` with an
almost surely finite sample intensity, and let its points move with independent constant velocities
of law `μ`. Then the point processes `ξ_t` of the positions at the times `t ≥ 0` are vaguely tight,
all together. -/
theorem isVaguelyTight_positionsAt (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) :
    IsVaguelyTight (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) (fun _ ↦ P) := by
  exact Kallenberg.Internal.ParticleSystems.isVaguelyTight_positionsAt hξ hfin hζ

/-- [kallenberg2021], Corollary 30.15 (ii): in the same situation, let `μ` be diffuse. If `ξ_{t_n}`
converges in distribution to a random measure `χ`, for the vague topology and some times `t_n → ∞`,
then `χ` has the law of a Cox process. The Cox process is on another space, since the space of `χ`
may be too small for a directing measure. -/
theorem exists_isCoxProcess_identDistrib_of_tendstoInLawVague_positionsAt [NullSingletonClass μ] (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {χ : Ω' → Measure (EuclideanSpace ℝ (Fin d))} (hχ : IsRandomMeasure χ P')
    (hlim : TendstoInLawVague (fun n ω ↦ (ζ ω).positionsAt (t n)) atTop χ (fun _ ↦ P) P') :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ η₀ : Ω₀ → Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ η₀ P₀ ∧ IdentDistrib ζ₀ χ P₀ P' := by
  exact Kallenberg.Internal.ParticleSystems.exists_isCoxProcess_identDistrib_of_tendstoInLawVague_positionsAt hξ hfin hζ ht hχ hlim

variable [NeZero d] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {χ η : Ω' → Measure (EuclideanSpace ℝ (Fin d))}

/-- For [kallenberg2021], Corollary 30.15 (iii) (Breiman, Stone), in the same situation with `d ≥ 1`
and almost surely finite sample intensity `ξ̄`, let `χ` be a Cox process directed by a random
measure with the law of `ξ̄ λ^d`. If the velocity law `μ` is locally invariant, then `ξ_t → χ` in
distribution for the vague topology as `t → ∞`. Here `ξ_t` gives the positions at time `t` of the
position–velocity process `ζ`. -/
theorem tendstoInLawVague_positionsAt_of_isLocallyInvariant (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) (hχ : IsCoxProcess χ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hμ : Measure.IsLocallyInvariant μ) :
    TendstoInLawVague (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) atTop χ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_positionsAt_of_isLocallyInvariant hξ hfin hζ hχ hη hμ

/-- [kallenberg2021], Corollary 30.15 (iv) (Breiman, Stone): in the same situation, with `d ≥ 1`, if
`μ` is absolutely continuous, then `ξ_t → χ` in distribution, locally in total variation, as
`t → ∞`. -/
theorem tendstoInLawLocalTotalVariation_positionsAt_of_absolutelyContinuous (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) (hχ : IsCoxProcess χ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hμ : μ ≪ volume) :
    TendstoInLawLocalTotalVariation (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) atTop χ (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawLocalTotalVariation_positionsAt_of_absolutelyContinuous hξ hfin hζ hχ hη hμ

/-- For [kallenberg2021], Corollary 30.16, let `ξ` be a stationary point process on `ℝ^d`, `d ≥ 1`,
with sample intensity `ξ̄`, and let its points move with independent constant velocities of
non-lattice law `μ`. For a fixed time `t > 0`, the following conditions are equivalent. * The
velocities at time `t` have some common law and are independent of one another and of the positions
`ξ_t`. * The velocities at time `t` have common law `μ` and are independent of one another and of
the positions `ξ_t`. * `ξ` is a Cox process directed by `ξ̄ λ^d`. * The line process is space-time
stationary. It is not needed that `ξ̄ < ∞` almost surely. Each of the conditions implies this.
Non-lattice refers to closed subgroups, as in Theorem 30.14. -/
theorem isRandomization_freeMotion_tfae (hξ : IsStationaryRandomMeasure ξ P)
    (hμ : IsNonLattice μ) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) {t : ℝ≥0} (ht : 0 < t) :
    List.TFAE [
      ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)),
        IsRandomization (fun ω ↦ (ζ ω).freeMotion t) (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ ρ) P,
      IsRandomization (fun ω ↦ (ζ ω).freeMotion t) (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ μ) P,
      IsCoxProcess ξ (fun ω ↦ sampleIntensity ξ P ω • volume) P,
      IsSpaceTimeStationary ζ P] := by
  exact Kallenberg.Internal.ParticleSystems.isRandomization_freeMotion_tfae hξ hμ hζ ht

end ConstantVelocities

end Kallenberg
