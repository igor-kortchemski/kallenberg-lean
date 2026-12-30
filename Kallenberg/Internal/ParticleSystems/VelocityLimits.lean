/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.InvariantScattering
public import Kallenberg.Internal.ParticleSystems.MarkKernels
public import Kallenberg.Internal.ParticleSystems.PositionKernel
public import Kallenberg.Internal.ParticleSystems.VagueScatter
public import Kallenberg.Internal.ParticleSystems.LocalScatter
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Auxiliary results: From sequences to continuous time

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

namespace VelocityLimits

/-- Along a sequence of times tending to infinity, the family of dilated measures `μ.map (t • ·)` is
weakly asymptotically invariant whenever `μ` is locally invariant. -/
theorem isWeaklyAsymptoticallyInvariant_map_smul {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop) (hμ : Measure.IsLocallyInvariant μ) :
    Measure.IsWeaklyAsymptoticallyInvariant volume
      (fun n : ℕ ↦ μ.map (((u n : ℝ≥0) : ℝ) • ·)) atTop := by
  have ht : Tendsto (fun n : ℕ ↦ ((u n : ℝ≥0) : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hu
  refine ⟨?_, fun ν hν hνac ↦ ?_⟩
  · obtain ⟨C, hC, hle⟩ := hμ.1
    exact ⟨C, hC, fun n ↦ hle (((u n : ℝ≥0) : ℝ))⟩
  · have h := hμ.2 ν hν hνac
    refine ⟨?_, fun x ↦ ?_⟩
    · obtain ⟨C, hC, hle⟩ := h.1
      exact ⟨C, hC, fun n ↦ hle (((u n : ℝ≥0) : ℝ))⟩
    · exact (h.2 x).comp ht

/-- Along a sequence of times tending to infinity, the family of dilated measures `μ.map (t • ·)` is
asymptotically invariant whenever `μ` is a probability measure absolutely continuous with respect to
Lebesgue measure. -/
theorem isAsymptoticallyInvariant_map_smul_of_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop) (hμ : μ ≪ volume) :
    Measure.IsAsymptoticallyInvariant (fun n : ℕ ↦ μ.map (((u n : ℝ≥0) : ℝ) • ·)) atTop := by
  have ht : Tendsto (fun n : ℕ ↦ ((u n : ℝ≥0) : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hu
  have hstrict : Measure.IsStrictlyLocallyInvariant μ :=
    (Measure.isStrictlyLocallyInvariant_iff_absolutelyContinuous μ).mpr hμ
  refine ⟨?_, fun x ↦ ?_⟩
  · obtain ⟨C, hC, hle⟩ := hstrict.1
    exact ⟨C, hC, fun n ↦ hle (((u n : ℝ≥0) : ℝ))⟩
  · exact (hstrict.2 x).comp ht

end VelocityLimits

section ConstantVelocities

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
  [NeZero d] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  {χ η : Ω' → Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.15 (iii) (Breiman, Stone): if displacements are locally
invariant, the positions at time `t` converge in distribution for the vague topology to the Cox
process directed by the sample intensity. -/
theorem tendstoInLawVague_positionsAt_of_isLocallyInvariant (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P)
    (hχ : IsCoxProcess χ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hμ : Measure.IsLocallyInvariant μ) :
    TendstoInLawVague (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) atTop χ (fun _ ↦ P) P' := by
  intro F
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦ μ.map (((u n : ℝ≥0) : ℝ) • ·)
  have hν : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop :=
    VelocityLimits.isWeaklyAsymptoticallyInvariant_map_smul hu hμ
  have hξ' : ∀ n, IsKernelTransform (fun ω ↦ (ζ ω).positionsAt (u n)) ξ (displacementKernel (ν n)) P :=
    fun n ↦ isKernelTransform_positionsAt hξ hfin hζ (((u n : ℝ≥0) : ℝ))
  exact tendstoInLawVague_of_isKernelTransform_displacementKernel hξ hfin hξ' hχ hη hν F

/-- [kallenberg2021], Corollary 30.15 (iv) (Breiman, Stone): if `μ` is absolutely continuous, the
positions at time `t` converge in distribution to the Cox process directed by the sample intensity,
locally in total variation. -/
theorem tendstoInLawLocalTotalVariation_positionsAt_of_absolutelyContinuous (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P)
    (hχ : IsCoxProcess χ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hμ : μ ≪ volume) :
    TendstoInLawLocalTotalVariation (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) atTop χ (fun _ ↦ P) P' := by
  intro B hB hBd
  unfold TendstoInLawTotalVariation
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hμprob : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦ μ.map (((u n : ℝ≥0) : ℝ) • ·)
  have hν : Measure.IsAsymptoticallyInvariant ν atTop :=
    VelocityLimits.isAsymptoticallyInvariant_map_smul_of_absolutelyContinuous hu hμ
  have hξ' : ∀ n, IsKernelTransform (fun ω ↦ (ζ ω).positionsAt (u n)) ξ (displacementKernel (ν n)) P :=
    fun n ↦ isKernelTransform_positionsAt hξ hfin hζ (((u n : ℝ≥0) : ℝ))
  have hconv := tendstoInLawLocalTotalVariation_of_isKernelTransform_displacementKernel hξ hfin hξ' hχ hη hν
  exact hconv B hB hBd

end ConstantVelocities

end Kallenberg.Internal.ParticleSystems
