/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.CemeteryMarks
public import Kallenberg.Internal.ParticleSystems.ConditionalMarks
public import Kallenberg.Internal.ParticleSystems.Retention
public import Kallenberg.Internal.ParticleSystems.RetentionLaw

/-! # Thinnings and transforms by kernels of mass at most one

[kallenberg2021], 30.5 to 30.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksTransforms

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Check of `Kernel.withCemetery`: it is a probability kernel iff the masses `ν t S` are at most
`1`. -/
theorem isMarkovKernel_withCemetery_iff (ν : Kernel T S) : IsMarkovKernel ν.withCemetery ↔ ∀ t, ν t Set.univ ≤ 1 := by
  exact Kallenberg.Internal.ParticleSystems.isMarkovKernel_withCemetery_iff ν

/-- Check of `retentionKernel`: for `p` measurable, its value at `s` is `p s δ_s`. -/
theorem retentionKernel_apply {p : S → I} (hp : Measurable p) (s : S) :
    retentionKernel p s = ENNReal.ofReal (p s) • Measure.dirac s := by
  exact Kallenberg.Internal.ParticleSystems.retentionKernel_apply hp s

/-- Check of `Kernel.IsDissipativeAlong`: on a nonempty localized space, for constants `p_n`, the
kernels `s ↦ p_n δ_s` are dissipative iff `p_n → 0`. -/
theorem isDissipativeAlong_retentionKernel_iff [Bornology S] [LocalizedSpace S] [Nonempty S] {p : ℕ → I} :
    Kernel.IsDissipativeAlong (fun n ↦ retentionKernel fun _ : S ↦ p n) atTop ↔ Tendsto p atTop (𝓝 0) := by
  exact Kallenberg.Internal.ParticleSystems.isDissipativeAlong_retentionKernel_iff

/-- Check of `IsSubMarkovTransform`: for a probability kernel, it is the notion `IsKernelTransform`
of Chapter 15. -/
theorem isKernelTransform_iff_isSubMarkovTransform {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [Bornology S]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {ν : Kernel T S} [IsMarkovKernel ν] {ζ : Ω → Measure S}
    {ξ : Ω → Measure T} : IsKernelTransform ζ ξ ν P ↔ IsSubMarkovTransform ζ ξ ν P := by
  exact Kallenberg.Internal.ParticleSystems.isKernelTransform_iff_isSubMarkovTransform

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S]

/-- Check of `IsSubMarkovTransform`: for the kernel `s ↦ p s δ_s`, it is the notion `IsThinning` of
Chapter 15. -/
theorem isThinning_iff_isSubMarkovTransform [StandardBorelSpace S] {p : S → I} (hp : Measurable p) {ζ ξ : Ω → Measure S} :
    IsThinning ζ ξ p P ↔ IsSubMarkovTransform ζ ξ (retentionKernel p) P := by
  exact Kallenberg.Internal.ParticleSystems.isThinning_iff_isSubMarkovTransform hp

/-- Check of `IsSubMarkovTransform`: for processes that are finite on bounded sets, it is
characterized by the conditional Laplace transforms
`E(e^{-ζ f} | ξ) = exp (ξ log (1 - ν (1 - e^{-f})))`. For a probability kernel this is Lemma 15.2
(iii), and for a thinning Lemma 15.2 (iv). -/
theorem isSubMarkovTransform_iff_condExp_expNeg [StandardBorelSpace S] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ν : Kernel T S} (hν : ∀ t, ν t Set.univ ≤ 1) {ζ : Ω → Measure S} {ξ : Ω → Measure T} (hξ : IsPointProcess ξ P)
    (hζ : IsRandomMeasure ζ P) :
    IsSubMarkovTransform ζ ξ ν P ↔ ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂ξ ω) := by
  exact Kallenberg.Internal.ParticleSystems.isSubMarkovTransform_iff_condExp_expNeg hν hξ hζ

end ChecksTransforms

end Kallenberg
