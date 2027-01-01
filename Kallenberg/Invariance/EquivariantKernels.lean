/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Disintegration

/-! # Equivariant kernels from a group are s-finite

[kallenberg2021], 3.15.

The s-finiteness that is assumed in the Lean form of Corollary 3.15 (iv) follows from its other
hypotheses. -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.Kernel.IsJointlySigmaFinite

/-- Around [kallenberg2021], Corollary 3.15 (iv): a jointly σ-finite kernel from a measurable group
`G` to a space on which `G` acts measurably is an s-finite kernel if it is equivariant. -/
theorem isSFiniteKernel_of_isEquivariant {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    {ν : Kernel G S} (hν : Kernel.IsJointlySigmaFinite ν)
    (hinv : ν.IsEquivariant G) : IsSFiniteKernel ν := by
  let : SigmaFinite (ν 1) := Kernel.sigmaFinite_of_isJointlySigmaFinite hν 1
  obtain ⟨κ, hκ, hrow⟩ :=
    Kallenberg.Internal.Measure.exists_kernel_map_smul (Kernel.const G (ν 1)) id measurable_id
  have heq : ν = κ := by
    refine Kernel.ext fun r ↦ ?_
    rw [hrow, Kernel.const_apply, id_eq]
    simpa only [smul_eq_mul, mul_one] using hinv r 1
  rw [heq]
  exact hκ

end ProbabilityTheory.Kernel.IsJointlySigmaFinite
