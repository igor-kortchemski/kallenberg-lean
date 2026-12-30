/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.Internal.WienerChaos.ProcessVersions

/-! # Completeness of the `L²` space of a Gaussian process

[kallenberg2021], 14.26. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- Check of `MemGaussianLp`: it is membership of the class in `GaussianLp`. -/
theorem memGaussianLp_iff_toLp_mem {ζ : ι → Ω → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → F}
    {p : ℝ≥0∞} {P : Measure Ω} (hf : MemLp f p P) :
    MemGaussianLp ζ f p P ↔ hf.toLp f ∈ GaussianLp ζ F p P := by
  exact Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem hf

/-- The space `L²(ζ)` is complete, also when the coordinates are only almost everywhere measurable,
so that the generated σ-field need not be below the ambient one. -/
theorem completeSpace_isonormalL2 (ζ : ι → Ω → ℝ) (P : Measure Ω) : CompleteSpace (IsonormalL2 ζ P) := by
  exact Kallenberg.Internal.WienerChaos.completeSpace_isonormalL2 ζ P

end ProbabilityTheory
