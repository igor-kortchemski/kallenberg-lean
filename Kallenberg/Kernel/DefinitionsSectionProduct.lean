/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Definition: the product of a measure and a kernel by integration over the sections

[kallenberg2021], 3.13, 3.15. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal NNReal

/-! ### Definition: products given by the integrals of the sections -/

namespace MeasureTheory.Measure

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The measure `P` on `S × T` is the product of the measure `m` on `S` and the kernel `κ` from `S`
to `T`, in the sense of the integral formula `P C = ∫ κ_s (C_s) m(ds)`, where
`C_s = {t | (s, t) ∈ C}`, for every measurable `C`. The integrand must be almost everywhere
measurable, so that the integral has its usual meaning. Neither `m` nor `κ` has to be s-finite. For
s-finite `m` and `κ` this means `P = m ⊗ₘ κ` (`isSectionProduct_iff_eq_compProd`). In general there
may be no such `P`, and there is at most one. -/
structure IsSectionProduct (m : Measure S) (κ : Kernel S T) (P : Measure (S × T)) : Prop where
  aemeasurable : ∀ ⦃C : Set (S × T)⦄, MeasurableSet C → AEMeasurable (fun s ↦ κ s (Prod.mk s ⁻¹' C)) m
  apply_eq_lintegral : ∀ ⦃C : Set (S × T)⦄, MeasurableSet C → P C = ∫⁻ s, κ s (Prod.mk s ⁻¹' C) ∂m

end MeasureTheory.Measure
