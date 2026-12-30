/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.InvariantFunctions
public import Kallenberg.Internal.ErgodicTheory.ErgodicOrbit

/-! # Invariant functions and ergodic maps

[kallenberg2021], 25.3 to 25.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 25.3 to 25.5: invariant and almost invariant σ-fields, ergodicity -/

section Invariance

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 25.3 (i): a measurable function `f` on `S` satisfies `f ∘ T = f` iff it
is measurable for the invariant σ-field. The target is any space whose measurable sets separate the
points; every Borel space has this property. -/
theorem comp_eq_iff_measurable_invariants {U : Type*} [MeasurableSpace U] [MeasurableSpace.SeparatesPoints U] {T : S → S} {f : S → U}
    (hf : Measurable f) : f ∘ T = f ↔ Measurable[MeasurableSpace.invariants T] f := by
  exact Kallenberg.Internal.ErgodicTheory.comp_eq_iff_measurable_invariants hf

/-- [kallenberg2021], Lemma 25.3 (ii): a measurable function `f` from `S` to a Borel space satisfies
`f ∘ T = f` almost everywhere iff it is measurable for the almost invariant σ-field. It suffices
that `f` is measurable for the `μ`-completion of the σ-field of `S`. The map `T` need not preserve
`μ`. -/
theorem comp_ae_eq_iff_measurable_aeInvariants {U : Type*} [MeasurableSpace U] [StandardBorelSpace U] {T : S → S} {μ : Measure S}
    {f : S → U} (hf : NullMeasurable f μ) : f ∘ T =ᵐ[μ] f ↔ Measurable[MeasurableSpace.aeInvariants T μ] f := by
  exact Kallenberg.Internal.ErgodicTheory.comp_ae_eq_iff_measurable_aeInvariants hf

/-- [kallenberg2021], Lemma 25.4: the almost invariant σ-field is the completion of the invariant
one by the `μ`-null sets of the completed space. The book assumes that `μ` is a distribution and
that `T` preserves it. It suffices that `T` is measurable and that `T⁻¹ N` is `μ`-null for every
`μ`-null set `N`. -/
theorem aeInvariants_eq_completionWithin {T : S → S} {μ : Measure S} (hT : QuasiMeasurePreserving T μ μ) :
    MeasurableSpace.aeInvariants T μ = μ.completionWithin (MeasurableSpace.invariants T) (MeasurableSpace.invariants_le T) := by
  exact Kallenberg.Internal.ErgodicTheory.aeInvariants_eq_completionWithin hT

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 25.5, first part: if `T` preserves the law of `ξ`, then `ξ` is ergodic
for `T` iff the sequence `ξ, T ξ, T² ξ, …` is ergodic for the shift. -/
theorem ergodic_map_iff_ergodic_shiftPath_iterate {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) :
    Ergodic T (P.map ξ) ↔ Ergodic (shiftPath 1) (P.map fun ω (n : ℕ) ↦ T^[n] (ξ ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ergodic_map_iff_ergodic_shiftPath_iterate hξ hT

/-- [kallenberg2021], Lemma 25.5, second part: if `ξ` is ergodic for `T`, then the sequence
`f(ξ), f(T ξ), f(T² ξ), …` is ergodic for the shift, for every measurable function `f` with values
in any measurable space. -/
theorem ergodic_shiftPath_comp_iterate {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S} (hT : Ergodic T (P.map ξ)) {S' : Type*}
    [MeasurableSpace S'] {f : S → S'} (hf : Measurable f) :
    Ergodic (shiftPath 1) (P.map fun ω (n : ℕ) ↦ f (T^[n] (ξ ω))) := by
  exact Kallenberg.Internal.ErgodicTheory.ergodic_shiftPath_comp_iterate hξ hT hf

end Invariance

end Kallenberg

