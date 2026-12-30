/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # Auxiliary results

[kallenberg2021], 25.3, 25.4: invariant functions; the almost invariant σ-field is a completion.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 25.3 (i): a measurable function `f` on `S` satisfies `f ∘ T = f` iff it
is measurable for the invariant σ-field. The target is any space whose measurable sets separate the
points; every Borel space has this property. -/
theorem comp_eq_iff_measurable_invariants {U : Type*} [MeasurableSpace U]
    [MeasurableSpace.SeparatesPoints U] {T : S → S} {f : S → U}
    (hf : Measurable f) :
    f ∘ T = f ↔ Measurable[MeasurableSpace.invariants T] f := by
  constructor
  · intro h
    rw [MeasurableSpace.measurable_invariants_dom]
    exact ⟨hf, fun s _ ↦ by rw [h]⟩
  · intro h
    rw [MeasurableSpace.measurable_invariants_dom] at h
    funext x
    by_contra hne
    obtain ⟨B, hB, hTx, hx⟩ := MeasurableSpace.exists_measurableSet_of_ne hne
    have hmem : x ∈ f ⁻¹' B := by
      rw [← h.2 B hB]
      exact hTx
    exact hx hmem

/-- [kallenberg2021], Lemma 25.3 (ii): a measurable function `f` from `S` to a Borel space satisfies
`f ∘ T = f` almost everywhere iff it is measurable for the almost invariant σ-field. It suffices
that `f` is measurable for the `μ`-completion of the σ-field of `S`. The map `T` need not preserve
`μ`. -/
theorem comp_ae_eq_iff_measurable_aeInvariants {U : Type*} [MeasurableSpace U]
    [StandardBorelSpace U] {T : S → S} {μ : Measure S} {f : S → U}
    (hf : NullMeasurable f μ) :
    f ∘ T =ᵐ[μ] f ↔ Measurable[MeasurableSpace.aeInvariants T μ] f := by
  constructor
  · intro h B hB
    exact ⟨hf hB, by simpa [Set.preimage_comp] using h.preimage B⟩
  · intro h
    refine Filter.EventuallyEq.of_forall_separating_preimage MeasurableSet ?_
    intro B hB
    simpa [Set.preimage_comp] using (h (t := B) hB).2

/-- [kallenberg2021], Lemma 25.4: the almost invariant σ-field is the completion of the invariant
one by the `μ`-null sets of the completed space. The book assumes that `μ` is a distribution and
that `T` preserves it. It suffices that `T` is measurable and that `T⁻¹ N` is `μ`-null for every
`μ`-null set `N`. -/
theorem aeInvariants_eq_completionWithin {T : S → S} {μ : Measure S}
    (hT : QuasiMeasurePreserving T μ μ) :
    MeasurableSpace.aeInvariants T μ =
      μ.completionWithin (MeasurableSpace.invariants T) (MeasurableSpace.invariants_le T) := by
  ext s
  constructor
  · rintro ⟨hs, hae⟩
    obtain ⟨t, htm, hts, hfix⟩ := hT.exists_preimage_eq_of_preimage_ae hs hae
    exact ⟨t, ⟨htm, hfix⟩, hts.symm⟩
  · rintro ⟨t, ⟨htm, hfix⟩, hst⟩
    exact ⟨htm.nullMeasurableSet.congr hst.symm, by
      have h1 : T ⁻¹' s =ᵐ[μ] T ⁻¹' t := hT.preimage_ae_eq hst
      rw [hfix] at h1
      exact h1.trans hst.symm⟩

end Kallenberg.Internal.ErgodicTheory
