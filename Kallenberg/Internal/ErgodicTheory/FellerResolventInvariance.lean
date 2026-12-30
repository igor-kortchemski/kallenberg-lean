/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.MeasurableResolventInvariance
public import Kallenberg.Internal.ErgodicTheory.FellerKernelMeasurability

/-! # Auxiliary results: the same equivalence for a Feller semigroup

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S}

/-- [kallenberg2021], Lemma 26.19: for a Feller semigroup with resolvent `U_a`, a locally finite
measure `λ` and a constant `c > 0`, these are equivalent: (i) `λ` is invariant for `T_t`, for every
`t > 0`; (ii) `λ` is invariant for `a U_a`, for every `a ≥ c`: `λ(a U_a f) = λ f` for all measurable
`f ≥ 0`. The semigroup need not be conservative: the kernels `κ_t` have mass at most `1`. -/
theorem forall_invariant_iff_forall_semigroupResolvent (h0 : κ 0 = Kernel.id) (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hmass : ∀ t x, κ t x Set.univ ≤ 1)
    (hT : ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ ∀ t f x, T t f x = (κ t).transitionOp f x) (lam : Measure S) [IsLocallyFiniteMeasure lam] {c : ℝ≥0}
    (hc : 0 < c) :
    (∀ t, 0 < t → (κ t).Invariant lam) ↔
      ∀ a, c ≤ a → ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ x, a * semigroupResolvent κ a f x ∂lam = ∫⁻ x, f x ∂lam := by
  -- the hypothesis `h0` belongs to the statement but is not needed
  have _ := h0
  obtain ⟨T, hT, hTκ⟩ := hT
  exact forall_invariant_iff_forall_semigroupResolvent_of_add hadd
    (fun B hB ↦ measurable_uncurry_kernel_of_isFellerSemigroup hT hmass hTκ hB) lam hc

end Feller

end Kallenberg.Internal.ErgodicTheory
