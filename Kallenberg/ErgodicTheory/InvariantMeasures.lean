/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.MeasurableResolventInvariance
public import Kallenberg.Internal.ErgodicTheory.FellerResolventInvariance
public import Kallenberg.Internal.ErgodicTheory.RecurrenceTransienceDichotomy
public import Kallenberg.Internal.ErgodicTheory.HarrisInvariantMeasure

/-! # Recurrence and invariant measures for Feller processes

[kallenberg2021], 26.17 to 26.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Potentials, 26.13 to 26.16 -/

section Potentials

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

variable {h k : S → ℝ≥0} {Q : Kernel S S}

/-! ### The recurrence dichotomy, 26.17 -/

/-- [kallenberg2021], Theorem 26.17: a regular Feller process is either Harris recurrent or
uniformly transient. If `S` is not empty, it is not both. -/
theorem isHarrisRecurrent_or_isUniformlyTransient (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) :
    (IsHarrisRecurrent κ P ρ ∨ IsUniformlyTransient P) ∧ (Nonempty S → ¬ (IsHarrisRecurrent κ P ρ ∧ IsUniformlyTransient P)) := by
  exact Kallenberg.Internal.ErgodicTheory.isHarrisRecurrent_or_isUniformlyTransient hP hρ

/-! ### Invariant measures, 26.18 and 26.19 -/

/-- [kallenberg2021], Theorem 26.18 (Harris, Watanabe): for a Harris recurrent Feller process with
supporting measure `ρ`, (i) there is a locally finite, invariant measure `λ`, equivalent to `ρ`;
(ii) every σ-finite, invariant measure is a multiple `c λ` of `λ`, with `0 ≤ c < ∞`. A measure `λ`
is invariant if `λ κ_t = λ` for all `t`, that is `λ(T_t f) = λ f` for all measurable `f ≥ 0`; the
book says it for `t > 0`, and `κ_0` is the identity. -/
theorem exists_invariant_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) :
    ∃ lam : Measure S, IsLocallyFiniteMeasure lam ∧ (∀ t, (κ t).Invariant lam) ∧ lam ≪ ρ ∧ ρ ≪ lam ∧
      ∀ lam' : Measure S, SigmaFinite lam' → (∀ t, (κ t).Invariant lam') → ∃ c : ℝ≥0, lam' = (c : ℝ≥0∞) • lam := by
  exact Kallenberg.Internal.ErgodicTheory.exists_invariant_of_isHarrisRecurrent h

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
  exact Kallenberg.Internal.ErgodicTheory.forall_invariant_iff_forall_semigroupResolvent h0 hadd hmass hT lam hc

end Potentials

/-- [kallenberg2021], Lemma 26.19, for semigroups which are not Feller: the same equivalence holds
on any measurable space, for a σ-finite measure `λ` and a transition semigroup which is measurable
in the pair of the time and the state. -/
theorem forall_invariant_iff_forall_semigroupResolvent_of_measurable {S : Type*} [MeasurableSpace S] {κ : ℝ≥0 → Kernel S S}
    (hκ : Kernel.IsTransitionSemigroup κ) (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B) (lam : Measure S) [SigmaFinite lam]
    {c : ℝ≥0} (hc : 0 < c) :
    (∀ t, 0 < t → (κ t).Invariant lam) ↔
      ∀ a, c ≤ a → ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ x, a * semigroupResolvent κ a f x ∂lam = ∫⁻ x, f x ∂lam := by
  exact Kallenberg.Internal.ErgodicTheory.forall_invariant_iff_forall_semigroupResolvent_of_measurable hκ hmeas lam hc

end Kallenberg

