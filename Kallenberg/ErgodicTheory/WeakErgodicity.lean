/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.AveragedLawErgodicity
public import Kallenberg.Internal.ErgodicTheory.MotionlessProcessCounterexample
public import Kallenberg.Internal.ErgodicTheory.WeakErgodicityEquivalences
public import Kallenberg.Internal.ErgodicTheory.MarkovFamilyWeakErgodicity
public import Kallenberg.Internal.ErgodicTheory.PathSpaceWeakErgodicity
public import Kallenberg.Internal.ErgodicTheory.AlternatingChainErgodicity

/-! # Weak ergodicity of Markov families

[kallenberg2021], 26.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions: weak mixing and weak ergodicity -/

section ChecksErgodicity

/-- Check of `IsWeaklyShiftMixing`, and the equivalence of (i) and (ii) in Theorem 26.11 for a
single law: a law `P` is weakly mixing iff the invariant σ-field is trivial under `P`. The shifts
are jointly measurable. -/
theorem isWeaklyShiftMixing_iff_jointInvariants_trivial {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℝ≥0 → Ω → Ω} (hθ : IsMeasurableFlow θ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsWeaklyShiftMixing θ P ↔ ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyShiftMixing_iff_jointInvariants_trivial hθ P

/-- The version of `isWeaklyShiftMixing_iff_jointInvariants_trivial` in discrete time. -/
theorem isWeaklyShiftMixing_iff_jointInvariants_trivial_nat {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℕ → Ω → Ω} (hθ : IsMeasurableFlow θ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsWeaklyShiftMixing (fun s ↦ θ ⌊s⌋₊) P ↔ ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyShiftMixing_iff_jointInvariants_trivial_nat hθ P

/-- Check of `Measure.timeAveragedMap` in discrete time: at an integer time `n > 0` the averaged law
is `n⁻¹ ∑_{k < n} P ∘ θ_k⁻¹`. -/
theorem timeAveragedMap_natFloor_natCast {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℕ → Ω → Ω} (hθ : ∀ k, Measurable (θ k)) (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    P.timeAveragedMap (fun s ↦ θ ⌊s⌋₊) n = (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, P.map (θ k) := by
  exact Kallenberg.Internal.ErgodicTheory.timeAveragedMap_natFloor_natCast hθ P hn

/-- Check of `IsWeaklyErgodic`: the chain on `{0, 1}` that changes its state at every step is weakly
ergodic, but the laws of `θ_n X` for the two initial states stay at distance `2`, so that it is not
strongly ergodic in the sense of Theorem 26.10. The chain that never moves is not weakly ergodic. -/
theorem isWeaklyErgodic_swap_and_not_id :
    IsWeaklyErgodic (fun s : ℝ≥0 ↦ shiftPath ⌊s⌋₊) (Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel ∧
      (∀ n : ℕ, etvDist (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel false).map (shiftPath n))
        (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel true).map (shiftPath n)) = 2) ∧
      ¬ IsWeaklyErgodic (fun s : ℝ≥0 ↦ shiftPath ⌊s⌋₊) (Kernel.id : Kernel Bool Bool).pathKernel := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyErgodic_swap_and_not_id

end ChecksErgodicity

/-! ### Weak ergodicity and mixing, 26.11 -/

section WeakErgodicity

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 26.11, in discrete time: for the Markov chain with one-step kernel
`κ`, on any measurable space, these are equivalent: (i) the invariant σ-field is trivial under
`P_μ`, for every initial distribution `μ`; (ii) `P_μ` is weakly mixing for every `μ`; (iii) every
bounded, measurable, invariant function `f = κ f` is a constant; (iv) the distance in total
variation between `∫_0^1 P_μ ∘ θ_{[st]}⁻¹ ds` and `∫_0^1 P_ν ∘ θ_{[st]}⁻¹ ds` tends to `0` as
`t → ∞`, for all `μ` and `ν`. -/
theorem isWeaklyErgodic_nat_tfae (κ : Kernel S S) [IsMarkovKernel κ] :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (ℕ → S)),
        MeasurableSet[MeasurableSpace.jointInvariants (shiftPath : ℕ → (ℕ → S) → ℕ → S)] A →
          (μ.bind κ.pathKernel) A = 0 ∨ (μ.bind κ.pathKernel) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing (fun s ↦ shiftPath ⌊s⌋₊) (μ.bind κ.pathKernel),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ x, f x = κ.transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic (fun s ↦ shiftPath ⌊s⌋₊) κ.pathKernel] := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyErgodic_nat_tfae κ

/-- [kallenberg2021], Theorem 26.11, in continuous time: let `U` be a set of paths `ℝ₊ → S` on which
the shifts act measurably, for example the right-continuous paths with left limits in a metrizable
space. For a Markov process with paths in `U`, transition kernels `κ t` and laws `P_x`, these are
equivalent: (i) the invariant σ-field is trivial under `P_μ`, for every initial distribution `μ`;
(ii) `P_μ` is weakly mixing for every `μ`; (iii) every bounded, measurable function with `f = κ_t f`
for all `t` is a constant; (iv) the distance in total variation between `∫_0^1 P_μ ∘ θ_{st}⁻¹ ds`
and `∫_0^1 P_ν ∘ θ_{st}⁻¹ ds` tends to `0` as `t → ∞`, for all `μ` and `ν`. On the set of all paths
the shifts are not jointly measurable, and the equivalence can fail, see
`exists_jointInvariants_trivial_and_not_isWeaklyErgodic`. That the `κ t` form a semigroup follows
from `hP`. -/
theorem isWeaklyErgodic_tfae {U : Set (ℝ≥0 → S)} (hU : IsMeasurablePathSpace U) {κ : ℝ≥0 → Kernel S S} {P : Kernel S U}
    (hP : ∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) ((P x).map Subtype.val)) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set U),
        MeasurableSet[MeasurableSpace.jointInvariants hU.shift] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing hU.shift (μ.bind P),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ t x, f x = (κ t).transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic hU.shift P] := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyErgodic_tfae hU hP

/-- [kallenberg2021], Theorem 26.11, in continuous time, for any Markov family whose shifts are
jointly measurable and whose filtration generates the σ-field of the sample space. The transition
kernels are `P_x(X_t ∈ ·)`. The sample space need not be a space of paths, and the shifts need not
be surjective. -/
theorem isWeaklyErgodic_of_isMarkovFamily_tfae {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
    {P : Kernel S Ω} (hP : IsMarkovFamily X 𝓕 θ P) (h𝓕 : ⨆ t, 𝓕 t = m) (hθ : IsMeasurableFlow θ) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set Ω),
        MeasurableSet[MeasurableSpace.jointInvariants θ] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing θ (μ.bind P),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ t x, f x = (P.map (X t)).transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic θ P] := by
  exact Kallenberg.Internal.ErgodicTheory.isWeaklyErgodic_of_isMarkovFamily_tfae hP h𝓕 hθ

/-- [kallenberg2021], Theorem 26.11, the reading in continuous time on the space of all paths does
not hold: (i) implies none of the other conditions. Let the process on `{0, 1}` never move. The
invariant σ-field is trivial, so that (i) holds, see `jointInvariants_shiftPath_nnreal_eq_bot`. But
the function `1_{1}` is invariant and not constant, and all the averaged laws are equal to `P_μ`, so
that (ii), (iii) and (iv) fail. For this process the integrals in (ii) and (iv) have their usual
meaning, since `s ↦ P_μ ∘ θ_s⁻¹` is constant. -/
theorem exists_jointInvariants_trivial_and_not_isWeaklyErgodic :
    ∃ (κ : ℝ≥0 → Kernel Bool Bool) (P : Kernel Bool (ℝ≥0 → Bool)), Kernel.IsTransitionSemigroup κ ∧
      (∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (P x)) ∧
      (∀ (μ : Measure Bool) (A : Set (ℝ≥0 → Bool)), IsProbabilityMeasure μ →
        MeasurableSet[MeasurableSpace.jointInvariants (shiftPath : ℝ≥0 → (ℝ≥0 → Bool) → ℝ≥0 → Bool)] A →
          (μ.bind P) A = 0 ∨ (μ.bind P) A = 1) ∧
      (∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ¬ IsWeaklyShiftMixing shiftPath (μ.bind P)) ∧
      (∃ f : Bool → ℝ, (∀ t x, f x = (κ t).transitionOp f x) ∧ ¬ ∃ c, ∀ x, f x = c) ∧ ¬ IsWeaklyErgodic shiftPath P := by
  exact Kallenberg.Internal.ErgodicTheory.exists_jointInvariants_trivial_and_not_isWeaklyErgodic

end WeakErgodicity

end Kallenberg

