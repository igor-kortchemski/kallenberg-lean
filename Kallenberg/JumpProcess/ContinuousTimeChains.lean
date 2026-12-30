/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.BackwardEquation
public import Kallenberg.Internal.JumpProcess.ContinuousTimeChains
public import Kallenberg.Internal.JumpProcess.Ergodic
public import Kallenberg.Internal.JumpProcess.ReturnTimes

/-! # The backward equation and continuous-time Markov chains

[kallenberg2021], 13.9 to 13.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace Kallenberg

/-! ### 13.9 and 13.10: the backward equation, invariant distributions -/

section Backward

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}

/-- [kallenberg2021], Theorem 13.9 (Kolmogorov), formula (6): let `α` be the rate kernel of a pure
jump-type Markov process with transition kernels `μ_t`, let `f` be bounded and measurable, and
`T_t f(x) = ∫ f dμ_t(x, ·)`. For fixed `x`, the function `t ↦ T_t f(x)` has at every `t ≥ 0` the
derivative `∫ (T_t f(y) - T_t f(x)) α(x, dy)`, one-sided at `t = 0`, and this derivative is
continuous in `t`. -/
theorem hasDerivWithinAt_semigroup (hα : HasRateKernel μ α) {f : S → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) t) ∧
      Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  exact Kallenberg.Internal.JumpProcess.hasDerivWithinAt_semigroup hα hf hbdd x

/-- [kallenberg2021], Proposition 13.10: let `X` be a pure jump-type Markov process with rate kernel
`α = c μ`, and `Y` its embedded chain, with transition kernel `μ`. A probability measure `ν` with
`∫ c dν < ∞` is invariant for `X` iff the measure `c · ν`, with density `c` with respect to `ν`, is
invariant for `Y`. The measure `c · ν` is finite; its total mass need not be `1`, and it may be `0`.
-/
theorem invariant_iff_invariant_jumpKernel (hα : HasRateKernel μ α) (ν : Measure S)
    [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    (∀ t, (μ t).Invariant ν) ↔ α.jumpKernel.Invariant (ν.withDensity fun x ↦ α x Set.univ) := by
  exact Kallenberg.Internal.JumpProcess.invariant_iff_invariant_jumpKernel hα ν hc

end Backward

/-! ### 13.11 to 13.13: continuous-time Markov chains -/

section Chains

variable {S : Type*} [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]
  {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}

/-- [kallenberg2021], Lemma 13.11: for a continuous-time Markov chain with transition functions
`p^t_{ij} = μ_t(i, {j})`, and fixed `i`, `j`, exactly one of two cases occurs: `p^t_{ij} > 0` for
all `t > 0`, or `p^t_{ij} = 0` for all `t ≥ 0`. -/
theorem transition_pos_xor_eq_zero (hQ : IsPureJumpFamily μ Q) (i j : S) :
    Xor (∀ t, 0 < t → 0 < μ t i {j}) (∀ t, μ t i {j} = 0) := by
  exact Kallenberg.Internal.JumpProcess.transition_pos_xor_eq_zero hQ i j

/-- [kallenberg2021], Lemma 13.11, last assertion: `p^t_{ii} > 0` for all `t ≥ 0` and `i`. -/
theorem transition_self_pos (hQ : IsPureJumpFamily μ Q) (t : ℝ≥0) (i : S) : 0 < μ t i {i} := by
  exact Kallenberg.Internal.JumpProcess.transition_self_pos hQ t i

/-- [kallenberg2021], after Lemma 13.11: a continuous-time chain is irreducible iff its embedded
chain is. -/
theorem isIrreducibleSemigroup_iff (hα : HasRateKernel μ α) :
    IsIrreducibleSemigroup μ ↔ α.jumpKernel.IsIrreducibleChain := by
  exact Kallenberg.Internal.JumpProcess.isIrreducibleSemigroup_iff hα

/-- [kallenberg2021], after Lemma 13.11: almost surely, the set of times `t > 0` with `X_t = j` is
bounded iff the set of `n > 0` with `Y_n = j` is, where `Y` is the embedded chain of `X`. The book
says it for irreducible chains; this is not needed. The initial distribution is arbitrary. -/
theorem bddAbove_visits_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (hα : HasRateKernel μ α)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) (hY : IsEmbeddedChain X α Y γ P) (j : S) :
    ∀ᵐ ω ∂P, BddAbove {t : ℝ≥0 | 0 < t ∧ X t ω = j} ↔ BddAbove {n : ℕ | 0 < n ∧ Y n ω = j} := by
  exact Kallenberg.Internal.JumpProcess.bddAbove_visits_iff hα hj hY j

/-- [kallenberg2021], after Lemma 13.11, recurrence and transience of an irreducible chain in
continuous time: if the embedded chain has a recurrent state, then the sets `{t ; X_t = j}` are
almost surely unbounded under `P_i`, for all `i`, `j`; if it has a transient state, they are almost
surely bounded. -/
theorem visits_unbounded_or_bounded (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α)
    (hirr : IsIrreducibleSemigroup μ) :
    ((∃ k, α.jumpKernel.IsRecurrentState k) →
      ∀ i j, ∀ᵐ y ∂Q i, ¬ BddAbove {t : ℝ≥0 | y.1 t = j}) ∧
    ((∃ k, α.jumpKernel.IsTransientState k) →
      ∀ i j, ∀ᵐ y ∂Q i, BddAbove {t : ℝ≥0 | y.1 t = j}) := by
  exact Kallenberg.Internal.JumpProcess.visits_unbounded_or_bounded hQ hα hirr

/-- [kallenberg2021], Theorem 13.12 (Kolmogorov): for an irreducible continuous-time Markov chain,
exactly one of two cases occurs. (i) There is a unique invariant distribution `ν`; it satisfies
`ν {i} > 0` for every `i`, and for every initial distribution `ρ` the law `P_ρ ∘ θ_t⁻¹` of the
shifted path converges to `P_ν` in total variation, on the path space. (ii) There is no invariant
distribution, and `p^t_{ij} → 0` for all `i`, `j`. -/
theorem convergence_dichotomy_continuousTime (hQ : IsPureJumpFamily μ Q) (hirr : IsIrreducibleSemigroup μ) :
    Xor
      (∃ ν : Measure S, IsInvariantLaw μ ν ∧ (∀ ν', IsInvariantLaw μ ν' → ν' = ν) ∧
        (∀ i, 0 < ν {i}) ∧
        ∀ ρ : Measure S, IsProbabilityMeasure ρ →
          Tendsto (fun t : ℝ≥0 ↦ etvDist ((ρ.bind Q).map fun y ↦ shiftPath t y.1)
            ((ν.bind Q).map Subtype.val)) atTop (𝓝 0))
      ((∀ ν : Measure S, ¬ IsInvariantLaw μ ν) ∧
        ∀ i j, Tendsto (fun t ↦ μ t i {j}) atTop (𝓝 0)) := by
  exact Kallenberg.Internal.JumpProcess.convergence_dichotomy hQ hirr

/-- [kallenberg2021], after Theorem 13.12: an irreducible chain which is transient, that is, whose
embedded chain has a transient state, satisfies condition (ii) of the theorem. -/
theorem tendsto_zero_of_isTransientState (hα : HasRateKernel μ α) (hirr : IsIrreducibleSemigroup μ)
    {k : S} (hk : α.jumpKernel.IsTransientState k) :
    (∀ ν : Measure S, ¬ IsInvariantLaw μ ν) ∧ ∀ i j, Tendsto (fun t ↦ μ t i {j}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.JumpProcess.tendsto_zero_of_isTransientState hα hirr hk

/-- [kallenberg2021], Theorem 13.13 (Kolmogorov), formula (8): for a continuous-time Markov chain
and states `i`, `j` with `j` non-absorbing, `p^t_{ij} → P_i(τ_j < ∞) / (c_j E_j τ_j)` as `t → ∞`.
The chain need not be irreducible. The quotient is taken in `[0, ∞]`; if `E_j τ_j = ∞`, the limit is
`0`. -/
theorem tendsto_transition (hQ : IsPureJumpFamily μ Q) (i : S) {j : S} (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun t ↦ μ t i {j}) atTop
      (𝓝 (Q i {y | returnTime j y.1 < ⊤} /
        (holdingRate (Q j) * ∫⁻ y, timeToENNReal (returnTime j y.1) ∂Q j))) := by
  exact Kallenberg.Internal.JumpProcess.tendsto_transition hQ i hj

end Chains

end Kallenberg

