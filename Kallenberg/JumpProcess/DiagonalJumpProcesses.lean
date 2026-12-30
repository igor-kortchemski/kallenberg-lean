/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.PureJump.DiagonalJumps

/-! # First jump and embedded chain on spaces with a measurable diagonal

[kallenberg2021], 13.2, 13.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 13.2: the first jump, and the rate kernel -/

section FirstJump

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- For [kallenberg2021], Lemma 13.2 (i), on a space with a measurable diagonal, the first jump time
`τ_1` from a non-absorbing state `x` is almost surely finite under `P_x` and has exponential law
with rate `c(x) = (E_x τ_1)⁻¹` in `(0, ∞)`. Its survival function is `exp (-c(x) t)` for `t ≥ 0`.
The case of a standard Borel space is `hasLaw_jumpTime_one`. -/
theorem hasLaw_jumpTime_one_of_measurableEq (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    0 < holdingRate (Q x) ∧ holdingRate (Q x) < ∞ ∧ (∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤) ∧
      HasLaw (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) (expMeasure (holdingRate (Q x)).toReal) (Q x) := by
  exact Kallenberg.Internal.PureJump.hasLaw_jumpTime_one_of_measurableEq hQ hx

/-- [kallenberg2021], Lemma 13.2 (ii), on a space with a measurable diagonal: for a non-absorbing
state `x`, the shifted path `θ_{τ_1} X` and the first jump time `τ_1` are independent under `P_x`.
The time is almost surely finite, so the value used where `τ_1 = ⊤` plays no role. The case of a
standard Borel space is `indepFun_shiftPath_jumpTime_one`. -/
theorem indepFun_shiftPath_jumpTime_one_of_measurableEq (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) (fun y : PureJumpPath S ↦ jumpTime y.1 1) (Q x) := by
  exact Kallenberg.Internal.PureJump.indepFun_shiftPath_jumpTime_one_of_measurableEq hQ hx

/-- [kallenberg2021], after Lemma 13.2, on a space with a measurable diagonal: the rate kernel
exists, that is, it is a measurable function of the state. It is determined by the semigroup, it is
finite at each state, and it does not charge the state itself. So the hypothesis `HasRateKernel μ α`
of `exists_isEmbeddedChain_of_measurableEq` can be satisfied for every pure jump-type Markov family.
-/
theorem existsUnique_hasRateKernel_of_measurableEq (hQ : IsPureJumpFamily μ Q) :
    ∃! α : Kernel S S, HasRateKernel μ α ∧ α.IsPointwiseFinite ∧ ∀ x, α x {x} = 0 := by
  exact Kallenberg.Internal.PureJump.existsUnique_hasRateKernel_of_measurableEq hQ

/-- [kallenberg2021], after Lemma 13.2, on a space with a measurable diagonal: `α = c μ`, where
`c(x) = α(x, S)` is the rate function and `μ` is the jump transition kernel,
`μ(x, B) = P_x(X_{τ_1} ∈ B)`, with the convention `X_∞ = x` for an absorbing state `x`. A state is
absorbing iff its rate is `0`. This identifies the kernel `α.jumpKernel` of
`exists_isEmbeddedChain_of_measurableEq` with the kernel `μ` of the book. -/
theorem _root_.ProbabilityTheory.HasRateKernel.jumpKernel_spec_of_measurableEq {α : Kernel S S} (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) (x : S) :
    α x Set.univ = holdingRate (Q x) ∧ (α x = α x Set.univ • α.jumpKernel x) ∧ (IsAbsorbing (Q x) x ↔ α x Set.univ = 0) ∧
      (IsAbsorbing (Q x) x → α.jumpKernel x = Measure.dirac x) ∧
      (¬ IsAbsorbing (Q x) x → ∀ B, MeasurableSet B → α.jumpKernel x B = Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}) := by
  exact Kallenberg.Internal.PureJump.HasRateKernel_jumpKernel_spec_of_measurableEq hα hQ x

end FirstJump

/-! ### 13.3: the embedded Markov chain -/

section EmbeddedChain

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}

/-- [kallenberg2021], Theorem 13.3, on a space with a measurable diagonal: let `X` be a pure
jump-type Markov process with rate kernel `α = c μ`. On an extension of the probability space, which
carries the randomization variables, there are a Markov chain `Y` with transition kernel `μ` and
i.i.d. exponential variables `γ_n` with mean `1`, independent of `Y`, such that almost surely, for
all `n`, (i) `X_t = Y_n` for `t ∈ [τ_n, τ_{n+1})`, and (ii) `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`. The
initial distribution is arbitrary, and absorbing states are allowed. The case of a standard Borel
space is `exists_isEmbeddedChain`. -/
theorem exists_isEmbeddedChain_of_measurableEq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    (hα : HasRateKernel μ α) (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (γ : ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsEmbeddedChain (fun t ↦ X t ∘ π) α Y γ P' := by
  exact Kallenberg.Internal.PureJump.exists_isEmbeddedChain_of_measurableEq hα hX hj

/-- [kallenberg2021], before Theorem 13.3, on a space with a measurable diagonal: the laws `P_x` are
determined by the rate kernel. Two semigroups with the same rate kernel are equal; the laws `P_x`
are then equal by `ProbabilityTheory.IsPureJumpFamily.unique`. -/
theorem _root_.ProbabilityTheory.HasRateKernel.semigroup_unique_of_measurableEq {μ' : ℝ≥0 → Kernel S S} (hα : HasRateKernel μ α) (hα' : HasRateKernel μ' α) : μ = μ' := by
  exact Kallenberg.Internal.PureJump.HasRateKernel_semigroup_unique_of_measurableEq hα hα'

end EmbeddedChain

end Kallenberg
