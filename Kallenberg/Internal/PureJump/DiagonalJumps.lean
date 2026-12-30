/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.JumpProcess.EmbeddedChain

/-! # Auxiliary results: First jump and embedded chain from a measurable diagonal

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.DiagonalJumpProcesses`. The
general proofs, which only use that the diagonal of the state space is measurable, are in the
modules `C13Rate` and `C13Embed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.PureJump

section FirstJump

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- [kallenberg2021], Lemma 13.2 (i), on a space with a measurable diagonal: for a non-absorbing
state `x`, the first jump time is, under `P_x`, almost surely finite and exponentially distributed,
with rate `c(x) = (E_x τ_1)⁻¹` in `(0, ∞)`. -/
theorem hasLaw_jumpTime_one_of_measurableEq (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    0 < holdingRate (Q x) ∧ holdingRate (Q x) < ∞ ∧ (∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤) ∧
      HasLaw (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) (expMeasure (holdingRate (Q x)).toReal) (Q x) :=
  Kallenberg.Internal.JumpProcess.hasLaw_jumpTime_one hQ hx

/-- [kallenberg2021], Lemma 13.2 (ii), on a space with a measurable diagonal: for a non-absorbing
state `x`, the path shifted by the first jump time and the first jump time are independent under
`P_x`. -/
theorem indepFun_shiftPath_jumpTime_one_of_measurableEq (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) (fun y : PureJumpPath S ↦ jumpTime y.1 1) (Q x) :=
  Kallenberg.Internal.JumpProcess.indepFun_shiftPath_jumpTime_one hQ hx

/-- On a space with a measurable diagonal, a pure jump-type Markov family has exactly one rate
kernel; it is finite at each state and does not charge the state itself. -/
theorem existsUnique_hasRateKernel_of_measurableEq (hQ : IsPureJumpFamily μ Q) :
    ∃! α : Kernel S S, HasRateKernel μ α ∧ α.IsPointwiseFinite ∧ ∀ x, α x {x} = 0 :=
  Kallenberg.Internal.JumpProcess.existsUnique_hasRateKernel hQ

/-- On a space with a measurable diagonal, the rate kernel is the product of the rate function and
of the jump transition kernel, which is the law of the state at the first jump; a state is absorbing
iff its rate is `0`, and the jump transition kernel is then the Dirac mass at this state. -/
theorem HasRateKernel_jumpKernel_spec_of_measurableEq {α : Kernel S S} (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) (x : S) :
    α x Set.univ = holdingRate (Q x) ∧ (α x = α x Set.univ • α.jumpKernel x) ∧ (IsAbsorbing (Q x) x ↔ α x Set.univ = 0) ∧
      (IsAbsorbing (Q x) x → α.jumpKernel x = Measure.dirac x) ∧
      (¬ IsAbsorbing (Q x) x → ∀ B, MeasurableSet B → α.jumpKernel x B = Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}) :=
  Kallenberg.Internal.JumpProcess.HasRateKernel_jumpKernel_spec hα hQ x

end FirstJump

section EmbeddedChain

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}

/-- [kallenberg2021], Theorem 13.3, on a space with a measurable diagonal: on an extension of the
probability space, a pure jump-type Markov process is represented by its embedded Markov chain `Y`
and by independent exponential clocks `γ`, independent of `Y`. The holding time before the jump
`n + 1` is normalized by the rate of the state `Y n`. The initial distribution is arbitrary, and
absorbing states are allowed. -/
theorem exists_isEmbeddedChain_of_measurableEq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    (hα : HasRateKernel μ α) (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (γ : ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsEmbeddedChain (fun t ↦ X t ∘ π) α Y γ P' :=
  Kallenberg.Internal.JumpProcess.exists_isEmbeddedChain hα hX hj

/-- On a space with a measurable diagonal, two pure jump-type semigroups with the same rate kernel
are equal. -/
theorem HasRateKernel_semigroup_unique_of_measurableEq {μ' : ℝ≥0 → Kernel S S} (hα : HasRateKernel μ α) (hα' : HasRateKernel μ' α) : μ = μ' :=
  Kallenberg.Internal.JumpProcess.HasRateKernel_semigroup_unique hα hα'

end EmbeddedChain

end Kallenberg.Internal.PureJump
