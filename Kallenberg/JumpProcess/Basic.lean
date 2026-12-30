/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.StrongMarkov
public import Kallenberg.Internal.JumpProcess.RateKernel

/-! # Pure jump-type Markov processes

[kallenberg2021], 13.1 and 13.2.

The module begins with checks of the definitions, and with the existence and the measurability of
the rate kernel. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace Kallenberg

/-! ### Checks: paths and jump times -/

section PathChecks

variable {S : Type*}

/-- Check of `jumpTime`: for a path of pure jump type, `τ_{n+1} = t` iff `τ_n` is a finite time
`s < t`, the path is constant on `[s, t)`, and it has another value at `t`. So the jump times are
attained and strictly increasing while finite. -/
theorem jumpTime_succ_eq_coe_iff {x : ℝ≥0 → S} (hx : IsPureJumpPath x) (n : ℕ) (t : ℝ≥0) :
    jumpTime x (n + 1) = t ↔ ∃ s : ℝ≥0, jumpTime x n = s ∧ s < t ∧ x t ≠ x s ∧
      ∀ r, s ≤ r → r < t → x r = x s := by
  exact Kallenberg.Internal.JumpProcess.jumpTime_succ_eq_coe_iff hx n t

/-- Check of `IsPureJumpPath` and `jumpTime`: a path is of pure jump type iff every time `t` lies in
an interval `[τ_n, τ_{n+1})`. In particular `τ_n → ∞`: there are finitely many jumps in bounded
time. -/
theorem isPureJumpPath_iff_exists_jumpTime {x : ℝ≥0 → S} :
    IsPureJumpPath x ↔ ∀ t : ℝ≥0, ∃ n, jumpTime x n ≤ t ∧ t < jumpTime x (n + 1) := by
  exact Kallenberg.Internal.JumpProcess.isPureJumpPath_iff_exists_jumpTime

/-- [kallenberg2021], start of Chapter 13: the jump times of a process are optional. Here all paths
are of pure jump type, and the filtration need not be right-continuous. The states are observable,
since `S` is a Borel space. -/
theorem isStoppingTime_jumpTime {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} (hX : Adapted 𝓕 X)
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ jumpTime (fun t ↦ X t ω) n := by
  exact Kallenberg.Internal.JumpProcess.isStoppingTime_jumpTime hX hj n

end PathChecks

/-! ### Checks: the laws `P_x` and the rate kernel -/

section FamilyChecks

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
  {α : Kernel S S}

/-- [kallenberg2021], start of Chapter 13: if for every state `x` there is a Markov process with
transition semigroup `μ`, started from `x`, whose paths are almost surely of pure jump type, then
the laws `P_x` on the space of such paths exist, and form a kernel. The processes may live on
different spaces. -/
theorem exists_isPureJumpFamily (hμ : Kernel.IsTransitionSemigroup μ) {Ω : S → Type*}
    {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (hj : ∀ x, ∀ᵐ ω ∂P x, IsPureJumpPath fun t ↦ X x t ω) :
    ∃ Q : Kernel S (PureJumpPath S), IsPureJumpFamily μ Q := by
  exact Kallenberg.Internal.JumpProcess.exists_isPureJumpFamily hμ hX h0 hj

/-- The laws `P_x` are determined by the semigroup. -/
theorem _root_.ProbabilityTheory.IsPureJumpFamily.unique {Q' : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q)
    (hQ' : IsPureJumpFamily μ Q') : Q = Q' := by
  exact Kallenberg.Internal.JumpProcess.IsPureJumpFamily_unique hQ hQ'

/-- [kallenberg2021], start of Chapter 13: a pure jump-type Markov process with initial distribution
`ν` has, on the path space, the law `P_ν = ∫ P_x ν(dx)`. -/
theorem map_path_eq_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} (hQ : IsPureJumpFamily μ Q)
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) :
    P.map (fun ω t ↦ X t ω) = ((P.map (X 0)).bind Q).map Subtype.val := by
  exact Kallenberg.Internal.JumpProcess.map_path_eq_bind hQ hX

variable [StandardBorelSpace S]

/-- [kallenberg2021], after Lemma 13.2: the rate kernel exists, that is, it is a measurable function
of the state. It is determined by the semigroup, it is finite at each state, and it does not charge
the state itself. -/
theorem existsUnique_hasRateKernel (hQ : IsPureJumpFamily μ Q) :
    ∃! α : Kernel S S, HasRateKernel μ α ∧ α.IsPointwiseFinite ∧ ∀ x, α x {x} = 0 := by
  exact Kallenberg.Internal.JumpProcess.existsUnique_hasRateKernel hQ

/-- [kallenberg2021], after Lemma 13.2: the rate kernel is determined by the semigroup, it is finite
at each state, and it does not charge the state itself. -/
theorem _root_.ProbabilityTheory.HasRateKernel.spec (hα : HasRateKernel μ α) :
    α.IsPointwiseFinite ∧ (∀ x, α x {x} = 0) ∧ ∀ α', HasRateKernel μ α' → α' = α := by
  exact Kallenberg.Internal.JumpProcess.HasRateKernel_properties hα

/-- [kallenberg2021], after Lemma 13.2: `α = c μ`, where `c(x) = α(x, S)` is the rate function and
`μ` is the jump transition kernel, `μ(x, B) = P_x(X_{τ_1} ∈ B)`, with the convention `X_∞ = x` for
an absorbing state `x`. A state is absorbing iff its rate is `0`. -/
theorem _root_.ProbabilityTheory.HasRateKernel.jumpKernel_spec (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) (x : S) :
    α x Set.univ = holdingRate (Q x) ∧ (α x = α x Set.univ • α.jumpKernel x) ∧
      (IsAbsorbing (Q x) x ↔ α x Set.univ = 0) ∧
      (IsAbsorbing (Q x) x → α.jumpKernel x = Measure.dirac x) ∧
      (¬ IsAbsorbing (Q x) x → ∀ B, MeasurableSet B →
        α.jumpKernel x B = Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}) := by
  exact Kallenberg.Internal.JumpProcess.HasRateKernel_jumpKernel_spec hα hQ x

/-- [kallenberg2021], before Lemma 13.2: the two forms of the definition of an absorbing state
agree. -/
theorem isAbsorbing_iff_jumpTime (hQ : IsPureJumpFamily μ Q) (x : S) :
    IsAbsorbing (Q x) x ↔ ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := by
  exact Kallenberg.Internal.JumpProcess.isAbsorbing_iff_jumpTime hQ x

/-- Check on constant processes: the identity semigroup has rate kernel `0`. -/
theorem hasRateKernel_id : HasRateKernel (fun _ : ℝ≥0 ↦ (Kernel.id : Kernel S S)) 0 := by
  exact Kallenberg.Internal.JumpProcess.hasRateKernel_id

end FamilyChecks

/-! ### 13.1: the strong Markov property -/

section StrongMarkov

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (ℝ≥0 → S)}

/-- [kallenberg2021], Theorem 13.1 (Doob), for weakly optional times: let `X` be a Markov process
for `𝓕`, with transition kernels `μ (t - s)` and almost surely paths of pure jump type, and let
`Q x` be the path law `P_x`. For a weakly `𝓕`-optional time `τ`,
`P(θ_τ X ∈ A | 𝓕_{τ+}) = P_{X_τ}(A)` a.s. on `{τ < ∞}`. The space `S` is any measurable space. -/
theorem hasStrongMarkovAt_pureJump_of_isWeaklyOptional (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.rightSpace P := by
  exact Kallenberg.Internal.JumpProcess.hasStrongMarkovAt_of_isWeaklyOptional hX hj hQ hτ

/-- [kallenberg2021], Theorem 13.1 (Doob), for a right-continuous filtration, the book's convention
in this chapter: the strong Markov property holds at every optional time `τ`, for the σ-field `𝓕_τ`.
The paths are almost surely of pure jump type. -/
theorem hasStrongMarkovAt_of_isRightContinuous [𝓕.IsRightContinuous]
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  exact Kallenberg.Internal.JumpProcess.hasStrongMarkovAt_of_isRightContinuous hX hj hQ hτ

/-- [kallenberg2021], Theorem 13.1 (Doob), for any filtration for which `X` is Markov: the strong
Markov property holds at every optional time `τ`, for the σ-field `𝓕_τ`. Here all paths are of pure
jump type, as on the canonical path space: without a right-continuous filtration, an exceptional
null set could prevent `X_τ` from being `𝓕_τ`-measurable. -/
theorem hasStrongMarkovAt_of_isStoppingTime (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  exact Kallenberg.Internal.JumpProcess.hasStrongMarkovAt_of_isStoppingTime hX hj hQ hτ

/-- [kallenberg2021], start of Chapter 13: a pure jump-type process which is Markov for `𝓕` is
Markov for the right-continuous filtration `𝓕⁺`, with the same kernels. -/
theorem hasTransitionKernels_rightCont (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    HasTransitionKernels X 𝓕.rightCont (fun s t ↦ μ (t - s)) P := by
  exact Kallenberg.Internal.JumpProcess.hasTransitionKernels_rightCont hX hj

end StrongMarkov

/-! ### 13.2: the first jump -/

section FirstJump

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {μ : ℝ≥0 → Kernel S S}
  {Q : Kernel S (PureJumpPath S)}

/-- [kallenberg2021], Lemma 13.2 (i): for a non-absorbing state `x`, the first jump time `τ_1` is,
under `P_x`, almost surely finite and exponentially distributed, with rate `c(x) = (E_x τ_1)⁻¹` in
`(0, ∞)`: `P_x(τ_1 > t) = exp(-c(x) t)`. -/
theorem hasLaw_jumpTime_one (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    0 < holdingRate (Q x) ∧ holdingRate (Q x) < ∞ ∧ (∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤) ∧
      HasLaw (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ))
        (expMeasure (holdingRate (Q x)).toReal) (Q x) := by
  exact Kallenberg.Internal.JumpProcess.hasLaw_jumpTime_one hQ hx

/-- [kallenberg2021], Lemma 13.2 (ii): for a non-absorbing state `x`, the shifted path `θ_{τ_1} X`
and the first jump time `τ_1` are independent under `P_x`. The time is almost surely finite, so the
value used where `τ_1 = ⊤` plays no role. -/
theorem indepFun_shiftPath_jumpTime_one (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1)
      (fun y : PureJumpPath S ↦ jumpTime y.1 1) (Q x) := by
  exact Kallenberg.Internal.JumpProcess.indepFun_shiftPath_jumpTime_one hQ hx

end FirstJump

end Kallenberg

