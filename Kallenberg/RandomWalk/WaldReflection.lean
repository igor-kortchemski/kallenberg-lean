/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Internal.RandomWalk.Wald
public import Kallenberg.Internal.RandomWalk.Returns
public import Kallenberg.Internal.RandomWalk.FirstMaximum

/-! # Wald's identities, returns to zero, reflection and the first maximum

[kallenberg2021], 12.9 to 12.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `IsSimpleSymmetricWalk`: an integer-valued process is, in `ℝ`, a simple, symmetric
random walk iff it is a random walk with steps `1` and `-1`, each of probability `1/2`. -/
theorem isSimpleSymmetricWalk_intCast_iff {Y : ℕ → Ω → ℤ} :
    IsSimpleSymmetricWalk (fun n ω ↦ (Y n ω : ℝ)) P ↔
      IsRandomWalk Y P ∧ P {ω | Y 1 ω = 1} = 1 / 2 ∧ P {ω | Y 1 ω = -1} = 1 / 2 := by
  exact Kallenberg.Internal.RandomWalk.isSimpleSymmetricWalk_intCast_iff

/-- Check of `halfLastReturn`: for a sequence started at `0`, it is the maximum of the set in the
book. -/
theorem isGreatest_halfLastReturn [Zero E] {x : ℕ → E} (hx : x 0 = 0) (n : ℕ) :
    IsGreatest {k | k ≤ n ∧ x (2 * k) = 0} (halfLastReturn x n) := by
  exact Kallenberg.Internal.RandomWalk.isGreatest_halfLastReturn hx n

/-- Check of `reflectedAt`: it is `X n` for `n ≤ τ`, and `X_τ - (X n - X_τ)` from the time `τ` on.
-/
theorem reflectedAt_eq {ι : Type*} [LinearOrder ι] [Nonempty ι] [AddCommGroup E] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) (n : ι) (ω : Ω) :
    ((n : WithTop ι) ≤ τ ω → reflectedAt X τ n ω = X n ω) ∧
      ∀ s : ι, τ ω = s → s ≤ n → reflectedAt X τ n ω = X s ω - (X n ω - X s ω) := by
  exact Kallenberg.Internal.RandomWalk.reflectedAt_eq X τ n ω

/-- Check of `reflectedAt`: for real processes on `ℝ≥0`, it is the process of Lemma 14.14. -/
theorem reflectedAt_eq_reflectedProcess (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    reflectedAt X τ = reflectedProcess X τ := by
  exact Kallenberg.Internal.RandomWalk.reflectedAt_eq_reflectedProcess X τ

/-- Check of `firstMaxTime`: it is the first index at which the largest of `x 0, …, x n` is
attained. -/
theorem firstMaxTime_spec (x : ℕ → ℝ) (n : ℕ) :
    firstMaxTime x n ≤ n ∧ (∀ j ≤ n, x j ≤ x (firstMaxTime x n)) ∧
      ∀ j < firstMaxTime x n, x j < x (firstMaxTime x n) := by
  exact Kallenberg.Internal.RandomWalk.firstMaxTime_spec x n

end Checks

/-! ### 12.9: the Wald equations -/

section Wald

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 12.9 (i) (Wald): let `X` be a real `𝓕`-random walk with integrable
steps, and `τ` an `𝓕`-optional time with `E τ < ∞`. Then `X_τ` is integrable and
`E X_τ = E ξ₁ · E τ`. The time is almost surely finite, so the value of `X_τ` where `τ = ⊤` plays no
role. -/
theorem integral_stoppedValue_eq_mul {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hint : Integrable (X 1) P) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ)
    (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    Integrable (stoppedValue X τ) P ∧
      ∫ ω, stoppedValue X τ ω ∂P = (∫ ω, X 1 ω ∂P) * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  exact Kallenberg.Internal.RandomWalk.integral_stoppedValue_eq_mul hX hint hτ hτ1

/-- [kallenberg2021], Theorem 12.9 (ii) (Wald): let `X` be a real `𝓕`-random walk whose steps have
mean `0` and a finite variance, and `τ` an `𝓕`-optional time with `E τ < ∞`. Then `X_τ` is square
integrable and `E X_τ² = Var(ξ₁) · E τ`. -/
theorem integral_stoppedValue_sq_eq_mul {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hL2 : MemLp (X 1) 2 P) (hmean : ∫ ω, X 1 ω ∂P = 0) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ)
    (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    MemLp (stoppedValue X τ) 2 P ∧
      ∫ ω, stoppedValue X τ ω ^ 2 ∂P = Var[X 1; P] * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  exact Kallenberg.Internal.RandomWalk.integral_stoppedValue_sq_eq_mul hX hL2 hmean hτ hτ1

/-- [kallenberg2021], Theorem 12.9 (iii) (Wald): let `X` be a real random walk whose steps have a
finite variance, and `τ` a random time independent of the whole process `X`, with `E τ² < ∞`. Then
`X_τ` is square integrable and `Var(X_τ) = Var(ξ₁) · E τ + (E ξ₁)² · Var(τ)`. The book also assumes
that `X` is an `𝓕`-random walk and `τ` an `𝓕`-optional time; neither is needed. The time is almost
surely finite, and `Var(τ)` is the variance of its value in `ℕ`. -/
theorem variance_stoppedValue_eq_add (hX : IsRandomWalk X P) (hL2 : MemLp (X 1) 2 P) {τ : Ω → ℕ∞}
    (hτm : AEMeasurable τ P) (hind : IndepFun (fun ω n ↦ X n ω) τ P)
    (hτ2 : ∫⁻ ω, (τ ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    MemLp (stoppedValue X τ) 2 P ∧
      Var[stoppedValue X τ; P] = Var[X 1; P] * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal +
        (∫ ω, X 1 ω ∂P) ^ 2 * Var[fun ω ↦ ((τ ω).toNat : ℝ); P] := by
  exact Kallenberg.Internal.RandomWalk.variance_stoppedValue_eq_add hX hL2 hτm hind hτ2

end Wald

/-! ### 12.10 and formula (3): returns to the origin -/

section LastReturn

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], formula (3): for a simple, symmetric random walk,
`P(X_{2n} = 0) = u_n = 2^{-2n} (2n choose n)` for every `n ≥ 0`. -/
theorem measureReal_eq_zero_eq_returnProb (hX : IsSimpleSymmetricWalk X P) (n : ℕ) :
    P.real {ω | X (2 * n) ω = 0} = returnProb n := by
  exact Kallenberg.Internal.RandomWalk.measureReal_eq_zero_eq_returnProb hX n

/-- [kallenberg2021], Theorem 12.10 (Feller): for a simple, symmetric random walk, let `σ_n` be the
largest `k ≤ n` with `X_{2k} = 0`. Then `P(σ_n = k) = u_k u_{n-k}` for `0 ≤ k ≤ n`. -/
theorem measureReal_halfLastReturn_eq (hX : IsSimpleSymmetricWalk X P) {k n : ℕ} (hk : k ≤ n) :
    P.real {ω | halfLastReturn (fun j ↦ X j ω) n = k} = returnProb k * returnProb (n - k) := by
  exact Kallenberg.Internal.RandomWalk.measureReal_halfLastReturn_eq hX hk

end LastReturn

/-! ### 12.11: the reflection principle -/

section Reflection

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]

/-- [kallenberg2021], Lemma 12.11 (reflection principle, André): let `X` be an `𝓕`-random walk whose
steps have a symmetric law, and `τ` an `𝓕`-optional time, possibly infinite. Then the process
reflected at `τ`, `X_{n ∧ τ} - (X n - X_{n ∧ τ})`, has the law of `X` on the space of sequences. The
values are in any measurable abelian group, for example `ℝᵈ`, `ℝ` or `ℤ`. The optional times of the
filtration induced by `X` are covered, by `isRandomWalkFor_induced`. -/
theorem identDistrib_reflectedAt {X : ℕ → Ω → E} {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ) :
    IdentDistrib (fun ω n ↦ reflectedAt X τ n ω) (fun ω n ↦ X n ω) P P := by
  exact Kallenberg.Internal.RandomWalk.identDistrib_reflectedAt hX hsymm hτ

/-! ### Formula (4): reversal of the steps -/

/-- [kallenberg2021], after formula (4): for any random walk, `(ξ₁, …, ξ_n)` and `(ξ_n, …, ξ₁)` have
the same law. The book's `ξ_j` is `X j - X (j - 1)`. -/
theorem identDistrib_steps_rev {X : ℕ → Ω → E} (hX : IsRandomWalk X P) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ X ((i : ℕ) + 1) ω - X (i : ℕ) ω)
      (fun ω (i : Fin n) ↦ X (n - (i : ℕ)) ω - X (n - 1 - (i : ℕ)) ω) P P := by
  exact Kallenberg.Internal.RandomWalk.identDistrib_steps_rev hX n

/-- [kallenberg2021], formula (4): for any random walk, `(X_1, …, X_n)` has the law of
`(X_n - X_{n-1}, …, X_n - X_0)`. The coordinate `i = 0, …, n - 1` is `X (i + 1)` on the left and
`X n - X (n - 1 - i)` on the right. -/
theorem identDistrib_reversed {X : ℕ → Ω → E} (hX : IsRandomWalk X P) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ X ((i : ℕ) + 1) ω)
      (fun ω (i : Fin n) ↦ X n ω - X (n - 1 - (i : ℕ)) ω) P P := by
  exact Kallenberg.Internal.RandomWalk.identDistrib_reversed hX n

end Reflection

/-! ### 12.12: the first maximum -/

section FirstMaximum

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 12.12 (Sparre Andersen): let `X` be a real random walk whose steps
have a symmetric law without atoms, and let `τ_n` be the first index at which `max_{k ≤ n} X_k` is
attained. Let `σ_n` be the last return of Theorem 12.10 for a simple, symmetric random walk `Y`,
possibly on another probability space. Then `τ_n` and `σ_n` have the same law, for each `n ≥ 0`. -/
theorem identDistrib_firstMaxTime_halfLastReturn (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1)))
    {Y : ℕ → Ω' → ℝ} (hY : IsSimpleSymmetricWalk Y P') (n : ℕ) :
    IdentDistrib (fun ω ↦ firstMaxTime (fun k ↦ X k ω) n) (fun ω ↦ halfLastReturn (fun k ↦ Y k ω) n) P P' := by
  exact Kallenberg.Internal.RandomWalk.identDistrib_firstMaxTime_halfLastReturn hX hsymm hdiff hY n

/-- [kallenberg2021], Theorem 12.12 combined with Theorem 12.10, without a second random walk:
`P(τ_n = k) = u_k u_{n-k}` for `0 ≤ k ≤ n`. -/
theorem measureReal_firstMaxTime_eq (hX : IsRandomWalk X P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) (hdiff : NullSingletonClass (P.map (X 1))) {k n : ℕ}
    (hk : k ≤ n) :
    P.real {ω | firstMaxTime (fun j ↦ X j ω) n = k} = returnProb k * returnProb (n - k) := by
  exact Kallenberg.Internal.RandomWalk.measureReal_firstMaxTime_eq hX hsymm hdiff hk

end FirstMaximum

end Kallenberg

