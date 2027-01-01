/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Counterexamples.DefinitionsConditional
public import Kallenberg.Internal.Counterexamples.JumpSemigroup
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.OptionalJumpDefinitions

/-! # Counterexamples on discounted compensators, pure jump processes and limits of Feller processes

[kallenberg2021], 10.24, 10.25, 13.3, 13.8, 17.25 and 17.28.

* Each statement gives the example, the hypotheses that it satisfies, and the conclusion that fails
  for the reading described before it. The comments name the results that hold.
* In 10.24, 17.25 and 17.28 the example does not depend on chance: `P` is any probability measure
  and the filtrations are arbitrary. In particular they can be right-continuous and complete.
* An extension of a probability space is a probability space with a measure preserving map onto it.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe v

namespace Kallenberg

/-! ### 10.24 and 10.25: the formula for the discounted compensator, taken literally -/

section TailDiscount

variable {Ω : Type*} {m : MeasurableSpace Ω}

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 10.24: with formula (5) taken literally, the random measure `ζ` is not
unique. Let `τ = 1`, with one mark. The compensator is `δ_1`, and every `ζ = c δ_1` with `0 < c ≤ 1`
is a solution, since the weight at time `1` is `1 / c`. With the denominator `1 - ζ ((0, r) × S)`
there is exactly one solution, almost surely, see
`Kallenberg.exists_isDiscountedCompensator_and_unique`. -/
theorem exists_isTailDiscountedCompensator_not_unique (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η : Ω → Measure (ℝ≥0 × Unit)),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
      (∀ c : ℝ≥0∞, 0 < c → c ≤ 1 → IsTailDiscountedCompensator 𝓕 P τ η fun _ ↦ c • Measure.dirac (1, ())) ∧
      ¬ ∀ ζ ζ' : Ω → Measure (ℝ≥0 × Unit), IsTailDiscountedCompensator 𝓕 P τ η ζ → IsTailDiscountedCompensator 𝓕 P τ η ζ' →
        ∀ᵐ ω ∂P, ζ' ω = ζ ω := by
  exact Internal.Counterexamples.JumpSemigroup.exists_isTailDiscountedCompensator_not_unique 𝓕

/-- Counterexamples for [kallenberg2021], Theorem 10.24 (i), (ii) and (v), with formula (5) taken
literally. Let `τ = 1`, with one mark, `η = δ_1` and `ζ = δ_1 / 2`. Then `Z_t = 1` for `t < 1` and
`Z_t = 1/2` for `t ≥ 1`. At time `1`: (i) `Z_- · η = δ_1`, which is not `ζ`, and
`1 - ∫_{(0, 1]} Z_- dη̄ = 0`, which is not `Z_1`; (ii) the diffuse part of `η̄` is `0` and the
product is `1 - Δη̄_1 = 0`, which is not `Z_1`; (v) `Y = Z⁻¹` has `Y_1 = 2`, but
`1 + ∫_{(0, 1]} Y dη̄ = 3`, where `Y_0 = 1`; that is, `ΔY_1 = 1` and `Y_1 Δη̄_1 = 2`. With the
denominator `1 - ζ ((0, r) × S)` all three hold, see `Kallenberg.ae_eq_weightedMeasure_and_unique`,
`Kallenberg.ae_survivalProcess_eq_exp_mul_tprod` and `Kallenberg.ae_inv_survivalProcess_eq`. -/
theorem exists_isTailDiscountedCompensator_survivalProcess_ne (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧ IsTailDiscountedCompensator 𝓕 P τ η ζ ∧
      (∀ t ω, survivalProcess ζ t ω = if t < 1 then 1 else 2⁻¹) ∧
      (∀ ω, ζ ω ≠ weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival ζ t ω)) η ω) ∧
      (∀ ω, survivalProcess ζ 1 ω ≠ 1 - ∫ s in Set.Ioc 0 1, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst) ∧
      (∀ ω, Multipliable (fun s : Set.Ioc (0 : ℝ≥0) 1 ↦ 1 - ((η ω).fst {(s : ℝ≥0)}).toReal) ∧
        survivalProcess ζ 1 ω ≠ Real.exp (-((η ω).fst (Set.Ioc 0 1 \ Measure.atoms (η ω).fst)).toReal) *
          ∏' s : Set.Ioc (0 : ℝ≥0) 1, (1 - ((η ω).fst {(s : ℝ≥0)}).toReal)) ∧
      ∀ ω, IntegrableOn (fun s ↦ (survivalProcess ζ s ω)⁻¹) (Set.Ioc 0 1) (η ω).fst ∧
        (survivalProcess ζ 1 ω)⁻¹ ≠ 1 + ∫ s in Set.Ioc 0 1, (survivalProcess ζ s ω)⁻¹ ∂(η ω).fst := by
  exact Internal.Counterexamples.JumpSemigroup.exists_isTailDiscountedCompensator_survivalProcess_ne 𝓕

/-- A counterexample for [kallenberg2021], Proposition 10.25 (i) and (ii), for a measure `ζ` given
by formula (5) taken literally: the terminal value is not `V_{τ, χ}`, and `E V_{τ, χ}` is not `0`.
Let `τ = 1`, with one mark, `ζ = δ_1 / 2` and `V = 1`. Then `Z_τ = 1/2`, so that nothing is asked of
`ζV`, and `U_1 = 2`. So `M_t = 0` for `t ≥ 1`, while `V_{τ, χ} = 1` has mean `1`. The time `τ` is
finite, so that `V_{τ, χ}` has a meaning. For the discounted compensator of
`MeasureTheory.IsDiscountedCompensator`, and under the other hypotheses of the proposition, both
hold if `τ < ∞` almost surely, see `Kallenberg.ae_tendsto_fundamentalProcess_of_lt_top` and
`Kallenberg.martingale_fundamentalProcess_of_lt_top`. -/
theorem exists_isTailDiscountedCompensator_fundamentalProcess_not_tendsto (𝓕 : Filtration ℝ≥0 m) :
    ∃ (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ ω, τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, η ω = Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, ())) ∧
      (∀ t ω x, V t ω x = 1) ∧
      IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧ IsTailDiscountedCompensator 𝓕 P τ η ζ ∧
      IsPredictableOnMarks 𝓕 V ∧ (∀ ω, Integrable (fun p : ℝ≥0 × Unit ↦ V p.1 ω p.2) (ζ ω)) ∧ (∀ ω, terminalSurvival ζ ω = 2⁻¹) ∧
      (∀ ω, Integrable (fun p : ℝ≥0 × Unit ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω)) ∧
      Integrable (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ()) P ∧
      (∀ ω, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop (𝓝 0)) ∧
      (¬ ∀ᵐ ω ∂P, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop
        (𝓝 (valueAtPair V τ (fun _ ↦ ()) ω))) ∧
      ∫ ω, valueAtPair V τ (fun _ ↦ ()) ω ∂P = 1 := by
  exact Internal.Counterexamples.JumpSemigroup.exists_isTailDiscountedCompensator_fundamentalProcess_not_tendsto 𝓕

end TailDiscount

/-! ### 10.25 (ii): the maximal inequality when the time can be infinite -/

/-- [kallenberg2021], Proposition 10.25 (ii), with the discounted compensator of
`MeasureTheory.IsDiscountedCompensator`, and with both `U_{τ, χ}` and `V_{τ, χ}` read as `0` where
`τ = ∞`: for no `p > 1` is there a constant `C`, which depends only on `p`, such that
`‖sup_t |M_t|‖_p ≤ C ‖V_{τ, χ}‖_p`. Let `τ` be `∞` with probability `q` and `1` with probability
`1 - q`, with one mark, and let `V = 1`. Then `η = ζ = (1 - q) δ_1` and `U_1 = 1 / q`. Where
`τ = ∞`, `M_t = -(1 - q) / q` for `t ≥ 1`, so that the norm of the supremum is at least
`q ^ (1 / p - 1) (1 - q)`, which tends to `∞` as `q → 0`; it is finite for each `q`. But
`‖V_{τ, χ}‖_p ≤ 1`. The inequality holds, with a constant that depends only on `p`, if `V_{τ, χ}` is
read as `-Z_∞⁻¹ (ζV)` where `τ = ∞`, see `Kallenberg.martingale_fundamentalProcess`. -/
theorem exists_mul_eLpNorm_indicator_lt_eLpNorm_iSup_fundamentalProcess {p : ℝ} (hp : 1 < p) (C : ℝ≥0) :
    ∃ (q : ℝ≥0) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›) (τ : Ω → WithTop ℝ≥0)
      (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
      0 < q ∧ q < 1 ∧ P {ω | τ ω = ⊤} = q ∧ P {ω | τ ω = ((1 : ℝ≥0) : WithTop ℝ≥0)} = 1 - q ∧
      (∀ ω, η ω = (1 - q : ℝ≥0∞) • Measure.dirac (1, ())) ∧ (∀ ω, ζ ω = (1 - q : ℝ≥0∞) • Measure.dirac (1, ())) ∧ (∀ t ω x, V t ω x = 1) ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
      IsDiscountedCompensator 𝓕 P τ η ζ ∧ IsPredictableOnMarks 𝓕 V ∧
      (∀ ω, Integrable (fun s : ℝ≥0 × Unit ↦ V s.1 ω s.2) (ζ ω)) ∧ (∀ ω, terminalSurvival ζ ω = q) ∧
      (∀ ω, Integrable (fun s : ℝ≥0 × Unit ↦ discountedIntegrand V ζ s.1 ω s.2) (η ω)) ∧
      Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ())) P ∧
      eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P < ∞ ∧
      C * eLpNorm ({ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ())) (ENNReal.ofReal p) P <
        eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P := by
  exact Internal.Counterexamples.JumpSemigroup.exists_mul_eLpNorm_indicator_lt_eLpNorm_iSup_fundamentalProcess hp C

/-! ### 13.3: the embedded chain alone, and the clocks alone -/

/-- [kallenberg2021], Theorem 13.3: on a state space whose points are not separated, each of (i) and
(ii) can fail alone. The example is that of
`Kallenberg.exists_isPureJumpPath_not_exponential_not_indepFun_not_isEmbeddedChain`, which shows
that (i) and (ii) cannot hold together. The space `S` has four states `(a, b)`, with
`a, b ∈ {0, 1}`, and only the coordinate `a` is measurable. It jumps from `0` to `1` at an
exponential time `T`, and `b` flips at time `1`. The processes `X x`, one for each initial state
`x`, and their rate kernel `α`, computed from their own first jumps, have the properties listed
there.

(i) For a state `x = (0, b)` there is no Markov chain `Y` such that `X_t = Y_n` for
`τ_n ≤ t < τ_{n+1}`, whatever its transition kernel `κ`, on any extension, with or without clocks.
Indeed `Y_1` has `a = 0` where `T > 1`, and `Y_2` has `a = 1` almost surely, whereas a chain that
stays in `{a = 0}` for one step with positive probability also does so for two steps. The kernel
`α.jumpKernel` of the book is a special case.

(ii) For every state `x`, there are no chain `Y` and clocks `γ` with
`τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`, whatever the rate kernel `α'`, in particular for `α' = α`. Here
`Y` is not related to `X`, and its initial law is arbitrary. Indeed `τ_1 ≤ 1` and the rate `c` takes
at most two values, so that `γ_1` would be bounded.

Both parts hold together if the diagonal of `S` is measurable, see
`Kallenberg.exists_isEmbeddedChain_of_measurableEq`. -/
theorem exists_isPureJumpPath_not_eq_chain_not_jumpTime_eq_holdingSum :
    ∃ (S Ω : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) (X : S → ℝ≥0 → Ω → S)
      (hXm : ∀ x t, Measurable (X x t)) (τ : S → Ω → WithTop ℝ≥0),
      IsProbabilityMeasure P ∧ Kernel.IsTransitionSemigroup μ ∧ (∀ x ω, τ x ω = jumpTime (fun t ↦ X x t ω) 1) ∧
        (∀ x, (∀ ω, X x 0 ω = x) ∧ (∀ ω, IsPureJumpPath fun t ↦ X x t ω) ∧
          HasTransitionKernels (X x) (Filtration.induced (X x) (hXm x)) (fun s t ↦ μ (t - s)) P ∧
          IsStoppingTime (Filtration.induced (X x) (hXm x)) (τ x) ∧ (∀ ω, τ x ω ≤ 1) ∧
          ∀ B, MeasurableSet B → α x B = (∫⁻ ω, timeToENNReal (τ x ω) ∂P)⁻¹ * P {ω | ∃ t : ℝ≥0, τ x ω = t ∧ X x t ω ∈ B}) ∧
        (∃ x, ∀ (κ : Kernel S S) (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (hYm : ∀ n, Measurable (Y n)),
          MeasurePreserving π P' P → HasTransitionKernels Y (Filtration.induced Y hYm) (fun k n ↦ κ ^ (n - k)) P' →
            ¬ ∀ᵐ ω ∂P', ∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ X x s (π ω)) n ≤ t → t < jumpTime (fun s ↦ X x s (π ω)) (n + 1) →
              X x t (π ω) = Y n ω) ∧
        ∀ (x : S) (α' : Kernel S S) (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (γ : ℕ → Ω' → ℝ),
          MeasurePreserving π P' P → IsChainWithClocks α'.jumpKernel Y γ P' →
            ¬ ∀ᵐ ω ∂P', ∀ n, timeToENNReal (jumpTime (fun s ↦ X x s (π ω)) n) = holdingSum α' (fun k ↦ Y k ω) (fun k ↦ γ k ω) n := by
  exact Internal.Counterexamples.JumpSemigroup.exists_isPureJumpPath_not_eq_chain_not_jumpTime_eq_holdingSum

/-! ### 13.8: an invariant rate kernel without a compound Poisson representation -/

/-- A counterexample for [kallenberg2021], Corollary 13.8, (i) ⇒ (iii), on an arbitrary measurable
Abelian group, when `X` must be compound Poisson almost surely, on an extension of the probability
space. Let `S = ℤ/2ℤ` with the trivial σ-field, and let `X` jump from `0` to `a = 1` at time `1`,
without randomness. All the variables with values in `S` have the same law, so that `X` is Markov.
The processes `x + X` jump at the optional time `1`, from `x` to `x + a`, so that the rate kernel is
`α(x, ·) = δ_{x + a}`; it is invariant, and has mass `1`. But a Poisson process has no point in
`[0, 1]` with positive probability, and then a compound Poisson process is the same at the times `0`
and `1`. The implication (ii) ⇒ (iii) fails for the same process, see
`Kallenberg.exists_hasStationaryIncrements_indep_not_isCompoundPoisson`. The three conditions are
equivalent on a standard Borel group, see `Kallenberg.compoundPoissonProcess_tfae`. -/
theorem exists_hasOptionalRateKernel_invariant_not_isCompoundPoisson :
    ∃ (S : Type) (_ : AddCommGroup S) (mS : MeasurableSpace S) (a : S) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
      (hXm : ∀ t, Measurable (X t)) (μ : ℝ≥0 → Kernel S S) (α : Kernel S S),
      Nonempty (S ≃+ ZMod 2) ∧ mS = ⊥ ∧ MeasurableAdd₂ S ∧ MeasurableNeg S ∧ IsProbabilityMeasure P ∧
        (∀ t ω, X t ω = if 1 ≤ t then a else 0) ∧ (∀ ω, IsPureJumpPath fun t ↦ X t ω) ∧
        (∀ ω, jumpTime (fun t ↦ X t ω) 1 = ((1 : ℝ≥0) : WithTop ℝ≥0)) ∧
        HasOptionalRateKernel.{0, 0} μ α ∧ (∀ x, α x = Measure.dirac (x + a)) ∧ (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
        ¬ ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧
            IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P' := by
  exact Internal.Counterexamples.JumpSemigroup.exists_hasOptionalRateKernel_invariant_not_isCompoundPoisson

/-! ### 17.25 and 17.28: convergence of the paths for given processes -/

section GivenProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace (OnePoint (Fin 2))] [BorelSpace (OnePoint (Fin 2))]

/-- [kallenberg2021], Theorem 17.25: if (iv) is read for the given processes, with their given
initial laws, then it does not imply (ii), even if `S` is compact. On `S = {0, 1}`, let the
semigroups `Tn n` be the identity, and let `T` be that of a process that jumps from `1` to `0` at
rate `1`; the state `0` is absorbing. Let all processes start at `0`. They stay there, so that
`X n → Z` in distribution, but `T t f 1 ≠ f 1` if `t > 0` and `f 0 ≠ f 1`. By
`Kallenberg.tfae_tendsto_fellerSemigroup`, conditions (i) and (iii) also fail. If (iv) is asked for
all initial laws, the four conditions are equivalent for compact `S`, see
`Kallenberg.tfae_tendsto_fellerSemigroup_of_compactSpace`. -/
theorem exists_isFellerProcess_tendstoInDistribution_not_tendsto (𝓕 : Filtration ℝ≥0 m) :
    ∃ (Tn : ℕ → ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (T : ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (X : ℕ → Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2)))
      (Z : Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))),
      (∀ n t, Tn n t = ContinuousLinearMap.id ℝ C₀(Fin 2, ℝ)) ∧
      (∀ t f, T t f 0 = f 0 ∧ T t f 1 = Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0) ∧
      (∀ n ω t, X n ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧ (∀ ω t, Z ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧
      (∀ n, IsFellerProcess (Tn n) (fun t ω ↦ X n ω t) 𝓕 P) ∧ IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕 P ∧
      TendstoInDistribution (fun n ω ↦ X n ω 0) atTop (fun ω ↦ Z ω 0) (fun _ ↦ P) P ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      ∃ f : C₀(Fin 2, ℝ), ∀ t, 0 < t → ¬ Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)) := by
  exact Internal.Counterexamples.JumpSemigroup.exists_isFellerProcess_tendstoInDistribution_not_tendsto 𝓕

/-- [kallenberg2021], Theorem 17.28: if (iv) is read for the given chains, with their given initial
laws, then it does not imply (ii), even if `S` is compact. The example is that of
`Kallenberg.exists_isFellerProcess_tendstoInDistribution_not_tendsto`, where the chains `Y n` on
`{0, 1}` do not move: their transition kernels `κ n` and operators `U n` are the identity. They
start at `0`, as does the limit `Z`. The steps `h n` are arbitrary, in particular they can be as in
the book, with `h n > 0` and `h n → 0`. Conditions (i) and (iii) then also fail, by
`Kallenberg.tfae_tendsto_markovChain`. If (iv) is asked for all initial laws, the four conditions
are equivalent for compact `S`, if the operators preserve `C(S)`, see
`Kallenberg.tfae_tendsto_markovChain_of_compactSpace`. -/
theorem exists_markovChain_tendstoInDistribution_not_tendsto (𝓕 : Filtration ℝ≥0 m) (𝓖 : ℕ → Filtration ℕ m) (h : ℕ → ℝ≥0) :
    ∃ (κ : ℕ → Kernel (Fin 2) (Fin 2)) (U : ℕ → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (T : ℝ≥0 → C₀(Fin 2, ℝ) →L[ℝ] C₀(Fin 2, ℝ)) (Y : ℕ → ℕ → Ω → Fin 2)
      (X : ℕ → Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))) (Z : Ω → CadlagMap ℝ≥0 (OnePoint (Fin 2))),
      (∀ n, κ n = Kernel.id) ∧ (∀ n f x, U n f x = (κ n).transitionOp f x) ∧
      (∀ t f, T t f 0 = f 0 ∧ T t f 1 = Real.exp (-t) * f 1 + (1 - Real.exp (-t)) * f 0) ∧
      (∀ n k ω, Y n k ω = 0) ∧ (∀ n ω t, X n ω t = (Y n ⌊t / h n⌋₊ ω : OnePoint (Fin 2))) ∧
      (∀ ω t, Z ω t = ((0 : Fin 2) : OnePoint (Fin 2))) ∧
      (∀ n, HasTransitionKernels (Y n) (𝓖 n) (fun i j ↦ κ n ^ (j - i)) P) ∧ IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕 P ∧
      TendstoInDistribution (fun n ω ↦ (Y n 0 ω : OnePoint (Fin 2))) atTop (fun ω ↦ Z ω 0) (fun _ ↦ P) P ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      ∃ f : C₀(Fin 2, ℝ), ∀ t : ℝ≥0, 0 < t → ¬ Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)) := by
  exact Internal.Counterexamples.JumpSemigroup.exists_markovChain_tendstoInDistribution_not_tendsto 𝓕 𝓖 h

end GivenProcesses

end Kallenberg
