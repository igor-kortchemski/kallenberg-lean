/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.RateKernelExamples
public import Kallenberg.Internal.JumpProcess.BinarySplitting
public import Kallenberg.Internal.JumpProcess.Genealogy

/-! # Examples of rate kernels, and binary splitting

[kallenberg2021], 13.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace Kallenberg

/-! ### Checks: the laws `P_x` and the rate kernel -/

section FamilyChecks

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
  {α : Kernel S S}

variable [StandardBorelSpace S]

/-- Check on the Poisson process of rate `c`: with the rate kernel `c δ_{n+1}` at `n`, the kernels
are the translated Poisson laws. -/
theorem hasRateKernel_poisson {c : ℝ≥0} {α : Kernel ℕ ℕ} (hα : ∀ n, α n = c • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ} :
    HasRateKernel μ α ↔ ∀ t n, μ t n = (poissonMeasure (c * t)).map fun k ↦ n + k := by
  exact Kallenberg.Internal.JumpProcess.hasRateKernel_poisson hα

/-- Check on two states, the second one absorbing: the chain leaves the first state at rate `c`. -/
theorem hasRateKernel_bool {c : ℝ≥0} {α : Kernel Bool Bool} (h0 : α false = c • Measure.dirac true)
    (h1 : α true = 0) {μ : ℝ≥0 → Kernel Bool Bool} (hμ : HasRateKernel μ α) (t : ℝ≥0) :
    μ t false {false} = ENNReal.ofReal (Real.exp (-(c * t))) ∧ μ t true {true} = 1 := by
  exact Kallenberg.Internal.JumpProcess.hasRateKernel_bool h0 h1 hμ t

/-- Check on a kernel that explodes: the pure birth kernel on `ℕ` with rates `2^n` is not the rate
kernel of a pure jump-type Markov process. -/
theorem not_hasRateKernel_of_explosion {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = (2 : ℝ≥0∞) ^ n • Measure.dirac (n + 1)) : ¬ ∃ μ, HasRateKernel μ α := by
  exact Kallenberg.Internal.JumpProcess.not_hasRateKernel_of_explosion hα

end FamilyChecks

/-! ### 13.16: binary splitting -/

section BinarySplitting

/-- [kallenberg2021], before Theorem 13.16: birth and death processes with rates `n a` and `n b` do
not explode, so there is a pure jump-type Markov process with these rates. This covers binary
splitting processes and the Yule process. -/
theorem exists_hasRateKernel_splittingRate (a b : ℝ≥0) :
    ∃ μ : ℝ≥0 → Kernel ℕ ℕ, HasRateKernel μ (splittingRate a b) := by
  exact Kallenberg.Internal.JumpProcess.exists_hasRateKernel_splittingRate a b

/-- [kallenberg2021], Theorem 13.16 (i): for the critical, unit rate binary splitting process `X`,
started from `1`, `P_1(X_t > 0) = p_t`, where `p_t = (1 + t)⁻¹`. The case `t = 0` is included. -/
theorem survival_probability {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ (splittingRate 1 1)) (t : ℝ≥0) :
    μ t 1 {n | 0 < n} = ENNReal.ofReal (1 + t)⁻¹ := by
  exact Kallenberg.Internal.JumpProcess.survival_probability hμ t

/-- [kallenberg2021], Theorem 13.16 (ii): for the critical, unit rate binary splitting process `X`,
started from `1`, `P_1(X_t = n | X_t > 0) = p_t (1 - p_t)^{n-1}` for `n ≥ 1`, where
`p_t = (1 + t)⁻¹`. The case `t = 0` is included. -/
theorem conditional_size {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ (splittingRate 1 1)) (t : ℝ≥0)
    {n : ℕ} (hn : 1 ≤ n) :
    (μ t 1)[{n} | {k | 0 < k}] =
      ENNReal.ofReal ((1 + (t : ℝ))⁻¹ * (1 - (1 + (t : ℝ))⁻¹) ^ (n - 1)) := by
  exact Kallenberg.Internal.JumpProcess.conditional_size hμ t hn

/-- The variables of a critical, unit rate binary splitting process exist. -/
theorem exists_isCriticalSplitting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : List Bool → Ω → ℝ)
      (D : List Bool → Ω → Bool), IsProbabilityMeasure P ∧ IsCriticalSplitting L D P := by
  exact Kallenberg.Internal.JumpProcess.exists_isCriticalSplitting

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}

/-- [kallenberg2021], before Theorem 13.16: in the genealogical construction the population is
almost surely finite at all times, and its size `X_t` is the critical, unit rate binary splitting
process: a pure jump-type Markov process with rate kernel `splittingRate 1 1`, started from `1`. So
(i) and (ii) apply to it. -/
theorem population_isBirthDeath (h : IsCriticalSplitting L D P) {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1)) :
    (∀ᵐ ω ∂P, ∀ t, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).Finite) ∧
      (∀ᵐ ω ∂P, population L D 0 ω = 1) ∧
      (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ population L D t ω) ∧
      ∃ hm : ∀ t, Measurable (population L D t),
        HasTransitionKernels (population L D) (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P := by
  exact Kallenberg.Internal.JumpProcess.population_isBirthDeath h hμ

/-- [kallenberg2021], Theorem 13.16 (iii), with the initial value made explicit: in the genealogical
construction, let `Z_s^t` be the number of individuals alive at time `s ≤ t` with a descendant alive
at time `t`. For fixed `t`, almost surely `Z_0^t` is the indicator of survival, `{X_t > 0}`, and
`Z_t^t = X_t`; the paths `s ↦ Z_s^t` are non-decreasing and right-continuous on `[0, t]`. On
`[0, t]` the process is a Yule process with rate function `r ↦ (1 + t - r)⁻¹` per individual. This
means that it is Markov, for its induced filtration, with the transition kernels of the unit rate
Yule process taken at the time `∫_s^{s'} (1 + t - r)⁻¹ dr`. -/
theorem ancestorCount_isYule (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0) :
    (∀ᵐ ω ∂P, (ancestorCount L D t 0 ω = if 0 < population L D t ω then 1 else 0) ∧
      ancestorCount L D t t ω = population L D t ω ∧
      (∀ s s', s ≤ s' → s' ≤ t → ancestorCount L D t s ω ≤ ancestorCount L D t s' ω) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, ancestorCount L D t s' ω = ancestorCount L D t s ω) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal) P := by
  exact Kallenberg.Internal.JumpProcess.ancestorCount_isYule h hη t

/-- [kallenberg2021], Theorem 13.16 (iii), given survival: conditionally on `{X_t > 0}`, the
ancestral process `Z_s^t`, `s ∈ [0, t]`, is a Yule process with rate function `r ↦ (1 + t - r)⁻¹`,
in the sense of `ancestorCount_isYule`, and it starts from `1`. -/
theorem ancestorCount_isYule_cond (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0) :
    (∀ᵐ ω ∂P[|{ω | 0 < population L D t ω}], ancestorCount L D t 0 ω = 1) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
        P[|{ω | 0 < population L D t ω}] := by
  exact Kallenberg.Internal.JumpProcess.ancestorCount_isYule_cond h hη t

end BinarySplitting

end Kallenberg

