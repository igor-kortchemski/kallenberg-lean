/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks
public import Kallenberg.Internal.FunctionalConvergence.BrownianOptionalTimeMoments
public import Kallenberg.Internal.FunctionalConvergence.CenteredLawMixture
public import Kallenberg.Internal.FunctionalConvergence.RandomPairHittingOptionality
public import Kallenberg.Internal.FunctionalConvergence.BrownianIntervalExitLaw
public import Kallenberg.Internal.FunctionalConvergence.BrownianRandomWalkEmbedding

/-! # Brownian embeddings of random walks and individual variables

[kallenberg2021], 22.1 to 22.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- [kallenberg2021], before Lemma 22.4: for `a ≤ 0 ≤ b`, the law `ν_{a, b}` is the only probability
measure on `{a, b}` with mean `0`. -/
theorem eq_centeredTwoPoint_iff {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {ν : Measure ℝ} :
    ν = Measure.centeredTwoPoint a b ↔ IsProbabilityMeasure ν ∧ ν {a, b}ᶜ = 0 ∧ ∫ x, x ∂ν = 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.eq_centeredTwoPoint_iff ha hb

/-- [kallenberg2021], before Lemma 22.4: the measures `ν_{a, b}` form a probability kernel. -/
theorem measurable_and_isProbabilityMeasure_centeredTwoPoint :
    (Measurable fun p : ℝ × ℝ ↦ Measure.centeredTwoPoint p.1 p.2) ∧ ∀ a b, IsProbabilityMeasure (Measure.centeredTwoPoint a b) := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_and_isProbabilityMeasure_centeredTwoPoint

/-- Check of `pairHittingTime`: for a continuous path started at `0`, and `α ≤ 0 ≤ β`, the time is
`t` iff the path is at `α` or `β` at the time `t`, and strictly between `α` and `β` before. -/
theorem pairHittingTime_eq_coe_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {α β : Ω → ℝ} {ω : Ω} (hX : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω = 0) (hα : α ω ≤ 0) (hβ : 0 ≤ β ω) (t : ℝ≥0) :
    pairHittingTime X α β ω = t ↔ (X t ω = α ω ∨ X t ω = β ω) ∧ ∀ s < t, α ω < X s ω ∧ X s ω < β ω := by
  exact Kallenberg.Internal.FunctionalConvergence.pairHittingTime_eq_coe_iff hX h0 hα hβ t

/-- Check of `IsBrownianWithOptionalTimes`: for an `𝓕`-Brownian motion, every nondecreasing sequence
of fixed times from `0` qualifies. -/
theorem isBrownianWithOptionalTimes_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) {t : ℕ → ℝ≥0} (h0 : t 0 = 0) (ht : Monotone t) :
    IsBrownianWithOptionalTimes 𝓕 P B fun n _ ↦ t n := by
  exact Kallenberg.Internal.FunctionalConvergence.isBrownianWithOptionalTimes_const hB h0 ht

/-- Check of `renewalCountingProcess`: for a random walk with any initial law and with steps in
`[0, ∞)` that are not almost surely `0`, almost surely `n < N_t` iff `X n ≤ t`, for all `n` and `t`.
So `N_t` is a finite number of renewals. -/
theorem ae_lt_renewalCountingProcess_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hμ0 : μ {0} < 1) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), (n : ℝ) < renewalCountingProcess X t ω ↔ X n ω ≤ t := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_lt_renewalCountingProcess_iff hX hμ hμ0

end Checks

/-! ### 22.1: embedding of a random walk -/

/-- [kallenberg2021], Theorem 22.1 (Skorohod): let `ξ 0, ξ 1, …` be i.i.d. with mean `0`, and
`X n = ∑_{k < n} ξ k`. On some probability space there is a Brownian motion `B` with optional times
`0 = τ 0 ≤ τ 1 ≤ ⋯`, for one filtration, such that the sequence `B (τ n)` has the law of `X`, the
differences `τ (n + 1) - τ n` are i.i.d., and their first two moments satisfy `E Δτ = E ξ²` and
`E (Δτ)² ≤ 4 E ξ⁴`. The moments are in `[0, ∞]`. -/
theorem exists_isBrownianWithOptionalTimes_identDistrib_sum_range {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hint : Integrable (ξ 0) P) (hmean : ∫ ω, ξ 0 ω ∂P = 0) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓕 : Filtration ℝ≥0 m') (B : ℝ≥0 → Ω' → ℝ) (τ : ℕ → Ω' → ℝ≥0),
      IsProbabilityMeasure P' ∧ IsBrownianWithOptionalTimes 𝓕 P' B τ ∧
        IdentDistrib (fun ω n ↦ B (τ n ω) ω) (fun ω n ↦ ∑ k ∈ Finset.range n, ξ k ω) P' P ∧
          iIndepFun (fun n ω ↦ τ (n + 1) ω - τ n ω) P' ∧
            (∀ n, IdentDistrib (fun ω ↦ τ (n + 1) ω - τ n ω) (fun ω ↦ τ 1 ω - τ 0 ω) P' P') ∧
              (∀ n, ∫⁻ ω, ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ∂P' = ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ 2 ∂P) ∧
                ∀ n, ∫⁻ ω, ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P' ≤ 4 * ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ 4 ∂P := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianWithOptionalTimes_identDistrib_sum_range hind hid hint hmean

/-! ### 22.2 and 22.3: Brownian martingales, moments at an optional time -/

section Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Lemma 22.2: for an `𝓕`-Brownian motion `B`, the processes `B_t`, `B_t² - t`
and `B_t⁴ - 6 t B_t² + 3 t²` are `𝓕`-martingales. The filtration induced by `B` is a special case.
-/
theorem martingale_and_sq_sub_and_pow_four_of_isFiltrationBrownianReal (hB : IsFiltrationBrownianReal 𝓕 P B) :
    Martingale B 𝓕 P ∧ Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) 𝓕 P ∧
      Martingale (fun t ω ↦ B t ω ^ 4 - 6 * (t : ℝ) * B t ω ^ 2 + 3 * (t : ℝ) ^ 2) 𝓕 P := by
  exact Kallenberg.Internal.FunctionalConvergence.martingale_and_sq_sub_and_pow_four_of_isFiltrationBrownianReal hB

/-- [kallenberg2021], Lemma 22.3: let `B` be an `𝓕`-Brownian motion and `τ` an `𝓕`-optional time
such that the stopped process `B^τ` is bounded: one constant bounds all its values, almost surely.
Then `τ` is almost surely finite, `E B_τ = 0`, `E τ = E B_τ²` and `E τ² ≤ 4 E B_τ⁴`. The finiteness
of `τ` gives a meaning to `B_τ`. -/
theorem integral_stoppedValue_eq_zero_and_lintegral_eq_of_isFiltrationBrownianReal (hB : IsFiltrationBrownianReal 𝓕 P B) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, |stoppedProcess B τ t ω| ≤ C) :
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧ Integrable (stoppedValue B τ) P ∧ ∫ ω, stoppedValue B τ ω ∂P = 0 ∧
      ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P = ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 2 ∂P ∧
        ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 4 ∂P := by
  exact Kallenberg.Internal.FunctionalConvergence.integral_stoppedValue_eq_zero_and_lintegral_eq_of_isFiltrationBrownianReal hB hτ hC

end Moments

/-! ### 22.4 and 22.5: centered laws as mixtures, embedding of one variable -/

/-- [kallenberg2021], Lemma 22.4: there is a probability kernel `κ` from the measures `μ` on `ℝ` to
`ℝ²`, carried by `(-∞, 0] × [0, ∞)`, such that every probability measure `μ` with mean `0` is the
mixture `∫ κ_μ(dx dy) ν_{x, y}`. That `κ` is a kernel says that `κ_μ` depends measurably on `μ`, for
the σ-field generated by the evaluations `μ ↦ μ A`. For other measures `μ` the law `κ_μ` has no
meaning. -/
theorem exists_kernel_bind_centeredTwoPoint :
    ∃ κ : Kernel (Measure ℝ) (ℝ × ℝ), IsMarkovKernel κ ∧ (∀ μ, κ μ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x ↦ x) μ → ∫ x, x ∂μ = 0 →
        (κ μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_kernel_bind_centeredTwoPoint

section RandomVariable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} {α β : Ω → ℝ}

/-- [kallenberg2021], Lemma 22.5, the law and the moments: let `B` be a Brownian motion, and
`(α, β)` a random pair independent of `B`, whose law `κ` is carried by `(-∞, 0] × [0, ∞)` and
satisfies `μ = ∫ κ(dx dy) ν_{x, y}`, as in Lemma 22.4. Let `τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` and
`𝓕_t = σ(α, β ; B_s, s ≤ t)`. Then `B` is an `𝓕`-Brownian motion, `τ` is almost surely finite, `B_τ`
has law `μ`, `E τ = ∫ x² μ(dx)` and `E τ² ≤ 4 ∫ x⁴ μ(dx)`, in `[0, ∞]`. The book takes `μ` with mean
`0`; this is not used once `κ` is given. That `τ` is optional is stated in
`isStoppingTime_pairHittingTime` and `isStoppingTime_completed_pairHittingTime`. -/
theorem hasLaw_stoppedValue_pairHittingTime (hB : IsBrownianReal B P) {κ : Measure (ℝ × ℝ)} {μ : Measure ℝ}
    (hαβ : HasLaw (fun ω ↦ (α ω, β ω)) κ P) (hindep : IndepFun (fun ω ↦ (α ω, β ω)) (fun ω t ↦ B t ω) P)
    (hκ : κ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0) (hμ : κ.bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsFiltrationBrownianReal 𝓕 P B ∧ (∀ᵐ ω ∂P, pairHittingTime B α β ω < ⊤) ∧
      HasLaw (stoppedValue B (pairHittingTime B α β)) μ P ∧
        ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ∧
          ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ 4 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂μ := by
  exact Kallenberg.Internal.FunctionalConvergence.hasLaw_stoppedValue_pairHittingTime hB hαβ hindep hκ hμ h𝓕

/-- [kallenberg2021], Lemma 22.5, optionality: if every path of `B` is continuous, then
`τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` is optional for the filtration `𝓕_t = σ(α, β ; B_s, s ≤ t)`. For a
Brownian motion whose paths are continuous only almost surely this fails, see
`exists_isBrownianReal_not_isStoppingTime_pairHittingTime`. No law is needed here. -/
theorem isStoppingTime_pairHittingTime (hB : ∀ ω, Continuous fun t ↦ B t ω)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsStoppingTime 𝓕 (pairHittingTime B α β) := by
  exact Kallenberg.Internal.FunctionalConvergence.isStoppingTime_pairHittingTime hB h𝓕

/-- [kallenberg2021], Lemma 22.5, optionality, for paths that are continuous almost surely: the time
`τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` is optional for the filtration `𝓕_t = σ(α, β ; B_s, s ≤ t)`
completed by the null sets. -/
theorem isStoppingTime_completed_pairHittingTime (hB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsStoppingTime (Ω := NullMeasurableSpace Ω P) (𝓕.completed P) (pairHittingTime B α β) := by
  exact Kallenberg.Internal.FunctionalConvergence.isStoppingTime_completed_pairHittingTime hB h𝓕

/-- The optionality in Lemma 22.5 can fail for the filtration `𝓕_t = σ(α, β ; B_s, s ≤ t)` if the
paths are continuous only almost surely: already for `α = -1` and `β = 1`, there is a Brownian
motion for which `τ` is not optional. The null set carries the zero path and, for each `u` in
`(0, 1)`, the path equal to `1` at `u` and to `0` elsewhere. -/
theorem exists_isBrownianReal_not_isStoppingTime_pairHittingTime :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P ∧
      (∀ t, 𝓕 t = MeasurableSpace.comap (fun _ ↦ ((-1 : ℝ), (1 : ℝ))) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) ∧
        ¬ IsStoppingTime 𝓕 (pairHittingTime B (fun _ ↦ -1) fun _ ↦ 1) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_not_isStoppingTime_pairHittingTime

end RandomVariable

end Kallenberg

