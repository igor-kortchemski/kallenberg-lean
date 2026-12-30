/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.ClockTimeChangeApproximation
public import Kallenberg.Internal.FunctionalConvergence.SmallJumpConditions
public import Kallenberg.Internal.FunctionalConvergence.SeparateSpaceApproximation
public import Kallenberg.Internal.FunctionalConvergence.CommonExtensionApproximation

/-! # Brownian approximation for martingales with small jumps

[kallenberg2021], 22.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 22.17: approximation of martingales with small jumps -/

section SmallJumps

/-- [kallenberg2021], Theorem 22.17 (i) and (ii): for each `n` let `M^n` be a martingale in discrete
time for a filtration `𝓕^n = (𝓕^n_k)`, on its own probability space, with `|ΔM^n_k| ≤ 1` almost
surely and `sup_k |ΔM^n_k| → 0` in probability. On an extension of the space of each row there is a
Brownian motion `B^n` such that, in probability as `n → ∞`, (i) `sup |X^n_t - B^n_t| → 0`, the
supremum being over `t ≤ ζ_n ∧ 1`, where `X^n_t = ∑_k ΔM^n_k 1 {[M^n]_k ≤ t}` and
`ζ_n = [M^n]_∞ ≤ ∞`; (ii) the same holds for the same `B^n` if `[M^n]` is replaced by `⟨M^n⟩`, the
predictable variation for `𝓕^n`, both in `X^n` and in `ζ_n`. The sum `X^n_t` is in the order of the
indices, see `clockTimeChange`. The book assumes `M^n_0 = 0`; this is not needed, since only the
increments occur. -/
theorem exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_martingale {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) (P n)) (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0)) :
    ∃ (Ω' : ℕ → Type u) (_m' : ∀ n, MeasurableSpace (Ω' n)) (P' : ∀ n, Measure (Ω' n)) (π : ∀ n, Ω' n → Ω n) (B : ∀ n, ℝ≥0 → Ω' n → ℝ),
      (∀ n, IsProbabilityMeasure (P' n) ∧ MeasurePreserving (π n) (P' n) (P n) ∧ Function.Surjective (π n) ∧ IsBrownianReal (B n) (P' n)) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π n ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0)) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) (P n) (M n)) (M n) t (π n ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) (P n) (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_martingale hM hjump hsmall

/-- [kallenberg2021], Theorem 22.17 (iii), the comparison of the two conditions: for adapted
processes `M^n` in discrete time, each on its own probability space, `sup_k |ΔM^n_k| → 0` in
probability if and only if `∑_k P(|ΔM^n_k| > ε | 𝓕^n_{k-1}) → 0` in probability for every `ε > 0`.
The sums are in `[0, ∞]`. The second condition can replace the first in the theorem, by the
implication from right to left. -/
theorem tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Adapted (𝓕 n) (M n)) :
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n ↦ P n {ω | δ ≤
        ∑' k, (P n)⁻[{ω | ε < |M n (k + 1) ω - M n k ω|}.indicator 1 | 𝓕 n k] ω}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp hM

/-- [kallenberg2021], Theorem 22.17 (iii), combined with (i) and (ii): the conclusions of
`exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_martingale` hold if the condition
`sup_k |ΔM^n_k| → 0` is replaced by `∑_k P(|ΔM^n_k| > ε | 𝓕^n_{k-1}) → 0` in probability for every
`ε > 0`. -/
theorem exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_tsum_condLExp {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) (P n)) (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hcond : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n ↦ P n {ω | δ ≤
      ∑' k, (P n)⁻[{ω | ε < |M n (k + 1) ω - M n k ω|}.indicator 1 | 𝓕 n k] ω}) atTop (𝓝 0)) :
    ∃ (Ω' : ℕ → Type u) (_m' : ∀ n, MeasurableSpace (Ω' n)) (P' : ∀ n, Measure (Ω' n)) (π : ∀ n, Ω' n → Ω n) (B : ∀ n, ℝ≥0 → Ω' n → ℝ),
      (∀ n, IsProbabilityMeasure (P' n) ∧ MeasurePreserving (π n) (P' n) (P n) ∧ Function.Surjective (π n) ∧ IsBrownianReal (B n) (P' n)) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π n ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0)) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) (P n) (M n)) (M n) t (π n ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) (P n) (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_tsum_condLExp hM hjump hcond

/-- [kallenberg2021], Theorem 22.17 (i) and (ii), for martingales `M^n` on one probability space,
with a filtration `𝓕^n` for each: the Brownian motions `B^n` can be defined on one extension of this
space. No relation between the rows is assumed, and none is asserted between the `B^n`. By
`tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp`, the last hypothesis can again be replaced as in
(iii). -/
theorem exists_isBrownianReal_tendstoInMeasure_runningSup_clockTimeChange_sub_of_martingale {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : ℕ → Filtration ℕ m} {M : ℕ → ℕ → Ω → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) P) (hjump : ∀ n k, ∀ᵐ ω ∂P, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : TendstoInMeasure P (fun n ω ↦ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) atTop fun _ ↦ 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianReal (B n) P') ∧
        TendstoInMeasure P' (fun n ω ↦
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π ω)) 1).toNNReal ω) atTop (fun _ ↦ 0) ∧
          TendstoInMeasure P' (fun n ω ↦
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) P (M n)) (M n) t (π ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) P (M n) k (π ω)) 1).toNNReal ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_tendstoInMeasure_runningSup_clockTimeChange_sub_of_martingale hM hjump hsmall

end SmallJumps

end Kallenberg

