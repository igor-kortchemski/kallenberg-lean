/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.RenewalBrownianApproximation
public import Kallenberg.Internal.FunctionalConvergence.RenewalProcessIteratedLogarithm
public import Kallenberg.Internal.FunctionalConvergence.EmpiricalBridgeApproximation

/-! # Brownian approximation for renewal processes and empirical distributions

[kallenberg2021], 22.13 to 22.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 22.13 and 22.14 (i): renewal processes -/

/-- [kallenberg2021], Theorem 22.13: let `N` be a renewal process based on a law `μ` on `[0, ∞)`
with mean `1` and variance `σ² ∈ (0, ∞)`. The law `ν` of the first renewal time, on `[0, ∞)`, is
arbitrary, and waiting times `0` are allowed. On an extension of the probability space there is one
Brownian motion `B` such that (i) `t^{-1/2} sup_{s ≤ t} |N_s - s - σ B_s| → 0` in probability, and
(ii) `(N_t - t - σ B_t) / √(2 t log log t) → 0` almost surely, as `t → ∞`. As `σ > 0`, the
hypothesis `hvar` contains the finiteness of the variance. -/
theorem exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_renewalCountingProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hmean : ∫ x, x ∂μ = 1) {σ : ℝ} (hσ : 0 < σ) (hvar : Var[fun x ↦ x; μ] = σ ^ 2) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsBrownianReal B P' ∧
        TendstoInMeasure P' (fun (t : ℝ≥0) ω ↦
          runningSup (fun s ω ↦ renewalCountingProcess X s (π ω) - s - σ * B s ω) t ω / ENNReal.ofReal √t) atTop (fun _ ↦ 0) ∧
          ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 ↦
            (renewalCountingProcess X t (π ω) - t - σ * B t ω) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_renewalCountingProcess hX hμ hν hmean hσ hvar

/-- [kallenberg2021], Corollary 22.14 (i): let `N` be a renewal process based on a law `μ` on
`[0, ∞)` with mean `1` and finite variance `σ²`, `σ ≥ 0`, with any law `ν` on `[0, ∞)` for the first
renewal time. Then almost surely the upper limits of `(N_t - t) / √(2 t log log t)` and of
`-(N_t - t) / √(2 t log log t)`, as `t → ∞`, are both equal to `σ`. The variance `0` is allowed. -/
theorem ae_limsup_renewalCountingProcess_sub_div_sqrt_mul_log_log_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hμ2 : MemLp (fun x ↦ x) 2 μ) (hmean : ∫ x, x ∂μ = 1) {σ : ℝ} (hσ : 0 ≤ σ) (hvar : Var[fun x ↦ x; μ] = σ ^ 2) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ≥0 ↦
        (((renewalCountingProcess X t ω - t) / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = σ ∧
      limsup (fun t : ℝ≥0 ↦
        ((-(renewalCountingProcess X t ω - t) / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = σ := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_limsup_renewalCountingProcess_sub_div_sqrt_mul_log_log_eq hX hμ hν hμ2 hmean hσ hvar

/-! ### 22.15: approximation of empirical distributions -/

/-- [kallenberg2021], Theorem 22.15: let `ξ 0, ξ 1, …` be i.i.d. real variables with distribution
function `F`, and let `F̂_n` be the empirical distribution function of the first `n` variables. On
one extension of the probability space there are Brownian bridges `B n` such that
`sup_x |√n (F̂_n(x) - F(x)) - B^n(F(x))| → 0` in probability. Nothing is said of the joint law of
the bridges, and `F` need not be continuous. -/
theorem exists_isBrownianBridgeReal_tendstoInMeasure_iSup_empiricalCDF_sub {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → unitInterval → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianBridgeReal (B n) P') ∧
        TendstoInMeasure P' (fun (n : ℕ) ω ↦ ⨆ x : ℝ,
          ‖√n * (empiricalCDF (fun k ↦ ξ k (π ω)) n x - cdf (P.map (ξ 0)) x) -
            B n ⟨cdf (P.map (ξ 0)) x, cdf_nonneg _ x, cdf_le_one _ x⟩ ω‖ₑ) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianBridgeReal_tendstoInMeasure_iSup_empiricalCDF_sub hind hid

end Kallenberg

