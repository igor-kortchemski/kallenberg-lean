/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.RenewalPathChecks
public import Kallenberg.Internal.FunctionalConvergence.RenewalProcessFunctionalLimit

/-! # Functional limits for renewal processes

[kallenberg2021], 22.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-- The càdlàg paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [MeasurableSpace E] : CadlagMap ℝ≥0 E ≃ᵐ CadlagPath E :=
  CadlagMap.measurableEquivSubtype ℝ≥0 E

/-- The continuous paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] :
    C(ℝ≥0, E) ≃ᵐ ContinuousPath E := MeasurableEquiv.continuousMapToFun ℝ≥0 E

/-- Continuity at a point for a named topology `t` on the source. -/
local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

namespace Kallenberg

/-! ### 22.14 (ii): functional limit theorem for renewal processes -/

section Renewal

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ ν : Measure ℝ} {Y : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Check of the hypothesis on the paths in 22.14 (ii): if the spacings are nonnegative and not
almost surely `0`, then almost surely the number of renewal times `Y n ≤ t` is finite for every `t`,
and the rescaled renewal processes have càdlàg paths on `[0, 1]`, for every `r` and every constant
`c`. -/
theorem ae_occupationMeasure_lt_top_and_isCadlag_renewalCountingProcess (hY : IsRandomWalkFrom Y μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hμ0 : μ {0} < 1) :
    ∀ᵐ ω ∂P, (∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞) ∧
      ∀ (r : ℝ≥0) (c : ℝ), IsCadlag fun t : I ↦ (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / c := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_occupationMeasure_lt_top_and_isCadlag_renewalCountingProcess hY hμ hμ0

/-- [kallenberg2021], Corollary 22.14 (ii), with a positive variance: let `N` be the renewal process
`renewalCountingProcess Y`, with spacing law `μ` of mean `1` and variance `s² ∈ (0, ∞)`, and with
any delay law `ν` on `[0, ∞)`. Let `X r` be the process on `[0, 1]` with càdlàg paths
`X r t = (N (r t) - r t) / (s √r)`. Let `f` be a measurable functional, almost surely continuous,
for the uniform norm, at the path of a Brownian motion `B` on `[0, 1]`. Then `f (X r) → f B` in
distribution, as `r → ∞` through the real numbers. For `r = 0`, which the book excludes, the formula
gives `X 0 = 0` in Lean. A nonzero variance is finite, since an infinite one has the value `0` in
Lean. The number `s` is the `σ` of the book. -/
theorem tendstoInDistribution_comp_renewalCountingProcess_div (hY : IsRandomWalkFrom Y μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) {s : ℝ} (hs : 0 < s) (hvar : Var[id; μ] = s ^ 2)
    {X : ℝ≥0 → Ω → CadlagMap I ℝ}
    (hX : ∀ r, ∀ᵐ ω ∂P, ∀ t : I, X r ω t = (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / (s * √(r : ℝ)))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω)) :
    TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_comp_renewalCountingProcess_div hY hμ hν hmean hs hvar hX hW hB hf hfB

/-- [kallenberg2021], Corollary 22.14 (ii), in a form that is true for every finite variance
`s² ≥ 0`: the limit of the processes `(N (r t) - r t) / √r` is `s W`, for a Brownian motion `W`. For
`s = 0` it is the zero path. -/
theorem tendstoInDistribution_comp_renewalCountingProcess_of_memLp (hY : IsRandomWalkFrom Y μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) (hμ2 : MemLp id 2 μ) {s : ℝ} (hs : 0 ≤ s) (hvar : Var[id; μ] = s ^ 2)
    {X : ℝ≥0 → Ω → CadlagMap I ℝ}
    (hX : ∀ r, ∀ᵐ ω ∂P, ∀ t : I, X r ω t = (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / √(r : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = s * W (unitInterval.toNNReal t) ω) {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω)) :
    TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_comp_renewalCountingProcess_of_memLp hY hμ hν hmean hμ2 hs hvar hX hW hB hf hfB

/-- Corollary 22.14 (ii) needs a positive variance: for a zero variance it does not hold, for any
convention on the division by `0`. If all the spacings are `1` and there is no delay, then for no
normalizing constants `a r` do the variables `a r (N r - r)` converge in distribution to the value
at time `1` of a Brownian motion. This is the case `f x = x 1`. -/
theorem not_tendstoInDistribution_renewalCountingProcess_of_dirac (hY : IsRandomWalkFrom Y (Measure.dirac 1) (Measure.dirac 0) P)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') (a : ℝ≥0 → ℝ) :
    ¬ TendstoInDistribution (fun (r : ℝ≥0) ω ↦ a r * (renewalCountingProcess Y r ω - r)) atTop (W 1) (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.not_tendstoInDistribution_renewalCountingProcess_of_dirac hY hW a

end Renewal

end Kallenberg

