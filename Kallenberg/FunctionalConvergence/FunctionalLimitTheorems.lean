/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.NearbyProcessFunctionals
public import Kallenberg.Internal.FunctionalConvergence.DonskerInvariancePrinciple
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkArcsineLaws
public import Kallenberg.Internal.FunctionalConvergence.SymmetricWalkArcsineLaws

/-! # Functional limit theorems and arcsine laws

[kallenberg2021], 22.9 to 22.11. -/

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

/-! ### 22.9 and 22.10: functional limit theorems on `[0, 1]` -/

section FunctionalLimit

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P'] in
/-- Check of the hypotheses on the paths in 22.9: the rescaled partial sums form a càdlàg step
function; and a Brownian motion has, on `[0, 1]`, a measurable version `B` in the space of càdlàg
paths, which is almost surely equal to it at all times together. -/
theorem isCadlag_sum_range_and_exists_cadlagMap_of_isBrownianReal :
    (∀ (x : ℕ → ℝ) (n : ℕ), IsCadlag fun t : I ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, x k) ∧
      ∀ W : ℝ≥0 → Ω' → ℝ, IsBrownianReal W P' →
        ∃ B : Ω' → CadlagMap I ℝ, Measurable B ∧ ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω := by
  exact Kallenberg.Internal.FunctionalConvergence.isCadlag_sum_range_and_exists_cadlagMap_of_isBrownianReal

/-- [kallenberg2021], Theorem 22.9 (Donsker): let `ξ 0, ξ 1, …` be independent random variables with
the same law, with `E ξ = 0` and `E ξ² = 1`, and let `X n` be the process on `[0, 1]` with càdlàg
paths `X n t = n^{-1/2} ∑_{k < ⌊nt⌋} ξ k`. Let `f` be a measurable functional on the space of càdlàg
paths, almost surely continuous, for the uniform norm, at the path of a Brownian motion `B` on
`[0, 1]`. Then `f (X n) → f B` in distribution. The variable `ξ k` is the `ξ_{k+1}` of the book; `f`
need not be bounded. -/
theorem tendstoInDistribution_comp_sum_range_of_isBrownianReal {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1)
    {X : ℕ → Ω → CadlagMap I ℝ}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : I, X n ω t = (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω)) :
    TendstoInDistribution (fun n ω ↦ f (X n ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_comp_sum_range_of_isBrownianReal hindep hident hmean hvar hX hW hB hf hfB

/-- [kallenberg2021], Theorem 22.9 (Donsker), as a convergence of processes: `X n → B` in
distribution for the uniform norm on the space of càdlàg paths on `[0, 1]`. -/
theorem tendstoLocallyUniformlyInDistribution_sum_range_of_isBrownianReal {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1)
    {X : ℕ → Ω → CadlagMap I ℝ}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : I, X n ω t = (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) :
    TendstoLocallyUniformlyInDistribution X atTop B (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformlyInDistribution_sum_range_of_isBrownianReal hindep hident hmean hvar hX hW hB

/-- [kallenberg2021], Lemma 22.10: for each `n`, let `X n` and `Y n` be càdlàg processes on
`[0, 1]`, defined on the same space, where `Y n` has the law of a fixed process `Y`, and let
`‖X n - Y n‖ → 0` in probability, for the uniform norm. Let the functional `f` be measurable, and
almost surely continuous at `Y` for the uniform norm. Then `f (X n) → f Y` in distribution. The
space may depend on `n`, and the paths have values in a separable and complete metric space, `ℝ` in
the book. -/
theorem tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X Y : ∀ n, Ω n → CadlagMap I E} {Z : Ω' → CadlagMap I E} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : ∀ n, IdentDistrib (Y n) Z (P n) P')
    (hXY : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ t, edist (X n ω t) (Y n ω t)}) atTop (𝓝 0))
    {f : CadlagMap I E → ℝ} (hf : Measurable f) (hfZ : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I E] f (Z ω)) :
    TendstoInDistribution (fun n ω ↦ f (X n ω)) atTop (fun ω ↦ f (Z ω)) P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist hX hY hXY hf hfZ

/-! ### 22.11: arcsine laws -/

/-- [kallenberg2021], Theorem 22.11 (i) (Erdős and Kac): let `ξ 0, ξ 1, …` be independent random
variables with the same law, not almost surely constant, with mean `0` and finite variance, let
`S n = ξ 0 + ⋯ + ξ (n - 1)`, and let `Y` have the arcsine law. Then the following variables converge
to `Y` in distribution: the proportion of the times `1 ≤ k ≤ n` with `S k > 0`; the first time
`k ≤ n` at which the maximum of `S 0, …, S n` is attained, divided by `n`; and the last time `k ≤ n`
with `S k · S n ≤ 0`, divided by `n`. The time `0` counts in the last two cases, so that the sets of
times are not empty. -/
theorem tendstoInDistribution_arcsineLaw_of_memLp {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hξ : ¬ ∃ c, ξ 0 =ᵐ[P] fun _ ↦ c)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hvar : MemLp (ξ 0) 2 P) {Y : Ω' → ℝ}
    (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * (sSup {k | k ≤ n ∧ S k ω * S n ω ≤ 0} : ℕ)) atTop Y (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_arcsineLaw_of_memLp hindep hident hξ hS hmean hvar hY

/-- [kallenberg2021], Theorem 22.11 (ii) (Sparre-Andersen): the first two limits of
`tendstoInDistribution_arcsineLaw_of_memLp` hold when the law of the variables `ξ k` is symmetric,
not concentrated at one point, with no condition on the moments. -/
theorem tendstoInDistribution_arcsineLaw_of_identDistrib_neg {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hξ : ¬ ∃ c, ξ 0 =ᵐ[P] fun _ ↦ c)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) (hsymm : IdentDistrib (ξ 0) (fun ω ↦ -ξ 0 ω) P P) {Y : Ω' → ℝ}
    (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_arcsineLaw_of_identDistrib_neg hindep hident hξ hS hsymm hY

end FunctionalLimit

end Kallenberg

