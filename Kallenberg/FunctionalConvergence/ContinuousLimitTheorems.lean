/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.InterpolatedWalkConvergence
public import Kallenberg.Internal.FunctionalConvergence.KolmogorovTightness
public import Kallenberg.Internal.FunctionalConvergence.HolderContinuityLimits
public import Kallenberg.Internal.FunctionalConvergence.L2TightnessCounterexample

/-! # Functional limits for interpolated walks and continuous processes

[kallenberg2021], 23.6, 23.7. -/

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

/-! ### 23.6: Donsker's theorem for interpolated walks in `ℝ^d` -/

/-- Check of the hypothesis on the paths in 23.6: the linear interpolation of the rescaled partial
sums is continuous. -/
theorem continuous_interpolated_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (n : ℕ) :
    Continuous fun t : ℝ≥0 ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range ⌊n * t⌋₊, x k + ((n * t : ℝ) - ⌊n * t⌋₊) • x ⌊n * t⌋₊) := by
  exact Kallenberg.Internal.FunctionalConvergence.continuous_interpolated_sum_range x n

/-- [kallenberg2021], Theorem 23.6 (Donsker): let `ξ 0, ξ 1, …` be independent random vectors in
`ℝ^d` with the same law, with mean `0` and covariances `δ_{ij}`, and let `X n` be the continuous
process that interpolates linearly the rescaled partial sums,
`X n t = n^{-1/2} (∑_{k < ⌊nt⌋} ξ k + (nt - ⌊nt⌋) ξ ⌊nt⌋)`. Then `X n → B` in distribution in
`C(ℝ≥0, ℝ^d)`, for the locally uniform topology, where `B` is a Brownian motion in `ℝ^d`. The
variable `ξ k` is the `ξ_{k+1}` of the book. -/
theorem tendstoInDistribution_interpolated_sum_range_of_isBrownianVec {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {d : ℕ}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ξ 0 ω i, fun ω ↦ ξ 0 ω j; P] = if i = j then 1 else 0)
    {X : ℕ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X n ω t = (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range ⌊n * t⌋₊, ξ k ω + ((n * t : ℝ) - ⌊n * t⌋₊) • ξ ⌊n * t⌋₊ ω))
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P') :
    TendstoInDistribution X atTop B (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_interpolated_sum_range_of_isBrownianVec hindep hident hmean hcov hX hB

/-! ### 23.7: moment criterion -/

section Moments

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {d : ℕ}
  {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}

/-- [kallenberg2021], Theorem 23.7: let `X i` be continuous processes on `ℝ^d` with values in a
separable and complete metric space, with `E ρ(X i s, X i t)^a ≤ C |s - t|^{d + b}` for all
`i, s, t`, where `a, b > 0`. If the variables `X i t` are tight for every `t` in a dense set `A`,
then the family `X` is tight in `C(ℝ^d, S)`. Tightness at `t = 0` only is not enough, see
`exists_edist_rpow_le_not_isTightMeasureSet`. -/
theorem isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le [CompleteSpace S] [SecondCountableTopology S]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Dense A)
    (htight : ∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le hX ha hb hmom hA htight

/-- [kallenberg2021], Theorem 23.7, with a condition at the origin only, when the closed balls of
`S` are compact, for example for `S = ℝ^k`: if the variables `X i 0` are tight, and
`E ρ(X i s, X i t)^a ≤ C |s - t|^{d + b}` with `a, b > 0`, then the family `X` is tight in
`C(ℝ^d, S)`. -/
theorem isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le_of_properSpace [ProperSpace S] (hX : ∀ i, AEMeasurable (X i) (P i))
    (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    (htight : IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω 0)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le_of_properSpace hX ha hb hmom htight

/-- [kallenberg2021], Theorem 23.7, last assertion: under the same moment condition, if `X i → Z` in
distribution in `C(ℝ^d, S)`, then almost surely `Z` is Hölder continuous of every order
`c ∈ (0, b / a)` on every bounded set. The limit along a subsequence is included, since the index
set and the filter are arbitrary. Neither tightness nor the completeness of `S` is needed here. -/
theorem ae_holderOnWith_of_tendstoInDistribution_of_lintegral_edist_rpow_le [SecondCountableTopology S] {l : Filter ι}
    [l.NeBot] (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → C(EuclideanSpace ℝ (Fin d), S)}
    (hZ : TendstoInDistribution X l Z P P') :
    ∀ᵐ ω ∂P', ∀ c : ℝ≥0, 0 < c → (c : ℝ) < b / a → ∀ A : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded A →
      ∃ K : ℝ≥0, HolderOnWith K c (Z ω) A := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_holderOnWith_of_tendstoInDistribution_of_lintegral_edist_rpow_le ha hb hmom hZ

end Moments

/-- Theorem 23.7 does not hold in an infinite-dimensional space. In `S = ℓ²`, there are continuous
paths `x n` on `ℝ^1`, not random, for example `x n t = t e_n`, with `x n 0 = 0` and
`‖x n s - x n t‖² ≤ |s - t|²`, the moment condition for `a = 2`, `d = 1`, `b = 1`, whose laws
`δ_{x n}` are not tight in `C(ℝ^1, ℓ²)`. -/
theorem exists_edist_rpow_le_not_isTightMeasureSet :
    ∃ x : ℕ → C(EuclideanSpace ℝ (Fin 1), lp (fun _ : ℕ ↦ ℝ) 2), (∀ n, x n 0 = 0) ∧
      (∀ n s t, edist (x n s) (x n t) ^ (2 : ℝ) ≤ edist s t ^ (((1 : ℕ) : ℝ) + 1)) ∧
        ¬ IsTightMeasureSet (Set.range fun n ↦ Measure.dirac (x n)) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_edist_rpow_le_not_isTightMeasureSet

end Kallenberg

