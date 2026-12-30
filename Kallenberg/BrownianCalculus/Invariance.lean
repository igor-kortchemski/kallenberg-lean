/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.IndependentTimeChanges
public import Kallenberg.Internal.BrownianCalculus.TailAverageIdentity
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeDecomposition
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeImproperIntegral
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralInvariance
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeInvariance
public import Kallenberg.Internal.BrownianCalculus.BridgeIntegralCounterexample

/-! # Brownian representations and bridge integrals

[kallenberg2021], 19.8 to 19.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### 19.8: strongly orthogonal martingales -/

section Knight

/-- [kallenberg2021], Proposition 19.8 (Knight): let `M k` be countably many strongly orthogonal
continuous local martingales, `0` at time `0`, with `Q k = [M k]`. On an extension of the
probability space there are independent real Brownian motions `B k` with `M k = B k ∘ [M k]` almost
surely, for every `k`. -/
theorem exists_iIndepFun_brownian_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Countable ι] {M Q : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ k, IsContinuousLocalMartingale 𝓕 P (M k)) (hM0 : ∀ k, ∀ᵐ ω ∂P, M k 0 ω = 0)
    (hQ : ∀ k, IsCovariation 𝓕 P (M k) (M k) (Q k)) (horth : IsStronglyOrthogonal 𝓕 P M) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ι → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ k, IsBrownianReal (B k) P') ∧
        iIndepFun (fun k ω t ↦ B k t ω) P' ∧ ∀ k, ∀ᵐ ω ∂P', ∀ t, M k t (π ω) = B k (Q k t (π ω)).toNNReal ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_iIndepFun_brownian_timeChange h𝓕 hM hM0 hQ horth

/-- [kallenberg2021], Proposition 19.8 when `[M k]_∞ = ∞` almost surely for every `k`: the Brownian
motions exist on the given space. The index set is arbitrary. -/
theorem exists_iIndepFun_brownian_timeChange_of_terminalValue_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    {M Q : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ k, IsContinuousLocalMartingale 𝓕 P (M k)) (hM0 : ∀ k, ∀ᵐ ω ∂P, M k 0 ω = 0)
    (hQ : ∀ k, IsCovariation 𝓕 P (M k) (M k) (Q k)) (horth : IsStronglyOrthogonal 𝓕 P M)
    (htop : ∀ k, ∀ᵐ ω ∂P, terminalValue (Q k) ω = ∞) :
    ∃ B : ι → ℝ≥0 → Ω → ℝ, (∀ k, IsBrownianReal (B k) P) ∧ iIndepFun (fun k ω t ↦ B k t ω) P ∧
      ∀ k, ∀ᵐ ω ∂P, ∀ t, M k t ω = B k (Q k t ω).toNNReal ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_iIndepFun_brownian_timeChange_of_terminalValue_eq_top h𝓕 hM hM0 hQ horth htop

end Knight

/-! ### 19.9 and 19.10: Brownian invariance, the bridge integral -/

section Bridge

/-- [kallenberg2021], Lemma 19.10 (ii): for `u, v` in `L²[0, 1]`, the averages `ū, v̄` are in
`L²[0, 1]`, and `∫_0^1 (u - ū) (v - v̄) dt = ∫_0^1 u v dt - ∫_0^1 u dt ∫_0^1 v dt`. For processes it
applies to each path. -/
theorem integral_sub_tailAverage_mul {u v : ℝ≥0 → ℝ} (hu : MemLp u 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)))
    (hv : MemLp v 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1))) :
    MemLp (tailAverage u) 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)) ∧
      MemLp (tailAverage v) 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)) ∧
        ∫ t in Set.Ioc 0 1, (u t - tailAverage u t) * (v t - tailAverage v t) ∂lebesgueNNReal =
          (∫ t in Set.Ioc 0 1, u t * v t ∂lebesgueNNReal) -
            (∫ t in Set.Ioc 0 1, u t ∂lebesgueNNReal) * ∫ t in Set.Ioc 0 1, v t ∂lebesgueNNReal := by
  exact Kallenberg.Internal.BrownianCalculus.integral_sub_tailAverage_mul hu hv

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Theorem 19.9: an `𝓕`-Brownian bridge `X` is a continuous
semi-martingale on `[0, 1]`, with drift `-∫_0^t X_s / (1 - s) ds`. Its martingale component `B` is a
standard `𝓕`-Brownian motion on `[0, 1]`: `[B]_t = t ∧ 1`, and `B_t - B_s` is independent of `𝓕 s`,
with law `N(0, t - s)`, for `s ≤ t ≤ 1`. The time is `ℝ≥0`, and both components are constant from
the time `1` on. -/
theorem exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ B A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X B A ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ X s ω / (1 - (s : ℝ))) (Set.Ioc 0 1) lebesgueNNReal ∧
        ∀ t : ℝ≥0, A t ω = -∫ s in Set.Ioc 0 (min t 1), X s ω / (1 - (s : ℝ)) ∂lebesgueNNReal) ∧
        IsCovariation 𝓕 P B B (fun t _ ↦ (min t 1 : ℝ≥0)) ∧ HasIndepFutureIncrements B 𝓕 P ∧
          ∀ s t : ℝ≥0, s ≤ t → t ≤ 1 → HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hX

/-- [kallenberg2021], Lemma 19.10 (i): let `X` be an `𝓕`-Brownian bridge with martingale component
`B`, and `V` a predictable process such that `E (∫_0^1 V² | 𝓕 0) < ∞` almost surely and `∫_0^1 V` is
`𝓕 0`-measurable, up to a null set. Then the integral of `V - V̄` with respect to `B` exists, and
its value at time `1` is the improper integral `∫_0^1 V dX`, the limit in probability of
`∫_0^t V dX` as `t` increases to `1`. The ordinary integral up to time `1` need not exist, see
`exists_not_isExtendedSemimartingaleIntegrand_of_isFiltrationBrownianBridge`. -/
theorem exists_isImproperIntegral_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X B A V : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X B A)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞)
    (hV0 : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J ∧
      IsImproperIntegral 𝓕 P 1 X V (J 1) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isImproperIntegral_of_isFiltrationBrownianBridge h𝓕 hX hdec hV hV2 hV0

/-- [kallenberg2021], Lemma 19.10 (i), when `V` is moreover integrable with respect to `X` on
`[0, 1]`: then `∫_0^1 V dX = ∫_0^1 (V - V̄) dB` almost surely, for the ordinary integrals. -/
theorem ae_eq_of_isSemimartingaleIntegral_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X B A V Y J : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X B A)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞)
    (hV0 : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hJ : IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J) : Y 1 =ᵐ[P] J 1 := by
  exact Kallenberg.Internal.BrownianCalculus.ae_eq_of_isSemimartingaleIntegral_of_isFiltrationBrownianBridge h𝓕 hX hdec hV hV2 hV0 hY hJ

/-- [kallenberg2021], Theorem 19.9 (i): let `X` be a real `𝓕`-Brownian motion and `V t`, `t ≥ 0`,
predictable processes with `∫_0^∞ V^s V^t = s ∧ t` almost surely, for all `s, t`. Then the integrals
`Y_t = ∫_0^∞ V^t dX` exist, and `Y` is a version of a Brownian motion. The square integrability of
the paths of `V t`, implicit in the book, is written out. -/
theorem exists_isBrownianReal_isTerminalIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsFiltrationBrownianReal 𝓕 P X)
    {V : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hV : ∀ t, IsStronglyPredictable 𝓕 (V t))
    (hV2 : ∀ t, ∀ᵐ ω ∂P, ∫⁻ r, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hinner : ∀ s t : ℝ≥0, ∀ᵐ ω ∂P, ∫ r, V s r ω * V t r ω ∂lebesgueNNReal = min s t) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧ ∀ t, IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ V t) (Y t) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isBrownianReal_isTerminalIntegral h𝓕 hX hV hV2 hinner

/-- [kallenberg2021], Theorem 19.9 (ii): let `X` be an `𝓕`-Brownian bridge and `V t`, `t ∈ [0, 1]`,
predictable processes with `∫_0^1 V^t = t` and `∫_0^1 V^s V^t = s ∧ t` almost surely, for all
`s, t`. Then the improper integrals `Y_t = ∫_0^1 V^t dX`, limits in probability at the time `1`,
exist, and `Y` is a version of a Brownian bridge. -/
theorem exists_isBrownianBridgeReal_isImproperIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) {V : I → ℝ≥0 → Ω → ℝ} (hV : ∀ t, IsStronglyPredictable 𝓕 (V t))
    (hV2 : ∀ t, ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hmean : ∀ t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V t r ω ∂lebesgueNNReal = t)
    (hinner : ∀ s t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V s r ω * V t r ω ∂lebesgueNNReal = min (s : ℝ) t) :
    ∃ Y : I → Ω → ℝ, IsBrownianBridgeReal Y P ∧ ∀ t, IsImproperIntegral 𝓕 P 1 X (V t) (Y t) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isBrownianBridgeReal_isImproperIntegral h𝓕 hX hV hV2 hmean hinner

/-- The ordinary integrals in Theorem 19.9 (ii) and Lemma 19.10 (i) need not exist. For every
`𝓕`-Brownian bridge `X` there are functions `v t`, `t ∈ [0, 1]`, that are not random and satisfy the
assumptions of 19.9 (ii), hence each those of 19.10 (i), but such that some `v t` is not integrable
with respect to `X` on `[0, 1]`, even in the extended sense of Chapter 18. -/
theorem exists_not_isExtendedSemimartingaleIntegrand_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ v : I → ℝ≥0 → ℝ, (∀ t, Measurable (v t)) ∧ (∀ t, ∫⁻ r in Set.Ioc 0 1, ‖v t r‖ₑ ^ 2 ∂lebesgueNNReal < ∞) ∧
      (∀ t : I, ∫ r in Set.Ioc 0 1, v t r ∂lebesgueNNReal = t) ∧
        (∀ s t : I, ∫ r in Set.Ioc 0 1, v s r * v t r ∂lebesgueNNReal = min (s : ℝ) t) ∧
          ∃ t, ¬ IsExtendedSemimartingaleIntegrand 𝓕 P X fun r _ ↦ (Set.Iic 1).indicator (v t) r := by
  exact Kallenberg.Internal.BrownianCalculus.exists_not_isExtendedSemimartingaleIntegrand_of_isFiltrationBrownianBridge h𝓕 hX

end Bridge

end Kallenberg

