/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.SampleMeanTailRate
public import Kallenberg.Internal.LargeDeviations.GaussianRates
public import Kallenberg.Internal.LargeDeviations.BernoulliRates
public import Kallenberg.Internal.LargeDeviations.CramerTailAsymptotics
public import Kallenberg.Internal.LargeDeviations.ExponentialTailCriteria
public import Kallenberg.Internal.LargeDeviations.VectorSampleMeans

/-! # Sample means and Cramér's theorem

[kallenberg2021], 24.1 to 24.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.1: tail rates of sample means -/

section TailRates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- [kallenberg2021], Lemma 24.1: for independent, identically distributed real variables there is a
function `h` with values in `[0, ∞]` such that (i) for every `x`,
`n⁻¹ log P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x}` tends to `-h x`, which is also its supremum over
`n ≥ 1`; (ii) `h` is nondecreasing and convex; (iii) `h x < ∞` iff `P {ξ 0 ≥ x} > 0`. By (i), `h` is
unique. Convexity is an inequality in `[0, ∞]`, with `0 · ∞ = 0`. -/
theorem exists_tendsto_log_measure_le_sampleMean (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) :
    ∃ h : ℝ → ℝ≥0∞,
      (∀ x, Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop (𝓝 (-(h x : EReal))) ∧
        (⨆ (n : ℕ) (_ : 1 ≤ n), (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) = -(h x : EReal)) ∧
      Monotone h ∧
      (∀ x y p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → h (p * x + q * y) ≤ ENNReal.ofReal p * h x + ENNReal.ofReal q * h y) ∧
      ∀ x, h x < ∞ ↔ 0 < P {ω | x ≤ ξ 0 ω} := by
  exact Kallenberg.Internal.LargeDeviations.exists_tendsto_log_measure_le_sampleMean hξ hident

end TailRates

/-! ### 24.2: Gaussian and Bernoulli laws -/

/-- [kallenberg2021], Lemma 24.2 (i): the transform `Λ*` of the standard Gaussian law on a Euclidean
space is `x ↦ |x|² / 2`. The book takes the space `ℝ^d`. -/
theorem cumulantTransform_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) : cumulantTransform (stdGaussian E) x = ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.cumulantTransform_stdGaussian x

/-- [kallenberg2021], Lemma 24.2 (ii): if `ξ` takes the values `0` and `1`, and `P {ξ = 1} = p` with
`0 < p < 1`, then `Λ*(x) = x log (x / p) + (1 - x) log ((1 - x) / (1 - p))` for `x ∈ [0, 1]`, with
`0 log 0 = 0`, and `Λ*(x) = ∞` for the other `x`. -/
theorem cumulantTransform_map_of_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) (hξ01 : ∀ᵐ ω ∂P, ξ ω = 0 ∨ ξ ω = 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : P {ω | ξ ω = 1} = ENNReal.ofReal p)
    (x : ℝ) :
    (x ∈ Set.Icc 0 1 →
      cumulantTransform (P.map ξ) x = ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal)) ∧
      (x ∉ Set.Icc 0 1 → cumulantTransform (P.map ξ) x = ⊤) := by
  exact Kallenberg.Internal.LargeDeviations.cumulantTransform_map_of_eq_zero_or_one hξ hξ01 hp0 hp1 hp x

/-! ### 24.3 and 24.4: the rate for real variables -/

section Cramer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 24.3 (Cramér, Chernoff): let `ξ 0, ξ 1, …` be independent, identically
distributed real variables whose mean `m` exists in `[-∞, ∞)`. Then
`n⁻¹ log P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x} → -Λ*(x)` for every real `x ≥ m`. The two cases of the
hypothesis are a finite mean `m ≤ x`, and the mean `m = -∞`. No exponential moment is assumed. -/
theorem tendsto_log_measure_le_sampleMean (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ∞ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ∞)) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop
      (𝓝 (-cumulantTransform (P.map (ξ 0)) x)) := by
  exact Kallenberg.Internal.LargeDeviations.tendsto_log_measure_le_sampleMean hξ hident hx

/-- [kallenberg2021], Corollary 24.4 (i): let the mean `m` of `ξ 0` exist in `[-∞, ∞)`, and let `b`
be the essential supremum of `ξ 0`, in `(-∞, ∞]`. For `m < x < b`, the probabilities
`P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x}` decrease exponentially iff `Λ(ε) < ∞` for some `ε > 0`. -/
theorem decreasesExponentially_measure_le_sampleMean_iff (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P < x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ∞ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ∞))
    (hxb : (x : EReal) < essSup (fun ω ↦ (ξ 0 ω : EReal)) P) :
    DecreasesExponentially (fun n ↦ P {ω | x ≤ sampleMean ξ n ω}) ↔ ∃ ε : ℝ, 0 < ε ∧ cumulantFunction (P.map (ξ 0)) ε < ⊤ := by
  exact Kallenberg.Internal.LargeDeviations.decreasesExponentially_measure_le_sampleMean_iff hξ hident hx hxb

/-- [kallenberg2021], Corollary 24.4 (ii): let `b` be the essential supremum of `ξ 0`, which may be
`∞`. The probabilities `P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ b}` decrease exponentially iff
`0 < P {ξ 0 = b} < 1`. Here the rate must be finite: if `P {ξ 0 = b} = 0`, all these probabilities
vanish for `n ≥ 1`, and this does not count as an exponential decrease. No assumption on the mean is
needed for this endpoint assertion. -/
theorem decreasesExponentially_measure_essSup_le_sampleMean_iff (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {b : EReal}
    (hb : essSup (fun ω ↦ (ξ 0 ω : EReal)) P = b) :
    (DecreasesExponentially (fun n ↦ P {ω | b ≤ ((sampleMean ξ n ω : ℝ) : EReal)}) ↔
      0 < P {ω | (ξ 0 ω : EReal) = b} ∧ P {ω | (ξ 0 ω : EReal) = b} < 1) ∧
      (P {ω | (ξ 0 ω : EReal) = b} = 0 → ∀ n : ℕ, 1 ≤ n → P {ω | b ≤ ((sampleMean ξ n ω : ℝ) : EReal)} = 0) := by
  exact Kallenberg.Internal.LargeDeviations.decreasesExponentially_measure_essSup_le_sampleMean_iff hξ hident hb

/-- [kallenberg2021], Corollary 24.4 (ii), the other reading: if an exponential decrease only means
an upper bound `exp (-c n)` with `c > 0`, then the condition is `P {ξ 0 = b} < 1`, and the value `0`
is allowed. So the condition `P {ξ = b} ∈ (0, 1)` does not fit that reading, for instance for the
uniform law on `[0, 1]`. -/
theorem exists_measure_essSup_le_sampleMean_le_exp_iff (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {b : ℝ}
    (hb : essSup (fun ω ↦ (ξ 0 ω : EReal)) P = b) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, P {ω | b ≤ sampleMean ξ n ω} ≤ ENNReal.ofReal (Real.exp (-c * n))) ↔ P {ω | ξ 0 ω = b} < 1 := by
  exact Kallenberg.Internal.LargeDeviations.exists_measure_essSup_le_sampleMean_le_exp_iff hξ hident hb

end Cramer

/-! ### 24.5: sample means in a Euclidean space -/

/-- [kallenberg2021], Theorem 24.5 (Varadhan): let `ξ 0, ξ 1, …` be independent, identically
distributed random vectors in a Euclidean space, with `Λ(u) < ∞` for all `u`. Then the sample means
satisfy the large deviation principle with speed `1 / n` and rate `Λ*`. The rate is good, as the
book says before formula (17). The bounds for Borel sets are given by
`hasLargeDeviationPrinciple_map_atTop_iff`. -/
theorem hasLargeDeviationPrinciple_sampleMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → E} (hξ : iIndepFun ξ P)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hΛ : ∀ u, cumulantFunction (P.map (ξ 0)) u < ⊤) :
    HasLargeDeviationPrinciple (fun n ↦ P.map (sampleMean ξ n)) (fun n ↦ (n : ℝ)⁻¹) atTop
        (fun x ↦ (cumulantTransform (P.map (ξ 0)) x).toENNReal) ∧
      IsGoodRateFunction fun x ↦ (cumulantTransform (P.map (ξ 0)) x).toENNReal := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_sampleMean hξ hident hΛ

end Kallenberg

