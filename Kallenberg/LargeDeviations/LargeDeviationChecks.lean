/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness
public import Kallenberg.Internal.LargeDeviations.CumulantChangeOfMeasure
public import Kallenberg.Internal.LargeDeviations.EmpiricalMeasureEntropy
public import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
public import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
public import Kallenberg.Internal.LargeDeviations.StrassenSetScaling

/-! # Checks for large deviation definitions

[kallenberg2021], Chapter 24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### Checks of the definitions: large deviation principles -/

section ChecksPrinciple

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}

/-- Check of `HasLargeDeviationPrinciple`: for random elements `ξ i`, it is condition (15) of the
book, for all Borel sets `B`. -/
theorem hasLargeDeviationPrinciple_map_iff [BorelSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) (hε : Tendsto ε l (𝓝[>] 0)) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ∧
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_map_iff hξ hε

/-- Check of `HasLargeDeviationPrinciple`: the case of the book for a family with a parameter
`ε → 0`, `ε > 0`. -/
theorem hasLargeDeviationPrinciple_map_nhdsGT_zero_iff [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℝ → Ω → S}
    (hξ : ∀ ε, 0 < ε → AEMeasurable (ξ ε) P) :
    HasLargeDeviationPrinciple (fun ε ↦ P.map (ξ ε)) (fun ε ↦ ε) (𝓝[>] 0) I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (P {ω | ξ ε ω ∈ B})) (𝓝[>] 0) ∧
          limsup (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (P {ω | ξ ε ω ∈ B})) (𝓝[>] 0) ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_map_nhdsGT_zero_iff hξ

/-- Check of `HasLargeDeviationPrinciple`: the case of the book for a sequence, with the factor
`1 / n`. -/
theorem hasLargeDeviationPrinciple_map_atTop_iff [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    (hξ : ∀ n, AEMeasurable (ξ n) P) :
    HasLargeDeviationPrinciple (fun n ↦ P.map (ξ n)) (fun n ↦ (n : ℝ)⁻¹) atTop I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤
            liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | ξ n ω ∈ B})) atTop ∧
          limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | ξ n ω ∈ B})) atTop ≤
            -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_map_atTop_iff hξ

/-- A large deviation principle is inherited by every family of indices that tends to `l`: by
sequences `ε_n → 0`, and after a change of the parameter such as `ε = δ²`. -/
theorem hasLargeDeviationPrinciple_comp {κ : Type*} {l' : Filter κ} {u : κ → ι} (h : HasLargeDeviationPrinciple μ ε l I) (hu : Tendsto u l' l) :
    HasLargeDeviationPrinciple (fun k ↦ μ (u k)) (fun k ↦ ε (u k)) l' I := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_comp h hu

/-- The large deviation principle implies the weak one, in a Hausdorff space. -/
theorem hasWeakLargeDeviationPrinciple_of_hasLargeDeviationPrinciple [T2Space S] (h : HasLargeDeviationPrinciple μ ε l I) :
    HasWeakLargeDeviationPrinciple μ ε l I := by
  exact Kallenberg.Internal.LargeDeviations.hasWeakLargeDeviationPrinciple_of_hasLargeDeviationPrinciple h

omit [MeasurableSpace S] in
/-- Check of `IsGoodRateFunction`: a good rate is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isGoodRateFunction [T2Space S] (hI : IsGoodRateFunction I) : LowerSemicontinuous I := by
  exact Kallenberg.Internal.LargeDeviations.lowerSemicontinuous_of_isGoodRateFunction hI

omit [MeasurableSpace S] in
/-- [kallenberg2021], before formula (17) of Chapter 24: a good rate attains its infimum on every
nonempty closed set. -/
theorem exists_mem_eq_iInf_of_isGoodRateFunction [T2Space S] (hI : IsGoodRateFunction I) {F : Set S} (hF : IsClosed F) (hF' : F.Nonempty) :
    ∃ x ∈ F, I x = ⨅ y ∈ F, I y := by
  exact Kallenberg.Internal.LargeDeviations.exists_mem_eq_iInf_of_isGoodRateFunction hI hF hF'

/-- Check of `IsExponentiallyTight`: for every `r` there is a compact set `K` with
`limsup ε log μ(Kᶜ) < -r`. -/
theorem isExponentiallyTight_iff :
    IsExponentiallyTight μ ε l ↔
      ∀ r : ℝ, ∃ K : Set S, IsCompact K ∧ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < ((-r : ℝ) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.isExponentiallyTight_iff

/-- Exponential tightness implies its sequential version. -/
theorem isSequentiallyExponentiallyTight_of_isExponentiallyTight (h : IsExponentiallyTight μ ε l) :
    IsSequentiallyExponentiallyTight μ ε l := by
  exact Kallenberg.Internal.LargeDeviations.isSequentiallyExponentiallyTight_of_isExponentiallyTight h

/-- For a sequence of laws, the two notions of exponential tightness agree. -/
theorem isSequentiallyExponentiallyTight_atTop_iff {μ : ℕ → Measure S} {ε : ℕ → ℝ} :
    IsSequentiallyExponentiallyTight μ ε atTop ↔ IsExponentiallyTight μ ε atTop := by
  exact Kallenberg.Internal.LargeDeviations.isSequentiallyExponentiallyTight_atTop_iff

/-- Check of `AreExponentiallyEquivalent`: families that are almost surely equal are exponentially
equivalent. -/
theorem areExponentiallyEquivalent_of_ae_eq {S : Type*} [PseudoMetricSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {ξ η : ∀ i, Ω i → S} (hε : Tendsto ε l (𝓝[>] 0)) (h : ∀ i, ξ i =ᵐ[P i] η i) :
    AreExponentiallyEquivalent ξ η P ε l := by
  exact Kallenberg.Internal.LargeDeviations.areExponentiallyEquivalent_of_ae_eq hε h

end ChecksPrinciple

/-! ### Checks of the definitions: cumulant functions, entropy, empirical distributions -/

section ChecksCumulant

/-- Check of `cumulantFunction`: where the exponential moment is finite, it is Mathlib's `cgf`. -/
theorem cumulantFunction_map_eq_cgf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) {u : ℝ} (hu : Integrable (fun ω ↦ Real.exp (u * ξ ω)) P) :
    cumulantFunction (P.map ξ) u = (cgf ξ P u : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.cumulantFunction_map_eq_cgf hξ hu

/-- Check of `cumulantFunction`: where the exponential moment is infinite, its value is `∞`. -/
theorem cumulantFunction_map_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) {u : ℝ}
    (hu : ¬ Integrable (fun ω ↦ Real.exp (u * ξ ω)) P) : cumulantFunction (P.map ξ) u = ⊤ := by
  exact Kallenberg.Internal.LargeDeviations.cumulantFunction_map_eq_top hξ hu

/-- Check of `cumulantTransform`: for a probability measure it is nonnegative. So nothing is lost
when it is viewed as a rate with values in `[0, ∞]`, by `EReal.toENNReal`. -/
theorem cumulantTransform_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (x : E) : 0 ≤ cumulantTransform μ x := by
  exact Kallenberg.Internal.LargeDeviations.cumulantTransform_nonneg μ x

/-- Check of `sampleMean`: for real variables, it is the sum of the first `n` variables divided by
`n`. -/
theorem sampleMean_eq_sum_div {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : sampleMean ξ n ω = (∑ k ∈ Finset.range n, ξ k ω) / n := by
  exact Kallenberg.Internal.LargeDeviations.sampleMean_eq_sum_div ξ n ω

/-- Check of `DecreasesExponentially`: a geometric sequence decreases exponentially iff its ratio is
in `(0, 1)`. -/
theorem decreasesExponentially_pow_iff {q : ℝ≥0∞} : DecreasesExponentially (fun n ↦ q ^ n) ↔ 0 < q ∧ q < 1 := by
  exact Kallenberg.Internal.LargeDeviations.decreasesExponentially_pow_iff

/-- Check of `empiricalDistribution`: the integral of a function is the mean of its values. -/
theorem integral_empiricalDistribution {S : Type*} [MeasurableSpace S] {f : S → ℝ} (hf : Measurable f) (x : ℕ → S) (n : ℕ) :
    ∫ s, f s ∂(empiricalDistribution x n : Measure S) = ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (x k) := by
  exact Kallenberg.Internal.LargeDeviations.integral_empiricalDistribution hf x n

/-- On a separable metrizable space, the σ-field of Mathlib on the space of probability measures,
which is generated by the maps `μ ↦ μ B`, is the Borel σ-field of the weak topology. So the
principle in Theorem 24.15 concerns all Borel sets. -/
theorem borelSpace_probabilityMeasure {S : Type*} [TopologicalSpace S] [MetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] : BorelSpace (ProbabilityMeasure S) := by
  exact Kallenberg.Internal.LargeDeviations.borelSpace_probabilityMeasure

/-- Check of `klDiv` against the relative entropy of the book, before Theorem 24.15: if `ν = p · μ`,
then `H(ν | μ) = μ(p log p)`. The negative part of `p log p` has a finite integral, and the positive
part may have an infinite one. If `ν` is not absolutely continuous with respect to `μ`, then
`klDiv ν μ = ∞` by `InformationTheory.klDiv_of_not_ac`. -/
theorem klDiv_eq_lintegral_sub_lintegral {S : Type*} [MeasurableSpace S] {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : S → ℝ≥0} (hp : Measurable p) (hν : ν = μ.withDensity fun s ↦ (p s : ℝ≥0∞)) :
    ∫⁻ s, ENNReal.ofReal (-((p s : ℝ) * Real.log (p s))) ∂μ < ∞ ∧
      ((klDiv ν μ : ℝ≥0∞) : EReal) =
        ((∫⁻ s, ENNReal.ofReal ((p s : ℝ) * Real.log (p s)) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ s, ENNReal.ofReal (-((p s : ℝ) * Real.log (p s))) ∂μ : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.klDiv_eq_lintegral_sub_lintegral hp hν

end ChecksCumulant

/-! ### Checks of the definitions: energy of paths -/

section ChecksPaths

variable {d : ℕ}

/-- Check of `pathAction`: it can be computed with any density of the path. -/
theorem pathAction_eq_of_isCameronMartinDensity {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) :
    pathAction b x = (∫⁻ s, ‖f s - b (x s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  exact Kallenberg.Internal.LargeDeviations.pathAction_eq_of_isCameronMartinDensity hf

/-- Check of `pathEnergy`: it is the action without drift. -/
theorem pathAction_zero (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : pathAction 0 x = pathEnergy x := by
  exact Kallenberg.Internal.LargeDeviations.pathAction_zero x

/-- Check of `pathEnergy`: the energy of a path on `[0, T]` is half the integral over `[0, T]` of
`|f|²`, for any density `f` of the path. -/
theorem pathEnergy_iicExtend_eq {T : ℝ≥0} {x : Set.Iic T → EuclideanSpace ℝ (Fin d)} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hf2 : ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hx : ∀ t : Set.Iic T, x t = ∫ s in Set.Ioc 0 (t : ℝ≥0), f s ∂lebesgueNNReal) :
    pathEnergy (Set.IicExtend x) = (∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  exact Kallenberg.Internal.LargeDeviations.pathEnergy_iicExtend_eq hf hf2 hx

/-- Check of `iteratedLogScaling`: it is formula (34), at every time `s`. -/
theorem iteratedLogScaling_apply (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t s : ℝ≥0) :
    iteratedLogScaling x t s = (√(2 * (t : ℝ) * Real.log (Real.log (t : ℝ))))⁻¹ • x (s * t) := by
  exact Kallenberg.Internal.LargeDeviations.iteratedLogScaling_apply x t s

/-- Check of `strassenSet`: it is the set of the paths of energy at most `1/2`. -/
theorem mem_strassenSet_iff {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} : x ∈ strassenSet d ↔ pathEnergy x ≤ 1 / 2 := by
  exact Kallenberg.Internal.LargeDeviations.mem_strassenSet_iff

/-- Check of `strassenSet`: the supremum of `x 1` over the set `K` in dimension one is `1`, the
constant of the classical law of the iterated logarithm. -/
theorem iSup_strassenSet_apply_one : ⨆ x ∈ strassenSet 1, ((x 1 0 : ℝ) : EReal) = 1 := by
  exact Kallenberg.Internal.LargeDeviations.iSup_strassenSet_apply_one

end ChecksPaths

end Kallenberg

