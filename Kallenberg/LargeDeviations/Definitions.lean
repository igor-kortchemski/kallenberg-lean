/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Restriction
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Kallenberg.Brownian.Definitions
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange

/-! # Definitions for large deviations

[kallenberg2021], Chapter 24.

A large deviation principle is stated for a family of laws along a filter, with positive speed
tending to zero. Its rate need not be lower semicontinuous. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

/-! ### Definitions: large deviation principles -/

namespace MeasureTheory

section LargeDeviationPrinciple

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- [kallenberg2021], formula (15) of Chapter 24: the laws `μ i` satisfy the large deviation
principle along the filter `l`, with speed `ε` and rate `I`. The speed is positive and tends to `0`;
for open sets `G`, `-inf_G I ≤ liminf ε log μ(G)`; for closed sets `F`,
`limsup ε log μ(F) ≤ -inf_F I`. The book writes both bounds for each Borel set `B`, with its
interior and its closure; this is equivalent, see `Kallenberg.hasLargeDeviationPrinciple_map_iff`.
The function `I` is not assumed to be lower semicontinuous. -/
structure HasLargeDeviationPrinciple (μ : ι → Measure S) (ε : ι → ℝ) (l : Filter ι) (I : S → ℝ≥0∞) : Prop where
  tendsto_speed : Tendsto ε l (𝓝[>] 0)
  le_liminf_of_isOpen : ∀ G : Set S, IsOpen G →
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l
  limsup_le_of_isClosed : ∀ F : Set S, IsClosed F →
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤ -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)

/-- [kallenberg2021], before Lemma 24.9: the weak large deviation principle. The upper bound is only
required for compact sets. -/
structure HasWeakLargeDeviationPrinciple (μ : ι → Measure S) (ε : ι → ℝ) (l : Filter ι) (I : S → ℝ≥0∞) : Prop where
  tendsto_speed : Tendsto ε l (𝓝[>] 0)
  le_liminf_of_isOpen : ∀ G : Set S, IsOpen G →
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l
  limsup_le_of_isCompact : ∀ K : Set S, IsCompact K →
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i K)) l ≤ -((⨅ x ∈ K, I x : ℝ≥0∞) : EReal)

/-- [kallenberg2021], formula (17) of Chapter 24: exponential tightness,
`inf_K limsup ε log μ(Kᶜ) = -∞`, where `K` runs through the compact sets. -/
def IsExponentiallyTight (μ : ι → Measure S) (ε : ι → ℝ) (l : Filter ι) : Prop :=
  ⨅ (K : Set S) (_ : IsCompact K), limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l = ⊥

/-- [kallenberg2021], after formula (17) of Chapter 24: sequential exponential tightness, that is,
exponential tightness along every sequence of indices that tends to `l`. -/
def IsSequentiallyExponentiallyTight (μ : ι → Measure S) (ε : ι → ℝ) (l : Filter ι) : Prop :=
  ∀ u : ℕ → ι, Tendsto u atTop l → IsExponentiallyTight (fun n ↦ μ (u n)) (fun n ↦ ε (u n)) atTop

end LargeDeviationPrinciple

/-- [kallenberg2021], before Lemma 24.9: a rate `I` is good if the sets `{x | I x ≤ r}`, for finite
`r`, are compact. In a Hausdorff space such a function is lower semicontinuous, see
`Kallenberg.lowerSemicontinuous_of_isGoodRateFunction`. -/
def IsGoodRateFunction {S : Type*} [TopologicalSpace S] (I : S → ℝ≥0∞) : Prop :=
  ∀ r : ℝ≥0, IsCompact {x | I x ≤ r}

/-- [kallenberg2021], formula (26) of Chapter 24: the random elements `ξ i` and `η i` of a metric
space, defined on a common sample space for each `i`, are exponentially equivalent if
`ε log P {dist ξ η > h} → -∞` for every `h > 0`. If the distance is not measurable, `P` is the outer
measure, as the book suggests. -/
def AreExponentiallyEquivalent {ι S : Type*} [PseudoMetricSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} (ξ η : ∀ i, Ω i → S)
    (P : ∀ i, Measure (Ω i)) (ε : ι → ℝ) (l : Filter ι) : Prop :=
  ∀ h : ℝ, 0 < h → Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | h < dist (ξ i ω) (η i ω)})) l (𝓝 ⊥)

end MeasureTheory

/-! ### Definitions: cumulant functions, sample means -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 24.15: the cumulant-generating functional
`Λ(f) = log ∫ exp f dμ`, with values in `[-∞, ∞]`. -/
noncomputable def cumulantFunctional {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ) : EReal :=
  ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)

/-- [kallenberg2021], formula (1) of Chapter 24: the cumulant-generating function
`Λ(u) = log ∫ exp ⟨u, x⟩ μ(dx)` of a law `μ` on a Euclidean space, with values in `[-∞, ∞]`. The
function `Λ_ξ` of a random vector `ξ` is that of its law `P.map ξ`. Where the exponential moment is
finite, it is Mathlib's `cgf`, see `Kallenberg.cumulantFunction_map_eq_cgf`. -/
noncomputable def cumulantFunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (u : E) :
    EReal :=
  cumulantFunctional μ fun x ↦ ⟪u, x⟫

/-- [kallenberg2021], formulas (2) and (30) of Chapter 24: the Legendre–Fenchel transform
`Λ*(x) = sup_u (B(u, x) - Λ(u))` of a function `Λ`, for a real-valued pairing `B`. The pairing is
the inner product for (2), and the integral `(f, ν) ↦ ν f` for (30). -/
noncomputable def legendreFenchel {U X : Type*} (B : U → X → ℝ) (Λ : U → EReal) (x : X) : EReal :=
  ⨆ u, ((B u x : ℝ) : EReal) - Λ u

/-- [kallenberg2021], formula (2) of Chapter 24: the transform `Λ*` of the cumulant-generating
function of a law `μ` on a Euclidean space. -/
noncomputable def cumulantTransform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) :
    EReal :=
  legendreFenchel (fun u x : E ↦ ⟪u, x⟫) (cumulantFunction μ) x

/-- [kallenberg2021], before Lemma 24.1: the sample mean `(ξ 0 + ⋯ + ξ (n - 1)) / n` of the first
`n` variables. It is `0` for `n = 0`. -/
noncomputable def sampleMean {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ξ k ω

/-- [kallenberg2021], Corollary 24.4: the numbers `p n` decrease exponentially if `n⁻¹ log (p n)`
tends to `-c` for some real `c > 0`. So the rate is neither `0` nor `∞`; numbers that vanish for all
large `n` do not decrease exponentially. -/
def DecreasesExponentially (p : ℕ → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (p n)) atTop (𝓝 ((-c : ℝ) : EReal))

/-- [kallenberg2021], before Theorem 24.15: the empirical distribution
`(δ_{x 0} + ⋯ + δ_{x n}) / (n + 1)` of the first `n + 1` terms of a sequence. It is `η_{n+1}` in the
book; the shift makes it a probability measure for every `n`. -/
noncomputable def empiricalDistribution {S : Type*} [MeasurableSpace S] (x : ℕ → S) (n : ℕ) : ProbabilityMeasure S :=
  ⟨((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (x k), ⟨by
    simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩⟩

/-! ### Definitions: energy of paths -/

/-- [kallenberg2021], Theorems 24.6 and 24.14: the action `½ ∫_0^∞ |ẋ_t - b(x_t)|² dt` of a path
`x`. It is the infimum over the functions `f` in `L²_loc` with `x_t = ∫_0^t f_s ds`, which are
almost everywhere equal, and `∞` if there are none; in particular it is `∞` if `x 0 ≠ 0`. The
derivative need not be in `L²(ℝ₊)`: this is the correction to Theorem 24.14. -/
noncomputable def pathAction {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (_ : IsCameronMartinDensity f x), (∫⁻ s, ‖f s - b (x s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2

/-- [kallenberg2021], Theorem 24.6: the energy `½ ‖ẋ‖₂²` of a path on `ℝ≥0`, equal to `∞` outside
the Cameron–Martin space. A path on `[0, T]` is first extended by the constant `x T`, with
`Set.IicExtend`; this does not change its energy. -/
noncomputable def pathEnergy {d : ℕ} (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (_ : IsCameronMartinDensity f x), (∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2

/-- [kallenberg2021], formula (34) of Chapter 24: the rescaled path
`X^t_s = x_{st} / √(2 t log log t)`. It is used for `t ≥ 3`. -/
noncomputable def iteratedLogScaling {d : ℕ} (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  (√(2 * t * Real.log (Real.log t)))⁻¹ • x.comp ⟨fun s ↦ s * t, by fun_prop⟩

/-- [kallenberg2021], Theorem 24.18: the set `K` of the paths `x` in the Cameron–Martin space of
`ℝ≥0` with `‖ẋ‖₂ ≤ 1`. -/
def strassenSet (d : ℕ) : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 1}

end ProbabilityTheory
