/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.LowerSemicontinuousRates
public import Kallenberg.Internal.LargeDeviations.ContinuitySetConvergence
public import Kallenberg.Internal.LargeDeviations.WeakPrincipleTightness
public import Kallenberg.Internal.LargeDeviations.VaradhanIntegralPrinciple
public import Kallenberg.Internal.LargeDeviations.BrycsInversePrinciple
public import Kallenberg.Internal.LargeDeviations.ContractionPrinciple
public import Kallenberg.Internal.LargeDeviations.InverseContraction
public import Kallenberg.Internal.LargeDeviations.ProjectiveCompactness
public import Kallenberg.Internal.LargeDeviations.ProjectiveLimitPrinciple
public import Kallenberg.Internal.LargeDeviations.ExponentialEquivalence

/-! # Rates and large deviation principles

[kallenberg2021], 24.8 to 24.13.

The exponential tightness assumptions use the sequential version. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.8 to 24.10: rates, exponential tightness, functional form -/

section GeneralPrinciples

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I J : S → ℝ≥0∞}

/-- [kallenberg2021], Lemma 24.8 (i): the rate can be chosen lower semicontinuous. Precisely,
`x ↦ liminf_{y → x} I y`, where `y = x` is allowed, is lower semicontinuous, at most `I`, and again
a rate for the same laws. -/
theorem hasLargeDeviationPrinciple_liminf_nhds (h : HasLargeDeviationPrinciple μ ε l I) :
    LowerSemicontinuous (fun x ↦ liminf I (𝓝 x)) ∧ (∀ x, liminf I (𝓝 x) ≤ I x) ∧
      HasLargeDeviationPrinciple μ ε l fun x ↦ liminf I (𝓝 x) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_liminf_nhds h

/-- [kallenberg2021], Lemma 24.8 (ii): there is at most one lower semicontinuous rate. The space is
regular, for instance metrizable. -/
theorem eq_of_hasLargeDeviationPrinciple [RegularSpace S] [l.NeBot] (hI : HasLargeDeviationPrinciple μ ε l I)
    (hJ : HasLargeDeviationPrinciple μ ε l J) (hI' : LowerSemicontinuous I) (hJ' : LowerSemicontinuous J) : I = J := by
  exact Kallenberg.Internal.LargeDeviations.eq_of_hasLargeDeviationPrinciple hI hJ hI' hJ'

/-- [kallenberg2021], Lemma 24.9 (i), first part, formula (16): under a large deviation principle,
`ε log μ(B)` tends to `-inf_B I` for every set `B` with `inf_{B°} I = inf_{B̄} I`. The set need not
be measurable, and `I` may be a raw rate. -/
theorem tendsto_log_measure_of_iInf_interior_eq_iInf_closure (h : HasLargeDeviationPrinciple μ ε l I) {B : Set S}
    (hB : (⨅ x ∈ interior B, I x) = (⨅ x ∈ closure B, I x)) :
    Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l (𝓝 (-((⨅ x ∈ B, I x : ℝ≥0∞) : EReal))) := by
  exact Kallenberg.Internal.LargeDeviations.tendsto_log_measure_of_iInf_interior_eq_iInf_closure h hB

/-- [kallenberg2021], Lemma 24.9 (i), second part: for a good rate, the large deviation principle is
equivalent to the convergence (16) for all Borel sets `B` with `inf_{B°} I = inf_{B̄} I`. -/
theorem hasLargeDeviationPrinciple_iff_tendsto [MetrizableSpace S] [OpensMeasurableSpace S] (hε : Tendsto ε l (𝓝[>] 0))
    (hI : IsGoodRateFunction I) :
    HasLargeDeviationPrinciple μ ε l I ↔
      ∀ B : Set S, MeasurableSet B → (⨅ x ∈ interior B, I x) = (⨅ x ∈ closure B, I x) →
        Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l (𝓝 (-((⨅ x ∈ B, I x : ℝ≥0∞) : EReal))) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_iff_tendsto hε hI

/-- [kallenberg2021], Lemma 24.9 (ii): if the laws are exponentially tight and satisfy a weak large
deviation principle with a lower semicontinuous rate `I`, then `I` is good and they satisfy the full
principle. Only sequential exponential tightness is assumed, which is weaker by
`isSequentiallyExponentiallyTight_of_isExponentiallyTight`. The filter is `𝓝[>] 0` or `atTop` in the
book. -/
theorem isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak [T2Space S] [l.NeBot] [l.IsCountablyGenerated]
    (hμ : IsSequentiallyExponentiallyTight μ ε l) (h : HasWeakLargeDeviationPrinciple μ ε l I) (hI : LowerSemicontinuous I) :
    IsGoodRateFunction I ∧ HasLargeDeviationPrinciple μ ε l I := by
  exact Kallenberg.Internal.LargeDeviations.isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak hμ h hI

/-- [kallenberg2021], Lemma 24.9 (iii): on a Polish space, let finite measures, such as laws,
satisfy a large deviation principle with a lower semicontinuous rate `I`. Then `I` is good iff the
laws are sequentially exponentially tight. -/
theorem isGoodRateFunction_iff_isSequentiallyExponentiallyTight [PolishSpace S] [OpensMeasurableSpace S] [∀ i, IsFiniteMeasure (μ i)]
    [l.NeBot] [l.IsCountablyGenerated] (h : HasLargeDeviationPrinciple μ ε l I) (hI : LowerSemicontinuous I) :
    IsGoodRateFunction I ↔ IsSequentiallyExponentiallyTight μ ε l := by
  exact Kallenberg.Internal.LargeDeviations.isGoodRateFunction_iff_isSequentiallyExponentiallyTight h hI

/-- [kallenberg2021], Theorem 24.10 (i) (Varadhan): under a large deviation principle with rate `I`,
for `f` continuous and bounded above, `ε log ∫ exp (f / ε) dμ` tends to `sup_x (f x - I x)`. Both
sides have values in `[-∞, ∞]`. For random elements the integral is `E exp (f(ξ_ε) / ε)`. -/
theorem tendsto_mul_cumulantFunctional_div [OpensMeasurableSpace S] (h : HasLargeDeviationPrinciple μ ε l I) {f : S → ℝ} (hf : Continuous f)
    (hf' : BddAbove (Set.range f)) :
    Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (⨆ x, ((f x : ℝ) : EReal) - (I x : EReal))) := by
  exact Kallenberg.Internal.LargeDeviations.tendsto_mul_cumulantFunctional_div h hf hf'

/-- [kallenberg2021], Theorem 24.10 (ii) (Bryc): if the laws are exponentially tight, here in the
sequential sense, and if the limit `Λ f = lim ε log ∫ exp (f / ε) dμ` exists for every bounded
continuous `f`, then the laws satisfy the large deviation principle with the good rate
`I(x) = sup_f (f x - Λ f)`. This supremum is nonnegative, since `Λ 0 = 0`, so it is viewed in
`[0, ∞]`. -/
theorem hasLargeDeviationPrinciple_of_tendsto_mul_cumulantFunctional [MetrizableSpace S] [OpensMeasurableSpace S]
    [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot] [l.IsCountablyGenerated] (hε : Tendsto ε l (𝓝[>] 0))
    (hμ : IsSequentiallyExponentiallyTight μ ε l) {Λ : (S →ᵇ ℝ) → EReal}
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f))) :
    (∀ x, 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x) ∧
      HasLargeDeviationPrinciple μ ε l (fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal) ∧
      IsGoodRateFunction fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_of_tendsto_mul_cumulantFunctional hε hμ hΛ

end GeneralPrinciples

/-! ### 24.11: contraction principles -/

section Contraction

variable {ι S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [TopologicalSpace T] [MeasurableSpace T]
  [BorelSpace T] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {f : S → T}

/-- [kallenberg2021], Theorem 24.11 (i), first part: let `f` be continuous. If the laws `μ i`
satisfy a large deviation principle with rate `I`, then their images under `f` satisfy it with the
raw rate `J(y) = inf {I(x) | f x = y}`. For random elements, the image of the law of `ξ_ε` is the
law of `f(ξ_ε)`. -/
theorem hasLargeDeviationPrinciple_map {I : S → ℝ≥0∞} (h : HasLargeDeviationPrinciple μ ε l I) (hf : Continuous f) :
    HasLargeDeviationPrinciple (fun i ↦ (μ i).map f) ε l fun y ↦ ⨅ (x : S) (_ : f x = y), I x := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_map h hf

omit [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace T] [BorelSpace T] in
/-- [kallenberg2021], Theorem 24.11 (i), second part: if `I` is a good rate and `f` is continuous,
then `J(y) = inf {I(x) | f x = y}` is a good rate. -/
theorem isGoodRateFunction_iInf_fiber [T2Space S] [T2Space T] {I : S → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction fun y ↦ ⨅ (x : S) (_ : f x = y), I x := by
  exact Kallenberg.Internal.LargeDeviations.isGoodRateFunction_iInf_fiber hI hf

/-- [kallenberg2021], Theorem 24.11 (ii) (Ioffe): let the laws `μ i` be exponentially tight, here in
the sequential sense, let `f` be continuous and injective, and let the images under `f` satisfy a
weak large deviation principle with a lower semicontinuous rate `J`. Then the laws `μ i` satisfy the
large deviation principle with the good rate `J ∘ f`. -/
theorem hasLargeDeviationPrinciple_comp_of_injective [T2Space S] [T2Space T] [l.NeBot] [l.IsCountablyGenerated]
    (hμ : IsSequentiallyExponentiallyTight μ ε l) (hf : Continuous f) (hf' : Function.Injective f) {J : T → ℝ≥0∞}
    (h : HasWeakLargeDeviationPrinciple (fun i ↦ (μ i).map f) ε l J) (hJ : LowerSemicontinuous J) :
    HasLargeDeviationPrinciple μ ε l (J ∘ f) ∧ IsGoodRateFunction (J ∘ f) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_comp_of_injective hμ hf hf' h hJ

end Contraction

/-! ### A6.4 and 24.12: projective limits -/

section ProjectiveLimits

variable {S : ℕ → Type*} [∀ n, TopologicalSpace (S n)] [∀ n, T2Space (S n)]

/-- [kallenberg2021], Lemma A6.4: let `K n` be nonempty compact subsets of `S 0 × ⋯ × S n` such that
the projection of `K n` on the first `m + 1` coordinates is contained in `K m`, for `m ≤ n`. Then
the set of the sequences whose first `n + 1` coordinates are in `K n`, for every `n`, is nonempty
and compact. The spaces are Hausdorff, for instance metric; the space `S n` is `S_{n+1}` in the
book. -/
theorem nonempty_and_isCompact_iInter_preimage_frestrictLe {K : ∀ n, Set (∀ i : Finset.Iic n, S i)} (hK : ∀ n, IsCompact (K n))
    (hK' : ∀ n, (K n).Nonempty) (hKproj : ∀ (m n : ℕ) (hmn : m ≤ n), Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn) (K n) (K m)) :
    (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n).Nonempty ∧ IsCompact (⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n) := by
  exact Kallenberg.Internal.LargeDeviations.nonempty_and_isCompact_iInter_preimage_frestrictLe hK hK' hKproj

/-- [kallenberg2021], Theorem 24.12 (Dawson, Gärtner): let `μ i` be laws on the product of the
spaces `S 0, S 1, …`. Suppose that for each `n` the laws of the first `n + 1` coordinates satisfy a
large deviation principle with a good rate `I n`. Then the laws `μ i` satisfy it with the good rate
`I(x) = sup_n I n (x 0, …, x n)`. The spaces need not be separable: the finite and infinite products
carry their Borel σ-fields, which are the product σ-fields when the spaces are second countable. -/
theorem hasLargeDeviationPrinciple_iSup_frestrictLe [MeasurableSpace (∀ n, S n)] [BorelSpace (∀ n, S n)]
    [∀ n : ℕ, MeasurableSpace (∀ i : Finset.Iic n, S i)] [∀ n : ℕ, BorelSpace (∀ i : Finset.Iic n, S i)] {ι : Type*}
    {μ : ι → Measure (∀ n, S n)} {ε : ι → ℝ} {l : Filter ι} {I : ∀ n : ℕ, (∀ i : Finset.Iic n, S i) → ℝ≥0∞}
    (h : ∀ n, HasLargeDeviationPrinciple (fun i ↦ (μ i).map (Preorder.frestrictLe n)) ε l (I n)) (hI : ∀ n, IsGoodRateFunction (I n)) :
    HasLargeDeviationPrinciple μ ε l (fun x ↦ ⨆ n, I n (Preorder.frestrictLe n x)) ∧
      IsGoodRateFunction fun x : ∀ n, S n ↦ ⨆ n, I n (Preorder.frestrictLe n x) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_iSup_frestrictLe h hI

end ProjectiveLimits

/-! ### 24.13: exponentially equivalent families -/

/-- [kallenberg2021], Lemma 24.13: if the random elements `ξ i` and `η i` of a metric space are
exponentially equivalent, then the `ξ i` satisfy the large deviation principle with the good rate
`I` iff the `η i` do. The space need not be separable, since the definition of exponential
equivalence uses the outer measure. -/
theorem hasLargeDeviationPrinciple_map_iff_of_areExponentiallyEquivalent {ι S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {ξ η : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i))
    (hη : ∀ i, AEMeasurable (η i) (P i)) {ε : ι → ℝ} {l : Filter ι} (h : AreExponentiallyEquivalent ξ η P ε l) {I : S → ℝ≥0∞}
    (hI : IsGoodRateFunction I) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I ↔ HasLargeDeviationPrinciple (fun i ↦ (P i).map (η i)) ε l I := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_map_iff_of_areExponentiallyEquivalent hξ hη h hI

end Kallenberg

