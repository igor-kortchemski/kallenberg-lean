/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.InfinitelyDivisible.ModifiedSums
public import Kallenberg.Internal.InfinitelyDivisible.Rows
public import Kallenberg.Internal.InfinitelyDivisible.Summable
public import Kallenberg.Internal.InfinitelyDivisible.NullArrays
public import Kallenberg.Internal.InfinitelyDivisible.Extremes
public import Kallenberg.Internal.InfinitelyDivisible.Diffuse

/-! # Limits of null arrays, sums and extremes

[kallenberg2021], 7.8 to 7.16.

Rows of arrays are finite here; countable rows of nonnegative terms are in
`Kallenberg.InfinitelyDivisible.CountableRows`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg

variable {d : ℕ}

/-! ### 7.8 -/

/-- [kallenberg2021], Lemma 7.8(i): convergence of infinitely divisible laws on `ℝ` in terms of the
modified characteristics `(c, ν̃)`. -/
theorem tendsto_iff_modifiedCharacteristics {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {b : ℕ → ℝ} {b₀ : ℝ}
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hμ : ∀ n, HasRealCharacteristics (μ n : Measure ℝ) (a n) (b n) (ν n))
    (hμ₀ : HasRealCharacteristics (μ₀ : Measure ℝ) a₀ b₀ ν₀)
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedMeasure a₀ ν₀) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ modifiedDrift (b n) (ν n)) atTop (𝓝 (modifiedDrift b₀ ν₀)) ∧
        Tendsto ρ atTop (𝓝 ρ₀) := by
  choose T hcov hdrift hlevy hchar using hμ
  obtain ⟨T₀, hcov₀, hdrift₀, hlevy₀, hchar₀⟩ := hμ₀
  exact Internal.InfinitelyDivisible.tendsto_iff_modifiedCharacteristics_of hcov hdrift hlevy
    (fun n u ↦ Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent (hchar n) u) hcov₀ hdrift₀ hlevy₀
    (fun u ↦ Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent hchar₀ u) hρ hρ₀

/-- [kallenberg2021], Lemma 7.8(ii): the same on `ℝ₊`, in terms of the modified measure. -/
theorem tendsto_iff_modifiedNonnegMeasure {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hμ : ∀ n, HasNonnegCharacteristics (μ n : Measure ℝ) (a n) (ν n))
    (hμ₀ : HasNonnegCharacteristics (μ₀ : Measure ℝ) a₀ ν₀)
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedNonnegMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedNonnegMeasure a₀ ν₀) :
    Tendsto μ atTop (𝓝 μ₀) ↔ Tendsto ρ atTop (𝓝 ρ₀) := by
  choose T hdrift hlevy hchar using hμ
  obtain ⟨T₀, hdrift₀, hlevy₀, hchar₀⟩ := hμ₀
  exact Internal.InfinitelyDivisible.tendsto_iff_modifiedNonnegMeasure_of hdrift hlevy
    (fun n ↦ Internal.InfinitelyDivisible.measure_compl_nonnegOrthant_of_hasOrthantCharacteristics (hchar n))
    (fun n _ hu ↦ Internal.InfinitelyDivisible.laplaceTransform_eq_exp_neg_orthantExponent (hchar n) hu)
    hdrift₀ hlevy₀ (Internal.InfinitelyDivisible.measure_compl_nonnegOrthant_of_hasOrthantCharacteristics hchar₀)
    (fun _ hu ↦ Internal.InfinitelyDivisible.laplaceTransform_eq_exp_neg_orthantExponent hchar₀ hu) hρ hρ₀

/-! ### 7.9 to 7.14 -/

section Limits

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 7.9: convergence of the row sums of an i.i.d. array to an infinitely
divisible vector. The sums over a row replace the book's factor `m_n`. -/
theorem _root_.ProbabilityTheory.IsIIDArray.tendstoInDistribution_iff (hiid : IsIIDArray ξ P) {T : LevyTriple d}
    (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy ∧
        Tendsto (fun n ↦ (fun i k ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω i * ξ n j ω k ∂P :
          Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
          (𝓝 (T.truncDrift h)) := by
  exact Internal.InfinitelyDivisible.IsIIDArray.tendstoInDistribution_iff_of
    (fun hT hT₀ _ hh hs ↦ Internal.InfinitelyDivisible.tendsto_iff_of_levyExponent hT hT₀ hh hs)
    hiid hZ hT hh hsphere

/-- [kallenberg2021], Corollary 7.13: a limit in distribution of the row sums of a null array is
infinitely divisible. -/
theorem _root_.ProbabilityTheory.IsNullArray.isInfinitelyDivisible_of_tendstoInDistribution (hnull : IsNullArray ξ P)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P') :
    (P'.map Z).IsInfinitelyDivisible := by
  exact Internal.InfinitelyDivisible.IsNullArray.isInfinitelyDivisible_of_tendstoInDistribution_of hnull h
    (fun hT hμ ↦ Internal.InfinitelyDivisible.exists_levyTriple_of_tendsto hT hμ)
    (fun hn hh hi hl hμ hμ' ↦ Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson hn hh hi hl hμ hμ')

/-- [kallenberg2021], Theorem 7.14: convergence of the row sums of a null array to an infinitely
divisible vector. -/
theorem _root_.ProbabilityTheory.IsNullArray.tendstoInDistribution_iff (hnull : IsNullArray ξ P) {T : LevyTriple d}
    (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy ∧
        Tendsto (fun n ↦ (fun i k ↦ ∑ j,
          cov[fun ω ↦ {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i) ω,
            fun ω ↦ {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k) ω; P] :
          Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
          (𝓝 (T.truncDrift h)) := by
  exact Internal.InfinitelyDivisible.IsNullArray.tendstoInDistribution_iff_of hnull hZ hT hh hsphere
    (fun hT hT₀ _ hh hs ↦ Internal.InfinitelyDivisible.tendsto_iff_of_levyExponent hT hT₀ hh hs)
    (fun hn hh hi hl hμ hμ' ↦ Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson hn hh hi hl hμ hμ')

variable {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
  {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Proposition 7.11: for a null array, the row sums are equivalent along
subsequences to those of the compound Poisson array associated with the centered terms, recentered.
-/
theorem _root_.ProbabilityTheory.IsNullArray.subseqEquiv_compoundPoisson (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P') :
    SubseqEquiv μ μ' := by
  exact Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson hnull hh hindep hlaw hμ hμ'

/-- [kallenberg2021], Lemma 7.12: if either side of (5) converges in distribution, the sums
`∑_j |1 - φ_{nj}(u)|` stay bounded as `n → ∞`, for every `u`. -/
theorem _root_.ProbabilityTheory.IsNullArray.exists_eventually_sum_norm_one_sub_charFun_le (hnull : IsNullArray ξ P) {h : ℝ}
    (hh : 0 < h) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P')
    (hconv : (∃ ρ, Tendsto μ atTop (𝓝 ρ)) ∨ ∃ ρ, Tendsto μ' atTop (𝓝 ρ))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ∑ j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤ C := by
  exact Internal.InfinitelyDivisible.IsNullArray.exists_eventually_sum_norm_one_sub_charFun_le hnull hh hindep hlaw hμ
    hμ' hconv u

end Limits

/-! ### 7.10, 7.15 and 7.16 -/

section Real

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

/-- [kallenberg2021], Theorem 7.10: for a null array of symmetric random variables, the row sums
converge to the law with characteristics `(a, 0, ν)`, `ν` symmetric, iff the row sums of squares
converge to the law on `ℝ₊` with characteristics `(a, ν ∘ p₂⁻¹)`, `p₂ x = x²`. -/
theorem symmetric_tendstoInDistribution_iff_sum_sq (hnull : IsNullArray ξ P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P) {a : ℝ≥0} {ν : Measure ℝ}
    (hν : ν.map (fun x ↦ -x) = ν) {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hXlaw : HasRealCharacteristics (P₁.map X) a 0 ν)
    (hYlaw : HasNonnegCharacteristics (P₂.map Y) a (ν.map fun x ↦ x ^ 2)) :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop X (fun _ ↦ P) P₁ ↔
      TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop Y (fun _ ↦ P) P₂ := by
  exact Internal.InfinitelyDivisible.symmetric_tendstoInDistribution_iff_sum_sq_of
    (fun hT hT₀ _ hh hs ↦ Internal.InfinitelyDivisible.tendsto_iff_of_levyExponent hT hT₀ hh hs)
    (fun hs hs₀ hT hT₀ _ hh hsph ↦ Internal.InfinitelyDivisible.tendsto_iff_of_orthantExponent hs hs₀ hT hT₀ hh hsph)
    hnull hsymm hν hX hY hXlaw hYlaw

/-- [kallenberg2021], Theorem 7.15: for a null array of random variables, a Lévy measure `ν` and a
Poisson process `η` of intensity `ν`, the following are equivalent: vague convergence of
`∑_j L(ξ_{nj})` to `ν` off `0`; for every nonnegative test function `f` vanishing near `0`,
convergence in distribution of the integrals of `f` against the row point processes to that against
`η`; convergence in distribution of the row maxima and, separately, of the row minima, to those of
`η`. Joint convergence of the two extremes is not asserted. -/
theorem sums_and_extremes_tfae (hnull : IsNullArray ξ P) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁) :
    [TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop ν,
      ∀ f : ℝ → ℝ, IsPuncturedTest f →
        TendstoInDistribution (fun n ω ↦ ∑ j, f (ξ n j ω)) atTop (fun ω ↦ ∫ x, f x ∂η ω)
          (fun _ ↦ P) P₁,
      TendstoInDistribution (fun n ω ↦ ⨆ j, ξ n j ω) atTop
          (fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}}) (fun _ ↦ P) P₁ ∧
        TendstoInDistribution (fun n ω ↦ ⨆ j, -ξ n j ω) atTop
          (fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}}) (fun _ ↦ P) P₁].TFAE := by
  exact Internal.InfinitelyDivisible.sums_and_extremes_tfae hnull hν hη

end Real

/-- [kallenberg2021], Proposition 7.16: an infinitely divisible law with characteristics `(a, b, ν)`
has no atoms iff `a ≠ 0` or `ν` has infinite mass. -/
theorem _root_.ProbabilityTheory.HasCharacteristics.forall_singleton_eq_zero_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : LevyTriple d} (h : HasCharacteristics μ T) :
    (∀ x, μ {x} = 0) ↔ T.cov ≠ 0 ∨ T.levy Set.univ = ∞ := by
  exact Internal.InfinitelyDivisible.HasCharacteristics.forall_singleton_eq_zero_iff h

end Kallenberg
