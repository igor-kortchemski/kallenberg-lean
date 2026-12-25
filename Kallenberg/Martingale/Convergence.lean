/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.Internal.Martingale.Crossings
public import Kallenberg.Internal.Martingale.Closure
public import Kallenberg.Internal.Martingale.Kernels

/-! # Crossings and martingale convergence

[kallenberg2021], 9.18 to 9.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 9.18 to 9.21 -/

section Countable

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 9.18, the upcrossing inequality of Doob and Snell. The number of
crossings is a random variable, measurable at time `t`; its expectation may be computed in
`[0, ∞]`. -/
theorem lintegral_upcrossingsUpTo_le [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {a b : ℝ} (hab : a < b) (t : ι) :
    Measurable[𝓕 t] (fun ω ↦ upcrossingsUpTo a b (fun s ↦ X s ω) t) ∧
      ∫⁻ ω, (upcrossingsUpTo a b (fun s ↦ X s ω) t : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal ((∫ ω, (X t ω - a)⁺ ∂P) / (b - a)) := by
  exact Kallenberg.Internal.Martingale.lintegral_upcrossingsUpTo_le hX hab t

/-- [kallenberg2021], Theorem 9.19: an `L¹`-bounded sub-martingale indexed by a countable set has,
off a single null set, a finite limit along every monotone and every antitone sequence of indices.
-/
theorem ae_forall_monotone_or_antitone_exists_tendsto [LinearOrder ι] [Countable ι]
    {𝓕 : Filtration ι m} {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hbdd : (⨆ t, eLpNorm (X t) 1 P) < ∞) :
    ∀ᵐ ω ∂P, ∀ s : ℕ → ι, Monotone s ∨ Antitone s →
      ∃ l : ℝ, Tendsto (fun n ↦ X (s n) ω) atTop (𝓝 l) := by
  exact Kallenberg.Internal.Martingale.ae_forall_monotone_or_antitone_exists_tendsto hX hbdd

/-- [kallenberg2021], Proposition 9.20: for a martingale in discrete time whose increments are
bounded above by a constant, convergence to a finite limit and boundedness from above are almost
surely the same event. -/
theorem ae_exists_tendsto_iff_bddAbove {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {c : ℝ} (hc : ∀ n, ∀ᵐ ω ∂P, M (n + 1) ω - M n ω ≤ c) :
    ∀ᵐ ω ∂P, (∃ l : ℝ, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) ↔
      BddAbove (Set.range fun n ↦ M n ω) := by
  exact Kallenberg.Internal.Martingale.ae_exists_tendsto_iff_bddAbove hM hc

/-- [kallenberg2021], Corollary 9.21, Lévy's extension of the Borel–Cantelli lemma: almost surely,
infinitely many of the events occur iff the series of the conditional probabilities
`P(A (k + 1) | 𝓕 k)` diverges. The conclusion is that of Mathlib's
`MeasureTheory.ae_mem_limsup_atTop_iff`; nothing is asked of `A 0`. -/
theorem ae_mem_limsup_iff_tendsto_sum_condExp {𝓕 : Filtration ℕ m} {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[𝓕 (n + 1)] (A (n + 1))) :
    ∀ᵐ ω ∂P, ω ∈ limsup A atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        (P[(A (k + 1)).indicator (1 : Ω → ℝ) | 𝓕 k]) ω) atTop atTop := by
  exact Kallenberg.Internal.Martingale.ae_mem_limsup_iff_tendsto_sum_condExp hA

end Countable

/-! ### 9.22 and 9.23 -/

section Closure

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι]

/-- [kallenberg2021], before Theorem 9.22: a martingale extends to a martingale on the index set
with an added last element, for some extension of the filtration, iff it is given by the conditional
expectations of an integrable variable. This justifies the form of (ii) in
`martingale_uniformIntegrable_tfae`. -/
theorem exists_martingale_withTop_iff {𝓕 : Filtration ι m} {M : ι → Ω → ℝ} :
    (∃ (𝓖 : Filtration (WithTop ι) m) (N : WithTop ι → Ω → ℝ), (∀ t : ι, 𝓖 t = 𝓕 t) ∧
        (∀ t : ι, N t = M t) ∧ Martingale N 𝓖 P) ↔
      StronglyAdapted 𝓕 M ∧ ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  exact Kallenberg.Internal.Martingale.exists_martingale_withTop_iff

/-- [kallenberg2021], Theorem 9.22: for a martingale, uniform integrability, closability by an
integrable variable and convergence in `L¹` at the upper end of the index set are equivalent; and
any limit in `L¹` closes the martingale. The book's index set has no last element; the statement
holds for every linear order. -/
theorem martingale_uniformIntegrable_tfae {𝓕 : Filtration ι m} {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) :
    [UniformIntegrable M 1 P,
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t],
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧
        Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0)].TFAE ∧
      ∀ ξ : Ω → ℝ, Integrable ξ P → Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0) →
        ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  exact Kallenberg.Internal.Martingale.martingale_uniformIntegrable_tfae hM

/-- [kallenberg2021], Corollary 9.23: for `1 < p < ∞`, a martingale converges in `Lᵖ` at the upper
end of the index set iff it is bounded in `Lᵖ`. -/
theorem martingale_exists_tendsto_eLpNorm_iff {𝓕 : Filtration ι m} {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    (∃ ξ : Ω → ℝ, MemLp ξ p P ∧ Tendsto (fun t ↦ eLpNorm (M t - ξ) p P) atTop (𝓝 0)) ↔
      (⨆ t, eLpNorm (M t) p P) < ∞ := by
  exact Kallenberg.Internal.Martingale.martingale_exists_tendsto_eLpNorm_iff hM hp hp'

end Closure

/-! ### 9.24 to 9.27 -/

section Conditioning

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 9.24, at the upper end: the conditional expectations given `𝓕 t`
converge, almost surely and in `L¹`, to the one given the generated σ-field `⨆ t, 𝓕 t`. -/
theorem tendsto_condExp_atTop [LinearOrder ι] [Countable ι] [Nonempty ι] (𝓕 : Filtration ι m)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atTop (𝓝 ((P[ξ | ⨆ t, 𝓕 t]) ω))) ∧
      Tendsto (fun t ↦ eLpNorm (P[ξ | 𝓕 t] - P[ξ | ⨆ t, 𝓕 t]) 1 P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Martingale.tendsto_condExp_atTop 𝓕 hξ

/-- [kallenberg2021], Theorem 9.24, at the lower end: the conditional expectations given `𝓕 t`
converge, almost surely and in `L¹`, to the one given the intersection `⨅ t, 𝓕 t`. -/
theorem tendsto_condExp_atBot [LinearOrder ι] [Countable ι] [Nonempty ι] (𝓕 : Filtration ι m)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atBot (𝓝 ((P[ξ | ⨅ t, 𝓕 t]) ω))) ∧
      Tendsto (fun t ↦ eLpNorm (P[ξ | 𝓕 t] - P[ξ | ⨅ t, 𝓕 t]) 1 P) atBot (𝓝 0) := by
  exact Kallenberg.Internal.Martingale.tendsto_condExp_atBot 𝓕 hξ

/-- [kallenberg2021], Corollary 9.25, Lévy's theorem: the conditional probabilities of an event of
the generated terminal σ-field converge almost surely to its indicator. -/
theorem ae_tendsto_condExp_indicator (𝓕 : Filtration ℕ m) {A : Set Ω}
    (hA : MeasurableSet[⨆ n, 𝓕 n] A) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[A.indicator (1 : Ω → ℝ) | 𝓕 n]) ω) atTop
      (𝓝 (A.indicator (1 : Ω → ℝ) ω)) := by
  exact Kallenberg.Internal.Martingale.ae_tendsto_condExp_indicator 𝓕 hA

/-- [kallenberg2021], Corollary 9.26: the tail σ-field of a sequence of σ-fields that are
conditionally independent given `𝓖` is contained in the completion of `𝓖`. The fields are indexed
from `0`. -/
theorem iInf_iSup_le_completionWithin_of_iCondIndepField {𝓖 : MeasurableSpace Ω}
    {𝓗 : ℕ → MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓗 : ∀ n, 𝓗 n ≤ m)
    (hind : iCondIndepField 𝓖 𝓗 P) :
    (⨅ n, ⨆ k, ⨆ (_ : n ≤ k), 𝓗 k) ≤ P.completionWithin 𝓖 h𝓖 := by
  exact Kallenberg.Internal.Martingale.iInf_iSup_le_completionWithin_of_iCondIndepField h𝓖 h𝓗 hind

/-- [kallenberg2021], Theorem 9.27: a probability kernel from any measurable space `S` to a product
`T × U` of standard Borel spaces has a disintegration by one probability kernel from `S × T` to `U`.
For every `s` and every measurable `B`, the function `t ↦ ν (s, t) B` is a density of
`μ s (· ×ˢ B)` with respect to the first marginal of `μ s`. -/
theorem exists_kernel_densities {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] (μ : Kernel S (T × U))
    [IsMarkovKernel μ] :
    ∃ ν : Kernel (S × T) U, IsMarkovKernel ν ∧ Kernel.fst μ ⊗ₖ ν = μ ∧
      (∀ s, ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
        μ s (A ×ˢ B) = ∫⁻ t in A, ν (s, t) B ∂(μ s).fst) ∧
      ∀ s, ∀ B, MeasurableSet B →
        (fun t ↦ ν (s, t) B) =ᵐ[(μ s).fst]
          ((μ s).restrict (Set.univ ×ˢ B)).fst.rnDeriv (μ s).fst := by
  exact Kallenberg.Internal.Martingale.exists_kernel_densities μ

end Conditioning

end Kallenberg

