/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ContinuitySetTransfer
public import Kallenberg.Internal.VagueConvergence.IntegralConvergence
public import Kallenberg.Internal.VagueConvergence.VagueLimitExistence
public import Kallenberg.Internal.VagueConvergence.LaplaceSemiringCriterion
public import Kallenberg.Internal.VagueConvergence.WeakConvergenceTransfer

/-! # Convergence of random measures

[kallenberg2021], 23.16 to 23.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### 23.16 to 23.20: convergence of random measures -/

section Convergence

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*}
  {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- [kallenberg2021], Theorem 23.16: let `ζ, ξ_1, ξ_2, …` be random measures on a separable,
complete metric space, and `C` a dissecting semiring of bounded measurable sets `I` with `ζ ∂I = 0`
almost surely. The convergence `ξ_n → ζ` in distribution, for the vague topology, is equivalent to
`ξ_n f → ζ f` in distribution for all `f` in `Ĉ_S`, and to the same for all simple functions `f ≥ 0`
over `C`. It is also equivalent to `E e^{-ξ_n f} → E e^{-ζ f}` for all `f ≤ 1` in `Ĉ_S`, and to the
same for all simple functions `0 ≤ f ≤ 1` over `C`. The word "dissecting" has its topological sense.
-/
theorem tendstoInLawVague_tfae [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) (hCζ : C ⊆ boundedContinuitySets ζ P') :
    List.TFAE [
      TendstoInLawVague ξ atTop ζ P P',
      ∀ f : S → ℝ≥0, IsVagueTestFunction f →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P',
      ∀ f : S → ℝ≥0, IsSimpleOver C f →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P',
      ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ 1) →
        Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P')),
      ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
        Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P'))] := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_tfae hξ hζ hC hdis hCζ

/-- [kallenberg2021], Lemma 23.17: if `ξ_n → ζ` in distribution for the vague topology, then
`ξ_n f → ζ f` in distribution for every bounded measurable function `f ≥ 0` with bounded support
whose set of discontinuities is almost surely `ζ`-null. It is needed that `f` is bounded, see
`exists_tendstoInLawVague_not_tendstoInDistribution_lintegral`. -/
theorem tendstoInDistribution_lintegral_of_tendstoInLawVague (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague ξ atTop ζ P P') {f : S → ℝ≥0} (hf : Measurable f) (hfb : ∃ C : ℝ≥0, ∀ s, f s ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) (hfd : ∀ᵐ ω ∂P', ζ ω {s | ¬ ContinuousAt f s} = 0) :
    TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInDistribution_lintegral_of_tendstoInLawVague hξ hζ h hf hfb hfs hfd

/-- [kallenberg2021], Lemma 23.17: the statement does not hold for all measurable functions `f ≥ 0`
with bounded support. On the line, take `f x = 1/x` for `0 < x ≤ 1` and `f x = 0` elsewhere, and the
non-random measures `ξ_n = (n + 1)⁻¹ δ_{1/(n + 1)²}`. They converge to `0`, but `ξ_n f = n + 1`. -/
theorem exists_tendstoInLawVague_not_tendstoInDistribution_lintegral :
    ∃ (μ : ℕ → Measure ℝ) (f : ℝ → ℝ≥0), (∀ n, IsRandomMeasure (fun _ : Unit ↦ μ n) (Measure.dirac ())) ∧ Measurable f ∧
      Bornology.IsBounded (Function.support f) ∧ (0 : Measure ℝ) {s | ¬ ContinuousAt f s} = 0 ∧
        TendstoInLawVague (fun n (_ : Unit) ↦ μ n) atTop (fun _ : Unit ↦ (0 : Measure ℝ)) (fun _ ↦ Measure.dirac ())
          (Measure.dirac ()) ∧
        ¬ TendstoInDistribution (fun n (_ : Unit) ↦ ∫⁻ s, f s ∂μ n) atTop (fun _ : Unit ↦ ∫⁻ s, f s ∂(0 : Measure ℝ))
          (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  exact Kallenberg.Internal.VagueConvergence.exists_tendstoInLawVague_not_tendstoInDistribution_lintegral

omit [SecondCountableTopology S] in
/-- [kallenberg2021], Lemma 23.18 (i): let `ξ_n → η` in distribution for the vague topology, let `𝒰`
be a dissecting ring and `r > 0`. If `liminf E e^{-r ξ_n U} ≥ E e^{-r ζ U}` for all `U` in `𝒰`, then
every bounded measurable set with `ζ ∂B = 0` almost surely satisfies `η ∂B = 0` almost surely.
Nothing is assumed on the sets `∂U`. The word "dissecting" has its topological sense. -/
theorem boundedContinuitySets_subset_of_le_liminf_expNeg {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {η : Ω'' → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hη : IsRandomMeasure η P'') (h : TendstoInLawVague ξ atTop η P P'') {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (hdis : IsTopologicallyDissecting 𝒰) {r : ℝ≥0} (hr : 0 < r)
    (hle : ∀ U ∈ 𝒰, ∫ ω, ENNReal.expNeg (r * ζ ω U) ∂P' ≤ liminf (fun n ↦ ∫ ω, ENNReal.expNeg (r * ξ n ω U) ∂P n) atTop) :
    boundedContinuitySets ζ P' ⊆ boundedContinuitySets η P'' := by
  exact Kallenberg.Internal.VagueConvergence.boundedContinuitySets_subset_of_le_liminf_expNeg hξ hζ hη h h𝒰 hdis hr hle

omit [SecondCountableTopology S] in
/-- [kallenberg2021], Lemma 23.18 (ii): for point processes, the hypothesis of the first part may be
replaced by `liminf P {ξ_n U = 0} ≥ P {ζ U = 0}` for all `U` in the dissecting ring `𝒰`. -/
theorem boundedContinuitySets_subset_of_le_liminf_measure_eq_zero {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {η : Ω'' → Measure S} (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hη : IsRandomMeasure η P'') (h : TendstoInLawVague ξ atTop η P P'') {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (hdis : IsTopologicallyDissecting 𝒰)
    (hle : ∀ U ∈ 𝒰, P' {ω | ζ ω U = 0} ≤ liminf (fun n ↦ P n {ω | ξ n ω U = 0}) atTop) :
    boundedContinuitySets ζ P' ⊆ boundedContinuitySets η P'' := by
  exact Kallenberg.Internal.VagueConvergence.boundedContinuitySets_subset_of_le_liminf_measure_eq_zero hξ hζ hη h h𝒰 hdis hle

/-- [kallenberg2021], Corollary 23.19: on a locally compact, second countable Hausdorff space, let
`ξ_n f → α_f` in distribution for every continuous `f ≥ 0` with compact support, where the `α_f` are
finite random variables, each on its own probability space. Then there is a random measure `ζ` with
`ξ_n → ζ` in distribution for the vague topology, and `ζ f` has the law of `α_f` for every such `f`.
The bounded sets are the relatively compact ones, so that the functions of `Ĉ_S` are those with
compact support. -/
theorem exists_tendstoInLawVague_of_tendstoInDistribution_lintegral {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {ξ : ∀ n, Ω n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) {Ωα : {f : S → ℝ≥0 // IsVagueTestFunction f} → Type*}
    {mα : ∀ f, MeasurableSpace (Ωα f)} {Pα : ∀ f, Measure (Ωα f)} [∀ f, IsProbabilityMeasure (Pα f)] {α : ∀ f, Ωα f → ℝ≥0}
    (hα : ∀ f, Measurable (α f))
    (h : ∀ f, TendstoInDistribution (fun n ω ↦ ∫⁻ s, f.1 s ∂ξ n ω) atTop (fun ω ↦ (α f ω : ℝ≥0∞)) P (Pα f)) :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsRandomMeasure ζ P₀ ∧ TendstoInLawVague ξ atTop ζ P P₀ ∧
        ∀ f, IdentDistrib (fun ω ↦ ∫⁻ s, f.1 s ∂ζ ω) (fun ω ↦ (α f ω : ℝ≥0∞)) P₀ (Pα f) := by
  exact Kallenberg.Internal.VagueConvergence.exists_tendstoInLawVague_of_tendstoInDistribution_lintegral hb hξ hα h

/-- [kallenberg2021], Theorem 23.20: let `ζ, ξ_1, ξ_2, …` be almost surely bounded random measures
with `ξ_n → ζ` in distribution for the vague topology. Then the convergence holds for the weak
topology iff the total masses converge in distribution, and iff `inf_B limsup_n E (ξ_n Bᶜ ∧ 1) = 0`,
where `B` runs through the bounded measurable sets. -/
theorem tendstoInLawWeak_tfae [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hξb : ∀ n, ∀ᵐ ω ∂P n, IsFiniteMeasure (ξ n ω)) (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω))
    (h : TendstoInLawVague ξ atTop ζ P P') :
    List.TFAE [
      TendstoInLawWeak ξ atTop ζ P P',
      TendstoInDistribution (fun n ω ↦ ξ n ω Set.univ) atTop (fun ω ↦ ζ ω Set.univ) P P',
      ⨅ (B : Set S) (_ : MeasurableSet B) (_ : Bornology.IsBounded B),
        limsup (fun n ↦ ∫⁻ ω, min (ξ n ω Bᶜ) 1 ∂P n) atTop = 0] := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawWeak_tfae hξ hζ hξb hζb h

end Convergence

end Kallenberg

