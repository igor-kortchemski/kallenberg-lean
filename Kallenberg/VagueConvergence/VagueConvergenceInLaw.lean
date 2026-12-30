/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.DissectingRingCounterexample
public import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.RenewalVagueComparison

/-! # Checks of convergence in law for random measures

[kallenberg2021], Chapter 23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksConvergence

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}

/-- Check of `TendstoInLaw`: where the open sets are measurable, it is Mathlib's convergence in
distribution. By `borelSpace_boundedlyFiniteMeasure` this applies to `𝓜_S`. -/
theorem tendstoInLaw_iff_tendstoInDistribution {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInLaw X l Z P P' ↔ TendstoInDistribution X l Z P P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hX hZ

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- Check of `IsVaguelyTight`: it is the condition of the book, `inf_K sup_i P {ξ_i ∉ K} = 0`, where
`K` runs through the vaguely compact subsets of `𝓜_S`. -/
theorem isVaguelyTight_iff {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {ξ : ∀ i, Ω i → Measure S} (hξ : ∀ i, IsRandomMeasure (ξ i) (P i)) :
    IsVaguelyTight ξ P ↔
      ⨅ (K : Set (BoundedlyFiniteMeasure S)) (_ : IsCompact K), ⨆ i, P i {ω | (ξ i ω).boundedlyFiniteVersion ∉ K} = 0 := by
  exact Kallenberg.Internal.VagueConvergence.isVaguelyTight_iff hξ

omit [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure P'] in
/-- Check of `TendstoInLawWeak`: for almost surely bounded random measures, it implies the
convergence for the vague topology. It is meant for random measures. Their measurability is not
used: for maps that are not measurable, both convergences only hold as formal statements, where the
integral of a non-measurable function is `0`. -/
theorem tendstoInLawVague_of_tendstoInLawWeak {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {ξ : ∀ i, Ω i → Measure S} {ζ : Ω' → Measure S}
    (hξb : ∀ i, ∀ᵐ ω ∂P i, IsFiniteMeasure (ξ i ω)) (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω))
    (h : TendstoInLawWeak ξ l ζ P P') : TendstoInLawVague ξ l ζ P P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_tendstoInLawWeak hξb hζb h

/-- Check of `TendstoInMeasureLocalTotalVariation`: for non-random measures, it is
`Measure.TendstoLocallyInTotalVariation`. -/
theorem tendstoInMeasureLocalTotalVariation_const_iff {S : Type*} [MeasurableSpace S] [Bornology S] {μ : ι → Measure S} {ν : Measure S} :
    TendstoInMeasureLocalTotalVariation (fun i (_ : Ω') ↦ μ i) l (fun _ ↦ ν) P' ↔ Measure.TendstoLocallyInTotalVariation μ l ν := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInMeasureLocalTotalVariation_const_iff

end ChecksConvergence

section ChecksSequences

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Comparison with `TendstoVaguelyInDistribution`, which was introduced for renewal theory: on a
locally compact space, where the bounded sets are the relatively compact ones, and for random
measures on one probability space, the two notions agree along every countably generated filter
(sequences, and `t → ∞` in `ℝ` as in Theorem 12.21). The old one asks for the convergence in
distribution of `ξ_i f` for each continuous `f ≥ 0` with compact support. -/
theorem tendstoInLawVague_iff_tendstoVaguelyInDistribution {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ξ : ι → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ i, IsRandomMeasure (ξ i) P₀) (hζ : IsRandomMeasure ζ P') :
    TendstoInLawVague ξ l ζ (fun _ ↦ P₀) P' ↔ TendstoVaguelyInDistribution ξ l ζ P₀ P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVague_iff_tendstoVaguelyInDistribution hb hξ hζ

/-- Check of `TendstoInLawVaguePair`: the joint convergence `(ξ_n, η_n) → (ζ, θ)` holds iff
`ξ_n f + η_n g → ζ f + θ g` in distribution for all `f` and `g` in `Ĉ_S` and `Ĉ_T`. -/
theorem tendstoInLawVaguePair_iff {S T : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] [MetricSpace T] [CompleteSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} {ζ : Ω' → Measure S} {θ : Ω' → Measure T}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hθ : IsRandomMeasure θ P') :
    TendstoInLawVaguePair ξ η atTop ζ θ P P' ↔
      ∀ (f : S → ℝ≥0) (g : T → ℝ≥0), IsVagueTestFunction f → IsVagueTestFunction g →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω + ∫⁻ t, g t ∂η n ω) atTop
          (fun ω ↦ ∫⁻ s, f s ∂ζ ω + ∫⁻ t, g t ∂θ ω) P P' := by
  exact Kallenberg.Internal.VagueConvergence.tendstoInLawVaguePair_iff hξ hη hζ hθ

/-- The measurable notion of a dissecting ring, used in Chapter 15, is too weak for 23.16 and 23.25.
On the line, let `𝒰` be the ring of the bounded Borel sets `U` with `1 ∉ ∂U` that contain `1` iff
they contain `1/n` for all large `n`, and do not contain `1` iff they contain `1/n` for no large
`n`. It generates the Borel sets and covers every bounded set, and `δ_{1/n} U → δ_1 U` for all `U`
in `𝒰`, but `δ_{1/n}` converges to `δ_0`, not to `δ_1`. -/
theorem exists_isDissectingRing_not_tendstoInLawVague :
    ∃ 𝒰 : Set (Set ℝ), IsDissectingRing 𝒰 ∧
      𝒰 ⊆ boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (1 : ℝ)) (Measure.dirac ()) ∧
        (∀ U ∈ 𝒰, Tendsto (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1)) U) atTop (𝓝 (Measure.dirac (1 : ℝ) U))) ∧
          ¬ TendstoInLawVague (fun (n : ℕ) (_ : Unit) ↦ Measure.dirac (1 / ((n : ℝ) + 1))) atTop
            (fun _ : Unit ↦ Measure.dirac (1 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  exact Kallenberg.Internal.VagueConvergence.exists_isDissectingRing_not_tendstoInLawVague

end ChecksSequences

end Kallenberg

