/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.ParticleSystems.CountConverse
public import Kallenberg.Internal.ParticleSystems.EscapingMass
public import Kallenberg.Internal.ParticleSystems.JumpCoupling
public import Kallenberg.Internal.ParticleSystems.LocalMeans
public import Kallenberg.Internal.ParticleSystems.NullProducts
public import Kallenberg.Internal.ParticleSystems.ProductCoupling
public import Kallenberg.Internal.ParticleSystems.RowVariation
public import Kallenberg.Internal.ParticleSystems.SemiringLimits
public import Kallenberg.Internal.ParticleSystems.SingleHits

/-! # Superpositions of null arrays of point processes

[kallenberg2021], 30.1 to 30.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### 30.1 and 30.2: vague Poisson convergence and compound Poisson approximation -/

section VaguePoisson

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S}

/-- [kallenberg2021], Theorem 30.1 (Grigelionis): let `(ξ_{nj})` be a null array of point processes,
`ζ` a Poisson process with intensity `lam`, and `C` a dissecting semiring of bounded sets `J` with
`lam ∂J = 0`. Then `∑_j ξ_{nj} → ζ` in distribution for the vague topology iff
`∑_j P {ξ_{nj} J = 1} → lam J` for all `J` in `C`, and `∑_j P {ξ_{nj} B > 1} → 0` for all bounded
measurable sets `B`. The word "dissecting" has its topological sense, as in Chapter 23. The row sums
are assumed almost surely finite on bounded sets, so that they are random measures; for finite rows
this holds, and for infinite rows it does not follow from the other hypotheses, see
`exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum`. -/
theorem tendstoInLawVague_sum_iff_of_isPoissonProcess (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {lam : Measure S}
    [lam.IsBoundedlyFinite] {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)} (hC : IsSetSemiring C)
    (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0) :
    TendstoInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop ζ (fun _ ↦ P) P' ↔
      (∀ J ∈ C, Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J))) ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B → Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawVague_sum_iff_of_isPoissonProcess hnull hξ hfin hζ hC hdis hClam

/-- [kallenberg2021], Theorems 30.1 to 30.3: the row sums of a null array of point processes need
not be finite on bounded sets. On the line, let `ξ_{nj} = δ_n` for every `j ∈ ℕ`. On each bounded
set all the terms of row `n` vanish for large `n`, so the numerical conditions of Theorems 30.1 and
30.3 hold for intensity `0`. Yet each row sum has infinite mass at `n`, and hence fails to be a
random measure. -/
theorem exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → ℕ → Ω → Measure ℝ),
      IsProbabilityMeasure P ∧ IsNullRandomMeasureArray (ι := fun _ ↦ ℕ) ξ P ∧ (∀ n j, IsPointProcess (ξ n j) P) ∧
        (∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B → ∀ᶠ n in atTop, ∀ j ω, ξ n j ω B = 0) ∧
          ∀ n, ∀ᵐ ω ∂P, ¬ (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite := by
  exact Kallenberg.Internal.ParticleSystems.exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum

/-- [kallenberg2021], Lemma 30.2: let `(ξ_{nj})` be a null array of random measures and `(ζ_{nj})`
an array of associated compound Poisson processes, independent in `j` for each `n`. Then the row
sums `∑_j ξ_{nj}` and `∑_j ζ_{nj}` are equivalent for the vague convergence in distribution: along
every subsequence, one converges iff the other does, with the same limit. The sums `∑_j ξ_{nj}` are
assumed almost surely finite on bounded sets; the sums `∑_j ζ_{nj}` are then so, see
`isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum`. -/
theorem subseqEquivInLawVague_sum_of_isCompoundPoissonRandomMeasure (hnull : IsNullRandomMeasureArray ξ P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {ζ : (n : ℕ) → ι n → Ω' → Measure S}
    (hζ : ∀ n j, IsCompoundPoissonRandomMeasure (ζ n j) (P.map (ξ n j)) P') (hind : ∀ n, iIndepFun (ζ n) P') :
    SubseqEquivInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) (fun n ω ↦ Measure.sum fun j ↦ ζ n j ω) (fun _ ↦ P)
      (fun _ ↦ P') := by
  exact Kallenberg.Internal.ParticleSystems.subseqEquivInLawVague_sum_of_isCompoundPoissonRandomMeasure hnull hfin hζ hind

end VaguePoisson

/-! ### 30.3 and 30.4: Poisson convergence in total variation -/

section StrongPoisson

variable {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S}

/-- [kallenberg2021], Theorem 30.3 (Matthes et al.): let `(ξ_{nj})` be a null array of point
processes and `η` a Poisson process with intensity `lam`. If the measures `∑_j E ξ_{nj}` converge to
`lam` in total variation on every bounded measurable set `B`, and if
`∑_j E (ξ_{nj} B; ξ_{nj} B > 1) → 0`, then for every such `B` the law of the restriction of
`∑_j ξ_{nj}` to `B` converges in total variation to that of `η`. The space has no topology and need
not be a Borel space. That `lam` is finite on bounded measurable sets follows from the first
condition. The row sums are not assumed finite on bounded sets: for each `B` this holds for large
`n`. -/
theorem tendstoInLawLocalTotalVariation_sum_of_isPoissonProcess (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {lam : Measure S} {η : Ω' → Measure S} (hη : IsPoissonProcess η lam P')
    (hmean : Measure.TendstoLocallyInTotalVariation (fun n ↦ Measure.sum fun j ↦ P.bind (ξ n j)) atTop lam)
    (hmult : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ ∑' j, ∫⁻ ω in {ω | 1 < ξ n j ω B}, ξ n j ω B ∂P) atTop (𝓝 0)) :
    TendstoInLawLocalTotalVariation (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop η (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.tendstoInLawLocalTotalVariation_sum_of_isPoissonProcess hnull hξ hη hmean hmult

/-- [kallenberg2021], Lemma 30.4: here the space `S` is itself bounded, the point processes `ξ_{nj}`
form a null array on `S`, and each `η_n` is a Poisson process with intensity
`lam_n = ∑_j E (ξ_{nj}; ξ_{nj} S = 1)`. Suppose that `∑_j P {ξ_{nj} S > 1} → 0` and
`limsup_n lam_n S < ∞`. Then the laws of `∑_j ξ_{nj}` and `η_n` become close: their distance in
total variation tends to `0`. Each `η_n` may have its own probability space. -/
theorem equivInLawTotalVariation_sum_of_isPoissonProcess [BoundedSpace S] (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) {lam : ℕ → Measure S}
    (hlam : ∀ n, lam n = Measure.sum fun j ↦ (P.restrict {ω | ξ n j ω Set.univ = 1}).bind (ξ n j)) {Ω' : ℕ → Type*}
    {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {η : ∀ n, Ω' n → Measure S}
    (hη : ∀ n, IsPoissonProcess (η n) (lam n) (P' n)) (hmult : Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω Set.univ}) atTop (𝓝 0))
    (hbdd : limsup (fun n ↦ lam n Set.univ) atTop < ∞) :
    EquivInLawTotalVariation (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) η atTop (fun _ ↦ P) P' := by
  exact Kallenberg.Internal.ParticleSystems.equivInLawTotalVariation_sum_of_isPoissonProcess hnull hξ hlam hη hmult hbdd

end StrongPoisson

end Kallenberg
