/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.ConditionalIntensityChecks
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Kallenberg.Internal.PalmMeasures.OrderedPointsVoronoiAtoms
public import Kallenberg.Internal.PalmMeasures.DissectionPartitions

/-! # Campbell and Palm measures

[kallenberg2021], Chapter 1, 31.1 to 31.3, 31.5, 31.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksPalm

/-- The space `𝓜_S` of the measures that are finite on bounded sets is a standard Borel space when
`S` is one. So Palm kernels and conditional distributions with values in `𝓜_S` exist. -/
theorem standardBorelSpace_boundedlyFiniteMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    StandardBorelSpace (BoundedlyFiniteMeasure S) := by
  exact Kallenberg.Internal.PalmMeasures.standardBorelSpace_boundedlyFiniteMeasure

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
  {ξ : Ω → Measure S} {η : Ω → T}

/-- Check of `campbellMeasure`, [kallenberg2021], before Theorem 31.1:
`C_{ξ,η} f = E ∫ ξ(ds) f(s, η)`. -/
theorem lintegral_campbellMeasure (hξ : IsRandomMeasure ξ P) (hη : Measurable η) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(campbellMeasure ξ η P) = ∫⁻ ω, ∫⁻ s, f (s, η ω) ∂(ξ ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_campbellMeasure hξ hη hf

/-- [kallenberg2021], after Theorem 31.1: the Campbell measure of `ξ` and of the pair `(ξ, η)` is
always σ-finite, when `P` is a finite measure. -/
theorem sigmaFinite_campbellMeasure_pair [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    SigmaFinite (campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P) := by
  exact Kallenberg.Internal.PalmMeasures.sigmaFinite_campbellMeasure_pair hξ hη

omit [Bornology S] [LocalizedSpace S] in
/-- Check of `IsPalmKernel`, [kallenberg2021], after Theorem 31.1: for `ξ = δ_τ`, with the
supporting measure `𝓛(τ)`, the probability kernels that are Palm kernels of `η` are the conditional
distributions of `η` given `τ`. -/
theorem isPalmKernel_dirac_iff_hasCondDistrib [IsProbabilityMeasure P] {τ : Ω → S} (hτ : Measurable τ) (hη : Measurable η) (κ : Kernel S T)
    [IsMarkovKernel κ] :
    IsPalmKernel κ (P.map τ) (fun ω ↦ Measure.dirac (τ ω)) η P ↔ HasCondDistrib η τ κ P := by
  exact Kallenberg.Internal.PalmMeasures.isPalmKernel_dirac_iff_hasCondDistrib hτ hη κ

/-- Check of `IsConditionalIntensity`, [kallenberg2021], before Theorem 31.13: for each measurable
`B`, almost surely `ρ_η B = E(ξ B | η)`. -/
theorem ae_condIntensity_apply_eq_condLExp [IsProbabilityMeasure P] {ρ : Kernel T S} (hρ : IsConditionalIntensity ρ ξ η P)
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) {B : Set S} (hB : MeasurableSet B) :
    (fun ω ↦ ρ (η ω) B) =ᵐ[P] P⁻[fun ω ↦ ξ ω B | MeasurableSpace.comap η inferInstance] := by
  exact Kallenberg.Internal.PalmMeasures.ae_condIntensity_apply_eq_condLExp hρ hξ hη hB

/-- Check of `IsConditionalIntensity`: on a localized Borel space `S` a conditional intensity
exists. -/
theorem exists_isConditionalIntensity [IsProbabilityMeasure P] [StandardBorelSpace S] (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    ∃ ρ : Kernel T S, IsConditionalIntensity ρ ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.exists_isConditionalIntensity hξ hη

end ChecksPalm

section ChecksStationary

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- Check of `palmMeasure`, [kallenberg2021], proof of Theorem 31.3 (i): the refined Campbell
formula for a stationary pair `ζ = (ξ, η)`: `E^ξ ∫ h(θ_x ζ, x) dx = E ∫ h(ζ, x) ξ(dx)`. -/
theorem lintegral_palmMeasure_vaddPair [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {h : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P) = ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_palmMeasure_vaddPair hξ hη hst hh

/-- Check of `palmMeasureOn`, [kallenberg2021], Theorem 31.2 (ii): for a stationary pair the unit
cube can be replaced by any measurable set, up to the factor `λ^d B`. -/
theorem palmMeasureOn_eq_smul_palmMeasure [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    palmMeasureOn B ξ η P = volume B • palmMeasure ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.palmMeasureOn_eq_smul_palmMeasure hξ hη hst hB

/-- Check of `palmMeasure`, [kallenberg2021], before Theorem 31.2: for a stationary pair, the
measure at `0` of an invariant Palm kernel of `η`, for the supporting measure `λ^d`, is the image of
the joint Palm measure under `(μ, t) ↦ t`. -/
theorem palmKernel_apply_zero_eq_map_palmMeasure [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) [StandardBorelSpace T] {κ : Kernel (EuclideanSpace ℝ (Fin d)) T}
    (hκ : IsPalmKernel κ volume ξ η P) (hinv : ∀ r s, κ (r + s) = (κ s).map (r +ᵥ ·)) :
    κ 0 = (palmMeasure ξ η P).map Prod.snd := by
  exact Kallenberg.Internal.PalmMeasures.palmKernel_apply_zero_eq_map_palmMeasure hξ hη hst hκ hinv

/-- Check of `palmDistribution`, [kallenberg2021], before Theorem 31.5: it is a probability measure
when the intensity of the unit cube is finite and not `0`. -/
theorem isProbabilityMeasure_palmDistribution (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (h0 : P.bind ξ (euclideanCube 1) ≠ 0) (hfin : P.bind ξ (euclideanCube 1) ≠ ∞) : IsProbabilityMeasure (palmDistribution ξ η P) := by
  exact Kallenberg.Internal.PalmMeasures.isProbabilityMeasure_palmDistribution hξ hη h0 hfin

omit [MeasurableSpace T] in
/-- Check of `IsStationaryRandomClosedSet` and `IsTranslationStationary`: the set of the atoms of a
stationary random measure on `ℤ` is a stationary random closed set. -/
theorem isStationaryRandomClosedSet_atoms_int {ζ : Ω → Measure ℤ} (hζ : Measurable ζ) (hst : IsTranslationStationary ζ P) :
    IsStationaryRandomClosedSet (fun ω ↦ {n : ℤ | 0 < ζ ω {n}}) P := by
  exact Kallenberg.Internal.PalmMeasures.isStationaryRandomClosedSet_atoms_int hζ hst

/-- Check of `voronoiCell`: if `0` is the only point, its cell is the whole space. -/
theorem voronoiCell_dirac_zero : voronoiCell (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) = Set.univ := by
  exact Kallenberg.Internal.PalmMeasures.voronoiCell_dirac_zero

/-- Check of `orderedPoint`, [kallenberg2021], before Theorem 31.3: for points
`… < a (-1) < a 0 ≤ 0 < a 1 < …`, it gives back the enumeration `a`. -/
theorem orderedPoint_sum_dirac {a : ℤ → ℝ} (ha : StrictMono a) (h0 : a 0 ≤ 0) (h1 : 0 < a 1) (n : ℤ) :
    orderedPoint (Measure.sum fun k ↦ Measure.dirac (a k)) n = a n := by
  exact Kallenberg.Internal.PalmMeasures.orderedPoint_sum_dirac ha h0 h1 n

/-- Check of `IsDissectionSystem`, [kallenberg2021], Chapter 1: a localized Borel space has a
dissection system. -/
theorem exists_isDissectionSystem {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    ∃ I : ℕ → ℕ → Set S, IsDissectionSystem I := by
  exact Kallenberg.Internal.PalmMeasures.exists_isDissectionSystem

end ChecksStationary

end Kallenberg

