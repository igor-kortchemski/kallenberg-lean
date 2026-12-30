/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess

/-! # Marked and extended Poisson processes

[kallenberg2021], 15.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [MeasurableSpace T]

/-- Check of `IsDissectingRing`: it is a ring of bounded measurable sets that generates the σ-field,
and every bounded measurable set is contained in one set of the ring. -/
theorem isDissectingRing_iff [Bornology S] {C : Set (Set S)} :
    IsDissectingRing C ↔ IsSetRing C ∧ (∀ U ∈ C, MeasurableSet U ∧ Bornology.IsBounded U) ∧
      MeasurableSpace.generateFrom C = ‹MeasurableSpace S› ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ C, B ⊆ U := by
  exact Kallenberg.Internal.PointProcesses.isDissectingRing_iff

/-- Check of `IsDissectingRing`: the bounded measurable sets form a dissecting ring, and so do the
finite unions of the sets of a dissecting semiring. -/
theorem isDissectingRing_isBounded_and_supClosure [Bornology S] [LocalizedSpace S] :
    IsDissectingRing {U : Set S | MeasurableSet U ∧ Bornology.IsBounded U} ∧
      ∀ C : Set (Set S), IsDissectingSemiring C → IsDissectingRing (supClosure C) := by
  exact Kallenberg.Internal.PointProcesses.isDissectingRing_isBounded_and_supClosure

/-- Check of `Measure.simpleVersion`: for a point measure, `μ*` is the counting measure on the atoms
of `μ`. It is simple, and it is `μ` if `μ` is simple. -/
theorem simpleVersion_spec [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsPointMeasure) :
    μ.simpleVersion = Measure.count.restrict μ.atoms ∧ μ.simpleVersion.IsSimplePointMeasure ∧
      (∀ s, μ.simpleVersion {s} = if μ {s} = 0 then 0 else 1) ∧ (μ.IsSimplePointMeasure → μ.simpleVersion = μ) := by
  exact Kallenberg.Internal.PointProcesses.simpleVersion_spec hμ

/-- Check of `Measure.simpleVersion`: the map `μ ↦ μ*` is measurable, and it sends a point process
to a point process. -/
theorem isPointProcess_simpleVersion [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (Measure.simpleVersion : Measure S → Measure S) ∧
      ∀ ξ : Ω → Measure S, IsPointProcess ξ P → IsPointProcess (fun ω ↦ (ξ ω).simpleVersion) P := by
  exact Kallenberg.Internal.PointProcesses.isPointProcess_simpleVersion

/-- Check of `Measure.marksOver`: its value on `C` is `μ (B × C)`. -/
theorem marksOver_apply (μ : Measure (S × T)) {B : Set S} (hB : MeasurableSet B) {C : Set T} (hC : MeasurableSet C) :
    μ.marksOver B C = μ (B ×ˢ C) := by
  exact Kallenberg.Internal.PointProcesses.marksOver_apply μ hB hC

/-- Check of `Measure.fixedSites`: these are the atoms of the projection of `μ` on `S`. -/
theorem fixedSites_eq_atoms_fst [MeasurableSingletonClass S] (μ : Measure (S × T)) : μ.fixedSites = μ.fst.atoms := by
  exact Kallenberg.Internal.PointProcesses.fixedSites_eq_atoms_fst μ

/-- Check of `JumpSize`: a set of sizes is bounded iff it keeps away from `0`. -/
theorem _root_.MeasureTheory.JumpSize.isBounded_iff {A : Set JumpSize} : Bornology.IsBounded A ↔ ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x ∈ A, ε ≤ x.toNNReal := by
  exact Kallenberg.Internal.PointProcesses.JumpSize_isBounded_iff

/-- Check of `Filtration.ofTimeMeasure`: it is the filtration of Chapter 10 for a random measure on
`ℝ₊ × T`, in the case of a single mark. -/
theorem ofTimeMeasure_eq_ofRandomMeasure {ξ : Ω → Measure ℝ≥0} (hξ : Measurable ξ)
    (hξ' : Measurable fun ω ↦ (ξ ω).map fun t ↦ (t, ())) :
    Filtration.ofTimeMeasure ξ hξ = Filtration.ofRandomMeasure (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) hξ' := by
  exact Kallenberg.Internal.PointProcesses.ofTimeMeasure_eq_ofRandomMeasure hξ hξ'

/-- Check of `HasPoissonLaw`: the parameter is the mean, which is finite. The constant `0` is
Poisson distributed, and the constant `∞` is not. -/
theorem hasPoissonLaw_spec :
    (∀ X : Ω → ℝ≥0∞, HasPoissonLaw X P ↔ ∫⁻ ω, X ω ∂P ≠ ∞ ∧
      HasLaw X ((poissonMeasure (∫⁻ ω, X ω ∂P).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P) ∧
      HasPoissonLaw (fun _ : Ω ↦ 0) P ∧ ¬ HasPoissonLaw (fun _ : Ω ↦ ∞) P := by
  exact Kallenberg.Internal.PointProcesses.hasPoissonLaw_spec

/-- Check of `HasIndepMasses` and `HasIndepMarkedMasses`: for a single mark, the two notions agree.
-/
theorem hasIndepMarkedMasses_unit_iff [Bornology S] {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    HasIndepMarkedMasses (fun ω ↦ (ξ ω).map fun s ↦ (s, ())) P ↔ HasIndepMasses ξ P := by
  exact Kallenberg.Internal.PointProcesses.hasIndepMarkedMasses_unit_iff hξ

/-- Check of `HasIndepMarkedMasses`: a Poisson process on `S × T` has independent `S`-increments. It
need not be a marked point process. -/
theorem hasIndepMarkedMasses_of_isPoissonProcess [Bornology S] [LocalizedSpace S] [Bornology T] [LocalizedSpace T]
    {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)} [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) :
    HasIndepMarkedMasses ξ P := by
  exact Kallenberg.Internal.PointProcesses.hasIndepMarkedMasses_of_isPoissonProcess hξ

/-- Check of `IsMarkedPointProcess`: for fixed points `(s_i, t_i)`, it means that the `s_i` are
distinct. -/
theorem isMarkedPointProcess_sum_dirac_iff [MeasurableSingletonClass S] [Bornology S] [Bornology T] {ι : Type*} [Countable ι]
    {s : ι → S} {t : ι → T} (hfin : (Measure.sum fun i ↦ Measure.dirac (s i, t i)).IsBoundedlyFinite) :
    IsMarkedPointProcess (fun _ : Ω ↦ Measure.sum fun i ↦ Measure.dirac (s i, t i)) P ↔ Function.Injective s := by
  exact Kallenberg.Internal.PointProcesses.isMarkedPointProcess_sum_dirac_iff hfin

/-- Check of `IsSymmetricUnder`: the fixed measures `c μ` are `μ`-symmetric, and a fixed point of
the line is not symmetric for Lebesgue measure. -/
theorem isSymmetricUnder_const_smul_and_not_dirac :
    (∀ (μ : Measure S) (c : ℝ≥0), IsSymmetricUnder (fun _ : Ω ↦ c • μ) μ P) ∧
      ∀ x : ℝ, ¬ IsSymmetricUnder (fun _ : Ω ↦ Measure.dirac x) (volume : Measure ℝ) P := by
  exact Kallenberg.Internal.PointProcesses.isSymmetricUnder_const_smul_and_not_dirac

end Checks

/-! ### Checks: extended Poisson processes -/

section ChecksExtended

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
  [LocalizedSpace T]

omit [StandardBorelSpace S] [StandardBorelSpace T] in
/-- [kallenberg2021], before Theorem 15.10: a random measure on `S × T` has at most countably many
fixed sites. Its intensity need not be σ-finite. -/
theorem countable_fixedSites [MeasurableSingletonClass S] {ξ : Ω → Measure (S × T)} (hξ : IsRandomMeasure ξ P) :
    (P.bind ξ).fixedSites.Countable := by
  exact Kallenberg.Internal.PointProcesses.countable_fixedSites hξ

/-- Check of `IsExtendedPoissonProcess`: without fixed sites, it is the notion of an ordinary
Poisson process. That such a Poisson process has almost surely at most one point over each `s` is
part of the statement. -/
theorem isExtendedPoissonProcess_iff_isPoissonProcess {ξ : Ω → Measure (S × T)} (hξ : IsRandomMeasure ξ P)
    (h0 : ∀ s, P.bind ξ ({s} ×ˢ Set.univ) = 0) :
    IsExtendedPoissonProcess ξ P ↔ IsPoissonProcess ξ (P.bind ξ) P := by
  exact Kallenberg.Internal.PointProcesses.isExtendedPoissonProcess_iff_isPoissonProcess hξ h0

/-- Check of `IsExtendedPoissonProcess`: a fixed point `(s, t)` is an extended Poisson process, with
the fixed site `s`, and it is not an ordinary Poisson process. -/
theorem isExtendedPoissonProcess_dirac (s : S) (t : T) :
    IsExtendedPoissonProcess (fun _ : Ω ↦ Measure.dirac (s, t)) P ∧
      ∀ μ : Measure (S × T), ¬ IsPoissonProcess (fun _ : Ω ↦ Measure.dirac (s, t)) μ P := by
  exact Kallenberg.Internal.PointProcesses.isExtendedPoissonProcess_dirac s t

/-- [kallenberg2021], before Theorem 15.10: the law of an extended Poisson process is determined by
its intensity. The two processes may be defined on different probability spaces. -/
theorem identDistrib_of_isExtendedPoissonProcess {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : Ω → Measure (S × T)} {ξ' : Ω' → Measure (S × T)} (hξ : IsExtendedPoissonProcess ξ P)
    (hξ' : IsExtendedPoissonProcess ξ' P') (h : P.bind ξ = P'.bind ξ') : IdentDistrib ξ ξ' P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_isExtendedPoissonProcess hξ hξ' h

/-- [kallenberg2021], before Theorem 15.10: if only the contributions of the fixed sites are
independent of each other, the intensity does not determine the law. There are two such processes on
`ℝ`, with a single mark, that have the same intensity but different laws. An example is a Poisson
process on `[0, 1]` with a further point at `2`, placed either exactly when there is no point in
`[0, 1]`, or independently with the same probability. -/
theorem exists_isExtendedPoissonProcessWithoutIndepOfComplement_not_identDistrib :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ ξ' : Ω → Measure (ℝ × Unit)), IsProbabilityMeasure P ∧
      IsExtendedPoissonProcessWithoutIndepOfComplement ξ P ∧ IsExtendedPoissonProcessWithoutIndepOfComplement ξ' P ∧ P.bind ξ = P.bind ξ' ∧
        ¬ IdentDistrib ξ ξ' P P := by
  exact Kallenberg.Internal.PointProcesses.exists_isExtendedPoissonProcessWithoutIndepOfComplement_not_identDistrib

end ChecksExtended

/-- [kallenberg2021], before Theorem 15.10: a measure `μ` on `S × T` is the intensity of an extended
Poisson process iff it is finite on bounded sets and `μ ({s} × T) ≤ 1` for all `s`. In particular
the intensity of an extended Poisson process is always finite on bounded sets. -/
theorem exists_isExtendedPoissonProcess_iff {S : Type u} {T : Type v} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {μ : Measure (S × T)} :
    (∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure (S × T)), IsProbabilityMeasure P ∧
      IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ) ↔ μ.IsBoundedlyFinite ∧ ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1 := by
  exact Kallenberg.Internal.PointProcesses.exists_isExtendedPoissonProcess_iff

end Kallenberg

