/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.MassTightness
public import Kallenberg.Internal.ParticleSystems.ConditionalVariation
public import Kallenberg.Internal.ParticleSystems.VariationVague
public import Kallenberg.Internal.ParticleSystems.ArrayChecks
public import Kallenberg.Internal.ParticleSystems.CoxReconstruction
import Kallenberg.VagueConvergence.VagueCompactness
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Kallenberg.PointProcesses.DefinitionChecks

/-! # Auxiliary results: Comparison with Cox laws at a given limit

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.ParticleSystems

namespace ScatterLimit

section Compare

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
  {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T}

/-- From vague convergence of the transforms `ξ n` to a random measure `Z`, the Cox processes in the
pair laws built from the directing measures `η n ν n` converge vaguely to `Z`, for dissipative
kernels `ν n`. -/
theorem compare (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n))
    {Z : Ω' → Measure S} (hz : IsRandomMeasure Z P') (hc : TendstoInLawVague ξ atTop Z P P') :
    TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop Z
      (CoxReconstruction.law P (fun n ω ↦ (η n ω).bind (ν n))) P' := by
  let D : ∀ n, Ω n → Measure S := fun n ω ↦ (η n ω).bind (ν n)
  have hD : ∀ n, IsRandomMeasure (D n) (P n) := fun n ↦ MassTightness.director (hξ n)
  have hξ_rm : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n ↦ (hξ n).target.toIsRandomMeasure
  have hTight : IsVaguelyTight ξ P :=
    Kallenberg.Internal.VagueConvergence.isVaguelyTight_of_tendstoInLawVague hξ_rm hz hc
  have hMass : HasTightBoundedMasses ξ P :=
    ((Kallenberg.isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ_rm).1 hTight).1
  have hQ : ∀ n, IsProbabilityMeasure (CoxReconstruction.law P D n) :=
    fun n ↦ (CoxReconstruction.model hD n).1
  have hCox : ∀ n, IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S)
      (Prod.fst : Measure S × Measure S → Measure S) (CoxReconstruction.law P D n) :=
    fun n ↦ (CoxReconstruction.model hD n).2.1
  have hId : ∀ n, IdentDistrib (Prod.fst : Measure S × Measure S → Measure S) (D n)
      (CoxReconstruction.law P D n) (P n) :=
    fun n ↦ (CoxReconstruction.model hD n).2.2
  have hEqLocal : EquivInLawLocalTotalVariation ξ (fun _ (z : Measure S × Measure S) ↦ z.2) atTop P
      (CoxReconstruction.law P D) :=
    ConditionalVariation.equivInLawLocalTotalVariation_of_isDissipativeAlong hν hξ hCox hId (Or.inl hMass)
  have hX_rm : ∀ n, IsRandomMeasure ((fun _ (z : Measure S × Measure S) ↦ z.2) n)
      (CoxReconstruction.law P D n) :=
    fun n ↦ (Kallenberg.isPointProcess_of_isCoxProcess (hCox n)).toIsRandomMeasure
  have hSubseq : SubseqEquivInLawVague ξ (fun _ (z : Measure S × Measure S) ↦ z.2) P
      (CoxReconstruction.law P D) :=
    VariationVague.subseqEquivInLawVague_of_equivInLawLocalTotalVariation hξ_rm hX_rm hEqLocal
  have hiff := ArrayChecks.tendstoInLawVague_iff_of_subseqEquivInLawVague (h := hSubseq) (k := id) strictMono_id hz
  simpa using hiff.mp hc

end Compare

section Iff

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
  {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T}

/-- [kallenberg2021], Theorem 30.5 (i), with a given limit: for dissipative kernels `ν n` and `ξ n`
a `ν n`-transform of `η n`, vague convergence of `ξ n` to a Cox process `ζ` directed by `θ` is
equivalent to vague convergence of `η n ν n` to `θ`. -/
theorem tendstoInLawVague_iff_of_isDissipativeAlong (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P') :
    TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P P' := by
  let D : ∀ n, Ω n → Measure S := fun n ω ↦ (η n ω).bind (ν n)
  have hD : ∀ n, IsRandomMeasure (D n) (P n) := fun n ↦ MassTightness.director (hξ n)
  have hξ_rm : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n ↦ (hξ n).target.toIsRandomMeasure
  have hζ_rm : IsRandomMeasure ζ P' := (Kallenberg.isPointProcess_of_isCoxProcess hζ).toIsRandomMeasure
  have hQ : ∀ n, IsProbabilityMeasure (CoxReconstruction.law P D n) :=
    fun n ↦ (CoxReconstruction.model hD n).1
  have hCox : ∀ n, IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S)
      (Prod.fst : Measure S × Measure S → Measure S) (CoxReconstruction.law P D n) :=
    fun n ↦ (CoxReconstruction.model hD n).2.1
  have hId : ∀ n, IdentDistrib (Prod.fst : Measure S × Measure S → Measure S) (D n)
      (CoxReconstruction.law P D n) (P n) :=
    fun n ↦ (CoxReconstruction.model hD n).2.2
  have hX_rm : ∀ n, IsRandomMeasure ((fun _ (z : Measure S × Measure S) ↦ z.2) n)
      (CoxReconstruction.law P D n) :=
    fun n ↦ (Kallenberg.isPointProcess_of_isCoxProcess (hCox n)).toIsRandomMeasure
  have hconv : TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop ζ
      (CoxReconstruction.law P D) P' ↔ TendstoInLawVague D atTop θ P P' :=
    CoxReconstruction.converges hD hζ
  constructor
  · intro hc
    exact hconv.mp (compare hν hξ hζ_rm hc)
  · intro hDθ
    have hXζ : TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop ζ
        (CoxReconstruction.law P D) P' := hconv.mpr hDθ
    have hTightX : IsVaguelyTight (fun _ (z : Measure S × Measure S) ↦ z.2)
        (CoxReconstruction.law P D) :=
      Kallenberg.Internal.VagueConvergence.isVaguelyTight_of_tendstoInLawVague hX_rm hζ_rm hXζ
    have hMassX : HasTightBoundedMasses (fun _ (z : Measure S × Measure S) ↦ z.2)
        (CoxReconstruction.law P D) :=
      ((Kallenberg.isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hX_rm).1 hTightX).1
    have hEqLocal : EquivInLawLocalTotalVariation ξ (fun _ (z : Measure S × Measure S) ↦ z.2) atTop P
        (CoxReconstruction.law P D) :=
      ConditionalVariation.equivInLawLocalTotalVariation_of_isDissipativeAlong hν hξ hCox hId (Or.inr hMassX)
    have hSubseq : SubseqEquivInLawVague ξ (fun _ (z : Measure S × Measure S) ↦ z.2) P
        (CoxReconstruction.law P D) :=
      VariationVague.subseqEquivInLawVague_of_equivInLawLocalTotalVariation hξ_rm hX_rm hEqLocal
    have hiff := ArrayChecks.tendstoInLawVague_iff_of_subseqEquivInLawVague (h := hSubseq) (k := id) strictMono_id hζ_rm
    simpa using hiff.mpr hXζ

end Iff

end ScatterLimit

/-- [kallenberg2021], Theorem 30.5 (i), with a given limit: for dissipative kernels `ν n` and `ξ n`
a `ν n`-transform of `η n`, vague convergence of `ξ n` to a Cox process `ζ` directed by `θ` is
equivalent to vague convergence of `η n ν n` to `θ`. -/
theorem tendstoInLawVague_iff_of_isDissipativeAlong {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    [Bornology T] [LocalizedSpace T]
    {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T}
    (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P') :
    TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P P' := by
  exact ScatterLimit.tendstoInLawVague_iff_of_isDissipativeAlong hν hξ hζ

end Kallenberg.Internal.ParticleSystems
