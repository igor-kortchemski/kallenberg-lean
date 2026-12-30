/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.CompoundSum
public import Kallenberg.Internal.ParticleSystems.RowLaplace
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `integral_expNeg_mem_Icc`
import all Kallenberg.Internal.ParticleSystems.RowLaplace

/-! # Auxiliary results: Laplace convergence for null rows and companions

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.PointProcesses Kallenberg.Internal.VagueConvergence

/-- A reindexed null array of random measures is null. -/
private lemma isNullRandomMeasureArray_comp_strictMono {S Ω : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace Ω} {P : Measure Ω} {ι : ℕ → Type*}
    {X : (n : ℕ) → ι n → Ω → Measure S} (h : IsNullRandomMeasureArray X P) {k : ℕ → ℕ} (hk : StrictMono k) :
    IsNullRandomMeasureArray (fun n ↦ X (k n)) P where
  isRandomMeasure := fun n j ↦ h.isRandomMeasure (k n) j
  iIndepFun_row := fun n ↦ h.iIndepFun_row (k n)
  tendsto_iSup_lintegral := fun B hB hb ↦ (h.tendsto_iSup_lintegral B hB hb).comp hk.tendsto_atTop

/-- For a null array of random measures and associated independent compound Poisson processes, the
Laplace functionals of the two row sums have the same convergence to `e^{-a}`. -/
private lemma tendsto_integral_expNeg_sum_iff {S Ω Ω' : Type*} [MeasurableSpace S] [Bornology S]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {X : (n : ℕ) → ι n → Ω → Measure S} {Y : (n : ℕ) → ι n → Ω' → Measure S}
    (hn : IsNullRandomMeasureArray X P)
    (hY : ∀ n j, IsCompoundPoissonRandomMeasure (Y n j) (P.map (X n j)) P')
    (hi : ∀ n, iIndepFun (Y n) P') {f : S → ℝ≥0} (hm : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) (h1 : ∀ s, f s ≤ 1) (a : ℝ≥0∞) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ X n j ω)) ∂P) atTop
        (𝓝 (ENNReal.expNeg a)) ↔
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ Y n j ω)) ∂P') atTop
        (𝓝 (ENNReal.expNeg a)) := by
  have hX (n : ℕ) (j : ι n) : Measurable (X n j) := (hn.isRandomMeasure n j).measurable
  have hcomp (n : ℕ) :
      (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ Y n j ω)) ∂P') =
        ENNReal.expNeg (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X n j ω) ∂P) :=
    CompoundSum.companion (hX n) (hY n) (hi n) hm.coe_nnreal_ennreal
  have hcrit := RowLaplace.criterion hn hm hb h1 a
  have hright :
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ Y n j ω)) ∂P') atTop
          (𝓝 (ENNReal.expNeg a)) ↔
        Tendsto (fun n ↦ ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X n j ω) ∂P) atTop (𝓝 a) := by
    simp_rw [hcomp]
    exact ENNReal.tendsto_expNeg_iff
  exact hcrit.trans hright.symm

section VaguePoisson

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
  {ξ : (n : ℕ) → ι n → Ω → Measure S}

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
  intro k hk ρ hρprob hρ
  have : IsProbabilityMeasure ρ := hρprob
  have hnull' : IsNullRandomMeasureArray (fun n ↦ ξ (k n)) P :=
    isNullRandomMeasureArray_comp_strictMono hnull hk
  have hRξ : ∀ n, IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ξ (k n) j ω) P := fun n ↦
    ⟨Kallenberg.Internal.PointProcesses.measurable_measure_sum fun j ↦ (hnull.isRandomMeasure (k n) j).measurable,
      hfin (k n)⟩
  have hRζ : ∀ n, IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ (k n) j ω) P' := fun n ↦
    (CompoundSum.isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum
      (fun j ↦ (hnull.isRandomMeasure (k n) j).measurable) (hnull.iIndepFun_row (k n)) (hfin (k n))
      (fun j ↦ hζ (k n) j) (hind (k n))).1
  have hρid : IsRandomMeasure (fun μ : Measure S ↦ μ) ρ := ⟨measurable_id, hρ⟩
  have hiff (f : S → ℝ≥0) (hf : IsVagueTestFunction f) (hf1 : ∀ s, f s ≤ 1) :
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ ξ (k n) j ω)) ∂P) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(fun μ : Measure S ↦ μ) ω) ∂ρ)) ↔
        Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ ζ (k n) j ω)) ∂P') atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(fun μ : Measure S ↦ μ) ω) ∂ρ)) := by
    have hA := RowLaplace.integral_expNeg_mem_Icc (P := ρ) (fun μ : Measure S ↦ ∫⁻ s, f s ∂μ)
    have hAeq : ENNReal.expNeg (ENNReal.negLog (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(fun μ : Measure S ↦ μ) ω) ∂ρ))
        = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(fun μ : Measure S ↦ μ) ω) ∂ρ :=
      (negLog_expNeg_and_expNeg_negLog).2 _ hA
    rw [← hAeq]
    exact tendsto_integral_expNeg_sum_iff hnull' (fun n j ↦ hζ (k n) j) (fun n ↦ hind (k n))
      hf.continuous.measurable hf.isBounded_support hf1 _
  constructor
  · intro hξconv
    refine tendstoInLawVague_of_laplace (Ω := fun _ : ℕ ↦ Ω') (m := fun _ : ℕ ↦ m')
      (P := fun _ : ℕ ↦ P') (Ω' := Measure S) (P' := ρ)
      (ξ := fun n ω ↦ Measure.sum fun j ↦ ζ (k n) j ω) (ζ := fun μ : Measure S ↦ μ)
      hRζ hρid one_pos ?_
    intro f hf hf1
    exact (hiff f hf hf1).mp (tendsto_integral_expNeg_of_tendstoInLaw
      (tendstoInLaw_lintegral_of_tendstoInLawVague hRξ hρid hξconv hf))
  · intro hζconv
    refine tendstoInLawVague_of_laplace (Ω := fun _ : ℕ ↦ Ω) (m := fun _ : ℕ ↦ m)
      (P := fun _ : ℕ ↦ P) (Ω' := Measure S) (P' := ρ)
      (ξ := fun n ω ↦ Measure.sum fun j ↦ ξ (k n) j ω) (ζ := fun μ : Measure S ↦ μ)
      hRξ hρid one_pos ?_
    intro f hf hf1
    exact (hiff f hf hf1).mpr (tendsto_integral_expNeg_of_tendstoInLaw
      (tendstoInLaw_lintegral_of_tendstoInLawVague hRζ hρid hζconv hf))

end VaguePoisson

end Kallenberg.Internal.ParticleSystems
