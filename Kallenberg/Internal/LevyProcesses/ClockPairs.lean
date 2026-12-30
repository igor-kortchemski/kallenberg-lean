/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.PathBounds
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
import Kallenberg.Internal.StochasticCalculus.RunningSupremum
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Auxiliary results: Simultaneous compound Poisson pairs

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.ClockPairs

/-- Simultaneous coupling of all pairs in a family of weakly convergent finite characteristic
measures: on one probability space, all processes are measurable, have the prescribed compound
Poisson laws, and each pair converges locally uniformly in probability. -/
theorem exists_compoundPoisson_models {d : ℕ}
    (ν : ℕ → ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (μ : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (h : ∀ k, Tendsto (ν k) atTop (𝓝 (μ k))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U : ℕ → ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d)))
      (V : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P ∧
      (∀ k n t, Measurable (U k n t)) ∧
      (∀ k t, Measurable (V k t)) ∧
      (∀ k n, IsCompoundPoissonProcess (U k n) (ν k n : Measure (EuclideanSpace ℝ (Fin d))) P) ∧
      (∀ k, IsCompoundPoissonProcess (V k) (μ k : Measure (EuclideanSpace ℝ (Fin d))) P) ∧
      ∀ k, PathBounds.Near P (U k) (fun _ ↦ V k) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hstep : ∀ k : ℕ,
      ∃ (Ωk : Type) (mΩk : MeasurableSpace Ωk) (PMk : Measure Ωk)
        (Uk : ℕ → ℝ≥0 → Ωk → E) (Vk : ℝ≥0 → Ωk → E),
        IsProbabilityMeasure PMk ∧
        (∀ n t, Measurable (Uk n t)) ∧
        (∀ t, Measurable (Vk t)) ∧
        (∀ n, IsCompoundPoissonProcess (Uk n) ((ν k n : FiniteMeasure E) : Measure E) PMk) ∧
        (IsCompoundPoissonProcess Vk ((μ k : FiniteMeasure E) : Measure E) PMk) ∧
        (∀ᵐ ω ∂PMk, ∀ t,
          Tendsto (fun n ↦ runningSup (fun s ω ↦ Uk n s ω - Vk s ω) t ω) atTop (𝓝 0)) := by
    intro k
    obtain ⟨C, hC0, hCμ, hCν⟩ := exists_common_mass_bound (μ k) (ν k) (h k)
    let qn : ℕ → ProbabilityMeasure E := fun n ↦ paddedProbability C (ν k n)
    let q : ProbabilityMeasure E := paddedProbability C (μ k)
    have hq : Tendsto qn atTop (𝓝 q) :=
      tendsto_paddedProbability C (μ k) (ν k) (h k) hCμ hC0
    obtain ⟨Ωk, mΩk, PMk, Uk, Vk, hPMk, hUkm, hVkm, hUkPadded, hVkPadded, hconv⟩ :=
      exists_compoundPoisson_coupling_model C qn q hC0 hq
    have hUk (n : ℕ) : IsCompoundPoissonProcess (Uk n) ((ν k n : FiniteMeasure E) : Measure E) PMk := by
      refine {
        toIsLevyProcess := (hUkPadded n).toIsLevyProcess
        isCadlag := (hUkPadded n).isCadlag
        hasLaw_one := ?_ }
      have hlaw : HasLaw (Uk n 1)
          (C • (paddedProbability C (ν k n) : Measure E)).compoundPoisson PMk := by
        simpa [qn] using (hUkPadded n).hasLaw_one
      rwa [compoundPoisson_smul_paddedProbability C (ν k n) (hCν n)] at hlaw
    have hVk : IsCompoundPoissonProcess Vk ((μ k : FiniteMeasure E) : Measure E) PMk := by
      refine {
        toIsLevyProcess := hVkPadded.toIsLevyProcess
        isCadlag := hVkPadded.isCadlag
        hasLaw_one := ?_ }
      have hlaw : HasLaw (Vk 1)
          (C • (paddedProbability C (μ k) : Measure E)).compoundPoisson PMk := by
        simpa [q] using hVkPadded.hasLaw_one
      rwa [compoundPoisson_smul_paddedProbability C (μ k) hCμ] at hlaw
    refine ⟨Ωk, mΩk, PMk, Uk, Vk, hPMk, hUkm, hVkm, hUk, hVk, ?_⟩
    simpa [runningSup] using hconv
  choose Ωk mΩk PMk Uk Vk hprops using hstep
  have hPMk (k : ℕ) : IsProbabilityMeasure (PMk k) := (hprops k).1
  have hUkm (k : ℕ) : ∀ n t, Measurable (Uk k n t) := (hprops k).2.1
  have hVkm (k : ℕ) : ∀ t, Measurable (Vk k t) := (hprops k).2.2.1
  have hUk (k n : ℕ) :
      IsCompoundPoissonProcess (Uk k n) ((ν k n : FiniteMeasure E) : Measure E) (PMk k) :=
    (hprops k).2.2.2.1 n
  have hVk (k : ℕ) :
      IsCompoundPoissonProcess (Vk k) ((μ k : FiniteMeasure E) : Measure E) (PMk k) :=
    (hprops k).2.2.2.2.1
  have hconv (k : ℕ) : ∀ᵐ ω ∂(PMk k), ∀ t,
      Tendsto (fun n ↦ runningSup (fun s ω ↦ Uk k n s ω - Vk k s ω) t ω) atTop (𝓝 0) :=
    (hprops k).2.2.2.2.2
  let clockPairsPMk : ∀ k, IsProbabilityMeasure (PMk k) := hPMk
  let Ω := ∀ k, Ωk k
  let P : Measure Ω := Measure.infinitePi (fun k ↦ PMk k)
  let clockPairsP : IsProbabilityMeasure P := inferInstance
  let U : ℕ → ℕ → ℝ≥0 → Ω → E := fun k n t ω ↦ Uk k n t (ω k)
  let V : ℕ → ℝ≥0 → Ω → E := fun k t ω ↦ Vk k t (ω k)
  have hUm (k n : ℕ) (t : ℝ≥0) : Measurable (U k n t) :=
    (hUkm k n t).comp (measurable_pi_apply k)
  have hVm (k : ℕ) (t : ℝ≥0) : Measurable (V k t) :=
    (hVkm k t).comp (measurable_pi_apply k)
  have hUcp (k n : ℕ) :
      IsCompoundPoissonProcess (U k n) ((ν k n : FiniteMeasure E) : Measure E) P := by
    have hpath : IdentDistrib (fun ω t ↦ U k n t ω) (fun p t ↦ Uk k n t p) P (PMk k) := by
      refine ⟨(measurable_pi_iff.2 (hUm k n)).aemeasurable,
        (measurable_pi_iff.2 (hUkm k n)).aemeasurable, ?_⟩
      let g : Ωk k → (ℝ≥0 → E) := fun p t ↦ Uk k n t p
      let f : Ω → Ωk k := fun ω ↦ ω k
      have hg : Measurable g := measurable_pi_iff.2 (hUkm k n)
      have hf : Measurable f := measurable_pi_apply k
      change Measure.map (g ∘ f) P = Measure.map g (PMk k)
      rw [← Measure.map_map hg hf]
      rw [show Measure.map f P = PMk k from
        (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).map_eq]
    have hlevy : IsLevyProcess (U k n) P :=
      isLevyProcess_of_identDistrib_path (hUm k n) (hUk k n).toIsLevyProcess hpath
    refine { toIsLevyProcess := hlevy, isCadlag := ?_, hasLaw_one := ?_ }
    · have hcad := (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).quasiMeasurePreserving.ae
        (hUk k n).isCadlag
      simpa [U] using hcad
    · have hlaw : HasLaw (U k n 1) ((ν k n : FiniteMeasure E) : Measure E).compoundPoisson P :=
        (hUk k n).hasLaw_one.comp
          (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).hasLaw
      simpa [U, Function.comp_def] using hlaw
  have hVcp (k : ℕ) :
      IsCompoundPoissonProcess (V k) ((μ k : FiniteMeasure E) : Measure E) P := by
    have hpath : IdentDistrib (fun ω t ↦ V k t ω) (fun p t ↦ Vk k t p) P (PMk k) := by
      refine ⟨(measurable_pi_iff.2 (hVm k)).aemeasurable,
        (measurable_pi_iff.2 (hVkm k)).aemeasurable, ?_⟩
      let g : Ωk k → (ℝ≥0 → E) := fun p t ↦ Vk k t p
      let f : Ω → Ωk k := fun ω ↦ ω k
      have hg : Measurable g := measurable_pi_iff.2 (hVkm k)
      have hf : Measurable f := measurable_pi_apply k
      change Measure.map (g ∘ f) P = Measure.map g (PMk k)
      rw [← Measure.map_map hg hf]
      rw [show Measure.map f P = PMk k from
        (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).map_eq]
    have hlevy : IsLevyProcess (V k) P :=
      isLevyProcess_of_identDistrib_path (hVm k) (hVk k).toIsLevyProcess hpath
    refine { toIsLevyProcess := hlevy, isCadlag := ?_, hasLaw_one := ?_ }
    · have hcad := (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).quasiMeasurePreserving.ae
        (hVk k).isCadlag
      simpa [V] using hcad
    · have hlaw : HasLaw (V k 1) ((μ k : FiniteMeasure E) : Measure E).compoundPoisson P :=
        (hVk k).hasLaw_one.comp
          (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).hasLaw
      simpa [V, Function.comp_def] using hlaw
  have hNear : ∀ k, PathBounds.Near P (U k) (fun _ ↦ V k) := by
    intro k t
    have hZ (n : ℕ) : AEMeasurable (runningSup (fun s ω ↦ U k n s ω - V k s ω) t) P :=
      PathBounds.sup (Z := fun s ω ↦ U k n s ω - V k s ω)
        (fun s ↦ (hUm k n s).sub (hVm k s))
        (by
          filter_upwards [(hUcp k n).isCadlag, (hVcp k).isCadlag] with ω h1 h2
          exact h1.isRightContinuous.sub h2.isRightContinuous)
        t
    have hae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ runningSup (fun s ω ↦ U k n s ω - V k s ω) t ω) atTop (𝓝 0) := by
      have hconvK : ∀ᵐ ω ∂P, ∀ t, Tendsto
          (fun n ↦ runningSup (fun s ω ↦ U k n s ω - V k s ω) t ω) atTop (𝓝 0) := by
        have hpull :=
          (measurePreserving_eval_infinitePi (fun k ↦ PMk k) k).quasiMeasurePreserving.ae (hconv k)
        simpa [runningSup, U, V] using hpull
      filter_upwards [hconvK] with ω hω
      exact hω t
    exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_ae hZ hae
  exact ⟨Ω, inferInstance, P, U, V, clockPairsP, hUm, hVm, hUcp, hVcp, hNear⟩

end Kallenberg.Internal.LevyProcesses.ClockPairs
