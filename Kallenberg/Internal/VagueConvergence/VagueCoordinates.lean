/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.DefinitionsMeasurePaths
import Kallenberg.Internal.VagueConvergence.ProjectionChecks
import Kallenberg.Internal.VagueConvergence.MassContainment
import Kallenberg.Internal.VagueConvergence.VagueTestFunctionChecks
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.ThinningContinuity
-- `import all` for the private `isVagueTestFunction_add`
import all Kallenberg.Internal.VagueConvergence.ThinningContinuity
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Auxiliary results: Determining tests and a complete pullback metric

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence.VagueCoordinates

/-- A closed embedding into a completely metrizable space pulls back a complete metric to the
source. -/
theorem completeSpace_comapMetricSpace_of_isClosedEmbedding
    {E : Type*} {F : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace.IsCompletelyMetrizableSpace F]
    {P : E → F} (hp : Topology.IsClosedEmbedding P) :
    letI := TopologicalSpace.upgradeIsCompletelyMetrizable F
    letI := hp.isEmbedding.comapMetricSpace P
    CompleteSpace E := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable F
  let : MetricSpace E := hp.isEmbedding.comapMetricSpace P
  rw [completeSpace_iff_isComplete_range hp.isEmbedding.to_isometry.isUniformInducing]
  exact hp.isClosed_range.isComplete

/-- On a locally compact, second countable Hausdorff space `S`, whose bounded sets are the
relatively compact ones, there is a sequence of test functions whose test integrals give a closed
embedding of `𝓜_S` into `ℕ → ℝ≥0`, and which separates any three points `a, b, c` with
`a ≠ b` and `b ≠ c` at the middle point `b`. -/
theorem exists_testIntegral_isClosedEmbedding
    {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ (f : ℕ → S → ℝ≥0) (hf : ∀ j, IsVagueTestFunction (f j)),
      Topology.IsClosedEmbedding (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) ↦
        BoundedlyFiniteMeasure.testIntegral (hf j) μ) ∧
      ∀ a b c : BoundedlyFiniteMeasure S, a ≠ b → b ≠ c →
        ∃ j, BoundedlyFiniteMeasure.testIntegral (hf j) a ≠
          BoundedlyFiniteMeasure.testIntegral (hf j) b ∧
          BoundedlyFiniteMeasure.testIntegral (hf j) b ≠
            BoundedlyFiniteMeasure.testIntegral (hf j) c := by
  obtain ⟨m, htop, hborn, hcomp⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_metricSpace_of_locallyCompact (S := S) hb
  cases htop
  cases hborn
  let instMetric : MetricSpace S := m
  have hcomplete : CompleteSpace S := hcomp
  -- The space is now a complete, second countable metric space with the same bornology.
  obtain ⟨c, hc, hcdom⟩ := Kallenberg.Internal.VagueConvergence.MassContainment.exists_dominating_testFunctions (S := S)
  obtain ⟨g, hg, hcsub, hemb⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_seq_isEmbedding_lintegral (S := S)
      (T := Set.range c) (Set.countable_range c) (by
        rintro _ ⟨n, rfl⟩
        exact hc n)
  let T : Set (S → ℝ≥0) :=
    Set.range g ∪ Set.range (fun ij : ℕ × ℕ ↦ fun s ↦ g ij.1 s + g ij.2 s)
  have hT_countable : T.Countable :=
    (Set.countable_range g).union (Set.countable_range fun ij : ℕ × ℕ ↦ fun s ↦ g ij.1 s + g ij.2 s)
  have hT_nonempty : T.Nonempty := ⟨g 0, Or.inl ⟨0, rfl⟩⟩
  obtain ⟨f, hf_range⟩ := hT_countable.exists_eq_range hT_nonempty
  have hf_valid : ∀ j, IsVagueTestFunction (f j) := by
    intro j
    have hfj : f j ∈ T := by
      rw [hf_range]
      exact Set.mem_range_self j
    rcases hfj with ⟨i, hi⟩ | ⟨⟨i₁, i₂⟩, hi⟩
    · rw [← hi]
      exact hg i
    · rw [← hi]
      exact Kallenberg.Internal.VagueConvergence.isVagueTestFunction_add (hg i₁) (hg i₂)
  let p : ℕ → C(BoundedlyFiniteMeasure S, ℝ≥0) :=
    fun j ↦ BoundedlyFiniteMeasure.testIntegral (hf_valid j)
  let q : ℕ → C(BoundedlyFiniteMeasure S, ℝ≥0) :=
    fun i ↦ BoundedlyFiniteMeasure.testIntegral (hg i)
  have hq_injective : Function.Injective (fun (μ : BoundedlyFiniteMeasure S) (i : ℕ) ↦ q i μ) := by
    intro μ ν h
    apply hemb.injective
    funext i
    have hi := congrFun h i
    have hi' : (q i μ : ℝ≥0∞) = (q i ν : ℝ≥0∞) := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hi
    rwa [Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg i) μ,
      Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg i) ν] at hi'
  have hg_mem_range_f : ∀ i, g i ∈ Set.range f := by
    intro i
    rw [← hf_range]
    exact Or.inl ⟨i, rfl⟩
  have hpq : ∀ i, ∃ k, ∀ μ, p k μ = q i μ := by
    intro i
    obtain ⟨k, hk⟩ := hg_mem_range_f i
    refine ⟨k, fun μ ↦ ?_⟩
    apply ENNReal.coe_injective
    rw [Kallenberg.Internal.VagueConvergence.coe_testIntegral (hf_valid k) μ,
      Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg i) μ, hk]
  have hsum_mem_range_f : ∀ i j : ℕ, (fun s ↦ g i s + g j s) ∈ Set.range f := by
    intro i j
    rw [← hf_range]
    exact Or.inr ⟨(i, j), rfl⟩
  have hpq_sum : ∀ i j : ℕ, ∃ k, ∀ μ, p k μ = q i μ + q j μ := by
    intro i j
    obtain ⟨k, hk⟩ := hsum_mem_range_f i j
    refine ⟨k, fun μ ↦ ?_⟩
    apply ENNReal.coe_injective
    rw [Kallenberg.Internal.VagueConvergence.coe_testIntegral (hf_valid k) μ, ENNReal.coe_add,
      Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg i) μ,
      Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg j) μ, hk]
    simpa only [ENNReal.coe_add] using
      lintegral_add_left (μ := (μ : Measure S)) ((hg i).continuous.measurable.coe_nnreal_ennreal)
        (fun s ↦ (g j s : ℝ≥0∞))
  have hproper : IsProperMap (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) ↦ p j μ) := by
    refine Kallenberg.Internal.VagueConvergence.MassContainment.isProperMap_of_forall_measure_le hb p ?_
    intro B hBmeas hBbdd
    obtain ⟨n, hn⟩ := hcdom B hBmeas hBbdd
    have hcn_mem : c n ∈ Set.range g := hcsub (Set.mem_range_self n)
    obtain ⟨i, hi⟩ := hcn_mem
    obtain ⟨k, hk⟩ := hpq i
    refine ⟨k, fun μ ↦ ?_⟩
    calc (μ : Measure S) B ≤ ∫⁻ s, (c n s : ℝ≥0∞) ∂(μ : Measure S) := hn μ
      _ = ∫⁻ s, (g i s : ℝ≥0∞) ∂(μ : Measure S) := by rw [hi]
      _ = (q i μ : ℝ≥0∞) := (Kallenberg.Internal.VagueConvergence.coe_testIntegral (hg i) μ).symm
      _ = (p k μ : ℝ≥0∞) := by rw [hk μ]
  have hp_injective : Function.Injective (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) ↦ p j μ) := by
    intro μ ν h
    apply hq_injective
    funext i
    obtain ⟨k, hk⟩ := hpq i
    exact (hk μ).symm.trans ((congrFun h k).trans (hk ν))
  have hp_closed : Topology.IsClosedEmbedding (fun (μ : BoundedlyFiniteMeasure S) (j : ℕ) ↦ p j μ) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hproper.continuous hp_injective hproper.isClosedMap
  refine ⟨f, hf_valid, ?_⟩
  refine ⟨hp_closed, ?_⟩
  intro a b c hab hbc
  have hsep_ab : ∃ i, q i a ≠ q i b := by
    by_contra h
    have h_all : ∀ i, q i a = q i b := fun i ↦ not_ne_iff.mp (not_exists.mp h i)
    exact hab (hq_injective (funext h_all))
  have hsep_bc : ∃ j, q j b ≠ q j c := by
    by_contra h
    have h_all : ∀ j, q j b = q j c := fun j ↦ not_ne_iff.mp (not_exists.mp h j)
    exact hbc (hq_injective (funext h_all))
  obtain ⟨i, hi⟩ := hsep_ab
  obtain ⟨j, hj⟩ := hsep_bc
  by_cases hic : q i b ≠ q i c
  · obtain ⟨k, hk⟩ := hpq i
    refine ⟨k, ?_, ?_⟩
    · rw [hk a, hk b]
      exact hi
    · rw [hk b, hk c]
      exact hic
  · have hbc_eq : q i b = q i c := not_ne_iff.mp hic
    by_cases hja : q j a ≠ q j b
    · obtain ⟨k, hk⟩ := hpq j
      refine ⟨k, ?_, ?_⟩
      · rw [hk a, hk b]
        exact hja
      · rw [hk b, hk c]
        exact hj
    · have hab_eq : q j a = q j b := not_ne_iff.mp hja
      obtain ⟨k, hk⟩ := hpq_sum i j
      refine ⟨k, ?_, ?_⟩
      · intro h
        rw [hk a, hk b] at h
        rw [hab_eq] at h
        exact hi (add_right_cancel h)
      · intro h
        rw [hk b, hk c] at h
        rw [← hbc_eq] at h
        exact hj (add_left_cancel h)

end Kallenberg.Internal.VagueConvergence.VagueCoordinates
