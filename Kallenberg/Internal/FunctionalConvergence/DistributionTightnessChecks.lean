/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Auxiliary results

Checks of tightness, of relative compactness and of finite-dimensional convergence.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

section IsTightRangeMap

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}

/-- [kallenberg2021], formula (4) of Chapter 23: a family of random elements of a metric space is
tight, that is, the set of its laws is tight in the sense of Mathlib, iff
`inf_K sup_i P (ξ i ∉ K) = 0`, where `K` runs through the compact sets. -/
theorem isTightMeasureSet_range_map_iff [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i)) ↔
      ⨅ (K : Set S) (_ : IsCompact K), ⨆ i, P i {ω | ξ i ω ∉ K} = 0 := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨K, hK, hKle⟩ := h (ε : ℝ≥0∞) (by exact_mod_cast hε)
    calc (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, P i {ω | ξ i ω ∉ K})
        ≤ ⨆ i, P i {ω | ξ i ω ∉ K} := iInf₂_le K hK
      _ ≤ (ε : ℝ≥0∞) := by
        refine iSup_le fun i => ?_
        have hmeas : MeasurableSet (Kᶜ : Set S) := hK.isClosed.measurableSet.compl
        have hmem : (P i).map (ξ i) ∈ Set.range fun i ↦ (P i).map (ξ i) := ⟨i, rfl⟩
        have hle := hKle _ hmem
        rwa [Measure.map_apply_of_aemeasurable (hξ i) hmeas] at hle
      _ = 0 + (ε : ℝ≥0∞) := by simp
  · intro hinf ε hε
    have hlt : (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, P i {ω | ξ i ω ∉ K}) < ε := by
      rw [hinf]
      exact hε
    rw [iInf_lt_iff] at hlt
    obtain ⟨K, hKlt⟩ := hlt
    rw [iInf_lt_iff] at hKlt
    obtain ⟨hK, hKle⟩ := hKlt
    refine ⟨K, hK, ?_⟩
    rintro μ ⟨i, rfl⟩
    have hmeas : MeasurableSet (Kᶜ : Set S) := hK.isClosed.measurableSet.compl
    rw [Measure.map_apply_of_aemeasurable (hξ i) hmeas]
    exact (le_iSup (fun i => P i {ω | ξ i ω ∉ K}) i).trans hKle.le

end IsTightRangeMap

section TendstoId

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}

/-- The convergence in distribution of a family to the identity map on `(S, ν)` is the convergence
of its laws to `ν` in `ProbabilityMeasure S`. -/
theorem tendstoInDistribution_id_iff [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {ξ : ∀ i, Ω i → S} {ν : Measure S} [IsProbabilityMeasure ν] :
    TendstoInDistribution ξ l id P ν ↔
      (∀ i, AEMeasurable (ξ i) (P i)) ∧
        Tendsto (β := ProbabilityMeasure S)
          (fun i ↦ (⟨(P i).map (ξ i), inferInstance⟩ : ProbabilityMeasure S)) l
          (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure S)) := by
  constructor
  · intro h
    refine ⟨h.forall_aemeasurable, ?_⟩
    simpa [Measure.map_id] using h.tendsto
  · rintro ⟨hξ, h⟩
    exact { forall_aemeasurable := hξ
            aemeasurable_limit := aemeasurable_id
            tendsto := by simpa [Measure.map_id] using h }

end TendstoId

section RelComp

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)]

/-- Check of `IsRelativelyCompactInDistribution`: in a separable metric space it says that the set
of the laws has a compact closure for the weak topology. -/
theorem isRelativelyCompactInDistribution_iff_isCompact_closure [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsRelativelyCompactInDistribution ξ P ↔
      IsCompact (X := ProbabilityMeasure S) (closure (Set.range fun i ↦ ⟨(P i).map (ξ i), inferInstance⟩)) := by
  let A : Set (ProbabilityMeasure S) := Set.range fun i ↦ ⟨(P i).map (ξ i), inferInstance⟩
  change IsRelativelyCompactInDistribution ξ P ↔ IsCompact (closure A)
  constructor
  · intro hrel
    rw [isCompact_iff_isSeqCompact]
    intro v hv
    let : MetricSpace (ProbabilityMeasure S) := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure S)
    choose w hwA hwdist using fun n =>
      (Metric.mem_closure_iff.1 (hv n)) (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu using fun n => hwA n
    obtain ⟨φ, hφ, ν, hν, hconv⟩ := hrel u
    have hlaw : Tendsto (β := ProbabilityMeasure S)
        (fun n ↦ (⟨(P (u (φ n))).map (ξ (u (φ n))), inferInstance⟩ : ProbabilityMeasure S))
        atTop (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure S)) :=
      (tendstoInDistribution_id_iff (ξ := fun n ↦ ξ (u (φ n))) (P := fun n ↦ P (u (φ n))) (ν := ν)).1 hconv |>.2
    have hwlim : Tendsto (β := ProbabilityMeasure S) (fun n ↦ w (φ n)) atTop
        (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure S)) := by
      have hfun : (fun n ↦ w (φ n)) =
          (fun n ↦ (⟨(P (u (φ n))).map (ξ (u (φ n))), inferInstance⟩ : ProbabilityMeasure S)) := by
        funext n
        exact (hu (φ n)).symm
      rw [hfun]
      exact hlaw
    have hdist : Tendsto (fun n ↦ dist (w (φ n)) (v (φ n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      refine (hwdist (φ n)).le.trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hφn : n ≤ φ n := hφ.le_apply
      exact_mod_cast (Nat.add_le_add_right hφn 1)
    have hvlim : Tendsto (β := ProbabilityMeasure S) (fun n ↦ v (φ n)) atTop
        (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure S)) :=
      hwlim.congr_dist hdist
    refine ⟨⟨ν, hν⟩, ?_, φ, hφ, hvlim⟩
    exact mem_closure_of_tendsto hwlim (Eventually.of_forall fun n => hwA (φ n))
  · intro hcomp u
    let v : ℕ → ProbabilityMeasure S := fun n => ⟨(P (u n)).map (ξ (u n)), inferInstance⟩
    have hv : ∀ n, v n ∈ A := fun n => Set.mem_range_self (u n)
    obtain ⟨a, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure (hv n))
    have hlim' : Tendsto (β := ProbabilityMeasure S)
        (fun n ↦ (⟨(P (u (φ n))).map (ξ (u (φ n))), inferInstance⟩ : ProbabilityMeasure S)) atTop
        (𝓝 a) := hlim
    have ha : IsProbabilityMeasure a.1 := a.2
    refine ⟨φ, hφ, a.1, a.2, ?_⟩
    exact (tendstoInDistribution_id_iff (ξ := fun n ↦ ξ (u (φ n))) (P := fun n ↦ P (u (φ n)))
      (ν := a.1)).2 ⟨fun n => hξ _, hlim'⟩

end RelComp

section TendstoFiniteDim

variable {ι : Type*} {Ω : ι → Type*} {Ω' S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι}

/-- Check of `TendstoInFiniteDimDistribution`: for a finite set of times `Fin n`, it is the
convergence in distribution of the vectors. -/
theorem tendstoInFiniteDimDistribution_fin_iff [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {n : ℕ} {X : ∀ i, Fin n → Ω i → S} {Z : Fin n → Ω' → S} :
    TendstoInFiniteDimDistribution X l Z Set.univ P P' ↔ TendstoInDistribution (fun i ω j ↦ X i j ω) l (fun ω j ↦ Z j ω) P P' := by
  constructor
  · intro h
    simpa using h n id (fun _ => Set.mem_univ _)
  · intro h k t _
    have hg : Continuous fun y : Fin n → S => fun j : Fin k => y (t j) :=
      continuous_pi fun j => continuous_apply (t j)
    have hcomp := h.continuous_comp hg
    simpa [Function.comp_def] using hcomp

end TendstoFiniteDim

end Kallenberg.Internal.FunctionalConvergence
