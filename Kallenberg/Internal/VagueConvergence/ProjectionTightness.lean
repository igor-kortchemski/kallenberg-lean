/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.VagueCadlagPaths
import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.FunctionalConvergence.ContinuousPathTightness
import Kallenberg.Internal.VagueConvergence.VaguePathCompactness
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Tightness of arbitrary measures and process laws

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

section LocallyCompact

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [Bornology S]

/-- A countable-test strengthening of [kallenberg2021], Theorem 23.23: on a locally compact, second
countable Hausdorff space `S`, there is one sequence `f_0, f_1, …` in `Ĉ_S` such that every set `M`
of measures on the space of càdlàg paths in `𝓜_S` is tight for the Skorohod topology iff for every
`j` its pushforwards under the scalar path projection `x ↦ (t ↦ x_t f_j)` into `[0, ∞)` are tight.
The sequence does not depend on `M`, and the measures in `M` need not be finite. -/
theorem exists_seq_forall_isTightMeasureSet_cadlagMap_iff_testIntegral
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ (f : ℕ → S → ℝ≥0) (hf : ∀ j, IsVagueTestFunction (f j)),
      ∀ M : Set (Measure (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S))),
        IsTightMeasureSet M ↔
          ∀ j, IsTightMeasureSet
            ((fun μ ↦ μ.map (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j)))) '' M) := by
  obtain ⟨hpolish, hborel⟩ :=
    polishSpace_and_borelSpace_boundedlyFiniteMeasure_of_locallyCompactSpace (S := S) hb
  let : PolishSpace (BoundedlyFiniteMeasure S) := hpolish
  let : BorelSpace (BoundedlyFiniteMeasure S) := hborel
  obtain ⟨f, hf, hseq⟩ :=
    exists_seq_forall_isCompact_closure_cadlagMap_iff_testIntegral (S := S) hb
  refine ⟨f, hf, fun M ↦ ?_⟩
  let F : ℕ → CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S) → CadlagMap ℝ≥0 ℝ≥0 :=
    fun j ↦ CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j))
  have hFcont : ∀ j, Continuous (F j) := fun j ↦
    continuous_cadlagMap_postcomp (BoundedlyFiniteMeasure.testIntegral (hf j))
  constructor
  · intro hM j
    exact hM.map (hFcont j)
  · intro hM
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
    have hK : ∀ j, ∃ K : Set (CadlagMap ℝ≥0 ℝ≥0), IsCompact K ∧
        ∀ ν ∈ (fun μ ↦ μ.map (F j)) '' M, ν (Kᶜ) ≤ δ j := fun j ↦
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hM j)) (δ j) (hδpos j)
    choose K hKcompact hKbound using hK
    let A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)) := ⋂ j, (F j) ⁻¹' K j
    have hAcompact : IsCompact (closure A) := by
      rw [hseq A]
      intro j
      refine (hKcompact j).closure_of_subset ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa [F] using Set.mem_iInter.mp hx j
    refine ⟨closure A, hAcompact, fun μ hμ ↦ ?_⟩
    have hcompl : (closure A)ᶜ ⊆ ⋃ j, (F j) ⁻¹' (K j)ᶜ := by
      calc
        (closure A)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr subset_closure
        _ = ⋃ j, (F j) ⁻¹' (K j)ᶜ := by
          simp only [A, Set.compl_iInter, Set.preimage_compl]
    calc
      μ ((closure A)ᶜ) ≤ μ (⋃ j, (F j) ⁻¹' (K j)ᶜ) := measure_mono hcompl
      _ ≤ ∑' j, μ ((F j) ⁻¹' (K j)ᶜ) := measure_iUnion_le _
      _ = ∑' j, (μ.map (F j)) ((K j)ᶜ) := by
        apply tsum_congr
        intro j
        rw [Measure.map_apply (hFcont j).measurable ((hKcompact j).measurableSet.compl)]
      _ ≤ ∑' j, δ j := ENNReal.tsum_le_tsum fun j ↦ hKbound j (μ.map (F j)) ⟨μ, hμ, rfl⟩
      _ ≤ ε := le_of_lt hδsum

/-- For [kallenberg2021], Theorem 23.23, let `S` be locally compact, second countable and Hausdorff,
with bounded sets exactly those whose closures are compact. Let `X_i` be any family of almost
everywhere measurable maps into the space of càdlàg paths in `𝓜_S`, the boundedly finite measures on
`S`. The maps may be defined on different measure spaces, and it is not needed that the measures
`P i` be finite. The family of their pushforward measures is tight for the Skorohod topology if and
only if for every `f` in `Ĉ_S` the family of pushforwards under the scalar paths `t ↦ X_i t f` in
`[0, ∞)` is tight. -/
theorem isTightMeasureSet_cadlagMap_iff_forall_testIntegral
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)}
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔
      ∀ (f : S → ℝ≥0) (hf : IsVagueTestFunction f),
        IsTightMeasureSet (Set.range fun i ↦
          (P i).map fun ω ↦ (X i ω).postcomp (BoundedlyFiniteMeasure.testIntegral hf)) := by
  obtain ⟨hpolish, hborel⟩ :=
    polishSpace_and_borelSpace_boundedlyFiniteMeasure_of_locallyCompactSpace (S := S) hb
  let : PolishSpace (BoundedlyFiniteMeasure S) := hpolish
  let : BorelSpace (BoundedlyFiniteMeasure S) := hborel
  constructor
  · intro htight f hf
    exact Kallenberg.isTightMeasureSet_range_map_comp hX
      (continuous_cadlagMap_postcomp (BoundedlyFiniteMeasure.testIntegral hf)) htight
  · intro hscalar
    obtain ⟨f, hf, hseq⟩ :=
      exists_seq_forall_isTightMeasureSet_cadlagMap_iff_testIntegral (S := S) hb
    rw [hseq (Set.range fun i ↦ (P i).map (X i))]
    intro j
    let F : CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S) → CadlagMap ℝ≥0 ℝ≥0 :=
      CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j))
    have hFcont : Continuous F :=
      continuous_cadlagMap_postcomp (T := ℝ≥0) (BoundedlyFiniteMeasure.testIntegral (hf j))
    have hFmeas : Measurable F := hFcont.measurable
    refine IsTightMeasureSet.subset (hscalar (f j) (hf j)) ?_
    rintro ν ⟨μ, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    exact (AEMeasurable.map_map_of_aemeasurable hFmeas.aemeasurable (hX i)).symm

end LocallyCompact

end Kallenberg.Internal.VagueConvergence
