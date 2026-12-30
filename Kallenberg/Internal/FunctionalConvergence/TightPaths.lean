/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.TightValues
public import Kallenberg.Internal.FunctionalConvergence.CompactCriterion
public import Kallenberg.Internal.FunctionalConvergence.MeasurableCuts
public import Kallenberg.Internal.FunctionalConvergence.PartitionTransport

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Bases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Summable compact containment tests

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

namespace TightPaths

/-- Necessity of the uniform vanishing of the truncated modified moduli for functions with tight
laws. -/
private theorem tendsto_iSup_lintegral_modifiedModulus_of_isTightMeasureSet
    {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S]
    [MeasurableSpace S] {X : ∀ i, Ω i → CadlagMap ℝ≥0 S} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) (t : ℝ≥0) :
    Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modifiedModulus (X i ω) t h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨B, hB, hBε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h (ε / 2) hε2
  have hmod := PartitionTransport.tendsto_iSup_modifiedModulus_of_isCompact hB t
  rw [ENNReal.tendsto_nhds_zero] at hmod
  filter_upwards [hmod (ε / 2) hε2] with h hh
  refine iSup_le fun i ↦ ?_
  have hPi : P i (X i ⁻¹' Bᶜ) ≤ ε / 2 :=
    (Measure.le_map_apply (hX i) Bᶜ).trans (hBε ((P i).map (X i)) ⟨i, rfl⟩)
  calc ∫⁻ ω, min (modifiedModulus (X i ω) t h) 1 ∂P i
      ≤ ∫⁻ ω, (ε / 2 + (X i ⁻¹' Bᶜ).indicator 1 ω) ∂P i := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : X i ω ∈ B
        · exact (min_le_left _ _).trans
            ((le_iSup₂ (f := fun x (_ : x ∈ B) => modifiedModulus x t h) (X i ω) hω).trans
              (hh.trans le_self_add))
        · have hω' : ω ∈ X i ⁻¹' Bᶜ := hω
          rw [Set.indicator_of_mem hω']
          exact (min_le_right _ _).trans le_add_self
    _ = ε / 2 + ∫⁻ ω, (X i ⁻¹' Bᶜ).indicator 1 ω ∂P i := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        exact (lintegral_indicator_one_le _).trans hPi
    _ = ε := ENNReal.add_halves ε

/-- Markov's inequality for the modified modulus: if the truncated moduli tend to `0` in mean
uniformly in the family, then at a suitable mesh they are at most `a`, outside events of
probability at most `δ`. -/
private theorem exists_measure_modifiedModulus_gt_le
    {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {X : ∀ i, Ω i → CadlagMap ℝ≥0 S} (hX : ∀ i, AEMeasurable (X i) (P i))
    {t : ℝ≥0}
    (h : Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modifiedModulus (X i ω) t h) 1 ∂P i) (𝓝[>] 0) (𝓝 0))
    {a δ : ℝ≥0∞} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ i, P i {ω | ¬ modifiedModulus (X i ω) t h ≤ a} ≤ δ := by
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  obtain ⟨r, hr, hr0⟩ := ((ENNReal.tendsto_nhds_zero.1 h (a * δ) (ENNReal.mul_pos ha.ne' hδ.ne')).and
    self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun i ↦ ?_⟩
  have hmeas : AEMeasurable (fun ω ↦ min (modifiedModulus (X i ω) t r) 1) (P i) :=
    (((measurable_modifiedModulus_and_modulusOfContinuityOn t r).1).comp_aemeasurable (hX i)).min aemeasurable_const
  have h1 : a * P i {ω | a ≤ min (modifiedModulus (X i ω) t r) 1} ≤ a * δ :=
    ((mul_meas_ge_le_lintegral₀ hmeas a).trans
      (le_iSup (fun i ↦ ∫⁻ ω, min (modifiedModulus (X i ω) t r) 1 ∂P i) i)).trans hr
  refine (measure_mono fun ω hω ↦ ?_).trans ((ENNReal.mul_le_mul_iff_right ha.ne' ha').1 h1)
  exact le_min (not_le.1 hω).le ha1

end TightPaths

/-- [kallenberg2021], Theorem 23.8: let `X i` be càdlàg processes on `ℝ≥0` with values in a
separable, complete metric space `S`, and `A` dense in `ℝ≥0`. The family is tight in the space of
càdlàg paths, for the Skorohod topology, iff (i) the variables `X i t` are tight in `S`, for every
`t ∈ A`, and (ii) `sup_i E (w̃_t (X i, h) ∧ 1) → 0` as `h → 0`, for every `t > 0`. -/
theorem isTightMeasureSet_cadlagMap_iff {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {A : Set ℝ≥0} (hA : Dense A) {X : ∀ i, Ω i → CadlagMap ℝ≥0 S}
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔
      (∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modifiedModulus (X i ω) t h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hbi := isTightMeasureSet_biUnion_eval_cadlagMap hX h t
      exact hbi.subset (by
        rintro _ ⟨i, rfl⟩
        exact Set.mem_iUnion₂.2 ⟨t, Set.mem_Iic.2 le_rfl, i, rfl⟩)
    · exact TightPaths.tendsto_iSup_lintegral_modifiedModulus_of_isTightMeasureSet hX h t
  · rintro ⟨hval, hmod⟩
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    obtain ⟨D, hDA, hDc, hD⟩ := hA.exists_countable_dense_subset
    have hDc' : Countable D := hDc.to_subtype
    obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε2 D
    obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable' hε2 ℕ
    choose C hC hCδ using fun t : D ↦
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hval (t : ℝ≥0) (hDA t.2)) (δ t) (hδpos t)
    have hscale_exists : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ i,
        P i {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) r ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} ≤ η n := by
      intro n
      exact TightPaths.exists_measure_modifiedModulus_gt_le hX
        (hmod ((n + 1 : ℕ) : ℝ≥0) (by positivity))
        (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
        (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 n)) (hηpos n)
    choose r hrpos hrbound using hscale_exists
    let B : Set (CadlagMap ℝ≥0 S) :=
      (⋂ t : D, {x | x (t : ℝ≥0) ∈ C t}) ∩
        ⋂ n : ℕ, {x | modifiedModulus x ((n + 1 : ℕ) : ℝ≥0) (r n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}
    have hB_meas : MeasurableSet B := by
      dsimp only [B]
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun t : D ↦ ?_
        exact (hC t).isClosed.measurableSet.preimage (measurable_cadlagMap_eval (t : ℝ≥0))
      · refine MeasurableSet.iInter fun n : ℕ ↦ ?_
        have hmeas : Measurable fun x : CadlagMap ℝ≥0 S ↦ modifiedModulus x ((n + 1 : ℕ) : ℝ≥0) (r n) :=
          (measurable_modifiedModulus_and_modulusOfContinuityOn ((n + 1 : ℕ) : ℝ≥0) (r n)).1
        exact measurableSet_Iic.preimage hmeas
    have hBcompact : IsCompact (closure B) := by
      rw [isCompact_closure_cadlagMap_iff hD]
      constructor
      · intro t ht
        let tD : D := ⟨t, ht⟩
        have hsub : (fun x : CadlagMap ℝ≥0 S ↦ x t) '' B ⊆ C tD := by
          rintro _ ⟨x, hxB, rfl⟩
          exact Set.mem_iInter.1 hxB.1 tD
        have hsub_cl : closure ((fun x : CadlagMap ℝ≥0 S ↦ x t) '' B) ⊆ C tD := by
          rw [← (hC tD).isClosed.closure_eq]
          exact closure_mono hsub
        exact (hC tD).of_isClosed_subset isClosed_closure hsub_cl
      · intro t ht
        rw [ENNReal.tendsto_nhds_zero]
        intro e he
        have hex : ∃ n : ℕ, t ≤ ((n + 1 : ℕ) : ℝ≥0) ∧ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ e := by
          have h1 : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ e :=
            (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).eventually (Iic_mem_nhds he)
          obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
          have h2 : ∀ᶠ n : ℕ in atTop, t ≤ ((n + 1 : ℕ) : ℝ≥0) :=
            eventually_atTop.2 ⟨N, fun n hn ↦ by
              rw [← NNReal.coe_le_coe]
              push_cast
              have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
              linarith⟩
          obtain ⟨n, hn⟩ := (h1.and h2).exists
          exact ⟨n, hn.2, hn.1⟩
        obtain ⟨n, htn, han⟩ := hex
        have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ r n := by
          have hIio : Set.Iio (r n) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (hrpos n)
          exact Filter.eventually_iff.2 (Filter.mem_of_superset (nhdsWithin_le_nhds hIio) fun h hh => hh.le)
        filter_upwards [hev] with h hh
        refine iSup₂_le fun x hx ↦ ?_
        calc modifiedModulus x t h
            ≤ modifiedModulus x ((n + 1 : ℕ) : ℝ≥0) (r n) := PartitionTransport.modifiedModulus_mono x htn hh
          _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := Set.mem_iInter.1 hx.2 n
          _ ≤ e := han
    refine ⟨closure B, hBcompact, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hsub : (closure B)ᶜ ⊆ Bᶜ := Set.compl_subset_compl.2 subset_closure
    have hmap : (P i).map (X i) Bᶜ = P i (X i ⁻¹' Bᶜ) :=
      Measure.map_apply_of_aemeasurable (hX i) hB_meas.compl
    have hvalε (t : D) : P i ((fun ω ↦ X i ω (t : ℝ≥0)) ⁻¹' (C t)ᶜ) ≤ δ t := by
      have hmeas : AEMeasurable (fun ω ↦ X i ω (t : ℝ≥0)) (P i) :=
        (measurable_cadlagMap_eval (t : ℝ≥0)).comp_aemeasurable (hX i)
      exact (Measure.map_apply_of_aemeasurable hmeas (hC t).isClosed.measurableSet.compl).symm.le.trans
        (hCδ t _ ⟨i, rfl⟩)
    have hmodε (n : ℕ) :
        P i {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) (r n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} ≤ η n :=
      hrbound n i
    have hcover : X i ⁻¹' Bᶜ ⊆ (⋃ t : D, (fun ω ↦ X i ω (t : ℝ≥0)) ⁻¹' (C t)ᶜ) ∪
        ⋃ n : ℕ, {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) (r n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
      intro ω hω
      dsimp only [B] at hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hω
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases not_and_or.1 hω with h1 | h2
      · exact Or.inl (Classical.not_forall.1 h1)
      · exact Or.inr (Classical.not_forall.1 h2)
    calc (P i).map (X i) (closure B)ᶜ
        ≤ (P i).map (X i) Bᶜ := measure_mono hsub
      _ = P i (X i ⁻¹' Bᶜ) := hmap
      _ ≤ ∑' t : D, δ t + ∑' n : ℕ, η n := by
          calc P i (X i ⁻¹' Bᶜ)
              ≤ P i ((⋃ t : D, (fun ω ↦ X i ω (t : ℝ≥0)) ⁻¹' (C t)ᶜ) ∪
                  ⋃ n : ℕ, {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) (r n) ≤
                    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}) := measure_mono hcover
            _ ≤ P i (⋃ t : D, (fun ω ↦ X i ω (t : ℝ≥0)) ⁻¹' (C t)ᶜ) +
                  P i (⋃ n : ℕ, {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) (r n) ≤
                    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}) := measure_union_le _ _
            _ ≤ (∑' t : D, P i ((fun ω ↦ X i ω (t : ℝ≥0)) ⁻¹' (C t)ᶜ)) +
                  (∑' n : ℕ, P i {ω | ¬ modifiedModulus (X i ω) ((n + 1 : ℕ) : ℝ≥0) (r n) ≤
                    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}) :=
                add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
            _ ≤ ∑' t : D, δ t + ∑' n : ℕ, η n :=
                add_le_add (ENNReal.tsum_le_tsum hvalε) (ENNReal.tsum_le_tsum hmodε)
      _ ≤ ε / 2 + ε / 2 := add_le_add hδsum.le hηsum.le
      _ = ε := ENNReal.add_halves ε

end Kallenberg.Internal.FunctionalConvergence
