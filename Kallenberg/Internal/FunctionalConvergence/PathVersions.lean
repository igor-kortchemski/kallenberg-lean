/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
import Kallenberg.Markov.Basic
import Kallenberg.FunctionalConvergence.PathSpaceChecks

/-! # Auxiliary results: Simultaneous versions and raw filtration

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], before Theorem 23.8: random elements of the space of càdlàg paths are the
càdlàg processes. If the variables `Y t` are measurable up to null sets, and almost every path of
`Y` is càdlàg, then `Y` is almost surely equal, at all times together, to a measurable map into the
space of càdlàg paths. -/
theorem exists_measurable_cadlagMap_of_ae_isCadlag {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S] {Y : ℝ≥0 → Ω → S} (hY : ∀ t, AEMeasurable (Y t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) :
    ∃ X : Ω → CadlagMap ℝ≥0 S, Measurable X ∧ ∀ᵐ ω ∂P, ∀ t, X ω t = Y t ω := by
  classical
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    let c : S := Y 0 ω₀
    let Yq : ℚ≥0 → Ω → S := fun q ↦ (hY (q : ℝ≥0)).mk (Y (q : ℝ≥0))
    have hYq_meas : ∀ q : ℚ≥0, Measurable (Yq q) := fun q ↦ (hY (q : ℝ≥0)).measurable_mk
    have hYq_ae : ∀ q : ℚ≥0, Y (q : ℝ≥0) =ᵐ[P] Yq q := fun q ↦ (hY (q : ℝ≥0)).ae_eq_mk
    let Nbad : Set Ω := (⋃ q : ℚ≥0, toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω}) ∪
      toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω}
    have hNbad_meas : MeasurableSet Nbad := by
      refine (MeasurableSet.iUnion fun q ↦ measurableSet_toMeasurable P _).union
        (measurableSet_toMeasurable P _)
    have hNbad_zero : P Nbad = 0 := by
      have h1 : ∀ q : ℚ≥0, P (toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω}) = 0 := by
        intro q
        rw [measure_toMeasurable]
        exact ae_iff.1 (hYq_ae q)
      have h2 : P (toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω}) = 0 := by
        rw [measure_toMeasurable]
        exact ae_iff.1 hcadlag
      rw [measure_union_null (measure_iUnion_null h1) h2]
    have hNbad_sub : ∀ ω, ω ∉ Nbad → (∀ q : ℚ≥0, Y (q : ℝ≥0) ω = Yq q ω) ∧
        IsCadlag fun t ↦ Y t ω := by
      intro ω hω
      constructor
      · intro q
        have hmem : ω ∉ toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω} := by
          intro hmem
          exact hω (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨q, hmem⟩))
        by_contra hne
        exact hmem (subset_toMeasurable P _ hne)
      · have hmem : ω ∉ toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω} := fun hmem ↦
          hω (Set.mem_union_right _ hmem)
        by_contra hnot
        exact hmem (subset_toMeasurable P _ hnot)
    have hq_exists : ∀ (t : ℝ≥0) (n : ℕ), ∃ q : ℚ≥0,
        (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) := by
      intro t n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) by linarith)
      have hq0 : (0 : ℚ) ≤ q := by
        have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (show (0 : ℝ) ≤ (t : ℝ) from t.2) hq1)
        exact_mod_cast hq0R
      refine ⟨q.toNNRat, ?_, ?_⟩
      · have hcoe : ((q.toNNRat : ℚ≥0) : ℝ) = (q : ℝ) := by
          exact_mod_cast Rat.coe_toNNRat q hq0
        rwa [hcoe]
      · have hcoe : ((q.toNNRat : ℚ≥0) : ℝ) = (q : ℝ) := by
          exact_mod_cast Rat.coe_toNNRat q hq0
        rwa [hcoe]
    let Qseq : ℝ≥0 → ℕ → ℚ≥0 := fun t n ↦ Classical.choose (hq_exists t n)
    have hQseq : ∀ (t : ℝ≥0) (n : ℕ),
        (t : ℝ) < (Qseq t n : ℝ) ∧ (Qseq t n : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
      fun t n ↦ Classical.choose_spec (hq_exists t n)
    have hQseq_tendsto : ∀ t : ℝ≥0, Tendsto (fun n => (Qseq t n : ℝ≥0)) atTop (𝓝 t) := by
      intro t
      rw [← NNReal.tendsto_coe]
      have hb : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using tendsto_const_nhds.add hzero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun n => ?_) (fun n => ?_)
      · exact_mod_cast le_of_lt (hQseq t n).1
      · exact_mod_cast le_of_lt (hQseq t n).2
    have hQseq_gt : ∀ (t : ℝ≥0) (n : ℕ), t < (Qseq t n : ℝ≥0) := by
      intro t n
      exact NNReal.coe_lt_coe.mp (hQseq t n).1
    let Z : ℝ≥0 → Ω → S := fun t ω ↦ if ω ∈ Nbad then c else Y t ω
    have hZoff : ∀ t ω, ω ∉ Nbad → Z t ω = Y t ω := by
      intro t ω hω
      simp [Z, hω]
    have hZ_meas : ∀ t, Measurable (Z t) := by
      intro t
      let fn : ℕ → Ω → S := fun n ω ↦ if ω ∈ Nbad then c else Yq (Qseq t n) ω
      have hfn_meas : ∀ n, Measurable (fn n) := by
        intro n
        exact Measurable.ite hNbad_meas measurable_const (hYq_meas (Qseq t n))
      have hlim : Tendsto fn atTop (𝓝 (Z t)) := by
        refine tendsto_pi_nhds.2 fun ω => ?_
        by_cases hω : ω ∈ Nbad
        · have hconst : ∀ n, fn n ω = c := fun n => by simp [fn, hω]
          have hZconst : Z t ω = c := by simp [Z, hω]
          simpa [hconst, hZconst] using tendsto_const_nhds (x := c)
        · have hlimω : Tendsto (fun n => Yq (Qseq t n) ω) atTop (𝓝 (Y t ω)) := by
            have hright : Tendsto (fun s : ℝ≥0 => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)) :=
              (hNbad_sub ω hω).2.isRightContinuous t
            have hwithin : Tendsto (fun n => (Qseq t n : ℝ≥0)) atTop (𝓝[>] t) := by
              refine tendsto_nhdsWithin_iff.2 ⟨hQseq_tendsto t, .of_forall ?_⟩
              intro n; exact Set.mem_Ioi.2 (hQseq_gt t n)
            have hleft : Tendsto (fun n => Y (Qseq t n : ℝ≥0) ω) atTop (𝓝 (Y t ω)) :=
              hright.comp hwithin
            exact hleft.congr fun n => (hNbad_sub ω hω).1 (Qseq t n)
          have hfnω : ∀ n, fn n ω = Yq (Qseq t n) ω := fun n => by simp [fn, hω]
          have hZω : Z t ω = Y t ω := hZoff t ω hω
          rw [hZω]
          exact hlimω.congr fun n => (hfnω n).symm
      exact measurable_of_tendsto_metrizable hfn_meas hlim
    have hXcadlag : ∀ ω, IsCadlag fun t => Z t ω := by
      intro ω
      by_cases hω : ω ∈ Nbad
      · have hconst : (fun t : ℝ≥0 => Z t ω) = fun _ => c := funext fun t => by simp [Z, hω]
        rw [hconst]
        exact IsCadlag.const
      · have heq : (fun t : ℝ≥0 => Z t ω) = fun t => Y t ω := funext fun t => hZoff t ω hω
        rw [heq]
        exact (hNbad_sub ω hω).2
    refine ⟨fun ω => ⟨fun t => Z t ω, hXcadlag ω⟩, ?_, ?_⟩
    · rw [Kallenberg.measurable_cadlagMap_iff]
      intro t
      exact hZ_meas t
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNbad_zero] with ω hω t
      exact hZoff t ω hω
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact ⟨fun ω => isEmptyElim ω, measurable_of_empty _, Filter.Eventually.of_forall fun ω => isEmptyElim ω⟩

/-- Check of `CadlagMap.inducedFiltration`: a càdlàg process is adapted to the filtration it
induces, and this filtration is the smallest one with this property. -/
theorem adapted_inducedFiltration_and_le {Ω S : Type*} {m : MeasurableSpace Ω} [TopologicalSpace S] [MeasurableSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hX : Measurable X) :
    Adapted (CadlagMap.inducedFiltration X hX) (fun t ω ↦ X ω t) ∧
      ∀ 𝓕 : Filtration ℝ≥0 m, Adapted 𝓕 (fun t ω ↦ X ω t) → CadlagMap.inducedFiltration X hX ≤ 𝓕 := by
  have hm : ∀ t : ℝ≥0, Measurable fun ω => X ω t :=
    Kallenberg.measurable_cadlagMap_iff.1 hX
  unfold CadlagMap.inducedFiltration
  constructor
  · exact (MeasureTheory.Filtration.induced_le_iff hm).1 le_rfl
  · intro 𝓕 h𝓕
    exact (MeasureTheory.Filtration.induced_le_iff hm).2 h𝓕

end Kallenberg.Internal.FunctionalConvergence
