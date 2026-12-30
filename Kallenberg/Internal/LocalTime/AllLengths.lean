/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.NestedCounts
public import Kallenberg.Internal.LocalTime.IdentifyMarks
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.VisitRestart

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Auxiliary results: Uniform limit at every positive threshold

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

private lemma longExcursions_antitone {S : Type*} [TopologicalSpace S] (a : S) :
    Antitone (longExcursions a) := by
  intro h k hh u hu
  exact ⟨hu.1, (ENNReal.coe_le_coe.2 hh).trans_lt hu.2⟩

private lemma iUnion_longExcursions_of_tendsto {S : Type*} [TopologicalSpace S]
    {a : S} {h : ℝ≥0} {q : ℕ → ℝ≥0} (hq : Tendsto q atTop (𝓝 h))
    (hqh : ∀ n, h < q n) :
    (⋃ n, longExcursions a (q n)) = longExcursions a h := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
    exact ⟨hn.1, (ENNReal.coe_lt_coe.2 (hqh n)).trans hn.2⟩
  · intro hz
    have hlim : Tendsto (fun n ↦ (q n : ℝ≥0∞)) atTop (𝓝 (h : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto h).comp hq
    obtain ⟨n, hn⟩ := (hlim.eventually (isOpen_Iio.mem_nhds hz.2)).exists
    exact Set.mem_iUnion.2 ⟨n, hz.1, hn⟩

private lemma tendsto_measure_longExcursions_of_antitone {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {a : S} {ν : Measure (CadlagPath S)} {h : ℝ≥0} {q : ℕ → ℝ≥0}
    (hqanti : Antitone q) (hUnion : (⋃ n, longExcursions a (q n)) = longExcursions a h) :
    Tendsto (fun n ↦ ν (longExcursions a (q n))) atTop (𝓝 (ν (longExcursions a h))) := by
  have hmono : Monotone fun n ↦ longExcursions a (q n) := fun _ _ hij ↦
    longExcursions_antitone a (hqanti hij)
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hUnion] at hlim
  simpa only [Function.comp_def] using hlim

private lemma tendsto_excursionCount_longExcursions {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} (x : CadlagPath S)
    (t : ℝ≥0∞) {h : ℝ≥0} {q : ℕ → ℝ≥0} (hqanti : Antitone q)
    (hUnion : (⋃ n, longExcursions a (q n)) = longExcursions a h) :
    Tendsto (fun n ↦ ((x.excursionCount a t (longExcursions a (q n)) : ℕ∞) : ℝ≥0∞)) atTop
      (𝓝 ((x.excursionCount a t (longExcursions a h) : ℕ∞) : ℝ≥0∞)) := by
  obtain ⟨η, -, hη⟩ := exists_measure_eq_excursionCount (a := a) x t
  have hmono : Monotone fun n ↦ longExcursions a (q n) := fun _ _ hij ↦
    longExcursions_antitone a (hqanti hij)
  have hlim := tendsto_measure_iUnion_atTop (μ := η) hmono
  rw [hUnion] at hlim
  simpa only [Function.comp_def, hη] using hlim

section Excursions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {S : Type v} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)} {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 29.12, last assertion: if `ν` has infinite mass, as in the
approximation before, then almost surely `η_t D_h / ν D_h → L_t` as `h → 0` through positive values,
uniformly on every bounded time interval. For a finite `ν` this can fail, see
`exists_not_ae_tendsto_excursionCount_longExcursions`. -/
theorem ae_tendsto_excursionCount_longExcursions_div [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hν : ν Set.univ = ∞) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, Tendsto (fun h : ℝ≥0 ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (longExcursions a h) : ℝ≥0∞) /
        ν (longExcursions a h)) (ENNReal.ofReal (L t ω))) (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  have hXm : Measurable X := measurable_path hX.adapted
  let : SigmaFinite ν := hξ.sigmaFinite
  have hfin (h : ℝ≥0) (hh : 0 < h) : ν (longExcursions a h) ≠ ∞ :=
    IdentifyMarks.measure_longExcursions_ne_top h0 hL hξ hh
  have hD0 : ν (excursionPaths a) = ∞ :=
    (measure_of_measure_compl_eq_zero
      (isExcursionLaw_of_isExcursionLocalTime h𝓕 hX h0 hL).measure_compl).trans hν
  have hmassTop : Tendsto (fun h : ℝ≥0 ↦ ν (longExcursions a h)) (𝓝[>] 0) (𝓝 ∞) := by
    have hlim := tendsto_measure_longExcursions_nhdsGT_zero a ν
    rwa [hD0] at hlim
  let A : {q : ℚ // 0 < q} → Set (CadlagPath S) := fun q ↦
    longExcursions a (Real.toNNReal (q.1 : ℝ))
  have hA : ∀ i, NullMeasurableSet (A i) ν := fun i ↦
    nullMeasurableSet_longExcursions _ _
  have hfinA : ∀ i, ν (A i) ≠ ∞ := by
    intro i
    apply hfin
    exact Real.toNNReal_pos.2 (by exact_mod_cast i.2)
  have hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i := by
    intro i j
    rcases le_total (Real.toNNReal (i.1 : ℝ)) (Real.toNNReal (j.1 : ℝ)) with hij | hji
    · exact Or.inr (longExcursions_antitone a hij)
    · exact Or.inl (longExcursions_antitone a hji)
  have hunbounded : ∀ M : ℕ, ∃ i, (M : ℝ≥0∞) ≤ ν (A i) := by
    intro M
    have hmem : Set.Ioi (M : ℝ≥0∞) ∈ 𝓝 (∞ : ℝ≥0∞) :=
      isOpen_Ioi.mem_nhds (ENNReal.natCast_lt_top M)
    have hev : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, (M : ℝ≥0∞) < ν (longExcursions a h) ∧ 0 < h := by
      filter_upwards [hmassTop.eventually hmem, self_mem_nhdsWithin] with h hm hh
      exact ⟨hm, hh⟩
    obtain ⟨h, hm, hh⟩ := hev.exists
    obtain ⟨q, hq0, hqh⟩ := exists_rat_btwn (show (0 : ℝ) < h by exact_mod_cast hh)
    let Q : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hQh : Q ≤ h := by
      rw [← NNReal.coe_le_coe]
      simpa only [Q, Real.coe_toNNReal _ hq0.le] using hqh.le
    refine ⟨⟨q, Rat.cast_pos.1 hq0⟩, ?_⟩
    exact hm.le.trans (measure_mono (longExcursions_antitone a hQh))
  filter_upwards [NestedCounts.ae_forall_supErr_le_of_chain hXm hL hA hfinA hchain hunbounded]
    with ω hω
  intro u
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hω u ε hε
  have hmem : Set.Ioi ((N + 1 : ℕ) : ℝ≥0∞) ∈ 𝓝 (∞ : ℝ≥0∞) :=
    isOpen_Ioi.mem_nhds (ENNReal.natCast_lt_top (N + 1))
  filter_upwards [hmassTop.eventually hmem, self_mem_nhdsWithin] with h hm hh
  have hmfin : ν (longExcursions a h) ≠ ∞ := hfin h hh
  have hm0 : ν (longExcursions a h) ≠ 0 := by
    have hpos : 0 < ((N + 1 : ℕ) : ℝ≥0∞) := by positivity
    exact (hpos.trans hm).ne'
  obtain ⟨q, hqanti, hqh, hqlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (h : ℝ)
  let Q : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (q n : ℝ)
  have hq0 (n : ℕ) : (0 : ℝ) < q n := h.2.trans_lt (hqh n)
  have hQh (n : ℕ) : h < Q n := by
    rw [← NNReal.coe_lt_coe]
    simpa only [Q, Real.coe_toNNReal _ (hq0 n).le] using hqh n
  have hQlim : Tendsto Q atTop (𝓝 h) := by
    simpa only [Q, Real.toNNReal_coe] using tendsto_real_toNNReal hqlim
  have hQanti : Antitone Q := by
    intro i j hij
    rw [← NNReal.coe_le_coe]
    simp only [Q, Real.coe_toNNReal _ (hq0 _).le]
    exact_mod_cast hqanti.antitone hij
  have hUnion : (⋃ n, longExcursions a (Q n)) = longExcursions a h :=
    iUnion_longExcursions_of_tendsto hQlim hQh
  have hmlim : Tendsto (fun n ↦ ν (longExcursions a (Q n))) atTop
      (𝓝 (ν (longExcursions a h))) :=
    tendsto_measure_longExcursions_of_antitone hQanti hUnion
  have hNh : (N : ℝ≥0∞) < ν (longExcursions a h) := by
    have hlt : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self N
    exact hlt.trans hm
  have hevN : ∀ᶠ n in atTop, (N : ℝ≥0∞) < ν (longExcursions a (Q n)) :=
    hmlim.eventually (isOpen_Ioi.mem_nhds hNh)
  refine iSup_le fun t ↦ ?_
  have hclim := tendsto_excursionCount_longExcursions (X ω) (t : ℝ≥0) hQanti hUnion
  have hratio := ENNReal.Tendsto.div hclim (Or.inr hm0) hmlim (Or.inl hmfin)
  have hevErr : ∀ᶠ n in atTop,
      edist (((X ω).excursionCount a (t : ℝ≥0) (longExcursions a (Q n)) : ℝ≥0∞) /
        ν (longExcursions a (Q n))) (ENNReal.ofReal (L t ω)) ≤ ε := by
    filter_upwards [hevN] with n hn
    have hqpos : 0 < q n := Rat.cast_pos.1 (hq0 n)
    have hbound := hN ⟨q n, hqpos⟩ hn.le
    exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) (longExcursions a (Q n)) : ℝ≥0∞) /
        ν (longExcursions a (Q n))) (ENNReal.ofReal (L t' ω))) t).trans hbound
  rw [ENNReal.edist_le_iff_le_add_right]
  constructor
  · refine le_of_tendsto hratio ?_
    filter_upwards [hevErr] with n hn
    exact ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hn).1
  · refine ge_of_tendsto (hratio.add tendsto_const_nhds) ?_
    filter_upwards [hevErr] with n hn
    exact ((ENNReal.edist_le_iff_le_add_right _ _ _).1 hn).2

end Excursions

end Kallenberg.Internal.LocalTime
