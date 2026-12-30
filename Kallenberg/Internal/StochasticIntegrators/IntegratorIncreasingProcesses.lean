/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales

/-! # Increasing processes, mass processes and stopping times

General lemmas used for the compensator identity: measurability of the region before a stopping
time, the rectangles that generate the predictable σ-field, stopped increasing processes, and mass
processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Stopping times and the predictable σ-field -/

/-- The region after a stopping time is product-measurable. -/
lemma measurableSet_lt_stoppingTime {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)} := by
  have hset : {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)} =
      ⋃ q : ℚ≥0, {ω | ρ ω ≤ (((q : ℚ≥0) : ℝ≥0) : WithTop ℝ≥0)} ×ˢ Set.Ioi (q : ℝ≥0) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, ρ p.1 = (r : WithTop ℝ≥0) := by
        cases hp : ρ p.1 with
        | top => rw [hp] at hlt; exact absurd hlt (WithTop.not_top_lt _)
        | coe r => exact ⟨r, rfl⟩
      have hrlt : r < p.2 := WithTop.coe_lt_coe.mp (by simpa [hr] using hlt)
      have hrltR : (r : ℝ) < (p.2 : ℝ) := by exact_mod_cast hrlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrltR
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg r) hq1)
      have hq0 : 0 ≤ q := by exact_mod_cast hq0R
      let q' : ℚ≥0 := ⟨q, hq0⟩
      refine ⟨q', ?_, ?_⟩
      · rw [hr]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hq1.le)
      · exact_mod_cast hq2
    · rintro ⟨q, hρq, hqt⟩
      exact lt_of_le_of_lt hρq (WithTop.coe_lt_coe.mpr hqt)
  rw [hset]
  exact MeasurableSet.iUnion fun q : ℚ≥0 =>
    ((𝓕.le (q : ℝ≥0)) _ (hρ.measurableSet_le (q : ℝ≥0))).prod measurableSet_Ioi

/-- The region up to a stopping time is product-measurable. -/
lemma measurableSet_le_stoppingTime {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1} := by
  have hset : {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1} =
      {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)}ᶜ := by
    ext p
    change (p.2 : WithTop ℝ≥0) ≤ ρ p.1 ↔ ¬ (ρ p.1 < (p.2 : WithTop ℝ≥0))
    exact not_lt.symm
  rw [hset]
  exact (measurableSet_lt_stoppingTime hρ).compl

/-- The rectangles that generate the predictable σ-field form a π-system. -/
lemma isPiSystem_predictable_rectangles (𝓕 : Filtration ℝ≥0 m) :
    IsPiSystem ({B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}) := by
  rintro B (⟨A1, hA1, rfl⟩ | ⟨s1, A1, hA1, rfl⟩) C (⟨A2, hA2, rfl⟩ | ⟨s2, A2, hA2, rfl⟩)
  · intro _
    refine Set.mem_union_left _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨A1 ∩ A2, hA1.inter hA2, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and]
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨s2, A1 ∩ A2, ?_, ?_⟩
    · exact ((𝓕.mono (by positivity : (0 : ℝ≥0) ≤ s2) A1 hA1).inter hA2)
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
      tauto
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨s1, A1 ∩ A2, ?_, ?_⟩
    · exact (hA1.inter ((𝓕.mono (by positivity : (0 : ℝ≥0) ≤ s1) A2 hA2)))
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
      tauto
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨max s1 s2, A1 ∩ A2, ?_, ?_⟩
    · exact ((𝓕.mono (le_max_left s1 s2) A1 hA1).inter (𝓕.mono (le_max_right s1 s2) A2 hA2))
    · ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨h1, hω1⟩, ⟨h2, hω2⟩⟩
        exact ⟨max_lt h1 h2, hω1, hω2⟩
      · rintro ⟨hmax, hω1, hω2⟩
        exact ⟨⟨(max_lt_iff.mp hmax).1, hω1⟩, ⟨(max_lt_iff.mp hmax).2, hω2⟩⟩

/-- The part of `(s, t]` before a time `ρ` is the interval between the stopped times. -/
lemma sep_Ioc_le_eq_Ioc_untopA {ρ : WithTop ℝ≥0} {s t : ℝ≥0} :
    {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ} =
      Set.Ioc (min (s : WithTop ℝ≥0) ρ).untopA (min (t : WithTop ℝ≥0) ρ).untopA := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨hsu, hut⟩, huρ⟩
    have hu_min : (u : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) ρ :=
      le_min (WithTop.coe_le_coe.mpr hut) huρ
    have hu : u ≤ (min (t : WithTop ℝ≥0) ρ).untopA := by
      rw [← WithTop.coe_le_coe, Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
      exact hu_min
    have hsρ : (s : WithTop ℝ≥0) < ρ :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hsu) huρ
    have hs : (min (s : WithTop ℝ≥0) ρ).untopA < u := by
      rw [← WithTop.coe_lt_coe, Kallenberg.Internal.StochasticCalculus.coe_untopA_min, min_eq_left hsρ.le]
      exact WithTop.coe_lt_coe.mpr hsu
    exact ⟨hs, hu⟩
  · rintro ⟨hsu, hut⟩
    have hu_min : (u : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) ρ := by
      rw [← Kallenberg.Internal.StochasticCalculus.coe_untopA_min, WithTop.coe_le_coe]
      exact hut
    have huρ : (u : WithTop ℝ≥0) ≤ ρ := (le_min_iff.mp hu_min).2
    have hmin : min (s : WithTop ℝ≥0) ρ < (u : WithTop ℝ≥0) := by
      rw [← Kallenberg.Internal.StochasticCalculus.coe_untopA_min, WithTop.coe_lt_coe]
      exact hsu
    have hs : s < u := by
      rcases min_lt_iff.mp hmin with h | h
      · exact WithTop.coe_lt_coe.mp h
      · exact False.elim ((not_lt_of_ge huρ) h)
    exact ⟨⟨hs, WithTop.coe_le_coe.mp (le_min_iff.mp hu_min).1⟩, huρ⟩

/-! ### Stopped increasing processes -/

/-- An increasing process stopped at an earlier time has a smaller terminal value. -/
lemma terminalValue_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0}
    (hστ : ∀ ω, σ ω ≤ τ ω) (ω : Ω) :
    terminalValue (stoppedProcess A σ) ω ≤ terminalValue (stoppedProcess A τ) ω := by
  unfold terminalValue
  refine iSup_le fun t => ?_
  have hmin : min (t : WithTop ℝ≥0) (σ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min_left _ (hστ ω)
  have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle_untop : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (τ ω)).untopA :=
    WithTop.untopA_mono (x := min (t : WithTop ℝ≥0) (τ ω))
      (y := min (t : WithTop ℝ≥0) (σ ω)) hnt hmin
  exact (ENNReal.ofReal_le_ofReal (hA.mono ω hle_untop)).trans
    (le_iSup (fun t => ENNReal.ofReal (stoppedProcess A τ t ω)) t)

/-- Stopping an increasing process earlier preserves integrability of its limit. -/
lemma hasIntegrableLimit_stoppedProcess_of_le {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω)
    (hint : HasIntegrableLimit P (stoppedProcess A τ)) :
    HasIntegrableLimit P (stoppedProcess A σ) := by
  exact lt_of_le_of_lt
    (lintegral_mono fun ω => terminalValue_stoppedProcess_mono hA hστ ω) hint

/-- Stopped values of an increasing process are monotone in deterministic time. -/
lemma stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stoppedProcess A ρ s ω ≤ stoppedProcess A ρ t ω := by
  have hmin : min (s : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
    min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
  have hnt : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  exact hA.mono ω (WithTop.untopA_mono hnt hmin)

/-- A stopped increasing process is nonnegative. -/
lemma stoppedProcess_nonneg {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : 0 ≤ stoppedProcess A ρ t ω := by
  have h := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ (min (t : WithTop ℝ≥0) (ρ ω)).untopA)
  simpa [hA.zero ω, stoppedProcess] using h

/-- A stopped value is integrable when the terminal value of the stopped process is integrable. -/
lemma integrable_stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hint : HasIntegrableLimit P (stoppedProcess A ρ)) (t : ℝ≥0) :
    Integrable (stoppedProcess A ρ t) P := by
  have hprog : IsStronglyProgressive 𝓕 A :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      hA.adapted.stronglyAdapted hA.isRightContinuous
  have hmeasM : Measurable (stoppedProcess A ρ t) :=
    (hprog.stronglyAdapted_stoppedProcess hρ t).measurable.mono (𝓕.le t) le_rfl
  have hnn : 0 ≤ᵐ[P] stoppedProcess A ρ t :=
    Filter.Eventually.of_forall fun ω => stoppedProcess_nonneg hA ρ t ω
  have hle : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A ρ t ω) ∂P ≤
      ∫⁻ ω, terminalValue (stoppedProcess A ρ) ω ∂P :=
    lintegral_mono fun ω => le_iSup (fun t => ENNReal.ofReal (stoppedProcess A ρ t ω)) t
  exact (lintegral_ofReal_ne_top_iff_integrable hmeasM.aestronglyMeasurable hnn).mp
    (ne_top_of_le_ne_top hint.ne hle)

/-! ### Mass processes -/

/-- The value at `t` of the mass process of a boundedly finite measure is the mass of `(0, t]`. -/
lemma ofReal_massProcess {ξ : Ω → Measure ℝ≥0} {ω : Ω} (hbf : (ξ ω).IsBoundedlyFinite) (t : ℝ≥0) :
    ENNReal.ofReal (massProcess ξ t ω) = ξ ω (Set.Ioc 0 t) :=
  ENNReal.ofReal_toReal (hbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)).ne

/-- The mass process of a random measure that has a compensator is adapted. -/
lemma adapted_massProcess_of_isTimeCompensator {ξ η : Ω → Measure ℝ≥0} (h : IsTimeCompensator 𝓕 P ξ η) :
    Adapted 𝓕 (massProcess ξ) := by
  have hEq : massProcess ξ = fun t ω ↦ (massProcess ξ t ω - massProcess η t ω) + massProcess η t ω := by
    funext t ω
    ring
  rw [hEq]
  exact fun t ↦ (h.isCompensator.isLocalMartingale.stronglyAdapted t).measurable.add
    (h.isCompensator.isIncreasingProcess.adapted t)

/-- A compensator, seen as a random measure on the half-line, is recovered from its mass process. -/
lemma pathMeasure_massProcess_compensator {ξ η : Ω → Measure ℝ≥0} (h : IsTimeCompensator 𝓕 P ξ η) (ω : Ω) :
    pathMeasure (fun s ↦ massProcess η s ω) = η ω :=
  (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess.2 η h.isTimeRandomMeasure
    h.isCompensator.isIncreasingProcess.adapted).2 ω

end Kallenberg.Internal.StochasticIntegrators
