/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.AtomLevels
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Semimartingales.OptionalCovariation
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
-- `import all` for the private `measurable_setLIntegral_le_of_isAdaptedMeasure`
import all Kallenberg.Internal.BrownianCalculus.MarkedCompensators
-- `import all` for the private `node_measurableSet_lt_time`
import all Kallenberg.Internal.Compensator.ContinuousMartingales
-- `import all` for the private `isLeftContinuous_indicator_lt_time`
import all Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Compensator.PredictableTimes
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Auxiliary results: Local square energy and compensation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.EnergyStops

open Kallenberg.Internal.LevyProcesses Kallenberg.Internal.Semimartingales

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The square energy of a measure `μ` on `ℝ₊ × (ℝᵈ \ {0})` up to the time `s`, truncated at radius
`r`. -/
noncomputable def energy (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (r : ℝ) (s : WithTop ℝ≥0) : ℝ≥0∞ :=
 ∫⁻ p in {p | (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r}, ‖p.2.val‖ₑ ^ 2 ∂μ

/-! ### Basic properties of the energy -/

/-- The energy is monotone in the time `s`. -/
theorem energy_mono_time {μ : Measure 𝐉} {r : ℝ} {s₁ s₂ : WithTop ℝ≥0} (h : s₁ ≤ s₂) :
    energy μ r s₁ ≤ energy μ r s₂ :=
  lintegral_mono_set fun _ hp ↦ ⟨hp.1.trans h, hp.2⟩

/-- The energy is monotone in the radius `r`. -/
theorem energy_mono_radius {μ : Measure 𝐉} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (s : WithTop ℝ≥0) :
    energy μ r₁ s ≤ energy μ r₂ s :=
  lintegral_mono_set fun _ hp ↦ ⟨hp.1, hp.2.trans h⟩

private lemma measurable_weight_set :
    MeasurableSet {p : 𝐉 | ‖p.2.val‖ ≤ (1 : ℝ)} := by
  have h2 : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
    continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  exact h2 measurableSet_Iic

private lemma measurable_weight_general (r : ℝ) :
    Measurable fun p : 𝐉 => (if ‖p.2.val‖ ≤ r then ‖p.2.val‖ₑ ^ 2 else 0) := by
  have hset : MeasurableSet {p : 𝐉 | ‖p.2.val‖ ≤ r} := by
    have h2 : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
      continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
    exact h2 measurableSet_Iic
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_enorm.comp (measurable_subtype_coe.comp measurable_snd)).pow_const 2

private lemma weight_le_one (p : 𝐉) :
    (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) ≤ (1 : ℝ≥0∞) := by
  split_ifs with h
  · calc ‖p.2.val‖ₑ ^ 2 = (ENNReal.ofReal ‖p.2.val‖) ^ 2 := by rw [ofReal_norm]
      _ = ENNReal.ofReal (‖p.2.val‖ ^ 2) := by rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) h)
      _ = 1 := by simp
  · exact zero_le

private lemma energy_eq_setLIntegral_weight (μ : Measure 𝐉) (s : WithTop ℝ≥0) :
    energy μ 1 s = ∫⁻ p in {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s},
      (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ := by
  rw [energy]
  have hset : MeasurableSet {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s} :=
    (WithTop.measurable_coe.comp measurable_fst) measurableSet_Iic
  have hset2 : MeasurableSet {p : 𝐉 | ‖p.2.val‖ ≤ (1 : ℝ)} := measurable_weight_set
  have hset' : MeasurableSet {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ (1 : ℝ)} :=
    hset.inter hset2
  conv_lhs => rw [← lintegral_indicator hset']
  conv_rhs => rw [← lintegral_indicator hset]
  congr 1
  funext p
  by_cases h1 : (p.1 : WithTop ℝ≥0) ≤ s
  · by_cases h2 : ‖p.2.val‖ ≤ (1 : ℝ)
    · have hp : p ∈ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s ∧ ‖q.2.val‖ ≤ (1 : ℝ)} := ⟨h1, h2⟩
      have hp' : p ∈ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s} := h1
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      simp only [h2, ite_true]
    · have hp : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s ∧ ‖q.2.val‖ ≤ (1 : ℝ)} := fun h => h2 h.2
      have hp' : p ∈ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s} := h1
      rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hp']
      simp only [h2, ite_false]
  · have hp : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s ∧ ‖q.2.val‖ ≤ (1 : ℝ)} := fun h => h1 h.1
    have hp' : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s} := h1
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']

private lemma energy_eq_lintegral (μ : Measure 𝐉) (r : ℝ) (s : WithTop ℝ≥0) :
    energy μ r s = ∫⁻ p : 𝐉,
      (if (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ := by
  rw [energy]
  have hset : MeasurableSet {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r} := by
    have h1 : Measurable fun p : 𝐉 => (p.1 : WithTop ℝ≥0) :=
      WithTop.measurable_coe.comp measurable_fst
    have h2 : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
      continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
    exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
  rw [← lintegral_indicator hset]
  congr 1
  funext p
  by_cases hp : (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r
  · have hmem : p ∈ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s ∧ ‖q.2.val‖ ≤ r} := hp
    rw [Set.indicator_of_mem hmem, ite_eq_left hp]
  · have hmem : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ s ∧ ‖q.2.val‖ ≤ r} := hp
    rw [Set.indicator_of_notMem hmem, ite_eq_right hp]

private lemma energy_zero_time {μ : Measure 𝐉} (h0 : μ ({0} ×ˢ Set.univ) = 0) (r : ℝ) :
    energy μ r ((0 : ℝ≥0) : WithTop ℝ≥0) = 0 := by
  rw [energy]
  have hsub : {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) ∧
      ‖p.2.val‖ ≤ r} ⊆ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) := by
    intro p hp
    have h1 : p.1 = 0 := le_antisymm (WithTop.coe_le_coe.1 hp.1) zero_le
    exact ⟨h1, trivial⟩
  have hzero := Measure.restrict_eq_zero.2 (measure_mono_null hsub h0)
  rw [hzero, lintegral_zero_measure]

/-! ### Right continuity of the cumulative energy -/

private lemma isRightContinuous_setLIntegral_Iic {K : Type*} [MeasurableSpace K]
    (μ : Measure (ℝ≥0 × K)) (f : ℝ≥0 × K → ℝ≥0∞) (hf : Measurable f)
    (hfin : ∀ t : ℝ≥0, ∫⁻ p in {q : ℝ≥0 × K | q.1 ≤ t}, f p ∂μ < ∞) :
    IsRightContinuous fun t : ℝ≥0 => ∫⁻ p in {q : ℝ≥0 × K | q.1 ≤ t}, f p ∂μ := by
  intro t0
  rw [ContinuousWithinAt]
  let l : Filter ℝ≥0 := 𝓝[>] t0
  have hset (t : ℝ≥0) : MeasurableSet {q : ℝ≥0 × K | q.1 ≤ t} := measurable_fst measurableSet_Iic
  have hmeas (t : ℝ≥0) : Measurable ({q : ℝ≥0 × K | q.1 ≤ t}.indicator f) :=
    hf.indicator (hset t)
  have h := MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := l)
    (bound := ({q : ℝ≥0 × K | q.1 ≤ t0 + 1}.indicator f))
    (F := fun t : ℝ≥0 => ({q : ℝ≥0 × K | q.1 ≤ t}.indicator f))
    (f := ({q : ℝ≥0 × K | q.1 ≤ t0}.indicator f))
    (Eventually.of_forall hmeas)
    (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t0 < t0 + 1 by simp))] with t ht
      filter_upwards with p
      by_cases hp : p.1 ≤ t
      · have hpt : p.1 ≤ t0 + 1 := hp.trans ht.le
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, hpt, ite_true, le_refl]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hp, ite_false]
        exact zero_le)
    (by
      rw [lintegral_indicator (hset (t0 + 1))]
      exact (hfin (t0 + 1)).ne)
    (Eventually.of_forall fun p => by
      by_cases hp : p.1 ≤ t0
      · have hEq : ∀ᶠ t in l, ({q : ℝ≥0 × K | q.1 ≤ t}.indicator f) p =
            ({q : ℝ≥0 × K | q.1 ≤ t0}.indicator f) p := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htv : p.1 ≤ t := hp.trans ht.le
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, htv, hp, ite_true]
        exact tendsto_const_nhds.congr' (hEq.mono fun t ht => ht.symm)
      · have hp' : t0 < p.1 := lt_of_not_ge hp
        have hmem : Set.Iio p.1 ∈ l := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp')
        have hEq : ∀ᶠ t in l, ({q : ℝ≥0 × K | q.1 ≤ t}.indicator f) p =
            ({q : ℝ≥0 × K | q.1 ≤ t0}.indicator f) p := by
          filter_upwards [hmem] with t ht
          have htv : ¬ (p.1 ≤ t) := not_le.2 ht
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, htv, hp, ite_false]
        exact tendsto_const_nhds.congr' (hEq.mono fun t ht => ht.symm))
  simpa only [lintegral_indicator (hset _)] using h

private lemma isRightContinuous_energy_one (μ : Measure 𝐉)
    (hfin : ∀ t : ℝ≥0, energy μ 1 t < ∞) :
    IsRightContinuous fun t : ℝ≥0 => energy μ 1 t := by
  have hEq (t : ℝ≥0) : energy μ 1 t =
      ∫⁻ p in {q : 𝐉 | q.1 ≤ t},
        (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ := by
    simpa only [WithTop.coe_le_coe] using energy_eq_setLIntegral_weight μ (t : WithTop ℝ≥0)
  have h := isRightContinuous_setLIntegral_Iic (K := JumpVector 𝐄) μ
    (fun p => if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) (measurable_weight_general 1)
    (fun t => by rw [← hEq t]; exact hfin t)
  have hfun : (fun t : ℝ≥0 => ∫⁻ p in {q : 𝐉 | q.1 ≤ t},
      (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ) =
      fun t : ℝ≥0 => energy μ 1 t := funext fun t => (hEq t).symm
  rwa [hfun] at h

/-! ### Energy of a jump point measure -/

private lemma tsum_sum_fin_comm {α : Type*} {n : ℕ} (f : α → Fin n → ℝ≥0∞) :
    ∑' s : α, ∑ i : Fin n, f s i = ∑ i : Fin n, ∑' s : α, f s i := by
  rw [← tsum_fintype (L := .unconditional (Fin n)) (f := fun i => ∑' s : α, f s i)]
  conv_lhs => congr; ext s; rw [← tsum_fintype (L := .unconditional (Fin n)) (f := fun i => f s i)]
  exact ENNReal.tsum_comm

private lemma tsum_support_le_Iic {E : Type*} [NormedAddCommGroup E] (x : ℝ≥0 → E) (t : ℝ≥0) :
    (∑' s : {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0},
        (if (s : ℝ≥0) ≤ t then ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 else 0))
      ≤ ∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 := by
  have h1 : (∑' s : {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0},
        (if (s : ℝ≥0) ≤ t then ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 else 0))
      = ∑' s : ℝ≥0, ({s : ℝ≥0 | 0 < s ∧ pathJump x s ≠ 0}.indicator
          (fun s => if s ≤ t then ‖pathJump x s‖ₑ ^ 2 else 0) s) :=
    tsum_subtype {s : ℝ≥0 | 0 < s ∧ pathJump x s ≠ 0}
      (fun s => if s ≤ t then ‖pathJump x s‖ₑ ^ 2 else 0)
  have h2 : (∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2)
      = ∑' s : ℝ≥0, (Set.Iic t).indicator (fun s => ‖pathJump x s‖ₑ ^ 2) s :=
    tsum_subtype (Set.Iic t) (fun s => ‖pathJump x s‖ₑ ^ 2)
  rw [h1, h2]
  refine ENNReal.tsum_le_tsum fun s => ?_
  by_cases hA : s ∈ ({s : ℝ≥0 | 0 < s ∧ pathJump x s ≠ 0} : Set ℝ≥0)
  · rw [Set.indicator_of_mem hA]
    by_cases ht : s ≤ t
    · have hmem : s ∈ Set.Iic t := ht
      rw [ite_eq_left ht, Set.indicator_of_mem hmem]
    · have hmem : s ∉ Set.Iic t := ht
      rw [ite_eq_right ht, Set.indicator_of_notMem hmem]
  · rw [Set.indicator_of_notMem hA]
    exact zero_le

private lemma measurable_fst_le_and_norm_le (t : ℝ≥0) :
    MeasurableSet {p : 𝐉 | p.1 ≤ t ∧ ‖p.2.val‖ ≤ (1 : ℝ)} := by
  have h1 : Measurable fun p : 𝐉 => p.1 := measurable_fst
  have h2 : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
    continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)

private lemma measurable_indicator_mark (t : ℝ≥0) :
    Measurable fun p : 𝐉 =>
      (if p.1 ≤ t ∧ ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) := by
  refine Measurable.ite (measurable_fst_le_and_norm_le t) ?_ measurable_const
  exact (measurable_enorm.comp (measurable_subtype_coe.comp measurable_snd)).pow_const 2

private lemma energy_jumpPointMeasure_le_tsum (x : ℝ≥0 → 𝐄) (t : ℝ≥0) :
    energy (jumpPointMeasure x) 1 t ≤ ∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 := by
  have hmeas := measurable_indicator_mark (d := d) t
  have h1 : energy (jumpPointMeasure x) 1 t =
      ∫⁻ p : 𝐉, (if p.1 ≤ t ∧ ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0)
        ∂jumpPointMeasure x := by
    rw [energy]
    simp only [WithTop.coe_le_coe]
    rw [← lintegral_indicator (measurable_fst_le_and_norm_le t)]
    congr 1
    funext p
    by_cases hp : p ∈ {p : 𝐉 | p.1 ≤ t ∧ ‖p.2.val‖ ≤ (1 : ℝ)}
    · rw [Set.indicator_of_mem hp]
      simp only [Set.mem_ofPred_eq] at hp
      rw [ite_eq_left hp]
    · rw [Set.indicator_of_notMem hp]
      have hp' : ¬ (p.1 ≤ t ∧ ‖p.2.val‖ ≤ (1 : ℝ)) := hp
      rw [ite_eq_right hp']
  rw [h1, lintegral_jumpPointMeasure hmeas]
  refine le_trans (ENNReal.tsum_le_tsum fun s => ?_) (tsum_support_le_Iic x t)
  change (if (s : ℝ≥0) ≤ t ∧ ‖pathJump x (s : ℝ≥0)‖ ≤ (1 : ℝ) then ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 else 0)
      ≤ (if (s : ℝ≥0) ≤ t then ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 else 0)
  by_cases ht : (s : ℝ≥0) ≤ t
  · simp only [ht, ite_true]
    split_ifs with hnorm
    · exact le_rfl
    · exact zero_le
  · simp [ht]

private lemma energy_jumpPointMeasure_le_sum
    (x : ℝ≥0 → 𝐄) (hx : IsCadlag x) (t : ℝ≥0) (Q : Fin d → ℝ)
    (hsum : ∀ i, Summable fun s : Set.Iic t ↦ (pathJump (fun r ↦ x r i) (s : ℝ≥0)) ^ 2)
    (hle : ∀ i, ∑' s : Set.Iic t, (pathJump (fun r ↦ x r i) (s : ℝ≥0)) ^ 2 ≤ Q i) :
    energy (jumpPointMeasure x) 1 t ≤ ∑ i, ENNReal.ofReal (Q i) := by
  refine le_trans (energy_jumpPointMeasure_le_tsum x t) ?_
  calc (∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2)
      = ∑' s : Set.Iic t, ENNReal.ofReal (‖pathJump x (s : ℝ≥0)‖ ^ 2) := by
        refine tsum_congr fun s => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ∑' s : Set.Iic t, ENNReal.ofReal (∑ i : Fin d, ((pathJump x (s : ℝ≥0)).ofLp i) ^ 2) := by
        refine tsum_congr fun s => ?_
        rw [EuclideanSpace.real_norm_sq_eq]
      _ = ∑' s : Set.Iic t, ∑ i : Fin d, ENNReal.ofReal (((pathJump x (s : ℝ≥0)).ofLp i) ^ 2) := by
        refine tsum_congr fun s => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      _ = ∑ i : Fin d, ∑' s : Set.Iic t, ENNReal.ofReal (((pathJump x (s : ℝ≥0)).ofLp i) ^ 2) := by
        exact tsum_sum_fin_comm (α := Set.Iic t)
          (fun s i => ENNReal.ofReal (((pathJump x (s : ℝ≥0)).ofLp i) ^ 2))
      _ = ∑ i : Fin d, ENNReal.ofReal (∑' s : Set.Iic t, (pathJump (fun r ↦ x r i) (s : ℝ≥0)) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_congr (fun s => by rw [pathJump_apply_coord hx])]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => sq_nonneg _) (hsum i)]
      _ ≤ ∑ i : Fin d, ENNReal.ofReal (Q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact ENNReal.ofReal_le_ofReal (hle i)

/-! ### Overshoot at a level time -/

private lemma iUnion_rat_Iic_eq_Iio {r : ℝ≥0} :
    (⋃ q : {q : ℚ≥0 // (q : ℝ≥0) < r}, {p : 𝐉 | p.1 ≤ (q.1 : ℝ≥0)}) =
      {p : 𝐉 | p.1 < r} := by
  ext p
  rw [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq⟩
    simp only [Set.mem_ofPred_eq] at hq
    exact hq.trans_lt q.2
  · intro hp
    have hpR : (p.1 : ℝ) < (r : ℝ) := by exact_mod_cast hp
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hpR
    have hq0 : (0 : ℚ) ≤ q := by
      exact_mod_cast (show (0 : ℝ) ≤ (p.1 : ℝ) by positivity).trans_lt hq1 |>.le
    refine ⟨⟨⟨q, hq0⟩, ?_⟩, ?_⟩
    · have hq2'' : ((⟨q, hq0⟩ : ℚ≥0) : ℝ) < (r : ℝ) := by simpa using hq2
      exact_mod_cast hq2''
    · simp only [Set.mem_ofPred_eq]
      have hq1'' : (p.1 : ℝ) ≤ ((⟨q, hq0⟩ : ℚ≥0) : ℝ) := by simpa using hq1.le
      exact_mod_cast hq1''

private lemma energy_at_debut_le_add_one
    {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω} {μ : Measure 𝐉}
    (hS : ∀ t, S t ω = (energy μ 1 t).toReal)
    (hfin : ∀ t : ℝ≥0, energy μ 1 t < ∞)
    (hmono : Monotone fun t : ℝ≥0 => S t ω)
    (hrc : IsRightContinuous fun t : ℝ≥0 => S t ω)
    (hfib : ∀ t : ℝ≥0, μ ({t} ×ˢ Set.univ) ≤ 1)
    {L : ℝ}
    {r : ℝ≥0} (hd : debut {p : ℝ≥0 × Ω | L ≤ S p.1 p.2} ω = (r : WithTop ℝ≥0)) :
    energy μ 1 (r : WithTop ℝ≥0) ≤ ENNReal.ofReal L + 1 := by
  let f : 𝐉 → ℝ≥0∞ := fun p => if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0
  have hE : energy μ 1 (r : WithTop ℝ≥0) = ∫⁻ p in {q : 𝐉 | q.1 ≤ r}, f p ∂μ := by
    rw [energy_eq_setLIntegral_weight]
    congr 1
    ext p
    simp only [WithTop.coe_le_coe]
  rw [hE]
  have hsplit : ∫⁻ p in {q : 𝐉 | q.1 ≤ r}, f p ∂μ =
      ∫⁻ p in {q : 𝐉 | q.1 < r}, f p ∂μ + ∫⁻ p in {q : 𝐉 | q.1 = r}, f p ∂μ := by
    have hunion : {q : 𝐉 | q.1 ≤ r} = {q : 𝐉 | q.1 < r} ∪ {q : 𝐉 | q.1 = r} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact le_iff_lt_or_eq
    have hdisj : Disjoint ({q : 𝐉 | q.1 < r} : Set 𝐉) {q : 𝐉 | q.1 = r} := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [Set.mem_ofPred_eq] at hp1 hp2
      exact hp1.ne hp2
    have hmeas_eq : MeasurableSet {q : 𝐉 | q.1 = r} :=
      measurable_fst (measurableSet_singleton r)
    rw [hunion, Measure.restrict_union hdisj hmeas_eq, lintegral_add_measure]
  rw [hsplit]
  have hfirst : ∫⁻ p in {q : 𝐉 | q.1 < r}, f p ∂μ ≤ ENNReal.ofReal L := by
    by_cases hr : r = 0
    · subst hr
      have hempty : {q : 𝐉 | q.1 < (0 : ℝ≥0)} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact zero_le
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    · have hunion := iUnion_rat_Iic_eq_Iio (d := d) (r := r)
      rw [← hunion]
      have hdir : Directed (fun x1 x2 => x1 ⊆ x2)
          (fun q : {q : ℚ≥0 // (q : ℝ≥0) < r} => {p : 𝐉 | p.1 ≤ (q.1 : ℝ≥0)}) := by
        intro q1 q2
        let q3 : ℚ≥0 := max q1.1 q2.1
        have hq3 : (q3 : ℝ≥0) < r := by
          have h : ((q3 : ℚ≥0) : ℝ≥0) = max (q1.1 : ℝ≥0) (q2.1 : ℝ≥0) := by
            simp [q3]
          rw [h]
          exact max_lt q1.2 q2.2
        refine ⟨⟨q3, hq3⟩, ?_, ?_⟩
        · intro p hp
          simp only [Set.mem_ofPred_eq] at hp ⊢
          exact hp.trans (by exact_mod_cast le_max_left q1.1 q2.1)
        · intro p hp
          simp only [Set.mem_ofPred_eq] at hp ⊢
          exact hp.trans (by exact_mod_cast le_max_right q1.1 q2.1)
      rw [setLIntegral_iUnion_of_directed f hdir]
      refine iSup_le fun q => ?_
      have hq1R : (q.1 : ℝ≥0) < r := q.2
      have hEqEnergy : ∫⁻ p in {p : 𝐉 | p.1 ≤ (q.1 : ℝ≥0)}, f p ∂μ =
          energy μ 1 ((q.1 : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [f]
        rw [energy_eq_setLIntegral_weight]
        congr 1
        ext p
        simp only [WithTop.coe_le_coe]
      rw [hEqEnergy]
      have hnotle : ¬ (↑r : WithTop ℝ≥0) ≤ ((q.1 : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [WithTop.coe_le_coe, not_le]
        exact hq1R
      have hlt : ¬ L ≤ S (q.1 : ℝ≥0) ω := by
        rw [← debut_level_le_iff hmono hrc L (q.1 : ℝ≥0)]
        simpa only [hd] using hnotle
      have hSlt : S (q.1 : ℝ≥0) ω < L := lt_of_not_ge hlt
      have hEq : energy μ 1 ((q.1 : ℝ≥0) : WithTop ℝ≥0) =
          ENNReal.ofReal (S (q.1 : ℝ≥0) ω) := by
        rw [hS (q.1 : ℝ≥0), ENNReal.ofReal_toReal (hfin (q.1 : ℝ≥0)).ne]
      rw [hEq]
      exact ENNReal.ofReal_le_ofReal hSlt.le
  have hsecond : ∫⁻ p in {q : 𝐉 | q.1 = r}, f p ∂μ ≤ 1 := by
    calc ∫⁻ p in {q : 𝐉 | q.1 = r}, f p ∂μ
        ≤ ∫⁻ p in {q : 𝐉 | q.1 = r}, (1 : ℝ≥0∞) ∂μ :=
          setLIntegral_mono measurable_const fun p _ => weight_le_one p
      _ = μ {q : 𝐉 | q.1 = r} := by simp
      _ = μ ({r} ×ˢ (Set.univ : Set (JumpVector 𝐄))) := by
          congr 1
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      _ ≤ 1 := hfib r
  calc ∫⁻ p in {q : 𝐉 | q.1 < r}, f p ∂μ + ∫⁻ p in {q : 𝐉 | q.1 = r}, f p ∂μ
      ≤ ENNReal.ofReal L + 1 := add_le_add hfirst hsecond

/-! ### Predictability of intervals through stopping times -/

section Predictability

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurable_predictable_stoppingTime_le_indicator
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ≥0∞) else 0 := by
  let J : ℝ≥0 → Ω → ℝ := fun t ω => if τ ω < (t : WithTop ℝ≥0) then 1 else 0
  have hJad : StronglyAdapted 𝓕 J := fun t => by
    have hset : MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0)} :=
      Kallenberg.Internal.Compensator.node_measurableSet_lt_time hτ t
    have hEq : J t = {ω | τ ω < (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      simp only [J, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hEq]
    exact stronglyMeasurable_const.indicator hset
  have hJpred : IsStronglyPredictable 𝓕 J :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hJad
      fun ω => Kallenberg.Internal.Semimartingales.isLeftContinuous_indicator_lt_time (τ ω)
  have hJmeas : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => J p.1 p.2 := by
    change Measurable[𝓕.predictable] (Function.uncurry J)
    exact hJpred.measurable
  have hEq : (fun p : ℝ≥0 × Ω => if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ≥0∞) else 0) =
      fun p : ℝ≥0 × Ω => (1 : ℝ≥0∞) - ENNReal.ofReal (J p.1 p.2) := by
    funext p
    by_cases hp : (p.1 : WithTop ℝ≥0) ≤ τ p.2
    · have hnot : ¬ τ p.2 < (p.1 : WithTop ℝ≥0) := not_lt.2 hp
      simp only [J]
      rw [ite_eq_left hp, ite_eq_right hnot]
      simp
    · have hlt : τ p.2 < (p.1 : WithTop ℝ≥0) := lt_of_not_ge hp
      simp only [J]
      rw [ite_eq_right hp, ite_eq_left hlt]
      simp
  rw [hEq]
  exact measurable_const.sub (ENNReal.measurable_ofReal.comp hJmeas)

private lemma isPredictableOnMarks_weight :
    IsPredictableOnMarks 𝓕 (S := JumpVector (EuclideanSpace ℝ (Fin d))) (E := ℝ≥0∞)
      (fun _ _ x => if ‖x.val‖ ≤ (1 : ℝ) then ‖x.val‖ₑ ^ 2 else 0) := by
  have hW : Measurable fun x : JumpVector 𝐄 =>
      (if ‖x.val‖ ≤ (1 : ℝ) then ‖x.val‖ₑ ^ 2 else 0) := by
    have hset : MeasurableSet {x : JumpVector 𝐄 | ‖x.val‖ ≤ (1 : ℝ)} := by
      have h2 : Measurable fun x : JumpVector 𝐄 => ‖x.val‖ :=
        continuous_norm.measurable.comp measurable_subtype_coe
      exact h2 measurableSet_Iic
    refine Measurable.ite hset ?_ measurable_const
    exact (measurable_enorm.comp measurable_subtype_coe).pow_const 2
  change Measurable[𝓕.predictable.prod inferInstance]
    (fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
      if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0)
  exact hW.comp measurable_snd

private lemma isPredictableOnMarks_stopped_energy_indicator
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableOnMarks 𝓕 (S := JumpVector (EuclideanSpace ℝ (Fin d)))
      (fun t ω x => if (t : WithTop ℝ≥0) ≤ τ ω ∧ ‖x.val‖ ≤ (1 : ℝ) then ‖x.val‖ₑ ^ 2 else 0) := by
  have hI : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ≥0∞) else 0 :=
    measurable_predictable_stoppingTime_le_indicator hτ
  have hW : Measurable fun x : JumpVector 𝐄 =>
      if ‖x.val‖ ≤ (1 : ℝ) then ‖x.val‖ₑ ^ 2 else 0 := by
    have hset : MeasurableSet {x : JumpVector 𝐄 | ‖x.val‖ ≤ (1 : ℝ)} := by
      have h2 : Measurable fun x : JumpVector 𝐄 => ‖x.val‖ :=
        continuous_norm.measurable.comp measurable_subtype_coe
      exact h2 measurableSet_Iic
    refine Measurable.ite hset ?_ measurable_const
    exact (measurable_enorm.comp measurable_subtype_coe).pow_const 2
  have hEq : (fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
      if (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) =
      fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
        (if (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 then (1 : ℝ≥0∞) else 0) *
          (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) := by
    funext p
    by_cases h1 : (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2
    · by_cases h2 : ‖p.2.val‖ ≤ (1 : ℝ)
      · simp only [h1, h2, and_self, ite_true, one_mul]
      · simp only [h1, h2, and_false, ite_false, mul_zero]
    · by_cases h2 : ‖p.2.val‖ ≤ (1 : ℝ)
      · simp only [h1, h2, false_and, ite_false, zero_mul]
      · simp only [h1, h2, false_and, ite_false, zero_mul]
  change Measurable[𝓕.predictable.prod inferInstance]
    (fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
      if (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2 ∧ ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0)
  rw [hEq]
  exact (hI.comp measurable_fst).mul (hW.comp measurable_snd)

end Predictability

/-! ### Transfer of stopped energy via the compensator -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

private lemma lintegral_energy_one_eq_of_isCompensatorMeasure
    (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, energy (ξ ω) 1 (τ ω) ∂P = ∫⁻ ω, energy (ν ω) 1 (τ ω) ∂P := by
  have hV := isPredictableOnMarks_stopped_energy_indicator (d := d) (𝓕 := 𝓕) hτ
  have h := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hf hc hV
  simpa only [markedLIntegral, energy_eq_lintegral] using h

end Transfer

/-! ### Adaptedness of the cumulative energy -/

section Cumulative

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurable_energy_fixed_time {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : IsMarkedRandomMeasure μ) (had : IsAdaptedMeasure 𝓕 μ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => energy (μ ω) 1 t := by
  have h := Kallenberg.Internal.BrownianCalculus.measurable_setLIntegral_le_of_isAdaptedMeasure
    (𝓕 := 𝓕) (K := JumpVector 𝐄) hμ had
    (F := fun _ _ x => if ‖x.val‖ ≤ (1 : ℝ) then ‖x.val‖ₑ ^ 2 else 0)
    (isPredictableOnMarks_weight (d := d) (𝓕 := 𝓕)) t
  have hEq : (fun ω => ∫⁻ p in {q : ℝ≥0 × JumpVector 𝐄 | q.1 ≤ t},
      (if ‖p.2.val‖ ≤ (1 : ℝ) then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ ω) =
      fun ω => energy (μ ω) 1 t := by
    funext ω
    simpa only [WithTop.coe_le_coe] using (energy_eq_setLIntegral_weight (μ ω) (t : WithTop ℝ≥0)).symm
  rwa [hEq] at h

end Cumulative

/-! ### Cumulative energy, level stops, and finiteness -/

section StopsConstruction

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The cumulative energy modified to vanish outside a set `G`. -/
private noncomputable def cleanedCumulative (μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then (energy (μ ω) 1 t).toReal else 0

private lemma adapted_cleanedCumulative (hf : 𝓕.IsCompleteFor P) {G : Set Ω} (hG : P Gᶜ = 0)
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : IsMarkedRandomMeasure μ) (had : IsAdaptedMeasure 𝓕 μ) :
    Adapted 𝓕 (cleanedCumulative μ G) := by
  classical
  have hGmeas : MeasurableSet[𝓕 0] G := by
    have hcompl : MeasurableSet[𝓕 0] Gᶜ := hf.measurableSet_of_null 0 Gᶜ hG
    simpa using hcompl.compl
  intro t
  have hbase : Measurable[𝓕 t] fun ω => (energy (μ ω) 1 t).toReal :=
    ENNReal.measurable_toReal.comp (measurable_energy_fixed_time hμ had t)
  have hEq : cleanedCumulative μ G t = G.indicator (fun ω => (energy (μ ω) 1 t).toReal) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [cleanedCumulative, Set.indicator, hω]
  rw [hEq]
  exact hbase.indicator (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hGmeas)

private lemma monotone_cleanedCumulative {G : Set Ω}
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hfin : ∀ ω ∈ G, ∀ t : ℝ≥0, energy (μ ω) 1 t < ∞) :
    ∀ ω, Monotone fun t : ℝ≥0 => cleanedCumulative μ G t ω := by
  classical
  intro ω
  by_cases hω : ω ∈ G
  · have hval : ∀ t : ℝ≥0, cleanedCumulative μ G t ω = (energy (μ ω) 1 t).toReal := by
      intro t; simp [cleanedCumulative, hω]
    simp only [hval]
    intro s t hst
    exact ENNReal.toReal_mono (hfin ω hω t).ne (energy_mono_time (WithTop.coe_le_coe.2 hst))
  · have hval : ∀ t : ℝ≥0, cleanedCumulative μ G t ω = (0 : ℝ) := by
      intro t; simp [cleanedCumulative, hω]
    simp only [hval]
    exact monotone_const

private lemma rightContinuous_cleanedCumulative {G : Set Ω}
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hfin : ∀ ω ∈ G, ∀ t : ℝ≥0, energy (μ ω) 1 t < ∞) :
    ∀ ω, IsRightContinuous fun t : ℝ≥0 => cleanedCumulative μ G t ω := by
  classical
  intro ω
  by_cases hω : ω ∈ G
  · have hfun : (fun t : ℝ≥0 => cleanedCumulative μ G t ω) =
        fun t : ℝ≥0 => (energy (μ ω) 1 t).toReal := by
      funext t; simp [cleanedCumulative, hω]
    rw [hfun]
    intro t0
    rw [ContinuousWithinAt]
    have hE : Tendsto (fun t : ℝ≥0 => energy (μ ω) 1 t) (𝓝[>] t0)
        (𝓝 (energy (μ ω) 1 t0)) := isRightContinuous_energy_one (μ ω) (hfin ω hω) t0
    have hnev : ∀ t : ℝ≥0, energy (μ ω) 1 t ≠ ⊤ := fun t => (hfin ω hω t).ne
    exact (ENNReal.tendsto_toReal_iff (fi := 𝓝[>] t0) hnev (hfin ω hω t0).ne).2 hE
  · have hfun : (fun t : ℝ≥0 => cleanedCumulative μ G t ω) = fun _ => (0 : ℝ) := by
      funext t; simp [cleanedCumulative, hω]
    rw [hfun]
    exact continuous_const.isRightContinuous

private lemma zero_cleanedCumulative {G : Set Ω}
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : IsMarkedRandomMeasure μ) (ω : Ω) :
    cleanedCumulative μ G 0 ω = 0 := by
  classical
  by_cases hω : ω ∈ G
  · simp only [cleanedCumulative, hω, ite_true,
      energy_zero_time (hμ.measure_zero ω) 1, ENNReal.toReal_zero]
  · simp [cleanedCumulative, hω]

private lemma isStoppingTime_debut_level {S : ℝ≥0 → Ω → ℝ} (hSad : Adapted 𝓕 S)
    (hmono : ∀ ω, Monotone fun t : ℝ≥0 => S t ω)
    (hrc : ∀ ω, IsRightContinuous fun t : ℝ≥0 => S t ω) (c : ℝ) :
    IsStoppingTime 𝓕 (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2}) := by
  intro t
  have hEq : {ω | debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω ≤ (t : WithTop ℝ≥0)} =
      {ω | c ≤ S t ω} := by
    ext ω
    exact debut_level_le_iff (hmono ω) (hrc ω) c t
  rw [hEq]
  exact (hSad t) measurableSet_Ici

private lemma capped_debut_monotone {S : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    Monotone fun n : ℕ =>
      min (debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
  intro n m hnm
  have hsub : {p : ℝ≥0 × Ω | ((m : ℝ) + 1) ≤ S p.1 p.2} ⊆
      {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} := by
    intro p hp
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact hnm'.trans hp
  have hD : debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω ≤
      debut {p : ℝ≥0 × Ω | ((m : ℝ) + 1) ≤ S p.1 p.2} ω := by
    rw [debut, debut]
    exact sInf_le_sInf (Set.image_mono fun t ht => hsub ht)
  exact min_le_min hD ((WithTop.coe_le_coe.2 (by exact_mod_cast hnm : (n : ℝ≥0) ≤ (m : ℝ≥0))))

private lemma tendsto_capped_debut {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hmono : Monotone fun t : ℝ≥0 => S t ω)
    (hrc : IsRightContinuous fun t : ℝ≥0 => S t ω) :
    Tendsto (fun n : ℕ =>
      min (debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω) ((n : ℝ≥0) : WithTop ℝ≥0))
      atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro t
  obtain ⟨N1, hN1⟩ := exists_nat_gt (S t ω)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((t : ℝ))
  let N : ℕ := max N1 N2 + 1
  have hSN : S t ω < (N : ℝ) + 1 := by
    have hle : (N1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_left N1 N2).trans (Nat.le_succ _)
    have hlt : S t ω < (N : ℝ) := lt_of_lt_of_le hN1 hle
    linarith
  have htN : t < (N : ℝ≥0) := by
    have hle : (N2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N1 N2).trans (Nat.le_succ _)
    have hlt : (t : ℝ) < (N : ℝ) := lt_of_lt_of_le hN2 hle
    exact_mod_cast hlt
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hSn : S t ω < (n : ℝ) + 1 := by
    have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htn : t < (n : ℝ≥0) := lt_of_lt_of_le htN (by exact_mod_cast hn)
  have hnot : ¬ (((n : ℝ) + 1) ≤ S t ω) := not_le.2 hSn
  have hnotD : ¬ (debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω ≤ (t : WithTop ℝ≥0)) := by
    rw [debut_level_le_iff hmono hrc ((n : ℝ) + 1) t]
    exact hnot
  have hDgt : (t : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω :=
    lt_of_not_ge hnotD
  have hngt : (t : WithTop ℝ≥0) < ((n : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 htn
  exact lt_min hDgt hngt

private lemma energy_at_capped_debut_le
    {S : ℝ≥0 → Ω → ℝ} {ω : Ω} {μ : Measure 𝐉}
    (hS : ∀ t : ℝ≥0, S t ω = (energy μ 1 t).toReal)
    (hfin : ∀ t : ℝ≥0, energy μ 1 t < ∞)
    (hmono : Monotone fun t : ℝ≥0 => S t ω)
    (hrc : IsRightContinuous fun t : ℝ≥0 => S t ω)
    (hfib : ∀ t : ℝ≥0, μ ({t} ×ˢ Set.univ) ≤ 1)
    (n : ℕ) :
    energy μ 1 (min (debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ S p.1 p.2} ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ≤
      ENNReal.ofReal ((n : ℝ) + 1) + 1 := by
  let L : ℝ := (n : ℝ) + 1
  let d : WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | L ≤ S p.1 p.2} ω
  by_cases hdn : d ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
  · have hdtop : d < ⊤ := lt_of_le_of_lt hdn (WithTop.coe_lt_top (n : ℝ≥0))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hdtop.ne
    have hτ : min d ((n : ℝ≥0) : WithTop ℝ≥0) = d := min_eq_left hdn
    rw [hτ]
    have hd : debut {p : ℝ≥0 × Ω | L ≤ S p.1 p.2} ω = (r : WithTop ℝ≥0) := by
      simpa [d] using hr.symm
    have hd' : d = (r : WithTop ℝ≥0) := by
      simpa [d] using hr.symm
    rw [hd']
    simpa [L] using energy_at_debut_le_add_one hS hfin hmono hrc hfib (L := L) hd
  · have hτ : min d ((n : ℝ≥0) : WithTop ℝ≥0) = ((n : ℝ≥0) : WithTop ℝ≥0) :=
      min_eq_right (le_of_lt (lt_of_not_ge hdn))
    rw [hτ]
    have hnotL : ¬ L ≤ S (n : ℝ≥0) ω := by
      rw [← debut_level_le_iff hmono hrc L (n : ℝ≥0)]
      simpa [d] using hdn
    have hSlt : S (n : ℝ≥0) ω < L := lt_of_not_ge hnotL
    have hEq : energy μ 1 ((n : ℝ≥0) : WithTop ℝ≥0) = ENNReal.ofReal (S (n : ℝ≥0) ω) := by
      rw [hS (n : ℝ≥0), ENNReal.ofReal_toReal (hfin (n : ℝ≥0)).ne]
    rw [hEq]
    calc ENNReal.ofReal (S (n : ℝ≥0) ω) ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hSlt.le
      _ ≤ ENNReal.ofReal ((n : ℝ) + 1) + 1 := le_add_right le_rfl

end StopsConstruction

/-! ### Measurability of the energy at a random time -/

section VariableStop

variable {Ω : Type*} {m : MeasurableSpace Ω}

private lemma measurable_energy_stoppingTime
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : IsMarkedRandomMeasure μ) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (r : ℝ) :
    Measurable fun ω => energy (μ ω) r (τ ω) := by
  classical
  let B : ℕ → Set (JumpVector 𝐄) := fun n =>
    LocalizedSpace.seq (JumpVector 𝐄) n ∩ {x | ‖x.val‖ ≤ r}
  have hBmeas (n : ℕ) : MeasurableSet (B n) := by
    refine (LocalizedSpace.measurableSet_seq (S := JumpVector 𝐄) n).inter ?_
    have hnorm : Measurable fun x : JumpVector 𝐄 => ‖x.val‖ :=
      continuous_norm.measurable.comp measurable_subtype_coe
    exact hnorm measurableSet_Iic
  have hBbdd (n : ℕ) : Bornology.IsBounded (B n) :=
    (LocalizedSpace.isBounded_seq (S := JumpVector 𝐄) n).subset (fun _ hx => hx.1)
  let A : ℕ → ℕ → Set 𝐉 := fun k n => Set.Icc (0 : ℝ≥0) k ×ˢ B n
  have hAmeas (k n : ℕ) : MeasurableSet (A k n) :=
    measurableSet_Icc.prod (hBmeas n)
  have hAbdd (k n : ℕ) : Bornology.IsBounded (A k n) :=
    (Metric.isBounded_Icc (0 : ℝ≥0) k).prod (hBbdd n)
  have hAfin (k n : ℕ) (ω : Ω) : μ ω (A k n) < ∞ :=
    (hμ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (hAbdd k n)
  let E : ℕ → ℕ → ℕ → Set Ω := fun k n N => {ω | μ ω (A k n) ≤ (N : ℝ≥0∞)}
  have hEmeas (k n N : ℕ) : MeasurableSet (E k n N) :=
    (Measure.measurable_coe (hAmeas k n)).comp hμ.measurable
      (measurableSet_Iic (a := (N : ℝ≥0∞)))
  let κ : ℕ → ℕ → ℕ → Kernel Ω 𝐉 := fun k n N =>
    { toFun := fun ω => if ω ∈ E k n N then (μ ω).restrict (A k n) else 0
      measurable' := by
        have hrestrict : Measurable fun ω => (μ ω).restrict (A k n) := by
          refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
          have hEq : (fun ω => ((μ ω).restrict (A k n)) S) = fun ω => μ ω (S ∩ A k n) := by
            funext ω
            exact Measure.restrict_apply hS
          rw [hEq]
          exact (Measure.measurable_coe (hS.inter (hAmeas k n))).comp hμ.measurable
        exact Measurable.ite (hEmeas k n N) hrestrict measurable_const }
  have hκapp (k n N : ℕ) (ω : Ω) :
      κ k n N ω = if ω ∈ E k n N then (μ ω).restrict (A k n) else 0 := rfl
  have hκfin (k n N : ℕ) : IsFiniteKernel (κ k n N) := by
    refine ⟨(N : ℝ≥0∞), by simp, fun ω => ?_⟩
    rw [hκapp]
    by_cases hω : ω ∈ E k n N
    · rw [ite_eq_left hω, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hω
    · rw [ite_eq_right hω]
      simp
  let G : ℕ → ℕ → ℕ → Ω → ℝ≥0∞ := fun k n N ω =>
    ∫⁻ p : 𝐉, (if (p.1 : WithTop ℝ≥0) ≤ τ ω then ‖p.2.val‖ₑ ^ 2 else 0) ∂(κ k n N ω)
  have hGmeas (k n N : ℕ) : Measurable (G k n N) := by
    have : IsSFiniteKernel (κ k n N) := inferInstance
    have htime : Measurable fun q : Ω × 𝐉 => (q.2.1 : WithTop ℝ≥0) :=
      WithTop.measurable_coe.comp (measurable_fst.comp measurable_snd)
    have hτq : Measurable fun q : Ω × 𝐉 => τ q.1 := hτ.comp measurable_fst
    have hset : MeasurableSet {q : Ω × 𝐉 | (q.2.1 : WithTop ℝ≥0) ≤ τ q.1} :=
      measurableSet_le htime hτq
    have hnorm : Measurable fun q : Ω × 𝐉 => ‖q.2.2.val‖ₑ ^ 2 :=
      (measurable_enorm.comp (measurable_subtype_coe.comp
        (measurable_snd.comp measurable_snd))).pow_const 2
    have hf : Measurable (Function.uncurry fun (ω : Ω) (p : 𝐉) =>
        if (p.1 : WithTop ℝ≥0) ≤ τ ω then ‖p.2.val‖ₑ ^ 2 else 0) := by
      refine Measurable.ite hset hnorm measurable_const
    exact Measurable.lintegral_kernel_prod_right (κ := κ k n N) hf
  have hEq : (fun ω => energy (μ ω) r (τ ω)) =
      fun ω => ⨆ (k : ℕ) (n : ℕ) (N : ℕ), G k n N ω := by
    funext ω
    let T : Set 𝐉 := {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ τ ω ∧ ‖p.2.val‖ ≤ r}
    have hTmeas : MeasurableSet T := by
      have h1 : Measurable fun p : 𝐉 => (p.1 : WithTop ℝ≥0) :=
        WithTop.measurable_coe.comp measurable_fst
      have h2 : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
        continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
      exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
    have hle_one : ∀ k n N : ℕ, G k n N ω ≤ energy (μ ω) r (τ ω) := by
      intro k n N
      by_cases hω : ω ∈ E k n N
      · have hκω : κ k n N ω = (μ ω).restrict (A k n) := by
          rw [hκapp, ite_eq_left hω]
        have hGval : G k n N ω = ∫⁻ p in A k n,
            (if (p.1 : WithTop ℝ≥0) ≤ τ ω then ‖p.2.val‖ₑ ^ 2 else 0) ∂(μ ω) := by
          simp only [G, hκω]
        rw [hGval]
        have hrestrict_eq : ∫⁻ p in A k n,
            (if (p.1 : WithTop ℝ≥0) ≤ τ ω then ‖p.2.val‖ₑ ^ 2 else 0) ∂(μ ω) =
            ∫⁻ p in A k n ∩ T, ‖p.2.val‖ₑ ^ 2 ∂(μ ω) := by
          rw [← lintegral_indicator (hAmeas k n)]
          rw [← lintegral_indicator ((hAmeas k n).inter hTmeas)]
          congr 1
          funext p
          by_cases hpA : p ∈ A k n
          · by_cases hpt : (p.1 : WithTop ℝ≥0) ≤ τ ω
            · have hpT : p ∈ T := ⟨hpt, hpA.2.2⟩
              have hpS : p ∈ A k n ∩ T := ⟨hpA, hpT⟩
              rw [Set.indicator_of_mem hpA, Set.indicator_of_mem hpS, ite_eq_left hpt]
            · have hpS : p ∉ A k n ∩ T := fun h => hpt h.2.1
              rw [Set.indicator_of_mem hpA, Set.indicator_of_notMem hpS, ite_eq_right hpt]
          · have hpS : p ∉ A k n ∩ T := fun h => hpA h.1
            rw [Set.indicator_of_notMem hpA, Set.indicator_of_notMem hpS]
        rw [hrestrict_eq, energy]
        exact lintegral_mono_set (fun _ hx => hx.2)
      · have hκω : κ k n N ω = 0 := by rw [hκapp, ite_eq_right hω]
        simp only [G, hκω, lintegral_zero_measure, zero_le]
    refine le_antisymm ?_ (iSup_le fun k => iSup_le fun n => iSup_le fun N => hle_one k n N)
    let S : ℕ × ℕ → Set 𝐉 := fun q => A q.1 q.2 ∩ {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ τ ω}
    have hSmeas (q : ℕ × ℕ) : MeasurableSet (S q) :=
      (hAmeas q.1 q.2).inter ((WithTop.measurable_coe.comp measurable_fst) measurableSet_Iic)
    have hTunion : T = ⋃ q : ℕ × ℕ, S q := by
      ext p
      constructor
      · rintro ⟨hpt, hnorm⟩
        obtain ⟨k, hk⟩ := exists_nat_ge p.1
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (show p.2 ∈ ⋃ n, LocalizedSpace.seq (JumpVector 𝐄) n by
          rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ p.2)
        refine Set.mem_iUnion.2 ⟨(k, n), ?_⟩
        refine ⟨⟨?_, ⟨hn, hnorm⟩⟩, hpt⟩
        exact ⟨zero_le, hk⟩
      · intro hp
        rw [Set.mem_iUnion] at hp
        obtain ⟨⟨k, n⟩, hpk⟩ := hp
        rw [Set.mem_inter_iff] at hpk
        exact ⟨hpk.2, hpk.1.2.2⟩
    have hSdir : Directed (fun x1 x2 => x1 ⊆ x2) S := by
      intro q1 q2
      refine ⟨(max q1.1 q2.1, max q1.2 q2.2), ?_, ?_⟩
      · intro p hp
        refine ⟨⟨?_, ?_⟩, hp.2⟩
        · exact ⟨hp.1.1.1, hp.1.1.2.trans (by exact_mod_cast le_max_left q1.1 q2.1)⟩
        · exact ⟨(LocalizedSpace.monotone_seq (S := JumpVector 𝐄) (le_max_left q1.2 q2.2)) hp.1.2.1,
            hp.1.2.2⟩
      · intro p hp
        refine ⟨⟨?_, ?_⟩, hp.2⟩
        · exact ⟨hp.1.1.1, hp.1.1.2.trans (by exact_mod_cast le_max_right q1.1 q2.1)⟩
        · exact ⟨(LocalizedSpace.monotone_seq (S := JumpVector 𝐄) (le_max_right q1.2 q2.2)) hp.1.2.1,
            hp.1.2.2⟩
    have hEunion : energy (μ ω) r (τ ω) =
        ⨆ q : ℕ × ℕ, ∫⁻ p in S q, ‖p.2.val‖ₑ ^ 2 ∂(μ ω) := by
      rw [energy]
      change ∫⁻ p in T, ‖p.2.val‖ₑ ^ 2 ∂(μ ω) = _
      rw [hTunion, setLIntegral_iUnion_of_directed (fun p : 𝐉 => ‖p.2.val‖ₑ ^ 2) hSdir]
    rw [hEunion]
    refine iSup_le fun q => ?_
    have hqfin : μ ω (A q.1 q.2) < ∞ := hAfin q.1 q.2 ω
    obtain ⟨N, hN⟩ := exists_nat_ge (μ ω (A q.1 q.2)).toReal
    have hN' : μ ω (A q.1 q.2) ≤ (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hqfin.ne]
      simpa using ENNReal.ofReal_le_ofReal hN
    have hωE : ω ∈ E q.1 q.2 N := hN'
    have hκω : κ q.1 q.2 N ω = (μ ω).restrict (A q.1 q.2) := by
      rw [hκapp, ite_eq_left hωE]
    have hGval : G q.1 q.2 N ω = ∫⁻ p in A q.1 q.2,
        (if (p.1 : WithTop ℝ≥0) ≤ τ ω then ‖p.2.val‖ₑ ^ 2 else 0) ∂(μ ω) := by
      simp only [G, hκω]
    have hEqS : ∫⁻ p in S q, ‖p.2.val‖ₑ ^ 2 ∂(μ ω) = G q.1 q.2 N ω := by
      rw [hGval, ← lintegral_indicator (hSmeas q)]
      rw [← lintegral_indicator (hAmeas q.1 q.2)]
      congr 1
      funext p
      by_cases hpA : p ∈ A q.1 q.2
      · by_cases hpt : (p.1 : WithTop ℝ≥0) ≤ τ ω
        · have hpS : p ∈ S q := ⟨hpA, hpt⟩
          rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpA, ite_eq_left hpt]
        · have hpS : p ∉ S q := fun h => hpt h.2
          rw [Set.indicator_of_notMem hpS, Set.indicator_of_mem hpA, ite_eq_right hpt]
      · have hpS : p ∉ S q := fun h => hpA h.1
        rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpA]
    rw [hEqS]
    calc G q.1 q.2 N ω ≤ ⨆ N : ℕ, G q.1 q.2 N ω := le_iSup (fun N => G q.1 q.2 N ω) N
      _ ≤ ⨆ n : ℕ, ⨆ N : ℕ, G q.1 n N ω :=
          le_iSup (fun n => ⨆ N, G q.1 n N ω) q.2
      _ ≤ ⨆ k : ℕ, ⨆ n : ℕ, ⨆ N : ℕ, G k n N ω :=
          le_iSup (fun k => ⨆ n, ⨆ N, G k n N ω) q.1
  rw [hEq]
  exact Measurable.iSup fun k => Measurable.iSup fun n => Measurable.iSup fun N => hGmeas k n N

end VariableStop

/-! ### The localizing sequence and the two theorems -/

section Localization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An adapted random measure with mass at most `1` at each time and finite energy on finite time
intervals has a localizing sequence along which its stopped energy is bounded. -/
private lemma exists_isLocalizingSequence_energy_le (hf : 𝓕.IsCompleteFor P)
    {μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : IsMarkedRandomMeasure μ) (had : IsAdaptedMeasure 𝓕 μ)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, energy (μ ω) 1 t < ∞)
    (hfib : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, μ ω ({t} ×ˢ Set.univ) ≤ 1) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, ∀ᵐ ω ∂P, energy (μ ω) 1 (τ n ω) ≤ ENNReal.ofReal ((n : ℝ) + 1) + 1 := by
  let G : Set Ω := {ω | ∀ t : ℝ≥0, energy (μ ω) 1 t < ∞}
  have hG : P Gᶜ = 0 := hfin
  have hGfin : ∀ ω ∈ G, ∀ t : ℝ≥0, energy (μ ω) 1 t < ∞ := fun ω hω ↦ hω
  have hSad := adapted_cleanedCumulative hf hG hμ had
  have hmono := monotone_cleanedCumulative hGfin
  have hrc := rightContinuous_cleanedCumulative hGfin
  refine ⟨fun n ω ↦ min (debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ cleanedCumulative μ G p.1 p.2} ω)
    ((n : ℝ≥0) : WithTop ℝ≥0), ⟨⟨fun n ↦ ?_, ?_⟩, ?_⟩, fun n ↦ ?_⟩
  · exact (isStoppingTime_debut_level hSad hmono hrc _).min (isStoppingTime_const 𝓕 (n : ℝ≥0))
  · exact ae_of_all _ fun ω ↦ tendsto_capped_debut (hmono ω) (hrc ω)
  · exact ae_of_all _ fun ω ↦ capped_debut_monotone ω
  · filter_upwards [hfin, hfib] with ω h1 h2
    have hω : ω ∈ G := h1
    exact energy_at_capped_debut_le (fun t ↦ by simp only [cleanedCumulative, hω, ite_true]) h1 (hmono ω) (hrc ω) h2 n

/-- If the energy up to the time `s` is finite at the radius `1`, it tends to `0` with the radius.
-/
private lemma tendsto_energy_radius {μ : Measure 𝐉} {s : WithTop ℝ≥0} (h : energy μ 1 s < ∞) :
    Tendsto (fun r : ℝ ↦ energy μ r s) (𝓝[>] 0) (𝓝 0) := by
  have hmeas (r : ℝ) : Measurable fun p : 𝐉 ↦
      (if (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r then ‖p.2.val‖ₑ ^ 2 else 0) := by
    have h1 : Measurable fun p : 𝐉 ↦ (p.1 : WithTop ℝ≥0) := WithTop.measurable_coe.comp measurable_fst
    have h2 : Measurable fun p : 𝐉 ↦ p.2.val := measurable_subtype_coe.comp measurable_snd
    exact Measurable.ite ((h1 measurableSet_Iic).inter (h2.norm measurableSet_Iic)) (h2.enorm.pow_const 2) measurable_const
  have key := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun r p ↦ if (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r then ‖p.2.val‖ₑ ^ 2 else 0) (f := fun _ ↦ 0)
    (fun p ↦ if (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ 1 then ‖p.2.val‖ₑ ^ 2 else 0)
    (Eventually.of_forall hmeas) ?_ (by rw [← energy_eq_lintegral]; exact h.ne) (ae_of_all _ fun p ↦ ?_)
  · simpa only [energy_eq_lintegral, lintegral_zero] using key
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (zero_lt_one' ℝ))] with r hr
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : (p.1 : WithTop ℝ≥0) ≤ s ∧ ‖p.2.val‖ ≤ r
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hp.2.trans hr⟩]
    · rw [ite_eq_right hp]
      exact zero_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.2 p.2.2))] with r hr
    exact (ite_eq_right fun hp ↦ absurd hp.2 (not_le.2 hr)).symm

end Localization

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The square energy, up to a finite time, of the compensator of the jumps of a semi-martingale is
almost surely finite at the radius `1`. -/
theorem finite (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, energy (ν ω) 1 t < ∞ := by
  obtain ⟨ξ, hξ, hc⟩ := hx.exists_isCompensatorMeasure
  obtain ⟨M, hM, -⟩ := hx.exists_isContinuousMartingalePart
  have hsm : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := fun i ↦ (hM i).isSemimartingale
  have hcad := (JumpWindows.windows hf hsm).2.1
  have hp := JumpWindows.point hsm hc.source.measurable hξ
  choose Q hQ using fun i ↦ (exists_isOptionalCovariation_and_unique hf (hsm i) (hsm i)).1
  have hξfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, energy (ξ ω) 1 t < ∞ := by
    filter_upwards [hξ, hcad, ae_all_iff.2 fun i ↦ ae_tsum_sq_pathJump_le hf (hQ i)] with ω h1 h2 h3 t
    rw [h1]
    exact (energy_jumpPointMeasure_le_sum _ h2 t (fun i ↦ Q i t ω) (fun i ↦ (h3 i t).1) fun i ↦ (h3 i t).2).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.ofReal_lt_top)
  obtain ⟨τ, hτ, hle⟩ := exists_isLocalizingSequence_energy_le hf hc.source
    (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc) hξfin hp.ae_le_one
  have hν (n : ℕ) : ∀ᵐ ω ∂P, energy (ν ω) 1 (τ n ω) < ∞ := by
    refine ae_lt_top (measurable_energy_stoppingTime hc.isMarkedRandomMeasure (hτ.isStoppingTime n).measurable' 1) ?_
    rw [← lintegral_energy_one_eq_of_isCompensatorMeasure hf hc (hτ.isStoppingTime n)]
    refine ((lintegral_mono_ae (hle n)).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩
  filter_upwards [ae_all_iff.2 hν, hτ.tendsto_top] with ω h1 h2 t
  obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  exact (energy_mono_time hn.le).trans_lt (h1 n)

/-- A marked point process whose compensator has finite square energy has a localizing sequence
along which its stopped energy at the radius `1` has a finite mean, and its stopped energy at the
radius `r` has a mean which tends to `0` with `r`. -/
theorem stops (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (he : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, energy (ν ω) 1 t < ∞) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, (∫⁻ ω, energy (ξ ω) 1 (τ n ω) ∂P) < ∞ ∧
      Tendsto (fun r : ℝ ↦ ∫⁻ ω, energy (ξ ω) r (τ n ω) ∂P) (𝓝[>] 0) (𝓝 0) := by
  have had : IsAdaptedMeasure 𝓕 ν := fun B hB hb t ↦
    ((hc.isCompensator B hB hb).isPredictable.stronglyAdapted t).measurable
  obtain ⟨τ, hτ, hle⟩ := exists_isLocalizingSequence_energy_le hf hc.isMarkedRandomMeasure had he
    (AtomLevels.times hf hc hp).2
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  have hm (r : ℝ) : Measurable fun ω ↦ energy (ξ ω) r (τ n ω) :=
    measurable_energy_stoppingTime hc.source (hτ.isStoppingTime n).measurable' r
  have hfin : (∫⁻ ω, energy (ξ ω) 1 (τ n ω) ∂P) < ∞ := by
    rw [lintegral_energy_one_eq_of_isCompensatorMeasure hf hc (hτ.isStoppingTime n)]
    refine (lintegral_mono_ae (hle n)).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩
  refine ⟨hfin, ?_⟩
  have key := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun r ω ↦ energy (ξ ω) r (τ n ω)) (f := fun _ ↦ 0) (fun ω ↦ energy (ξ ω) 1 (τ n ω))
    (Eventually.of_forall hm) ?_ hfin.ne ?_
  · simpa only [lintegral_zero] using key
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (zero_lt_one' ℝ))] with r hr
    exact ae_of_all _ fun ω ↦ energy_mono_radius hr _
  · filter_upwards [ae_lt_top (hm 1) hfin.ne] with ω hω using tendsto_energy_radius hω

end Main

end Kallenberg.Internal.Semimartingales.EnergyStops
