/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkArcsineLaws
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.FunctionalConvergence.RandomWalkArcsineLaws
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.DiffuseTimes
public import Kallenberg.Internal.LevyProcesses.GridLaws

import Kallenberg.Feller.Characteristics
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Right-endpoint sums for positive occupation

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ArcsineLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.LevyProcesses

/-- The volume of the positivity set of a floor step function is the sum of the weights of its
positive steps before the last one. -/
private theorem PositiveDuration.volume_real_pos_floor_step_eq
    (n : ℕ) (hn : 0 < n) (s : ℕ → ℝ) :
    volume.real {t : unitInterval | 0 < s ⌊(n : ℝ) * (t : ℝ)⌋₊} =
      ∑ k ∈ Finset.range n, if 0 < s k then (n : ℝ)⁻¹ else 0 := by
  classical
  have e : {t : unitInterval | 0 < s ⌊(n : ℝ) * (t : ℝ)⌋₊} =
      ⋃ k ∈ (Finset.range (n + 1)).filter fun k ↦ 0 < s k,
        {t : unitInterval | ⌊(n : ℝ) * (t : ℝ)⌋₊ = k} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨Nat.lt_succ_of_le (Kallenberg.Internal.FunctionalConvergence.floor_mul_le n t), h⟩, rfl⟩
    · rintro ⟨k, ⟨-, hk⟩, hfl⟩
      rwa [hfl]
  rw [e, measureReal_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_left.2 fun t hi hj ↦ hij (hi.symm.trans hj))
    (fun k _ ↦ Kallenberg.Internal.FunctionalConvergence.measurableSet_floor_eq n k),
    Finset.sum_filter, Finset.sum_range_succ,
    Kallenberg.Internal.FunctionalConvergence.measureReal_floor_eq_self hn, ite_self, add_zero]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Kallenberg.Internal.FunctionalConvergence.measureReal_floor_eq_of_lt (Finset.mem_range.1 hk)]

/-- The right endpoint of the grid cell of mesh `1 / n` containing `t`. -/
private noncomputable def PositiveDuration.rightEndpoint (n : ℕ) (t : unitInterval) : ℝ≥0 :=
  (((⌊(n : ℝ) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))

/-- The right endpoint of the grid cell containing `t` is at least `t`. -/
private theorem PositiveDuration.toNNReal_le_rightEndpoint
    (n : ℕ) (hn : 0 < n) (t : unitInterval) :
    unitInterval.toNNReal t ≤ PositiveDuration.rightEndpoint n t := by
  rw [← NNReal.coe_le_coe]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) * (t : ℝ) < (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : (t : ℝ) ≤ ((⌊(n : ℝ) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnR]
    push_cast
    linarith
  rw [unitInterval.coe_toNNReal]
  simpa [PositiveDuration.rightEndpoint] using hle

/-- The right endpoint of the grid cell containing `t` exceeds `t` by at most `1 / n`. -/
private theorem PositiveDuration.rightEndpoint_le_add_inv
    (n : ℕ) (hn : 0 < n) (t : unitInterval) :
    (PositiveDuration.rightEndpoint n t : ℝ) ≤ (t : ℝ) + (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor : (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg hnR.le t.2.1)
  have hle : ((⌊(n : ℝ) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (n : ℝ) ≤
      (t : ℝ) + (n : ℝ)⁻¹ := by
    rw [div_le_iff₀ hnR]
    push_cast
    field_simp [hnR.ne']
    nlinarith
  simpa [PositiveDuration.rightEndpoint] using hle

/-- The right endpoints of the grid cells containing `t` tend to `t` from above. -/
private theorem PositiveDuration.tendsto_rightEndpoint_nhdsGE (t : unitInterval) :
    Tendsto (fun n : ℕ => PositiveDuration.rightEndpoint n t) atTop
      (𝓝[≥] (unitInterval.toNNReal t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [← NNReal.tendsto_coe]
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hupper : Tendsto (fun n : ℕ => (t : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have h := NNReal.coe_le_coe.2 (PositiveDuration.toNNReal_le_rightEndpoint n
        (Nat.pos_of_ne_zero hn) t)
      simpa [unitInterval.coe_toNNReal] using h
    · filter_upwards [eventually_ne_atTop 0] with n hn
      exact PositiveDuration.rightEndpoint_le_add_inv n (Nat.pos_of_ne_zero hn) t
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [Set.mem_Ici]
    exact PositiveDuration.toNNReal_le_rightEndpoint n (Nat.pos_of_ne_zero hn) t

/-- For a measurable family of processes, the evaluation at the right endpoint of the grid cell
containing `t` is jointly measurable in `(t, ω)`. -/
private theorem PositiveDuration.measurable_rightEndpoint_eval
    {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable fun p : unitInterval × Ω =>
      Y (PositiveDuration.rightEndpoint n p.1) p.2 := by
  classical
  let G : Ω × ℕ → ℝ := fun q =>
    Y ((((q.2 + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))) q.1
  have hG : Measurable G :=
    measurable_from_prod_countable_left fun k =>
      hYm ((((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)))
  let φ : unitInterval × Ω → Ω × ℕ := fun p =>
    (p.2, ⌊(n : ℝ) * (p.1 : ℝ)⌋₊)
  have hφ : Measurable φ := by
    have hfloor : Measurable fun p : unitInterval × Ω =>
        ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ :=
      Nat.measurable_floor.comp
        (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))
    exact measurable_snd.prodMk hfloor
  simpa [Function.comp_def, G, φ, PositiveDuration.rightEndpoint] using hG.comp hφ

/-- A right-continuous process evaluated at the right endpoint of the grid cell containing `t`
tends to its value at `t`. -/
private theorem PositiveDuration.tendsto_rightEndpoint_eval
    {Y : ℝ≥0 → ℝ} (hY : IsCadlag Y) (t : unitInterval) :
    Tendsto (fun n : ℕ => Y (PositiveDuration.rightEndpoint n t)) atTop
      (𝓝 (Y (unitInterval.toNNReal t))) :=
  (tendsto_nhdsGE_of_isCadlag hY (unitInterval.toNNReal t)).comp
    (PositiveDuration.tendsto_rightEndpoint_nhdsGE t)

/-- For fixed `ω`, evaluation at the right endpoint of the grid cell containing `t` is measurable
in `t`. -/
private theorem PositiveDuration.measurable_rightEndpoint_eval_fixed
    {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (ω : Ω) (n : ℕ) :
    Measurable fun t : unitInterval => Y (PositiveDuration.rightEndpoint n t) ω := by
  let pω : unitInterval → unitInterval × Ω := fun t => (t, ω)
  have hpω : Measurable pω := measurable_id.prodMk measurable_const
  simpa [pω, Function.comp_def] using
    (PositiveDuration.measurable_rightEndpoint_eval (Ω := Ω) (Y := Y) hYm n).comp hpω

/-- A family of càdlàg processes indexed measurably in time is jointly measurable in time and
sample point. -/
private theorem PositiveDuration.measurable_toNNReal_eval
    {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t => Y t ω) :
    Measurable fun p : unitInterval × Ω =>
      Y (unitInterval.toNNReal p.1) p.2 := by
  let f : ℕ → unitInterval × Ω → ℝ := fun n p =>
    Y (PositiveDuration.rightEndpoint n p.1) p.2
  have hf : ∀ n, Measurable (f n) := fun n =>
    PositiveDuration.measurable_rightEndpoint_eval (Ω := Ω) (Y := Y) hYm n
  refine measurable_of_tendsto_metrizable hf ?_
  exact tendsto_pi_nhds.mpr fun p =>
    PositiveDuration.tendsto_rightEndpoint_eval (hYc p.2) p.1

/-- For fixed `ω`, evaluation at `t` viewed as a nonnegative real is measurable in `t`. -/
private theorem PositiveDuration.measurable_toNNReal_eval_fixed
    {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t => Y t ω) (ω : Ω) :
    Measurable fun t : unitInterval => Y (unitInterval.toNNReal t) ω := by
  let pω : unitInterval → unitInterval × Ω := fun t => (t, ω)
  have hpω : Measurable pω := measurable_id.prodMk measurable_const
  simpa [pω, Function.comp_def] using
    (PositiveDuration.measurable_toNNReal_eval (Ω := Ω) (Y := Y) hYm hYc).comp hpω

/-- For a càdlàg path that almost everywhere avoids zero on `[0, 1]`, the volume of the positivity
set of the right-endpoint grid approximation tends to the occupancy time of the path. -/
private theorem PositiveDuration.tendsto_volume_real_rightEndpoint
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hym : Measurable fun t : unitInterval => y (unitInterval.toNNReal t))
    (hyn : ∀ n : ℕ, Measurable fun t : unitInterval =>
      y (PositiveDuration.rightEndpoint n t))
    (hnz : ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval),
      y (unitInterval.toNNReal t) ≠ 0) :
    Tendsto (fun n : ℕ => volume.real
        {t : unitInterval | 0 < y (PositiveDuration.rightEndpoint n t)})
      atTop (𝓝 (volume.real
        {t : unitInterval | 0 < y (unitInterval.toNNReal t)})) := by
  classical
  let A : Set unitInterval := {t | 0 < y (unitInterval.toNNReal t)}
  let An : ℕ → Set unitInterval := fun n =>
    {t | 0 < y (PositiveDuration.rightEndpoint n t)}
  have hA : MeasurableSet A := hym measurableSet_Ioi
  have hAn : ∀ n, MeasurableSet (An n) := fun n => hyn n measurableSet_Ioi
  have h_lim : ∀ᵐ t ∂(volume : Measure unitInterval),
      ∀ᶠ n in atTop, t ∈ An n ↔ t ∈ A := by
    filter_upwards [hnz] with t ht
    have hconv : Tendsto (fun n : ℕ => y (PositiveDuration.rightEndpoint n t)) atTop
        (𝓝 (y (unitInterval.toNNReal t))) :=
      PositiveDuration.tendsto_rightEndpoint_eval hy t
    rcases ht.lt_or_gt with hneg | hpos
    · filter_upwards [hconv.eventually_lt_const hneg] with n hn
      change (0 < y (PositiveDuration.rightEndpoint n t)) ↔
        (0 < y (unitInterval.toNNReal t))
      exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hneg.le)
    · filter_upwards [hconv.eventually_const_lt hpos] with n hn
      change (0 < y (PositiveDuration.rightEndpoint n t)) ↔
        (0 < y (unitInterval.toNNReal t))
      exact ⟨fun _ => hpos, fun _ => hn⟩
  have hlim : Tendsto (fun n : ℕ => (volume : Measure unitInterval) (An n)) atTop
      (𝓝 ((volume : Measure unitInterval) A)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hAn h_lim
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (volume : Measure unitInterval) A)).comp hlim
  simpa [A, An, measureReal_def, Function.comp_def] using hreal

/-- The volume of the positivity set of a right-endpoint grid approximation equals the fraction of
positive grid values at the points `1 / n, …, n / n`. -/
private theorem PositiveDuration.volume_real_rightEndpoint_pos_eq_card
    (n : ℕ) (hn : 0 < n) (y : ℝ≥0 → ℝ) :
    volume.real {t : unitInterval | 0 < y (PositiveDuration.rightEndpoint n t)} =
      (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k : ℕ ↦
        0 < y ((k : ℝ≥0) / (n : ℝ≥0))).card : ℝ) := by
  let s : ℕ → ℝ := fun k => y ((((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)))
  let tseq : ℕ → ℝ := fun k => y (((k : ℕ) : ℝ≥0) / (n : ℝ≥0))
  have hL : {t : unitInterval | 0 < y (PositiveDuration.rightEndpoint n t)} =
      {t : unitInterval | 0 < s ⌊(n : ℝ) * (t : ℝ)⌋₊} := by
    ext t
    simp [s, PositiveDuration.rightEndpoint]
  have hR : (∑ k ∈ Finset.range n, if 0 < s k then (n : ℝ)⁻¹ else 0) =
      (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k : ℕ ↦ 0 < tseq k).card : ℝ) := by
    rw [Kallenberg.Internal.FunctionalConvergence.inv_mul_card_eq_sum tseq (n : ℝ)⁻¹ n]
  rw [hL, PositiveDuration.volume_real_pos_floor_step_eq n hn s]
  simpa [tseq] using hR

/-- For a process whose marginals at positive times have no atoms, evaluated through a measurable
càdlàg modification, the values at positive times avoid zero for almost every time on
almost every path. -/
private theorem PositiveDuration.ae_ne_toNNReal_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, AEMeasurable (X t) P)
    (hmarg : ∀ t : ℝ≥0, 0 < t → NullSingletonClass (P.map (X t)))
    (hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t => Y t ω) :
    ∀ᵐ ω ∂P, ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval),
      Y (unitInterval.toNNReal t) ω ≠ 0 := by
  let W : unitInterval × Ω → ℝ := fun p => Y (unitInterval.toNNReal p.1) p.2
  have hW : Measurable W := PositiveDuration.measurable_toNNReal_eval hYm hYc
  have hS : MeasurableSet {p : unitInterval × Ω |
      Y (unitInterval.toNNReal p.1) p.2 ≠ 0} :=
    hW (measurableSet_singleton (0 : ℝ)).compl
  have hpoint : ∀ t : unitInterval, 0 < (t : ℝ) →
      ∀ᵐ ω ∂P, Y (unitInterval.toNNReal t) ω ≠ 0 := by
    intro t ht
    let u : ℝ≥0 := unitInterval.toNNReal t
    have hu : 0 < u := by
      rw [← NNReal.coe_pos, unitInterval.coe_toNNReal]
      exact ht
    have hdiff : NullSingletonClass (P.map (X u)) := hmarg u hu
    have hXne : ∀ᵐ ω ∂P, X u ω ≠ 0 := by
      rw [ae_iff]
      have hset : {ω | ¬ X u ω ≠ 0} = (X u) ⁻¹' {0} := by
        ext ω
        simp
      rw [hset, ← Measure.map_apply_of_aemeasurable (hXm u) (measurableSet_singleton 0)]
      exact hdiff.measure_singleton 0
    filter_upwards [hYX, hXne] with ω hω hne
    rw [hω u]
    exact hne
  have hleft_aux : ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval),
      0 < (t : ℝ) → ∀ᵐ ω ∂P, Y (unitInterval.toNNReal t) ω ≠ 0 :=
    ae_of_all _ hpoint
  have hae_ne : ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval), (t : ℝ) ≠ 0 := by
    rw [ae_iff]
    have hset : {t : unitInterval | ¬ (t : ℝ) ≠ 0} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, ne_eq, not_not, Set.mem_singleton_iff]
      exact ⟨fun h => by ext; exact h, fun h => by rw [h]; norm_num⟩
    rw [hset]
    exact measure_singleton 0
  have hleft : ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval),
      ∀ᵐ ω ∂P, Y (unitInterval.toNNReal t) ω ≠ 0 := by
    filter_upwards [hleft_aux, hae_ne] with t ht hne
    exact ht (lt_of_le_of_ne t.2.1 (Ne.symm hne))
  have hcomm := (Measure.ae_ae_comm
    (μ := (volume : Measure unitInterval)) (ν := P)
    (p := fun (t : unitInterval) (ω : Ω) => Y (unitInterval.toNNReal t) ω ≠ 0) hS).1 hleft
  exact hcomm

section PositiveDurationTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 16.18: the occupation time in `(0, ∞)` of a symmetric càdlàg Lévy
process whose value at time `1` is almost surely nonzero has the arcsine law. -/
theorem hasLaw_volume_pos_arcsineLaw_of_isLevyProcess
    (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsymm : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (hne : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    HasLaw (fun ω ↦ volume.real
      {t : unitInterval | 0 < X (unitInterval.toNNReal t) ω}) arcsineLaw P := by
  obtain ⟨hprob, hmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hX
  let positiveDurationProbability : IsProbabilityMeasure P := hprob
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    exists_measurable_eq_of_aemeasurable_isCadlag hmeas hcadlag
  have hmarg := Kallenberg.Internal.LevyProcesses.DiffuseTimes.symm_and_nullSingleton hX hcadlag hsymm hne
  have hY_ne_prod : ∀ᵐ ω ∂P,
      ∀ᵐ t : unitInterval ∂(volume : Measure unitInterval),
        Y (unitInterval.toNNReal t) ω ≠ 0 :=
    PositiveDuration.ae_ne_toNNReal_prod hmeas (fun t ht ↦ (hmarg t ht).2) hYX hYm hYc
  have hconv_Y : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => volume.real
        {t : unitInterval | 0 < Y (PositiveDuration.rightEndpoint n t) ω})
      atTop (𝓝 (volume.real
        {t : unitInterval | 0 < Y (unitInterval.toNNReal t) ω})) := by
    filter_upwards [hY_ne_prod] with ω hωne
    have hymω : Measurable fun t : unitInterval =>
        Y (unitInterval.toNNReal t) ω :=
      PositiveDuration.measurable_toNNReal_eval_fixed (Ω := Ω) (Y := Y) hYm hYc ω
    have hynω : ∀ n : ℕ, Measurable fun t : unitInterval =>
        Y (PositiveDuration.rightEndpoint n t) ω := fun n =>
      PositiveDuration.measurable_rightEndpoint_eval_fixed (Ω := Ω) (Y := Y) hYm ω n
    exact PositiveDuration.tendsto_volume_real_rightEndpoint (hYc ω) hymω hynω hωne
  have hconv_Y_card : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k : ℕ =>
        0 < Y ((k : ℝ≥0) / (n : ℝ≥0)) ω).card : ℝ))
      atTop (𝓝 (volume.real
        {t : unitInterval | 0 < Y (unitInterval.toNNReal t) ω})) := by
    filter_upwards [hconv_Y] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact PositiveDuration.volume_real_rightEndpoint_pos_eq_card n
      (Nat.pos_of_ne_zero hn) (fun t : ℝ≥0 => Y t ω)
  have hconv_X : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k : ℕ =>
        0 < X ((k : ℝ≥0) / (n : ℝ≥0)) ω).card : ℝ))
      atTop (𝓝 (volume.real
        {t : unitInterval | 0 < X (unitInterval.toNNReal t) ω})) := by
    filter_upwards [hconv_Y_card, hYX] with ω hω hYXω
    simpa [hYXω] using hω
  exact Kallenberg.Internal.LevyProcesses.GridLaws.hasLaw_arcsineLaw_of_tendsto hX hcadlag hsymm hne
    (fun ω => volume.real {t : unitInterval | 0 < X (unitInterval.toNNReal t) ω})
    (Or.inl hconv_X)

end PositiveDurationTarget

end Kallenberg.Internal.LevyProcesses
