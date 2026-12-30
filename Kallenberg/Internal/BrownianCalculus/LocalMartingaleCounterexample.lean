/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A local-martingale multiplication counterexample

The discrete filtered probability space, tail measures, and adapted processes underlying the
local-martingale counterexample. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Counterexample
/-- The countable state space `Option (ℕ × Bool)` used for the counterexample. -/
abbrev CounterexampleSpace : Type := Option (ℕ × Bool)

/-- The discrete σ-field on the state space of the counterexample: every subset is measurable. -/
local instance counterexampleTopMeasurableSpace : MeasurableSpace CounterexampleSpace := ⊤
/-- The discrete measurable space on `CounterexampleSpace`. -/
abbrev counterexampleMes : MeasurableSpace CounterexampleSpace := counterexampleTopMeasurableSpace
/-- The increasing time sequence `1 - (1 / 2) ^ (k + 1)`. -/
noncomputable def counterexampleTime (k : ℕ) : ℝ≥0 :=
  (1 : ℝ≥0) - ((2 : ℝ≥0)⁻¹) ^ (k + 1)
/-- Under the stated hypotheses, proves `counterexampleTime k < 1`. -/
lemma counterexampleTime_lt_one (k : ℕ) : counterexampleTime k < 1 := by
  unfold counterexampleTime
  have hpos : (0 : ℝ≥0) < ((2 : ℝ≥0)⁻¹) ^ (k + 1) := by positivity
  exact tsub_lt_self zero_lt_one hpos
/-- Under the stated hypotheses, proves `StrictMono counterexampleTime`. -/
lemma counterexampleTime_strictMono : StrictMono counterexampleTime := by
  intro k l hkl
  unfold counterexampleTime
  have hpow : ((2 : ℝ≥0)⁻¹) ^ (l + 1) < ((2 : ℝ≥0)⁻¹) ^ (k + 1) := by
    exact (pow_lt_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num : ((2 : ℝ≥0)⁻¹) < 1)).2
      (Nat.succ_lt_succ hkl)
  exact tsub_lt_tsub_left_of_le (pow_le_one₀ (by positivity) (by norm_num : ((2 : ℝ≥0)⁻¹) ≤ 1)) hpow
/-- Under the stated hypotheses, proves `Monotone counterexampleTime`. -/
lemma counterexampleTime_mono : Monotone counterexampleTime := counterexampleTime_strictMono.monotone
private lemma counterexampleTime_zero : counterexampleTime 0 = (1 : ℝ≥0) / 2 := by
  apply NNReal.coe_injective
  rw [counterexampleTime, NNReal.coe_sub]
  · norm_num
  · norm_num
private lemma counterexampleTime_tendsto_one : Tendsto counterexampleTime atTop (𝓝 (1 : ℝ≥0)) := by
  unfold counterexampleTime
  have h : Tendsto (fun k : ℕ => ((2 : ℝ≥0)⁻¹) ^ (k + 1)) atTop (𝓝 (0 : ℝ≥0)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹)
      (by norm_num : ((2 : ℝ≥0)⁻¹) < 1))
    exact this.comp (tendsto_add_atTop_nat 1)
  simpa using tendsto_const_nhds.sub h
/-- The states whose reveal time is strictly greater than `t`, together with `none`. -/
def counterexampleUnrevealed (t : ℝ≥0) : Set CounterexampleSpace :=
  {ω | match ω with
    | none => True
    | some (k, _) => t < counterexampleTime k}
/-- The complement of the states unrevealed at time `t`. -/
def counterexampleRevealed (t : ℝ≥0) : Set CounterexampleSpace := (counterexampleUnrevealed t)ᶜ
/-- Under the stated hypotheses, proves
`ω ∈ counterexampleRevealed t ↔ ∃ k b, ω = some (k, b) ∧ counterexampleTime k ≤ t`. -/
lemma mem_counterexampleRevealed_iff {t : ℝ≥0} {ω : CounterexampleSpace} :
    ω ∈ counterexampleRevealed t ↔ ∃ k b, ω = some (k, b) ∧ counterexampleTime k ≤ t := by
  cases ω with
  | none => simp [counterexampleRevealed, counterexampleUnrevealed]
  | some p =>
    rcases p with ⟨k, b⟩
    simp [counterexampleRevealed, counterexampleUnrevealed, not_lt]
private lemma counterexampleRevealed_mono : Monotone counterexampleRevealed := by
  intro s t hst A hA
  rcases (mem_counterexampleRevealed_iff).1 hA with ⟨k, b, rfl, hk⟩
  exact (mem_counterexampleRevealed_iff).2 ⟨k, b, rfl, le_trans hk hst⟩
/-- Under the stated hypotheses, proves `counterexampleUnrevealed t ⊆ counterexampleUnrevealed s`.
-/
lemma counterexampleUnrevealed_anti {s t : ℝ≥0} (hst : s ≤ t) :
    counterexampleUnrevealed t ⊆ counterexampleUnrevealed s := by
  intro ω hω
  cases ω with
  | none => simp [counterexampleUnrevealed]
  | some p =>
    rcases p with ⟨k, b⟩
    simp only [counterexampleUnrevealed, Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt hst hω

/-- The time-dependent measurable space of the counterexample. -/
abbrev counterexampleMeasurable (t : ℝ≥0) : MeasurableSpace CounterexampleSpace where
  MeasurableSet' := fun A => A ⊆ counterexampleRevealed t ∨ counterexampleUnrevealed t ⊆ A
  measurableSet_empty := Or.inl (Set.empty_subset _)
  measurableSet_compl := by
    intro A hA
    rcases hA with hA | hA
    · right
      intro ω hω
      exact fun hAω => (hA hAω) hω
    · left
      intro ω hω
      by_contra hωR
      have hωU : ω ∈ counterexampleUnrevealed t := by simpa [counterexampleRevealed] using hωR
      exact hω (hA hωU)
  measurableSet_iUnion := by
    intro f hf
    by_cases h : ∃ n, counterexampleUnrevealed t ⊆ f n
    · rcases h with ⟨n, hn⟩
      exact Or.inr (hn.trans (Set.subset_iUnion f n))
    · left
      intro ω hω
      rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
      rcases hf n with hfn | hfn
      · exact hfn hn
      · exfalso
        exact h ⟨n, hfn⟩
/-- Under the stated hypotheses, proves `counterexampleMeasurable t ≤ ⊤`. -/
lemma counterexampleMeasurable_le_top (t : ℝ≥0) : counterexampleMeasurable t ≤ ⊤ := le_top
/-- Under the stated hypotheses, proves `Monotone counterexampleMeasurable`. -/
lemma counterexampleMeasurable_mono : Monotone counterexampleMeasurable := by
  intro s t hst A hA
  rcases hA with hA | hA
  · exact Or.inl (hA.trans (counterexampleRevealed_mono hst))
  · exact Or.inr ((counterexampleUnrevealed_anti hst).trans hA)
/-- The filtration generated by the revealed and unrevealed states. -/
def counterexampleFiltration : Filtration ℝ≥0 counterexampleMes where
  seq := counterexampleMeasurable
  mono' := counterexampleMeasurable_mono
  le' := counterexampleMeasurable_le_top
private lemma counterexampleFiltration_eq_of_unrevealed_eq {s t : ℝ≥0}
    (h : counterexampleUnrevealed s = counterexampleUnrevealed t) : counterexampleFiltration s = counterexampleFiltration t := by
  have hrev : counterexampleRevealed s = counterexampleRevealed t := by simp [counterexampleRevealed, h]
  have hmeas : counterexampleMeasurable s = counterexampleMeasurable t := by
    apply le_antisymm
    · intro A hA
      change A ⊆ counterexampleRevealed t ∨ counterexampleUnrevealed t ⊆ A
      rw [← hrev, ← h]
      exact hA
    · intro A hA
      change A ⊆ counterexampleRevealed s ∨ counterexampleUnrevealed s ⊆ A
      rw [hrev, h]
      exact hA
  change counterexampleMeasurable s = counterexampleMeasurable t
  exact hmeas
/-- Under the stated hypotheses, proves `∃ k : ℕ, t < counterexampleTime k`. -/
lemma exists_counterexampleTime_gt {t : ℝ≥0} (ht : t < 1) : ∃ k : ℕ, t < counterexampleTime k := by
  have hmem : Set.Ioi t ∈ 𝓝 (1 : ℝ≥0) := Ioi_mem_nhds ht
  obtain ⟨k, hk⟩ := (counterexampleTime_tendsto_one.eventually hmem).exists
  exact ⟨k, hk⟩
/-- The least index whose counterexample time exceeds `t`, or zero when `t ≥ 1`. -/
noncomputable def counterexampleCount (t : ℝ≥0) : ℕ :=
  if h : t < 1 then Nat.find (exists_counterexampleTime_gt h) else 0
private lemma counterexampleCount_spec {t : ℝ≥0} (ht : t < 1) : t < counterexampleTime (counterexampleCount t) := by
  rw [counterexampleCount, dite_eq_left ht]
  exact Nat.find_spec (exists_counterexampleTime_gt ht)
private lemma counterexampleTime_le_of_lt_counterexampleCount {t : ℝ≥0} (ht : t < 1) {k : ℕ} (hk : k < counterexampleCount t) :
    counterexampleTime k ≤ t := by
  rw [counterexampleCount, dite_eq_left ht] at hk
  by_contra hnot
  have hlt : t < counterexampleTime k := lt_of_not_ge hnot
  exact Nat.find_min (exists_counterexampleTime_gt ht) hk hlt
private lemma lt_counterexampleTime_iff_counterexampleCount_le {t : ℝ≥0} (ht : t < 1) (k : ℕ) :
    t < counterexampleTime k ↔ counterexampleCount t ≤ k := by
  constructor
  · intro h
    by_contra hle
    have hk : k < counterexampleCount t := not_le.mp hle
    exact not_lt_of_ge (counterexampleTime_le_of_lt_counterexampleCount ht hk) h
  · intro hle
    exact lt_of_lt_of_le (counterexampleCount_spec ht) (counterexampleTime_mono hle)
private lemma counterexampleTime_le_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) (k : ℕ) : counterexampleTime k ≤ t :=
  le_trans (counterexampleTime_lt_one k).le ht
/-- Under the stated hypotheses, proves
`counterexampleUnrevealed t = {none} ∪ {ω | ∃ k b, ω = some (k, b) ∧ counterexampleCount t ≤ k}`. -/
lemma counterexampleUnrevealed_eq_of_lt_one {t : ℝ≥0} (ht : t < 1) :
    counterexampleUnrevealed t = {none} ∪ {ω | ∃ k b, ω = some (k, b) ∧ counterexampleCount t ≤ k} := by
  ext ω
  cases ω with
  | none => simp [counterexampleUnrevealed]
  | some p =>
    rcases p with ⟨k, b⟩
    change t < counterexampleTime k ↔ some (k, b) ∈ {none} ∪
      {ω | ∃ k b, ω = some (k, b) ∧ counterexampleCount t ≤ k}
    rw [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      right
      exact ⟨k, b, rfl, (lt_counterexampleTime_iff_counterexampleCount_le ht k).1 h⟩
    · intro h
      rcases h with hnone | ⟨k', b', hEq, hk'⟩
      · simp at hnone
      · injection hEq with hpair
        have hkk : k = k' := congrArg Prod.fst hpair
        rw [hkk]
        exact (lt_counterexampleTime_iff_counterexampleCount_le ht k').2 hk'
/-- Under the stated hypotheses, proves `counterexampleUnrevealed t = {none}`. -/
lemma counterexampleUnrevealed_eq_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    counterexampleUnrevealed t = {none} := by
  ext ω
  cases ω with
  | none => simp [counterexampleUnrevealed]
  | some p =>
    rcases p with ⟨k, b⟩
    simp [counterexampleUnrevealed, not_lt.mpr (counterexampleTime_le_of_one_le ht k)]
private lemma exists_gt_counterexampleUnrevealed_eq (t : ℝ≥0) :
    ∃ u : ℝ≥0, t < u ∧ counterexampleUnrevealed u = counterexampleUnrevealed t := by
  by_cases ht : t < 1
  · let k := counterexampleCount t
    have htk : t < counterexampleTime k := counterexampleCount_spec ht
    let u : ℝ≥0 := (t + counterexampleTime k) / 2
    have htu : t < u := by
      apply NNReal.coe_lt_coe.mp
      dsimp [u]
      have : (t : ℝ) < (counterexampleTime k : ℝ) := NNReal.coe_lt_coe.mp htk
      linarith
    have huk : u < counterexampleTime k := by
      apply NNReal.coe_lt_coe.mp
      dsimp [u]
      have : (t : ℝ) < (counterexampleTime k : ℝ) := NNReal.coe_lt_coe.mp htk
      linarith
    refine ⟨u, htu, ?_⟩
    ext ω
    cases ω with
    | none => simp [counterexampleUnrevealed]
    | some p =>
      rcases p with ⟨j, b⟩
      simp only [counterexampleUnrevealed, Set.mem_ofPred_eq]
      constructor
      · intro huj
        exact lt_trans htu huj
      · intro htj
        have hkj : k ≤ j := (lt_counterexampleTime_iff_counterexampleCount_le ht j).mp htj
        exact lt_of_lt_of_le huk (counterexampleTime_mono hkj)
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    refine ⟨t + 1, by simp, ?_⟩
    ext ω
    cases ω with
    | none => simp [counterexampleUnrevealed]
    | some p =>
      rcases p with ⟨j, b⟩
      have htj : ¬ t < counterexampleTime j := not_lt.mpr (counterexampleTime_le_of_one_le ht1 j)
      have hle : t ≤ t + 1 := le_add_of_nonneg_right zero_le_one
      have huj : ¬ t + 1 < counterexampleTime j :=
        not_lt.mpr (counterexampleTime_le_of_one_le (le_trans ht1 hle) j)
      simp [counterexampleUnrevealed, htj, huj]
/-- Under the stated hypotheses, proves `counterexampleFiltration.IsRightContinuous`. -/
lemma counterexampleFiltration_isRightContinuous : counterexampleFiltration.IsRightContinuous := by
  constructor
  intro t
  rw [Filtration.rightCont_eq]
  obtain ⟨u, htu, hu⟩ := exists_gt_counterexampleUnrevealed_eq t
  have hEq : counterexampleFiltration u = counterexampleFiltration t := counterexampleFiltration_eq_of_unrevealed_eq hu
  have hle : (⨅ u > t, counterexampleFiltration u) ≤ counterexampleFiltration u := iInf₂_le_of_le u htu le_rfl
  rwa [hEq] at hle
private lemma measure_sum_smul_dirac_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (w : α → ℝ≥0∞) (s : Set α) :
    (Measure.sum fun ω => w ω • Measure.dirac ω) s = ∑' ω : s, w ω := by
  rw [Measure.sum_apply_of_countable]
  have h : ∀ ω : α, (w ω • Measure.dirac ω) s = Set.indicator s w ω := by
    intro ω
    by_cases hω : ω ∈ s
    · simp [hω]
    · simp [hω]
  simp_rw [h]
  rw [← tsum_subtype]
/-- The real weight assigning mass `(1 / 2) ^ (k + 2)` to `some (k, b)` and zero to `none`. -/
noncomputable def counterexampleQReal : CounterexampleSpace → ℝ
  | none => 0
  | some (k, _) => (1 / 2 : ℝ) ^ (k + 2)
/-- The real weight assigning mass `(1 / 2) ^ (k + 3)` to `some (k, b)` and `1 / 2` to `none`. -/
noncomputable def counterexamplePReal : CounterexampleSpace → ℝ
  | none => 1 / 2
  | some (k, _) => (1 / 2 : ℝ) ^ (k + 3)
/-- The nonnegative extended-real weight associated with `counterexampleQReal`. -/
noncomputable def counterexampleQWeight (ω : CounterexampleSpace) : ℝ≥0∞ := ENNReal.ofReal (counterexampleQReal ω)
/-- The nonnegative extended-real weight associated with `counterexamplePReal`. -/
noncomputable def counterexamplePWeight (ω : CounterexampleSpace) : ℝ≥0∞ := ENNReal.ofReal (counterexamplePReal ω)
/-- The weighted sum of Dirac measures defined by `counterexampleQWeight`. -/
noncomputable def counterexampleQ : Measure CounterexampleSpace :=
  Measure.sum fun ω => counterexampleQWeight ω • Measure.dirac ω
/-- The weighted sum of Dirac measures defined by `counterexamplePWeight`. -/
noncomputable def counterexampleP : Measure CounterexampleSpace :=
  Measure.sum fun ω => counterexamplePWeight ω • Measure.dirac ω
private lemma counterexamplePReal_pos (ω : CounterexampleSpace) : 0 < counterexamplePReal ω := by
  cases ω with
  | none => simp [counterexamplePReal]
  | some p =>
    rcases p with ⟨k, b⟩
    simp [counterexamplePReal]
/-- Under the stated hypotheses, proves `∑' ω : Option α, f ω = f none + ∑' a : α, f (some a)`. -/
lemma tsum_option_ennreal {α : Type} (f : Option α → ℝ≥0∞) :
    ∑' ω : Option α, f ω = f none + ∑' a : α, f (some a) := by
  let e : (α ⊕ PUnit.{1}) ≃ Option α := (Equiv.optionEquivSumPUnit.{0, 0} α).symm
  calc
    ∑' ω : Option α, f ω = ∑' c : α ⊕ PUnit.{1}, f (e c) := (e.tsum_eq f).symm
    _ = (∑' a : α, f (e (Sum.inl a))) + ∑' u : PUnit.{1}, f (e (Sum.inr u)) := by
          rw [Summable.tsum_sum (f := fun c : α ⊕ PUnit.{1} => f (e c))
            ENNReal.summable ENNReal.summable]
    _ = f none + ∑' a : α, f (some a) := by
          simp [e, add_comm]
/-- Under the stated hypotheses, proves `Summable fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 2))`. -/
lemma real_q_summable : Summable fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 2)) := by
  have hgeom : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 2)))
      = fun k : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    funext k
    rw [pow_succ, pow_succ]
    ring
  rw [heq]
  exact hgeom.mul_left (1 / 2)

private lemma real_p_summable : Summable fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 3)) := by
  have hgeom : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 3)))
      = fun k : ℕ => (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    funext k
    rw [pow_succ, pow_succ, pow_succ]
    ring
  rw [heq]
  exact hgeom.mul_left (1 / 4)
/-- Under the stated hypotheses, proves `∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 2)) = 1`. -/
lemma real_q_sum : ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 2)) = 1 := by
  have geom : ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 2))
        = ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) := by
          congr with k
          rw [pow_succ]
          ring
    _ = (1 / 2 : ℝ) * ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) := by
          rw [← tsum_mul_left]
          congr with k
          rw [pow_succ]
          ring
    _ = 1 := by rw [geom]; norm_num

private lemma real_p_sum : (1 / 2 : ℝ) + ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 3)) = 1 := by
  have geom : ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h : ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 3)) = 1 / 2 := by
    calc
      ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (k + 3))
          = (1 / 4 : ℝ) * ∑' k : ℕ, ((1 / 2 : ℝ) ^ k) := by
            rw [← tsum_mul_left]
            congr with k
            rw [pow_succ, pow_succ, pow_succ]
            ring
      _ = 1 / 2 := by rw [geom]; norm_num
  rw [h]; norm_num

private lemma counterexampleQWeight_tsum : ∑' ω : CounterexampleSpace, counterexampleQWeight ω = 1 := by
  rw [tsum_option_ennreal]
  have hnone : counterexampleQWeight none = 0 := by simp [counterexampleQWeight, counterexampleQReal]
  rw [hnone, zero_add]
  have hprod : (∑' p : ℕ × Bool, counterexampleQWeight (some p))
      = ∑' k : ℕ, ∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
    calc
      ∑' p : ℕ × Bool, counterexampleQWeight (some p)
          = ∑' k : ℕ, ∑' b : Bool, counterexampleQWeight (some (k, b)) := by
              simpa using (ENNReal.tsum_prod (f := fun k b => counterexampleQWeight (some (k, b))))
      _ = ∑' k : ℕ, ∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
              apply tsum_congr
              intro k
              apply tsum_congr
              intro b
              simp [counterexampleQWeight, counterexampleQReal]
  rw [hprod]
  have hinner : ∀ k : ℕ, (∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)))
      = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 2))) := by
    intro k
    rw [tsum_bool]
    rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))
        = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 2))) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring]
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 2)))
    (fun k => by positivity) real_q_summable]
  rw [real_q_sum]
  simp

private lemma counterexamplePWeight_tsum : ∑' ω : CounterexampleSpace, counterexamplePWeight ω = 1 := by
  rw [tsum_option_ennreal]
  have hprod : (∑' p : ℕ × Bool, counterexamplePWeight (some p))
      = ∑' k : ℕ, ∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) := by
    calc
      ∑' p : ℕ × Bool, counterexamplePWeight (some p)
          = ∑' k : ℕ, ∑' b : Bool, counterexamplePWeight (some (k, b)) := by
              simpa using (ENNReal.tsum_prod (f := fun k b => counterexamplePWeight (some (k, b))))
      _ = ∑' k : ℕ, ∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) := by
              apply tsum_congr
              intro k
              apply tsum_congr
              intro b
              simp [counterexamplePWeight, counterexamplePReal]
  rw [hprod]
  have hinner : ∀ k : ℕ, (∑' b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)))
      = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 3))) := by
    intro k
    rw [tsum_bool]
    rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 3))
        = ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (k + 3))) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring]
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (k + 3)))
    (fun k => by positivity) real_p_summable]
  have hnone : counterexamplePWeight none = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp [counterexamplePWeight, counterexamplePReal]
  rw [hnone, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (tsum_nonneg fun k => by positivity)]
  rw [real_p_sum]
  simp

/-- The counterexample measure `Q` is a probability measure. -/
lemma counterexampleQ_univ : counterexampleQ Set.univ = 1 := by
  rw [counterexampleQ, Measure.sum_apply_of_countable]
  simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact counterexampleQWeight_tsum

/-- The counterexample measure `P` is a probability measure. -/
lemma counterexampleP_univ : counterexampleP Set.univ = 1 := by
  rw [counterexampleP, Measure.sum_apply_of_countable]
  simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact counterexamplePWeight_tsum

local instance counterexampleProbabilityQ : IsProbabilityMeasure counterexampleQ := ⟨counterexampleQ_univ⟩

local instance counterexampleProbabilityP : IsProbabilityMeasure counterexampleP := ⟨counterexampleP_univ⟩
/-- Under the stated hypotheses, proves `counterexampleQ {ω} = counterexampleQWeight ω`. -/
lemma counterexampleQ_singleton (ω : CounterexampleSpace) : counterexampleQ {ω} = counterexampleQWeight ω := by
  rw [counterexampleQ, Measure.sum_smul_dirac_singleton]
private lemma counterexampleP_singleton (ω : CounterexampleSpace) : counterexampleP {ω} = counterexamplePWeight ω := by
  rw [counterexampleP, Measure.sum_smul_dirac_singleton]
/-- Under the stated hypotheses, proves `counterexampleQ A = ∑' ω : A, counterexampleQWeight ω`. -/
lemma counterexampleQ_apply (A : Set CounterexampleSpace) : counterexampleQ A = ∑' ω : A, counterexampleQWeight ω := by
  rw [counterexampleQ, measure_sum_smul_dirac_apply]
/-- Under the stated hypotheses, proves `counterexampleP A = ∑' ω : A, counterexamplePWeight ω`. -/
lemma counterexampleP_apply (A : Set CounterexampleSpace) : counterexampleP A = ∑' ω : A, counterexamplePWeight ω := by
  rw [counterexampleP, measure_sum_smul_dirac_apply]
/-- Under the stated hypotheses, proves `0 < counterexamplePWeight ω`. -/
lemma counterexamplePWeight_pos (ω : CounterexampleSpace) : 0 < counterexamplePWeight ω := by
  rw [counterexamplePWeight, ENNReal.ofReal_pos]
  exact counterexamplePReal_pos ω
private lemma counterexampleP_singleton_pos (ω : CounterexampleSpace) : 0 < counterexampleP {ω} := by
  rw [counterexampleP_singleton]
  exact counterexamplePWeight_pos ω
/-- Under the stated hypotheses, proves `counterexampleQ {none} = 0`. -/
lemma counterexampleQ_singleton_none : counterexampleQ {none} = 0 := by
  rw [counterexampleQ_singleton]
  simp [counterexampleQWeight, counterexampleQReal]
/-- Under the stated hypotheses, proves `counterexampleP {none} = ENNReal.ofReal (1 / 2 : ℝ)`. -/
lemma counterexampleP_singleton_none : counterexampleP {none} = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [counterexampleP_singleton]
  simp [counterexamplePWeight, counterexamplePReal]
/-- Under the stated hypotheses, proves `counterexampleQ A = 2 * counterexampleP A`. -/
lemma counterexampleQ_apply_eq_two_mul_counterexampleP {t : ℝ≥0} {A : Set CounterexampleSpace}
    (hA : A ⊆ counterexampleRevealed t) : counterexampleQ A = 2 * counterexampleP A := by
  rw [counterexampleQ_apply, counterexampleP_apply]
  have hpt : ∀ ω : A, counterexampleQWeight ω.1 = 2 * counterexamplePWeight ω.1 := by
    intro ω
    rcases (mem_counterexampleRevealed_iff).1 (hA ω.2) with ⟨k, b, hEq, _⟩
    rw [hEq]
    simp only [counterexampleQWeight, counterexamplePWeight, counterexampleQReal, counterexamplePReal]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ]
    ring
  calc
    ∑' ω : A, counterexampleQWeight ω = ∑' ω : A, (2 * counterexamplePWeight ω) := tsum_congr hpt
    _ = 2 * ∑' ω : A, counterexamplePWeight ω := ENNReal.tsum_mul_left
/-- Under the stated hypotheses, proves `counterexampleQ ≪ counterexampleP`. -/
lemma counterexampleQ_absolutelyContinuous_counterexampleP : counterexampleQ ≪ counterexampleP := by
  intro s hs
  by_contra hne
  have hnonempty : s.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => hne (by simp [h])
  rcases hnonempty with ⟨ω, hω⟩
  have hpos : 0 < counterexampleP {ω} := counterexampleP_singleton_pos ω
  have hle : counterexampleP {ω} ≤ counterexampleP s := measure_mono (Set.singleton_subset_iff.mpr hω)
  have htop : counterexampleP {ω} ≤ 0 := by simpa [hs] using hle
  exact (not_lt_of_ge htop) hpos
private lemma counterexampleP_null_imp_empty {s : Set CounterexampleSpace} (hs : counterexampleP s = 0) : s = ∅ := by
  by_contra hne
  have hnonempty : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  rcases hnonempty with ⟨ω, hω⟩
  have hpos : 0 < counterexampleP {ω} := counterexampleP_singleton_pos ω
  have hle : counterexampleP {ω} ≤ counterexampleP s := measure_mono (Set.singleton_subset_iff.mpr hω)
  have htop : counterexampleP {ω} ≤ 0 := by simpa [hs] using hle
  exact (not_lt_of_ge htop) hpos
/-- Under the stated hypotheses, proves `counterexampleFiltration.IsCompleteFor counterexampleP`. -/
lemma counterexampleFiltration_isCompleteFor : counterexampleFiltration.IsCompleteFor counterexampleP := by
  constructor
  · constructor
    intro s _hs
    exact MeasurableSpace.measurableSet_top
  · intro t A hA
    have hAempty : A = ∅ := counterexampleP_null_imp_empty hA
    rw [hAempty]
    exact @MeasurableSet.empty CounterexampleSpace (counterexampleFiltration t)
/-- The density value `2 * (1 / 2) ^ j / (1 + (1 / 2) ^ j)`. -/
noncomputable def counterexampleDensityAtCount (j : ℕ) : ℝ :=
  2 * ((1 / 2 : ℝ) ^ j) / (1 + (1 / 2 : ℝ) ^ j)
/-- The density at `counterexampleCount t` for `t < 1`, and zero thereafter. -/
noncomputable def counterexampleDensityValue (t : ℝ≥0) : ℝ :=
  if t < 1 then counterexampleDensityAtCount (counterexampleCount t) else 0
/-- Under the stated hypotheses, proves `0 ≤ counterexampleDensityAtCount j`. -/
lemma counterexampleDensityAtCount_nonneg (j : ℕ) : 0 ≤ counterexampleDensityAtCount j := by
  unfold counterexampleDensityAtCount
  positivity
private lemma counterexampleDensityAtCount_le_two (j : ℕ) : counterexampleDensityAtCount j ≤ 2 := by
  unfold counterexampleDensityAtCount
  have hq : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hq1 : 0 < 1 + (1 / 2 : ℝ) ^ j := by positivity
  rw [div_le_iff₀ hq1]
  linarith
private lemma counterexampleDensityAtCount_antitone : Antitone counterexampleDensityAtCount := by
  intro j l hjl
  unfold counterexampleDensityAtCount
  have hqj : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hql : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
  have hq : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ j :=
    (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2 hjl
  have hdenj : 0 < 1 + (1 / 2 : ℝ) ^ j := by positivity
  have hdenl : 0 < 1 + (1 / 2 : ℝ) ^ l := by positivity
  rw [div_le_div_iff₀ hdenl hdenj]
  nlinarith
/-- Under the stated hypotheses, proves `0 ≤ counterexampleDensityValue t`. -/
lemma counterexampleDensityValue_nonneg (t : ℝ≥0) : 0 ≤ counterexampleDensityValue t := by
  unfold counterexampleDensityValue
  split_ifs with ht
  · exact counterexampleDensityAtCount_nonneg _
  · norm_num
private lemma counterexampleDensityValue_le_two (t : ℝ≥0) : counterexampleDensityValue t ≤ 2 := by
  unfold counterexampleDensityValue
  split_ifs with ht
  · exact counterexampleDensityAtCount_le_two _
  · norm_num
private lemma counterexampleCount_mono {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t < 1) :
    counterexampleCount s ≤ counterexampleCount t := by
  by_contra hnot
  have hlt : counterexampleCount t < counterexampleCount s := not_le.mp hnot
  have hle : counterexampleTime (counterexampleCount t) ≤ s := counterexampleTime_le_of_lt_counterexampleCount hs hlt
  have hspec : t < counterexampleTime (counterexampleCount t) := counterexampleCount_spec ht
  exact not_lt_of_ge (le_trans hle hst) hspec
private lemma counterexampleDensityValue_antitone : Antitone counterexampleDensityValue := by
  intro s t hst
  by_cases ht : t < 1
  · have hs : s < 1 := lt_of_le_of_lt hst ht
    unfold counterexampleDensityValue
    rw [ite_eq_left hs, ite_eq_left ht]
    exact counterexampleDensityAtCount_antitone (counterexampleCount_mono hs hst ht)
  · unfold counterexampleDensityValue
    rw [ite_eq_right ht]
    exact counterexampleDensityValue_nonneg s
private lemma counterexampleCount_eq_of_mem_interval {t s : ℝ≥0} (ht : t < 1) (hst : t ≤ s)
    (hs : s < counterexampleTime (counterexampleCount t)) : counterexampleCount s = counterexampleCount t := by
  set j := counterexampleCount t
  have hsj : s < 1 := lt_of_lt_of_le hs (counterexampleTime_lt_one j).le
  have hle : counterexampleCount s ≤ j := (lt_counterexampleTime_iff_counterexampleCount_le hsj j).1 hs
  have hge : j ≤ counterexampleCount s := by
    by_contra hnot
    have hk : counterexampleCount s < j := not_le.mp hnot
    have hcounterexample : counterexampleTime (counterexampleCount s) ≤ t := counterexampleTime_le_of_lt_counterexampleCount ht hk
    have : s < counterexampleTime (counterexampleCount s) := counterexampleCount_spec hsj
    exact not_lt_of_ge (le_trans hcounterexample hst) this
  exact le_antisymm hle hge
private lemma counterexampleDensityValue_isRightContinuous : IsRightContinuous counterexampleDensityValue := by
  intro t
  by_cases ht : t < 1
  · have htu : t < counterexampleTime (counterexampleCount t) := counterexampleCount_spec ht
    have heq : counterexampleDensityValue =ᶠ[𝓝[>] t] (fun _ => counterexampleDensityValue t) := by
      filter_upwards [Ioo_mem_nhdsGT htu] with s hs
      have hst : t ≤ s := hs.1.le
      have hcount := counterexampleCount_eq_of_mem_interval ht hst hs.2
      have hs1 : s < 1 := lt_of_lt_of_le hs.2 (counterexampleTime_lt_one _).le
      unfold counterexampleDensityValue
      rw [ite_eq_left hs1, ite_eq_left ht, hcount]
    exact tendsto_const_nhds.congr' heq.symm
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    have heq : counterexampleDensityValue =ᶠ[𝓝[>] t] (fun _ => counterexampleDensityValue t) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : 1 ≤ s := le_trans ht1 hs.le
      unfold counterexampleDensityValue
      rw [ite_eq_right (not_lt.mpr hs1), ite_eq_right ht]
    exact tendsto_const_nhds.congr' heq.symm
private lemma isCadlag_counterexampleDensityValue : IsCadlag counterexampleDensityValue where
  isRightContinuous := counterexampleDensityValue_isRightContinuous
  tendsto_nhdsLT := fun t => ⟨_, counterexampleDensityValue_antitone.tendsto_nhdsLT t⟩
/-- The process equal to `2` on revealed states and to `counterexampleDensityValue` elsewhere. -/
noncomputable def counterexampleZ (t : ℝ≥0) (ω : CounterexampleSpace) : ℝ := by
  classical
  exact if ω ∈ counterexampleRevealed t then 2 else counterexampleDensityValue t
private lemma counterexampleZ_none (t : ℝ≥0) : counterexampleZ t none = counterexampleDensityValue t := by
  simp [counterexampleZ, counterexampleRevealed, counterexampleUnrevealed]
/-- Under the stated hypotheses, proves
`counterexampleZ t (some (k, b)) = if counterexampleTime k ≤ t then 2 else counterexampleDensityValue t`.
-/
lemma counterexampleZ_some (t : ℝ≥0) (k : ℕ) (b : Bool) :
    counterexampleZ t (some (k, b)) = if counterexampleTime k ≤ t then 2 else counterexampleDensityValue t := by
  simp [counterexampleZ, counterexampleRevealed, counterexampleUnrevealed, not_lt]
private lemma counterexampleCount_zero : counterexampleCount 0 = 0 := by
  have hlt : (0 : ℝ≥0) < counterexampleTime 0 := by
    rw [counterexampleTime_zero]
    norm_num
  have hle : counterexampleCount 0 ≤ 0 :=
    (lt_counterexampleTime_iff_counterexampleCount_le (by norm_num : (0 : ℝ≥0) < 1) 0).1 hlt
  exact Nat.le_zero.mp hle
/-- Under the stated hypotheses, proves `counterexampleZ 0 = fun _ => 1`. -/
lemma counterexampleZ_zero : counterexampleZ 0 = fun _ => 1 := by
  funext ω
  cases ω with
  | none =>
    rw [counterexampleZ_none]
    unfold counterexampleDensityValue
    rw [ite_eq_left (by norm_num : (0 : ℝ≥0) < 1), counterexampleCount_zero]
    norm_num [counterexampleDensityAtCount]
  | some p =>
    rcases p with ⟨k, b⟩
    rw [counterexampleZ_some]
    have hnot : ¬ counterexampleTime k ≤ 0 := not_le.mpr
      (lt_of_lt_of_le (by rw [counterexampleTime_zero]; norm_num) (counterexampleTime_mono (Nat.zero_le k)))
    rw [ite_eq_right hnot]
    unfold counterexampleDensityValue
    rw [ite_eq_left (by norm_num : (0 : ℝ≥0) < 1), counterexampleCount_zero]
    norm_num [counterexampleDensityAtCount]
/-- Under the stated hypotheses, proves `|counterexampleZ t ω| ≤ 2`. -/
lemma counterexampleZ_abs_le_two (t : ℝ≥0) (ω : CounterexampleSpace) : |counterexampleZ t ω| ≤ 2 := by
  by_cases h : ω ∈ counterexampleRevealed t
  · have hz : counterexampleZ t ω = 2 := by
      rw [counterexampleZ, ite_eq_left h]
    rw [hz]
    norm_num
  · have hz : counterexampleZ t ω = counterexampleDensityValue t := by
      rw [counterexampleZ, ite_eq_right h]
    rw [hz, abs_of_nonneg (counterexampleDensityValue_nonneg t)]
    exact counterexampleDensityValue_le_two t
/-- The signed dyadic process jumping at the counterexample times. -/
noncomputable def counterexampleX (t : ℝ≥0) (ω : CounterexampleSpace) : ℝ :=
  match ω with
  | none => 0
  | some (k, b) =>
    if counterexampleTime k ≤ t then (if b then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)) else 0
/-- Under the stated hypotheses, proves `counterexampleX 0 = fun _ => 0`. -/
lemma counterexampleX_zero : counterexampleX 0 = fun _ => 0 := by
  funext ω
  cases ω with
  | none => rfl
  | some p =>
    rcases p with ⟨k, b⟩
    simp only [counterexampleX]
    have hpos : (0 : ℝ≥0) < counterexampleTime k :=
      lt_of_lt_of_le (by rw [counterexampleTime_zero]; norm_num) (counterexampleTime_mono (Nat.zero_le k))
    have hnot : ¬ counterexampleTime k ≤ 0 := not_le.mpr hpos
    rw [ite_eq_right hnot]
/-- Under the stated hypotheses, proves `IsCadlag fun t : ℝ≥0 => if a ≤ t then c else 0`. -/
lemma isCadlag_step (a : ℝ≥0) (c : ℝ) :
    IsCadlag fun t : ℝ≥0 => if a ≤ t then c else 0 := by
  constructor
  · intro t
    by_cases h : a ≤ t
    · have heq : (fun s : ℝ≥0 => if a ≤ s then c else 0) =ᶠ[𝓝[>] t] (fun _ => c) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hle : a ≤ s := le_trans h hs.le
        simp [hle]
      unfold ContinuousWithinAt
      simpa [h] using tendsto_const_nhds.congr' heq.symm
    · have hlt : t < a := lt_of_not_ge h
      have heq : (fun s : ℝ≥0 => if a ≤ s then c else 0) =ᶠ[𝓝[>] t] (fun _ => 0) := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        have hnot : ¬ a ≤ s := not_le.mpr hs.2
        simp [hnot]
      unfold ContinuousWithinAt
      simpa [h] using tendsto_const_nhds.congr' heq.symm
  · intro t
    by_cases h : t ≤ a
    · have heq : (fun s : ℝ≥0 => if a ≤ s then c else 0) =ᶠ[𝓝[<] t] (fun _ => 0) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hnot : ¬ a ≤ s := not_le.mpr (lt_of_lt_of_le hs h)
        simp [hnot]
      exact ⟨0, tendsto_const_nhds.congr' heq.symm⟩
    · have hlt : a < t := lt_of_not_ge h
      have heq : (fun s : ℝ≥0 => if a ≤ s then c else 0) =ᶠ[𝓝[<] t] (fun _ => c) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        have hle : a ≤ s := le_of_lt hs.1
        simp [hle]
      exact ⟨c, tendsto_const_nhds.congr' heq.symm⟩
/-- Under the stated hypotheses, proves `IsCadlag fun t => counterexampleX t ω`. -/
lemma isCadlag_counterexampleX (ω : CounterexampleSpace) : IsCadlag fun t => counterexampleX t ω := by
  cases ω with
  | none =>
    have hfun : (fun t => counterexampleX t none) = fun _ => (0 : ℝ) := rfl
    rw [hfun]
    exact IsCadlag.const
  | some p =>
    rcases p with ⟨k, b⟩
    have hfun : (fun t => counterexampleX t (some (k, b)))
        = fun t : ℝ≥0 => if counterexampleTime k ≤ t then (if b then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)) else 0 := rfl
    rw [hfun]
    exact isCadlag_step (counterexampleTime k) _
private lemma counterexampleX_eq_zero_on_unrevealed {t : ℝ≥0} {ω : CounterexampleSpace}
    (hω : ω ∈ counterexampleUnrevealed t) : counterexampleX t ω = 0 := by
  cases ω with
  | none => rfl
  | some p =>
    rcases p with ⟨k, b⟩
    simp only [counterexampleUnrevealed, Set.mem_ofPred_eq] at hω
    simp only [counterexampleX]
    rw [ite_eq_right (not_le.mpr hω)]
/-- Under the stated hypotheses, proves `Measurable[counterexampleMeasurable t] f`. -/
lemma measurable_counterexampleMeasurable_of_eq_on_unrevealed {t : ℝ≥0}
    {f : CounterexampleSpace → ℝ} {c : ℝ} (hf : ∀ ω ∈ counterexampleUnrevealed t, f ω = c) :
    Measurable[counterexampleMeasurable t] f := by
  intro B hB
  change (f ⁻¹' B) ⊆ counterexampleRevealed t ∨ counterexampleUnrevealed t ⊆ f ⁻¹' B
  by_cases hc : c ∈ B
  · right
    intro ω hω
    change f ω ∈ B
    rw [hf ω hω]
    exact hc
  · left
    intro ω hω
    by_contra hωR
    have hωU : ω ∈ counterexampleUnrevealed t := by simpa [counterexampleRevealed] using hωR
    have hfc : f ω = c := hf ω hωU
    have : f ω ∈ B := hω
    rw [hfc] at this
    exact hc this
/-- Under the stated hypotheses, proves `Adapted counterexampleFiltration counterexampleX`. -/
lemma counterexampleX_adapted : Adapted counterexampleFiltration counterexampleX := by
  intro t
  exact measurable_counterexampleMeasurable_of_eq_on_unrevealed
    (c := 0) (fun ω hω => counterexampleX_eq_zero_on_unrevealed hω)
/-- Under the stated hypotheses, proves `IsCadlag fun t => counterexampleZ t ω`. -/
lemma isCadlag_counterexampleZ (ω : CounterexampleSpace) : IsCadlag fun t => counterexampleZ t ω := by
  cases ω with
  | none =>
    have hfun : (fun t => counterexampleZ t none) = counterexampleDensityValue := by
      funext t
      exact counterexampleZ_none t
    rw [hfun]
    exact isCadlag_counterexampleDensityValue
  | some p =>
    rcases p with ⟨k, b⟩
    have hfun : (fun t => counterexampleZ t (some (k, b)))
        = fun t : ℝ≥0 => if counterexampleTime k ≤ t then 2 else counterexampleDensityValue t := by
      funext t
      exact counterexampleZ_some t k b
    rw [hfun]
    constructor
    · intro t
      by_cases htk : counterexampleTime k ≤ t
      · have heq : (fun s : ℝ≥0 => if counterexampleTime k ≤ s then 2 else counterexampleDensityValue s)
            =ᶠ[𝓝[>] t] (fun _ => 2) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hks : counterexampleTime k ≤ s := le_trans htk hs.le
          simp [hks]
        unfold ContinuousWithinAt
        simpa [htk] using tendsto_const_nhds.congr' heq.symm
      · have hlt : t < counterexampleTime k := lt_of_not_ge htk
        have heq : (fun s : ℝ≥0 => if counterexampleTime k ≤ s then 2 else counterexampleDensityValue s)
            =ᶠ[𝓝[>] t] counterexampleDensityValue := by
          filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
          have hsk : ¬ counterexampleTime k ≤ s := not_le.mpr hs.2
          simp [hsk]
        have hcont := counterexampleDensityValue_isRightContinuous t
        unfold ContinuousWithinAt
        simpa [htk] using (tendsto_congr' heq).2 hcont
    · intro t
      by_cases htk : t ≤ counterexampleTime k
      · have heq : (fun s : ℝ≥0 => if counterexampleTime k ≤ s then 2 else counterexampleDensityValue s)
            =ᶠ[𝓝[<] t] counterexampleDensityValue := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsk : ¬ counterexampleTime k ≤ s := not_le.mpr (lt_of_lt_of_le hs htk)
          simp [hsk]
        exact ⟨_, (tendsto_congr' heq).2 (counterexampleDensityValue_antitone.tendsto_nhdsLT t)⟩
      · have hlt : counterexampleTime k < t := lt_of_not_ge htk
        have heq : (fun s : ℝ≥0 => if counterexampleTime k ≤ s then 2 else counterexampleDensityValue s)
            =ᶠ[𝓝[<] t] (fun _ => 2) := by
          filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
          have hks : counterexampleTime k ≤ s := le_of_lt hs.1
          simp [hks]
        exact ⟨2, tendsto_const_nhds.congr' heq.symm⟩
/-- Under the stated hypotheses, proves `MeasurableSet s`. -/
lemma counterexample_measurableSet_all (s : Set CounterexampleSpace) : MeasurableSet s := by
  exact MeasurableSet.of_discrete

end Counterexample

end Kallenberg.Internal.BrownianCalculus
