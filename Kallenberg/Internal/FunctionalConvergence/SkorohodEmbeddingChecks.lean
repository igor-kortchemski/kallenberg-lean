/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.BorelCantelli
public import Mathlib.Topology.Order.IntermediateValue
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Auxiliary results

Checks of the two-point laws, of the hitting time, of the optional times and of the counting
process.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Two-point centered measures -/

private lemma eq_smul_dirac_of_compl_eq_zero {μ : Measure ℝ} {x : ℝ} (hμ : μ {x}ᶜ = 0) :
    μ = μ {x} • Measure.dirac x := by
  calc
    μ = μ.restrict {x} + μ.restrict {x}ᶜ :=
      (Measure.restrict_add_restrict_compl (μ := μ) (s := {x}) (measurableSet_singleton x)).symm
    _ = μ.restrict {x} := by rw [Measure.restrict_eq_zero.mpr hμ, add_zero]
    _ = μ {x} • Measure.dirac x := Measure.restrict_singleton μ x

private lemma eq_add_smul_dirac_of_compl_eq_zero {μ : Measure ℝ} {a b : ℝ} (hab : a ≠ b)
    (hμ : μ {a, b}ᶜ = 0) :
    μ = μ {a} • Measure.dirac a + μ {b} • Measure.dirac b := by
  have hmeas : MeasurableSet ({a, b} : Set ℝ) := by simp
  have hset : ({a, b} : Set ℝ) = {a} ∪ {b} := by
    ext x
    simp [or_comm]
  have hdecomp : μ = μ.restrict {a, b} := by
    calc
      μ = μ.restrict {a, b} + μ.restrict {a, b}ᶜ :=
        (Measure.restrict_add_restrict_compl (μ := μ) (s := {a, b}) hmeas).symm
      _ = μ.restrict {a, b} := by rw [Measure.restrict_eq_zero.mpr hμ, add_zero]
  calc
    μ = μ.restrict {a, b} := hdecomp
    _ = μ.restrict ({a} ∪ {b}) := by rw [hset]
    _ = μ.restrict {a} + μ.restrict {b} := by
      rw [Measure.restrict_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b)]
    _ = μ {a} • Measure.dirac a + μ {b} • Measure.dirac b := by
      rw [Measure.restrict_singleton, Measure.restrict_singleton]

private lemma integral_id_smul_dirac (c : ℝ≥0∞) (a : ℝ) :
    ∫ x : ℝ, x ∂(c • Measure.dirac a) = c.toReal * a := by
  rw [integral_smul_measure, integral_dirac]
  simp [smul_eq_mul]

private lemma integral_id_add_smul_dirac {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) (a b : ℝ) :
    ∫ x : ℝ, x ∂(p • Measure.dirac a + q • Measure.dirac b) = p.toReal * a + q.toReal * b := by
  rw [integral_add_measure]
  · rw [integral_id_smul_dirac, integral_id_smul_dirac]
  · exact (integrable_dirac (f := fun x : ℝ ↦ x) (a := a) (by simp)).smul_measure hp
  · exact (integrable_dirac (f := fun x : ℝ ↦ x) (a := b) (by simp)).smul_measure hq

private lemma centeredTwoPoint_isProbabilityMeasure (a b : ℝ) :
    IsProbabilityMeasure (Measure.centeredTwoPoint a b) := by
  rw [isProbabilityMeasure_iff]
  unfold Measure.centeredTwoPoint
  split_ifs with h
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ a),
      Measure.dirac_apply_of_mem (Set.mem_univ b)]
    simp only [smul_eq_mul, mul_one]
    have hba : 0 < b - a := sub_pos.mpr (lt_trans h.1 h.2)
    have h1 : 0 ≤ b / (b - a) := div_nonneg (le_of_lt h.2) (le_of_lt hba)
    have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr (le_of_lt h.1)) (le_of_lt hba)
    have hsum : b / (b - a) + -a / (b - a) = 1 := by
      field_simp [ne_of_gt hba]
      ring
    rw [← ENNReal.ofReal_add h1 h2, hsum, ENNReal.ofReal_one]
  · simp

private lemma centeredTwoPoint_compl_eq_zero {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Measure.centeredTwoPoint a b {a, b}ᶜ = 0 := by
  unfold Measure.centeredTwoPoint
  split_ifs with h
  · have ha_mem : a ∈ ({a, b} : Set ℝ) := by simp
    have hb_mem : b ∈ ({a, b} : Set ℝ) := by simp
    simp [Measure.add_apply, Measure.smul_apply, Set.mem_compl_iff, ha_mem, hb_mem]
  · have hzero : (0 : ℝ) = a ∨ (0 : ℝ) = b := by
      rcases eq_or_lt_of_le ha with ha' | ha'
      · exact Or.inl ha'.symm
      · right
        exact le_antisymm hb (not_lt.mp fun hb' => h ⟨ha', hb'⟩)
    rcases hzero with ha0 | hb0
    · rw [← ha0]
      simp
    · rw [← hb0]
      simp

private lemma integral_id_centeredTwoPoint (a b : ℝ) :
    ∫ x : ℝ, x ∂Measure.centeredTwoPoint a b = 0 := by
  unfold Measure.centeredTwoPoint
  split_ifs with h
  · have hba : 0 < b - a := sub_pos.mpr (lt_trans h.1 h.2)
    have h1 : 0 ≤ b / (b - a) := div_nonneg (le_of_lt h.2) (le_of_lt hba)
    have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr (le_of_lt h.1)) (le_of_lt hba)
    rw [integral_id_add_smul_dirac (ENNReal.ofReal_ne_top) (ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
    field_simp [ne_of_gt hba]
    ring
  · simp [integral_dirac]

/-- [kallenberg2021], before Lemma 22.4: for `a ≤ 0 ≤ b`, the law `ν_{a, b}` is the only probability
measure on `{a, b}` with mean `0`. -/
theorem eq_centeredTwoPoint_iff {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {ν : Measure ℝ} :
    ν = Measure.centeredTwoPoint a b ↔ IsProbabilityMeasure ν ∧ ν {a, b}ᶜ = 0 ∧ ∫ x, x ∂ν = 0 := by
  constructor
  · intro hν
    subst hν
    exact ⟨centeredTwoPoint_isProbabilityMeasure a b, centeredTwoPoint_compl_eq_zero ha hb,
      integral_id_centeredTwoPoint a b⟩
  · rintro ⟨hprob, hsupp, hint⟩
    have hne_top : ∀ x : ℝ, ν {x} ≠ ∞ := fun x =>
      measure_ne_top_of_subset (Set.subset_univ _) (by
        rw [hprob.measure_univ]
        exact ENNReal.one_ne_top)
    by_cases hmid : a < 0 ∧ 0 < b
    · have hab : a ≠ b := ne_of_lt (lt_trans hmid.1 hmid.2)
      have hdecomp := eq_add_smul_dirac_of_compl_eq_zero (μ := ν) hab hsupp
      have hsum : ν {a} + ν {b} = 1 := by
        have := hprob.measure_univ
        rw [hdecomp] at this
        simpa [Measure.add_apply, Measure.smul_apply] using this
      have hint' : (ν {a}).toReal * a + (ν {b}).toReal * b = 0 := by
        have := hint
        rw [hdecomp] at this
        rwa [integral_id_add_smul_dirac (hne_top a) (hne_top b)] at this
      have hPsum : (ν {a}).toReal + (ν {b}).toReal = 1 := by
        have := congrArg ENNReal.toReal hsum
        rwa [ENNReal.toReal_add (hne_top a) (hne_top b), ENNReal.toReal_one] at this
      have hba : 0 < b - a := sub_pos.mpr (lt_trans hmid.1 hmid.2)
      have hP : (ν {a}).toReal = b / (b - a) := by
        have hlin : (ν {a}).toReal * a + (1 - (ν {a}).toReal) * b = 0 := by
          have hQ : (ν {b}).toReal = 1 - (ν {a}).toReal := by linarith
          rw [← hQ]
          exact hint'
        have hmul : (ν {a}).toReal * (b - a) = b := by linarith
        exact (eq_div_iff (ne_of_gt hba)).mpr hmul
      have hQ : (ν {b}).toReal = -a / (b - a) := by
        have hQsum : (ν {b}).toReal = 1 - (ν {a}).toReal := by linarith
        rw [hQsum, hP]
        field_simp [ne_of_gt hba]
        ring
      have hpa : ν {a} = ENNReal.ofReal (b / (b - a)) := by
        rw [← hP, ENNReal.ofReal_toReal (hne_top a)]
      have hqb : ν {b} = ENNReal.ofReal (-a / (b - a)) := by
        rw [← hQ, ENNReal.ofReal_toReal (hne_top b)]
      have hcent : Measure.centeredTwoPoint a b =
          ENNReal.ofReal (b / (b - a)) • Measure.dirac a +
            ENNReal.ofReal (-a / (b - a)) • Measure.dirac b := by
        rw [Measure.centeredTwoPoint, ite_eq_left hmid]
      rw [hdecomp, hcent, hpa, hqb]
    · have hcent : Measure.centeredTwoPoint a b = Measure.dirac 0 := by
        rw [Measure.centeredTwoPoint, ite_eq_right hmid]
      rw [hcent]
      by_cases hab : a = b
      · have ha0 : a = 0 := le_antisymm ha (hab ▸ hb)
        have hb0 : b = 0 := hab ▸ ha0
        subst ha0
        subst hb0
        have hsupp0 : ν {0}ᶜ = 0 := by simpa using hsupp
        have hdecomp0 := eq_smul_dirac_of_compl_eq_zero (μ := ν) hsupp0
        have hp1 : ν {0} = 1 := by
          have := hprob.measure_univ
          rw [hdecomp0] at this
          simpa using this
        rw [hdecomp0, hp1, one_smul]
      · have hdecomp := eq_add_smul_dirac_of_compl_eq_zero (μ := ν) hab hsupp
        have hsum : ν {a} + ν {b} = 1 := by
          have := hprob.measure_univ
          rw [hdecomp] at this
          simpa [Measure.add_apply, Measure.smul_apply] using this
        have hint' : (ν {a}).toReal * a + (ν {b}).toReal * b = 0 := by
          have := hint
          rw [hdecomp] at this
          rwa [integral_id_add_smul_dirac (hne_top a) (hne_top b)] at this
        have hzero : a = 0 ∨ b = 0 := by
          rcases eq_or_lt_of_le ha with ha0 | ha'
          · exact Or.inl ha0
          · right
            exact le_antisymm (not_lt.mp fun hb' => hmid ⟨ha', hb'⟩) hb
        rcases hzero with ha0 | hb0
        · subst ha0
          have hb0' : b ≠ 0 := Ne.symm hab
          have hq0 : ν {b} = 0 := by
            have hQ0 : (ν {b}).toReal = 0 := by
              have hmul : (ν {b}).toReal * b = 0 := by simpa using hint'
              exact (mul_eq_zero.mp hmul).resolve_right hb0'
            rw [← ENNReal.ofReal_toReal (hne_top b), hQ0]
            simp
          have hp1 : ν {0} = 1 := by
            have := hsum
            rw [hq0, add_zero] at this
            exact this
          rw [hdecomp, hp1, hq0, one_smul, zero_smul, add_zero]
        · subst hb0
          have ha0' : a ≠ 0 := hab
          have hp0 : ν {a} = 0 := by
            have hP0 : (ν {a}).toReal = 0 := by
              have hmul : (ν {a}).toReal * a = 0 := by simpa using hint'
              exact (mul_eq_zero.mp hmul).resolve_right ha0'
            rw [← ENNReal.ofReal_toReal (hne_top a), hP0]
            simp
          have hq1 : ν {0} = 1 := by
            have := hsum
            rw [hp0, zero_add] at this
            exact this
          rw [hdecomp, hp0, hq1, zero_smul, one_smul, zero_add]

/-- [kallenberg2021], before Lemma 22.4: the measures `ν_{a, b}` form a probability kernel. -/
theorem measurable_and_isProbabilityMeasure_centeredTwoPoint :
    (Measurable fun p : ℝ × ℝ ↦ Measure.centeredTwoPoint p.1 p.2) ∧
      ∀ a b, IsProbabilityMeasure (Measure.centeredTwoPoint a b) := by
  refine ⟨?_, fun a b => centeredTwoPoint_isProbabilityMeasure a b⟩
  have hcond : MeasurableSet {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hcoef1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / (p.2 - p.1)) := by fun_prop
  have hcoef2 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (-p.1 / (p.2 - p.1)) := by fun_prop
  have hbranch : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 / (p.2 - p.1)) • Measure.dirac p.1 +
        ENNReal.ofReal (-p.1 / (p.2 - p.1)) • Measure.dirac p.2 := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hind1 : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) p.1 :=
      (Measurable.indicator measurable_const hs).comp measurable_fst
    have hind2 : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) p.2 :=
      (Measurable.indicator measurable_const hs).comp measurable_snd
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    exact (hcoef1.mul hind1).add (hcoef2.mul hind2)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  unfold Measure.centeredTwoPoint
  rw [show (fun p : ℝ × ℝ ↦ (if p.1 < 0 ∧ 0 < p.2 then
      ENNReal.ofReal (p.2 / (p.2 - p.1)) • Measure.dirac p.1 +
        ENNReal.ofReal (-p.1 / (p.2 - p.1)) • Measure.dirac p.2
    else Measure.dirac 0) s) =
    fun p : ℝ × ℝ ↦ if p.1 < 0 ∧ 0 < p.2 then
      (ENNReal.ofReal (p.2 / (p.2 - p.1)) • Measure.dirac p.1 +
        ENNReal.ofReal (-p.1 / (p.2 - p.1)) • Measure.dirac p.2) s
    else Measure.dirac 0 s from by
      funext p
      exact DFunLike.ite_apply _ _ _]
  exact Measurable.ite hcond ((Measure.measurable_coe (s := s) hs).comp hbranch) measurable_const

/-! ### Hitting time of a pair of levels -/

/-- Check of `pairHittingTime`: for a continuous path started at `0`, and `α ≤ 0 ≤ β`, the time is
`t` iff the path is at `α` or `β` at the time `t`, and strictly between `α` and `β` before. -/
theorem pairHittingTime_eq_coe_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {α β : Ω → ℝ} {ω : Ω}
    (hX : Continuous fun t ↦ X t ω) (h0 : X 0 ω = 0) (hα : α ω ≤ 0) (hβ : 0 ≤ β ω) (t : ℝ≥0) :
    pairHittingTime X α β ω = t ↔
      (X t ω = α ω ∨ X t ω = β ω) ∧ ∀ s < t, α ω < X s ω ∧ X s ω < β ω := by
  set S : Set ℝ≥0 := {s | X s ω = α ω ∨ X s ω = β ω} with hSdef
  have hpt : pairHittingTime X α β ω =
      sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) := by
    unfold pairHittingTime debut
    rfl
  rw [hpt]
  constructor
  · intro h
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have himg : ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) = ∅ := by
        rw [hne]
        exact Set.image_empty _
      have htop : sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) = ⊤ := by
        rw [himg]
        exact WithTop.sInf_empty
      rw [htop] at h
      exact WithTop.coe_ne_top h.symm
    have hSclosed : IsClosed S := by
      have h1 : IsClosed {s : ℝ≥0 | X s ω = α ω} := isClosed_eq hX continuous_const
      have h2 : IsClosed {s : ℝ≥0 | X s ω = β ω} := isClosed_eq hX continuous_const
      have hclosed : IsClosed ({s : ℝ≥0 | X s ω = α ω} ∪ {s : ℝ≥0 | X s ω = β ω}) :=
        h1.union h2
      convert hclosed using 1
      ext s
      simp [S]
    have hst : sInf S ∈ S := hSclosed.csInf_mem hSne (OrderBot.bddBelow S)
    have hsInf_eq : sInf S = t := by
      apply WithTop.coe_injective (α := ℝ≥0)
      rw [WithTop.coe_sInf' hSne (OrderBot.bddBelow S)]
      exact h
    have hS_t : X t ω = α ω ∨ X t ω = β ω := by
      simpa [S, hSdef, hsInf_eq] using hst
    have hnotmem : ∀ s : ℝ≥0, s < t → s ∉ S := by
      intro s hst' hs
      have hle : sInf S ≤ s := csInf_le' hs
      rw [hsInf_eq] at hle
      exact not_lt_of_ge hle hst'
    refine ⟨hS_t, fun s hst' => ?_⟩
    have hns : s ∉ S := hnotmem s hst'
    constructor
    · by_contra hle
      have hfs_le : X s ω ≤ α ω := not_lt.mp hle
      have ha_le_f0 : α ω ≤ X 0 ω := by
        rw [h0]
        exact hα
      have hmem : α ω ∈ Set.Icc (X s ω) (X 0 ω) := ⟨hfs_le, ha_le_f0⟩
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc' zero_le hX.continuousOn hmem
      have huS : u ∈ S := by
        simp [S, hu_eq]
      have hle_t : sInf S ≤ u := csInf_le' huS
      have hle_s : u ≤ s := hu_mem.2
      rw [hsInf_eq] at hle_t
      exact (not_lt_of_ge (hle_t.trans hle_s)) hst'
    · by_contra hle
      have hb_le_fs : β ω ≤ X s ω := not_lt.mp hle
      have hf0_le_b : X 0 ω ≤ β ω := by
        rw [h0]
        exact hβ
      have hmem : β ω ∈ Set.Icc (X 0 ω) (X s ω) := ⟨hf0_le_b, hb_le_fs⟩
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc zero_le hX.continuousOn hmem
      have huS : u ∈ S := by
        simp [S, hu_eq]
      have hle_t : sInf S ≤ u := csInf_le' huS
      have hle_s : u ≤ s := hu_mem.2
      rw [hsInf_eq] at hle_t
      exact (not_lt_of_ge (hle_t.trans hle_s)) hst'
  · rintro ⟨htS, hbetween⟩
    have ht_mem : t ∈ S := by simpa [S] using htS
    have hSne : S.Nonempty := ⟨t, ht_mem⟩
    have hsInf_le : sInf S ≤ t := csInf_le' ht_mem
    have ht_le_sInf : t ≤ sInf S := by
      rw [le_csInf_iff' hSne]
      intro s hs
      by_contra hlt
      have hst' : s < t := not_le.mp hlt
      have hs' := hbetween s hst'
      simp [S] at hs
      rcases hs with hs | hs
      · linarith
      · linarith
    have hsInf_eq : sInf S = t := le_antisymm hsInf_le ht_le_sInf
    rw [← WithTop.coe_sInf' hSne (OrderBot.bddBelow S), hsInf_eq]

/-! ### Optional times given by fixed times -/

/-- Check of `IsBrownianWithOptionalTimes`: for an `𝓕`-Brownian motion, every nondecreasing sequence
of fixed times from `0` qualifies. -/
theorem isBrownianWithOptionalTimes_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B)
    {t : ℕ → ℝ≥0} (h0 : t 0 = 0) (ht : Monotone t) :
    IsBrownianWithOptionalTimes 𝓕 P B fun n _ ↦ t n := by
  exact ⟨hB, fun n => isStoppingTime_const 𝓕 (t n), fun _ => h0, fun _ => ht⟩

/-! ### The renewal counting process -/

/-- Used for the check of `renewalCountingProcess`: for a random walk with any initial law and steps
in `[0, ∞)` that are not almost surely `0`, almost surely the walk is nondecreasing and tends to
`∞`. -/
theorem ae_monotone_tendsto_atTop_of_isRandomWalkFrom {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hμ0 : μ {0} < 1) :
    ∀ᵐ ω ∂P, Monotone (fun n ↦ X n ω) ∧ Tendsto (fun n ↦ X n ω) atTop atTop := by
  have hprobP : IsProbabilityMeasure P := hX.isRandomWalk_sub.iIndepFun_step.isProbabilityMeasure
  obtain ⟨hX0law, ξ, hξi, hξlaw, hindep, hsum⟩ :=
    (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum (X := X) (P := P) (μ := μ) (ν := ν)).1 hX
  have hξnonneg : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 ≤ ξ k ω := by
    rw [ae_all_iff]
    intro k
    have hzero : P {ω | ξ k ω < 0} = 0 := by
      have := (hξlaw k).measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio
      simpa using this.trans hμ
    rw [ae_iff]
    simpa using hzero
  have hprobμ : IsProbabilityMeasure μ :=
    (hξlaw 0).isProbabilityMeasure_iff.1 hprobP
  have hδexists : ∃ δ : ℝ, 0 < δ ∧ 0 < μ (Set.Ioi δ) := by
    by_contra! h
    have hterm : ∀ n : ℕ, μ (Set.Ioi (1 / ((n : ℝ) + 1))) = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact le_antisymm (h _ hpos) zero_le
    have hIoi0 : μ (Set.Ioi (0 : ℝ)) = 0 := by
      have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < x from hx)
          exact Set.mem_iUnion.2 ⟨n, hn⟩
        · intro hx
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact hpos.trans hn
      rw [hunion]
      have h0 : (∑' n : ℕ, μ (Set.Ioi (1 / ((n : ℝ) + 1)))) = 0 :=
        ENNReal.tsum_eq_zero.2 hterm
      exact le_antisymm ((measure_iUnion_le _).trans (le_of_eq h0)) zero_le
    have hcompl : μ ({0} : Set ℝ)ᶜ = 0 := by
      have hset : ({0} : Set ℝ)ᶜ = Set.Iio 0 ∪ Set.Ioi 0 := by
        ext x
        constructor
        · intro hx
          have hx0 : x ≠ 0 := by simpa using hx
          rcases lt_or_gt_of_ne hx0 with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · simpa [Set.mem_compl_iff] using ne_of_lt h
          · simpa [Set.mem_compl_iff] using ne_of_gt h
      rw [hset, measure_union_null hμ hIoi0]
    have hμ0eq : μ {0} = 1 := by
      have h := measure_add_measure_compl (μ := μ) (s := ({0} : Set ℝ))
        (measurableSet_singleton 0)
      rw [hcompl, add_zero, hprobμ.measure_univ] at h
      exact h
    rw [hμ0eq] at hμ0
    exact lt_irrefl 1 hμ0
  obtain ⟨δ, hδpos, hδμ⟩ := hδexists
  let ξ' : ℕ → Ω → ℝ := fun n => (hξlaw n).aemeasurable.mk (ξ n)
  have hξ'meas : ∀ n, Measurable (ξ' n) := fun n => (hξlaw n).aemeasurable.measurable_mk
  have hξ'ae : ∀ n, ξ' n =ᵐ[P] ξ n := fun n => (hξlaw n).aemeasurable.ae_eq_mk.symm
  have hξi' : iIndepFun ξ' P :=
    (iIndepFun_congr (f := ξ) (g := ξ') (fun n => (hξ'ae n).symm)).1 hξi
  let A : ℕ → Set Ω := fun n => ξ' n ⁻¹' Set.Ioi δ
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_Ioi.preimage (hξ'meas n)
  have hAprob : ∀ n, P (A n) = μ (Set.Ioi δ) := by
    intro n
    have h1 : P (A n) = P {ω | δ < ξ n ω} := by
      apply measure_congr
      filter_upwards [hξ'ae n] with ω hω
      change (ξ' n ω ∈ Set.Ioi δ) = (δ < ξ n ω)
      rw [Set.mem_Ioi, hω]
    rw [h1]
    exact (hξlaw n).measure_eq (p := fun x : ℝ => δ < x) measurableSet_Ioi
  have hAindep : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hAmeas]
    intro s
    have h := hξi'.measure_inter_preimage_eq_mul (S := s)
      (sets := fun _ => Set.Ioi δ) (fun _ _ => measurableSet_Ioi)
    simpa [A] using h
  have htsum : (∑' n : ℕ, P (A n)) = ∞ := by
    simp_rw [hAprob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt hδμ)
  have hlim : P (limsup A atTop) = 1 := measure_limsup_eq_one hAmeas hAindep htsum
  have hmeas_limsup : MeasurableSet (limsup A atTop) :=
    MeasurableSet.measurableSet_limsup hAmeas
  have hcompl_zero : P (limsup A atTop)ᶜ = 0 := by
    have htop : P (limsup A atTop) ≠ ∞ := by
      rw [hlim]
      exact ENNReal.one_ne_top
    rw [measure_compl hmeas_limsup htop, hprobP.measure_univ, hlim, tsub_self]
  have hae_limsup : ∀ᵐ ω ∂P, ω ∈ limsup A atTop := by
    rw [ae_iff]
    change P (limsup A atTop)ᶜ = 0
    exact hcompl_zero
  have hξ'ae_all : ∀ᵐ ω ∂P, ∀ n, ξ' n ω = ξ n ω := ae_all_iff.2 hξ'ae
  filter_upwards [hξnonneg, hξ'ae_all, hsum, hae_limsup] with ω hnonneg hae_all hXsum hωlim
  have hmono : Monotone fun n ↦ X n ω := by
    intro m n hmn
    change X m ω ≤ X n ω
    rw [hXsum m, hXsum n]
    have hsubset : Finset.range m ⊆ Finset.range n := Finset.range_mono hmn
    have hle : ∑ k ∈ Finset.range m, ξ k ω ≤ ∑ k ∈ Finset.range n, ξ k ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hnonneg k)
    linarith
  refine ⟨hmono, ?_⟩
  rw [tendsto_atTop]
  intro R
  obtain ⟨K, hK⟩ : ∃ K : ℕ, R ≤ X 0 ω + (K : ℝ) * δ := by
    obtain ⟨K, hK⟩ := exists_nat_ge ((R - X 0 ω) / δ)
    refine ⟨K, ?_⟩
    rw [div_le_iff₀ hδpos] at hK
    linarith
  have hfreq : ∃ᶠ n in atTop, ω ∈ A n := Filter.mem_limsup_iff_frequently_mem.mp hωlim
  have hinf : {n : ℕ | ω ∈ A n}.Infinite := Nat.frequently_atTop_iff_infinite.1 hfreq
  obtain ⟨t, hts, htfin, htc⟩ := hinf.exists_subset_ncard_eq K
  let s : Finset ℕ := htfin.toFinset
  have hs_card : s.card = K := by
    rw [← htc]
    exact (Set.ncard_eq_toFinset_card t htfin).symm
  let N : ℕ := s.sup id + 1
  have hN : ∀ k ∈ s, k < N := by
    intro k hk
    have hle : k ≤ s.sup id := Finset.le_sup (f := id) hk
    dsimp [N]
    omega
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  rw [hXsum n]
  have hsub_range : s ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_range]
    exact lt_of_lt_of_le (hN k hk) hn
  have hsum_ge : ∑ k ∈ s, δ ≤ ∑ k ∈ s, ξ k ω := by
    apply Finset.sum_le_sum
    intro k hk
    have hkt : k ∈ t := by
      have : k ∈ htfin.toFinset := by simpa [s] using hk
      exact (htfin.mem_toFinset).mp this
    have hkA : ω ∈ A k := hts hkt
    have hξk : δ < ξ' k ω := by simpa [A] using hkA
    have hξeq : ξ' k ω = ξ k ω := hae_all k
    linarith
  have hsum_eq : ∑ k ∈ s, δ = (K : ℝ) * δ := by
    rw [← hs_card, Finset.sum_const, nsmul_eq_mul]
  have hsum_le : ∑ k ∈ s, ξ k ω ≤ ∑ k ∈ Finset.range n, ξ k ω :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun k _ _ => hnonneg k)
  have hKle : (K : ℝ) * δ ≤ ∑ k ∈ Finset.range n, ξ k ω := by
    rw [← hsum_eq]
    exact hsum_ge.trans hsum_le
  linarith

/-- Check of `renewalCountingProcess`: for a random walk with any initial law and with steps in
`[0, ∞)` that are not almost surely `0`, almost surely `n < N_t` iff `X n ≤ t`, for all `n` and `t`.
So `N_t` is a finite number of renewals. -/
theorem ae_lt_renewalCountingProcess_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hμ0 : μ {0} < 1) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), (n : ℝ) < renewalCountingProcess X t ω ↔ X n ω ≤ t := by
  filter_upwards [ae_monotone_tendsto_atTop_of_isRandomWalkFrom hX hμ hμ0] with ω hω
  rcases hω with ⟨hmono, htend⟩
  intro n t
  let S : Set ℕ := {k | X k ω ≤ (t : ℝ)}
  have hSfin : S.Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (tendsto_atTop.1 htend ((t : ℝ) + 1))
    refine (Set.finite_lt_nat N).subset ?_
    intro k hk
    rw [Set.mem_ofPred_eq]
    by_contra hge
    have hge' : N ≤ k := Nat.le_of_not_lt hge
    have := hN k hge'
    have hk' : X k ω ≤ (t : ℝ) := hk
    linarith
  have hSinit : ∀ {m k : ℕ}, m ∈ S → k ≤ m → k ∈ S := by
    intro m k hm hkm
    exact le_trans (hmono hkm) hm
  have hcard_lt : ∀ k : ℕ, ({m : ℕ | m < k} : Set ℕ).ncard = k := by
    intro k
    rw [Set.ncard, Set.Nat.encard_range]
    simp
  have hcard_le : ∀ k : ℕ, ({m : ℕ | m ≤ k} : Set ℕ).ncard = k + 1 := by
    intro k
    have hset : {m : ℕ | m ≤ k} = {m : ℕ | m < k + 1} := by
      ext m
      exact Nat.lt_succ_iff.symm
    rw [hset, hcard_lt]
  have hn_card : ∀ n : ℕ, n < S.ncard ↔ n ∈ S := by
    intro n
    constructor
    · intro hn
      by_contra hnot
      have hsub : S ⊆ {m : ℕ | m < n} := by
        intro m hm
        rw [Set.mem_ofPred_eq]
        by_contra hmn
        exact hnot (hSinit hm (Nat.le_of_not_lt hmn))
      have hle : S.ncard ≤ n := by
        have := Set.ncard_le_ncard hsub (Set.finite_lt_nat n)
        rwa [hcard_lt n] at this
      omega
    · intro hnS
      have hsub : ({m : ℕ | m ≤ n} : Set ℕ) ⊆ S := by
        intro m hm
        rw [Set.mem_ofPred_eq] at hm
        exact hSinit hnS hm
      have hle : ({m : ℕ | m ≤ n} : Set ℕ).ncard ≤ S.ncard :=
        Set.ncard_le_ncard hsub hSfin
      rw [hcard_le n] at hle
      omega
  have hocc : renewalCountingProcess X t ω = (S.ncard : ℝ) := by
    rw [renewalCountingProcess, Measure.real_def,
      Kallenberg.occupationMeasure_apply X ω measurableSet_Iic]
    have hset : {n_1 : ℕ | X n_1 ω ∈ Set.Iic (t : ℝ)} = S := by
      ext k
      simp [S]
    rw [hset]
    have hencard : S.encard = (S.ncard : ℕ∞) := hSfin.cast_ncard_eq.symm
    rw [hencard]
    simp
  rw [hocc, Nat.cast_lt]
  exact hn_card n

end Kallenberg.Internal.FunctionalConvergence
