/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.Explosion
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Markov.StrongMarkov
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.ReturnTimes
import all Kallenberg.Internal.JumpProcess.Synthesis
import all Kallenberg.Internal.JumpProcess.ReturnTimes

/-! # Construction of pure-jump processes from clock chains on spaces with measurable singletons This module proves the Markov property of the clock path and identifies the rate kernel through the exit time from the initial state.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

open Kallenberg.Internal.JumpProcess

/-! ### Exit times from a fixed state -/

private lemma exitTime_eq_top_of_const {S : Type*} {x : ℝ≥0 → S} {j : S}
    (h : ∀ t, x t = j) : exitTime j x = ⊤ := by
  rw [exitTime, show {t : ℝ≥0 | 0 < t ∧ x t ≠ j} = ∅ by ext t; simp [h]]
  rw [Set.image_empty]
  exact sInf_empty

private lemma exitTime_le_coe_iff {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {j : S}
    {D : Set ℝ≥0} (hD : Dense D) (t : ℝ≥0) :
    exitTime j x ≤ (t : WithTop ℝ≥0) ↔
      x 0 ≠ j ∨ ∃ u ∈ insert t D, 0 < u ∧ u ≤ t ∧ x u ≠ j := by
  by_cases h0 : x 0 = j
  · constructor
    · intro hle
      have hle' : jumpTime x 1 ≤ (t : WithTop ℝ≥0) := by
        rwa [← exitTime_eq_jumpTime_one_of_eq hx h0]
      rw [Kallenberg.Internal.JumpProcess.jumpTime_succ_le_iff hx hD 0 t] at hle'
      obtain ⟨u, hu, v, hv, huv, hvt, _, hne⟩ := hle'
      by_cases hvj : x v ≠ j
      · refine Or.inr ⟨v, hv, lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ u) huv, hvt, hvj⟩
      · have hxvj : x v = j := not_not.1 hvj
        have huj : x u ≠ j := by
          intro h
          apply hne
          exact h.trans hxvj.symm
        have hupos : 0 < u := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ u) (by
          intro hu0
          apply huj
          rw [← hu0]
          exact h0)
        exact Or.inr ⟨u, hu, hupos, le_trans huv.le hvt, huj⟩
    · rintro (h | ⟨u, _, hupos, hule, huj⟩)
      · exact absurd h (not_not.mpr h0)
      · have hmem : ((u : ℝ≥0) : WithTop ℝ≥0) ∈
            (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s : ℝ≥0 | 0 < s ∧ x s ≠ j} :=
          ⟨u, ⟨hupos, huj⟩, rfl⟩
        have hbdd : BddBelow ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) ''
            {s : ℝ≥0 | 0 < s ∧ x s ≠ j}) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨s, _, rfl⟩
          exact bot_le
        exact (csInf_le hbdd hmem).trans (by exact_mod_cast hule)
  · have hne : x 0 ≠ j := by simpa using h0
    constructor
    · intro _
      exact Or.inl hne
    · intro _
      rw [exitTime_eq_zero_of_ne hx hne]
      exact bot_le

private def rationalTimes : Set ℝ≥0 := Set.range ((↑) : ℚ≥0 → ℝ≥0)

private lemma countable_rationalTimes : rationalTimes.Countable := Set.countable_range _

private lemma dense_rationalTimes : Dense rationalTimes := by
  rw [dense_iff_exists_between]
  intro a b hab
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn habR
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt ha0 haq)
  let qn : ℚ≥0 := ⟨q, hq⟩
  exact ⟨(qn : ℝ≥0), ⟨qn, rfl⟩, by exact_mod_cast haq, by exact_mod_cast hqb⟩

private def activeTimes (t : ℝ≥0) : Set ℝ≥0 :=
  {u | u ∈ insert t rationalTimes ∧ 0 < u ∧ u ≤ t}

private lemma countable_activeTimes (t : ℝ≥0) : (activeTimes t).Countable :=
  (countable_rationalTimes.insert t).mono fun _ hu => hu.1

private lemma measurable_exitTime_pureJumpPath {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) :
    Measurable fun y : PureJumpPath S ↦ exitTime j y.1 := by
  refine measurable_of_Iic ?_
  intro a
  cases a with
  | top =>
      simp
  | coe t =>
      have hset : {y : PureJumpPath S | exitTime j y.1 ≤ (t : WithTop ℝ≥0)} =
          {y : PureJumpPath S | y.1 0 ≠ j} ∪
            ⋃ u ∈ activeTimes t, {y : PureJumpPath S | y.1 u ≠ j} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
        rw [exitTime_le_coe_iff y.2 (j := j) dense_rationalTimes t]
        constructor
        · rintro (h | ⟨u, hu, hpos, hle, hne⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, ⟨hu, hpos, hle⟩, hne⟩
        · rintro (h | ⟨u, ⟨hu, hpos, hle⟩, hne⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, hu, hpos, hle, hne⟩
      change MeasurableSet {y : PureJumpPath S | exitTime j y.1 ≤ (t : WithTop ℝ≥0)}
      rw [hset]
      have h0 : MeasurableSet {y : PureJumpPath S | y.1 0 ≠ j} :=
        (measurableSet_singleton j).compl.preimage
          (Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply 0)
      refine h0.union (MeasurableSet.biUnion (countable_activeTimes t) fun u _ => ?_)
      exact (measurableSet_singleton j).compl.preimage
        (Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply u)

private lemma exists_exitTime_eq_and_mem_iff {S : Type*} [MeasurableSpace S]
    {j : S} {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {B : Set S} :
    (∃ t : ℝ≥0, exitTime j x = (t : WithTop ℝ≥0) ∧ x t ∈ B) ↔
      ∃ u ∈ rationalTimes, exitTime j x < (u : WithTop ℝ≥0) ∧
        ∀ q ∈ rationalTimes, exitTime j x < (q : WithTop ℝ≥0) →
          (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → x q ∈ B := by
  constructor
  · rintro ⟨t, ht, htB⟩
    obtain ⟨v, htv, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t)
    obtain ⟨u, huD, htu, huv⟩ := dense_rationalTimes.exists_between htv
    refine ⟨u, huD, ?_, ?_⟩
    · rw [ht]
      exact WithTop.coe_lt_coe.2 htu
    · intro q _ hqt hqu
      rw [ht] at hqt
      have hqt' : t < q := WithTop.coe_lt_coe.1 hqt
      have hqu' : q < u := WithTop.coe_lt_coe.1 hqu
      have hxq : x q = x t := hsub ⟨hqt', lt_trans hqu' huv⟩
      rw [hxq]
      exact htB
  · rintro ⟨u, _huD, htu, hprop⟩
    have hfin : exitTime j x < ⊤ := lt_of_lt_of_le htu (WithTop.coe_lt_top u).le
    obtain ⟨t, ht0⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
    have ht : exitTime j x = (t : WithTop ℝ≥0) := ht0.symm
    refine ⟨t, ht, ?_⟩
    have ht_lt_u : t < u := by
      have : (t : WithTop ℝ≥0) < (u : WithTop ℝ≥0) := by rwa [← ht]
      exact WithTop.coe_lt_coe.1 this
    obtain ⟨v, htv, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t)
    obtain ⟨q, hqD, htq, hqv⟩ :=
      dense_rationalTimes.exists_between (lt_min ht_lt_u htv)
    have hqB : x q ∈ B := hprop q hqD (by
      rw [ht]
      exact WithTop.coe_lt_coe.2 htq) (by
        exact WithTop.coe_lt_coe.2 (lt_of_lt_of_le hqv (min_le_left u v)))
    have hxq : x q = x t := hsub ⟨htq, lt_of_lt_of_le hqv (min_le_right u v)⟩
    rwa [hxq] at hqB

private lemma measurableSet_exitTime_mem {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime j y.1 = t ∧ y.1 t ∈ B} := by
  have hT : Measurable fun y : PureJumpPath S ↦ exitTime j y.1 :=
    measurable_exitTime_pureJumpPath j
  have hset : {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime j y.1 = t ∧ y.1 t ∈ B} =
      ⋃ u ∈ rationalTimes,
        {y : PureJumpPath S | exitTime j y.1 < (u : WithTop ℝ≥0) ∧
          ∀ q ∈ rationalTimes, exitTime j y.1 < (q : WithTop ℝ≥0) →
            (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨u, huD, hlt, hprop⟩ := (exists_exitTime_eq_and_mem_iff y.2 (j := j) (B := B)).1 hy
      exact ⟨u, ⟨huD, hlt, hprop⟩⟩
    · rintro ⟨u, ⟨huD, hlt, hprop⟩⟩
      exact (exists_exitTime_eq_and_mem_iff y.2 (j := j) (B := B)).2 ⟨u, huD, hlt, hprop⟩
  rw [hset]
  refine MeasurableSet.biUnion countable_rationalTimes fun u _ => ?_
  have hlt_u : MeasurableSet {y : PureJumpPath S | exitTime j y.1 < (u : WithTop ℝ≥0)} :=
    hT (measurableSet_Iio (a := (u : WithTop ℝ≥0)))
  have hInter : MeasurableSet {y : PureJumpPath S |
      ∀ q ∈ rationalTimes, exitTime j y.1 < (q : WithTop ℝ≥0) →
        (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} := by
    have hEq : {y : PureJumpPath S |
        ∀ q ∈ rationalTimes, exitTime j y.1 < (q : WithTop ℝ≥0) →
          (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} =
        ⋂ q ∈ rationalTimes, {y : PureJumpPath S | exitTime j y.1 < (q : WithTop ℝ≥0) →
          (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    refine MeasurableSet.biInter countable_rationalTimes fun q _ => ?_
    by_cases hqu : (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0)
    · have hcompl : MeasurableSet {y : PureJumpPath S | ¬ exitTime j y.1 < (q : WithTop ℝ≥0)} :=
        (hT (measurableSet_Iio (a := (q : WithTop ℝ≥0)))).compl
      have hmem : MeasurableSet {y : PureJumpPath S | y.1 q ∈ B} :=
        hB.preimage (Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply q)
      have hqset : {y : PureJumpPath S | exitTime j y.1 < (q : WithTop ℝ≥0) →
          (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} =
          {y | ¬ exitTime j y.1 < (q : WithTop ℝ≥0)} ∪ {y | y.1 q ∈ B} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro h
          by_cases hlt : exitTime j y.1 < (q : WithTop ℝ≥0)
          · exact Or.inr (h hlt hqu)
          · exact Or.inl hlt
        · rintro (hlt | hmem) h1 _
          · exact absurd h1 hlt
          · exact hmem
      rw [hqset]
      exact hcompl.union hmem
    · have hqset : {y : PureJumpPath S | exitTime j y.1 < (q : WithTop ℝ≥0) →
          (q : WithTop ℝ≥0) < (u : WithTop ℝ≥0) → y.1 q ∈ B} = Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro _ h2
        exact absurd h2 hqu
      rw [hqset]
      exact MeasurableSet.univ
  exact hlt_u.inter hInter

/-! ### Identification of the rate kernel through the exit time -/

private lemma ae_apply_zero_eq_of_isPureJumpFamily {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    ∀ᵐ y ∂Q x, y.1 0 = x := by
  have hmap := Kallenberg.Internal.JumpProcess.map_apply_zero_of_isPureJumpFamily hQ x
  have hmeas : Measurable fun y : PureJumpPath S ↦ y.1 0 :=
    Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply 0
  have hae : ∀ᵐ z ∂((Q x).map (fun y ↦ y.1 0)), z = x := by
    rw [hmap]
    refine ae_iff.2 ?_
    simp
  exact ae_of_ae_map hmeas.aemeasurable hae

private lemma rate_clockSemigroup_of_measurableSingletonClass {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily (clockSemigroup α) Q) :
    ∀ x B, MeasurableSet B →
      α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
        Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} := by
  intro x B hB
  obtain ⟨Y, hYm, hYeq, hQeq⟩ := exists_pureJumpPath_representation hfin h hQ x
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  have hExitMeas : Measurable fun y : PureJumpPath S ↦ timeToENNReal (exitTime x y.1) :=
    measurable_timeToENNReal.comp (measurable_exitTime_pureJumpPath x)
  have hEmeas : MeasurableSet {y : PureJumpPath S |
      ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} :=
    measurableSet_exitTime_mem x hB
  have hPprob : IsProbabilityMeasure P := by
    dsimp only [P]
    unfold chainClockLaw
    infer_instance
  by_cases hc0 : α x Set.univ = 0
  · have hconst := ae_clockPath_const_of_rate_zero (α := α) (x := x) hc0
    have hlin : ∫⁻ y, timeToENNReal (exitTime x y.1) ∂(Q x) = ∞ := by
      rw [hQeq, lintegral_map hExitMeas hYm]
      have hae : (fun p : (ℕ → S) × (ℕ → ℝ) ↦
          timeToENNReal (exitTime x (Y p).1)) =ᵐ[P] fun _ => (∞ : ℝ≥0∞) := by
        filter_upwards [hYeq, hconst] with p hpY hc
        rw [hpY]
        have htop : exitTime x (fun t ↦ clockPath α p.1 p.2 t) = ⊤ :=
          exitTime_eq_top_of_const hc
        rw [htop]
        rfl
      rw [lintegral_congr_ae hae]
      simp
    have hrate : (∫⁻ y, timeToENNReal (exitTime x y.1) ∂(Q x))⁻¹ = 0 := by
      rw [hlin]
      simp
    have hzero_ev : Q x {y : PureJumpPath S |
        ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} = 0 := by
      rw [hQeq, Measure.map_apply hYm hEmeas]
      have hae_not : ∀ᵐ p ∂P, p ∉ Y ⁻¹' {y : PureJumpPath S |
          ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} := by
        filter_upwards [hYeq, hconst] with p hpY hc
        intro hmem
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
        rw [hpY] at hmem
        obtain ⟨t, ht, _⟩ := hmem
        have htop : exitTime x (fun s ↦ clockPath α p.1 p.2 s) = ⊤ :=
          exitTime_eq_top_of_const hc
        rw [htop] at ht
        exact WithTop.top_ne_coe ht
      have hz := ae_iff.1 hae_not
      simpa [P] using hz
    have hαB : α x B = 0 := by
      have hle : α x B ≤ α x Set.univ := measure_mono (Set.subset_univ B)
      rw [hc0] at hle
      exact le_antisymm hle zero_le
    rw [hαB, hzero_ev, hrate, mul_zero]
  · have hcpos : 0 < α x Set.univ := lt_of_le_of_ne zero_le (Ne.symm hc0)
    have hctop : α x Set.univ ≠ ∞ := ne_of_lt (hfin x)
    let c : ℝ≥0∞ := α x Set.univ
    have hc_coe : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
    have hcRpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
    have hjump_eq : α.jumpKernel x = c⁻¹ • α x := by
      simp [Kernel.jumpKernel, hc0, hctop, c]
    have hself_jump : α.jumpKernel x {x} = 0 := by
      rw [hjump_eq, Measure.smul_apply, smul_eq_mul, hself x, mul_zero]
    have hpath1 : P.map (fun p ↦ p.1 1) = α.jumpKernel x := by
      have hfst : P.map Prod.fst = α.jumpKernel.pathKernel x := by
        dsimp [P]
        rw [chainClockLaw, Measure.dirac_bind (Kernel.measurable _), Measure.map_fst_prod]
        simp
      calc
        P.map (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1)
            = (P.map Prod.fst).map (fun w : ℕ → S ↦ w 1) := by
                rw [Measure.map_map (measurable_pi_apply 1) measurable_fst]
                rfl
        _ = (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 1) := by rw [hfst]
        _ = α.jumpKernel x := by
              rw [Kallenberg.Internal.Markov.map_eval_pathKernel (κ := α.jumpKernel) 1 x, pow_one]
    have hae_info : ∀ᵐ p ∂P,
        (Y p).1 = (fun t ↦ clockPath α p.1 p.2 t) ∧
        (∀ k : ℕ, 0 < p.2 k) ∧ p.1 0 = x ∧ p.1 1 ≠ x ∧
        Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) := by
      filter_upwards [hYeq, ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x),
        ae_chainClockLaw_fst_zero α x, ae_chainClockLaw_fst_one_ne α hself_jump,
        h (Measure.dirac x) inferInstance] with p hpY hpPos hp0 hp1 hpτ
      exact ⟨hpY, hpPos, hp0, hp1, (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hpτ⟩
    have hae_lin : (fun p : (ℕ → S) × (ℕ → ℝ) ↦
        timeToENNReal (exitTime x (Y p).1)) =ᵐ[P] fun p ↦ ENNReal.ofReal (p.2 0) / c := by
      filter_upwards [hae_info] with p hp
      obtain ⟨hpY, hpPos, hp0, hp1, hpτ⟩ := hp
      have hpure : IsPureJumpPath (clockPath α p.1 p.2) :=
        clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos hpτ
      have hjump := jumpTime_clockPath_one_of_pos (α := α) hfin p.1 p.2 (x := x)
        hp0 (hpPos 0) (hpPos 1) hp1 hpτ hpure (c := c) rfl hc0 hctop
      have h0Y : (Y p).1 0 = x := by
        have h0cp : clockPath α p.1 p.2 0 = x :=
          (clockPath_zero_of_pos α hfin p.1 p.2 (hpPos 0) hpτ).trans hp0
        exact (by rw [hpY] : (Y p).1 0 = clockPath α p.1 p.2 0).trans h0cp
      rw [exitTime_eq_jumpTime_one_of_eq (Y p).2 h0Y]
      have hY1 : jumpTime (Y p).1 1 = jumpTime (clockPath α p.1 p.2) 1 := by rw [hpY]
      rw [hY1]
      let τ : ℝ≥0 := ⟨p.2 0 / c.toReal, div_nonneg (hpPos 0).le hcRpos.le⟩
      obtain ⟨hjt, _⟩ := hjump
      rw [hjt]
      have htc : timeToENNReal (τ : WithTop ℝ≥0) = ENNReal.ofReal (p.2 0 / c.toReal) := by
        rw [show timeToENNReal (τ : WithTop ℝ≥0) = (τ : ℝ≥0∞) from rfl, ENNReal.coe_nnreal_eq]
        rfl
      rw [htc]
      conv_rhs => rw [hc_coe, ← ENNReal.ofReal_div_of_pos hcRpos]
    have hae_mem : ∀ᵐ p ∂P,
        Y p ∈ {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} ↔
          p.1 1 ∈ B := by
      filter_upwards [hae_info] with p hp
      obtain ⟨hpY, hpPos, hp0, hp1, hpτ⟩ := hp
      have hpure : IsPureJumpPath (clockPath α p.1 p.2) :=
        clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos hpτ
      have hjump := jumpTime_clockPath_one_of_pos (α := α) hfin p.1 p.2 (x := x)
        hp0 (hpPos 0) (hpPos 1) hp1 hpτ hpure (c := c) rfl hc0 hctop
      obtain ⟨hjt, hpos_at⟩ := hjump
      have h0Y : (Y p).1 0 = x := by
        have h0cp : clockPath α p.1 p.2 0 = x :=
          (clockPath_zero_of_pos α hfin p.1 p.2 (hpPos 0) hpτ).trans hp0
        exact (by rw [hpY] : (Y p).1 0 = clockPath α p.1 p.2 0).trans h0cp
      have hexitY : exitTime x (Y p).1 = jumpTime (Y p).1 1 :=
        exitTime_eq_jumpTime_one_of_eq (Y p).2 h0Y
      let τ : ℝ≥0 := ⟨p.2 0 / c.toReal, div_nonneg (hpPos 0).le hcRpos.le⟩
      have hjtY : exitTime x (Y p).1 = (τ : WithTop ℝ≥0) := by
        rw [hexitY]
        have h1 : jumpTime (Y p).1 1 = jumpTime (clockPath α p.1 p.2) 1 := by rw [hpY]
        rw [h1, hjt]
      have hposY : (Y p).1 τ = p.1 1 := by
        have h1 : (Y p).1 τ = clockPath α p.1 p.2 τ := by rw [hpY]
        rw [h1, hpos_at]
      change (∃ t : ℝ≥0, exitTime x (Y p).1 = t ∧ (Y p).1 t ∈ B) ↔ p.1 1 ∈ B
      constructor
      · rintro ⟨t, ht, hmem⟩
        have hteq : t = τ := by
          have := ht.symm.trans hjtY
          exact WithTop.coe_eq_coe.1 this
        rw [hteq] at hmem
        simpa [hposY] using hmem
      · intro hpB
        refine ⟨τ, hjtY, ?_⟩
        rwa [hposY]
    have hlin : ∫⁻ y, timeToENNReal (exitTime x y.1) ∂(Q x) = c⁻¹ := by
      rw [hQeq, lintegral_map hExitMeas hYm]
      rw [lintegral_congr_ae hae_lin]
      exact lintegral_chainClockLaw_clock_div α c
    have hrate : (∫⁻ y, timeToENNReal (exitTime x y.1) ∂(Q x))⁻¹ = c := by
      rw [hlin, inv_inv]
    have hQev : Q x {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} =
        α.jumpKernel x B := by
      rw [hQeq, Measure.map_apply hYm hEmeas]
      have hseteq : Y ⁻¹' {y : PureJumpPath S |
          ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} =ᵐ[P] {p | p.1 1 ∈ B} := by
        filter_upwards [hae_mem] with p hp
        simp only [Set.mem_preimage]
        exact propext hp
      rw [measure_congr hseteq]
      have hmeas1 : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1 :=
        (measurable_pi_apply 1).comp measurable_fst
      rw [← hpath1, Measure.map_apply hmeas1 hB]
      rfl
    have hjumpB : α.jumpKernel x B = c⁻¹ * α x B := by
      rw [hjump_eq, Measure.smul_apply, smul_eq_mul]
    rw [hrate, hQev, hjumpB, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]

/-- [kallenberg2021], Theorem 13.4, forward direction: if the holding sums diverge almost surely
under every initial law, then the clock construction produces a pure-jump family whose rate kernel
is `α`, expressed through the exit time from the initial state. -/
theorem exists_isPureJumpFamily_of_forall_tsum_eq_top {S : Type v} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    ∃ (μ : ℝ≥0 → Kernel S S) (Q : Kernel S (PureJumpPath S)), IsPureJumpFamily μ Q ∧
      ∀ x B, MeasurableSet B → α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
        Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} := by
  obtain ⟨Q, hQ⟩ := exists_isPureJumpFamily_clockSemigroup (α := α) hfin h
  exact ⟨clockSemigroup α, Q, hQ, rate_clockSemigroup_of_measurableSingletonClass hfin hself h hQ⟩

/-- [kallenberg2021], Theorem 13.4, the companion construction. Under the same nonexplosion
hypothesis, the process assembled from any chain with kernel `α.jumpKernel` and independent
exponential clocks has almost surely pure-jump paths, starts at the initial chain state, and is
Markov for its induced filtration, with the transition semigroup of a family with the prescribed
rate kernel. This is a statement about laws: for an arbitrary initial law the clocks need not
enumerate the actual jumps of each path. -/
theorem hasTransitionKernels_clockPath_of_measurableSingletonClass
    {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∃ (μ : ℝ≥0 → Kernel S S)
      (hm : ∀ t, Measurable fun ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
      (Q : Kernel S (PureJumpPath S)),
      IsPureJumpFamily μ Q ∧
      (∀ x B, MeasurableSet B →
        α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
          Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B}) ∧
      HasTransitionKernels (fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
        (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, IsPureJumpPath (clockPath α (fun n ↦ Y n ω) fun n ↦ γ n ω)) ∧
      ∀ᵐ ω ∂P, clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 0 = Y 0 ω := by
  obtain ⟨Q, hQ⟩ := exists_isPureJumpFamily_clockSemigroup (α := α) hfin h
  have hrate := rate_clockSemigroup_of_measurableSingletonClass hfin hself h hQ
  let X : ℝ≥0 → Ω → S := fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t
  let hm : ∀ t, Measurable (X t) :=
    fun t ↦ measurable_clockPath_of_chain α hY.measurable_chain hY.measurable_clock t
  let 𝓕 : Filtration ℝ≥0 m := Filtration.induced X hm
  let pairMap : Ω → (ℕ → S) × (ℕ → ℝ) := fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  have hpair_meas : Measurable pairMap :=
    (measurable_pi_iff.2 hY.measurable_chain).prodMk (measurable_pi_iff.2 hY.measurable_clock)
  let Qlaw : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (P.map (Y 0))
  have hPmap : P.map pairMap = Qlaw := Kallenberg.Internal.JumpProcess.map_chain_clocks_eq hY
  have hQprob : IsProbabilityMeasure Qlaw := by
    dsimp only [Qlaw]
    unfold chainClockLaw
    infer_instance
  let Xcan : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let hmQ : ∀ t, Measurable (Xcan t) := fun t ↦ measurable_clockPath_coord_synth α t
  let 𝓕Q : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) :=
    Filtration.induced Xcan hmQ
  have hQhk : HasTransitionKernels Xcan 𝓕Q (fun s t ↦ clockSemigroup α (t - s)) Qlaw :=
    hasTransitionKernels_clockPath_chainClockLaw (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
  have hadapted : Adapted 𝓕 X := by
    intro t
    exact (measurable_iff_comap_le (m₁ := 𝓕 t) (m₂ := (inferInstance : MeasurableSpace S))).2
      (le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (X r) inferInstance) t le_rfl)
  have htrans : HasTransitionKernels X 𝓕 (fun s t ↦ clockSemigroup α (t - s)) P := by
    refine ⟨hadapted, ?_, ?_⟩
    · intro s t _hst
      exact clockSemigroup_isMarkovKernel α (t - s)
    · intro s t hst B hB
      refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
        (P := P) (𝓕.le s) (hadapted s) (hm t) (clockSemigroup α (t - s))).2
        (fun A hA ↦ ?_) hB
      let Φs : Ω → (Set.Iic s → S) := fun ω r ↦ X r.1 ω
      let ΦQ_s : (ℕ → S) × (ℕ → ℝ) → (Set.Iic s → S) := fun p r ↦ Xcan r.1 p
      have hcomap : MeasurableSpace.comap Φs inferInstance = 𝓕 s :=
        comap_restrictPath_eq_induced (X := X) hm s
      rw [← hcomap] at hA
      rcases hA with ⟨A', hA', hEq⟩
      rw [← hEq]
      have hΦQ_meas : Measurable ΦQ_s :=
        measurable_pi_iff.2 fun r ↦ measurable_clockPath_coord_synth α r.1
      have hAQ_meas : MeasurableSet (ΦQ_s ⁻¹' A') := hA'.preimage hΦQ_meas
      have hcomapQ : MeasurableSpace.comap ΦQ_s inferInstance = 𝓕Q s :=
        comap_restrictPath_eq_induced (X := Xcan) hmQ s
      have hAQ_filtr : MeasurableSet[𝓕Q s] (ΦQ_s ⁻¹' A') := by
        rw [← hcomapQ]
        exact ⟨A', hA', rfl⟩
      have hmapQ : (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) =
          clockSemigroup α (t - s) ∘ₘ (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan s) :=
        (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
          (P := Qlaw) (𝓕Q.le s) (hQhk.adapted s) (hmQ t) (clockSemigroup α (t - s))).1
          (hQhk.condProb hst) (ΦQ_s ⁻¹' A') hAQ_filtr
      have ht_eq : (P.restrict (Φs ⁻¹' A')).map (X t) =
          (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by
        calc
          (P.restrict (Φs ⁻¹' A')).map (X t)
              = (P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map (Xcan t ∘ pairMap) := rfl
          _ = ((P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map pairMap).map (Xcan t) := by
                rw [Measure.map_map (hmQ t) hpair_meas]
          _ = ((P.map pairMap).restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by
                rw [← Measure.restrict_map hpair_meas hAQ_meas]
          _ = (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by rw [hPmap]
      have hs_eq : (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan s) =
          (P.restrict (Φs ⁻¹' A')).map (X s) := by
        calc
          (Qlaw.restrict (ΦQ_s ⁻¹' A')).map (Xcan s)
              = ((P.map pairMap).restrict (ΦQ_s ⁻¹' A')).map (Xcan s) := by rw [hPmap]
          _ = ((P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map pairMap).map (Xcan s) := by
                rw [Measure.restrict_map hpair_meas hAQ_meas]
          _ = (P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map (Xcan s ∘ pairMap) := by
                rw [Measure.map_map (hmQ s) hpair_meas]
          _ = (P.restrict (Φs ⁻¹' A')).map (X s) := rfl
      rw [ht_eq, hmapQ, hs_eq]
  have hpureP : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω := by
    have hQpure := ae_clockPath_isPureJumpPath_of_tendsto (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
    have h' : ∀ᵐ p ∂(P.map pairMap), IsPureJumpPath fun t ↦ Xcan t p := by
      rwa [hPmap]
    exact ae_of_ae_map hpair_meas.aemeasurable h'
  have hzeroP : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω := by
    have hQzero := ae_clockPath_zero_of_tendsto (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
    have h' : ∀ᵐ p ∂(P.map pairMap), clockPath α p.1 p.2 0 = p.1 0 := by
      rwa [hPmap]
    filter_upwards [ae_of_ae_map hpair_meas.aemeasurable h'] with ω hω
    simpa [X, pairMap] using hω
  exact ⟨clockSemigroup α, hm, Q, hQ, hrate, htrans, hpureP, hzeroP⟩

end Kallenberg.Internal.PureJump
