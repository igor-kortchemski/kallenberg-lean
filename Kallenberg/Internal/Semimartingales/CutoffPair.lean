/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.ShellSums
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.TripleVersions
public import Kallenberg.Internal.Semimartingales.EnergyStops
-- `import all` for the private `measurable_energy_stoppingTime`, `measurable_predictable_stoppingTime_le_indicator`, `energy_zero_time`
import all Kallenberg.Internal.Semimartingales.EnergyStops
public import Kallenberg.Semimartingales.MartingaleParts
public import Kallenberg.Internal.Semimartingales.CovariationMartingale
public import Kallenberg.Internal.Semimartingales.ContinuousMartingaleIntegralAgreement
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators

/-! # Auxiliary results: Truncated differences and symmetric squares

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.CutoffPair

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.LevyProcesses Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.Semimartingales.EnergyStops

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The process `X` with its initial value and its jumps of size larger than `r` removed. -/
noncomputable def cut (X : ℝ≥0 → Ω → 𝐄) (r : ℝ) (t : ℝ≥0) (ω : Ω) : 𝐄 :=
  X t ω - X 0 ω - JumpWindows.jumpSum X r t ω

/-! ### Bounded mark functions -/

/-- The band of marks between `r` and `1`, with the sign chosen so that integrating it gives
`jumpSum X 1 - jumpSum X r`. -/
private noncomputable def midBandFn (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) : ℝ :=
  if r ≤ 1 then (if r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1 then -(z.val i) else 0)
  else (if 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r then z.val i else 0)

/-- The square of the norm of a mark of norm at most `r`. -/
private noncomputable def sqBandFn (r : ℝ) (z : JumpVector 𝐄) : ℝ :=
  if ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0

private lemma measurable_midBandFn (r : ℝ) (i : Fin d) : Measurable (midBandFn (d := d) r i) := by
  have hcoord : Measurable fun z : JumpVector 𝐄 ↦ z.val i :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp JumpVector.measurable_val
  have hnorm : Measurable fun z : JumpVector 𝐄 ↦ ‖z.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hset1 : MeasurableSet {z : JumpVector 𝐄 | r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1} := by
    have h : {z : JumpVector 𝐄 | r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1} =
        (fun z : JumpVector 𝐄 ↦ ‖z.val‖) ⁻¹' Set.Ioc r 1 := rfl
    rw [h]
    exact hnorm measurableSet_Ioc
  have hset2 : MeasurableSet {z : JumpVector 𝐄 | 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r} := by
    have h : {z : JumpVector 𝐄 | 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r} =
        (fun z : JumpVector 𝐄 ↦ ‖z.val‖) ⁻¹' Set.Ioc 1 r := rfl
    rw [h]
    exact hnorm measurableSet_Ioc
  unfold midBandFn
  by_cases hr : r ≤ 1
  · simp only [hr, ite_true]
    exact Measurable.ite hset1 hcoord.neg measurable_const
  · simp only [hr, ite_false]
    exact Measurable.ite hset2 hcoord measurable_const

private lemma measurable_sqBandFn (r : ℝ) : Measurable (sqBandFn (d := d) r) := by
  have hnorm : Measurable fun z : JumpVector 𝐄 ↦ ‖z.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hset : MeasurableSet {z : JumpVector 𝐄 | ‖z.val‖ ≤ r} := by
    have h : {z : JumpVector 𝐄 | ‖z.val‖ ≤ r} = (fun z : JumpVector 𝐄 ↦ ‖z.val‖) ⁻¹' Set.Iic r := rfl
    rw [h]
    exact hnorm measurableSet_Iic
  refine Measurable.ite hset ?_ measurable_const
  exact (hnorm.pow_const 2)

private lemma isBounded_support_midBandFn {r : ℝ} (hr : 0 < r) (i : Fin d) :
    Bornology.IsBounded (Function.support (midBandFn (d := d) r i)) := by
  have hmin : 0 < min r 1 := lt_min hr one_pos
  refine (isBounded_setOf_lt_norm (E := 𝐄) hmin).subset ?_
  intro z hz
  by_contra h
  apply hz
  unfold midBandFn
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ite_true]
    have hnot : ¬ (r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1) := fun hc ↦
      h (lt_of_le_of_lt (min_le_left r 1) hc.1)
    simp [hnot]
  · simp only [hr1, ite_false]
    have hnot : ¬ (1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r) := fun hc ↦
      h (lt_of_le_of_lt (min_le_right r 1) hc.1)
    simp [hnot]

private lemma abs_midBandFn_le (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) :
    |midBandFn (d := d) r i z| ≤ max 1 r := by
  unfold midBandFn
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ite_true]
    split_ifs with h
    · have h1 : |z.val i| ≤ ‖z.val‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z.val : 𝐄) i
      rw [abs_neg]
      exact h1.trans (h.2.trans (le_max_left _ _))
    · simp only [abs_zero]
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 r)
  · simp only [hr1, ite_false]
    split_ifs with h
    · have h1 : |z.val i| ≤ ‖z.val‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z.val : 𝐄) i
      exact h1.trans (h.2.trans (le_max_right _ _))
    · simp only [abs_zero]
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 r)

private lemma abs_sqBandFn_le (r : ℝ) (z : JumpVector 𝐄) :
    |sqBandFn (d := d) r z| ≤ r ^ 2 := by
  unfold sqBandFn
  split_ifs with h
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · simp only [abs_zero]
    positivity

/-- The involution reversing the sign of a jump. -/
private def negJumpEquiv : 𝐉 ≃ᵐ 𝐉 where
  toFun p := (p.1, ⟨-p.2.val, neg_ne_zero.mpr p.2.2⟩)
  invFun p := (p.1, ⟨-p.2.val, neg_ne_zero.mpr p.2.2⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (neg_neg p.2.val))
  right_inv p := Prod.ext rfl (Subtype.ext (neg_neg p.2.val))
  measurable_toFun := by
    refine Measurable.prodMk measurable_fst ?_
    have hne : ∀ z : 𝐉, -z.2.val ≠ 0 := fun z ↦ neg_ne_zero.mpr z.2.2
    exact Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_snd).neg) (h := hne)
  measurable_invFun := by
    refine Measurable.prodMk measurable_fst ?_
    have hne : ∀ z : 𝐉, -z.2.val ≠ 0 := fun z ↦ neg_ne_zero.mpr z.2.2
    exact Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_snd).neg) (h := hne)

private lemma midBandFn_negJumpEquiv (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) :
    midBandFn (d := d) r i (negJumpEquiv (0, z)).2 = - midBandFn (d := d) r i z := by
  have hv : (negJumpEquiv (0, z)).2.val = -z.val := rfl
  unfold midBandFn
  rw [hv, norm_neg]
  have hcoord : (-z.val : 𝐄) i = -(z.val i) := rfl
  rw [hcoord]
  by_cases hr1 : r ≤ 1 <;> simp only [hr1, ite_true, ite_false]
  · split_ifs with h <;> simp [neg_neg]
  · split_ifs with h <;> simp

private lemma sqBandFn_nonneg (r : ℝ) (z : JumpVector 𝐄) : 0 ≤ sqBandFn (d := d) r z := by
  unfold sqBandFn
  split_ifs <;> positivity

private lemma sqBandFn_eq_ite (r : ℝ) (z : JumpVector 𝐄) :
    sqBandFn (d := d) r z = if ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0 := rfl

private lemma measurable_jump_norm_Iic_le (s : ℝ) :
    MeasurableSet {p : 𝐉 | ‖p.2.val‖ ≤ s} :=
  (measurable_jump_val (E := 𝐄)).norm measurableSet_Iic

/-- The integral of `midBandFn` over `(0, t]` is minus the integral over `r < |x| ≤ 1` when `r ≤ 1`,
and the integral over `1 < |x| ≤ r` when `r > 1`. -/
private lemma setIntegral_midBandFn_eq (r : ℝ) (i : Fin d) (t : ℝ≥0) (μ : Measure 𝐉) :
    ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)), midBandFn (d := d) r i p.2 ∂μ =
      if r ≤ 1 then
        - ∫ p in {p : 𝐉 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t},
            p.2.val i ∂μ
      else
        ∫ p in {p : 𝐉 | 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r} ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t},
          p.2.val i ∂μ := by
  classical
  by_cases hr1 : r ≤ 1
  · rw [ite_eq_left hr1]
    let C : Set 𝐉 := {p : 𝐉 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}
    have hC : MeasurableSet C := (measurableSet_jumpsAbove 𝐄 r).inter (measurable_jump_norm_Iic_le 1)
    have hfun : (fun p : 𝐉 ↦ midBandFn (d := d) r i p.2) =
        - (C.indicator fun p : 𝐉 ↦ p.2.val i) := by
      funext p
      have h1 : midBandFn (d := d) r i p.2 =
          if r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1 then -(p.2.val i) else 0 := by
        unfold midBandFn
        simp [hr1]
      rw [h1]
      by_cases hp : r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1
      · rw [ite_eq_left hp]
        change -(p.2.val i) = - (C.indicator (fun p : 𝐉 ↦ p.2.val i) p)
        rw [Set.indicator_of_mem (show p ∈ C from hp)]
      · rw [ite_eq_right hp]
        change 0 = - (C.indicator (fun p : 𝐉 ↦ p.2.val i) p)
        rw [Set.indicator_of_notMem (show p ∉ C from hp)]
        simp
    rw [hfun]
    change ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)),
      - (C.indicator (fun p : 𝐉 ↦ p.2.val i) p) ∂μ = _
    rw [integral_neg]
    congr 1
    change ∫ p in Set.Ioc 0 t ×ˢ Set.univ, C.indicator (fun p : 𝐉 ↦ p.2.val i) p ∂μ = _
    rw [setIntegral_indicator hC]
    have hset : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))) ∩ C =
        C ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      tauto
    rw [hset]
  · rw [ite_eq_right hr1]
    let C : Set 𝐉 := {p : 𝐉 | 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r}
    have hC : MeasurableSet C := (measurableSet_jumpsAbove 𝐄 1).inter (measurable_jump_norm_Iic_le r)
    have hfun : (fun p : 𝐉 ↦ midBandFn (d := d) r i p.2) =
        C.indicator (fun p : 𝐉 ↦ p.2.val i) := by
      funext p
      have h1 : midBandFn (d := d) r i p.2 =
          if 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r then p.2.val i else 0 := by
        unfold midBandFn
        simp [hr1]
      rw [h1]
      by_cases hp : 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r
      · rw [ite_eq_left hp]
        change p.2.val i = C.indicator (fun p : 𝐉 ↦ p.2.val i) p
        rw [Set.indicator_of_mem (show p ∈ C from hp)]
      · rw [ite_eq_right hp]
        change 0 = C.indicator (fun p : 𝐉 ↦ p.2.val i) p
        rw [Set.indicator_of_notMem (show p ∉ C from hp)]
    rw [hfun, setIntegral_indicator hC]
    have hset : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))) ∩ C =
        C ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      tauto
    rw [hset]

omit [IsProbabilityMeasure P] in
/-- `jumpSum X 1 - jumpSum X r` is the integral of the middle band function. -/
private lemma ae_big_one_sub_big_eq_markedIntegral
    {X : ℝ≥0 → Ω → 𝐄} {r : ℝ} (hr : 0 < r) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      (JumpWindows.jumpSum X 1 t ω - JumpWindows.jumpSum X r t ω) i =
        markedIntegral (fun _ _ z ↦ midBandFn (d := d) r i z) (jumpMeasure X) t ω := by
  filter_upwards [hcad] with ω hω
  intro t i
  let μ : Measure 𝐉 := jumpMeasure X ω
  let x : ℝ≥0 → 𝐄 := fun s ↦ X s ω
  let A : ℝ → Set 𝐉 := fun s ↦ jumpsAbove 𝐄 s ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t}
  have hμ : μ = jumpPointMeasure x := rfl
  have hρ : μ.IsPointMeasure := isPointMeasure_jumpPointMeasure hω
  have h1int : IntegrableOn (fun p : 𝐉 ↦ p.2.val) (A 1) μ :=
    integrableOn_jumpsAbove_inter_Ioc (isPointMeasure_jumpPointMeasure hω) one_pos t
  have hrint : IntegrableOn (fun p : 𝐉 ↦ p.2.val) (A r) μ :=
    integrableOn_jumpsAbove_inter_Ioc (isPointMeasure_jumpPointMeasure hω) hr t
  have hcoord1 : (∫ p in A 1, p.2.val ∂μ) i = ∫ p in A 1, p.2.val i ∂μ := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ p in A 1, p.2.val ∂μ) = _
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) h1int).symm
  have hcoordr : (∫ p in A r, p.2.val ∂μ) i = ∫ p in A r, p.2.val i ∂μ := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ p in A r, p.2.val ∂μ) = _
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hrint).symm
  have hbig1 : JumpWindows.jumpSum X 1 t ω = ∫ p in A 1, p.2.val ∂μ := rfl
  have hbigr : JumpWindows.jumpSum X r t ω = ∫ p in A r, p.2.val ∂μ := rfl
  rw [hbig1, hbigr, PiLp.sub_apply, hcoord1, hcoordr]
  have hmark : markedIntegral (fun _ _ z ↦ midBandFn (d := d) r i z) (jumpMeasure X) t ω =
      ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)), midBandFn (d := d) r i p.2 ∂μ := rfl
  rw [hmark, setIntegral_midBandFn_eq r i t μ]
  have hAmeas (s : ℝ) : MeasurableSet (A s) :=
    (measurableSet_jumpsAbove 𝐄 s).inter (measurable_fst measurableSet_Ioc)
  by_cases hr1 : r ≤ 1
  · rw [ite_eq_left hr1]
    have hsub : A 1 ⊆ A r := fun p hp ↦ ⟨lt_of_le_of_lt hr1 hp.1, hp.2⟩
    have hdiff : A r \ A 1 =
        {p : 𝐉 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := by
      ext p
      constructor
      · rintro ⟨⟨hmono, htime⟩, hnotA1⟩
        refine ⟨⟨hmono, ?_⟩, htime⟩
        by_contra hle
        exact hnotA1 ⟨not_le.mp hle, htime⟩
      · rintro ⟨⟨hlt, hle⟩, htime⟩
        refine ⟨⟨hlt, htime⟩, ?_⟩
        rintro ⟨h1lt, -⟩
        exact not_lt_of_ge hle h1lt
    have hrint_i : IntegrableOn (fun p : 𝐉 ↦ p.2.val i) (A r) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hrint
    have hsd := setIntegral_sdiff (hAmeas 1) hrint_i hsub
    rw [hdiff] at hsd
    linarith
  · rw [ite_eq_right hr1]
    have h1r : 1 < r := not_le.mp hr1
    have hsub : A r ⊆ A 1 := fun p hp ↦ ⟨lt_trans h1r hp.1, hp.2⟩
    have hdiff : A 1 \ A r =
        {p : 𝐉 | 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r} ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := by
      ext p
      constructor
      · rintro ⟨⟨hmono, htime⟩, hnotAr⟩
        refine ⟨⟨hmono, ?_⟩, htime⟩
        by_contra hle
        exact hnotAr ⟨not_le.mp hle, htime⟩
      · rintro ⟨⟨hlt, hle⟩, htime⟩
        refine ⟨⟨hlt, htime⟩, ?_⟩
        rintro ⟨hrlt, -⟩
        exact not_lt_of_ge hle hrlt
    have h1int_i : IntegrableOn (fun p : 𝐉 ↦ p.2.val i) (A 1) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp h1int
    have hsd := setIntegral_sdiff (hAmeas r) h1int_i hsub
    rw [hdiff] at hsd
    exact hsd.symm

/-! ### The band between `r` and `1` -/

/-- The coordinate of the process `jumpSum X 1 - jumpSum X r`, as a marked integral of the middle
band. -/
private noncomputable def bandProcess (r : ℝ) (i : Fin d)
    (μ : Ω → Measure 𝐉) : ℝ≥0 → Ω → ℝ :=
  markedIntegral (fun _ _ z ↦ midBandFn (d := d) r i z) μ

private lemma cut_one_coord_eq (X : ℝ≥0 → Ω → 𝐄) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    cut X 1 t ω i = X t ω i - X 0 ω i - largeJumpSum X t ω i := by
  simp [cut, JumpWindows.jumpSum_one]

omit [IsProbabilityMeasure P] in
private lemma ae_cut_eq_cut_one_add_band
    {X : ℝ≥0 → Ω → 𝐄} {r : ℝ} (hr : 0 < r) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      cut X r t ω i = cut X 1 t ω i + bandProcess r i (jumpMeasure X) t ω := by
  filter_upwards [ae_big_one_sub_big_eq_markedIntegral (P := P) hr hcad] with ω hω
  intro t i
  have h := hω t i
  simp only [cut, PiLp.sub_apply]
  rw [show (bandProcess (d := d) r i (jumpMeasure X) t ω) =
      markedIntegral (fun _ _ z ↦ midBandFn (d := d) r i z) (jumpMeasure X) t ω from rfl]
  rw [← h]
  simp only [PiLp.sub_apply]
  ring

/-- The difference of the canonical differences at `1` of tangential processes is a local
martingale. -/
private lemma isLocalMartingale_cut_one_sub
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) (hY : IsLocalCharacteristics 𝓕 P Y ν C A) (i : Fin d) :
    IsLocalMartingale 𝓕 P fun t ω ↦ cut X 1 t ω i - cut Y 1 t ω i := by
  obtain ⟨NX, hNX⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
  obtain ⟨NY, hNY⟩ := hY.exists_isSpecialSemimartingaleDecomposition i
  have hNXind : Indistinguishable P (fun t ω ↦ cut X 1 t ω i)
      (fun t ω ↦ NX t ω + A t ω i) := by
    filter_upwards [hNX.indistinguishable] with ω hω t
    rw [cut_one_coord_eq]
    exact hω t
  have hNYind : Indistinguishable P (fun t ω ↦ cut Y 1 t ω i)
      (fun t ω ↦ NY t ω + A t ω i) := by
    filter_upwards [hNY.indistinguishable] with ω hω t
    rw [cut_one_coord_eq]
    exact hω t
  have hsub : IsLocalMartingale 𝓕 P fun t ω ↦ NX t ω - NY t ω :=
    IsLocalMartingale.sub hf hNX.isLocalMartingale hNY.isLocalMartingale
      (hNX.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
      (hNY.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
  refine IsLocalMartingale.congr_indistinguishable hf hsub ?_
  filter_upwards [hNXind, hNYind] with ω hXω hYω t
  rw [hXω t, hYω t]
  ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isRightContinuous_cut_one_sub
    {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) (hY : IsLocalCharacteristics 𝓕 P Y ν C A) (i : Fin d) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ cut X 1 t ω i - cut Y 1 t ω i := by
  obtain ⟨NX, hNX⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
  obtain ⟨NY, hNY⟩ := hY.exists_isSpecialSemimartingaleDecomposition i
  filter_upwards [hNX.indistinguishable, hNX.isCadlag_martingale, hNX.isCadlag_variation,
    hNY.indistinguishable, hNY.isCadlag_martingale, hNY.isCadlag_variation] with ω hXeq hXm hXv hYeq hYm hYv
  have hXc : IsCadlag fun t ↦ cut X 1 t ω i := by
    have hfun : (fun t ↦ cut X 1 t ω i) = fun t ↦ NX t ω + A t ω i := by
      funext t
      rw [cut_one_coord_eq]
      exact hXeq t
    rw [hfun]
    exact hXm.fun_add hXv
  have hYc : IsCadlag fun t ↦ cut Y 1 t ω i := by
    have hfun : (fun t ↦ cut Y 1 t ω i) = fun t ↦ NY t ω + A t ω i := by
      funext t
      rw [cut_one_coord_eq]
      exact hYeq t
    rw [hfun]
    exact hYm.fun_add hYv
  exact (hXc.fun_sub hYc).isRightContinuous

private noncomputable def markInt (f : JumpVector 𝐄 → ℝ) (μ : Ω → Measure 𝐉) : ℝ≥0 → Ω → ℝ :=
  markedIntegral (fun _ _ z => f z) μ

private lemma signedCompensator_markInt
    (hf : 𝓕.IsCompleteFor P) {ξ ν : Ω → Measure 𝐉} (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {f : JumpVector 𝐄 → ℝ} (hfm : Measurable f) (hfs : Bornology.IsBounded (Function.support f))
    {b : ℝ} (hfb : ∀ z, |f z| ≤ b) :
    Adapted 𝓕 (markInt (d := d) f ξ) ∧
      IsSignedCompensator 𝓕 P (markInt (d := d) f ξ) (markInt (d := d) f ν) := by
  obtain ⟨had, -, hsign, -, -⟩ :=
    ShellSums.band (d := d) (ξ := ξ) (ν := ν) hf hc hfm hfs hfb
  exact ⟨had, hsign⟩

private lemma isLocalMartingale_markInt_sub
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) (hY : IsLocalCharacteristics 𝓕 P Y ν C A)
    {f : JumpVector 𝐄 → ℝ} (hfm : Measurable f) (hfs : Bornology.IsBounded (Function.support f))
    {b : ℝ} (hfb : ∀ z, |f z| ≤ b) :
    IsLocalMartingale 𝓕 P fun t ω ↦
      markInt (d := d) f (jumpMeasure X) t ω - markInt (d := d) f (jumpMeasure Y) t ω := by
  obtain ⟨ξX, hξXeq, hξXcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨ξY, hξYeq, hξYcomp⟩ := hY.exists_isCompensatorMeasure
  have hXb := signedCompensator_markInt hf hξXcomp hfm hfs hfb
  have hYb := signedCompensator_markInt hf hξYcomp hfm hfs hfb
  have hXlm : IsLocalMartingale 𝓕 P fun t ω ↦
      markInt (d := d) f ξX t ω - markInt (d := d) f ν t ω := hXb.2.isLocalMartingale
  have hYlm : IsLocalMartingale 𝓕 P fun t ω ↦
      markInt (d := d) f ξY t ω - markInt (d := d) f ν t ω := hYb.2.isLocalMartingale
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      markInt (d := d) f ξX t ω - markInt (d := d) f ν t ω := by
    filter_upwards [hXb.2.isCadlag, hXb.2.isCadlag_compensator] with ω h1 h2
    exact (h1.fun_sub h2).isRightContinuous
  have hYrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      markInt (d := d) f ξY t ω - markInt (d := d) f ν t ω := by
    filter_upwards [hYb.2.isCadlag, hYb.2.isCadlag_compensator] with ω h1 h2
    exact (h1.fun_sub h2).isRightContinuous
  have hsub : IsLocalMartingale 𝓕 P fun t ω ↦
      (markInt (d := d) f ξX t ω - markInt (d := d) f ν t ω) -
        (markInt (d := d) f ξY t ω - markInt (d := d) f ν t ω) :=
    IsLocalMartingale.sub hf hXlm hYlm hXrc hYrc
  have hind : Indistinguishable P
      (fun t ω ↦ markInt (d := d) f (jumpMeasure X) t ω -
        markInt (d := d) f (jumpMeasure Y) t ω)
      (fun t ω ↦ (markInt (d := d) f ξX t ω - markInt (d := d) f ν t ω) -
        (markInt (d := d) f ξY t ω - markInt (d := d) f ν t ω)) := by
    filter_upwards [hξXeq, hξYeq] with ω hXeq hYeq t
    have hXval : markInt (d := d) f (jumpMeasure X) t ω = markInt (d := d) f ξX t ω := by
      simp only [markInt, markedIntegral]
      rw [← hXeq]
    have hYval : markInt (d := d) f (jumpMeasure Y) t ω = markInt (d := d) f ξY t ω := by
      simp only [markInt, markedIntegral]
      rw [← hYeq]
    rw [hXval, hYval]
    ring
  exact IsLocalMartingale.congr_indistinguishable hf hsub hind.symm

private lemma isRightContinuous_band_sub
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) (hY : IsLocalCharacteristics 𝓕 P Y ν C A)
    {r : ℝ} (hr : 0 < r) (i : Fin d) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      bandProcess (d := d) r i (jumpMeasure X) t ω - bandProcess (d := d) r i (jumpMeasure Y) t ω := by
  obtain ⟨ξX, hξXeq, hξXcomp⟩ := hX.exists_isCompensatorMeasure
  obtain ⟨ξY, hξYeq, hξYcomp⟩ := hY.exists_isCompensatorMeasure
  have hXb := signedCompensator_markInt hf hξXcomp (measurable_midBandFn r i) (isBounded_support_midBandFn hr i) (abs_midBandFn_le r i)
  have hYb := signedCompensator_markInt hf hξYcomp (measurable_midBandFn r i) (isBounded_support_midBandFn hr i) (abs_midBandFn_le r i)
  filter_upwards [hξXeq, hξYeq, hXb.2.isCadlag, hXb.2.isCadlag_compensator,
    hYb.2.isCadlag, hYb.2.isCadlag_compensator] with ω hXeq hYeq hX1 hX2 hY1 hY2
  have hvalX (t : ℝ≥0) : bandProcess (d := d) r i (jumpMeasure X) t ω =
      bandProcess (d := d) r i ξX t ω := by
    simp only [bandProcess, markedIntegral]
    rw [← hXeq]
  have hvalY (t : ℝ≥0) : bandProcess (d := d) r i (jumpMeasure Y) t ω =
      bandProcess (d := d) r i ξY t ω := by
    simp only [bandProcess, markedIntegral]
    rw [← hYeq]
  have htarget : (fun t ↦ bandProcess (d := d) r i (jumpMeasure X) t ω -
        bandProcess (d := d) r i (jumpMeasure Y) t ω) =
      fun t ↦ (bandProcess (d := d) r i ξX t ω - bandProcess (d := d) r i ν t ω) -
        (bandProcess (d := d) r i ξY t ω - bandProcess (d := d) r i ν t ω) := by
    funext t
    rw [hvalX t, hvalY t]
    ring
  rw [htarget]
  exact ((hX1.fun_sub hX2).fun_sub (hY1.fun_sub hY2)).isRightContinuous

/-- Part (1) of the pair lemma: the difference of the cut-off differences is a local martingale. -/
private lemma pair_first
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄}
    (h : IsTangential 𝓕 P X Y) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    IsLocalMartingale 𝓕 P fun t ω ↦ cut X r t ω i - cut Y r t ω i := by
  obtain ⟨ν, C, A, hXlc, hYlc⟩ := h
  obtain ⟨MX, hMX, -⟩ := hXlc.exists_isContinuousMartingalePart
  obtain ⟨MY, hMY, -⟩ := hYlc.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := fun i ↦ (hMX i).isSemimartingale
  have hYvec : IsVectorSemimartingale 𝓕 P fun t ω i ↦ Y t ω i := fun i ↦ (hMY i).isSemimartingale
  obtain ⟨-, hXcad, -, -⟩ := JumpWindows.windows hf hXvec
  obtain ⟨-, hYcad, -, -⟩ := JumpWindows.windows hf hYvec
  have h1 := isLocalMartingale_cut_one_sub hf hXlc hYlc i
  have h2 := isLocalMartingale_markInt_sub hf hXlc hYlc (measurable_midBandFn r i) (isBounded_support_midBandFn hr i) (abs_midBandFn_le r i)
  have hrc1 := isRightContinuous_cut_one_sub hXlc hYlc i
  have hrc2 := isRightContinuous_band_sub hf hXlc hYlc hr i
  have hsum : IsLocalMartingale 𝓕 P fun t ω ↦
      (cut X 1 t ω i - cut Y 1 t ω i) +
        (bandProcess (d := d) r i (jumpMeasure X) t ω - bandProcess (d := d) r i (jumpMeasure Y) t ω) :=
    IsLocalMartingale.add hf h1 h2 hrc1 hrc2
  refine IsLocalMartingale.congr_indistinguishable hf hsum ?_
  filter_upwards [ae_cut_eq_cut_one_add_band (P := P) hr hXcad,
    ae_cut_eq_cut_one_add_band (P := P) hr hYcad] with ω hXω hYω t
  rw [hXω t i, hYω t i]
  ring

/-! ### Symmetry and local martingales of the cut-off processes -/

private lemma measurableEmbedding_valMap :
    MeasurableEmbedding (fun p : 𝐉 ↦ (p.1, p.2.val)) := by
  have hs : MeasurableSet {x : 𝐄 | x ≠ 0} := (measurableSet_singleton (0 : 𝐄)).compl
  have hval : MeasurableEmbedding (JumpVector.val : JumpVector 𝐄 → 𝐄) :=
    MeasurableEmbedding.subtype_coe hs
  have h := MeasurableEmbedding.prodMap (f := (JumpVector.val : JumpVector 𝐄 → 𝐄))
    (g := (id : ℝ≥0 → ℝ≥0)) (mγ := inferInstance) (mδ := inferInstance)
    MeasurableEmbedding.id hval
  -- h is embedding of Prod.map id JumpVector.val
  have hfun : (Prod.map (id : ℝ≥0 → ℝ≥0) (JumpVector.val : JumpVector 𝐄 → 𝐄)) =
      fun p : 𝐉 ↦ (p.1, p.2.val) := by
    funext p
    rfl
  rwa [hfun] at h

private lemma ae_symmetry_of_isLocallySymmetric
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hXlc : IsLocalCharacteristics 𝓕 P X ν C A) (hXs : IsLocallySymmetric 𝓕 P X) :
    (∀ᵐ ω ∂P, ∀ t, A t ω = 0) ∧
      (∀ᵐ ω ∂P, (ν ω).map (fun p : 𝐉 ↦ (p.1, -p.2.val)) =
        (ν ω).map (fun p : 𝐉 ↦ (p.1, p.2.val))) ∧
      (∀ᵐ ω ∂P, (ν ω).map negJumpEquiv = ν ω) := by
  obtain ⟨νs, Cs, hXlcs, hνsym⟩ := hXs
  obtain ⟨M, hM, -⟩ := hXlc.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := fun i ↦ (hM i).isSemimartingale
  obtain ⟨ν0, C0, A0, -, hUniq⟩ := CanonicalTriple.canonical hf hXvec
  have h1 := hUniq ν C A hXlc
  have h2 := hUniq νs Cs (fun _ _ ↦ 0) hXlcs
  have hA0 : ∀ᵐ ω ∂P, ∀ t, A t ω = 0 := by
    filter_upwards [h1, h2] with ω hω1 hω2 t
    have hA1 : A t ω = A0 t ω := (hω1.2 t).2
    have hA2 : (0 : 𝐄) = A0 t ω := (hω2.2 t).2
    rw [hA1, ← hA2]
  have hνeq : ∀ᵐ ω ∂P, ν ω = νs ω := by
    filter_upwards [h1, h2] with ω hω1 hω2
    exact hω1.1.trans hω2.1.symm
  have hνsym' : ∀ᵐ ω ∂P, (ν ω).map (fun p : 𝐉 ↦ (p.1, -p.2.val)) =
      (ν ω).map (fun p : 𝐉 ↦ (p.1, p.2.val)) := by
    filter_upwards [hνsym, hνeq] with ω hω hEq
    rw [hEq]
    exact hω
  have hneg : ∀ᵐ ω ∂P, (ν ω).map negJumpEquiv = ν ω := by
    filter_upwards [hνsym'] with ω hω
    have hcomp : (fun p : 𝐉 ↦ (p.1, p.2.val)) ∘ negJumpEquiv =
        fun p : 𝐉 ↦ (p.1, -p.2.val) := by
      funext p
      rfl
    have h' : ((ν ω).map negJumpEquiv).map (fun p : 𝐉 ↦ (p.1, p.2.val)) =
        (ν ω).map (fun p : 𝐉 ↦ (p.1, p.2.val)) := by
      rw [Measure.map_map measurableEmbedding_valMap.measurable negJumpEquiv.measurable, hcomp]
      exact hω
    exact measurableEmbedding_valMap.map_injective h'
  exact ⟨hA0, hνsym', hneg⟩

private lemma bandProcess_comp_eq_zero_of_map_negJumpEquiv
    {ν : Ω → Measure 𝐉} {r : ℝ} {i : Fin d} {ω : Ω}
    (hν : (ν ω).map negJumpEquiv = ν ω) (t : ℝ≥0) :
    bandProcess (d := d) r i ν t ω = 0 := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  let F : 𝐉 → ℝ := s.indicator (fun p : 𝐉 ↦ midBandFn (d := d) r i p.2)
  have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hF : bandProcess (d := d) r i ν t ω = ∫ p, F p ∂(ν ω) := by
    simp only [bandProcess, markedIntegral, F, s]
    rw [integral_indicator hs]
  rw [hF]
  have hmap := integral_map_equiv (μ := ν ω) negJumpEquiv F
  rw [hν] at hmap
  have hodd : ∀ p : 𝐉, F (negJumpEquiv p) = - F p := by
    intro p
    unfold F
    by_cases hp : p.1 ∈ Set.Ioc 0 t
    · have hp' : (negJumpEquiv p).1 ∈ Set.Ioc 0 t := hp
      rw [Set.indicator_of_mem (show negJumpEquiv p ∈ s from ⟨hp', trivial⟩),
        Set.indicator_of_mem (show p ∈ s from ⟨hp, trivial⟩)]
      exact midBandFn_negJumpEquiv r i p.2
    · have hp' : (negJumpEquiv p).1 ∉ Set.Ioc 0 t := hp
      rw [Set.indicator_of_notMem (show negJumpEquiv p ∉ s from fun hm ↦ hp' hm.1),
        Set.indicator_of_notMem (show p ∉ s from fun hm ↦ hp hm.1)]
      simp
  have hstep : ∫ p, F (negJumpEquiv p) ∂(ν ω) = ∫ p, - F p ∂(ν ω) := by
    exact integral_congr_ae (Eventually.of_forall hodd)
  rw [hstep, integral_neg] at hmap
  linarith

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isLocalMartingale_cut_one_of_zero_drift
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hA0 : ∀ᵐ ω ∂P, ∀ t, A t ω = 0) (i : Fin d) :
    IsLocalMartingale 𝓕 P fun t ω ↦ cut X 1 t ω i := by
  obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
  have hNind : Indistinguishable P (fun t ω ↦ cut X 1 t ω i)
      (fun t ω ↦ N t ω + A t ω i) := by
    filter_upwards [hN.indistinguishable] with ω hω t
    rw [cut_one_coord_eq]
    exact hω t
  have hNzero : Indistinguishable P (fun t ω ↦ cut X 1 t ω i) N := by
    filter_upwards [hNind, hA0] with ω hω hA t
    rw [hω t, hA t]
    simp
  exact IsLocalMartingale.congr_indistinguishable hf hN.isLocalMartingale hNzero.symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isRightContinuous_cut_one_of_zero_drift
    {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) (i : Fin d) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ cut X 1 t ω i := by
  obtain ⟨N, hN⟩ := hX.exists_isSpecialSemimartingaleDecomposition i
  filter_upwards [hN.indistinguishable, hN.isCadlag_martingale, hN.isCadlag_variation] with ω hω hNm hNv
  have hfun : (fun t ↦ cut X 1 t ω i) = fun t ↦ N t ω + A t ω i := by
    funext t
    rw [cut_one_coord_eq]
    exact hω t
  rw [hfun]
  exact (hNm.fun_add hNv).isRightContinuous

private lemma isLocalMartingale_band_of_symmetric
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hνsym : ∀ᵐ ω ∂P, (ν ω).map negJumpEquiv = ν ω) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    IsLocalMartingale 𝓕 P (bandProcess (d := d) r i (jumpMeasure X)) := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  have hb := signedCompensator_markInt hf hξcomp (measurable_midBandFn r i) (isBounded_support_midBandFn hr i) (abs_midBandFn_le r i)
  have hν0 : ∀ᵐ ω ∂P, ∀ t, bandProcess (d := d) r i ν t ω = 0 := by
    filter_upwards [hνsym] with ω hω t
    exact bandProcess_comp_eq_zero_of_map_negJumpEquiv hω t
  have hξlm : IsLocalMartingale 𝓕 P (bandProcess (d := d) r i ξ) := by
    refine IsLocalMartingale.congr_indistinguishable hf hb.2.isLocalMartingale ?_
    filter_upwards [hν0] with ω hω t
    change bandProcess (d := d) r i ξ t ω - bandProcess (d := d) r i ν t ω =
      bandProcess (d := d) r i ξ t ω
    rw [hω t, sub_zero]
  refine IsLocalMartingale.congr_indistinguishable hf hξlm ?_
  filter_upwards [hξeq] with ω hω t
  simp only [bandProcess, markedIntegral]
  rw [hω]

private lemma isRightContinuous_band_of_symmetric
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ bandProcess (d := d) r i (jumpMeasure X) t ω := by
  obtain ⟨ξ, hξeq, hξcomp⟩ := hX.exists_isCompensatorMeasure
  have hb := signedCompensator_markInt hf hξcomp (measurable_midBandFn r i) (isBounded_support_midBandFn hr i) (abs_midBandFn_le r i)
  filter_upwards [hξeq, hb.2.isCadlag] with ω hω hcad
  have hfun : (fun t ↦ bandProcess (d := d) r i (jumpMeasure X) t ω) =
      fun t ↦ bandProcess (d := d) r i ξ t ω := by
    funext t
    simp only [bandProcess, markedIntegral]
    rw [← hω]
  rw [hfun]
  exact hcad.isRightContinuous

private lemma isLocalMartingale_cut_of_isLocallySymmetric
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A)
    (hA0 : ∀ᵐ ω ∂P, ∀ t, A t ω = 0)
    (hνsym : ∀ᵐ ω ∂P, (ν ω).map negJumpEquiv = ν ω)
    {r : ℝ} (hr : 0 < r) (i : Fin d) :
    IsLocalMartingale 𝓕 P fun t ω ↦ cut X r t ω i := by
  obtain ⟨M, hM, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i' ↦ X t ω i' := fun i' ↦ (hM i').isSemimartingale
  obtain ⟨-, hXcad, -, -⟩ := JumpWindows.windows hf hXvec
  have h1 := isLocalMartingale_cut_one_of_zero_drift hf hX hA0 i
  have h2 := isLocalMartingale_band_of_symmetric hf hX hνsym hr i
  have hrc1 := isRightContinuous_cut_one_of_zero_drift hX i
  have hrc2 := isRightContinuous_band_of_symmetric hf hX hr i
  have hsum : IsLocalMartingale 𝓕 P fun t ω ↦
      cut X 1 t ω i + bandProcess (d := d) r i (jumpMeasure X) t ω :=
    IsLocalMartingale.add hf h1 h2 hrc1 hrc2
  refine IsLocalMartingale.congr_indistinguishable hf hsum ?_
  filter_upwards [ae_cut_eq_cut_one_add_band (P := P) hr hXcad] with ω hω t
  exact (hω t i).symm

/-! ### The continuous martingale part is unchanged by the cutoff -/

private lemma big_zero (X : ℝ≥0 → Ω → 𝐄) (r : ℝ) (ω : Ω) :
    JumpWindows.jumpSum X r 0 ω = 0 := by
  simp [JumpWindows.jumpSum]

private lemma cut_zero (X : ℝ≥0 → Ω → 𝐄) (r : ℝ) (ω : Ω) :
    cut X r 0 ω = 0 := by
  simp [cut, big_zero]

private lemma isContinuousMartingalePart_cut
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) {r : ℝ} (hr : 0 < r) (i : Fin d)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) M) :
    IsContinuousMartingalePart 𝓕 P (fun t ω ↦ cut X r t ω i) M := by
  obtain ⟨Mall, hMall, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω j ↦ X t ω j := fun j ↦ (hMall j).isSemimartingale
  obtain ⟨hXad, hXcad, -, hwin⟩ := JumpWindows.windows hf hXvec
  obtain ⟨hbigad, hbigfv, hbigcad_all⟩ := hwin r hr
  have hbigcad : ∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 ↦ JumpWindows.jumpSum X r t ω :=
    hbigcad_all.mono fun ω h ↦ h.1
  have hbigad_i : Adapted 𝓕 fun t ω ↦ JumpWindows.jumpSum X r t ω i := fun t =>
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hbigad t)
  have hbigcad_i : ∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 ↦ JumpWindows.jumpSum X r t ω i :=
    hbigcad.mono fun ω h ↦ h.continuous_comp (g := fun v : 𝐄 ↦ v i)
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  have hbigfv_i : HasLocallyFiniteVariation P fun t ω ↦ JumpWindows.jumpSum X r t ω i := hbigfv i
  have hX0ad : Adapted 𝓕 fun t ω ↦ X 0 ω i := fun t =>
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hXad 0)).mono
      (𝓕.mono zero_le) le_rfl
  have hX0cad : ∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 ↦ X 0 ω i) :=
    Filter.Eventually.of_forall fun ω ↦ (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 ↦ X 0 ω i))
  have hX0fv : HasLocallyFiniteVariation P fun t ω ↦ X 0 ω i :=
    .of_forall fun _ ↦ locallyBoundedVariationOn_of_monotone monotone_const
  have hlin := (isSemimartingale_of_isLocalMartingale_and_linear hf).2
  have hXsem : IsSemimartingale 𝓕 P fun t ω ↦ X t ω i := hM.isSemimartingale
  have hX0sem : IsSemimartingale 𝓕 P fun t ω ↦ X 0 ω i := hlin.1 _ hX0ad hX0cad hX0fv
  have hbigsem : IsSemimartingale 𝓕 P fun t ω ↦ JumpWindows.jumpSum X r t ω i :=
    hlin.1 _ hbigad_i hbigcad_i hbigfv_i
  have hU1 : IsSemimartingale 𝓕 P fun t ω ↦ X t ω i - X 0 ω i := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hlin.2 _ _ hXsem hX0sem 1 (-1)
  have hU2 : IsSemimartingale 𝓕 P fun t ω ↦ (X t ω i - X 0 ω i) - JumpWindows.jumpSum X r t ω i := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hlin.2 _ _ hU1 hbigsem 1 (-1)
  have hUsem : IsSemimartingale 𝓕 P fun t ω ↦ cut X r t ω i := by
    refine IsSemimartingale.congr hf hU2 ?_
    filter_upwards with ω t
    simp only [cut, PiLp.sub_apply]
  have hpd2 : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ JumpWindows.jumpSum X r t ω i :=
    isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hbigad_i hbigcad_i hbigfv_i
  have hpdlin : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦
      (fun t ω ↦ X t ω i - X 0 ω i - M t ω) t ω - (fun t ω ↦ JumpWindows.jumpSum X r t ω i) t ω := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using
      isPurelyDiscontinuousSemimartingale_linear hf hM.isPurelyDiscontinuous hpd2 1 (-1)
  have hpd : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦
      cut X r t ω i - cut X r 0 ω i - M t ω := by
    refine IsPurelyDiscontinuousSemimartingale.congr hf hpdlin ?_
    filter_upwards with ω t
    simp only [cut_zero, PiLp.zero_apply, sub_zero]
    simp only [cut, PiLp.sub_apply]
    ring
  exact ⟨hUsem, hM.isContinuousLocalMartingale, hM.zero, hpd⟩

/-! ### Bounding the energy of small jumps by the energy at `1` plus a count -/

private lemma measurable_jump_vector_norm_le' (s : ℝ) :
    MeasurableSet {z : JumpVector 𝐄 | ‖z.val‖ ≤ s} :=
  (measurable_norm.comp JumpVector.measurable_val) measurableSet_Iic

private lemma measurable_jump_vector_norm_lt' (s : ℝ) :
    MeasurableSet {z : JumpVector 𝐄 | s < ‖z.val‖} :=
  (measurable_norm.comp JumpVector.measurable_val) measurableSet_Ioi

private lemma energy_le_energy_one_add_count
    {μ : Measure 𝐉} (hμ0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0)
    {r : ℝ} (s : ℝ≥0) :
    EnergyStops.energy μ r (s : WithTop ℝ≥0) ≤ EnergyStops.energy μ 1 (s : WithTop ℝ≥0) +
      ENNReal.ofReal ((max r 1) ^ 2) *
        μ (Set.Ioc 0 s ×ˢ {z : JumpVector 𝐄 | 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ max r 1}) := by
  let A : ℝ → Set 𝐉 := fun a ↦ {p : 𝐉 | p.1 ≤ s ∧ ‖p.2.val‖ ≤ a}
  let Bup : Set (JumpVector 𝐄) := {z | 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ max r 1}
  have hAmeas (a : ℝ) : MeasurableSet (A a) :=
    (measurable_fst measurableSet_Iic).inter ((measurable_jump_val (E := 𝐄)).norm measurableSet_Iic)
  have hE (a : ℝ) : EnergyStops.energy μ a (s : WithTop ℝ≥0) = ∫⁻ p in A a, ‖p.2.val‖ₑ ^ 2 ∂μ := by
    simp only [EnergyStops.energy, A, WithTop.coe_le_coe]
  by_cases hr1 : r ≤ 1
  · have hsub : A r ⊆ A 1 := fun p hp ↦ ⟨hp.1, hp.2.trans hr1⟩
    calc EnergyStops.energy μ r (s : WithTop ℝ≥0)
        = ∫⁻ p in A r, ‖p.2.val‖ₑ ^ 2 ∂μ := hE r
      _ ≤ ∫⁻ p in A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := lintegral_mono_set hsub
      _ = EnergyStops.energy μ 1 (s : WithTop ℝ≥0) := (hE 1).symm
      _ ≤ EnergyStops.energy μ 1 (s : WithTop ℝ≥0) +
            ENNReal.ofReal ((max r 1) ^ 2) * μ (Set.Ioc 0 s ×ˢ Bup) := le_add_right le_rfl
  · have h1r : 1 < r := not_le.mp hr1
    have hsub : A 1 ⊆ A r := fun p hp ↦ ⟨hp.1, hp.2.trans h1r.le⟩
    have hsplit := lintegral_inter_add_sdiff (μ := μ) (fun p : 𝐉 ↦ ‖p.2.val‖ₑ ^ 2) (A r) (hAmeas 1)
    have hsplit' : EnergyStops.energy μ r (s : WithTop ℝ≥0) =
        ∫⁻ p in A 1, ‖p.2.val‖ₑ ^ 2 ∂μ + ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := by
      calc EnergyStops.energy μ r (s : WithTop ℝ≥0)
          = ∫⁻ p in A r, ‖p.2.val‖ₑ ^ 2 ∂μ := hE r
        _ = ∫⁻ p in A r ∩ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ +
              ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := hsplit.symm
        _ = ∫⁻ p in A 1, ‖p.2.val‖ₑ ^ 2 ∂μ + ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := by
          rw [Set.inter_eq_right.2 hsub]
    have hdiff_sub : A r \ A 1 ⊆
        {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1} := by
      intro p hp
      have hpA : p ∈ A r := hp.1
      have hpnot : p ∉ A 1 := hp.2
      refine ⟨hpA.1, ?_, ?_⟩
      · by_contra hle
        exact hpnot ⟨hpA.1, le_of_not_gt hle⟩
      · calc ‖p.2.val‖ ≤ r := hpA.2
          _ ≤ max r 1 := le_max_left r 1
    have hbound : ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal ((max r 1) ^ 2) * μ (Set.Ioc 0 s ×ˢ Bup) := by
      have hle_f : ∀ p ∈ A r \ A 1, ‖p.2.val‖ₑ ^ 2 ≤ ENNReal.ofReal ((max r 1) ^ 2) := by
        intro p hp
        have hp2 : ‖p.2.val‖ ≤ max r 1 := (hdiff_sub hp).2.2
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hp2 2)
      have hle1 : ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ ≤
          ∫⁻ p in A r \ A 1, ENNReal.ofReal ((max r 1) ^ 2) ∂μ :=
        setLIntegral_mono measurable_const hle_f
      have hle2 : ∫⁻ p in A r \ A 1, ENNReal.ofReal ((max r 1) ^ 2) ∂μ ≤
          ∫⁻ p in {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1},
            ENNReal.ofReal ((max r 1) ^ 2) ∂μ :=
        lintegral_mono_set hdiff_sub
      have hle3 : ∫⁻ p in {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1},
            ENNReal.ofReal ((max r 1) ^ 2) ∂μ =
          ENNReal.ofReal ((max r 1) ^ 2) *
            μ {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1} :=
        setLIntegral_const _ _
      have hle4 : μ {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1} ≤
          μ (Set.Ioc 0 s ×ˢ Bup) := by
        have hsub2 : {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1} ⊆
            {p : 𝐉 | p.1 = 0} ∪ (Set.Ioc 0 s ×ˢ Bup) := by
          intro p hp
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ p.1) with h0 | hpos
          · exact Or.inl h0.symm
          · exact Or.inr ⟨⟨hpos, hp.1⟩, hp.2.1, hp.2.2⟩
        have hzero : μ {p : 𝐉 | p.1 = 0} = 0 := by
          have hpre : {p : 𝐉 | p.1 = 0} = ({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector 𝐄)) := by
            ext p
            simp
          rw [hpre]
          exact hμ0
        calc μ {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1}
            ≤ μ ({p : 𝐉 | p.1 = 0} ∪ (Set.Ioc 0 s ×ˢ Bup)) := measure_mono hsub2
          _ ≤ μ {p : 𝐉 | p.1 = 0} + μ (Set.Ioc 0 s ×ˢ Bup) := measure_union_le _ _
          _ = μ (Set.Ioc 0 s ×ˢ Bup) := by simp [hzero]
      calc ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ
          ≤ ∫⁻ p in A r \ A 1, ENNReal.ofReal ((max r 1) ^ 2) ∂μ := hle1
        _ ≤ ∫⁻ p in {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1},
              ENNReal.ofReal ((max r 1) ^ 2) ∂μ := hle2
        _ = ENNReal.ofReal ((max r 1) ^ 2) *
              μ {p : 𝐉 | p.1 ≤ s ∧ 1 < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ max r 1} := hle3
        _ ≤ ENNReal.ofReal ((max r 1) ^ 2) * μ (Set.Ioc 0 s ×ˢ Bup) :=
              mul_le_mul_right hle4 _
    calc EnergyStops.energy μ r (s : WithTop ℝ≥0)
        = ∫⁻ p in A 1, ‖p.2.val‖ₑ ^ 2 ∂μ + ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := hsplit'
      _ = EnergyStops.energy μ 1 (s : WithTop ℝ≥0) + ∫⁻ p in A r \ A 1, ‖p.2.val‖ₑ ^ 2 ∂μ := by rw [hE 1]
      _ ≤ EnergyStops.energy μ 1 (s : WithTop ℝ≥0) +
            ENNReal.ofReal ((max r 1) ^ 2) * μ (Set.Ioc 0 s ×ˢ Bup) :=
          add_le_add le_rfl hbound

/-! ### Shell approximations of the squared jumps -/

private noncomputable def shellSqFn (n : ℕ) (r : ℝ) (z : JumpVector 𝐄) : ℝ :=
  if 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0

private lemma measurable_shellSqFn (n : ℕ) (r : ℝ) : Measurable (shellSqFn (d := d) n r) := by
  have hnorm : Measurable fun z : JumpVector 𝐄 ↦ ‖z.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hset : MeasurableSet {z : JumpVector 𝐄 | 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r} :=
    (hnorm measurableSet_Ioi).inter (hnorm measurableSet_Iic)
  exact Measurable.ite hset (hnorm.pow_const 2) measurable_const

private lemma isBounded_support_shellSqFn (n : ℕ) (r : ℝ) :
    Bornology.IsBounded (Function.support (shellSqFn (d := d) n r)) := by
  have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  refine (isBounded_setOf_lt_norm (E := 𝐄) hpos).subset ?_
  intro z hz
  by_contra h
  apply hz
  unfold shellSqFn
  have hnot : ¬ (1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r) := fun hc => h hc.1
  rw [ite_eq_right hnot]

private lemma abs_shellSqFn_le (n : ℕ) (r : ℝ) (z : JumpVector 𝐄) :
    |shellSqFn (d := d) n r z| ≤ max 1 (r ^ 2) := by
  unfold shellSqFn
  split_ifs with h
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h.2 2).trans (le_max_right _ _)
  · simp only [abs_zero]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)

private lemma monotone_shellSqFn (r : ℝ) (z : JumpVector 𝐄) :
    Monotone fun n : ℕ ↦ shellSqFn (d := d) n r z := by
  intro n m hnm
  unfold shellSqFn
  change (if 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0) ≤
    (if 1 / ((m : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0)
  by_cases h : 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r
  · rw [ite_eq_left h]
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
      exact one_div_le_one_div_of_le hn hnm'
    have h' : 1 / ((m : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r := ⟨lt_of_le_of_lt hle h.1, h.2⟩
    rw [ite_eq_left h']
  · rw [ite_eq_right h]
    split_ifs with h'
    · positivity
    · rfl

private lemma iSup_ofReal_shellSqFn (r : ℝ) (z : JumpVector 𝐄) :
    (⨆ n : ℕ, ENNReal.ofReal (shellSqFn (d := d) n r z)) =
      ENNReal.ofReal (sqBandFn (d := d) r z) := by
  have hpos : 0 < ‖z.val‖ := norm_pos_iff.2 z.2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    by_cases h : 1 / ((n : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r
    · rw [show shellSqFn (d := d) n r z = ‖z.val‖ ^ 2 from by
        unfold shellSqFn; exact ite_eq_left h]
      rw [show sqBandFn (d := d) r z = ‖z.val‖ ^ 2 from by
        unfold sqBandFn; exact ite_eq_left h.2]
    · rw [show shellSqFn (d := d) n r z = 0 from by
        unfold shellSqFn; exact ite_eq_right h]
      by_cases hle : ‖z.val‖ ≤ r
      · rw [show sqBandFn (d := d) r z = ‖z.val‖ ^ 2 from by
          unfold sqBandFn; exact ite_eq_left hle]
        rw [ENNReal.ofReal_zero]
        exact bot_le
      · rw [show sqBandFn (d := d) r z = 0 from by
          unfold sqBandFn; exact ite_eq_right hle]
  · refine le_iSup_of_le N ?_
    by_cases hle : ‖z.val‖ ≤ r
    · have hc : 1 / ((N : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r := ⟨hN, hle⟩
      rw [show shellSqFn (d := d) N r z = ‖z.val‖ ^ 2 from by
        unfold shellSqFn; exact ite_eq_left hc]
      rw [show sqBandFn (d := d) r z = ‖z.val‖ ^ 2 from by
        unfold sqBandFn; exact ite_eq_left hle]
    · have hc : ¬ (1 / ((N : ℝ) + 1) < ‖z.val‖ ∧ ‖z.val‖ ≤ r) := fun h ↦ hle h.2
      rw [show shellSqFn (d := d) N r z = 0 from by
        unfold shellSqFn; exact ite_eq_right hc]
      rw [show sqBandFn (d := d) r z = 0 from by
        unfold sqBandFn; exact ite_eq_right hle]

private lemma ofReal_sqBandFn_eq (r : ℝ) (z : JumpVector 𝐄) :
    ENNReal.ofReal (sqBandFn (d := d) r z) =
      if ‖z.val‖ ≤ r then ‖z.val‖ₑ ^ 2 else 0 := by
  unfold sqBandFn
  split_ifs with h
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  · simp

private lemma shellSqFn_nonneg (n : ℕ) (r : ℝ) (z : JumpVector 𝐄) :
    0 ≤ shellSqFn (d := d) n r z := by
  unfold shellSqFn
  split_ifs <;> positivity

private lemma energy_eq_iSup_shell
    {μ : Measure 𝐉} (hμ0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0)
    (hμfin : μ.IsBoundedlyFinite) {r : ℝ} (t : ℝ≥0) :
    EnergyStops.energy μ r (t : WithTop ℝ≥0) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)),
        shellSqFn (d := d) n r p.2 ∂μ) := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  let A : Set 𝐉 := {p : 𝐉 | p.1 ≤ t ∧ ‖p.2.val‖ ≤ r}
  let B : Set 𝐉 := s ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r}
  have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hBmeas : MeasurableSet B := hs.inter (measurable_jump_norm_Iic_le r)
  have hnull0 : μ {p : 𝐉 | p.1 = 0} = 0 := by
    refine measure_mono_null (fun p hp => ?_) hμ0
    have hp' : p.1 = 0 := hp
    exact ⟨by simpa using hp', trivial⟩
  have hAB : A =ᵐ[μ] B := by
    refine EventuallyLE.antisymm ?_ ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull0] with p hp hA
      have hp' : p.1 ≠ 0 := fun h0 => hp (by simp [h0])
      have hpos : 0 < p.1 := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ p.1) (Ne.symm hp')
      exact ⟨⟨⟨hpos, hA.1⟩, trivial⟩, hA.2⟩
    · filter_upwards with p hp
      exact ⟨hp.1.1.2, hp.2⟩
  have hE : EnergyStops.energy μ r (t : WithTop ℝ≥0) =
      ∫⁻ p in B, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ := by
    rw [EnergyStops.energy]
    have hset : {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ ‖p.2.val‖ ≤ r} = A := by
      ext p
      simp only [Set.mem_ofPred_eq, A, WithTop.coe_le_coe]
    rw [hset]
    rw [setLIntegral_congr (f := fun p : 𝐉 => ‖p.2.val‖ₑ ^ 2) hAB]
    refine setLIntegral_congr_fun hBmeas ?_
    intro p hp
    have hp2 : ‖p.2.val‖ ≤ r := hp.2
    simp [ofReal_sqBandFn_eq r p.2, hp2]
  rw [hE]
  have hBint : ∫⁻ p in B, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ =
      ∫⁻ p in s, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ := by
    rw [← lintegral_indicator hBmeas, ← lintegral_indicator hs]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s
    · by_cases h2 : ‖p.2.val‖ ≤ r
      · have hpB : p ∈ B := ⟨hp, h2⟩
        simp [Set.indicator, hp, hpB]
      · have hpB : p ∉ B := fun h => h2 h.2
        simp [Set.indicator, sqBandFn, hp, hpB, h2]
    · have hpB : p ∉ B := fun h => hp h.1
      simp [Set.indicator, hp, hpB]
  rw [hBint]
  have hf_n_meas (n : ℕ) : Measurable (fun p : 𝐉 => ENNReal.ofReal (shellSqFn (d := d) n r p.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_shellSqFn n r).comp measurable_snd)
  have hmono : Monotone (fun (n : ℕ) (p : 𝐉) => ENNReal.ofReal (shellSqFn (d := d) n r p.2)) :=
    fun n m hnm p => ENNReal.ofReal_le_ofReal (monotone_shellSqFn r p.2 hnm)
  have hlin : ∫⁻ p in s, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ =
      ⨆ n : ℕ, ∫⁻ p in s, ENNReal.ofReal (shellSqFn (d := d) n r p.2) ∂μ := by
    have h1 : ∫⁻ p in s, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ =
        ∫⁻ p in s, ⨆ n : ℕ, ENNReal.ofReal (shellSqFn (d := d) n r p.2) ∂μ := by
      refine lintegral_congr fun p => ?_
      exact (iSup_ofReal_shellSqFn r p.2).symm
    rw [h1]
    exact lintegral_iSup (μ := μ.restrict s) (fun n => hf_n_meas n) hmono
  rw [hlin]
  refine iSup_congr fun n => ?_
  have hint : IntegrableOn (fun p : 𝐉 => shellSqFn (d := d) n r p.2) s μ := by
    have h1 : IntegrableOn (fun p : 𝐉 => shellSqFn (d := d) n r p.2)
        (Set.Ioc 0 t ×ˢ Function.support (shellSqFn (d := d) n r)) μ :=
      Measure.integrableOn_of_bounded (M := max 1 (r ^ 2))
        (hμfin.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 t).prod
          (isBounded_support_shellSqFn n r))).ne
        (((measurable_shellSqFn n r).comp measurable_snd).aestronglyMeasurable)
        (.of_forall fun p => abs_shellSqFn_le n r p.2)
    refine h1.of_forall_sdiff_eq_zero hs fun p hp => ?_
    by_contra h0
    exact hp.2 ⟨hp.1.1, h0⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun p => shellSqFn_nonneg n r p.2)).symm

/-- The square energy of a random jump measure, as a real process. -/
private noncomputable def sqEnergy (r : ℝ) (μ : Ω → Measure 𝐉) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (EnergyStops.energy (μ ω) r (t : WithTop ℝ≥0)).toReal

private lemma adapted_sqEnergy_of_isCompensatorMeasure
    (hf : 𝓕.IsCompleteFor P) {ξ ν : Ω → Measure 𝐉} (hc : IsCompensatorMeasure 𝓕 P ξ ν) {r : ℝ} :
    Adapted 𝓕 (sqEnergy (d := d) r ξ) := by
  have hband : ∀ n : ℕ, Adapted 𝓕
      (markedIntegral (fun _ _ z ↦ shellSqFn (d := d) n r z) ξ) := by
    intro n
    obtain ⟨had, -, -, -, -⟩ :=
      ShellSums.band (d := d) (ξ := ξ) (ν := ν) hf hc (measurable_shellSqFn n r)
        (isBounded_support_shellSqFn n r) (abs_shellSqFn_le n r)
    exact had
  intro t
  have hmeasE : Measurable[𝓕 t] fun ω => EnergyStops.energy (ξ ω) r (t : WithTop ℝ≥0) := by
    have hEq : (fun ω => EnergyStops.energy (ξ ω) r (t : WithTop ℝ≥0)) =
        fun ω => ⨆ n : ℕ,
          ENNReal.ofReal (markedIntegral (fun _ _ z ↦ shellSqFn (d := d) n r z) ξ t ω) := by
      funext ω
      have h := energy_eq_iSup_shell (d := d) (μ := ξ ω) (hc.source.measure_zero ω)
        (hc.source.isBoundedlyFinite ω) (r := r) t
      simpa only [markedIntegral] using h
    rw [hEq]
    exact Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (hband n t)
  exact ENNReal.measurable_toReal.comp hmeasE

private lemma measurable_energy_set (r : ℝ) (a : WithTop ℝ≥0) :
    MeasurableSet {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ a ∧ ‖p.2.val‖ ≤ r} :=
  ((WithTop.measurable_coe.comp measurable_fst) measurableSet_Iic).inter
    (measurable_jump_norm_Iic_le r)

private lemma measurable_energy_diff_set (s t : ℝ≥0) (τ : WithTop ℝ≥0) :
    MeasurableSet {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ} :=
  (measurable_fst measurableSet_Ioi).inter
    ((measurable_fst measurableSet_Iic).inter
      ((WithTop.measurable_coe.comp measurable_fst) measurableSet_Iic))

private lemma energy_min_sub_eq_lintegral
    {μ : Measure 𝐉} {r : ℝ} {s t : ℝ≥0} (hst : s ≤ t) {τ : WithTop ℝ≥0}
    (hfin : EnergyStops.energy μ r (min t τ) < ∞) :
    EnergyStops.energy μ r (min t τ) - EnergyStops.energy μ r (min s τ) =
      ∫⁻ p in {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ},
        ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ := by
  let A : WithTop ℝ≥0 → Set 𝐉 := fun a =>
    {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ a ∧ ‖p.2.val‖ ≤ r}
  have hAmeas (a : WithTop ℝ≥0) : MeasurableSet (A a) := measurable_energy_set r a
  have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
  have hsub : A (min s τ) ⊆ A (min t τ) := fun p hp =>
    ⟨le_trans hp.1 (min_le_min_right τ hst'), hp.2⟩
  have hfin_s : EnergyStops.energy μ r (min s τ) < ∞ :=
    lt_of_le_of_lt (EnergyStops.energy_mono_time (min_le_min_right τ hst')) hfin
  have hsplit := lintegral_inter_add_sdiff (μ := μ) (fun p : 𝐉 ↦ ‖p.2.val‖ₑ ^ 2)
    (A (min t τ)) (hAmeas (min s τ))
  have hEq : EnergyStops.energy μ r (min t τ) =
      EnergyStops.energy μ r (min s τ) +
        ∫⁻ p in A (min t τ) \ A (min s τ), ‖p.2.val‖ₑ ^ 2 ∂μ := by
    change ∫⁻ p in A (min t τ), ‖p.2.val‖ₑ ^ 2 ∂μ = _
    rw [← hsplit, Set.inter_eq_right.2 hsub]
    rfl
  rw [hEq, ENNReal.add_sub_cancel_left hfin_s.ne]
  -- identify the difference set
  have hset : A (min t τ) \ A (min s τ) =
      {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ ‖p.2.val‖ ≤ r} := by
    ext p
    constructor
    · intro hp
      have hpA : p ∈ A (min t τ) := hp.1
      have hpnot : p ∉ A (min s τ) := hp.2
      have hpA' : (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ (p.1 : WithTop ℝ≥0) ≤ τ := by
        simpa only [A, Set.mem_ofPred_eq, le_min_iff] using hpA.1
      have hpt : p.1 ≤ t := WithTop.coe_le_coe.1 hpA'.1
      have hnotA : ¬ ((p.1 : WithTop ℝ≥0) ≤ min (s : WithTop ℝ≥0) τ) :=
        fun h => hpnot ⟨h, hpA.2⟩
      have hsp : s < p.1 := by
        by_contra hle
        exact hnotA (le_min (WithTop.coe_le_coe.2 (le_of_not_gt hle)) hpA'.2)
      exact ⟨hsp, hpt, hpA'.2, hpA.2⟩
    · rintro ⟨hsp, hpt, hpτ, hpr⟩
      refine ⟨⟨le_min (WithTop.coe_le_coe.2 hpt) hpτ, hpr⟩, ?_⟩
      intro hmem
      have hle_s : (p.1 : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := (le_min_iff.1 hmem.1).1
      exact not_lt_of_ge (WithTop.coe_le_coe.1 hle_s) hsp
  rw [hset]
  -- turn ‖p.2‖ₑ² into ofReal (sqBandFn r p.2)
  let C : Set 𝐉 := {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ}
  have hCmeas : MeasurableSet C := measurable_energy_diff_set s t τ
  have hnr_meas : MeasurableSet {p : 𝐉 | ‖p.2.val‖ ≤ r} := measurable_jump_norm_Iic_le r
  have hset2 : {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ ‖p.2.val‖ ≤ r} =
      C ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r} := by
    ext p
    simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hset2]
  have hEq2 : ∫⁻ p in C, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ =
      ∫⁻ p in C ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r}, ‖p.2.val‖ₑ ^ 2 ∂μ := by
    have h1 : ∫⁻ p in C, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂μ =
        ∫⁻ p in C, (if ‖p.2.val‖ ≤ r then ‖p.2.val‖ₑ ^ 2 else 0) ∂μ := by
      refine lintegral_congr fun p => ?_
      exact ofReal_sqBandFn_eq r p.2
    rw [h1, ← lintegral_indicator hCmeas, ← lintegral_indicator (hCmeas.inter hnr_meas)]
    refine lintegral_congr fun p => ?_
    by_cases hpC : p ∈ C
    · by_cases h2 : ‖p.2.val‖ ≤ r
      · have hpI : p ∈ C ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r} := ⟨hpC, h2⟩
        simp [Set.indicator, hpC, hpI, h2]
      · have hpI : p ∉ C ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r} := fun h => h2 h.2
        simp [Set.indicator, hpC, hpI, h2]
    · have hpI : p ∉ C ∩ {p : 𝐉 | ‖p.2.val‖ ≤ r} := fun h => hpC h.1
      simp [Set.indicator, hpC, hpI]
  exact hEq2.symm

open Classical in
private noncomputable def testWeight (r : ℝ) (s t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (B : Set Ω)
    (u : ℝ≥0) (ω : Ω) (x : JumpVector 𝐄) : ℝ≥0∞ :=
  if ω ∈ B ∧ s < u ∧ u ≤ t ∧ (u : WithTop ℝ≥0) ≤ τ ω then ENNReal.ofReal (sqBandFn (d := d) r x) else 0

omit [𝓕.IsRightContinuous] in
private lemma isPredictableOnMarks_testWeight
    {s t : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {B : Set Ω} (hB : MeasurableSet[𝓕 s] B) {r : ℝ} :
    IsPredictableOnMarks 𝓕 (testWeight (d := d) r s t τ B) := by
  classical
  let C1 : Set (ℝ≥0 × Ω) := Set.Ioi s ×ˢ B
  have hC1 : MeasurableSet[𝓕.predictable] C1 :=
    measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := s) hB
  let C2 : Set (ℝ≥0 × Ω) := {p : ℝ≥0 × Ω | p.1 ≤ t}
  have hC2 : MeasurableSet[𝓕.predictable] C2 := by
    have h := (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := t)
      (s := (Set.univ : Set Ω)) MeasurableSet.univ).compl
    convert h using 1
    ext p
    simp [C2, Set.mem_Ioi]
  let C3 : Set (ℝ≥0 × Ω) := {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2}
  have hC3 : MeasurableSet[𝓕.predictable] C3 := by
    have h := EnergyStops.measurable_predictable_stoppingTime_le_indicator (𝓕 := 𝓕) hτ
    have hpre : C3 = (fun p : ℝ≥0 × Ω =>
        if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ≥0∞) else 0) ⁻¹' {1} := by
      ext p
      simp only [C3, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [hpre]
    exact h (measurableSet_singleton 1)
  have hcond : MeasurableSet[𝓕.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × JumpVector 𝐄 | p.1 ∈ C1 ∧ p.1 ∈ C2 ∧ p.1 ∈ C3} :=
    (hC1.preimage measurable_fst).inter
      ((hC2.preimage measurable_fst).inter (hC3.preimage measurable_fst))
  have hW : Measurable fun x : JumpVector 𝐄 => ENNReal.ofReal (sqBandFn (d := d) r x) :=
    ENNReal.measurable_ofReal.comp (measurable_sqBandFn r)
  have hmeas : Measurable[𝓕.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
        if p.1 ∈ C1 ∧ p.1 ∈ C2 ∧ p.1 ∈ C3 then ENNReal.ofReal (sqBandFn (d := d) r p.2) else 0 :=
    Measurable.ite hcond (hW.comp measurable_snd) measurable_const
  change Measurable[𝓕.predictable.prod inferInstance]
    (fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 =>
      if p.1.2 ∈ B ∧ s < p.1.1 ∧ p.1.1 ≤ t ∧ (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2
      then ENNReal.ofReal (sqBandFn (d := d) r p.2) else 0)
  convert hmeas using 1
  funext p
  have hiff : (p.1 ∈ C1 ∧ p.1 ∈ C2 ∧ p.1 ∈ C3) ↔
      (p.1.2 ∈ B ∧ s < p.1.1 ∧ p.1.1 ≤ t ∧ (p.1.1 : WithTop ℝ≥0) ≤ τ p.1.2) := by
    simp only [C1, C2, C3, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq]
    tauto
  by_cases hc : p.1 ∈ C1 ∧ p.1 ∈ C2 ∧ p.1 ∈ C3
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h))]

private lemma stopped_sqEnergy_eq (r : ℝ) (μ : Ω → Measure 𝐉) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (sqEnergy (d := d) r μ) τ t ω =
      (EnergyStops.energy (μ ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal := by
  simp only [stoppedProcess, sqEnergy]
  rw [coe_untopA_min t (τ ω)]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma lintegral_stopped_sqEnergy_sub_eq_marked
    {ξ : Ω → Measure 𝐉} {r : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hEfin : ∀ᵐ ω ∂P, EnergyStops.energy (ξ ω) r (τ ω) < ∞)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} :
    ∫⁻ ω, B.indicator (fun ω => ENNReal.ofReal
      (stoppedProcess (sqEnergy (d := d) r ξ) τ t ω -
        stoppedProcess (sqEnergy (d := d) r ξ) τ s ω)) ω ∂P =
    ∫⁻ ω, markedLIntegral (testWeight (d := d) r s t τ B) ξ ω ∂P := by
  have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
  have hpoint : ∀ᵐ ω ∂P, B.indicator (fun ω => ENNReal.ofReal
      (stoppedProcess (sqEnergy (d := d) r ξ) τ t ω -
        stoppedProcess (sqEnergy (d := d) r ξ) τ s ω)) ω =
      markedLIntegral (testWeight (d := d) r s t τ B) ξ ω := by
    filter_upwards [hEfin] with ω hωfin
    have hfin_t : EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) < ∞ :=
      lt_of_le_of_lt (EnergyStops.energy_mono_time (min_le_right _ _)) hωfin
    have hle : EnergyStops.energy (ξ ω) r (min (s : WithTop ℝ≥0) (τ ω)) ≤
        EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) :=
      EnergyStops.energy_mono_time (min_le_min_right (τ ω) hst')
    by_cases hBω : ω ∈ B
    · rw [Set.indicator_of_mem hBω]
      have hHsub : stoppedProcess (sqEnergy (d := d) r ξ) τ t ω -
          stoppedProcess (sqEnergy (d := d) r ξ) τ s ω =
          (EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) -
            EnergyStops.energy (ξ ω) r (min (s : WithTop ℝ≥0) (τ ω))).toReal := by
        rw [stopped_sqEnergy_eq, stopped_sqEnergy_eq,
          ENNReal.toReal_sub_of_le hle hfin_t.ne]
      rw [hHsub, ENNReal.ofReal_toReal]
      · rw [energy_min_sub_eq_lintegral hst hfin_t]
        rw [markedLIntegral]
        let C : Set 𝐉 := {p : 𝐉 | s < p.1 ∧ p.1 ≤ t ∧ (p.1 : WithTop ℝ≥0) ≤ τ ω}
        have hCmeas : MeasurableSet C := measurable_energy_diff_set s t (τ ω)
        rw [← lintegral_indicator hCmeas]
        refine lintegral_congr fun p => ?_
        simp only [testWeight, hBω, true_and, Set.indicator_apply, C, Set.mem_ofPred_eq]
      · exact ne_of_lt (lt_of_le_of_lt tsub_le_self hfin_t)
    · rw [Set.indicator_of_notMem hBω]
      simp [markedLIntegral, testWeight, hBω]
  rw [lintegral_congr_ae hpoint]

private lemma lintegral_stopped_sqEnergy_sub_eq_compensator
    (hf : 𝓕.IsCompleteFor P) {ξ ν : Ω → Measure 𝐉} (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {r : ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hEfin : ∀ᵐ ω ∂P, EnergyStops.energy (ξ ω) r (τ ω) < ∞)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[𝓕 s] B) :
    ∫⁻ ω, B.indicator (fun ω => ENNReal.ofReal
      (stoppedProcess (sqEnergy (d := d) r ξ) τ t ω -
        stoppedProcess (sqEnergy (d := d) r ξ) τ s ω)) ω ∂P =
    ∫⁻ ω, markedLIntegral (testWeight (d := d) r s t τ B) ν ω ∂P := by
  rw [lintegral_stopped_sqEnergy_sub_eq_marked hEfin hst]
  exact Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hf hc
    (isPredictableOnMarks_testWeight (d := d) hτ hB)

private lemma measurable_stopped_energy
    (hf : 𝓕.IsCompleteFor P) {ξ ν : Ω → Measure 𝐉} (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {r : ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) := by
  have hEq : (fun ω => EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω))) =
      fun ω => ⨆ k : ℕ,
        ENNReal.ofReal (stoppedProcess (markInt (shellSqFn (d := d) k r) ξ) τ t ω) := by
    funext ω
    have h := energy_eq_iSup_shell (d := d) (μ := ξ ω) (hc.source.measure_zero ω)
      (hc.source.isBoundedlyFinite ω) (r := r) (t := (min (t : WithTop ℝ≥0) (τ ω)).untopA)
    rw [coe_untopA_min t (τ ω)] at h
    rw [h]
    refine iSup_congr fun k => ?_
    rfl
  rw [hEq]
  refine Measurable.iSup fun k => ENNReal.measurable_ofReal.comp ?_
  obtain ⟨-, -, -, hstopped, -⟩ :=
    ShellSums.band (d := d) (ξ := ξ) (ν := ν) hf hc (measurable_shellSqFn k r)
      (isBounded_support_shellSqFn k r) (abs_shellSqFn_le k r)
  exact (hstopped τ hτ).1 t

private lemma integrable_stopped_sqEnergy
    (hf : 𝓕.IsCompleteFor P) {ξ ν : Ω → Measure 𝐉} (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {r : ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hEint : ∫⁻ ω, EnergyStops.energy (ξ ω) r (τ ω) ∂P < ∞) (t : ℝ≥0) :
    Integrable (stoppedProcess (sqEnergy (d := d) r ξ) τ t) P := by
  have hmeas : Measurable[𝓕 t] fun ω => EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) :=
    measurable_stopped_energy hf hc hτ t
  have hsm : StronglyMeasurable[𝓕 t] (fun ω =>
      (EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal) :=
    ENNReal.measurable_toReal.comp hmeas |>.stronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [show stoppedProcess (sqEnergy (d := d) r ξ) τ t =
        fun ω => (EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal from by
      funext ω; exact stopped_sqEnergy_eq r ξ τ t ω]
    exact (hsm.mono (𝓕.le t)).aestronglyMeasurable
  · rw [HasFiniteIntegral]
    have hle : ∫⁻ ω, ‖stoppedProcess (sqEnergy (d := d) r ξ) τ t ω‖ₑ ∂P ≤
        ∫⁻ ω, EnergyStops.energy (ξ ω) r (τ ω) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [stopped_sqEnergy_eq]
      have hnn : 0 ≤ (EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal :=
        ENNReal.toReal_nonneg
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (ENNReal.ofReal_toReal_le).trans (EnergyStops.energy_mono_time (min_le_right _ _))
    exact lt_of_le_of_lt hle hEint

omit [IsProbabilityMeasure P] in
private lemma ae_stopped_sqEnergy_mono
    {ξ : Ω → Measure 𝐉} {r : ℝ} {τ : Ω → WithTop ℝ≥0}
    (hEfin : ∀ᵐ ω ∂P, EnergyStops.energy (ξ ω) r (τ ω) < ∞)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, stoppedProcess (sqEnergy (d := d) r ξ) τ s ω ≤
      stoppedProcess (sqEnergy (d := d) r ξ) τ t ω := by
  filter_upwards [hEfin] with ω hfin
  have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
  have hfin_t : EnergyStops.energy (ξ ω) r (min (t : WithTop ℝ≥0) (τ ω)) < ∞ :=
    lt_of_le_of_lt (EnergyStops.energy_mono_time (min_le_right _ _)) hfin
  rw [stopped_sqEnergy_eq, stopped_sqEnergy_eq]
  exact ENNReal.toReal_mono hfin_t.ne
    (EnergyStops.energy_mono_time (min_le_min_right (τ ω) hst'))

private lemma martingale_stopped_sqEnergy_sub
    (hf : 𝓕.IsCompleteFor P) {ξX ξY ν : Ω → Measure 𝐉}
    (hcX : IsCompensatorMeasure 𝓕 P ξX ν) (hcY : IsCompensatorMeasure 𝓕 P ξY ν)
    {r : ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hEfinX : ∀ᵐ ω ∂P, EnergyStops.energy (ξX ω) r (τ ω) < ∞)
    (hEfinY : ∀ᵐ ω ∂P, EnergyStops.energy (ξY ω) r (τ ω) < ∞)
    (hEintX : ∫⁻ ω, EnergyStops.energy (ξX ω) r (τ ω) ∂P < ∞)
    (hEintY : ∫⁻ ω, EnergyStops.energy (ξY ω) r (τ ω) ∂P < ∞) :
    Martingale (fun t ω => stoppedProcess (sqEnergy (d := d) r ξX) τ t ω -
      stoppedProcess (sqEnergy (d := d) r ξY) τ t ω) 𝓕 P := by
  let HX : ℝ≥0 → Ω → ℝ := stoppedProcess (sqEnergy (d := d) r ξX) τ
  let HY : ℝ≥0 → Ω → ℝ := stoppedProcess (sqEnergy (d := d) r ξY) τ
  have hHX_int (t : ℝ≥0) : Integrable (HX t) P :=
    integrable_stopped_sqEnergy hf hcX hτ hEintX t
  have hHY_int (t : ℝ≥0) : Integrable (HY t) P :=
    integrable_stopped_sqEnergy hf hcY hτ hEintY t
  have hsmX (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (HX t) := by
    rw [show HX t = fun ω =>
        (EnergyStops.energy (ξX ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal from
      funext fun ω => stopped_sqEnergy_eq r ξX τ t ω]
    exact (ENNReal.measurable_toReal.comp
      (measurable_stopped_energy (r := r) hf hcX hτ t)).stronglyMeasurable
  have hsmY (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (HY t) := by
    rw [show HY t = fun ω =>
        (EnergyStops.energy (ξY ω) r (min (t : WithTop ℝ≥0) (τ ω))).toReal from
      funext fun ω => stopped_sqEnergy_eq r ξY τ t ω]
    exact (ENNReal.measurable_toReal.comp
      (measurable_stopped_energy (r := r) hf hcY hτ t)).stronglyMeasurable
  refine ⟨fun t => (hsmX t).sub (hsmY t), fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) ((hHX_int t).sub (hHY_int t)) ?_ ?_ ?_).symm
  · intro B _ _
    exact ((hHX_int s).sub (hHY_int s)).integrableOn
  · intro B hB _
    have hBm : MeasurableSet B := 𝓕.le s B hB
    -- compare the increments of X and Y
    have hIncX : ∫ ω in B, (HX t ω - HX s ω) ∂P = ∫ ω in B, (HY t ω - HY s ω) ∂P := by
      have hIntX : IntegrableOn (fun ω => HX t ω - HX s ω) B P :=
        ((hHX_int t).sub (hHX_int s)).integrableOn
      have hIntY : IntegrableOn (fun ω => HY t ω - HY s ω) B P :=
        ((hHY_int t).sub (hHY_int s)).integrableOn
      have hmonoX : 0 ≤ᵐ[P.restrict B] (fun ω => HX t ω - HX s ω) :=
        ae_restrict_of_ae (Eventually.mono (ae_stopped_sqEnergy_mono hEfinX hst)
          (fun ω hω => sub_nonneg.2 hω))
      have hmonoY : 0 ≤ᵐ[P.restrict B] (fun ω => HY t ω - HY s ω) :=
        ae_restrict_of_ae (Eventually.mono (ae_stopped_sqEnergy_mono hEfinY hst)
          (fun ω hω => sub_nonneg.2 hω))
      have hofX : ENNReal.ofReal (∫ ω in B, (HX t ω - HX s ω) ∂P) =
          ∫⁻ ω, markedLIntegral (testWeight (d := d) r s t τ B) ν ω ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal hIntX hmonoX]
        rw [← lintegral_indicator hBm]
        exact lintegral_stopped_sqEnergy_sub_eq_compensator hf hcX hτ hEfinX hst hB
      have hofY : ENNReal.ofReal (∫ ω in B, (HY t ω - HY s ω) ∂P) =
          ∫⁻ ω, markedLIntegral (testWeight (d := d) r s t τ B) ν ω ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal hIntY hmonoY]
        rw [← lintegral_indicator hBm]
        exact lintegral_stopped_sqEnergy_sub_eq_compensator hf hcY hτ hEfinY hst hB
      have hnnX : 0 ≤ ∫ ω in B, (HX t ω - HX s ω) ∂P := integral_nonneg_of_ae hmonoX
      have hnnY : 0 ≤ ∫ ω in B, (HY t ω - HY s ω) ∂P := integral_nonneg_of_ae hmonoY
      exact (ENNReal.ofReal_eq_ofReal_iff hnnX hnnY).1 (hofX.trans hofY.symm)
    have hX_sub : ∫ ω in B, (HX t ω - HX s ω) ∂P =
        ∫ ω in B, HX t ω ∂P - ∫ ω in B, HX s ω ∂P :=
      integral_sub (hHX_int t).integrableOn (hHX_int s).integrableOn
    have hY_sub : ∫ ω in B, (HY t ω - HY s ω) ∂P =
        ∫ ω in B, HY t ω ∂P - ∫ ω in B, HY s ω ∂P :=
      integral_sub (hHY_int t).integrableOn (hHY_int s).integrableOn
    have hdiffEq : ∫ ω in B, HX t ω ∂P - ∫ ω in B, HX s ω ∂P =
        ∫ ω in B, HY t ω ∂P - ∫ ω in B, HY s ω ∂P := by
      rw [← hX_sub, ← hY_sub]
      exact hIncX
    have hH_sub_t : ∫ ω in B, (HX t ω - HY t ω) ∂P =
        ∫ ω in B, HX t ω ∂P - ∫ ω in B, HY t ω ∂P :=
      integral_sub (hHX_int t).integrableOn (hHY_int t).integrableOn
    have hH_sub_s : ∫ ω in B, (HX s ω - HY s ω) ∂P =
        ∫ ω in B, HX s ω ∂P - ∫ ω in B, HY s ω ∂P :=
      integral_sub (hHX_int s).integrableOn (hHY_int s).integrableOn
    have hgoal : ∫ ω in B, (HX t ω - HY t ω) ∂P =
        ∫ ω in B, (HX s ω - HY s ω) ∂P := by
      rw [hH_sub_t, hH_sub_s]
      linarith
    exact hgoal.symm
  · exact (hsmX s).aestronglyMeasurable.sub (hsmY s).aestronglyMeasurable

/-! ### The upper band `1 < |x| ≤ r` -/

private noncomputable def upperBandFn (r : ℝ) (z : JumpVector 𝐄) : ℝ :=
  if 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r then ‖z.val‖ ^ 2 else 0

private lemma measurable_upperBandFn (r : ℝ) : Measurable (upperBandFn (d := d) r) := by
  have hnorm : Measurable fun z : JumpVector 𝐄 ↦ ‖z.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hset : MeasurableSet {z : JumpVector 𝐄 | 1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r} :=
    (hnorm measurableSet_Ioi).inter (hnorm measurableSet_Iic)
  exact Measurable.ite hset (hnorm.pow_const 2) measurable_const

private lemma isBounded_support_upperBandFn (r : ℝ) :
    Bornology.IsBounded (Function.support (upperBandFn (d := d) r)) := by
  refine (isBounded_setOf_lt_norm (E := 𝐄) one_pos).subset ?_
  intro z hz
  by_contra h
  apply hz
  unfold upperBandFn
  have hnot : ¬ (1 < ‖z.val‖ ∧ ‖z.val‖ ≤ r) := fun hc => h hc.1
  rw [ite_eq_right hnot]

private lemma abs_upperBandFn_le (r : ℝ) (z : JumpVector 𝐄) :
    |upperBandFn (d := d) r z| ≤ max 1 (r ^ 2) := by
  unfold upperBandFn
  split_ifs with h
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h.2 2).trans (le_max_right _ _)
  · simp only [abs_zero]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)

private lemma upperBandFn_nonneg (r : ℝ) (z : JumpVector 𝐄) :
    0 ≤ upperBandFn (d := d) r z := by
  unfold upperBandFn
  split_ifs <;> positivity

private lemma sqBandFn_eq_min_add_upperBandFn (r : ℝ) (z : JumpVector 𝐄) :
    sqBandFn (d := d) r z = sqBandFn (d := d) (min r 1) z + upperBandFn (d := d) r z := by
  unfold sqBandFn upperBandFn
  by_cases h1 : ‖z.val‖ ≤ min r 1
  · have hr : ‖z.val‖ ≤ r := h1.trans (min_le_left r 1)
    have h2 : ¬ 1 < ‖z.val‖ := fun h => not_lt_of_ge (h1.trans (min_le_right r 1)) h
    simp [h1, hr, h2]
  · by_cases hle1 : ‖z.val‖ ≤ 1
    · have hle_r : ¬ ‖z.val‖ ≤ r := by
        intro hle
        exact h1 (le_min hle hle1)
      simp [h1, hle_r]
    · have hgt1 : 1 < ‖z.val‖ := lt_of_not_ge hle1
      have hmin : ¬ ‖z.val‖ ≤ min r 1 := h1
      by_cases hr : ‖z.val‖ ≤ r
      · simp [hmin, hgt1, hr]
      · simp [hmin, hr]

private lemma markInt_zero (f : JumpVector 𝐄 → ℝ) (μ : Ω → Measure 𝐉) (ω : Ω) :
    markInt (d := d) f μ 0 ω = 0 := by
  simp [markInt, markedIntegral]

private lemma sqEnergy_zero_time (r : ℝ) {μ : Ω → Measure 𝐉} (hμ : IsMarkedRandomMeasure μ) (ω : Ω) :
    sqEnergy (d := d) r μ 0 ω = 0 := by
  simp only [sqEnergy, EnergyStops.energy_zero_time (hμ.measure_zero ω) r, ENNReal.toReal_zero]

private lemma isLocalMartingale_sqEnergy_sub_min
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hXlc : IsLocalCharacteristics 𝓕 P X ν C A)
    (hYlc : IsLocalCharacteristics 𝓕 P Y ν C A) {r : ℝ}
    {ξX ξY : Ω → Measure 𝐉}
    (hξXeq : ξX =ᵐ[P] jumpMeasure X) (hξXcomp : IsCompensatorMeasure 𝓕 P ξX ν)
    (hξYeq : ξY =ᵐ[P] jumpMeasure Y) (hξYcomp : IsCompensatorMeasure 𝓕 P ξY ν) :
    IsLocalMartingale 𝓕 P (fun t ω => sqEnergy (d := d) (min r 1) ξX t ω -
      sqEnergy (d := d) (min r 1) ξY t ω) := by
  have hXsm : Adapted 𝓕 (sqEnergy (d := d) (min r 1) ξX) :=
    adapted_sqEnergy_of_isCompensatorMeasure hf hξXcomp
  have hYsm : Adapted 𝓕 (sqEnergy (d := d) (min r 1) ξY) :=
    adapted_sqEnergy_of_isCompensatorMeasure hf hξYcomp
  obtain ⟨MX, hMX, -⟩ := hXlc.exists_isContinuousMartingalePart
  obtain ⟨MY, hMY, -⟩ := hYlc.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i => X t ω i := fun i => (hMX i).isSemimartingale
  have hYvec : IsVectorSemimartingale 𝓕 P fun t ω i => Y t ω i := fun i => (hMY i).isSemimartingale
  have hpointX := JumpWindows.point hXvec hξXcomp.source.measurable hξXeq
  have hpointY := JumpWindows.point hYvec hξYcomp.source.measurable hξYeq
  have hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, EnergyStops.energy (ν ω) 1 (t : WithTop ℝ≥0) < ∞ :=
    EnergyStops.finite hf hXlc
  obtain ⟨τX, hτX, hpropX⟩ := EnergyStops.stops hf hξXcomp hpointX hfin
  obtain ⟨τY, hτY, hpropY⟩ := EnergyStops.stops hf hξYcomp hpointY hfin
  have hfinX : ∀ n, ∫⁻ ω, EnergyStops.energy (ξX ω) 1 (τX n ω) ∂P < ∞ :=
    fun n => (hpropX n).1
  have hfinY : ∀ n, ∫⁻ ω, EnergyStops.energy (ξY ω) 1 (τY n ω) ∂P < ∞ :=
    fun n => (hpropY n).1
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
    min (min (τX n ω) (τY n ω)) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsLocalizingSequence 𝓕 τ P :=
    (hτX.min hτY).min (Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P)
  refine ⟨fun t => (hXsm t).stronglyMeasurable.sub (hYsm t).stronglyMeasurable, τ, hτ, ?_⟩
  intro n
  have hst : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  have hleX : ∀ ω, EnergyStops.energy (ξX ω) (min r 1) (τ n ω) ≤
      EnergyStops.energy (ξX ω) 1 (τX n ω) := by
    intro ω
    have htime : τ n ω ≤ τX n ω := (min_le_left _ _).trans (min_le_left _ _)
    exact (EnergyStops.energy_mono_radius (min_le_right r 1) (τ n ω)).trans
      (EnergyStops.energy_mono_time htime)
  have hleY : ∀ ω, EnergyStops.energy (ξY ω) (min r 1) (τ n ω) ≤
      EnergyStops.energy (ξY ω) 1 (τY n ω) := by
    intro ω
    have htime : τ n ω ≤ τY n ω := (min_le_left _ _).trans (min_le_right _ _)
    exact (EnergyStops.energy_mono_radius (min_le_right r 1) (τ n ω)).trans
      (EnergyStops.energy_mono_time htime)
  have hEintX : ∫⁻ ω, EnergyStops.energy (ξX ω) (min r 1) (τ n ω) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono hleX) (hfinX n)
  have hEintY : ∫⁻ ω, EnergyStops.energy (ξY ω) (min r 1) (τ n ω) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono hleY) (hfinY n)
  have hEmeasX : Measurable fun ω => EnergyStops.energy (ξX ω) (min r 1) (τ n ω) :=
    EnergyStops.measurable_energy_stoppingTime hξXcomp.source hst.measurable' (min r 1)
  have hEmeasY : Measurable fun ω => EnergyStops.energy (ξY ω) (min r 1) (τ n ω) :=
    EnergyStops.measurable_energy_stoppingTime hξYcomp.source hst.measurable' (min r 1)
  have hEfinX : ∀ᵐ ω ∂P, EnergyStops.energy (ξX ω) (min r 1) (τ n ω) < ∞ :=
    ae_lt_top hEmeasX hEintX.ne
  have hEfinY : ∀ᵐ ω ∂P, EnergyStops.energy (ξY ω) (min r 1) (τ n ω) < ∞ :=
    ae_lt_top hEmeasY hEintY.ne
  have hmart := martingale_stopped_sqEnergy_sub hf hξXcomp hξYcomp hst hEfinX hEfinY hEintX hEintY
  refine Martingale.congr_ae hf hmart (fun t => ?_)
  filter_upwards with ω
  have hS0 : sqEnergy (d := d) (min r 1) ξX 0 ω - sqEnergy (d := d) (min r 1) ξY 0 ω = 0 := by
    rw [sqEnergy_zero_time (min r 1) hξXcomp.source ω, sqEnergy_zero_time (min r 1) hξYcomp.source ω]
    simp
  rw [hS0, sub_zero]
  rfl

private lemma energy_eq_setLIntegral_sqBandFn
    {μ : Measure 𝐉} (hμ0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0)
    (a : ℝ) (t : ℝ≥0) :
    EnergyStops.energy μ a (t : WithTop ℝ≥0) =
      ∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)),
        ENNReal.ofReal (sqBandFn (d := d) a p.2) ∂μ := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hnull0 : μ {p : 𝐉 | p.1 = 0} = 0 := by
    refine measure_mono_null (fun p hp => ?_) hμ0
    have hp' : p.1 = 0 := hp
    exact ⟨by simpa using hp', trivial⟩
  rw [EnergyStops.energy]
  let A : Set 𝐉 := {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ ‖p.2.val‖ ≤ a}
  let B : Set 𝐉 := s ∩ {p : 𝐉 | ‖p.2.val‖ ≤ a}
  have hAB : A =ᵐ[μ] B := by
    refine EventuallyLE.antisymm ?_ ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull0] with p hp hA
      have hp' : p.1 ≠ 0 := fun h0 => hp (by simp [h0])
      have hpos : 0 < p.1 := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ p.1) (Ne.symm hp')
      have ht : p.1 ≤ t := WithTop.coe_le_coe.1 hA.1
      exact ⟨⟨⟨hpos, ht⟩, trivial⟩, hA.2⟩
    · filter_upwards with p hp
      exact ⟨WithTop.coe_le_coe.2 hp.1.1.2, hp.2⟩
  change ∫⁻ p in A, ‖p.2.val‖ₑ ^ 2 ∂μ = _
  rw [setLIntegral_congr (f := fun p : 𝐉 => ‖p.2.val‖ₑ ^ 2) hAB]
  have hB_eq : ∫⁻ p in B, ‖p.2.val‖ₑ ^ 2 ∂μ =
      ∫⁻ p in B, ENNReal.ofReal (sqBandFn (d := d) a p.2) ∂μ := by
    refine setLIntegral_congr_fun (hs.inter (measurable_jump_norm_Iic_le a)) ?_
    intro p hp
    have hpa : ‖p.2.val‖ ≤ a := hp.2
    change ‖p.2.val‖ₑ ^ 2 = ENNReal.ofReal (sqBandFn (d := d) a p.2)
    rw [ofReal_sqBandFn_eq]
    simp [hpa]
  rw [hB_eq]
  rw [← lintegral_indicator (hs.inter (measurable_jump_norm_Iic_le a)),
    ← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ s
  · by_cases hpa : ‖p.2.val‖ ≤ a
    · have hpB : p ∈ B := ⟨hp, hpa⟩
      rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hp]
    · have hpB : p ∉ B := fun h => hpa h.2
      rw [Set.indicator_of_notMem hpB, Set.indicator_of_mem hp]
      have hzero : ENNReal.ofReal (sqBandFn (d := d) a p.2) = 0 := by
        rw [ofReal_sqBandFn_eq]
        simp [hpa]
      rw [hzero]
  · have hpB : p ∉ B := fun h => hp h.1
    rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hp]

private lemma energy_eq_min_add_lintegral_upper
    {μ : Measure 𝐉} (hμ0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0)
    (r : ℝ) (t : ℝ≥0) :
    EnergyStops.energy μ r (t : WithTop ℝ≥0) =
      EnergyStops.energy μ (min r 1) (t : WithTop ℝ≥0) +
        ∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)),
          ENNReal.ofReal (upperBandFn (d := d) r p.2) ∂μ := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  have hdecomp : (fun p : 𝐉 => ENNReal.ofReal (sqBandFn (d := d) r p.2)) =
      fun p : 𝐉 => ENNReal.ofReal (sqBandFn (d := d) (min r 1) p.2) +
        ENNReal.ofReal (upperBandFn (d := d) r p.2) := by
    funext p
    rw [← ENNReal.ofReal_add (sqBandFn_nonneg (min r 1) p.2) (upperBandFn_nonneg r p.2)]
    exact congrArg ENNReal.ofReal (sqBandFn_eq_min_add_upperBandFn r p.2)
  rw [energy_eq_setLIntegral_sqBandFn hμ0 r t,
    energy_eq_setLIntegral_sqBandFn hμ0 (min r 1) t, hdecomp]
  exact lintegral_add_left (μ := μ.restrict s)
    (ENNReal.measurable_ofReal.comp ((measurable_sqBandFn (min r 1)).comp measurable_snd)) _

private lemma integrableOn_upperBandFn
    {μ : Measure 𝐉} (hμfin : μ.IsBoundedlyFinite) (r : ℝ) (t : ℝ≥0) :
    IntegrableOn (fun p : 𝐉 => upperBandFn (d := d) r p.2)
      (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))) μ := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have h1 : IntegrableOn (fun p : 𝐉 => upperBandFn (d := d) r p.2)
      (Set.Ioc 0 t ×ˢ Function.support (upperBandFn (d := d) r)) μ :=
    Measure.integrableOn_of_bounded (M := max 1 (r ^ 2))
      (hμfin.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 t).prod
        (isBounded_support_upperBandFn r))).ne
      (((measurable_upperBandFn r).comp measurable_snd).aestronglyMeasurable)
      (.of_forall fun p => abs_upperBandFn_le r p.2)
  refine h1.of_forall_sdiff_eq_zero hs fun p hp => ?_
  by_contra h0
  exact hp.2 ⟨hp.1.1, h0⟩

private lemma toReal_energy_eq_min_add_markInt
    {μ : Measure 𝐉} (hμ0 : μ ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0)
    (hμfin : μ.IsBoundedlyFinite) {r : ℝ} {t : ℝ≥0}
    (hfin : EnergyStops.energy μ (min r 1) (t : WithTop ℝ≥0) < ∞) :
    (EnergyStops.energy μ r (t : WithTop ℝ≥0)).toReal =
      (EnergyStops.energy μ (min r 1) (t : WithTop ℝ≥0)).toReal +
        ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄)),
          upperBandFn (d := d) r p.2 ∂μ := by
  let s : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  have hInt := integrableOn_upperBandFn hμfin r t
  have hofReal : ENNReal.ofReal (∫ p in s, upperBandFn (d := d) r p.2 ∂μ) =
      ∫⁻ p in s, ENNReal.ofReal (upperBandFn (d := d) r p.2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun p => upperBandFn_nonneg r p.2)
  have hfin_upper : ∫⁻ p in s, ENNReal.ofReal (upperBandFn (d := d) r p.2) ∂μ < ∞ := by
    rw [← hofReal]
    exact ENNReal.ofReal_lt_top
  have hmain : EnergyStops.energy μ r (t : WithTop ℝ≥0) =
      EnergyStops.energy μ (min r 1) (t : WithTop ℝ≥0) +
        ∫⁻ p in s, ENNReal.ofReal (upperBandFn (d := d) r p.2) ∂μ :=
    energy_eq_min_add_lintegral_upper hμ0 r t
  have hnn : 0 ≤ ∫ p in s, upperBandFn (d := d) r p.2 ∂μ :=
    integral_nonneg_of_ae (Eventually.of_forall fun p => upperBandFn_nonneg r p.2)
  rw [hmain, ENNReal.toReal_add hfin.ne hfin_upper.ne, ← hofReal, ENNReal.toReal_ofReal hnn]

set_option maxHeartbeats 400000 in
-- The energy decomposition and stopped-martingale assembly exceed the default heartbeat budget.
private lemma isLocalMartingale_sqEnergy_sub_of_compensator
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hXlc : IsLocalCharacteristics 𝓕 P X ν C A)
    (hYlc : IsLocalCharacteristics 𝓕 P Y ν C A) {r : ℝ}
    {ξX ξY : Ω → Measure 𝐉}
    (hξXeq : ξX =ᵐ[P] jumpMeasure X) (hξXcomp : IsCompensatorMeasure 𝓕 P ξX ν)
    (hξYeq : ξY =ᵐ[P] jumpMeasure Y) (hξYcomp : IsCompensatorMeasure 𝓕 P ξY ν) :
    IsLocalMartingale 𝓕 P (fun t ω => sqEnergy (d := d) r ξX t ω -
      sqEnergy (d := d) r ξY t ω) := by
  let r0 : ℝ := min r 1
  let S : ℝ≥0 → Ω → ℝ := fun t ω => sqEnergy (d := d) r0 ξX t ω - sqEnergy (d := d) r0 ξY t ω
  let U : ℝ≥0 → Ω → ℝ := fun t ω =>
    markInt (d := d) (upperBandFn r) (jumpMeasure X) t ω -
      markInt (d := d) (upperBandFn r) (jumpMeasure Y) t ω
  -- local martingale property of U
  have hUlm : IsLocalMartingale 𝓕 P U :=
    isLocalMartingale_markInt_sub hf hXlc hYlc (measurable_upperBandFn r)
      (isBounded_support_upperBandFn r) (abs_upperBandFn_le r)
  have hUrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => U t ω := by
    have hXb := signedCompensator_markInt hf hξXcomp (measurable_upperBandFn r)
      (isBounded_support_upperBandFn r) (abs_upperBandFn_le r)
    have hYb := signedCompensator_markInt hf hξYcomp (measurable_upperBandFn r)
      (isBounded_support_upperBandFn r) (abs_upperBandFn_le r)
    filter_upwards [hξXeq, hξYeq, hXb.2.isCadlag, hYb.2.isCadlag] with ω hXeq hYeq hXcad hYcad
    have hXval (t : ℝ≥0) : markInt (d := d) (upperBandFn r) (jumpMeasure X) t ω =
        markInt (d := d) (upperBandFn r) ξX t ω := by
      simp only [markInt, markedIntegral]
      rw [← hXeq]
    have hYval (t : ℝ≥0) : markInt (d := d) (upperBandFn r) (jumpMeasure Y) t ω =
        markInt (d := d) (upperBandFn r) ξY t ω := by
      simp only [markInt, markedIntegral]
      rw [← hYeq]
    have hUfun : (fun t => U t ω) =
        fun t => markInt (d := d) (upperBandFn r) ξX t ω - markInt (d := d) (upperBandFn r) ξY t ω := by
      funext t
      simp only [U, hXval t, hYval t]
    rw [hUfun]
    exact (hXcad.fun_sub hYcad).isRightContinuous
  -- localizing sequence for the min-radius part
  obtain ⟨MX, hMX, -⟩ := hXlc.exists_isContinuousMartingalePart
  obtain ⟨MY, hMY, -⟩ := hYlc.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i => X t ω i := fun i => (hMX i).isSemimartingale
  have hYvec : IsVectorSemimartingale 𝓕 P fun t ω i => Y t ω i := fun i => (hMY i).isSemimartingale
  have hpointX := JumpWindows.point hXvec hξXcomp.source.measurable hξXeq
  have hpointY := JumpWindows.point hYvec hξYcomp.source.measurable hξYeq
  have hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, EnergyStops.energy (ν ω) 1 (t : WithTop ℝ≥0) < ∞ :=
    EnergyStops.finite hf hXlc
  obtain ⟨τX, hτX, hpropX⟩ := EnergyStops.stops hf hξXcomp hpointX hfin
  obtain ⟨τY, hτY, hpropY⟩ := EnergyStops.stops hf hξYcomp hpointY hfin
  have hfinX : ∀ n, ∫⁻ ω, EnergyStops.energy (ξX ω) 1 (τX n ω) ∂P < ∞ :=
    fun n => (hpropX n).1
  have hfinY : ∀ n, ∫⁻ ω, EnergyStops.energy (ξY ω) 1 (τY n ω) ∂P < ∞ :=
    fun n => (hpropY n).1
  let τ0 : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
    min (min (τX n ω) (τY n ω)) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτ0 : IsLocalizingSequence 𝓕 τ0 P :=
    (hτX.min hτY).min (Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P)
  have hEint0X : ∀ n, ∫⁻ ω, EnergyStops.energy (ξX ω) r0 (τ0 n ω) ∂P < ∞ := by
    intro n
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hfinX n)
    have htime : τ0 n ω ≤ τX n ω := (min_le_left _ _).trans (min_le_left _ _)
    exact (EnergyStops.energy_mono_radius (min_le_right r 1) (τ0 n ω)).trans
      (EnergyStops.energy_mono_time htime)
  have hEint0Y : ∀ n, ∫⁻ ω, EnergyStops.energy (ξY ω) r0 (τ0 n ω) ∂P < ∞ := by
    intro n
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hfinY n)
    have htime : τ0 n ω ≤ τY n ω := (min_le_left _ _).trans (min_le_right _ _)
    exact (EnergyStops.energy_mono_radius (min_le_right r 1) (τ0 n ω)).trans
      (EnergyStops.energy_mono_time htime)
  have hEmeas0X : ∀ n, Measurable fun ω => EnergyStops.energy (ξX ω) r0 (τ0 n ω) := fun n =>
    EnergyStops.measurable_energy_stoppingTime hξXcomp.source (hτ0.isStoppingTime n).measurable' r0
  have hEmeas0Y : ∀ n, Measurable fun ω => EnergyStops.energy (ξY ω) r0 (τ0 n ω) := fun n =>
    EnergyStops.measurable_energy_stoppingTime hξYcomp.source (hτ0.isStoppingTime n).measurable' r0
  have hEfin0X : ∀ n, ∀ᵐ ω ∂P, EnergyStops.energy (ξX ω) r0 (τ0 n ω) < ∞ := fun n =>
    ae_lt_top (hEmeas0X n) (hEint0X n).ne
  have hEfin0Y : ∀ n, ∀ᵐ ω ∂P, EnergyStops.energy (ξY ω) r0 (τ0 n ω) < ∞ := fun n =>
    ae_lt_top (hEmeas0Y n) (hEint0Y n).ne
  -- localizing sequence for U
  obtain ⟨σU, hσU, hUm⟩ := hUlm.exists_localizing
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τ0 n ω) (σU n ω)
  have hσ : IsLocalizingSequence 𝓕 σ P := hτ0.min hσU
  have hU0 : ∀ ω, U 0 ω = 0 := by
    intro ω
    simp only [U, markInt_zero, sub_self]
  have hSUlm : IsLocalMartingale 𝓕 P (fun t ω => S t ω + U t ω) := by
    refine ⟨?_, σ, hσ, ?_⟩
    · have hSad : StronglyAdapted 𝓕 S := by
        have hX := adapted_sqEnergy_of_isCompensatorMeasure hf hξXcomp (r := r0)
        have hY := adapted_sqEnergy_of_isCompensatorMeasure hf hξYcomp (r := r0)
        exact fun t => (hX t).stronglyMeasurable.sub (hY t).stronglyMeasurable
      exact hSad.add hUlm.stronglyAdapted
    · intro n
      have hσst : IsStoppingTime 𝓕 (σ n) := hσ.isStoppingTime n
      have hσ_le0 : ∀ ω, σ n ω ≤ τ0 n ω := fun ω => min_le_left _ _
      have hσ_leU : ∀ ω, σ n ω ≤ σU n ω := fun ω => min_le_right _ _
      have hEintX : ∫⁻ ω, EnergyStops.energy (ξX ω) r0 (σ n ω) ∂P < ∞ :=
        lt_of_le_of_lt (lintegral_mono fun ω =>
          EnergyStops.energy_mono_time (hσ_le0 ω)) (hEint0X n)
      have hEintY : ∫⁻ ω, EnergyStops.energy (ξY ω) r0 (σ n ω) ∂P < ∞ :=
        lt_of_le_of_lt (lintegral_mono fun ω =>
          EnergyStops.energy_mono_time (hσ_le0 ω)) (hEint0Y n)
      have hEmeasX : Measurable fun ω => EnergyStops.energy (ξX ω) r0 (σ n ω) :=
        EnergyStops.measurable_energy_stoppingTime hξXcomp.source hσst.measurable' r0
      have hEmeasY : Measurable fun ω => EnergyStops.energy (ξY ω) r0 (σ n ω) :=
        EnergyStops.measurable_energy_stoppingTime hξYcomp.source hσst.measurable' r0
      have hEfinX : ∀ᵐ ω ∂P, EnergyStops.energy (ξX ω) r0 (σ n ω) < ∞ :=
        ae_lt_top hEmeasX hEintX.ne
      have hEfinY : ∀ᵐ ω ∂P, EnergyStops.energy (ξY ω) r0 (σ n ω) < ∞ :=
        ae_lt_top hEmeasY hEintY.ne
      have hSm := martingale_stopped_sqEnergy_sub hf hξXcomp hξYcomp hσst hEfinX hEfinY hEintX hEintY
      have hSm' : Martingale (fun t ω => stoppedProcess S (σ n) t ω - S 0 ω) 𝓕 P := by
        refine Martingale.congr_ae hf hSm (fun t => ?_)
        filter_upwards with ω
        have hS0 : S 0 ω = 0 := by
          simp only [S, sqEnergy_zero_time r0 hξXcomp.source ω, sqEnergy_zero_time r0 hξYcomp.source ω]
          simp
        rw [hS0, sub_zero]
        rfl
      have hUm' : Martingale (fun t ω => stoppedProcess U (σ n) t ω - U 0 ω) 𝓕 P :=
        martingale_stoppedProcess_sub_initial_of_le hf hUrc (hUm n) hσst
          (fun ω => hσ_leU ω)
      have hSum : Martingale (fun t ω =>
          (stoppedProcess S (σ n) t ω - S 0 ω) + (stoppedProcess U (σ n) t ω - U 0 ω)) 𝓕 P :=
        hSm'.add hUm'
      refine Martingale.congr_ae hf hSum (fun t => ?_)
      filter_upwards with ω
      have hS0 : S 0 ω = 0 := by
        simp only [S, sqEnergy_zero_time r0 hξXcomp.source ω, sqEnergy_zero_time r0 hξYcomp.source ω]
        simp
      have hU0ω : U 0 ω = 0 := hU0 ω
      have hSU0 : S 0 ω + U 0 ω = 0 := by rw [hS0, hU0ω, add_zero]
      rw [hSU0, sub_zero]
      simp only [stoppedProcess]
      rw [hS0, hU0ω]
      ring
  have hEfinXall : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, EnergyStops.energy (ξX ω) r0 (t : WithTop ℝ≥0) < ∞ := by
    have hEall : ∀ᵐ ω ∂P, ∀ n : ℕ, EnergyStops.energy (ξX ω) r0 (τ0 n ω) < ∞ :=
      ae_all_iff.2 hEfin0X
    filter_upwards [hEall, hτ0.tendsto_top] with ω hEallω htop
    intro t
    obtain ⟨n, hn⟩ := (htop.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    exact lt_of_le_of_lt (EnergyStops.energy_mono_time (le_of_lt hn)) (hEallω n)
  have hEfinYall : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, EnergyStops.energy (ξY ω) r0 (t : WithTop ℝ≥0) < ∞ := by
    have hEall : ∀ᵐ ω ∂P, ∀ n : ℕ, EnergyStops.energy (ξY ω) r0 (τ0 n ω) < ∞ :=
      ae_all_iff.2 hEfin0Y
    filter_upwards [hEall, hτ0.tendsto_top] with ω hEallω htop
    intro t
    obtain ⟨n, hn⟩ := (htop.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    exact lt_of_le_of_lt (EnergyStops.energy_mono_time (le_of_lt hn)) (hEallω n)
  have hind : Indistinguishable P (fun t ω => S t ω + U t ω)
      (fun t ω => sqEnergy (d := d) r ξX t ω - sqEnergy (d := d) r ξY t ω) := by
    filter_upwards [hEfinXall, hEfinYall, hξXeq, hξYeq] with ω hfinXω hfinYω hXeq hYeq t
    have hXid : sqEnergy (d := d) r ξX t ω =
        sqEnergy (d := d) r0 ξX t ω + markInt (d := d) (upperBandFn r) ξX t ω := by
      simp only [sqEnergy, r0]
      exact toReal_energy_eq_min_add_markInt (hξXcomp.source.measure_zero ω)
        (hξXcomp.source.isBoundedlyFinite ω) (hfinXω t)
    have hYid : sqEnergy (d := d) r ξY t ω =
        sqEnergy (d := d) r0 ξY t ω + markInt (d := d) (upperBandFn r) ξY t ω := by
      simp only [sqEnergy, r0]
      exact toReal_energy_eq_min_add_markInt (hξYcomp.source.measure_zero ω)
        (hξYcomp.source.isBoundedlyFinite ω) (hfinYω t)
    have hXm : markInt (d := d) (upperBandFn r) ξX t ω =
        markInt (d := d) (upperBandFn r) (jumpMeasure X) t ω := by
      simp only [markInt, markedIntegral]
      rw [hXeq]
    have hYm : markInt (d := d) (upperBandFn r) ξY t ω =
        markInt (d := d) (upperBandFn r) (jumpMeasure Y) t ω := by
      simp only [markInt, markedIntegral]
      rw [hYeq]
    rw [hXid, hYid, hXm, hYm]
    simp only [S, U]
    ring
  exact IsLocalMartingale.congr_indistinguishable hf hSUlm hind

private lemma isLocalMartingale_sqEnergy_sub
    (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hXlc : IsLocalCharacteristics 𝓕 P X ν C A)
    (hYlc : IsLocalCharacteristics 𝓕 P Y ν C A) {r : ℝ} :
    IsLocalMartingale 𝓕 P (fun t ω => sqEnergy (d := d) r (jumpMeasure X) t ω -
      sqEnergy (d := d) r (jumpMeasure Y) t ω) := by
  obtain ⟨ξX, hξXeq, hξXcomp⟩ := hXlc.exists_isCompensatorMeasure
  obtain ⟨ξY, hξYeq, hξYcomp⟩ := hYlc.exists_isCompensatorMeasure
  have h := isLocalMartingale_sqEnergy_sub_of_compensator (r := r) hf hXlc hYlc hξXeq hξXcomp hξYeq hξYcomp
  refine IsLocalMartingale.congr_indistinguishable hf h ?_
  filter_upwards [hξXeq, hξYeq] with ω hXeq hYeq t
  have hX : sqEnergy (d := d) r (jumpMeasure X) t ω = sqEnergy (d := d) r ξX t ω := by
    simp only [sqEnergy]
    rw [hXeq]
  have hY : sqEnergy (d := d) r (jumpMeasure Y) t ω = sqEnergy (d := d) r ξY t ω := by
    simp only [sqEnergy]
    rw [hYeq]
  rw [hX, hY]

private lemma ae_pathJump_cut
    (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} {ν : Ω → Measure 𝐉}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => cut X r t ω) ∧
      ∀ t, pathJump (fun s => cut X r s ω) t =
        if ‖pathJump (fun s => X s ω) t‖ ≤ r then pathJump (fun s => X s ω) t else 0 := by
  obtain ⟨M, hM, -⟩ := hX.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i => X t ω i := fun i => (hM i).isSemimartingale
  obtain ⟨-, hcad, -, hwin⟩ := JumpWindows.windows hf hXvec
  obtain ⟨hbigad, hbigfv, hbigcad_all⟩ := hwin r hr
  filter_upwards [hcad, hbigcad_all] with ω hω hbig
  have hbigcad : IsCadlag (fun t => JumpWindows.jumpSum X r t ω) := hbig.1
  have hbigjump : ∀ t, pathJump (fun s => JumpWindows.jumpSum X r s ω) t =
      if r < ‖pathJump (fun s => X s ω) t‖ then pathJump (fun s => X s ω) t else 0 := hbig.2
  have hconst : IsCadlag (fun _ : ℝ≥0 => X 0 ω) := IsCadlag.const
  have hXcutcad : IsCadlag (fun t => cut X r t ω) :=
    (hω.fun_sub hconst).fun_sub hbigcad
  refine ⟨hXcutcad, fun t => ?_⟩
  have h1 : pathJump (fun s => X s ω - X 0 ω) t = pathJump (fun s => X s ω) t := by
    have h := Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag (f := fun s => X s ω) (g := fun _ : ℝ≥0 => X 0 ω) hω hconst t
    rw [Kallenberg.Internal.LevyProcesses.pathJump_const] at h
    simpa using h
  have h2 : pathJump (fun s => cut X r s ω) t =
      pathJump (fun s => X s ω - X 0 ω) t - pathJump (fun s => JumpWindows.jumpSum X r s ω) t := by
    have hcut : (fun s => cut X r s ω) =
        fun s => (fun u : ℝ≥0 => X u ω - X 0 ω) s - (fun u : ℝ≥0 => JumpWindows.jumpSum X r u ω) s := by
      funext s
      simp [cut]
    rw [hcut]
    exact Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag (f := fun u : ℝ≥0 => X u ω - X 0 ω) (g := fun u : ℝ≥0 => JumpWindows.jumpSum X r u ω) (hω.fun_sub hconst) hbigcad t
  rw [h2, h1, hbigjump t]
  by_cases hle : ‖pathJump (fun s => X s ω) t‖ ≤ r
  · have hnot : ¬ r < ‖pathJump (fun s => X s ω) t‖ := not_lt_of_ge hle
    simp [hle, hnot]
  · have hgt : r < ‖pathJump (fun s => X s ω) t‖ := lt_of_not_ge hle
    simp [hle, hgt]

private noncomputable def smallJumpSq (r : ℝ) (x : ℝ≥0 → 𝐄) (s : ℝ≥0) : ℝ :=
  if ‖pathJump x s‖ ≤ r then ‖pathJump x s‖ ^ 2 else 0

private lemma smallJumpSq_nonneg (r : ℝ) (x : ℝ≥0 → 𝐄) (s : ℝ≥0) :
    0 ≤ smallJumpSq (d := d) r x s := by
  unfold smallJumpSq
  split_ifs <;> positivity

private lemma smallJumpSq_zero_of_pathJump_zero (r : ℝ) {x : ℝ≥0 → 𝐄} {s : ℝ≥0}
    (hs : pathJump x s = 0) : smallJumpSq (d := d) r x s = 0 := by
  unfold smallJumpSq
  simp [hs]

private lemma tsum_smallJumpSq_eq_sqEnergy
    {x : ℝ≥0 → 𝐄} (r : ℝ) (t : ℝ≥0)
    (hsum : Summable fun s : Set.Iic t => smallJumpSq (d := d) r x (s : ℝ≥0)) :
    ∑' s : Set.Iic t, smallJumpSq (d := d) r x (s : ℝ≥0) =
      (EnergyStops.energy (jumpPointMeasure x) r (t : WithTop ℝ≥0)).toReal := by
  classical
  let sSet : Set 𝐉 := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector 𝐄))
  have hsSet : MeasurableSet sSet := measurableSet_Ioc.prod MeasurableSet.univ
  have hμ0 : jumpPointMeasure x ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0 := by
    rw [jumpPointMeasure, Measure.sum_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    have hzero : ∀ u : {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0},
        (Measure.dirac ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector 𝐄)))
          ({0} ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0 := by
      intro u
      have h := Measure.dirac_apply' ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector 𝐄))
        ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)
      exact h.trans (by simp [ne_of_gt u.2.1])
    exact (tsum_congr fun u => hzero u).trans tsum_zero
  have hg_sum : Summable fun s : Set.Iic t => smallJumpSq (d := d) r x (s : ℝ≥0) := hsum
  have hE : EnergyStops.energy (jumpPointMeasure x) r (t : WithTop ℝ≥0) =
      ∑' s : Set.Iic t, ENNReal.ofReal (smallJumpSq (d := d) r x (s : ℝ≥0)) := by
    rw [energy_eq_setLIntegral_sqBandFn hμ0 r t]
    let F : 𝐉 → ℝ≥0∞ := fun p => sSet.indicator (fun p => ENNReal.ofReal (sqBandFn (d := d) r p.2)) p
    have hF_meas : Measurable F := by
      have h1 : Measurable fun p : 𝐉 => ENNReal.ofReal (sqBandFn (d := d) r p.2) :=
        ENNReal.measurable_ofReal.comp ((measurable_sqBandFn r).comp measurable_snd)
      exact h1.indicator hsSet
    have hF : ∫⁻ p in sSet, ENNReal.ofReal (sqBandFn (d := d) r p.2) ∂jumpPointMeasure x =
        ∫⁻ p, F p ∂jumpPointMeasure x := by
      rw [← lintegral_indicator hsSet]
    rw [hF, lintegral_jumpPointMeasure hF_meas]
    let B : Set ℝ≥0 := {s : ℝ≥0 | 0 < s ∧ pathJump x s ≠ 0}
    let Ψ : ℝ≥0 → ℝ≥0∞ := fun s => if s ≤ t then ENNReal.ofReal (smallJumpSq (d := d) r x s) else 0
    have hpt1 : ∀ u : {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0},
        F ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector 𝐄)) = Ψ (u : ℝ≥0) := by
      intro u
      by_cases hle : (u : ℝ≥0) ≤ t
      · simp [F, Ψ, sSet, Set.indicator, smallJumpSq, sqBandFn, JumpVector.val, hle, u.2.1]
        by_cases h : ‖pathJump x ↑u‖ ≤ r <;> simp [h]
      · simp [F, Ψ, sSet, Set.indicator, smallJumpSq, sqBandFn, JumpVector.val, hle, u.2.1]
    have hL : ∑' u : {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0},
        F ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector 𝐄)) = ∑' u : B, Ψ (u : ℝ≥0) :=
      (tsum_congr hpt1)
    have hmid : ∑' u : B, Ψ (u : ℝ≥0) =
        ∑' s : Set.Iic t, ENNReal.ofReal (smallJumpSq (d := d) r x (s : ℝ≥0)) := by
      rw [tsum_subtype B Ψ,
        tsum_subtype (Set.Iic t) (fun s : ℝ≥0 => ENNReal.ofReal (smallJumpSq (d := d) r x s))]
      refine tsum_congr fun s => ?_
      by_cases hsB : s ∈ B
      · by_cases hst : s ≤ t
        · rw [Set.indicator_of_mem hsB Ψ,
            Set.indicator_of_mem (Set.mem_Iic.mpr hst)
              (fun s : ℝ≥0 => ENNReal.ofReal (smallJumpSq (d := d) r x s))]
          simp [Ψ, hst]
        · rw [Set.indicator_of_mem hsB Ψ,
            Set.indicator_of_notMem (fun h => hst (Set.mem_Iic.mp h))
              (fun s : ℝ≥0 => ENNReal.ofReal (smallJumpSq (d := d) r x s))]
          simp [Ψ, hst]
      · have hs_zero : s = 0 ∨ pathJump x s = 0 := by
          by_cases hs0 : s = 0
          · exact Or.inl hs0
          · have hpos : 0 < s := pos_iff_ne_zero.mpr hs0
            by_cases hΔ : pathJump x s = 0
            · exact Or.inr hΔ
            · exact absurd ⟨hpos, hΔ⟩ hsB
        rw [Set.indicator_of_notMem hsB Ψ]
        by_cases hst : s ≤ t
        · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst)
            (fun s : ℝ≥0 => ENNReal.ofReal (smallJumpSq (d := d) r x s))]
          rcases hs_zero with rfl | h0
          · simp [smallJumpSq, Kallenberg.Internal.LevyProcesses.pathJump_zero_eq]
          · rw [smallJumpSq_zero_of_pathJump_zero r h0]
            simp
        · rw [Set.indicator_of_notMem (fun h => hst (Set.mem_Iic.mp h))
            (fun s : ℝ≥0 => ENNReal.ofReal (smallJumpSq (d := d) r x s))]
    calc ∑' u : {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0},
          F ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector 𝐄))
        = ∑' u : B, Ψ (u : ℝ≥0) := hL
      _ = ∑' s : Set.Iic t, ENNReal.ofReal (smallJumpSq (d := d) r x (s : ℝ≥0)) := hmid
  have hofReal : (∑' s : Set.Iic t, ENNReal.ofReal (smallJumpSq (d := d) r x (s : ℝ≥0))) =
      ENNReal.ofReal (∑' s : Set.Iic t, smallJumpSq (d := d) r x (s : ℝ≥0)) :=
    (ENNReal.ofReal_tsum_of_nonneg (f := fun s : Set.Iic t => smallJumpSq (d := d) r x (s : ℝ≥0))
      (fun s => smallJumpSq_nonneg r x (s : ℝ≥0)) hg_sum).symm
  rw [hE, hofReal,
    ENNReal.toReal_ofReal (tsum_nonneg (fun s : Set.Iic t => smallJumpSq_nonneg r x (s : ℝ≥0)))]

private lemma isOptionalCovariation_rightContinuous
    (hf : 𝓕.IsCompleteFor P) {X C : ℝ≥0 → Ω → ℝ}
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω)
    (hC : IsOptionalCovariation 𝓕 P X X C) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t => C t ω := by
  obtain ⟨I, J, hI, hJ, hEq⟩ := hC
  filter_upwards [hEq, hXrc, ae_isRightContinuous_of_isPredictableIntegral hf hI,
    ae_isRightContinuous_of_isPredictableIntegral hf hJ] with ω hEqω hXω hIω hJω
  have hprod : IsRightContinuous fun t => X t ω * X t ω := hXω.mul hXω
  have hconst : IsRightContinuous fun _ : ℝ≥0 => X 0 ω * X 0 ω := IsRightContinuous.const
  have hfun : (fun t => C t ω) =
      fun t => X t ω * X t ω - X 0 ω * X 0 ω - I t ω - J t ω := funext fun t => hEqω t
  rw [hfun]
  exact ((hprod.sub hconst).sub hIω).sub hJω

omit [IsProbabilityMeasure P] in
private lemma isRightContinuous_finset_sum {ι : Type*} {T : Finset ι} {f : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i ∈ T, ∀ᵐ ω ∂P, IsRightContinuous fun t => f i t ω) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t => ∑ i ∈ T, f i t ω := by
  filter_upwards [(Finset.eventually_all T).2 h] with ω hω
  exact isRightContinuous_finsetSum T hω

private lemma isLocalMartingale_finset_sum {ι : Type*} {s : Finset ι} {M : ι → ℝ≥0 → Ω → ℝ}
    (hf : 𝓕.IsCompleteFor P) (hM : ∀ i ∈ s, IsLocalMartingale 𝓕 P (M i))
    (hrc : ∀ i ∈ s, ∀ᵐ ω ∂P, IsRightContinuous fun t => M i t ω) :
    IsLocalMartingale 𝓕 P fun t ω => ∑ i ∈ s, M i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Kallenberg.isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2
      (fun _ => (0 : ℝ)) measurable_const
  | insert a s ha ih =>
    have ha' : IsLocalMartingale 𝓕 P (M a) := hM a (Finset.mem_insert_self a s)
    have hrc_a : ∀ᵐ ω ∂P, IsRightContinuous fun t => M a t ω :=
      hrc a (Finset.mem_insert_self a s)
    have hS : IsLocalMartingale 𝓕 P fun t ω => ∑ i ∈ s, M i t ω :=
      ih (fun i hi => hM i (Finset.mem_insert_of_mem hi))
        (fun i hi => hrc i (Finset.mem_insert_of_mem hi))
    have hrc_S : ∀ᵐ ω ∂P, IsRightContinuous fun t => ∑ i ∈ s, M i t ω :=
      isRightContinuous_finset_sum (fun i hi => hrc i (Finset.mem_insert_of_mem hi))
    have hadd := IsLocalMartingale.add hf ha' hS hrc_a hrc_S
    simpa [Finset.sum_insert ha, Pi.add_apply] using hadd

set_option maxHeartbeats 400000 in
-- The optional-covariation sum comparison needs more than the default heartbeat budget.
theorem pair (hf : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → 𝐄}
    (h : IsTangential 𝓕 P X Y) {r : ℝ} (hr : 0 < r) :
    (∀ i, IsLocalMartingale 𝓕 P (fun t ω ↦ cut X r t ω i - cut Y r t ω i)) ∧
      (IsLocallySymmetric 𝓕 P X →
        IsLocalMartingale 𝓕 P (fun t ω ↦ ‖cut X r t ω‖ ^ 2 - ‖cut Y r t ω‖ ^ 2)) := by
  constructor
  · exact fun i => pair_first hf h hr i
  · intro hsym
    obtain ⟨ν, C, A, hXlc, hYlc⟩ := h
    obtain ⟨hA0, -, hνneg⟩ := ae_symmetry_of_isLocallySymmetric hf hXlc hsym
    obtain ⟨MX, hMX, hCX⟩ := hXlc.exists_isContinuousMartingalePart
    obtain ⟨MY, hMY, hCY⟩ := hYlc.exists_isContinuousMartingalePart
    let MXc : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => MX t ω i
    let MYc : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => MY t ω i
    let U : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => cut X r t ω i
    let V : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => cut Y r t ω i
    have hUlm : ∀ i, IsLocalMartingale 𝓕 P (U i) := fun i =>
      isLocalMartingale_cut_of_isLocallySymmetric hf hXlc hA0 hνneg hr i
    have hVlm : ∀ i, IsLocalMartingale 𝓕 P (V i) := fun i =>
      isLocalMartingale_cut_of_isLocallySymmetric hf hYlc hA0 hνneg hr i
    have hUXpart : ∀ i, IsContinuousMartingalePart 𝓕 P (U i) (MXc i) := fun i =>
      isContinuousMartingalePart_cut hf hXlc hr i (hMX i)
    have hVYpart : ∀ i, IsContinuousMartingalePart 𝓕 P (V i) (MYc i) := fun i =>
      isContinuousMartingalePart_cut hf hYlc hr i (hMY i)
    choose QU hQU using fun i =>
      (exists_isOptionalCovariation_and_unique hf (hUXpart i).isSemimartingale
        (hUXpart i).isSemimartingale).1
    choose QV hQV using fun i =>
      (exists_isOptionalCovariation_and_unique hf (hVYpart i).isSemimartingale
        (hVYpart i).isSemimartingale).1
    have hCU : ∀ i, IsOptionalCovariation 𝓕 P (MXc i) (MXc i) (fun t ω => C t ω i i) := fun i =>
      (isOptionalCovariation_iff_isCovariation hf (hMX i).isContinuousLocalMartingale
        (hMX i).isContinuousLocalMartingale (fun t ω => C t ω i i)).2 (hCX i i)
    have hCV : ∀ i, IsOptionalCovariation 𝓕 P (MYc i) (MYc i) (fun t ω => C t ω i i) := fun i =>
      (isOptionalCovariation_iff_isCovariation hf (hMY i).isContinuousLocalMartingale
        (hMY i).isContinuousLocalMartingale (fun t ω => C t ω i i)).2 (hCY i i)
    have hUsum : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Summable (fun s : Set.Iic t => |pathJump (U i · ω) s * pathJump (U i · ω) s|) ∧
          QU i t ω = C t ω i i + ∑' s : Set.Iic t,
            pathJump (U i · ω) s * pathJump (U i · ω) s := fun i =>
      ae_optionalCovariation_eq_add_tsum hf (hUXpart i) (hUXpart i) (hQU i) (hCU i)
    have hVsum : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Summable (fun s : Set.Iic t => |pathJump (V i · ω) s * pathJump (V i · ω) s|) ∧
          QV i t ω = C t ω i i + ∑' s : Set.Iic t,
            pathJump (V i · ω) s * pathJump (V i · ω) s := fun i =>
      ae_optionalCovariation_eq_add_tsum hf (hVYpart i) (hVYpart i) (hQV i) (hCV i)
    obtain ⟨MXw, hMXw, -⟩ := hXlc.exists_isContinuousMartingalePart
    obtain ⟨MYw, hMYw, -⟩ := hYlc.exists_isContinuousMartingalePart
    have hXvec : IsVectorSemimartingale 𝓕 P fun t ω i => X t ω i := fun i => (hMXw i).isSemimartingale
    have hYvec : IsVectorSemimartingale 𝓕 P fun t ω i => Y t ω i := fun i => (hMYw i).isSemimartingale
    obtain ⟨-, hXcad, -, -⟩ := JumpWindows.windows hf hXvec
    obtain ⟨-, hYcad, -, -⟩ := JumpWindows.windows hf hYvec
    have hcutX := ae_pathJump_cut hf hXlc hr
    have hcutY := ae_pathJump_cut hf hYlc hr
    have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∑ i : Fin d, (QU i t ω - QV i t ω) =
          sqEnergy (d := d) r (jumpMeasure X) t ω - sqEnergy (d := d) r (jumpMeasure Y) t ω := by
      filter_upwards [hXcad, hYcad, hcutX, hcutY, ae_all_iff.2 hUsum, ae_all_iff.2 hVsum]
        with ω hXcadω hYcadω hcutXω hcutYω hUsumω hVsumω
      intro t
      have hUabs : ∀ i : Fin d, Summable fun s : Set.Iic t =>
          (pathJump (U i · ω) s) ^ 2 := by
        intro i
        have habs : ∀ s : Set.Iic t, |pathJump (U i · ω) s * pathJump (U i · ω) s| =
            (pathJump (U i · ω) s) ^ 2 := by
          intro s
          rw [← sq, abs_of_nonneg (sq_nonneg _)]
        exact ((hUsumω i t).1).congr habs
      have hVabs : ∀ i : Fin d, Summable fun s : Set.Iic t =>
          (pathJump (V i · ω) s) ^ 2 := by
        intro i
        have habs : ∀ s : Set.Iic t, |pathJump (V i · ω) s * pathJump (V i · ω) s| =
            (pathJump (V i · ω) s) ^ 2 := by
          intro s
          rw [← sq, abs_of_nonneg (sq_nonneg _)]
        exact ((hVsumω i t).1).congr habs
      have hQUeq : ∀ i : Fin d, QU i t ω - QV i t ω =
          ∑' s : Set.Iic t, ((pathJump (U i · ω) s) ^ 2 - (pathJump (V i · ω) s) ^ 2) := by
        intro i
        have hUeqi : QU i t ω = C t ω i i + ∑' s : Set.Iic t, (pathJump (U i · ω) s) ^ 2 := by
          rw [(hUsumω i t).2]
          simp only [sq]
        have hVeqi : QV i t ω = C t ω i i + ∑' s : Set.Iic t, (pathJump (V i · ω) s) ^ 2 := by
          rw [(hVsumω i t).2]
          simp only [sq]
        rw [hUeqi, hVeqi, add_sub_add_left_eq_sub]
        exact (Summable.tsum_sub (hUabs i) (hVabs i)).symm
      have hpointU : ∀ s : Set.Iic t, ∑ i : Fin d, (pathJump (U i · ω) s) ^ 2 =
          smallJumpSq (d := d) r (fun u => X u ω) (s : ℝ≥0) := by
        intro s
        have hcoord : ∀ i : Fin d, pathJump (U i · ω) (s : ℝ≥0) =
            (pathJump (fun u => cut X r u ω) (s : ℝ≥0)) i := fun i =>
          (Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hcutXω.1 (s : ℝ≥0) i).symm
        have hsq : ∑ i : Fin d, (pathJump (U i · ω) (s : ℝ≥0)) ^ 2 =
            ‖pathJump (fun u => cut X r u ω) (s : ℝ≥0)‖ ^ 2 := by
          simp_rw [hcoord]
          exact (EuclideanSpace.real_norm_sq_eq _).symm
        have hpath := hcutXω.2 (s : ℝ≥0)
        rw [hsq, hpath]
        unfold smallJumpSq
        split_ifs <;> simp
      have hpointV : ∀ s : Set.Iic t, ∑ i : Fin d, (pathJump (V i · ω) s) ^ 2 =
          smallJumpSq (d := d) r (fun u => Y u ω) (s : ℝ≥0) := by
        intro s
        have hcoord : ∀ i : Fin d, pathJump (V i · ω) (s : ℝ≥0) =
            (pathJump (fun u => cut Y r u ω) (s : ℝ≥0)) i := fun i =>
          (Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hcutYω.1 (s : ℝ≥0) i).symm
        have hsq : ∑ i : Fin d, (pathJump (V i · ω) (s : ℝ≥0)) ^ 2 =
            ‖pathJump (fun u => cut Y r u ω) (s : ℝ≥0)‖ ^ 2 := by
          simp_rw [hcoord]
          exact (EuclideanSpace.real_norm_sq_eq _).symm
        have hpath := hcutYω.2 (s : ℝ≥0)
        rw [hsq, hpath]
        unfold smallJumpSq
        split_ifs <;> simp
      have hsumX : Summable fun s : Set.Iic t => smallJumpSq (d := d) r (fun u => X u ω) (s : ℝ≥0) := by
        have hsumU : Summable fun s : Set.Iic t => ∑ i : Fin d, (pathJump (U i · ω) s) ^ 2 :=
          summable_sum (fun i _ => hUabs i)
        exact hsumU.congr (fun s => hpointU s)
      have hsumY : Summable fun s : Set.Iic t => smallJumpSq (d := d) r (fun u => Y u ω) (s : ℝ≥0) := by
        have hsumV : Summable fun s : Set.Iic t => ∑ i : Fin d, (pathJump (V i · ω) s) ^ 2 :=
          summable_sum (fun i _ => hVabs i)
        exact hsumV.congr (fun s => hpointV s)
      calc ∑ i : Fin d, (QU i t ω - QV i t ω)
          = ∑ i : Fin d, ∑' s : Set.Iic t,
              ((pathJump (U i · ω) s) ^ 2 - (pathJump (V i · ω) s) ^ 2) :=
            Finset.sum_congr rfl (fun i _ => hQUeq i)
        _ = ∑' s : Set.Iic t, ∑ i : Fin d,
              ((pathJump (U i · ω) s) ^ 2 - (pathJump (V i · ω) s) ^ 2) :=
            (Summable.tsum_finsetSum (s := Finset.univ)
              (fun i _ => (hUabs i).sub (hVabs i))).symm
        _ = ∑' s : Set.Iic t, ((∑ i : Fin d, ((pathJump (U i · ω) s) ^ 2)) -
              ∑ i : Fin d, ((pathJump (V i · ω) s) ^ 2)) := by
            refine tsum_congr fun s => ?_
            rw [Finset.sum_sub_distrib]
        _ = ∑' s : Set.Iic t, (smallJumpSq (d := d) r (fun u => X u ω) (s : ℝ≥0) -
              smallJumpSq (d := d) r (fun u => Y u ω) (s : ℝ≥0)) := by
            refine tsum_congr fun s => ?_
            rw [hpointU s, hpointV s]
        _ = (∑' s : Set.Iic t, smallJumpSq (d := d) r (fun u => X u ω) (s : ℝ≥0)) -
              ∑' s : Set.Iic t, smallJumpSq (d := d) r (fun u => Y u ω) (s : ℝ≥0) :=
            Summable.tsum_sub hsumX hsumY
        _ = sqEnergy (d := d) r (jumpMeasure X) t ω - sqEnergy (d := d) r (jumpMeasure Y) t ω := by
            have h1 := tsum_smallJumpSq_eq_sqEnergy (x := fun u => X u ω) r t hsumX
            have h2 := tsum_smallJumpSq_eq_sqEnergy (x := fun u => Y u ω) r t hsumY
            exact congrArg₂ (fun a b : ℝ => a - b) h1 h2
    let Qdiff : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i : Fin d, (QU i t ω - QV i t ω)
    have hQdiff_sq : Indistinguishable P Qdiff
        (fun t ω => sqEnergy (d := d) r (jumpMeasure X) t ω -
          sqEnergy (d := d) r (jumpMeasure Y) t ω) := by
      filter_upwards [hae] with ω hω t
      exact hω t
    have hsq_lm : IsLocalMartingale 𝓕 P (fun t ω =>
        sqEnergy (d := d) r (jumpMeasure X) t ω - sqEnergy (d := d) r (jumpMeasure Y) t ω) :=
      isLocalMartingale_sqEnergy_sub hf hXlc hYlc
    have hQdiff_lm : IsLocalMartingale 𝓕 P Qdiff :=
      IsLocalMartingale.congr_indistinguishable hf hsq_lm hQdiff_sq.symm
    have hUrc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsRightContinuous fun t => U i t ω := by
      intro i
      filter_upwards [hcutX] with ω hω
      exact (hω.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)).isRightContinuous
    have hVrc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsRightContinuous fun t => V i t ω := by
      intro i
      filter_upwards [hcutY] with ω hω
      exact (hω.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)).isRightContinuous
    have hQUrc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsRightContinuous fun t => QU i t ω := fun i =>
      isOptionalCovariation_rightContinuous hf (hUrc i) (hQU i)
    have hQVrc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsRightContinuous fun t => QV i t ω := fun i =>
      isOptionalCovariation_rightContinuous hf (hVrc i) (hQV i)
    let M : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω =>
      (U i t ω * U i t ω - QU i t ω) - (V i t ω * V i t ω - QV i t ω)
    have hUquad_lm : ∀ i, IsLocalMartingale 𝓕 P (fun t ω => U i t ω * U i t ω - QU i t ω) :=
      fun i => isLocalMartingale_mul_sub_optionalCovariation hf (hUlm i) (hUlm i) (hQU i)
    have hVquad_lm : ∀ i, IsLocalMartingale 𝓕 P (fun t ω => V i t ω * V i t ω - QV i t ω) :=
      fun i => isLocalMartingale_mul_sub_optionalCovariation hf (hVlm i) (hVlm i) (hQV i)
    have hUquad_rc : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous fun t => U i t ω * U i t ω - QU i t ω := by
      intro i
      filter_upwards [hUrc i, hQUrc i] with ω h1 h2
      exact (h1.mul h1).sub h2
    have hVquad_rc : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous fun t => V i t ω * V i t ω - QV i t ω := by
      intro i
      filter_upwards [hVrc i, hQVrc i] with ω h1 h2
      exact (h1.mul h1).sub h2
    have hM_lm : ∀ i, IsLocalMartingale 𝓕 P (M i) :=
      fun i => IsLocalMartingale.sub hf (hUquad_lm i) (hVquad_lm i) (hUquad_rc i) (hVquad_rc i)
    have hM_rc : ∀ i : Fin d, ∀ᵐ ω ∂P, IsRightContinuous fun t => M i t ω := by
      intro i
      filter_upwards [hUquad_rc i, hVquad_rc i] with ω h1 h2
      exact h1.sub h2
    have hMsum_lm : IsLocalMartingale 𝓕 P (fun t ω => ∑ i : Fin d, M i t ω) :=
      isLocalMartingale_finset_sum hf (fun i _ => hM_lm i) (fun i _ => hM_rc i)
    have hMsum_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => ∑ i : Fin d, M i t ω :=
      isRightContinuous_finset_sum (fun i _ => hM_rc i)
    have hQdiff_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Qdiff t ω := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ᵐ ω ∂P,
          IsRightContinuous fun t => QU i t ω - QV i t ω := by
        intro i _
        filter_upwards [hQUrc i, hQVrc i] with ω h1 h2
        exact h1.sub h2
      exact isRightContinuous_finset_sum hterm
    have hSum_lm : IsLocalMartingale 𝓕 P (fun t ω => Qdiff t ω + ∑ i : Fin d, M i t ω) :=
      IsLocalMartingale.add hf hQdiff_lm hMsum_lm hQdiff_rc hMsum_rc
    have hind : Indistinguishable P (fun t ω => Qdiff t ω + ∑ i : Fin d, M i t ω)
        (fun t ω => ‖cut X r t ω‖ ^ 2 - ‖cut Y r t ω‖ ^ 2) := by
      filter_upwards with ω t
      simp only [Qdiff, M, U, V]
      rw [← Finset.sum_add_distrib]
      have hsqX : ∑ i : Fin d, (cut X r t ω i) * (cut X r t ω i) = ‖cut X r t ω‖ ^ 2 := by
        simpa only [sq] using (EuclideanSpace.real_norm_sq_eq (cut X r t ω)).symm
      have hsqY : ∑ i : Fin d, (cut Y r t ω i) * (cut Y r t ω i) = ‖cut Y r t ω‖ ^ 2 := by
        simpa only [sq] using (EuclideanSpace.real_norm_sq_eq (cut Y r t ω)).symm
      calc ∑ i : Fin d, (QU i t ω - QV i t ω +
              ((cut X r t ω i) * (cut X r t ω i) - QU i t ω -
                ((cut Y r t ω i) * (cut Y r t ω i) - QV i t ω)))
          = ∑ i : Fin d, ((cut X r t ω i) * (cut X r t ω i) - (cut Y r t ω i) * (cut Y r t ω i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = ∑ i : Fin d, (cut X r t ω i) * (cut X r t ω i) -
              ∑ i : Fin d, (cut Y r t ω i) * (cut Y r t ω i) := by
            rw [Finset.sum_sub_distrib]
        _ = ‖cut X r t ω‖ ^ 2 - ‖cut Y r t ω‖ ^ 2 := by rw [hsqX, hsqY]
    exact IsLocalMartingale.congr_indistinguishable hf hSum_lm hind
end Kallenberg.Internal.Semimartingales.CutoffPair
