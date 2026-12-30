/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.Doleans
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.DefinitionChecks
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.14 and 10.15)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 2200

namespace Kallenberg.Internal.Compensator

section TimeProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

set_option linter.unusedSectionVars false

/-- A set of the initial σ-field gives a predictable cylinder `ℝ≥0 × A`. -/
private lemma node_measurableSet_predictable_univ_prod {A : Set Ω}
    (hA : MeasurableSet[𝓕 0] A) :
    MeasurableSet[𝓕.predictable] (Set.univ ×ˢ A) := by
  have hbot : MeasurableSet[𝓕.predictable] (({⊥} : Set ℝ≥0) ×ˢ A) := by
    have hA' : MeasurableSet[𝓕 ⊥] A := by simpa using hA
    simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := A) hA'
  have hpos : MeasurableSet[𝓕.predictable] (Set.Ioi (⊥ : ℝ≥0) ×ˢ A) := by
    have hA' : MeasurableSet[𝓕 ⊥] A := by simpa using hA
    simpa using measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (⊥ : ℝ≥0)) hA'
  have hEq : Set.univ ×ˢ A = (({⊥} : Set ℝ≥0) ×ˢ A) ∪ (Set.Ioi (⊥ : ℝ≥0) ×ˢ A) := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Ioi]
    constructor
    · intro hω
      rcases eq_or_lt_of_le (bot_le : (⊥ : ℝ≥0) ≤ t) with h | h
      · exact Or.inl ⟨h.symm, hω⟩
      · exact Or.inr ⟨h, hω⟩
    · rintro (⟨rfl, hω⟩ | ⟨_, hω⟩) <;> exact hω
  rw [hEq]
  exact hbot.union hpos

/-- A process constant in time with values `0` or `1` given by an event of the initial σ-field is
predictable. -/
private lemma node_isStronglyPredictable_const_of_zero {A : Set Ω}
    (hA : MeasurableSet[𝓕 0] A) :
    IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (ω : Ω) =>
      A.indicator (fun _ : Ω => (1 : ℝ)) ω) := by
  classical
  have hA' : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ A) :=
    node_measurableSet_predictable_univ_prod hA
  have hmeas : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ A then (1 : ℝ) else 0) :=
    Measurable.ite hA' measurable_const measurable_const
  have hfun : Function.uncurry (fun (_ : ℝ≥0) (ω : Ω) =>
      A.indicator (fun _ : Ω => (1 : ℝ)) ω) =
      fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ A then (1 : ℝ) else 0 := by
    funext p
    rcases p with ⟨t, ω⟩
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry _)
  rw [hfun]
  exact hmeas.stronglyMeasurable

/-- Adding a predictable process constant in time preserves and reflects predictability. -/
private lemma node_isStronglyPredictable_add_const_iff {X : ℝ≥0 → Ω → ℝ} {A : Set Ω}
    (hA : MeasurableSet[𝓕 0] A) :
    IsStronglyPredictable 𝓕 X ↔
      IsStronglyPredictable 𝓕 (fun t ω => X t ω + A.indicator (fun _ : Ω => (1 : ℝ)) ω) := by
  have hc : IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (ω : Ω) =>
      A.indicator (fun _ : Ω => (1 : ℝ)) ω) := node_isStronglyPredictable_const_of_zero hA
  unfold IsStronglyPredictable at *
  constructor
  · intro hX
    have hsum : StronglyMeasurable[𝓕.predictable]
        (Function.uncurry X + Function.uncurry (fun (_ : ℝ≥0) (ω : Ω) =>
          A.indicator (fun _ : Ω => (1 : ℝ)) ω)) := hX.add hc
    convert hsum using 1
    funext p
    rcases p with ⟨t, ω⟩
    rfl
  · intro hY
    have hsub : StronglyMeasurable[𝓕.predictable]
        (Function.uncurry (fun t ω => X t ω + A.indicator (fun _ : Ω => (1 : ℝ)) ω) -
          Function.uncurry (fun (_ : ℝ≥0) (ω : Ω) =>
            A.indicator (fun _ : Ω => (1 : ℝ)) ω)) := hY.sub hc
    convert hsub using 1
    funext p
    rcases p with ⟨t, ω⟩
    simp

open Classical in
/-- The positive part of a random time: equal to `τ` away from `{τ = 0}`, and to `⊤` on
`{τ = 0}`. -/
private noncomputable def nodeTauPos (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if τ ω = 0 then ⊤ else τ ω

private lemma node_timeProcess_apply (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    timeProcess τ t ω = if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  unfold timeProcess
  rw [Set.indicator_apply]
  by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
  · rw [ite_eq_left (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from h), ite_eq_left h]
  · rw [ite_eq_right (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from h), ite_eq_right h]

private lemma node_isStoppingTime_tauPos {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsStoppingTime 𝓕 (nodeTauPos τ) := by
  intro t
  have hEq : {ω | nodeTauPos τ ω ≤ (t : WithTop ℝ≥0)} =
      {ω | τ ω ≤ (t : WithTop ℝ≥0)} \ {ω | τ ω = 0} := by
    ext ω
    by_cases h0 : τ ω = 0
    · have hnot : ¬ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
        not_le.mpr (WithTop.coe_lt_top t)
      have hL : ¬ nodeTauPos τ ω ≤ (t : WithTop ℝ≥0) := by
        rw [show nodeTauPos τ ω = ⊤ from by simp [nodeTauPos, h0]]
        exact hnot
      exact iff_of_false hL (by simp [h0])
    · simp [nodeTauPos, h0]
  rw [hEq]
  exact (hτ t).diff (𝓕.mono zero_le _ (hτ.measurableSet_eq 0))

private lemma node_tauPos_pos (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (0 : WithTop ℝ≥0) < nodeTauPos τ ω := by
  by_cases h0 : τ ω = 0
  · simp [nodeTauPos, h0]
  · have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne zero_le (Ne.symm h0)
    simpa [nodeTauPos, h0] using hpos

private lemma node_timeProcess_tauPos_apply (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    timeProcess (nodeTauPos τ) t ω =
      timeProcess τ t ω - (if τ ω = 0 then (1 : ℝ) else 0) := by
  have hpt := node_timeProcess_apply τ t ω
  have hpp := node_timeProcess_apply (nodeTauPos τ) t ω
  by_cases h0 : τ ω = 0
  · have hnot : ¬ nodeTauPos τ ω ≤ (t : WithTop ℝ≥0) := by
      rw [show nodeTauPos τ ω = ⊤ from by simp [nodeTauPos, h0]]
      exact not_le.mpr (WithTop.coe_lt_top t)
    have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
      rw [h0]
      exact WithTop.coe_le_coe.mpr zero_le
    rw [hpt, hpp, ite_eq_left hle, ite_eq_right hnot, ite_eq_left h0]
    norm_num
  · have heq : nodeTauPos τ ω = τ ω := by simp [nodeTauPos, h0]
    rw [hpt, hpp, heq, ite_eq_right h0]
    ring

private lemma node_isStronglyPredictable_timeProcess_iff_tauPos {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (timeProcess τ) ↔
      IsStronglyPredictable 𝓕 (timeProcess (nodeTauPos τ)) := by
  have h0m : MeasurableSet[𝓕 0] {ω | τ ω = 0} := hτ.measurableSet_eq 0
  have heq : timeProcess τ =
      fun t ω => timeProcess (nodeTauPos τ) t ω +
        {ω | τ ω = 0}.indicator (fun _ : Ω => (1 : ℝ)) ω := by
    funext t ω
    have h := node_timeProcess_tauPos_apply τ t ω
    have hind : {ω : Ω | τ ω = 0}.indicator (fun _ : Ω => (1 : ℝ)) ω =
        if τ ω = 0 then (1 : ℝ) else 0 := by
      simp [Set.indicator]
    rw [hind]
    linarith
  rw [heq]
  exact (node_isStronglyPredictable_add_const_iff (𝓕 := 𝓕) h0m).symm

private lemma node_pathMeasure_zero :
    pathMeasure (fun _ : ℝ≥0 => (0 : ℝ)) = 0 := by
  have hspec := pathMeasure_spec (x := fun _ : ℝ≥0 => (0 : ℝ)) monotone_const
    (IsRightContinuous.const)
  apply Measure.measure_univ_eq_zero.mp
  rw [hspec.2.2]
  simp

/-- Integration against the counting process of `τ⁺ = τ` away from `{τ = 0}` and `⊤` on
`{τ = 0}` evaluates at `τ`. -/
private lemma node_stieltjesIntegral_timeProcess_tauPos_apply
    {V : ℝ≥0 → ℝ} (hV0 : V 0 = 0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stieltjesIntegral (fun t _ => V t) (timeProcess (nodeTauPos τ)) ω =
      stoppedValueWithTop (fun t _ => V t) (fun _ => 0) τ ω := by
  rcases hτω : τ ω with _ | a
  · have hzero : (fun t : ℝ≥0 => timeProcess (nodeTauPos τ) t ω) = fun _ => (0 : ℝ) := by
      funext t
      have htop : nodeTauPos τ ω = ⊤ := by
        rw [show nodeTauPos τ ω = if τ ω = 0 then ⊤ else τ ω from rfl, hτω]
        rfl
      have hnot : ¬ nodeTauPos τ ω ≤ (t : WithTop ℝ≥0) := by
        rw [htop]
        exact not_le.mpr (WithTop.coe_lt_top t)
      rw [node_timeProcess_apply, ite_eq_right hnot]
    have hL : stieltjesIntegral (fun t _ => V t) (timeProcess (nodeTauPos τ)) ω = 0 := by
      simp only [stieltjesIntegral, hzero, node_pathMeasure_zero]
      simp
    have hR : stoppedValueWithTop (fun t _ => V t) (fun _ => 0) τ ω = 0 := by
      unfold stoppedValueWithTop
      rw [hτω]
      rfl
    rw [hL, hR]
  · rcases eq_or_ne a 0 with rfl | ha
    · have h0τ : τ ω = 0 := hτω
      have hzero : (fun t : ℝ≥0 => timeProcess (nodeTauPos τ) t ω) = fun _ => (0 : ℝ) := by
        funext t
        have htop : nodeTauPos τ ω = ⊤ := by
          rw [show nodeTauPos τ ω = if τ ω = 0 then ⊤ else τ ω from rfl, h0τ]
          simp
        have hnot : ¬ nodeTauPos τ ω ≤ (t : WithTop ℝ≥0) := by
          rw [htop]
          exact not_le.mpr (WithTop.coe_lt_top t)
        rw [node_timeProcess_apply, ite_eq_right hnot]
      have hL : stieltjesIntegral (fun t _ => V t) (timeProcess (nodeTauPos τ)) ω = 0 := by
        simp only [stieltjesIntegral, hzero, node_pathMeasure_zero]
        simp
      have hR : stoppedValueWithTop (fun t _ => V t) (fun _ => 0) τ ω = 0 := by
        unfold stoppedValueWithTop
        rw [h0τ]
        change V 0 = 0
        exact hV0
      rw [hL, hR]
    · have hpos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha)
      have h0τ : τ ω ≠ 0 := by
        intro h; exact ha (WithTop.coe_eq_coe.mp (hτω.symm.trans h))
      have hτpos : nodeTauPos τ ω = (a : WithTop ℝ≥0) := by
        rw [show nodeTauPos τ ω = if τ ω = 0 then ⊤ else τ ω from rfl, ite_eq_right h0τ, hτω]
        rfl
      have hstep : (fun t : ℝ≥0 => timeProcess (nodeTauPos τ) t ω) =
          (Set.Ici a).indicator (fun _ : ℝ≥0 => (1 : ℝ)) := by
        funext t
        rw [node_timeProcess_apply, hτpos]
        by_cases h : a ≤ t
        · have h' : (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr h
          rw [ite_eq_left h']
          simp [Set.indicator, h]
        · have h' : ¬ (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
            intro hh; exact h (WithTop.coe_le_coe.mp hh)
          rw [ite_eq_right h']
          simp [Set.indicator, h]
      have hint : stieltjesIntegral (fun t _ => V t) (timeProcess (nodeTauPos τ)) ω =
          ∫ t, V t ∂Measure.dirac a := by
        simp only [stieltjesIntegral, hstep, pathMeasure_unit_jump hpos]
      have hR : stoppedValueWithTop (fun t _ => V t) (fun _ => 0) τ ω = V a := by
        unfold stoppedValueWithTop
        rw [hτω]
        rfl
      rw [hint, integral_dirac, hR]

private lemma node_isNatural_timeProcess_iff
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsNatural 𝓕 P (timeProcess (nodeTauPos τ)) ↔
      ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0 := by
  have hBdef : timeProcess (nodeTauPos τ) =
      fun t : ℝ≥0 => {ω | nodeTauPos τ ω ≤ (t : WithTop ℝ≥0)}.indicator
        (fun _ : Ω => (1 : ℝ)) := by
    funext t ω
    rfl
  have hind := isIncreasingProcess_indicator (𝓕 := 𝓕) (τ := nodeTauPos τ)
    (node_isStoppingTime_tauPos hτ) (node_tauPos_pos τ)
  have hinc : IsIncreasingProcess 𝓕 (timeProcess (nodeTauPos τ)) := by
    rw [hBdef]
    exact hind.1
  have hint : HasIntegrableLimit P (timeProcess (nodeTauPos τ)) := by
    rw [HasIntegrableLimit, hBdef]
    rw [hind.2]
    calc ∫⁻ ω, {ω : Ω | nodeTauPos τ ω < ⊤}.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ∂P
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : nodeTauPos τ ω < ⊤ <;> simp [Set.indicator, h]
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hpoint (M : ℝ≥0 → Ω → ℝ) (hM : IsBoundedCadlagMartingale 𝓕 P M) :
      ∀ᵐ ω ∂P,
        stieltjesIntegral (fun t ω ↦ pathJump (fun s ↦ M s ω) t)
            (timeProcess (nodeTauPos τ)) ω =
          stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω := by
    filter_upwards with ω
    exact node_stieltjesIntegral_timeProcess_tauPos_apply (pathJump_zero _) τ ω
  constructor
  · intro hNat M hM
    have h0 := hNat.integral_jump_eq_zero M hM
    rw [← integral_congr_ae (hpoint M hM)]
    exact h0
  · intro hcond
    exact ⟨hinc, hint, fun M hM => by
      rw [integral_congr_ae (hpoint M hM)]
      exact hcond M hM⟩

/-- Under `10.12`, the predictability of the time process of `τ` is equivalent to the jump
condition (iii) of Theorem 10.14. -/
private lemma node_isStronglyPredictable_timeProcess_iff_cond3
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (h1012 : ∀ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A → HasIntegrableLimit P A →
      (IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A)) :
    IsStronglyPredictable 𝓕 (timeProcess τ) ↔
      ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0 := by
  have hBdef : timeProcess (nodeTauPos τ) =
      fun t : ℝ≥0 => {ω | nodeTauPos τ ω ≤ (t : WithTop ℝ≥0)}.indicator
        (fun _ : Ω => (1 : ℝ)) := by
    funext t ω
    rfl
  have hind := isIncreasingProcess_indicator (𝓕 := 𝓕) (τ := nodeTauPos τ)
    (node_isStoppingTime_tauPos hτ) (node_tauPos_pos τ)
  have hinc : IsIncreasingProcess 𝓕 (timeProcess (nodeTauPos τ)) := by
    rw [hBdef]
    exact hind.1
  have hint : HasIntegrableLimit P (timeProcess (nodeTauPos τ)) := by
    rw [HasIntegrableLimit, hBdef, hind.2]
    calc ∫⁻ ω, {ω : Ω | nodeTauPos τ ω < ⊤}.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ∂P
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : nodeTauPos τ ω < ⊤ <;> simp [Set.indicator, h]
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  calc IsStronglyPredictable 𝓕 (timeProcess τ)
      ↔ IsStronglyPredictable 𝓕 (timeProcess (nodeTauPos τ)) :=
        node_isStronglyPredictable_timeProcess_iff_tauPos hτ
    _ ↔ IsNatural 𝓕 P (timeProcess (nodeTauPos τ)) := (h1012 _ hinc hint).symm
    _ ↔ ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0 :=
        node_isNatural_timeProcess_iff hτ

end TimeProcess

section HardPart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

set_option linter.unusedSectionVars false

/-- A stopping time is measurable for any σ-field containing all stages of the filtration. -/
private lemma node_measurable_of_isStoppingTime_le {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {m0 : MeasurableSpace Ω} (hle : ∀ t : ℝ≥0, 𝓕 t ≤ m0) :
    Measurable[m0] τ := by
  apply measurable_of_Iic
  intro x
  rcases x with _ | t
  · change MeasurableSet[m0] (τ ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0))
    have hIic : τ ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by
      ext ω
      simp
    rw [hIic]
    exact MeasurableSet.univ
  · exact hle t _ (hτ t)

private lemma node_measurable_of_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : Measurable τ :=
  node_measurable_of_isStoppingTime_le hτ 𝓕.le

open Classical in
/-- The extended exponential `e^{-τ}`, with `e^{-⊤} = 0`. -/
private noncomputable def nodeExpNeg (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω = ⊤ then 0 else Real.exp (-(((τ ω).untopD 0 : ℝ≥0) : ℝ))

private lemma nodeExpNeg_top {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω = ⊤) :
    nodeExpNeg τ ω = 0 := by
  unfold nodeExpNeg
  rw [ite_eq_left h]

private lemma nodeExpNeg_coe {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : τ ω = (t : WithTop ℝ≥0)) :
    nodeExpNeg τ ω = Real.exp (-(t : ℝ)) := by
  have hne : τ ω ≠ ⊤ := h ▸ WithTop.coe_ne_top
  unfold nodeExpNeg
  rw [ite_eq_right hne, h, WithTop.untopD_coe]

private lemma nodeExpNeg_nonneg (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    0 ≤ nodeExpNeg τ ω := by
  rcases h : τ ω with _ | t
  · rw [nodeExpNeg_top h]
  · rw [nodeExpNeg_coe h]
    exact (Real.exp_pos _).le

private lemma nodeExpNeg_le_one (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    nodeExpNeg τ ω ≤ 1 := by
  rcases h : τ ω with _ | t
  · rw [nodeExpNeg_top h]
    norm_num
  · rw [nodeExpNeg_coe h]
    calc Real.exp (-(t : ℝ)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by have := t.coe_nonneg; linarith)
      _ = 1 := Real.exp_zero

private lemma nodeExpNeg_measurable_of_measurable {m0 : MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} (hτm : Measurable[m0] τ) :
    Measurable[m0] (nodeExpNeg τ) := by
  classical
  let g : WithTop ℝ≥0 → ℝ := fun x =>
    if x = ⊤ then 0 else Real.exp (-(((x.untopD 0 : ℝ≥0) : ℝ)))
  have hg : Measurable g := by
    apply WithTop.measurable_of_measurable_comp_coe
    have hgcoe : (fun t : ℝ≥0 => g (t : WithTop ℝ≥0)) =
        fun t : ℝ≥0 => Real.exp (-(t : ℝ)) := by
      funext t
      have hne : (t : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      unfold g
      rw [ite_eq_right hne, WithTop.untopD_coe]
    rw [hgcoe]
    exact (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).measurable
  change Measurable[m0] (fun ω => g (τ ω))
  exact hg.comp hτm

private lemma nodeExpNeg_integrable {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (nodeExpNeg τ) P := by
  have hm : Measurable (nodeExpNeg τ) :=
    nodeExpNeg_measurable_of_measurable (node_measurable_of_isStoppingTime hτ)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nodeExpNeg_nonneg τ ω)]
  exact nodeExpNeg_le_one τ ω

/-- Measurability transfers across almost sure equality for a complete filtration. -/
private lemma node_measurable_of_ae_eq_of_complete (h𝓕 : 𝓕.IsCompleteFor P)
    {t : ℝ≥0} {f g : Ω → ℝ} (hf : Measurable[𝓕 t] f) (hfg : f =ᵐ[P] g) :
    Measurable[𝓕 t] g := by
  intro B hB
  have hN : P {ω | f ω ≠ g ω} = 0 := by
    have h' : ∀ᵐ ω ∂P, f ω = g ω := hfg
    simpa [ne_eq] using (ae_iff.mp h')
  have hNm : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ hN
  have hEq : g ⁻¹' B =
      (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hgB
      by_cases hfgω : f ω = g ω
      · left
        exact ⟨hfgω.symm ▸ hgB, not_not.mpr hfgω⟩
      · right
        exact ⟨hgB, hfgω⟩
    · rintro (⟨hfB, hnotne⟩ | ⟨hgB, _⟩)
      · exact (not_not.mp hnotne) ▸ hfB
      · exact hgB
  rw [hEq]
  exact ((hf hB).diff hNm).union (h𝓕.measurableSet_of_null t _
    (measure_mono_null Set.inter_subset_right hN))

/-- A bounded version of `E(e^{-τ} | 𝓕 t)`, with càdlàg paths, is a bounded martingale. -/
private lemma node_exists_cadlag_condExp_martingale (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ t, Measurable[𝓕 t] (M t)) ∧
      (∀ ω, IsCadlag fun t ↦ M t ω) ∧
      Martingale M 𝓕 P ∧
      (∀ t, M t =ᵐ[P] P[nodeExpNeg τ | 𝓕 t]) ∧
      (∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ 1) := by
  let f : Ω → ℝ := nodeExpNeg τ
  have hfint : Integrable f P := nodeExpNeg_integrable hτ
  let X : ℝ≥0 → Ω → ℝ := fun t => P[f | 𝓕 t]
  have hXmart : Martingale X 𝓕 P := by
    have : SigmaFiniteFiltration P 𝓕 := inferInstance
    simpa [X] using (martingale_condExp f 𝓕 P)
  obtain ⟨Z, hZmeas, hZcad, hZver, -⟩ :=
    (martingale_exists_isCadlag_version (𝓕 := 𝓕) (P := P) hXmart)
  have hMad : ∀ t, Measurable[𝓕 t] (Z t) := fun t =>
    node_measurable_of_ae_eq_of_complete h𝓕 (by simpa [X] using (stronglyMeasurable_condExp).measurable)
      (hZver t)
  have hZmart : Martingale Z 𝓕 P := by
    refine ⟨fun t => (hMad t).stronglyMeasurable, fun i j hij => ?_⟩
    calc P[Z j | 𝓕 i] =ᵐ[P] P[X j | 𝓕 i] := condExp_congr_ae (hZver j).symm
      _ =ᵐ[P] X i := hXmart.condExp_ae_eq hij
      _ =ᵐ[P] Z i := hZver i
  have hbound_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, |Z (Real.toNNReal (q : ℝ)) ω| ≤ 1 := by
    rw [ae_all_iff]
    intro q
    -- handle nonnegative rationals; negative rationals are 0 in toNNReal
    by_cases hq0 : 0 ≤ (q : ℝ)
    · filter_upwards [hZver (Real.toNNReal (q : ℝ)),
        condExp_nonneg (μ := P) (m := 𝓕 (Real.toNNReal (q : ℝ)))
          (Eventually.of_forall fun ω => nodeExpNeg_nonneg τ ω),
        condExp_le_nonneg_const (μ := P) (m := 𝓕 (Real.toNNReal (q : ℝ)))
          (by norm_num : (0 : ℝ) ≤ 1) (Eventually.of_forall fun ω => nodeExpNeg_le_one τ ω)]
        with ω h1 h2 h3
      have hX : X (Real.toNNReal (q : ℝ)) ω = P[f | 𝓕 (Real.toNNReal (q : ℝ))] ω := rfl
      have hZeq : Z (Real.toNNReal (q : ℝ)) ω = X (Real.toNNReal (q : ℝ)) ω := h1.symm
      rw [hZeq, hX, abs_of_nonneg h2]
      exact h3
    · have hqneg : Real.toNNReal (q : ℝ) = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hq0)
      rw [hqneg]
      filter_upwards [hZver 0,
        condExp_nonneg (μ := P) (m := 𝓕 0)
          (Eventually.of_forall fun ω => nodeExpNeg_nonneg τ ω),
        condExp_le_nonneg_const (μ := P) (m := 𝓕 0)
          (by norm_num : (0 : ℝ) ≤ 1) (Eventually.of_forall fun ω => nodeExpNeg_le_one τ ω)]
        with ω h1 h2 h3
      have hZeq : Z 0 ω = X 0 ω := h1.symm
      rw [hZeq, abs_of_nonneg (by simpa [X] using h2)]
      simpa [X] using h3
  have hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Z t ω| ≤ 1 := by
    filter_upwards [hbound_rat] with ω hrat
    intro t
    -- choose rationals s_n ∈ (t, t + 1/(n+1))
    have hexists : ∀ n : ℕ, ∃ r : ℚ, t < Real.toNNReal (r : ℝ) ∧
        Real.toNNReal (r : ℝ) < t + 1 / ((n : ℝ≥0) + 1) := by
      intro n
      have htle : (t : ℝ) < (t : ℝ) + (1 / (((n : ℝ≥0) + 1) : ℝ)) := by
        have hpos : (0 : ℝ) < 1 / (((n : ℝ≥0) + 1) : ℝ) := by positivity
        linarith
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn htle
      refine ⟨r, ?_, ?_⟩
      · have hnonneg : 0 ≤ (r : ℝ) := le_trans (NNReal.coe_nonneg t) hr1.le
        rw [Real.toNNReal_of_nonneg hnonneg, ← NNReal.coe_lt_coe]
        exact_mod_cast hr1
      · have hnonneg : 0 ≤ (r : ℝ) := le_trans (NNReal.coe_nonneg t) hr1.le
        rw [Real.toNNReal_of_nonneg hnonneg, ← NNReal.coe_lt_coe]
        have hcast : ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) =
            (t : ℝ) + 1 / (((n : ℝ≥0) + 1) : ℝ) := by
          push_cast
          ring
        rw [hcast]
        exact hr2
    choose r hrgt hrlt using hexists
    have hrtend : Tendsto (fun n : ℕ => Real.toNNReal (r n : ℝ)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => (hrgt n).le) (fun n => (hrlt n).le)
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa using (tendsto_const_nhds (x := t)).add h1
    have hmem : Tendsto (fun n : ℕ => Real.toNNReal (r n : ℝ)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hrtend, Filter.Eventually.of_forall fun n => hrgt n⟩
    have hvals : Tendsto (fun n : ℕ => |Z (Real.toNNReal (r n : ℝ)) ω|) atTop (𝓝 (|Z t ω|)) := by
      have h1 : Tendsto (fun n : ℕ => Z (Real.toNNReal (r n : ℝ)) ω) atTop (𝓝 (Z t ω)) := by
        simpa [Function.comp_def] using ((hZcad ω).isRightContinuous t).tendsto.comp hmem
      simpa [Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp h1)
    exact le_of_tendsto hvals (Filter.Eventually.of_forall fun n : ℕ => hrat (r n))
  exact ⟨Z, hMad, hZcad, hZmart, fun t => (hZver t).symm, hbound⟩

/-- The deterministic path `t ↦ min (τ ω) t` is measurable at time `t`. -/
private lemma node_min_const_measurable {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => min (τ ω) (t : WithTop ℝ≥0) := by
  apply measurable_of_Iic
  intro x
  cases x with
  | top =>
      change MeasurableSet[𝓕 t] {ω | min (τ ω) (t : WithTop ℝ≥0) ≤ ⊤}
      have hEq : {ω | min (τ ω) (t : WithTop ℝ≥0) ≤ ⊤} = Set.univ := by
        ext ω
        simp
      rw [hEq]
      exact MeasurableSet.univ
  | coe s =>
      change MeasurableSet[𝓕 t]
        {ω | min (τ ω) (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
      by_cases hst : t ≤ s
      · have hEq : {ω | min (τ ω) (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr hst)
        rw [hEq]
        exact MeasurableSet.univ
      · have hlt : s < t := lt_of_not_ge hst
        have hEq : {ω | min (τ ω) (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
            {ω | τ ω ≤ (s : WithTop ℝ≥0)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, min_le_iff, WithTop.coe_le_coe]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd h hlt.not_ge
          · intro h
            exact Or.inl h
        rw [hEq]
        exact 𝓕.mono hlt.le _ (hτ.measurableSet_le s)

/-- The decreasing process `Y_t = e^{-(τ ∧ t)}`. -/
private noncomputable def nodeY (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-((((min (τ ω) (t : WithTop ℝ≥0)).untopD 0 : ℝ≥0)) : ℝ))

private lemma nodeY_top {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω = ⊤) (t : ℝ≥0) :
    nodeY τ t ω = Real.exp (-(t : ℝ)) := by
  unfold nodeY
  rw [h]
  have hm : min (⊤ : WithTop ℝ≥0) (t : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_right le_top
  rw [hm, WithTop.untopD_coe]

private lemma nodeY_coe {τ : Ω → WithTop ℝ≥0} {ω : Ω} {a : ℝ≥0} (h : τ ω = (a : WithTop ℝ≥0))
    (t : ℝ≥0) :
    nodeY τ t ω = Real.exp (-((min a t : ℝ≥0) : ℝ)) := by
  unfold nodeY
  rw [h]
  have hm : min (a : WithTop ℝ≥0) (t : WithTop ℝ≥0) = ((min a t : ℝ≥0) : WithTop ℝ≥0) := by simp
  rw [hm, WithTop.untopD_coe]

private lemma nodeY_pos (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 < nodeY τ t ω := by
  unfold nodeY
  exact Real.exp_pos _

private lemma nodeY_le_one (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    nodeY τ t ω ≤ 1 := by
  let a : ℝ≥0 := (min (τ ω) (t : WithTop ℝ≥0)).untopD 0
  change Real.exp (-(a : ℝ)) ≤ 1
  have hnonneg : (0 : ℝ) ≤ (a : ℝ) := a.coe_nonneg
  calc Real.exp (-(a : ℝ)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma nodeY_mono_time {τ : Ω → WithTop ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    nodeY τ t ω ≤ nodeY τ s ω := by
  cases h : τ ω with
  | top =>
      rw [nodeY_top h, nodeY_top h]
      exact Real.exp_le_exp.mpr (by
        have h' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
        linarith)
  | coe a =>
      rw [nodeY_coe h, nodeY_coe h]
      apply Real.exp_le_exp.mpr
      have hmin : min a s ≤ min a t := min_le_min_left a hst
      have h' : ((min a s : ℝ≥0) : ℝ) ≤ ((min a t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hmin
      linarith

private lemma nodeExpNeg_le_nodeY (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    nodeExpNeg τ ω ≤ nodeY τ t ω := by
  cases h : τ ω with
  | top =>
      rw [nodeExpNeg_top h, nodeY_top h]
      exact (Real.exp_pos _).le
  | coe a =>
      rw [nodeExpNeg_coe h, nodeY_coe h]
      apply Real.exp_le_exp.mpr
      have hcoe : ((min a t : ℝ≥0) : ℝ) ≤ (a : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
      linarith

private lemma nodeY_measurable {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] (nodeY τ t) := by
  have hmin := node_min_const_measurable hτ t
  let g : WithTop ℝ≥0 → ℝ := fun x => Real.exp (-(((x.untopD 0 : ℝ≥0) : ℝ)))
  have hg : Measurable g := by
    have h1 : Measurable (fun x : WithTop ℝ≥0 => x.untopD 0) := WithTop.measurable_untopD 0
    have h2 : Measurable fun x : ℝ≥0 => (x : ℝ) := NNReal.continuous_coe.measurable
    have h3 : Measurable fun y : ℝ => Real.exp (-y) :=
      Real.measurable_exp.comp measurable_neg
    exact h3.comp (h2.comp h1)
  have heq : nodeY τ t = g ∘ fun ω => min (τ ω) (t : WithTop ℝ≥0) := rfl
  rw [heq]
  exact hg.comp hmin

private lemma nodeY_continuous (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous fun t : ℝ≥0 => nodeY τ t ω := by
  cases h : τ ω with
  | top =>
      have hfun : (fun t : ℝ≥0 => nodeY τ t ω) = fun t : ℝ≥0 => Real.exp (-(t : ℝ)) := by
        funext t
        exact nodeY_top h t
      rw [hfun]
      exact Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)
  | coe a =>
      have hfun : (fun t : ℝ≥0 => nodeY τ t ω) =
          fun t : ℝ≥0 => Real.exp (-((min a t : ℝ≥0) : ℝ)) := by
        funext t
        exact nodeY_coe h t
      rw [hfun]
      have hmin : Continuous fun t : ℝ≥0 => (min a t : ℝ≥0) := continuous_const.min continuous_id
      exact Real.continuous_exp.comp (continuous_neg.comp (NNReal.continuous_coe.comp hmin))

private lemma nodeY_integrable {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Integrable (nodeY τ t) P := by
  have hm : Measurable (nodeY τ t) :=
    (nodeY_measurable hτ t).mono (𝓕.le t) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (nodeY_pos τ t ω))]
  exact nodeY_le_one τ t ω

/-- The nonnegative supermartingale `X_t = e^{-(τ ∧ t)} - E(e^{-τ} | 𝓕 t)`. -/
private noncomputable def nodeX (τ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ := nodeY τ t ω - M t ω

private lemma nodeX_supermartingale {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) :
    Supermartingale (nodeX τ M) 𝓕 P := by
  have hYint : ∀ t, Integrable (nodeY τ t) P := nodeY_integrable hτ
  have hYmeas : ∀ t, Measurable[𝓕 t] (nodeY τ t) := nodeY_measurable hτ
  have hMint : ∀ t, Integrable (M t) P := fun t => hM.integrable t
  have hXint : ∀ t, Integrable (nodeX τ M t) P := fun t => (hYint t).sub (hMint t)
  refine ⟨?_, ?_, hXint⟩
  · intro t
    exact ((hYmeas t).stronglyMeasurable).sub (hM.stronglyAdapted t)
  · intro s t hst
    have hYcond : P[nodeY τ t | 𝓕 s] ≤ᵐ[P] nodeY τ s := by
      have hleY : nodeY τ t ≤ᵐ[P] nodeY τ s :=
        Eventually.of_forall fun ω => nodeY_mono_time hst ω
      have hmono := condExp_mono (μ := P) (m := 𝓕 s) (hYint t) (hYint s) hleY
      have hself : P[nodeY τ s | 𝓕 s] = nodeY τ s :=
        condExp_of_stronglyMeasurable (𝓕.le s) (hYmeas s).stronglyMeasurable (hYint s)
      filter_upwards [hmono] with ω h1
      rwa [hself] at h1
    have hsub : P[nodeX τ M t | 𝓕 s] =ᵐ[P] P[nodeY τ t | 𝓕 s] - P[M t | 𝓕 s] := by
      change P[(fun ω => nodeY τ t ω - M t ω) | 𝓕 s] =ᵐ[P] _
      exact condExp_sub (hYint t) (hMint t) (𝓕 s)
    have hMcond' : P[M t | 𝓕 s] =ᵐ[P] M s := hM.condExp_ae_eq hst
    filter_upwards [hsub, hYcond, hMcond'] with ω h1 h2 h3
    rw [h1]
    change P[nodeY τ t | 𝓕 s] ω - P[M t | 𝓕 s] ω ≤ nodeX τ M s ω
    rw [h3]
    change P[nodeY τ t | 𝓕 s] ω - M s ω ≤ nodeY τ s ω - M s ω
    exact sub_le_sub_right h2 (M s ω)

private lemma nodeX_nonneg {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hMcond : ∀ t, M t =ᵐ[P] P[nodeExpNeg τ | 𝓕 t]) :
    ∀ t, 0 ≤ᵐ[P] nodeX τ M t := by
  intro t
  have hMle : M t ≤ᵐ[P] nodeY τ t := by
    have hcond : P[nodeExpNeg τ | 𝓕 t] ≤ᵐ[P] nodeY τ t := by
      have hle : nodeExpNeg τ ≤ᵐ[P] nodeY τ t :=
        Eventually.of_forall fun ω => nodeExpNeg_le_nodeY τ t ω
      have hmono := condExp_mono (μ := P) (m := 𝓕 t)
        (nodeExpNeg_integrable hτ) (nodeY_integrable hτ t) hle
      have hself : P[nodeY τ t | 𝓕 t] = nodeY τ t :=
        condExp_of_stronglyMeasurable (𝓕.le t) (nodeY_measurable hτ t).stronglyMeasurable
          (nodeY_integrable hτ t)
      filter_upwards [hmono] with ω h1
      rwa [hself] at h1
    filter_upwards [hMcond t, hcond] with ω h1 h2
    rw [h1]
    exact h2
  filter_upwards [hMle] with ω hle
  change 0 ≤ nodeY τ t ω - M t ω
  exact sub_nonneg.mpr hle

private lemma nodeX_cadlag {τ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hMcadlag : ∀ ω, IsCadlag fun t => M t ω) (ω : Ω) :
    IsCadlag fun t => nodeX τ M t ω := by
  have hYcad : IsCadlag fun t : ℝ≥0 => nodeY τ t ω :=
    (nodeY_continuous τ ω).isCadlag
  exact hYcad.sub (hMcadlag ω)

private lemma node_abs_posPart_le (x : ℝ) : |x⁺| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_eq_self.mpr hx, abs_of_nonneg hx]
  · rw [posPart_eq_zero.mpr hx, abs_zero]
    exact abs_nonneg x

private lemma node_exists_rat_gt_tendsto (t : ℝ≥0) :
    ∃ r : ℕ → ℚ, (∀ n, t < Real.toNNReal (r n : ℝ)) ∧
      Tendsto (fun n : ℕ => Real.toNNReal (r n : ℝ)) atTop (𝓝 t) := by
  have hex : ∀ n : ℕ, ∃ r : ℚ, t < Real.toNNReal (r : ℝ) ∧
      Real.toNNReal (r : ℝ) < t + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    have htle : (t : ℝ) < (t : ℝ) + (1 / (((n : ℝ≥0) + 1) : ℝ)) := by
      have hpos : (0 : ℝ) < 1 / (((n : ℝ≥0) + 1) : ℝ) := by positivity
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn htle
    refine ⟨r, ?_, ?_⟩
    · have hnonneg : 0 ≤ (r : ℝ) := le_trans (NNReal.coe_nonneg t) hr1.le
      rw [Real.toNNReal_of_nonneg hnonneg, ← NNReal.coe_lt_coe]
      exact_mod_cast hr1
    · have hnonneg : 0 ≤ (r : ℝ) := le_trans (NNReal.coe_nonneg t) hr1.le
      rw [Real.toNNReal_of_nonneg hnonneg, ← NNReal.coe_lt_coe]
      have hcast : ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) =
          (t : ℝ) + 1 / (((n : ℝ≥0) + 1) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact hr2
  choose r hrgt hrlt using hex
  refine ⟨r, hrgt, ?_⟩
  apply NNReal.tendsto_coe.mp
  have hup : Tendsto (fun n : ℕ => (t : ℝ) + 1 / (((n : ℝ≥0) + 1) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (t : ℝ))) hup
    (fun n => (NNReal.coe_le_coe.mpr (hrgt n).le)) (fun n => ?_)
  have hlt := NNReal.coe_lt_coe.mpr (hrlt n)
  have hcast : ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) =
      (t : ℝ) + 1 / (((n : ℝ≥0) + 1) : ℝ) := by
    push_cast
    ring
  linarith

private lemma node_exists_rat_lt_tendsto (t : ℝ≥0) (ht : 0 < t) :
    ∃ r : ℕ → ℚ, (∀ n, Real.toNNReal (r n : ℝ) < t) ∧
      Tendsto (fun n : ℕ => Real.toNNReal (r n : ℝ)) atTop (𝓝 t) := by
  have hex : ∀ n : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧
      Real.toNNReal (r : ℝ) < t ∧ (t : ℝ) - 1 / (((n : ℕ) : ℝ) + 1) < (r : ℝ) := by
    intro n
    let lo : ℝ := max 0 ((t : ℝ) - 1 / (((n : ℕ) : ℝ) + 1))
    have hlo_lt : lo < (t : ℝ) := by
      refine max_lt ?_ ?_
      · exact NNReal.coe_lt_coe.mpr ht
      · have hpos : (0 : ℝ) < 1 / (((n : ℕ) : ℝ) + 1) := by positivity
        linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlo_lt
    have hnonneg : 0 ≤ (r : ℝ) := le_trans (le_max_left _ _) hr1.le
    refine ⟨r, hnonneg, ?_, ?_⟩
    · rw [Real.toNNReal_of_nonneg hnonneg, ← NNReal.coe_lt_coe]
      exact_mod_cast hr2
    · exact (le_max_right _ _).trans_lt hr1
  choose r hrnonneg hrlt hrlow using hex
  refine ⟨r, hrlt, ?_⟩
  apply NNReal.tendsto_coe.mp
  have hr_eq : ∀ n, (Real.toNNReal (r n : ℝ) : ℝ) = (r n : ℝ) :=
    fun n => Real.coe_toNNReal _ (hrnonneg n)
  have hlt_real : ∀ n, (r n : ℝ) < (t : ℝ) := by
    intro n
    have h := NNReal.coe_lt_coe.mpr (hrlt n)
    simpa [hr_eq n] using h
  have hlow : Tendsto (fun n : ℕ => (t : ℝ) - 1 / (((n : ℕ) : ℝ) + 1)) atTop
      (𝓝 (t : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub h1
  have hreal : Tendsto (fun n : ℕ => (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow
      (tendsto_const_nhds (x := (t : ℝ)))
      (fun n => (hrlow n).le) (fun n => (hlt_real n).le)
  refine hreal.congr' ?_
  filter_upwards with n
  exact (hr_eq n).symm

private lemma node_nonneg_all_of_cadlag_of_rat_nonneg {f : ℝ≥0 → ℝ} (hcad : IsCadlag f)
    (hrat : ∀ q : ℚ, 0 ≤ f (Real.toNNReal (q : ℝ))) :
    (∀ t : ℝ≥0, 0 ≤ f t) ∧ (∀ t : ℝ≥0, 0 ≤ Function.leftLim f t) := by
  constructor
  · intro t
    obtain ⟨r, hgt, htend⟩ := node_exists_rat_gt_tendsto t
    have h1 : Tendsto (fun n : ℕ => f (Real.toNNReal (r n : ℝ))) atTop (𝓝 (f t)) := by
      have hc : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
        (hcad.isRightContinuous t).tendsto
      exact hc.comp (tendsto_nhdsWithin_iff.2 ⟨htend, Filter.Eventually.of_forall hgt⟩)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds h1 (fun n => hrat (r n))
  · intro t
    by_cases ht : t = 0
    · subst t
      have hleft0 : Function.leftLim f 0 = f 0 := by
        apply leftLim_eq_of_isBot
        intro b
        exact bot_le
      rw [hleft0]
      have h0 : Real.toNNReal ((0 : ℚ) : ℝ) = 0 := by
        rw [show ((0 : ℚ) : ℝ) = 0 by norm_num, Real.toNNReal_zero]
      simpa [h0] using hrat 0
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      obtain ⟨r, hlt, htend⟩ := node_exists_rat_lt_tendsto t htpos
      have h1 : Tendsto (fun n : ℕ => f (Real.toNNReal (r n : ℝ))) atTop
          (𝓝 (Function.leftLim f t)) := by
        have hc : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) :=
          hcad.tendsto_nhdsLT_leftLim t
        exact hc.comp (tendsto_nhdsWithin_iff.2 ⟨htend, Filter.Eventually.of_forall hlt⟩)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds h1 (fun n => hrat (r n))

private lemma node_measurable_uncurry_of_isRightContinuous {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s => f s ω) :
    Measurable fun p : Set.Iic t × Ω => f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s => ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k => Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ => rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω => f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω => f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n =>
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω => (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k => f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k => c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := s)) ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s => f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

private lemma node_isProgressive_of_adapted_isRightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t => X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  exact node_measurable_uncurry_of_isRightContinuous
    (fun s hs => (hX s).mono (𝓕.mono hs) le_rfl) hrc

private lemma node_measurable_leftLim_apply {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hcad : ∀ ω, IsCadlag fun t => X t ω) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => Function.leftLim (fun s => X s ω) t := by
  let m : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) + 1
  let L : ℕ → ℝ≥0 := fun n => ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) / m n
  have hm : ∀ n, (0 : ℝ≥0) < m n := fun n => by positivity
  have hLle (n : ℕ) : L n ≤ t := by
    by_cases hpos : 0 < Nat.ceil (m n * t)
    · have hceil : (Nat.ceil (m n * t) : ℝ≥0) < m n * t + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsub : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) + 1 =
          (Nat.ceil (m n * t) : ℝ≥0) := by
        have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
          Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
        exact_mod_cast hnat
      have hlt : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) < m n * t := by
        have := hceil
        rw [← hsub] at this
        exact (add_lt_add_iff_right (1 : ℝ≥0)).mp this
      dsimp only [L]
      rw [div_le_iff₀ (hm n)]
      exact (hlt.trans_eq (mul_comm (m n) t)).le
    · have hceil0 : Nat.ceil (m n * t) = 0 := Nat.eq_zero_of_not_pos hpos
      have ht0 : t = 0 := by
        by_contra ht
        have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
        exact hpos (Nat.ceil_pos.mpr (mul_pos (hm n) htpos))
      subst t
      simp [L]
  have hLlt (n : ℕ) (ht : 0 < t) : L n < t := by
    have hceil_pos : 0 < Nat.ceil (m n * t) := Nat.ceil_pos.mpr (mul_pos (hm n) ht)
    have hceil : (Nat.ceil (m n * t) : ℝ≥0) < m n * t + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsub : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) + 1 =
        (Nat.ceil (m n * t) : ℝ≥0) := by
      have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
        Nat.sub_add_cancel (Nat.succ_le_of_lt hceil_pos)
      exact_mod_cast hnat
    have hlt : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) < m n * t := by
      have := hceil
      rw [← hsub] at this
      exact (add_lt_add_iff_right (1 : ℝ≥0)).mp this
    dsimp only [L]
    rw [div_lt_iff₀ (hm n)]
    exact hlt.trans_eq (mul_comm (m n) t)
  have hLlow (n : ℕ) : t - 1 / m n ≤ L n := by
    rw [tsub_le_iff_right]
    by_cases hpos : 0 < Nat.ceil (m n * t)
    · have hle_t : t ≤ (Nat.ceil (m n * t) : ℝ≥0) / m n := by
        rw [le_div_iff₀ (hm n), mul_comm t]
        exact_mod_cast Nat.le_ceil (m n * t)
      have hadd : L n + 1 / m n = (Nat.ceil (m n * t) : ℝ≥0) / m n := by
        dsimp only [L]
        rw [← add_div]
        congr 1
        have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
          Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
        exact_mod_cast hnat
      rw [hadd]
      exact hle_t
    · have ht0 : t = 0 := by
        by_contra ht
        have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
        exact hpos (Nat.ceil_pos.mpr (mul_pos (hm n) htpos))
      subst t
      simp [L]
  have hLtend : Tendsto L atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => hLlow n) (fun n => hLle n)
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / m n) atTop (𝓝 0) := by
      simpa [m] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    simpa using (tendsto_const_nhds (x := t)).sub h1
  have hmeas_n (n : ℕ) : Measurable[𝓕 t] (fun ω => X (L n) ω) :=
    (hX (L n)).mono (𝓕.mono (hLle n)) le_rfl
  have hlim : ∀ ω, Tendsto (fun n : ℕ => X (L n) ω) atTop
      (𝓝 (Function.leftLim (fun s => X s ω) t)) := by
    intro ω
    by_cases ht : t = 0
    · subst t
      have hL0 : ∀ n, L n = 0 := by
        intro n
        dsimp only [L]
        have hceil : Nat.ceil (m n * 0) = 0 := by simp
        simp
      have hleft0 : Function.leftLim (fun s => X s ω) 0 = X 0 ω := by
        apply leftLim_eq_of_isBot
        intro b
        exact bot_le
      have hfun : (fun n : ℕ => X (L n) ω) =
          fun _ => Function.leftLim (fun s => X s ω) 0 := by
        funext n
        rw [hL0 n, hleft0]
      rw [hfun]
      exact tendsto_const_nhds
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      exact ((hcad ω).tendsto_nhdsLT_leftLim t).comp
        (tendsto_nhdsWithin_iff.2 ⟨hLtend, Filter.Eventually.of_forall fun n => hLlt n htpos⟩)
  exact @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _
    (fun n : ℕ => fun ω : Ω => X (L n) ω)
    (fun ω : Ω => Function.leftLim (fun s => X s ω) t)
    hmeas_n (tendsto_pi_nhds.2 hlim)

private lemma node_isStronglyPredictable_leftLim {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hcad : ∀ ω, IsCadlag fun t => X t ω) :
    IsStronglyPredictable 𝓕 (fun t ω => Function.leftLim (fun s => X s ω) t) := by
  have hstrong : StronglyAdapted 𝓕 (fun t ω => Function.leftLim (fun s => X s ω) t) :=
    fun t => (node_measurable_leftLim_apply hX hcad t).stronglyMeasurable
  have hlc : ∀ ω, IsLeftContinuous fun t => Function.leftLim (fun s => X s ω) t := by
    intro ω t
    exact continuousWithinAt_Iio_iff_Iic.mpr
      (continuousWithinAt_leftLim_Iic ((hcad ω).tendsto_nhdsLT_leftLim t))
  exact isStronglyPredictable_of_isLeftContinuous hstrong hlc

private lemma node_leftLim_sub {Y M : ℝ≥0 → ℝ} (hY : Continuous Y) (hM : IsCadlag M) (t : ℝ≥0) :
    Function.leftLim (fun s => Y s - M s) t = Y t - Function.leftLim M t := by
  by_cases ht : t = 0
  · subst t
    have hleft1 : Function.leftLim (fun s => Y s - M s) 0 = Y 0 - M 0 := by
      apply leftLim_eq_of_isBot
      intro b
      exact bot_le
    have hleft2 : Function.leftLim M 0 = M 0 := by
      apply leftLim_eq_of_isBot
      intro b
      exact bot_le
    rw [hleft1, hleft2]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hYtend : Tendsto Y (𝓝[<] t) (𝓝 (Y t)) :=
      hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hMtend : Tendsto M (𝓝[<] t) (𝓝 (Function.leftLim M t)) :=
      hM.tendsto_nhdsLT_leftLim t
    exact leftLim_eq_of_tendsto (h := hne) (hYtend.sub hMtend)

private lemma node_abs_leftLim_le_of_bound {f : ℝ≥0 → ℝ} (hcad : IsCadlag f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) : ∀ t, |Function.leftLim f t| ≤ C := by
  intro t
  by_cases ht : t = 0
  · subst t
    have hleft0 : Function.leftLim f 0 = f 0 := by
      apply leftLim_eq_of_isBot
      intro b
      exact bot_le
    rw [hleft0]
    exact hC 0
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend := hcad.tendsto_nhdsLT_leftLim t
    have hLle : Function.leftLim f t ≤ C := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      exact (abs_le.mp (hC s)).2
    have hnegLle : -Function.leftLim f t ≤ C := by
      refine le_of_tendsto htend.neg ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      have := (abs_le.mp (hC s)).1
      linarith
    rw [abs_le]
    exact ⟨by linarith, hLle⟩

private lemma nodeExpNeg_le_of_le {σ τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω ≤ τ ω) :
    nodeExpNeg τ ω ≤ nodeExpNeg σ ω := by
  cases hσ : σ ω with
  | top =>
      have hτ : τ ω = ⊤ := le_antisymm le_top (hσ ▸ h)
      rw [nodeExpNeg_top hτ, nodeExpNeg_top hσ]
  | coe a =>
      cases hτ : τ ω with
      | top =>
          rw [nodeExpNeg_top hτ, nodeExpNeg_coe hσ]
          exact (Real.exp_pos _).le
      | coe b =>
          have hab : a ≤ b := WithTop.coe_le_coe.mp (by simpa [hσ, hτ] using h)
          rw [nodeExpNeg_coe hσ, nodeExpNeg_coe hτ]
          apply Real.exp_le_exp.mpr
          have h' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
          linarith

private lemma nodeExpNeg_eq_iff {σ τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    nodeExpNeg σ ω = nodeExpNeg τ ω ↔ σ ω = τ ω := by
  constructor
  · intro h
    cases hσ : σ ω with
    | top =>
        cases hτ : τ ω with
        | top => rfl
        | coe b =>
            rw [nodeExpNeg_top hσ, nodeExpNeg_coe hτ] at h
            have := Real.exp_pos (-(b : ℝ))
            linarith
    | coe a =>
        cases hτ : τ ω with
        | top =>
            rw [nodeExpNeg_top hτ, nodeExpNeg_coe hσ] at h
            have := Real.exp_pos (-(a : ℝ))
            linarith
        | coe b =>
            rw [nodeExpNeg_coe hσ, nodeExpNeg_coe hτ] at h
            have hab : a = b := by
              have hexp := Real.exp_injective h
              have h' : (a : ℝ) = (b : ℝ) := by linarith
              exact NNReal.coe_injective h'
            rw [hab]
  · intro h
    unfold nodeExpNeg
    rw [h]

private lemma node_isStoppingTime_top :
    IsStoppingTime 𝓕 (fun _ : Ω => (⊤ : WithTop ℝ≥0)) := by
  intro t
  have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr (WithTop.coe_lt_top t)
  rw [hset]
  exact @MeasurableSet.empty Ω (𝓕 t)

private lemma node_hittingPos_eq_zero_of_eq_zero {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ t : ℝ≥0, X t ω = 0) :
    hittingPos (fun t ω => X t ω) (Set.Iio ε) ω = 0 := by
  unfold hittingPos
  apply sInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    exact bot_le
  · intro y hy
    cases y with
    | top =>
        refine ⟨((1 : ℝ≥0) : WithTop ℝ≥0), ?_, ?_⟩
        · refine ⟨1, ⟨by norm_num, ?_⟩, rfl⟩
          change X 1 ω < ε
          rw [hX 1]
          exact hε
        · simp
    | coe y0 =>
        have hy0 : 0 < y0 := WithTop.coe_lt_coe.mp (by simpa using hy)
        refine ⟨(((y0 / 2 : ℝ≥0) : WithTop ℝ≥0)), ?_, ?_⟩
        · refine ⟨y0 / 2, ⟨by positivity, ?_⟩, rfl⟩
          change X (y0 / 2) ω < ε
          rw [hX]
          exact hε
        · rw [WithTop.coe_lt_coe]
          exact half_lt_self hy0

private lemma node_exists_lt_of_tendsto_left_zero {f : ℝ≥0 → ℝ} {a : ℝ≥0} (htpos : 0 < a)
    (ht : Tendsto f (𝓝[<] a) (𝓝 (0 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ≥0, 0 < s ∧ s < a ∧ f s < ε := by
  have hmem : {s : ℝ≥0 | f s < ε} ∈ 𝓝[<] a := ht.eventually (Iio_mem_nhds hε)
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htpos).mp hmem
  let lo : ℝ≥0 := max l 0
  have hlo_lt : lo < a := max_lt hl htpos
  let s : ℝ≥0 := (lo + a) / 2
  have hs_gt : lo < s := by
    rw [← NNReal.coe_lt_coe]
    have hlo : (lo : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hlo_lt
    show (lo : ℝ) < (((lo + a) / 2 : ℝ≥0) : ℝ)
    push_cast
    linarith
  have hs_lt : s < a := by
    rw [← NNReal.coe_lt_coe]
    have hlo : (lo : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hlo_lt
    show (((lo + a) / 2 : ℝ≥0) : ℝ) < (a : ℝ)
    push_cast
    linarith
  refine ⟨s, lt_of_le_of_lt (le_max_right _ _) hs_gt, hs_lt, hsub ⟨?_, hs_lt⟩⟩
  exact lt_of_le_of_lt (le_max_left _ _) hs_gt

private lemma node_eventually_gt_left_of_tendsto {f : ℝ≥0 → ℝ} {a : ℝ≥0} {L c : ℝ}
    (ha : 0 < a) (ht : Tendsto f (𝓝[<] a) (𝓝 L)) (hc : c < L) :
    ∃ l : ℝ≥0, l < a ∧ ∀ t : ℝ≥0, l < t → t < a → c < f t := by
  have hmem : {t : ℝ≥0 | c < f t} ∈ 𝓝[<] a := ht.eventually (Ioi_mem_nhds hc)
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ha).mp hmem
  exact ⟨l, hl, fun t hlt hta => hsub ⟨hlt, hta⟩⟩

private lemma node_eventually_gt_right_of_tendsto {f : ℝ≥0 → ℝ} {a : ℝ≥0} {K c : ℝ}
    (ht : Tendsto f (𝓝[>] a) (𝓝 K)) (hc : c < K) :
    ∃ u : ℝ≥0, a < u ∧ ∀ t : ℝ≥0, a < t → t < u → c < f t := by
  have hmem : {t : ℝ≥0 | c < f t} ∈ 𝓝[>] a := ht.eventually (Ioi_mem_nhds hc)
  obtain ⟨u, hu, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one a)).mp hmem
  exact ⟨u, hu, fun t hat htu => hsub ⟨hat, htu⟩⟩

private noncomputable def nodePathHittingPos (X : ℝ≥0 → ℝ) (B : Set ℝ) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ X t ∈ B})

private lemma node_pathHittingPos_eq_zero_of_eq_zero {X : ℝ≥0 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ t : ℝ≥0, X t = 0) :
    nodePathHittingPos X (Set.Iio ε) = 0 := by
  unfold nodePathHittingPos
  apply sInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    exact bot_le
  · intro y hy
    cases y with
    | top =>
        refine ⟨((1 : ℝ≥0) : WithTop ℝ≥0), ?_, ?_⟩
        · refine ⟨1, ⟨by norm_num, ?_⟩, rfl⟩
          change X 1 < ε
          rw [hX 1]
          exact hε
        · simp
    | coe y0 =>
        have hy0 : 0 < y0 := WithTop.coe_lt_coe.mp (by simpa using hy)
        refine ⟨(((y0 / 2 : ℝ≥0) : WithTop ℝ≥0)), ?_, ?_⟩
        · refine ⟨y0 / 2, ⟨by positivity, ?_⟩, rfl⟩
          change X (y0 / 2) < ε
          rw [hX]
          exact hε
        · rw [WithTop.coe_lt_coe]
          exact half_lt_self hy0

private lemma node_path_announces {X : ℝ≥0 → ℝ} {τ : WithTop ℝ≥0} (hcad : IsCadlag X)
    (hpos : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → 0 < X t ∧ 0 < Function.leftLim X t)
    (hzero : ∀ t : ℝ≥0, τ ≤ (t : WithTop ℝ≥0) → X t = 0)
    (hleft_tau : ∀ t : ℝ≥0, 0 < t → τ = (t : WithTop ℝ≥0) → Function.leftLim X t = 0)
    (hlim_inf : τ = ⊤ → Tendsto (fun n : ℕ => X (n : ℝ≥0)) atTop (𝓝 (0 : ℝ)))
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hεanti : Antitone ε)
    (hεtend : Tendsto ε atTop (𝓝 (0 : ℝ))) :
    let ρ : ℕ → WithTop ℝ≥0 := fun n => nodePathHittingPos X (Set.Iio (ε n))
    Monotone ρ ∧ (∀ n, ρ n ≤ τ) ∧ Tendsto ρ atTop (𝓝 τ) ∧ (0 < τ → ∀ n, ρ n < τ) := by
  intro ρ
  have hmono : Monotone ρ := by
    intro m n hmn
    dsimp only [ρ]
    unfold nodePathHittingPos
    refine sInf_le_sInf ?_
    rintro y ⟨t, ht, rfl⟩
    refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
    exact lt_of_lt_of_le ht.2 (hεanti hmn)
  have hle : ∀ n, ρ n ≤ τ := by
    intro n
    by_cases hτ0 : τ = 0
    · subst τ
      have hX0 : ∀ t : ℝ≥0, X t = 0 := fun t => hzero t bot_le
      dsimp only [ρ]
      rw [node_pathHittingPos_eq_zero_of_eq_zero (hεpos n) hX0]
    · cases τ with
      | top => exact le_top
      | coe t =>
          have htne : t ≠ 0 := by
            intro ht0
            apply hτ0
            simp [ht0]
          have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm htne)
          have hXt : X t = 0 := hzero t le_rfl
          dsimp only [ρ]
          unfold nodePathHittingPos
          refine sInf_le ?_
          exact ⟨t, ⟨htpos, by rw [hXt]; exact hεpos n⟩, rfl⟩
  have hlt : 0 < τ → ∀ n, ρ n < τ := by
    intro hτpos n
    cases τ with
    | top =>
        have hlim := hlim_inf rfl
        have hev : ∀ᶠ m : ℕ in atTop, X (m : ℝ≥0) < ε n :=
          hlim.eventually (Iio_mem_nhds (hεpos n))
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
        let m := max M 1
        have hm_ge : M ≤ m := le_max_left _ _
        have hm_pos : 0 < (m : ℝ≥0) := by exact_mod_cast (le_max_right M 1)
        have hXm : X (m : ℝ≥0) < ε n := hM m hm_ge
        have hle_m : ρ n ≤ ((m : ℝ≥0) : WithTop ℝ≥0) := by
          dsimp only [ρ]
          unfold nodePathHittingPos
          refine sInf_le ?_
          exact ⟨(m : ℝ≥0), ⟨hm_pos, hXm⟩, rfl⟩
        exact lt_of_le_of_lt hle_m (WithTop.coe_lt_top _)
    | coe t =>
        have htpos : 0 < t := WithTop.coe_lt_coe.mp (by simpa using hτpos)
        have hleft0 : Function.leftLim X t = 0 := hleft_tau t htpos rfl
        have htend : Tendsto X (𝓝[<] t) (𝓝 (0 : ℝ)) := by
          rw [← hleft0]
          exact hcad.tendsto_nhdsLT_leftLim t
        obtain ⟨s, hs0, hst, hsX⟩ := node_exists_lt_of_tendsto_left_zero htpos htend (hεpos n)
        have hle_s : ρ n ≤ ((s : ℝ≥0) : WithTop ℝ≥0) := by
          dsimp only [ρ]
          unfold nodePathHittingPos
          refine sInf_le ?_
          exact ⟨s, ⟨hs0, hsX⟩, rfl⟩
        have hst' : ((s : ℝ≥0) : WithTop ℝ≥0) < ((t : ℝ≥0) : WithTop ℝ≥0) :=
          WithTop.coe_lt_coe.mpr hst
        exact lt_of_le_of_lt hle_s hst'
  have htend : Tendsto ρ atTop (𝓝 τ) := by
    let s : WithTop ℝ≥0 := ⨆ n, ρ n
    have hs_le : s ≤ τ := iSup_le hle
    have hs_eq : s = τ := by
      apply le_antisymm hs_le
      by_contra hnot
      have hs_lt_tau : s < τ := lt_of_not_ge hnot
      have hs_lt_top : s < ⊤ := lt_of_lt_of_le hs_lt_tau le_top
      cases hsc : s with
      | top => exact absurd hsc hs_lt_top.ne
      | coe s0 =>
          have hs0_lt_tau : ((s0 : ℝ≥0) : WithTop ℝ≥0) < τ := by rwa [hsc] at hs_lt_tau
          have hpos_s := hpos s0 hs0_lt_tau
          have hXs : 0 < X s0 := hpos_s.1
          have hLpos : 0 < Function.leftLim X s0 := hpos_s.2
          have hρle_s0 : ∀ n, ρ n ≤ ((s0 : ℝ≥0) : WithTop ℝ≥0) := by
            intro n
            have : ρ n ≤ s := by
              dsimp only [s]
              exact le_iSup (fun k => ρ k) n
            rwa [hsc] at this
          by_cases hs0 : s0 = 0
          · subst s0
            obtain ⟨u, hu, hright⟩ := node_eventually_gt_right_of_tendsto
              (hcad.isRightContinuous 0).tendsto (show X 0 / 2 < X 0 by linarith)
            have hεev : ∀ᶠ n : ℕ in atTop, ε n < X 0 / 2 :=
              hεtend.eventually (Iio_mem_nhds (show (0 : ℝ) < X 0 / 2 by linarith))
            obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hεev
            let n := N
            have hρle0 : ρ n ≤ (0 : WithTop ℝ≥0) := by
              simpa using hρle_s0 n
            have hρeq0 : ρ n = 0 := le_antisymm hρle0 bot_le
            have hεn_lt : ε n < X 0 / 2 := hN n le_rfl
            have hlb : ∀ t : ℝ≥0, 0 < t → X t < ε n → u ≤ t := by
              intro t ht0 hXt
              by_contra htu
              have htu' : t < u := lt_of_not_ge htu
              have hc := hright t ht0 htu'
              linarith
            have hρ_ge_u : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n := by
              dsimp only [ρ]
              unfold nodePathHittingPos
              refine le_sInf ?_
              rintro y ⟨t, ht, rfl⟩
              exact WithTop.coe_le_coe.mpr (hlb t ht.1 ht.2)
            have h0u : (0 : WithTop ℝ≥0) < ((u : ℝ≥0) : WithTop ℝ≥0) :=
              WithTop.coe_lt_coe.mpr hu
            have : (0 : WithTop ℝ≥0) < ρ n := lt_of_lt_of_le h0u hρ_ge_u
            rw [hρeq0] at this
            exact lt_irrefl 0 this
          · have hs0pos : 0 < s0 := lt_of_le_of_ne bot_le (Ne.symm hs0)
            let L := Function.leftLim X s0
            obtain ⟨l, hl, hleft⟩ := node_eventually_gt_left_of_tendsto hs0pos
              (hcad.tendsto_nhdsLT_leftLim s0) (show L / 2 < L by linarith)
            obtain ⟨u, hu, hright⟩ := node_eventually_gt_right_of_tendsto
              (hcad.isRightContinuous s0).tendsto (show X s0 / 2 < X s0 by linarith)
            let c : ℝ := min (L / 2) (X s0 / 2)
            have hcpos : 0 < c := lt_min (by linarith) (by linarith)
            have hεev : ∀ᶠ n : ℕ in atTop, ε n < c :=
              hεtend.eventually (Iio_mem_nhds hcpos)
            obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hεev
            have hlt_sup : ((l : ℝ≥0) : WithTop ℝ≥0) < s := by
              rw [hsc]
              exact WithTop.coe_lt_coe.mpr hl
            have hs_def : s = ⨆ k, ρ k := rfl
            rw [hs_def] at hlt_sup
            obtain ⟨N2, hN2⟩ := lt_iSup_iff.mp hlt_sup
            let n := max N1 N2
            have hεn_lt : ε n < c := hN1 n (le_max_left _ _)
            have hρn_gt_l : ((l : ℝ≥0) : WithTop ℝ≥0) < ρ n := by
              have hle_n : ρ N2 ≤ ρ n := hmono (le_max_right _ _)
              exact lt_of_lt_of_le hN2 hle_n
            have hlb : ∀ t : ℝ≥0, 0 < t → X t < ε n → u ≤ t := by
              intro t ht0 hXt
              by_contra htu
              have htu_lt : t < u := lt_of_not_ge htu
              rcases lt_trichotomy t s0 with hts | hts | hts
              · by_cases hlt : l < t
                · have hLt := hleft t hlt hts
                  have hεmin : ε n < L / 2 := lt_of_lt_of_le hεn_lt (min_le_left _ _)
                  linarith
                · have htl : t ≤ l := le_of_not_gt hlt
                  have hρle_t : ρ n ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := by
                    dsimp only [ρ]
                    unfold nodePathHittingPos
                    exact sInf_le ⟨t, ⟨ht0, hXt⟩, rfl⟩
                  have hlt_t : l < t := WithTop.coe_lt_coe.mp
                    (lt_of_lt_of_le hρn_gt_l hρle_t)
                  exact (not_le_of_gt hlt_t) htl
              · subst t
                have hεmin : ε n < X s0 / 2 := lt_of_lt_of_le hεn_lt (min_le_right _ _)
                linarith
              · have hRt := hright t hts htu_lt
                have hεmin : ε n < X s0 / 2 := lt_of_lt_of_le hεn_lt (min_le_right _ _)
                linarith
            have hρ_ge_u : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n := by
              dsimp only [ρ]
              unfold nodePathHittingPos
              refine le_sInf ?_
              rintro y ⟨t, ht, rfl⟩
              exact WithTop.coe_le_coe.mpr (hlb t ht.1 ht.2)
            have hρle_s0n : ρ n ≤ ((s0 : ℝ≥0) : WithTop ℝ≥0) := hρle_s0 n
            have hle_us : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ ((s0 : ℝ≥0) : WithTop ℝ≥0) :=
              le_trans hρ_ge_u hρle_s0n
            have hlt_us : ((s0 : ℝ≥0) : WithTop ℝ≥0) < ((u : ℝ≥0) : WithTop ℝ≥0) :=
              WithTop.coe_lt_coe.mpr hu
            exact (not_le_of_gt hlt_us) hle_us
    have hρtend_s : Tendsto ρ atTop (𝓝 s) := by
      dsimp only [s]
      exact tendsto_atTop_iSup hmono
    simpa [hs_eq] using hρtend_s
  exact ⟨hmono, hle, htend, hlt⟩

/-- A family uniformly bounded in absolute value is uniformly integrable. -/
private lemma node_uniformIntegrable_of_abs_bound {ι : Type*} {f : ι → Ω → ℝ} {C : ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (f i) P)
    (hbdd : ∀ᵐ ω ∂P, ∀ i, |f i ω| ≤ C) :
    UniformIntegrable f 1 P := by
  classical
  let B : ℝ≥0 := ⟨max C 0 + 1, by linarith [le_max_right C 0]⟩
  have hBco : (B : ℝ) = max C 0 + 1 := rfl
  refine uniformIntegrable_of (μ := P) (p := 1) (f := f) le_rfl (by norm_num) hmeas ?_
  intro ε hε
  refine ⟨B, fun i => ?_⟩
  have hzero : ({ω | B ≤ ‖f i ω‖₊}.indicator (f i)) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hbdd] with ω hω
    have hle : ‖f i ω‖ ≤ max C 0 := by
      rw [Real.norm_eq_abs]
      exact (hω i).trans (le_max_left _ _)
    have hlt : ‖f i ω‖₊ < B := by
      rw [← NNReal.coe_lt_coe]
      change ‖f i ω‖ < (B : ℝ)
      rw [hBco]
      linarith
    have hnot : ω ∉ {x | B ≤ ‖f i x‖₊} := not_le.mpr hlt
    simp [Set.indicator, hnot]
  rw [eLpNorm_congr_ae hzero]
  simp

private lemma node_ae_tendsto_M_nat {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hMcond : ∀ t, M t =ᵐ[P] P[nodeExpNeg τ | 𝓕 t]) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M (n : ℝ≥0) ω) atTop (𝓝 (nodeExpNeg τ ω)) := by
  let 𝓕N : Filtration ℕ m :=
    { seq := fun n => 𝓕 (n : ℝ≥0)
      mono' := fun i j hij => 𝓕.mono (by exact_mod_cast hij)
      le' := fun n => 𝓕.le (n : ℝ≥0) }
  have hsup : (⨆ n : ℕ, 𝓕N n) = (⨆ t : ℝ≥0, 𝓕 t) := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      exact le_iSup (fun t : ℝ≥0 => 𝓕 t) (n : ℝ≥0)
    · refine iSup_le fun t => ?_
      have ht : t ≤ (Nat.ceil t : ℝ≥0) := Nat.le_ceil t
      have hle : 𝓕 t ≤ 𝓕 (Nat.ceil t : ℝ≥0) := 𝓕.mono ht
      exact hle.trans (le_iSup (fun n : ℕ => 𝓕 (n : ℝ≥0)) (Nat.ceil t))
  have hτm : Measurable[⨆ t : ℝ≥0, 𝓕 t] τ :=
    node_measurable_of_isStoppingTime_le hτ (fun t => le_iSup (fun s : ℝ≥0 => 𝓕 s) t)
  have hfm : Measurable[⨆ t : ℝ≥0, 𝓕 t] (nodeExpNeg τ) :=
    nodeExpNeg_measurable_of_measurable hτm
  have hfmN : Measurable[⨆ n : ℕ, 𝓕N n] (nodeExpNeg τ) := by
    rw [hsup]
    exact hfm
  have hmN : (⨆ n : ℕ, 𝓕N n) ≤ m := iSup_le fun n => 𝓕.le (n : ℝ≥0)
  have hself : P[nodeExpNeg τ | ⨆ n : ℕ, 𝓕N n] = nodeExpNeg τ :=
    condExp_of_stronglyMeasurable hmN hfmN.stronglyMeasurable (nodeExpNeg_integrable hτ)
  have hT := (tendsto_condExp_atTop (P := P) 𝓕N (nodeExpNeg_integrable hτ)).1
  have hcondTend : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (P[nodeExpNeg τ | 𝓕 (n : ℝ≥0)]) ω) atTop
        (𝓝 (nodeExpNeg τ ω)) := by
    filter_upwards [hT] with ω hω
    rw [hsup] at hω
    have hself' : P[nodeExpNeg τ | ⨆ t : ℝ≥0, 𝓕 t] = nodeExpNeg τ := by
      rw [← hsup]
      exact hself
    rw [hself'] at hω
    simpa [𝓕N] using hω
  have hMn : ∀ᵐ ω ∂P, ∀ n : ℕ, M (n : ℝ≥0) ω = (P[nodeExpNeg τ | 𝓕 (n : ℝ≥0)]) ω := by
    rw [ae_all_iff]
    intro n
    exact hMcond (n : ℝ≥0)
  filter_upwards [hMn, hcondTend] with ω h1 h2
  simpa [h1] using h2

private lemma node_tendsto_natCastNNReal_atTop :
    Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_ge b
  exact Filter.mem_atTop_sets.mpr ⟨n, fun m hm => hn.trans (by exact_mod_cast hm)⟩

/-- Optional sampling for a submartingale whose terminal value is specified by convergence along
the integers. -/
private lemma node_submartingale_optional_sampling_of_nat_lim
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω)
    (hui : UniformIntegrable (fun t ω => (X t ω)⁺) 1 P)
    {ξ : Ω → ℝ}
    (hξlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X (n : ℝ≥0) ω) atTop (𝓝 (ξ ω))) :
    ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
      Integrable (stoppedValueWithTop X ξ τ) P ∧
        stoppedValueWithTop X ξ (fun ω => min (σ ω) (τ ω)) ≤ᵐ[P]
          P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := by
  have hT := submartingale_uniformIntegrable_posPart_tfae (𝓕 := 𝓕) (P := P) hX hrc
  obtain ⟨ξ₂, hξ₂int, hξ₂lim, hξ₂sample⟩ := (hT.out 1 2).mp hui
  have hξ₂eq : ξ₂ =ᵐ[P] ξ := by
    filter_upwards [hξ₂lim, hξlim] with ω h1 h2
    have h1' : Tendsto (fun n : ℕ => X (n : ℝ≥0) ω) atTop (𝓝 (ξ₂ ω)) :=
      h1.comp node_tendsto_natCastNNReal_atTop
    exact tendsto_nhds_unique h1' h2
  have hae : ∀ ρ : Ω → WithTop ℝ≥0,
      stoppedValueWithTop X ξ₂ ρ =ᵐ[P] stoppedValueWithTop X ξ ρ := by
    intro ρ
    filter_upwards [hξ₂eq] with ω hω
    cases hρ : ρ ω with
    | top =>
        simp [stoppedValueWithTop, hρ, hω]
    | coe t =>
        simp only [stoppedValueWithTop, hρ, WithTop.map_coe, WithTop.untopD_coe]
  intro σ τ hσ hτ
  refine ⟨?_, ?_⟩
  · exact (hξ₂sample σ τ hσ hτ).1.congr (hae τ)
  · have hle := (hξ₂sample σ τ hσ hτ).2
    have hL := (hae (fun ω => min (σ ω) (τ ω))).symm
    have hR := condExp_congr_ae (m := hσ.ambientSpace) (hae τ)
    filter_upwards [hL, hle, hR] with ω h1 h2 h3
    rw [h1, ← h3]
    exact h2

private lemma node_stoppedValueWithTop_neg {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {ρ : Ω → WithTop ℝ≥0} :
    stoppedValueWithTop (-X) (fun ω => -ξ ω) ρ =
      fun ω => -stoppedValueWithTop X ξ ρ ω := by
  funext ω
  cases h : ρ ω with
  | top => simp [stoppedValueWithTop, h]
  | coe t =>
      simp only [stoppedValueWithTop, h, WithTop.map_coe, WithTop.untopD_coe, Pi.neg_apply]

private lemma node_martingale_optional_sampling_eq {τ : Ω → WithTop ℝ≥0}
    (_hτ : IsStoppingTime 𝓕 τ) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hMcadlag : ∀ ω, IsCadlag fun t => M t ω)
    (hMbound : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ 1)
    (hMlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M (n : ℝ≥0) ω) atTop
      (𝓝 (nodeExpNeg τ ω)))
    (σ τ' : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ) (hτ' : IsStoppingTime 𝓕 τ') :
    Integrable (stoppedValueWithTop M (nodeExpNeg τ) τ') P ∧
      stoppedValueWithTop M (nodeExpNeg τ) (fun ω => min (σ ω) (τ' ω)) =ᵐ[P]
        P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    Eventually.of_forall fun ω => (hMcadlag ω).isRightContinuous
  have hM_asm : ∀ t : ℝ≥0, AEStronglyMeasurable (M t) P := fun t =>
    ((hM.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  have hmeas_pos : ∀ t : ℝ≥0, AEStronglyMeasurable (fun ω => (M t ω)⁺) P := fun t =>
    continuous_posPart.comp_aestronglyMeasurable (hM_asm t)
  have hbdd_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |(M t ω)⁺| ≤ 1 := by
    filter_upwards [hMbound] with ω hω t
    exact (node_abs_posPart_le (M t ω)).trans (hω t)
  have hUIpos : UniformIntegrable (fun t ω => (M t ω)⁺) 1 P :=
    node_uniformIntegrable_of_abs_bound hmeas_pos hbdd_pos
  have hUpper := node_submartingale_optional_sampling_of_nat_lim (𝓕 := 𝓕) (P := P)
    hM.submartingale hrc hUIpos hMlim σ τ' hσ hτ'
  have hrc_neg : ∀ᵐ ω ∂P, IsRightContinuous fun t => (-M) t ω :=
    hrc.mono fun ω hω => by
      simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hmeas_neg : ∀ t : ℝ≥0,
      AEStronglyMeasurable (fun ω => ((-M) t ω)⁺) P := fun t =>
    let hneg_asm : AEStronglyMeasurable ((-M) t) P :=
      ((hM.neg.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
    continuous_posPart.comp_aestronglyMeasurable hneg_asm
  have hbdd_neg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |((-M) t ω)⁺| ≤ 1 := by
    filter_upwards [hMbound] with ω hω t
    have hMle : |(-M) t ω| ≤ 1 := by simpa using hω t
    exact (node_abs_posPart_le ((-M) t ω)).trans hMle
  have hUIneg : UniformIntegrable (fun t ω => ((-M) t ω)⁺) 1 P :=
    node_uniformIntegrable_of_abs_bound hmeas_neg hbdd_neg
  have hMlim_neg : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (-M) (n : ℝ≥0) ω) atTop
      (𝓝 (-nodeExpNeg τ ω)) := by
    filter_upwards [hMlim] with ω hω
    simpa using hω.neg
  have hLower := node_submartingale_optional_sampling_of_nat_lim (𝓕 := 𝓕) (P := P)
    hM.neg.submartingale hrc_neg hUIneg hMlim_neg σ τ' hσ hτ'
  obtain ⟨hInt, hLe⟩ := hUpper
  refine ⟨hInt, ?_⟩
  have hnegL : stoppedValueWithTop (-M) (fun ω => -nodeExpNeg τ ω)
      (fun ω => min (σ ω) (τ' ω)) =ᵐ[P]
      fun ω => -stoppedValueWithTop M (nodeExpNeg τ) (fun ω => min (σ ω) (τ' ω)) ω :=
    EventuallyEq.of_eq node_stoppedValueWithTop_neg
  have hnegR : stoppedValueWithTop (-M) (fun ω => -nodeExpNeg τ ω) τ' =ᵐ[P]
      fun ω => -stoppedValueWithTop M (nodeExpNeg τ) τ' ω :=
    EventuallyEq.of_eq node_stoppedValueWithTop_neg
  have hCond : P[stoppedValueWithTop (-M) (fun ω => -nodeExpNeg τ ω) τ' | hσ.ambientSpace]
      =ᵐ[P] fun ω => -P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] ω := by
    have h1 := condExp_congr_ae (μ := P) (m := hσ.ambientSpace) hnegR
    have hfun : (fun ω => -stoppedValueWithTop M (nodeExpNeg τ) τ' ω) =
        -(stoppedValueWithTop M (nodeExpNeg τ) τ') := by
      funext ω
      simp
    have h2 : P[fun ω => -stoppedValueWithTop M (nodeExpNeg τ) τ' ω | hσ.ambientSpace] =ᵐ[P]
        fun ω => -P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] ω := by
      rw [hfun]
      have hneg := condExp_neg (μ := P) (m := hσ.ambientSpace)
        (f := stoppedValueWithTop M (nodeExpNeg τ) τ')
      have hRHS : (-(P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace]) : Ω → ℝ) =
          fun ω => -P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] ω := by
        funext ω
        simp
      rw [hRHS] at hneg
      exact hneg
    exact h1.trans h2
  have hLower' : P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] ≤ᵐ[P]
      stoppedValueWithTop M (nodeExpNeg τ) (fun ω => min (σ ω) (τ' ω)) := by
    have hL := hLower.2
    filter_upwards [hnegL, hL, hCond] with ω h1 h2 h3
    have h2' : -stoppedValueWithTop M (nodeExpNeg τ) (fun ω => min (σ ω) (τ' ω)) ω ≤
        -P[stoppedValueWithTop M (nodeExpNeg τ) τ' | hσ.ambientSpace] ω := by
      rw [h1, h3] at h2
      exact h2
    linarith
  filter_upwards [hLe, hLower'] with ω h1 h2
  exact le_antisymm h1 h2

private lemma node_stoppedValueWithTop_coe {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {ρ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0} (h : ρ ω = (t : WithTop ℝ≥0)) :
    stoppedValueWithTop X ξ ρ ω = X t ω := by
  unfold stoppedValueWithTop
  rw [h]
  rfl

private lemma node_stoppedValueWithTop_top {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ρ ω = ⊤) :
    stoppedValueWithTop X ξ ρ ω = ξ ω := by
  unfold stoppedValueWithTop
  rw [h]
  rfl

private lemma node_stoppedValueWithTop_const_top {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (ω : Ω) :
    stoppedValueWithTop X ξ (fun _ : Ω => (⊤ : WithTop ℝ≥0)) ω = ξ ω :=
  node_stoppedValueWithTop_top (X := X) (ξ := ξ)
    (ρ := fun _ : Ω => (⊤ : WithTop ℝ≥0)) (ω := ω) rfl

private lemma node_isPredictableTime_of_condition (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hMcadlag : ∀ ω, IsCadlag fun t => M t ω)
    (hMcond : ∀ t, M t =ᵐ[P] P[nodeExpNeg τ | 𝓕 t])
    (hMbound : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ 1)
    (hcond3 : ∫ ω, stoppedValueWithTop (fun t ω => pathJump (fun s => M s ω) t)
        (fun _ => 0) τ ω ∂P = 0) :
    IsPredictableTime 𝓕 P τ := by
  have hMlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M (n : ℝ≥0) ω) atTop
      (𝓝 (nodeExpNeg τ ω)) := node_ae_tendsto_M_nat hτ hMcond
  let X : ℝ≥0 → Ω → ℝ := nodeX τ M
  have hXsuper : Supermartingale X 𝓕 P := nodeX_supermartingale hτ hM
  have hXnonneg_t : ∀ t, 0 ≤ᵐ[P] X t := nodeX_nonneg hτ hMcond
  have hXcad : ∀ ω, IsCadlag fun t => X t ω := fun ω => nodeX_cadlag hMcadlag ω
  have hXad : Adapted 𝓕 X := fun t => (hXsuper.1 t).measurable
  have hXbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |X t ω| ≤ 2 := by
    filter_upwards [hMbound] with ω hMω t
    have hY0 : 0 ≤ nodeY τ t ω := (nodeY_pos τ t ω).le
    have hY1 : nodeY τ t ω ≤ 1 := nodeY_le_one τ t ω
    have hM1 : |M t ω| ≤ 1 := hMω t
    have hMle1 : M t ω ≤ 1 := (abs_le.mp hM1).2
    have hMge : -1 ≤ M t ω := (abs_le.mp hM1).1
    dsimp only [X, nodeX]
    rw [abs_le]
    constructor <;> linarith
  have hXnonneg_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ X (Real.toNNReal (q : ℝ)) ω := by
    rw [ae_all_iff]
    intro q
    exact hXnonneg_t (Real.toNNReal (q : ℝ))
  have hXnonneg_all : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, 0 ≤ X t ω) ∧ (∀ t : ℝ≥0, 0 ≤ Function.leftLim (fun s => X s ω) t) := by
    filter_upwards [hXnonneg_rat] with ω hrat
    exact node_nonneg_all_of_cadlag_of_rat_nonneg (hXcad ω) hrat
  let A : Set (ℝ≥0 × Ω) :=
    {p | min (X p.1 p.2) (Function.leftLim (fun s => X s p.2) p.1) = 0}
  let σ : Ω → WithTop ℝ≥0 := debut A
  have hXprog : IsProgressive 𝓕 X :=
    node_isProgressive_of_adapted_isRightContinuous hXad
      (fun ω => (hXcad ω).isRightContinuous)
  have hXleftProg : IsProgressive 𝓕
      (fun t ω => Function.leftLim (fun s => X s ω) t) :=
    isProgressive_of_measurable_predictable
      (node_isStronglyPredictable_leftLim hXad hXcad).measurable
  have hAprog : IsProgressive 𝓕 fun t ω =>
      A.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (t, ω) := by
    intro t
    have hZmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
        fun p : Set.Iic t × Ω =>
          min (X p.1 p.2) (Function.leftLim (fun s => X s p.2) p.1) :=
      Measurable.min (hXprog t) (hXleftProg t)
    let g : ℝ → ℝ := fun y => if y = 0 then (1 : ℝ) else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const
    have heq : (fun p : Set.Iic t × Ω =>
        A.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (p.1, p.2)) =
        g ∘ fun p : Set.Iic t × Ω =>
          min (X p.1 p.2) (Function.leftLim (fun s => X s p.2) p.1) := by
      funext p
      rcases p with ⟨⟨s, hs⟩, ω⟩
      change (A.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (s, ω)) =
        g (min (X s ω) (Function.leftLim (fun r => X r ω) s))
      have hmem : (s, ω) ∈ A ↔
          min (X s ω) (Function.leftLim (fun r => X r ω) s) = 0 := Iff.rfl
      by_cases h : min (X s ω) (Function.leftLim (fun r => X r ω) s) = 0
      · simp [Set.indicator, hmem, g, h]
      · simp [Set.indicator, hmem, g, h]
    rw [heq]
    exact hg.comp hZmeas
  have hσstop : IsStoppingTime 𝓕 σ := by
    have h := Kallenberg.isStoppingTime_debut (P := P) (𝓕 := 𝓕) h𝓕 hAprog
    simpa [σ] using h
  have hzero_sigma : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω ≤ t → X t ω = 0 := by
    have h := Kallenberg.supermartingale_ae_eq_zero_of_debut_le (𝓕 := 𝓕) (P := P)
      hXsuper (Eventually.of_forall fun ω => (hXcad ω).isRightContinuous) hXnonneg_t
    simpa [σ, A] using h
  have htop_stop : IsStoppingTime 𝓕 (fun _ : Ω => (⊤ : WithTop ℝ≥0)) :=
    node_isStoppingTime_top
  have hf_amb : Measurable[hτ.ambientSpace] (nodeExpNeg τ) :=
    nodeExpNeg_measurable_of_measurable (Kallenberg.measurable_ambientSpace hτ)
  have hamb_le : hτ.ambientSpace ≤ m := fun B hB => hB.1
  have hf_self : P[nodeExpNeg τ | hτ.ambientSpace] = nodeExpNeg τ :=
    condExp_of_stronglyMeasurable hamb_le hf_amb.stronglyMeasurable
      (nodeExpNeg_integrable hτ)
  have hMtau_eq : stoppedValueWithTop M (nodeExpNeg τ) τ =ᵐ[P] nodeExpNeg τ := by
    have hopt := node_martingale_optional_sampling_eq hτ hM hMcadlag hMbound hMlim
      τ (fun _ : Ω => (⊤ : WithTop ℝ≥0)) hτ htop_stop
    have hmin : stoppedValueWithTop M (nodeExpNeg τ)
        (fun ω => min (τ ω) (⊤ : WithTop ℝ≥0)) = stoppedValueWithTop M (nodeExpNeg τ) τ := by
      congr 1
      funext ω
      exact min_top_right (τ ω)
    have htopval : stoppedValueWithTop M (nodeExpNeg τ)
        (fun _ : Ω => (⊤ : WithTop ℝ≥0)) = nodeExpNeg τ := by
      funext ω
      rw [node_stoppedValueWithTop_const_top ω]
    have h2 := hopt.2
    rw [hmin, htopval] at h2
    exact h2.trans (EventuallyEq.of_eq hf_self)
  have hXtau_zero : stoppedValueWithTop (fun t ω => X t ω) (fun _ : Ω => (0 : ℝ)) τ =ᵐ[P] 0 := by
    filter_upwards [hMtau_eq] with ω hMeq
    cases hτω : τ ω with
    | top =>
        rw [node_stoppedValueWithTop_top hτω]
        rfl
    | coe t =>
        have hYt : nodeY τ t ω = nodeExpNeg τ ω := by
          rw [nodeY_coe hτω, nodeExpNeg_coe hτω]
          simp
        have hMt : M t ω = nodeExpNeg τ ω := by
          rwa [node_stoppedValueWithTop_coe hτω] at hMeq
        have hXval : X t ω = 0 := by
          dsimp only [X, nodeX]
          rw [hYt, hMt, sub_self]
        rw [node_stoppedValueWithTop_coe hτω, hXval]
        rfl
  have hσ_le_tau : ∀ᵐ ω ∂P, σ ω ≤ τ ω := by
    filter_upwards [hXtau_zero, hXnonneg_all] with ω hXtau hnonneg
    cases hτω : τ ω with
    | top => simp
    | coe t =>
        have hXt : X t ω = 0 := by
          rwa [node_stoppedValueWithTop_coe hτω] at hXtau
        have hleft : 0 ≤ Function.leftLim (fun s => X s ω) t := hnonneg.2 t
        have hmem : (t, ω) ∈ A := by
          show min (X t ω) (Function.leftLim (fun s => X s ω) t) = 0
          rw [hXt]
          simp [hleft]
        have hdebut : σ ω ≤ (t : WithTop ℝ≥0) := by
          dsimp only [σ]
          unfold debut
          exact sInf_le ⟨t, hmem, rfl⟩
        simpa [hτω] using hdebut
  have hXsigma_zero : stoppedValueWithTop (fun t ω => X t ω) (fun _ : Ω => (0 : ℝ)) σ =ᵐ[P] 0 := by
    filter_upwards [hzero_sigma] with ω hzero
    cases hσω : σ ω with
    | top =>
        rw [node_stoppedValueWithTop_top hσω]
        rfl
    | coe t =>
        have hXt : X t ω = 0 := hzero t (by rw [hσω])
        rw [node_stoppedValueWithTop_coe hσω, hXt]
        rfl
  have hYsigma_eq : stoppedValueWithTop (fun t ω => nodeY τ t ω) (nodeExpNeg τ) σ =ᵐ[P]
      nodeExpNeg σ := by
    filter_upwards [hσ_le_tau] with ω hστ
    cases hσω : σ ω with
    | top =>
        have hτtop : τ ω = ⊤ := le_antisymm le_top (by simpa [hσω] using hστ)
        rw [node_stoppedValueWithTop_top (X := fun t ω => nodeY τ t ω)
          (ξ := nodeExpNeg τ) (ρ := σ) (ω := ω) hσω,
          nodeExpNeg_top hτtop, nodeExpNeg_top hσω]
    | coe t =>
        have hτge : (t : WithTop ℝ≥0) ≤ τ ω := by simpa [hσω] using hστ
        have hmin : min (τ ω) (t : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_right hτge
        have hYt : nodeY τ t ω = Real.exp (-(t : ℝ)) := by
          unfold nodeY
          rw [hmin, WithTop.untopD_coe]
        rw [node_stoppedValueWithTop_coe hσω, hYt, nodeExpNeg_coe hσω]
  have hXsplit : stoppedValueWithTop (fun t ω => X t ω) (fun _ : Ω => (0 : ℝ)) σ =ᵐ[P]
      stoppedValueWithTop (fun t ω => nodeY τ t ω) (nodeExpNeg τ) σ -
        stoppedValueWithTop M (nodeExpNeg τ) σ := by
    filter_upwards with ω
    cases hσω : σ ω with
    | top =>
        simp only [Pi.sub_apply]
        rw [node_stoppedValueWithTop_top (X := fun t ω => X t ω)
              (ξ := fun _ : Ω => (0 : ℝ)) (ρ := σ) (ω := ω) hσω,
            node_stoppedValueWithTop_top (X := fun t ω => nodeY τ t ω)
              (ξ := nodeExpNeg τ) (ρ := σ) (ω := ω) hσω,
            node_stoppedValueWithTop_top (X := M) (ξ := nodeExpNeg τ)
              (ρ := σ) (ω := ω) hσω]
        simp
    | coe t =>
        simp only [Pi.sub_apply]
        rw [node_stoppedValueWithTop_coe (X := fun t ω => X t ω)
              (ξ := fun _ : Ω => (0 : ℝ)) (ρ := σ) (ω := ω) hσω,
            node_stoppedValueWithTop_coe (X := fun t ω => nodeY τ t ω)
              (ξ := nodeExpNeg τ) (ρ := σ) (ω := ω) hσω,
            node_stoppedValueWithTop_coe (X := M) (ξ := nodeExpNeg τ)
              (ρ := σ) (ω := ω) hσω]
        rfl
  have hMsigma_samp := node_martingale_optional_sampling_eq hτ hM hMcadlag hMbound hMlim
    σ (fun _ : Ω => (⊤ : WithTop ℝ≥0)) hσstop htop_stop
  have hMsigma_eq : stoppedValueWithTop M (nodeExpNeg τ) σ =ᵐ[P]
      P[nodeExpNeg τ | hσstop.ambientSpace] := by
    have htopval : stoppedValueWithTop M (nodeExpNeg τ)
        (fun _ : Ω => (⊤ : WithTop ℝ≥0)) = nodeExpNeg τ := by
      funext ω
      rw [node_stoppedValueWithTop_const_top ω]
    have hmin : stoppedValueWithTop M (nodeExpNeg τ)
        (fun ω => min (σ ω) (⊤ : WithTop ℝ≥0)) = stoppedValueWithTop M (nodeExpNeg τ) σ := by
      congr 1
      funext ω
      exact min_top_right (σ ω)
    filter_upwards [hMsigma_samp.2] with ω h
    simpa [htopval, hmin] using h
  have hσ_amb_le : hσstop.ambientSpace ≤ m := fun B hB => hB.1
  have hYintσ : Integrable (stoppedValueWithTop (fun t ω => nodeY τ t ω) (nodeExpNeg τ) σ) P :=
    (nodeExpNeg_integrable hσstop).congr hYsigma_eq.symm
  have hMintσ : Integrable (stoppedValueWithTop M (nodeExpNeg τ) σ) P := by
    have hc : Integrable (P[nodeExpNeg τ | hσstop.ambientSpace]) P := integrable_condExp
    exact hc.congr hMsigma_eq.symm
  have hEXeq : ∫ ω, stoppedValueWithTop (fun t ω => X t ω) (fun _ : Ω => (0 : ℝ)) σ ω ∂P =
      ∫ ω, nodeExpNeg σ ω ∂P - ∫ ω, nodeExpNeg τ ω ∂P := by
    rw [integral_congr_ae hXsplit]
    simp only [Pi.sub_apply]
    rw [integral_sub hYintσ hMintσ]
    congr 1
    · exact integral_congr_ae hYsigma_eq
    · rw [integral_congr_ae hMsigma_eq]
      exact integral_condExp (μ := P) (m := hσstop.ambientSpace) hσ_amb_le
  have hEX0 : ∫ ω, stoppedValueWithTop (fun t ω => X t ω) (fun _ : Ω => (0 : ℝ)) σ ω ∂P = 0 := by
    rw [integral_congr_ae hXsigma_zero]
    simp
  have hEeq : ∫ ω, nodeExpNeg σ ω ∂P = ∫ ω, nodeExpNeg τ ω ∂P := by
    rw [hEXeq] at hEX0
    linarith
  have hd_nonneg : 0 ≤ᵐ[P] fun ω => nodeExpNeg σ ω - nodeExpNeg τ ω := by
    filter_upwards [hσ_le_tau] with ω h
    exact sub_nonneg.mpr (nodeExpNeg_le_of_le h)
  have hd_int : Integrable (fun ω => nodeExpNeg σ ω - nodeExpNeg τ ω) P :=
    (nodeExpNeg_integrable hσstop).sub (nodeExpNeg_integrable hτ)
  have hd_int_zero : ∫ ω, (nodeExpNeg σ ω - nodeExpNeg τ ω) ∂P = 0 := by
    rw [integral_sub (nodeExpNeg_integrable hσstop) (nodeExpNeg_integrable hτ), hEeq, sub_self]
  have hd_zero := (integral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_int).mp hd_int_zero
  have hστ_eq : σ =ᵐ[P] τ := by
    filter_upwards [hd_zero] with ω h
    exact nodeExpNeg_eq_iff.mp (sub_eq_zero.mp h)
  have hXzero_after : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ (t : WithTop ℝ≥0) → X t ω = 0 := by
    filter_upwards [hzero_sigma, hστ_eq] with ω hz hστ t ht
    exact hz t (by simpa [hστ] using ht)
  have hpos_before : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      0 < X t ω ∧ 0 < Function.leftLim (fun s => X s ω) t := by
    filter_upwards [hzero_sigma, hXnonneg_all, hστ_eq] with ω hz hnonneg hστ t ht
    have hltσ : (t : WithTop ℝ≥0) < σ ω := by simpa [hστ] using ht
    have hnotA : (t, ω) ∉ A := by
      intro hmem
      have hle : σ ω ≤ (t : WithTop ℝ≥0) := by
        dsimp only [σ]
        unfold debut
        exact sInf_le ⟨t, hmem, rfl⟩
      exact (not_le_of_gt hltσ) hle
    have hmin_ne : min (X t ω) (Function.leftLim (fun s => X s ω) t) ≠ 0 := by
      intro hzero
      exact hnotA (show min (X t ω) (Function.leftLim (fun s => X s ω) t) = 0 from hzero)
    have hX0 : 0 ≤ X t ω := hnonneg.1 t
    have hL0 : 0 ≤ Function.leftLim (fun s => X s ω) t := hnonneg.2 t
    constructor
    · by_contra hle
      have hXeq0 : X t ω = 0 := le_antisymm (le_of_not_gt hle) hX0
      exact hmin_ne (by rw [hXeq0, min_eq_left hL0])
    · by_contra hle
      have hLeq0 : Function.leftLim (fun s => X s ω) t = 0 :=
        le_antisymm (le_of_not_gt hle) hL0
      exact hmin_ne (by rw [hLeq0, min_eq_right hX0])
  have hLpred : IsStronglyPredictable 𝓕
      (fun t ω => Function.leftLim (fun s => X s ω) t) :=
    node_isStronglyPredictable_leftLim hXad hXcad
  have hLmeas : Measurable (stoppedValueWithTop
      (fun t ω => Function.leftLim (fun s => X s ω) t) (fun _ : Ω => (0 : ℝ)) τ) := by
    have hstrict := measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕)
      hLpred.measurable hτ (0 : ℝ)
    have hstrict_le_m : 𝓕.strictPast τ ≤ m :=
      ((measurableSet_strictPast_inter_lt hτ hτ).2).trans (fun B hB => hB.1)
    exact hstrict.mono hstrict_le_m le_rfl
  have hLnonneg : 0 ≤ᵐ[P] stoppedValueWithTop
      (fun t ω => Function.leftLim (fun s => X s ω) t) (fun _ : Ω => (0 : ℝ)) τ := by
    filter_upwards [hXnonneg_all] with ω hnonneg
    cases hτω : τ ω with
    | top =>
        rw [node_stoppedValueWithTop_top hτω]
        simp
    | coe t => rw [node_stoppedValueWithTop_coe hτω]; exact hnonneg.2 t
  have hLbound : ∀ᵐ ω ∂P,
      |stoppedValueWithTop (fun t ω => Function.leftLim (fun s => X s ω) t)
        (fun _ : Ω => (0 : ℝ)) τ ω| ≤ 2 := by
    filter_upwards [hXbound] with ω hω
    cases hτω : τ ω with
    | top =>
        rw [node_stoppedValueWithTop_top hτω]
        simp
    | coe t =>
        have hleft_bd := node_abs_leftLim_le_of_bound (hXcad ω) hω t
        rw [node_stoppedValueWithTop_coe hτω]
        exact hleft_bd
  have hLint : Integrable (stoppedValueWithTop
      (fun t ω => Function.leftLim (fun s => X s ω) t) (fun _ : Ω => (0 : ℝ)) τ) P := by
    refine Integrable.of_bound hLmeas.aestronglyMeasurable 2 ?_
    filter_upwards [hLbound] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hLcond_int : ∫ ω, stoppedValueWithTop
      (fun t ω => Function.leftLim (fun s => X s ω) t) (fun _ : Ω => (0 : ℝ)) τ ω ∂P = 0 := by
    have heq : ∫ ω, stoppedValueWithTop
        (fun t ω => Function.leftLim (fun s => X s ω) t) (fun _ : Ω => (0 : ℝ)) τ ω ∂P =
        ∫ ω, stoppedValueWithTop (fun t ω => pathJump (fun s => M s ω) t)
          (fun _ : Ω => (0 : ℝ)) τ ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXtau_zero] with ω hXtau
      cases hτω : τ ω with
      | top =>
          rw [node_stoppedValueWithTop_top (X := fun t ω => Function.leftLim (fun s => X s ω) t)
            (ξ := fun _ : Ω => (0 : ℝ)) (ρ := τ) (ω := ω) hτω,
            node_stoppedValueWithTop_top (X := fun t ω => pathJump (fun s => M s ω) t)
            (ξ := fun _ : Ω => (0 : ℝ)) (ρ := τ) (ω := ω) hτω]
      | coe t =>
          rw [node_stoppedValueWithTop_coe (X := fun t ω => Function.leftLim (fun s => X s ω) t)
            (ξ := fun _ : Ω => (0 : ℝ)) (ρ := τ) (ω := ω) hτω,
            node_stoppedValueWithTop_coe (X := fun t ω => pathJump (fun s => M s ω) t)
            (ξ := fun _ : Ω => (0 : ℝ)) (ρ := τ) (ω := ω) hτω]
          have hXt : X t ω = 0 := by
            rwa [node_stoppedValueWithTop_coe hτω] at hXtau
          by_cases ht : t = 0
          · subst t
            have hleft0 : Function.leftLim (fun s => X s ω) 0 = X 0 ω := by
              apply leftLim_eq_of_isBot
              intro b
              exact bot_le
            have hpj0 : pathJump (fun s => M s ω) 0 = 0 := pathJump_zero _
            rw [hleft0, hXt, hpj0]
          · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
            have hYt : nodeY τ t ω = M t ω := by
              have hXdef : X t ω = nodeY τ t ω - M t ω := rfl
              linarith
            have hleftX : Function.leftLim (fun s => X s ω) t =
                nodeY τ t ω - Function.leftLim (fun s => M s ω) t :=
              node_leftLim_sub (nodeY_continuous τ ω) (hMcadlag ω) t
            have hpj : pathJump (fun s => M s ω) t =
                M t ω - Function.leftLim (fun s => M s ω) t := rfl
            rw [hleftX, hYt, hpj]
    rw [heq, hcond3]
  have hLstopped_zero := (integral_eq_zero_iff_of_nonneg_ae hLnonneg hLint).mp hLcond_int
  have hleft_tau : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → τ ω = (t : WithTop ℝ≥0) →
      Function.leftLim (fun s => X s ω) t = 0 := by
    filter_upwards [hLstopped_zero] with ω hω t htpos hτt
    rwa [node_stoppedValueWithTop_coe hτt] at hω
  have hXlim_inf : ∀ᵐ ω ∂P, τ ω = ⊤ →
      Tendsto (fun n : ℕ => X (n : ℝ≥0) ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hMlim] with ω hlim hτtop
    have hYlim : Tendsto (fun n : ℕ => Real.exp (-((n : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      have hnat : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop
      have hneg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun n : ℕ => (-((n : ℕ) : ℝ))) atTop atBot := by
        simpa [Function.comp_def] using hneg.comp hnat
      simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp h1
    have hM0 : Tendsto (fun n : ℕ => M (n : ℝ≥0) ω) atTop (𝓝 (0 : ℝ)) := by
      simpa [nodeExpNeg_top hτtop] using hlim
    have hsub := hYlim.sub hM0
    have heq : (fun n : ℕ => X (n : ℝ≥0) ω) =
        fun n : ℕ => nodeY τ (n : ℝ≥0) ω - M (n : ℝ≥0) ω := by
      funext n
      rfl
    rw [heq]
    have heq_fun : (fun n : ℕ => nodeY τ (n : ℝ≥0) ω - M (n : ℝ≥0) ω) =
        fun n : ℕ => Real.exp (-((n : ℕ) : ℝ)) - M (n : ℝ≥0) ω := by
      funext n
      rw [nodeY_top hτtop]
      norm_num
    rw [heq_fun]
    simpa using hsub
  let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hεpos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
  have hεanti : Antitone ε := by
    intro m n hmn
    dsimp only [ε]
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.succ_le_succ hmn
  have hεtend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n =>
    hittingPos (fun t ω => X t ω) (Set.Iio (ε n))
  have hρstop : ∀ n, IsStoppingTime 𝓕 (ρ n) := by
    intro n
    have hweak : IsWeaklyOptional 𝓕 (ρ n) :=
      Kallenberg.isWeaklyOptional_hittingPos_of_isOpen hXad
        (fun ω => (hXcad ω).isRightContinuous) (measurableSet_Iio) isOpen_Iio
    have hsto := (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕) (τ := ρ n)).mp hweak
    rwa [Filtration.IsRightContinuous.eq] at hsto
  have hρprops : ∀ᵐ ω ∂P,
      Monotone (fun n => ρ n ω) ∧ (∀ n, ρ n ω ≤ τ ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 (τ ω)) ∧ (0 < τ ω → ∀ n, ρ n ω < τ ω) := by
    filter_upwards [hpos_before, hXzero_after, hleft_tau, hXlim_inf] with ω hp hz hl hi
    have h := node_path_announces (hXcad ω) hp hz hl hi hεpos hεanti hεtend
    simpa [ρ, ε, nodePathHittingPos, hittingPos] using h
  have hρmono : ∀ᵐ ω ∂P, Monotone fun n => ρ n ω := by
    filter_upwards [hρprops] with ω h
    exact h.1
  have hρtend : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (τ ω)) := by
    filter_upwards [hρprops] with ω h
    exact h.2.2.1
  have hρlt : ∀ᵐ ω ∂P, 0 < τ ω → ∀ n, ρ n ω < τ ω := by
    filter_upwards [hρprops] with ω h
    exact h.2.2.2
  exact ⟨ρ, { isStoppingTime := hρstop, mono := hρmono, tendsto := hρtend, lt := hρlt }⟩

private lemma node_isPredictableTime_of_cond3 (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hcond3 : ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
      ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0) :
    IsPredictableTime 𝓕 P τ := by
  obtain ⟨M, _hMad, hMcadlag, hMmart, hMcond, hMbound⟩ :=
    node_exists_cadlag_condExp_martingale h𝓕 hτ
  have hMbm : IsBoundedCadlagMartingale 𝓕 P M :=
    ⟨hMmart, Eventually.of_forall hMcadlag, ⟨1, hMbound⟩⟩
  exact node_isPredictableTime_of_condition h𝓕 hτ hMmart hMcadlag hMcond hMbound (hcond3 M hMbm)

/-- [kallenberg2021], Theorem 10.14, assuming `10.12` (`h1012`): for an optional time `τ`,
equivalence of predictability, predictability of `1 {τ ≤ t}`, and the vanishing of `E ΔM_τ` for
every bounded martingale `M`. -/
theorem isPredictableTime_tfae_of_doleans (h𝓕 : 𝓕.IsCompleteFor P)
    (h1012 : ∀ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A → HasIntegrableLimit P A →
      (IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    [IsPredictableTime 𝓕 P τ,
      IsStronglyPredictable 𝓕 (timeProcess τ),
      ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0].TFAE := by
  have h12 : IsPredictableTime 𝓕 P τ → IsStronglyPredictable 𝓕 (timeProcess τ) := by
    intro hpred
    have h := isStronglyPredictable_indicator (𝓕 := 𝓕) (P := P) h𝓕 hpred
      (α := fun _ : Ω => (1 : ℝ)) stronglyMeasurable_const
    change IsStronglyPredictable 𝓕 (fun t : ℝ≥0 =>
      {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (fun _ : Ω => (1 : ℝ)))
    exact h
  have h23 := node_isStronglyPredictable_timeProcess_iff_cond3 hτ h1012
  have h31 : (∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0) →
      IsPredictableTime 𝓕 P τ := fun hcond => node_isPredictableTime_of_cond3 h𝓕 hτ hcond
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23.mp
  tfae_have 3 → 1 := h31
  tfae_finish

/-- [kallenberg2021], Corollary 10.15, assuming `10.12` (`h1012`): the restriction of a predictable
time `τ` to an event of `𝓕_{τ-}` is predictable. -/
theorem isPredictableTime_restrictTime_of_doleans (h𝓕 : 𝓕.IsCompleteFor P)
    (h1012 : ∀ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A → HasIntegrableLimit P A →
      (IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsPredictableTime 𝓕 P τ)
    {A : Set Ω} (hA : MeasurableSet[𝓕.strictPast τ] A) :
    IsPredictableTime 𝓕 P (restrictTime τ A) := by
  have hτopt : IsStoppingTime 𝓕 τ := isStoppingTime_of_isPredictableTime h𝓕 hτ
  have hstrict_le_amb : 𝓕.strictPast τ ≤ hτopt.ambientSpace :=
    (measurableSet_strictPast_inter_lt hτopt hτopt).2
  have hAamb : MeasurableSet[hτopt.ambientSpace] A := hstrict_le_amb A hA
  have hτAopt : IsStoppingTime 𝓕 (restrictTime τ A) :=
    isStoppingTime_restrictTime hτopt hAamb
  let α : Ω → ℝ := A.indicator (fun _ : Ω => (1 : ℝ))
  have hα : StronglyMeasurable[𝓕.strictPast τ] α :=
    (measurable_const (a := (1 : ℝ)) |>.indicator hA).stronglyMeasurable
  have hpred := isStronglyPredictable_indicator (𝓕 := 𝓕) (P := P) h𝓕 hτ hα
  have heq : (fun (t : ℝ≥0) (ω : Ω) => {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator α ω) =
      timeProcess (restrictTime τ A) := by
    funext t ω
    rw [node_timeProcess_apply]
    by_cases hω : ω ∈ A
    · have hr : restrictTime τ A ω = τ ω := by simp [restrictTime, hω]
      rw [hr]
      have hαω : α ω = (1 : ℝ) := by simp [α, hω]
      rw [Set.indicator_apply]
      by_cases hτt : τ ω ≤ (t : WithTop ℝ≥0)
      · rw [ite_eq_left (show ω ∈ {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} from hτt),
            ite_eq_left hτt, hαω]
      · rw [ite_eq_right (show ω ∉ {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} from hτt),
            ite_eq_right hτt]
    · have hr : restrictTime τ A ω = ⊤ := by simp [restrictTime, hω]
      rw [hr]
      have hαω : α ω = 0 := by simp [α, hω]
      rw [Set.indicator_apply, hαω]
      rw [show (if ω ∈ {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} then (0 : ℝ) else 0) = 0 by
            split_ifs <;> rfl,
          ite_eq_right (not_le.mpr (WithTop.coe_lt_top t))]
  have hpredA : IsStronglyPredictable 𝓕 (timeProcess (restrictTime τ A)) := by
    rw [← heq]
    exact hpred
  exact node_isPredictableTime_of_cond3 h𝓕 hτAopt
    ((node_isStronglyPredictable_timeProcess_iff_cond3 hτAopt h1012).mp hpredA)

end HardPart

section Final

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.14: equivalent descriptions of predictable times. -/
theorem isPredictableTime_tfae (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    [IsPredictableTime 𝓕 P τ,
      IsStronglyPredictable 𝓕 (timeProcess τ),
      ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
        ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) τ ω ∂P = 0].TFAE :=
  isPredictableTime_tfae_of_doleans h𝓕 (fun _ ↦ isNatural_iff_isStronglyPredictable h𝓕) hτ

/-- [kallenberg2021], Corollary 10.15: the restriction of a predictable time `τ` to an event of
`𝓕_{τ-}` is predictable. -/
theorem isPredictableTime_restrictTime (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : IsPredictableTime 𝓕 P τ)
    {A : Set Ω} (hA : MeasurableSet[𝓕.strictPast τ] A) : IsPredictableTime 𝓕 P (restrictTime τ A) :=
  isPredictableTime_restrictTime_of_doleans h𝓕 (fun _ ↦ isNatural_iff_isStronglyPredictable h𝓕) hτ hA

end Final

end Kallenberg.Internal.Compensator
