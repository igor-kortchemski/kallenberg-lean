/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.PredictableTimeCriteria
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.16)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 1800

namespace Kallenberg.Internal.Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Elementary path facts -/

/-- The jump at time `0` is zero. -/
private lemma node_pathJump_zero (x : ℝ≥0 → ℝ) : pathJump x 0 = 0 := by
  have hleft : Function.leftLim x 0 = x 0 := leftLim_eq_of_isBot (f := x) (a := 0) (fun b => (zero_le : (0 : ℝ≥0) ≤ b))
  simp [pathJump, hleft]

/-- A value whose jump is zero agrees with the left limit. -/
private lemma node_leftLim_eq_of_pathJump_eq_zero {x : ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : pathJump x t = 0) : Function.leftLim x t = x t := by
  have h' : x t - Function.leftLim x t = 0 := h
  exact (sub_eq_zero.mp h').symm

/-- A càdlàg path with no jump at any time is continuous. -/
private lemma node_continuous_of_isCadlag_of_pathJump_eq_zero {x : ℝ≥0 → ℝ}
    (hcad : IsCadlag x) (hj : ∀ t : ℝ≥0, pathJump x t = 0) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hright : ContinuousWithinAt x (Set.Ioi t) t := hcad.isRightContinuous t
  have hleft : ContinuousWithinAt x (Set.Iio t) t := by
    have hlim := hcad.tendsto_nhdsLT_leftLim t
    have h' : Function.leftLim x t = x t := node_leftLim_eq_of_pathJump_eq_zero (hj t)
    rwa [h'] at hlim
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩

omit [IsProbabilityMeasure P] in
/-- If two almost surely right-continuous processes are versions of each other, they are
indistinguishable. -/
private lemma node_indistinguishable_of_isVersion {X Z : ℝ≥0 → Ω → ℝ}
    (hver : IsVersion P X Z)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    Indistinguishable P X Z := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, X (q : ℝ≥0) ω = Z (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q => hver (q : ℝ≥0)
  filter_upwards [hrat, hXrc, hZrc] with ω hω hXr hZr
  intro t
  have hbetween : ∀ n : ℕ, ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < t + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    obtain ⟨q, hq0, h1, h2⟩ :=
      (NNReal.lt_iff_exists_rat_btwn t (t + 1 / ((n : ℝ≥0) + 1))).1 (lt_add_of_pos_right t hpos)
    lift q to ℚ≥0 using hq0
    have hcast : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
      ext
      have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
      simp
    rw [hcast] at h1 h2
    exact ⟨q, h1, h2⟩
  choose qs hqgt hqub using hbetween
  have htend : Tendsto (fun n : ℕ => (qs n : ℝ≥0)) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hqgt⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hqgt n).le) (fun n => (hqub n).le)
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hXlim : Tendsto (fun n : ℕ => X (qs n : ℝ≥0) ω) atTop (𝓝 (X t ω)) := hXr t |>.tendsto.comp htend
  have hZlim : Tendsto (fun n : ℕ => Z (qs n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) := hZr t |>.tendsto.comp htend
  have hseq : (fun n : ℕ => X (qs n : ℝ≥0) ω) = fun n => Z (qs n : ℝ≥0) ω := by
    funext n
    exact hω (qs n)
  rw [hseq] at hXlim
  exact tendsto_nhds_unique hXlim hZlim

/-! ### The left grid and left limits -/

/-- The left grid point preceding `t` with mesh `1/(n+1)`. -/
private noncomputable def nodeLeftGrid (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((Nat.ceil (((n : ℝ≥0) + 1) * t) - 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma nodeLeftGrid_zero (n : ℕ) : nodeLeftGrid n 0 = 0 := by
  simp [nodeLeftGrid]

private lemma nodeLeftGrid_le (n : ℕ) (t : ℝ≥0) : nodeLeftGrid n t ≤ t := by
  by_cases ht : t = 0
  · subst t
    simp [nodeLeftGrid_zero]
  · let m : ℝ≥0 := (n : ℝ≥0) + 1
    let k : ℕ := Nat.ceil (m * t) - 1
    have hm : 0 < m := by positivity
    have hmt : 0 < m * t := mul_pos hm (lt_of_le_of_ne zero_le (Ne.symm ht))
    have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
    have hk : Nat.ceil (m * t) = k + 1 := by
      dsimp [k]
      omega
    have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
    have hdiv : ((k : ℕ) : ℝ≥0) / m < t := by
      rw [div_lt_iff₀ hm]
      simpa [mul_comm] using hI.1
    simpa [nodeLeftGrid, m, k] using hdiv.le

private lemma nodeLeftGrid_lt (n : ℕ) (t : ℝ≥0) (ht : 0 < t) : nodeLeftGrid n t < t := by
  let m : ℝ≥0 := (n : ℝ≥0) + 1
  let k : ℕ := Nat.ceil (m * t) - 1
  have hm : 0 < m := by positivity
  have hmt : 0 < m * t := mul_pos hm ht
  have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
  have hk : Nat.ceil (m * t) = k + 1 := by
    dsimp [k]
    omega
  have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
  have hdiv : ((k : ℕ) : ℝ≥0) / m < t := by
    rw [div_lt_iff₀ hm]
    simpa [mul_comm] using hI.1
  simpa [nodeLeftGrid, m, k] using hdiv

private lemma nodeLeftGrid_Ioc (n : ℕ) {k : ℕ} {t : ℝ≥0}
    (h1 : ((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) < t)
    (h2 : t ≤ (((k + 1 : ℕ) : ℝ≥0)) / ((n : ℝ≥0) + 1)) :
    nodeLeftGrid n t = ((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) := by
  let m : ℝ≥0 := (n : ℝ≥0) + 1
  have hm : 0 < m := by positivity
  have hI1 : ((k : ℕ) : ℝ≥0) < m * t := by
    have h := (div_lt_iff₀ hm).mp h1
    simpa [mul_comm] using h
  have hI2 : m * t ≤ (((k + 1 : ℕ) : ℝ≥0)) := by
    have h := (le_div_iff₀ hm).mp h2
    simpa [mul_comm] using h
  have hceil : Nat.ceil (m * t) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨hI1, hI2⟩
  simp [nodeLeftGrid, m, hceil]

private lemma nodeLeftGrid_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ => nodeLeftGrid n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hle (n : ℕ) : (nodeLeftGrid n t : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast nodeLeftGrid_le n t
  have hlow (n : ℕ) : (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (nodeLeftGrid n t : ℝ) := by
    by_cases ht : t = 0
    · subst t
      simp [nodeLeftGrid_zero]
      positivity
    · let m : ℝ≥0 := (n : ℝ≥0) + 1
      let k : ℕ := Nat.ceil (m * t) - 1
      have hm : 0 < m := by positivity
      have hmt : 0 < m * t := mul_pos hm (lt_of_le_of_ne zero_le (Ne.symm ht))
      have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
      have hk : Nat.ceil (m * t) = k + 1 := by
        dsimp [k]
        omega
      have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
      have hdiv1 : ((k : ℕ) : ℝ≥0) / m < t := by
        rw [div_lt_iff₀ hm]
        simpa [mul_comm] using hI.1
      have hdiv : t ≤ ((k + 1 : ℕ) : ℝ≥0) / m := by
        rw [le_div_iff₀ hm]
        simpa [mul_comm] using hI.2
      have hgrid : nodeLeftGrid n t = ((k : ℕ) : ℝ≥0) / m :=
        nodeLeftGrid_Ioc n hdiv1 hdiv
      have hdiv_n : t ≤ ((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) := by
        simpa [m] using hdiv
      have hdivr : (t : ℝ) ≤
          ((((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr hdiv_n
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] at hdivr
      have hcoew : (t : ℝ) ≤ (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by
        simpa [Nat.cast_add] using hdivr
      have hgrid' : (nodeLeftGrid n t : ℝ) = ((k : ℕ) : ℝ) / ((n : ℝ) + 1) := by
        rw [hgrid]
        simp [m]
      rw [hgrid']
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcalc : (((k : ℕ) : ℝ) / ((n : ℝ) + 1)) = (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) -
          1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      rw [hcalc]
      linarith
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hle

private lemma node_tendsto_leftLim_of_cadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => x (nodeLeftGrid n t)) atTop (𝓝 (Function.leftLim x t)) := by
  by_cases ht : t = 0
  · subst t
    have hlim : Tendsto (fun n : ℕ => x (nodeLeftGrid n 0)) atTop (𝓝 (x 0)) := by
      simp only [nodeLeftGrid_zero]
      exact tendsto_const_nhds
    have hleft : Function.leftLim x 0 = x 0 :=
      leftLim_eq_of_isBot (f := x) (a := 0) (fun b => (zero_le : (0 : ℝ≥0) ≤ b))
    rwa [hleft]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hlim : Tendsto (fun n : ℕ => nodeLeftGrid n t) atTop (𝓝 t) := nodeLeftGrid_tendsto t
    have hlt : ∀ n : ℕ, nodeLeftGrid n t < t := fun n => nodeLeftGrid_lt n t htpos
    have hwithin : Tendsto (fun n : ℕ => nodeLeftGrid n t) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall hlt⟩
    exact (hx.tendsto_nhdsLT_leftLim t).comp hwithin

omit [IsProbabilityMeasure P] in
/-- For a predictable process with càdlàg paths, the left-limit process is measurable for the
predictable σ-field. -/
lemma node_measurable_leftLim_of_predictable {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable[𝓕.predictable] (Function.uncurry fun t ω ↦ Function.leftLim (fun s ↦ X s ω) t) := by
  let v : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω => X (nodeLeftGrid n s) ω
  have hvmeas (n : ℕ) : Measurable[𝓕.predictable] (Function.uncurry (v n)) := by
    intro B hB
    let mm : ℝ≥0 := (n : ℝ≥0) + 1
    have hmm : 0 < mm := by positivity
    have hXa : StronglyAdapted 𝓕 X := hX.stronglyAdapted
    have hpre : Function.uncurry (v n) ⁻¹' B =
        (({0} : Set ℝ≥0) ×ˢ (X 0 ⁻¹' B)) ∪
          ⋃ k : ℕ, Set.Ioc (((k : ℕ) : ℝ≥0) / mm) ((((k + 1 : ℕ) : ℝ≥0)) / mm) ×ˢ
            (X (((k : ℕ) : ℝ≥0) / mm) ⁻¹' B) := by
      ext p
      rcases p with ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hmem
        by_cases hs : s = 0
        · subst s
          left
          simpa [v, nodeLeftGrid_zero] using hmem
        · right
          have hspos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs)
          let k : ℕ := Nat.ceil (mm * s) - 1
          have hmts : 0 < mm * s := mul_pos hmm hspos
          have hceil : 0 < Nat.ceil (mm * s) := Nat.ceil_pos.mpr hmts
          have hk : Nat.ceil (mm * s) = k + 1 := by
            dsimp [k]
            omega
          have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
          have hdiv1 : ((k : ℕ) : ℝ≥0) / mm < s := by
            rw [div_lt_iff₀ hmm]
            simpa [mul_comm] using hI.1
          have hdiv2 : s ≤ (((k + 1 : ℕ) : ℝ≥0)) / mm := by
            rw [le_div_iff₀ hmm]
            simpa [mul_comm] using hI.2
          refine ⟨k, ⟨hdiv1, hdiv2⟩, ?_⟩
          have hgrid : nodeLeftGrid n s = ((k : ℕ) : ℝ≥0) / mm :=
            nodeLeftGrid_Ioc n hdiv1 hdiv2
          simpa [v, hgrid] using hmem
      · rintro (⟨rfl, hmem⟩ | ⟨k, ⟨h1, h2⟩, hmem⟩)
        · have hgrid : nodeLeftGrid n 0 = 0 := nodeLeftGrid_zero n
          simpa [v, hgrid] using hmem
        · have hgrid : nodeLeftGrid n s = ((k : ℕ) : ℝ≥0) / mm :=
            nodeLeftGrid_Ioc n h1 h2
          simpa [v, hgrid] using hmem
    rw [hpre]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k => ?_)
    · simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕)
        (s := X 0 ⁻¹' B) (by simpa using (hXa 0).measurable hB)
    · have hmk0 : MeasurableSet[𝓕 (((k : ℕ) : ℝ≥0) / mm)]
          (X (((k : ℕ) : ℝ≥0) / mm) ⁻¹' B) := (hXa _).measurable hB
      exact measurableSet_predictable_Ioc_prod (𝓕 := 𝓕)
        (((k : ℕ) : ℝ≥0) / mm) ((((k + 1 : ℕ) : ℝ≥0)) / mm) hmk0
  have hlim : Tendsto (fun n => Function.uncurry (v n)) atTop
      (𝓝 (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨s, ω⟩
    exact node_tendsto_leftLim_of_cadlag (hcad ω) s
  exact @measurable_of_tendsto_metrizable (ℝ≥0 × Ω) ℝ 𝓕.predictable _ _ _ _
    (fun n => Function.uncurry (v n))
    (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)
    (fun n => hvmeas n) hlim

/-! ### Predictability of stopping and of the upper time interval -/

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma node_exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

omit [IsProbabilityMeasure P] in
/-- For an optional time `τ`, the event `{τ < t}` belongs to `𝓕 t`. -/
private lemma node_measurableSet_lt_time {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0)} := by
  have hset : {ω | τ ω < (t : WithTop ℝ≥0)} =
      ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) < t}, {ω | τ ω ≤ ((q.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases hτω : τ ω with
      | top => rw [hτω] at h; exact absurd h (not_lt_of_ge le_top)
      | coe r =>
        have hrt : r < t := WithTop.coe_lt_coe.1 (by simpa [hτω] using h)
        obtain ⟨q, hrq, hqt⟩ := node_exists_nnrat_between hrt
        refine ⟨⟨q, hqt⟩, ?_⟩
        exact WithTop.coe_le_coe.2 (by simpa using hrq.le)
    · rintro ⟨⟨q, hqt⟩, hq⟩
      exact lt_of_le_of_lt hq (WithTop.coe_lt_coe.2 hqt)
  rw [hset]
  exact MeasurableSet.iUnion fun q => 𝓕.mono q.2.le _ (hτ (q.1 : ℝ≥0))

omit [IsProbabilityMeasure P] in
/-- For an optional time `τ`, the trace of its strict past on `{τ ≤ t}` is contained in `𝓕 t`. -/
private lemma node_measurableSet_strictPast_inter_le_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕.strictPast τ] A) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
  classical
  let C : Set Ω := {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  have hC : MeasurableSet[𝓕 t] C := hτ t
  let S : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => MeasurableSet[𝓕 t] (A ∩ C)
      measurableSet_empty := by simp
      measurableSet_compl := fun A hA => by
        have h : Aᶜ ∩ C = C \ (A ∩ C) := by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_sdiff]; tauto
        rw [h]
        exact hC.diff hA
      measurableSet_iUnion := fun A hA => by
        rw [Set.iUnion_inter]
        exact MeasurableSet.iUnion hA }
  have hle : 𝓕.strictPast τ ≤ S := by
    rw [Filtration.strictPast]
    refine sup_le ?_ ?_
    · intro A hA
      exact (𝓕.mono (bot_le : (⊥ : ℝ≥0) ≤ t) A hA).inter hC
    · refine MeasurableSpace.generateFrom_le ?_
      rintro B ⟨s, A0, hA0, rfl⟩
      show MeasurableSet[𝓕 t] ((A0 ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ C)
      by_cases hst : s ≤ t
      · have hA0' : MeasurableSet[𝓕 t] A0 := 𝓕.mono hst A0 hA0
        have hlt : MeasurableSet[𝓕 t] {ω | (s : WithTop ℝ≥0) < τ ω} := by
          have hle' : MeasurableSet[𝓕 t] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
            𝓕.mono hst _ (hτ s)
          have hset : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
          rw [hset]
          exact hle'.compl
        exact (hA0'.inter hlt).inter hC
      · have hst' : t < s := lt_of_not_ge hst
        have hempty : (A0 ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ C = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hsτ⟩, hτt⟩
          have hts : (t : WithTop ℝ≥0) < s := WithTop.coe_lt_coe.2 hst'
          exact absurd (lt_of_lt_of_le hsτ hτt) (not_lt.mpr hts.le)
        rw [hempty]
        exact @MeasurableSet.empty Ω (𝓕 t)
  exact hle A hA

omit [IsProbabilityMeasure P] in
/-- For an optional time `τ`, the trace of its strict past on `{τ < t}` is contained in `𝓕 t`. -/
private lemma node_measurableSet_strictPast_inter_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕.strictPast τ] A) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < (t : WithTop ℝ≥0)}) := by
  have hset : {ω | τ ω < (t : WithTop ℝ≥0)} =
      ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) < t}, {ω | τ ω ≤ ((q.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases hτω : τ ω with
      | top => rw [hτω] at h; exact absurd h (not_lt_of_ge le_top)
      | coe r =>
        have hrt : r < t := WithTop.coe_lt_coe.1 (by simpa [hτω] using h)
        obtain ⟨q, hrq, hqt⟩ := node_exists_nnrat_between hrt
        refine ⟨⟨q, hqt⟩, ?_⟩
        exact WithTop.coe_le_coe.2 (by simpa using hrq.le)
    · rintro ⟨⟨q, hqt⟩, hq⟩
      exact lt_of_le_of_lt hq (WithTop.coe_lt_coe.2 hqt)
  rw [hset, Set.inter_iUnion]
  exact MeasurableSet.iUnion fun q => by
    have hq := node_measurableSet_strictPast_inter_le_time hτ (q.1 : ℝ≥0) hA
    exact 𝓕.mono q.2.le _ hq

omit [IsProbabilityMeasure P] in
/-- Left-continuity of a constant times the indicator of `(τ, ∞)`. -/
private lemma node_isLeftContinuous_mul_indicator {τ : Ω → WithTop ℝ≥0} (c : Ω → ℝ) (ω : Ω) :
    IsLeftContinuous fun t : ℝ≥0 => c ω * (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
  intro a
  cases hτω : τ ω with
  | top =>
    have hval : ∀ t : ℝ≥0,
        c ω * (if (⊤ : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
      intro t
      have hnot : ¬ (⊤ : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := not_lt_of_ge le_top
      rw [ite_eq_right hnot]
      ring
    have htend : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] a)
        (𝓝 (c ω * (if (⊤ : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
      rw [hval a]
      exact tendsto_const_nhds
    refine htend.congr' ?_
    filter_upwards with t
    exact (hval t).symm
  | coe r =>
    by_cases hra : r < a
    · have hval_a : c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0) = c ω := by
        rw [ite_eq_left (WithTop.coe_lt_coe.2 hra)]
        ring
      have hmem : {t : ℝ≥0 | r < t} ∈ 𝓝 a := isOpen_Ioi.mem_nhds hra
      have hmem' : {t : ℝ≥0 | (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0)} ∈ 𝓝 a :=
        Filter.mem_of_superset hmem (fun t ht => WithTop.coe_lt_coe.2 ht)
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
        Filter.eventually_iff.mpr (nhdsWithin_le_nhds hmem')
      have htend : Tendsto (fun _ : ℝ≥0 => c ω) (𝓝[<] a)
          (𝓝 (c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
        rw [hval_a]
        exact tendsto_const_nhds
      refine htend.congr' ?_
      filter_upwards [hev] with t ht
      have hval_t : c ω * (if (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = c ω := by
        rw [ite_eq_left ht]
        ring
      exact hval_t.symm
    · have hle : a ≤ r := le_of_not_gt hra
      have hval_a : c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
        have hnot : ¬ (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) := by
          rw [WithTop.coe_lt_coe]; exact hra
        rw [ite_eq_right hnot]
        ring
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, ¬ (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hta : t < a := ht
        have htr : ¬ r < t := not_lt.mpr (le_trans hta.le hle)
        rwa [WithTop.coe_lt_coe]
      have htend : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] a)
          (𝓝 (c ω * (if (r : WithTop ℝ≥0) < (a : WithTop ℝ≥0) then (1 : ℝ) else 0))) := by
        rw [hval_a]
        exact tendsto_const_nhds
      refine htend.congr' ?_
      filter_upwards [hev] with t ht
      have hval_t : c ω * (if (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right ht]
        ring
      exact hval_t.symm

omit [IsProbabilityMeasure P] in
/-- For an optional time `τ`, the indicator process of `(τ, ∞)` is predictable. -/
private lemma node_isStronglyPredictable_Ioi_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (fun t ω => if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
  classical
  refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    have hAt : MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0)} :=
      node_measurableSet_lt_time hτ t
    have hmeas : Measurable[𝓕 t] fun ω =>
        (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      intro B hB
      have hpre : (fun ω => if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) ⁻¹' B =
          (if (1 : ℝ) ∈ B then {ω | τ ω < (t : WithTop ℝ≥0)} else ∅) ∪
            (if (0 : ℝ) ∈ B then {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ else ∅) := by
        ext ω
        by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B <;>
          by_cases h : τ ω < (t : WithTop ℝ≥0) <;> simp_all
      rw [hpre]
      have h1set : MeasurableSet[𝓕 t]
          (if (1 : ℝ) ∈ B then {ω | τ ω < (t : WithTop ℝ≥0)} else ∅) := by
        by_cases h1 : (1 : ℝ) ∈ B
        · rw [ite_eq_left h1]; exact hAt
        · rw [ite_eq_right h1]; exact @MeasurableSet.empty Ω (𝓕 t)
      have h0set : MeasurableSet[𝓕 t]
          (if (0 : ℝ) ∈ B then {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ else ∅) := by
        by_cases h0 : (0 : ℝ) ∈ B
        · rw [ite_eq_left h0]; exact hAt.compl
        · rw [ite_eq_right h0]; exact @MeasurableSet.empty Ω (𝓕 t)
      exact h1set.union h0set
    exact hmeas.stronglyMeasurable
  · intro ω
    simpa using node_isLeftContinuous_mul_indicator (fun _ => (1 : ℝ)) ω

omit [IsProbabilityMeasure P] in
/-- Stopping a predictable process at an optional time keeps it predictable. -/
private lemma node_isStronglyPredictable_stoppedProcess {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stoppedProcess X τ) := by
  classical
  have hXm : Measurable[𝓕.predictable] (Function.uncurry X) := hX.measurable
  have hXa : StronglyAdapted 𝓕 X := hX.stronglyAdapted
  -- the second piece of the stopped process: `X_τ 1_{(τ,∞)}`
  let φ : Ω → ℝ := stoppedValueWithTop X (fun _ => 0) τ
  let Q : ℝ≥0 → Ω → ℝ := fun t ω => φ ω * (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0)
  have hφ : Measurable[𝓕.strictPast τ] φ :=
    measurable_strictPast_stoppedValueWithTop hXm hτ 0
  have hQ : IsStronglyPredictable 𝓕 Q := by
    refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
    · intro t
      have hAt : MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0)} :=
        node_measurableSet_lt_time hτ t
      have hmeas : Measurable[𝓕 t] (Q t) := by
        intro B hB
        have hBφ : MeasurableSet[𝓕.strictPast τ] {ω | φ ω ∈ B} := hφ hB
        have hAφ : MeasurableSet[𝓕 t] ({ω | τ ω < (t : WithTop ℝ≥0)} ∩ {ω | φ ω ∈ B}) := by
          have h := node_measurableSet_strictPast_inter_lt_time hτ t hBφ
          rwa [Set.inter_comm] at h
        have hpre : (Q t) ⁻¹' B =
            (({ω | τ ω < (t : WithTop ℝ≥0)} ∩ {ω | φ ω ∈ B})) ∪
              ({ω | ¬ τ ω < (t : WithTop ℝ≥0)} ∩ (if (0 : ℝ) ∈ B then Set.univ else ∅)) := by
          ext ω
          by_cases h0 : (0 : ℝ) ∈ B <;> by_cases h : τ ω < (t : WithTop ℝ≥0) <;>
            simp_all [Q]
        rw [hpre]
        refine MeasurableSet.union hAφ ?_
        have h0set : MeasurableSet[𝓕 t]
            ({ω | ¬ τ ω < (t : WithTop ℝ≥0)} ∩ (if (0 : ℝ) ∈ B then Set.univ else ∅)) := by
          by_cases h0 : (0 : ℝ) ∈ B
          · rw [ite_eq_left h0, Set.inter_univ]; exact hAt.compl
          · rw [ite_eq_right h0, Set.inter_empty]; exact @MeasurableSet.empty Ω (𝓕 t)
        exact h0set
      exact hmeas.stronglyMeasurable
    · intro ω
      exact node_isLeftContinuous_mul_indicator φ ω
  -- the first piece: `X 1_{[0,τ]}`
  let S : Set (ℝ≥0 × Ω) := {p | ¬ τ p.2 < (p.1 : WithTop ℝ≥0)}
  have hJ : IsStronglyPredictable 𝓕
      (fun t ω => if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
    node_isStronglyPredictable_Ioi_time hτ
  have hS : MeasurableSet[𝓕.predictable] S := by
    have hpre : (Function.uncurry fun (t : ℝ≥0) (ω : Ω) =>
        if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) ⁻¹' {1} =
        {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      by_cases h : τ ω < (t : WithTop ℝ≥0)
      · rw [ite_eq_left h]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [ite_eq_right h]
        exact ⟨fun h01 => absurd h01 (by norm_num), fun hc => absurd hc h⟩
    have hmeas := hJ.measurable (measurableSet_singleton (1 : ℝ))
    rw [hpre] at hmeas
    simpa [S, Set.compl_ofPred] using hmeas.compl
  let P1 : ℝ≥0 → Ω → ℝ := fun t ω => X t ω * (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0)
  have hP1 : IsStronglyPredictable 𝓕 P1 := by
    have hind : StronglyMeasurable[𝓕.predictable]
        (fun p : ℝ≥0 × Ω => S.indicator (Function.uncurry X) p) :=
      hX.indicator hS
    have hfun : (fun p : ℝ≥0 × Ω => S.indicator (Function.uncurry X) p) =
        Function.uncurry P1 := by
      ext p
      rcases p with ⟨t, ω⟩
      by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
      · have hnot : ¬ τ ω < (t : WithTop ℝ≥0) := not_lt.mpr h
        have hmem : (t, ω) ∈ S := hnot
        change S.indicator (Function.uncurry X) (t, ω) = P1 t ω
        rw [Set.indicator_of_mem hmem]
        change X t ω = X t ω * (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0)
        rw [ite_eq_left h]
        ring
      · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge h
        have hnotmem : (t, ω) ∉ S := by simpa [S] using hlt
        change S.indicator (Function.uncurry X) (t, ω) = P1 t ω
        rw [Set.indicator_of_notMem hnotmem]
        change (0 : ℝ) = X t ω * (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0)
        rw [ite_eq_right h]
        ring
    rwa [hfun] at hind
  have hsum : StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => Function.uncurry P1 p + Function.uncurry Q p) :=
    hP1.add hQ
  have hfun : Function.uncurry (stoppedProcess X τ) =
      fun p : ℝ≥0 × Ω => Function.uncurry P1 p + Function.uncurry Q p := by
    ext p
    rcases p with ⟨t, ω⟩
    change X (min (t : WithTop ℝ≥0) (τ ω)).untopA ω = P1 t ω + Q t ω
    by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
    · have hmin : min (t : WithTop ℝ≥0) (τ ω) = (t : WithTop ℝ≥0) := min_eq_left h
      have hnot : ¬ τ ω < (t : WithTop ℝ≥0) := not_lt.mpr h
      rw [hmin]
      have hP1' : P1 t ω = X t ω := by
        change X t ω * (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) = X t ω
        rw [ite_eq_left h]
        ring
      have hQ' : Q t ω = 0 := by
        change φ ω * (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = 0
        rw [ite_eq_right hnot]
        ring
      rw [hP1', hQ', add_zero]
      rfl
    · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge h
      cases hτω : τ ω with
      | top => rw [hτω] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe r =>
        have hlt' : (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by simpa [hτω] using hlt
        have hmin : min (t : WithTop ℝ≥0) ((r : ℝ≥0) : WithTop ℝ≥0) = ((r : ℝ≥0) : WithTop ℝ≥0) :=
          min_eq_right hlt'.le
        have hP1' : P1 t ω = 0 := by
          change X t ω * (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) = 0
          rw [ite_eq_right h]
          ring
        have hQ' : Q t ω = X r ω := by
          change φ ω * (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = X r ω
          rw [ite_eq_left (by simpa [hτω] using hlt)]
          have hφr : φ ω = X r ω := by
            change ((τ ω).map fun s => X s ω).untopD 0 = X r ω
            rw [hτω]
            rfl
          rw [hφr, mul_one]
        rw [hmin, hP1', hQ', zero_add]
        rfl
  show StronglyMeasurable[𝓕.predictable] (Function.uncurry (stoppedProcess X τ))
  rw [hfun]
  exact hsum

/-! ### Continuity implies predictability -/

omit [IsProbabilityMeasure P] in
/-- A strongly adapted process with right-continuous paths which are almost surely continuous is
predictable, for a complete filtration. -/
private lemma node_isStronglyPredictable_of_ae_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    IsStronglyPredictable 𝓕 X := by
  classical
  set N : Set Ω := {ω | ¬ Continuous fun t ↦ X t ω} with hNdef
  have hN : P N = 0 := by
    rw [ae_iff] at hcont
    simpa [N] using hcont
  have hNm : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else X t ω
  have hYad : StronglyAdapted 𝓕 Y := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hNm
    exact StronglyMeasurable.ite hNt stronglyMeasurable_const (hX t)
  have hYcont : ∀ ω, Continuous fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t : ℝ≥0 => Y t ω) = fun _ => 0 := by
        funext t; simp [Y, hω]
      rw [hconst]
      exact continuous_const
    · have hfun : (fun t : ℝ≥0 => Y t ω) = fun t => X t ω := by
        funext t; simp [Y, hω]
      rw [hfun]
      by_contra hc
      exact hω hc
  have hYlc : ∀ ω, IsLeftContinuous fun t ↦ Y t ω := fun ω => (hYcont ω).isLeftContinuous
  have hYpred : IsStronglyPredictable 𝓕 Y :=
    isStronglyPredictable_of_isLeftContinuous hYad hYlc
  have hXY : Indistinguishable P X Y := by
    have haeN : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]; simpa [N] using hN
    filter_upwards [haeN] with ω hω
    intro t
    simp [Y, hω]
  exact isStronglyPredictable_of_indistinguishable h𝓕 hYpred hXY hrc

/-- Near a jump of size at least `ε` of a càdlàg path, the path differs by at least `ε / 2` from
its value at the jump. -/
private lemma node_exists_left_near_of_jump {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {t b : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (hbt : b < t)
    (hjump : ε ≤ |pathJump x t|) :
    ∃ s : ℝ≥0, b < s ∧ s < t ∧ ε / 2 ≤ |x s - x t| := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  let l := Function.leftLim x t
  have hlim : Tendsto x (𝓝[<] t) (𝓝 l) := hx.tendsto_nhdsLT_leftLim t
  have hball : ∀ᶠ s in 𝓝[<] t, dist (x s) l < ε / 2 :=
    hlim.eventually (Metric.ball_mem_nhds l (half_pos hε))
  have hgt : ∀ᶠ s in 𝓝[<] t, b < s :=
    (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  obtain ⟨s, hball, hbgt, hst⟩ := (hball.and (hgt.and hlt)).exists
  refine ⟨s, hbgt, hst, ?_⟩
  have hdist : |x s - l| < ε / 2 := by simpa [Real.dist_eq] using hball
  have harg : (x s - l) - (x s - x t) = x t - l := by ring
  have htri : |x t - l| ≤ |x s - l| + |x s - x t| := by
    calc
      |x t - l| = |(x s - l) - (x s - x t)| := by rw [harg]
      _ ≤ |x s - l| + |x s - x t| := abs_sub _ _
  have hpath : |x t - l| = |pathJump x t| := rfl
  have hhalf : ε / 2 < |x s - x t| := by linarith
  exact le_of_lt hhalf

omit [IsProbabilityMeasure P] in
/-- For a càdlàg path, the first time after `0` of a jump larger than `ε` is attained whenever it
is finite. -/
private lemma node_debut_jump_mem {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    {τ : WithTop ℝ≥0}
    (hτ : τ = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ ε < |pathJump x t|}))
    (hfin : τ < ⊤) :
    0 < τ.untopD 0 ∧ ε < |pathJump x (τ.untopD 0)| := by
  classical
  set S : Set ℝ≥0 := {t | 0 < t ∧ ε < |pathJump x t|} with hSdef
  set m : ℝ≥0 := τ.untopD 0 with hm
  have hτm : τ = (m : WithTop ℝ≥0) := by
    cases h : τ with
    | top => rw [h] at hfin; exact absurd hfin (lt_irrefl _)
    | coe r => rw [hm, h, WithTop.untopD_coe]
  have hsInf : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) = (m : WithTop ℝ≥0) :=
    hτ.symm.trans hτm
  have hmem : m ∈ S := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ s : ℝ≥0, s ∈ S ∧ m ≤ s ∧ s < m + 1 / ((n : ℝ≥0) + 1) := by
      intro n
      have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
      have hlt : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) <
          (((m + 1 / ((n : ℝ≥0) + 1)) : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hsInf]
        exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right m hpos)
      obtain ⟨y, hy, hylt⟩ := sInf_lt_iff.1 hlt
      rcases hy with ⟨s, hsS, rfl⟩
      have hms : m ≤ s := by
        have hle : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) ≤ (s : WithTop ℝ≥0) :=
          sInf_le (Set.mem_image_of_mem _ hsS)
        rw [hsInf] at hle
        exact WithTop.coe_le_coe.1 hle
      exact ⟨s, hsS, hms, WithTop.coe_lt_coe.1 hylt⟩
    choose s hsS hms hsupper using hseq
    have hmlt : ∀ n, m < s n := fun n => lt_of_le_of_ne (hms n) (fun hmn => hnot (hmn ▸ hsS n))
    have hs_tend : Tendsto s atTop (𝓝 m) := by
      have hupper_tend : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 m) := by
        simpa using (tendsto_const_nhds (x := m)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
        hms (fun n => (hsupper n).le)
    have hnear : ∀ n : ℕ, ∃ u : ℝ≥0, m < u ∧ u < s n ∧ ε / 2 ≤ |x u - x (s n)| := fun n =>
      node_exists_left_near_of_jump hx hε (lt_of_le_of_lt zero_le (hmlt n)) (hmlt n)
        (le_of_lt (hsS n).2)
    choose u hum hus huabs using hnear
    have hu_tend : Tendsto u atTop (𝓝 m) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_tend
        (fun n => (hum n).le) (fun n => (hus n).le)
    have hxs : Tendsto (fun n => x (s n)) atTop (𝓝 (x m)) := by
      have hmem : Tendsto s atTop (𝓝[>] m) :=
        tendsto_nhdsWithin_iff.2 ⟨hs_tend, Filter.Eventually.of_forall hmlt⟩
      exact (hx.isRightContinuous m).tendsto.comp hmem
    have hxu : Tendsto (fun n => x (u n)) atTop (𝓝 (x m)) := by
      have hmem : Tendsto u atTop (𝓝[>] m) :=
        tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall hum⟩
      exact (hx.isRightContinuous m).tendsto.comp hmem
    have hdiff : Tendsto (fun n => |x (u n) - x (s n)|) atTop (𝓝 0) := by
      have := (hxu.sub hxs).norm
      simpa [Real.norm_eq_abs] using this
    obtain ⟨n, hn⟩ := (hdiff.eventually (eventually_lt_nhds (half_pos hε))).exists
    exact absurd hn (not_lt.mpr (huabs n))
  exact ⟨hmem.1, hmem.2⟩

omit [IsProbabilityMeasure P] in
/-- Positive parts of a uniformly integrable family are uniformly integrable. -/
private lemma node_uniformIntegrable_posPart {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ (f i ω)⁺) 1 P := by
  have hle : ∀ i ω, ‖(f i ω)⁺‖ ≤ ‖f i ω‖ := by
    intro i ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : 0 ≤ f i ω
    · rw [posPart_eq_self.mpr hx, abs_of_nonneg hx]
    · rw [posPart_eq_zero.mpr (le_of_not_ge hx), abs_zero]
      positivity
  have hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ (f i ω)⁺) P := fun i =>
    continuous_posPart.comp_aestronglyMeasurable (hf.aestronglyMeasurable i)
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hf.1 ε hε
    refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
    exact (eLpNorm_mono_ae (hmeas i).restrict
      (Filter.Eventually.of_forall fun ω ↦ hle i ω)).trans (h i s hs)
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun i ↦ ?_⟩
    exact (eLpNorm_mono (hmeas i) (hle i)).trans (hC i)

omit [IsProbabilityMeasure P] in
/-- Negating a uniformly integrable family preserves uniform integrability. -/
private lemma node_uniformIntegrable_neg {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ -f i ω) 1 P := by
  refine ⟨hf.1.neg, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun i ↦ ?_⟩
  change eLpNorm (-(f i)) 1 P ≤ (C : ℝ≥0∞)
  rw [eLpNorm_neg]
  exact hC i

/-- Optional sampling for a uniformly integrable martingale, with the value at infinity provided
by the almost sure limit: for all optional times `σ`, `τ`, the stopped value at `σ ∧ τ` is the
conditional expectation of the stopped value at `τ` given `𝓕_σ`. -/
private lemma node_exists_optional_sampling_eq [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hXmart : Martingale X 𝓕 P) (hXUI : UniformIntegrable X 1 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    ∃ ξ : Ω → ℝ, Integrable ξ P ∧
      ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
        Integrable (stoppedValueWithTop X ξ τ) P ∧
          stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[P]
            P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := by
  classical
  have hUIpos : UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P :=
    node_uniformIntegrable_posPart hXUI
  have hUIneg : UniformIntegrable (-X) 1 P := node_uniformIntegrable_neg hXUI
  have hUInegPos : UniformIntegrable (fun t ω ↦ ((-X) t ω)⁺) 1 P :=
    node_uniformIntegrable_posPart hUIneg
  have hrc_neg : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-X) t ω :=
    hrc.mono fun ω hω => by simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hT := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hXmart.submartingale hrc
  have hTneg := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hXmart.neg.submartingale hrc_neg
  obtain ⟨ξ, hξint, hξtend, hξsample⟩ := (hT.out 1 2).mp hUIpos
  obtain ⟨η, hηint, hηtend, hηsample⟩ := (hTneg.out 1 2).mp hUInegPos
  have hηeq : η =ᵐ[P] fun ω ↦ -ξ ω := by
    filter_upwards [hξtend, hηtend] with ω h1 h2
    have h2' : Tendsto (fun t : ℝ≥0 ↦ -X t ω) atTop (𝓝 (η ω)) := by
      simpa using h2
    exact tendsto_nhds_unique h2' h1.neg
  have hneg_stopped : ∀ s : Ω → WithTop ℝ≥0,
      stoppedValueWithTop (-X) η s =ᵐ[P] fun ω ↦ -stoppedValueWithTop X ξ s ω := by
    intro s
    filter_upwards [hηeq] with ω hω
    cases hs : s ω with
    | top => simp [stoppedValueWithTop, hs, hω]
    | coe t =>
      simp only [stoppedValueWithTop, hs, WithTop.map_coe, WithTop.untopD_coe]
      rfl
  refine ⟨ξ, hξint, ?_⟩
  intro σ τ hσ hτ
  have hint : Integrable (stoppedValueWithTop X ξ τ) P := (hξsample σ τ hσ hτ).1
  have hle : stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
      P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := (hξsample σ τ hσ hτ).2
  have hneg := (hηsample σ τ hσ hτ).2
  have hnegZ := hneg_stopped (fun ω ↦ min (σ ω) (τ ω))
  have hnegY := hneg_stopped τ
  let F := hσ.ambientSpace
  have hceq1 : P[stoppedValueWithTop (-X) η τ | F] =ᵐ[P]
      P[fun ω ↦ -stoppedValueWithTop X ξ τ ω | F] :=
    condExp_congr_ae (m := F) (μ := P) hnegY
  have hceq2 : P[(fun ω ↦ -stoppedValueWithTop X ξ τ ω) | F] =ᵐ[P]
      fun ω ↦ -P[stoppedValueWithTop X ξ τ | F] ω := by
    change P[-stoppedValueWithTop X ξ τ | F] =ᵐ[P]
      (-P[stoppedValueWithTop X ξ τ | F] : Ω → ℝ)
    exact condExp_neg (μ := P) (m := F) (stoppedValueWithTop X ξ τ)
  have hrev_le : (fun ω ↦ -stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ω) ≤ᵐ[P]
      fun ω ↦ -P[stoppedValueWithTop X ξ τ | F] ω := by
    filter_upwards [hneg, hnegZ, hceq1, hceq2] with ω h1 h2 h3 h4
    rw [h2] at h1
    rw [h3, h4] at h1
    exact h1
  have hle_rev : P[stoppedValueWithTop X ξ τ | F] ≤ᵐ[P]
      stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) := by
    filter_upwards [hrev_le] with ω hω
    linarith
  refine ⟨hint, ?_⟩
  filter_upwards [hle, hle_rev] with ω h1 h2
  exact le_antisymm h1 h2

omit [IsProbabilityMeasure P] in
/-- The strict past of an optional time is contained in the ambient σ-field. -/
private lemma node_strictPast_le {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.strictPast τ ≤ m := by
  rw [Filtration.strictPast]
  refine sup_le ?_ ?_
  · intro A hA
    exact 𝓕.le (⊥ : ℝ≥0) A hA
  · refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨s, A, hA, rfl⟩
    have hA' : MeasurableSet[m] A := 𝓕.le s A hA
    have hlt : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hle' : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} := 𝓕.le s _ (hτ s)
      have hset : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hset]
      exact hle'.compl
    exact hA'.inter hlt

omit [IsProbabilityMeasure P] in
/-- If two optional times satisfy `σ ≤ τ` almost surely, then `𝓕_σ ⊆ 𝓕_τ` for a complete
filtration. -/
private lemma node_ambientSpace_mono_of_ae_le (h𝓕 : 𝓕.IsCompleteFor P)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hle : ∀ᵐ ω ∂P, σ ω ≤ τ ω) : hσ.ambientSpace ≤ hτ.ambientSpace := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  have hset : A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      ((A ∩ {ω | σ ω ≤ τ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) ∪
        ((A ∩ {ω | τ ω < σ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hleω : σ ω ≤ τ ω
      · exact Or.inl ⟨⟨h.1, hleω⟩, h.2⟩
      · exact Or.inr ⟨⟨h.1, lt_of_not_ge hleω⟩, h.2⟩
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · have hAmb := measurableSet_ambientSpace_inter_le hσ hτ
    have hAinter : MeasurableSet[hτ.ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := hAmb.2.2 A hA
    exact hAinter.2 t
  · have hnull : P {ω | τ ω < σ ω} = 0 := by
      rw [ae_iff] at hle
      convert hle using 2
      ext ω
      simp only [Set.mem_ofPred_eq, not_le]
    refine h𝓕.measurableSet_of_null t _ (measure_mono_null ?_ hnull)
    intro ω hω
    exact hω.1.2

/-- The stopped value with top of a time which is finite everywhere. -/
private lemma node_stoppedValueWithTop_of_lt_top {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {s : Ω → WithTop ℝ≥0} {ω : Ω} (h : s ω < ⊤) :
    stoppedValueWithTop X ξ s ω = X ((s ω).untopD 0) ω := by
  cases hs : s ω with
  | top => rw [hs] at h; exact absurd h (lt_irrefl _)
  | coe t => simp only [stoppedValueWithTop, hs, WithTop.map_coe, WithTop.untopD_coe]

/-- A predictable, right-continuous, uniformly integrable martingale with càdlàg paths is almost
surely continuous. -/
private theorem node_continuous_of_ui_predictable_martingale [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {X : ℝ≥0 → Ω → ℝ} (hXmart : Martingale X 𝓕 P) (hXUI : UniformIntegrable X 1 P)
    (hXpred : IsStronglyPredictable 𝓕 X) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  classical
  have hrc_all : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω => (hcad ω).isRightContinuous
  obtain ⟨ξ, hξint, hsample_eq⟩ :=
    node_exists_optional_sampling_eq hXmart hXUI (Filter.Eventually.of_forall hrc_all)
  -- dummy optional time `0`
  have hzero_st : IsStoppingTime 𝓕 (fun _ : Ω => (0 : WithTop ℝ≥0)) := by
    intro t
    have hset : {ω : Ω | (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ t)
    rw [hset]
    exact MeasurableSet.univ
  -- the first jump larger than `ε`
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |pathJump (fun s ↦ X s ω) t| ≤ ε := by
    intro ε hε
    let L : ℝ≥0 × Ω → ℝ := Function.uncurry fun t ω => Function.leftLim (fun s ↦ X s ω) t
    have hLmeas : Measurable[𝓕.predictable] L :=
      node_measurable_leftLim_of_predictable hXpred hcad
    have hXmeas : Measurable[𝓕.predictable] (Function.uncurry X) := hXpred.measurable
    let Jfun : ℝ≥0 × Ω → ℝ := fun p => Function.uncurry X p - L p
    have hJmeas : Measurable[𝓕.predictable] Jfun := hXmeas.sub hLmeas
    have hJabs : Measurable[𝓕.predictable] fun p => |Jfun p| :=
      continuous_abs.measurable.comp hJmeas
    let A : Set (ℝ≥0 × Ω) := {p | 0 < p.1 ∧ ε < |Jfun p|}
    have hAmeas : MeasurableSet[𝓕.predictable] A := by
      have hpos : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | 0 < p.1} := by
        have h := measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := 0) (s := Set.univ)
          MeasurableSet.univ
        have hEq : Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω) = {p : ℝ≥0 × Ω | 0 < p.1} := by
          ext p; simp
        rwa [hEq] at h
      have hopen : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | ε < |Jfun p|} := by
        have hh : MeasurableSet[𝓕.predictable] ((fun p : ℝ≥0 × Ω => |Jfun p|) ⁻¹' Set.Ioi ε) :=
          hJabs measurableSet_Ioi
        simpa [Set.preimage, Set.mem_Ioi] using hh
      exact hpos.inter hopen
    have hprog : IsProgressive 𝓕 (fun t ω => A.indicator (fun _ => (1 : ℝ)) (t, ω)) := by
      refine isProgressive_of_measurable_predictable (𝓕 := 𝓕) ?_
      have hsm : StronglyMeasurable[𝓕.predictable]
          (fun p : ℝ≥0 × Ω => A.indicator (fun _ => (1 : ℝ)) p) :=
        (stronglyMeasurable_const : StronglyMeasurable[𝓕.predictable]
          (fun _ : ℝ≥0 × Ω => (1 : ℝ))).indicator hAmeas
      exact hsm.measurable
    let τ : Ω → WithTop ℝ≥0 := debut A
    have hτ : IsStoppingTime 𝓕 τ := Kallenberg.isStoppingTime_debut h𝓕 hprog
    have hτ_fin_mem : ∀ ω, τ ω < ⊤ →
        0 < (τ ω).untopD 0 ∧ ε < |pathJump (fun s ↦ X s ω) ((τ ω).untopD 0)| := by
      intro ω hfin
      have hτeq : τ ω = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | 0 < t ∧ ε < |pathJump (fun s ↦ X s ω) t|}) := by
        change debut A ω = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | 0 < t ∧ ε < |pathJump (fun s ↦ X s ω) t|})
        rfl
      exact node_debut_jump_mem (hcad ω) hε hτeq hfin
    -- the predictable set `(τ, ∞)`
    have hIoi : IsStronglyPredictable 𝓕
        (fun t ω => if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
      node_isStronglyPredictable_Ioi_time hτ
    let Tlt : Set (ℝ≥0 × Ω) := {p | τ p.2 < (p.1 : WithTop ℝ≥0)}
    have hTlt : MeasurableSet[𝓕.predictable] Tlt := by
      have hpre : (Function.uncurry fun (t : ℝ≥0) (ω : Ω) =>
          if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) ⁻¹' {1} = Tlt := by
        ext p
        rcases p with ⟨t, ω⟩
        simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Tlt]
        by_cases h : τ ω < (t : WithTop ℝ≥0)
        · rw [ite_eq_left h]
          exact ⟨fun _ => h, fun _ => rfl⟩
        · rw [ite_eq_right h]
          exact ⟨fun h01 => absurd h01 (by norm_num), fun hc => absurd hc h⟩
      have hmeas := hIoi.measurable (measurableSet_singleton (1 : ℝ))
      rwa [hpre] at hmeas
    -- the support of `timeProcess τ`
    let U : Set (ℝ≥0 × Ω) := {p | τ p.2 ≤ (p.1 : WithTop ℝ≥0)}
    have hU : MeasurableSet[𝓕.predictable] U := by
      have hEq : U = (A ∩ Tltᶜ) ∪ Tlt := by
        ext p
        rcases p with ⟨t, ω⟩
        simp only [U, A, Tlt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_union]
        by_cases hfin : τ ω < ⊤
        · set m : ℝ≥0 := (τ ω).untopD 0 with hm
          have hτm : τ ω = (m : WithTop ℝ≥0) := by
            cases h : τ ω with
            | top => rw [h] at hfin; exact absurd hfin (lt_irrefl _)
            | coe r => rw [hm, h, WithTop.untopD_coe]
          have hmem_m := hτ_fin_mem ω hfin
          rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
          · -- τ < t
            constructor
            · intro _; exact Or.inr hlt
            · intro _; exact le_of_lt hlt
          · -- τ = t
            have hmt : m = t := by
              have hcoe : (m : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := hτm.symm.trans heq
              exact WithTop.coe_eq_coe.1 hcoe
            have hA_mem : (t, ω) ∈ A := by
              refine ⟨?_, ?_⟩
              · rw [← hmt]; exact hmem_m.1
              · have hpx : Jfun (t, ω) = pathJump (fun s => X s ω) m := by
                  rw [← hmt]
                  rfl
                rw [hpx]
                exact hmem_m.2
            have hnotTlt : ¬ τ ω < (t : WithTop ℝ≥0) := by
              rw [heq]; exact lt_irrefl _
            constructor
            · intro _; exact Or.inl ⟨hA_mem, hnotTlt⟩
            · intro _; exact le_of_eq heq
          · -- t < τ
            have hnotA : (t, ω) ∉ A := by
              rintro ⟨h0, hjt⟩
              have hmemA : (t, ω) ∈ A := ⟨h0, hjt⟩
              have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
                change debut A ω ≤ (t : WithTop ℝ≥0)
                exact sInf_le (Set.mem_image_of_mem _ hmemA)
              exact not_le_of_gt hgt hle
            have hnotTlt : ¬ τ ω < (t : WithTop ℝ≥0) := not_lt.mpr hgt.le
            constructor
            · intro hle; exact absurd hle (not_le_of_gt hgt)
            · rintro (⟨hA, _⟩ | hT)
              · exact absurd hA hnotA
              · exact absurd hT hnotTlt
        · have hτtop : τ ω = ⊤ := by
            cases h : τ ω with
            | top => rfl
            | coe r => exact absurd (WithTop.coe_lt_top r) (by rwa [h] at hfin)
          have hnotTlt : ¬ τ ω < (t : WithTop ℝ≥0) := by
            rw [hτtop]; exact not_lt_of_ge le_top
          have hnotU : ¬ τ ω ≤ (t : WithTop ℝ≥0) := by
            rw [hτtop]; exact not_le_of_gt (WithTop.coe_lt_top t)
          have hnotA : (t, ω) ∉ A := by
            rintro ⟨h0, hjt⟩
            have hmemA : (t, ω) ∈ A := ⟨h0, hjt⟩
            have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
              change debut A ω ≤ (t : WithTop ℝ≥0)
              exact sInf_le (Set.mem_image_of_mem _ hmemA)
            rw [hτtop] at hle
            exact not_le_of_gt (WithTop.coe_lt_top t) hle
          constructor
          · intro h; exact absurd h hnotU
          · rintro (⟨hA, _⟩ | hT)
            · exact absurd hA hnotA
            · exact absurd hT hnotTlt
      rw [hEq]
      exact (hAmeas.inter hTlt.compl).union hTlt
    have htime : IsStronglyPredictable 𝓕 (timeProcess τ) := by
      have hind : StronglyMeasurable[𝓕.predictable]
          (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
        have h := (stronglyMeasurable_const : StronglyMeasurable[𝓕.predictable]
          (fun _ : ℝ≥0 × Ω => (1 : ℝ))).indicator hU
        convert h using 1
        ext p
        rcases p with ⟨t, ω⟩
        by_cases hp : τ ω ≤ (t : WithTop ℝ≥0)
        · have hmem : (t, ω) ∈ U := hp
          rw [Set.indicator_of_mem hmem, ite_eq_left hp]
        · have hnotmem : (t, ω) ∉ U := hp
          rw [Set.indicator_of_notMem hnotmem, ite_eq_right hp]
      have hfun : Function.uncurry (timeProcess τ) =
          (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
        ext p
        rcases p with ⟨t, ω⟩
        by_cases hp : τ ω ≤ (t : WithTop ℝ≥0)
        · change ({ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ))) ω =
            (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)
          rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} from hp),
            ite_eq_left hp]
        · change ({ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ))) ω =
            (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)
          rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} from hp),
            ite_eq_right hp]
      change StronglyMeasurable[𝓕.predictable] (Function.uncurry (timeProcess τ))
      rw [hfun]
      exact hind
    have hpredτ : IsPredictableTime 𝓕 P τ := ((h1014 τ hτ).out 2 1).mp htime
    obtain ⟨σ, hσann⟩ := hpredτ
    -- the filtration generated by the announcers
    let G : Filtration ℕ m :=
      { seq := fun n => (hσann.isStoppingTime n).ambientSpace
        mono' := fun n k hnk =>
          node_ambientSpace_mono_of_ae_le h𝓕 (hσann.isStoppingTime n) (hσann.isStoppingTime k)
            (by filter_upwards [hσann.mono] with ω hmono; exact hmono hnk)
        le' := fun n _ hA => hA.1 }
    have hGsup : ⨆ n, G n = 𝓕.strictPast τ :=
      iSup_ambientSpace_eq_strictPast h𝓕 hσann
    -- `Y = X_τ` with value `ξ` at infinity
    have hYint' : Integrable (stoppedValueWithTop X ξ τ) P := by
      have h := (hsample_eq (fun _ => (0 : WithTop ℝ≥0)) τ hzero_st hτ).1
      exact h
    have hRHS_lim : ∀ᵐ ω ∂P, Tendsto
        (fun n => (P[stoppedValueWithTop X ξ τ | (hσann.isStoppingTime n).ambientSpace]) ω)
        atTop (𝓝 ((P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω)) := by
      have h := (Kallenberg.tendsto_condExp_atTop G hYint').1
      filter_upwards [h] with ω hω
      simpa [G, hGsup] using hω
    -- announcers are eventually below `τ`
    have hσle_all : ∀ᵐ ω ∂P, ∀ n, σ n ω ≤ τ ω := by
      filter_upwards [hσann.mono, hσann.tendsto] with ω hmono htend
      intro n
      exact ge_of_tendsto htend (Filter.eventually_ge_atTop n |>.mono fun k hk => hmono hk)
    have hsample_all : ∀ᵐ ω ∂P, ∀ n,
        stoppedValueWithTop X ξ (σ n) ω =
          (P[stoppedValueWithTop X ξ τ | (hσann.isStoppingTime n).ambientSpace]) ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [hsample_eq (σ n) τ (hσann.isStoppingTime n) hτ |>.2, hσle_all] with ω h1 h2
      have hmin : min (σ n ω) (τ ω) = σ n ω := min_eq_left (h2 n)
      have h2' : stoppedValueWithTop X ξ (fun ω => min (σ n ω) (τ ω)) ω =
          stoppedValueWithTop X ξ (σ n) ω := by
        simp only [stoppedValueWithTop, hmin]
      rw [← h2', h1]
    -- conditional expectation of `X_τ` on `{τ < ∞}`
    let Ac : Set Ω := {ω | τ ω < ⊤}
    have hAstrict : MeasurableSet[𝓕.strictPast τ] Ac := by
      have hconst : Measurable[𝓕.predictable]
          (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) := measurable_const
      have h := measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕) hconst hτ (0 : ℝ)
      have hpre := h (measurableSet_singleton (1 : ℝ))
      convert hpre using 1
      ext ω
      by_cases hω : ω ∈ Ac
      · have hfin : τ ω < ⊤ := hω
        have hval : stoppedValueWithTop (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
            (fun _ => (0 : ℝ)) τ ω = 1 := by
          rw [node_stoppedValueWithTop_of_lt_top (X := fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
            (ξ := fun _ => (0 : ℝ)) hfin]
        simp [hω, hval]
      · have hnotfin : ¬ τ ω < ⊤ := hω
        have htop : τ ω = ⊤ := by
          cases hτv : τ ω with
          | top => rfl
          | coe t => exact absurd (WithTop.coe_lt_top t) (by rwa [hτv] at hnotfin)
        have hval : stoppedValueWithTop (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
            (fun _ => (0 : ℝ)) τ ω = 0 := by
          simp [stoppedValueWithTop, htop]
        simp [hω, hval]
    have hstrict_le : 𝓕.strictPast τ ≤ m := node_strictPast_le hτ
    let g : Ω → ℝ := stoppedValueWithTop X (fun _ => 0) τ
    have hgm : Measurable[𝓕.strictPast τ] g :=
      measurable_strictPast_stoppedValueWithTop hXpred.measurable hτ 0
    have hYg : Ac.indicator (stoppedValueWithTop X ξ τ) = Ac.indicator g := by
      funext ω
      by_cases hω : ω ∈ Ac
      · simp only [Set.indicator_of_mem hω]
        have hfin : τ ω < ⊤ := hω
        have h1 := node_stoppedValueWithTop_of_lt_top (X := X) (ξ := ξ) (s := τ) (ω := ω) hfin
        have h2 := node_stoppedValueWithTop_of_lt_top (X := X) (ξ := fun _ => (0:ℝ)) (s := τ) (ω := ω) hfin
        simp only [g, h1, h2]
      · simp only [Set.indicator_of_notMem hω]
    have hGint : Integrable (Ac.indicator g) P := by
      rw [← hYg]
      exact hYint'.indicator (hstrict_le Ac hAstrict)
    have hGsm : StronglyMeasurable[𝓕.strictPast τ] (Ac.indicator g) :=
      hgm.stronglyMeasurable.indicator hAstrict
    have hcondG : P[Ac.indicator g | 𝓕.strictPast τ] = Ac.indicator g :=
      condExp_of_stronglyMeasurable hstrict_le hGsm hGint
    have hcondG_ae : P[Ac.indicator g | 𝓕.strictPast τ] =ᵐ[P] Ac.indicator g := by
      rw [hcondG]
    have hAc_eq : ∀ᵐ ω ∂P, ω ∈ Ac →
        (P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω = g ω := by
      have hind := condExp_indicator (μ := P) (m := 𝓕.strictPast τ)
        (s := Ac) hYint' hAstrict
      have hcong : P[Ac.indicator (stoppedValueWithTop X ξ τ) | 𝓕.strictPast τ] =ᵐ[P]
          P[Ac.indicator g | 𝓕.strictPast τ] :=
        condExp_congr_ae (m := 𝓕.strictPast τ) (μ := P)
          (Filter.Eventually.of_forall fun ω => by rw [hYg])
      filter_upwards [hind, hcong, hcondG_ae] with ω h1 h2 h3 hAc
      have h1' : (P[Ac.indicator (stoppedValueWithTop X ξ τ) | 𝓕.strictPast τ]) ω =
          (P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω := by
        rw [h1]
        simp [Set.indicator_of_mem hAc]
      have h3' : (P[Ac.indicator g | 𝓕.strictPast τ]) ω = g ω := by
        rw [h3]
        simp [Set.indicator_of_mem hAc]
      rw [← h1', h2, h3']
    have hcondY : ∀ᵐ ω ∂P, τ ω < ⊤ →
        (P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω =
          X ((τ ω).untopD 0) ω := by
      filter_upwards [hAc_eq] with ω hω hfin
      rw [hω hfin]
      exact node_stoppedValueWithTop_of_lt_top (X := X) (ξ := fun _ => (0:ℝ)) hfin
    -- assemble the full-measure set of good sample points
    have hgood : ∀ᵐ ω ∂P,
        Monotone (fun n => σ n ω) ∧ Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω)) ∧
        (∀ n, 0 < τ ω → σ n ω < τ ω) ∧ (∀ n, σ n ω ≤ τ ω) ∧
        (∀ n, stoppedValueWithTop X ξ (σ n) ω =
          (P[stoppedValueWithTop X ξ τ | (hσann.isStoppingTime n).ambientSpace]) ω) ∧
        Tendsto (fun n => (P[stoppedValueWithTop X ξ τ |
            (hσann.isStoppingTime n).ambientSpace]) ω) atTop
          (𝓝 ((P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω)) ∧
        (τ ω < ⊤ → (P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω =
          X ((τ ω).untopD 0) ω) := by
      filter_upwards [hσann.mono, hσann.tendsto, hσann.lt, hσle_all, hsample_all, hRHS_lim,
        hcondY] with ω h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h2, fun n hpos => h3 hpos n, h4, h5, h6, h7⟩
    have htop_ae : ∀ᵐ ω ∂P, τ ω = ⊤ := by
      filter_upwards [hgood] with ω hgoodω
      by_contra hne
      obtain ⟨hmono, htend, hlt, hσle, hsample, hRHS, hcond⟩ := hgoodω
      have hfin : τ ω < ⊤ := lt_top_iff_ne_top.2 hne
      set m : ℝ≥0 := (τ ω).untopD 0 with hm
      have hτm : τ ω = (m : WithTop ℝ≥0) := by
        cases h : τ ω with
        | top => exact absurd h hne
        | coe r => rw [hm, h, WithTop.untopD_coe]
      have hmem_m := hτ_fin_mem ω hfin
      have hposτ : (0 : WithTop ℝ≥0) < τ ω := by
        rw [hτm]; exact WithTop.coe_lt_coe.2 hmem_m.1
      have hσn_lt : ∀ n, σ n ω < (m : WithTop ℝ≥0) := fun n => by
        rw [← hτm]; exact hlt n hposτ
      have hσn_lt_top : ∀ n, σ n ω < ⊤ := fun n =>
        lt_trans (hσn_lt n) (WithTop.coe_lt_top m)
      have hσ_untop_tend : Tendsto (fun n => (σ n ω).untopD 0) atTop (𝓝 m) := by
        have hne_top : τ ω ≠ ⊤ := ne_of_lt hfin
        have h := (WithTop.tendsto_untopD (d := (0 : ℝ≥0)) hne_top).comp htend
        simpa [hm, Function.comp_def] using h
      have hrn_lt : ∀ n, (σ n ω).untopD 0 < m := by
        intro n
        have hltn := hσn_lt n
        cases hσv : σ n ω with
        | top =>
          rw [hσv] at hltn
          exact absurd hltn (not_lt_of_ge le_top)
        | coe r =>
          have hrm : r < m := WithTop.coe_lt_coe.1 (by simpa [hσv] using hltn)
          rw [WithTop.untopD_coe]
          exact hrm
      have hσ_untop_within : Tendsto (fun n => (σ n ω).untopD 0) atTop (𝓝[<] m) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ_untop_tend, Filter.Eventually.of_forall hrn_lt⟩
      have hXleft : Tendsto (fun n => X ((σ n ω).untopD 0) ω) atTop
          (𝓝 (Function.leftLim (fun s => X s ω) m)) :=
        ((hcad ω).tendsto_nhdsLT_leftLim m).comp hσ_untop_within
      have hLHS_eq : ∀ n, stoppedValueWithTop X ξ (σ n) ω = X ((σ n ω).untopD 0) ω :=
        fun n => node_stoppedValueWithTop_of_lt_top (hσn_lt_top n)
      have hLHS : Tendsto (fun n => stoppedValueWithTop X ξ (σ n) ω) atTop
          (𝓝 (Function.leftLim (fun s => X s ω) m)) :=
        hXleft.congr' (Filter.Eventually.of_forall fun n => (hLHS_eq n).symm)
      have hEn_L : Tendsto (fun n => (P[stoppedValueWithTop X ξ τ |
            (hσann.isStoppingTime n).ambientSpace]) ω) atTop
          (𝓝 (Function.leftLim (fun s => X s ω) m)) :=
        hLHS.congr' (Filter.Eventually.of_forall fun n => hsample n)
      have hleft_eq : Function.leftLim (fun s => X s ω) m =
          (P[stoppedValueWithTop X ξ τ | 𝓕.strictPast τ]) ω :=
        tendsto_nhds_unique hEn_L hRHS
      have hleft_eq' : Function.leftLim (fun s => X s ω) m = X m ω := by
        rw [hleft_eq]
        exact hcond hfin
      have hzero : |pathJump (fun s => X s ω) m| = 0 := by
        have hpath : pathJump (fun s => X s ω) m =
            X m ω - Function.leftLim (fun s => X s ω) m := rfl
        rw [hpath, hleft_eq', sub_self, abs_zero]
      rw [hzero] at hmem_m
      linarith [hmem_m.2, hε]
    filter_upwards [htop_ae] with ω hτtop
    intro t
    have hnotA : ¬ (0 < t ∧ ε < |Jfun (t, ω)|) := by
      rintro ⟨h0, hj⟩
      have hmemA : (t, ω) ∈ A := ⟨h0, hj⟩
      have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
        change debut A ω ≤ (t : WithTop ℝ≥0)
        exact sInf_le (Set.mem_image_of_mem _ hmemA)
      rw [hτtop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top t) hle
    by_cases ht0 : t = 0
    · subst t
      rw [node_pathJump_zero]
      simpa using hε.le
    · have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
      have hnot : ¬ ε < |pathJump (fun s => X s ω) t| := by
        intro hlt
        exact hnotA ⟨hpos, by simpa [Jfun, L, pathJump] using hlt⟩
      exact le_of_not_gt hnot
  -- conclude: all jumps vanish, hence the càdlàg path is continuous
  have hjump_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s ↦ X s ω) t = 0 := by
    have hcount : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        |pathJump (fun s ↦ X s ω) t| ≤ 1 / ((k : ℝ) + 1) :=
      fun k => key (1 / ((k : ℝ) + 1)) (by positivity)
    have hall := ae_all_iff.2 hcount
    filter_upwards [hall] with ω hω t
    have habs : |pathJump (fun s ↦ X s ω) t| ≤ 0 := by
      by_contra hcons
      have hpos : 0 < |pathJump (fun s ↦ X s ω) t| := lt_of_not_ge hcons
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hpos
      have hbound := hω n t
      linarith
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  filter_upwards [hjump_zero] with ω hj
  exact node_continuous_of_isCadlag_of_pathJump_eq_zero (hcad ω) hj

/-- A constant random time is optional. -/
private lemma node_isStoppingTime_const (t : ℝ≥0) :
    IsStoppingTime 𝓕 (fun _ : Ω => (t : WithTop ℝ≥0)) := by
  intro s
  by_cases h : t ≤ s
  · have hset : {ω : Ω | (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact WithTop.coe_le_coe.2 h
    rw [hset]
    exact MeasurableSet.univ
  · have hset : {ω : Ω | (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h (WithTop.coe_le_coe.1 h')
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 s)

omit [IsProbabilityMeasure P] in
/-- On a complete filtration, a function measurable for the ambient σ-field and almost surely equal
to a strongly measurable function is strongly measurable. -/
private lemma node_stronglyMeasurable_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0}
    {Y Z : Ω → ℝ} (hY : StronglyMeasurable[𝓕 t] Y)
    (hEq : Z =ᵐ[P] Y) : StronglyMeasurable[𝓕 t] Z := by
  have hZm : Measurable[𝓕 t] Z := by
    intro B hB
    set N : Set Ω := {ω | Z ω ≠ Y ω} with hNdef
    have hNnull : P N = 0 := by
      have hEq' : ∀ᵐ ω ∂P, Z ω = Y ω := hEq
      rw [ae_iff] at hEq'
      simpa [N, ne_eq] using hEq'
    have hNmeas : MeasurableSet[𝓕 t] N := h𝓕.measurableSet_of_null t N hNnull
    have hYpre : MeasurableSet[𝓕 t] (Y ⁻¹' B) := hY.measurable hB
    have hset : Z ⁻¹' B = (Y ⁻¹' B ∩ Nᶜ) ∪ (Z ⁻¹' B ∩ N) := by
      ext ω
      by_cases hNω : ω ∈ N
      · simp [hNω]
      · have hZY : Z ω = Y ω := by simpa [N] using hNω
        simp [hNω, hZY]
    rw [hset]
    refine MeasurableSet.union (hYpre.inter hNmeas.compl) ?_
    exact h𝓕.measurableSet_of_null t _
      (measure_mono_null (Set.inter_subset_right) hNnull)
  exact hZm.stronglyMeasurable

omit [IsProbabilityMeasure P] in
/-- Stopping a right-continuous path at a deterministic random time keeps it right-continuous. -/
private lemma node_isRightContinuous_stoppedProcess_path {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x)
    (ρ : WithTop ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) ρ).untopA := by
  intro a
  by_cases h : (a : WithTop ℝ≥0) < ρ
  · have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < ρ} :=
      isOpen_Iio.preimage WithTop.continuous_coe
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] a, (t : WithTop ℝ≥0) < ρ := by
      have hmem : {t : ℝ≥0 | (t : WithTop ℝ≥0) < ρ} ∈ 𝓝 a := hopen.mem_nhds h
      exact Filter.eventually_iff.mpr (nhdsWithin_le_nhds hmem)
    have hg_eq : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) ρ).untopA) =ᶠ[𝓝[>] a]
        fun t : ℝ≥0 => x t := by
      filter_upwards [hev] with t ht
      rw [min_eq_left ht.le]
      rfl
    have hga : x (min (a : WithTop ℝ≥0) ρ).untopA = x a := by
      rw [min_eq_left h.le]
      rfl
    change Tendsto (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) ρ).untopA) (𝓝[>] a)
      (𝓝 (x (min (a : WithTop ℝ≥0) ρ).untopA))
    rw [hga]
    have hxca : Tendsto (fun t : ℝ≥0 => x t) (𝓝[>] a) (𝓝 (x a)) := hx a
    exact hxca.congr' hg_eq.symm
  · have hle : ρ ≤ (a : WithTop ℝ≥0) := le_of_not_gt h
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] a, min (t : WithTop ℝ≥0) ρ = ρ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hta : (a : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 ht
      exact min_eq_right (le_trans hle hta.le)
    have hg_eq : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) ρ).untopA) =ᶠ[𝓝[>] a]
        fun _ : ℝ≥0 => x ρ.untopA := by
      filter_upwards [hev] with t ht
      rw [ht]
    have hga : x (min (a : WithTop ℝ≥0) ρ).untopA = x ρ.untopA := by
      rw [min_eq_right hle]
    change Tendsto (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) ρ).untopA) (𝓝[>] a)
      (𝓝 (x (min (a : WithTop ℝ≥0) ρ).untopA))
    rw [hga]
    exact tendsto_const_nhds.congr' hg_eq.symm

omit [IsProbabilityMeasure P] in
/-- A time-independent strongly adapted process is predictable. -/
private lemma node_isStronglyPredictable_const {f : Ω → ℝ} (hf : StronglyMeasurable[𝓕 0] f) :
    IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (ω : Ω) => f ω) := by
  refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    exact hf.mono (𝓕.mono zero_le)
  · intro ω
    exact IsLeftContinuous.const

omit [IsProbabilityMeasure P] in
/-- Stopping a stopped process at a constant finite time. -/
private lemma node_stoppedProcess_sub_const_stoppedProcess (M : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0)
    (c : ℝ≥0) :
    stoppedProcess (fun t ω => stoppedProcess M ρ t ω - M 0 ω) (fun _ => (c : WithTop ℝ≥0)) =
      fun t ω => stoppedProcess M (fun ω => min (ρ ω) ((c : ℝ≥0) : WithTop ℝ≥0)) t ω - M 0 ω := by
  funext t ω
  simp only [stoppedProcess]
  congr 1
  have hxne : min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left (t : WithTop ℝ≥0) (c : WithTop ℝ≥0))
      (WithTop.coe_lt_top t))
  have hxcoe : (((min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA : ℝ≥0) : WithTop ℝ≥0) =
      min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) := by
    rw [WithTop.untopA_eq_untop hxne, WithTop.coe_untop _ hxne]
  rw [hxcoe, min_assoc, min_comm (c : WithTop ℝ≥0) (ρ ω)]

/-- [kallenberg2021], Proposition 10.16, direct implication with a local martingale whose paths
are almost surely right-continuous, assuming Theorem 10.14. -/
private theorem node_ae_continuous_of_isStronglyPredictable_of_times
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hpred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  classical
  obtain ⟨τloc, hloc, hMmart⟩ := hM.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τloc n ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hρ_st : ∀ n, IsStoppingTime 𝓕 (ρ n) := fun n =>
    (hloc.isStoppingTime n).min (node_isStoppingTime_const (n : ℝ≥0))
  have hρ_fin : ∀ n ω, ρ n ω < ⊤ := fun n ω =>
    lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
  have hρ_mono : ∀ᵐ ω ∂P, Monotone fun n => ρ n ω := by
    filter_upwards [hloc.mono] with ω hmono n k hnk
    exact min_le_min (hmono hnk) (WithTop.coe_le_coe.2 (by exact_mod_cast hnk))
  have hρ_tend : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [hloc.tendsto_top] with ω hτtop
    rw [WithTop.tendsto_nhds_top_iff]
    intro u
    have hu := (WithTop.tendsto_nhds_top_iff (fun n => τloc n ω)).1 hτtop u
    filter_upwards [hu, eventually_ge_atTop (Nat.ceil u + 1)] with n hn hnu
    have hlt_nat : Nat.ceil u < n := Nat.lt_of_succ_le hnu
    have hlt : u < (n : ℝ≥0) := by
      have hu_le : u ≤ (Nat.ceil u : ℝ≥0) := Nat.le_ceil u
      exact lt_of_le_of_lt hu_le (by exact_mod_cast hlt_nat)
    exact lt_min hn (WithTop.coe_lt_coe.2 hlt)
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => stoppedProcess M (ρ n) t ω - M 0 ω
  have hYcont : ∀ n : ℕ, ∀ᵐ ω ∂P, Continuous fun t ↦ Y n t ω := by
    intro n
    have hYmart : Martingale (Y n) 𝓕 P := by
      have hbase := hMmart n
      have hconst_st : IsStoppingTime 𝓕 (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) :=
        node_isStoppingTime_const (n : ℝ≥0)
      have hcount : (Set.range (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))).Countable :=
        Set.Countable.mono (fun x hx => by rcases hx with ⟨ω, rfl⟩; rfl)
          (Set.countable_singleton _)
      have hstopped := Kallenberg.martingale_stoppedProcess hbase hconst_st hcount
      have hfun : stoppedProcess (fun t ω => stoppedProcess M (τloc n) t ω - M 0 ω)
          (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) =
          fun t ω => stoppedProcess M (fun ω => min (τloc n ω) ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
            M 0 ω :=
        node_stoppedProcess_sub_const_stoppedProcess M (τloc n) (n : ℝ≥0)
      rw [hfun] at hstopped
      exact hstopped
    have hYpred : IsStronglyPredictable 𝓕 (Y n) := by
      have h1 : IsStronglyPredictable 𝓕 (stoppedProcess M (ρ n)) :=
        node_isStronglyPredictable_stoppedProcess hpred (hρ_st n)
      have h2 : IsStronglyPredictable 𝓕 (fun (_ : ℝ≥0) (ω : Ω) => M 0 ω) :=
        node_isStronglyPredictable_const (hM.stronglyAdapted 0)
      have hsub : IsStronglyPredictable 𝓕
          (fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω) := by
        have h := h1.add h2.neg
        show StronglyMeasurable[𝓕.predictable]
          (Function.uncurry fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω)
        convert h using 1
        funext p
        rcases p with ⟨t, ω⟩
        simp [sub_eq_add_neg]
      exact hsub
    have hYrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y n t ω := by
      filter_upwards [hrc] with ω hω
      have h1 : IsRightContinuous fun t : ℝ≥0 => stoppedProcess M (ρ n) t ω :=
        node_isRightContinuous_stoppedProcess_path hω (ρ n ω)
      have h2 : IsRightContinuous fun t : ℝ≥0 => stoppedProcess M (ρ n) t ω - M 0 ω := by
        simpa [Function.comp_def] using
          h1.continuous_comp (continuous_id.sub continuous_const)
      exact h2
    have hmean_rc : IsRightContinuous fun t : ℝ≥0 => ∫ ω, Y n t ω ∂P := by
      have hconst : ∀ t : ℝ≥0, ∫ ω, Y n t ω ∂P = ∫ ω, Y n 0 ω ∂P := by
        intro t
        have h := hYmart.setIntegral_eq (show (0 : ℝ≥0) ≤ t from by exact zero_le) MeasurableSet.univ
        simpa using h.symm
      have hfun : (fun t : ℝ≥0 => ∫ ω, Y n t ω ∂P) = fun _ => ∫ ω, Y n 0 ω ∂P :=
        funext hconst
      rw [hfun]
      exact IsRightContinuous.const
    have hYsub : Submartingale (Y n) 𝓕 P := hYmart.submartingale
    have hT := Kallenberg.submartingale_exists_isCadlag_version_tfae hYsub
    obtain ⟨Z, _hZmeas, hZcad, hZver, _⟩ := (hT.out 3 1).mp hmean_rc
    have hYZ : Indistinguishable P (Y n) Z :=
      node_indistinguishable_of_isVersion hZver hYrc
        (Filter.Eventually.of_forall fun ω => (hZcad ω).isRightContinuous)
    have hZpred : IsStronglyPredictable 𝓕 Z :=
      isStronglyPredictable_of_indistinguishable h𝓕 hYpred hYZ.symm
        (fun ω => (hZcad ω).isRightContinuous)
    have hZstrong : StronglyAdapted 𝓕 Z := fun t =>
      node_stronglyMeasurable_of_ae_eq h𝓕 (hYmart.stronglyAdapted t) (hZver t).symm
    have hZmart : Martingale Z 𝓕 P := hYmart.congr hZstrong hZver
    have hY_cond : ∀ t : ℝ≥0, Y n t =ᵐ[P] P[Y n (n : ℝ≥0) | 𝓕 t] := by
      intro t
      by_cases htn : t ≤ (n : ℝ≥0)
      · exact (hYmart.2 t (n : ℝ≥0) htn).symm
      · have hnt : (n : ℝ≥0) ≤ t := le_of_not_ge htn
        have hsm : StronglyMeasurable[𝓕 t] (Y n (n : ℝ≥0)) :=
          (hYmart.stronglyAdapted (n : ℝ≥0)).mono (𝓕.mono hnt)
        have hint : Integrable (Y n (n : ℝ≥0)) P := hYmart.integrable (n : ℝ≥0)
        have hce : P[Y n (n : ℝ≥0) | 𝓕 t] = Y n (n : ℝ≥0) :=
          condExp_of_stronglyMeasurable (𝓕.le t) hsm hint
        have hconst : Y n t = Y n (n : ℝ≥0) := by
          funext ω
          have hρle : ρ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := min_le_right _ _
          have hmin1 : min (t : WithTop ℝ≥0) (ρ n ω) = ρ n ω :=
            min_eq_right (le_trans hρle (WithTop.coe_le_coe.2 hnt))
          have hmin2 : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ n ω) = ρ n ω :=
            min_eq_right hρle
          simp only [Y, stoppedProcess, hmin1, hmin2]
        have hEqfun : Y n t = P[Y n (n : ℝ≥0) | 𝓕 t] := hconst.trans hce.symm
        exact Filter.Eventually.of_forall fun ω => congrFun hEqfun ω
    have hUIY : UniformIntegrable (Y n) 1 P := by
      have hTF := Kallenberg.martingale_uniformIntegrable_tfae hYmart
      have hex : ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, Y n t =ᵐ[P] P[ξ | 𝓕 t] :=
        ⟨Y n (n : ℝ≥0), hYmart.integrable (n : ℝ≥0), hY_cond⟩
      exact (hTF.1.out 2 1).mp hex
    have hUIZ : UniformIntegrable Z 1 P := hUIY.ae_eq hZver
    have hZcont := node_continuous_of_ui_predictable_martingale h𝓕 h1014 hZmart hUIZ hZpred hZcad
    filter_upwards [hZcont, hYZ] with ω hc hω
    have hfun : (fun t : ℝ≥0 => Y n t ω) = fun t => Z t ω := funext hω
    rw [hfun]
    exact hc
  have hYcont_all : ∀ᵐ ω ∂P, ∀ n, Continuous fun t ↦ Y n t ω := ae_all_iff.2 hYcont
  have hScont_all : ∀ᵐ ω ∂P, ∀ n, Continuous fun t ↦ stoppedProcess M (ρ n) t ω := by
    filter_upwards [hYcont_all] with ω hω n
    have h := (hω n).add (continuous_const : Continuous fun _ : ℝ≥0 => M 0 ω)
    have hfun : (fun t : ℝ≥0 => stoppedProcess M (ρ n) t ω) =
        fun t => Y n t ω + M 0 ω := by
      funext t
      simp [Y]
    rw [hfun]
    exact h
  have hhorizon : ∀ N : ℕ, ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 => M t ω) (Set.Icc 0 (N : ℝ≥0)) := by
    intro N
    filter_upwards [hScont_all, hρ_tend] with ω hS hρt
    have hev : ∀ᶠ n : ℕ in atTop, (N : ℝ≥0) ≤ ρ n ω := by
      have h := (WithTop.tendsto_nhds_top_iff (fun n : ℕ => ρ n ω)).1 hρt (N : ℝ≥0)
      filter_upwards [h] with n hn
      exact hn.le
    obtain ⟨n, hn⟩ := hev.exists
    have hEqOn : Set.EqOn (fun t : ℝ≥0 => M t ω)
        (fun t : ℝ≥0 => stoppedProcess M (ρ n) t ω) (Set.Icc 0 (N : ℝ≥0)) := by
      intro t ht
      have hmin : min (t : WithTop ℝ≥0) (ρ n ω) = (t : WithTop ℝ≥0) :=
        min_eq_left (le_trans (WithTop.coe_le_coe.2 ht.2) hn)
      simp only [stoppedProcess, hmin]
      rfl
    exact (hS n).continuousOn.congr hEqOn
  have hall := ae_all_iff.2 hhorizon
  filter_upwards [hall] with ω hω
  rw [continuous_iff_continuousAt]
  intro t
  let N : ℕ := Nat.ceil t + 1
  have hNt : t < ((N : ℕ) : ℝ≥0) := by
    have hle : t ≤ (Nat.ceil t : ℝ≥0) := Nat.le_ceil t
    exact lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self (Nat.ceil t))
  have hmem : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ∈ 𝓝 t := by
    by_cases ht0 : t = 0
    · subst t
      have hNpos : (0 : ℝ≥0) < (N : ℝ≥0) := by
        have : (0 : ℕ) < N := Nat.succ_pos _
        exact_mod_cast this
      have hmem0 : Set.Iio (N : ℝ≥0) ∈ 𝓝 (0 : ℝ≥0) := isOpen_Iio.mem_nhds hNt
      exact Filter.mem_of_superset hmem0 fun s hs =>
        ⟨by exact zero_le, hs.le⟩
    · exact Icc_mem_nhds (lt_of_le_of_ne (by exact zero_le) (Ne.symm ht0)) hNt
  exact (hω N).continuousAt hmem

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 10.16, the direct implication, for a local martingale whose
paths are only almost surely right-continuous, assuming Theorem 10.14. -/
theorem ae_continuous_of_isStronglyPredictable_of_times (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hpred : IsStronglyPredictable 𝓕 M) : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω :=
  node_ae_continuous_of_isStronglyPredictable_of_times h𝓕 h1014 hM hrc hpred

/-- [kallenberg2021], Proposition 10.16: a right-continuous local martingale is predictable iff it
is almost surely continuous, assuming Theorem 10.14. -/
theorem isStronglyPredictable_iff_ae_continuous_of_times (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) :
    IsStronglyPredictable 𝓕 M ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  constructor
  · intro hpred
    exact node_ae_continuous_of_isStronglyPredictable_of_times h𝓕 h1014 hM
      (Filter.Eventually.of_forall hrc) hpred
  · intro hcont
    exact node_isStronglyPredictable_of_ae_continuous h𝓕 hM.stronglyAdapted hrc hcont

section Final

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 10.16: a right-continuous local martingale is predictable iff it
is almost surely continuous. -/
theorem isStronglyPredictable_iff_ae_continuous (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) :
    IsStronglyPredictable 𝓕 M ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω :=
  isStronglyPredictable_iff_ae_continuous_of_times h𝓕 (fun _ ↦ isPredictableTime_tfae h𝓕) hM hrc

/-- [kallenberg2021], Proposition 10.16, the direct implication, for paths only almost surely
right-continuous. -/
theorem ae_continuous_of_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hpred : IsStronglyPredictable 𝓕 M) : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω :=
  ae_continuous_of_isStronglyPredictable_of_times h𝓕 (fun _ ↦ isPredictableTime_tfae h𝓕) hM hrc hpred

end Final

end Kallenberg.Internal.Compensator
