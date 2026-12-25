/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CDF

/-! # Auxiliary results ([kallenberg2021], 7.15)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

set_option linter.style.longFile 5100

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {m : ℕ → ℕ}
  {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

/-! ### Basic facts on punctured tests, Lévy measures and null arrays -/

/-- A Lévy measure gives finite mass to the complement of every neighbourhood of `0`. -/
lemma isLevyMeasure_measure_norm_ge_lt_top {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {a : ℝ}
    (ha : 0 < a) : ν {x : ℝ | a ≤ |x|} < ∞ := by
  let c : ℝ≥0∞ := min ((ENNReal.ofReal a) ^ 2) 1
  have hc0 : c ≠ 0 := by
    have ha' : (0 : ℝ≥0∞) < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
    have ha2 : (0 : ℝ≥0∞) < (ENNReal.ofReal a) ^ 2 := by positivity
    exact ne_of_gt (lt_min ha2 zero_lt_one)
  have hmono : ∫⁻ x in {x : ℝ | a ≤ |x|}, c ∂ν ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
    have hmeas : Measurable fun x : ℝ ↦ min (‖x‖ₑ ^ 2) 1 := by fun_prop
    refine (setLIntegral_mono hmeas ?_).trans (setLIntegral_le_lintegral _ _)
    intro x hx
    have hxa : a ≤ |x| := hx
    have h1 : ENNReal.ofReal a ≤ ‖x‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hxa
    have h2 : (ENNReal.ofReal a) ^ 2 ≤ ‖x‖ₑ ^ 2 := by gcongr
    exact min_le_min h2 le_rfl
  have hconst : ∫⁻ x in {x : ℝ | a ≤ |x|}, c ∂ν = c * ν {x : ℝ | a ≤ |x|} :=
    setLIntegral_const _ _
  rw [hconst] at hmono
  have hlt : c * ν {x : ℝ | a ≤ |x|} < ∞ := lt_of_le_of_lt hmono hν.lintegral_lt_top
  by_contra htop
  rw [not_lt] at htop
  have htop' : ν {x : ℝ | a ≤ |x|} = ∞ := top_le_iff.mp htop
  have hinf : c * ν {x : ℝ | a ≤ |x|} = ∞ := by rw [htop', ENNReal.mul_top hc0]
  exact (ne_of_lt hlt) hinf

/-- A punctured test vanishes on a neighbourhood of `0`. -/
lemma IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → f x = 0 := by
  have hzero : ∀ᶠ x in 𝓝 (0 : ℝ), f x = 0 := hf.eventually_eq_zero
  rw [Metric.eventually_nhds_iff] at hzero
  obtain ⟨δ, hδ, h⟩ := hzero
  exact ⟨δ, hδ, fun x hx ↦ h (by simpa [Real.dist_eq] using hx)⟩

/-- A punctured test is bounded. -/
lemma IsPuncturedTest.bounded {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hl
  obtain ⟨hlbot, htop⟩ := hl
  have hbot := (Metric.tendsto_nhds.mp hlbot) 1 zero_lt_one
  have htop' := (Metric.tendsto_nhds.mp htop) 1 zero_lt_one
  rw [Filter.eventually_atBot] at hbot
  rw [Filter.eventually_atTop] at htop'
  obtain ⟨a, ha⟩ := hbot
  obtain ⟨b, hb⟩ := htop'
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have htail : ∀ x : ℝ, R < |x| → |f x| ≤ |l| + 1 := by
    intro x hx
    have hne : x ≠ 0 := by
      intro hx0
      rw [hx0, abs_zero] at hx
      linarith
    have hmem : dist (f x) l < 1 := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hxl : x < a := by
          have h1 : |a| ≤ R := le_max_left _ _
          have h2 : -R ≤ a := by linarith [neg_abs_le a]
          have h3 : x < -R := by rw [abs_of_neg hneg] at hx; linarith
          linarith
        exact ha x hxl.le
      · have hxl : b < x := by
          have h1 : |b| ≤ R := le_max_right _ _
          have h2 : b ≤ R := by linarith [le_abs_self b]
          have h3 : R < x := by rw [abs_of_pos hpos] at hx; linarith
          linarith
        exact hb x hxl.le
    have h1 : |f x - l| < 1 := by simpa [Real.dist_eq] using hmem
    have h2 := abs_sub_abs_le_abs_sub (f x) l
    linarith [abs_nonneg l]
  have hcomp : IsCompact (f '' Set.Icc (-R) R) := isCompact_Icc.image hf.continuous
  have hbdd : Bornology.IsBounded (f '' Set.Icc (-R) R) := hcomp.isBounded
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
  refine ⟨max (|l| + 1) C, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ R
  · have hxmem : x ∈ Set.Icc (-R) R := by
      rw [Set.mem_Icc]
      exact ⟨neg_le_of_abs_le hx, le_of_abs_le hx⟩
    have hmem := hC (Set.mem_image_of_mem f hxmem)
    have hmem' : dist (f x) 0 ≤ C := by simpa [Metric.mem_closedBall] using hmem
    have : |f x| ≤ C := by simpa [Real.dist_eq] using hmem'
    exact this.trans (le_max_right _ _)
  · have hx' : R < |x| := lt_of_not_ge hx
    exact (htail x hx').trans (le_max_left _ _)

/-! ### Consequences of nullness for tail probabilities and integrals of tests -/

omit [IsProbabilityMeasure P] in
/-- Nullness implies that the row-supremum of the probabilities of exceeding any fixed positive
level tends to zero. -/
lemma IsNullArray.tendsto_iSup_measure_abs_gt (hnull : IsNullArray ξ P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ⨆ j : Fin (m n), P {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
  let c : ℝ≥0∞ := min (ENNReal.ofReal ε) 1
  have hc0 : c ≠ 0 := by
    have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    exact ne_of_gt (lt_min h1 zero_lt_one)
  have hc_top : c ≠ ∞ := by simp [c]
  have hbound : ∀ (n : ℕ) (j : Fin (m n)),
      P {ω | ε < |ξ n j ω|} ≤ c⁻¹ * ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := by
    intro n j
    let X : Ω → ℝ := ξ n j
    have hX : Measurable X := hnull.measurable n j
    have hmeas : Measurable fun ω : Ω ↦ min ‖X ω‖ₑ 1 :=
      (measurable_enorm.comp hX).min measurable_const
    have h1 : c * P {ω | ε < |X ω|} ≤ ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := by
      calc c * P {ω : Ω | ε < |X ω|}
          = ∫⁻ ω in {ω : Ω | ε < |X ω|}, c ∂P := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ ω in {ω : Ω | ε < |X ω|}, min ‖X ω‖ₑ 1 ∂P := by
              refine setLIntegral_mono hmeas fun ω hω ↦ ?_
              have hx : ε < |X ω| := hω
              have h2 : ENNReal.ofReal ε ≤ ‖X ω‖ₑ := by
                rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal hx.le
              exact min_le_min h2 le_rfl
          _ ≤ ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := setLIntegral_le_lintegral _ _
    calc P {ω : Ω | ε < |X ω|}
        = c⁻¹ * (c * P {ω : Ω | ε < |X ω|}) :=
            (ENNReal.inv_mul_cancel_left hc0 hc_top).symm
      _ ≤ c⁻¹ * ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := by gcongr
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ ↦ ?_
  have hδ' : 0 < c * δ := ENNReal.mul_pos hc0 (ne_of_gt hδ)
  have hev := ENNReal.tendsto_nhds_zero.mp hnull.tendsto_iSup_lintegral (c * δ) hδ'
  filter_upwards [hev] with n hn
  have hmain : ⨆ j : Fin (m n), P {ω | ε < |ξ n j ω|} ≤ δ := by
    calc ⨆ j : Fin (m n), P {ω | ε < |ξ n j ω|}
        ≤ ⨆ j : Fin (m n), c⁻¹ * ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P :=
          iSup_mono (hbound n)
      _ = c⁻¹ * ⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := by
            rw [ENNReal.mul_iSup]
      _ ≤ c⁻¹ * (c * δ) := mul_le_mul_right hn c⁻¹
      _ = δ := ENNReal.inv_mul_cancel_left hc0 hc_top
  exact hmain

/-- Nullness implies boundedness of the row-supremum of the absolute integral of a bounded
measurable function vanishing near `0`. -/
lemma IsNullArray.tendsto_iSup_integral_abs_of_bounded_zero_nbhd (hnull : IsNullArray ξ P)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M)
    (hg_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → g x = 0) :
    Tendsto (fun n ↦ ⨆ j : Fin (m n), |∫ ω, g (ξ n j ω) ∂P|) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨δ, hδ, hzero⟩ := hg_zero
  let M' : ℝ := max M 0
  let d : ℝ := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  let C : ℝ := M' / d
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hd.le
  have hgbound : ∀ x : ℝ, |g x| ≤ C * min |x| 1 := by
    intro x
    by_cases hx : |x| < δ
    · rw [hzero x hx, abs_zero]
      positivity
    · have hx' : δ ≤ |x| := le_of_not_gt hx
      have hd1 : d ≤ min |x| 1 := min_le_min hx' le_rfl
      have hM0 : |g x| ≤ M' := (hM x).trans (le_max_left _ _)
      calc |g x| ≤ M' := hM0
        _ = C * d := by simp [C, div_mul_cancel₀ _ hd.ne']
        _ ≤ C * min |x| 1 := by gcongr
  have hmeasure_bound : ∀ (n : ℕ) (j : Fin (m n)),
      |∫ ω, g (ξ n j ω) ∂P| ≤ C * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
    intro n j
    let X : Ω → ℝ := ξ n j
    have hX : Measurable X := hnull.measurable n j
    have ha_meas : Measurable fun ω : Ω ↦ |g (X ω)| :=
      continuous_abs.measurable.comp (hg_cont.measurable.comp hX)
    have hmin_meas : Measurable fun ω : Ω ↦ min |X ω| 1 :=
      (continuous_abs.measurable.comp hX).min measurable_const
    have hint_g : Integrable (fun ω : Ω ↦ |g (X ω)|) P :=
      Integrable.of_bound ha_meas.aestronglyMeasurable M' (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (hM (X ω)).trans (le_max_left _ _))
    have hint_min : Integrable (fun ω : Ω ↦ C * min |X ω| 1) P :=
      Integrable.of_bound (hmin_meas.const_mul C).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by
          have hm0 : 0 ≤ min |X ω| 1 := le_min (abs_nonneg _) zero_le_one
          have hm1 : min |X ω| 1 ≤ 1 := min_le_right _ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC hm0)]
          calc C * min |X ω| 1 ≤ C * 1 := by gcongr
            _ = C := mul_one C)
    have hint_le : |∫ ω, g (X ω) ∂P| ≤ ∫ ω, |g (X ω)| ∂P :=
      abs_integral_le_integral_abs
    have hint_mono : ∫ ω, |g (X ω)| ∂P ≤ ∫ ω, C * min |X ω| 1 ∂P :=
      integral_mono hint_g hint_min (fun ω ↦ hgbound (X ω))
    have hmin_int : ∫ ω, C * min |X ω| 1 ∂P =
        C * (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P).toReal := by
      rw [integral_const_mul]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ le_min (abs_nonneg _) zero_le_one)
        hmin_meas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    calc |∫ ω, g (X ω) ∂P| ≤ ∫ ω, |g (X ω)| ∂P := hint_le
      _ ≤ ∫ ω, C * min |X ω| 1 ∂P := hint_mono
      _ = C * (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P).toReal := hmin_int
  have hS : Tendsto (fun n ↦ (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa using hnull.tendsto_iSup_lintegral
    have hcomp := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h0
    simpa [Function.comp_def] using hcomp
  have hupper : Tendsto (fun n ↦ C * (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) := by
    simpa using hS.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    exact Real.iSup_nonneg fun j ↦ abs_nonneg _
  · intro n
    change (⨆ j : Fin (m n), |∫ ω, g (ξ n j ω) ∂P|) ≤
      C * (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal
    refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hC (by positivity))
    let B : Fin (m n) → ℝ≥0∞ := fun k ↦ ∫⁻ ω, min ‖ξ n k ω‖ₑ 1 ∂P
    have hB_top : (⨆ k, B k) ≠ ∞ := by
      apply ne_of_lt
      calc (⨆ k, B k) ≤ 1 := by
            refine iSup_le fun k ↦ ?_
            calc B k = ∫⁻ ω, min ‖ξ n k ω‖ₑ 1 ∂P := rfl
              _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P :=
                  lintegral_mono fun ω ↦ min_le_right _ _
              _ = 1 := by simp
        _ < ∞ := ENNReal.one_lt_top
    have hle : (B j).toReal ≤ (⨆ k, B k).toReal :=
      ENNReal.toReal_mono hB_top (le_iSup B j)
    exact (hmeasure_bound n j).trans (mul_le_mul_of_nonneg_left hle hC)

/-- Nullness bounds the row-supremum of the absolute integral of any punctured test. -/
lemma IsNullArray.tendsto_iSup_integral_abs_puncturedTest (hnull : IsNullArray ξ P)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    Tendsto (fun n ↦ ⨆ j : Fin (m n), |∫ ω, f (ξ n j ω) ∂P|) atTop (𝓝 0) :=
  tendsto_iSup_integral_abs_of_bounded_zero_nbhd hnull hf.continuous
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf)
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf)

/-- Nullness bounds the row-supremum of the integral of a nonnegative punctured test. -/
lemma IsNullArray.tendsto_iSup_integral_puncturedTest (hnull : IsNullArray ξ P)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    Tendsto (fun n ↦ ⨆ j : Fin (m n), ∫ ω, f (ξ n j ω) ∂P) atTop (𝓝 0) := by
  have habs := tendsto_iSup_integral_abs_puncturedTest hnull hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs ?_ ?_
  · intro n
    exact Real.iSup_nonneg fun j ↦
      integral_nonneg (μ := P) (f := fun ω : Ω ↦ f (ξ n j ω)) (fun ω ↦ hf.nonneg (ξ n j ω))
  · intro n
    have hsupabs : 0 ≤ ⨆ j : Fin (m n), |∫ ω, f (ξ n j ω) ∂P| :=
      Real.iSup_nonneg fun j ↦ abs_nonneg _
    refine Real.iSup_le (fun j ↦ ?_) hsupabs
    have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦ |∫ ω, f (ξ n k ω) ∂P|) :=
      (Set.finite_range _).bddAbove
    exact (le_abs_self _).trans (le_ciSup hbdd j)

/-! ### Laplace functional of a Poisson process -/

/-- On a set of finite intensity, a Poisson process is almost surely finite. -/
lemma ae_poisson_apply_lt_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞) :
    ∀ᵐ ω ∂P, η ω C < ∞ := by
  have hlaw := h.hasLaw_apply C hC hνC
  let r : ℝ≥0 := (ν C).toNNReal
  have hmeas_inf : MeasurableSet {x : ℝ≥0∞ | x < ∞} :=
    measurableSet_lt measurable_id measurable_const
  have hzero : (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) {x : ℝ≥0∞ | ¬ x < ∞} = 0 := by
    have hempty : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {x : ℝ≥0∞ | ¬ x < ∞} = ∅ := by
      ext n
      simp
    calc (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) {x : ℝ≥0∞ | ¬ x < ∞}
        = poissonMeasure r ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {x : ℝ≥0∞ | ¬ x < ∞}) :=
            Measure.map_apply measurable_from_nat hmeas_inf.compl
      _ = poissonMeasure r ∅ := by rw [hempty]
      _ = 0 := measure_empty
  have hPzero : P {ω | ¬ η ω C < ∞} = 0 := by
    have := hlaw.measure_eq (p := fun x : ℝ≥0∞ ↦ ¬ x < ∞) hmeas_inf.compl
    simpa using this.trans hzero
  rw [ae_iff]
  exact hPzero

/-- Laplace transform of a Poisson count. -/
lemma integral_exp_neg_poisson_count (r : ℝ≥0) (c : ℝ) :
    ∫ x : ℝ, Real.exp (-c * x) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-c))) := by
  rw [integral_map measurable_from_nat.aemeasurable (by fun_prop)]
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  have hterm : ∀ n : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * Real.exp (-c * n) =
        Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp (-c)) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have hpow : Real.exp (-c * n) = Real.exp (-c) ^ n := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hpow, mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hsum : ∑' n : ℕ, (((r : ℝ) * Real.exp (-c)) ^ n / (Nat.factorial n : ℝ)) =
      Real.exp ((r : ℝ) * Real.exp (-c)) := by
    have hh := NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp (-c))
    rw [← Real.exp_eq_exp_ℝ] at hh
    exact hh.tsum_eq
  rw [hsum]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Integral of `exp (-c * η(C))` against a Poisson process. -/
lemma integral_exp_neg_poisson_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞)
    (c : ℝ) :
    ∫ ω, Real.exp (-c * (η ω).real C) ∂P =
      Real.exp (-(ν.real C) * (1 - Real.exp (-c))) := by
  let r : ℝ≥0 := (ν C).toNNReal
  let X : Ω → ℝ≥0∞ := fun ω ↦ η ω C
  let Y : Ω → ℝ := fun ω ↦ (η ω).real C
  have hlaw := h.hasLaw_apply C hC hνC
  have hXmeas : Measurable X := (Measure.measurable_coe hC).comp h.measurable
  have hYmeas : Measurable Y := ENNReal.measurable_toReal.comp hXmeas
  have hY : Y = fun ω ↦ (X ω).toReal := by
    funext ω
    simp [Y, X, measureReal_def]
  have hmapY : P.map Y = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
    rw [hY]
    change P.map (ENNReal.toReal ∘ X) = _
    rw [← Measure.map_map ENNReal.measurable_toReal hXmeas, hlaw.map_eq]
    rw [Measure.map_map ENNReal.measurable_toReal measurable_from_nat]
    congr 1
  rw [show ∫ ω, Real.exp (-c * (η ω).real C) ∂P =
      ∫ ω, Real.exp (-c * Y ω) ∂P by rfl]
  rw [← integral_map hYmeas.aemeasurable (f := fun y : ℝ ↦ Real.exp (-c * y)) (by fun_prop)]
  rw [hmapY]
  have hr : (r : ℝ) = ν.real C := by
    rw [measureReal_def]
    simp [r, ENNReal.toReal]
  rw [← hr]
  exact integral_exp_neg_poisson_count r c

/-- Laplace functional of a Poisson process for a nonnegative simple function. -/
lemma integral_exp_neg_poisson_simple {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    (g : SimpleFunc S ℝ) (hg_nonneg : ∀ x : S, 0 ≤ g x) :
    ∫ ω, Real.exp (-∫ x in A, g x ∂η ω) ∂P =
      Real.exp (-∫ x in A, (1 - Real.exp (-g x)) ∂ν) := by
  classical
  let ι := ↥g.range
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let C : ι → Set S := fun i ↦ A ∩ g ⁻¹' {i.1}
  let C' : Fin n → Set S := fun k ↦ C (e.symm k)
  have hCmeas : ∀ i : ι, MeasurableSet (C i) :=
    fun i ↦ hA.inter (g.measurableSet_fiber i.1)
  have hνC : ∀ i : ι, ν (C i) ≠ ∞ := fun i ↦
    ne_top_of_le_ne_top hνA (measure_mono Set.inter_subset_left)
  have hC'meas : ∀ k : Fin n, MeasurableSet (C' k) := fun k ↦ hCmeas (e.symm k)
  have hνC' : ∀ k : Fin n, ν (C' k) ≠ ∞ := fun k ↦ hνC (e.symm k)
  have hC'disj : Pairwise (fun k l : Fin n ↦ Disjoint (C' k) (C' l)) := by
    intro k l hkl
    have hne : (e.symm k).1 ≠ (e.symm l).1 := by
      intro heq
      apply hkl
      apply e.symm.injective
      exact Subtype.ext heq
    rw [Set.disjoint_left]
    intro x hx hx'
    have hxk : g x = (e.symm k).1 := by simpa [C', C] using hx.2
    have hxl : g x = (e.symm l).1 := by simpa [C', C] using hx'.2
    exact hne (hxk.symm.trans hxl)
  have hI : iIndepFun (fun k : Fin n ↦ fun ω ↦ η ω (C' k)) P :=
    h.iIndepFun_apply n C' hC'meas hνC' hC'disj
  let Y : Fin n → Ω → ℝ := fun k ω ↦ (η ω).real (C' k)
  have hYmeas : ∀ k : Fin n, Measurable (Y k) := fun k ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hC'meas k)).comp h.measurable)
  have hY : iIndepFun Y P := by
    have h' := hI.comp (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
    simpa [Y, measureReal_def, Function.comp_def] using h'
  -- A.e. representation of the integral of `g` as a finite sum.
  have hint_g_ae : ∀ᵐ ω ∂P, ∫ x in A, g x ∂η ω = ∑ k : Fin n, Y k ω * (e.symm k).1 := by
    filter_upwards [ae_poisson_apply_lt_top h hA hνA] with ω hωA
    have hfin : IsFiniteMeasure ((η ω).restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hωA⟩
    have hint : Integrable g ((η ω).restrict A) :=
      SimpleFunc.integrable_of_isFiniteMeasure (μ := (η ω).restrict A) g
    rw [show ∫ x in A, g x ∂η ω = ∫ x, g x ∂((η ω).restrict A) from rfl]
    rw [SimpleFunc.integral_eq_sum g hint]
    rw [← Finset.sum_coe_sort]
    refine (Fintype.sum_equiv e
      (fun i : ι ↦ ((η ω).restrict A).real (g ⁻¹' {i.1}) • i.1)
      (fun k : Fin n ↦ ((η ω).restrict A).real (g ⁻¹' {(e.symm k).1}) • (e.symm k).1)
      (by intro i; simp)).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul]
    have hrestrict : ((η ω).restrict A).real (g ⁻¹' {(e.symm k).1}) =
        (η ω).real (C' k) := by
      simp [C', C, measureReal_def, Measure.restrict_apply (g.measurableSet_fiber _), Set.inter_comm]
    rw [hrestrict]
  -- Rewrite the integrand and use independence.
  have hprod_ae : ∀ᵐ ω ∂P, Real.exp (-∫ x in A, g x ∂η ω) =
      ∏ k : Fin n, Real.exp (-(e.symm k).1 * Y k ω) := by
    filter_upwards [hint_g_ae] with ω hω
    rw [hω, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [integral_congr_ae hprod_ae]
  have hcont : ∀ k : Fin n, Continuous fun y : ℝ ↦ Real.exp (-(e.symm k).1 * y) := by
    intro k; fun_prop
  have hprod_int : ∫ ω, ∏ k : Fin n, Real.exp (-(e.symm k).1 * Y k ω) ∂P =
      ∏ k : Fin n, ∫ ω, Real.exp (-(e.symm k).1 * Y k ω) ∂P :=
    hY.integral_fun_prod_comp (fun k ↦ (hYmeas k).aemeasurable)
      (fun k ↦ (hcont k).measurable.aestronglyMeasurable)
  have hfactor : ∀ k : Fin n, ∫ ω, Real.exp (-(e.symm k).1 * Y k ω) ∂P =
      Real.exp (-(ν.real (C' k)) * (1 - Real.exp (-(e.symm k).1))) := by
    intro k
    exact integral_exp_neg_poisson_apply h (hC'meas k) (hνC' k) ((e.symm k).1)
  -- Identify the exponent with the integral against `ν`.
  have hnu_eq : ∫ x in A, (1 - Real.exp (-g x)) ∂ν =
      ∑ k : Fin n, (ν.real (C' k)) * (1 - Real.exp (-(e.symm k).1)) := by
    let F : S → ℝ := fun x ↦ 1 - Real.exp (-g x)
    let T : Fin n → S → ℝ := fun k x ↦
      (1 - Real.exp (-(e.symm k).1)) * (g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x
    have hF_eq : ∀ x ∈ A, F x = ∑ k : Fin n, T k x := by
      intro x hx
      let i : ι := ⟨g x, g.mem_range_self x⟩
      let k0 : Fin n := e i
      have hk0 : (e.symm k0).1 = g x := by simp [k0, i]
      have hsingle : ∑ k : Fin n, T k x = T k0 x := by
        refine Finset.sum_eq_single k0 ?_ ?_
        · intro k _ hk
          have hne : (e.symm k).1 ≠ g x := by
            intro heq
            apply hk
            apply e.symm.injective
            exact Subtype.ext (heq.trans hk0.symm)
          have hxnot : x ∉ g ⁻¹' {(e.symm k).1} := by
            intro hmem
            have hgx : g x = (e.symm k).1 := hmem
            exact hne hgx.symm
          simp [T, Set.indicator_of_notMem hxnot]
        · intro hmem
          exact absurd (Finset.mem_univ k0) hmem
      rw [hsingle]
      simp [T, F, hk0]
    have : IsFiniteMeasure (ν.restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (lt_top_iff_ne_top.mpr hνA)⟩
    have hv_nonneg : ∀ i : ι, 0 ≤ i.1 := fun i ↦ by
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp i.2
      rw [← hx]
      exact hg_nonneg x
    have hT_int : ∀ k ∈ (Finset.univ : Finset (Fin n)), Integrable (T k) (ν.restrict A) := by
      intro k _
      have hmeas : Measurable (T k) := by
        refine measurable_const.mul ?_
        exact measurable_const.indicator (g.measurableSet_fiber _)
      have hbd : ∀ x, ‖T k x‖ ≤ 1 := by
        intro x
        have hb : |(g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x| ≤ 1 := by
          by_cases hx : x ∈ g ⁻¹' {(e.symm k).1}
          · simp [hx]
          · simp [Set.indicator_of_notMem hx]
        calc ‖T k x‖ = |(1 - Real.exp (-(e.symm k).1)) *
            (g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x| := by
                rw [Real.norm_eq_abs]
          _ = |1 - Real.exp (-(e.symm k).1)| *
              |(g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x| := abs_mul _ _
          _ ≤ 1 * 1 := by
                have h1 : |1 - Real.exp (-(e.symm k).1)| ≤ 1 := by
                  have hle : Real.exp (-(e.symm k).1) ≤ 1 := by
                    rw [Real.exp_le_one_iff]
                    have hv : 0 ≤ (e.symm k).1 := hv_nonneg (e.symm k)
                    linarith
                  have h0 : 0 ≤ 1 - Real.exp (-(e.symm k).1) := by linarith [Real.exp_pos (-(e.symm k).1)]
                  rw [abs_of_nonneg h0]
                  linarith [Real.exp_pos (-(e.symm k).1)]
                exact mul_le_mul h1 hb (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall hbd)
    have hset_eq : ∫ x in A, F x ∂ν = ∫ x, ∑ k : Fin n, T k x ∂(ν.restrict A) := by
      rw [show ∫ x in A, F x ∂ν = ∫ x, F x ∂(ν.restrict A) from rfl]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact hF_eq x hx
    rw [hset_eq]
    rw [integral_finsetSum _ hT_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT_eq : T k = fun x ↦ (1 - Real.exp (-(e.symm k).1)) *
        (g ⁻¹' {(e.symm k).1}).indicator (fun _ => (1 : ℝ)) x := rfl
    calc ∫ x, T k x ∂(ν.restrict A)
        = ∫ x, (1 - Real.exp (-(e.symm k).1)) *
            (g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x ∂(ν.restrict A) := rfl
      _ = (1 - Real.exp (-(e.symm k).1)) *
            ∫ x, (g ⁻¹' {(e.symm k).1}).indicator (1 : S → ℝ) x ∂(ν.restrict A) :=
          integral_const_mul _ _
      _ = (1 - Real.exp (-(e.symm k).1)) *
            ∫ x in g ⁻¹' {(e.symm k).1}, (1 : ℝ) ∂(ν.restrict A) := by
          rw [integral_indicator (g.measurableSet_fiber _)]
          simp only [Pi.one_apply]
      _ = (1 - Real.exp (-(e.symm k).1)) * ((ν.restrict A).real (g ⁻¹' {(e.symm k).1})) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ν.real (C' k) * (1 - Real.exp (-(e.symm k).1)) := by
          have hRv : (ν.restrict A).real (g ⁻¹' {(e.symm k).1}) = ν.real (C' k) := by
            simp [C', C, measureReal_def, Measure.restrict_apply (g.measurableSet_fiber _),
              Set.inter_comm]
          rw [hRv, mul_comm]
  rw [hprod_int]
  simp_rw [hfactor]
  rw [← Real.exp_sum]
  congr 1
  rw [hnu_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Laplace functional of a Poisson process for a bounded measurable nonnegative function. -/
lemma integral_exp_neg_poisson_bounded {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x : S, 0 ≤ f x)
    (hf_bdd : ∃ M : ℝ, ∀ x : S, f x ≤ M) :
    ∫ ω, Real.exp (-∫ x in A, f x ∂η ω) ∂P =
      Real.exp (-∫ x in A, (1 - Real.exp (-f x)) ∂ν) := by
  classical
  obtain ⟨M0, hM0⟩ := hf_bdd
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hf_le : ∀ x : S, f x ≤ M := fun x ↦ (hM0 x).trans (le_max_left _ _)
  let g : ℕ → SimpleFunc S ℝ := fun n ↦
    SimpleFunc.approxOn f hf_meas (Set.range f ∪ {0}) 0 (by simp) n
  have hg_nonneg : ∀ (n : ℕ) (x : S), 0 ≤ g n x := fun n ↦
    SimpleFunc.approxOn_range_nonneg hf_nonneg (hfm := hf_meas) n
  have hg_le : ∀ (n : ℕ) (x : S), g n x ≤ M := by
    intro n x
    have hmem : g n x ∈ Set.range f ∪ {0} :=
      SimpleFunc.approxOn_mem (f := f) hf_meas (by simp) n x
    rcases hmem with ⟨y, hy⟩ | h0
    · rw [← hy]
      exact hf_le y
    · rw [Set.mem_singleton_iff.mp h0]
      exact hM
  have hg_tend : ∀ x : S, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    intro x
    exact SimpleFunc.tendsto_approxOn hf_meas (by simp)
      (subset_closure (Set.mem_union_left _ ⟨x, rfl⟩))
  have hg_val_nonneg : ∀ (n : ℕ) (v : ℝ), v ∈ (g n).range → 0 ≤ v := by
    intro n v hv
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp hv
    rw [← hx]
    exact hg_nonneg n x
  -- measurable versions of the integrals of the approximating simple functions
  let G : ℕ → Ω → ℝ := fun n ω ↦
    ∑ v ∈ (g n).range, (η ω).real (A ∩ (g n) ⁻¹' {v}) * v
  have hG_meas : ∀ n : ℕ, Measurable (G n) := by
    intro n
    apply Finset.measurable_sum
    intro v hv
    have hreal : Measurable fun ω : Ω ↦ (η ω).real (A ∩ (g n) ⁻¹' {v}) := by
      have hcoe : Measurable fun ω : Ω ↦ η ω (A ∩ (g n) ⁻¹' {v}) :=
        (Measure.measurable_coe (hA.inter ((g n).measurableSet_fiber v))).comp h.measurable
      simpa [measureReal_def, Function.comp_def] using ENNReal.measurable_toReal.comp hcoe
    exact hreal.mul_const v
  have hG_nonneg : ∀ (n : ℕ) (ω : Ω), 0 ≤ G n ω := by
    intro n ω
    refine Finset.sum_nonneg fun v hv ↦ mul_nonneg ?_ (hg_val_nonneg n v hv)
    exact ENNReal.toReal_nonneg
  have hG_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫ x in A, g n x ∂η ω = G n ω := by
    intro n
    filter_upwards [ae_poisson_apply_lt_top h hA hνA] with ω hωA
    have hfin : IsFiniteMeasure ((η ω).restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hωA⟩
    have hint : Integrable (g n) ((η ω).restrict A) :=
      SimpleFunc.integrable_of_isFiniteMeasure (μ := (η ω).restrict A) (g n)
    rw [show ∫ x in A, g n x ∂η ω = ∫ x, g n x ∂((η ω).restrict A) from rfl]
    rw [SimpleFunc.integral_eq_sum (g n) hint]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hset : ((η ω).restrict A).real ((g n) ⁻¹' {v}) =
        (η ω).real (A ∩ (g n) ⁻¹' {v}) := by
      simp [measureReal_def, Measure.restrict_apply ((g n).measurableSet_fiber v), Set.inter_comm]
    rw [smul_eq_mul, hset]
  -- convergence of the integrals of the approximations, almost surely
  have hG_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ G n ω) atTop (𝓝 (∫ x in A, f x ∂η ω)) := by
    filter_upwards [ae_all_iff.mpr hG_eq, ae_poisson_apply_lt_top h hA hνA] with ω hGω hωA
    have hfin : IsFiniteMeasure ((η ω).restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hωA⟩
    have hconv : Tendsto (fun n ↦ ∫ x, g n x ∂((η ω).restrict A)) atTop
        (𝓝 (∫ x, f x ∂((η ω).restrict A))) := by
      refine tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ g n x) (f := f) (bound := fun _ ↦ M)
        ?_ (integrable_const M) ?_ ?_
      · intro n
        exact (g n).measurable.aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n x)]
          exact hg_le n x
      · exact Eventually.of_forall hg_tend
    have hGeq : ∀ n, G n ω = ∫ x, g n x ∂((η ω).restrict A) := fun n ↦
      (hGω n).symm.trans rfl
    have hconvG : Tendsto (fun n ↦ G n ω) atTop (𝓝 (∫ x, f x ∂((η ω).restrict A))) := by
      have heq : (fun n ↦ G n ω) = fun n ↦ ∫ x, g n x ∂((η ω).restrict A) := by
        funext n
        exact hGeq n
      rw [heq]
      exact hconv
    simpa using hconvG
  -- dominated convergence of the exponentials
  have hexp_tend : Tendsto (fun n ↦ ∫ ω, Real.exp (-G n ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-∫ x in A, f x ∂η ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun n ω ↦ Real.exp (-G n ω))
      (f := fun ω ↦ Real.exp (-∫ x in A, f x ∂η ω)) (bound := fun _ ↦ 1)
      ?_ (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      exact (Real.continuous_exp.measurable.comp ((hG_meas n).neg)).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Real.exp_le_one_iff]
        linarith [hG_nonneg n ω]
    · filter_upwards [hG_tend] with ω hω
      exact (Real.continuous_exp.tendsto (-∫ x in A, f x ∂η ω)).comp hω.neg
  -- each term is given by the simple-function formula
  have hleft : ∀ n : ℕ, ∫ ω, Real.exp (-G n ω) ∂P =
      Real.exp (-∫ x in A, (1 - Real.exp (-g n x)) ∂ν) := by
    intro n
    have hcongr : ∫ ω, Real.exp (-G n ω) ∂P =
        ∫ ω, Real.exp (-∫ x in A, g n x ∂η ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hG_eq n] with ω hω
      rw [← hω]
    exact hcongr.trans (integral_exp_neg_poisson_simple h hA hνA (g n) (hg_nonneg n))
  -- convergence of the right-hand sides
  have hR_tend : Tendsto (fun n ↦ ∫ x in A, (1 - Real.exp (-g n x)) ∂ν) atTop
      (𝓝 (∫ x in A, (1 - Real.exp (-f x)) ∂ν)) := by
    have : IsFiniteMeasure (ν.restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (lt_top_iff_ne_top.mpr hνA)⟩
    have hconv : Tendsto (fun n ↦ ∫ x, (1 - Real.exp (-g n x)) ∂(ν.restrict A)) atTop
        (𝓝 (∫ x, (1 - Real.exp (-f x)) ∂(ν.restrict A))) := by
      refine tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ 1 - Real.exp (-g n x))
        (f := fun x ↦ 1 - Real.exp (-f x)) (bound := fun _ ↦ 1)
        ?_ (integrable_const (1 : ℝ)) ?_ ?_
      · intro n
        exact (measurable_const.sub
          (Real.continuous_exp.measurable.comp ((g n).measurable.neg))).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        have hgn : 0 ≤ g n x := hg_nonneg n x
        have hle : Real.exp (-g n x) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h0 : 0 ≤ 1 - Real.exp (-g n x) := by linarith [Real.exp_pos (-g n x)]
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        linarith [Real.exp_pos (-g n x)]
      · refine Eventually.of_forall fun x ↦ ?_
        have h1 := (hg_tend x).neg
        have h2 : Tendsto (fun n ↦ Real.exp (-g n x)) atTop (𝓝 (Real.exp (-f x))) :=
          (Real.continuous_exp.tendsto (-f x)).comp h1
        exact tendsto_const_nhds.sub h2
    simpa using hconv
  have hL_tend : Tendsto (fun n ↦ Real.exp (-∫ x in A, (1 - Real.exp (-g n x)) ∂ν)) atTop
      (𝓝 (∫ ω, Real.exp (-∫ x in A, f x ∂η ω) ∂P)) :=
    hexp_tend.congr' (Eventually.of_forall fun n ↦ hleft n)
  have hR_exp : Tendsto (fun n ↦ Real.exp (-∫ x in A, (1 - Real.exp (-g n x)) ∂ν)) atTop
      (𝓝 (Real.exp (-∫ x in A, (1 - Real.exp (-f x)) ∂ν))) :=
    (Real.continuous_exp.tendsto (-∫ x in A, (1 - Real.exp (-f x)) ∂ν)).comp hR_tend.neg
  exact tendsto_nhds_unique hL_tend hR_exp

/-! ### Products of factors close to one -/

/-- If `∑ a_{nj} → L`, `sup_j ‖a_{nj}‖ → 0` and the row sums `∑ ‖a_{nj}‖` are bounded, and the
factors `1 + a_{nj}` and `exp a_{nj}` lie in the unit disk, then `∏_j (1 + a_{nj}) → exp L`. -/
lemma tendsto_prod_one_add {a : (n : ℕ) → Fin (m n) → ℂ} {L : ℂ} {S : ℝ}
    (hsum : Tendsto (fun n ↦ ∑ j : Fin (m n), a n j) atTop (𝓝 L))
    (hmax : Tendsto (fun n ↦ ⨆ j : Fin (m n), ‖a n j‖) atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∑ j : Fin (m n), ‖a n j‖ ≤ S)
    (hnorm_prod : ∀ᶠ n in atTop, ∀ j : Fin (m n), ‖1 + a n j‖ ≤ 1)
    (hnorm_exp : ∀ᶠ n in atTop, ∀ j : Fin (m n), ‖Complex.exp (a n j)‖ ≤ 1) :
    Tendsto (fun n ↦ ∏ j : Fin (m n), (1 + a n j)) atTop (𝓝 (Complex.exp L)) := by
  classical
  have hsmall : ∀ᶠ n in atTop, ∀ j : Fin (m n), ‖a n j‖ ≤ 1 := by
    have hev : ∀ᶠ n in atTop, ⨆ j : Fin (m n), ‖a n j‖ < 1 :=
      hmax.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev] with n hn j
    have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦ ‖a n k‖) :=
      (Set.finite_range _).bddAbove
    exact (le_ciSup hbdd j).trans hn.le
  -- comparison with the product of exponentials
  let E : ℕ → ℂ := fun n ↦ ∏ j : Fin (m n), Complex.exp (a n j)
  have hE_exp : ∀ n, E n = Complex.exp (∑ j : Fin (m n), a n j) := by
    intro n
    simp [E, Complex.exp_sum]
  have hE_tend : Tendsto E atTop (𝓝 (Complex.exp L)) := by
    have hcont : Tendsto Complex.exp (𝓝 L) (𝓝 (Complex.exp L)) := Complex.continuous_exp.tendsto L
    have hcomp := hcont.comp hsum
    simpa [E, Complex.exp_sum, Function.comp_def] using hcomp
  -- difference between the two products
  have hdiff_prod : ∀ᶠ n in atTop,
      ‖(∏ j : Fin (m n), (1 + a n j)) - E n‖ ≤
        (∑ j : Fin (m n), ‖a n j‖ ^ 2) := by
    filter_upwards [hnorm_prod, hnorm_exp, hsmall] with n hp he hs
    have hEprod : E n = ∏ j : Fin (m n), Complex.exp (a n j) := rfl
    rw [hEprod]
    refine (Kallenberg.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
      (fun j : Fin (m n) ↦ 1 + a n j)
      (fun j : Fin (m n) ↦ Complex.exp (a n j)) ?_ ?_).trans ?_
    · intro j hj
      exact hp j
    · intro j hj
      exact he j
    · refine Finset.sum_le_sum fun j hj ↦ ?_
      have hx : ‖a n j‖ ≤ 1 := hs j
      have h := Complex.norm_exp_sub_one_sub_id_le hx
      have : (1 + a n j) - Complex.exp (a n j) = -(Complex.exp (a n j) - 1 - a n j) := by ring
      rw [this, norm_neg]
      exact h
  have hsq_le : ∀ᶠ n in atTop,
      (∑ j : Fin (m n), ‖a n j‖ ^ 2) ≤ (⨆ j : Fin (m n), ‖a n j‖) * S := by
    filter_upwards [hbound] with n hn
    calc ∑ j : Fin (m n), ‖a n j‖ ^ 2
        ≤ ∑ j : Fin (m n), (⨆ k : Fin (m n), ‖a n k‖) * ‖a n j‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦ ‖a n k‖) :=
            (Set.finite_range _).bddAbove
          have hle : ‖a n j‖ ≤ ⨆ k : Fin (m n), ‖a n k‖ := le_ciSup hbdd j
          have hnn : 0 ≤ ‖a n j‖ := norm_nonneg _
          nlinarith [sq_nonneg ‖a n j‖]
      _ = (⨆ k : Fin (m n), ‖a n k‖) * ∑ j : Fin (m n), ‖a n j‖ := by
          rw [Finset.mul_sum]
      _ ≤ (⨆ k : Fin (m n), ‖a n k‖) * S := by
          refine mul_le_mul_of_nonneg_left hn ?_
          exact Real.iSup_nonneg fun k ↦ norm_nonneg _
  have hbig_tend : Tendsto (fun n ↦ (⨆ j : Fin (m n), ‖a n j‖) * S) atTop (𝓝 0) := by
    simpa using hmax.mul_const S
  have hdiff_tend : Tendsto (fun n ↦ ‖(∏ j : Fin (m n), (1 + a n j)) - E n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig_tend ?_ ?_
    · exact Eventually.of_forall fun n ↦ norm_nonneg _
    · filter_upwards [hdiff_prod, hsq_le] with n h1 h2
      exact h1.trans h2
  have hsub_tend : Tendsto (fun n ↦ (∏ j : Fin (m n), (1 + a n j)) - E n) atTop (𝓝 0) := by
    have := (tendsto_zero_iff_norm_tendsto_zero).mpr hdiff_tend
    exact this
  have hadd := hsub_tend.add hE_tend
  simpa [sub_add_cancel] using hadd

/-! ### Real integrals against punctured limits -/

/-- A bounded measurable function vanishing near `0` is integrable against a Lévy measure. -/
lemma integrable_of_bounded_zero_nbhd_of_levy {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M)
    (hg_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → g x = 0) : Integrable g ν := by
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨δ, hδ, hzero⟩ := hg_zero
  let S : Set ℝ := {x | δ ≤ |x|}
  have hSfin : ν S < ∞ := isLevyMeasure_measure_norm_ge_lt_top hν hδ
  have hsupp : Function.support g ⊆ S := by
    intro x hx
    by_contra hxS
    have hx' : |x| < δ := lt_of_not_ge hxS
    exact hx (hzero x hx')
  have hOn : IntegrableOn g S ν := by
    refine IntegrableOn.of_bound hSfin hg_meas.aestronglyMeasurable.restrict
      (max M 0) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hM x).trans (le_max_left _ _)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hOn

/-- A punctured test is integrable against a Lévy measure. -/
lemma integrable_of_puncturedTest_of_levy {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {g : ℝ → ℝ} (hg : IsPuncturedTest g) : Integrable g ν :=
  integrable_of_bounded_zero_nbhd_of_levy hν hg.continuous.measurable
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hg)
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg)

/-- Vague convergence against a Lévy limit gives convergence of real integrals of punctured
tests. -/
lemma tendsto_punctured_real_integral {ν' : ℕ → Measure ℝ} {ν : Measure ℝ}
    (h : TendstoPunctured ν' atTop ν) (hν : ν.IsLevyMeasure)
    {g : ℝ → ℝ} (hg : IsPuncturedTest g) :
    Tendsto (fun n ↦ ∫ x, g x ∂ν' n) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨M, hM⟩ := IsPuncturedTest.bounded hg
  obtain ⟨δ, hδ, hzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hg_le : ∀ x : ℝ, g x ≤ M' := fun x ↦
    (le_abs_self (g x)).trans ((hM x).trans (le_max_left _ _))
  let S : Set ℝ := {x | δ ≤ |x|}
  have hSmeas : MeasurableSet S :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hSfin : ν S < ∞ := isLevyMeasure_measure_norm_ge_lt_top hν hδ
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ∞ := by
    have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal M' * ν S := by
      calc ∫⁻ x, ENNReal.ofReal (g x) ∂ν
          = ∫⁻ x, S.indicator (fun x : ℝ ↦ ENNReal.ofReal (g x)) x ∂ν := by
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ S
              · simp [hx]
              · have hx' : |x| < δ := lt_of_not_ge hx
                simp [S, hx, hzero x hx']
        _ = ∫⁻ x in S, ENNReal.ofReal (g x) ∂ν := lintegral_indicator hSmeas (fun x ↦ ENNReal.ofReal (g x))
        _ ≤ ∫⁻ x in S, ENNReal.ofReal M' ∂ν := by
              refine setLIntegral_mono measurable_const fun x hx ↦ ?_
              exact ENNReal.ofReal_le_ofReal (hg_le x)
        _ = ENNReal.ofReal M' * ν S := setLIntegral_const _ _
    exact ne_of_lt (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin))
  have hrewrite : ∀ μ : Measure ℝ, ∫ x, g x ∂μ = (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal :=
    fun μ ↦ integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg.nonneg)
      hg.continuous.measurable.aestronglyMeasurable
  have hcomp : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (g x) ∂ν' n).toReal) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal)) :=
    (ENNReal.tendsto_toReal hfin).comp (h g hg)
  simpa [hrewrite] using hcomp

/-- For a null array, the integral of a nonnegative punctured test against the sum of the row
laws equals the sum of the integrals against the row laws. -/
lemma integral_puncturedTest_row_sum (hnull : IsNullArray ξ P) {g : ℝ → ℝ}
    (hg : IsPuncturedTest g) (n : ℕ) :
    ∫ x, g x ∂(∑ j : Fin (m n), P.map (ξ n j)) =
      ∑ j : Fin (m n), ∫ ω, g (ξ n j ω) ∂P := by
  obtain ⟨M, hM⟩ := IsPuncturedTest.bounded hg
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hg_le : ∀ x : ℝ, g x ≤ M' := fun x ↦
    (le_abs_self (g x)).trans ((hM x).trans (le_max_left _ _))
  have hmeas_g : Measurable fun x : ℝ ↦ ENNReal.ofReal (g x) :=
    ENNReal.measurable_ofReal.comp hg.continuous.measurable
  have hfin_j : ∀ j : Fin (m n),
      ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (ξ n j)) ≠ ∞ := by
    intro j
    apply ne_of_lt
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (ξ n j))
        ≤ ∫⁻ x, ENNReal.ofReal M' ∂(P.map (ξ n j)) := by
          refine lintegral_mono fun x ↦ ?_
          exact ENNReal.ofReal_le_ofReal (hg_le x)
      _ = ENNReal.ofReal M' * (P.map (ξ n j)) Set.univ := by
          rw [lintegral_const]
      _ < ∞ := by
          rw [Measure.map_apply (hnull.measurable n j) MeasurableSet.univ]
          simp
  have hrewrite : ∀ μ : Measure ℝ, ∫ x, g x ∂μ = (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal :=
    fun μ ↦ integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg.nonneg)
      hg.continuous.measurable.aestronglyMeasurable
  calc ∫ x, g x ∂(∑ j : Fin (m n), P.map (ξ n j))
      = (∫⁻ x, ENNReal.ofReal (g x) ∂(∑ j : Fin (m n), P.map (ξ n j))).toReal :=
          hrewrite _
    _ = (∑ j : Fin (m n), ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (ξ n j))).toReal := by
          rw [lintegral_finsetSum_measure]
    _ = ∑ j : Fin (m n), (∫⁻ x, ENNReal.ofReal (g x) ∂(P.map (ξ n j))).toReal := by
          rw [ENNReal.toReal_sum (fun j _ ↦ hfin_j j)]
    _ = ∑ j : Fin (m n), ∫ ω, g (ξ n j ω) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hP : ∫ ω, g (ξ n j ω) ∂P =
              (∫⁻ ω, ENNReal.ofReal (g (ξ n j ω)) ∂P).toReal :=
            integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall fun ω => hg.nonneg (ξ n j ω))
              (hg.continuous.measurable.comp (hnull.measurable n j)).aestronglyMeasurable
          rw [hP]
          congr 1
          exact lintegral_map hmeas_g (hnull.measurable n j)

/-- The absolute value of a punctured test is a punctured test. -/
lemma IsPuncturedTest.abs {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    IsPuncturedTest (fun x ↦ |f x|) where
  continuous := continuous_abs.comp hf.continuous
  nonneg := fun x ↦ abs_nonneg _
  eventually_eq_zero := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
    rw [Metric.eventually_nhds_iff]
    exact ⟨δ, hδ, fun x hx => by
      rw [Real.dist_eq, sub_zero] at hx
      simp [hzero x hx]⟩
  tendsto_cocompact := by
    obtain ⟨l, hl⟩ := hf.tendsto_cocompact
    exact ⟨|l|, continuous_abs.continuousAt.tendsto.comp hl⟩

private lemma continuous_toEuclideanOne :
    Continuous (toEuclideanOne : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  change Continuous (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x)
  have hcont : Continuous (fun x : ℝ => EuclideanSpace.single (0 : Fin 1) x) := by
    let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun x => EuclideanSpace.single (0 : Fin 1) x
        map_add' := by
          intro x y
          ext i
          fin_cases i; simp
        map_smul' := by
          intro c x
          ext i
          fin_cases i; simp }
    exact L.continuous_of_finiteDimensional
  exact hcont

/-- Almost sure coordinate identity for the Poisson integral of the one-dimensional embedding of
a punctured test. -/
lemma ae_poisson_integral_coord_eq {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    ∀ᵐ ω ∂P, (∫ x in {x : ℝ | f x ≠ 0}, toEuclideanOne (f x) ∂η ω) 0 = ∫ x, f x ∂η ω := by
  let A : Set ℝ := {x | f x ≠ 0}
  have hAmeas : MeasurableSet A :=
    hf.continuous.measurable ((measurableSet_singleton (0 : ℝ)).compl)
  obtain ⟨δ, hδ, hzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  have hνA : ν A ≠ ∞ := by
    have hsub : A ⊆ {x : ℝ | δ ≤ |x|} := by
      intro x hx
      by_contra hx'
      have hx'' : |x| < δ := lt_of_not_ge hx'
      exact hx (hzero x hx'')
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hδ
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  let fE : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEuclideanOne (f x)
  have hfE_meas : Measurable fE := by
    exact continuous_toEuclideanOne.measurable.comp hf.continuous.measurable
  obtain ⟨_, hInt, _⟩ := integral_cexp_poisson (k := 1) hη hAmeas hνA hfE_meas 0
  filter_upwards [hInt] with ω hω
  have hcomm := ((EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm
    (μ := (η ω).restrict A) (φ := fun x : ℝ ↦ fE x) hω).symm
  have hcoord : ∀ x : ℝ, (EuclideanSpace.proj (𝕜 := ℝ) 0) (fE x) = f x := by
    intro x
    simp [fE, toEuclideanOne, EuclideanSpace.proj]
  calc (∫ x in A, fE x ∂η ω) 0
      = (EuclideanSpace.proj (𝕜 := ℝ) 0) (∫ x in A, fE x ∂η ω) := by
          simp [EuclideanSpace.proj]
    _ = ∫ x in A, (EuclideanSpace.proj (𝕜 := ℝ) 0) (fE x) ∂η ω := hcomm
    _ = ∫ x in A, f x ∂η ω := by simp [hcoord]
    _ = ∫ x, f x ∂η ω := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by by_contra h; exact hx h)

/-- For a punctured test `f`, the Poisson integral `ω ↦ ∫ f dη(ω)` is almost everywhere
measurable. -/
lemma aemeasurable_integral_poisson_of_puncturedTest {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → Measure ℝ} {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    AEMeasurable (fun ω ↦ ∫ x, f x ∂η ω) P := by
  let A : Set ℝ := {x | f x ≠ 0}
  have hAmeas : MeasurableSet A :=
    hf.continuous.measurable ((measurableSet_singleton (0 : ℝ)).compl)
  obtain ⟨δ, hδ, hzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  have hνA : ν A ≠ ∞ := by
    have hsub : A ⊆ {x : ℝ | δ ≤ |x|} := by
      intro x hx
      by_contra hx'
      have hx'' : |x| < δ := lt_of_not_ge hx'
      exact hx (hzero x hx'')
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hδ
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  let fE : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEuclideanOne (f x)
  have hfE_meas : Measurable fE := by
    exact continuous_toEuclideanOne.measurable.comp hf.continuous.measurable
  obtain ⟨hAE, _, _⟩ := integral_cexp_poisson (k := 1) hη hAmeas hνA hfE_meas 0
  have hcoord : AEMeasurable (fun ω ↦ (∫ x in A, fE x ∂η ω) 0) P := by
    have hproj : (fun ω ↦ (∫ x in A, fE x ∂η ω) 0) =
        fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0) (∫ x in A, fE x ∂η ω) := by
      funext ω
      simp [EuclideanSpace.proj]
    rw [hproj]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp_aemeasurable hAE
  exact hcoord.congr (ae_poisson_integral_coord_eq hη hν hf)

/-- Characteristic function of the Poisson integral of a punctured test. -/
lemma charFun_poisson_integral_of_puncturedTest {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → Measure ℝ} {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {f : ℝ → ℝ} (hf : IsPuncturedTest f)
    (t : ℝ) :
    charFun (P.map (fun ω ↦ ∫ x, f x ∂η ω)) t =
      Complex.exp (∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν) := by
  let A : Set ℝ := {x | f x ≠ 0}
  have hAmeas : MeasurableSet A :=
    hf.continuous.measurable ((measurableSet_singleton (0 : ℝ)).compl)
  obtain ⟨δ, hδ, hzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  have hνA : ν A ≠ ∞ := by
    have hsub : A ⊆ {x : ℝ | δ ≤ |x|} := by
      intro x hx
      by_contra hx'
      have hx'' : |x| < δ := lt_of_not_ge hx'
      exact hx (hzero x hx'')
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hδ
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  let fE : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ toEuclideanOne (f x)
  have hfE_meas : Measurable fE := by
    exact continuous_toEuclideanOne.measurable.comp hf.continuous.measurable
  have hLHS_ae : ∀ᵐ ω ∂P, (EuclideanSpace.proj (𝕜 := ℝ) 0) (∫ x in A, fE x ∂η ω) =
      ∫ x, f x ∂η ω := by
    filter_upwards [ae_poisson_integral_coord_eq hη hν hf] with ω hω
    simpa [EuclideanSpace.proj] using hω
  have hinner : ∀ x : ℝ, ⟪toEuclideanOne t, fE x⟫ = t * f x := by
    intro x
    simp [fE, toEuclideanOne, EuclideanSpace.inner_single_left]
  have hcomp : ∀ᵐ ω ∂P,
      ⟪toEuclideanOne t, ∫ x in A, fE x ∂η ω⟫ = t * ∫ x, f x ∂η ω := by
    filter_upwards [hLHS_ae] with ω hω
    calc ⟪toEuclideanOne t, ∫ x in A, fE x ∂η ω⟫
        = t * (∫ x in A, fE x ∂η ω) 0 := by
          simp [toEuclideanOne, EuclideanSpace.inner_single_left]
      _ = t * ∫ x, f x ∂η ω := by
          have h0 : (∫ x in A, fE x ∂η ω) 0 =
              (EuclideanSpace.proj (𝕜 := ℝ) 0) (∫ x in A, fE x ∂η ω) := by
            simp [EuclideanSpace.proj]
          rw [h0, hω]
  have hint := integral_cexp_poisson (k := 1) hη hAmeas hνA hfE_meas (toEuclideanOne t)
  have hleft : ∫ ω, Complex.exp (⟪toEuclideanOne t, ∫ x in A, fE x ∂η ω⟫ * Complex.I) ∂P =
      ∫ ω, Complex.exp ((t * (∫ x, f x ∂η ω) : ℝ) * Complex.I) ∂P := by
    apply integral_congr_ae
    filter_upwards [hcomp] with ω hω
    rw [hω]
  have hright : ∫ x in A, (Complex.exp (⟪toEuclideanOne t, fE x⟫ * Complex.I) - 1) ∂ν =
      ∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) (s := A)
      (f := fun x : ℝ ↦ Complex.exp ((t * f x : ℝ) * Complex.I) - 1) (fun x hx => by
        have hfx : f x = 0 := by by_contra h; exact hx h
        simp [hfx])]
    apply setIntegral_congr_fun hAmeas
    intro x hx
    simp [hinner]
  calc charFun (P.map (fun ω ↦ ∫ x, f x ∂η ω)) t
      = ∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂
          (P.map (fun ω ↦ ∫ x, f x ∂η ω)) := by
          rw [charFun_apply_real]
          simp [Complex.ofReal_mul]
    _ = ∫ ω, Complex.exp ((t * (∫ x, f x ∂η ω) : ℝ) * Complex.I) ∂P :=
          integral_map (aemeasurable_integral_poisson_of_puncturedTest hη hν hf)
            (f := fun y : ℝ ↦ Complex.exp ((t * y : ℝ) * Complex.I)) (by fun_prop)
    _ = Complex.exp (∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν) := by
          rw [← hleft]
          rw [hint.2.2]
          rw [hright]

/-- Composing a punctured test with `t * ·` and a continuous nonnegative function vanishing at `0`
gives a punctured test. -/
private lemma isPuncturedTest_mul_comp {f : ℝ → ℝ} (hf : IsPuncturedTest f) (t : ℝ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y) :
    IsPuncturedTest (fun x ↦ φ (t * f x)) where
  continuous := hφ_cont.comp (continuous_const.mul hf.continuous)
  nonneg := fun x ↦ hφ_nonneg _
  eventually_eq_zero := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
    rw [Metric.eventually_nhds_iff]
    exact ⟨δ, hδ, fun x hx ↦ by
      rw [Real.dist_eq, sub_zero] at hx
      simp [hzero x hx, hφ0]⟩
  tendsto_cocompact := by
    obtain ⟨l, hl⟩ := hf.tendsto_cocompact
    refine ⟨φ (t * l), ?_⟩
    have hcont : Continuous (fun y : ℝ ↦ t * y) := by fun_prop
    have hcomp : Tendsto (fun x : ℝ ↦ t * f x) (cocompact ℝ) (𝓝 (t * l)) :=
      (hcont.tendsto l).comp hl
    exact (hφ_cont.tendsto (t * l)).comp hcomp

/-- Pointwise decomposition of `exp (i y) - 1` into a cosine defect and the positive/negative parts
of the sine. -/
private lemma cexp_sub_one_eq_ofReal (y : ℝ) :
    Complex.exp ((y : ℂ) * Complex.I) - 1 =
      -(((1 - Real.cos y : ℝ)) : ℂ) +
        Complex.I * (((max (Real.sin y) 0 : ℝ) : ℂ) - ((max (-Real.sin y) 0 : ℝ) : ℂ)) := by
  rw [show ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I from rfl]
  rw [Complex.exp_ofReal_mul_I]
  rcases le_total (Real.sin y) 0 with h | h
  · have hmax1 : max (Real.sin y) 0 = 0 := max_eq_right h
    have hmax2 : max (-Real.sin y) 0 = -Real.sin y := max_eq_left (by linarith)
    rw [hmax1, hmax2]
    push_cast
    ring
  · have hmax1 : max (Real.sin y) 0 = Real.sin y := max_eq_left h
    have hmax2 : max (-Real.sin y) 0 = 0 := max_eq_right (by linarith)
    rw [hmax1, hmax2]
    push_cast
    ring

/-- Norm of a complex exponential with purely imaginary real-multiple argument. -/
private lemma norm_cexp_ofReal_mul_I_mul (a b : ℝ) :
    ‖Complex.exp (((a : ℂ) * (b : ℂ)) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I (a * b)

/-- The sine is the difference of its positive and negative parts. -/
private lemma sin_eq_max_sub_max_neg (y : ℝ) :
    Real.sin y = max (Real.sin y) 0 - max (-Real.sin y) 0 := by
  rcases le_total (Real.sin y) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-! ### (i) implies (ii): characteristic functions of the row sums -/

/-- Under vague convergence of the row laws off `0`, the row sums of every punctured test converge
in distribution to the Poisson integral. -/
lemma tendstoPunctured_implies_dist (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), f (ξ n j ω)) atTop
      (fun ω ↦ ∫ x, f x ∂η ω) (fun _ ↦ P) P₁ := by
  classical
  obtain ⟨Mf, hMf⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf
  have hX_meas : ∀ n, AEMeasurable (fun ω : Ω ↦ ∑ j : Fin (m n), f (ξ n j ω)) P := by
    intro n
    exact (Finset.measurable_sum _ fun j _ =>
      hf.continuous.measurable.comp (hnull.measurable n j)).aemeasurable
  have hchar : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j : Fin (m n), f (ξ n j ω))) t) atTop
        (𝓝 (charFun (P₁.map (fun ω ↦ ∫ x, f x ∂η ω)) t)) := by
    intro t
    let g1 : ℝ → ℝ := fun x ↦ 1 - Real.cos (t * f x)
    let g2 : ℝ → ℝ := fun x ↦ max (Real.sin (t * f x)) 0
    let g3 : ℝ → ℝ := fun x ↦ max (-Real.sin (t * f x)) 0
    have hg1_test : IsPuncturedTest g1 :=
      isPuncturedTest_mul_comp (φ := fun y : ℝ ↦ 1 - Real.cos y) hf t (by fun_prop)
        (by simp) (fun y ↦ by linarith [Real.cos_le_one y])
    have hg2_test : IsPuncturedTest g2 :=
      isPuncturedTest_mul_comp (φ := fun y : ℝ ↦ max (Real.sin y) 0) hf t
        (Real.continuous_sin.max continuous_const) (by simp) (fun y ↦ le_max_right _ _)
    have hg3_test : IsPuncturedTest g3 :=
      isPuncturedTest_mul_comp (φ := fun y : ℝ ↦ max (-Real.sin y) 0) hf t
        (Real.continuous_sin.neg.max continuous_const) (by simp) (fun y ↦ le_max_right _ _)
    have hg1i : Integrable g1 ν := integrable_of_puncturedTest_of_levy hν hg1_test
    have hg2i : Integrable g2 ν := integrable_of_puncturedTest_of_levy hν hg2_test
    have hg3i : Integrable g3 ν := integrable_of_puncturedTest_of_levy hν hg3_test
    let L : ℂ := ∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν
    have hL_int : Integrable (fun x : ℝ ↦ Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ν := by
      have hcomb : Integrable (fun x : ℝ ↦
          -(((g1 x : ℝ)) : ℂ) +
            Complex.I * (((g2 x : ℝ) : ℂ) - ((g3 x : ℝ) : ℂ))) ν := by
        have h1 : Integrable (fun x : ℝ ↦ -(((g1 x : ℝ)) : ℂ)) ν :=
          (Complex.ofRealCLM.integrable_comp hg1i).neg
        have h2 : Integrable (fun x : ℝ ↦ ((g2 x : ℝ) : ℂ) - ((g3 x : ℝ) : ℂ)) ν :=
          (Complex.ofRealCLM.integrable_comp hg2i).sub
            (Complex.ofRealCLM.integrable_comp hg3i)
        exact h1.add (h2.const_mul Complex.I)
      refine (integrable_congr (Eventually.of_forall fun x ↦ ?_)).mpr hcomb
      simpa [g1, g2, g3] using cexp_sub_one_eq_ofReal (t * f x)
    have hL_re : L.re = -∫ x, g1 x ∂ν := by
      dsimp [L]
      change RCLike.re (∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν) = _
      rw [← integral_re hL_int]
      have hpt : (fun x : ℝ ↦ RCLike.re (Complex.exp ((t * f x : ℝ) * Complex.I) - 1)) =
          fun x ↦ -(1 - Real.cos (t * f x)) := by
        funext x
        change (Complex.exp ((t * f x : ℝ) * Complex.I) - 1).re = _
        rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
        ring
      rw [hpt, integral_neg]
    have hL_im : L.im = ∫ x, g2 x ∂ν - ∫ x, g3 x ∂ν := by
      dsimp [L]
      change RCLike.im (∫ x, (Complex.exp ((t * f x : ℝ) * Complex.I) - 1) ∂ν) = _
      rw [← integral_im hL_int]
      have hpt : (fun x : ℝ ↦ RCLike.im (Complex.exp ((t * f x : ℝ) * Complex.I) - 1)) =
          fun x ↦ Real.sin (t * f x) := by
        funext x
        change (Complex.exp ((t * f x : ℝ) * Complex.I) - 1).im = _
        rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
        simp
      have hsin : (fun x : ℝ ↦ Real.sin (t * f x)) = fun x ↦ g2 x - g3 x := by
        funext x
        exact sin_eq_max_sub_max_neg (t * f x)
      rw [hpt, hsin]
      exact integral_sub hg2i hg3i
    -- sequence of row characteristic exponents
    let a : (n : ℕ) → Fin (m n) → ℂ := fun n j ↦
      ∫ ω, (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) ∂P
    have hmeas_cexp : ∀ (n : ℕ) (j : Fin (m n)), Measurable fun ω : Ω ↦
        Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1 := by
      intro n j
      have hcont : Continuous fun y : ℝ ↦ Complex.exp ((t * f y : ℝ) * Complex.I) - 1 :=
        (Complex.continuous_exp.comp ((continuous_ofReal.comp
          (continuous_const.mul hf.continuous)).mul continuous_const)).sub continuous_const
      exact hcont.measurable.comp (hnull.measurable n j)
    have hce_int : ∀ (n : ℕ) (j : Fin (m n)), Integrable (fun ω : Ω ↦
        Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) P := by
      intro n j
      refine Integrable.of_bound (hmeas_cexp n j).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ ?_)
      calc ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 2 := by simp [Complex.ofReal_mul, norm_cexp_ofReal_mul_I_mul]; norm_num
    have hre_a : ∀ (n : ℕ) (j : Fin (m n)), (a n j).re = -∫ ω, g1 (ξ n j ω) ∂P := by
      intro n j
      dsimp [a]
      change RCLike.re (∫ ω : Ω,
        (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) ∂P) = _
      rw [← integral_re (hce_int n j)]
      have hpt : (fun ω : Ω ↦ RCLike.re (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1)) =
          fun ω ↦ -(1 - Real.cos (t * f (ξ n j ω))) := by
        funext ω
        change (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1).re = _
        rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
        ring
      rw [hpt, integral_neg]
    have hg2_bdd : ∀ y : ℝ, |g2 y| ≤ 1 := by
      intro y
      rw [abs_of_nonneg (hg2_test.nonneg y)]
      exact max_le (Real.sin_le_one _) zero_le_one
    have hg3_bdd : ∀ y : ℝ, |g3 y| ≤ 1 := by
      intro y
      rw [abs_of_nonneg (hg3_test.nonneg y)]
      exact max_le (by linarith [Real.neg_one_le_sin (t * f y)]) zero_le_one
    have hg2_int_P : ∀ (n : ℕ) (j : Fin (m n)),
        Integrable (fun ω : Ω ↦ g2 (ξ n j ω)) P := by
      intro n j
      refine Integrable.of_bound (hg2_test.continuous.measurable.comp
        (hnull.measurable n j)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hg2_bdd _
    have hg3_int_P : ∀ (n : ℕ) (j : Fin (m n)),
        Integrable (fun ω : Ω ↦ g3 (ξ n j ω)) P := by
      intro n j
      refine Integrable.of_bound (hg3_test.continuous.measurable.comp
        (hnull.measurable n j)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hg3_bdd _
    have him_a : ∀ (n : ℕ) (j : Fin (m n)),
        (a n j).im = ∫ ω, g2 (ξ n j ω) ∂P - ∫ ω, g3 (ξ n j ω) ∂P := by
      intro n j
      dsimp [a]
      change RCLike.im (∫ ω : Ω,
        (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) ∂P) = _
      rw [← integral_im (hce_int n j)]
      have hpt : (fun ω : Ω ↦ RCLike.im (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1)) =
          fun ω ↦ Real.sin (t * f (ξ n j ω)) := by
        funext ω
        change (Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1).im = _
        rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
        simp
      have hsin : (fun ω : Ω ↦ Real.sin (t * f (ξ n j ω))) =
          fun ω ↦ g2 (ξ n j ω) - g3 (ξ n j ω) := by
        funext ω
        exact sin_eq_max_sub_max_neg (t * f (ξ n j ω))
      rw [hpt, hsin]
      exact integral_sub (hg2_int_P n j) (hg3_int_P n j)
    -- convergence of the sum of exponents
    have hsum_re : Tendsto (fun n ↦ (∑ j : Fin (m n), a n j).re) atTop (𝓝 L.re) := by
      have h1 : Tendsto (fun n ↦ ∫ x, g1 x ∂(∑ j : Fin (m n), P.map (ξ n j))) atTop
          (𝓝 (∫ x, g1 x ∂ν)) := tendsto_punctured_real_integral hA hν hg1_test
      have h1' : Tendsto (fun n ↦ ∑ j : Fin (m n), ∫ ω, g1 (ξ n j ω) ∂P) atTop
          (𝓝 (∫ x, g1 x ∂ν)) := by
        have hrow : ∀ n, (∑ j : Fin (m n), ∫ ω, g1 (ξ n j ω) ∂P) =
            ∫ x, g1 x ∂(∑ j : Fin (m n), P.map (ξ n j)) := fun n ↦
          (integral_puncturedTest_row_sum hnull hg1_test n).symm
        simpa [hrow] using h1
      have hneg := h1'.neg
      rw [hL_re]
      have hre_sum : ∀ n, (∑ j : Fin (m n), a n j).re =
          -∑ j : Fin (m n), ∫ ω, g1 (ξ n j ω) ∂P := by
        intro n
        have hre_map : (∑ j : Fin (m n), a n j).re =
            ∑ j : Fin (m n), (a n j).re := by
          change Complex.reCLM (∑ j : Fin (m n), a n j) =
            ∑ j : Fin (m n), Complex.reCLM (a n j)
          rw [map_sum]
        rw [hre_map]
        simp_rw [hre_a]
        rw [Finset.sum_neg_distrib]
      simpa [hre_sum] using hneg
    have hsum_im : Tendsto (fun n ↦ (∑ j : Fin (m n), a n j).im) atTop (𝓝 L.im) := by
      have h2 : Tendsto (fun n ↦ ∫ x, g2 x ∂(∑ j : Fin (m n), P.map (ξ n j))) atTop
          (𝓝 (∫ x, g2 x ∂ν)) := tendsto_punctured_real_integral hA hν hg2_test
      have h3 : Tendsto (fun n ↦ ∫ x, g3 x ∂(∑ j : Fin (m n), P.map (ξ n j))) atTop
          (𝓝 (∫ x, g3 x ∂ν)) := tendsto_punctured_real_integral hA hν hg3_test
      have h2' : Tendsto (fun n ↦ ∑ j : Fin (m n), ∫ ω, g2 (ξ n j ω) ∂P) atTop
          (𝓝 (∫ x, g2 x ∂ν)) := by
        have hrow : ∀ n, (∑ j : Fin (m n), ∫ ω, g2 (ξ n j ω) ∂P) =
            ∫ x, g2 x ∂(∑ j : Fin (m n), P.map (ξ n j)) := fun n ↦
          (integral_puncturedTest_row_sum hnull hg2_test n).symm
        simpa [hrow] using h2
      have h3' : Tendsto (fun n ↦ ∑ j : Fin (m n), ∫ ω, g3 (ξ n j ω) ∂P) atTop
          (𝓝 (∫ x, g3 x ∂ν)) := by
        have hrow : ∀ n, (∑ j : Fin (m n), ∫ ω, g3 (ξ n j ω) ∂P) =
            ∫ x, g3 x ∂(∑ j : Fin (m n), P.map (ξ n j)) := fun n ↦
          (integral_puncturedTest_row_sum hnull hg3_test n).symm
        simpa [hrow] using h3
      have hdiff := h2'.sub h3'
      rw [hL_im]
      have him_sum : ∀ n, (∑ j : Fin (m n), a n j).im =
          (∑ j : Fin (m n), ∫ ω, g2 (ξ n j ω) ∂P) -
            (∑ j : Fin (m n), ∫ ω, g3 (ξ n j ω) ∂P) := by
        intro n
        have him_map : (∑ j : Fin (m n), a n j).im =
            ∑ j : Fin (m n), (a n j).im := by
          change Complex.imCLM (∑ j : Fin (m n), a n j) =
            ∑ j : Fin (m n), Complex.imCLM (a n j)
          rw [map_sum]
        rw [him_map]
        simp_rw [him_a]
        rw [Finset.sum_sub_distrib]
      simpa [him_sum] using hdiff
    have hsum_complex : Tendsto (fun n ↦ ∑ j : Fin (m n), a n j) atTop (𝓝 L) := by
      have hprod := hsum_re.prodMk_nhds hsum_im
      have hconv : Tendsto (fun n ↦ Complex.equivRealProdCLM.symm
          ((∑ j : Fin (m n), a n j).re, (∑ j : Fin (m n), a n j).im)) atTop
          (𝓝 (Complex.equivRealProdCLM.symm (L.re, L.im))) :=
        (Complex.equivRealProdCLM.symm.continuous.tendsto (L.re, L.im)).comp hprod
      have hsum_eq' : ∀ n, Complex.equivRealProdCLM.symm
          ((∑ j : Fin (m n), (a n j).re), (∑ j : Fin (m n), (a n j).im)) =
          ∑ j : Fin (m n), a n j := by
        intro n
        rw [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_sum, Complex.ofReal_sum,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Complex.re_add_im (a n j)
      have hL_eq : Complex.equivRealProdCLM.symm (L.re, L.im) = L := by
        rw [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
      have hconv' : Tendsto (fun n ↦ Complex.equivRealProdCLM.symm
          ((∑ j : Fin (m n), (a n j).re), (∑ j : Fin (m n), (a n j).im))) atTop (𝓝 L) := by
        simpa [hL_eq] using hconv
      simpa [hsum_eq'] using hconv'
    -- size controls
    have hnorm_a_le : ∀ (n : ℕ) (j : Fin (m n)),
        ‖a n j‖ ≤ |t| * ∫ ω, |f (ξ n j ω)| ∂P := by
      intro n j
      have h1 : ‖a n j‖ ≤
          ∫ ω, ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖ ∂P := by
        dsimp [a]
        exact norm_integral_le_integral_norm _
      have hmeas_norm : Measurable fun ω : Ω ↦
          ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖ :=
        continuous_norm.measurable.comp (hmeas_cexp n j)
      have hmeas_tf : Measurable fun ω : Ω ↦ |t * f (ξ n j ω)| :=
        continuous_abs.measurable.comp
          (measurable_const.mul (hf.continuous.measurable.comp (hnull.measurable n j)))
      have hint1 : Integrable (fun ω : Ω ↦
          ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖) P :=
        Integrable.of_bound hmeas_norm.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖
              ≤ ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
                norm_sub_le _ _
            _ = 2 := by simp [Complex.ofReal_mul, norm_cexp_ofReal_mul_I_mul]; norm_num)
      have hint2 : Integrable (fun ω : Ω ↦ |t * f (ξ n j ω)|) P :=
        Integrable.of_bound hmeas_tf.aestronglyMeasurable (|t| * Mf)
          (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          gcongr
          exact hMf _)
      have h2 : ∫ ω, ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖ ∂P ≤
          ∫ ω, |t * f (ξ n j ω)| ∂P := by
        refine integral_mono hint1 hint2 fun ω ↦ ?_
        have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * f (ξ n j ω))
        simpa [mul_comm] using h
      have h3 : ∫ ω, |t * f (ξ n j ω)| ∂P = |t| * ∫ ω, |f (ξ n j ω)| ∂P := by
        simp_rw [abs_mul]
        rw [integral_const_mul]
      calc ‖a n j‖ ≤ ∫ ω, ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1‖ ∂P := h1
        _ ≤ ∫ ω, |t * f (ξ n j ω)| ∂P := h2
        _ = |t| * ∫ ω, |f (ξ n j ω)| ∂P := h3
    have hmax : Tendsto (fun n ↦ ⨆ j : Fin (m n), ‖a n j‖) atTop (𝓝 0) := by
      have hsup := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.tendsto_iSup_integral_puncturedTest hnull (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.abs hf)
      have hupper : Tendsto (fun n ↦ |t| * ⨆ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P)
          atTop (𝓝 0) := by
        simpa using hsup.const_mul |t|
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Eventually.of_forall fun n ↦ Real.iSup_nonneg fun j ↦ norm_nonneg _
      · filter_upwards with n
        have hsup_nonneg : 0 ≤ ⨆ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P :=
          Real.iSup_nonneg fun j ↦ integral_nonneg fun ω ↦ abs_nonneg _
        refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg (abs_nonneg t) hsup_nonneg)
        calc ‖a n j‖ ≤ |t| * ∫ ω, |f (ξ n j ω)| ∂P := hnorm_a_le n j
          _ ≤ |t| * ⨆ k : Fin (m n), ∫ ω, |f (ξ n k ω)| ∂P := by
                gcongr
                have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦
                    ∫ ω, |f (ξ n k ω)| ∂P) := (Set.finite_range _).bddAbove
                exact le_ciSup hbdd j
    have hbound : ∀ᶠ n in atTop,
        ∑ j : Fin (m n), ‖a n j‖ ≤ |t| * ((∫ x, |f x| ∂ν) + 1) := by
      have hrowabs : Tendsto (fun n ↦ ∫ x, |f x| ∂(∑ j : Fin (m n), P.map (ξ n j)))
          atTop (𝓝 (∫ x, |f x| ∂ν)) :=
        tendsto_punctured_real_integral hA hν (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.abs hf)
      have hconv : Tendsto (fun n ↦ ∑ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P) atTop
          (𝓝 (∫ x, |f x| ∂ν)) := by
        have hrow : ∀ n, (∑ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P) =
            ∫ x, |f x| ∂(∑ j : Fin (m n), P.map (ξ n j)) := fun n ↦
          (integral_puncturedTest_row_sum hnull
            (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.abs hf) n).symm
        simpa [hrow] using hrowabs
      have hev : ∀ᶠ n in atTop, ∑ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P ≤
          (∫ x, |f x| ∂ν) + 1 :=
        hconv.eventually (Iic_mem_nhds (by linarith))
      filter_upwards [hev] with n hn
      calc ∑ j : Fin (m n), ‖a n j‖
          ≤ ∑ j : Fin (m n), |t| * ∫ ω, |f (ξ n j ω)| ∂P :=
            Finset.sum_le_sum fun j _ ↦ hnorm_a_le n j
        _ = |t| * ∑ j : Fin (m n), ∫ ω, |f (ξ n j ω)| ∂P := by rw [Finset.mul_sum]
        _ ≤ |t| * ((∫ x, |f x| ∂ν) + 1) := by gcongr
    have hphi_int : ∀ (n : ℕ) (j : Fin (m n)), Integrable (fun ω : Ω ↦
        Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I)) P := by
      intro n j
      have hmeas : Measurable fun ω : Ω ↦
          Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) := by
        have hcont : Continuous fun y : ℝ ↦ Complex.exp ((t * f y : ℝ) * Complex.I) :=
          Complex.continuous_exp.comp ((continuous_ofReal.comp
            (continuous_const.mul hf.continuous)).mul continuous_const)
        exact hcont.measurable.comp (hnull.measurable n j)
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      simp [Complex.ofReal_mul, norm_cexp_ofReal_mul_I_mul]
    have hnorm_prod : ∀ᶠ n in atTop, ∀ j : Fin (m n), ‖1 + a n j‖ ≤ 1 := by
      filter_upwards with n j
      have ha_eq : a n j = (∫ ω : Ω,
          Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P) - 1 := by
        have hsub := integral_sub (hphi_int n j) (integrable_const (1 : ℂ))
        have h1 : ∫ ω : Ω, (1 : ℂ) ∂P = 1 := by simp
        dsimp [a]
        rw [show (fun ω : Ω ↦ Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) =
            fun ω ↦ Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - (1 : ℂ) from rfl]
        rw [hsub, h1]
      rw [show 1 + a n j = ∫ ω : Ω,
          Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P by rw [ha_eq]; ring]
      calc ‖∫ ω : Ω, Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P‖
          ≤ ∫ ω : Ω, ‖Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ = ∫ ω : Ω, (1 : ℝ) ∂P := by simp [Complex.ofReal_mul, norm_cexp_ofReal_mul_I_mul]
        _ = 1 := by simp
    have hnorm_exp : ∀ᶠ n in atTop, ∀ j : Fin (m n), ‖Complex.exp (a n j)‖ ≤ 1 := by
      filter_upwards with n j
      rw [Complex.norm_exp]
      have hle : (a n j).re ≤ 0 := by
        rw [hre_a n j]
        have hnn : 0 ≤ ∫ ω, g1 (ξ n j ω) ∂P :=
          integral_nonneg fun ω ↦ hg1_test.nonneg _
        linarith
      exact Real.exp_le_one_iff.mpr hle
    -- characteristic function of the row sums is a product
    have hrow_char : ∀ n : ℕ,
        charFun (P.map (fun ω ↦ ∑ j : Fin (m n), f (ξ n j ω))) t =
          ∏ j : Fin (m n), (1 + a n j) := by
      intro n
      have hrow_meas : Measurable (fun ω : Ω ↦ ∑ j : Fin (m n), f (ξ n j ω)) :=
        Finset.measurable_sum _ fun j _ ↦
          hf.continuous.measurable.comp (hnull.measurable n j)
      have hprod_int : ∫ ω : Ω,
          ∏ j : Fin (m n), Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P =
          ∏ j : Fin (m n), ∫ ω : Ω,
            Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P := by
        have hpsi_meas : ∀ j : Fin (m n), AEStronglyMeasurable
            (fun y : ℝ ↦ Complex.exp ((t * f y : ℝ) * Complex.I)) (P.map (ξ n j)) := by
          intro j
          have hcont : Continuous fun y : ℝ ↦ Complex.exp ((t * f y : ℝ) * Complex.I) :=
            Complex.continuous_exp.comp ((continuous_ofReal.comp
              (continuous_const.mul hf.continuous)).mul continuous_const)
          exact hcont.measurable.aestronglyMeasurable
        exact (hnull.iIndepFun_row n).integral_fun_prod_comp
          (fun j ↦ (hnull.measurable n j).aemeasurable) hpsi_meas
      have hchar_eq : charFun (P.map (fun ω ↦ ∑ j : Fin (m n), f (ξ n j ω))) t =
          ∫ ω : Ω, ∏ j : Fin (m n),
            Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P := by
        rw [charFun_apply_real]
        simp only [← Complex.ofReal_mul]
        have hcont : Continuous fun y : ℝ ↦ Complex.exp ((t * y : ℝ) * Complex.I) :=
          Complex.continuous_exp.comp ((continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)
        rw [integral_map hrow_meas.aemeasurable hcont.measurable.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards with ω
        have hsum_cast : ((t * (∑ j : Fin (m n), f (ξ n j ω)) : ℝ) : ℂ) * Complex.I =
            ∑ j : Fin (m n), ((t * f (ξ n j ω) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.ofReal_mul]
        rw [hsum_cast, Complex.exp_sum]
      rw [hchar_eq, hprod_int]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have ha_eq : a n j = (∫ ω : Ω,
          Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P) - 1 := by
        have hsub := integral_sub (hphi_int n j) (integrable_const (1 : ℂ))
        have h1 : ∫ ω : Ω, (1 : ℂ) ∂P = 1 := by simp
        dsimp [a]
        rw [show (fun ω : Ω ↦ Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - 1) =
            fun ω ↦ Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) - (1 : ℂ) from rfl]
        rw [hsub, h1]
      rw [show 1 + a n j = ∫ ω : Ω,
          Complex.exp ((t * f (ξ n j ω) : ℝ) * Complex.I) ∂P by rw [ha_eq]; ring]
    have hprod_tend := tendsto_prod_one_add (a := a) (L := L)
      (S := |t| * ((∫ x, |f x| ∂ν) + 1)) hsum_complex hmax hbound hnorm_prod hnorm_exp
    rw [charFun_poisson_integral_of_puncturedTest hη hν hf t]
    simpa [hrow_char, L] using hprod_tend
  exact TendstoInDistribution.of_tendsto_charFun hX_meas
    (aemeasurable_integral_poisson_of_puncturedTest hη hν hf) hchar

/-! ### (ii) implies (i): Laplace functional and Lemma 6.8 -/

/-- Convergence in distribution of the row sums of every punctured test implies vague convergence
of the row point processes off `0`. -/
lemma dist_implies_tendstoPunctured (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hB : ∀ f : ℝ → ℝ, IsPuncturedTest f →
      TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), f (ξ n j ω)) atTop
        (fun ω ↦ ∫ x, f x ∂η ω) (fun _ ↦ P) P₁) :
    TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν := by
  classical
  intro g hg
  obtain ⟨M0, hM0⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hg
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hg_le : ∀ x : ℝ, g x ≤ M := fun x ↦
    (le_abs_self (g x)).trans ((hM0 x).trans (le_max_left _ _))
  let ε : ℝ := 1 / (M + 1)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hεM : ε * M < 1 := by
    have hpos : 0 < M + 1 := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
    linarith
  have hpos : ∀ x : ℝ, 0 < 1 - ε * g x := by
    intro x
    have h1 : ε * g x ≤ ε * M := mul_le_mul_of_nonneg_left (hg_le x) hε.le
    linarith
  let h : ℝ → ℝ := fun x ↦ -Real.log (1 - ε * g x)
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := by
    intro x
    have hle1 : 1 - ε * g x ≤ 1 := by
      have h1 : 0 ≤ ε * g x := mul_nonneg hε.le (hg.nonneg x)
      linarith
    have hlog : Real.log (1 - ε * g x) ≤ 0 :=
      Real.log_nonpos (hpos x).le hle1
    dsimp [h]
    linarith
  have hh_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → h x = 0 := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simp [h, hzero x hx]
  have hh_cont : Continuous h := by
    have h1 : Continuous fun x : ℝ ↦ 1 - ε * g x :=
      continuous_const.sub (continuous_const.mul hg.continuous)
    exact (h1.log (fun x ↦ (hpos x).ne')).neg
  have hh_tend : ∃ l : ℝ, Tendsto h (cocompact ℝ) (𝓝 l) := by
    obtain ⟨l, hl⟩ := hg.tendsto_cocompact
    have hl_le : l ≤ M := by
      refine le_of_tendsto_of_tendsto hl tendsto_const_nhds ?_
      exact Eventually.of_forall hg_le
    have hl_pos : 0 < 1 - ε * l := by
      have h1 : ε * l ≤ ε * M := mul_le_mul_of_nonneg_left hl_le hε.le
      linarith
    have hcont1 : Continuous fun y : ℝ ↦ 1 - ε * y :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hcomp : Tendsto (fun x : ℝ ↦ 1 - ε * g x) (cocompact ℝ) (𝓝 (1 - ε * l)) :=
      (hcont1.tendsto l).comp hl
    have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 - ε * g x)) (cocompact ℝ)
        (𝓝 (Real.log (1 - ε * l))) :=
      (Real.continuousAt_log hl_pos.ne').tendsto.comp hcomp
    refine ⟨-Real.log (1 - ε * l), ?_⟩
    simpa [h] using hlog.neg
  have hh_test : IsPuncturedTest h :=
    { continuous := hh_cont
      nonneg := hh_nonneg
      eventually_eq_zero := by
        obtain ⟨δ, hδ, hzero⟩ := hh_zero
        rw [Metric.eventually_nhds_iff]
        exact ⟨δ, hδ, fun x hx ↦ by
          rw [Real.dist_eq, sub_zero] at hx
          exact hzero x hx⟩
      tendsto_cocompact := hh_tend }
  have hh_bdd : ∃ Mh : ℝ, ∀ x : ℝ, h x ≤ Mh := by
    refine ⟨-Real.log (1 - ε * M), fun x ↦ ?_⟩
    have hx_pos : 0 < 1 - ε * M := by
      have h1 : ε * M ≥ 0 := mul_nonneg hε.le hM
      linarith
    have hle : 1 - ε * M ≤ 1 - ε * g x := by
      have h1 : ε * g x ≤ ε * M := mul_le_mul_of_nonneg_left (hg_le x) hε.le
      linarith
    have hlog := Real.log_le_log hx_pos hle
    dsimp [h]
    linarith
  -- apply the distributional convergence to `h`
  have hdist := hB h hh_test
  let eh : BoundedContinuousFunction ℝ ℝ :=
    { toFun := fun y : ℝ ↦ Real.exp (-max y 0)
      continuous_toFun := by fun_prop
      map_bounded' := by
        refine ⟨2, fun x y ↦ ?_⟩
        have hx0 : 0 < Real.exp (-max x 0) := Real.exp_pos _
        have hx1 : Real.exp (-max x 0) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.mpr (le_max_right _ _)
        have hy0 : 0 < Real.exp (-max y 0) := Real.exp_pos _
        have hy1 : Real.exp (-max y 0) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.mpr (le_max_right _ _)
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith }
  have hexp_conv : Tendsto (fun n ↦ ∫ ω,
      Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-∫ x, h x ∂η ω) ∂P₁)) := by
    have hconv := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (E := ℝ) ℝ hdist.forall_aemeasurable hdist.aemeasurable_limit).mp hdist eh
    have h1 : (fun n ↦ ∫ ω, eh (∑ j : Fin (m n), h (ξ n j ω)) ∂P) =
        fun n ↦ ∫ ω, Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) ∂P := by
      funext n
      apply integral_congr_ae
      filter_upwards with ω
      have hnn : 0 ≤ ∑ j : Fin (m n), h (ξ n j ω) :=
        Finset.sum_nonneg fun j _ ↦ hh_nonneg _
      simp [eh, max_eq_left hnn]
    have h2 : ∫ ω, eh (∫ x, h x ∂η ω) ∂P₁ =
        ∫ ω, Real.exp (-∫ x, h x ∂η ω) ∂P₁ := by
      apply integral_congr_ae
      filter_upwards with ω
      have hnn : 0 ≤ ∫ x, h x ∂η ω := integral_nonneg fun x ↦ hh_nonneg x
      simp [eh, max_eq_left hnn]
    rw [h1, h2] at hconv
    exact hconv
  let E : (n : ℕ) → Fin (m n) → ℝ := fun n j ↦ ∫ ω, g (ξ n j ω) ∂P
  have hE_nonneg : ∀ (n : ℕ) (j : Fin (m n)), 0 ≤ E n j :=
    fun n j ↦ integral_nonneg fun ω ↦ hg.nonneg _
  have hterm : ∀ (n : ℕ) (j : Fin (m n)),
      ∫ ω, Real.exp (-h (ξ n j ω)) ∂P = 1 - ε * E n j := by
    intro n j
    have hmeas : Measurable fun ω : Ω ↦ g (ξ n j ω) :=
      hg.continuous.measurable.comp (hnull.measurable n j)
    have hint_g : Integrable (fun ω : Ω ↦ g (ξ n j ω)) P := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
      exact hg_le _
    have h_exp_eq : (fun ω : Ω ↦ Real.exp (-h (ξ n j ω))) =
        fun ω ↦ 1 - ε * g (ξ n j ω) := by
      funext ω
      dsimp [h]
      rw [neg_neg, Real.exp_log (hpos (ξ n j ω))]
    rw [h_exp_eq]
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_g.const_mul ε),
      integral_const_mul]
    simp [E]
  have hprod_eq : ∀ n : ℕ, ∫ ω, Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) ∂P =
      ∏ j : Fin (m n), (1 - ε * E n j) := by
    intro n
    have h_exp_prod : ∀ ω : Ω, Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) =
        ∏ j : Fin (m n), Real.exp (-h (ξ n j ω)) := by
      intro ω
      rw [← Finset.sum_neg_distrib]
      simpa using Real.exp_sum Finset.univ
        (fun j : Fin (m n) ↦ -h (ξ n j ω))
    calc ∫ ω, Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) ∂P
        = ∫ ω, ∏ j : Fin (m n), Real.exp (-h (ξ n j ω)) ∂P := by
            apply integral_congr_ae
            filter_upwards with ω
            exact h_exp_prod ω
      _ = ∏ j : Fin (m n), ∫ ω, Real.exp (-h (ξ n j ω)) ∂P := by
            have hmeas : ∀ j : Fin (m n), AEStronglyMeasurable
                (fun y : ℝ ↦ Real.exp (-h y)) (P.map (ξ n j)) := fun j ↦
              (Real.continuous_exp.comp (continuous_neg.comp hh_cont)).measurable.aestronglyMeasurable
            exact (hnull.iIndepFun_row n).integral_fun_prod_comp
              (fun j ↦ (hnull.measurable n j).aemeasurable) hmeas
      _ = ∏ j : Fin (m n), (1 - ε * E n j) := by
            refine Finset.prod_congr rfl fun j _ ↦ hterm n j
  -- formula for the Poisson Laplace transform
  let A : Set ℝ := {x | g x ≠ 0}
  have hAmeas : MeasurableSet A :=
    hg.continuous.measurable ((measurableSet_singleton (0 : ℝ)).compl)
  have hνA : ν A ≠ ∞ := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
    have hsub : A ⊆ {x : ℝ | δ ≤ |x|} := by
      intro x hx
      by_contra hx'
      have hx'' : |x| < δ := lt_of_not_ge hx'
      exact hx (hzero x hx'')
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hδ
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hRHS : ∫ ω, Real.exp (-∫ x, h x ∂η ω) ∂P₁ = Real.exp (-ε * ∫ x, g x ∂ν) := by
    have hlap := integral_exp_neg_poisson_bounded hη hAmeas hνA hh_cont.measurable
      hh_nonneg hh_bdd
    have h_intA : ∀ ω : Ω₁, ∫ x in A, h x ∂η ω = ∫ x, h x ∂η ω :=
      fun ω ↦ setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        have hx0 : g x = 0 := by by_contra h; exact hx h
        simp [h, hx0])
    have hνA_eq : ∫ x in A, (1 - Real.exp (-h x)) ∂ν = ε * ∫ x, g x ∂ν := by
      have hpt : ∀ x : ℝ, 1 - Real.exp (-h x) = ε * g x := by
        intro x
        dsimp [h]
        rw [neg_neg, Real.exp_log (hpos x)]
        ring
      calc ∫ x in A, (1 - Real.exp (-h x)) ∂ν
          = ∫ x in A, ε * g x ∂ν := by
              apply setIntegral_congr_fun hAmeas
              intro x _
              exact hpt x
        _ = ∫ x, ε * g x ∂ν := by
              rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) (s := A)
                (f := fun x : ℝ ↦ ε * g x) (fun x hx ↦ by
                  have hx0 : g x = 0 := by by_contra h; exact hx h
                  simp [hx0])]
        _ = ε * ∫ x, g x ∂ν := integral_const_mul _ _
    have h1 : ∫ ω, Real.exp (-∫ x in A, h x ∂η ω) ∂P₁ =
        ∫ ω, Real.exp (-∫ x, h x ∂η ω) ∂P₁ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [h_intA ω]
    rw [← h1, hlap, hνA_eq]
    simp [neg_mul]
  -- Lemma 6.8: product convergence implies tail-sum convergence
  let c : (n : ℕ) → Fin (m n) → ℝ≥0 := fun n j ↦
    ⟨ε * E n j, mul_nonneg hε.le (hE_nonneg n j)⟩
  have hc_val : ∀ (n : ℕ) (j : Fin (m n)), (c n j : ℝ≥0∞) = ENNReal.ofReal (ε * E n j) := by
    intro n j
    have hnn : 0 ≤ ε * E n j := mul_nonneg hε.le (hE_nonneg n j)
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    congr 1
  have hsupE := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.tendsto_iSup_integral_puncturedTest hnull hg
  have hsupε : Tendsto (fun n ↦ ε * ⨆ j : Fin (m n), E n j) atTop (𝓝 0) := by
    simpa using hsupE.const_mul ε
  have hsup_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (ε * ⨆ j : Fin (m n), E n j))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hsupε
  have hnull_c : Tendsto (fun n ↦ ⨆ j : Fin (m n), min (c n j : ℝ≥0∞) 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup_ofReal ?_ ?_
    · exact Eventually.of_forall fun n ↦ zero_le
    · filter_upwards with n
      refine iSup_le fun j ↦ ?_
      have hE_le : E n j ≤ ⨆ k : Fin (m n), E n k := by
        have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦ E n k) :=
          (Set.finite_range _).bddAbove
        exact le_ciSup hbdd j
      have hc_le : min (c n j : ℝ≥0∞) 1 ≤ (c n j : ℝ≥0∞) := min_le_left _ _
      rw [hc_val n j] at hc_le ⊢
      exact hc_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE_le hε.le))
  have hprod_conv : Tendsto (fun n ↦ ∏ j : Fin (m n), (1 - ε * E n j)) atTop
      (𝓝 (Real.exp (-ε * ∫ x, g x ∂ν))) := by
    rw [hRHS] at hexp_conv
    have hfun : (fun n ↦ ∏ j : Fin (m n), (1 - ε * E n j)) =
        fun n ↦ ∫ ω, Real.exp (-(∑ j : Fin (m n), h (ξ n j ω))) ∂P := by
      funext n
      exact (hprod_eq n).symm
    simpa [hfun] using hexp_conv
  have hlim_exp : ENNReal.expNeg (ENNReal.ofReal (ε * ∫ x, g x ∂ν)) =
      Real.exp (-ε * ∫ x, g x ∂ν) := by
    rw [ENNReal.expNeg]
    have hnn : 0 ≤ ε * ∫ x, g x ∂ν :=
      mul_nonneg hε.le (integral_nonneg fun ω ↦ hg.nonneg _)
    simp [ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn, neg_mul]
  have hprod_tend_c : Tendsto (fun n ↦ ∏' j : Fin (m n), (1 - (c n j : ℝ))) atTop
      (𝓝 (ENNReal.expNeg (ENNReal.ofReal (ε * ∫ x, g x ∂ν)))) := by
    have hfun : (fun n ↦ ∏' j : Fin (m n), (1 - (c n j : ℝ))) =
        fun n ↦ ∏ j : Fin (m n), (1 - ε * E n j) := by
      funext n
      rw [tprod_fintype]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
    rw [hfun, hlim_exp]
    exact hprod_conv
  have hsum_c : Tendsto (fun n ↦ ∑' j : Fin (m n), (c n j : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (ε * ∫ x, g x ∂ν))) :=
    (Kallenberg.tendsto_tprod_one_sub_iff_tendsto_tsum c hnull_c
      (ENNReal.ofReal (ε * ∫ x, g x ∂ν))).mp hprod_tend_c
  have hsumE : Tendsto (fun n ↦ ∑ j : Fin (m n), E n j) atTop
      (𝓝 (∫ x, g x ∂ν)) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hsum_c
    have hto' : Tendsto (fun n ↦ ε * ∑ j : Fin (m n), E n j) atTop
        (𝓝 (ε * ∫ x, g x ∂ν)) := by
      have hrew : ∀ n, (∑' j : Fin (m n), (c n j : ℝ≥0∞)).toReal =
          ε * ∑ j : Fin (m n), E n j := by
        intro n
        rw [tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ ENNReal.coe_ne_top)]
        have hterm : ∀ j : Fin (m n), (c n j : ℝ≥0∞).toReal = ε * E n j := by
          intro j
          rw [hc_val n j, ENNReal.toReal_ofReal (mul_nonneg hε.le (hE_nonneg n j))]
        simp_rw [hterm]
        rw [Finset.mul_sum]
      have hlim : (ENNReal.ofReal (ε * ∫ x, g x ∂ν)).toReal = ε * ∫ x, g x ∂ν :=
        ENNReal.toReal_ofReal (mul_nonneg hε.le (integral_nonneg fun ω ↦ hg.nonneg _))
      have hfun : (fun n ↦ (∑' j : Fin (m n), (c n j : ℝ≥0∞)).toReal) =
          fun n ↦ ε * ∑ j : Fin (m n), E n j := by
        funext n
        exact hrew n
      rw [← hfun, ← hlim]
      exact hto
    have hdiv := hto'.const_mul ε⁻¹
    have hfun : (fun n ↦ ε⁻¹ * (ε * ∑ j : Fin (m n), E n j)) =
        fun n ↦ ∑ j : Fin (m n), E n j := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have hlim : ε⁻¹ * (ε * ∫ x, g x ∂ν) = ∫ x, g x ∂ν := by
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    simpa [hfun, hlim] using hdiv
  -- come back to real and lintegrals
  have hconv_real : Tendsto (fun n ↦ ∫ x, g x ∂(∑ j : Fin (m n), P.map (ξ n j)))
      atTop (𝓝 (∫ x, g x ∂ν)) := by
    have hrow : ∀ n, ∫ x, g x ∂(∑ j : Fin (m n), P.map (ξ n j)) =
        ∑ j : Fin (m n), E n j := fun n ↦ integral_puncturedTest_row_sum hnull hg n
    simpa [hrow] using hsumE
  have hofReal := ENNReal.tendsto_ofReal hconv_real
  have hint_eq : ∀ n, ENNReal.ofReal (∫ x, g x ∂(∑ j : Fin (m n), P.map (ξ n j))) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂(∑ j : Fin (m n), P.map (ξ n j)) := by
    intro n
    have hint : Integrable g (∑ j : Fin (m n), P.map (ξ n j)) := by
      rw [integrable_finsetSum_measure]
      intro j _
      refine Integrable.of_bound hg.continuous.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hM0 x).trans (le_max_left _ _)
    exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg.nonneg)
  have hν_eq : ENNReal.ofReal (∫ x, g x ∂ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_of_puncturedTest_of_levy hν hg)
      (Eventually.of_forall hg.nonneg)
  simpa [hint_eq, hν_eq] using hofReal

/-! ### Pure atomicity of Poisson processes on sets of finite intensity -/

/-- On a set of finite intensity, a Poisson process takes almost surely natural-number values. -/
lemma ae_poisson_apply_mem_range_natCast {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞) :
    ∀ᵐ ω ∂P, η ω C ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
  have hlaw := h.hasLaw_apply C hC hνC
  let r : ℝ≥0 := (ν C).toNNReal
  have hmeas : MeasurableSet {x : ℝ≥0∞ | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} :=
    (Set.countable_range _).measurableSet.compl
  have hzero : ((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞))
      {x : ℝ≥0∞ | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} = 0 := by
    rw [Measure.map_apply measurable_from_nat hmeas]
    have hempty : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹'
        {x : ℝ≥0∞ | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} = ∅ := by
      ext n
      simp
    rw [hempty, measure_empty]
  have hPzero := hlaw.measure_eq (p := fun x : ℝ≥0∞ ↦ x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)) hmeas
  rw [ae_iff]
  exact hPzero.trans hzero

/-- On a measurable set of finite intensity, a Poisson process with positive total mass has an
atom almost surely. -/
lemma ae_poisson_has_atom_of_pos {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {B : Set ℝ} (hB : MeasurableSet B) (hνB : ν B ≠ ∞) :
    ∀ᵐ ω ∂P, 0 < η ω B → ∃ y : ℝ, y ∈ B ∧ 0 < η ω {y} := by
  classical
  let R : ℚ × ℚ → Set ℝ := fun p ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)
  have hRmeas : ∀ p : ℚ × ℚ, MeasurableSet (R p) := fun p ↦ isOpen_Ioo.measurableSet
  have hnat_ae : ∀ p : ℚ × ℚ, ∀ᵐ ω ∂P,
      η ω (R p ∩ B) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
    intro p
    have hsub : R p ∩ B ⊆ B := Set.inter_subset_right
    have hνfin : ν (R p ∩ B) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (lt_top_iff_ne_top.mpr hνB))
    exact ae_poisson_apply_mem_range_natCast hη ((hRmeas p).inter hB) hνfin
  filter_upwards [ae_poisson_apply_lt_top hη hB hνB, ae_all_iff.mpr hnat_ae] with ω hBfin hnat
  intro hpos
  have hzero_interval : ∀ x ∈ B, η ω {x} = 0 →
      ∃ p : ℚ × ℚ, x ∈ R p ∧ η ω (R p ∩ B) = 0 := by
    intro x hxB hxatom
    obtain ⟨u, hu_mono, hu_lt, hu_tend⟩ := Real.exists_seq_rat_strictMono_tendsto x
    obtain ⟨v, hv_anti, hv_gt, hv_tend⟩ := Real.exists_seq_rat_strictAnti_tendsto x
    let s : ℕ → Set ℝ := fun n ↦ R (u n, v n) ∩ B
    have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
      (hRmeas (u n, v n)).inter hB
    have hs_anti : Antitone s := by
      intro m n hmn y hy
      rcases hy with ⟨hyI, hyB⟩
      refine ⟨⟨?_, ?_⟩, hyB⟩
      · refine lt_of_le_of_lt ?_ hyI.1
        exact_mod_cast hu_mono.monotone hmn
      · refine lt_of_lt_of_le hyI.2 ?_
        exact_mod_cast hv_anti.antitone hmn
    have hInter : (⋂ n : ℕ, s n) = {x} := by
      ext y
      constructor
      · intro hy
        have hy_int : ∀ n, u n < y ∧ y < v n := fun n ↦ (Set.mem_iInter.mp hy n).1
        have hyB : y ∈ B := (Set.mem_iInter.mp hy 0).2
        have hyeq : y = x := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hev := hu_tend.eventually (isOpen_Ioi.mem_nhds hlt)
            obtain ⟨n, hn⟩ := hev.exists
            linarith [(hy_int n).1]
          · have hev := hv_tend.eventually (isOpen_Iio.mem_nhds hgt)
            obtain ⟨n, hn⟩ := hev.exists
            linarith [(hy_int n).2]
        simp [hyeq]
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact Set.mem_iInter.mpr fun n ↦ ⟨⟨hu_lt n, hv_gt n⟩, hxB⟩
    have hfin0 : η ω (s 0) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBfin)
    have htend := tendsto_measure_iInter_atTop (μ := η ω) (s := s)
      (fun n ↦ (hs_meas n).nullMeasurableSet) hs_anti ⟨0, hfin0⟩
    rw [hInter, hxatom] at htend
    have hev : ∀ᶠ n in atTop, η ω (s n) = 0 := by
      filter_upwards [htend.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))]
        with n hn
      have hn' : η ω (R (u n, v n) ∩ B) < 1 := by simpa [s] using hn
      rcases hnat (u n, v n) with ⟨k, hk⟩
      rw [← hk] at hn'
      have hk0 : k = 0 := by
        by_contra hkne
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkne
        have hk1' : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk1
        exact (not_le.mpr hn') hk1'
      have hzero : η ω (R (u n, v n) ∩ B) = 0 := by
        rw [← hk, hk0]
        simp
      simpa [s] using hzero
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨(u n, v n), ⟨hu_lt n, hv_gt n⟩, hn⟩
  by_contra hno
  have hsub : B \ {y : ℝ | y ∈ B ∧ 0 < η ω {y}} ⊆
      ⋃ p : {p : ℚ × ℚ // η ω (R p ∩ B) = 0}, (R p.1 ∩ B) := by
    intro x hx
    have hxB : x ∈ B := hx.1
    have hxatom : η ω {x} = 0 := by
      have hnot : ¬ 0 < η ω {x} := fun h ↦ hx.2 ⟨hxB, h⟩
      exact le_zero_iff.mp (not_lt.mp hnot)
    obtain ⟨p, hxp, hp0⟩ := hzero_interval x hxB hxatom
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hxp, hxB⟩
  have hsubB : B ⊆ ⋃ p : {p : ℚ × ℚ // η ω (R p ∩ B) = 0}, (R p.1 ∩ B) := by
    intro x hx
    exact hsub ⟨hx, fun h ↦ hno ⟨x, hx, h.2⟩⟩
  have hunion0 : η ω (⋃ p : {p : ℚ × ℚ // η ω (R p ∩ B) = 0}, (R p.1 ∩ B)) = 0 :=
    measure_iUnion_null fun p ↦ p.2
  have hzeroB : η ω B = 0 := le_antisymm
    (le_trans (measure_mono hsubB) (le_of_eq hunion0)) zero_le
  exact hpos.ne' hzeroB

/-! ### Thresholds and distribution functions of the row maxima -/

/-- A sequence of natural-valued extended nonnegative reals tending to zero is eventually zero. -/
private lemma eventually_eq_zero_of_tendsto_zero_of_nat {u : ℕ → ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 0))
    (hnat : ∀ n, u n ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)) :
    ∀ᶠ n in atTop, u n = 0 := by
  filter_upwards [hu.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))]
    with n hn
  rcases hnat n with ⟨k, hk⟩
  rw [← hk] at hn ⊢
  have hk0 : k = 0 := by
    by_contra hkne
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkne
    have hk1' : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk1
    exact (not_le.mpr hn) hk1'
  rw [hk0]
  simp

/-- Almost surely the atoms of a Poisson process above `0` are bounded above. -/
lemma ae_bddAbove_poisson_atoms {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) :
    ∀ᵐ ω ∂P, BddAbove {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} := by
  classical
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioi (n + 1 : ℝ)
  have hSmeas : ∀ n, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioi
  have hSfin : ∀ n, ν (S n) ≠ ∞ := by
    intro n
    have hsub : S n ⊆ {x : ℝ | (n + 1 : ℝ) ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by positivity : (0 : ℝ) < n + 1)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hnat_ae : ∀ n, ∀ᵐ ω ∂P, η ω (S n) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := fun n ↦
    ae_poisson_apply_mem_range_natCast hη (hSmeas n) (hSfin n)
  filter_upwards [ae_poisson_apply_lt_top hη (hSmeas 0) (hSfin 0),
    ae_all_iff.mpr hnat_ae] with ω hfin0 hnat
  have hanti : Antitone S := by
    intro m n hmn x hx
    exact lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hmn 1) hx
  have hInter : (⋂ n, S n) = ∅ := by
    ext y
    simp only [Set.mem_iInter, S, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨N, hN⟩ := exists_nat_gt y
    have h1 : y < (N : ℝ) := hN
    have h2 : (N : ℝ) + 1 < y := h N
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := η ω) (s := S)
    (fun n ↦ (hSmeas n).nullMeasurableSet) hanti ⟨0, ne_of_lt hfin0⟩
  rw [hInter, measure_empty] at htend
  have htend' : Tendsto (fun n ↦ η ω (S n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using htend
  obtain ⟨n, hn⟩ := (eventually_eq_zero_of_tendsto_zero_of_nat htend' hnat).exists
  refine ⟨(n + 1 : ℝ), fun y hy ↦ ?_⟩
  by_contra hle
  have hyS : y ∈ S n := lt_of_not_ge hle
  have hsub : ({y} : Set ℝ) ⊆ S n := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hyS
  have : η ω {y} ≤ η ω (S n) := measure_mono hsub
  rw [hn] at this
  exact (ne_of_gt hy.2) (le_antisymm this zero_le)

/-- Almost surely the negative atoms of a Poisson process are bounded below, hence the reflected
atoms are bounded above. -/
lemma ae_bddAbove_poisson_neg_atoms {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) :
    ∀ᵐ ω ∂P, BddAbove {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} := by
  classical
  let T : ℕ → Set ℝ := fun n ↦ Set.Iio (-(n + 1 : ℝ))
  have hTmeas : ∀ n, MeasurableSet (T n) := fun _ ↦ measurableSet_Iio
  have hTfin : ∀ n, ν (T n) ≠ ∞ := by
    intro n
    have hsub : T n ⊆ {x : ℝ | (n + 1 : ℝ) ≤ |x|} := by
      intro x hx
      have hneg : x < 0 := lt_of_lt_of_le hx (by
        have : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
        linarith)
      change (n + 1 : ℝ) ≤ |x|
      have hx' : x < -((n : ℝ) + 1) := by simpa [T] using hx
      rw [abs_of_neg hneg]
      linarith
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by positivity : (0 : ℝ) < n + 1)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hnat_ae : ∀ n, ∀ᵐ ω ∂P, η ω (T n) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := fun n ↦
    ae_poisson_apply_mem_range_natCast hη (hTmeas n) (hTfin n)
  filter_upwards [ae_poisson_apply_lt_top hη (hTmeas 0) (hTfin 0),
    ae_all_iff.mpr hnat_ae] with ω hfin0 hnat
  have hanti : Antitone T := by
    intro m n hmn x hx
    change x < -(n + 1 : ℝ) at hx
    change x < -(m + 1 : ℝ)
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have hInter : (⋂ n, T n) = ∅ := by
    ext y
    simp only [Set.mem_iInter, T, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨N, hN⟩ := exists_nat_gt (-y)
    have h1 : -(N : ℝ) < y := by linarith
    have h2 : y < -((N : ℝ) + 1) := h N
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := η ω) (s := T)
    (fun n ↦ (hTmeas n).nullMeasurableSet) hanti ⟨0, ne_of_lt hfin0⟩
  rw [hInter, measure_empty] at htend
  have htend' : Tendsto (fun n ↦ η ω (T n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using htend
  obtain ⟨n, hn⟩ := (eventually_eq_zero_of_tendsto_zero_of_nat htend' hnat).exists
  refine ⟨(n + 1 : ℝ), fun y hy ↦ ?_⟩
  by_contra hle
  have hyT : -y ∈ T n := by
    simp only [T, Set.mem_Iio]
    linarith [not_le.mp hle]
  have hsub : ({-y} : Set ℝ) ⊆ T n := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hyT
  have : η ω {-y} ≤ η ω (T n) := measure_mono hsub
  rw [hn] at this
  exact (ne_of_gt hy.2) (le_antisymm this zero_le)

/-- Distribution function of the largest nonnegative atom of a Poisson process. -/
lemma measureReal_sSup_atoms_le {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {t : ℝ} (ht : 0 < t) :
    P.real {ω | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} ≤ t} =
      Real.exp (-(ν (Set.Ioi t)).toReal) := by
  classical
  have hIoi_meas : MeasurableSet (Set.Ioi t) := measurableSet_Ioi
  have hνIoi : ν (Set.Ioi t) ≠ ∞ := by
    have hsub : Set.Ioi t ⊆ {x : ℝ | t ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν ht
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hbdd := ae_bddAbove_poisson_atoms hη hν
  have hatom := ae_poisson_has_atom_of_pos hη hIoi_meas hνIoi
  have hiff : ∀ᵐ ω ∂P, (sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} ≤ t) ↔
      η ω (Set.Ioi t) = 0 := by
    filter_upwards [hbdd, hatom] with ω hωbdd hωatom
    constructor
    · intro hM
      by_contra hne
      have hpos : 0 < η ω (Set.Ioi t) := lt_of_le_of_ne zero_le (Ne.symm hne)
      obtain ⟨y, hyt, hyatom⟩ := hωatom hpos
      have hyt' : t < y := by simpa using hyt
      have hyS : y ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} :=
        ⟨le_of_lt (lt_trans ht hyt'), hyatom⟩
      have hle : y ≤ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} := le_csSup hωbdd hyS
      linarith
    · intro hzero
      refine Real.sSup_le (fun y hy => ?_) ht.le
      by_contra hlt
      have hyIoi : y ∈ Set.Ioi t := lt_of_not_ge hlt
      have hypos : 0 < η ω {y} := hy.2
      have hle : η ω {y} ≤ η ω (Set.Ioi t) :=
        measure_mono (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hyIoi)
      rw [hzero] at hle
      exact (ne_of_gt hypos) (le_antisymm hle zero_le)
  have heq : P.real {ω | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} ≤ t} =
      P.real {ω | η ω (Set.Ioi t) = 0} :=
    measureReal_congr (hiff.mono fun ω hω => by simpa using hω)
  rw [heq]
  let r : ℝ≥0 := (ν (Set.Ioi t)).toNNReal
  have hlaw := hη.hasLaw_apply (Set.Ioi t) hIoi_meas hνIoi
  have hlaw_real := hlaw.measureReal_eq (p := fun z : ℝ≥0∞ ↦ z = 0)
    (measurableSet_singleton (0 : ℝ≥0∞))
  rw [hlaw_real]
  have hmap : (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure r)).real
      {z : ℝ≥0∞ | z = 0} = Real.exp (-(r : ℝ)) := by
    change (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure r)).real {0} =
      Real.exp (-(r : ℝ))
    rw [map_measureReal_apply (μ := poissonMeasure r) (f := fun n : ℕ ↦ (n : ℝ≥0∞))
      measurable_from_nat (measurableSet_singleton (0 : ℝ≥0∞))]
    have hpre : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by
      ext n
      simp
    rw [hpre, poissonMeasure_real_singleton r 0]
    simp
  rw [hmap]
  congr 1

/-- Distribution function of the largest reflected nonnegative atom of a Poisson process. -/
lemma measureReal_sSup_neg_atoms_le {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {t : ℝ} (ht : 0 < t) :
    P.real {ω | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} ≤ t} =
      Real.exp (-(ν (Set.Iio (-t))).toReal) := by
  classical
  have hIio_meas : MeasurableSet (Set.Iio (-t)) := measurableSet_Iio
  have hνIio : ν (Set.Iio (-t)) ≠ ∞ := by
    have hsub : Set.Iio (-t) ⊆ {x : ℝ | t ≤ |x|} := by
      intro x hx
      have hx' : x < -t := hx
      have hneg : x < 0 := by linarith
      change t ≤ |x|
      rw [abs_of_neg hneg]
      linarith
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν ht
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hbdd := ae_bddAbove_poisson_neg_atoms hη hν
  have hatom := ae_poisson_has_atom_of_pos hη hIio_meas hνIio
  have hiff : ∀ᵐ ω ∂P, (sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} ≤ t) ↔
      η ω (Set.Iio (-t)) = 0 := by
    filter_upwards [hbdd, hatom] with ω hωbdd hωatom
    constructor
    · intro hM
      by_contra hne
      have hpos : 0 < η ω (Set.Iio (-t)) := lt_of_le_of_ne zero_le (Ne.symm hne)
      obtain ⟨x, hxt, hxatom⟩ := hωatom hpos
      have hxt' : x < -t := by simpa using hxt
      have hyS : -x ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} := by
        refine ⟨by linarith, ?_⟩
        simpa using hxatom
      have hle : -x ≤ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} := le_csSup hωbdd hyS
      linarith
    · intro hzero
      refine Real.sSup_le (fun y hy => ?_) ht.le
      by_contra hlt
      have hypos : 0 < η ω {-y} := hy.2
      have hmem : -y ∈ Set.Iio (-t) := by
        change -y < -t
        linarith [not_le.mp hlt]
      have hle : η ω {-y} ≤ η ω (Set.Iio (-t)) :=
        measure_mono (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hmem)
      rw [hzero] at hle
      exact (ne_of_gt hypos) (le_antisymm hle zero_le)
  have heq : P.real {ω | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} ≤ t} =
      P.real {ω | η ω (Set.Iio (-t)) = 0} :=
    measureReal_congr (hiff.mono fun ω hω => by simpa using hω)
  rw [heq]
  let r : ℝ≥0 := (ν (Set.Iio (-t))).toNNReal
  have hlaw := hη.hasLaw_apply (Set.Iio (-t)) hIio_meas hνIio
  have hlaw_real := hlaw.measureReal_eq (p := fun z : ℝ≥0∞ ↦ z = 0)
    (measurableSet_singleton (0 : ℝ≥0∞))
  rw [hlaw_real]
  have hmap : (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure r)).real
      {z : ℝ≥0∞ | z = 0} = Real.exp (-(r : ℝ)) := by
    change (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure r)).real {0} =
      Real.exp (-(r : ℝ))
    rw [map_measureReal_apply (μ := poissonMeasure r) (f := fun n : ℕ ↦ (n : ℝ≥0∞))
      measurable_from_nat (measurableSet_singleton (0 : ℝ≥0∞))]
    have hpre : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by
      ext n
      simp
    rw [hpre, poissonMeasure_real_singleton r 0]
    simp
  rw [hmap]
  congr 1

/-- The largest nonnegative atom of a Poisson process is almost everywhere measurable. -/
lemma aemeasurable_sSup_poisson_atoms {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) :
    AEMeasurable (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}) P := by
  classical
  let F : ℚ → Ω → ℝ := fun q ω ↦
    if 0 < (q : ℝ) then
      (if 0 < η ω (Set.Ioi (q : ℝ)) then (q : ℝ) else 0)
    else 0
  have hF_meas : ∀ q : ℚ, Measurable (F q) := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hmeas_coe : Measurable fun ω : Ω ↦ η ω (Set.Ioi (q : ℝ)) :=
        (Measure.measurable_coe measurableSet_Ioi).comp hη.measurable
      have hpred : MeasurableSet {ω : Ω | 0 < η ω (Set.Ioi (q : ℝ))} :=
        measurableSet_lt measurable_const hmeas_coe
      have hfun : F q = fun ω ↦ if 0 < η ω (Set.Ioi (q : ℝ)) then (q : ℝ) else 0 := by
        funext ω
        dsimp [F]
        rw [ite_eq_left hq]
      rw [hfun]
      exact Measurable.ite hpred measurable_const measurable_const
    · have hfun : F q = fun _ : Ω ↦ (0 : ℝ) := by
        funext ω
        dsimp [F]
        rw [ite_eq_right hq]
      rw [hfun]
      exact measurable_const
  have hmeas_iSup : AEMeasurable (fun ω ↦ ⨆ q : ℚ, F q ω) P :=
    (Measurable.iSup hF_meas).aemeasurable
  have hbdd := ae_bddAbove_poisson_atoms hη hν
  have hq_atom : ∀ q : ℚ, ∀ᵐ ω ∂P, 0 < (q : ℝ) →
      (0 < η ω (Set.Ioi (q : ℝ)) → ∃ y : ℝ, (q : ℝ) < y ∧ 0 < η ω {y}) := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hνIoi : ν (Set.Ioi (q : ℝ)) ≠ ∞ := by
        have hsub : Set.Ioi (q : ℝ) ⊆ {x : ℝ | (q : ℝ) ≤ |x|} := by
          intro x hx
          exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
        have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hq
        exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
      filter_upwards [ae_poisson_has_atom_of_pos hη measurableSet_Ioi hνIoi] with ω hω _ hpos
      obtain ⟨y, hy, hyatom⟩ := hω hpos
      exact ⟨y, by simpa using hy, hyatom⟩
    · exact Eventually.of_forall fun _ h => absurd h hq
  have hbddFr : ∀ᵐ ω ∂P, BddAbove (Set.range fun q : ℚ ↦ F q ω) := by
    filter_upwards [hbdd, ae_all_iff.mpr hq_atom] with ω hω hωatom
    refine ⟨sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}, ?_⟩
    intro r hr
    rcases hr with ⟨q, hqeq⟩
    rw [← hqeq]
    dsimp [F]
    split_ifs with hq hI
    · obtain ⟨y, hqy, hyatom⟩ := hωatom q hq hI
      have hyS : y ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} :=
        ⟨le_of_lt (lt_trans hq hqy), hyatom⟩
      exact le_trans (le_of_lt hqy) (le_csSup hω hyS)
    · exact Real.sSup_nonneg (fun y hy => hy.1)
    · exact Real.sSup_nonneg (fun y hy => hy.1)
  have heq : ∀ᵐ ω ∂P, sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} =
      ⨆ q : ℚ, F q ω := by
    filter_upwards [hbdd, hbddFr, ae_all_iff.mpr hq_atom] with ω hωbdd hωFr hωatom
    have hS_nonneg : 0 ≤ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} :=
      Real.sSup_nonneg (fun y hy => hy.1)
    have hF_nonneg : ∀ q : ℚ, 0 ≤ F q ω := by
      intro q
      dsimp [F]
      split_ifs <;> linarith
    have hQ_nonneg : 0 ≤ ⨆ q : ℚ, F q ω := Real.iSup_nonneg hF_nonneg
    apply le_antisymm
    · refine Real.sSup_le (fun y hy => ?_) hQ_nonneg
      by_contra hlt
      have hQlt : (⨆ q : ℚ, F q ω) < y := lt_of_not_ge hlt
      obtain ⟨q, hQq, hqy⟩ := exists_rat_btwn hQlt
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt hQ_nonneg hQq
      have hqy' : (q : ℝ) < y := by exact_mod_cast hqy
      have hIpos : 0 < η ω (Set.Ioi (q : ℝ)) := by
        have hle : η ω {y} ≤ η ω (Set.Ioi (q : ℝ)) :=
          measure_mono (by
            intro z hz
            rw [Set.mem_singleton_iff] at hz
            subst hz
            exact hqy')
        exact lt_of_lt_of_le hy.2 hle
      have hq_le : (q : ℝ) ≤ ⨆ q : ℚ, F q ω := by
        have hle : F q ω ≤ ⨆ q : ℚ, F q ω := le_ciSup hωFr q
        have hFq : F q ω = (q : ℝ) := by
          dsimp [F]
          rw [ite_eq_left hqpos, ite_eq_left hIpos]
        rwa [hFq] at hle
      linarith
    · refine Real.iSup_le (fun q => ?_) hS_nonneg
      dsimp [F]
      split_ifs with hq hI
      · obtain ⟨y, hqy, hyatom⟩ := hωatom q hq hI
        have hyS : y ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} :=
          ⟨le_of_lt (lt_trans hq hqy), hyatom⟩
        exact le_trans (le_of_lt hqy) (le_csSup hωbdd hyS)
      · exact hS_nonneg
      · exact hS_nonneg
  have heq' : (fun ω ↦ ⨆ q : ℚ, F q ω) =ᵐ[P]
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}) := by
    filter_upwards [heq] with ω hω
    exact hω.symm
  exact hmeas_iSup.congr heq'

/-- The largest reflected nonnegative atom of a Poisson process is almost everywhere
measurable. -/
lemma aemeasurable_sSup_poisson_neg_atoms {Ω : Type*} [MeasurableSpace Ω] {η : Ω → Measure ℝ}
    {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) :
    AEMeasurable (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}) P := by
  classical
  let F : ℚ → Ω → ℝ := fun q ω ↦
    if 0 < (q : ℝ) then
      (if 0 < η ω (Set.Iio (-(q : ℝ))) then (q : ℝ) else 0)
    else 0
  have hF_meas : ∀ q : ℚ, Measurable (F q) := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hmeas_coe : Measurable fun ω : Ω ↦ η ω (Set.Iio (-(q : ℝ))) :=
        (Measure.measurable_coe measurableSet_Iio).comp hη.measurable
      have hpred : MeasurableSet {ω : Ω | 0 < η ω (Set.Iio (-(q : ℝ)))} :=
        measurableSet_lt measurable_const hmeas_coe
      have hfun : F q = fun ω ↦ if 0 < η ω (Set.Iio (-(q : ℝ))) then (q : ℝ) else 0 := by
        funext ω
        dsimp [F]
        rw [ite_eq_left hq]
      rw [hfun]
      exact Measurable.ite hpred measurable_const measurable_const
    · have hfun : F q = fun _ : Ω ↦ (0 : ℝ) := by
        funext ω
        dsimp [F]
        rw [ite_eq_right hq]
      rw [hfun]
      exact measurable_const
  have hmeas_iSup : AEMeasurable (fun ω ↦ ⨆ q : ℚ, F q ω) P :=
    (Measurable.iSup hF_meas).aemeasurable
  have hbdd := ae_bddAbove_poisson_neg_atoms hη hν
  have hq_atom : ∀ q : ℚ, ∀ᵐ ω ∂P, 0 < (q : ℝ) →
      (0 < η ω (Set.Iio (-(q : ℝ))) → ∃ y : ℝ, (q : ℝ) < y ∧ 0 < η ω {-y}) := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hνIio : ν (Set.Iio (-(q : ℝ))) ≠ ∞ := by
        have hsub : Set.Iio (-(q : ℝ)) ⊆ {x : ℝ | (q : ℝ) ≤ |x|} := by
          intro x hx
          have hx' : x < -(q : ℝ) := hx
          have hneg : x < 0 := by linarith
          change (q : ℝ) ≤ |x|
          rw [abs_of_neg hneg]
          linarith
        have hfin := isLevyMeasure_measure_norm_ge_lt_top hν hq
        exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
      filter_upwards [ae_poisson_has_atom_of_pos hη measurableSet_Iio hνIio] with ω hω _ hpos
      obtain ⟨x, hx, hxatom⟩ := hω hpos
      have hx' : x < -(q : ℝ) := by simpa using hx
      exact ⟨-x, by linarith, by simpa using hxatom⟩
    · exact Eventually.of_forall fun _ h => absurd h hq
  have hbddFr : ∀ᵐ ω ∂P, BddAbove (Set.range fun q : ℚ ↦ F q ω) := by
    filter_upwards [hbdd, ae_all_iff.mpr hq_atom] with ω hω hωatom
    refine ⟨sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}, ?_⟩
    intro r hr
    rcases hr with ⟨q, hqeq⟩
    rw [← hqeq]
    dsimp [F]
    split_ifs with hq hI
    · obtain ⟨y, hqy, hyatom⟩ := hωatom q hq hI
      have hyS : y ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} :=
        ⟨le_of_lt (lt_trans hq hqy), hyatom⟩
      exact le_trans (le_of_lt hqy) (le_csSup hω hyS)
    · exact Real.sSup_nonneg (fun y hy => hy.1)
    · exact Real.sSup_nonneg (fun y hy => hy.1)
  have heq : ∀ᵐ ω ∂P, sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} =
      ⨆ q : ℚ, F q ω := by
    filter_upwards [hbdd, hbddFr, ae_all_iff.mpr hq_atom] with ω hωbdd hωFr hωatom
    have hS_nonneg : 0 ≤ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} :=
      Real.sSup_nonneg (fun y hy => hy.1)
    have hF_nonneg : ∀ q : ℚ, 0 ≤ F q ω := by
      intro q
      dsimp [F]
      split_ifs <;> linarith
    have hQ_nonneg : 0 ≤ ⨆ q : ℚ, F q ω := Real.iSup_nonneg hF_nonneg
    apply le_antisymm
    · refine Real.sSup_le (fun y hy => ?_) hQ_nonneg
      by_contra hlt
      have hQlt : (⨆ q : ℚ, F q ω) < y := lt_of_not_ge hlt
      obtain ⟨q, hQq, hqy⟩ := exists_rat_btwn hQlt
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt hQ_nonneg hQq
      have hqy' : (q : ℝ) < y := by exact_mod_cast hqy
      have hIpos : 0 < η ω (Set.Iio (-(q : ℝ))) := by
        have hmem : -y ∈ Set.Iio (-(q : ℝ)) := by
          change -y < -(q : ℝ)
          linarith
        have hle : η ω {-y} ≤ η ω (Set.Iio (-(q : ℝ))) :=
          measure_mono (by
            intro z hz
            rw [Set.mem_singleton_iff] at hz
            subst hz
            exact hmem)
        exact lt_of_lt_of_le hy.2 hle
      have hq_le : (q : ℝ) ≤ ⨆ q : ℚ, F q ω := by
        have hle : F q ω ≤ ⨆ q : ℚ, F q ω := le_ciSup hωFr q
        have hFq : F q ω = (q : ℝ) := by
          dsimp [F]
          rw [ite_eq_left hqpos, ite_eq_left hIpos]
        rwa [hFq] at hle
      linarith
    · refine Real.iSup_le (fun q => ?_) hS_nonneg
      dsimp [F]
      split_ifs with hq hI
      · obtain ⟨y, hqy, hyatom⟩ := hωatom q hq hI
        have hyS : y ∈ {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} :=
          ⟨le_of_lt (lt_trans hq hqy), hyatom⟩
        exact le_trans (le_of_lt hqy) (le_csSup hωbdd hyS)
      · exact hS_nonneg
      · exact hS_nonneg
  have heq' : (fun ω ↦ ⨆ q : ℚ, F q ω) =ᵐ[P]
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}) := by
    filter_upwards [heq] with ω hω
    exact hω.symm
  exact hmeas_iSup.congr heq'

/-- For a null array, convergence of the row-maximum distribution function at a positive threshold
is equivalent to convergence of the tail sums, by Lemma 6.8. -/
lemma tendsto_max_le_iff_tail_sum (hnull : IsNullArray ξ P) {t : ℝ} (ht : 0 < t) (s : ℝ≥0∞) :
    Tendsto (fun n ↦ P.real {ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) atTop
        (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω | t < ξ n j ω}) atTop (𝓝 s) := by
  classical
  let c : (n : ℕ) → Fin (m n) → ℝ≥0 := fun n j ↦ (P {ω | t < ξ n j ω}).toNNReal
  have hc_coe : ∀ (n : ℕ) (j : Fin (m n)),
      (c n j : ℝ≥0∞) = P {ω | t < ξ n j ω} := by
    intro n j
    have hfin : P {ω | t < ξ n j ω} ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      have hle := measure_mono (μ := P) (Set.subset_univ (s := {ω : Ω | t < ξ n j ω}))
      simpa using hle
    simp [c]
  have hnull_c : Tendsto (fun n ↦ ⨆ j : Fin (m n), min (c n j : ℝ≥0∞) 1) atTop (𝓝 0) := by
    have hsup := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.tendsto_iSup_measure_abs_gt hnull ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup ?_ ?_
    · exact Eventually.of_forall fun n ↦ zero_le
    · filter_upwards with n
      refine iSup_le fun j ↦ ?_
      have hle : P {ω | t < ξ n j ω} ≤ P {ω | t < |ξ n j ω|} := by
        refine measure_mono fun ω hω ↦ ?_
        have hω' : t < ξ n j ω := hω
        have hξpos : (0 : ℝ) < ξ n j ω := lt_trans ht hω'
        show t < |ξ n j ω|
        rw [abs_of_pos hξpos]
        exact hω' 
      calc min (c n j : ℝ≥0∞) 1 ≤ (c n j : ℝ≥0∞) := min_le_left _ _
        _ = P {ω | t < ξ n j ω} := hc_coe n j
        _ ≤ P {ω | t < |ξ n j ω|} := hle
        _ ≤ ⨆ k : Fin (m n), P {ω | t < |ξ n k ω|} :=
          le_iSup (fun k : Fin (m n) ↦ P {ω | t < |ξ n k ω|}) j
  have hprod_eq : ∀ n : ℕ, P.real {ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} =
      ∏' j : Fin (m n), (1 - (c n j : ℝ)) := by
    intro n
    have hset : {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} =
        ⋂ j : Fin (m n), {ω : Ω | ξ n j ω ≤ t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h j
        have hbdd : BddAbove (Set.range fun k : Fin (m n) ↦ ξ n k ω) :=
          (Set.finite_range _).bddAbove
        exact (le_ciSup hbdd j).trans h
      · intro h
        exact Real.iSup_le h ht.le
    have hprob : P {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} =
        ∏ j : Fin (m n), P {ω : Ω | ξ n j ω ≤ t} := by
      rw [hset]
      have h := (hnull.iIndepFun_row n).measure_inter_preimage_eq_mul
        (S := Finset.univ) (sets := fun _ : Fin (m n) ↦ Set.Iic t)
        (fun j _ ↦ measurableSet_Iic)
      simpa [Set.preimage, Set.mem_Iic, Set.mem_ofPred_eq] using h
    have hcomp : ∀ j : Fin (m n), P {ω : Ω | ξ n j ω ≤ t} = 1 - (c n j : ℝ≥0∞) := by
      intro j
      have hmeas_gt : MeasurableSet {ω : Ω | t < ξ n j ω} :=
        measurableSet_lt measurable_const (hnull.measurable n j)
      have hcompl : {ω : Ω | ξ n j ω ≤ t} = {ω : Ω | t < ξ n j ω}ᶜ := by
        ext ω
        simp [not_lt]
      rw [hcompl, measure_compl hmeas_gt (measure_ne_top P _), measure_univ, hc_coe n j]
    rw [measureReal_def, hprob]
    simp_rw [hcomp]
    rw [ENNReal.toReal_prod]
    have hstep : ∀ j : Fin (m n), (1 - (c n j : ℝ≥0∞)).toReal = 1 - (c n j : ℝ) := by
      intro j
      have hcle : (c n j : ℝ≥0∞) ≤ 1 := by
        rw [hc_coe n j]
        have hle := measure_mono (μ := P) (Set.subset_univ (s := {ω : Ω | t < ξ n j ω}))
        simpa using hle
      rw [ENNReal.toReal_sub_of_le hcle (by simp)]
      simp
    simp_rw [hstep]
    rw [tprod_fintype]
  have hfunprod : (fun n ↦ P.real {ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) =
      fun n ↦ ∏' j : Fin (m n), (1 - (c n j : ℝ)) := funext hprod_eq
  have hfunsum : (fun n ↦ ∑' j : Fin (m n), (c n j : ℝ≥0∞)) =
      fun n ↦ ∑ j : Fin (m n), P {ω | t < ξ n j ω} := by
    funext n
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ hc_coe n j
  rw [hfunprod, ← hfunsum]
  exact Kallenberg.tendsto_tprod_one_sub_iff_tendsto_tsum c hnull_c s

omit [IsProbabilityMeasure P] in
/-- Negating a null array gives a null array. -/
lemma IsNullArray.neg (hnull : IsNullArray ξ P) :
    IsNullArray (fun n j ω ↦ -ξ n j ω) P where
  measurable := fun n j ↦ (hnull.measurable n j).neg
  iIndepFun_row := fun n ↦ by
    have h := (hnull.iIndepFun_row n).comp (fun _ : Fin (m n) ↦ fun y : ℝ ↦ -y)
      (fun _ ↦ measurable_neg)
    simpa [Function.comp_def] using h
  tendsto_iSup_lintegral := by
    simpa [norm_neg] using hnull.tendsto_iSup_lintegral

/-- Threshold equivalence for the reflected row maxima. -/
lemma tendsto_max_neg_le_iff_tail_sum (hnull : IsNullArray ξ P) {t : ℝ} (ht : 0 < t) (s : ℝ≥0∞) :
    Tendsto (fun n ↦ P.real {ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t}) atTop
        (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω | ξ n j ω < -t}) atTop (𝓝 s) := by
  let ξ' : (n : ℕ) → Fin (m n) → Ω → ℝ := fun n j ω ↦ -ξ n j ω
  have h := tendsto_max_le_iff_tail_sum (ξ := ξ') (Kallenberg.Internal.InfinitelyDivisible.IsNullArray.neg hnull) ht s
  have htail : ∀ (n : ℕ) (j : Fin (m n)),
      P {ω | t < ξ' n j ω} = P {ω | ξ n j ω < -t} := by
    intro n j
    congr 1
    ext ω
    simp only [ξ', Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hfun : (fun n ↦ ∑ j : Fin (m n), P {ω | t < ξ' n j ω}) =
      fun n ↦ ∑ j : Fin (m n), P {ω | ξ n j ω < -t} := by
    funext n
    exact Finset.sum_congr rfl fun j _ ↦ htail n j
  simpa [ξ', hfun] using h

/-! ### Piecewise affine punctured tests -/

/-- Piecewise affine ramp from `0` at `a` to `1` at `b` (`a < b`). -/
private noncomputable def ramp (a b : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

private lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x := le_max_left _ _

private lemma ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  unfold ramp
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : min (1 : ℝ) ((x - a) / (b - a)) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma ramp_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (x - a) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hmin : min (1 : ℝ) ((x - a) / (b - a)) = 1 := min_eq_left h1
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma tendsto_ramp_atTop {a b : ℝ} (hab : a < b) :
    Tendsto (ramp a b) atTop (𝓝 1) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop b] with x hx
  exact (ramp_eq_one_of_ge hab hx).symm

private lemma tendsto_ramp_atBot {a b : ℝ} (hab : a < b) :
    Tendsto (ramp a b) atBot (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_le_atBot a] with x hx
  exact (ramp_eq_zero_of_le hab hx).symm

/-- Compact bump: a continuous function equal to `1` on `[b, c]` and supported in `(a, d)`. -/
private noncomputable def bump (a b c d : ℝ) (x : ℝ) : ℝ :=
  ramp a b x * (1 - ramp c d x)

private lemma continuous_bump (a b c d : ℝ) : Continuous (bump a b c d) := by
  unfold bump
  exact (continuous_ramp a b).mul (continuous_const.sub (continuous_ramp c d))

private lemma bump_nonneg (a b c d x : ℝ) : 0 ≤ bump a b c d x :=
  mul_nonneg (ramp_nonneg a b x) (sub_nonneg.mpr (ramp_le_one c d x))

private lemma bump_le_one (a b c d x : ℝ) : bump a b c d x ≤ 1 := by
  have h2 := ramp_le_one a b x
  have h3 := ramp_nonneg c d x
  have h4 := ramp_le_one c d x
  have h5 : 1 - ramp c d x ≤ 1 := by linarith
  unfold bump
  calc ramp a b x * (1 - ramp c d x) ≤ 1 * 1 :=
        mul_le_mul h2 h5 (by linarith) zero_le_one
    _ = 1 := one_mul 1

private lemma bump_eq_zero_of_le {a b c d x : ℝ} (hab : a < b) (hx : x ≤ a) :
    bump a b c d x = 0 := by
  simp [bump, ramp_eq_zero_of_le hab hx]

private lemma bump_eq_one_of_mem {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hbx : b ≤ x) (hxc : x ≤ c) : bump a b c d x = 1 := by
  have h1 : ramp a b x = 1 := ramp_eq_one_of_ge hab hbx
  have h2 : ramp c d x = 0 := ramp_eq_zero_of_le hcd hxc
  simp [bump, h1, h2]

private lemma isPuncturedTest_bump {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (_hbc : b ≤ c)
    (hcd : c < d) : IsPuncturedTest (bump a b c d) := by
  refine ⟨continuous_bump a b c d, fun x ↦ bump_nonneg a b c d x, ?_, ?_⟩
  · rw [Metric.eventually_nhds_iff]
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    exact bump_eq_zero_of_le hab ((le_abs_self x).trans (le_of_lt hx))
  · refine ⟨0, ?_⟩
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · have hzero : Tendsto (fun x : ℝ ↦ ramp a b x) atBot (𝓝 0) := tendsto_ramp_atBot hab
      have hone : Tendsto (fun x : ℝ ↦ 1 - ramp c d x) atBot (𝓝 1) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atBot (𝓝 1)).sub
          (tendsto_ramp_atBot hcd)
        simpa using h
      unfold bump
      simpa using hzero.mul hone
    · have hone : Tendsto (fun x : ℝ ↦ ramp a b x) atTop (𝓝 1) := tendsto_ramp_atTop hab
      have hzero : Tendsto (fun x : ℝ ↦ 1 - ramp c d x) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
          (tendsto_ramp_atTop hcd)
        simpa using h
      unfold bump
      simpa using hone.mul hzero

/-- A punctured test equal to `1` on both far tails and zero near `0`. -/
private lemma isPuncturedTest_holed {R η : ℝ} (hη : 0 < η) (hηR : η < R) :
    IsPuncturedTest (fun x : ℝ ↦
      max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x)) := by
  refine ⟨(continuous_ramp _ _).max (continuous_const.sub (continuous_ramp _ _)),
    fun x ↦ le_trans (ramp_nonneg _ _ _) (le_max_left _ _), ?_, ?_⟩
  · rw [Metric.eventually_nhds_iff]
    refine ⟨R - η, by linarith, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have h1 : x ≤ R - η := (le_abs_self x).trans (le_of_lt hx)
    have h2 : -R + η ≤ x := by linarith [hx, neg_abs_le x]
    have hr1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) h1
    have hr2 : ramp (-R) (-R + η) x = 1 := ramp_eq_one_of_ge (by linarith) h2
    simp [hr1, hr2]
  · refine ⟨1, ?_⟩
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_le_atBot (-R)] with x hx
      have h1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) (by linarith)
      have h2 : ramp (-R) (-R + η) x = 0 := ramp_eq_zero_of_le (by linarith) hx
      simp [h1, h2]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop R] with x hx
      have h1 : ramp (R - η) R x = 1 := ramp_eq_one_of_ge (by linarith) hx
      simp [h1]
      linarith [ramp_nonneg (-R) (-R + η) x]

private lemma holed_le_one (R η x : ℝ) :
    max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x) ≤ 1 :=
  max_le (ramp_le_one _ _ _) (by linarith [ramp_nonneg (-R) (-R + η) x])

private lemma holed_le_indicator {R η : ℝ} (hη : 0 < η) (_hηR : η < R) (x : ℝ) :
    max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x) ≤
      Set.indicator {x : ℝ | R - η ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : R - η ≤ |x|
  · have hmem : x ∈ {x : ℝ | R - η ≤ |x|} := hx
    rw [Set.indicator_of_mem hmem]
    exact holed_le_one R η x
  · have hxlt : |x| < R - η := lt_of_not_ge hx
    have h1 : x ≤ R - η := (le_abs_self x).trans hxlt.le
    have h2 : -R + η ≤ x := by linarith [hxlt, neg_abs_le x]
    have hr1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) h1
    have hr2 : ramp (-R) (-R + η) x = 1 := ramp_eq_one_of_ge (by linarith) h2
    have hnot : x ∉ {x : ℝ | R - η ≤ |x|} := hx
    rw [Set.indicator_of_notMem hnot, hr1, hr2]
    simp

/-- Near a point `s > 0` where `ν {s} = 0`, the mass of a small left interval tends to zero. -/
private lemma exists_Ioc_measureReal_lt {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {s : ℝ}
    (hs : 0 < s) (hνs : ν {s} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ s - δ > 0 ∧ ν.real (Set.Ioc (s - δ) s) < ε := by
  let δn : ℕ → ℝ := fun n ↦ min (1 / (n + 1 : ℝ)) (s / 2)
  have hδpos : ∀ n, 0 < δn n := fun n ↦ lt_min (by positivity) (by linarith)
  have hδle : ∀ n, δn n ≤ s / 2 := fun n ↦ min_le_right _ _
  have hδtend : Tendsto δn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact squeeze_zero (fun n ↦ (hδpos n).le) (fun n ↦ min_le_left _ _) h1
  let T : ℕ → Set ℝ := fun n ↦ Set.Ioc (s - δn n) s
  have hTmeas : ∀ n, MeasurableSet (T n) := fun _ ↦ measurableSet_Ioc
  have hTanti : Antitone T := by
    intro m n hmn x hx
    have hδanti : δn n ≤ δn m := by
      refine min_le_min ?_ le_rfl
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith [hx.1, hδanti], hx.2⟩
  have hTsub : ∀ n, T n ⊆ Set.Ioi (s / 2) := by
    intro n x hx
    have : s / 2 ≤ s - δn n := by linarith [hδle n]
    exact lt_of_le_of_lt this hx.1
  have hT0fin : ν (T 0) ≠ ∞ := by
    have hsub : T 0 ⊆ {x : ℝ | s / 2 ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le (hTsub 0 hx) (le_abs_self x))
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by linarith : 0 < s / 2)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hInter : (⋂ n, T n) = {s} := by
    ext y
    constructor
    · intro hy
      have hyT : ∀ n, s - δn n < y ∧ y ≤ s := fun n ↦ Set.mem_iInter.mp hy n
      have hy_le : y ≤ s := (hyT 0).2
      have hy_ge : s ≤ y := by
        by_contra hlt
        have hlt' : y < s := lt_of_not_ge hlt
        have hδsmall : ∀ᶠ n in atTop, δn n < s - y :=
          hδtend.eventually (isOpen_Iio.mem_nhds (sub_pos.mpr hlt'))
        obtain ⟨n, hn⟩ := hδsmall.exists
        linarith [(hyT n).1]
      exact le_antisymm hy_le hy_ge
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Set.mem_iInter.mpr fun n ↦ ⟨by linarith [hδpos n], le_refl _⟩
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := T)
    (fun n ↦ (hTmeas n).nullMeasurableSet) hTanti ⟨0, hT0fin⟩
  rw [hInter, hνs] at htend
  have hreal : Tendsto (fun n ↦ ν.real (T n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp htend
    simpa [measureReal_def, Function.comp_def] using h
  obtain ⟨n, hn⟩ := (hreal.eventually (Iio_mem_nhds hε)).exists
  exact ⟨δn n, hδpos n, by linarith [hδle n], hn⟩

/-- The mass of the far tails `{|x| ≥ R}` tends to zero as `R → ∞`. -/
private lemma exists_norm_ge_measureReal_lt {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ν.real {x : ℝ | R ≤ |x|} < ε := by
  let S : ℕ → Set ℝ := fun n ↦ {x : ℝ | (n + 1 : ℝ) ≤ |x|}
  have hSmeas : ∀ n, MeasurableSet (S n) := fun _ ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hSfin : ν (S 0) ≠ ∞ := by
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by positivity : (0 : ℝ) < 1)
    simpa [S] using ne_of_lt hfin
  have hanti : Antitone S := by
    intro m n hmn x hx
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact le_trans this hx
  have hInter : (⋂ n, S n) = ∅ := by
    ext y
    simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨N, hN⟩ := exists_nat_gt |y|
    have h1 : |y| < (N : ℝ) := hN
    have h2 : (N : ℝ) + 1 ≤ |y| := h N
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := S)
    (fun n ↦ (hSmeas n).nullMeasurableSet) hanti ⟨0, hSfin⟩
  rw [hInter, measure_empty] at htend
  have hreal : Tendsto (fun n ↦ ν.real (S n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp htend
    simpa [measureReal_def, Function.comp_def] using h
  obtain ⟨n, hn⟩ := (hreal.eventually (Iio_mem_nhds hε)).exists
  exact ⟨(n + 1 : ℝ), by simp, hn⟩

/-- Vague convergence against a Lévy limit gives convergence of the open tail masses at every
continuity threshold. -/
lemma tendsto_measure_Ioi_of_tendstoPunctured {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hA : TendstoPunctured μ atTop ν) (hν : ν.IsLevyMeasure)
    (hμfin : ∀ n, μ n Set.univ < ∞) {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ μ n (Set.Ioi t)) atTop (𝓝 (ν (Set.Ioi t))) := by
  classical
  have hνIoi_fin : ν (Set.Ioi t) < ∞ := by
    have hsub : Set.Ioi t ⊆ {x : ℝ | t ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
    exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν ht)
  have hνIoi_ne : ν (Set.Ioi t) ≠ ∞ := ne_of_lt hνIoi_fin
  have hμIoi_ne : ∀ n, μ n (Set.Ioi t) ≠ ∞ := fun n ↦
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (hμfin n))
  let a : ℝ := (ν (Set.Ioi t)).toReal
  have hreal : Tendsto (fun n ↦ (μ n (Set.Ioi t)).toReal) atTop (𝓝 a) := by
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · -- lower bound
      have hba : b < ν.real (Set.Ioi t) := by simpa [a, measureReal_def] using hb
      let A : ℕ → Set ℝ := fun n ↦ Set.Icc (t + 1 / (n + 1 : ℝ)) (n + 1 : ℝ)
      have hAmeas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Icc
      have hAmono : Monotone A := by
        intro m n hmn x hx
        have hlow : t + 1 / (n + 1 : ℝ) ≤ t + 1 / (m + 1 : ℝ) := by
          have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
          have hposm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hslow : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            (one_div_le_one_div hposn hposm).mpr hle
          linarith
        have hup : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact ⟨le_trans hlow hx.1, le_trans hx.2 hup⟩
      have hUnion : (⋃ n, A n) = Set.Ioi t := by
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
          have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
          exact lt_of_lt_of_le (by linarith) hn.1
        · intro hx
          have hpos : 0 < x - t := sub_pos.mpr hx
          obtain ⟨N, hN⟩ := exists_nat_gt (max (|x| + 1) (1 / (x - t) + 1))
          refine Set.mem_iUnion.mpr ⟨N, ?_⟩
          constructor
          · have hN1 : 1 / (x - t) + 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
            have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            have hrecip : 1 / ((N : ℝ) + 1) < x - t := by
              rw [div_lt_iff₀ hNpos]
              have h2 := (div_lt_iff₀ hpos).mp (by linarith : 1 / (x - t) < (N : ℝ))
              nlinarith
            linarith
          · have hNabs : |x| + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
            have : x ≤ |x| := le_abs_self x
            linarith
      have htendA : Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (Set.Ioi t))) := by
        have h := tendsto_measure_iUnion_atTop (μ := ν) (s := A) hAmono
        rwa [hUnion] at h
      have hrealA : Tendsto (fun n ↦ ν.real (A n)) atTop (𝓝 (ν.real (Set.Ioi t))) := by
        have h := (ENNReal.tendsto_toReal hνIoi_ne).comp htendA
        simpa [measureReal_def, Function.comp_def] using h
      have hlarge : ∀ᶠ n : ℕ in atTop, (t + 1 : ℝ) < (n : ℝ) + 1 := by
        have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hnat.eventually_gt_atTop (t + 1)
      obtain ⟨n, hn_b, hn_R⟩ := (hrealA.eventually (Ioi_mem_nhds hba)).and hlarge |>.exists
      let δ : ℝ := 1 / (n + 1 : ℝ)
      let R : ℝ := (n : ℝ) + 1
      have hδpos : 0 < δ := by positivity
      have hR_gt : t + 1 < R := hn_R
      have htδ_lt_R : t + δ ≤ R := by
        have hδle : δ ≤ 1 := by
          rw [show δ = 1 / ((n : ℝ) + 1) from rfl, div_le_one (by positivity)]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        linarith
      have hδlt : δ < 1 := by
        have hR2 : (1 : ℝ) < (n : ℝ) + 1 := by linarith
        rw [show δ = 1 / ((n : ℝ) + 1) from rfl, div_lt_one (by linarith)]
        exact hR2
      let g : ℝ → ℝ := bump t (t + δ) R (R + 1)
      have hg_test : IsPuncturedTest g :=
        isPuncturedTest_bump ht (by linarith) htδ_lt_R (by linarith)
      have hg_int_ν : Integrable g ν := integrable_of_puncturedTest_of_levy hν hg_test
      have hInd_meas : Measurable fun x : ℝ ↦ Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x :=
        (measurable_const.indicator (hAmeas n))
      have hInd_int_ν : Integrable (fun x : ℝ ↦ Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν hInd_meas ⟨1, fun x => ?_⟩
          ⟨t, ht, fun x hx => ?_⟩
        · by_cases hx : x ∈ A n <;> simp [hx]
        · have hxnot : x ∉ A n := by
            intro hxA
            have : t + δ ≤ x := hxA.1
            have : |x| < t := hx
            linarith [le_abs_self x]
          simp [Set.indicator_of_notMem hxnot]
      have hg_ge_ind : ∫ x, Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x ∂ν ≤ ∫ x, g x ∂ν := by
        refine integral_mono hInd_int_ν hg_int_ν fun x => ?_
        by_cases hx : x ∈ A n
        · have hx1 : t + δ ≤ x := hx.1
          have hx2 : x ≤ R := hx.2
          have hgx : g x = 1 := bump_eq_one_of_mem (by linarith) (by linarith) hx1 hx2
          simp [hgx, hx]
        · simp [Set.indicator_of_notMem hx, hg_test.nonneg]
      have hInd_val : ∫ x, Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A n) := by
        rw [integral_indicator (hAmeas n), setIntegral_const, smul_eq_mul, mul_one]
      have hg_gt_b : b < ∫ x, g x ∂ν := by rw [hInd_val] at hg_ge_ind; linarith
      have hconv_g : Tendsto (fun m ↦ ∫ x, g x ∂μ m) atTop (𝓝 (∫ x, g x ∂ν)) :=
        tendsto_punctured_real_integral hA hν hg_test
      have hev_g := hconv_g.eventually (Ioi_mem_nhds hg_gt_b)
      filter_upwards [hev_g] with m hm
      have hfin_inst : IsFiniteMeasure (μ m) := ⟨hμfin m⟩
      have hg_int_μ : Integrable g (μ m) := by
        refine Integrable.of_bound hg_test.continuous.measurable.aestronglyMeasurable 1
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_test.nonneg x)]
        exact bump_le_one _ _ _ _ x
      have hInd_int_μ : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x) (μ m) := by
        refine Integrable.of_bound (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
          1 (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
      have hle_ind : ∫ x, g x ∂μ m ≤ ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := by
        refine integral_mono hg_int_μ hInd_int_μ fun x => ?_
        by_cases hx : x ∈ Set.Ioi t
        · have : g x ≤ 1 := bump_le_one _ _ _ _ x
          simpa [Set.indicator_of_mem hx] using this
        · have hle_x : x ≤ t := le_of_not_gt hx
          have hg0 : g x = 0 := bump_eq_zero_of_le (by linarith) hle_x
          simp [Set.indicator_of_notMem hx, hg0]
      have hInd_val_μ : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m =
          (μ m (Set.Ioi t)).toReal := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
      calc b < ∫ x, g x ∂μ m := hm
        _ ≤ ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := hle_ind
        _ = (μ m (Set.Ioi t)).toReal := hInd_val_μ
    · -- upper bound
      have hba : ν.real (Set.Ioi t) < b := by simpa [a, measureReal_def] using hb
      have hgap : 0 < b - ν.real (Set.Ioi t) := sub_pos.mpr hba
      obtain ⟨δ, hδpos, htδpos, hleft⟩ :=
        exists_Ioc_measureReal_lt hν ht hνt (show 0 < (b - ν.real (Set.Ioi t)) / 4 by linarith)
      obtain ⟨R0, hR0ge, htailR0⟩ :=
        exists_norm_ge_measureReal_lt hν (show 0 < (b - ν.real (Set.Ioi t)) / 4 by linarith)
      let R : ℝ := max (R0 + 1) (t + δ + 1)
      have hRgt_tδ : t + δ < R := by
        have := le_max_right (R0 + 1) (t + δ + 1)
        linarith
      have hRge : R0 + 1 ≤ R := le_max_left _ _
      have hRpos : 1 < R := by linarith
      let u : ℝ → ℝ := bump (t - δ) t R (R + 1)
      let holed : ℝ → ℝ := fun x ↦ max (ramp (R - 1 / 2) R x) (1 - ramp (-R) (-R + 1 / 2) x)
      have hu_test : IsPuncturedTest u :=
        isPuncturedTest_bump htδpos (by linarith) (by linarith) (by linarith)
      have hholed_test : IsPuncturedTest holed :=
        isPuncturedTest_holed (by norm_num) (by linarith)
      have hu_int_ν : Integrable u ν := integrable_of_puncturedTest_of_levy hν hu_test
      have hholed_int_ν : Integrable holed ν := integrable_of_puncturedTest_of_levy hν hholed_test
      have hIoi_tδ_fin : ν (Set.Ioi (t - δ)) < ∞ := by
        have hsub : Set.Ioi (t - δ) ⊆ {x : ℝ | (t - δ) ≤ |x|} := by
          intro x hx
          exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
        exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν htδpos)
      have hIoc_fin : ν (Set.Ioc (t - δ) t) < ∞ := by
        refine lt_of_le_of_lt (measure_mono ?_) hIoi_tδ_fin
        intro x hx
        exact hx.1
      have hIoi_split : Set.Ioi (t - δ) = Set.Ioi t ∪ Set.Ioc (t - δ) t := by
        ext x
        constructor
        · intro hx
          by_cases hxt : t < x
          · exact Or.inl hxt
          · right
            exact ⟨hx, le_of_not_gt hxt⟩
        · rintro (hx | hx)
          · exact lt_trans (by linarith) hx
          · exact hx.1
      have hIoi_real_add : ν.real (Set.Ioi (t - δ)) =
          ν.real (Set.Ioi t) + ν.real (Set.Ioc (t - δ) t) := by
        rw [hIoi_split]
        exact measureReal_union (by
          rw [Set.disjoint_left]
          intro x hx hx'
          exact not_lt_of_ge hx'.2 hx) measurableSet_Ioc (ne_of_lt hνIoi_fin) (ne_of_lt hIoc_fin)
      have hInd_meas : Measurable fun x : ℝ ↦
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x :=
        (measurable_const.indicator measurableSet_Ioi)
      have hInd_int_ν : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν hInd_meas ⟨1, fun x => ?_⟩
          ⟨t - δ, htδpos, fun x hx => ?_⟩
        · by_cases hx : x ∈ Set.Ioi (t - δ) <;> simp [hx]
        · have hxnot : x ∉ Set.Ioi (t - δ) := by
            intro hxA
            have : t - δ < x := hxA
            have : |x| < t - δ := hx
            linarith [le_abs_self x]
          simp [Set.indicator_of_notMem hxnot]
      have hu_le_ind : ∫ x, u x ∂ν ≤ ∫ x,
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x ∂ν := by
        refine integral_mono hu_int_ν hInd_int_ν fun x => ?_
        by_cases hx : x ∈ Set.Ioi (t - δ)
        · have : u x ≤ 1 := bump_le_one _ _ _ _ x
          simpa [Set.indicator_of_mem hx] using this
        · have hle : x ≤ t - δ := le_of_not_gt hx
          have hu0 : u x = 0 := bump_eq_zero_of_le (by linarith) hle
          simp [Set.indicator_of_notMem hx, hu0]
      have hInd_val_ν : ∫ x, Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x ∂ν =
          ν.real (Set.Ioi (t - δ)) := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
      have hu_bound : ∫ x, u x ∂ν ≤ ν.real (Set.Ioi t) + (b - ν.real (Set.Ioi t)) / 4 := by
        rw [hInd_val_ν] at hu_le_ind
        calc ∫ x, u x ∂ν ≤ ν.real (Set.Ioi (t - δ)) := hu_le_ind
          _ = ν.real (Set.Ioi t) + ν.real (Set.Ioc (t - δ) t) := hIoi_real_add
          _ ≤ ν.real (Set.Ioi t) + (b - ν.real (Set.Ioi t)) / 4 := by gcongr
      have htail_meas : MeasurableSet {x : ℝ | R0 ≤ |x|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hTail_int_ν : Integrable (fun x : ℝ ↦
          Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν
          (measurable_const.indicator htail_meas) ⟨1, fun x => ?_⟩ ⟨1, zero_lt_one, fun x hx => ?_⟩
        · by_cases hx : x ∈ {x : ℝ | R0 ≤ |x|} <;> simp [hx]
        · have hxnot : x ∉ {x : ℝ | R0 ≤ |x|} := by
            intro hxA
            have : R0 ≤ |x| := hxA
            have hR0pos : 0 < R0 := by linarith
            linarith
          simp [Set.indicator_of_notMem hxnot]
      have hholed_le_ind : ∫ x, holed x ∂ν ≤
          ∫ x, Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ∂ν := by
        refine integral_mono hholed_int_ν hTail_int_ν fun x => ?_
        have h1 := holed_le_indicator (R := R) (η := 1 / 2) (by norm_num) (by linarith) x
        have hsub : {x : ℝ | R - 1 / 2 ≤ |x|} ⊆ {x : ℝ | R0 ≤ |x|} := by
          intro y hy
          have : R0 ≤ R - 1 / 2 := by linarith
          exact le_trans this hy
        by_cases hx2 : x ∈ {x : ℝ | R - 1 / 2 ≤ |x|}
        · have hxR0 : x ∈ {x : ℝ | R0 ≤ |x|} := hsub hx2
          have : Set.indicator {x : ℝ | R - 1 / 2 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ≤
              Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
            rw [Set.indicator_of_mem hx2, Set.indicator_of_mem hxR0]
          exact h1.trans this
        · rw [Set.indicator_of_notMem hx2] at h1
          have hnonneg : 0 ≤ Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
            by_cases hxR0 : x ∈ {x : ℝ | R0 ≤ |x|} <;> simp [hxR0]
          exact h1.trans hnonneg
      have hTail_val_ν : ∫ x, Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ∂ν =
          ν.real {x : ℝ | R0 ≤ |x|} := by
        rw [integral_indicator htail_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hholed_bound : ∫ x, holed x ∂ν ≤ (b - ν.real (Set.Ioi t)) / 4 := by
        rw [hTail_val_ν] at hholed_le_ind
        exact hholed_le_ind.trans (le_of_lt htailR0)
      have hsum_bound : ∫ x, u x ∂ν + ∫ x, holed x ∂ν < b := by
        linarith [hu_bound, hholed_bound, hba]
      have hconv_u := tendsto_punctured_real_integral hA hν hu_test
      have hconv_holed := tendsto_punctured_real_integral hA hν hholed_test
      have hconv_sum : Tendsto (fun m ↦ ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m) atTop
          (𝓝 (∫ x, u x ∂ν + ∫ x, holed x ∂ν)) := hconv_u.add hconv_holed
      have hev_sum := hconv_sum.eventually (Iio_mem_nhds hsum_bound)
      filter_upwards [hev_sum] with m hm
      have hfin_inst : IsFiniteMeasure (μ m) := ⟨hμfin m⟩
      have hu_int_μ : Integrable u (μ m) := by
        refine Integrable.of_bound hu_test.continuous.measurable.aestronglyMeasurable 1
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_test.nonneg x)]
        exact bump_le_one _ _ _ _ x
      have hholed_int_μ : Integrable holed (μ m) := by
        refine Integrable.of_bound hholed_test.continuous.measurable.aestronglyMeasurable 1
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hholed_test.nonneg x)]
        exact holed_le_one R (1 / 2) x
      have hInd_int_μ : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x) (μ m) := by
        refine Integrable.of_bound (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
          1 (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
      have hle_ind : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m ≤
          ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m := by
        rw [← integral_add hu_int_μ hholed_int_μ]
        refine integral_mono hInd_int_μ (hu_int_μ.add hholed_int_μ) fun x => ?_
        by_cases hx : x ∈ Set.Ioi t
        · have hx' : t < x := hx
          by_cases hxR : x ≤ R
          · have hu1 : u x = 1 := bump_eq_one_of_mem (by linarith) (by linarith) hx'.le hxR
            have hnonneg : 0 ≤ holed x := hholed_test.nonneg x
            simp [Set.indicator_of_mem hx, hu1]
            linarith
          · have hxR' : R ≤ x := le_of_not_ge hxR
            have hholed1 : holed x = 1 := by
              have h1 : ramp (R - 1 / 2) R x = 1 := ramp_eq_one_of_ge (by linarith) hxR'
              have h2 : 1 - ramp (-R) (-R + 1 / 2) x ≤ 1 := by
                linarith [ramp_nonneg (-R) (-R + 1 / 2) x]
              dsimp [holed]
              rw [h1]
              exact max_eq_left h2
            have hnonneg : 0 ≤ u x := hu_test.nonneg x
            simp [Set.indicator_of_mem hx, hholed1]
            linarith
        · rw [Set.indicator_of_notMem hx]
          exact add_nonneg (hu_test.nonneg x) (hholed_test.nonneg x)
      have hInd_val_μ : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m =
          (μ m (Set.Ioi t)).toReal := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
      calc (μ m (Set.Ioi t)).toReal
          = ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := hInd_val_μ.symm
        _ ≤ ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m := hle_ind
        _ < b := hm
  exact (ENNReal.tendsto_toReal_iff hμIoi_ne hνIoi_ne).mp hreal

/-- Negation preserves Lévy measures. -/
lemma isLevyMeasure_map_neg {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    (ν.map (fun x : ℝ ↦ -x)).IsLevyMeasure where
  zero := by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton (0 : ℝ))]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {0} = {0} := by
      ext x
      simp
    rw [hpre]
    exact hν.zero
  lintegral_lt_top := by
    have hmeas : Measurable fun x : ℝ ↦ min (‖x‖ₑ ^ 2) 1 :=
      (measurable_enorm.pow_const 2).min measurable_const
    rw [lintegral_map hmeas measurable_neg]
    simpa [norm_neg] using hν.lintegral_lt_top

private lemma isPuncturedTest_neg_comp {g : ℝ → ℝ} (hg : IsPuncturedTest g) :
    IsPuncturedTest (fun x : ℝ ↦ g (-x)) where
  continuous := hg.continuous.comp continuous_neg
  nonneg := fun x ↦ hg.nonneg _
  eventually_eq_zero := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    exact hzero (-x) (by simpa [abs_neg] using hx)
  tendsto_cocompact := by
    obtain ⟨l, hl⟩ := hg.tendsto_cocompact
    refine ⟨l, ?_⟩
    have hneg : Tendsto (fun x : ℝ ↦ -x) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      constructor
      · exact tendsto_neg_atBot_atTop.mono_right le_sup_right
      · exact tendsto_neg_atTop_atBot.mono_right le_sup_left
    simpa [Function.comp_def] using hl.comp hneg

/-- Vague convergence is preserved by pushing forward along negation. -/
lemma tendstoPunctured_map_neg {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (h : TendstoPunctured μ atTop ν) :
    TendstoPunctured (fun n ↦ (μ n).map (fun x : ℝ ↦ -x)) atTop
      (ν.map (fun x : ℝ ↦ -x)) := by
  intro g hg
  have hgneg : IsPuncturedTest (fun x : ℝ ↦ g (-x)) := isPuncturedTest_neg_comp hg
  have h1 := h (fun x : ℝ ↦ g (-x)) hgneg
  have hmap : ∀ μ' : Measure ℝ,
      ∫⁻ x, ENNReal.ofReal (g x) ∂((μ' : Measure ℝ).map (fun x : ℝ ↦ -x)) =
        ∫⁻ x, ENNReal.ofReal (g (-x)) ∂μ' := by
    intro μ'
    have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (g x) :=
      ENNReal.measurable_ofReal.comp hg.continuous.measurable
    exact lintegral_map hmeas measurable_neg
  simpa [hmap] using h1

/-- Vague convergence against a Lévy limit gives convergence of the negative tail masses at every
continuity threshold. -/
lemma tendsto_measure_Iio_of_tendstoPunctured {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hA : TendstoPunctured μ atTop ν) (hν : ν.IsLevyMeasure)
    (hμfin : ∀ n, μ n Set.univ < ∞) {t : ℝ} (ht : 0 < t) (hνnt : ν {-t} = 0) :
    Tendsto (fun n ↦ μ n (Set.Iio (-t))) atTop (𝓝 (ν (Set.Iio (-t)))) := by
  let μ' : ℕ → Measure ℝ := fun n ↦ (μ n).map (fun x : ℝ ↦ -x)
  let ν' : Measure ℝ := ν.map (fun x : ℝ ↦ -x)
  have hA' : TendstoPunctured μ' atTop ν' := tendstoPunctured_map_neg hA
  have hν' : ν'.IsLevyMeasure := isLevyMeasure_map_neg hν
  have hμ'fin : ∀ n, μ' n Set.univ < ∞ := fun n ↦ by
    have h := hμfin n
    simpa [μ', Measure.map_apply measurable_neg MeasurableSet.univ] using h
  have hν't : ν' {t} = 0 := by
    rw [show ν' = ν.map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg (measurableSet_singleton t)]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {t} = {-t} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre]
    exact hνnt
  have hconv := tendsto_measure_Ioi_of_tendstoPunctured hA' hν' hμ'fin ht hν't
  have heqL : ∀ n, μ' n (Set.Ioi t) = μ n (Set.Iio (-t)) := by
    intro n
    rw [show μ' n = (μ n).map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have heqR : ν' (Set.Ioi t) = ν (Set.Iio (-t)) := by
    rw [show ν' = ν.map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  simpa [heqL, heqR] using hconv

/-- The row law sum has finite total mass. -/
lemma row_sum_univ_lt_top (_hnull : IsNullArray ξ P) (n : ℕ) :
    (∑ j : Fin (m n), P.map (ξ n j)) Set.univ < ∞ := by
  have hsum : (∑ j : Fin (m n), P.map (ξ n j)) Set.univ = (m n : ℝ≥0∞) := by
    rw [Measure.finsetSum_apply]
    simp
  rw [hsum]
  exact ENNReal.natCast_lt_top (m n)

/-! ### Density of non-atoms of a finite measure on `ℝ` -/

private lemma countable_setOf_measure_singleton_ne_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Set.Countable {x : ℝ | μ {x} ≠ 0} := by
  classical
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ {x}}
  have hsub : {x : ℝ | μ {x} ≠ 0} ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨n, hnpos, hn⟩ := ENNReal.exists_nat_pos_inv_mul_lt (a := (1 : ℝ≥0∞))
      (b := μ {x}) (by simp) hx
    rw [mul_one] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    exact Set.mem_iUnion.mpr ⟨k, by simpa [A] using le_of_lt hn⟩
  have hfinA : ∀ n, (A n).Finite := by
    intro n
    by_contra hnot
    have hinf : (A n).Infinite := hnot
    have hcpos : (0 : ℝ≥0∞) < ((n + 1 : ℝ≥0∞)⁻¹) := by
      simp [ENNReal.inv_pos]
    obtain ⟨N, hNpos, hNgt⟩ := ENNReal.exists_nat_pos_mul_gt
      (a := ((n + 1 : ℝ≥0∞)⁻¹)) (b := μ Set.univ) hcpos.ne' (by simp)
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
    have hFmeas : ∀ x ∈ F, MeasurableSet ({x} : Set ℝ) := fun _ _ ↦ measurableSet_singleton _
    have hdisj : Set.PairwiseDisjoint (F : Set ℝ) (fun x : ℝ ↦ ({x} : Set ℝ)) := by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    have hsumF : μ (⋃ x ∈ F, ({x} : Set ℝ)) = ∑ x ∈ F, μ {x} :=
      measure_biUnion_finset hdisj hFmeas
    have hsum_le : ∑ x ∈ F, μ {x} ≤ μ Set.univ := by
      rw [← hsumF]
      exact measure_mono (Set.subset_univ _)
    have hsum_ge : ∑ x ∈ F, ((n + 1 : ℝ≥0∞)⁻¹) ≤ ∑ x ∈ F, μ {x} :=
      Finset.sum_le_sum fun x hx ↦ hFsub hx
    have hsum_const : ∑ x ∈ F, ((n + 1 : ℝ≥0∞)⁻¹) =
        (N : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) := by
      rw [Finset.sum_const, hFcard]
      simp [nsmul_eq_mul]
    have hle : (N : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ Set.univ := by
      rw [← hsum_const]
      exact hsum_ge.trans hsum_le
    exact (lt_irrefl (μ Set.univ)) (hNgt.trans_le hle)
  have hcount : (⋃ n, A n).Countable :=
    Set.countable_iUnion fun n ↦ (hfinA n).countable
  exact hcount.mono hsub

private lemma Ioo_uncountable {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hcnt
  let f : ℝ → ℝ := fun t ↦ a + (b - a) * (Real.exp t / (1 + Real.exp t))
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hs0 : 0 < Real.exp s := Real.exp_pos s
    have ht0 : 0 < Real.exp t := Real.exp_pos t
    have h1 : Real.exp s / (1 + Real.exp s) = Real.exp t / (1 + Real.exp t) := by
      have h2 : (b - a) * (Real.exp s / (1 + Real.exp s)) =
          (b - a) * (Real.exp t / (1 + Real.exp t)) := by
        have := congrArg (fun y ↦ y - a) hst
        dsimp [f] at this
        calc (b - a) * (Real.exp s / (1 + Real.exp s))
            = a + (b - a) * (Real.exp s / (1 + Real.exp s)) - a := by ring
          _ = a + (b - a) * (Real.exp t / (1 + Real.exp t)) - a := this
          _ = (b - a) * (Real.exp t / (1 + Real.exp t)) := by ring
      exact mul_left_cancel₀ hpos.ne' h2
    have h2 : Real.exp s = Real.exp t := by
      field_simp [show (1 : ℝ) + Real.exp s ≠ 0 by positivity,
        show (1 : ℝ) + Real.exp t ≠ 0 by positivity] at h1
      nlinarith
    exact Real.exp_injective h2
  have hrange : Set.range f ⊆ Set.Ioo a b := by
    rintro y ⟨t, rfl⟩
    have hs0 : 0 < Real.exp t := Real.exp_pos t
    have hpos : 0 < Real.exp t / (1 + Real.exp t) := by positivity
    have hlt1 : Real.exp t / (1 + Real.exp t) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hab) hpos]
    · nlinarith [mul_lt_mul_of_pos_left hlt1 (sub_pos.mpr hab)]
  have hrange_cnt : (Set.range f).Countable := hcnt.mono hrange
  have hpre : f ⁻¹' (Set.Ioo a b) = Set.univ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact hrange ⟨t, rfl⟩
  have : (Set.univ : Set ℝ).Countable := by
    have h1 : (f ⁻¹' Set.range f).Countable := hrange_cnt.preimage hf_inj
    simpa [hpre, Set.preimage_range] using h1
  exact Set.not_countable_univ this

/-- The non-atoms of a finite measure on `ℝ` are dense. -/
lemma dense_setOf_measure_singleton_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Dense {t : ℝ | μ {t} = 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hab : x - ε < x + ε := by linarith
  have hnot : ¬ (Set.Ioo (x - ε) (x + ε) ⊆ {t : ℝ | μ {t} ≠ 0}) := by
    intro hsub
    exact Ioo_uncountable hab
      ((countable_setOf_measure_singleton_ne_zero μ).mono hsub)
  rw [Set.not_subset] at hnot
  obtain ⟨t, htIoo, htzero⟩ := hnot
  have htzero' : μ {t} = 0 := by simpa using htzero
  refine ⟨t, ?_, htzero'⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [htIoo.1, htIoo.2]

/-- The continuity thresholds used for extremes: all negative numbers, and positive non-atoms of
the Lévy measure. -/
private def goodThresholds (ν : Measure ℝ) : Set ℝ :=
  {t : ℝ | t < 0} ∪ {t : ℝ | 0 < t ∧ ν {t} = 0}

private lemma dense_goodThresholds {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    Dense (goodThresholds ν) := by
  rw [Metric.dense_iff]
  intro x ε hε
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_self, abs_zero]
      exact hε
    · exact Or.inl hx
  · refine ⟨-ε / 2, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have : |-ε / 2 - 0| = ε / 2 := by
        rw [sub_zero, abs_of_neg (by linarith : -ε / 2 < 0)]
        ring
      rw [this]
      linarith
    · exact Or.inl (show -ε / 2 < 0 by linarith)
  · have hx4 : 0 < x / 4 := by linarith
    let μ : Measure ℝ := ν.restrict (Set.Ioi (x / 4))
    have hμfin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      rw [show μ Set.univ = ν (Set.Ioi (x / 4)) from Measure.restrict_apply_univ (Set.Ioi (x / 4))]
      have hsub : Set.Ioi (x / 4) ⊆ {t : ℝ | x / 4 ≤ |t|} := by
        intro t ht
        exact le_of_lt (lt_of_lt_of_le ht (le_abs_self t))
      exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν hx4)
    let δ : ℝ := min (ε / 2) (x / 4)
    have hδ : 0 < δ := lt_min (by linarith) hx4
    obtain ⟨t, htball, htμ⟩ := Metric.dense_iff.mp (dense_setOf_measure_singleton_eq_zero μ)
      x δ hδ
    have ht_dist : |t - x| < ε := by
      rw [Metric.mem_ball, Real.dist_eq] at htball
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      linarith [abs_sub_lt_iff.mp htball]
    have ht_gt : x / 4 < t := by
      rw [Metric.mem_ball, Real.dist_eq] at htball
      have hδle : δ ≤ x / 4 := min_le_right _ _
      have h1 := (abs_sub_lt_iff.mp htball).1
      have h2 := (abs_sub_lt_iff.mp htball).2
      linarith
    have htν : ν {t} = 0 := by
      have htμ' : μ {t} = 0 := by simpa using htμ
      have : μ {t} = ν ({t} ∩ Set.Ioi (x / 4)) := Measure.restrict_apply (measurableSet_singleton t)
      rw [this] at htμ' 
      have hinter : ({t} : Set ℝ) ∩ Set.Ioi (x / 4) = {t} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · intro hy; exact hy.1
        · intro hy; subst hy; exact ⟨rfl, ht_gt⟩
      rwa [hinter] at htμ' 
    refine ⟨t, ?_, Or.inr ⟨by linarith, htν⟩⟩
    rwa [Metric.mem_ball, Real.dist_eq]

/-- Convergence of distribution functions on a dense set implies weak convergence of probability
measures on `ℝ`. -/
private lemma tendsto_probabilityMeasure_of_dense_cdf {D : Set ℝ} (hD : Dense D)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hconv : ∀ t ∈ D, Tendsto (fun n ↦ (μs n : Measure ℝ).real (Set.Iic t)) atTop
      (𝓝 ((μ : Measure ℝ).real (Set.Iic t)))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  let S : Set (Set ℝ) :=
    {s | ∃ a ∈ D, ∃ b ∈ D, a < b ∧ s = Set.Ioc a b}
  have hpi : IsPiSystem S := by
    rintro s ⟨a, haD, b, hbD, hab, rfl⟩ t ⟨c, hcD, d, hdD, hcd, rfl⟩ hne
    obtain ⟨x, hx1, hx2⟩ := hne
    simp only [Set.mem_Ioc] at hx1 hx2
    have hlt : max a c < min b d :=
      lt_of_lt_of_le (max_lt hx1.1 hx2.1) (le_min hx1.2 hx2.2)
    have hmaxD : max a c ∈ D := by
      rcases le_total a c with hac | hca
      · simpa [max_eq_right hac] using hcD
      · simpa [max_eq_left hca] using haD
    have hminD : min b d ∈ D := by
      rcases le_total b d with hbd | hdb
      · simpa [min_eq_left hbd] using hbD
      · simpa [min_eq_right hdb] using hdD
    refine ⟨max a c, hmaxD, min b d, hminD, hlt, ?_⟩
    exact Set.Ioc_inter_Ioc
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro s ⟨a, haD, b, hbD, hab, rfl⟩
    exact measurableSet_Ioc
  have hnhds : ∀ (u : Set ℝ), IsOpen u → ∀ x ∈ u,
      ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hx
    let r : ℝ := ε / 4
    have hr : 0 < r := by positivity
    have hDens := Metric.dense_iff.mp hD
    obtain ⟨a, haBall, haD⟩ := hDens (x - ε / 2) r hr
    obtain ⟨b, hbBall, hbD⟩ := hDens (x + ε / 2) r hr
    rw [Metric.mem_ball, Real.dist_eq] at haBall hbBall
    have ha1 := (abs_sub_lt_iff.mp haBall).1
    have ha2 := (abs_sub_lt_iff.mp haBall).2
    have hb1 := (abs_sub_lt_iff.mp hbBall).1
    have hb2 := (abs_sub_lt_iff.mp hbBall).2
    dsimp [r] at ha1 ha2 hb1 hb2
    have hax : a < x := by linarith
    have hbx : x < b := by linarith
    refine ⟨Set.Ioc a b, ⟨a, haD, b, hbD, lt_trans hax hbx, rfl⟩, ?_, ?_⟩
    · exact Ioc_mem_nhds hax hbx
    · intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  have hmem : ∀ s ∈ S, Tendsto (fun n ↦ μs n s) atTop (𝓝 (μ s)) := by
    rintro s ⟨a, haD, b, hbD, hab, rfl⟩
    have hIa := hconv a haD
    have hIb := hconv b hbD
    have hIoc_eq : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hyb, hnot⟩
        exact ⟨not_le.mp hnot, hyb⟩
      · rintro ⟨hay, hyb⟩
        exact ⟨hyb, not_le.mpr hay⟩
    have hfin_s (n : ℕ) (X : Set ℝ) : (μs n : Measure ℝ) X ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      simpa using measure_mono (μ := (μs n : Measure ℝ)) (Set.subset_univ X)
    have hfin_μ (X : Set ℝ) : (μ : Measure ℝ) X ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      simpa using measure_mono (μ := (μ : Measure ℝ)) (Set.subset_univ X)
    have heq_s (n : ℕ) :
        (μs n : Measure ℝ).real (Set.Ioc a b) =
          (μs n : Measure ℝ).real (Set.Iic b) - (μs n : Measure ℝ).real (Set.Iic a) := by
      rw [← hIoc_eq]
      exact measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic
        (hfin_s n (Set.Iic b))
    have heq_μ :
        (μ : Measure ℝ).real (Set.Ioc a b) =
          (μ : Measure ℝ).real (Set.Iic b) - (μ : Measure ℝ).real (Set.Iic a) := by
      rw [← hIoc_eq]
      exact measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic
        (hfin_μ (Set.Iic b))
    have hreal : Tendsto (fun n ↦ (μs n : Measure ℝ).real (Set.Ioc a b)) atTop
        (𝓝 ((μ : Measure ℝ).real (Set.Ioc a b))) := by
      have hfun : (fun n ↦ (μs n : Measure ℝ).real (Set.Ioc a b)) =
          fun n ↦ (μs n : Measure ℝ).real (Set.Iic b) -
            (μs n : Measure ℝ).real (Set.Iic a) := funext heq_s
      rw [hfun, heq_μ]
      exact hIb.sub hIa
    have hENN_real := ENNReal.tendsto_ofReal hreal
    have hOfReal_s (n : ℕ) :
        ENNReal.ofReal ((μs n : Measure ℝ).real (Set.Ioc a b)) =
          (μs n : Measure ℝ) (Set.Ioc a b) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (hfin_s n (Set.Ioc a b))]
    have hOfReal_μ :
        ENNReal.ofReal ((μ : Measure ℝ).real (Set.Ioc a b)) =
          (μ : Measure ℝ) (Set.Ioc a b) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (hfin_μ (Set.Ioc a b))]
    have hENN : Tendsto (fun n ↦ (μs n : Measure ℝ) (Set.Ioc a b)) atTop
        (𝓝 ((μ : Measure ℝ) (Set.Ioc a b))) := by
      have hfun : (fun n ↦ ENNReal.ofReal ((μs n : Measure ℝ).real (Set.Ioc a b))) =
          fun n ↦ (μs n : Measure ℝ) (Set.Ioc a b) := funext hOfReal_s
      simpa [hfun, hOfReal_μ] using hENN_real
    have hNN := (ENNReal.tendsto_toNNReal (hfin_μ (Set.Ioc a b))).comp hENN
    simpa [ProbabilityMeasure.coeFn_def, Function.comp_def] using hNN
  exact hpi.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hnhds hmem

/-- A bounded measurable function whose support has finite measure is integrable. -/
private lemma integrable_of_bounded_support_subset {μ : Measure ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : Measurable g) (hC : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hsupp : Function.support g ⊆ S)
    (hS : μ S ≠ ∞) : Integrable g μ := by
  obtain ⟨C, hC⟩ := hC
  have hOn : IntegrableOn g S μ := by
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hS) hg.aestronglyMeasurable.restrict (max C 0)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hC x).trans (le_max_left _ _)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hOn

private lemma integral_sum_indicator {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {μ : Measure ℝ} {c : ι → ℝ} {S : ι → Set ℝ} (hSmeas : ∀ i, MeasurableSet (S i))
    (hSfin : ∀ i ∈ s, μ (S i) ≠ ∞) :
    ∫ x, (∑ i ∈ s, c i * Set.indicator (S i) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i ∈ s, c i * μ.real (S i) := by
  have hint : ∀ i ∈ s, Integrable (fun x ↦ c i * Set.indicator (S i) (fun _ ↦ (1 : ℝ)) x) μ := by
    intro i hi
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator (hSmeas i)))
      ⟨|c i|, fun x ↦ ?_⟩ ?_ (hSfin i hi)
    · rw [abs_mul]
      have h1 : |Set.indicator (S i) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ S i <;> simp [hx]
      calc |c i| * |Set.indicator (S i) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |c i| * 1 := by gcongr
        _ = |c i| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hSmeas i), setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_step_partition {μ : Measure ℝ} {t : ℕ → ℝ} {N : ℕ} {t0 : ℝ}
    (_ht0 : 0 < t0)
    (hsub : ∀ i : Fin N, Set.Ioc (t i.1) (t (i.1 + 1)) ⊆ {x : ℝ | t0 < |x|})
    (hsub' : ∀ i : Fin N, Set.Ico (-t (i.1 + 1)) (-t i.1) ⊆ {x : ℝ | t0 < |x|})
    (hsubT : Set.Ioi (t N) ⊆ {x : ℝ | t0 < |x|})
    (hsubT' : Set.Iio (-t N) ⊆ {x : ℝ | t0 < |x|})
    (hμfin : μ {x : ℝ | t0 < |x|} ≠ ∞) (l : ℝ) (a b : Fin N → ℝ) :
    ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ =
      l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
  classical
  have hTfin : μ (Set.Ioi (t N)) ≠ ∞ :=
    ne_top_of_le_ne_top hμfin (measure_mono fun x hx => hsubT hx)
  have hT'fin : μ (Set.Iio (-t N)) ≠ ∞ :=
    ne_top_of_le_ne_top hμfin (measure_mono fun x hx => hsubT' hx)
  have hIfin : ∀ i : Fin N, μ (Set.Ioc (t i.1) (t (i.1 + 1))) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hμfin (measure_mono (hsub i))
  have hI'fin : ∀ i : Fin N, μ (Set.Ico (-t (i.1 + 1)) (-t i.1)) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hμfin (measure_mono (hsub' i))
  have hpos_meas : ∀ i : Fin N, MeasurableSet (Set.Ioc (t i.1) (t (i.1 + 1))) := fun _ => measurableSet_Ioc
  have hneg_meas : ∀ i : Fin N, MeasurableSet (Set.Ico (-t (i.1 + 1)) (-t i.1)) := fun _ => measurableSet_Ico
  have hTint : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioi)) ⟨|l|, fun x ↦ ?_⟩ ?_ hTfin
    · rw [abs_mul]
      have h1 : |Set.indicator (Set.Ioi (t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ Set.Ioi (t N) <;> simp [hx]
      calc |l| * |Set.indicator (Set.Ioi (t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |l| * 1 := by gcongr
        _ = |l| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  have hT'int : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator measurableSet_Iio)) ⟨|l|, fun x ↦ ?_⟩ ?_ hT'fin
    · rw [abs_mul]
      have h1 : |Set.indicator (Set.Iio (-t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ Set.Iio (-t N) <;> simp [hx]
      calc |l| * |Set.indicator (Set.Iio (-t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |l| * 1 := by gcongr
        _ = |l| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  have hPint : Integrable (fun x : ℝ ↦
      ∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) μ := by
    have hsum := integrable_finsetSum (s := Finset.univ) (f := fun i : Fin N ↦ fun x : ℝ ↦
      a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x)
      (fun i _ ↦ by
        refine integrable_of_bounded_support_subset
          (measurable_const.mul (measurable_const.indicator (hpos_meas i))) ⟨|a i|, fun x ↦ ?_⟩ ?_ (hIfin i)
        · rw [abs_mul]
          have h1 : |Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
            by_cases hx : x ∈ Set.Ioc (t i.1) (t (i.1 + 1)) <;> simp [hx]
          calc |a i| * |Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |a i| * 1 := by gcongr
            _ = |a i| := mul_one _
        · intro x hx
          by_contra hxS
          apply hx
          simp [Set.indicator_of_notMem hxS])
    simpa [integrable_finsetSum] using hsum
  have hNint : Integrable (fun x : ℝ ↦
      ∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x) μ := by
    have hsum := integrable_finsetSum (s := Finset.univ) (f := fun i : Fin N ↦ fun x : ℝ ↦
      b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)
      (fun i _ ↦ by
        refine integrable_of_bounded_support_subset
          (measurable_const.mul (measurable_const.indicator (hneg_meas i))) ⟨|b i|, fun x ↦ ?_⟩ ?_ (hI'fin i)
        · rw [abs_mul]
          have h1 : |Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
            by_cases hx : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1) <;> simp [hx]
          calc |b i| * |Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |b i| * 1 := by gcongr
            _ = |b i| := mul_one _
        · intro x hx
          by_contra hxS
          apply hx
          simp [Set.indicator_of_notMem hxS])
    simpa [integrable_finsetSum] using hsum
  have hT'val : ∫ x, l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x ∂μ =
      l * μ.real (Set.Iio (-t N)) := by
    rw [integral_const_mul, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
      mul_one]
  have hTval : ∫ x, l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x ∂μ =
      l * μ.real (Set.Ioi (t N)) := by
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one]
  have hPval : ∫ x, (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1))) :=
    integral_sum_indicator Finset.univ hpos_meas (fun i _ ↦ hIfin i)
  have hNval : ∫ x, (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) :=
    integral_sum_indicator Finset.univ hneg_meas (fun i _ ↦ hI'fin i)
  have hrearr : (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) =
      fun x : ℝ ↦
        (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
          l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) +
        ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
          (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) := by
    funext x
    ring
  rw [hrearr]
  have hintA : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
      l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    convert hT'int.add hTint using 1
  have hintB : Integrable (fun x : ℝ ↦
      (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
      (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) μ := by
    convert hPint.add hNint using 1
  have h1 : ∫ x, ((l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) +
        ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x))) ∂μ =
      ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) ∂μ +
      ∫ x, ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ :=
    integral_add hintA hintB
  have h2 : ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) := by
    rw [integral_add hT'int hTint, hT'val, hTval]
  have h3 : ∫ x, ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ =
      (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
    rw [integral_add hPint hNint, hPval, hNval]
  rw [h1, h2, h3]
  ring

omit [IsProbabilityMeasure P] in
private lemma row_sum_apply_eq_sum (hnull : IsNullArray ξ P) (B : Set ℝ) (hB : MeasurableSet B)
    (n : ℕ) :
    (∑ j : Fin (m n), P.map (ξ n j)) B = ∑ j : Fin (m n), P {ω | ξ n j ω ∈ B} := by
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_apply (hnull.measurable n j) hB]
  rfl

private lemma tendsto_row_measureReal_Ioi (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν)
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi t)) atTop
      (𝓝 (ν.real (Set.Ioi t))) := by
  have h := tendsto_measure_Ioi_of_tendstoPunctured hA hν (row_sum_univ_lt_top hnull) ht hνt
  have hfin : ν (Set.Ioi t) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hto := (ENNReal.tendsto_toReal hfin).comp h
  have hrow : ∀ n, (∑ j : Fin (m n), P.map (ξ n j)) (Set.Ioi t) =
      ∑ j : Fin (m n), P {ω | t < ξ n j ω} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Ioi n]
    rfl
  simpa [measureReal_def, hrow, Function.comp_def] using hto

private lemma tendsto_row_measureReal_Iio (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν)
    {t : ℝ} (ht : 0 < t) (hνt : ν {-t} = 0) :
    Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t))) atTop
      (𝓝 (ν.real (Set.Iio (-t)))) := by
  have h := tendsto_measure_Iio_of_tendstoPunctured hA hν (row_sum_univ_lt_top hnull) ht hνt
  have hfin : ν (Set.Iio (-t)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    have hx' : x < -t := hx
    have hneg : x < 0 := by linarith
    change t ≤ |x|
    rw [abs_of_neg hneg]
    linarith
  have hto := (ENNReal.tendsto_toReal hfin).comp h
  have hrow : ∀ n, (∑ j : Fin (m n), P.map (ξ n j)) (Set.Iio (-t)) =
      ∑ j : Fin (m n), P {ω | ξ n j ω < -t} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Iio n]
    rfl
  simpa [measureReal_def, hrow, Function.comp_def] using hto

/-- If the distribution function above zero of the image of `M` has the Poisson-extreme form,
then `M` has no atom at every positive point that is not an atom of the intensity measure. -/
private lemma measureReal_map_singleton_eq_zero_of_cdf_exp
    {M : Ω₁ → ℝ} (_hM : AEMeasurable M P₁) {κ : Measure ℝ}
    (hκfin : ∀ s : ℝ, 0 < s → κ (Set.Ioi s) ≠ ∞)
    (hCDF : ∀ s : ℝ, 0 < s →
      (P₁.map M).real (Set.Iic s) = Real.exp (-(κ (Set.Ioi s)).toReal))
    {t : ℝ} (ht : 0 < t) (hκt : κ {t} = 0) :
    (P₁.map M).real {t} = 0 := by
  classical
  let μ : Measure ℝ := P₁.map M
  let s : ℕ → ℝ :=
    fun k ↦ t * ((((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1))
  have hs_pos : ∀ k : ℕ, 0 < s k := by
    intro k
    dsimp [s]
    positivity
  have hs_lt : ∀ k : ℕ, s k < t := by
    intro k
    dsimp [s]
    have hden : 0 < (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hratio : (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1) < 1 := by
      rw [div_lt_one hden]
      linarith
    have hpos : 0 < (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1) := by positivity
    nlinarith [ht]
  have hs_mono : Monotone s := by
    intro m n hmn
    dsimp [s]
    have hposm : 0 < (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have hposn : 0 < (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hmn' : (((m + 1 : ℕ) : ℝ)) ≤ (((n + 1 : ℕ) : ℝ)) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)
    have hratio : (((m + 1 : ℕ) : ℝ)) / ((((m + 1 : ℕ) : ℝ)) + 1) ≤
        (((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ)) + 1) := by
      rw [div_le_div_iff₀ hposm hposn]
      nlinarith
    exact mul_le_mul_of_nonneg_left hratio ht.le
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    have hbase : Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1)) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop (1 : ℝ))
    have hmul := hbase.const_mul t
    simpa [s] using hmul
  let A : ℕ → Set ℝ := fun k ↦ Set.Ioi (s k)
  have hAanti : Antitone A := by
    intro m n hmn x hx
    simp only [A, Set.mem_Ioi] at hx ⊢
    exact lt_of_le_of_lt (hs_mono hmn) hx
  have hinter : (⋂ k : ℕ, A k) = Set.Ici t := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      have hxlt : x < t := lt_of_not_ge hnot
      have hev : ∀ᶠ k : ℕ in atTop, x < s k :=
        hs_tend.eventually (Ioi_mem_nhds hxlt)
      obtain ⟨k, hk⟩ := hev.exists
      have hxk : x ∈ A k := Set.mem_iInter.mp hx k
      simp only [A, Set.mem_Ioi] at hxk
      exact (not_lt_of_ge hxk.le) hk
    · intro hx
      rw [Set.mem_iInter]
      intro k
      simp only [A]
      exact lt_of_lt_of_le (hs_lt k) hx
  have hIci_eq : Set.Ici t = Set.Ioi t ∪ {t} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h : t < x
      · exact Or.inl h
      · exact Or.inr (le_antisymm (not_lt.mp h) hx)
    · rintro (h | rfl)
      · exact h.le
      · exact le_rfl
  have hIci_measure : κ (Set.Ici t) = κ (Set.Ioi t) := by
    rw [hIci_eq, measure_union]
    · simp [hκt]
    · exact Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl t h)
    · exact measurableSet_singleton t
  have hκ_t_fin : κ (Set.Ioi t) ≠ ∞ := by
    refine ne_top_of_le_ne_top (hκfin (t / 2) (by positivity)) ?_
    exact measure_mono (Set.Ioi_subset_Ioi (by linarith))
  have hκseq_enn : Tendsto (fun k ↦ κ (A k)) atTop (𝓝 (κ (Set.Ioi t))) := by
    have hA0eq : A 0 = Set.Ioi (t / 2) := by
      dsimp [A, s]
      congr 1
      norm_num
      ring
    have hA0 : κ (A 0) ≠ ∞ := by
      rw [hA0eq]
      exact hκfin (t / 2) (by positivity)
    have h := tendsto_measure_iInter_atTop (μ := κ) (s := A)
      (fun k ↦ measurableSet_Ioi.nullMeasurableSet) hAanti ⟨0, hA0⟩
    have h' : Tendsto (fun k ↦ κ (A k)) atTop (𝓝 (κ (Set.Ici t))) := by
      simpa [hinter, Function.comp_def] using h
    simpa [hIci_measure] using h'
  have hκseq : Tendsto (fun k ↦ (κ (A k)).toReal) atTop (𝓝 ((κ (Set.Ioi t)).toReal)) :=
    (ENNReal.tendsto_toReal hκ_t_fin).comp hκseq_enn
  have hCDFseq : Tendsto (fun k ↦ μ.real (Set.Iic (s k))) atTop
      (𝓝 (μ.real (Set.Iic t))) := by
    have hexp0 : Tendsto (fun k ↦ Real.exp (-(κ (A k)).toReal)) atTop
        (𝓝 (Real.exp (-(κ (Set.Ioi t)).toReal))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hκseq.neg
    have hEqFun : (fun k : ℕ ↦ μ.real (Set.Iic (s k))) =
        fun k : ℕ ↦ Real.exp (-(κ (A k)).toReal) := by
      funext k
      simpa [A] using hCDF (s k) (hs_pos k)
    rw [hEqFun, hCDF t ht]
    exact hexp0
  have hUnion : (⋃ k : ℕ, Set.Iic (s k)) = Set.Iio t := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      exact lt_of_le_of_lt (Set.mem_Iic.mp hk) (hs_lt k)
    · intro hx
      have hev : ∀ᶠ k : ℕ in atTop, x < s k :=
        hs_tend.eventually (Ioi_mem_nhds hx)
      obtain ⟨k, hk⟩ := hev.exists
      rw [Set.mem_iUnion]
      exact ⟨k, hk.le⟩
  have hCDFunion : Tendsto (fun k ↦ μ.real (Set.Iic (s k))) atTop
      (𝓝 (μ.real (Set.Iio t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun k ↦ Set.Iic (s k))
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (hs_mono hmn))
    have h'enn : Tendsto (fun k ↦ μ (Set.Iic (s k))) atTop (𝓝 (μ (Set.Iio t))) := by
      simpa [Function.comp_def, hUnion] using h
    have h' : Tendsto (fun k ↦ (μ (Set.Iic (s k))).toReal) atTop
        (𝓝 ((μ (Set.Iio t)).toReal)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iio t))).comp h'enn
    simpa [measureReal_def] using h'
  have hIcc_eq_Iio : μ.real (Set.Iic t) = μ.real (Set.Iio t) :=
    tendsto_nhds_unique hCDFseq hCDFunion
  have hsplit : μ.real (Set.Iic t) = μ.real (Set.Iio t) + μ.real {t} := by
    have h_eq : Set.Iic t = Set.Iio t ∪ {t} := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_or_eq_of_le hx with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
      · rintro (h | rfl)
        · exact h.le
        · exact le_rfl
    rw [h_eq]
    exact measureReal_union (Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl t h))
      (measurableSet_singleton t)
  linarith

/-- The step function adapted to a finite increasing partition of the positive axis and its
reflection. -/
private noncomputable def stepPartition {N : ℕ} (t : ℕ → ℝ) (l : ℝ) (a b : Fin N → ℝ)
    (x : ℝ) : ℝ :=
  l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
    l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
    (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
    (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)

/-- In every nonempty positive interval there is a point which is a non-atom of both `ν` and
the reflected measure `ν.map (-·)`. -/
private lemma exists_pos_nonatom_both {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ ν {t} = 0 ∧ ν {-t} = 0 := by
  classical
  let μ₁ : Measure ℝ := ν.restrict (Set.Ioi (a / 2))
  let μ₂ : Measure ℝ := (ν.map (fun x : ℝ ↦ -x)).restrict (Set.Ioi (a / 2))
  let μ : Measure ℝ := μ₁ + μ₂
  have hνIoi : ν (Set.Ioi (a / 2)) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν (a := a / 2) (by positivity))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hνnegIoi : (ν.map (fun x : ℝ ↦ -x)) (Set.Ioi (a / 2)) < ∞ := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (a / 2) = Set.Iio (-(a / 2)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre]
    refine lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν (a := a / 2) (by positivity))
    intro x hx
    simp only [Set.mem_Iio] at hx
    have hneg : x < 0 := by linarith
    change a / 2 ≤ |x|
    rw [abs_of_neg hneg]
    linarith
  let nodeFinite₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simpa [μ₁] using hνIoi
  let nodeFinite₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    simpa [μ₂] using hνnegIoi
  let nodeFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change μ₁ Set.univ + μ₂ Set.univ < ∞
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ₁ Set.univ, measure_lt_top μ₂ Set.univ⟩
  have hDense := Metric.dense_iff.mp (dense_setOf_measure_singleton_eq_zero μ)
  let mid : ℝ := (a + b) / 2
  let rad : ℝ := (b - a) / 4
  have hrad : 0 < rad := by dsimp [rad]; linarith
  obtain ⟨t, htball, htμ⟩ := hDense mid rad hrad
  rw [Metric.mem_ball, Real.dist_eq] at htball
  have htb := abs_sub_lt_iff.mp htball
  have hat : a < t := by
    dsimp [mid, rad] at htb
    have := htb.1
    linarith
  have htb' : t < b := by
    dsimp [mid, rad] at htb
    have := htb.2
    linarith
  have htμ0 : μ {t} = 0 := by simpa using htμ
  have hμeq : μ {t} = μ₁ {t} + μ₂ {t} := Measure.add_apply μ₁ μ₂ {t}
  have hμ10 : μ₁ {t} = 0 := by
    have : μ₁ {t} + μ₂ {t} = 0 := by simpa [hμeq] using htμ0
    exact (add_eq_zero.mp this).1
  have hμ20 : μ₂ {t} = 0 := by
    have : μ₁ {t} + μ₂ {t} = 0 := by simpa [hμeq] using htμ0
    exact (add_eq_zero.mp this).2
  have hνt : ν {t} = 0 := by
    have h := hμ10
    dsimp [μ₁] at h
    rw [Measure.restrict_apply (measurableSet_singleton t)] at h
    have hinter : ({t} : Set ℝ) ∩ Set.Ioi (a / 2) = {t} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · intro h; subst h; exact ⟨rfl, by linarith⟩
    simpa [hinter] using h
  have hνnt : ν {-t} = 0 := by
    have h := hμ20
    dsimp [μ₂] at h
    rw [Measure.restrict_apply (measurableSet_singleton t)] at h
    have hinter : ({t} : Set ℝ) ∩ Set.Ioi (a / 2) = {t} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · intro h'; subst h'; exact ⟨rfl, by linarith⟩
    rw [hinter] at h
    rw [Measure.map_apply measurable_neg (measurableSet_singleton t)] at h
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {t} = {-t} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro hy <;> linarith
    simpa [hpre] using h
  exact ⟨t, hat, htb', hνt, hνnt⟩

private lemma exists_Fin_Ioc_of_lt_le {t : ℕ → ℝ} :
    ∀ (N : ℕ) (x : ℝ), t 0 < x → x ≤ t N → ∃ i : Fin N, x ∈ Set.Ioc (t i.1) (t (i.1 + 1))
  | 0, x, hx0, hxle => by linarith
  | N + 1, x, hx0, hxle => by
      by_cases hxN : x ≤ t N
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le N x hx0 hxN
        exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
      · have hxN' : t N < x := lt_of_not_ge hxN
        exact ⟨⟨N, Nat.lt_succ_self N⟩, ⟨hxN', hxle⟩⟩

private lemma sum_Ioc_indicator_eq_of_mem {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {i : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ioc (t i.1) (t (i.1 + 1))) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
      intro hj
      simp only [Set.mem_Ioc] at hx hj
      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t (j.1 + 1) ≤ t i.1 := ht.monotone (Nat.succ_le_of_lt hlt)
        linarith [hx.1]
      · have hle : t (i.1 + 1) ≤ t j.1 := ht.monotone (Nat.succ_le_of_lt hgt)
        linarith [hx.2, hj.1]
    simp [Set.indicator_of_notMem hnot]
  · intro hi
    simp at hi

private lemma sum_Ioc_indicator_eq_zero_of_le {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : x ≤ t 0) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have h0j : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ioc_indicator_eq_zero_of_gt {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : t N < x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have hle : t (j.1 + 1) ≤ t N := by
      exact ht.monotone (by omega)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ioc_indicator_eq_zero_of_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {t0 : ℝ} (ht0 : 0 < t0) (hzero : t 0 = t0) {x : ℝ} (hx : x < 0) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have h0j : 0 < t j.1 := by
      have : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
      linarith
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_of_mem {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {i : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1)) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
      intro hj
      simp only [Set.mem_Ico] at hx hj
      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t (j.1 + 1) ≤ t i.1 := ht.monotone (Nat.succ_le_of_lt hlt)
        linarith [hx.2, hj.1]
      · have hle : t (i.1 + 1) ≤ t j.1 := ht.monotone (Nat.succ_le_of_lt hgt)
        linarith [hx.1, hj.2]
    simp [Set.indicator_of_notMem hnot]
  · intro hi
    simp at hi

private lemma sum_Ico_indicator_eq_zero_of_ge_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : -t 0 ≤ x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have h0j : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_zero_of_lt_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : x < -t N) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have hle : t (j.1 + 1) ≤ t N := ht.monotone (by omega)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_zero_of_pos {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {t0 : ℝ} (ht0 : 0 < t0) (hzero : t 0 = t0) {x : ℝ} (hx : 0 < x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have h0j : 0 < t j.1 := by
      have : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
      linarith
    linarith
  simp [Set.indicator_of_notMem hnot]

omit [IsProbabilityMeasure P] in
/-- Real-valued tail convergence of the row sums at a positive good threshold. -/
private lemma row_measureReal_Ioi_of_tail (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi t)) atTop
      (𝓝 (ν.real (Set.Ioi t))) := by
  have h := hpos t ht hνt
  have hrow : ∀ n : ℕ,
      (∑ j : Fin (m n), P.map (ξ n j)) (Set.Ioi t) =
        ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Ioi n]
    rfl
  have h' : Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)) (Set.Ioi t)) atTop
      (𝓝 (ν (Set.Ioi t))) := by
    simpa [hrow] using h
  have hνfin : ν (Set.Ioi t) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hto := (ENNReal.tendsto_toReal hνfin).comp h'
  simpa [measureReal_def, Function.comp_def] using hto

omit [IsProbabilityMeasure P] in
/-- Real-valued negative-tail convergence of the row sums at a positive good threshold. -/
private lemma row_measureReal_Iio_of_tail (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t}) atTop
        (𝓝 (ν (Set.Iio (-t)))))
    {t : ℝ} (ht : 0 < t) (hνt : ν {-t} = 0) :
    Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t))) atTop
      (𝓝 (ν.real (Set.Iio (-t)))) := by
  have h := hneg t ht hνt
  have hrow : ∀ n : ℕ,
      (∑ j : Fin (m n), P.map (ξ n j)) (Set.Iio (-t)) =
        ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Iio n]
    rfl
  have h' : Tendsto (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)) (Set.Iio (-t))) atTop
      (𝓝 (ν (Set.Iio (-t)))) := by
    simpa [hrow] using h
  have hνfin : ν (Set.Iio (-t)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    have hx' : x < -t := hx
    have hnegx : x < 0 := by linarith
    change t ≤ |x|
    rw [abs_of_neg hnegx]
    linarith
  have hto := (ENNReal.tendsto_toReal hνfin).comp h'
  simpa [measureReal_def, Function.comp_def] using hto

/-- Integrals of a fixed reflected step partition converge under the assumed tail threshold
limits. -/
private lemma tendsto_integral_stepPartition_of_tail (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t}) atTop
        (𝓝 (ν (Set.Iio (-t)))))
    {N : ℕ} {t : ℕ → ℝ} (ht0 : 0 < t 0) (htmono : StrictMono t)
    (hgood : ∀ i : ℕ, i ≤ N → ν {t i} = 0 ∧ ν {-t i} = 0)
    (l : ℝ) (a b : Fin N → ℝ) :
    Tendsto (fun n ↦ ∫ x, stepPartition t l a b x ∂(∑ j : Fin (m n), P.map (ξ n j)))
      atTop (𝓝 (∫ x, stepPartition t l a b x ∂ν)) := by
  classical
  have htpos : ∀ i : ℕ, i ≤ N → 0 < t i := fun i hi ↦ lt_of_lt_of_le ht0
    (htmono.monotone (Nat.zero_le i))
  have hIoi : ∀ i : ℕ, i ≤ N → Tendsto
      (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi (t i))) atTop
      (𝓝 (ν.real (Set.Ioi (t i)))) := fun i hi ↦
    row_measureReal_Ioi_of_tail hnull hν hpos (htpos i hi) (hgood i hi).1
  have hIio : ∀ i : ℕ, i ≤ N → Tendsto
      (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t i))) atTop
      (𝓝 (ν.real (Set.Iio (-t i)))) := fun i hi ↦
    row_measureReal_Iio_of_tail hnull hν hneg (htpos i hi) (hgood i hi).2
  have hμfin : ∀ n : ℕ, (∑ j : Fin (m n), P.map (ξ n j)) {x : ℝ | t 0 < |x|} ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (ne_of_lt (row_sum_univ_lt_top hnull n)) ?_
    exact measure_mono (Set.subset_univ _)
  have hνfin : ν {x : ℝ | t 0 < |x|} ≠ ∞ := by
    refine ne_of_lt ?_
    have hsub : {x : ℝ | t 0 < |x|} ⊆ {x : ℝ | t 0 ≤ |x|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le
    exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν ht0)
  have hsubP : ∀ i : Fin N, Set.Ioc (t i.1) (t (i.1 + 1)) ⊆ {x : ℝ | t 0 < |x|} := by
    intro i x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hx ⊢
    have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
    have hposi : 0 < t i.1 := lt_of_lt_of_le ht0 h0i
    have hposx : 0 < x := lt_trans hposi hx.1
    rw [abs_of_pos hposx]
    exact lt_of_le_of_lt h0i hx.1
  have hsubN : ∀ i : Fin N, Set.Ico (-t (i.1 + 1)) (-t i.1) ⊆ {x : ℝ | t 0 < |x|} := by
    intro i x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ico] at hx ⊢
    have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
    have hnegx : x < 0 := by linarith [htpos i.1 (by omega), hx.2]
    rw [abs_of_neg hnegx]
    linarith [h0i, hx.2]
  have hsubT : Set.Ioi (t N) ⊆ {x : ℝ | t 0 < |x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hx ⊢
    have h0N : t 0 ≤ t N := htmono.monotone (Nat.zero_le _)
    have hposN : 0 < t N := lt_of_lt_of_le ht0 h0N
    have hposx : 0 < x := lt_trans hposN hx
    rw [abs_of_pos hposx]
    exact lt_of_le_of_lt h0N hx
  have hsubT' : Set.Iio (-t N) ⊆ {x : ℝ | t 0 < |x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hx ⊢
    have h0N : t 0 ≤ t N := htmono.monotone (Nat.zero_le _)
    have hposN : 0 < t N := lt_of_lt_of_le ht0 h0N
    have hnegx : x < 0 := by linarith
    rw [abs_of_neg hnegx]
    linarith
  have hstep_eq : ∀ μ : Measure ℝ, μ {x : ℝ | t 0 < |x|} ≠ ∞ →
      ∫ x, stepPartition t l a b x ∂μ =
        l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) +
          (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
          (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
    intro μ hμfin'
    change ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ = _
    exact integral_step_partition ht0 hsubP hsubN hsubT hsubT' hμfin' l a b
  -- convergence of the elementary terms
  have hblock_pos : ∀ i : Fin N, Tendsto
      (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real
        (Set.Ioc (t i.1) (t (i.1 + 1)))) atTop
      (𝓝 (ν.real (Set.Ioc (t i.1) (t (i.1 + 1))))) := by
    intro i
    have hi := hIoi i.1 (by omega)
    have hi1 := hIoi (i.1 + 1) (by omega)
    have heqIoc : Set.Ioc (t i.1) (t (i.1 + 1)) = Set.Ioi (t i.1) \ Set.Ioi (t (i.1 + 1)) := by
      ext x; simp [Set.mem_Ioc]
    have heq (μ : Measure ℝ) (hfin : μ (Set.Ioi (t i.1)) ≠ ∞) :
        μ.real (Set.Ioc (t i.1) (t (i.1 + 1))) =
          μ.real (Set.Ioi (t i.1)) - μ.real (Set.Ioi (t (i.1 + 1))) := by
      rw [heqIoc]
      exact measureReal_sdiff (Set.Ioi_subset_Ioi (htmono.monotone (Nat.le_succ _))) measurableSet_Ioi hfin
    have heq_row : (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real
        (Set.Ioc (t i.1) (t (i.1 + 1)))) =
        fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi (t i.1)) -
          (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi (t (i.1 + 1))) := by
      funext n
      exact heq _ (measure_ne_top _ _)
    have hνIoi_fin : ν (Set.Ioi (t i.1)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hνfin (measure_mono fun x hx => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hx ⊢
      have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
      have hposx : 0 < x := lt_trans (lt_of_lt_of_le ht0 h0i) hx
      rw [abs_of_pos hposx]
      exact lt_of_le_of_lt h0i hx
    have heq_nu : ν.real (Set.Ioc (t i.1) (t (i.1 + 1))) =
        ν.real (Set.Ioi (t i.1)) - ν.real (Set.Ioi (t (i.1 + 1))) :=
      heq ν hνIoi_fin
    simpa [heq_row, heq_nu] using hi.sub hi1
  have hblock_neg : ∀ i : Fin N, Tendsto
      (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real
        (Set.Ico (-t (i.1 + 1)) (-t i.1))) atTop
      (𝓝 (ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1)))) := by
    intro i
    have hi := hIio i.1 (by omega)
    have hi1 := hIio (i.1 + 1) (by omega)
    have heqIco : Set.Ico (-t (i.1 + 1)) (-t i.1) =
        Set.Iio (-t i.1) \ Set.Iio (-t (i.1 + 1)) := by
      ext x; simp [Set.mem_Ico]
    have hsub : Set.Iio (-t (i.1 + 1)) ⊆ Set.Iio (-t i.1) := by
      intro x hx; simp only [Set.mem_Iio] at hx ⊢
      have := htmono.monotone (Nat.le_succ i.1)
      linarith
    have heq (μ : Measure ℝ) (hfin : μ (Set.Iio (-t i.1)) ≠ ∞) :
        μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) =
          μ.real (Set.Iio (-t i.1)) - μ.real (Set.Iio (-t (i.1 + 1))) := by
      rw [heqIco]
      exact measureReal_sdiff hsub measurableSet_Iio hfin
    have heq_row : (fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real
        (Set.Ico (-t (i.1 + 1)) (-t i.1))) =
        fun n ↦ (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t i.1)) -
          (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t (i.1 + 1))) := by
      funext n
      exact heq _ (measure_ne_top _ _)
    have hνIio_fin : ν (Set.Iio (-t i.1)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hνfin (measure_mono fun x hx => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hx ⊢
      have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
      have hnegx : x < 0 := by linarith [htpos i.1 (by omega), hx]
      rw [abs_of_neg hnegx]
      linarith
    have heq_nu : ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) =
        ν.real (Set.Iio (-t i.1)) - ν.real (Set.Iio (-t (i.1 + 1))) :=
      heq ν hνIio_fin
    simpa [heq_row, heq_nu] using hi.sub hi1
  have htail_pos := hIoi N (le_rfl)
  have htail_neg := hIio N (le_rfl)
  have hlim : Tendsto
      (fun n ↦ l * (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t N)) +
        l * (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * (∑ j : Fin (m n), P.map (ξ n j)).real
          (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * (∑ j : Fin (m n), P.map (ξ n j)).real
          (Set.Ico (-t (i.1 + 1)) (-t i.1)))) atTop
      (𝓝 (l * ν.real (Set.Iio (-t N)) + l * ν.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * ν.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1))))) := by
    refine ((tendsto_const_nhds.mul (by simpa using htail_neg)).add
      (tendsto_const_nhds.mul (by simpa using htail_pos))).add ?_ |>.add ?_
    · exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hblock_pos i)
    · exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hblock_neg i)
  have hfun : ∀ n : ℕ,
      ∫ x, stepPartition t l a b x ∂(∑ j : Fin (m n), P.map (ξ n j)) =
        l * (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Iio (-t N)) +
          l * (∑ j : Fin (m n), P.map (ξ n j)).real (Set.Ioi (t N)) +
          (∑ i : Fin N, a i * (∑ j : Fin (m n), P.map (ξ n j)).real
            (Set.Ioc (t i.1) (t (i.1 + 1)))) +
          (∑ i : Fin N, b i * (∑ j : Fin (m n), P.map (ξ n j)).real
            (Set.Ico (-t (i.1 + 1)) (-t i.1))) := fun n ↦ hstep_eq _ (hμfin n)
  have htarget : ∫ x, stepPartition t l a b x ∂ν =
      l * ν.real (Set.Iio (-t N)) + l * ν.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * ν.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) :=
    hstep_eq ν hνfin
  simpa [hfun, htarget] using hlim

/-- Convergence in distribution of the row maxima implies convergence of the positive tail sums
at every continuity threshold of the limiting Lévy measure. -/
lemma tendsto_sum_Ioi_of_iSup_tendstoInDistribution (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hmax : TendstoInDistribution (fun n ω ↦ ⨆ j : Fin (m n), ξ n j ω) atTop
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}) (fun _ ↦ P) P₁)
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω}) atTop
      (𝓝 (ν (Set.Ioi t))) := by
  classical
  let M : Ω₁ → ℝ := fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}
  have hMmeas : AEMeasurable M P₁ := aemeasurable_sSup_poisson_atoms hη hν
  have hκfin : ∀ s : ℝ, 0 < s → ν (Set.Ioi s) ≠ ∞ := by
    intro s hs
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν hs))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hCDF : ∀ s : ℝ, 0 < s →
      (P₁.map M).real (Set.Iic s) = Real.exp (-(ν (Set.Ioi s)).toReal) := by
    intro s hs
    rw [map_measureReal_apply_of_aemeasurable hMmeas measurableSet_Iic]
    exact measureReal_sSup_atoms_le hη hν hs
  have hreal_sing := measureReal_map_singleton_eq_zero_of_cdf_exp hMmeas hκfin hCDF ht hνt
  have hsing : (P₁.map M) {t} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top (P₁.map M) {t})).mp hreal_sing
  have hfront : (P₁.map M) (frontier (Set.Iic t)) = 0 :=
    measure_mono_null (frontier_Iic_subset t) hsing
  have hconv_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Iic t) hmax.tendsto hfront
  have hconv_real :=
    (ENNReal.tendsto_toReal (measure_ne_top (P₁.map M) (Set.Iic t))).comp hconv_enn
  have hreal_fun : (fun n : ℕ ↦
      (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), ξ n j ω)) (Set.Iic t) |>.toReal) =
      fun n : ℕ ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} := by
    funext n
    rw [← measureReal_def,
      map_measureReal_apply (Measurable.iSup fun j ↦ hnull.measurable n j)
        measurableSet_Iic]
    rfl
  have hreal_target : ((P₁.map M) (Set.Iic t)).toReal =
      P₁.real {ω : Ω₁ | M ω ≤ t} := by
    rw [← measureReal_def,
      map_measureReal_apply_of_aemeasurable hMmeas measurableSet_Iic]
    rfl
  have hCDFconv : Tendsto (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) atTop
      (𝓝 (P₁.real {ω : Ω₁ | M ω ≤ t})) := by
    have hconv_real' : Tendsto (fun n : ℕ ↦
        ((P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), ξ n j ω)) (Set.Iic t)).toReal) atTop
        (𝓝 (((P₁.map M) (Set.Iic t)).toReal)) := by
      simpa [Function.comp_def] using hconv_real
    rw [hreal_fun, hreal_target] at hconv_real'
    exact hconv_real'
  have htarget := measureReal_sSup_atoms_le hη hν ht
  have hexp : ENNReal.expNeg (ν (Set.Ioi t)) = Real.exp (-(ν (Set.Ioi t)).toReal) := by
    rw [ENNReal.expNeg, ite_eq_right (hκfin t ht)]
  have hCDFtail : Tendsto (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t})
      atTop (𝓝 (ENNReal.expNeg (ν (Set.Ioi t)))) := by
    simpa [M, htarget, hexp] using hCDFconv
  exact (tendsto_max_le_iff_tail_sum hnull ht (ν (Set.Ioi t))).mp hCDFtail

/-- Convergence in distribution of the reflected row maxima implies convergence of the negative
tail sums at every continuity threshold of the limiting Lévy measure. -/
lemma tendsto_sum_Iio_of_neg_iSup_tendstoInDistribution (hnull : IsNullArray ξ P)
    {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hmax : TendstoInDistribution (fun n ω ↦ ⨆ j : Fin (m n), -ξ n j ω) atTop
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}) (fun _ ↦ P) P₁)
    {t : ℝ} (ht : 0 < t) (hνt : ν {-t} = 0) :
    Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t}) atTop
      (𝓝 (ν (Set.Iio (-t)))) := by
  classical
  let M : Ω₁ → ℝ := fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}
  let κ : Measure ℝ := ν.map (fun x : ℝ ↦ -x)
  have hMmeas : AEMeasurable M P₁ := aemeasurable_sSup_poisson_neg_atoms hη hν
  have hκIoi : ∀ s : ℝ, κ (Set.Ioi s) = ν (Set.Iio (-s)) := by
    intro s
    rw [show κ = ν.map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have hκfin : ∀ s : ℝ, 0 < s → κ (Set.Ioi s) ≠ ∞ := by
    intro s hs
    rw [hκIoi s]
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν hs))
    intro x hx
    have hx' : x < -s := hx
    have hneg : x < 0 := by linarith
    change s ≤ |x|
    rw [abs_of_neg hneg]
    linarith
  have hCDF : ∀ s : ℝ, 0 < s →
      (P₁.map M).real (Set.Iic s) = Real.exp (-(κ (Set.Ioi s)).toReal) := by
    intro s hs
    rw [map_measureReal_apply_of_aemeasurable hMmeas measurableSet_Iic, hκIoi s]
    exact measureReal_sSup_neg_atoms_le hη hν hs
  have hκt : κ {t} = 0 := by
    rw [show κ = ν.map (fun x : ℝ ↦ -x) from rfl,
      Measure.map_apply measurable_neg (measurableSet_singleton t)]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {t} = {-t} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre]
    exact hνt
  have hreal_sing := measureReal_map_singleton_eq_zero_of_cdf_exp hMmeas hκfin hCDF ht hκt
  have hsing : (P₁.map M) {t} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top (P₁.map M) {t})).mp hreal_sing
  have hfront : (P₁.map M) (frontier (Set.Iic t)) = 0 :=
    measure_mono_null (frontier_Iic_subset t) hsing
  have hconv_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Iic t) hmax.tendsto hfront
  have hconv_real :=
    (ENNReal.tendsto_toReal (measure_ne_top (P₁.map M) (Set.Iic t))).comp hconv_enn
  have hreal_fun : (fun n : ℕ ↦
      (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω)) (Set.Iic t) |>.toReal) =
      fun n : ℕ ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t} := by
    funext n
    rw [← measureReal_def]
    exact map_measureReal_apply (μ := P)
      (f := fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω)
      (Measurable.iSup fun j ↦ (hnull.measurable n j).neg) measurableSet_Iic
  have hreal_target : ((P₁.map M) (Set.Iic t)).toReal =
      P₁.real {ω : Ω₁ | M ω ≤ t} := by
    rw [← measureReal_def,
      map_measureReal_apply_of_aemeasurable hMmeas measurableSet_Iic]
    rfl
  have hCDFconv : Tendsto
      (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t}) atTop
      (𝓝 (P₁.real {ω : Ω₁ | M ω ≤ t})) := by
    have hconv_real' : Tendsto (fun n : ℕ ↦
        ((P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω)) (Set.Iic t)).toReal) atTop
        (𝓝 (((P₁.map M) (Set.Iic t)).toReal)) := by
      simpa [Function.comp_def] using hconv_real
    rw [hreal_fun, hreal_target] at hconv_real'
    exact hconv_real'
  have htarget := measureReal_sSup_neg_atoms_le hη hν ht
  have hκtfin : κ (Set.Ioi t) ≠ ∞ := hκfin t ht
  have hexp : ENNReal.expNeg (ν (Set.Iio (-t))) =
      Real.exp (-(ν (Set.Iio (-t))).toReal) := by
    have hνfin : ν (Set.Iio (-t)) ≠ ∞ := by
      rw [← hκIoi t]
      exact hκtfin
    rw [ENNReal.expNeg, ite_eq_right hνfin]
  have hCDFtail : Tendsto
      (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t}) atTop
      (𝓝 (ENNReal.expNeg (ν (Set.Iio (-t))))) := by
    simpa [M, κ, htarget, hexp] using hCDFconv
  exact (tendsto_max_neg_le_iff_tail_sum hnull ht (ν (Set.Iio (-t)))).mp hCDFtail

/-! ### Convergence of the row maxima under vague convergence -/

omit [IsProbabilityMeasure P] in
private lemma measurable_iSup_row (hnull : IsNullArray ξ P) (n : ℕ) :
    Measurable (fun ω : Ω ↦ ⨆ j : Fin (m n), ξ n j ω) :=
  Measurable.iSup fun j ↦ hnull.measurable n j

omit [IsProbabilityMeasure P] in
private lemma measurable_iSup_neg_row (hnull : IsNullArray ξ P) (n : ℕ) :
    Measurable (fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω) :=
  Measurable.iSup fun j ↦ (hnull.measurable n j).neg

omit [IsProbabilityMeasure P] in
private lemma tendsto_iSup_le_real_of_neg (hnull : IsNullArray ξ P) {t : ℝ} (ht : t < 0) :
    Tendsto (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) atTop (𝓝 0) := by
  classical
  let ε : ℝ := -t / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsup := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.tendsto_iSup_measure_abs_gt hnull hε
  have hENN : Tendsto (fun n ↦ P {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
      (Eventually.of_forall fun n ↦ zero_le) ?_
    filter_upwards with n
    by_cases hm : m n = 0
    · have : IsEmpty (Fin (m n)) := ⟨fun j ↦ by have := j.isLt; omega⟩
      have hempty : {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hzero : (⨆ j : Fin (m n), ξ n j ω) = 0 := by simp
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · let j0 : Fin (m n) := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hsub : {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} ⊆
          {ω : Ω | ε < |ξ n j0 ω|} := by
        intro ω hω
        have hbdd : BddAbove (Set.range fun j : Fin (m n) ↦ ξ n j ω) :=
          (Set.finite_range _).bddAbove
        have hle : ξ n j0 ω ≤ (⨆ j : Fin (m n), ξ n j ω) := le_ciSup hbdd j0
        have hle' : ξ n j0 ω ≤ t := hle.trans hω
        have hneg : ξ n j0 ω < 0 := lt_of_le_of_lt hle' ht
        show ε < |ξ n j0 ω|
        rw [abs_of_neg hneg]
        dsimp [ε]
        linarith
      calc P {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}
          ≤ P {ω : Ω | ε < |ξ n j0 ω|} := measure_mono hsub
        _ ≤ ⨆ j : Fin (m n), P {ω : Ω | ε < |ξ n j ω|} :=
          le_iSup (fun j : Fin (m n) ↦ P {ω : Ω | ε < |ξ n j ω|}) j0
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hENN
  simpa [measureReal_def, Function.comp_def] using hreal

private lemma tendsto_iSup_le_Iic_of_tendstoPunctured (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν)
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t}) atTop
      (𝓝 (P₁.real {ω : Ω₁ | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}} ≤ t})) := by
  have htail_measure := tendsto_measure_Ioi_of_tendstoPunctured hA hν
    (row_sum_univ_lt_top hnull) ht hνt
  have hrow : ∀ n : ℕ,
      (∑ j : Fin (m n), P.map (ξ n j)) (Set.Ioi t) =
        ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Ioi n]
    rfl
  have htail : Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω}) atTop
      (𝓝 (ν (Set.Ioi t))) := by
    simpa [hrow] using htail_measure
  have hreal := (tendsto_max_le_iff_tail_sum hnull ht (ν (Set.Ioi t))).mpr htail
  have hνfin : ν (Set.Ioi t) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hexp : ENNReal.expNeg (ν (Set.Ioi t)) = Real.exp (-(ν (Set.Ioi t)).toReal) := by
    rw [ENNReal.expNeg, ite_eq_right hνfin]
  have htarget := measureReal_sSup_atoms_le hη hν ht
  simpa [htarget, hexp] using hreal

private lemma tendsto_neg_iSup_le_Iic_of_tendstoPunctured (hnull : IsNullArray ξ P)
    {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν)
    {t : ℝ} (ht : 0 < t) (hνt : ν {-t} = 0) :
    Tendsto (fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t}) atTop
      (𝓝 (P₁.real {ω : Ω₁ | sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}} ≤ t})) := by
  have htail_measure := tendsto_measure_Iio_of_tendstoPunctured hA hν
    (row_sum_univ_lt_top hnull) ht hνt
  have hrow : ∀ n : ℕ,
      (∑ j : Fin (m n), P.map (ξ n j)) (Set.Iio (-t)) =
        ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t} := by
    intro n
    rw [row_sum_apply_eq_sum hnull _ measurableSet_Iio n]
    rfl
  have htail : Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t}) atTop
      (𝓝 (ν (Set.Iio (-t)))) := by
    simpa [hrow] using htail_measure
  have hreal := (tendsto_max_neg_le_iff_tail_sum hnull ht (ν (Set.Iio (-t)))).mpr htail
  have hνfin : ν (Set.Iio (-t)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    have hx' : x < -t := hx
    have hneg : x < 0 := by linarith
    change t ≤ |x|
    rw [abs_of_neg hneg]
    linarith
  have hexp : ENNReal.expNeg (ν (Set.Iio (-t))) = Real.exp (-(ν (Set.Iio (-t))).toReal) := by
    rw [ENNReal.expNeg, ite_eq_right hνfin]
  have htarget := measureReal_sSup_neg_atoms_le hη hν ht
  simpa [htarget, hexp] using hreal

/-- Vague convergence away from zero yields convergence in distribution of the row maxima to the
largest nonnegative atom of the limiting Poisson process. -/
lemma tendstoInDistribution_iSup_of_tendstoPunctured (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν) :
    TendstoInDistribution (fun n ω ↦ ⨆ j : Fin (m n), ξ n j ω) atTop
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}) (fun _ ↦ P) P₁ := by
  classical
  let M : Ω₁ → ℝ := fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {y}}
  let μs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ ⟨P.map (fun ω ↦ ⨆ j : Fin (m n), ξ n j ω), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨P₁.map M, inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_dense_cdf (D := goodThresholds ν)
      (dense_goodThresholds hν) ?_
    intro t htD
    rcases htD with htneg | ⟨htpos, hνt⟩
    · change t < 0 at htneg
      have hrow := tendsto_iSup_le_real_of_neg hnull htneg
      have hempty : {ω : Ω₁ | M ω ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hM_nonneg : 0 ≤ M ω := Real.sSup_nonneg fun y hy ↦ hy.1
        linarith
      have hmap_n : ∀ n : ℕ, (μs n : Measure ℝ).real (Set.Iic t) =
          P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} := by
        intro n
        change (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), ξ n j ω)).real (Set.Iic t) = _
        rw [map_measureReal_apply (measurable_iSup_row hnull n) measurableSet_Iic]
        rfl
      have hmap_μ : (μ : Measure ℝ).real (Set.Iic t) = P₁.real {ω : Ω₁ | M ω ≤ t} := by
        change (P₁.map M).real (Set.Iic t) = _
        rw [map_measureReal_apply_of_aemeasurable
          (aemeasurable_sSup_poisson_atoms hη hν) measurableSet_Iic]
        rfl
      have hmap_fun : (fun n ↦ (μs n : Measure ℝ).real (Set.Iic t)) =
          fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} := funext hmap_n
      rw [hmap_fun, hmap_μ, hempty, measureReal_empty]
      exact hrow
    · have hrow := tendsto_iSup_le_Iic_of_tendstoPunctured hnull hν hη hA htpos hνt
      have hmap_n : ∀ n : ℕ, (μs n : Measure ℝ).real (Set.Iic t) =
          P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} := by
        intro n
        change (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), ξ n j ω)).real (Set.Iic t) = _
        rw [map_measureReal_apply (measurable_iSup_row hnull n) measurableSet_Iic]
        rfl
      have hmap_μ : (μ : Measure ℝ).real (Set.Iic t) = P₁.real {ω : Ω₁ | M ω ≤ t} := by
        change (P₁.map M).real (Set.Iic t) = _
        rw [map_measureReal_apply_of_aemeasurable
          (aemeasurable_sSup_poisson_atoms hη hν) measurableSet_Iic]
        rfl
      have hmap_fun : (fun n ↦ (μs n : Measure ℝ).real (Set.Iic t)) =
          fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), ξ n j ω) ≤ t} := funext hmap_n
      rw [hmap_fun, hmap_μ]
      simpa [M] using hrow
  refine ⟨fun n ↦ (measurable_iSup_row hnull n).aemeasurable,
    aemeasurable_sSup_poisson_atoms hη hν, ?_⟩
  simpa [μs, μ, M] using hweak

/-- Vague convergence away from zero yields convergence in distribution of the reflected row
maxima to the largest nonnegative reflected atom of the limiting Poisson process. -/
lemma tendstoInDistribution_neg_iSup_of_tendstoPunctured (hnull : IsNullArray ξ P)
    {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ}
    (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν) :
    TendstoInDistribution (fun n ω ↦ ⨆ j : Fin (m n), -ξ n j ω) atTop
      (fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}) (fun _ ↦ P) P₁ := by
  classical
  let M : Ω₁ → ℝ := fun ω ↦ sSup {y : ℝ | 0 ≤ y ∧ 0 < η ω {-y}}
  let μs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ ⟨P.map (fun ω ↦ ⨆ j : Fin (m n), -ξ n j ω), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨P₁.map M, inferInstance⟩
  have hweak : Tendsto μs atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_dense_cdf (D := goodThresholds (ν.map (fun x : ℝ ↦ -x)))
      (dense_goodThresholds (isLevyMeasure_map_neg hν)) ?_
    intro t htD
    rcases htD with htneg | ⟨htpos, hνt⟩
    · change t < 0 at htneg
      have hrow := tendsto_iSup_le_real_of_neg (ξ := fun n j ω ↦ -ξ n j ω)
        (P := P) (m := m) (Kallenberg.Internal.InfinitelyDivisible.IsNullArray.neg hnull) htneg
      have hempty : {ω : Ω₁ | M ω ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hM_nonneg : 0 ≤ M ω := Real.sSup_nonneg fun y hy ↦ hy.1
        linarith
      have hmap_n : ∀ n : ℕ, (μs n : Measure ℝ).real (Set.Iic t) =
          P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t} := by
        intro n
        change (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω)).real (Set.Iic t) = _
        rw [map_measureReal_apply (measurable_iSup_neg_row hnull n) measurableSet_Iic]
        rfl
      have hmap_μ : (μ : Measure ℝ).real (Set.Iic t) = P₁.real {ω : Ω₁ | M ω ≤ t} := by
        change (P₁.map M).real (Set.Iic t) = _
        rw [map_measureReal_apply_of_aemeasurable
          (aemeasurable_sSup_poisson_neg_atoms hη hν) measurableSet_Iic]
        rfl
      have hmap_fun : (fun n ↦ (μs n : Measure ℝ).real (Set.Iic t)) =
          fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t} := funext hmap_n
      rw [hmap_fun, hmap_μ, hempty, measureReal_empty]
      exact hrow
    · have hνneg : ν {-t} = 0 := by
        have hmap := hνt
        rw [Measure.map_apply measurable_neg (measurableSet_singleton t)] at hmap
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' {t} = {-t} := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor <;> intro h <;> linarith
        simpa [hpre] using hmap
      have hrow := tendsto_neg_iSup_le_Iic_of_tendstoPunctured hnull hν hη hA htpos hνneg
      have hmap_n : ∀ n : ℕ, (μs n : Measure ℝ).real (Set.Iic t) =
          P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t} := by
        intro n
        change (P.map (fun ω : Ω ↦ ⨆ j : Fin (m n), -ξ n j ω)).real (Set.Iic t) = _
        rw [map_measureReal_apply (measurable_iSup_neg_row hnull n) measurableSet_Iic]
        rfl
      have hmap_μ : (μ : Measure ℝ).real (Set.Iic t) = P₁.real {ω : Ω₁ | M ω ≤ t} := by
        change (P₁.map M).real (Set.Iic t) = _
        rw [map_measureReal_apply_of_aemeasurable
          (aemeasurable_sSup_poisson_neg_atoms hη hν) measurableSet_Iic]
        rfl
      have hmap_fun : (fun n ↦ (μs n : Measure ℝ).real (Set.Iic t)) =
          fun n ↦ P.real {ω : Ω | (⨆ j : Fin (m n), -ξ n j ω) ≤ t} := funext hmap_n
      rw [hmap_fun, hmap_μ]
      simpa [M] using hrow
  refine ⟨fun n ↦ (measurable_iSup_neg_row hnull n).aemeasurable,
    aemeasurable_sSup_poisson_neg_atoms hη hν, ?_⟩
  simpa [μs, μ, M] using hweak

private lemma exists_stepPartition_approx {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) {r : ℝ} (hr : 0 < r)
    (hrgood : ν {r} = 0 ∧ ν {-r} = 0) (hzero : ∀ x, |x| ≤ r → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (l : ℝ),
      t 0 = r ∧ StrictMono t ∧ (∀ i : ℕ, i ≤ N → ν {t i} = 0 ∧ ν {-t i} = 0) ∧
      ∀ x : ℝ, |f x - stepPartition t l (fun i : Fin N ↦ f (t i.1))
        (fun i : Fin N ↦ f (-t i.1)) x| ≤
          {y : ℝ | r < |y|}.indicator (fun _ ↦ ε) x := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hf.continuous.uniformContinuous_of_tendsto_cocompact hl) ε hε
  have hl' := hl
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hl'
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hl'.1 ε hε)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl'.2 ε hε)
  let R := max (-a₀) b₀
  have htail (x : ℝ) (hx : R ≤ |x|) : |f x - l| ≤ ε := by
    rw [← Real.dist_eq]
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx
      exact (ha₀ x (by linarith [(le_max_left (-a₀) b₀).trans hx])).le
    · rw [abs_of_nonneg hp] at hx
      exact (hb₀ x ((le_max_right (-a₀) b₀).trans hx)).le
  let d : ℝ := δ / 2
  have hd : 0 < d := half_pos hδ
  -- The grid gives non-atomic thresholds on all of ℕ, with gaps smaller than δ.
  have hchoose (i : ℕ) : ∃ u : ℝ, r + (i + 1 : ℝ) * d < u ∧
      u < r + (i + 1 : ℝ) * d + d ∧ ν {u} = 0 ∧ ν {-u} = 0 :=
    exists_pos_nonatom_both hν (by positivity) (lt_add_of_pos_right _ hd)
  choose u hu using hchoose
  let t : ℕ → ℝ | 0 => r | i + 1 => u i
  have hgrid (i : ℕ) : r + (i : ℝ) * d ≤ t i ∧ t i < r + (i : ℝ) * d + d := by
    cases i with
    | zero => simp [t, hd]
    | succ i =>
      simpa only [t, Nat.cast_succ] using ⟨(hu i).1.le, (hu i).2.1⟩
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ by
    have hnext := (hgrid (i + 1)).1
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hnext
    exact (hgrid i).2.trans_le hnext
  have hgap (i : ℕ) : t (i + 1) - t i < δ := by
    have hnext := (hgrid (i + 1)).2
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hnext
    linarith [(hgrid i).1, show d = δ / 2 from rfl]
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - r) / d)
  have hRN : R < t N := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith [(hgrid N).1]
  have hrN : r ≤ t N := ht.monotone (Nat.zero_le _)
  have htN : 0 < t N := hr.trans_le hrN
  refine ⟨N, t, l, rfl, ht, ?_, ?_⟩
  · intro i _
    cases i with
    | zero => exact hrgood
    | succ i => exact (hu i).2.2
  intro x
  let a : Fin N → ℝ := fun i ↦ f (t i.1)
  let b : Fin N → ℝ := fun i ↦ f (-t i.1)
  let S : Set ℝ := {y : ℝ | r < |y|}
  change |f x - stepPartition t l a b x| ≤ S.indicator (fun _ ↦ ε) x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    change r < |x| at hx
    rcases lt_or_ge x 0 with hxneg | hxnonneg
    · rw [abs_of_neg hxneg] at hx
      have hnotP : x ∉ Set.Ioi (t N) := fun h ↦ not_lt_of_ge hxneg.le (htN.trans h)
      by_cases hxTail : x < -t N
      · have hxT : x ∈ Set.Iio (-t N) := hxTail
        have hs : stepPartition t l a b x = l := by
          simp [stepPartition, hxT, hnotP, sum_Ioc_indicator_eq_zero_of_neg ht a hr rfl hxneg,
            sum_Ico_indicator_eq_zero_of_lt_neg ht b hxTail]
        rw [hs]
        exact htail x (by rw [abs_of_neg hxneg]; linarith)
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le (t := t) N (-x) (by linarith) (by linarith)
        have hi' : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1) :=
          ⟨by linarith [hi.2], by linarith [hi.1]⟩
        have hs : stepPartition t l a b x = b i := by
          simp [stepPartition, show x ∉ Set.Iio (-t N) from hxTail, hnotP,
            sum_Ioc_indicator_eq_zero_of_neg ht a hr rfl hxneg, sum_Ico_indicator_eq_of_mem ht b hi']
        have hc : dist (f x) (f (-t i.1)) < ε := hclose (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hi'.1, hi'.2, hgap i.1])
        rw [hs]
        exact le_of_lt (by simpa only [Real.dist_eq, b] using hc)
    · rw [abs_of_nonneg hxnonneg] at hx
      have hxpos := hr.trans hx
      have hnotN : x ∉ Set.Iio (-t N) := fun h ↦ by
        change x < -t N at h
        linarith
      by_cases hxTail : t N < x
      · have hxT : x ∈ Set.Ioi (t N) := hxTail
        have hs : stepPartition t l a b x = l := by
          simp [stepPartition, hnotN, hxT, sum_Ioc_indicator_eq_zero_of_gt ht a hxTail,
            sum_Ico_indicator_eq_zero_of_pos ht b hr rfl hxpos]
        rw [hs]
        exact htail x (by rw [abs_of_nonneg hxnonneg]; exact (hRN.trans hxTail).le)
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le (t := t) N x hx (le_of_not_gt hxTail)
        have hs : stepPartition t l a b x = a i := by
          simp [stepPartition, hnotN, show x ∉ Set.Ioi (t N) from hxTail,
            sum_Ioc_indicator_eq_of_mem ht a hi, sum_Ico_indicator_eq_zero_of_pos ht b hr rfl hxpos]
        have hc : dist (f x) (f (t i.1)) < ε := hclose (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hi.1, hi.2, hgap i.1])
        rw [hs]
        exact le_of_lt (by simpa only [Real.dist_eq, a] using hc)
  · have hx' : |x| ≤ r := le_of_not_gt hx
    obtain ⟨hleft, hright⟩ := abs_le.mp hx'
    have hnotN : x ∉ Set.Iio (-t N) := fun h ↦ by
      change x < -t N at h
      linarith
    have hnotP : x ∉ Set.Ioi (t N) := fun h ↦ not_lt_of_ge (hright.trans hrN) h
    simp [stepPartition, hx, hzero x hx', hnotN, hnotP,
      sum_Ioc_indicator_eq_zero_of_le ht a hright,
      sum_Ico_indicator_eq_zero_of_ge_neg ht b hleft]

private lemma measurable_stepPartition {N : ℕ} (t : ℕ → ℝ) (l : ℝ) (a b : Fin N → ℝ) :
    Measurable (stepPartition t l a b) := by
  have hind (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ) :
      Measurable (fun x ↦ c * A.indicator (fun _ ↦ (1 : ℝ)) x) :=
    measurable_const.mul (measurable_const.indicator hA)
  exact (((hind _ measurableSet_Iio l).add (hind _ measurableSet_Ioi l)).add
    (Finset.measurable_sum _ fun i _ ↦ hind _ measurableSet_Ioc (a i))).add
      (Finset.measurable_sum _ fun i _ ↦ hind _ measurableSet_Ico (b i))

private lemma dist_integral_le_of_indicator_bound {μ : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Measurable g) {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ S.indicator (fun _ ↦ ε) x) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε * μ.real S := by
  have hind : Integrable (S.indicator (fun _ ↦ ε)) μ :=
    (integrableOn_const (C := ε) hSfin).integrable_indicator hS
  have hdiff : Integrable (fun x ↦ f x - g x) μ :=
    hind.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using h x)
  have hgi : Integrable g μ := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hf.sub hdiff
  rw [Real.dist_eq, ← integral_sub hf hgi]
  calc
    |∫ x, (f x - g x) ∂μ| ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) fun x ↦ f x - g x)
    _ ≤ ∫ x, S.indicator (fun _ ↦ ε) x ∂μ :=
      integral_mono hdiff.norm hind fun x ↦ by simpa only [Real.norm_eq_abs] using h x
    _ = ε * μ.real S := by rw [integral_indicator_const ε hS, smul_eq_mul, mul_comm]

private lemma tail_implies_tendstoPunctured (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑ j : Fin (m n), P {ω : Ω | ξ n j ω < -t}) atTop
        (𝓝 (ν (Set.Iio (-t))))) :
    TendstoPunctured (fun n ↦ ∑ j : Fin (m n), P.map (ξ n j)) atTop ν := by
  intro f hf
  let μ (n : ℕ) : Measure ℝ := ∑ j : Fin (m n), P.map (ξ n j)
  have hμfinite (n : ℕ) : IsFiniteMeasure (μ n) := ⟨row_sum_univ_lt_top hnull n⟩
  obtain ⟨M, hM⟩ := IsPuncturedTest.bounded hf
  have hfi (n : ℕ) : Integrable f (μ n) := by
    let c7ExtremesRowFinite := hμfinite n
    exact Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)
  have hfν : Integrable f ν := integrable_of_puncturedTest_of_levy hν hf
  suffices h : Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) by
    have heq {κ : Measure ℝ} (hi : Integrable f κ) :
        ENNReal.ofReal (∫ x, f x ∂κ) = ∫⁻ x, ENNReal.ofReal (f x) ∂κ :=
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf.nonneg)
    simpa only [heq (hfi _), heq hfν] using ENNReal.tendsto_ofReal h
  obtain ⟨δ, hδ, hfzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  obtain ⟨r, hr', hrδ, hrpos, hrneg⟩ :=
    exists_pos_nonatom_both hν (half_pos hδ) (half_lt_self hδ)
  have hr : 0 < r := (half_pos hδ).trans hr'
  let S : Set ℝ := {x : ℝ | r < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hSν : ν S ≠ ∞ := by
    have hsub : S ⊆ {x : ℝ | r ≤ |x|} := by
      intro x hx
      change r < |x| at hx
      exact hx.le
    exact ne_of_lt ((measure_mono hsub).trans_lt (isLevyMeasure_measure_norm_ge_lt_top hν hr))
  have hsplit : S = Set.Ioi r ∪ Set.Iio (-r) := by
    ext x
    change r < |x| ↔ r < x ∨ x < -r
    constructor
    · intro hx
      rcases le_total 0 x with hp | hn
      · left
        rwa [abs_of_nonneg hp] at hx
      · right
        rw [abs_of_nonpos hn] at hx
        linarith
    · rintro (hx | hx)
      · exact hx.trans_le (le_abs_self x)
      · exact (show r < -x by linarith).trans_le (neg_le_abs x)
  have hdisj : Disjoint (Set.Ioi r) (Set.Iio (-r)) := by
    refine Set.disjoint_left.mpr fun x hp hn ↦ ?_
    change r < x at hp
    change x < -r at hn
    linarith
  have hreal {κ : Measure ℝ} (hfin : κ S ≠ ∞) :
      κ.real S = κ.real (Set.Ioi r) + κ.real (Set.Iio (-r)) := by
    rw [hsplit] at hfin ⊢
    exact measureReal_union hdisj measurableSet_Iio
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right))
  have hSμ (n : ℕ) : μ n S ≠ ∞ := by
    let c7ExtremesRowFinite := hμfinite n
    exact measure_ne_top _ _
  have hmass : Tendsto (fun n ↦ (μ n).real S) atTop (𝓝 (ν.real S)) := by
    simpa only [hreal (hSμ _), hreal hSν] using
      (row_measureReal_Ioi_of_tail hnull hν hpos hr hrpos).add
        (row_measureReal_Iio_of_tail hnull hν hneg hr hrneg)
  let C := ν.real S + 1
  have hC : 0 < C := measureReal_nonneg.trans_lt (lt_add_one _)
  have hbound := hmass.eventually_lt_const (show ν.real S < C from lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun e he ↦ ?_
  let ε := (e / 3) / C
  have hε : 0 < ε := by positivity
  have hεC : ε * C = e / 3 := div_mul_cancel₀ _ hC.ne'
  obtain ⟨N, t, l, ht0, ht, hgood, herr⟩ := exists_stepPartition_approx hν hf hr
    ⟨hrpos, hrneg⟩ (fun x hx ↦ hfzero x (hx.trans_lt hrδ)) hε
  let a : Fin N → ℝ := fun i ↦ f (t i.1)
  let b : Fin N → ℝ := fun i ↦ f (-t i.1)
  let g := stepPartition t l a b
  have hg := measurable_stepPartition t l a b
  have hstep := tendsto_integral_stepPartition_of_tail hnull hν hpos hneg
    (ht0.symm ▸ hr) ht hgood l a b
  have hstepClose := Metric.tendsto_nhds.mp hstep (e / 3) (by positivity)
  have hlimit : dist (∫ x, g x ∂ν) (∫ x, f x ∂ν) ≤ e / 3 := by
    rw [dist_comm, ← hεC]
    exact (dist_integral_le_of_indicator_bound hS hSν hfν hg herr).trans
      (mul_le_mul_of_nonneg_left (lt_add_one (ν.real S)).le hε.le)
  filter_upwards [hbound, hstepClose] with n hn hs
  have hrow : dist (∫ x, f x ∂μ n) (∫ x, g x ∂μ n) ≤ e / 3 := by
    rw [← hεC]
    exact (dist_integral_le_of_indicator_bound hS (hSμ n) (hfi n) hg herr).trans
      (mul_le_mul_of_nonneg_left hn.le hε.le)
  refine (dist_triangle4 _ (∫ x, g x ∂μ n) (∫ x, g x ∂ν) _).trans_lt ?_
  change dist (∫ x, g x ∂μ n) (∫ x, g x ∂ν) < e / 3 at hs
  linarith only [hrow, hs, hlimit]

/-- [kallenberg2021], Theorem 7.15: for a null array of random variables, a Lévy measure `ν` and a
Poisson process `η` of intensity `ν`, the following are equivalent: vague convergence of
`∑_j L(ξ_{nj})` to `ν` off `0`; convergence in distribution of the row point processes to `η`,
tested on functions vanishing near `0`; convergence in distribution of both row extremes to those of
`η`. -/
theorem sums_and_extremes_tfae (hnull : IsNullArray ξ P) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁) :
    [TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop ν,
      ∀ f : ℝ → ℝ, IsPuncturedTest f →
        TendstoInDistribution (fun n ω ↦ ∑ j, f (ξ n j ω)) atTop (fun ω ↦ ∫ x, f x ∂η ω)
          (fun _ ↦ P) P₁,
      TendstoInDistribution (fun n ω ↦ ⨆ j, ξ n j ω) atTop
          (fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}}) (fun _ ↦ P) P₁ ∧
        TendstoInDistribution (fun n ω ↦ ⨆ j, -ξ n j ω) atTop
          (fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}}) (fun _ ↦ P) P₁].TFAE := by
  tfae_have 1 → 2 := by
    intro h f hf
    exact tendstoPunctured_implies_dist hnull hν hη h hf
  tfae_have 2 → 1 := dist_implies_tendstoPunctured hnull hν hη
  tfae_have 1 → 3 := fun h ↦
    ⟨tendstoInDistribution_iSup_of_tendstoPunctured hnull hν hη h,
      tendstoInDistribution_neg_iSup_of_tendstoPunctured hnull hν hη h⟩
  tfae_have 3 → 1 := by
    rintro ⟨hpos, hneg⟩
    exact tail_implies_tendstoPunctured hnull hν
      (fun _ ↦ tendsto_sum_Ioi_of_iSup_tendstoInDistribution hnull hν hη hpos)
      (fun _ ↦ tendsto_sum_Iio_of_neg_iSup_tendstoInDistribution hnull hν hη hneg)
  tfae_finish

end Kallenberg.Internal.InfinitelyDivisible
