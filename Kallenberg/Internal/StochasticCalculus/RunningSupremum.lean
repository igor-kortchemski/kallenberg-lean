/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Compensator.PredictableTimes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # Auxiliary results

Checks of the running supremum and of the increasing integral; tools for convergence in probability
in [0, ∞].

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.PathsAndSteps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Checks of the definitions -/

/-- Check of `runningSup` and `totalSup`: `M*_t` is nondecreasing in `t`, with supremum `M*`. -/
theorem monotone_runningSup_and_iSup_eq {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Monotone fun t ↦ runningSup M t ω) ∧ ⨆ t, runningSup M t ω = totalSup M ω := by
  constructor
  · intro s t hst
    refine iSup₂_mono' ?_
    rintro u hu
    exact ⟨u, hu.trans hst, le_rfl⟩
  · refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun u ↦ ?_)
    · exact iSup₂_le fun s _ ↦ le_iSup (fun t ↦ ‖M t ω‖ₑ) s
    · exact le_iSup_of_le u (le_iSup₂ (f := fun s (_ : s ≤ u) ↦ ‖M s ω‖ₑ) u le_rfl)

/-- Check of `increasingIntegral`: for a nondecreasing right-continuous path, the integral of `1`
over `(0, t]` is `A_t - A_0`. -/
theorem increasingIntegral_one {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hmono : Monotone fun t ↦ A t ω) (hrc : IsRightContinuous fun t ↦ A t ω) (t : ℝ≥0) :
    increasingIntegral (fun _ _ ↦ 1) A t ω = ENNReal.ofReal (A t ω - A 0 ω) := by
  unfold increasingIntegral
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact (Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 t

/-! ### Pointwise estimates for the running and total suprema -/

/-- Rational times approaching a real time from above, staying below a given bound. -/
private lemma exists_rat_seq_nhdsGT {s u : ℝ≥0} (hsu : s < u) :
    ∃ r : ℕ → ℚ≥0, (∀ n, s < (r n : ℝ≥0)) ∧ (∀ n, (r n : ℝ≥0) ≤ u) ∧
      Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝[>] s) := by
  have hexists (n : ℕ) : ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) :=
    exists_rat_btwn (x := (s : ℝ)) (y := min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)))
      (lt_min (by exact_mod_cast hsu)
        (by
          have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
  let q : ℕ → ℚ := fun n ↦ Classical.choose (hexists n)
  have hq (n : ℕ) : (s : ℝ) < (q n : ℝ) ∧
      (q n : ℝ) < min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) :=
    Classical.choose_spec (hexists n)
  let r : ℕ → ℚ≥0 := fun n ↦ ⟨q n, by
    have h0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
    have h1 : (0 : ℝ) < (q n : ℝ) := lt_of_le_of_lt h0 (hq n).1
    exact_mod_cast h1.le⟩
  have hr_gt (n : ℕ) : s < (r n : ℝ≥0) := by
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_lt_coe, hcoe, hr]
    exact (hq n).1
  have hr_le_u (n : ℕ) : (r n : ℝ≥0) ≤ u := by
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_le_coe, hcoe, hr]
    exact le_of_lt (lt_of_lt_of_le (hq n).2 (min_le_left _ _))
  have hr_tend : Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝 s) := by
    have hs_le_r (n : ℕ) : s ≤ (r n : ℝ≥0) := (hr_gt n).le
    have hr_le_succ (n : ℕ) : (r n : ℝ≥0) ≤ s + ((n : ℝ≥0) + 1)⁻¹ := by
      have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
      have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
      rw [← NNReal.coe_le_coe, hcoe, hr]
      have hle : (q n : ℝ) ≤ (s : ℝ) + 1 / ((n : ℝ) + 1) :=
        le_of_lt (lt_of_lt_of_le (hq n).2 (min_le_right _ _))
      have hcast : ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) = (s : ℝ) + 1 / ((n : ℝ) + 1) := by
        simp
      rw [hcast]
      exact hle
    have hlim : Tendsto (fun n : ℕ ↦ s + ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hs_le_r hr_le_succ
  exact ⟨r, hr_gt, hr_le_u, tendsto_nhdsWithin_iff.2 ⟨hr_tend, Eventually.of_forall hr_gt⟩⟩

/-- For a right-continuous real path, the running supremum over `[0, t]` is the maximum of the value
at `t` and the supremum over rational times `q ≤ t`. -/
theorem runningSup_eq_iSup_rat {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hrc : IsRightContinuous fun t ↦ M t ω) (t : ℝ≥0) :
    runningSup M t ω =
      max ‖M t ω‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖M (q : ℝ≥0) ω‖ₑ) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s hs ↦ ?_
    by_cases hst : s = t
    · subst hst
      exact le_max_left _ _
    · have hlt : s < t := lt_of_le_of_ne hs hst
      obtain ⟨r, hr_gt, hr_le_t, hnhds⟩ := exists_rat_seq_nhdsGT hlt
      have hright : Tendsto (fun n : ℕ ↦ M (r n : ℝ≥0) ω) atTop (𝓝 (M s ω)) :=
        (show Tendsto (fun u : ℝ≥0 ↦ M u ω) (𝓝[>] s) (𝓝 (M s ω)) from hrc s).comp hnhds
      have hen : Tendsto (fun n : ℕ ↦ ‖M (r n : ℝ≥0) ω‖ₑ) atTop (𝓝 ‖M s ω‖ₑ) := hright.enorm
      refine le_of_tendsto hen (Eventually.of_forall fun n ↦ ?_)
      exact (le_iSup₂_of_le
        (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ t) ↦ ‖M (q : ℝ≥0) ω‖ₑ)
        (r n) (hr_le_t n) le_rfl).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ ‖M s ω‖ₑ) t le_rfl le_rfl
    · refine iSup₂_le fun q hq ↦
        le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ ‖M s ω‖ₑ) (q : ℝ≥0) hq le_rfl

/-- For a continuous real path, the running supremum over `[0, t]` is finite. -/
theorem runningSup_lt_top_of_continuous {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (hcont : Continuous fun s ↦ M s ω) : runningSup M t ω < ∞ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) t)
    hcont.continuousOn
  refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_) (ENNReal.ofReal_lt_top (r := max C 0))
  have hbound : ‖M s ω‖ ≤ max C 0 :=
    (hC s ⟨zero_le, hs⟩).trans (le_max_left _ _)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hbound)

/-- For a right-continuous real path, the total supremum is the supremum over rational times. -/
theorem totalSup_eq_iSup_rat {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hrc : IsRightContinuous fun t ↦ M t ω) :
    totalSup M ω = ⨆ q : ℚ≥0, ‖M (q : ℝ≥0) ω‖ₑ := by
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun q ↦ le_iSup (fun t ↦ ‖M t ω‖ₑ) (q : ℝ≥0))
  obtain ⟨r, hr_gt, _, hnhds⟩ := exists_rat_seq_nhdsGT (s := s) (u := s + 1) (lt_add_one s)
  have hright : Tendsto (fun n : ℕ ↦ M (r n : ℝ≥0) ω) atTop (𝓝 (M s ω)) :=
    (show Tendsto (fun u : ℝ≥0 ↦ M u ω) (𝓝[>] s) (𝓝 (M s ω)) from hrc s).comp hnhds
  have hen : Tendsto (fun n : ℕ ↦ ‖M (r n : ℝ≥0) ω‖ₑ) atTop (𝓝 ‖M s ω‖ₑ) := hright.enorm
  refine le_of_tendsto hen (Eventually.of_forall fun n ↦ ?_)
  exact le_iSup (fun q : ℚ≥0 ↦ ‖M (q : ℝ≥0) ω‖ₑ) (r n)

/-- If every `M t` is almost surely measurable and almost every path is right-continuous, the
running supremum process is almost surely measurable. -/
theorem aemeasurable_runningSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → ℝ) (hM : ∀ t, AEMeasurable (M t) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ runningSup M t ω) P := by
  have hrat : AEMeasurable
      (fun ω ↦ ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ t}, ‖M (q.1 : ℝ≥0) ω‖ₑ) P :=
    AEMeasurable.iSup fun q ↦ (hM (q.1 : ℝ≥0)).enorm
  have hmax : AEMeasurable
      (fun ω ↦ max ‖M t ω‖ₑ
        (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ t}, ‖M (q.1 : ℝ≥0) ω‖ₑ)) P :=
    ((hM t).enorm).max hrat
  refine hmax.congr ?_
  filter_upwards [hrc] with ω hω
  rw [runningSup_eq_iSup_rat M ω hω t, iSup_subtype']

/-- If every `M t` is almost surely measurable and almost every path is right-continuous, the total
supremum process is almost surely measurable. -/
theorem aemeasurable_totalSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (M : ℝ≥0 → Ω → ℝ) (hM : ∀ t, AEMeasurable (M t) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    AEMeasurable (fun ω ↦ totalSup M ω) P := by
  have hrat : AEMeasurable (fun ω ↦ ⨆ q : ℚ≥0, ‖M (q : ℝ≥0) ω‖ₑ) P :=
    AEMeasurable.iSup fun q ↦ (hM (q : ℝ≥0)).enorm
  refine hrat.congr ?_
  filter_upwards [hrc] with ω hω
  exact (totalSup_eq_iSup_rat M ω hω).symm

/-- Subadditivity of the running supremum for the pointwise sum of two real processes. -/
theorem runningSup_add_le {Ω : Type*} (M N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup (M + N) t ω ≤ runningSup M t ω + runningSup N t ω := by
  refine iSup₂_le fun s hs ↦ ?_
  refine (enorm_add_le (M s ω) (N s ω)).trans ?_
  exact add_le_add
    (le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) ↦ ‖M u ω‖ₑ) s hs le_rfl)
    (le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) ↦ ‖N u ω‖ₑ) s hs le_rfl)

/-- Subadditivity of the total supremum for the pointwise sum of two real processes. -/
theorem totalSup_add_le {Ω : Type*} (M N : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    totalSup (M + N) ω ≤ totalSup M ω + totalSup N ω := by
  refine iSup_le fun s ↦ ?_
  refine (enorm_add_le (M s ω) (N s ω)).trans ?_
  exact add_le_add (le_iSup (fun t ↦ ‖M t ω‖ₑ) s) (le_iSup (fun t ↦ ‖N t ω‖ₑ) s)

/-- Homogeneity of the running supremum under multiplication by a real constant. -/
theorem runningSup_const_mul {Ω : Type*} (c : ℝ) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup (fun s ω ↦ c * M s ω) t ω = ‖c‖ₑ * runningSup M t ω := by
  simp only [runningSup, enorm_mul]
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun s ↦
    (ENNReal.mul_iSup ‖c‖ₑ (fun _ : s ≤ t ↦ ‖M s ω‖ₑ)).symm

/-- The running supremum depends only on the path. -/
theorem runningSup_congr {Ω : Type*} {M M' : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (h : ∀ s, M s ω = M' s ω) : runningSup M t ω = runningSup M' t ω := by
  simp only [runningSup, h]

/-! ### Convergence in probability in `[0, ∞]` -/

/-- For `ℝ≥0∞`-valued variables, convergence in measure to `0` is convergence to `0` of the outer
measures of `{ω | ε ≤ Z n ω}` for every `ε > 0`. -/
theorem tendstoInMeasure_zero_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (Z : ℕ → Ω → ℝ≥0∞) :
    TendstoInMeasure P Z atTop (fun _ ↦ 0) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P {ω | ε ≤ Z n ω}) atTop (𝓝 0) := by
  simp only [TendstoInMeasure, ENNReal.edist_zero_right]

/-- Convergence in measure to `0` is preserved under an almost sure domination. -/
theorem tendstoInMeasure_zero_of_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z Z' : ℕ → Ω → ℝ≥0∞} (h : ∀ n, Z n ≤ᵐ[P] Z' n)
    (hZ' : TendstoInMeasure P Z' atTop (fun _ ↦ 0)) :
    TendstoInMeasure P Z atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_zero_iff] at hZ' ⊢
  intro ε hε
  have hnull : P {ω | ¬ ∀ n, Z n ω ≤ Z' n ω} = 0 := by
    rw [← ae_iff]
    exact ae_all_iff.2 h
  have hmono : ∀ n, P {ω | ε ≤ Z n ω} ≤ P {ω | ε ≤ Z' n ω} := by
    intro n
    have hsub : {ω | ε ≤ Z n ω} ⊆
        {ω | ε ≤ Z' n ω} ∪ {ω | ¬ ∀ n, Z n ω ≤ Z' n ω} := by
      intro ω hω
      by_cases hle : ∀ k, Z k ω ≤ Z' k ω
      · exact Or.inl (le_trans hω (hle n))
      · exact Or.inr hle
    calc P {ω | ε ≤ Z n ω} ≤ P ({ω | ε ≤ Z' n ω} ∪ {ω | ¬ ∀ n, Z n ω ≤ Z' n ω}) :=
          measure_mono hsub
      _ ≤ P {ω | ε ≤ Z' n ω} + P {ω | ¬ ∀ n, Z n ω ≤ Z' n ω} := measure_union_le _ _
      _ = P {ω | ε ≤ Z' n ω} := by rw [hnull, add_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ' ε hε) (fun _ ↦ zero_le) hmono

/-- Convergence in measure to `0` is preserved under addition. -/
theorem tendstoInMeasure_zero_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z Z' : ℕ → Ω → ℝ≥0∞}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0))
    (hZ' : TendstoInMeasure P Z' atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n ω + Z' n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_zero_iff] at hZ hZ' ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsub : ∀ n, {ω | ε ≤ Z n ω + Z' n ω} ⊆
      {ω | ε / 2 ≤ Z n ω} ∪ {ω | ε / 2 ≤ Z' n ω} := by
    intro n ω hω
    by_contra hnot
    have h1 : Z n ω < ε / 2 := not_le.1 fun h => hnot (Or.inl h)
    have h2 : Z' n ω < ε / 2 := not_le.1 fun h => hnot (Or.inr h)
    have hsum : Z n ω + Z' n ω < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
    rw [ENNReal.add_halves] at hsum
    exact (not_lt_of_ge hω) hsum
  have hlim : Tendsto (fun n ↦ P {ω | ε / 2 ≤ Z n ω} + P {ω | ε / 2 ≤ Z' n ω}) atTop (𝓝 0) := by
    simpa using (hZ (ε / 2) hε2).add (hZ' (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) ?_
  intro n
  calc P {ω | ε ≤ Z n ω + Z' n ω}
      ≤ P ({ω | ε / 2 ≤ Z n ω} ∪ {ω | ε / 2 ≤ Z' n ω}) := measure_mono (hsub n)
    _ ≤ P {ω | ε / 2 ≤ Z n ω} + P {ω | ε / 2 ≤ Z' n ω} := measure_union_le _ _

/-- Markov's inequality gives convergence in measure to `0` from convergence to `0` of the
`lintegral`s. -/
theorem tendstoInMeasure_zero_of_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ n, AEMeasurable (Z n) P)
    (h : Tendsto (fun n ↦ ∫⁻ ω, Z n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
  simp_rw [ENNReal.edist_zero_right]
  have hε_ne : ε ≠ 0 := hε.ne'
  have hbound : ∀ n, P {ω | ε ≤ Z n ω} ≤ ε⁻¹ * ∫⁻ ω, Z n ω ∂P := by
    intro n
    calc P {ω | ε ≤ Z n ω}
        = ε⁻¹ * (ε * P {ω | ε ≤ Z n ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε_ne hε_top, one_mul]
      _ ≤ ε⁻¹ * ∫⁻ ω, Z n ω ∂P :=
          mul_le_mul_right (mul_meas_ge_le_lintegral₀ (hZ n) ε) ε⁻¹
  have hlim : Tendsto (fun n ↦ ε⁻¹ * ∫⁻ ω, Z n ω ∂P) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    have hδ_pos : 0 < η / ε⁻¹ :=
      ENNReal.div_pos hη.ne' (ENNReal.inv_ne_top.2 hε_ne)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp h) (η / ε⁻¹) hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    calc ε⁻¹ * ∫⁻ ω, Z n ω ∂P
        ≤ ε⁻¹ * (η / ε⁻¹) := mul_le_mul_right (hN n hn) ε⁻¹
      _ = η := ENNReal.mul_div_cancel (ENNReal.inv_ne_zero.2 hε_top) (ENNReal.inv_ne_top.2 hε_ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound

/-- A product of a sequence bounded in probability with a sequence converging to `0` in probability
converges to `0` in probability. -/
theorem tendstoInMeasure_zero_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z Y : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, P {ω | M ≤ Z n ω} ≤ ε)
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n ω * Y n ω) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_ne_top fun δ hδ hδ_top ↦ ?_
  simp_rw [ENNReal.edist_zero_right]
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨M, hM_top, hM⟩ := hZ (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  let C : ℝ≥0∞ := M + 1
  have hC_lt_top : C < ∞ :=
    ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hM_top, ENNReal.one_lt_top⟩
  have hC_top : C ≠ ∞ := hC_lt_top.ne
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ≥0∞) ≤ C := by
      dsimp only [C]
      rw [add_comm]
      exact le_self_add
    exact lt_of_lt_of_le zero_lt_one h1
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  let η : ℝ≥0∞ := δ / C
  have hη_pos : 0 < η := ENNReal.div_pos hδ.ne' hC_top
  have hYlim := (tendstoInMeasure_zero_iff Y).mp hY η hη_pos
  rw [ENNReal.tendsto_atTop_zero] at hYlim
  obtain ⟨N, hN⟩ := hYlim (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : {ω | δ ≤ Z n ω * Y n ω} ⊆
      {ω | C ≤ Z n ω} ∪ {ω | η ≤ Y n ω} := by
    intro ω hω
    by_contra hnot
    have hZlt : Z n ω < C := not_le.1 fun h => hnot (Or.inl h)
    have hYlt : Y n ω < η := not_le.1 fun h => hnot (Or.inr h)
    have hmul : Z n ω * Y n ω ≤ C * Y n ω := by gcongr
    have hmul' : C * Y n ω < C * η := ENNReal.mul_lt_mul_right hC_ne hC_top hYlt
    have hCη : C * η = δ := ENNReal.mul_div_cancel hC_ne hC_top
    have : Z n ω * Y n ω < δ := lt_of_le_of_lt hmul (by simpa [hCη] using hmul')
    exact (not_lt_of_ge hω) this
  have hbound : P {ω | C ≤ Z n ω} ≤ ε / 2 := by
    refine (measure_mono ?_).trans (hM n)
    intro ω hω
    have hMC : M ≤ C := by
      dsimp only [C]
      exact le_self_add
    exact hMC.trans hω
  calc P {ω | δ ≤ Z n ω * Y n ω}
      ≤ P ({ω | C ≤ Z n ω} ∪ {ω | η ≤ Y n ω}) := measure_mono hsub
    _ ≤ P {ω | C ≤ Z n ω} + P {ω | η ≤ Y n ω} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hbound (hN n hn)
    _ = ε := ENNReal.add_halves ε

/-- Almost sure convergence to `0` of almost surely measurable `ℝ≥0∞`-valued variables implies
convergence in measure to `0` in a finite measure space. -/
theorem tendstoInMeasure_zero_of_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ n, AEMeasurable (Z n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_zero_iff]
  intro ε hε
  let A : ℕ → Set Ω := fun n ↦ {ω | ε ≤ Z n ω}
  let B : ℕ → Set Ω := fun N ↦ ⋃ k : ℕ, A (N + k)
  have hA_null : ∀ n, NullMeasurableSet (A n) P := by
    intro n
    exact (hZ n).nullMeasurableSet_preimage
      (show MeasurableSet {y : ℝ≥0∞ | ε ≤ y} from measurableSet_le measurable_const measurable_id)
  have hB_null : ∀ N, NullMeasurableSet (B N) P :=
    fun N ↦ NullMeasurableSet.iUnion fun k ↦ hA_null (N + k)
  have hB_anti : Antitone B := by
    intro N M hNM ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hω
    refine Set.mem_iUnion.2 ⟨M - N + j, ?_⟩
    have hN : N + (M - N + j) = M + j := by omega
    simpa [hN] using hj
  have hInter_null : P (⋂ N, B N) = 0 := by
    have hsub : (⋂ N, B N) ⊆ {ω | ¬ Tendsto (fun n ↦ Z n ω) atTop (𝓝 0)} := by
      intro ω hω hlim
      have hlt : ∀ᶠ n in atTop, Z n ω < ε :=
        hlim.eventually (isOpen_Iio.mem_nhds hε)
      rw [Filter.eventually_atTop] at hlt
      obtain ⟨N, hN⟩ := hlt
      have hmem : ω ∈ B N := Set.mem_iInter.1 hω N
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hmem
      exact absurd hk (not_le_of_gt (hN (N + k) (Nat.le_add_right N k)))
    have hnull : P {ω | ¬ Tendsto (fun n ↦ Z n ω) atTop (𝓝 0)} = 0 := by
      rwa [ae_iff] at h
    exact measure_mono_null hsub hnull
  have hInter : Tendsto (fun N ↦ P (B N)) atTop (𝓝 (P (⋂ N, B N))) :=
    tendsto_measure_iInter_atTop hB_null hB_anti ⟨0, measure_ne_top P (B 0)⟩
  have hlim_B : Tendsto (fun N ↦ P (B N)) atTop (𝓝 0) := by
    simpa [hInter_null] using hInter
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_B (fun _ ↦ zero_le) ?_
  intro n
  exact measure_mono (fun ω hω ↦ Set.mem_iUnion.2 ⟨0, hω⟩)

/-- Two processes that are both approximated in probability, uniformly on every bounded time
interval, by the same sequence of processes are indistinguishable. -/
theorem indistinguishable_of_runningSup_tendsto {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℕ → ℝ≥0 → Ω → ℝ} {Y Y' : ℝ≥0 → Ω → ℝ}
    (hY : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0))
    (hY' : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0)) :
    Indistinguishable P Y Y' := by
  have hnull : ∀ k j : ℕ,
      P {ω | ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
        runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω} = 0 := by
    intro k j
    let ε : ℝ≥0∞ := ((j + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hε_pos : 0 < ε := by
      simp only [ε, ENNReal.inv_pos]
      exact ENNReal.natCast_ne_top (j + 1)
    have hδ_pos : 0 < ε / 3 := ENNReal.div_pos hε_pos.ne' (by norm_num)
    have hsub : ∀ n : ℕ,
        {ω | ε ≤ runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω} ⊆
          {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω} ∪
            {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω} := by
      intro n ω hω
      by_contra hnot
      have h1 : runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω < ε / 3 :=
        not_le.1 fun h => hnot (Or.inl h)
      have h2 : runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω < ε / 3 :=
        not_le.1 fun h => hnot (Or.inr h)
      have hle : runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω ≤ ε / 3 + ε / 3 := by
        refine iSup₂_le fun s hs ↦ ?_
        have hz1 : ‖Z n s ω - Y s ω‖ₑ < ε / 3 :=
          lt_of_le_of_lt (le_iSup₂_of_le
            (f := fun (u : ℝ≥0) (_ : u ≤ (k : ℝ≥0)) ↦ ‖Z n u ω - Y u ω‖ₑ) s hs le_rfl) h1
        have hz2 : ‖Z n s ω - Y' s ω‖ₑ < ε / 3 :=
          lt_of_le_of_lt (le_iSup₂_of_le
            (f := fun (u : ℝ≥0) (_ : u ≤ (k : ℝ≥0)) ↦ ‖Z n u ω - Y' u ω‖ₑ) s hs le_rfl) h2
        refine (calc ‖Y s ω - Y' s ω‖ₑ
            = ‖(Y s ω - Z n s ω) + (Z n s ω - Y' s ω)‖ₑ := by ring_nf
          _ ≤ ‖Y s ω - Z n s ω‖ₑ + ‖Z n s ω - Y' s ω‖ₑ := enorm_add_le _ _
          _ = ‖Z n s ω - Y s ω‖ₑ + ‖Z n s ω - Y' s ω‖ₑ := by
              rw [Real.enorm_eq_ofReal_abs (Y s ω - Z n s ω),
                Real.enorm_eq_ofReal_abs (Z n s ω - Y s ω), abs_sub_comm]
          _ < ε / 3 + ε / 3 := ENNReal.add_lt_add hz1 hz2).le
      have hε_top : ε ≠ ∞ := by
        simp only [ε]
        exact ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.succ_ne_zero j)
      have hδ3 : ε / 3 + ε / 3 + ε / 3 = ε := by
        rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
        have h3 : ε + ε + ε = 3 * ε := by ring
        rw [h3, mul_div_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      have hδ_top : ε / 3 ≠ ∞ := ENNReal.div_ne_top hε_top (by norm_num)
      have hδ2 : ε / 3 + ε / 3 < ε := by
        calc ε / 3 + ε / 3 < ε / 3 + ε / 3 + ε / 3 :=
              ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨hδ_top, hδ_top⟩) (ne_of_gt hδ_pos)
          _ = ε := hδ3
      exact (not_lt_of_ge hω) (lt_of_le_of_lt hle hδ2)
    have hYlim : ∀ n, P {ω | ε ≤ runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω} ≤
        P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω} +
          P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω} := by
      intro n
      calc P {ω | ε ≤ runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω}
          ≤ P ({ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω} ∪
              {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω}) :=
            measure_mono (hsub n)
        _ ≤ P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω} +
            P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω} :=
            measure_union_le _ _
    have hYlim' := (tendstoInMeasure_zero_iff
      (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0))).mp (hY k) (ε / 3) hδ_pos
    have hY'lim' := (tendstoInMeasure_zero_iff
      (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0))).mp (hY' k) (ε / 3) hδ_pos
    have hlim : Tendsto (fun n ↦
        P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y s ω) (k : ℝ≥0) ω} +
          P {ω | ε / 3 ≤ runningSup (fun s ω ↦ Z n s ω - Y' s ω) (k : ℝ≥0) ω})
        atTop (𝓝 0) := by
      simpa using hYlim'.add hY'lim'
    exact le_antisymm (ge_of_tendsto' hlim hYlim) zero_le
  let bad : Set Ω := ⋃ k : ℕ, ⋃ j : ℕ,
    {ω | ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω}
  have hbad_null : P bad = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    exact measure_iUnion_null fun j ↦ hnull k j
  have hbad_ae : ∀ᵐ ω ∂P, ω ∉ bad := by
    rw [ae_iff]
    simpa using hbad_null
  rw [Indistinguishable]
  filter_upwards [hbad_ae] with ω hω t
  by_contra hne
  have hne' : Y t ω - Y' t ω ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < ‖Y t ω - Y' t ω‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_pos.2 (abs_pos.2 hne')
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have hle_run : ‖Y t ω - Y' t ω‖ₑ ≤
      runningSup (fun s ω ↦ Y s ω - Y' s ω) (k : ℝ≥0) ω :=
    le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ (k : ℝ≥0)) ↦ ‖Y s ω - Y' s ω‖ₑ) t hk le_rfl
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp ENNReal.tendsto_inv_nat_nhds_zero)
    ‖Y t ω - Y' t ω‖ₑ hpos
  have hinv_le : ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖Y t ω - Y' t ω‖ₑ := hN (N + 1) (Nat.le_succ N)
  have hmem : ω ∈ bad := by
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨N, ?_⟩⟩
    exact hinv_le.trans hle_run
  exact hω hmem

/-- If the running suprema of a sequence of processes converge to `0` in probability on every
bounded time interval, then some subsequence converges almost surely to `0`, uniformly on every
bounded time interval. -/
theorem exists_subseq_ae_tendsto_runningSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t : ℝ≥0, TendstoInMeasure P (fun n ↦ runningSup (Z n) t) atTop (fun _ ↦ 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n ↦ runningSup (Z (φ n)) t ω) atTop (𝓝 0) := by
  have hε_pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    exact ENNReal.pow_pos (by norm_num) n
  have hN : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z m) (n : ℝ≥0) ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hlim := (tendstoInMeasure_zero_iff (fun m ↦ runningSup (Z m) (n : ℝ≥0))).mp
      (hZ (n : ℝ≥0)) ((2 : ℝ≥0∞)⁻¹ ^ n) (hε_pos n)
    exact (ENNReal.tendsto_atTop_zero.mp hlim) ((2 : ℝ≥0∞)⁻¹ ^ n) (hε_pos n)
  let N : ℕ → ℕ := fun n ↦ Classical.choose (hN n)
  have hN_spec : ∀ n : ℕ, ∀ m ≥ N n,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z m) (n : ℝ≥0) ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    fun n ↦ Classical.choose_spec (hN n)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (N (k + 1)) (prev + 1)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change φ n < max (N (n + 1)) (φ n + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_right _ _)
  have hN_le_φ : ∀ n, N n ≤ φ n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k _ =>
      change N (k + 1) ≤ max (N (k + 1)) (φ k + 1)
      exact le_max_left _ _
  have hφ_spec : ∀ n : ℕ,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z (φ n)) (n : ℝ≥0) ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    fun n ↦ hN_spec n (φ n) (hN_le_φ n)
  have hsum_ne_top : (∑' n : ℕ,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z (φ n)) (n : ℝ≥0) ω}) ≠ ∞ := by
    have hle : (∑' n : ℕ,
        P {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z (φ n)) (n : ℝ≥0) ω}) ≤
        ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := ENNReal.tsum_le_tsum hφ_spec
    have hsum : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) = 2 := by
      rw [ENNReal.tsum_geometric]
      norm_num
    rw [hsum] at hle
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ω ∉ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ runningSup (Z (φ n)) (n : ℝ≥0) ω} :=
    ae_eventually_notMem hsum_ne_top
  refine ⟨φ, hφ_strict, ?_⟩
  filter_upwards [hae] with ω hω
  intro t
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp hpow ε hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge t
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hω
  refine ⟨max (max N₁ N₂) N₃, fun n hn ↦ ?_⟩
  have hN₁n : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hN₂n : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hN₃n : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have htn : t ≤ (n : ℝ≥0) := hN₂.trans (by exact_mod_cast hN₂n)
  have h1 : runningSup (Z (φ n)) t ω ≤ runningSup (Z (φ n)) (n : ℝ≥0) ω := by
    refine iSup₂_le fun s hs ↦ ?_
    exact le_iSup₂_of_le
      (f := fun (u : ℝ≥0) (_ : u ≤ (n : ℝ≥0)) ↦ ‖Z (φ n) u ω‖ₑ) s (hs.trans htn) le_rfl
  have h2 : runningSup (Z (φ n)) (n : ℝ≥0) ω < (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hnot := hN₃ n hN₃n
    simp only [not_le] at hnot
    exact hnot
  exact h1.trans (h2.le.trans (hN₁ n hN₁n))

end Kallenberg.Internal.StochasticCalculus
