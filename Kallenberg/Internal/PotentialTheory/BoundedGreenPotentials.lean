/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Auxiliary results: The Green potential of a bounded set is bounded

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledDensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### The occupation time of a set before the exit -/

private lemma measurableSet_occupation (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    MeasurableSet {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 | (p.2 : WithTop ℝ≥0) < domainExitTime D p.1 ∧ p.1.1 p.2 ∈ K} := by
  have heval : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ p.2.1 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (fun ω ↦ ω.2) (fun t ↦ Internal.LocalTime.measurable_continuousPath_eval t)
  exact (measurableSet_lt (WithTop.measurable_coe.comp measurable_snd) ((measurable_domainExitTime hD).comp measurable_fst)).inter
    ((heval.comp measurable_swap) hK)

/-- Used for [kallenberg2021], Lemma 34.10: for `x ∈ D` and a measurable set `K`, the Green
potential of Lebesgue measure on `K` is `∫_0^∞ P_x {t < ζ, X_t ∈ K} dt`. -/
theorem greenPotential_restrict_eq_lintegral (hQ : IsBrownianFamily Q) (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D (volume.restrict K) x =
      ∫⁻ t, Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} ∂lebesgueNNReal := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hS := measurableSet_occupation hD hK
  obtain ⟨h1, h2⟩ := lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD (measurable_one.indicator hK) hx
  rw [withDensity_indicator_one hK, ← h1] at h2
  rw [h2]
  refine Eq.trans ?_ ((Measure.prod_apply (μ := Q x) (ν := lebesgueNNReal) hS).symm.trans (Measure.prod_apply_symm hS))
  refine lintegral_congr fun ω ↦ ?_
  have hm : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := measurableSet_lt WithTop.measurable_coe measurable_const
  have hm' : MeasurableSet {t : ℝ≥0 | ω.1 t ∈ K} := ω.2.measurable hK
  change ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, {t : ℝ≥0 | ω.1 t ∈ K}.indicator 1 t ∂lebesgueNNReal = _
  rw [lintegral_indicator_one hm', Measure.restrict_apply hm', Set.inter_comm]
  rfl

/-- The Green potential is `0` outside `D`. -/
theorem greenPotential_of_notMem (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) : greenPotential Q D μ x = 0 := by
  simp only [greenPotential, greenFunction, killedDensity_of_notMem_left hx, ENNReal.ofReal_zero, lintegral_zero]

/-! ### Dimension at least `3` -/

private lemma setLIntegral_Ioi_rpow_lt_top :
    ∫⁻ t : ℝ≥0 in Set.Ioi 1, ENNReal.ofReal ((t : ℝ) ^ (-(3 : ℝ) / 2)) ∂lebesgueNNReal < ⊤ := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hi := (integrableOn_Ioi_rpow_of_lt (show -(3 : ℝ) / 2 < -1 by norm_num) one_pos).lintegral_lt_top
  let F : ℝ → ℝ≥0∞ := (Set.Ioi (1 : ℝ)).indicator fun t ↦ ENNReal.ofReal (t ^ (-(3 : ℝ) / 2))
  refine lt_of_le_of_lt ?_ hi
  calc
    _ = ∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : 1 < t <;> simp [F, ht]
    _ = ∫⁻ t in Set.range ((↑) : ℝ≥0 → ℝ), F t := by
      rw [lebesgueNNReal, ← he.lintegral_map, he.map_comap]
    _ ≤ ∫⁻ t, F t := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_indicator measurableSet_Ioi _

private lemma exists_lintegral_le_of_three_le (hQ : IsBrownianFamily Q) (hd : 3 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) (hKv : volume K ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x, ∫⁻ t, Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} ∂lebesgueNNReal ≤ C := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  refine ⟨2 + (∫⁻ t : ℝ≥0 in Set.Ioi 1, ENNReal.ofReal ((t : ℝ) ^ (-(3 : ℝ) / 2)) ∂lebesgueNNReal) * volume K,
    ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, ENNReal.mul_ne_top setLIntegral_Ioi_rpow_lt_top.ne hKv⟩, fun x ↦ ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (1 : ℝ≥0))), Set.compl_Iic, ← lintegral_mul_const' _ _ hKv]
  refine add_le_add ?_ (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
  · refine (lintegral_mono fun t ↦ prob_le_one).trans ?_
    have h : Set.Iic (1 : ℝ≥0) ⊆ Set.Ico 0 2 := fun t ht ↦ ⟨zero_le, lt_of_le_of_lt ht one_lt_two⟩
    rw [setLIntegral_const, one_mul]
    refine (measure_mono h).trans ?_
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
    simp
  · have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ≥0) < t := zero_lt_one.trans ht
    calc
      _ ≤ Q x {ω | ω.1 t ∈ K} := measure_mono fun ω h ↦ h.2
      _ = ∫⁻ ω, K.indicator 1 (ω.1 t) ∂Q x := (lintegral_indicator_one ((Internal.LocalTime.measurable_continuousPath_eval t) hK)).symm
      _ = ∫⁻ y, brownianDensity d t (x - y) * K.indicator 1 y := lintegral_brownianFamily_eval hQ ht0 (measurable_one.indicator hK) x
      _ ≤ ∫⁻ y, ENNReal.ofReal ((t : ℝ) ^ (-(3 : ℝ) / 2)) * K.indicator 1 y := by
        refine lintegral_mono fun y ↦ mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_toReal (brownianDensity_lt_top d t (x - y)).ne]
        refine ENNReal.ofReal_le_ofReal ((toReal_brownianDensity_le d t _).trans ?_)
        have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
        have hpi := Real.two_le_pi
        calc
          (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) ≤ (t : ℝ) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      _ = _ := by rw [lintegral_const_mul _ (measurable_one.indicator hK), lintegral_indicator_one hK]

/-! ### A uniform lower bound for the probability of an early exit -/

private lemma mul_brownianDensity_le (d : ℕ) {s : ℝ≥0} (hs : 0 < s) {R : ℝ} {x x₀ : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ R)
    (y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (2 ^ (-(d : ℝ) / 2) * Real.exp (-R ^ 2 / (2 * s))) * brownianDensity d s (x₀ - y) ≤ brownianDensity d (2 * s) (x - y) := by
  have hs' : (0 : ℝ) < s := hs
  have h1 : ‖x - y‖ ≤ R + ‖x₀ - y‖ := by
    have h := norm_add_le (x - x₀) (x₀ - y)
    rw [sub_add_sub_cancel] at h
    linarith
  have h2 : ‖x - y‖ ^ 2 ≤ 2 * (R ^ 2 + ‖x₀ - y‖ ^ 2) := by
    nlinarith [norm_nonneg (x - y), sq_nonneg (R - ‖x₀ - y‖)]
  have h3 : -R ^ 2 / (2 * (s : ℝ)) + -‖x₀ - y‖ ^ 2 / (2 * s) ≤ -‖x - y‖ ^ 2 / (2 * (2 * s)) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [brownianDensity, brownianDensity, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  calc
    _ = (2 ^ (-(d : ℝ) / 2) * (2 * Real.pi * s) ^ (-(d : ℝ) / 2)) * Real.exp (-R ^ 2 / (2 * (s : ℝ)) + -‖x₀ - y‖ ^ 2 / (2 * s)) := by
      rw [Real.exp_add]
      ring
    _ = (2 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) * Real.exp (-R ^ 2 / (2 * (s : ℝ)) + -‖x₀ - y‖ ^ 2 / (2 * s)) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 2
      ring
    _ ≤ _ := by gcongr

private lemma measurableSet_exit_le (hD : IsOpen D) (T : ℝ≥0) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω ≤ T} :=
  measurable_domainExitTime hD measurableSet_Iic

private lemma measure_shift_exit_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Q x {ω | domainExitTime D (ω.shift s) ≤ T} = ∫⁻ y, brownianDensity d s (x - y) * Q y {ω | domainExitTime D ω ≤ T} := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hm := measurableSet_exit_le hD T
  have hsh : Measurable (ContinuousPath.shift s : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have h := hT.lintegral_shift x s (measurable_one.indicator hm)
  simp only [lintegral_indicator_one hm] at h
  rw [← lintegral_brownianFamily_eval hQ hs (Q.measurable_coe hm) x, ← h]
  exact (lintegral_indicator_one (hsh hm)).symm

private lemma exit_eq_add (hD : IsOpen D) {t : ℝ≥0} {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (h : (t : WithTop ℝ≥0) < domainExitTime D ω) : domainExitTime D ω = t + domainExitTime D (ω.shift t) :=
  (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift t ω h

private lemma exit_le_of_shift_le (hD : IsOpen D) {t T : ℝ≥0} {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (h : domainExitTime D (ω.shift t) ≤ T) : domainExitTime D ω ≤ ((t + T : ℝ≥0) : WithTop ℝ≥0) := by
  rcases lt_or_ge (t : WithTop ℝ≥0) (domainExitTime D ω) with h1 | h1
  · rw [exit_eq_add hD h1, WithTop.coe_add]
    gcongr
  · exact h1.trans (WithTop.coe_le_coe.2 le_self_add)

private lemma exists_measure_exit_ne_zero (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hfin : ∀ᵐ ω ∂Q x₀, domainExitTime D ω < ⊤) :
    ∃ s T : ℝ≥0, 0 < s ∧ Q x₀ {ω | domainExitTime D (ω.shift s) ≤ T} ≠ 0 := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have := hT.isMarkovKernel
  by_contra! hcon
  have h1 : ∀ᵐ ω ∂Q x₀, ∀ n : ℕ, ¬ domainExitTime D (ω.shift ((n : ℝ≥0) + 1)⁻¹) ≤ (n : ℝ≥0) := by
    refine ae_all_iff.2 fun n ↦ ?_
    rw [ae_iff]
    simpa only [not_not] using hcon ((n : ℝ≥0) + 1)⁻¹ n (by positivity)
  have h2 : ∀ᵐ _ω ∂Q x₀, False := by
    filter_upwards [h1, hfin, hT.ae_eval_zero x₀] with ω h hf h0
    have hpos := ((isTerminalTime_domainExitTime_and_mem_frontier hD).2 ω (h0 ▸ hx₀)).1
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hf.ne
    have hr0 : 0 < r := by
      rw [← hr] at hpos
      exact WithTop.coe_pos.1 hpos
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hr0
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge r
    set n := max n₁ n₂
    have hlt : ((n : ℝ≥0) + 1)⁻¹ < r := by
      refine lt_of_le_of_lt ?_ hn₁
      rw [one_div]
      gcongr
      exact le_max_left _ _
    have h3 := exit_eq_add hD (t := ((n : ℝ≥0) + 1)⁻¹) (ω := ω) (by rw [← hr]; exact WithTop.coe_lt_coe.2 hlt)
    refine h n (le_trans (le_trans le_add_self h3.ge) ?_)
    rw [← hr]
    exact WithTop.coe_le_coe.2 (hn₂.trans (by exact_mod_cast le_max_right n₁ n₂))
  exact h2.exists.choose_spec

/-- For a nonempty open set `D` which Brownian motion leaves almost surely from some point of `D`,
the probability to leave `D` before some fixed time is bounded below, uniformly for a starting point
in a ball. The points of the ball need not be in `D`. -/
theorem exists_forall_le_measure_domainExitTime_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hfin : ∀ᵐ ω ∂Q x₀, domainExitTime D ω < ⊤) (R : ℝ) :
    ∃ (p : ℝ≥0∞) (H : ℝ≥0), p ≠ 0 ∧ ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, p ≤ Q z {ω | domainExitTime D ω ≤ H} := by
  obtain ⟨s, T, hs, hne⟩ := exists_measure_exit_ne_zero hQ hD hx₀ hfin
  refine ⟨ENNReal.ofReal (2 ^ (-(d : ℝ) / 2) * Real.exp (-(R + ‖x₀‖) ^ 2 / (2 * s))) * Q x₀ {ω | domainExitTime D (ω.shift s) ≤ T}, 2 * s + T,
    mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hne, fun z hz ↦ ?_⟩
  have hz' : ‖z - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le _ _).trans (by gcongr; exact mem_closedBall_zero_iff.1 hz)
  calc
    _ = ∫⁻ y, ENNReal.ofReal (2 ^ (-(d : ℝ) / 2) * Real.exp (-(R + ‖x₀‖) ^ 2 / (2 * s))) *
        (brownianDensity d s (x₀ - y) * Q y {ω | domainExitTime D ω ≤ T}) := by
      rw [measure_shift_exit_le hQ hD hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y, brownianDensity d (2 * s) (z - y) * Q y {ω | domainExitTime D ω ≤ T} := by
      refine lintegral_mono fun y ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (mul_brownianDensity_le d hs hz' y) _
    _ = Q z {ω | domainExitTime D (ω.shift (2 * s)) ≤ T} := (measure_shift_exit_le hQ hD (by positivity) T z).symm
    _ ≤ _ := measure_mono fun ω hω ↦ exit_le_of_shift_le hD hω

/-! ### The bound of the occupation time -/

private lemma mul_measure_occupation_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    {p : ℝ≥0∞} {H : ℝ≥0} (hp : ∀ z ∈ K, p ≤ Q z {ω | domainExitTime D ω ≤ H}) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    p * Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} ≤
      Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ domainExitTime D ω ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hm := measurableSet_exit_le hD H
  have hsh : Measurable (ContinuousPath.shift t : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Internal.LocalTime.measurable_continuousPath_shift measurable_const
  set F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} with hFdef
  have hF : MeasurableSet[Filtration.pathRightCont Continuous t] F := by
    have h1 : MeasurableSet[Filtration.pathRightCont Continuous t]
        {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
      have h := (isStoppingTime_domainExitTime hD t).compl
      have e : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} = {ω | domainExitTime D ω ≤ t}ᶜ := by
        ext ω
        exact (not_le (a := domainExitTime D ω) (b := (t : WithTop ℝ≥0))).symm
      rw [e]
      exact h
    exact h1.inter (Internal.LocalTime.adapted_pathRightCont t hK)
  have hF' : MeasurableSet F := (Filtration.pathRightCont Continuous).le t _ hF
  have h := hT.setLIntegral_shift_const x t hF (measurable_one.indicator hm)
  simp only [lintegral_indicator_one hm] at h
  calc
    p * Q x F = ∫⁻ _ in F, p ∂Q x := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in F, Q (ω.1 t) {ω | domainExitTime D ω ≤ H} ∂Q x := setLIntegral_mono' hF' fun ω hω ↦ hp _ hω.2
    _ = ∫⁻ ω in F, (ContinuousPath.shift t ⁻¹' {ω | domainExitTime D ω ≤ H}).indicator 1 ω ∂Q x := h.symm
    _ = Q x (ContinuousPath.shift t ⁻¹' {ω | domainExitTime D ω ≤ H} ∩ F) := by
      rw [lintegral_indicator_one (hsh hm), Measure.restrict_apply (hsh hm)]
    _ ≤ Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ domainExitTime D ω ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} :=
      measure_mono fun ω hω ↦ ⟨hω.2.1, exit_le_of_shift_le hD hω.1⟩

private lemma lebesgueNNReal_lt_exit_le (a : WithTop ℝ≥0) (H : ℝ≥0) :
    lebesgueNNReal {t : ℝ≥0 | (t : WithTop ℝ≥0) < a ∧ a ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} ≤ H := by
  induction a using WithTop.recTopCoe with
  | top =>
    have h : {t : ℝ≥0 | (t : WithTop ℝ≥0) < ⊤ ∧ ⊤ ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ WithTop.coe_ne_top (top_le_iff.1 ht.2)
    rw [h, measure_empty]
    exact zero_le
  | coe r =>
    calc
      _ ≤ lebesgueNNReal (Set.Ico (r - H) r) :=
        measure_mono fun t ht ↦ ⟨tsub_le_iff_right.2 (WithTop.coe_le_coe.1 ht.2), WithTop.coe_lt_coe.1 ht.1⟩
      _ ≤ H := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ← ENNReal.coe_sub, ENNReal.coe_le_coe]
        exact tsub_le_iff_left.2 le_tsub_add

private lemma mul_lintegral_occupation_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    {p : ℝ≥0∞} {H : ℝ≥0} (hp : ∀ z ∈ K, p ≤ Q z {ω | domainExitTime D ω ≤ H}) (x : EuclideanSpace ℝ (Fin d)) :
    p * ∫⁻ t, Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} ∂lebesgueNNReal ≤ H := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hζ : Measurable fun q : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ domainExitTime D q.1 :=
    (measurable_domainExitTime hD).comp measurable_fst
  have hS : MeasurableSet {q : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 |
      (q.2 : WithTop ℝ≥0) < domainExitTime D q.1 ∧ domainExitTime D q.1 ≤ ((q.2 + H : ℝ≥0) : WithTop ℝ≥0)} :=
    (measurableSet_lt (WithTop.measurable_coe.comp measurable_snd) hζ).inter
      (measurableSet_le hζ (WithTop.measurable_coe.comp (measurable_snd.add_const H)))
  have hm : Measurable fun t : ℝ≥0 ↦ Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} :=
    measurable_measure_prodMk_right (μ := Q x) (measurableSet_occupation hD hK)
  calc
    _ = ∫⁻ t, p * Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} ∂lebesgueNNReal := (lintegral_const_mul p hm).symm
    _ ≤ ∫⁻ t, Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ domainExitTime D ω ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} ∂lebesgueNNReal :=
      lintegral_mono fun t ↦ mul_measure_occupation_le hQ hD hK hp x t
    _ = ∫⁻ ω, lebesgueNNReal {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ domainExitTime D ω ≤ ((t + H : ℝ≥0) : WithTop ℝ≥0)} ∂Q x :=
      (Measure.prod_apply_symm (μ := Q x) (ν := lebesgueNNReal) hS).symm.trans (Measure.prod_apply hS)
    _ ≤ ∫⁻ _, H ∂Q x := lintegral_mono fun ω ↦ lebesgueNNReal_lt_exit_le _ H
    _ = H := by rw [lintegral_const, measure_univ, mul_one]

/-- [kallenberg2021], Lemma 34.10: for a Greenian open set `D` and a bounded set `B`, the Green
potential `G^D 1_B` is bounded. The book takes `B` measurable and contained in `D`; neither is
needed, and `G^D 1_B` is written as the potential of Lebesgue measure restricted to `B`. -/
theorem exists_greenPotential_restrict_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : Bornology.IsBounded B) : ∃ C : ℝ≥0, ∀ x, greenPotential Q D (volume.restrict B) x ≤ C := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  have hK : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := Metric.isClosed_closedBall.measurableSet
  suffices h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ∈ D, ∫⁻ t, Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω ∧
      ω.1 t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R} ∂lebesgueNNReal ≤ C by
    obtain ⟨C, hC, h⟩ := h
    refine ⟨C.toNNReal, fun x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    by_cases hx : x ∈ D
    · refine le_trans (lintegral_mono' (Measure.restrict_mono hR le_rfl) le_rfl) ((greenPotential_restrict_eq_lintegral hQ hD hK hx).trans_le (h x hx))
    · rw [greenPotential_of_notMem Q _ hx]
      exact zero_le
  rcases hG with hd | hfin
  · obtain ⟨C, hC, h⟩ := exists_lintegral_le_of_three_le (D := D) hQ hd hK measure_closedBall_lt_top.ne
    exact ⟨C, hC, fun x _ ↦ h x⟩
  · rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, ENNReal.zero_ne_top, fun x hx ↦ hx.elim⟩
    · obtain ⟨p, H, hp0, hp⟩ := exists_forall_le_measure_domainExitTime_le hQ hD hx₀ (hfin x₀ hx₀) R
      refine ⟨H / p, ENNReal.div_ne_top ENNReal.coe_ne_top hp0, fun x _ ↦ ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inr ENNReal.coe_ne_top), mul_comm]
      exact mul_lintegral_occupation_le hQ hD hK hp x

end Kallenberg.Internal.PotentialTheory
