/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
import Kallenberg.Internal.LargeDeviations.HalfLineSchilderPrinciple
import Kallenberg.Internal.LargeDeviations.EnergyLevelCompactness
import Kallenberg.Internal.LargeDeviations.StrassenLimitPoints
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.Internal.LargeDeviations.StrassenSetScaling
import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Auxiliary results: Strassen's theorem

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.StrassenTheorem`.

* `ae_tendsto_iteratedLogScaling_nhdsSet_strassenSet`: almost surely, the rescaled Brownian paths
  approach the Strassen set.
* `ae_strassenSet_subset_setOf_mapClusterPt`: almost surely, every path of the Strassen set is a
  limit point.
* `ae_isCompact_closure_and_limsup_iteratedLogScaling`: Strassen's theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-! ### Probabilities along a geometric sequence of times -/

/-- For a fixed time, the rescaled path depends continuously on the path. -/
private lemma continuous_iteratedLogScaling_left (t : ℝ≥0) :
    Continuous fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ iteratedLogScaling x t :=
  (ContinuousMap.continuous_precomp ⟨fun s : ℝ≥0 ↦ s * t, by fun_prop⟩).const_smul (√(2 * (t : ℝ) * Real.log (Real.log (t : ℝ))))⁻¹

/-- The probability that the rescaled path lies in a measurable set, in terms of the Brownian motion
with a small factor. -/
private lemma measure_iteratedLogScaling_mem {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hB : IsBrownianVec (fun t ω ↦ B ω t) P) {t : ℝ≥0} (ht : t ≠ 0) {A : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    P {ω | iteratedLogScaling (B ω) t ∈ A} =
      (P.map fun ω ↦ (√(2 * Real.log (Real.log (t : ℝ))))⁻¹ • B ω) A := by
  have h : AEMeasurable (fun ω ↦ iteratedLogScaling (B ω) t) P :=
    (continuous_iteratedLogScaling_left t).measurable.comp_aemeasurable (aemeasurable_continuousMap_of_isBrownianVec hB)
  rw [← map_iteratedLogScaling_eq hB ht, Measure.map_apply_of_aemeasurable h hA]
  rfl

/-- The logarithm of a geometric sequence tends to infinity. -/
private lemma tendsto_log_coe_pow {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ Real.log (((q : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop atTop := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h := Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq1)
  refine h.congr fun n ↦ ?_
  simp

/-- The small factors along a geometric sequence of times tend to `0`. -/
private lemma tendsto_inv_sqrt_log_log_pow {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ (√(2 * Real.log (Real.log (((q : ℝ≥0) ^ n : ℝ≥0) : ℝ))))⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_log_atTop.comp (tendsto_log_coe_pow hq)).const_mul_atTop two_pos))

/-- The product of the speed and of the logarithm of an exponential. -/
private lemma speed_mul_log_exp {L : ℝ} (hL : 0 < L) (a : ℝ) :
    ((((√(2 * L))⁻¹) ^ 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (L * (2 * a)))) = (a : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul, inv_pow, Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

/-- An upper bound for a logarithm is an upper bound for a probability. -/
private lemma lt_ofReal_exp_of_speed_mul_log_lt {L : ℝ} (hL : 0 < L) {a : ℝ} {p : ℝ≥0∞}
    (h : ((((√(2 * L))⁻¹) ^ 2 : ℝ) : EReal) * ENNReal.log p < (a : EReal)) :
    p < ENNReal.ofReal (Real.exp (L * (2 * a))) := by
  by_contra! hle
  refine absurd h (not_lt.2 ?_)
  rw [← speed_mul_log_exp hL a]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hle) (EReal.coe_nonneg.2 (by positivity))

/-- A lower bound for a logarithm is a lower bound for a probability. -/
private lemma ofReal_exp_lt_of_lt_speed_mul_log {L : ℝ} (hL : 0 < L) {a : ℝ} {p : ℝ≥0∞}
    (h : (a : EReal) < ((((√(2 * L))⁻¹) ^ 2 : ℝ) : EReal) * ENNReal.log p) :
    ENNReal.ofReal (Real.exp (L * (2 * a))) < p := by
  by_contra! hle
  refine absurd h (not_lt.2 ?_)
  rw [← speed_mul_log_exp hL a]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hle) (EReal.coe_nonneg.2 (by positivity))

/-- Powers of the logarithm of a geometric sequence, as exponentials of the iterated logarithm. -/
private lemma exp_log_log_pow_mul {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (a : ℝ) :
    Real.exp (Real.log (Real.log (((q : ℝ≥0) ^ n : ℝ≥0) : ℝ)) * a) = (n * Real.log q) ^ a := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < (n : ℝ) * Real.log q := mul_pos (by exact_mod_cast hn) (Real.log_pos hq1)
  rw [Real.rpow_def_of_pos hpos]
  simp

/-- Step for [kallenberg2021], Theorem 24.18: if the infimum of the energy on a closed set is larger
than `r`, then for large `n` the rescaled path at the time `q ^ n` is in this set with probability
less than `(n log q) ^ (-2 r)`. -/
private lemma eventually_measure_lt {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P)
    {q : ℕ} (hq : 2 ≤ q) {F : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) {r : ℝ}
    (hr : (r : EReal) < ((⨅ x ∈ F, pathEnergy x : ℝ≥0∞) : EReal)) :
    ∀ᶠ n : ℕ in atTop, P {ω | iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ∈ F} <
      ENNReal.ofReal ((n * Real.log q) ^ (2 * -r)) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have h1 := (hasLargeDeviationPrinciple_smul_brownianMotion_halfLine_comp hB
    (tendsto_inv_sqrt_log_log_pow hq)).1.limsup_le_of_isClosed F hF
  have h2 : -((⨅ x ∈ F, pathEnergy x : ℝ≥0∞) : EReal) < ((-r : ℝ) : EReal) := by
    rw [EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.2 hr
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2), (tendsto_log_coe_pow hq).eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n h3 h4 h5
  rw [measure_iteratedLogScaling_mem hB (pow_ne_zero n hq0) hF.measurableSet, ← exp_log_log_pow_mul hq h5]
  exact lt_ofReal_exp_of_speed_mul_log_lt (Real.log_pos h4) h3

/-- Step for [kallenberg2021], Theorem 24.18: if an open set contains a path of energy less than
`r`, then for large `n` the rescaled path at the time `q ^ n` is in this set with probability larger
than `(n log q) ^ (-2 r)`. -/
private lemma eventually_lt_measure {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P)
    {q : ℕ} (hq : 2 ≤ q) {G : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hy : y ∈ G) {r : ℝ} (hr : ((pathEnergy y : ℝ≥0∞) : EReal) < (r : EReal)) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n * Real.log q) ^ (2 * -r)) <
      P {ω | iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ∈ G} := by
  have hq0 : (q : ℝ≥0) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have h1 := (hasLargeDeviationPrinciple_smul_brownianMotion_halfLine_comp hB
    (tendsto_inv_sqrt_log_log_pow hq)).1.le_liminf_of_isOpen G hG
  have h2 : ((-r : ℝ) : EReal) < -((⨅ x ∈ G, pathEnergy x : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.2 ((EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le y hy)).trans_lt hr)
  filter_upwards [eventually_lt_of_lt_liminf (h2.trans_le h1), (tendsto_log_coe_pow hq).eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n h3 h4 h5
  rw [measure_iteratedLogScaling_mem hB (pow_ne_zero n hq0) hG.measurableSet, ← exp_log_log_pow_mul hq h5]
  exact ofReal_exp_lt_of_lt_speed_mul_log (Real.log_pos h4) h3

/-! ### The rescaled paths approach the Strassen set -/

/-- Almost surely, along the powers of `2`, the rescaled paths are eventually in a given
neighbourhood of the Strassen set. -/
private lemma ae_eventually_iteratedLogScaling_two_pow_mem {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hB : IsBrownianVec (fun t ω ↦ B ω t) P) {G : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) (hKG : strassenSet d ⊆ G) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, iteratedLogScaling (B ω) ((2 : ℝ≥0) ^ n) ∈ G := by
  have hP := isProbabilityMeasure_of_isBrownianVec hB
  have hgood := (hasLargeDeviationPrinciple_smul_brownianMotion_halfLine hB).2
  have h1 : ((1 / 2 : ℝ) : EReal) < ((⨅ x ∈ Gᶜ, pathEnergy x : ℝ≥0∞) : EReal) := by
    refine lt_iInf_compl_of_isGoodRateFunction hgood hG fun x hx ↦ hKG (mem_strassenSet_iff.2 ?_)
    have hx' : pathEnergy x ≤ ENNReal.ofReal (1 / 2) := hx
    refine hx'.trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 h1
  have hr : 1 / 2 < r := EReal.coe_lt_coe_iff.1 hr1
  have h2 := eventually_measure_lt hB le_rfl hG.isClosed_compl hr2
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) * Real.log (2 : ℕ)) ^ (2 * -r) := by
    have h3 : Summable fun n : ℕ ↦ (n : ℝ) ^ (2 * -r) := Real.summable_nat_rpow.2 (by linarith)
    refine (h3.mul_right (Real.log (2 : ℕ) ^ (2 * -r))).congr fun n ↦ ?_
    rw [Real.mul_rpow n.cast_nonneg (Real.log_natCast_nonneg 2)]
  have h4 : Summable fun n : ℕ ↦ (P {ω | iteratedLogScaling (B ω) (((2 : ℕ) : ℝ≥0) ^ n) ∈ Gᶜ}).toReal := by
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    filter_upwards [h2] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg 2)) _) hn.le
  have h5 : ∑' n : ℕ, P {ω | iteratedLogScaling (B ω) (((2 : ℕ) : ℝ≥0) ^ n) ∈ Gᶜ} ≠ ∞ := by
    have h6 := h4.tsum_ofReal_ne_top
    simpa only [ENNReal.ofReal_toReal (measure_ne_top P _)] using h6
  filter_upwards [ae_eventually_notMem h5] with ω hω
  filter_upwards [hω] with n hn
  by_contra h
  exact hn (by simpa using h)

/-- Step for [kallenberg2021], Theorem 24.18: for a Brownian motion `B`, almost surely, the rescaled
paths `X^t` are eventually in every neighbourhood of the Strassen set as `t → ∞`. -/
theorem ae_tendsto_iteratedLogScaling_nhdsSet_strassenSet {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hB : IsBrownianVec (fun t ω ↦ B ω t) P) :
    ∀ᵐ ω ∂P, Tendsto (iteratedLogScaling (B ω)) atTop (𝓝ˢ (strassenSet d)) := by
  let _ : MetricSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := metrizableSpaceMetric _
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      iteratedLogScaling (B ω) ((2 : ℝ≥0) ^ n) ∈ Metric.thickening (1 / ((k : ℝ) + 1)) (strassenSet d) :=
    ae_all_iff.2 fun k ↦ ae_eventually_iteratedLogScaling_two_pow_mem hB Metric.isOpen_thickening
      (Metric.self_subset_thickening Nat.one_div_pos_of_nat _)
  filter_upwards [h1] with ω hω
  refine tendsto_iteratedLogScaling_nhdsSet_strassenSet_of_two_pow (B ω) fun G hG hKG ↦ ?_
  obtain ⟨δ, hδ, hδG⟩ := isCompact_strassenSet.exists_thickening_subset_open hG hKG
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω k] with n hn
  exact hδG (Metric.thickening_mono hk.le _ hn)

/-! ### Every path of the Strassen set is a limit point -/

/-- The second Borel–Cantelli lemma for independent random elements that are almost everywhere
measurable. -/
private lemma ae_frequently_mem_of_iIndepFun_of_tsum {S : Type*} [MeasurableSpace S] {X : ℕ → Ω → S} (h : iIndepFun X P)
    (hX : ∀ n, AEMeasurable (X n) P) {A : ℕ → Set S} (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∑' n, P (X n ⁻¹' A n) = ∞) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ A n := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hY : iIndepFun (fun n ↦ (hX n).mk (X n)) P := h.congr fun n ↦ (hX n).ae_eq_mk
  have hm (n : ℕ) : MeasurableSet ((hX n).mk (X n) ⁻¹' A n) := (hX n).measurable_mk (hA n)
  have hind : iIndepSet (fun n ↦ (hX n).mk (X n) ⁻¹' A n) P :=
    (iIndepSet_iff_meas_biInter hm).2 fun s ↦
      hY.measure_inter_preimage_eq_mul s fun i _ ↦ hA i
  have hsum' : ∑' n, P ((hX n).mk (X n) ⁻¹' A n) = ∞ := by
    rw [← hsum]
    refine tsum_congr fun n ↦ measure_congr ?_
    filter_upwards [(hX n).ae_eq_mk] with ω hω
    exact propext (by rw [Set.mem_preimage, Set.mem_preimage, hω])
  have h1 := measure_limsup_eq_one hm hind hsum'
  have h2 : ∀ᵐ ω ∂P, ω ∈ limsup (fun n ↦ (hX n).mk (X n) ⁻¹' A n) atTop :=
    (mem_ae_iff_prob_eq_one (.measurableSet_limsup hm)).2 h1
  filter_upwards [h2, ae_all_iff.2 fun n ↦ (hX n).ae_eq_mk] with ω hω heq
  refine (mem_limsup_iff_frequently_mem.1 hω).mono fun n hn ↦ ?_
  rw [heq n]
  exact hn

/-- The paths that are uniformly close to a given path on a compact set form an open set. -/
private lemma isOpen_setOf_forall_norm_sub_lt {K : Set ℝ≥0} (hK : IsCompact K) (u : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (η : ℝ) :
    IsOpen {z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∀ s ∈ K, ‖z s - u s‖ < η} := by
  have h1 : Continuous fun z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ z - u := continuous_id.sub continuous_const
  have h2 := (ContinuousMap.isOpen_setOfPred_mapsTo hK (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := η))).preimage h1
  convert h2 using 1
  ext z
  simp [Set.MapsTo]

/-- Step for [kallenberg2021], Theorem 24.18: let `y` have energy below `1/2`, and let `0 < ε ≤ R`
and `2 ≤ q` with `R ≤ ε q`. Almost surely, for infinitely many `n`, the increments after the time
`ε` of the rescaled path at the time `q ^ n` are close to those of `y` on `[ε, R]`. -/
private lemma ae_frequently_norm_increment_sub_lt {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P)
    {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hy : pathEnergy y < 1 / 2) {ε R : ℝ≥0} (hεR : ε ≤ R) {q : ℕ} (hq : 2 ≤ q)
    (hRq : R ≤ ε * q) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc ε R,
      ‖iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s - iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε - (y s - y ε)‖ < η := by
  have hP := isProbabilityMeasure_of_isBrownianVec hB
  let t (n : ℕ) : ℝ≥0 := (q : ℝ≥0) ^ n
  let u : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := y - ContinuousMap.const _ (y ε)
  let V' : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := {z | ∀ s ∈ Set.Icc ε R, ‖z s - u s‖ < η}
  have hV' : IsOpen V' := isOpen_setOf_forall_norm_sub_lt isCompact_Icc u η
  let D : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun z ↦ z - ContinuousMap.const _ (z ε)
  have hD : Continuous D := continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const ε))
  let Ψ (n : ℕ) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun z ↦
    (√(2 * (t n : ℝ) * Real.log (Real.log (t n : ℝ))))⁻¹ • z.comp ⟨fun s ↦ s * t n - ε * t n, by fun_prop⟩
  have hΨ (n : ℕ) : Continuous (Ψ n) :=
    (ContinuousMap.continuous_precomp ⟨fun s : ℝ≥0 ↦ s * t n - ε * t n, by fun_prop⟩).const_smul
      (√(2 * (t n : ℝ) * Real.log (Real.log (t n : ℝ))))⁻¹
  let X (n : ℕ) (ω : Ω) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := stoppedIncrement (ε * t n) (R * t n) (B ω)
  have hXm (n : ℕ) : AEMeasurable (X n) P :=
    (measurable_stoppedIncrement _ _).comp_aemeasurable (aemeasurable_continuousMap_of_isBrownianVec hB)
  have hXi : iIndepFun X P := by
    refine iIndepFun_stoppedIncrement hB (fun n ↦ by gcongr) fun n ↦ ?_
    calc R * t n ≤ ε * q * t n := by gcongr
      _ = ε * t (n + 1) := by simp only [t, pow_succ]; ring
  have hX (n : ℕ) (ω : Ω) (s : ℝ≥0) (hs : s ∈ Set.Icc ε R) :
      Ψ n (X n ω) s = iteratedLogScaling (B ω) (t n) s - iteratedLogScaling (B ω) (t n) ε := by
    have h1 : X n ω (s * t n - ε * t n) = B ω (s * t n) - B ω (ε * t n) :=
      stoppedIncrement_apply_sub (mul_le_mul_left hs.1 _) (mul_le_mul_left hs.2 _) _
    rw [iteratedLogScaling_apply, iteratedLogScaling_apply, ← smul_sub, ← h1]
    rfl
  have hset (n : ℕ) : X n ⁻¹' (Ψ n ⁻¹' V') = {ω | iteratedLogScaling (B ω) (t n) ∈ D ⁻¹' V'} := by
    ext ω
    refine forall₂_congr fun s hs ↦ ?_
    rw [hX n ω s hs]
    rfl
  have hyD : y ∈ D ⁻¹' V' := by
    intro s _
    simpa [D, u] using hη
  have hr : ((pathEnergy y : ℝ≥0∞) : EReal) < ((1 / 2 : ℝ) : EReal) := by
    have h1 : ((1 / 2 : ℝ) : EReal) = ((1 / 2 : ℝ≥0∞) : EReal) := by
      have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos]
        simp
      rw [h2, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
    rw [h1]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hy
  have hlow := eventually_lt_measure hB hq (hV'.preimage hD) hyD hr
  have hsum : ∑' n, P (X n ⁻¹' (Ψ n ⁻¹' V')) = ∞ := by
    by_contra hne
    have h1 := ENNReal.summable_toReal hne
    have hq1 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
    have h2 : Summable fun n : ℕ ↦ ((n : ℝ) * Real.log q)⁻¹ := by
      refine Summable.of_norm_bounded_eventually_nat h1 ?_
      filter_upwards [hlow] with n hn
      have h3 : 0 ≤ (n : ℝ) * Real.log q := by positivity
      rw [Real.norm_of_nonneg (inv_nonneg.2 h3), hset n]
      rw [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one] at hn
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).1 hn.le
    refine Real.not_summable_natCast_inv ((h2.mul_right (Real.log q)).congr fun n ↦ ?_)
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hq1.ne', mul_one]
  filter_upwards [ae_frequently_mem_of_iIndepFun_of_tsum hXi hXm (fun n ↦ (hV'.preimage (hΨ n)).measurableSet) hsum] with ω hω
  refine hω.mono fun n hn s hs ↦ ?_
  have h1 := hn s hs
  rw [hX n ω s hs] at h1
  exact h1

/-- Step for [kallenberg2021], Theorem 24.18: for a path `y` of energy below `1/2`, almost surely,
the rescaled paths are close to `y` on `[0, R]` at arbitrarily large times. -/
private lemma ae_frequently_forall_dist_le {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P)
    {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hy : pathEnergy y < 1 / 2) (N j : ℕ) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, ∀ s : ℝ≥0, s ≤ (N : ℝ≥0) + 1 → dist (iteratedLogScaling (B ω) t s) (y s) ≤ 4 * (1 / ((j : ℝ) + 1)) := by
  let R : ℝ≥0 := (N : ℝ≥0) + 1
  let ε : ℝ≥0 := (((j : ℝ≥0) + 1) ^ 2)⁻¹
  let q : ℕ := (N + 1) * (j + 1) ^ 2 + 1
  let η : ℝ := 1 / ((j : ℝ) + 1)
  have hη : 0 < η := Nat.one_div_pos_of_nat
  have hq : 2 ≤ q := by
    have : 0 < (N + 1) * (j + 1) ^ 2 := by positivity
    omega
  have hj : (1 : ℝ≥0) ≤ ((j : ℝ≥0) + 1) ^ 2 := one_le_pow₀ le_add_self
  have hj0 : (((j : ℝ≥0) + 1) ^ 2) ≠ 0 := (zero_lt_one.trans_le hj).ne'
  have hεR : ε ≤ R := (inv_le_one_of_one_le₀ hj).trans le_add_self
  have hRq : R ≤ ε * q := by
    have h1 : (q : ℝ≥0) = R * ((j : ℝ≥0) + 1) ^ 2 + 1 := by simp [q, R]
    calc R = ε * (R * ((j : ℝ≥0) + 1) ^ 2) := by
          simp only [ε]
          field_simp
      _ ≤ ε * q := by
          rw [h1]
          gcongr
          exact le_self_add
  have hsε : √(ε : ℝ) = η := by
    have h1 : (ε : ℝ) = η ^ 2 := by simp [ε, η]
    rw [h1, Real.sqrt_sq hη.le]
  have hyK : y ∈ strassenSet d := mem_strassenSet_iff.2 hy.le
  have hle (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (hx : x ∈ strassenSet d) (s : ℝ≥0) (hs : s ≤ ε) : ‖x s‖ ≤ η :=
    (norm_le_sqrt_of_mem_strassenSet hx s).trans ((Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hs)).trans_eq hsε)
  let U : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ s ∈ Set.Icc 0 ε, ‖z s - (0 : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) s‖ < 2 * η}
  have hU : IsOpen U := isOpen_setOf_forall_norm_sub_lt isCompact_Icc 0 _
  have hKU : strassenSet d ⊆ U := fun x hx s hs ↦ by
    rw [ContinuousMap.zero_apply, sub_zero]
    linarith [hle x hx s hs.2]
  have hpow : Tendsto (fun n : ℕ ↦ (q : ℝ≥0) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  filter_upwards [ae_tendsto_iteratedLogScaling_nhdsSet_strassenSet hB, ae_frequently_norm_increment_sub_lt hB hy hεR hq hRq hη]
    with ω h1 h2
  have h3 : ∀ᶠ n : ℕ in atTop, iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ∈ U :=
    hpow.eventually (h1.eventually (hU.mem_nhdsSet.2 hKU))
  refine hpow.frequently ((h2.and_eventually h3).mono ?_)
  rintro n ⟨h4, h5⟩ s hs
  have h6 (s : ℝ≥0) (hs : s ≤ ε) : ‖iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s‖ < 2 * η := by
    have h := h5 s ⟨zero_le, hs⟩
    rwa [ContinuousMap.zero_apply, sub_zero] at h
  change _ ≤ 4 * η
  rw [dist_eq_norm]
  rcases le_total s ε with hsε' | hsε'
  · have h7 := norm_sub_le (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s) (y s)
    linarith [h6 s hsε', hle y hyK s hsε']
  · have h7 := h4 s ⟨hsε', hs⟩
    have h8 : iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s - y s =
        (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s - iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε - (y s - y ε)) +
          (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε - y ε) := by abel
    have h9 := norm_add_le
      (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) s - iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε - (y s - y ε))
      (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε - y ε)
    have h10 := norm_sub_le (iteratedLogScaling (B ω) ((q : ℝ≥0) ^ n) ε) (y ε)
    rw [h8]
    linarith [h6 ε le_rfl, hle y hyK ε le_rfl]

/-- A path of energy below `1/2` is almost surely a limit point of the rescaled paths. -/
private lemma ae_mapClusterPt_of_pathEnergy_lt {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P)
    {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hy : pathEnergy y < 1 / 2) :
    ∀ᵐ ω ∂P, MapClusterPt y atTop (iteratedLogScaling (B ω)) := by
  filter_upwards [ae_all_iff.2 fun N ↦ ae_all_iff.2 fun j ↦ ae_frequently_forall_dist_le hB hy N j] with ω hω
  rw [mapClusterPt_iff_frequently]
  intro G hG
  obtain ⟨G', hG'G, hG', hyG'⟩ := mem_nhds_iff.1 hG
  obtain ⟨R, δ, hδ, hsub⟩ := exists_forall_dist_lt_subset_of_isOpen hG' hyG'
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < δ / 4 by positivity)
  refine (hω N j).mono fun t ht ↦ hG'G (hsub fun s hs ↦ (ht s ((hs.trans hN).trans le_self_add)).trans_lt ?_)
  linarith

/-- Step for [kallenberg2021], Theorem 24.18: for a Brownian motion `B`, almost surely, every path
of the Strassen set is a limit point of the rescaled paths `X^t` as `t → ∞`. -/
theorem ae_strassenSet_subset_setOf_mapClusterPt {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hB : IsBrownianVec (fun t ω ↦ B ω t) P) :
    ∀ᵐ ω ∂P, strassenSet d ⊆ {y | MapClusterPt y atTop (iteratedLogScaling (B ω))} := by
  let S : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := {y | pathEnergy y < 1 / 2}
  obtain ⟨c, hcS, hc, hSc⟩ := (IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hKS : strassenSet d ⊆ closure S := by
    intro y hy
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) • y) atTop (𝓝 ((1 - 0 : ℝ) • y)) :=
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).smul_const y
    rw [sub_zero, one_smul] at h1
    refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n ↦ ?_)
    have h2 : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    exact pathEnergy_smul_lt_half hy (by linarith) (by linarith)
  filter_upwards [(ae_ball_iff hc).2 fun y hy ↦ ae_mapClusterPt_of_pathEnergy_lt hB (hcS hy)] with ω hω
  have hcl : IsClosed {y | MapClusterPt y atTop (iteratedLogScaling (B ω))} := isClosed_setOfPred_clusterPt
  exact hKS.trans (closure_minimal (hSc.trans (closure_minimal hω hcl)) hcl)

/-! ### Strassen's theorem -/

/-- [kallenberg2021], Theorem 24.18 (Strassen): for a Brownian motion `B` in `ℝ^d` with continuous
paths, and `X^t_s = B_{st} / √(2 t log log t)`, outside one null set, (i) the set of the paths `X^t`
with `t ≥ 3` is relatively compact in `C(ℝ₊, ℝ^d)`, and its limit points as `t → ∞` form the set `K`
of the paths of the Cameron–Martin space with `‖ẋ‖₂ ≤ 1`; and (ii) `limsup_{t → ∞} F(X^t) = sup_K F`
for all continuous real functions `F` on the path space together. -/
theorem ae_isCompact_closure_and_limsup_iteratedLogScaling {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P) :
    ∀ᵐ ω ∂P,
      (IsCompact (closure (iteratedLogScaling (B ω) '' Set.Ici 3)) ∧
        {y | MapClusterPt y atTop (iteratedLogScaling (B ω))} = strassenSet d) ∧
      ∀ F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ, Continuous F →
        limsup (fun t : ℝ≥0 ↦ (F (iteratedLogScaling (B ω) t) : EReal)) atTop = ⨆ y ∈ strassenSet d, (F y : EReal) := by
  let _ : MetricSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := metrizableSpaceMetric _
  filter_upwards [ae_tendsto_iteratedLogScaling_nhdsSet_strassenSet hB, ae_strassenSet_subset_setOf_mapClusterPt hB] with ω h1 h2
  have hK : IsCompact (strassenSet d) := isCompact_strassenSet
  have hd : Tendsto (fun t : ℝ≥0 ↦ Metric.infDist (iteratedLogScaling (B ω) t) (strassenSet d)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU : IsOpen {z | Metric.infDist z (strassenSet d) < ε} := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
    filter_upwards [h1.eventually (hU.mem_nhdsSet.2 fun z hz ↦ by
      rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hz]
      exact hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact ht
  have h3 : IsCompact (closure (iteratedLogScaling (B ω) '' Set.Ici 3)) ∧
      {y | MapClusterPt y atTop (iteratedLogScaling (B ω))} = strassenSet d :=
    ⟨isCompact_closure_image_Ici_of_tendsto_infDist _ _ (continuousOn_iteratedLogScaling (B ω)) hK strassenSet_nonempty hd,
      (mapClusterPt_subset_of_tendsto_infDist hK.isClosed strassenSet_nonempty hd).antisymm h2⟩
  exact ⟨h3, (isCompact_closure_and_mapClusterPt_eq_strassenSet_iff_limsup_eq (B ω)).1 h3⟩

end Kallenberg.Internal.LargeDeviations
