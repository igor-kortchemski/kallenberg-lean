/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Markov.MaximalInequality
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Internal.Brownian.BrownianTimeInversion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Moments.SubGaussian

/-! # Auxiliary results ([kallenberg2021], 14.18)

Results of Chapter 14 that proofs of Chapters 11 to 13 use. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Gaussian estimates -/

/-- A centered Gaussian variable is nonnegative with probability at least `1/2`. -/
private lemma inv_two_le_gaussianReal_Ici (v : ℝ≥0) : 2⁻¹ ≤ gaussianReal 0 v (Set.Ici 0) := by
  have h : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    calc gaussianReal 0 v (Set.Iic 0)
        = (gaussianReal 0 v).map (fun x ↦ -x) (Set.Iic 0) := by rw [gaussianReal_map_neg, neg_zero]
      _ = gaussianReal 0 v (Set.Ici 0) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
  have h1 : (1 : ℝ≥0∞) ≤ 2 * gaussianReal 0 v (Set.Ici 0) := by
    calc (1 : ℝ≥0∞) = gaussianReal 0 v (Set.Iic 0 ∪ Set.Ici 0) := by
          rw [Set.Iic_union_Ici, measure_univ]
      _ ≤ gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ici 0) := measure_union_le _ _
      _ = 2 * gaussianReal 0 v (Set.Ici 0) := by rw [h, two_mul]
  have h2 := (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).2 h1
  rwa [mul_one] at h2

/-- The Gaussian upper tail bound. -/
private lemma measure_ge_le_of_hasLaw_gaussianReal [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * v))) := by
  have h : HasSubgaussianMGF X v P := by
    refine ⟨fun t ↦ ?_, fun t ↦ (mgf_gaussianReal hX t).le.trans (by simp)⟩
    have h1 : Integrable (fun x ↦ Real.exp (t * x)) (P.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    exact h1.comp_aemeasurable hX.aemeasurable
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h.measure_ge_le hx)

/-- A Gaussian lower tail bound, with the density bounded below on an interval of one standard
deviation. -/
private lemma le_measure_ge_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2)) ≤ P {ω | √v * y ≤ X ω} := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_of_ne_zero hv
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have hset : P {ω | √v * y ≤ X ω} = gaussianReal 0 v (Set.Ici (√v * y)) := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici]
    rfl
  rw [hset]
  let c : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2)
  have hc : (√(2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2) = c * √v := by
    simp only [c]
    rw [Real.sqrt_mul (by positivity) (v : ℝ)]
    field_simp
  calc ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2))
      = ENNReal.ofReal c * volume (Set.Icc (√v * y) (√v * (y + 1))) := by
        rw [hc, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ = ∫⁻ _ in Set.Icc (√v * y) (√v * (y + 1)), ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Set.Icc (√v * y) (√v * (y + 1)), gaussianPDF 0 v x := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [gaussianPDF, gaussianPDFReal_def]
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hx0 : 0 ≤ x := (by positivity : 0 ≤ √(v : ℝ) * y).trans hx.1
        have h1 : x ^ 2 ≤ (v : ℝ) * (y + 1) ^ 2 := by
          calc x ^ 2 ≤ (√v * (y + 1)) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
            _ = (v : ℝ) * (y + 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hv0.le]
        rw [sub_zero, div_le_div_iff₀ two_pos (by positivity)]
        nlinarith
    _ = gaussianReal 0 v (Set.Icc (√v * y) (√v * (y + 1))) := (gaussianReal_apply 0 hv _).symm
    _ ≤ gaussianReal 0 v (Set.Ici (√v * y)) := measure_mono Set.Icc_subset_Ici_self

/-! ### The maximum of a Brownian motion -/

/-- The maximal inequality along a finite sequence of times. -/
private lemma measure_exists_lt_le_of_monotone [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} (ht : Monotone t) (x : ℝ) (n : ℕ) :
    P {ω | ∃ k ≤ n, x < B (t k) ω - B (t 0) ω} ≤ 2 * P {ω | x < B (t n) ω - B (t 0) ω} := by
  have hζ (i : ℕ) : AEMeasurable (fun ω ↦ B (t (i + 1)) ω - B (t i) ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hq (k : ℕ) (hk : k ≤ n) : (2⁻¹ : ℝ≥0∞) ≤
      P {ω | ∑ i ∈ Finset.Ico k n, (B (t (i + 1)) ω - B (t i) ω) ∈ Set.Ici (0 : ℝ)} := by
    have h := hB.hasLaw_sub (t n) (t k)
    have hset : {ω | ∑ i ∈ Finset.Ico k n, (B (t (i + 1)) ω - B (t i) ω) ∈ Set.Ici (0 : ℝ)} =
        (B (t n) - B (t k)) ⁻¹' Set.Ici 0 := by
      ext ω
      rw [Set.mem_ofPred_eq, Finset.sum_Ico_sub (fun i ↦ B (t i) ω) hk]
      rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici, h.map_eq]
    exact inv_two_le_gaussianReal_Ici _
  have key := Internal.Markov.mul_measure_exists_sum_mem_le (hB.hasIndepIncrements.nat ht) hζ
    (A := Set.Ioi x) (B := Set.Ici 0) (C := Set.Ioi x) measurableSet_Ioi measurableSet_Ici
    (fun a ha b hb ↦ lt_add_of_lt_of_nonneg ha hb) hq
  have hsum (k : ℕ) (ω : Ω) :
      ∑ i ∈ Finset.range k, (B (t (i + 1)) ω - B (t i) ω) = B (t k) ω - B (t 0) ω :=
    Finset.sum_range_sub (fun i ↦ B (t i) ω) k
  simp only [hsum, Set.mem_Ioi] at key
  exact (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- The tail bound for the maximum of a Brownian motion on `[0, T]`. -/
private lemma measure_exists_le_lt_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | ∃ s ≤ T, x < B s ω} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) := by
  let t (n k : ℕ) : ℝ≥0 := T * (k / (n + 1))
  let E (n : ℕ) : Set Ω := {ω | ∃ k ≤ n + 1, x < B (t n k) ω - B (t n 0) ω}
  have ht (n : ℕ) : Monotone (t n) := fun i j hij ↦ by
    simp only [t]
    gcongr
  have ht0 (n : ℕ) : t n 0 = 0 := by simp [t]
  have htn (n : ℕ) : t n (n + 1) = T := by
    simp only [t]
    push_cast
    rw [div_self (by positivity), mul_one]
  have hE (n : ℕ) : P (E n) ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) := by
    refine (measure_exists_lt_le_of_monotone hB.toIsPreBrownianReal (ht n) x (n + 1)).trans ?_
    gcongr
    refine le_trans (measure_mono_ae ?_)
      (measure_ge_le_of_hasLaw_gaussianReal (hB.hasLaw_eval T) hx)
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0 hω
    have hω' : x < B (t n (n + 1)) ω - B (t n 0) ω := hω
    rw [htn, ht0, h0, sub_zero] at hω'
    exact hω'.le
  have hmono : Monotone fun N ↦ ⋂ n, ⋂ (_ : N ≤ n), E n := fun N N' h ↦
    Set.iInter_mono fun n ↦ Set.iInter_mono' fun hn ↦ ⟨h.trans hn, le_rfl⟩
  calc P {ω | ∃ s ≤ T, x < B s ω} ≤ P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), E n) := by
        refine measure_mono_ae ?_
        filter_upwards [hB.eval_zero_ae_eq_zero, hB.cont] with ω h0 hcont hω
        obtain ⟨s, hsT, hs⟩ : ∃ s ≤ T, x < B s ω := hω
        have hT : T ≠ 0 := by
          rintro rfl
          rw [nonpos_iff_eq_zero.1 hsT, h0] at hs
          exact hs.not_ge hx
        have hT0 : (0 : ℝ) < T := by exact_mod_cast pos_of_ne_zero hT
        let a : ℝ := s / T
        have ha0 : 0 ≤ a := by positivity
        have ha1 : a ≤ 1 := (div_le_one hT0).2 (by exact_mod_cast hsT)
        let k (n : ℕ) : ℕ := ⌊a * ((n : ℝ) + 1)⌋₊
        have hk (n : ℕ) : k n ≤ n + 1 := by
          refine Nat.floor_le_of_le ?_
          push_cast
          exact mul_le_of_le_one_left (by positivity) ha1
        have hlim : Tendsto (fun n ↦ t n (k n)) atTop (𝓝 s) := by
          rw [← NNReal.tendsto_coe]
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          have h2 := ((tendsto_nat_floor_mul_div_atTop ha0).comp h1).const_mul (T : ℝ)
          have h3 : (T : ℝ) * a = s := by
            simp only [a]
            field_simp
          rw [h3] at h2
          refine h2.congr fun n ↦ ?_
          simp [t, k]
        have hev : ∀ᶠ n in atTop, x < B (t n (k n)) ω :=
          ((hcont.tendsto s).comp hlim).eventually (lt_mem_nhds hs)
        obtain ⟨N, hN⟩ := eventually_atTop.1 hev
        refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ ⟨k n, hk n, ?_⟩⟩
        rw [ht0, h0, sub_zero]
        exact hN n hn
    _ = ⨆ N, P (⋂ n, ⋂ (_ : N ≤ n), E n) := hmono.measure_iUnion
    _ ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) :=
        iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N le_rfl)).trans (hE N)

/-! ### The second Borel–Cantelli lemma for random variables -/

/-- The second Borel–Cantelli lemma for events given by independent random variables. -/
private lemma ae_frequently_mem_of_iIndepFun {X : ℕ → Ω → ℝ} (h : iIndepFun X P)
    (hX : ∀ n, AEMeasurable (X n) P) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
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

/-! ### The normalizing function -/

/-- The normalizing function `√(2 t log log t)` of the law of the iterated logarithm. -/
private noncomputable def lilNorm (t : ℝ) : ℝ := √(2 * t * Real.log (Real.log t))

private lemma lilNorm_nonneg (t : ℝ) : 0 ≤ lilNorm t := Real.sqrt_nonneg _

private lemma lilNorm_mono {s t : ℝ} (hs : 0 < s) (hs1 : 1 ≤ Real.log s) (hst : s ≤ t) :
    lilNorm s ≤ lilNorm t := by
  have h1 : Real.log s ≤ Real.log t := Real.log_le_log hs hst
  have h2 : Real.log (Real.log s) ≤ Real.log (Real.log t) := Real.log_le_log (by linarith) h1
  have h3 : 0 ≤ Real.log (Real.log s) := Real.log_nonneg hs1
  exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) h2 h3 (by linarith))

private lemma lilNorm_sq {t : ℝ} (ht : 0 ≤ t) (ht1 : 1 ≤ Real.log t) :
    lilNorm t ^ 2 = 2 * t * Real.log (Real.log t) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg ht1))

private lemma eventually_lilNorm_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < lilNorm t := by
  have h : Tendsto (fun t : ℝ≥0 ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  filter_upwards [h.eventually_gt_atTop 1, eventually_gt_atTop 0] with t h1 h2
  have h3 : (0 : ℝ) < t := by exact_mod_cast h2
  exact Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos h1))

/-! ### The upper bound at infinity -/

/-- The upper bound in the law of the iterated logarithm at infinity, for a fixed constant `c > 1`.
-/
private lemma ae_eventually_le_mul_lilNorm [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {c : ℝ≥0} (hc : 1 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, B t ω ≤ c * lilNorm t := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hlc : 0 < Real.log c := Real.log_pos hc'
  let E (n : ℕ) : Set Ω := {ω | 1 ≤ Real.log ((c : ℝ) ^ n) ∧
    ∃ s ≤ c ^ (n + 1), c * lilNorm ((c : ℝ) ^ n) < B s ω}
  have hE (n : ℕ) : P (E n) ≤
      ENNReal.ofReal (2 * ((Real.log c ^ (c : ℝ))⁻¹ * ((n : ℝ) ^ (c : ℝ))⁻¹)) := by
    by_cases hn : 1 ≤ Real.log ((c : ℝ) ^ n)
    · have hlog : Real.log ((c : ℝ) ^ n) = n * Real.log c := Real.log_pow _ _
      have hpos : 0 < (n : ℝ) * Real.log c := by linarith
      have hcn : (0 : ℝ) < (c : ℝ) ^ n := by positivity
      have h1 := measure_exists_le_lt_le hB (c ^ (n + 1))
        (mul_nonneg hc0.le (lilNorm_nonneg ((c : ℝ) ^ n)))
      have h2 : -(c * lilNorm ((c : ℝ) ^ n)) ^ 2 / (2 * ((c ^ (n + 1) : ℝ≥0) : ℝ)) =
          Real.log (n * Real.log c) * (-(c : ℝ)) := by
        rw [mul_pow, lilNorm_sq hcn.le hn, hlog]
        push_cast
        field_simp
        ring
      rw [h2, ← Real.rpow_def_of_pos hpos, Real.rpow_neg hpos.le,
        Real.mul_rpow (Nat.cast_nonneg n) hlc.le, mul_inv, mul_comm (((n : ℝ) ^ (c : ℝ))⁻¹)] at h1
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact (measure_mono fun ω hω ↦ hω.2).trans h1
    · have : E n = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hn hω.1
      rw [this, measure_empty]
      exact zero_le
  have hsum : ∑' n, P (E n) ≠ ∞ := by
    have h1 : Summable fun n : ℕ ↦ 2 * ((Real.log c ^ (c : ℝ))⁻¹ * ((n : ℝ) ^ (c : ℝ))⁻¹) :=
      ((Real.summable_nat_rpow_inv.2 hc').mul_left _).mul_left _
    exact ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE)
  have hlogtop : Tendsto (fun n : ℕ ↦ Real.log ((c : ℝ) ^ n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hc')
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.and (hlogtop.eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (c ^ N)] with t ht
  have hcN : 1 ≤ c ^ N := one_le_pow₀ hc.le
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (hcN.trans ht) hc
  have hNn : N ≤ n := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hc).1 (ht.trans_lt hn2))
  obtain ⟨h1, h2⟩ := hN n hNn
  have h3 : B t ω ≤ c * lilNorm ((c : ℝ) ^ n) := by
    by_contra! h
    exact h1 ⟨h2, t, hn2.le, h⟩
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
  exact lilNorm_mono (by positivity) h2 (by exact_mod_cast hn1)

/-! ### The lower bound at infinity -/

/-- The lower bound for the increments along the powers of `r`. -/
private lemma ae_frequently_mul_lilNorm_le_sub [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {r : ℝ≥0} (hr : 4 ≤ r) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (1 - 1 / (r : ℝ)) * lilNorm ((r : ℝ) ^ (n + 1)) ≤ B (r ^ (n + 1)) ω - B (r ^ n) ω := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hlog4 : 1 ≤ Real.log r :=
    (Real.le_log_iff_exp_le hr0).2 (by linarith [Real.exp_one_lt_three])
  let a : ℝ := 1 - 1 / r
  have har : a * r = r - 1 := by
    simp only [a]
    field_simp
  have ha0 : 0 < a := by
    have : 0 < a * r := by rw [har]; linarith
    exact pos_of_mul_pos_left this hr0.le
  let C : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(r / 2)) * (Real.log r)⁻¹
  have hC : 0 < C := by positivity
  have hmono : Monotone fun n : ℕ ↦ r ^ n := pow_right_mono₀ hr1
  have hP (n : ℕ) : ENNReal.ofReal (C * ((n + 1 : ℕ) : ℝ)⁻¹) ≤
      P ((fun ω ↦ B (r ^ (n + 1)) ω - B (r ^ n) ω) ⁻¹'
        Set.Ici (a * lilNorm ((r : ℝ) ^ (n + 1)))) := by
    let v : ℝ≥0 := nndist ((r ^ (n + 1) : ℝ≥0) : ℝ) ((r ^ n : ℝ≥0) : ℝ)
    have hrn : (0 : ℝ) < (r : ℝ) ^ n := by positivity
    have hv : (v : ℝ) = (r : ℝ) ^ n * (r - 1) := by
      simp only [v, coe_nndist, Real.dist_eq]
      push_cast
      rw [pow_succ, abs_of_nonneg]
      · ring
      · nlinarith
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, NNReal.coe_zero] at hv
      have : 0 < (r : ℝ) ^ n * (r - 1) := mul_pos hrn (by linarith)
      linarith
    have hlogn : Real.log ((r : ℝ) ^ (n + 1)) = ((n + 1 : ℕ) : ℝ) * Real.log r := Real.log_pow _ _
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hlogn1 : 1 ≤ Real.log ((r : ℝ) ^ (n + 1)) := by
      rw [hlogn]
      nlinarith
    let L : ℝ := Real.log (Real.log ((r : ℝ) ^ (n + 1)))
    have hL : 0 ≤ L := Real.log_nonneg hlogn1
    let y : ℝ := √(2 * a * L)
    have hy2 : y ^ 2 = 2 * a * L := Real.sq_sqrt (by positivity)
    have hvy : √v * y = a * lilNorm ((r : ℝ) ^ (n + 1)) := by
      rw [← pow_left_inj₀ (by positivity) (mul_nonneg ha0.le (lilNorm_nonneg _)) two_ne_zero,
        mul_pow, mul_pow, hy2, Real.sq_sqrt (NNReal.coe_nonneg v), lilNorm_sq (by positivity) hlogn1]
      change (v : ℝ) * (2 * a * L) = a ^ 2 * (2 * (r : ℝ) ^ (n + 1) * L)
      rw [hv, ← har, pow_succ]
      ring
    have h1 := le_measure_ge_of_hasLaw_gaussianReal hv0
      (hB.hasLaw_sub (r ^ (n + 1)) (r ^ n)) (Real.sqrt_nonneg (2 * a * L))
    change _ ≤ P {ω | √v * y ≤ _} at h1
    rw [hvy] at h1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    have h2 : (y + 1) ^ 2 ≤ 2 * L + r := by
      have h3 : 0 ≤ (y - a * r) ^ 2 := sq_nonneg _
      have h4 : a * (y + 1) ^ 2 ≤ a * (2 * L + r) := by
        have h5 : (r : ℝ) * (1 - a) = 1 := by linarith
        have h6 : 0 ≤ (1 - a) * (y - a * r) ^ 2 :=
          mul_nonneg (by nlinarith) h3
        have h7 : (1 - a) * (y - a * r) ^ 2 =
            (1 - a) * y ^ 2 - 2 * a * y * (r * (1 - a)) + a ^ 2 * r * (r * (1 - a)) := by ring
        rw [h7, h5] at h6
        have h8 : a ^ 2 * r = a * (r - 1) := by rw [← har]; ring
        nlinarith
      exact le_of_mul_le_mul_left h4 ha0
    have h9 : Real.exp (-L) = (Real.log r)⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith), hlogn, mul_inv, mul_comm]
    calc C * ((n + 1 : ℕ) : ℝ)⁻¹
        = (√(2 * Real.pi))⁻¹ * Real.exp (-(r / 2) + -L) := by
          rw [Real.exp_add, h9]
          simp only [C]
          ring
      _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(y + 1) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hsum : ∑' n : ℕ, P ((fun ω ↦ B (r ^ (n + 1)) ω - B (r ^ n) ω) ⁻¹'
      Set.Ici (a * lilNorm ((r : ℝ) ^ (n + 1)))) = ∞ := by
    refine top_unique (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hP))
    symm
    by_contra h
    have h1 := ENNReal.summable_toReal h
    have h2 (n : ℕ) : (ENNReal.ofReal (C * ((n + 1 : ℕ) : ℝ)⁻¹)).toReal =
        C * ((n + 1 : ℕ) : ℝ)⁻¹ := ENNReal.toReal_ofReal (by positivity)
    simp_rw [h2] at h1
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1
      ((summable_mul_left_iff hC.ne').1 h1))
  exact ae_frequently_mem_of_iIndepFun (hB.hasIndepIncrements.nat hmono)
    (fun n ↦ (hB.aemeasurable _).sub (hB.aemeasurable _)) (fun n ↦ measurableSet_Ici) hsum

/-- The lower bound in the law of the iterated logarithm at infinity, for the constant `1 - 3 / k`.
-/
private lemma ae_frequently_mul_lilNorm_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, (1 - 3 / (k : ℝ)) * lilNorm t ≤ B t ω := by
  let r : ℝ≥0 := (k : ℝ≥0) ^ 2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hr : 4 ≤ r := by
    have h : (2 : ℝ≥0) ≤ k := by exact_mod_cast hk
    calc (4 : ℝ≥0) = 2 ^ 2 := by norm_num
      _ ≤ (k : ℝ≥0) ^ 2 := by gcongr
  have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) hr
  have hrk : (r : ℝ) = (k : ℝ) ^ 2 := by simp [r]
  have hr1' : (1 : ℝ) < r := by exact_mod_cast hr1
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr1
  have hlogtop : Tendsto (fun n : ℕ ↦ Real.log ((r : ℝ) ^ n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hr1')
  filter_upwards [ae_frequently_mul_lilNorm_le_sub hB hr,
    ae_eventually_le_mul_lilNorm hB.neg one_lt_two] with ω h1 h2
  have h3 := (hpow.eventually h2).and (hlogtop.eventually_ge_atTop 1)
  refine (hpow.comp (tendsto_add_atTop_nat 1)).frequently ((h1.and_eventually h3).mono ?_)
  rintro n ⟨h4, h5, h6⟩
  have h5' : -B (r ^ n) ω ≤ 2 * lilNorm ((r : ℝ) ^ n) := by simpa using h5
  have hrn : (0 : ℝ) < (r : ℝ) ^ n := by positivity
  have hle : (r : ℝ) ^ n ≤ (r : ℝ) ^ (n + 1) := pow_le_pow_right₀ hr1'.le (Nat.le_succ n)
  have h7 : Real.log ((r : ℝ) ^ n) ≤ Real.log ((r : ℝ) ^ (n + 1)) := Real.log_le_log hrn hle
  have h8 : k * lilNorm ((r : ℝ) ^ n) ≤ lilNorm ((r : ℝ) ^ (n + 1)) := by
    refine le_of_sq_le_sq ?_ (lilNorm_nonneg _)
    rw [mul_pow, lilNorm_sq hrn.le h6, lilNorm_sq (by positivity) (h6.trans h7), ← hrk, pow_succ]
    have h9 := Real.log_le_log (by linarith) h7
    calc (r : ℝ) * (2 * (r : ℝ) ^ n * Real.log (Real.log ((r : ℝ) ^ n)))
        = 2 * ((r : ℝ) ^ n * r) * Real.log (Real.log ((r : ℝ) ^ n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [pow_succ] at h9) (by positivity)
  have h9 : lilNorm ((r : ℝ) ^ n) ≤ 1 / k * lilNorm ((r : ℝ) ^ (n + 1)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk0]
    linarith
  have h10 : 1 / (r : ℝ) ≤ 1 / k := by
    rw [hrk]
    exact one_div_le_one_div_of_le hk0 (by nlinarith)
  have h11 := mul_le_mul_of_nonneg_right h10 (lilNorm_nonneg ((r : ℝ) ^ (n + 1)))
  have h12 : 3 / (k : ℝ) = 3 * (1 / k) := by ring
  simp only [Function.comp_apply, NNReal.coe_pow]
  rw [h12]
  linarith

/-! ### The law of the iterated logarithm -/

/-- The law of the iterated logarithm at infinity. -/
private lemma ae_limsup_atTop_eq_one [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ ((B t ω / lilNorm t : ℝ) : EReal)) atTop = 1 := by
  have hu : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ t : ℝ≥0 in atTop,
      B t ω ≤ ((1 + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) * lilNorm t :=
    ae_all_iff.2 fun k ↦ ae_eventually_le_mul_lilNorm hB (lt_add_of_pos_right 1 (by positivity))
  have hl : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ t : ℝ≥0 in atTop,
      (1 - 3 / ((k + 2 : ℕ) : ℝ)) * lilNorm t ≤ B t ω :=
    ae_all_iff.2 fun k ↦ ae_frequently_mul_lilNorm_le hB (Nat.le_add_left 2 k)
  filter_upwards [hu, hl] with ω h1 h2
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun k : ℕ ↦ (((1 + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) : EReal)) atTop
        (𝓝 1) := by
      rw [← EReal.coe_one, EReal.tendsto_coe]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    refine ge_of_tendsto' hlim fun k ↦ limsup_le_of_le (h := ?_)
    filter_upwards [h1 k, eventually_lilNorm_pos] with t h3 h4
    exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ h4).2 h3)
  · have hlim : Tendsto (fun k : ℕ ↦ ((1 - 3 / ((k + 2 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 1) := by
      rw [← EReal.coe_one, EReal.tendsto_coe]
      have h := ((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp
        (tendsto_add_atTop_nat 2)).const_sub 1
      simpa using h
    refine le_of_tendsto' hlim fun k ↦ le_limsup_of_frequently_le ?_
    refine ((h2 k).and_eventually eventually_lilNorm_pos).mono fun t ht ↦ ?_
    exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ ht.2).2 ht.1)

/-- [kallenberg2021], Theorem 14.18 (Khinchin). -/
theorem ae_limsup_div_sqrt_log_log_eq_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ≥0 ↦
        ((B t ω / √(2 * t * Real.log (Real.log (1 / t))) : ℝ) : EReal)) (𝓝[>] 0) = 1 ∧
      limsup (fun t : ℝ≥0 ↦
        ((B t ω / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = 1 := by
  filter_upwards [ae_limsup_atTop_eq_one hB,
    ae_limsup_atTop_eq_one (isBrownianReal_inversion hB)] with ω h1 h2
  refine ⟨?_, h1⟩
  rw [← inv_nhdsGT_zero (𝕜 := ℝ≥0)] at h2
  change limsup ((fun t : ℝ≥0 ↦ ((t * B (1 / t) ω / lilNorm t : ℝ) : EReal)) ∘ fun t ↦ t⁻¹)
    (𝓝[>] 0) = 1 at h2
  rw [← h2]
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  simp only [Function.comp_apply, one_div, inv_inv, NNReal.coe_inv, lilNorm]
  congr 1
  have h3 : √(2 * (t : ℝ) * Real.log (Real.log (t : ℝ)⁻¹)) =
      t * √(2 * (t : ℝ)⁻¹ * Real.log (Real.log (t : ℝ)⁻¹)) := by
    nth_rewrite 3 [← Real.sqrt_sq ht0.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  rw [h3, div_mul_eq_div_div, div_eq_inv_mul (B t ω)]

end Kallenberg.Internal.Brownian
