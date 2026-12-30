/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.Markov.MaximalInequality
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.NNRat.Encodable
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.FunctionalConvergence.IteratedLogarithm

/-! # Auxiliary results

Oscillation of Brownian motion between t and rt, and two lemmas on changes of clock.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.WalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Gaussian estimates and the maximal inequality -/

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
  have key := Kallenberg.Internal.Markov.mul_measure_exists_sum_mem_le (hB.hasIndepIncrements.nat ht) hζ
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

/-! ### The block bound -/

private lemma measure_block_event_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {r : ℝ≥0} (hr : 1 < r) (n : ℕ)
    (hn : 1 ≤ (n : ℝ) * Real.log (r : ℝ)) :
    P {ω | ∃ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n ∧
      √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) <
        |B (r ^ n + s) ω - B (r ^ n) ω|} ≤
      4 * ENNReal.ofReal (((n : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ)) := by
  set tn : ℝ≥0 := r ^ n
  set T : ℝ≥0 := r ^ 2 * tn - tn
  set c : ℝ := √(2 * ((r : ℝ) ^ 2 - 1))
  set x : ℝ := c * lilNorm (tn : ℝ)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans hr)
  have htn_nn_pos : (0 : ℝ≥0) < tn := pow_pos (zero_lt_one.trans hr) n
  have htn_pos : (0 : ℝ) < (tn : ℝ) := by exact_mod_cast htn_nn_pos
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr)
  have hlog_tn : Real.log (tn : ℝ) = (n : ℝ) * Real.log (r : ℝ) := by
    simp only [tn, NNReal.coe_pow]
    exact Real.log_pow (r : ℝ) n
  have hlog_tn_ge : 1 ≤ Real.log (tn : ℝ) := by
    rw [hlog_tn]; exact hn
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr2 : (1 : ℝ) < (r : ℝ) ^ 2 := one_lt_pow₀ hrR (by norm_num : (2 : ℕ) ≠ 0)
  have hle : tn ≤ r ^ 2 * tn := by
    calc tn = 1 * tn := (one_mul tn).symm
      _ ≤ r ^ 2 * tn := mul_le_mul_of_nonneg_right (one_lt_pow₀ hr (by norm_num : (2 : ℕ) ≠ 0)).le (le_of_lt htn_nn_pos)
  have hT_coe : (T : ℝ) = ((r : ℝ) ^ 2 - 1) * (tn : ℝ) := by
    show ((r ^ 2 * tn - tn : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_sub hle]
    push_cast
    ring
  have hc2 : c ^ 2 = 2 * ((r : ℝ) ^ 2 - 1) := by
    have hnn : 0 ≤ 2 * ((r : ℝ) ^ 2 - 1) := by linarith
    exact Real.sq_sqrt hnn
  have hx_nonneg : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (lilNorm_nonneg _)
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := by
    rw [hT_coe]
    exact mul_nonneg (by linarith) (le_of_lt htn_pos)
  -- The two-sided maximal inequality for the shifted Brownian motion.
  have hshift := hB.shift tn
  have hE1 : P {ω | ∃ s ≤ T, x < (fun s ω ↦ B (tn + s) ω - B tn ω) s ω} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (T : ℝ)))) :=
    measure_exists_le_lt_le hshift T hx_nonneg
  have hE2 : P {ω | ∃ s ≤ T, x < (-(fun s ω ↦ B (tn + s) ω - B tn ω)) s ω} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (T : ℝ)))) :=
    measure_exists_le_lt_le hshift.neg T hx_nonneg
  -- Portmanteau: the event is contained in the union of the two one-sided events.
  have hsubset : P {ω | ∃ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n ∧
      √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) <
        |B (r ^ n + s) ω - B (r ^ n) ω|} ≤
      P ({ω | ∃ s ≤ T, x < (fun s ω ↦ B (tn + s) ω - B tn ω) s ω} ∪
        {ω | ∃ s ≤ T, x < (-(fun s ω ↦ B (tn + s) ω - B tn ω)) s ω}) := by
    refine measure_mono_ae ?_
    filter_upwards with ω hω
    obtain ⟨s, hs, hlt⟩ := hω
    have hlt' : x < |(fun s ω ↦ B (tn + s) ω - B tn ω) s ω| := by
      simpa only [x, tn, T] using hlt
    rcases lt_abs.mp hlt' with h | h
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  -- Evaluation of the exponential.
  have hexp : -(x ^ 2) / (2 * (T : ℝ)) = -2 * Real.log ((n : ℝ) * Real.log (r : ℝ)) := by
    have hTsq : (T : ℝ) ≠ 0 := by
      rw [hT_coe]
      exact mul_ne_zero (by linarith) htn_pos.ne'
    have hlil : lilNorm (tn : ℝ) ^ 2 = 2 * (tn : ℝ) * Real.log ((n : ℝ) * Real.log (r : ℝ)) := by
      rw [lilNorm_sq (le_of_lt htn_pos) hlog_tn_ge, hlog_tn]
    have hx2 : x ^ 2 = c ^ 2 * lilNorm (tn : ℝ) ^ 2 := by
      dsimp only [x]
      rw [mul_pow]
    rw [hx2, hc2, hlil, hT_coe]
    field_simp [hlogr.ne']
  have hpow : Real.exp (-2 * Real.log ((n : ℝ) * Real.log (r : ℝ))) =
      ((n : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ) := by
    have hpos : 0 < (n : ℝ) * Real.log (r : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by
        have h1 : (0 : ℝ) < 1 / Real.log (r : ℝ) := by positivity
        -- `hn : 1 ≤ n * log r` and `log r > 0` give `n > 0`
        nlinarith
      positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  calc P {ω | ∃ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n ∧
        √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) <
          |B (r ^ n + s) ω - B (r ^ n) ω|}
      ≤ P ({ω | ∃ s ≤ T, x < (fun s ω ↦ B (tn + s) ω - B tn ω) s ω} ∪
          {ω | ∃ s ≤ T, x < (-(fun s ω ↦ B (tn + s) ω - B tn ω)) s ω}) := hsubset
    _ ≤ P {ω | ∃ s ≤ T, x < (fun s ω ↦ B (tn + s) ω - B tn ω) s ω} +
          P {ω | ∃ s ≤ T, x < (-(fun s ω ↦ B (tn + s) ω - B tn ω)) s ω} := measure_union_le _ _
    _ ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (T : ℝ)))) +
          2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (T : ℝ)))) := add_le_add hE1 hE2
    _ = 4 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * (T : ℝ)))) := by ring
    _ = 4 * ENNReal.ofReal (((n : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ)) := by
        rw [hexp, hpow]

private lemma ae_eventually_block_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {r : ℝ≥0} (hr : 1 < r) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n →
      |B (r ^ n + s) ω - B (r ^ n) ω| ≤
        √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) := by
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr)
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n ∧
      √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) <
        |B (r ^ n + s) ω - B (r ^ n) ω|}
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log (r : ℝ))⁻¹)
  have hN1 : 1 < (N : ℝ) * Real.log (r : ℝ) := by
    have h : 1 / Real.log (r : ℝ) < (N : ℝ) := by simpa [one_div] using hN
    exact (div_lt_iff₀ hlogr).mp h
  have hNL : 1 ≤ (N : ℝ) * Real.log (r : ℝ) := le_of_lt hN1
  have hA : ∀ n, P (A (n + N)) ≤
      4 * ENNReal.ofReal ((((n + N : ℕ) : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ)) := by
    intro n
    have hNle : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast Nat.le_add_left N n
    have hn : 1 ≤ ((n + N : ℕ) : ℝ) * Real.log (r : ℝ) :=
      le_trans hNL (mul_le_mul_of_nonneg_right hNle hlogr.le)
    exact measure_block_event_le hB hr (n + N) hn
  let xfun : ℕ → ℝ := fun n ↦
    4 * ((((n + N : ℕ) : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ))
  have hA' : ∀ n, P (A (n + N)) ≤ ENNReal.ofReal (xfun n) := by
    intro n
    refine (hA n).trans ?_
    rw [show xfun n = 4 * ((((n + N : ℕ) : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ)) from rfl,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hsum4 : Summable xfun := by
    have hsum2 : Summable (fun n : ℕ ↦ ((((n + N : ℕ) : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ))) := by
      have hN1nat : 1 ≤ N := by
        by_contra h
        have h0 : N = 0 := by omega
        rw [h0] at hN1
        norm_num at hN1
      have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (-2 : ℝ))) := Real.summable_nat_rpow.2 (by norm_num)
      have hshift : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-2 : ℝ))) := by
        have h := (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (-2 : ℝ))) 1).2 hbase
        have h' : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ))) =
            fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-2 : ℝ)) := by
          funext n; push_cast; ring
        rwa [h'] at h
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) ?_ (hshift.mul_left ((Real.log (r : ℝ)) ^ (-2 : ℝ)))
      intro n
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (n : ℝ) + 1 ≤ ((n + N : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1nat
        linarith
      have hpowle : (((n + N : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ (((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hnpos hle (by norm_num)
      have hlognn : 0 ≤ (Real.log (r : ℝ)) ^ (-2 : ℝ) := by positivity
      calc (((n + N : ℕ) : ℝ) * Real.log (r : ℝ)) ^ (-2 : ℝ)
          = (((n + N : ℕ) : ℝ) ^ (-2 : ℝ)) * (Real.log (r : ℝ)) ^ (-2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hlogr)]
        _ ≤ (((n : ℝ) + 1) ^ (-2 : ℝ)) * (Real.log (r : ℝ)) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpowle hlognn
        _ = (Real.log (r : ℝ)) ^ (-2 : ℝ) * (((n : ℝ) + 1) ^ (-2 : ℝ)) := by ring
    simpa only [xfun] using hsum2.mul_left 4
  have hsum : ∑' n, P (A (n + N)) ≠ ∞ := by
    have heq : (∑' n, ENNReal.ofReal (xfun n)) = ENNReal.ofReal (∑' n, xfun n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity : ∀ n, 0 ≤ xfun n) hsum4).symm
    have hle : ∑' n, P (A (n + N)) ≤ ENNReal.ofReal (∑' n, xfun n) := by
      rw [← heq]
      exact ENNReal.tsum_le_tsum hA'
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hzero := measure_limsup_atTop_eq_zero (μ := P) (s := fun n ↦ A (n + N)) hsum
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup (fun n ↦ A (n + N)) atTop := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hae] with ω hω
  rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hω
  obtain ⟨M, hM⟩ := hω
  refine ⟨M + N, fun k hk s hs ↦ ?_⟩
  have hk_eq : (k - N) + N = k := by omega
  have hge : M ≤ k - N := by omega
  have hnot : ω ∉ A ((k - N) + N) := hM (k - N) hge
  rw [hk_eq] at hnot
  exact le_of_not_gt fun hlt ↦ hnot ⟨s, hs, hlt⟩

private lemma exists_pow_bracket {r t : ℝ≥0} (hr : 1 < r) (ht : 1 ≤ t) :
    ∃ n : ℕ, r ^ n ≤ t ∧ t < r ^ (n + 1) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hT0 : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht)
  have hL : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  let n : ℕ := ⌊Real.log (t : ℝ) / Real.log (r : ℝ)⌋₊
  have hnonneg : 0 ≤ Real.log (t : ℝ) / Real.log (r : ℝ) := by
    have hlt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
    positivity
  have h1 : (n : ℝ) ≤ Real.log (t : ℝ) / Real.log (r : ℝ) := Nat.floor_le hnonneg
  have h2 : Real.log (t : ℝ) / Real.log (r : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : (n : ℝ) * Real.log (r : ℝ) ≤ Real.log (t : ℝ) := by
    rw [le_div_iff₀ hL] at h1
    simpa [mul_comm] using h1
  have h2' : Real.log (t : ℝ) < ((n : ℝ) + 1) * Real.log (r : ℝ) := by
    rw [div_lt_iff₀ hL] at h2
    simpa [mul_comm] using h2
  refine ⟨n, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_pow]
    have hlog : Real.log ((r : ℝ) ^ n) ≤ Real.log (t : ℝ) := by
      rw [Real.log_pow]
      simpa using h1'
    exact (Real.log_le_log_iff (by positivity) hT0).mp hlog
  · rw [← NNReal.coe_lt_coe, NNReal.coe_pow]
    have hlog : Real.log (t : ℝ) < Real.log ((r : ℝ) ^ (n + 1)) := by
      rw [Real.log_pow]
      push_cast
      simpa using h2'
    exact (Real.log_lt_log_iff hT0 (by positivity)).mp hlog

private lemma ae_limsup_iSup_enorm_sub_div_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {r : ℝ≥0} (hr : 1 < r) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ)))
      atTop ≤ ENNReal.ofReal (2 * √(2 * ((r : ℝ) ^ 2 - 1))) := by
  have hblk := ae_eventually_block_le hB hr
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ≥0) < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  have hc0 : 0 ≤ √(2 * ((r : ℝ) ^ 2 - 1)) := Real.sqrt_nonneg _
  filter_upwards [hblk] with ω hblkω
  refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ ?_
  obtain ⟨N, hN⟩ := hblkω
  obtain ⟨Nlog, hNlog⟩ := exists_nat_gt ((Real.log (r : ℝ))⁻¹)
  have hNlog1 : 1 < (Nlog : ℝ) * Real.log (r : ℝ) := by
    have h : 1 / Real.log (r : ℝ) < (Nlog : ℝ) := by simpa [one_div] using hNlog
    exact (div_lt_iff₀ hlogr).mp h
  let M : ℕ := max N Nlog
  have hMN : N ≤ M := le_max_left _ _
  have hMlog : 1 ≤ (M : ℝ) * Real.log (r : ℝ) := by
    have h1 : (Nlog : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N Nlog
    exact le_trans (le_of_lt hNlog1) (mul_le_mul_of_nonneg_right h1 hlogr.le)
  let T0 : ℝ≥0 := max (r ^ M) ⟨Real.exp 2, (Real.exp_pos 2).le⟩
  refine eventually_atTop.mpr ⟨T0, fun t ht ↦ ?_⟩
  have htM : r ^ M ≤ t := le_trans (le_max_left _ _) ht
  have htexp : Real.exp 2 ≤ (t : ℝ) := by
    have h1 : (⟨Real.exp 2, (Real.exp_pos 2).le⟩ : ℝ≥0) ≤ t := le_trans (le_max_right _ _) ht
    exact_mod_cast h1
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ≥0) ≤ r ^ M := one_le_pow₀ hr.le
    exact le_trans h1 htM
  obtain ⟨n, htn_le, ht_lt⟩ := exists_pow_bracket hr ht1
  have hnM : M ≤ n := by
    by_contra hnot
    have hle : n + 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    have hpow : r ^ (n + 1) ≤ r ^ M := pow_le_pow_right₀ hr.le hle
    have : r ^ (n + 1) ≤ t := le_trans hpow htM
    exact (not_lt_of_ge this) ht_lt
  have hnN : N ≤ n := le_trans hMN hnM
  have hnlog : 1 ≤ (n : ℝ) * Real.log (r : ℝ) := by
    have h1 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    exact le_trans hMlog (mul_le_mul_of_nonneg_right h1 hlogr.le)
  have htn_pos_nn : (0 : ℝ≥0) < r ^ n := pow_pos hr0 n
  have htn_pos : (0 : ℝ) < ((r ^ n : ℝ≥0) : ℝ) := by exact_mod_cast htn_pos_nn
  have hlog_tn : Real.log ((r ^ n : ℝ≥0) : ℝ) = (n : ℝ) * Real.log (r : ℝ) := by
    rw [NNReal.coe_pow]
    exact Real.log_pow (r : ℝ) n
  have hlog_tn_ge : 1 ≤ Real.log ((r ^ n : ℝ≥0) : ℝ) := by rwa [hlog_tn]
  have hlogt_gt : 1 < Real.log (t : ℝ) := by
    have h1 : Real.log (Real.exp 2) ≤ Real.log (t : ℝ) :=
      Real.log_le_log (Real.exp_pos 2) htexp
    rw [Real.log_exp] at h1
    linarith
  have hlogt_ge : 1 ≤ Real.log (t : ℝ) := le_of_lt hlogt_gt
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (zero_lt_one.trans_le ht1)
  have hlil_pos : 0 < lilNorm (t : ℝ) := lilNorm_pos ht0 hlogt_gt
  refine iSup₂_le fun u hu ↦ ?_
  have htu : t ≤ u := hu.1
  have hur : u ≤ r * t := hu.2
  have htn_le_t : r ^ n ≤ t := htn_le
  have hru_lt : r * t < r ^ 2 * r ^ n := by
    have hop : (0 : ℝ≥0) < r := hr0
    have h1 : r * t < r * r ^ (n + 1) := mul_lt_mul_of_pos_left ht_lt hop
    have h2 : r * r ^ (n + 1) = r ^ 2 * r ^ n := by ring
    rwa [h2] at h1
  have hut_le : u - r ^ n ≤ r ^ 2 * r ^ n - r ^ n := by
    refine tsub_le_tsub_right ?_ (r ^ n)
    exact le_trans hur (le_of_lt hru_lt)
  have htt_le : t - r ^ n ≤ r ^ 2 * r ^ n - r ^ n := by
    refine tsub_le_tsub_right ?_ (r ^ n)
    have h1 : r ^ (n + 1) ≤ r ^ 2 * r ^ n := by
      calc r ^ (n + 1) ≤ r ^ (n + 2) := pow_le_pow_right₀ hr.le (Nat.le_succ _)
        _ = r ^ 2 * r ^ n := by ring
    exact le_of_lt (lt_of_lt_of_le ht_lt h1)
  have hBarg : ∀ s : ℝ≥0, s ≤ r ^ 2 * r ^ n - r ^ n →
      |B (r ^ n + s) ω - B (r ^ n) ω| ≤
        √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) := hN n hnN
  have hu_bound : |B u ω - B (r ^ n) ω| ≤ √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) := by
    have h := hBarg (u - r ^ n) hut_le
    have heq : r ^ n + (u - r ^ n) = u := add_tsub_cancel_of_le (le_trans htn_le_t htu)
    rwa [heq] at h
  have ht_bound : |B t ω - B (r ^ n) ω| ≤ √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ) := by
    have h := hBarg (t - r ^ n) htt_le
    have heq : r ^ n + (t - r ^ n) = t := add_tsub_cancel_of_le htn_le_t
    rwa [heq] at h
  have hreal : |B u ω - B t ω| ≤ 2 * √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm (t : ℝ) := by
    have htri : |B u ω - B t ω| ≤
        |B u ω - B (r ^ n) ω| + |B t ω - B (r ^ n) ω| := by
      have : B u ω - B t ω = (B u ω - B (r ^ n) ω) + (B (r ^ n) ω - B t ω) := by ring
      rw [this]
      calc |(B u ω - B (r ^ n) ω) + (B (r ^ n) ω - B t ω)|
          ≤ |B u ω - B (r ^ n) ω| + |B (r ^ n) ω - B t ω| := abs_add_le _ _
        _ = |B u ω - B (r ^ n) ω| + |B t ω - B (r ^ n) ω| := by rw [abs_sub_comm (B (r ^ n) ω) (B t ω)]
    have hlil_mono : lilNorm ((r ^ n : ℝ≥0) : ℝ) ≤ lilNorm (t : ℝ) :=
      lilNorm_mono htn_pos hlog_tn_ge (by exact_mod_cast htn_le_t)
    have hsum : |B u ω - B (r ^ n) ω| + |B t ω - B (r ^ n) ω| ≤
        2 * (√(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ)) := by linarith
    calc |B u ω - B t ω| ≤ 2 * (√(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm ((r ^ n : ℝ≥0) : ℝ)) :=
          le_trans htri hsum
      _ ≤ 2 * (√(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm (t : ℝ)) := by
          gcongr
      _ = 2 * √(2 * ((r : ℝ) ^ 2 - 1)) * lilNorm (t : ℝ) := by ring
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_div_of_pos hlil_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hlil_pos]
  exact hreal

private lemma limsup_iSup_enorm_sub_div_mono (B : ℝ≥0 → Ω → ℝ) (ω : Ω) {r r' : ℝ≥0} (h : r ≤ r') :
    limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop ≤
    limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r' * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop := by
  refine limsup_le_limsup (Eventually.of_forall fun t ↦ ?_)
  refine iSup₂_le fun u hu ↦ ?_
  refine le_iSup₂_of_le u ⟨hu.1, le_trans hu.2 ?_⟩ le_rfl
  gcongr

/-- [kallenberg2021], Lemma 22.7: for a real Brownian motion `B`, almost surely the upper limit, as
`t → ∞`, of `sup_{t ≤ u ≤ r t} |B_u - B_t| / √(2 t log log t)` tends to `0` as `r` decreases to `1`.
One null set serves for all `r`. -/
theorem ae_tendsto_limsup_iSup_enorm_sub_div_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℝ≥0 ↦ limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal √(2 * t * Real.log (Real.log t))) atTop) (𝓝[>] 1) (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let q : ℕ → ℝ≥0 := fun k ↦ 1 + ((k : ℝ≥0) + 1)⁻¹
  have hq1 : ∀ k, 1 < q k := by
    intro k
    have hpos : (0 : ℝ≥0) < ((k : ℝ≥0) + 1)⁻¹ := inv_pos.mpr (by positivity)
    exact lt_add_of_pos_right 1 hpos
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe (x := 0)]
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine h.congr fun k ↦ ?_
    push_cast
    rw [one_div]
  have hqlim : Tendsto q atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ≥0))).add hinv
    simpa [q] using h
  let g : ℝ≥0 → ℝ := fun r ↦ 2 * √(2 * ((r : ℝ) ^ 2 - 1))
  have hgcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg0 : g 1 = 0 := by simp [g]
  have hglim : Tendsto g (𝓝 1) (𝓝 0) := by
    have h := hgcont.tendsto 1
    simpa [hg0] using h
  have hBlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * √(2 * ((q k : ℝ) ^ 2 - 1))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ g (q k)) atTop (𝓝 0) := hglim.comp hqlim
    have h2 := ENNReal.tendsto_ofReal h1
    simpa only [ENNReal.ofReal_zero, g] using h2
  have hbound : ∀ k : ℕ, ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (q k * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop ≤
      ENNReal.ofReal (2 * √(2 * ((q k : ℝ) ^ 2 - 1))) :=
    fun k ↦ @ae_limsup_iSup_enorm_sub_div_le Ω m P hP B hB (q k) (hq1 k)
  have hbound_all := ae_all_iff.2 hbound
  change ∀ᵐ ω ∂P, Tendsto (fun r : ℝ≥0 ↦ limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop) (𝓝[>] 1) (𝓝 0)
  filter_upwards [hbound_all] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, ENNReal.ofReal (2 * √(2 * ((q k : ℝ) ^ 2 - 1))) ≤ ε := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.mp hBlim ε hε)
    exact ⟨K, hK K le_rfl⟩
  have hmem : Set.Ioo (1 : ℝ≥0) (q k0) ∈ 𝓝[>] (1 : ℝ≥0) := by
    have h : Set.Iio (q k0) ∈ 𝓝 (1 : ℝ≥0) := Iio_mem_nhds (hq1 k0)
    have h' := inter_mem_nhdsWithin (Set.Ioi (1 : ℝ≥0)) h
    simpa only [Set.Ioi_inter_Iio] using h'
  filter_upwards [hmem] with r hr
  calc limsup (fun t : ℝ≥0 ↦
        ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop
      ≤ limsup (fun t : ℝ≥0 ↦
        ⨆ u ∈ Set.Icc t (q k0 * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop :=
        limsup_iSup_enorm_sub_div_mono B ω (le_of_lt hr.2)
    _ ≤ ENNReal.ofReal (2 * √(2 * ((q k0 : ℝ) ^ 2 - 1))) := hω k0
    _ ≤ ε := hk0

/-! ### Path measurability and rational approximation for the change of clock -/

/-- A Brownian motion is almost everywhere measurable as a map into the path space. -/
private lemma aemeasurable_path_of_isBrownianReal [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : AEMeasurable (fun ω (t : ℝ≥0) ↦ B t ω) P := by
  obtain ⟨Y, hYm, -, -, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  refine ⟨fun ω t ↦ Y t ω, measurable_pi_iff.2 hYm, ?_⟩
  filter_upwards [hYB] with ω hω
  funext t
  exact (hω t).symm

/-- The nonnegative real attached to a rational number, used for rational times. -/
private noncomputable def ratTime (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

private lemma ratTime_coe {q : ℚ} (hq : 0 ≤ q) : (ratTime q : ℝ) = (q : ℝ) :=
  Real.coe_toNNReal _ (by exact_mod_cast hq)

/-- A real number in `[0, 2]` has a rational in `[0, 2]` within any positive distance. -/
private lemma exists_rat_abs_sub_lt {x ε : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 2 ∧ |(q : ℝ) - x| < ε := by
  have hlo_lt_hi : max (0 : ℝ) (x - ε / 2) < min 2 (x + ε / 2) := by
    have h1 : max (0 : ℝ) (x - ε / 2) < 2 := by
      have hx' : x - ε / 2 < 2 := by linarith
      exact max_lt (by norm_num) hx'
    have h2 : max (0 : ℝ) (x - ε / 2) < x + ε / 2 := by
      exact max_lt (by linarith) (by linarith)
    exact lt_min h1 h2
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlo_lt_hi
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
  have hq2R : (q : ℝ) ≤ 2 := le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
  have hq2 : q ≤ 2 := by exact_mod_cast hq2R
  refine ⟨q, hq0, hq2, ?_⟩
  have hqlo' : x - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqlo
  have hqhi' : (q : ℝ) < x + ε / 2 := lt_of_lt_of_le hqhi (min_le_right _ _)
  rw [abs_lt]
  constructor <;> linarith

/-- A large increment of a continuous path between two times in `[0, 2]` at distance `< δ` is
witnessed by two rationals in `[0, 2]` at distance `< δ`. -/
private lemma exists_rat_pair_of_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {a δ : ℝ} {s u : ℝ≥0} (hs : s ≤ 2) (hu : u ≤ 2)
    (hsu : |(s : ℝ) - (u : ℝ)| < δ) (haw : a < |w s - w u|) :
    ∃ q q' : ℚ, 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧ |(q : ℝ) - (q' : ℝ)| < δ ∧
      a < |w (ratTime q) - w (ratTime q')| := by
  have hgap : 0 < |w s - w u| - a := by linarith
  have hδgap : 0 < (δ - |(s : ℝ) - (u : ℝ)|) / 4 := by linarith
  have hcont_s : ∃ ε > 0, ∀ t : ℝ≥0, |(t : ℝ) - (s : ℝ)| < ε →
      |w t - w s| < (|w s - w u| - a) / 2 := by
    have h := Metric.continuousAt_iff.mp (hw.continuousAt (x := s)) ((|w s - w u| - a) / 2)
      (by linarith)
    obtain ⟨ε, hε0, hε⟩ := h
    refine ⟨ε, hε0, fun t ht ↦ ?_⟩
    have hdist : dist t s < ε := by
      change dist (t : ℝ) (s : ℝ) < ε
      rwa [Real.dist_eq]
    have hdist' := hε hdist
    rwa [Real.dist_eq] at hdist'
  have hcont_u : ∃ ε > 0, ∀ t : ℝ≥0, |(t : ℝ) - (u : ℝ)| < ε →
      |w t - w u| < (|w s - w u| - a) / 2 := by
    have h := Metric.continuousAt_iff.mp (hw.continuousAt (x := u)) ((|w s - w u| - a) / 2)
      (by linarith)
    obtain ⟨ε, hε0, hε⟩ := h
    refine ⟨ε, hε0, fun t ht ↦ ?_⟩
    have hdist : dist t u < ε := by
      change dist (t : ℝ) (u : ℝ) < ε
      rwa [Real.dist_eq]
    have hdist' := hε hdist
    rwa [Real.dist_eq] at hdist'
  obtain ⟨εs, hεs0, hεs⟩ := hcont_s
  obtain ⟨εu, hεu0, hεu⟩ := hcont_u
  let ε : ℝ := min (min εs εu) ((δ - |(s : ℝ) - (u : ℝ)|) / 4)
  have hε0 : 0 < ε := lt_min (lt_min hεs0 hεu0) hδgap
  have hε_le_s : ε ≤ εs := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_u : ε ≤ εu := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_delta : ε ≤ (δ - |(s : ℝ) - (u : ℝ)|) / 4 := min_le_right _ _
  obtain ⟨q, hq0, hq2, hq_s⟩ := exists_rat_abs_sub_lt (x := (s : ℝ)) (by positivity)
    (by exact_mod_cast hs) hε0
  obtain ⟨q', hq'0, hq'2, hq'_u⟩ := exists_rat_abs_sub_lt (x := (u : ℝ)) (by positivity)
    (by exact_mod_cast hu) hε0
  have hq_cont : |w (ratTime q) - w s| < (|w s - w u| - a) / 2 := by
    refine hεs (ratTime q) ?_
    rw [ratTime_coe hq0]
    exact lt_of_lt_of_le hq_s hε_le_s
  have hq'_cont : |w (ratTime q') - w u| < (|w s - w u| - a) / 2 := by
    refine hεu (ratTime q') ?_
    rw [ratTime_coe hq'0]
    exact lt_of_lt_of_le hq'_u hε_le_u
  refine ⟨q, q', hq0, hq2, hq'0, hq'2, ?_, ?_⟩
  · have h1 : |(q : ℝ) - (q' : ℝ)| ≤ |(q : ℝ) - (s : ℝ)| + |(s : ℝ) - (u : ℝ)| +
        |(q' : ℝ) - (u : ℝ)| := by
      have heq : (q : ℝ) - (q' : ℝ) = ((q : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ)) +
          ((u : ℝ) - (q' : ℝ)) := by ring
      rw [heq]
      have htri : |((q : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ)) + ((u : ℝ) - (q' : ℝ))| ≤
          |((q : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ))| + |(u : ℝ) - (q' : ℝ)| :=
        abs_add_le _ _
      have htri' : |((q : ℝ) - (s : ℝ)) + ((s : ℝ) - (u : ℝ))| ≤
          |(q : ℝ) - (s : ℝ)| + |(s : ℝ) - (u : ℝ)| := abs_add_le _ _
      rw [abs_sub_comm (u : ℝ) (q' : ℝ)] at htri
      linarith
    have h2 : |(q : ℝ) - (s : ℝ)| + |(s : ℝ) - (u : ℝ)| + |(q' : ℝ) - (u : ℝ)| < δ := by
      have h5 : 2 * ε ≤ (δ - |(s : ℝ) - (u : ℝ)|) / 2 := by linarith
      linarith [abs_sub_comm (s : ℝ) (u : ℝ)]
    exact lt_of_le_of_lt h1 h2
  · have htri : |w s - w u| ≤ |w s - w (ratTime q)| + |w (ratTime q) - w (ratTime q')| +
        |w (ratTime q') - w u| := by
      have heq : w s - w u = (w s - w (ratTime q)) + (w (ratTime q) - w (ratTime q')) +
          (w (ratTime q') - w u) := by ring
      rw [heq]
      have htri' : |(w s - w (ratTime q)) + (w (ratTime q) - w (ratTime q')) +
          (w (ratTime q') - w u)| ≤
          |(w s - w (ratTime q)) + (w (ratTime q) - w (ratTime q'))| +
            |w (ratTime q') - w u| :=
        abs_add_le _ _
      have htri'' : |(w s - w (ratTime q)) + (w (ratTime q) - w (ratTime q'))| ≤
          |w s - w (ratTime q)| + |w (ratTime q) - w (ratTime q')| := abs_add_le _ _
      linarith
    have htri' : |w s - w u| ≤ |w (ratTime q) - w s| + |w (ratTime q) - w (ratTime q')| +
        |w u - w (ratTime q')| := by
      rwa [abs_sub_comm (w s) (w (ratTime q)), abs_sub_comm (w (ratTime q')) (w u)] at htri
    have hq'_cont' : |w u - w (ratTime q')| < (|w s - w u| - a) / 2 := by
      rwa [abs_sub_comm (w u) (w (ratTime q'))]
    linarith

/-- The rational event that a path has a large increment between rational times in `[0, 2]`
at distance `< δ`. -/
private def clockRationalEvent (a δ : ℝ) : Set (ℝ≥0 → ℝ) :=
  {w | ∃ q q' : ℚ, 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧
    |(q : ℝ) - (q' : ℝ)| < δ ∧ a < |w (ratTime q) - w (ratTime q')|}

private lemma measurableSet_clockRationalEvent (a δ : ℝ) :
    MeasurableSet (clockRationalEvent a δ) := by
  have hset : clockRationalEvent a δ =
      ⋃ q : ℚ, ⋃ q' : ℚ, {w : ℝ≥0 → ℝ | 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧
        |(q : ℝ) - (q' : ℝ)| < δ ∧ a < |w (ratTime q) - w (ratTime q')|} := by
    ext w
    simp only [clockRationalEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun q' ↦ ?_
  by_cases h : 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧ |(q : ℝ) - (q' : ℝ)| < δ
  · have heq : {w : ℝ≥0 → ℝ | 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧
        |(q : ℝ) - (q' : ℝ)| < δ ∧ a < |w (ratTime q) - w (ratTime q')|} =
        {w : ℝ≥0 → ℝ | a < |w (ratTime q) - w (ratTime q')|} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hw; exact hw.2.2.2.2.2
      · intro hw; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hw⟩
    rw [heq]
    have hcont : Measurable (fun w : ℝ≥0 → ℝ ↦ w (ratTime q) - w (ratTime q')) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hcont)
  · have hemp : {w : ℝ≥0 → ℝ | 0 ≤ q ∧ q ≤ 2 ∧ 0 ≤ q' ∧ q' ≤ 2 ∧
        |(q : ℝ) - (q' : ℝ)| < δ ∧ a < |w (ratTime q) - w (ratTime q')|} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact h ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩
    rw [hemp]
    exact MeasurableSet.empty

/-- Rescaling time preserves the law on the path space. -/
private lemma measure_scaled_path_mem_eq [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : t ≠ 0) {S : Set (ℝ≥0 → ℝ)}
    (hS : MeasurableSet S) :
    P {ω | (fun u : ℝ≥0 ↦ (√t)⁻¹ * B (t * u) ω) ∈ S} =
      P {ω | (fun u : ℝ≥0 ↦ B u ω) ∈ S} := by
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ (√t)⁻¹ * B (t * u) ω
  have hW : IsBrownianReal W P := hB.smul ht
  have hWpath : AEMeasurable (fun ω (u : ℝ≥0) ↦ W u ω) P :=
    aemeasurable_path_of_isBrownianReal hW
  have hBpath : AEMeasurable (fun ω (u : ℝ≥0) ↦ B u ω) P :=
    aemeasurable_path_of_isBrownianReal hB
  have hmap : P.map (fun ω (u : ℝ≥0) ↦ W u ω) = P.map fun ω (u : ℝ≥0) ↦ B u ω :=
    Kallenberg.Internal.Brownian.map_path_eq_of_isPreBrownianReal hW.toIsPreBrownianReal
      hB.toIsPreBrownianReal hWpath hBpath
  calc P {ω | (fun u : ℝ≥0 ↦ W u ω) ∈ S}
      = (P.map fun ω (u : ℝ≥0) ↦ W u ω) S :=
          (Measure.map_apply_of_aemeasurable hWpath hS).symm
    _ = (P.map fun ω (u : ℝ≥0) ↦ B u ω) S := by rw [hmap]
    _ = P {ω | (fun u : ℝ≥0 ↦ B u ω) ∈ S} :=
          Measure.map_apply_of_aemeasurable hBpath hS

/-- For a Brownian motion and `a > 0`, the probability of a large increment of the path between
rational times in `[0, 2]` at distance `< 1/(n+1)` tends to `0` as `n → ∞`. -/
private lemma tendsto_measure_clockRationalEvent_zero [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ P {ω | (fun t : ℝ≥0 ↦ B t ω) ∈
      clockRationalEvent a (((n : ℝ) + 1)⁻¹)}) atTop (𝓝 0) := by
  obtain ⟨Y, hYm, hYc, -, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  have hYpath : Measurable fun ω ↦ (fun t : ℝ≥0 ↦ Y t ω) := measurable_pi_iff.2 hYm
  let Sseq : ℕ → Set Ω := fun n ↦ {ω | (fun t : ℝ≥0 ↦ B t ω) ∈
    clockRationalEvent a (((n : ℝ) + 1)⁻¹)}
  have hNull : ∀ n, NullMeasurableSet (Sseq n) P := by
    intro n
    have hmeasY : MeasurableSet {ω | (fun t : ℝ≥0 ↦ Y t ω) ∈
        clockRationalEvent a (((n : ℝ) + 1)⁻¹)} :=
      hYpath (measurableSet_clockRationalEvent _ _)
    have heq : {ω | (fun t : ℝ≥0 ↦ Y t ω) ∈ clockRationalEvent a (((n : ℝ) + 1)⁻¹)} =ᵐ[P]
        Sseq n := by
      filter_upwards [hYB] with ω hω
      have hp : (fun t : ℝ≥0 ↦ Y t ω) = fun t : ℝ≥0 ↦ B t ω := funext hω
      simp only [Set.mem_ofPred_eq, Sseq]
      rw [hp]
    exact hmeasY.nullMeasurableSet.congr heq
  have hAnti : Antitone Sseq := by
    intro m n hmn
    have hδpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hδpos' : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hδlt : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      exact inv_anti₀ (by linarith) hmn'
    intro ω hω
    obtain ⟨q, q', hq0, hq2, hq'0, hq'2, hqq', hinc⟩ := hω
    exact ⟨q, q', hq0, hq2, hq'0, hq'2, lt_of_lt_of_le hqq' hδlt, hinc⟩
  have hInter : P (⋂ n, Sseq n) = 0 := by
    have hsub : ⋂ n, Sseq n ⊆ {ω | ¬ Continuous fun t : ℝ≥0 ↦ B t ω} := by
      intro ω hω
      by_contra hnot
      have hcont : Continuous fun t : ℝ≥0 ↦ B t ω := by simpa using hnot
      have hunif : UniformContinuousOn (fun t : ℝ≥0 ↦ B t ω) (Set.Icc 0 2) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨η, hηpos, hη⟩ := hunif (a / 2) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt ((η : ℝ)⁻¹)
      have hn' : ((n : ℝ) + 1)⁻¹ < η := by
        have h1' : (1 : ℝ) < (n : ℝ) * η := (inv_lt_iff_one_lt_mul₀ hηpos).mp hn
        rw [inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith
      have hmem : ω ∈ Sseq n := Set.mem_iInter.mp hω n
      obtain ⟨q, q', hq0, hq2, hq'0, hq'2, hqq', hinc⟩ := hmem
      have hqmem : ratTime q ∈ Set.Icc (0 : ℝ≥0) 2 := by
        refine ⟨bot_le, ?_⟩
        rw [← NNReal.coe_le_coe, ratTime_coe hq0]
        simpa using (Rat.cast_le (K := ℝ)).mpr hq2
      have hq'mem : ratTime q' ∈ Set.Icc (0 : ℝ≥0) 2 := by
        refine ⟨bot_le, ?_⟩
        rw [← NNReal.coe_le_coe, ratTime_coe hq'0]
        simpa using (Rat.cast_le (K := ℝ)).mpr hq'2
      have hdist : dist (ratTime q) (ratTime q') < η := by
        change dist ((ratTime q : ℝ)) ((ratTime q' : ℝ)) < η
        rw [Real.dist_eq, ratTime_coe hq0, ratTime_coe hq'0]
        exact lt_of_lt_of_le hqq' (le_of_lt hn')
      have hsmall := hη (ratTime q) hqmem (ratTime q') hq'mem hdist
      rw [Real.dist_eq] at hsmall
      have hsmall' : |B (ratTime q) ω - B (ratTime q') ω| < a := by linarith
      exact not_lt_of_ge (le_of_lt hsmall') hinc
    have hzero : P {ω | ¬ Continuous fun t : ℝ≥0 ↦ B t ω} = 0 := by
      rw [ae_iff.mp hB.cont]
    exact le_antisymm (le_trans (measure_mono hsub) (le_of_eq hzero)) bot_le
  have htend := tendsto_measure_iInter_atTop (μ := P) (s := Sseq) hNull hAnti
    ⟨0, measure_ne_top _ _⟩
  have hzero : P (⋂ n, Sseq n) = 0 := hInter
  have : Tendsto (fun n : ℕ ↦ P (Sseq n)) atTop (𝓝 (P (⋂ n, Sseq n))) := htend
  rwa [hzero] at this

/-! ### The discrete maximal deviation of the clock -/

/-- The maximum of `a k` over `k ≤ n`. -/
private noncomputable def clockMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one a

/-- The bound `1 + max_{k ≤ ⌊t⌋+1} |a k|` on the clock deviation up to time `t`. -/
private noncomputable def clockDeviation (a : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  1 + clockMax a (Nat.floor (t : ℝ) + 1)

private lemma le_clockMax_of_le {a : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n) : a j ≤ clockMax a n := by
  refine Finset.le_sup' a ?_
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)

private lemma measurable_clockDeviation {Ω : Type*} {m : MeasurableSpace Ω}
    {θ' : ℕ → Ω → ℝ≥0} (hθ'm : ∀ n, Measurable (θ' n)) (t : ℝ≥0) :
    Measurable fun (ω : Ω) ↦ clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t := by
  have hsup : Measurable fun (ω : Ω) ↦
      clockMax (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) (Nat.floor (t : ℝ) + 1) := by
    unfold clockMax
    exact Finset.measurable_range_sup''
      (f := fun (k : ℕ) (ω : Ω) ↦ |(θ' k ω : ℝ) - (k : ℝ)|) (n := Nat.floor (t : ℝ) + 1)
      (fun k _ ↦ continuous_abs.measurable.comp ((hθ'm k).coe_nnreal_real.sub_const (k : ℝ)))
  have hsum : Measurable fun (ω : Ω) ↦
      1 + clockMax (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) (Nat.floor (t : ℝ) + 1) :=
    measurable_const.add hsup
  simpa only [clockDeviation] using hsum

/-- For a nondecreasing clock and `s ≤ t`, the change of the clock up to time `s` is bounded by
the discrete maximum up to `⌊t⌋ + 1`, plus `1`. -/
private lemma abs_clock_sub_le_clockDeviation {θ : ℝ≥0 → ℝ≥0} (hmono : Monotone θ)
    {θ' : ℕ → ℝ} (hθ' : ∀ k : ℕ, θ' k = (θ (k : ℝ≥0) : ℝ))
    {t s : ℝ≥0} (hst : s ≤ t) :
    |(θ s : ℝ) - (s : ℝ)| ≤ clockDeviation (fun k : ℕ ↦ |θ' k - (k : ℝ)|) t := by
  let k : ℕ := Nat.floor (s : ℝ)
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hk_le_s : (k : ℝ) ≤ (s : ℝ) := Nat.floor_le hs_nonneg
  have hs_lt_k1 : (s : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
  have hfloor_mono : k ≤ Nat.floor (t : ℝ) := Nat.floor_mono (by exact_mod_cast hst)
  have hk_nn_le_s : (k : ℝ≥0) ≤ s := by
    rw [← NNReal.coe_le_coe]
    exact hk_le_s
  have hs_le_k1_nn : s ≤ ((k + 1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  have hmono1 : θ (k : ℝ≥0) ≤ θ s := hmono hk_nn_le_s
  have hmono2 : θ s ≤ θ ((k + 1 : ℕ) : ℝ≥0) := hmono hs_le_k1_nn
  have hupper : (θ s : ℝ) - (s : ℝ) ≤ clockDeviation (fun j : ℕ ↦ |θ' j - (j : ℝ)|) t := by
    have h1 : (θ s : ℝ) ≤ (θ ((k + 1 : ℕ) : ℝ≥0) : ℝ) := by exact_mod_cast hmono2
    have hk1le : k + 1 ≤ Nat.floor (t : ℝ) + 1 := by omega
    have hlemax : |θ' (k + 1) - ((k + 1 : ℕ) : ℝ)| ≤
        clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) :=
      le_clockMax_of_le (a := fun j : ℕ ↦ |θ' j - (j : ℝ)|) hk1le
    have hθ'eq : θ' (k + 1) = (θ ((k + 1 : ℕ) : ℝ≥0) : ℝ) := hθ' (k + 1)
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have h3 : (θ ((k + 1 : ℕ) : ℝ≥0) : ℝ) - (k : ℝ) ≤
        clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) + 1 := by
      have hθ_le : (θ ((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ) + 1) ≤
          clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) := by
        rw [← hθ'eq, ← hcast]
        exact (le_abs_self _).trans hlemax
      linarith
    unfold clockDeviation
    linarith
  have hlower : -(clockDeviation (fun j : ℕ ↦ |θ' j - (j : ℝ)|) t) ≤
      (θ s : ℝ) - (s : ℝ) := by
    have h1 : (θ (k : ℝ≥0) : ℝ) ≤ (θ s : ℝ) := by exact_mod_cast hmono1
    have hk_le : k ≤ Nat.floor (t : ℝ) + 1 := by omega
    have hlemax : |θ' k - (k : ℝ)| ≤
        clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) :=
      le_clockMax_of_le (a := fun j : ℕ ↦ |θ' j - (j : ℝ)|) hk_le
    have hθ'eq : θ' k = (θ (k : ℝ≥0) : ℝ) := hθ' k
    have h3 : (s : ℝ) - (θ s : ℝ) ≤
        clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) + 1 := by
      have hθ_le : (k : ℝ) - (θ (k : ℝ≥0) : ℝ) ≤
          clockMax (fun j : ℕ ↦ |θ' j - (j : ℝ)|) (Nat.floor (t : ℝ) + 1) := by
        rw [← hθ'eq]
        have := neg_le_abs (θ' k - (k : ℝ))
        linarith
      linarith
    unfold clockDeviation
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- If `a k / k → 0`, then `1 + max_{k ≤ ⌊t⌋+1} |a k|` is eventually less than `δ t`. -/
private lemma eventually_clockDeviation_lt {a : ℕ → ℝ}
    (ha : Tendsto (fun k : ℕ ↦ |a k| / (k : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in atTop, clockDeviation a t < δ * (t : ℝ) := by
  have hsmall := Metric.tendsto_nhds.mp ha (δ / 4) (by linarith)
  rw [eventually_atTop] at hsmall
  obtain ⟨K0, hK0⟩ := hsmall
  let K : ℕ := max K0 1
  have hKge : 1 ≤ K := le_max_right _ _
  have hK : ∀ k ≥ K, |a k| / (k : ℝ) < δ / 4 := by
    intro k hk
    have hk0 : K0 ≤ k := le_trans (le_max_left _ _) hk
    have hdist := hK0 k hk0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg k))] at hdist
  have hka : ∀ k ≥ K, |a k| ≤ (δ / 4) * (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (show 0 < k by omega)
    have h := (div_lt_iff₀ hkpos).mp (hK k hk)
    linarith
  let C : ℝ := ∑ k ∈ Finset.range K, |a k|
  have hCnonneg : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ abs_nonneg (a i))
  have hleC : ∀ k < K, |a k| ≤ C := by
    intro k hk
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (a i)) (Finset.mem_range.mpr hk)
  have hcoetop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hbound1 : ∀ᶠ t : ℝ≥0 in atTop, (1 : ℝ) ≤ (t : ℝ) :=
    hcoetop.eventually (eventually_ge_atTop 1)
  have hbound2 : ∀ᶠ t : ℝ≥0 in atTop, 4 * C / δ ≤ (t : ℝ) :=
    hcoetop.eventually (eventually_ge_atTop (4 * C / δ))
  have hbound3 : ∀ᶠ t : ℝ≥0 in atTop, 4 / δ ≤ (t : ℝ) :=
    hcoetop.eventually (eventually_ge_atTop (4 / δ))
  filter_upwards [hbound1, hbound2, hbound3] with t ht1 ht2 ht3
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have hmax : clockMax a (Nat.floor (t : ℝ) + 1) ≤ (δ / 2) * (t : ℝ) := by
    unfold clockMax
    refine Finset.sup'_le _ a ?_
    intro k hk
    have hk_le : k ≤ Nat.floor (t : ℝ) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkK : k < K
    · have h1 : |a k| ≤ C := hleC k hkK
      have h2 : C ≤ (δ / 4) * (t : ℝ) := by
        calc C = (δ / 4) * (4 * C / δ) := by field_simp [hδ.ne']
          _ ≤ (δ / 4) * (t : ℝ) := by gcongr
      nlinarith [le_abs_self (a k)]
    · have hkK' : K ≤ k := le_of_not_gt hkK
      have h1 : |a k| ≤ (δ / 4) * (k : ℝ) := hka k hkK'
      have hfloor_le : (Nat.floor (t : ℝ) : ℝ) ≤ (t : ℝ) := Nat.floor_le (le_of_lt htpos)
      have hk_le_t : (k : ℝ) ≤ (t : ℝ) + 1 := by
        have : (k : ℝ) ≤ (Nat.floor (t : ℝ) : ℝ) + 1 := by exact_mod_cast hk_le
        linarith
      have h2 : (δ / 4) * (k : ℝ) ≤ (δ / 4) * ((t : ℝ) + 1) := by gcongr
      have h3 : (δ / 4) * ((t : ℝ) + 1) ≤ (δ / 2) * (t : ℝ) := by nlinarith
      nlinarith [le_abs_self (a k)]
  have hone : (1 : ℝ) ≤ (δ / 4) * (t : ℝ) := by
    have h1 : (1 : ℝ) = (δ / 4) * (4 / δ) := by field_simp [hδ.ne']
    rw [h1]
    gcongr
  have hfinal : clockDeviation a t < δ * (t : ℝ) := by
    unfold clockDeviation
    nlinarith
  exact hfinal

/-- If the clock ratio tends to `1`, then the integer deviations `|θ_k - k| / k` tend to `0`. -/
private lemma tendsto_abs_sub_div_of_tendsto_ratio {θ : ℝ≥0 → Ω → ℝ≥0} {ω : Ω}
    (hrat : Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ |(θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)| / (k : ℝ)) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ≥0)) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcomp : Tendsto (fun k : ℕ ↦ (θ (k : ℝ≥0) ω : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    simpa [Function.comp_def, NNReal.coe_natCast] using hrat.comp hk
  have hfun : Tendsto (fun k : ℕ ↦ |(θ (k : ℝ≥0) ω : ℝ) / (k : ℝ) - 1|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ (θ (k : ℝ≥0) ω : ℝ) / (k : ℝ) - 1) atTop (𝓝 0) := by
      simpa using hcomp.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h := (Continuous.tendsto continuous_abs (0 : ℝ)).comp hsub
    simpa [Function.comp_def] using h
  refine hfun.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hkpos
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hkne : (k : ℝ) ≠ 0 := hkposR.ne'
  have h1 : |(θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)| / (k : ℝ) =
      |(θ (k : ℝ≥0) ω : ℝ) / (k : ℝ) - 1| := by
    have hkabs : |(k : ℝ)| = (k : ℝ) := abs_of_pos hkposR
    have hdiv : ((θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)) / (k : ℝ) =
        (θ (k : ℝ≥0) ω : ℝ) / (k : ℝ) - 1 := by field_simp [hkne]
    calc |(θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)| / (k : ℝ)
        = |(θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)| / |(k : ℝ)| := by rw [hkabs]
      _ = |((θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)) / (k : ℝ)| := by rw [abs_div]
      _ = |(θ (k : ℝ≥0) ω : ℝ) / (k : ℝ) - 1| := by rw [hdiv]
  exact h1.symm

/-- If the measurable clock deviation is eventually less than `δ t` almost surely, then
the probability of `{δ t ≤ D t}` tends to `0`. -/
private lemma tendsto_measure_clockDeviation_ge_zero [IsProbabilityMeasure P]
    {θ' : ℕ → Ω → ℝ≥0} (hθ'm : ∀ n, Measurable (θ' n)) {δ : ℝ}
    (hdev_ae : ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop,
      clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t < δ * (t : ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦
      P {ω | δ * (t : ℝ) ≤ clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t})
      atTop (𝓝 0) := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦
    clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t
  have hDm : ∀ t, Measurable (D t) := fun t ↦ measurable_clockDeviation hθ'm t
  let Bset : ℝ≥0 → Set Ω := fun t ↦ {ω | δ * (t : ℝ) ≤ D t ω}
  have hBm : ∀ t, MeasurableSet (Bset t) := fun t ↦
    measurableSet_le measurable_const (hDm t)
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, ω ∈ Bset t ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hdev_ae] with ω hω
    filter_upwards [hω] with t ht
    simp only [Bset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le_of_gt ht
  have htend := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (L := (atTop : Filter ℝ≥0)) (A := (∅ : Set Ω)) (As := Bset) MeasurableSet.empty hBm hlim
  simpa [Bset, D] using htend

/-- **Key deterministic lemma for the change of clock**: if the clock is within `δ t` of `t` up to
time `t` (with `δ ≤ 1`) and `B (θ s) - B s` is large relative to `√t`, then the rescaled path
`u ↦ t^{-1/2} B_{t u}` has a large increment between two rational times in `[0, 2]`. -/
private lemma exists_clockRational_of_clockDeviation {B : ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ≥0}
    {θ' : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hcont : Continuous fun u : ℝ≥0 ↦ B u ω)
    (hθ' : ∀ k : ℕ, θ' k ω = θ (k : ℝ≥0) ω)
    (hmono : Monotone fun t : ℝ≥0 ↦ θ t ω)
    {t : ℝ≥0} (ht : 0 < t)
    {δ : ℝ} (_hδpos : 0 < δ) (hδle1 : δ ≤ 1)
    (hDlt : clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t < δ * (t : ℝ))
    {a e : ℝ} (ha : 0 < a) (hae : a < e)
    (hbad : ENNReal.ofReal e ≤
      runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω / ENNReal.ofReal √(t : ℝ)) :
    (fun u : ℝ≥0 ↦ (√(t : ℝ))⁻¹ * B (t * u) ω) ∈ clockRationalEvent a δ := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hsqrtpos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr htpos
  have hepos : 0 < e := lt_trans ha hae
  have hden_ne0 : ENNReal.ofReal √(t : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrtpos).ne'
  have hden_ne_top : ENNReal.ofReal √(t : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hbad' : ENNReal.ofReal e * ENNReal.ofReal √(t : ℝ) ≤
      runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω :=
    (ENNReal.le_div_iff_mul_le (Or.inl hden_ne0) (Or.inl hden_ne_top)).mp hbad
  have hmul_lt : ENNReal.ofReal (a * √(t : ℝ)) <
      ENNReal.ofReal e * ENNReal.ofReal √(t : ℝ) := by
    have h1 : a * √(t : ℝ) < e * √(t : ℝ) := mul_lt_mul_of_pos_right hae hsqrtpos
    have h2 : ENNReal.ofReal (e * √(t : ℝ)) =
        ENNReal.ofReal e * ENNReal.ofReal √(t : ℝ) :=
      ENNReal.ofReal_mul (le_of_lt hepos)
    rw [← h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < e * √(t : ℝ))).mpr h1
  have hlt : ENNReal.ofReal (a * √(t : ℝ)) <
      runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω := hmul_lt.trans_le hbad'
  have hex : ∃ s : ℝ≥0, s ≤ t ∧
      ENNReal.ofReal (a * √(t : ℝ)) < ‖B (θ s ω) ω - B s ω‖ₑ := by
    by_contra h
    have hle : ∀ s : ℝ≥0, s ≤ t →
        ‖B (θ s ω) ω - B s ω‖ₑ ≤ ENNReal.ofReal (a * √(t : ℝ)) := by
      intro s hs
      by_contra hlt2
      exact h ⟨s, hs, lt_of_not_ge hlt2⟩
    have hsup_le : runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω ≤
        ENNReal.ofReal (a * √(t : ℝ)) := by
      unfold runningSup
      exact iSup₂_le hle
    exact (not_lt_of_ge hsup_le) hlt
  obtain ⟨s, hst, hbig⟩ := hex
  have hbig_enorm : ENNReal.ofReal (a * √(t : ℝ)) <
      ENNReal.ofReal |B (θ s ω) ω - B s ω| := by
    simpa [Real.enorm_eq_ofReal_abs] using hbig
  have hABpos : 0 < a * √(t : ℝ) := mul_pos ha hsqrtpos
  have hbigR : a * √(t : ℝ) < |B (θ s ω) ω - B s ω| := by
    have hpos : 0 < |B (θ s ω) ω - B s ω| := by
      apply ENNReal.ofReal_pos.mp
      exact lt_trans (ENNReal.ofReal_pos.mpr hABpos) hbig_enorm
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hbig_enorm
  have habs : |(θ s ω : ℝ) - (s : ℝ)| ≤
      clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t := by
    refine abs_clock_sub_le_clockDeviation (θ := fun u : ℝ≥0 ↦ θ u ω) hmono (fun k ↦ ?_) hst
    exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hθ' k)
  have habs_lt : |(θ s ω : ℝ) - (s : ℝ)| < δ * (t : ℝ) := lt_of_le_of_lt habs hDlt
  let u : ℝ≥0 := s / t
  let v : ℝ≥0 := θ s ω / t
  have hu_coe : (u : ℝ) = (s : ℝ) / (t : ℝ) := by
    simp only [u, NNReal.coe_div]
  have hv_coe : (v : ℝ) = (θ s ω : ℝ) / (t : ℝ) := by
    simp only [v, NNReal.coe_div]
  have hu_le : u ≤ 2 := by
    rw [← NNReal.coe_le_coe, hu_coe]
    push_cast
    rw [div_le_iff₀ htpos]
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    linarith
  have hv_le : v ≤ 2 := by
    rw [← NNReal.coe_le_coe, hv_coe]
    push_cast
    rw [div_le_iff₀ htpos]
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hθs_le : (θ s ω : ℝ) ≤ (s : ℝ) + δ * (t : ℝ) := by
      have := (abs_le.mp (le_of_lt habs_lt)).2
      linarith
    have hδt : δ * (t : ℝ) ≤ (t : ℝ) := by nlinarith [hδle1, htpos]
    linarith
  have huv : |(u : ℝ) - (v : ℝ)| < δ := by
    rw [hu_coe, hv_coe, div_sub_div_same, abs_div]
    have hθs_lt : |(θ s ω : ℝ) - (s : ℝ)| < δ * (t : ℝ) := habs_lt
    have hθs_swap : |(s : ℝ) - (θ s ω : ℝ)| < δ * (t : ℝ) := by
      rwa [abs_sub_comm]
    rw [abs_of_pos htpos, div_lt_iff₀ htpos]
    exact hθs_swap
  have htu : t * u = s := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hu_coe]
    field_simp [htpos.ne']
  have htv : t * v = θ s ω := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hv_coe]
    field_simp [htpos.ne']
  have hw : Continuous fun r : ℝ≥0 ↦ (√(t : ℝ))⁻¹ * B (t * r) ω := by
    have h1 : Continuous fun r : ℝ≥0 ↦ t * r := continuous_const.mul continuous_id
    exact continuous_const.mul (hcont.comp h1)
  have haw : a < |(√(t : ℝ))⁻¹ * B (t * u) ω - (√(t : ℝ))⁻¹ * B (t * v) ω| := by
    rw [htu, htv]
    have hdiff : (√(t : ℝ))⁻¹ * B s ω - (√(t : ℝ))⁻¹ * B (θ s ω) ω =
        (√(t : ℝ))⁻¹ * (B s ω - B (θ s ω) ω) := by ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hsqrtpos)]
    have hbig_swap : a * √(t : ℝ) < |B s ω - B (θ s ω) ω| := by
      rwa [abs_sub_comm (B s ω) (B (θ s ω) ω)]
    rw [inv_mul_eq_div, lt_div_iff₀ hsqrtpos]
    linarith
  have hmem := exists_rat_pair_of_continuous hw hu_le hv_le huv haw
  simpa [clockRationalEvent] using hmem

/-- [kallenberg2021], Lemma 22.7 (change of clock, convergence in probability): if `θ` is
nondecreasing and `θ t / t → 1`, then `t^{-1/2} sup_{s ≤ t} |B_{θ_s} - B_s| → 0` in probability. -/
theorem tendstoInMeasure_runningSup_clock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ≥0}
    (hB : IsBrownianReal B P) (hθm : ∀ t, AEMeasurable (θ t) P)
    (hθmono : ∀ᵐ ω ∂P, Monotone fun t ↦ θ t ω)
    (hθrat : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    TendstoInMeasure P
      (fun t ω ↦ runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω / ENNReal.ofReal √t)
      atTop (fun _ ↦ 0) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let f : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω / ENNReal.ofReal √t
  have hset_edist : ∀ (ε' : ℝ≥0∞) (t : ℝ≥0),
      {ω | ε' ≤ edist (f t ω) 0} = {ω | ε' ≤ f t ω} := by
    intro ε' t
    ext ω
    simp only [Set.mem_ofPred_eq, ENNReal.edist_zero_right]
  refine tendstoInMeasure_of_ne_top ?_
  intro ε hε hεtop
  have he_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hε_eq : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal hεtop
  let e : ℝ := ε.toReal
  let a : ℝ := e / 2
  have ha : 0 < a := by positivity
  have hae : a < e := by dsimp only [a]; linarith
  let θ' : ℕ → Ω → ℝ≥0 := fun n ↦ (hθm (n : ℝ≥0)).mk (θ (n : ℝ≥0))
  have hθ'm : ∀ n, Measurable (θ' n) := fun n ↦ (hθm (n : ℝ≥0)).measurable_mk
  have hθ'ae : ∀ᵐ ω ∂P, ∀ n, θ' n ω = θ (n : ℝ≥0) ω :=
    ae_all_iff.2 fun n ↦ (hθm (n : ℝ≥0)).ae_eq_mk.symm
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦
    clockDeviation (fun k : ℕ ↦ |(θ' k ω : ℝ) - (k : ℝ)|) t
  have hD_ae_δ : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop,
      D t ω < ((n : ℝ) + 1)⁻¹ * (t : ℝ) := by
    intro n
    have hδpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    filter_upwards [hθ'ae, hθrat] with ω hθ'ω hθratω
    have hrat_int := tendsto_abs_sub_div_of_tendsto_ratio (θ := θ) (ω := ω) hθratω
    have hfun : (fun k : ℕ ↦ |(fun j : ℕ ↦ |(θ' j ω : ℝ) - (j : ℝ)|) k| / (k : ℝ)) =
        (fun k : ℕ ↦ |(θ (k : ℝ≥0) ω : ℝ) - (k : ℝ)| / (k : ℝ)) := by
      funext k
      simp only [abs_abs, hθ'ω k]
    have hrat' : Tendsto (fun k : ℕ ↦
        |(fun j : ℕ ↦ |(θ' j ω : ℝ) - (j : ℝ)|) k| / (k : ℝ)) atTop (𝓝 0) := by
      rw [hfun]
      exact hrat_int
    simpa [D, abs_abs] using eventually_clockDeviation_lt hrat' hδpos
  have hD_ae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ t : ℝ≥0 in atTop,
      D t ω < ((n : ℝ) + 1)⁻¹ * (t : ℝ) := ae_all_iff.2 hD_ae_δ
  have hpath : Tendsto (fun n : ℕ ↦
      P {ω | (fun u : ℝ≥0 ↦ B u ω) ∈ clockRationalEvent a (((n : ℝ) + 1)⁻¹)})
      atTop (𝓝 0) :=
    tendsto_measure_clockRationalEvent_zero hB ha
  have hgoal : Tendsto (fun t : ℝ≥0 ↦ P {ω | ε ≤ f t ω}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    by_cases hηtop : η = ∞
    · filter_upwards [] with t
      simp [hηtop]
    · have hηr_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
      have hhalf_pos : (0 : ℝ) < η.toReal / 2 := by positivity
      have hη_eq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
      obtain ⟨n, hn⟩ : ∃ n : ℕ, P {ω | (fun u : ℝ≥0 ↦ B u ω) ∈
          clockRationalEvent a (((n : ℝ) + 1)⁻¹)} ≤ ENNReal.ofReal (η.toReal / 2) := by
        have hev := ENNReal.tendsto_nhds_zero.mp hpath (ENNReal.ofReal (η.toReal / 2))
          (ENNReal.ofReal_pos.mpr hhalf_pos)
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        exact ⟨N, hN N le_rfl⟩
      let δ : ℝ := ((n : ℝ) + 1)⁻¹
      have hδpos : 0 < δ := by positivity
      have hδle1 : δ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
        exact inv_le_one_of_one_le₀ h1
      let Bgeom : ℝ≥0 → Set Ω := fun t ↦ {ω | δ * (t : ℝ) ≤ D t ω}
      have hD_ge : Tendsto (fun t : ℝ≥0 ↦ P (Bgeom t)) atTop (𝓝 0) := by
        have h := tendsto_measure_clockDeviation_ge_zero (P := P) hθ'm
          (ae_all_iff.1 hD_ae_all n)
        simpa [Bgeom, D, δ] using h
      have hB_ev := ENNReal.tendsto_nhds_zero.mp hD_ge (ENNReal.ofReal (η.toReal / 2))
        (ENNReal.ofReal_pos.mpr hhalf_pos)
      have htpos_ev : ∀ᶠ t : ℝ≥0 in atTop, (0 : ℝ≥0) < t := eventually_gt_atTop 0
      filter_upwards [hB_ev, htpos_ev] with t htB htpos
      have htne : t ≠ 0 := htpos.ne'
      let Spath : Set Ω := {ω | (fun u : ℝ≥0 ↦ B u ω) ∈ clockRationalEvent a δ}
      have hn' : P Spath ≤ ENNReal.ofReal (η.toReal / 2) := by
        simpa [Spath, δ] using hn
      let Sscaled : Set Ω := {ω | (fun u : ℝ≥0 ↦ (√(t : ℝ))⁻¹ * B (t * u) ω) ∈
        clockRationalEvent a δ}
      have hscaled_eq : P Sscaled = P Spath := by
        exact measure_scaled_path_mem_eq hB htne (measurableSet_clockRationalEvent a δ)
      have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ε ≤ f t ω} → ω ∈ Bgeom t ∪ Sscaled := by
        filter_upwards [hB.cont, hθmono, hθ'ae] with ω hcont hmono hθ'ω hmem
        by_cases hDle : δ * (t : ℝ) ≤ D t ω
        · exact Or.inl hDle
        · right
          have hDlt : D t ω < δ * (t : ℝ) := lt_of_not_ge hDle
          have hbad : ENNReal.ofReal e ≤
              runningSup (fun s ω ↦ B (θ s ω) ω - B s ω) t ω / ENNReal.ofReal √(t : ℝ) := by
            rw [show ENNReal.ofReal e = ε from hε_eq]
            simpa [f] using hmem
          exact exists_clockRational_of_clockDeviation (B := B) (θ := θ) (θ' := θ') (ω := ω)
            hcont hθ'ω hmono htpos hδpos hδle1 hDlt ha hae hbad
      have hPle : P {ω | ε ≤ f t ω} ≤ P (Bgeom t) + P Spath := by
        calc P {ω | ε ≤ f t ω} ≤ P (Bgeom t ∪ Sscaled) := measure_mono_ae hsub
          _ ≤ P (Bgeom t) + P Sscaled := measure_union_le _ _
          _ = P (Bgeom t) + P Spath := by rw [hscaled_eq]
      calc P {ω | ε ≤ f t ω}
          ≤ P (Bgeom t) + P Spath := hPle
        _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
            add_le_add htB hn'
        _ = ENNReal.ofReal η.toReal := by
            rw [← ENNReal.ofReal_add (le_of_lt hhalf_pos) (le_of_lt hhalf_pos)]
            congr 1
            ring
        _ = η := hη_eq
  have hfun_eq : (fun t : ℝ≥0 ↦ P {ω | ε ≤ edist (f t ω) 0}) =
      fun t : ℝ≥0 ↦ P {ω | ε ≤ f t ω} := by
    funext t
    rw [hset_edist ε t]
  change Tendsto (fun t : ℝ≥0 ↦ P {ω | ε ≤ edist (f t ω) 0}) atTop (𝓝 0)
  rwa [hfun_eq]

/-- A bound on the upper limit of the anchored oscillations gives an eventual bound on all
increments in `[t, r t]`. -/
private lemma eventually_abs_sub_le_of_limsup_le {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {r : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hlim : limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop ≤
      ENNReal.ofReal (ε / 2)) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ∈ Set.Icc t (r * t) →
      |B u ω - B t ω| ≤ ε * lilNorm (t : ℝ) := by
  have hlt : limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop <
      ENNReal.ofReal ε := by
    refine lt_of_le_of_lt hlim ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hε]
    linarith
  have hev := eventually_lt_of_limsup_lt hlt
  have hlog : Tendsto (fun t : ℝ≥0 ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hevlog : ∀ᶠ t : ℝ≥0 in atTop, 1 < Real.log (t : ℝ) :=
    hlog.eventually (eventually_gt_atTop 1)
  filter_upwards [hev, hevlog] with t hbig hlogt
  intro u hu
  have htgt : (1 : ℝ) < (t : ℝ) :=
    (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ (t : ℝ))).mp (lt_trans zero_lt_one hlogt)
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have hlilpos : 0 < lilNorm (t : ℝ) := lilNorm_pos htpos hlogt
  have hle : ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ)) ≤
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ)) :=
    le_iSup₂_of_le u hu le_rfl
  have hlt_term : ENNReal.ofReal (|B u ω - B t ω| / lilNorm (t : ℝ)) < ENNReal.ofReal ε := by
    have heq : ENNReal.ofReal (|B u ω - B t ω| / lilNorm (t : ℝ)) =
        ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_div_of_pos hlilpos]
    rw [heq]
    exact lt_of_le_of_lt hle hbig
  have hreal_lt : |B u ω - B t ω| / lilNorm (t : ℝ) < ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt_term
  have := (div_lt_iff₀ hlilpos).mp hreal_lt
  exact le_of_lt this

/-- [kallenberg2021], Lemma 22.7 (change of clock, almost sure convergence): if `θ` is
nondecreasing and `θ t / t → 1`, then `(B_{θ_t} - B_t) / √(2 t log log t) → 0` almost surely. -/
theorem ae_tendsto_clock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {θ : ℝ≥0 → Ω → ℝ≥0}
    (hB : IsBrownianReal B P)
    (hθmono : ∀ᵐ ω ∂P, Monotone fun t ↦ θ t ω)
    (hθrat : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      (B (θ t ω) ω - B t ω) / √(2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) atTop (𝓝 0) := by
  have h22 := ae_tendsto_limsup_iSup_enorm_sub_div_of_isBrownianReal hB
  have h22' : ∀ᵐ ω ∂P, Tendsto (fun r : ℝ≥0 ↦ limsup (fun t : ℝ≥0 ↦
      ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ / ENNReal.ofReal (lilNorm (t : ℝ))) atTop)
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [lilNorm] using h22
  filter_upwards [h22', hθmono, hθrat] with ω h22ω hmono hratω
  change Tendsto (fun t : ℝ≥0 ↦ (B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hεhalf : (0 : ℝ) < ε / 2 := by positivity
  have hεquarter : (0 : ℝ) < ε / 4 := by positivity
  have hL_ev : ∀ᶠ r : ℝ≥0 in 𝓝[>] (1 : ℝ≥0),
      limsup (fun t : ℝ≥0 ↦ ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ /
        ENNReal.ofReal (lilNorm (t : ℝ))) atTop ≤ ENNReal.ofReal (ε / 4) :=
    ENNReal.tendsto_nhds_zero.mp h22ω (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr hεquarter)
  have hmemI : Set.Ioi (1 : ℝ≥0) ∈ 𝓝[>] (1 : ℝ≥0) := self_mem_nhdsWithin
  obtain ⟨r, hr1, hrL⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmemI hL_ev)
  have hrL' : limsup (fun t : ℝ≥0 ↦ ⨆ u ∈ Set.Icc t (r * t), ‖B u ω - B t ω‖ₑ /
      ENNReal.ofReal (lilNorm (t : ℝ))) atTop ≤ ENNReal.ofReal (ε / 2 / 2) := by
    simpa [show ε / 2 / 2 = ε / 4 by ring] using hrL
  have hBbound := eventually_abs_sub_le_of_limsup_le (B := B) (ω := ω) (r := r) hεhalf hrL'
  rw [eventually_atTop] at hBbound
  obtain ⟨T1, hT1⟩ := hBbound
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrpos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  let ηr : ℝ := min (1 - (r : ℝ)⁻¹) ((r : ℝ) - 1)
  have hηrpos : 0 < ηr := by
    have h1 : 0 < 1 - (r : ℝ)⁻¹ := by
      have := inv_lt_one_of_one_lt₀ hrR
      linarith
    have h2 : 0 < (r : ℝ) - 1 := by linarith
    exact lt_min h1 h2
  have hcl : ∀ᶠ t : ℝ≥0 in atTop, |(θ t ω : ℝ) / (t : ℝ) - 1| < ηr := by
    have h := Metric.tendsto_nhds.mp hratω ηr hηrpos
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  let B0 : ℝ := max (max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1)) 1
  have hB0_ev : ∀ᶠ t : ℝ≥0 in atTop, B0 ≤ (t : ℝ) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (eventually_ge_atTop B0)
  filter_upwards [hcl, hB0_ev] with t hclt htB0
  have htexp1_le : (r : ℝ) * Real.exp 1 ≤ (t : ℝ) := by
    have h1 : (r : ℝ) * Real.exp 1 ≤ max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) :=
      le_max_right _ _
    have h2 : max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) ≤ B0 := le_max_left _ _
    linarith
  have htexp1_lt : Real.exp 1 < (t : ℝ) := by
    have h1 : Real.exp 1 < (r : ℝ) * Real.exp 1 := by
      nlinarith [Real.exp_pos 1, hrR]
    linarith
  have htpos : (0 : ℝ) < (t : ℝ) := lt_trans (Real.exp_pos 1) htexp1_lt
  have hlog_gt1 : 1 < Real.log (t : ℝ) := by
    have h := (Real.log_lt_log_iff (Real.exp_pos 1) htpos).mpr htexp1_lt
    simpa using h
  have hlilpos : 0 < lilNorm (t : ℝ) := lilNorm_pos htpos hlog_gt1
  have hT1_le_t_real : (T1 : ℝ) ≤ (t : ℝ) := by
    have h1 : (r : ℝ) * (T1 : ℝ) ≤ max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) :=
      le_max_left _ _
    have h2 : max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) ≤ B0 := le_max_left _ _
    have h3 : (0 : ℝ) ≤ (T1 : ℝ) := by positivity
    have h4 : (T1 : ℝ) ≤ (r : ℝ) * (T1 : ℝ) := by nlinarith [hrR, h3]
    linarith
  have hT1_le_t : (T1 : ℝ≥0) ≤ t := by exact_mod_cast hT1_le_t_real
  have hθ_ge_div : (t : ℝ) / (r : ℝ) ≤ (θ t ω : ℝ) := by
    have hneg := (abs_lt.mp hclt).1
    have hηle : ηr ≤ 1 - (r : ℝ)⁻¹ := min_le_left _ _
    have h1 : (r : ℝ)⁻¹ < (θ t ω : ℝ) / (t : ℝ) := by linarith
    have h2 : (r : ℝ)⁻¹ * (t : ℝ) < (θ t ω : ℝ) := (lt_div_iff₀ htpos).mp h1
    have h3 : (r : ℝ)⁻¹ * (t : ℝ) = (t : ℝ) / (r : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
    linarith
  have hθ_le_real : (θ t ω : ℝ) ≤ (r : ℝ) * (t : ℝ) := by
    have hpos := (abs_lt.mp hclt).2
    have hηle : ηr ≤ (r : ℝ) - 1 := min_le_right _ _
    have h1 : (θ t ω : ℝ) / (t : ℝ) < (r : ℝ) := by linarith
    have h2 : (θ t ω : ℝ) < (r : ℝ) * (t : ℝ) := (div_lt_iff₀ htpos).mp h1
    exact le_of_lt h2
  have hθ_ge_exp1 : Real.exp 1 ≤ (θ t ω : ℝ) := by
    have h1 : Real.exp 1 ≤ (t : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]
      linarith
    exact le_trans h1 hθ_ge_div
  have hθ_pos : (0 : ℝ) < (θ t ω : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hθ_ge_exp1
  have hlog_θ : 1 ≤ Real.log (θ t ω : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hθ_ge_exp1
    simpa using h
  have hθ_le_divT1 : (T1 : ℝ) ≤ (t : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos]
    have h1 : (r : ℝ) * (T1 : ℝ) ≤ max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) :=
      le_max_left _ _
    have h2 : max ((r : ℝ) * (T1 : ℝ)) ((r : ℝ) * Real.exp 1) ≤ B0 := le_max_left _ _
    linarith
  have hθ_T1_real : (T1 : ℝ) ≤ (θ t ω : ℝ) := le_trans hθ_le_divT1 hθ_ge_div
  have hθ_T1 : (T1 : ℝ≥0) ≤ θ t ω := by exact_mod_cast hθ_T1_real
  have hbound_clock : |B (θ t ω) ω - B t ω| ≤ ε / 2 * lilNorm (t : ℝ) := by
    by_cases hcase : t ≤ θ t ω
    · have hθ_le_rt : θ t ω ≤ r * t := by
        rw [← NNReal.coe_le_coe]
        push_cast
        exact hθ_le_real
      exact hT1 t hT1_le_t (θ t ω) ⟨hcase, hθ_le_rt⟩
    · have hθ_lt_t : θ t ω < t := lt_of_not_ge hcase
      have hθ_le_t_nn : θ t ω ≤ t := le_of_lt hθ_lt_t
      have ht_le_rθ : t ≤ r * θ t ω := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have h1 : (t : ℝ) ≤ (θ t ω : ℝ) * (r : ℝ) := (div_le_iff₀ hrpos).mp hθ_ge_div
        linarith
      have hb := hT1 (θ t ω) hθ_T1 t ⟨hθ_le_t_nn, ht_le_rθ⟩
      have hlil_mono : lilNorm (θ t ω : ℝ) ≤ lilNorm (t : ℝ) :=
        lilNorm_mono hθ_pos hlog_θ (by exact_mod_cast hθ_le_t_nn)
      calc |B (θ t ω) ω - B t ω| = |B t ω - B (θ t ω) ω| := abs_sub_comm _ _
        _ ≤ ε / 2 * lilNorm (θ t ω : ℝ) := hb
        _ ≤ ε / 2 * lilNorm (t : ℝ) := by gcongr
  have hdist : dist ((B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)) 0 < ε := by
    rw [Real.dist_eq, sub_zero]
    have hquot : |(B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)| ≤ ε / 2 := by
      rw [abs_div, abs_of_pos hlilpos, div_le_iff₀ hlilpos]
      exact hbound_clock
    linarith
  exact hdist

end Kallenberg.Internal.FunctionalConvergence

