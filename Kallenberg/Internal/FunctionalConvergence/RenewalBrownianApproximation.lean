/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Moments.Variance
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks
public import Kallenberg.Internal.FunctionalConvergence.BrownianClockOscillation
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkBrownianApproximation
public import Kallenberg.Internal.FunctionalConvergence.IteratedLogarithm
public import Kallenberg.Internal.FunctionalConvergence.RenewalCounting

/-! # Auxiliary results: approximation of a renewal process by a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.RenewalApproximation`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Deterministic counting functions -/

/-- The pathwise bound: the error of the counting function is controlled by the error of the walk at
the times `M t` and `M t - 1`, and by the increments of the path `b` between these times and `t`. -/
private lemma abs_count_sub_le {x S : ℕ → ℝ} {M : ℝ≥0 → ℕ} {b : ℝ≥0 → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ t) (hx0 : 0 ≤ x 0) (hS : ∀ n : ℕ, σ * S n = n - (x n - x 0)) (t : ℝ≥0) :
    |(M t : ℝ) - t - σ * b t| ≤ (x 0 + 1) + 3 * σ * (|S (M t) - b (M t : ℝ≥0)| +
      |S (M t - 1) - b ((M t - 1 : ℕ) : ℝ≥0)| + |b (M t : ℝ≥0) - b t| + |b ((M t - 1 : ℕ) : ℝ≥0) - b t|) := by
  have hlt : (t : ℝ) < x (M t) := not_le.1 fun h ↦ lt_irrefl _ ((hM _ _).2 h)
  have h1 := hS (M t)
  have h2 := hS (M t - 1)
  have key (a : ℝ) : 0 ≤ σ * |a| ∧ σ * a ≤ σ * |a| ∧ -(σ * a) ≤ σ * |a| := by
    refine ⟨mul_nonneg hσ (abs_nonneg a), mul_le_mul_of_nonneg_left (le_abs_self a) hσ, ?_⟩
    have := mul_le_mul_of_nonneg_left (neg_abs_le a) hσ
    linarith
  obtain ⟨a0, a1, a2⟩ := key (S (M t) - b (M t : ℝ≥0))
  obtain ⟨b0, b1, b2⟩ := key (S (M t - 1) - b ((M t - 1 : ℕ) : ℝ≥0))
  obtain ⟨c0, c1, c2⟩ := key (b (M t : ℝ≥0) - b t)
  obtain ⟨d0, d1, d2⟩ := key (b ((M t - 1 : ℕ) : ℝ≥0) - b t)
  have hup : x (M t) - t ≤ x 0 + 1 - σ * (S (M t) - S (M t - 1)) := by
    rcases Nat.eq_zero_or_pos (M t) with h0 | h0
    · have ht := t.coe_nonneg
      rw [h0, Nat.zero_sub, sub_self, mul_zero]
      linarith
    · have hle := (hM (M t - 1) t).1 (by omega)
      rw [Nat.cast_sub h0, Nat.cast_one] at h2
      linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### The normalization of the law of the iterated logarithm -/

private lemma sqrt_lil_le {s t : ℝ} (hs : 0 < s) (hs1 : 1 ≤ Real.log s) (ht : 0 < t) (ht2 : 2 ≤ Real.log t) (hst : s ≤ 2 * t) :
    √(2 * s * Real.log (Real.log s)) ≤ 2 * √(2 * t * Real.log (Real.log t)) := by
  have h1 : Real.log s ≤ Real.log t ^ 2 := by
    have h := Real.log_le_log hs hst
    rw [Real.log_mul two_ne_zero ht.ne'] at h
    nlinarith [Real.log_two_lt_d9]
  have h2 : Real.log (Real.log s) ≤ 2 * Real.log (Real.log t) := by
    have h := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h3 : 0 ≤ Real.log (Real.log s) := Real.log_nonneg hs1
  have h4 : 2 * s * Real.log (Real.log s) ≤ 2 ^ 2 * (2 * t * Real.log (Real.log t)) :=
    calc 2 * s * Real.log (Real.log s) ≤ 2 * (2 * t) * (2 * Real.log (Real.log t)) :=
          mul_le_mul (by linarith) h2 h3 (by linarith)
      _ = _ := by ring
  calc √(2 * s * Real.log (Real.log s)) ≤ √(2 ^ 2 * (2 * t * Real.log (Real.log t))) := Real.sqrt_le_sqrt h4
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

private lemma tendsto_log_coe_atTop : Tendsto (fun t : ℝ≥0 ↦ Real.log (t : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- An error that is negligible for the normalization stays negligible after a change of clock `θ`
with `θ t / t → 1`. -/
private lemma tendsto_comp_div_lil {e : ℝ≥0 → ℝ} {θ : ℝ≥0 → ℝ≥0}
    (he : Tendsto (fun t : ℝ≥0 ↦ e t / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0))
    (hθ : Tendsto (fun t : ℝ≥0 ↦ (θ t : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ≥0 ↦ e (θ t) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) := by
  have hθtop : Tendsto θ atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    refine (hθ.pos_mul_atTop one_pos (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 ht.ne')
  have h := (he.comp hθtop).norm.const_mul 2
  rw [norm_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hθ.eventually (gt_mem_nhds one_lt_two), eventually_gt_atTop 0, tendsto_log_coe_atTop.eventually_ge_atTop 2,
    hθtop.eventually (tendsto_log_coe_atTop.eventually_gt_atTop 1), hθtop.eventually_gt_atTop 0] with t h1 h2 h3 h4 h5
  have ht : (0 : ℝ) < t := NNReal.coe_pos.2 h2
  have hθ0 : (0 : ℝ) < θ t := NNReal.coe_pos.2 h5
  have hle := sqrt_lil_le hθ0 h4.le ht h3 ((div_lt_iff₀ ht).1 h1).le
  have hpos : 0 < √(2 * (θ t : ℝ) * Real.log (Real.log (θ t))) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos h4))
  have hpos' : 0 < √(2 * (t : ℝ) * Real.log (Real.log t)) := by linarith
  simp only [Function.comp_apply, norm_div, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hpos']
  rw [← mul_div_assoc, div_le_div_iff₀ hpos' hpos]
  nlinarith [mul_le_mul_of_nonneg_left hle (abs_nonneg (e (θ t)))]

/-! ### Convergence in probability along real times -/

private lemma tendstoInMeasure_zero_of_seq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ≥0∞}
    (h : ∀ u : ℕ → ℝ≥0, Tendsto u atTop atTop → TendstoInMeasure P (fun n ↦ Z (u n)) atTop fun _ ↦ 0) :
    TendstoInMeasure P Z atTop fun _ ↦ 0 :=
  fun ε hε ↦ tendsto_of_seq_tendsto fun u hu ↦ h u hu ε hε

private lemma tendstoInMeasure_zero_const_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ ∞)
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : TendstoInMeasure P Z atTop fun _ ↦ 0) :
    TendstoInMeasure P (fun n ω ↦ c * Z n ω) atTop fun _ ↦ 0 := by
  refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_mul (Z := fun _ _ ↦ c) (fun ε _ ↦ ⟨c + 1, by finiteness, fun _ ↦ ?_⟩) hZ
  have hempty : {ω : Ω | c + 1 ≤ c} = ∅ := by
    ext ω
    simpa using ENNReal.lt_add_right hc one_ne_zero
  rw [hempty, measure_empty]
  exact zero_le

/-! ### Almost sure facts on the renewal process -/

/-- Almost surely the first renewal time is nonnegative, the counting process is given by integers
`M t` with `n < M t` iff `X n ≤ t`, and `X n / n → 1`. -/
private lemma ae_renewal_facts {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) :
    ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ (∃ M : ℝ≥0 → ℕ, (∀ t, renewalCountingProcess X t ω = M t) ∧ ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ X n ω ≤ t) ∧
      Tendsto (fun n : ℕ ↦ X n ω / n) atTop (𝓝 1) := by
  have hP : IsProbabilityMeasure P := hX.isRandomWalk_sub.iIndepFun_step.isProbabilityMeasure
  obtain ⟨hX0law, ξ, hξi, hξlaw, -, hsum⟩ := Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum.1 hX
  have hprobμ : IsProbabilityMeasure μ := (hξlaw 0).isProbabilityMeasure_iff.1 hP
  have h0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    rw [ae_iff]
    have h := hX0law.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio
    simpa only [not_le] using h.trans hν
  have hint : Integrable (ξ 0) P := (hξlaw 0).integrable (.of_integral_ne_zero (by simp [hmean]))
  have hlaw := strong_law_ae_real ξ hint (fun i j hij ↦ hξi.indepFun hij) fun n ↦
    ⟨(hξlaw n).aemeasurable, (hξlaw 0).aemeasurable, (hξlaw n).map_eq.trans (hξlaw 0).map_eq.symm⟩
  rw [(hξlaw 0).integral_eq, hmean] at hlaw
  filter_upwards [h0, ae_lt_renewalCountingProcess_iff hX hμ (measure_singleton_zero_lt_one_of_integral_eq_one hmean), hsum, hlaw] with ω h1 h2 h3 h4
  refine ⟨h1, ?_, ?_⟩
  · choose M hM using fun t ↦ exists_nat_renewalCountingProcess_eq X t ω
    refine ⟨M, hM, fun n t ↦ ?_⟩
    rw [← h2 n t, hM t, Nat.cast_lt]
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (X 0 ω)).add h4
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    rw [h3 n, add_div]

/-- Step for [kallenberg2021], Theorem 22.13, the law of large numbers for the counting process: for
a renewal process based on a law on `[0, ∞)` with mean `1`, with any law on `[0, ∞)` for the first
renewal time, `N_t / t → 1` almost surely as `t → ∞`. -/
theorem ae_tendsto_renewalCountingProcess_div {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ renewalCountingProcess X t ω / (t : ℝ)) atTop (𝓝 1) := by
  filter_upwards [ae_renewal_facts hX hμ hν hmean] with ω hω
  obtain ⟨-, ⟨M, hM, hiff⟩, hlim⟩ := hω
  simpa only [hM] using tendsto_natCast_div_of_forall_lt_iff_le hiff hlim

/-- The counting process of a random walk is almost everywhere measurable at every time. -/
theorem aemeasurable_renewalCountingProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (t : ℝ≥0) : AEMeasurable (renewalCountingProcess X t) P := by
  have hP : IsProbabilityMeasure P := hX.isRandomWalk_sub.iIndepFun_step.isProbabilityMeasure
  exact ((Measure.measurable_coe measurableSet_Iic).comp_aemeasurable
    (Kallenberg.Internal.Renewal.aemeasurable_occupationMeasure fun n ↦
      Kallenberg.Internal.Renewal.aemeasurable_of_isRandomWalkFrom hX n)).ennreal_toReal

/-! ### The approximation -/

/-- A process bounded by a fixed variable, by a process read at two clocks equivalent to `t` and by
two other processes is `o(√t)` in probability, uniformly on `[0, t]`, if the three processes are. -/
private lemma tendstoInMeasure_runningSup_of_abs_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {D E C C' : ℝ≥0 → Ω → ℝ} {θ θ' : ℝ≥0 → Ω → ℝ≥0} {a : Ω → ℝ} {k : ℝ} (hk : 0 ≤ k) (ha : AEMeasurable a P)
    (hθm : ∀ t, AEMeasurable (θ t) P) (hθrat : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1))
    (hb : ∀ᵐ ω ∂P, 0 ≤ a ω ∧ (Monotone fun t ↦ θ t ω) ∧ (∀ t, θ' t ω ≤ θ t ω) ∧
      ∀ s, |D s ω| ≤ a ω + k * (|E (θ s ω) ω| + |E (θ' s ω) ω| + |C s ω| + |C' s ω|))
    (hE : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ runningSup E t ω / ENNReal.ofReal √t) atTop fun _ ↦ 0)
    (hC : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ runningSup C t ω / ENNReal.ofReal √t) atTop fun _ ↦ 0)
    (hC' : TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ runningSup C' t ω / ENNReal.ofReal √t) atTop fun _ ↦ 0) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ runningSup D t ω / ENNReal.ofReal √t) atTop fun _ ↦ 0 := by
  refine tendstoInMeasure_zero_of_seq fun u hu ↦ ?_
  have hu' : Tendsto (fun n ↦ (u n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hu
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    if (θ (u n) ω : ℝ) ≤ 2 * u n then ENNReal.ofReal (a ω) / ENNReal.ofReal √(u n) else ∞
  have hZm (n : ℕ) : AEMeasurable (Z n) P := by
    have hg : Measurable fun p : ℝ≥0 × ℝ ↦
        if (p.1 : ℝ) ≤ 2 * u n then ENNReal.ofReal p.2 / ENNReal.ofReal √(u n) else ∞ :=
      Measurable.ite (measurableSet_le measurable_fst.coe_nnreal_real measurable_const)
        (measurable_snd.ennreal_ofReal.div_const _) measurable_const
    exact hg.comp_aemeasurable ((hθm (u n)).prodMk ha)
  have hZ : TendstoInMeasure P Z atTop fun _ ↦ 0 := by
    refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_ae hZm ?_
    filter_upwards [hθrat] with ω hω
    have hq : Tendsto (fun n ↦ ENNReal.ofReal √(u n)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp hu')
    have h := ENNReal.Tendsto.const_div (a := ENNReal.ofReal (a ω)) hq (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.div_top] at h
    refine h.congr' ?_
    filter_upwards [(hω.comp hu).eventually (gt_mem_nhds one_lt_two), hu.eventually_gt_atTop 0] with n h1 h2
    have h3 : (θ (u n) ω : ℝ) ≤ 2 * u n := ((div_lt_iff₀ (NNReal.coe_pos.2 h2)).1 h1).le
    simp only [Z, ite_eq_left h3]
  have h2u : Tendsto (fun n ↦ 2 * u n) atTop atTop := hu.const_mul_atTop two_pos
  have hE2 := tendstoInMeasure_zero_const_mul (c := 2) ENNReal.ofNat_ne_top (hE.comp h2u)
  have hsum := Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add hZ
    (tendstoInMeasure_zero_const_mul (c := ENNReal.ofReal k) ENNReal.ofReal_ne_top
      (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add
        (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add
          (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add hE2 hE2) (hC.comp hu)) (hC'.comp hu)))
  refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ ?_) hsum
  filter_upwards [hb] with ω hω
  obtain ⟨ha0, hmono, hθ', hD⟩ := hω
  by_cases hle : (θ (u n) ω : ℝ) ≤ 2 * u n
  swap
  · simp only [Z, ite_eq_right hle, top_add, le_top]
  have hle' : θ (u n) ω ≤ 2 * u n := by exact_mod_cast hle
  have hsup {F : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t) : ENNReal.ofReal |F s ω| ≤ runningSup F t ω := by
    rw [← Real.enorm_eq_ofReal_abs]
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ ‖F s ω‖ₑ) s hst
  have h1 : runningSup D (u n) ω ≤ ENNReal.ofReal (a ω) + ENNReal.ofReal k *
      (runningSup E (2 * u n) ω + runningSup E (2 * u n) ω + runningSup C (u n) ω + runningSup C' (u n) ω) := by
    refine iSup₂_le fun s hs ↦ ?_
    have hθs : θ s ω ≤ 2 * u n := (hmono hs).trans hle'
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (hD s)).trans ?_
    rw [ENNReal.ofReal_add ha0 (by positivity), ENNReal.ofReal_mul hk, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact hsup hθs
    · exact hsup ((hθ' s).trans hθs)
    · exact hsup hs
    · exact hsup hs
  have h2 : runningSup E (2 * u n) ω / ENNReal.ofReal √(u n) ≤
      2 * (runningSup E (2 * u n) ω / ENNReal.ofReal √((2 * u n : ℝ≥0) : ℝ)) := by
    have hq : ENNReal.ofReal √((2 * u n : ℝ≥0) : ℝ) ≤ 2 * ENNReal.ofReal √(u n) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      rw [mul_pow, Real.sq_sqrt (u n).coe_nonneg, NNReal.coe_mul, NNReal.coe_ofNat]
      linarith [(u n).coe_nonneg]
    calc runningSup E (2 * u n) ω / ENNReal.ofReal √(u n)
        = 2 * runningSup E (2 * u n) ω / (2 * ENNReal.ofReal √(u n)) :=
          (ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * runningSup E (2 * u n) ω / ENNReal.ofReal √((2 * u n : ℝ≥0) : ℝ) := ENNReal.div_le_div_left hq _
      _ = _ := mul_div_assoc _ _ _
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [ENNReal.add_div, mul_div_assoc, ENNReal.add_div, ENNReal.add_div, ENNReal.add_div]
  simp only [Z, ite_eq_left hle, Function.comp_apply]
  gcongr

/-- [kallenberg2021], Theorem 22.13: let `N` be a renewal process based on a law `μ` on `[0, ∞)`
with mean `1` and variance `σ² ∈ (0, ∞)`. The law `ν` of the first renewal time, on `[0, ∞)`, is
arbitrary, and waiting times `0` are allowed. On an extension of the probability space there is one
Brownian motion `B` such that (i) `t^{-1/2} sup_{s ≤ t} |N_s - s - σ B_s| → 0` in probability, and
(ii) `(N_t - t - σ B_t) / √(2 t log log t) → 0` almost surely, as `t → ∞`. -/
theorem exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_renewalCountingProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hmean : ∫ x, x ∂μ = 1) {σ : ℝ} (hσ : 0 < σ) (hvar : Var[fun x ↦ x; μ] = σ ^ 2) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsBrownianReal B P' ∧
        TendstoInMeasure P' (fun (t : ℝ≥0) ω ↦
          runningSup (fun s ω ↦ renewalCountingProcess X s (π ω) - s - σ * B s ω) t ω / ENNReal.ofReal √t) atTop (fun _ ↦ 0) ∧
          ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 ↦
            (renewalCountingProcess X t (π ω) - t - σ * B t ω) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hX.isRandomWalk_sub.iIndepFun_step.isProbabilityMeasure
  obtain ⟨-, η, hηi, hηlaw, -, hsum⟩ := Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum.1 hX
  have hprobμ : IsProbabilityMeasure μ := (hηlaw 0).isProbabilityMeasure_iff.1 hP
  -- the normalized steps
  let g : ℝ → ℝ := fun x ↦ (1 - x) / σ
  have hg : Measurable g := (measurable_const.sub measurable_id).div_const σ
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ g (η k ω)
  have hξi : iIndepFun ξ P := hηi.comp (fun _ ↦ g) fun _ ↦ hg
  have hξd (n : ℕ) : IdentDistrib (ξ n) (ξ 0) P P :=
    (⟨(hηlaw n).aemeasurable, (hηlaw 0).aemeasurable, (hηlaw n).map_eq.trans (hηlaw 0).map_eq.symm⟩ :
      IdentDistrib (η n) (η 0) P P).comp hg
  have hidint : Integrable (fun x : ℝ ↦ x) μ := .of_integral_ne_zero (by simp [hmean])
  have hξmean : ∫ ω, ξ 0 ω ∂P = 0 := by
    refine ((hηlaw 0).integral_comp hg.aestronglyMeasurable).trans ?_
    simp only [g]
    rw [integral_div, integral_sub (integrable_const _) hidint, hmean]
    simp
  have hξvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1 := by
    refine ((hηlaw 0).integral_comp (f := fun x ↦ g x ^ 2) (hg.pow_const 2).aestronglyMeasurable).trans ?_
    have h (x : ℝ) : g x ^ 2 = (x - 1) ^ 2 / σ ^ 2 := by
      simp only [g, div_pow]
      ring
    rw [variance_eq_integral aemeasurable_id', hmean] at hvar
    simp only [h]
    rw [integral_div, hvar, div_self (pow_ne_zero 2 hσ.ne')]
  obtain ⟨Ω', m', P', π, B, hP', hπ, hsurj, hB, hE1, hE2⟩ :=
    exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range hξi hξd hξmean hξvar
  refine ⟨Ω', m', P', π, B, hP', hπ, hsurj, hB, ?_⟩
  -- the two clocks `N t` and `N t - 1`
  let θ : ℝ≥0 → Ω' → ℝ≥0 := fun t ω ↦ (renewalCountingProcess X t (π ω)).toNNReal
  let θ' : ℝ≥0 → Ω' → ℝ≥0 := fun t ω ↦ θ t ω - 1
  let E : ℝ≥0 → Ω' → ℝ := fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k (π ω) - B s ω
  have hθm (t : ℝ≥0) : AEMeasurable (θ t) P' :=
    ((aemeasurable_renewalCountingProcess hX t).comp_quasiMeasurePreserving hπ.quasiMeasurePreserving).real_toNNReal
  have hθ'm (t : ℝ≥0) : AEMeasurable (θ' t) P' := (hθm t).sub_const 1
  have hgood : ∀ᵐ ω ∂P', 0 ≤ X 0 (π ω) ∧ (Monotone fun t ↦ θ t ω) ∧
      Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ≥0 ↦ (θ' t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) ∧
      ∀ t : ℝ≥0, |renewalCountingProcess X t (π ω) - t - σ * B t ω| ≤ (X 0 (π ω) + 1) + 3 * σ *
        (|E (θ t ω) ω| + |E (θ' t ω) ω| + |B (θ t ω) ω - B t ω| + |B (θ' t ω) ω - B t ω|) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae (ae_renewal_facts hX hμ hν hmean), hπ.quasiMeasurePreserving.ae hsum]
      with ω hω hsumω
    obtain ⟨h0, ⟨M, hM, hiff⟩, hlim⟩ := hω
    have hθM (t : ℝ≥0) : θ t ω = (M t : ℝ≥0) := by simp only [θ, hM, Real.toNNReal_natCast]
    have hθM' (t : ℝ≥0) : θ' t ω = ((M t - 1 : ℕ) : ℝ≥0) := by simp only [θ', hθM, Nat.cast_tsub, Nat.cast_one]
    have hrat := tendsto_natCast_div_of_forall_lt_iff_le hiff hlim
    refine ⟨h0, fun s t hst ↦ ?_, ?_, ?_, fun t ↦ ?_⟩
    · simp only [hθM]
      refine Nat.cast_le.2 (le_of_forall_lt fun n hn ↦ ?_)
      exact (hiff n t).2 (((hiff n s).1 hn).trans (NNReal.coe_le_coe.2 hst))
    · simpa only [hθM, NNReal.coe_natCast] using hrat
    · simpa only [hθM', NNReal.coe_natCast] using tendsto_natCast_sub_one_div hrat
    · have hS (n : ℕ) : σ * ∑ k ∈ Finset.range n, ξ k (π ω) = n - (X n (π ω) - X 0 (π ω)) := by
        have hk (k : ℕ) : σ * ξ k (π ω) = 1 - η k (π ω) := mul_div_cancel₀ _ hσ.ne'
        rw [hsumω n, add_sub_cancel_left, Finset.mul_sum]
        simp only [hk, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h := abs_count_sub_le (b := fun s ↦ B s ω) hσ.le hiff h0 hS t
      simpa only [E, hM, hθM, hθM', Nat.floor_natCast] using h
  have hθmono : ∀ᵐ ω ∂P', Monotone fun t ↦ θ t ω := hgood.mono fun ω h ↦ h.2.1
  have hθ'mono : ∀ᵐ ω ∂P', Monotone fun t ↦ θ' t ω := hθmono.mono fun ω h s t hst ↦ tsub_le_tsub_right (h hst) 1
  have hθrat := hgood.mono fun ω h ↦ h.2.2.1
  have hθ'rat := hgood.mono fun ω h ↦ h.2.2.2.1
  constructor
  · refine tendstoInMeasure_runningSup_of_abs_le (E := E) (C := fun s ω ↦ B (θ s ω) ω - B s ω) (C' := fun s ω ↦ B (θ' s ω) ω - B s ω)
      (θ := θ) (θ' := θ') (a := fun ω ↦ X 0 (π ω) + 1) (k := 3 * σ) (by positivity) ?_ hθm hθrat ?_ hE1
      (tendstoInMeasure_runningSup_clock hB hθm hθmono hθrat) (tendstoInMeasure_runningSup_clock hB hθ'm hθ'mono hθ'rat)
    · exact (hX.hasLaw_zero.aemeasurable.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving).add_const 1
    · filter_upwards [hgood] with ω h
      exact ⟨by linarith [h.1], h.2.1, fun t ↦ tsub_le_self, h.2.2.2.2⟩
  · filter_upwards [hgood, hE2, ae_tendsto_clock hB hθmono hθrat, ae_tendsto_clock hB hθ'mono hθ'rat] with ω h he h3 h4
    obtain ⟨-, -, hr, hr', hle⟩ := h
    have h1 := tendsto_comp_div_lil (e := fun s ↦ E s ω) he hr
    have h2 := tendsto_comp_div_lil (e := fun s ↦ E s ω) he hr'
    have h0 : Tendsto (fun t : ℝ≥0 ↦ (X 0 (π ω) + 1) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) :=
      tendsto_lilNorm_coe_atTop.const_div_atTop _
    have hlim := h0.add ((((h1.norm.add h2.norm).add h3.norm).add h4.norm).const_mul (3 * σ))
    simp only [norm_zero, add_zero, mul_zero] at hlim
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_div_of_nonneg_right (hle t) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    ring

end Kallenberg.Internal.FunctionalConvergence
