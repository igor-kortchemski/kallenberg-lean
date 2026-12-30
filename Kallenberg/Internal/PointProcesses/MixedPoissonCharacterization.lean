/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.MixedProcessRestrictions
public import Kallenberg.Internal.PointProcesses.MixedProcessUniqueness
public import Kallenberg.Internal.PointProcesses.MixedPoissonBase

/-! # Auxiliary results ([kallenberg2021], 15.4)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.CoxAndThinning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-- The Laplace functional of `ξ` for functions supported by `B`, weighted by a function of the
number of points in `B`. -/
private lemma integral_expNeg_mul_of_restrict {ξ : Ω → Measure S} {μ : Measure S} {B : Set S}
    (hB : MeasurableSet B) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ∞) {κ : Ω → ℕ} (hξ : Measurable ξ)
    (h : IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict B) (ProbabilityTheory.cond μ B) κ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) (hsupp : Function.support f ⊆ B) (φ : ℕ → ℝ) (hφ : ∀ k, |φ k| ≤ 1) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) * φ (κ ω) ∂P =
      ∫ ω, (1 - (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal / (μ B).toReal) ^ κ ω * φ (κ ω) ∂P := by
  have h1 : ∀ ν : Measure S, ∫⁻ s in B, f s ∂ν = ∫⁻ s, f s ∂ν := fun ν ↦ by
    rw [← lintegral_indicator hB, Set.indicator_eq_self.2 hsupp]
  have h2 : ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ =
      ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ := by
    rw [← lintegral_indicator hB, Set.indicator_eq_self.2]
    intro s hs
    refine hsupp fun h0 ↦ hs ?_
    simp [h0, expNeg_zero]
  have hc := condExp_expNeg_of_isMixedBinomialProcess h hf
  simp_rw [integral_expNeg_cond hB0 hBt hf, h1, h2] at hc
  have hφm : Measurable fun ω ↦ φ (κ ω) := (measurable_of_countable φ).comp h.measurable_mixing
  have hVi := (measurable_integrable_ae_nonneg_expNeg_comp (P := P) (measurable_lintegral_comp hξ hf)).2.1
  exact integral_mul_of_condExp_eq h.measurable_mixing.comap_le hVi
    (hVi.mul_bdd (c := 1) hφm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ hφ _))
    ((measurable_of_countable φ).comp (comap_measurable κ)).stronglyMeasurable hc

/-- An event of probability at least `E e^{-t N}` for all `t > 0`, where `N < ∞`, is almost sure. -/
private lemma ae_mem_of_integral_expNeg_le {N : Ω → ℝ≥0∞} (hN : Measurable N)
    (hfin : ∀ᵐ ω ∂P, N ω < ∞) {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ t : ℝ, 0 < t → ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * N ω) ∂P ≤ P.real E) : ∀ᵐ ω ∂P, ω ∈ E := by
  have ht : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j : ℕ ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal (1 / ((j : ℝ) + 1)) * N ω) ∂P) atTop
      (𝓝 (∫ _, (1 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (measurable_expNeg_comp (hN.const_mul _)).aestronglyMeasurable) (integrable_const _)
      (fun j ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    · filter_upwards [hfin] with ω hω
      have h1 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1)) * N ω) atTop (𝓝 0) := by
        have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht) (Or.inr hω.ne) (b := N ω)
        simpa using h2
      have h3 := (continuous_expNeg.tendsto 0).comp h1
      rwa [expNeg_zero] at h3
  have h1 : (1 : ℝ) ≤ P.real E := by
    simpa using le_of_tendsto' hlim fun j ↦ h _ (by positivity)
  have h2 : P E = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← ENNReal.ofReal_one, ← ofReal_measureReal (s := E)]
    exact ENNReal.ofReal_le_ofReal h1
  exact (prob_compl_eq_zero_iff hE).2 h2

/-- If `E (W n W k) = E (W k)²` for `n ≤ k`, then a subsequence of the bounded sequence `W`
converges almost surely. -/
private lemma exists_subseq_ae_tendsto {W : ℕ → Ω → ℝ} (hW : ∀ n, Measurable (W n)) (hW1 : ∀ n ω, |W n ω| ≤ 1)
    (h : ∀ n k, n ≤ k → ∫ ω, W n ω * W k ω ∂P = ∫ ω, W k ω * W k ω ∂P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Ω → ℝ, Measurable Z ∧
      ∀ᵐ ω ∂P, Tendsto (fun j ↦ W (φ j) ω) atTop (𝓝 (Z ω)) := by
  let a : ℕ → ℝ := fun n ↦ ∫ ω, W n ω * W n ω ∂P
  have hprod : ∀ n k, Integrable (fun ω ↦ W n ω * W k ω) P := fun n k ↦
    integrable_of_abs_le 1 ((hW n).mul (hW k)) fun ω ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hW1 n ω) (hW1 k ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdiff : ∀ n k, n ≤ k → ∫ ω, (W n ω - W k ω) ^ 2 ∂P = a n - a k := by
    intro n k hnk
    have h1 : ∀ ω, (W n ω - W k ω) ^ 2 = W n ω * W n ω - 2 * (W n ω * W k ω) + W k ω * W k ω := fun ω ↦ by ring
    simp_rw [h1]
    have h2 : Integrable (fun ω ↦ W n ω * W n ω - 2 * (W n ω * W k ω)) P :=
      (hprod n n).sub ((hprod n k).const_mul 2)
    rw [integral_add h2 (hprod k k),
      integral_sub (hprod n n) ((hprod n k).const_mul 2), integral_const_mul, h n k hnk]
    simp only [a]
    ring
  have hanti : Antitone a := fun n k hnk ↦ by
    have h1 := hdiff n k hnk
    have h2 : 0 ≤ ∫ ω, (W n ω - W k ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    linarith
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ integral_nonneg fun ω ↦ mul_self_nonneg _
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ha0 n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hinf : ∀ n, ⨅ i, a i ≤ a n := fun n ↦ ciInf_le hbdd n
  obtain ⟨φ, hφ, hφa⟩ := extraction_forall_of_eventually (P := fun N k ↦ a k < (⨅ i, a i) + (1 / 4 : ℝ) ^ N)
    fun N ↦ hlim.eventually_lt_const (lt_add_of_pos_right _ (by positivity))
  refine ⟨φ, hφ, ?_⟩
  have hsq : ∀ N n k, N ≤ n → N ≤ k → ∫ ω, (W (φ n) ω - W (φ k) ω) ^ 2 ∂P < (1 / 4 : ℝ) ^ N := by
    have h1 : ∀ N n k, N ≤ n → n ≤ k → ∫ ω, (W (φ n) ω - W (φ k) ω) ^ 2 ∂P < (1 / 4 : ℝ) ^ N := by
      intro N n k hNn hnk
      rw [hdiff _ _ (hφ.monotone hnk)]
      have := hanti (hφ.monotone hNn)
      linarith [hφa N, hinf (φ k)]
    intro N n k hn hk
    rcases le_total n k with hnk | hkn
    · exact h1 N n k hn hnk
    · have h2 := h1 N k n hk hkn
      have h3 : ∀ ω, (W (φ n) ω - W (φ k) ω) ^ 2 = (W (φ k) ω - W (φ n) ω) ^ 2 := fun ω ↦ by ring
      simpa only [h3] using h2
  have hcau : ∀ N n k, N ≤ n → N ≤ k → eLpNorm (W (φ n) - W (φ k)) 2 P < (2⁻¹ : ℝ≥0∞) ^ N := by
    intro N n k hn hk
    have hm : Measurable (W (φ n) - W (φ k)) := (hW _).sub (hW _)
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero hm.aestronglyMeasurable
    have h2 : ∫⁻ ω, ‖(W (φ n) - W (φ k)) ω‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂P =
        ENNReal.ofReal (∫ ω, (W (φ n) ω - W (φ k) ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun ω ↦ sq_nonneg _)]
      · refine lintegral_congr fun ω ↦ ?_
        rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
        norm_num
      · refine integrable_of_abs_le 4 (hm.pow_const 2) fun ω ↦ ?_
        have h3 := abs_le.1 (hW1 (φ n) ω)
        have h4 := abs_le.1 (hW1 (φ k) ω)
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith
    rw [h2] at h1
    have h5 : eLpNorm (W (φ n) - W (φ k)) 2 P ^ (2 : ℝ) < ((2⁻¹ : ℝ≥0∞) ^ N) ^ (2 : ℝ) := by
      have h6 : ((2⁻¹ : ℝ≥0∞) ^ N) ^ (2 : ℝ) = ENNReal.ofReal ((1 / 4 : ℝ) ^ N) := by
        have h7 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [h7, ← ENNReal.ofReal_pow (by norm_num), ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h6]
      calc eLpNorm (W (φ n) - W (φ k)) 2 P ^ (2 : ℝ) = _ := h1
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hsq N n k hn hk)
    exact (ENNReal.rpow_lt_rpow_iff two_pos).1 h5
  have hB : ∑' N, (2⁻¹ : ℝ≥0∞) ^ N ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    simp
  exact measurable_limit_of_tendsto_metrizable_ae (fun n ↦ (hW (φ n)).aemeasurable)
    (Lp.ae_tendsto_of_cauchy_eLpNorm (fun n ↦ (hW (φ n)).aestronglyMeasurable) (by norm_num) hB hcau)

private lemma norm_mul_expNeg_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma abs_expNeg_le_one (x : ℝ≥0∞) : |ENNReal.expNeg x| ≤ 1 := by
  rw [abs_of_nonneg (expNeg_nonneg _)]
  exact expNeg_le_one _

private lemma abs_pow_le_one_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : |x ^ n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg h0 n)]
  exact pow_le_one₀ h0 h1

/-- The integral of `1 - e^{-t 1_B}`. -/
private lemma lintegral_one_sub_expNeg_indicator (μ : Measure S) {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0∞) :
    ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (B.indicator (fun _ ↦ t) s)) ∂μ =
      ENNReal.ofReal (1 - ENNReal.expNeg t) * μ B := by
  rw [← lintegral_indicator_const_mul hB]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ B <;> simp [hs, expNeg_zero]

/-- The integral of `1 - e^{-f}` is at most the mass of a set containing the support of `f`. -/
private lemma lintegral_one_sub_expNeg_le (μ : Measure S) {B : Set S} (hB : MeasurableSet B) {f : S → ℝ≥0∞}
    (hsupp : Function.support f ⊆ B) : ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ ≤ μ B := by
  rw [← lintegral_indicator_one hB]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s ∈ B
  · simp only [hs, Set.indicator_of_mem, Pi.one_apply]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [expNeg_nonneg (f s)])
  · have : f s = 0 := by
      by_contra h0
      exact hs (hsupp h0)
    simp [this, expNeg_zero]

/-- Let the restrictions of a point process to sets `K n`, which exhaust the bounded sets, be mixed
binomial with the bases `μ (· | K n)`. If `μ` is finite, then the process is mixed binomial with
base `μ / μ S`. -/
theorem exists_isMixedBinomialProcess_of_base [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) {K : ℕ → Set S} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n)
    {μ : Measure S} (hμ0 : μ (K 0) = 1) (hμt : μ Set.univ ≠ ∞) {κ : ℕ → Ω → ℕ}
    (hκ : ∀ n, IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) (ProbabilityTheory.cond μ (K n)) (κ n) P) :
    ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ (ProbabilityTheory.cond μ Set.univ) κ P := by
  have hUn : ⋃ n, K n = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := hKc {x} Bornology.isBounded_singleton
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  have hge : ∀ n, 1 ≤ μ (K n) := fun n ↦ hμ0 ▸ measure_mono (hK (Nat.zero_le n))
  have hKt : ∀ n, μ (K n) ≠ ∞ := fun n ↦ measure_ne_top_of_subset (Set.subset_univ _) hμt
  have hK0 : ∀ n, μ (K n) ≠ 0 := fun n ↦ (zero_lt_one.trans_le (hge n)).ne'
  have hu0 : μ Set.univ ≠ 0 := (zero_lt_one.trans_le ((hge 0).trans (measure_mono (Set.subset_univ _)))).ne'
  have hρ1 : ∀ n, 1 ≤ (μ (K n)).toReal := fun n ↦ by
    simpa using ENNReal.toReal_mono (hKt n) (hge n)
  have hρle : ∀ n, (μ (K n)).toReal ≤ (μ Set.univ).toReal := fun n ↦
    ENNReal.toReal_mono hμt (measure_mono (Set.subset_univ _))
  have hρpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hu0 hμt
  have hρlim : Tendsto (fun n ↦ (μ (K n)).toReal) atTop (𝓝 (μ Set.univ).toReal) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hK
    rw [hUn] at h1
    exact (ENNReal.tendsto_toReal hμt).comp h1
  have hκN : ∀ᵐ ω ∂P, ∀ n, ξ ω (K n) = κ n ω := ae_all_iff.2 fun n ↦ by
    filter_upwards [(ae_apply_univ_of_isMixedBinomialProcess (hκ n)).1] with ω hω
    simpa using hω
  have hNlim : ∀ ω, Tendsto (fun n ↦ ξ ω (K n)) atTop (𝓝 (ξ ω Set.univ)) := fun ω ↦ by
    have h1 := tendsto_measure_iUnion_atTop (μ := ξ ω) hK
    rwa [hUn] at h1
  have hUm : Measurable fun ω ↦ ξ ω Set.univ := (Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable
  have hN0m : Measurable fun ω ↦ ξ ω (K 0) := (Measure.measurable_coe (hKm 0)).comp hξ.measurable
  -- the total mass is finite
  have hfin : ∀ᵐ ω ∂P, ω ∈ {ω | ξ ω Set.univ < ∞} := by
    refine ae_mem_of_integral_expNeg_le hN0m
      (hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ hω.measure_lt_top_of_isBounded (hKb 0))
      (measurableSet_lt hUm measurable_const) fun t ht ↦ ?_
    set y : ℝ := 1 - Real.exp (-t) with hy
    have hexp : Real.exp (-t) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    have hy0 : 0 < y := by linarith
    have hy1 : y < 1 := by linarith [Real.exp_pos (-t)]
    set q : ℝ := 1 - y / (μ Set.univ).toReal with hq
    have hρu1 : 1 ≤ (μ Set.univ).toReal := (hρ1 0).trans (hρle 0)
    have hq1 : q < 1 := by have := div_pos hy0 hρpos; linarith
    have hq0 : 0 < q := by have := (div_le_self hy0.le hρu1); linarith
    set c : ℝ≥0∞ := ENNReal.negLog q with hc
    have hcq : ENNReal.expNeg c = q := negLog_expNeg_and_expNeg_negLog.2 q ⟨hq0.le, hq1.le⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, expNeg_zero] at hcq
      linarith
    have hct : c ≠ ∞ := fun h0 ↦ by
      rw [h0, ENNReal.expNeg_top] at hcq
      linarith
    have hstep : ∀ n, ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * ξ ω (K 0)) ∂P ≤
        ∫ ω, ENNReal.expNeg (c * ξ ω (K n)) ∂P := by
      intro n
      have h1 := integral_expNeg_mul_of_restrict (hKm n) (hK0 n) (hKt n) hξ.measurable (hκ n)
        (f := (K 0).indicator fun _ ↦ ENNReal.ofReal t) (measurable_const.indicator (hKm 0))
        (Set.support_indicator_subset.trans (hK (Nat.zero_le n))) (fun _ ↦ 1) (by simp)
      simp only [lintegral_indicator_const_mul (hKm 0), lintegral_one_sub_expNeg_indicator μ (hKm 0), hμ0, mul_one,
        ENNReal.expNeg_ofReal ht.le] at h1
      rw [ENNReal.toReal_ofReal hy0.le] at h1
      rw [h1]
      have hle : 1 - y / (μ (K n)).toReal ≤ q :=
        sub_le_sub_left (div_le_div_of_nonneg_left hy0.le (by linarith [hρ1 n]) (hρle n)) 1
      have hnn : 0 ≤ 1 - y / (μ (K n)).toReal := by
        have := div_le_self hy0.le (hρ1 n)
        linarith
      refine integral_mono_ae
        (integrable_of_abs_le 1 ((measurable_of_countable fun k : ℕ ↦ (1 - y / (μ (K n)).toReal) ^ k).comp
          (hκ n).measurable_mixing) fun ω ↦ abs_pow_le_one_of_nonneg hnn (hle.trans hq1.le) _)
        (measurable_integrable_ae_nonneg_expNeg_comp (((Measure.measurable_coe (hKm n)).comp hξ.measurable).const_mul c)).2.1 ?_
      filter_upwards [hκN] with ω hω
      simp only [hω n]
      rw [mul_comm c, ENNReal.expNeg_nat_mul, hcq]
      exact pow_le_pow_left₀ hnn hle _
    have hlim : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (c * ξ ω (K n)) ∂P) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (c * ξ ω Set.univ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_expNeg_comp
          (((Measure.measurable_coe (hKm n)).comp hξ.measurable).const_mul c)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ abs_expNeg_le_one _)
        (Eventually.of_forall fun ω ↦ ?_)
      exact (continuous_expNeg.tendsto _).comp
        (ENNReal.Tendsto.const_mul (hNlim ω) (Or.inr hct))
    refine (ge_of_tendsto' hlim hstep).trans ?_
    rw [← integral_indicator_one (measurableSet_lt hUm measurable_const)]
    refine integral_mono (measurable_integrable_ae_nonneg_expNeg_comp (hUm.const_mul c)).2.1
      ((integrable_const (1 : ℝ)).indicator (measurableSet_lt hUm measurable_const)) fun ω ↦ ?_
    by_cases hω : ξ ω Set.univ < ∞
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ite_true]
      exact expNeg_le_one _
    · have h2 : ξ ω Set.univ = ∞ := not_lt_top_iff.1 hω
      simp [h2, ENNReal.mul_top hc0, ENNReal.expNeg_top]
  -- the number of points
  have hκlim : ∀ᵐ ω ∂P, ∃ l : ℕ, Tendsto (fun n ↦ κ n ω) atTop (𝓝 l) := by
    filter_upwards [hκN, hfin] with ω hω hωf
    have hmono : Monotone fun n ↦ κ n ω := fun n k hnk ↦ by
      have h1 : ξ ω (K n) ≤ ξ ω (K k) := measure_mono (hK hnk)
      rw [hω n, hω k] at h1
      exact_mod_cast h1
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ne_of_lt hωf)
    refine ⟨_, tendsto_atTop_ciSup hmono ⟨M, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have h1 : ((κ n ω : ℕ) : ℝ≥0∞) ≤ M := by
      rw [← hω n]
      exact (measure_mono (Set.subset_univ _)).trans hM.le
    exact_mod_cast h1
  obtain ⟨κ', hκ'm, hκ'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ (hκ n).measurable_mixing.aemeasurable) hκlim
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond μ Set.univ) := cond_isProbabilityMeasure_of_finite hu0 hμt
  obtain ⟨κ'', hκ''⟩ := exists_isMixedBinomialProcess_of_integral_expNeg (μ := ProbabilityTheory.cond μ Set.univ)
    hξ.toIsRandomMeasure hκ'm fun f hf hfb ↦ by
      obtain ⟨n₀, hn₀⟩ := hKc _ hfb
      have hf' : Measurable fun s ↦ (f s : ℝ≥0∞) := hf.coe_nnreal_ennreal
      have hsupp : ∀ n, n₀ ≤ n → Function.support (fun s ↦ (f s : ℝ≥0∞)) ⊆ K n := fun n hn s hs ↦
        hK hn (hn₀ (by simpa using hs))
      rw [integral_expNeg_cond hu0 hμt hf', Measure.restrict_univ]
      set y : ℝ := (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal with hy
      have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
      have hyle : ∀ n, n₀ ≤ n → y / (μ (K n)).toReal ≤ 1 := fun n hn ↦
        (div_le_one (by linarith [hρ1 n])).2
          (ENNReal.toReal_mono (hKt n) (lintegral_one_sub_expNeg_le μ (hKm n) (hsupp n hn)))
      have hlim : Tendsto (fun n ↦ ∫ ω, (1 - y / (μ (K n)).toReal) ^ κ n ω ∂P) atTop
          (𝓝 (∫ ω, (1 - y / (μ Set.univ).toReal) ^ κ' ω ∂P)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun n ↦ ((measurable_of_countable fun k : ℕ ↦ (1 - y / (μ (K n)).toReal) ^ k).comp
            (hκ n).measurable_mixing).aestronglyMeasurable) ?_ (integrable_const _) ?_
        · filter_upwards [eventually_ge_atTop n₀] with n hn
          refine Eventually.of_forall fun ω ↦ abs_pow_le_one_of_nonneg (by linarith [hyle n hn]) ?_ _
          linarith [div_nonneg hy0 (ENNReal.toReal_nonneg (a := μ (K n)))]
        · filter_upwards [hκ'] with ω hω
          have h1 : ∀ᶠ n in atTop, κ n ω = κ' ω := by
            rw [nhds_discrete] at hω
            exact tendsto_pure.1 hω
          have h2 : Tendsto (fun n ↦ (1 - y / (μ (K n)).toReal) ^ κ' ω) atTop
              (𝓝 ((1 - y / (μ Set.univ).toReal) ^ κ' ω)) :=
            ((tendsto_const_nhds.div hρlim hρpos.ne').const_sub 1).pow _
          exact h2.congr' (h1.mono fun n hn ↦ by simp only [hn])
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simpa using integral_expNeg_mul_of_restrict (hKm n) (hK0 n) (hKt n) hξ.measurable (hκ n) hf' (hsupp n hn)
        (fun _ ↦ 1) (by simp)
  exact ⟨κ'', hκ''⟩

/-- The Laplace criterion for mixed Poisson processes, with `Z = e^{-y₀ α}`. -/
private lemma exists_isMixedPoissonProcess_of_integral_expNeg [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsRandomMeasure ξ P) {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ01 : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω ≤ 1) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) → ∀ r : ℝ, 0 ≤ r →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) * Z ω ^ r ∂P =
        ∫ ω, Z ω ^ ((∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal / y₀) * Z ω ^ r ∂P) :
    ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P := by
  let α : Ω → ℝ≥0 := fun ω ↦ (-Real.log (Z ω) / y₀).toNNReal
  have hα : Measurable α := ((Real.measurable_log.comp hZ).neg.div_const _).real_toNNReal
  have hαZ : ∀ᵐ ω ∂P, ∀ J : ℝ≥0∞, J ≠ ∞ → ENNReal.expNeg ((α ω : ℝ≥0∞) * J) = Z ω ^ (J.toReal / y₀) := by
    filter_upwards [hZ01] with ω hω J hJ
    have h1 : (α ω : ℝ) = -Real.log (Z ω) / y₀ :=
      Real.coe_toNNReal _ (div_nonneg (neg_nonneg.2 (Real.log_nonpos hω.1.le hω.2)) hy₀.le)
    rw [← ENNReal.ofReal_toReal hJ, expNeg_nnreal_mul_ofReal _ ENNReal.toReal_nonneg, h1,
      Real.rpow_def_of_pos hω.1, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  have hηm : Measurable fun ω ↦ (α ω : ℝ≥0∞) • μ := measurable_nnreal_smul_measure.comp hα
  have hη : IsRandomMeasure (fun ω ↦ (α ω : ℝ≥0∞) • μ) P := ⟨hηm, Eventually.of_forall fun ω ↦ ⟨fun B hB ↦ by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hμ.measure_lt_top_of_isBounded hB)⟩⟩
  refine ⟨α, hμ, hα, (isCoxProcess_iff_condExp_expNeg hξ.measurable hη).2 fun f hf hfb ↦ ?_⟩
  have hf' : Measurable fun s ↦ (f s : ℝ≥0∞) := hf.coe_nnreal_ennreal
  have hF : Measurable fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f s)) :=
    ((measurable_expNeg_comp hf').const_sub 1).ennreal_ofReal
  have hJf : ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ ≠ ∞ := by
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hfb
    exact ((lintegral_one_sub_expNeg_le μ (LocalizedSpace.measurableSet_seq n) (f := fun s ↦ (f s : ℝ≥0∞))
      (fun s hs ↦ hn (by simpa using hs))).trans_lt
        (hμ.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n))).ne
  obtain ⟨hV1, hV2, hV3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) (measurable_lintegral_comp hξ.measurable hf')
  obtain ⟨hW1, hW2, hW3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) (measurable_lintegral_comp hηm hF)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hηm.comap_le hV2 (fun _ _ _ ↦ hW2.integrableOn) ?_ ?_).symm
  · rintro _ ⟨A, hA, rfl⟩ -
    refine (setIntegral_preimage_eq_of_forall_expNeg hη hV1 hW1 hV2 hW2 hV3 hW3 (fun g hg hgb hg1 ↦ ?_) hA).symm
    have hJg : ∫⁻ s, (g s : ℝ≥0∞) ∂μ ≠ ∞ := by
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hgb
      refine ne_top_of_le_ne_top (hμ.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne ?_
      rw [← lintegral_indicator_one (LocalizedSpace.measurableSet_seq n)]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ LocalizedSpace.seq S n
      · simpa [hs] using hg1 s
      · have : g s = 0 := by
          by_contra h0
          exact hs (hn h0)
        simp [this]
    have h1 := h f hf hfb ((∫⁻ s, (g s : ℝ≥0∞) ∂μ).toReal / y₀) (div_nonneg ENNReal.toReal_nonneg hy₀.le)
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    calc _ = _ := integral_congr_ae (hαZ.mono fun ω hω ↦ by simp only [hω _ hJg])
      _ = _ := h1
      _ = _ := integral_congr_ae (hαZ.mono fun ω hω ↦ by simp only [hω _ hJg, hω _ hJf])
  · exact ((measurable_expNeg_comp (Measure.measurable_lintegral hF)).comp
      (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- Let the restrictions of a point process to sets `K n`, which exhaust the bounded sets, be mixed
binomial with the bases `μ (· | K n)`. If `μ` is infinite, and finite on bounded sets, then the
process is mixed Poisson based on `μ`. -/
theorem exists_isMixedPoissonProcess_of_base [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) {K : ℕ → Set S} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n)
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) (hμ0 : μ (K 0) = 1) (hμt : μ Set.univ = ∞) {κ : ℕ → Ω → ℕ}
    (hκ : ∀ n, IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) (ProbabilityTheory.cond μ (K n)) (κ n) P) :
    ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P := by
  have hUn : ⋃ n, K n = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := hKc {x} Bornology.isBounded_singleton
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  have hge : ∀ n, 1 ≤ μ (K n) := fun n ↦ hμ0 ▸ measure_mono (hK (Nat.zero_le n))
  have hKt : ∀ n, μ (K n) ≠ ∞ := fun n ↦ (hμ.measure_lt_top_of_isBounded (hKb n)).ne
  have hK0 : ∀ n, μ (K n) ≠ 0 := fun n ↦ (zero_lt_one.trans_le (hge n)).ne'
  let ρ : ℕ → ℝ := fun n ↦ (μ (K n)).toReal
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n ↦ by simpa using ENNReal.toReal_mono (hKt n) (hge n)
  have hρlim : Tendsto ρ atTop atTop := by
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hK
    rw [hUn, hμt] at h1
    refine ENNReal.tendsto_ofReal_nhds_top.mp (h1.congr fun n ↦ ?_)
    exact (ENNReal.ofReal_toReal (hKt n)).symm
  have hκN : ∀ᵐ ω ∂P, ∀ n, ξ ω (K n) = κ n ω := ae_all_iff.2 fun n ↦ by
    filter_upwards [(ae_apply_univ_of_isMixedBinomialProcess (hκ n)).1] with ω hω
    simpa using hω
  have hN0m : Measurable fun ω ↦ ξ ω (K 0) := (Measure.measurable_coe (hKm 0)).comp hξ.measurable
  let q : ℕ → ℝ := fun n ↦ 1 - 1 / 2 / ρ n
  have hq : ∀ n, 0 < q n ∧ q n < 1 := fun n ↦ by
    have h1 : 1 / 2 / ρ n ≤ 1 / 2 := div_le_self (by norm_num) (hρ1 n)
    have h2 : 0 < 1 / 2 / ρ n := div_pos (by norm_num) (by linarith [hρ1 n])
    exact ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  let W : ℕ → Ω → ℝ := fun n ω ↦ q n ^ κ n ω
  have hWm : ∀ n, Measurable (W n) := fun n ↦
    (measurable_of_countable fun k : ℕ ↦ q n ^ k).comp (hκ n).measurable_mixing
  have hW01 : ∀ n ω, 0 ≤ W n ω ∧ W n ω ≤ 1 := fun n ω ↦
    ⟨pow_nonneg (hq n).1.le _, pow_le_one₀ (hq n).1.le (hq n).2.le⟩
  have hWabs : ∀ n ω, |W n ω| ≤ 1 := fun n ω ↦ abs_pow_le_one_of_nonneg (hq n).1.le (hq n).2.le _
  have hWW : ∀ n k, n ≤ k → ∫ ω, W n ω * W k ω ∂P = ∫ ω, W k ω * W k ω ∂P := by
    intro n k hnk
    have hc : ENNReal.expNeg (ENNReal.negLog (q n)) = q n :=
      negLog_expNeg_and_expNeg_negLog.2 _ ⟨(hq n).1.le, (hq n).2.le⟩
    have h1 := integral_expNeg_mul_of_restrict (hKm k) (hK0 k) (hKt k) hξ.measurable (hκ k)
      (f := (K n).indicator fun _ ↦ ENNReal.negLog (q n)) (measurable_const.indicator (hKm n))
      (Set.support_indicator_subset.trans (hK hnk)) (fun j ↦ q k ^ j)
      (fun j ↦ abs_pow_le_one_of_nonneg (hq k).1.le (hq k).2.le j)
    simp only [lintegral_indicator_const_mul (hKm n), lintegral_one_sub_expNeg_indicator μ (hKm n), hc,
      ENNReal.toReal_mul] at h1
    have h2 : (ENNReal.ofReal (1 - q n)).toReal * (μ (K n)).toReal = 1 / 2 := by
      rw [ENNReal.toReal_ofReal (by linarith [(hq n).2])]
      have : ρ n ≠ 0 := by linarith [hρ1 n]
      change (1 - (1 - 1 / 2 / ρ n)) * ρ n = 1 / 2
      field_simp
      ring
    rw [h2] at h1
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [hκN] with ω hω
    simp only [hω n, W]
    rw [mul_comm (ENNReal.negLog (q n)), ENNReal.expNeg_nat_mul, hc]
  obtain ⟨φ, hφ, Z, hZm, hZ⟩ := exists_subseq_ae_tendsto hWm hWabs hWW
  have hZ01 : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ 1 := by
    filter_upwards [hZ] with ω hω
    exact ⟨ge_of_tendsto' hω fun j ↦ (hW01 _ ω).1, le_of_tendsto' hω fun j ↦ (hW01 _ ω).2⟩
  have hρφ : Tendsto (fun j ↦ ρ (φ j)) atTop atTop := hρlim.comp hφ.tendsto_atTop
  -- the main limit
  have hmain : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) → ∀ r : ℝ, 0 ≤ r →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) * Z ω ^ r ∂P =
        ∫ ω, Z ω ^ ((∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal / (1 / 2)) * Z ω ^ r ∂P := by
    intro f hf hfb r hr
    obtain ⟨n₀, hn₀⟩ := hKc _ hfb
    have hf' : Measurable fun s ↦ (f s : ℝ≥0∞) := hf.coe_nnreal_ennreal
    have hsupp : ∀ n, n₀ ≤ n → Function.support (fun s ↦ (f s : ℝ≥0∞)) ⊆ K n := fun n hn s hs ↦
      hK hn (hn₀ (by simpa using hs))
    set y : ℝ := (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal with hy
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hrp : ∀ n k, |((q n) ^ k) ^ r| ≤ 1 := fun n k ↦ by
      have h1 : 0 ≤ q n ^ k := pow_nonneg (hq n).1.le _
      rw [abs_of_nonneg (Real.rpow_nonneg h1 _)]
      exact Real.rpow_le_one h1 (pow_le_one₀ (hq n).1.le (hq n).2.le) hr
    have hrlim : ∀ᵐ ω ∂P, Tendsto (fun j ↦ W (φ j) ω ^ r) atTop (𝓝 (Z ω ^ r)) := by
      filter_upwards [hZ] with ω hω
      exact (Real.continuousAt_rpow_const _ _ (Or.inr hr)).tendsto.comp hω
    have hyρ : ∀ᶠ j in atTop, n₀ ≤ φ j ∧ y < ρ (φ j) :=
      (hφ.tendsto_atTop.eventually_ge_atTop n₀).and (hρφ.eventually_gt_atTop y)
    have hL : Tendsto (fun j ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) * W (φ j) ω ^ r ∂P) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) * Z ω ^ r ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun j ↦ ((measurable_expNeg_comp (measurable_lintegral_comp hξ.measurable hf')).mul
          ((hWm _).pow_const r)).aestronglyMeasurable) (integrable_const _)
        (fun j ↦ Eventually.of_forall fun ω ↦ norm_mul_expNeg_le (abs_expNeg_le_one _) (hrp _ _)) ?_
      filter_upwards [hrlim] with ω hω using hω.const_mul _
    have hR : Tendsto (fun j ↦ ∫ ω, (1 - y / ρ (φ j)) ^ κ (φ j) ω * W (φ j) ω ^ r ∂P) atTop
        (𝓝 (∫ ω, Z ω ^ (y / (1 / 2)) * Z ω ^ r ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun j ↦ (((measurable_of_countable fun k : ℕ ↦ (1 - y / ρ (φ j)) ^ k).comp
          (hκ _).measurable_mixing).mul ((hWm _).pow_const r)).aestronglyMeasurable) ?_ (integrable_const _) ?_
      · filter_upwards [hyρ] with j hj
        have h1 : 0 < ρ (φ j) := by linarith [hρ1 (φ j)]
        have h2 : y / ρ (φ j) ≤ 1 := (div_le_one h1).2 hj.2.le
        refine Eventually.of_forall fun ω ↦ norm_mul_expNeg_le (abs_pow_le_one_of_nonneg (by linarith) ?_ _) (hrp _ _)
        linarith [div_nonneg hy0 h1.le]
      · filter_upwards [hZ, hrlim] with ω hω hωr
        refine Tendsto.mul ?_ hωr
        rcases hy0.eq_or_lt with h0 | hypos
        · simp [← h0]
        · let θ : ℕ → ℝ := fun j ↦ Real.log (1 - y / ρ (φ j)) / Real.log (q (φ j))
          have hθ : Tendsto θ atTop (𝓝 (y / (1 / 2))) := by
            have h1 : ∀ t : ℝ, Tendsto (fun j ↦ ρ (φ j) * Real.log (1 - t / ρ (φ j))) atTop (𝓝 (-t)) := fun t ↦ by
              have h2 := (Real.tendsto_mul_log_one_add_div_atTop (-t)).comp hρφ
              refine h2.congr fun j ↦ ?_
              simp only [Function.comp_apply, neg_div, ← sub_eq_add_neg]
            have h3 := (h1 y).div (h1 (1 / 2)) (by norm_num)
            rw [neg_div_neg_eq] at h3
            refine h3.congr fun j ↦ ?_
            have h4 : ρ (φ j) ≠ 0 := by linarith [hρ1 (φ j)]
            exact mul_div_mul_left _ _ h4
          refine (hω.rpow hθ (Or.inr (by positivity))).congr' ?_
          filter_upwards [hyρ] with j hj
          have h1 : 0 < ρ (φ j) := by linarith [hρ1 (φ j)]
          have h2 : 0 < 1 - y / ρ (φ j) := sub_pos.2 ((div_lt_one h1).2 hj.2)
          have h3 : Real.log (q (φ j)) ≠ 0 := (Real.log_neg (hq _).1 (hq _).2).ne
          have h4 : q (φ j) ^ θ j = 1 - y / ρ (φ j) := by
            rw [Real.rpow_def_of_pos (hq _).1, mul_div_cancel₀ _ h3, Real.exp_log h2]
          change (q (φ j) ^ κ (φ j) ω) ^ θ j = _
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hq _).1.le, mul_comm, Real.rpow_mul (hq _).1.le, h4,
            Real.rpow_natCast]
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [hyρ] with j hj
    exact (integral_expNeg_mul_of_restrict (hKm _) (hK0 _) (hKt _) hξ.measurable (hκ _) hf' (hsupp _ hj.1)
      (fun k ↦ (q (φ j) ^ k) ^ r) (hrp _)).symm
  -- the limit is positive
  have hZpos : ∀ᵐ ω ∂P, ω ∈ {ω | 0 < Z ω} := by
    have hE : MeasurableSet {ω | 0 < Z ω} := measurableSet_lt measurable_const hZm
    refine ae_mem_of_integral_expNeg_le hN0m
      (hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ hω.measure_lt_top_of_isBounded (hKb 0)) hE fun t ht ↦ ?_
    have hind : ∀ s, (((K 0).indicator (fun _ ↦ t.toNNReal) s : ℝ≥0) : ℝ≥0∞) =
        (K 0).indicator (fun _ ↦ ENNReal.ofReal t) s := fun s ↦ by
      by_cases hs : s ∈ K 0 <;> simp [hs, ENNReal.ofReal]
    have h1 := hmain ((K 0).indicator fun _ ↦ t.toNNReal) (measurable_const.indicator (hKm 0))
      ((hKb 0).subset Set.support_indicator_subset) 0 le_rfl
    simp only [hind, lintegral_indicator_const_mul (hKm 0), lintegral_one_sub_expNeg_indicator μ (hKm 0), hμ0, mul_one,
      ENNReal.expNeg_ofReal ht.le, Real.rpow_zero] at h1
    have hy0 : 0 < 1 - Real.exp (-t) := by
      rw [sub_pos, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    rw [ENNReal.toReal_ofReal hy0.le] at h1
    rw [h1, ← integral_indicator_one hE]
    have hpos : 0 < (1 - Real.exp (-t)) / (1 / 2) := by positivity
    refine integral_mono_of_nonneg (hZ01.mono fun ω hω ↦ Real.rpow_nonneg hω.1 _)
      ((integrable_const (1 : ℝ)).indicator hE) (hZ01.mono fun ω hω ↦ ?_)
    rcases hω.1.eq_or_lt with h0 | h0
    · simp only [← h0]
      rw [Real.zero_rpow hpos.ne']
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · simp only [Set.indicator, Set.mem_ofPred_eq, h0, ite_true]
      exact Real.rpow_le_one hω.1 hω.2 hpos.le
  exact exists_isMixedPoissonProcess_of_integral_expNeg hξ.toIsRandomMeasure hμ hZm
    (by filter_upwards [hZ01, hZpos] with ω h1 h2 using ⟨h2, h1.2⟩) (by norm_num) hmain

/-- [kallenberg2021], Theorem 15.4, (i) ⇔ (ii): a point process is a mixed Poisson process or a
mixed binomial process iff its restrictions to the bounded measurable sets are mixed binomial
processes. It is enough to consider the sets of one localizing sequence `K n`. The base measure and
the mixing variable of the restriction to `B` may depend on `B`. The space is not empty, because a
mixed binomial process is based on a probability measure on `S`. -/
theorem isMixed_tfae [StandardBorelSpace S] [Nonempty S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) {K : ℕ → Set S} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n) :
    List.TFAE [
      (∃ (μ : Measure S) (α : Ω → ℝ≥0), IsMixedPoissonProcess ξ μ α P) ∨
        ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess ξ μ κ P,
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict B) μ κ P,
      ∀ n, ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) μ κ P] := by
  tfae_have 1 → 2 := by
    rintro (⟨μ, α, h⟩ | ⟨μ, κ, h⟩) B hB hBb
    · exact (laplaceBase_of_isMixedPoissonProcess h).exists_restrict h.isBoundedlyFinite hξ hB hBb
    · have hμ : IsProbabilityMeasure μ := h.isProbabilityMeasure
      exact (laplaceBase_of_isMixedBinomialProcess h).exists_restrict inferInstance hξ hB hBb
  tfae_have 2 → 3 := fun h n ↦ h (K n) (hKm n) (hKb n)
  tfae_have 3 → 1 := by
    intro h
    by_cases h0 : ∀ n, ∀ᵐ ω ∂P, (ξ ω).restrict (K n) = 0
    · refine Or.inr ⟨Measure.dirac (Classical.arbitrary S), _,
        (isMixed_of_ae_eq_zero hξ.measurable ?_).1 _ inferInstance⟩
      filter_upwards [ae_all_iff.2 h0] with ω hω
      have hUn : ⋃ n, K n = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨n, hn⟩ := hKc {x} Bornology.isBounded_singleton
        exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
      rw [← Measure.measure_univ_eq_zero, ← hUn]
      exact measure_iUnion_null fun n ↦ Measure.restrict_eq_zero.1 (hω n)
    · obtain ⟨n₀, hn₀⟩ := not_forall.1 h0
      have hK' : Monotone fun n ↦ K (n₀ + n) := fun n k hnk ↦ hK (Nat.add_le_add_left hnk n₀)
      have hKc' : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K (n₀ + n) := fun B hB ↦ by
        obtain ⟨n, hn⟩ := hKc B hB
        exact ⟨n, hn.trans (hK (Nat.le_add_left n n₀))⟩
      obtain ⟨μ, hμ, hμ0, hμκ⟩ := exists_common_conditional_base hξ hK' (fun n ↦ hKm _) (fun n ↦ hKb _) hKc' hn₀
        fun n ↦ h (n₀ + n)
      choose κ hκ using hμκ
      by_cases hμt : μ Set.univ = ∞
      · exact Or.inl ⟨μ, exists_isMixedPoissonProcess_of_base hξ hK' (fun n ↦ hKm _) (fun n ↦ hKb _) hKc' hμ hμ0
          hμt hκ⟩
      · exact Or.inr ⟨_, exists_isMixedBinomialProcess_of_base hξ hK' (fun n ↦ hKm _) (fun n ↦ hKb _) hKc' hμ0 hμt hκ⟩
  tfae_finish

end Kallenberg.Internal.PointProcesses
