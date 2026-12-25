/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Auxiliary results ([kallenberg2021], 5.1, 5.2, 5.4, 5.5)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Convergence`. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory

/-- Two sequences converging in measure converge jointly in measure. -/
theorem TendstoInMeasure.prod_mk_of_measurable
    {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {Z : Ω → E} {W : Ω → F}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXZ : TendstoInMeasure μ X atTop Z) (hYW : TendstoInMeasure μ Y atTop W) :
    TendstoInMeasure μ (fun n ω ↦ (X n ω, Y n ω)) atTop (fun ω ↦ (Z ω, W ω)) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ ((hX n).prodMk (hY n)).aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ms, hms, hx⟩ := (hXZ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hy⟩ :=
    (hYW.comp (hns.comp hms).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, hms.comp hks, ?_⟩
  filter_upwards [hx, hy] with ω hxω hyω
  exact (hxω.comp hks.tendsto_atTop).prodMk_nhds hyω

/-- On a finite measure space, convergence in measure is equivalent to vanishing
integrals of the distance truncated at one. -/
theorem tendstoInMeasure_iff_integral_min_dist
    {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → E} {Z : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    TendstoInMeasure μ X l Z ↔
      Tendsto (fun n ↦ ∫ ω, min (dist (X n ω) (Z ω)) 1 ∂μ) l (𝓝 0) := by
  have hm (n : ι) : Measurable (fun ω ↦ min (dist (X n ω) (Z ω)) 1) :=
    ((hX n).dist hZ).min measurable_const
  have hnonneg (n : ι) (ω : Ω) : 0 ≤ min (dist (X n ω) (Z ω)) 1 :=
    le_min dist_nonneg zero_le_one
  have hbound (n : ι) (ω : Ω) : ‖min (dist (X n ω) (Z ω)) 1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hnonneg n ω)]
    exact min_le_right _ _
  have hi (n : ι) : Integrable (fun ω ↦ min (dist (X n ω) (Z ω)) 1) μ :=
    (integrable_const (1 : ℝ)).mono' (hm n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbound n))
  constructor
  · intro h
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hae⟩ := (h.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hd := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n ω ↦ min (dist (X (ns (ms n)) ω) (Z ω)) 1)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hm _).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Filter.Eventually.of_forall (hbound _)) ?_
    · simpa using hd
    · filter_upwards [hae] with ω hω
      simpa using (hω.dist (tendsto_const_nhds (x := Z ω))).min (tendsto_const_nhds (x := (1 : ℝ)))
  · intro h
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    have hc : 0 < min ε 1 := lt_min hε zero_lt_one
    have hlim := h.div_const (min ε 1)
    simp only [zero_div] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ measureReal_nonneg)
    intro n
    apply (le_div_iff₀ hc).mpr
    have hb := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (hnonneg n)) (hi n) (min ε 1)
    calc
      μ.real {ω | ε ≤ dist (X n ω) (Z ω)} * min ε 1 ≤
          μ.real {ω | min ε 1 ≤ min (dist (X n ω) (Z ω)) 1} * min ε 1 := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        exact min_le_min (show ε ≤ dist (X n ω) (Z ω) from hω) le_rfl
      _ ≤ _ := by simpa only [mul_comm] using hb

/-- A countable family of sequences converging in measure has one subsequence
converging almost everywhere in every coordinate. -/
theorem exists_seq_tendsto_ae_coordinates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Type*} [∀ k, PseudoMetricSpace (E k)]
    {X : ℕ → Ω → ∀ k, E k} {Z : Ω → ∀ k, E k}
    (h : ∀ k, TendstoInMeasure μ (fun n ω ↦ X n ω k) atTop (fun ω ↦ Z ω k)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n ↦ X (ns n) ω k) atTop (𝓝 (Z ω k)) := by
  have he (n : ℕ) : ∀ᶠ m in atTop, ∀ k ∈ Finset.range (n + 1),
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (X m ω k) (Z ω k)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [eventually_all_finset]
    intro k _
    exact eventually_atTop.mpr (ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (h k) n)
  obtain ⟨ns, hns, hbound⟩ := extraction_forall_of_eventually he
  refine ⟨ns, hns, ae_all_iff.mpr fun k ↦ ?_⟩
  let A : ℕ → Set Ω := fun n ↦
    {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (X (ns (n + k)) ω k) (Z ω k)}
  have hA (n : ℕ) : μ (A n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hp : (2 : ℝ≥0∞)⁻¹ ^ (n + k) ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
      pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_add_right n k)
    exact (measure_mono (fun ω hω ↦ hp.trans hω)).trans
      ((hbound (n + k) k (Finset.mem_range.mpr (by omega))).trans hp)
  have hsum : ∑' n, μ (A n) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hA)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using ENNReal.ofNat_ne_top (n := 2)
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ A n := ae_eventually_notMem hsum
  filter_upwards [hae] with ω hω
  apply (tendsto_add_atTop_iff_nat k).mp
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hd : edist (X (ns (n + k)) ω k) (Z ω k) < (2 : ℝ≥0∞)⁻¹ ^ n :=
    lt_of_not_ge (hM n ((le_max_right _ _).trans hn))
  exact hd.trans_le ((pow_le_pow_right_of_le_one' (by norm_num)
    ((le_max_left _ _).trans hn)).trans hN.le)

/-- Cauchy–Schwarz for a nonnegative extended integral, including infinite values. -/
theorem sq_lintegral_le_lintegral_sq_mul_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (∫⁻ ω, f ω ∂μ) ^ 2 ≤ (∫⁻ ω, f ω ^ 2 ∂μ) * μ Set.univ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const,
    one_mul] at h
  have hpow (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hh := pow_le_pow_left' h 2
  simpa only [mul_pow, hpow] using hh

/-- The squared excess of the mean over a nonnegative threshold is bounded by
its strict tail probability times the extended second moment. -/
theorem ofReal_mean_sub_sq_le_tail_mul_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hpos : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hint : Integrable X μ) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((∫ ω, X ω ∂μ) - a) ^ 2 ≤
      μ {ω | a < X ω} * (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) := by
  let A := {ω | a < X ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hX
  have hbound : (∫ ω, X ω ∂μ) ≤ a + ∫ ω in A, X ω ∂μ := by
    calc
      (∫ ω, X ω ∂μ) ≤ ∫ ω, a + A.indicator X ω ∂μ := by
        apply integral_mono hint ((integrable_const a).add (hint.indicator hA))
        intro ω
        change X ω ≤ a + A.indicator X ω
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω]
          exact le_add_of_nonneg_left ha
        · simp only [Set.indicator_of_notMem hω, add_zero]
          exact le_of_not_gt hω
      _ = _ := by rw [integral_add (integrable_const a) (hint.indicator hA),
        integral_const, probReal_univ, one_smul, integral_indicator hA]
  have hlower : ENNReal.ofReal ((∫ ω, X ω ∂μ) - a) ≤
      ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hpos)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcs := sq_lintegral_le_lintegral_sq_mul_measure
    (μ := μ.restrict A) hX.ennreal_ofReal.aemeasurable
  have heq : (∫⁻ ω in A, ENNReal.ofReal (X ω) ^ 2 ∂μ) =
      ∫⁻ ω in A, ENNReal.ofReal (X ω ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with ω hω
    exact (ENNReal.ofReal_pow hω 2).symm
  rw [heq, Measure.restrict_apply_univ] at hcs
  exact (pow_le_pow_left' hlower 2).trans (hcs.trans (by
    rw [mul_comm]
    exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl))))

end MeasureTheory
