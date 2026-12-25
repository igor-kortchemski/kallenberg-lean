/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! # Auxiliary results ([kallenberg2021], 5.6, 5.9, 5.10, 5.11)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Convergence`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- The first seminorm of a measurable real function is its extended absolute mean. -/
lemma eLpNorm_one_eq_lintegral_abs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) :
    eLpNorm f 1 μ = ∫⁻ ω, ENNReal.ofReal |f ω| ∂μ := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  simp only [Real.enorm_eq_ofReal_abs]

/-- Strict absolute tails characterize uniform integrability on a finite measure space. -/
lemma uniformIntegrable_iff_tendsto_strict_tail {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ι → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) :
    UniformIntegrable f 1 μ ↔
      Tendsto (fun r : ℝ ↦ ⨆ i, ∫⁻ ω in {ω | r < |f i ω|},
        ENNReal.ofReal |f i ω| ∂μ) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨C, hC⟩ := h.spec one_ne_zero ENNReal.one_ne_top hε
    refine ⟨C, fun r hr ↦ iSup_le fun i ↦ ?_⟩
    have hm : MeasurableSet {ω | C ≤ ‖f i ω‖₊} :=
      measurableSet_le measurable_const (hf i).nnnorm
    have hCi := hC i
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_abs (hf i)] at hCi
    exact (lintegral_mono_set
      (fun ω hω ↦ by simpa only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
        using le_trans hr (le_of_lt hω))).trans hCi
  · intro h
    apply uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun i ↦ (hf i).aestronglyMeasurable)
    intro ε hε
    obtain ⟨r, hr⟩ := ENNReal.tendsto_atTop_zero.mp h ε hε
    let C : ℝ≥0 := ⟨max (r + 1) 0, le_max_right _ _⟩
    refine ⟨C, fun i ↦ ?_⟩
    have hm : MeasurableSet {ω | C ≤ ‖f i ω‖₊} :=
      measurableSet_le measurable_const (hf i).nnnorm
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_abs (hf i)]
    refine (lintegral_mono_set ?_).trans
      ((le_iSup (fun i ↦ ∫⁻ ω in {ω | r < |f i ω|},
        ENNReal.ofReal |f i ω| ∂μ) i).trans (hr r le_rfl))
    intro ω hω
    change C ≤ ‖f i ω‖₊ at hω
    have hω' : max (r + 1) 0 ≤ |f i ω| := by
      change max (r + 1) 0 ≤ ‖f i ω‖ at hω
      simpa only [Real.norm_eq_abs] using hω
    exact lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one r) (le_max_left _ _)) hω'

/-- Uniform integrability expressed using extended means and real small-set tolerances. -/
lemma uniformIntegrable_iff_real_small_sets {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    UniformIntegrable f 1 μ ↔
      (⨆ i, ∫⁻ ω, ENNReal.ofReal |f i ω| ∂μ) < ∞ ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set Ω, MeasurableSet A → μ A ≤ ENNReal.ofReal δ →
          ∀ i, (∫⁻ ω in A, ENNReal.ofReal |f i ω| ∂μ) ≤ ENNReal.ofReal ε := by
  simp_rw [← eLpNorm_one_eq_lintegral_abs (hf _)]
  constructor
  · rintro ⟨hu, C, hC⟩
    refine ⟨lt_of_le_of_lt (iSup_le hC) ENNReal.coe_lt_top, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff'.mp hu _ (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨d, hdpos, hdlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
    refine ⟨d, by exact_mod_cast hdpos, fun A hA hAμ i ↦ ?_⟩
    exact hd i A hA (hAμ.trans (by simpa using hdlt.le))
  · rintro ⟨hC, hu⟩
    refine ⟨unifIntegrable_iff'.mpr ?_,
      ⟨(⨆ i, eLpNorm (f i) 1 μ).toNNReal, fun i ↦ ?_⟩⟩
    · intro ε hε
      obtain ⟨e, hepos, helt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
      obtain ⟨δ, hδ, hd⟩ := hu e (by exact_mod_cast hepos)
      refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun i A hA hAμ ↦ ?_⟩
      exact (hd A hA hAμ i).trans (by simpa using helt.le)
    · rw [ENNReal.coe_toNNReal hC.ne]
      exact le_iSup (fun i ↦ eLpNorm (f i) 1 μ) i

/-- For a nonnegative measurable family, vanishing tails are equivalent to vanishing
means after truncation at one, along any countably generated filter. -/
lemma tendsto_tail_iff_integral_min_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (hpos : ∀ i ω, 0 ≤ f i ω) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ {ω | ε < f i ω}) l (𝓝 0)) ↔
      Tendsto (fun i ↦ ∫ ω, min (f i ω) 1 ∂μ) l (𝓝 0) := by
  let g : ι → Ω → ℝ := fun i ω ↦ min (f i ω) 1
  have hg i : Measurable (g i) := (hf i).min measurable_const
  have hgn i ω : 0 ≤ g i ω := le_min (hpos i ω) zero_le_one
  have hgb i ω : ‖g i ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn i ω)]
    exact min_le_right _ _
  have hgi i : Integrable (g i) μ :=
    (integrable_const (1 : ℝ)).mono' (hg i).aestronglyMeasurable
      (Filter.Eventually.of_forall (hgb i))
  constructor
  · intro h
    have ht : TendstoInMeasure μ g l (fun _ ↦ 0) := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h (ε / 2) (by positivity)) (fun _ ↦ zero_le) (fun i ↦ measure_mono ?_)
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
      rw [abs_of_nonneg (hgn i ω)] at hω
      exact lt_of_lt_of_le (half_lt_self hε) (hω.trans (min_le_left _ _))
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hms⟩ := (ht.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hg (ns (ms n))).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Filter.Eventually.of_forall (hgb (ns (ms n)))) hms
  · intro h
    have he : Tendsto (fun i ↦ eLpNorm (g i - (fun _ ↦ 0)) 1 μ) l (𝓝 0) := by
      have heq i : eLpNorm (g i - (fun _ ↦ 0)) 1 μ =
          ENNReal.ofReal (∫ ω, g i ω ∂μ) := by
        have hz : g i - (fun _ ↦ 0) = g i := by ext ω; simp
        rw [hz, eLpNorm_one_eq_lintegral_abs (hg i)]
        simp_rw [abs_of_nonneg (hgn i _)]
        exact (ofReal_integral_eq_lintegral_ofReal (hgi i)
          (Filter.Eventually.of_forall (hgn i))).symm
      simp_rw [heq]
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
    have ht := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0) he)
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht (min ε 1) (lt_min hε zero_lt_one)) (fun _ ↦ zero_le)
      (fun i ↦ measure_mono ?_)
    intro ω hω
    change ε < f i ω at hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (hgn i ω)]
    exact min_le_min hω.le le_rfl

/-- A probability-Cauchy sequence has an almost surely Cauchy subsequence. -/
lemma exists_ae_cauchy_subseq_of_probability_cauchy
    {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [PseudoMetricSpace S]
    {X : ℕ → Ω → S}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun mn : ℕ × ℕ ↦ μ {ω | ε < dist (X mn.1 ω) (X mn.2 ω)})
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, CauchySeq (fun k ↦ X (ns k) ω) := by
  classical
  have hex k : ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      μ {ω | (2⁻¹ : ℝ) ^ k < dist (X m ω) (X n ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    have ht := ENNReal.tendsto_nhds_zero.mp (h ((2⁻¹ : ℝ) ^ k) (by positivity))
      ((2⁻¹ : ℝ≥0∞) ^ k) (ENNReal.pow_pos (by simp) _)
    rw [prod_atTop_atTop_eq] at ht
    exact eventually_atTop_prod_self.mp ht
  choose N hN using hex
  let ns : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun j prev ↦ max (N (j + 1)) (prev + 1)) k
  have hnsN k : N k ≤ ns k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hns : StrictMono ns := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  refine ⟨ns, hns, ?_⟩
  have hsum : (∑' k, μ {ω | (2⁻¹ : ℝ) ^ k <
      dist (X (ns k) ω) (X (ns (k + 1)) ω)}) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (fun k ↦
      hN k _ _ (hnsN k) ((hnsN k).trans (hns.monotone (Nat.le_succ k)))))
    simp only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply cauchySeq_of_summable_dist
  apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).of_norm_bounded_eventually_nat
  filter_upwards [hω] with k hk
  simpa only [Set.mem_ofPred_eq, not_lt, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hk

/-- A filter version of the truncated-distance characterization of convergence in measure. -/
lemma tendstoInMeasure_iff_integral_min_dist
    {Ω S ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → S} {Z : Ω → S}
    (hX : ∀ i, Measurable (X i)) (hZ : Measurable Z) :
    TendstoInMeasure μ X l Z ↔
      Tendsto (fun i ↦ ∫ ω, min (dist (X i ω) (Z ω)) 1 ∂μ) l (𝓝 0) := by
  rw [← tendsto_tail_iff_integral_min_one (fun i ↦ (hX i).dist hZ)
    (fun _ _ ↦ dist_nonneg), tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun i ↦ measure_mono (fun ω (hω : ε < dist (X i ω) (Z ω)) ↦ hω.le))
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (by positivity)) (fun _ ↦ zero_le)
      (fun i ↦ measure_mono (fun ω hω ↦ lt_of_lt_of_le (half_lt_self hε) hω))

/-- Bounded truncated distances between measurable maps are integrable. -/
lemma integrable_min_dist_one
    {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {X Y : Ω → S} (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun ω ↦ min (dist (X ω) (Y ω)) 1) μ := by
  apply (integrable_const (1 : ℝ)).mono' ((hX.dist hY).min measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
    exact min_le_right _ _

/-- The truncated mean distance satisfies the triangle inequality. -/
lemma integral_min_dist_triangle
    {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {X Y Z : Ω → S} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    (∫ ω, min (dist (X ω) (Z ω)) 1 ∂μ) ≤
      (∫ ω, min (dist (X ω) (Y ω)) 1 ∂μ) +
        (∫ ω, min (dist (Y ω) (Z ω)) 1 ∂μ) := by
  rw [← integral_add (integrable_min_dist_one hX hY) (integrable_min_dist_one hY hZ)]
  apply integral_mono (integrable_min_dist_one hX hZ)
    ((integrable_min_dist_one hX hY).add (integrable_min_dist_one hY hZ))
  intro ω
  have ht := dist_triangle (X ω) (Y ω) (Z ω)
  have h1 := dist_nonneg (x := X ω) (y := Y ω)
  have h2 := dist_nonneg (x := Y ω) (y := Z ω)
  simp only [Pi.add_apply, min_def]
  split_ifs <;> linarith

/-- Cauchy convergence in probability in a complete separable pseudometric space. -/
lemma probability_cauchy_iff_exists_measurable_limit
    {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [CompleteSpace S] {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun mn : ℕ × ℕ ↦ μ {ω | ε < dist (X mn.1 ω) (X mn.2 ω)})
      (atTop ×ˢ atTop) (𝓝 0)) ↔
    ∃ Z : Ω → S, Measurable Z ∧ TendstoInMeasure μ X atTop Z := by
  constructor
  · intro h
    obtain ⟨ns, hns, hc⟩ := exists_ae_cauchy_subseq_of_probability_cauchy h
    obtain ⟨Z, hZ, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
      (fun k ↦ (hX (ns k)).stronglyMeasurable.aestronglyMeasurable)
      (hc.mono fun ω hω ↦ cauchySeq_tendsto_of_complete hω)
    refine ⟨Z, hZ.measurable, (tendstoInMeasure_iff_integral_min_dist hX hZ.measurable).mpr ?_⟩
    have ht := (tendsto_tail_iff_integral_min_one
      (fun mn : ℕ × ℕ ↦ (hX mn.1).dist (hX mn.2)) (fun _ _ ↦ dist_nonneg)).mp h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall fun n ↦ ha.trans_le (integral_nonneg
        (fun _ ↦ le_min dist_nonneg zero_le_one))
    · intro b hb
      have he := ht.eventually (gt_mem_nhds (half_pos hb))
      rw [prod_atTop_atTop_eq] at he
      obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp he
      filter_upwards [eventually_ge_atTop N] with n hn
      apply lt_of_le_of_lt (b := b / 2) _ (half_lt_self hb)
      have hconv : Tendsto (fun k ↦ ∫ ω, min (dist (X n ω) (X (ns k) ω)) 1 ∂μ)
          atTop (𝓝 (∫ ω, min (dist (X n ω) (Z ω)) 1 ∂μ)) := by
        apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (((hX n).dist (hX (ns k))).min measurable_const).aestronglyMeasurable)
          (integrable_const 1)
        · intro k
          exact Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
            exact min_le_right _ _
        · exact hlim.mono fun ω hω ↦ (tendsto_const_nhds.dist hω).min tendsto_const_nhds
      apply le_of_tendsto hconv
      filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
      exact (hN n (ns k) hn hk).le
  · rintro ⟨Z, hZ, hlim⟩
    apply (tendsto_tail_iff_integral_min_one
      (fun mn : ℕ × ℕ ↦ (hX mn.1).dist (hX mn.2)) (fun _ _ ↦ dist_nonneg)).mpr
    have ht := (tendstoInMeasure_iff_integral_min_dist hX hZ).mp hlim
    have hsum := (ht.comp tendsto_fst).add (ht.comp tendsto_snd)
    simp only [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ integral_nonneg (fun _ ↦ le_min dist_nonneg zero_le_one))
    intro mn
    simpa only [Function.comp_apply, dist_comm (Z _)] using integral_min_dist_triangle (hX mn.1) hZ (hX mn.2)

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

/-- A discrete probability space carrying a nonnegative random variable of infinite mean. -/
lemma exists_nonintegrable_nonnegative_nat :
    ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P) (Y : ℕ → ℝ),
      (∀ k, 0 ≤ Y k) ∧ ¬ Integrable Y P := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨ProbabilityTheory.geometricMeasure p, inferInstance, fun k ↦ 2 ^ (k + 1),
    fun k ↦ by positivity, ?_⟩
  have hp : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  rw [ProbabilityTheory.integrable_geometricMeasure_iff hp]
  have heq k : (1 - (p : ℝ)) ^ k * (p : ℝ) * ‖(2 : ℝ) ^ (k + 1)‖ = 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    change (1 - 1 / 2 : ℝ) ^ k * (1 / 2) * 2 ^ (k + 1) = 1
    rw [pow_succ]
    norm_num
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]
    field_simp
  simp_rw [heq]
  simp [summable_const_iff]

end Kallenberg.Internal.LimitTheorems

namespace MeasureTheory

/-- A nonnegative null sequence on a subsequence extends by zero to a null sequence. -/
lemma exists_null_extension {ns : ℕ → ℕ} (hns : StrictMono ns) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Tendsto c atTop (𝓝 0) ∧ ∀ k, c (ns k) = a k := by
  classical
  let c : ℕ → ℝ := fun n ↦ if h : ∃ k, ns k = n then a h.choose else 0
  have hc k : c (ns k) = a k := by
    dsimp [c]
    split_ifs with h
    · rw [hns.injective h.choose_spec]
    · exact (h ⟨k, rfl⟩).elim
  refine ⟨c, fun n ↦ ?_, ?_, hc⟩
  · dsimp [c]
    split_ifs
    · exact ha _
    · exact le_rfl
  · rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := ht ε hε
    refine ⟨ns K, fun n hn ↦ ?_⟩
    dsimp [c]
    split_ifs with h
    · apply hK
      apply hns.le_iff_le.mp
      rwa [h.choose_spec]
    · simpa using hε

/-- In a proper normed space, uniform norm-tail tightness is detected by all null scalings. -/
lemma norm_tail_iff_null_scalings
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) :
    Tendsto (fun r : ℝ ↦ ⨆ n, μ {ω | r < ‖X n ω‖}) atTop (𝓝 0) ↔
      ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → Tendsto c atTop (𝓝 0) →
        TendstoInMeasure μ (fun n ω ↦ c n • X n ω) atTop (fun _ ↦ 0) := by
  constructor
  · intro h c hc ht
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    apply ENNReal.tendsto_nhds_zero.mpr
    intro δ hδ
    obtain ⟨R, hR⟩ := ENNReal.tendsto_atTop_zero.mp h δ hδ
    let r := max R 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htr := ht.mul_const r
    rw [zero_mul] at htr
    have he := htr.eventually (gt_mem_nhds hε)
    filter_upwards [he] with n hn
    apply le_trans (measure_mono ?_) ((le_iSup (fun n ↦ μ {ω | r < ‖X n ω‖}) n).trans
      (hR r (le_max_left _ _)))
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hc n)] at hω ⊢
    by_contra hle
    have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hle) (hc n)
    exact (not_lt_of_ge (hω.trans hmul)) hn
  · intro h
    have hsingle n : Tendsto (fun r : ℝ ↦ μ {ω | r < ‖X n ω‖}) atTop (𝓝 0) := by
      have ht := tendsto_measure_norm_gt_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := μ.map (X n)))
      simpa only [iSup_singleton, Measure.map_apply (hX n)
        (isOpen_lt continuous_const continuous_norm).measurableSet, Set.preimage_ofPred_eq] using ht
    apply Nat.tendsto_iSup_of_tendsto_limsup hsingle _
      (fun n r s hrs ↦ measure_mono (fun ω hω ↦ lt_of_le_of_lt hrs hω))
    by_contra hbad
    rw [ENNReal.tendsto_atTop_zero] at hbad
    push Not at hbad
    obtain ⟨ε, hε, he⟩ := hbad
    have hall r : ε < limsup (fun n ↦ μ {ω | r < ‖X n ω‖}) atTop := by
      obtain ⟨s, hrs, hs⟩ := he r
      exact hs.trans_le (limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
        measure_mono (fun ω hω ↦ lt_of_le_of_lt hrs hω)))
    have hex (k N : ℕ) : ∃ n : ℕ, N < n ∧ ε < μ {ω | (k : ℝ) + 1 < ‖X n ω‖} := by
      have hf := frequently_lt_of_lt_limsup (by isBoundedDefault) (hall ((k : ℝ) + 1))
      obtain ⟨n, hn, he⟩ := frequently_atTop.mp hf (N + 1)
      exact ⟨n, by omega, he⟩
    choose pick hpick using hex
    let ns : ℕ → ℕ := fun k ↦ Nat.rec (pick 0 0) (fun j prev ↦ pick (j + 1) prev) k
    have hns : StrictMono ns := by
      apply strictMono_nat_of_lt_succ
      intro k
      exact (hpick (k + 1) (ns k)).1
    have htail (k : ℕ) : ε < μ {ω | (k : ℝ) + 1 < ‖X (ns k) ω‖} := by
      cases k with
      | zero => exact (hpick 0 0).2
      | succ k => exact (hpick (k + 1) (ns k)).2
    obtain ⟨c, hc, hct, hcn⟩ := exists_null_extension hns
      (a := fun k ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hz := ((tendstoInMeasure_iff_norm.mp (h c hc hct)) 1 zero_lt_one).comp hns.tendsto_atTop
    have hlow k : ε ≤ μ {ω | (1 : ℝ) ≤ ‖c (ns k) • X (ns k) ω - 0‖} := by
      apply (htail k).le.trans (measure_mono ?_)
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero, norm_smul, hcn, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
      change (k : ℝ) + 1 < ‖X (ns k) ω‖ at hω
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa using hω.le
    have := ge_of_tendsto hz (Filter.Eventually.of_forall hlow)
    exact hε.not_ge this

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

/-- An abstract truncation criterion for convergence of finite extended means. -/
lemma mean_limit_iff_uniform_tail_of_truncations
    {a : ℕ → ℝ≥0∞} {A : ℝ≥0∞} {b t : ℕ → ℕ → ℝ≥0∞} {B : ℕ → ℝ≥0∞}
    (hBfin : ∀ k, B k ≠ ∞) (hBlim : Tendsto B atTop (𝓝 A))
    (hb : ∀ k, Tendsto (b k) atTop (𝓝 (B k)))
    (hb_le : ∀ k n, b k n ≤ a n) (ha_le : ∀ k n, a n ≤ b k n + t k n)
    (ht_le : ∀ k n, t (2 * k) n ≤ 2 * (a n - b k n))
    (htmono : ∀ n, Antitone (fun k ↦ t k n))
    (htlim : ∀ n, Tendsto (fun k ↦ t k n) atTop (𝓝 0)) :
    (A < ∞ ∧ Tendsto a atTop (𝓝 A)) ↔
      Tendsto (fun k ↦ ⨆ n, t k n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hAfin, ha⟩
    apply Nat.tendsto_iSup_of_tendsto_limsup htlim _ htmono
    have hrem : Tendsto (fun k ↦ 2 * (A - B k)) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.sub tendsto_const_nhds hBlim (Or.inl hAfin.ne))
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)))
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.mp hrem ε hε
    refine ⟨2 * K, fun k hk ↦ ?_⟩
    have hr : Tendsto (fun n ↦ 2 * (a n - b K n)) atTop (𝓝 (2 * (A - B K))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub ha (hb K) (Or.inl hAfin.ne))
        (Or.inr (by norm_num))
    calc
      limsup (fun n ↦ t k n) atTop ≤ limsup (fun n ↦ t (2 * K) n) atTop :=
        limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ htmono n hk)
      _ ≤ limsup (fun n ↦ 2 * (a n - b K n)) atTop :=
        limsup_le_limsup (Filter.Eventually.of_forall (ht_le K))
      _ = 2 * (A - B K) := hr.limsup_eq
      _ ≤ ε := hK K le_rfl
  · intro ht
    have hlo : A ≤ liminf a atTop := by
      apply le_of_tendsto hBlim
      exact Filter.Eventually.of_forall fun k ↦ by
        rw [← (hb k).liminf_eq]
        exact liminf_le_liminf (Filter.Eventually.of_forall (hb_le k))
    have hupper k : limsup a atTop ≤ B k + ⨆ n, t k n := by
      have hconv := (hb k).add_const (⨆ n, t k n)
      rw [← hconv.limsup_eq]
      exact limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
        (ha_le k n).trans (add_le_add le_rfl (le_iSup (t k) n)))
    have hhi : limsup a atTop ≤ A := by
      have hconv := hBlim.add ht
      rw [add_zero] at hconv
      exact ge_of_tendsto hconv (Filter.Eventually.of_forall hupper)
    have hAfin : A < ∞ := by
      obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.mp ht 1 zero_lt_one
      exact lt_of_le_of_lt (hlo.trans ((liminf_le_limsup (u := a)).trans (hupper K)))
        (lt_of_le_of_lt (add_le_add le_rfl (hK K le_rfl))
          (ENNReal.add_lt_top.mpr ⟨(hBfin K).lt_top, by simp⟩))
    exact ⟨hAfin, tendsto_of_le_liminf_of_limsup_le hlo hhi⟩

end Kallenberg.Internal.LimitTheorems

namespace MeasureTheory

/-- Measurability of real absolute values, in lambda form. -/
lemma measurable_abs_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ |f ω|) := by
  simpa only [Function.comp_def] using continuous_abs.measurable.comp hf

/-- Absolute values clipped at a natural threshold have finite mean. -/
lemma integrable_min_abs_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    Integrable (fun ω ↦ min |f ω| (k : ℝ)) μ := by
  apply (integrable_const (k : ℝ)).mono' (((measurable_abs_real hf).min measurable_const).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _

/-- Extended means of clipped absolute values increase to the full absolute mean. -/
lemma tendsto_lintegral_min_abs_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun k : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (min |f ω| (k : ℝ)) ∂μ)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun k ↦ ((measurable_abs_real hf).min measurable_const).ennreal_ofReal.aemeasurable)
  · exact Filter.Eventually.of_forall fun ω k l hkl ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hkl))
  · exact Filter.Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f ω|)).mono
        fun k hk ↦ by simp only [min_eq_left hk])

/-- The absolute mean is bounded by its clipped mean plus the strict tail mean. -/
lemma lintegral_abs_le_trunc_add_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (min |f ω| (k : ℝ)) ∂μ) +
        ∫⁻ ω in {ω | (k : ℝ) < |f ω|}, ENNReal.ofReal |f ω| ∂μ := by
  classical
  rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_abs_real hf)),
    ← lintegral_add_left ((measurable_abs_real hf).min measurable_const).ennreal_ofReal]
  apply lintegral_mono
  intro ω
  by_cases h : (k : ℝ) < |f ω|
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left h]
    exact le_add_self
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right h, add_zero,
      min_eq_left (le_of_not_gt h), le_refl]

/-- A strict tail above twice a cutoff is bounded by twice the truncation remainder. -/
lemma lintegral_tail_le_two_sub_trunc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    (∫⁻ ω in {ω | ((2 * k : ℕ) : ℝ) < |f ω|}, ENNReal.ofReal |f ω| ∂μ) ≤
      2 * ((∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) -
        ∫⁻ ω, ENNReal.ofReal (min |f ω| (k : ℝ)) ∂μ) := by
  classical
  have hfin : (∫⁻ ω, ENNReal.ofReal (min |f ω| (k : ℝ)) ∂μ) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
      le_min (abs_nonneg _) (Nat.cast_nonneg _))).mp (integrable_min_abs_nat hf k).2).ne
  rw [← lintegral_sub ((measurable_abs_real hf).min measurable_const).ennreal_ofReal hfin
    (Filter.Eventually.of_forall fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    ← lintegral_indicator (measurableSet_lt measurable_const (measurable_abs_real hf))]
  apply lintegral_mono
  intro ω
  by_cases h : ((2 * k : ℕ) : ℝ) < |f ω|
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left h]
    rw [← ENNReal.ofReal_sub _ (le_min (abs_nonneg _) (Nat.cast_nonneg _)),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hk : (k : ℝ) ≤ |f ω| := by
      push_cast at h
      linarith [abs_nonneg (f ω), Nat.cast_nonneg (α := ℝ) k]
    rw [min_eq_right hk]
    push_cast at h
    linarith
  · have hm : ω ∉ {ω | ((2 * k : ℕ) : ℝ) < |f ω|} := h
    rw [Set.indicator_of_notMem hm]
    exact zero_le

/-- Weak convergence gives convergence of every clipped absolute mean. -/
lemma TendstoInDistribution.lintegral_min_abs_nat
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (h : TendstoInDistribution X atTop Z μ ν) (k : ℕ) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (min |X n ω| (k : ℝ)) ∂μ n)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (min |Z ω| (k : ℝ)) ∂ν)) := by
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min |x| (k : ℝ), continuous_abs.min continuous_const⟩ (2 * k)
    (fun x y ↦ by
      change dist (min |x| (k : ℝ)) (min |y| (k : ℝ)) ≤ 2 * k
      rw [Real.dist_eq, abs_le]
      have hx := le_min (abs_nonneg x) (Nat.cast_nonneg (α := ℝ) k)
      have hy := le_min (abs_nonneg y) (Nat.cast_nonneg (α := ℝ) k)
      constructor <;> linarith [min_le_right |x| (k : ℝ), min_le_right |y| (k : ℝ)])
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hX n).aemeasurable) hZ.aemeasurable).mp h g
  change Tendsto (fun n ↦ ∫ ω, min |X n ω| (k : ℝ) ∂μ n) atTop
    (𝓝 (∫ ω, min |Z ω| (k : ℝ) ∂ν)) at ht
  have hn n := ofReal_integral_eq_lintegral_ofReal (integrable_min_abs_nat (μ := μ n) (hX n) k)
    (Filter.Eventually.of_forall fun ω ↦ le_min (abs_nonneg (X n ω)) (Nat.cast_nonneg k))
  have hz := ofReal_integral_eq_lintegral_ofReal (integrable_min_abs_nat (μ := ν) hZ k)
    (Filter.Eventually.of_forall fun ω ↦ le_min (abs_nonneg (Z ω)) (Nat.cast_nonneg k))
  simpa only [hn, hz] using ENNReal.tendsto_ofReal ht

end MeasureTheory

namespace MeasureTheory

/-- Antitone extended-real tails vanish at infinity iff they vanish on natural thresholds. -/
lemma tendsto_antitone_natCast_zero_iff {u : ℝ → ℝ≥0∞} (hu : Antitone u) :
    Tendsto (fun k : ℕ ↦ u k) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_atTop_zero] at h ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := h ε hε
    exact ⟨K, fun r hr ↦ (hu hr).trans (hK K le_rfl)⟩
  · exact fun h ↦ h.comp tendsto_natCast_atTop_atTop

/-- Convergence of absolute means under weak convergence is equivalent to uniform tails,
provided that every term is integrable, even when the underlying spaces vary. -/
lemma TendstoInDistribution.abs_mean_iff_uniform_tail
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hint : ∀ n, Integrable (X n) (μ n)) (h : TendstoInDistribution X atTop Z μ ν) :
    ((∫⁻ ω, ENNReal.ofReal |Z ω| ∂ν) < ∞ ∧
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ n) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal |Z ω| ∂ν))) ↔
    Tendsto (fun r : ℝ ↦ ⨆ n, ∫⁻ ω in {ω | r < |X n ω|},
      ENNReal.ofReal |X n ω| ∂μ n) atTop (𝓝 0) := by
  rw [← tendsto_antitone_natCast_zero_iff (fun r s hrs ↦ iSup_mono fun n ↦
    lintegral_mono_set (fun ω hω ↦ lt_of_le_of_lt hrs hω))]
  apply Kallenberg.Internal.LimitTheorems.mean_limit_iff_uniform_tail_of_truncations
    (b := fun k n ↦ ∫⁻ ω, ENNReal.ofReal (min |X n ω| (k : ℝ)) ∂μ n)
    (B := fun k ↦ ∫⁻ ω, ENNReal.ofReal (min |Z ω| (k : ℝ)) ∂ν)
  · intro k
    exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
      le_min (abs_nonneg _) (Nat.cast_nonneg _))).mp (integrable_min_abs_nat hZ k).2).ne
  · exact tendsto_lintegral_min_abs_nat hZ
  · exact h.lintegral_min_abs_nat hX hZ
  · intro k n
    exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · exact fun k n ↦ lintegral_abs_le_trunc_add_tail (hX n) k
  · exact fun k n ↦ lintegral_tail_le_two_sub_trunc (hX n) k
  · intro n k l hkl
    exact lintegral_mono_set fun ω (hω : (l : ℝ) < |X n ω|) ↦
      show (k : ℝ) < |X n ω| from lt_of_le_of_lt (Nat.cast_le.mpr hkl) hω
  · intro n
    have hu : UniformIntegrable (fun _ : Unit ↦ X n) 1 (μ n) :=
      uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.mpr (hint n))
    have ht := (uniformIntegrable_iff_tendsto_strict_tail (fun _ : Unit ↦ hX n)).mp hu
    simpa only [iSup_const, Function.comp_def] using ht.comp tendsto_natCast_atTop_atTop

end MeasureTheory
