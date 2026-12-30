/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results ([kallenberg2021], 18.4: completeness of 𝓜²)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SquareIntegrable`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Auxiliary lemmas -/

omit [IsProbabilityMeasure P] in
/-- If a function is almost surely equal to a function strongly measurable with respect to a member
of a complete filtration, then it is itself strongly measurable with respect to that member. -/
private lemma stronglyMeasurable_of_ae_eq_filtration (h𝓕 : 𝓕.IsCompleteFor P)
    {f g : Ω → ℝ} {t : ℝ≥0} (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have hnull : P {ω | f ω ≠ g ω} = 0 := ae_iff.1 h
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ hnull
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hnull)
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

omit [IsProbabilityMeasure P] in
/-- The difference of two `L²`-bounded continuous martingales is again one. -/
private lemma isL2BoundedContinuousMartingale_sub {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M)
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N) :
    IsL2BoundedContinuousMartingale 𝓕 P (fun t ω ↦ M t ω - N t ω) where
  martingale := hM.martingale.sub hN.martingale
  continuous := by
    filter_upwards [hM.continuous, hN.continuous] with ω h1 h2
    exact h1.sub h2
  zero := by
    filter_upwards [hM.zero, hN.zero] with ω h1 h2
    simp [h1, h2]
  bounded := by
    refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.add_lt_top.2 ⟨hM.bounded, hN.bounded⟩)
    have hsub : eLpNorm (fun ω ↦ M t ω - N t ω) 2 P ≤
        eLpNorm (M t) 2 P + eLpNorm (-N t) 2 P := by
      have heq : (fun ω ↦ M t ω - N t ω) = fun ω ↦ M t ω + (-N t) ω := by
        funext ω
        change M t ω - N t ω = M t ω + -(N t ω)
        ring
      rw [heq]
      exact eLpNorm_add_le (by norm_num)
    calc eLpNorm (fun ω ↦ M t ω - N t ω) 2 P
        ≤ eLpNorm (M t) 2 P + eLpNorm (-N t) 2 P := hsub
      _ = eLpNorm (M t) 2 P + eLpNorm (N t) 2 P := by rw [eLpNorm_neg]
      _ ≤ (⨆ t, eLpNorm (M t) 2 P) + (⨆ t, eLpNorm (N t) 2 P) :=
            add_le_add (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) (le_iSup (fun t ↦ eLpNorm (N t) 2 P) t)

/-- The total supremum of the difference of two martingales of `𝓜²` is controlled by `2` times the
`L²` norm of the difference of their terminal variables. -/
private lemma eLpNorm_totalSup_sub_le_two_mul {M N : ℝ≥0 → Ω → ℝ} {ξ η : Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M)
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω)))
    (hη : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (η ω))) :
    eLpNorm (totalSup fun t ω ↦ M t ω - N t ω) 2 P ≤
      2 * eLpNorm (fun ω ↦ ξ ω - η ω) 2 P := by
  refine eLpNorm_totalSup_le_two_mul (isL2BoundedContinuousMartingale_sub hM hN) ?_
  filter_upwards [hξ, hη] with ω h1 h2
  simpa [Pi.sub_apply] using h1.sub h2

/-- An almost sure limit of an `L²`-bounded continuous martingale belongs to `L²`. -/
private lemma memLp_of_ae_tendsto_of_isL2BoundedContinuousMartingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    MemLp ξ 2 P := by
  obtain ⟨η, hη_mem, hη_ae, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale hM
  have hξη : ξ =ᵐ[P] η := by
    filter_upwards [hξ, hη_ae] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  exact (memLp_congr_ae hξη).2 hη_mem

omit [IsProbabilityMeasure P] in
/-- Cauchy terminal variables admit a limit in `L²`, along the whole sequence. -/
private lemma exists_limit_of_cauchy_terminal {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ n, MemLp (ξ n) 2 P)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < ε) :
    ∃ (ζ : Ω → ℝ), MemLp ζ 2 P ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
  let u : ℕ → Lp ℝ 2 P := fun n ↦ (hξ_mem n).toLp (ξ n)
  have hpair : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm ((u p.1 : Ω → ℝ) - (u p.2 : Ω → ℝ)) 2 P)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := hcauchy ε hε
    refine ⟨(K, K), fun p hp ↦ ?_⟩
    have heq : eLpNorm ((u p.1 : Ω → ℝ) - (u p.2 : Ω → ℝ)) 2 P =
        eLpNorm (fun ω ↦ ξ p.1 ω - ξ p.2 ω) 2 P := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hξ_mem p.1).coeFn_toLp, (hξ_mem p.2).coeFn_toLp] with ω h1 h2
      dsimp only [u]
      simp only [Pi.sub_apply, h1, h2]
    rw [heq]
    exact (hK p.1 hp.1 p.2 hp.2).le
  have hcs : CauchySeq u :=
    (MeasureTheory.Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm u).2 hpair
  obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hcs
  let ζ : Ω → ℝ := (uLim : Ω → ℝ)
  have hζ_mem : MemLp ζ 2 P := Lp.memLp uLim
  have huLp : Tendsto (fun n ↦ eLpNorm ((u n : Ω → ℝ) - ζ) 2 P) atTop (𝓝 0) := by
    have huLim' : Tendsto u atTop (𝓝 ((Lp.memLp uLim).toLp ζ)) := by
      rwa [MeasureTheory.Lp.toLp_coeFn]
    exact (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm u ζ (Lp.memLp uLim)).1 huLim'
  have hξζ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
    refine huLp.congr' (Eventually.of_forall fun n ↦ ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hξ_mem n).coeFn_toLp] with ω h1
    dsimp only [u]
    simp only [Pi.sub_apply, h1]
  exact ⟨ζ, hζ_mem, hξζ⟩

omit [IsProbabilityMeasure P] in
/-- A sequence of nonnegative `ℝ≥0∞`-valued functions whose `L²` norms are bounded by `4^{-2k-1}`
is eventually bounded by `4^{-k}` almost surely, by Markov's inequality and Borel–Cantelli. -/
private lemma ae_eventually_lt_geometric_inv_four {g : ℕ → Ω → ℝ≥0∞}
    (hbound : ∀ k, eLpNorm (g k) 2 P ≤ (4 : ℝ≥0∞)⁻¹ ^ (2 * k + 1)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, g k ω < (4 : ℝ≥0∞)⁻¹ ^ k := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hr0 : r ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    norm_num
  have hrtop : r ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    norm_num
  have hrpow0 (n : ℕ) : r ^ n ≠ 0 := ENNReal.pow_ne_zero hr0 n
  have hrpowtop (n : ℕ) : r ^ n ≠ ∞ := ENNReal.pow_ne_top hrtop
  have hmarkov (k : ℕ) : P {ω | r ^ k ≤ g k ω} ≤ r ^ (2 * k + 2) := by
    have h := MeasureTheory.mul_meas_ge_le_pow_eLpNorm' P (p := 2) (by norm_num) (by norm_num)
      (f := g k) (ε := r ^ k)
    have h' : (r ^ k : ℝ≥0∞) ^ (2 : ℕ) * P {ω | r ^ k ≤ g k ω} ≤
        (eLpNorm (g k) 2 P) ^ (2 : ℕ) := by
      simpa only [enorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
    have hpow1 : (r ^ k : ℝ≥0∞) ^ (2 : ℕ) = r ^ (2 * k) := by
      rw [← pow_mul]
      congr 1
      ring
    have heLp_sq : (eLpNorm (g k) 2 P) ^ (2 : ℕ) ≤ r ^ (4 * k + 2) := by
      calc (eLpNorm (g k) 2 P) ^ (2 : ℕ)
          ≤ (r ^ (2 * k + 1)) ^ (2 : ℕ) := by
            gcongr
            exact hbound k
        _ = r ^ (4 * k + 2) := by
            rw [← pow_mul]
            congr 1
            ring
    have hkey : r ^ (2 * k) * P {ω | r ^ k ≤ g k ω} ≤ r ^ (4 * k + 2) := by
      calc r ^ (2 * k) * P {ω | r ^ k ≤ g k ω}
          = (r ^ k : ℝ≥0∞) ^ (2 : ℕ) * P {ω | r ^ k ≤ g k ω} := by rw [hpow1]
        _ ≤ (eLpNorm (g k) 2 P) ^ (2 : ℕ) := h'
        _ ≤ r ^ (4 * k + 2) := heLp_sq
    have hdecomp : r ^ (4 * k + 2) = r ^ (2 * k) * r ^ (2 * k + 2) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hdecomp] at hkey
    exact (ENNReal.mul_le_mul_iff_right (hrpow0 (2 * k)) (hrpowtop (2 * k))).1 hkey
  have hsum : ∑' k, P {ω | r ^ k ≤ g k ω} ≠ ∞ := by
    have hle : ∑' k, P {ω | r ^ k ≤ g k ω} ≤ ∑' k, r ^ (2 * k + 2) :=
      ENNReal.tsum_le_tsum hmarkov
    have hrlt : r < 1 := by
      rw [ENNReal.inv_lt_one]
      norm_num
    have hr2lt : r ^ 2 < 1 := by
      calc r ^ 2 ≤ r ^ 1 := pow_le_pow_right_of_le_one' hrlt.le (by norm_num)
        _ = r := pow_one r
        _ < 1 := hrlt
    have hfin : ∑' k, r ^ (2 * k + 2) < ∞ := by
      have hgeom : ∑' k, r ^ (2 * k + 2) = r ^ 2 * ∑' k, (r ^ 2) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext k
        rw [show 2 * k + 2 = 2 + 2 * k by ring, pow_add, pow_mul]
      rw [hgeom]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop.lt_top) (tsum_geometric_lt_top.mpr hr2lt)
    exact (lt_of_le_of_lt hle hfin).ne
  have hae := MeasureTheory.ae_eventually_notMem hsum
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with k hk
  exact not_le.1 hk

omit [IsProbabilityMeasure P] in
/-- The geometric tail `∑_{j} 4^{-(n+j)}` tends to zero. -/
private lemma tendsto_geom_tail_inv_four :
    Tendsto (fun n : ℕ => (4 : ℝ≥0∞)⁻¹ ^ n * (1 - (4 : ℝ≥0∞)⁻¹)⁻¹) atTop (𝓝 0) := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrlt
  have hc : (1 - r)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact ne_of_gt (tsub_pos_of_lt hrlt)
  have h := ENNReal.Tendsto.const_mul hpow (Or.inr hc)
  have hmul : (fun n : ℕ => (1 - r)⁻¹ * r ^ n) = fun n : ℕ => r ^ n * (1 - r)⁻¹ := by
    funext n
    rw [mul_comm]
  simpa [r, hmul] using h

omit [IsProbabilityMeasure P] in
/-- A finite geometric sum is bounded by the full infinite tail. -/
private lemma finite_geom_tail_le {n m : ℕ} :
    (∑ k ∈ Finset.Ico n m, (4 : ℝ≥0∞)⁻¹ ^ k) ≤
      (4 : ℝ≥0∞)⁻¹ ^ n * (1 - (4 : ℝ≥0∞)⁻¹)⁻¹ := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have h1 : (∑ k ∈ Finset.Ico n m, r ^ k) = ∑ j ∈ Finset.range (m - n), r ^ (n + j) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  rw [h1]
  have h2 : (∑ j ∈ Finset.range (m - n), r ^ (n + j)) ≤ ∑' j : ℕ, r ^ (n + j) :=
    ENNReal.sum_le_tsum _
  have h3 : (∑' j : ℕ, r ^ (n + j)) = r ^ n * (1 - r)⁻¹ := by
    calc (∑' j : ℕ, r ^ (n + j)) = ∑' j : ℕ, r ^ n * r ^ j := by
          congr 1
          funext j
          rw [pow_add]
      _ = r ^ n * ∑' j : ℕ, r ^ j := ENNReal.tsum_mul_left
      _ = r ^ n * (1 - r)⁻¹ := by rw [ENNReal.tsum_geometric]
  rw [h3] at h2
  exact h2

omit [IsProbabilityMeasure P] in
/-- If the increments of a sequence of processes are dominated by an eventually geometrically
decaying sequence, then the processes are uniformly Cauchy along the sequence. -/
private lemma eventual_uniform_cauchy_of_lt_geometric {X : ℕ → ℝ≥0 → ℝ}
    {Z : ℕ → Ω → ℝ≥0∞} {ω : Ω}
    (hstep : ∀ k t, ‖X (k + 1) t - X k t‖ₑ ≤ Z k ω)
    (hZlt : ∀ᶠ k in atTop, Z k ω < (4 : ℝ≥0∞)⁻¹ ^ k) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ n ≥ K, ∀ m ≥ K, ∀ t,
      edist (X n t) (X m t) < ε := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hrtop_lt : r < ∞ := (show r ≠ ∞ by rw [ENNReal.inv_ne_top]; norm_num).lt_top
  have hrc : (1 - r)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact ne_of_gt (tsub_pos_of_lt hrlt)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hZlt
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · refine ⟨K0, fun n hn m hm t => ?_⟩
    have hfin : edist (X n t) (X m t) < ∞ := by
      rcases le_total n m with hnm | hmn
      · calc edist (X n t) (X m t)
            ≤ ∑ k ∈ Finset.Ico n m, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hnm
          _ ≤ ∑ k ∈ Finset.Ico n m, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico n m, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ n * (1 - r)⁻¹ := finite_geom_tail_le
          _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop_lt) hrc.lt_top
      · rw [edist_comm]
        calc edist (X m t) (X n t)
            ≤ ∑ k ∈ Finset.Ico m n, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hmn
          _ ≤ ∑ k ∈ Finset.Ico m n, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico m n, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ m * (1 - r)⁻¹ := finite_geom_tail_le
          _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop_lt) hrc.lt_top
    exact hfin
  · obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.1 tendsto_geom_tail_inv_four (ε / 2)
      (ENNReal.div_pos hε.ne' (by norm_num))
    refine ⟨max K0 K1, fun n hn m hm t => ?_⟩
    have hn0 : K0 ≤ n := le_of_max_le_left hn
    have hn1 : K1 ≤ n := le_of_max_le_right hn
    have hm0 : K0 ≤ m := le_of_max_le_left hm
    have hm1 : K1 ≤ m := le_of_max_le_right hm
    rcases le_total n m with hnm | hmn
    · have hbound : edist (X n t) (X m t) ≤ r ^ n * (1 - r)⁻¹ := by
        calc edist (X n t) (X m t)
            ≤ ∑ k ∈ Finset.Ico n m, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hnm
          _ ≤ ∑ k ∈ Finset.Ico n m, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn0.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico n m, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn0.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ n * (1 - r)⁻¹ := finite_geom_tail_le
      have hle : r ^ n * (1 - r)⁻¹ ≤ ε / 2 := hK1 n hn1
      exact lt_of_le_of_lt (hbound.trans hle) (ENNReal.half_lt_self hε.ne' hεtop)
    · rw [edist_comm]
      have hbound : edist (X m t) (X n t) ≤ r ^ m * (1 - r)⁻¹ := by
        calc edist (X m t) (X n t)
            ≤ ∑ k ∈ Finset.Ico m n, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hmn
          _ ≤ ∑ k ∈ Finset.Ico m n, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm0.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico m n, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm0.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ m * (1 - r)⁻¹ := finite_geom_tail_le
      have hle : r ^ m * (1 - r)⁻¹ ≤ ε / 2 := hK1 m hm1
      exact lt_of_le_of_lt (hbound.trans hle) (ENNReal.half_lt_self hε.ne' hεtop)

omit [IsProbabilityMeasure P] in
/-- Pointwise convergence to a limit together with the geometric Cauchy estimate yields uniform
convergence. -/
private lemma tendstoUniformly_of_eventual_lt_geometric {X : ℕ → ℝ≥0 → ℝ}
    {Z : ℕ → Ω → ℝ≥0∞} {ω : Ω} {N : ℝ≥0 → ℝ}
    (hstep : ∀ k t, ‖X (k + 1) t - X k t‖ₑ ≤ Z k ω)
    (hZlt : ∀ᶠ k in atTop, Z k ω < (4 : ℝ≥0∞)⁻¹ ^ k)
    (hN : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (N t))) :
    TendstoUniformly X N atTop := by
  rw [EMetric.tendstoUniformly_iff]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · obtain ⟨K, hK⟩ := eventual_uniform_cauchy_of_lt_geometric hstep hZlt 1 zero_lt_one
    filter_upwards [eventually_ge_atTop K] with n hn t
    have hlim : Tendsto (fun m => edist (X m t) (X n t)) atTop (𝓝 (edist (N t) (X n t))) :=
      (hN t).edist tendsto_const_nhds
    have hev : ∀ᶠ m in atTop, edist (X m t) (X n t) < 1 := by
      filter_upwards [eventually_ge_atTop K] with m hm
      rw [edist_comm]
      exact hK n hn m hm t
    have hle : edist (N t) (X n t) ≤ 1 :=
      le_of_tendsto hlim (hev.mono fun _ hm => hm.le)
    exact hle.trans_lt ENNReal.one_lt_top
  · have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨K, hK⟩ := eventual_uniform_cauchy_of_lt_geometric hstep hZlt (ε / 2) hhalfpos
    filter_upwards [eventually_ge_atTop K] with n hn t
    have hlim : Tendsto (fun m => edist (X m t) (X n t)) atTop (𝓝 (edist (N t) (X n t))) :=
      (hN t).edist tendsto_const_nhds
    have hev : ∀ᶠ m in atTop, edist (X m t) (X n t) < ε / 2 := by
      filter_upwards [eventually_ge_atTop K] with m hm
      rw [edist_comm]
      exact hK n hn m hm t
    have hle : edist (N t) (X n t) ≤ ε / 2 :=
      le_of_tendsto hlim (hev.mono fun _ hm => hm.le)
    exact lt_of_le_of_lt hle (ENNReal.half_lt_self hε.ne' hεtop)

/-- [kallenberg2021], Lemma 18.4: if the terminal variables of a sequence of martingales in `𝓜²`
converge in `L²` to `ζ`, then there is a martingale `N` in `𝓜²` with terminal variable `ζ`, and
the maximal functions of `M n - N` converge to `0` in `L²`. -/
theorem exists_mem_of_eLpNorm_tendsto (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsL2BoundedContinuousMartingale 𝓕 P (M n))
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω) atTop (𝓝 (ξ n ω)))
    {ζ : Ω → ℝ} (hζ : MemLp ζ 2 P)
    (hξζ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0)) :
    ∃ (N : ℝ≥0 → Ω → ℝ), IsL2BoundedContinuousMartingale 𝓕 P N ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω))) ∧
        Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P) atTop (𝓝 0) := by
  classical
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrpos : 0 < r := ENNReal.inv_pos.mpr (by norm_num)
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hchoose (k : ℕ) : ∃ Nidx : ℕ, ∀ n ≥ Nidx,
      eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P ≤ r ^ (2 * k + 2) :=
    ENNReal.tendsto_atTop_zero.mp hξζ (r ^ (2 * k + 2)) (ENNReal.pow_pos hrpos _)
  choose Nidx hNidx using hchoose
  let φ : ℕ → ℕ := Nat.rec (Nidx 0) (fun k prev ↦ max (prev + 1) (Nidx (k + 1)))
  have hφ_bound (k : ℕ) : eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P ≤ r ^ (2 * k + 2) := by
    cases k with
    | zero => exact hNidx 0 (φ 0) le_rfl
    | succ k => exact hNidx (k + 1) (φ (k + 1)) (le_max_right _ _)
  have hφ_succ (k : ℕ) : φ k < φ (k + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  let X : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ M (φ k) t ω
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ X (k + 1) t ω - X k t ω
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ totalSup (D k) ω
  have hstep : ∀ k t ω, ‖X (k + 1) t ω - X k t ω‖ₑ ≤ Z k ω := by
    intro k t ω
    simpa [Z, D, totalSup] using le_iSup (fun s ↦ ‖D k s ω‖ₑ) t
  have hDmart (k : ℕ) : IsL2BoundedContinuousMartingale 𝓕 P (D k) := by
    have h := isL2BoundedContinuousMartingale_sub (hM (φ (k + 1))) (hM (φ k))
    simpa [D, X] using h
  have hDterm (k : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ D k t ω) atTop
      (𝓝 (ξ (φ (k + 1)) ω - ξ (φ k) ω)) := by
    filter_upwards [hξ (φ (k + 1)), hξ (φ k)] with ω h1 h2
    simpa [D, X] using h1.sub h2
  have hgeom_arith (k : ℕ) :
      (2 : ℝ≥0∞) * (r ^ (2 * k + 4) + r ^ (2 * k + 2)) ≤ r ^ (2 * k + 1) := by
    have hr4 : (4 : ℝ≥0∞) * r = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hr_le : r ≤ 1 := by
      rw [← hr4]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    have hle : r ^ (2 * k + 4) ≤ r ^ (2 * k + 2) :=
      pow_le_pow_right_of_le_one' hr_le (by omega)
    calc (2 : ℝ≥0∞) * (r ^ (2 * k + 4) + r ^ (2 * k + 2))
        ≤ 2 * (r ^ (2 * k + 2) + r ^ (2 * k + 2)) := by gcongr
      _ = 2 * (2 * r ^ (2 * k + 2)) := by
          congr 1
          exact (two_mul _).symm
      _ = 4 * r ^ (2 * k + 2) := by
          rw [← mul_assoc]
          congr 1
          norm_num
      _ = r ^ (2 * k + 1) := by
          have hpow : r ^ (2 * k + 2) = r * r ^ (2 * k + 1) := by
            have hk : 2 * k + 2 = (2 * k + 1) + 1 := by omega
            rw [hk, pow_succ']
          calc (4 : ℝ≥0∞) * r ^ (2 * k + 2)
              = (4 : ℝ≥0∞) * (r * r ^ (2 * k + 1)) := by rw [hpow]
            _ = (4 : ℝ≥0∞) * r * r ^ (2 * k + 1) := by rw [← mul_assoc]
            _ = r ^ (2 * k + 1) := by rw [hr4, one_mul]
  have hZ_bound (k : ℕ) : eLpNorm (Z k) 2 P ≤ r ^ (2 * k + 1) := by
    have hsup := eLpNorm_totalSup_le_two_mul (hDmart k) (hDterm k)
    have htri : eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P ≤
        r ^ (2 * (k + 1) + 2) + r ^ (2 * k + 2) := by
      have hadd := eLpNorm_add_le (p := 2) (μ := P)
        (f := fun ω ↦ ξ (φ (k + 1)) ω - ζ ω)
        (g := fun ω ↦ ζ ω - ξ (φ k) ω) (by norm_num)
      have hsum : ((fun ω ↦ ξ (φ (k + 1)) ω - ζ ω) +
          (fun ω ↦ ζ ω - ξ (φ k) ω)) = fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω := by
        funext ω
        simp only [Pi.add_apply]
        ring
      have hneg : eLpNorm (fun ω ↦ ζ ω - ξ (φ k) ω) 2 P =
          eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P := by
        have hnegfun : (fun ω ↦ ζ ω - ξ (φ k) ω) =
            -(fun ω ↦ ξ (φ k) ω - ζ ω) := by
          funext ω
          simp only [Pi.neg_apply]
          ring
        rw [hnegfun, eLpNorm_neg]
      rw [hsum, hneg] at hadd
      exact hadd.trans (add_le_add (hφ_bound (k + 1)) (hφ_bound k))
    calc eLpNorm (Z k) 2 P
        ≤ 2 * eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P := hsup
      _ ≤ 2 * (r ^ (2 * (k + 1) + 2) + r ^ (2 * k + 2)) := by gcongr
      _ = 2 * (r ^ (2 * k + 4) + r ^ (2 * k + 2)) := by
          rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
      _ ≤ r ^ (2 * k + 1) := hgeom_arith k
  have hZlt_ae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Z k ω < r ^ k := by
    refine ae_eventually_lt_geometric_inv_four (P := P) (g := Z) ?_
    intro k
    exact hZ_bound k
  have hξmem (n : ℕ) : MemLp (ξ n) 2 P :=
    memLp_of_ae_tendsto_of_isL2BoundedContinuousMartingale (hM n) (hξ n)
  have hξ_enorm_ae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖ξ (φ k) ω - ζ ω‖ₑ < r ^ k := by
    refine ae_eventually_lt_geometric_inv_four (P := P)
      (g := fun k ω ↦ ‖ξ (φ k) ω - ζ ω‖ₑ) ?_
    intro k
    have hle_pow : r ^ (2 * k + 2) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_right_of_le_one' hrlt.le (by omega)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ξ (φ k) ω - ζ ω) P :=
      ((hξmem (φ k)).sub hζ).aestronglyMeasurable
    calc eLpNorm (fun ω ↦ ‖ξ (φ k) ω - ζ ω‖ₑ) 2 P
        = eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P :=
            eLpNorm_enorm (fun ω ↦ ξ (φ k) ω - ζ ω) hmeas
      _ ≤ r ^ (2 * k + 2) := hφ_bound k
      _ ≤ r ^ (2 * k + 1) := hle_pow
  have hξ_phi_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ξ (φ k) ω) atTop (𝓝 (ζ ω)) := by
    filter_upwards [hξ_enorm_ae] with ω hω
    refine EMetric.tendsto_atTop.2 ?_
    intro ε hε
    have hpowsmall : ∀ᶠ k in atTop, r ^ k < ε :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrlt).eventually (Iio_mem_nhds hε)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hω.and hpowsmall)
    refine ⟨K, fun k hk => ?_⟩
    have hk1 : ‖ξ (φ k) ω - ζ ω‖ₑ < r ^ k := (hK k hk).1
    have hk2 : r ^ k < ε := (hK k hk).2
    have hdist : edist (ξ (φ k) ω) (ζ ω) = ‖ξ (φ k) ω - ζ ω‖ₑ := rfl
    rw [hdist]
    exact lt_trans hk1 hk2
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if h : ∃ l : ℝ, Tendsto (fun k ↦ X k t ω) atTop (𝓝 l) then h.choose else 0
  have hNlim_of_good {ω : Ω} (hω : ∀ᶠ k in atTop, Z k ω < r ^ k) :
      ∀ t, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (N t ω)) := by
    intro t
    have huc := eventual_uniform_cauchy_of_lt_geometric (X := fun k t' ↦ X k t' ω) (Z := Z) (ω := ω)
      (fun k t' ↦ hstep k t' ω) hω
    have hex : ∃ l : ℝ, Tendsto (fun k ↦ X k t ω) atTop (𝓝 l) := by
      refine cauchySeq_tendsto_of_complete ?_
      rw [EMetric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := huc ε hε
      exact ⟨K, fun m hm n hn ↦ hK m hm n hn t⟩
    simp only [N]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hNlim_ae : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [hZlt_ae] with ω hω
    exact hNlim_of_good hω
  have hpath_cont_ae : ∀ᵐ ω ∂P, ∀ k, Continuous fun t ↦ X k t ω :=
    ae_all_iff.2 fun k ↦ by simpa [X] using (hM (φ k)).continuous
  have hpath_zero_ae : ∀ᵐ ω ∂P, ∀ k, X k 0 ω = 0 :=
    ae_all_iff.2 fun k ↦ by simpa [X] using (hM (φ k)).zero
  have hpath_term_ae : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun t ↦ X k t ω) atTop (𝓝 (ξ (φ k) ω)) :=
    ae_all_iff.2 fun k ↦ by simpa [X] using hξ (φ k)
  have hN_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω := by
    filter_upwards [hZlt_ae, hpath_cont_ae] with ω hZω hcontω
    have hunif : TendstoUniformly (fun k t' ↦ X k t' ω) (fun t ↦ N t ω) atTop :=
      tendstoUniformly_of_eventual_lt_geometric (fun k t' ↦ hstep k t' ω) hZω (hNlim_of_good hZω)
    exact hunif.continuous (Frequently.of_forall fun k ↦ hcontω k)
  have hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0 := by
    filter_upwards [hNlim_ae, hpath_zero_ae] with ω hlim hzero
    have h0lim := hlim 0
    have hconst : (fun k ↦ X k 0 ω) = fun _ ↦ (0 : ℝ) := funext hzero
    rw [hconst] at h0lim
    exact tendsto_nhds_unique h0lim tendsto_const_nhds
  have hN_cond (t : ℝ≥0) : N t =ᵐ[P] P[ζ | 𝓕 t] := by
    have hM_measure : TendstoInMeasure P (fun k ↦ M (φ k) t) atTop (N t) := by
      refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) ?_
      · exact (((hM (φ k)).martingale.stronglyMeasurable t).mono (𝓕.le t)).aestronglyMeasurable
      · filter_upwards [hNlim_ae] with ω hω
        exact hω t
    have hφ_tend : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
    have hξ_diff_phi : Tendsto (fun k ↦ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P) atTop (𝓝 0) :=
      hξζ.comp hφ_tend
    have hcond_L1 : Tendsto
        (fun k ↦ eLpNorm (P[ξ (φ k) | 𝓕 t] - P[ζ | 𝓕 t]) 1 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_diff_phi
        (fun _ ↦ zero_le) (fun k ↦ ?_)
      calc eLpNorm (P[ξ (φ k) | 𝓕 t] - P[ζ | 𝓕 t]) 1 P
          = eLpNorm (P[fun ω ↦ ξ (φ k) ω - ζ ω | 𝓕 t]) 1 P := by
              refine eLpNorm_congr_ae ?_
              exact (condExp_sub ((hξmem (φ k)).integrable (by norm_num))
                (hζ.integrable (by norm_num)) (𝓕 t)).symm
        _ ≤ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 1 P :=
              eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) _ le_rfl
        _ ≤ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P :=
              eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have hcond_measure : TendstoInMeasure P (fun k ↦ P[ξ (φ k) | 𝓕 t]) atTop (P[ζ | 𝓕 t]) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) hcond_L1
    have hM_eq_cond (k : ℕ) : M (φ k) t =ᵐ[P] P[ξ (φ k) | 𝓕 t] :=
      IsL2BoundedContinuousMartingale.condExp_eq (hM (φ k)) (hξ (φ k)) t
    have hM_measure_cond : TendstoInMeasure P (fun k ↦ M (φ k) t) atTop (P[ζ | 𝓕 t]) :=
      hcond_measure.congr (fun k ↦ (hM_eq_cond k).symm) EventuallyEq.rfl
    exact tendstoInMeasure_ae_unique hM_measure hM_measure_cond
  have hN_strong (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (N t) :=
    stronglyMeasurable_of_ae_eq_filtration h𝓕
      (stronglyMeasurable_condExp (μ := P) (m := 𝓕 t) (f := ζ)) (hN_cond t).symm
  have hN_mart : Martingale N 𝓕 P :=
    (martingale_condExp ζ 𝓕 P).congr hN_strong fun t ↦ (hN_cond t).symm
  have hN_bounded : (⨆ t, eLpNorm (N t) 2 P) < ∞ := by
    have hle (t : ℝ≥0) : eLpNorm (N t) 2 P ≤ eLpNorm ζ 2 P := by
      calc eLpNorm (N t) 2 P
          = eLpNorm (P[ζ | 𝓕 t]) 2 P := eLpNorm_congr_ae (hN_cond t)
        _ ≤ eLpNorm ζ 2 P := eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) ζ (by norm_num)
    exact lt_of_le_of_lt (iSup_le hle) hζ.eLpNorm_lt_top
  have hN_terminal : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω)) := by
    filter_upwards [hZlt_ae, hpath_term_ae, hξ_phi_conv] with ω hZω htermω hξω
    have hunif : TendstoUniformly (fun k t' ↦ X k t' ω) (fun t ↦ N t ω) atTop :=
      tendstoUniformly_of_eventual_lt_geometric (fun k t' ↦ hstep k t' ω) hZω (hNlim_of_good hZω)
    have hfinite : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
        ∃ K, ∀ t ≥ K, edist (N t ω) (ζ ω) < ε := by
      intro ε hε hεtop
      have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      have hqpos : 0 < (ε / 2) / 2 := ENNReal.div_pos hhalfpos.ne' (by norm_num)
      have hunif_ev : ∀ᶠ k in atTop, ∀ t, edist (N t ω) (X k t ω) < ε / 2 :=
        (EMetric.tendstoUniformly_iff.1 hunif) (ε / 2) hhalfpos
      have hξ_edist : Tendsto (fun k ↦ edist (ξ (φ k) ω) (ζ ω)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ ↦ ζ ω) atTop (𝓝 (ζ ω)) := tendsto_const_nhds
        simpa using hξω.edist hconst
      have hξ_ev : ∀ᶠ k in atTop, edist (ξ (φ k) ω) (ζ ω) < (ε / 2) / 2 :=
        hξ_edist.eventually (Iio_mem_nhds hqpos)
      obtain ⟨k0, hk0⟩ := (hunif_ev.and hξ_ev).exists
      have hk0u : ∀ t, edist (N t ω) (X k0 t ω) < ε / 2 := hk0.1
      have hk0ξ : edist (ξ (φ k0) ω) (ζ ω) < (ε / 2) / 2 := hk0.2
      have ht_edist : Tendsto (fun t ↦ edist (X k0 t ω) (ξ (φ k0) ω)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℝ≥0 ↦ ξ (φ k0) ω) atTop (𝓝 (ξ (φ k0) ω)) :=
          tendsto_const_nhds
        simpa using (htermω k0).edist hconst
      have ht_ev : ∀ᶠ t in atTop, edist (X k0 t ω) (ξ (φ k0) ω) < (ε / 2) / 2 :=
        ht_edist.eventually (Iio_mem_nhds hqpos)
      obtain ⟨K, hK⟩ := eventually_atTop.1 ht_ev
      refine ⟨K, fun t ht ↦ ?_⟩
      have h2 : edist (X k0 t ω) (ξ (φ k0) ω) < (ε / 2) / 2 := hK t ht
      have h23 : edist (X k0 t ω) (ζ ω) < ε / 2 := by
        calc edist (X k0 t ω) (ζ ω)
            ≤ edist (X k0 t ω) (ξ (φ k0) ω) + edist (ξ (φ k0) ω) (ζ ω) :=
              edist_triangle _ _ _
          _ < (ε / 2) / 2 + (ε / 2) / 2 := ENNReal.add_lt_add h2 hk0ξ
          _ = ε / 2 := ENNReal.add_halves (ε / 2)
      calc edist (N t ω) (ζ ω)
          ≤ edist (N t ω) (X k0 t ω) + edist (X k0 t ω) (ζ ω) := edist_triangle _ _ _
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk0u t) h23
        _ = ε := ENNReal.add_halves ε
    refine EMetric.tendsto_atTop.2 ?_
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · obtain ⟨K, hK⟩ := hfinite 1 zero_lt_one ENNReal.one_ne_top
      exact ⟨K, fun t ht ↦ lt_trans (hK t ht) ENNReal.one_lt_top⟩
    · obtain ⟨K, hK⟩ := hfinite ε hε hεtop
      exact ⟨K, hK⟩
  have hN : IsL2BoundedContinuousMartingale 𝓕 P N :=
    ⟨hN_mart, hN_cont, hN_zero, hN_bounded⟩
  have htotal : Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P)
      atTop (𝓝 0) := by
    have hdouble : Tendsto (fun n ↦ (2 : ℝ≥0∞) *
        eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hξζ
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdouble
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    exact eLpNorm_totalSup_sub_le_two_mul (hM n) hN (hξ n) hN_terminal
  exact ⟨N, hN, hN_terminal, htotal⟩

/-- [kallenberg2021], Lemma 18.4, for processes: if `M n` is a sequence in `𝓜²` whose terminal
variables `ξ n` form a Cauchy sequence in `L²`, then there is `N` in `𝓜²`, with terminal variable
`ζ`, such that `‖ξ n - ζ‖₂ → 0` and `‖(M n - N)*‖₂ → 0`. -/
theorem exists_tendsto_of_cauchy_terminal [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsL2BoundedContinuousMartingale 𝓕 P (M n))
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω) atTop (𝓝 (ξ n ω)))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < ε) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ), IsL2BoundedContinuousMartingale 𝓕 P N ∧ MemLp ζ 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω))) ∧
        Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P) atTop (𝓝 0) := by
  have hξmem (n : ℕ) : MemLp (ξ n) 2 P :=
    memLp_of_ae_tendsto_of_isL2BoundedContinuousMartingale (hM n) (hξ n)
  obtain ⟨ζ, hζmem, hξζ⟩ := exists_limit_of_cauchy_terminal hξmem hcauchy
  obtain ⟨N, hN, hNterm, htotal⟩ :=
    exists_mem_of_eLpNorm_tendsto h𝓕 hM hξ hζmem hξζ
  exact ⟨N, ζ, hN, hζmem, hNterm, hξζ, htotal⟩

/-- [kallenberg2021], Lemma 18.4: the space `𝓜²`, with the norm `‖M_∞‖₂`, is complete, and closed
in `L²`. -/
theorem isClosed_and_completeSpace_continuousMartingaleL2 [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) :
    IsClosed (continuousMartingaleL2 𝓕 P : Set (Lp ℝ 2 P)) ∧
      CompleteSpace (continuousMartingaleL2 𝓕 P) := by
  have hclosed : IsClosed (continuousMartingaleL2 𝓕 P : Set (Lp ℝ 2 P)) := by
    refine IsSeqClosed.isClosed ?_
    intro u x hu hux
    choose M hM hM_ae using hu
    have hξ : ∀ n, ∀ᵐ ω ∂P,
        Tendsto (fun t ↦ M n t ω) atTop (𝓝 ((u n : Ω → ℝ) ω)) := hM_ae
    have hpair : Tendsto
        (fun p : ℕ × ℕ ↦ eLpNorm ((u p.1 : Ω → ℝ) - (u p.2 : Ω → ℝ)) 2 P)
        atTop (𝓝 0) :=
      (MeasureTheory.Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm u).1 hux.cauchySeq
    have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K,
        eLpNorm (fun ω ↦ (u i : Ω → ℝ) ω - (u j : Ω → ℝ) ω) 2 P < ε := by
      intro ε hε
      rcases eq_or_ne ε ∞ with rfl | hεtop
      · obtain ⟨q, hq⟩ := ENNReal.tendsto_atTop_zero.mp hpair 1 zero_lt_one
        refine ⟨max q.1 q.2, fun i hi j hj ↦ ?_⟩
        have hle := hq (i, j) ⟨le_trans (le_max_left _ _) hi, le_trans (le_max_right _ _) hj⟩
        exact lt_of_le_of_lt hle ENNReal.one_lt_top
      · have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
        obtain ⟨q, hq⟩ := ENNReal.tendsto_atTop_zero.mp hpair (ε / 2) hhalfpos
        refine ⟨max q.1 q.2, fun i hi j hj ↦ ?_⟩
        have hle := hq (i, j) ⟨le_trans (le_max_left _ _) hi, le_trans (le_max_right _ _) hj⟩
        exact lt_of_le_of_lt hle (ENNReal.half_lt_self hε.ne' hεtop)
    obtain ⟨N, ζ, hN, hζ, hNterm, hξζ, -⟩ :=
      exists_tendsto_of_cauchy_terminal h𝓕 hM hξ hcauchy
    have hu_to_limit : Tendsto u atTop (𝓝 (hζ.toLp ζ)) :=
      MeasureTheory.Lp.tendsto_Lp_of_tendsto_eLpNorm ζ hζ hξζ
    have hζLp_eq : hζ.toLp ζ = x := tendsto_nhds_unique hu_to_limit hux
    have hxζ : (x : Ω → ℝ) =ᵐ[P] ζ := by
      have hcoe : (x : Ω → ℝ) = (hζ.toLp ζ : Ω → ℝ) := by rw [hζLp_eq]
      rw [hcoe]
      exact hζ.coeFn_toLp
    have hxlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 ((x : Ω → ℝ) ω)) := by
      filter_upwards [hNterm, hxζ] with ω h1 h2
      rw [← h2] at h1
      exact h1
    exact ⟨N, hN, hxlim⟩
  exact ⟨hclosed, hclosed.completeSpace_coe⟩

end Kallenberg.Internal.StochasticCalculus
