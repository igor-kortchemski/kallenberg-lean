/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.VagueTightness
public import Kallenberg.Internal.PointProcesses.FiniteKernelProductIntegral
public import Mathlib.Topology.MetricSpace.Gluing

/-! # Auxiliary results

Tightness from Laplace transforms; joint convergence of two random measures.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueConvergenceInLaw`.

A lower bound of the lower limits of the Laplace transforms gives the vague tightness
(`isVaguelyTight_of_laplace_le_liminf`), so the convergence of the Laplace transforms gives the
convergence in law (`tendstoInLawVague_of_laplace`). A pair of random measures on `S` and `T` is
treated as one random measure on the disjoint union `S ⊕ T`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Expectations of `1 - e^{-X}` -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The expectation of `1 - e^{-X}` in terms of the Laplace transform `E e^{-X}`. -/
theorem lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P = ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (X ω) ∂P) := by
  have hint : Integrable (fun ω ↦ ENNReal.expNeg (X ω)) P :=
    Integrable.of_bound (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hX).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _)
  have h1 : ∫ ω, (1 - ENNReal.expNeg (X ω)) ∂P = 1 - ∫ ω, ENNReal.expNeg (X ω) ∂P := by
    rw [integral_sub (integrable_const _) hint]
    simp
  have hint' : Integrable (fun ω ↦ 1 - ENNReal.expNeg (X ω)) P := (integrable_const _).sub hint
  rw [← h1, ofReal_integral_eq_lintegral_ofReal hint'
    (Eventually.of_forall fun ω ↦ sub_nonneg.2 (Kallenberg.Internal.PointProcesses.expNeg_le_one _))]
  exact lintegral_congr fun ω ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal _

/-- If `X_k → 0` almost surely, then `E (1 - e^{-X_k}) → 0`. -/
theorem tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k))
    (h : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X k ω) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (X k ω) ∂P) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun k ω ↦ ENNReal.oneSubExpNeg (X k ω)) (f := fun _ ↦ 0)
    (fun _ ↦ 1) (fun k ↦ Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp (hX k))
    (fun k ↦ Eventually.of_forall fun ω ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _) (by simp)
    (h.mono fun ω hω ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ ↦ zero_le)
      fun _ ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_self _)
  simpa using h1

/-- The function `1 - e^{-x}` is countably subadditive. -/
theorem oneSubExpNeg_tsum_le (x : ℕ → ℝ≥0∞) : ENNReal.oneSubExpNeg (∑' k, x k) ≤ ∑' k, ENNReal.oneSubExpNeg (x k) := by
  rw [ENNReal.tsum_eq_iSup_nat, Kallenberg.Internal.PointProcesses.oneSubExpNeg_iSup
    (fun a b hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab))]
  refine iSup_le fun n ↦ le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
  induction n with
  | zero => simp [Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (Kallenberg.Internal.PointProcesses.oneSubExpNeg_add_le _ _).trans (by gcongr)

/-- The bound `min (2 x) 1 ≤ (4 / c) (1 - e^{-c x})` for `0 < c ≤ 1`. -/
private lemma min_two_mul_le {c : ℝ≥0} (hc : 0 < c) (hc1 : c ≤ 1) (x : ℝ≥0∞) :
    min (2 * x) 1 ≤ 4 / c * ENNReal.oneSubExpNeg (c * x) := by
  have h0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
  have ht : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hc1' : (c : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.2 hc1
  have h1 : c * min (2 * x) 1 ≤ 4 * ENNReal.oneSubExpNeg (c * x) := by
    calc c * min (2 * x) 1 ≤ 2 * min (c * x) 1 := by
          rcases le_total (c * x) 1 with h | h
          · rw [min_eq_left h, mul_left_comm]
            gcongr
            exact min_le_left _ _
          · rw [min_eq_right h]
            calc c * min (2 * x) 1 ≤ 1 * 1 := by gcongr; exact min_le_right _ _
              _ ≤ 2 * 1 := by gcongr; exact one_le_two
      _ ≤ 2 * (2 * ENNReal.oneSubExpNeg (c * x)) := by
          gcongr
          exact Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg _
      _ = 4 * ENNReal.oneSubExpNeg (c * x) := by rw [← mul_assoc]; norm_num
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), mul_comm]
  exact h1

end Scalar

/-! ### Tightness from the Laplace transforms -/

section LaplaceTight

/-- The product of a test function with a constant is a test function. -/
theorem isVagueTestFunction_const_mul {S : Type*} [TopologicalSpace S] [Bornology S] (c : ℝ≥0) {f : S → ℝ≥0}
    (hf : IsVagueTestFunction f) : IsVagueTestFunction fun s ↦ c * f s where
  continuous := continuous_const.mul hf.continuous
  exists_le := by
    obtain ⟨C, hC⟩ := hf.exists_le
    exact ⟨c * C, fun s ↦ by gcongr; exact hC s⟩
  isBounded_support := hf.isBounded_support.subset (Function.support_mul_subset_right _ _)

/-- The integral of a continuous function for a random measure is measurable. -/
theorem measurable_lintegral_of_isRandomMeasure {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P) {f : S → ℝ≥0}
    (hf : Continuous f) : Measurable fun ω ↦ ∫⁻ s, f s ∂ξ ω :=
  (Measure.measurable_lintegral hf.measurable.coe_nnreal_ennreal).comp hξ.measurable

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- If `E e^{-Y} ≤ liminf_n E e^{-X_n}`, then every strict upper bound of `E (1 - e^{-Y})` is one of
`E (1 - e^{-X_n})` for large `n`. -/
private lemma eventually_lintegral_oneSubExpNeg_lt {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (hY : Measurable Y)
    (h : ∫ ω, ENNReal.expNeg (Y ω) ∂P' ≤ liminf (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P n) atTop) {ε : ℝ≥0∞}
    (hε : ∫⁻ ω, ENNReal.oneSubExpNeg (Y ω) ∂P' < ε) :
    ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.oneSubExpNeg (X n ω) ∂P n < ε := by
  rw [lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral hY] at hε
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (1 - x) := ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
  have hev : ∀ᶠ x in 𝓝[<] (∫ ω, ENNReal.expNeg (Y ω) ∂P'), ENNReal.ofReal (1 - x) < ε :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds hε))
  obtain ⟨L, hL, hlt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hbdd : IsBoundedUnder (· ≥ ·) atTop fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P n :=
    isBoundedUnder_of ⟨0, fun n ↦ integral_nonneg fun ω ↦ Kallenberg.Internal.PointProcesses.expNeg_nonneg _⟩
  filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt h) hbdd] with n hn
  rw [lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral (hX n)]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hL

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- Vague tightness from the Laplace transforms: if `E e^{-M ζ g} ≤ liminf_n E e^{-η_n g}` for every
test function `g ≤ c`, where `c > 0` and `M < ∞` are constants and `ζ` is a random measure, then the
sequence `(η_n)` is vaguely tight. The measures `η_n` and `ζ` may be defined on different
probability spaces. -/
theorem isVaguelyTight_of_laplace_le_liminf {η : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hη : ∀ n, IsRandomMeasure (η n) (P n)) (hζ : IsRandomMeasure ζ P') {c : ℝ≥0} (hc : 0 < c) (M : ℝ≥0)
    (h : ∀ g : S → ℝ≥0, IsVagueTestFunction g → (∀ s, g s ≤ c) →
      ∫ ω, ENNReal.expNeg (M * ∫⁻ s, g s ∂ζ ω) ∂P' ≤
        liminf (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η n ω) ∂P n) atTop) :
    IsVaguelyTight η P := by
  classical
  wlog hc1 : c ≤ 1 generalizing c
  · exact this one_pos (fun g hg hg1 ↦ h g hg fun s ↦ (hg1 s).trans (not_le.1 hc1).le) le_rfl
  rw [isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hη]
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have h0 : ∀ (μ : Measure S) (B : Set S), μ B = 0 := fun μ B ↦ Measure.apply_eq_zero_of_isEmpty _ _
    refine ⟨fun B _ _ ↦ by simp [h0], fun B _ _ ↦ ?_⟩
    exact le_antisymm (iInf₂_le_of_le ∅ isCompact_empty (by simp [h0])) zero_le
  have hrad : ∀ B : Set S, Bornology.IsBounded B → ∃ N : ℕ, B ⊆ Metric.closedBall x₀ (N : ℝ) := by
    intro B hB
    obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
    obtain ⟨N, hN⟩ := exists_nat_ge R
    exact ⟨N, hR.trans (Metric.closedBall_subset_closedBall hN)⟩
  have hsmul : ∀ (a : ℝ≥0) {f : S → ℝ≥0}, Continuous f → ∀ μ : Measure S,
      ∫⁻ s, ((a * f s : ℝ≥0) : ℝ≥0∞) ∂μ = a * ∫⁻ s, f s ∂μ := by
    intro a f hf μ
    simp_rw [ENNReal.coe_mul]
    exact lintegral_const_mul _ hf.measurable.coe_nnreal_ennreal
  -- the main estimate: along test functions whose integrals tend to `0`, the bounds hold for all large `n`
  have hmain : ∀ g : ℕ → S → ℝ≥0, (∀ k, IsVagueTestFunction (g k)) → (∀ k s, g k s ≤ c) →
      (∀ μ : Measure S, μ.IsBoundedlyFinite → Tendsto (fun k ↦ ∫⁻ s, g k s ∂μ) atTop (𝓝 0)) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, g k s ∂η n ω) ∂P n < ε := by
    intro g hg hgc hlim ε hε
    have hmeas : ∀ k, Measurable fun ω ↦ (M : ℝ≥0∞) * ∫⁻ s, g k s ∂ζ ω := fun k ↦
      (measurable_lintegral_of_isRandomMeasure hζ (hg k).continuous).const_mul _
    have ht := tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero (P := P') hmeas (hζ.ae_isBoundedlyFinite.mono fun ω hω ↦ by
      simpa using ENNReal.Tendsto.const_mul (hlim _ hω) (Or.inr (ENNReal.coe_ne_top (r := M))))
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨k, eventually_lintegral_oneSubExpNeg_lt (fun n ↦ measurable_lintegral_of_isRandomMeasure (hη n) (hg k).continuous)
      (hmeas k) (h _ (hg k) (hgc k)) hk⟩
  refine ⟨fun B _ hb ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun B _ hb ↦ ?_⟩
  · -- the masses
    obtain ⟨N, hN⟩ := hrad B hb
    have hχ := isVagueTestFunction_radialCutoff x₀ N
    let t : ℕ → ℝ≥0 := fun k ↦ c * ((k : ℝ≥0) + 1)⁻¹
    have ht1 : ∀ k, t k ≤ c := fun k ↦ mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ (by simp))
    have ht0 : ∀ k, 0 < t k := fun k ↦ mul_pos hc (by positivity)
    have htlim : Tendsto (fun k ↦ (t k : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      have h2 := h1.const_mul c
      rw [mul_zero] at h2
      exact ENNReal.tendsto_coe.2 h2
    have hX : ∀ n, Measurable fun ω ↦ ∫⁻ s, radialCutoff x₀ N s ∂η n ω := fun n ↦
      measurable_lintegral_of_isRandomMeasure (hη n) hχ.continuous
    have hscalar := exists_forall_measure_gt_le_of_limsup_oneSubExpNeg (P := P) hX
      (fun n ↦ (hη n).ae_isBoundedlyFinite.mono fun ω hω ↦ (lintegral_lt_top_of_isVagueTestFunction hχ hω).ne) (by
        intro δ hδ
        obtain ⟨k, hk⟩ := hmain (fun k s ↦ t k * radialCutoff x₀ N s) (fun k ↦ isVagueTestFunction_const_mul _ hχ)
          (fun k s ↦ (mul_le_of_le_one_right zero_le (radialCutoff_le_one x₀ N s)).trans (ht1 k))
          (fun μ hμ ↦ by
            simp_rw [hsmul _ hχ.continuous]
            simpa using ENNReal.Tendsto.mul_const htlim
              (Or.inr (lintegral_lt_top_of_isVagueTestFunction hχ hμ).ne))
          (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ))
        refine ⟨t k, ht0 k, lt_of_le_of_lt (limsup_le_of_le ?_ (hk.mono fun n hn ↦ ?_))
          ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ))⟩
        · isBoundedDefault
        · simp_rw [hsmul _ hχ.continuous] at hn
          rw [ENNReal.ofReal_coe_nnreal]
          exact hn.le)
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | hεt
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, (ENNReal.ofReal_toReal hεt).le⟩
    obtain ⟨R, hRt, hR⟩ := hscalar δ hδ
    filter_upwards [eventually_ge_atTop R.toNNReal] with r hr
    refine iSup_le fun n ↦ (measure_mono fun ω hω ↦ ?_).trans ((hR n).trans hδε)
    have hle : η n ω B ≤ ∫⁻ s, radialCutoff x₀ N s ∂η n ω := by
      calc η n ω B ≤ (η n ω).restrict (Metric.closedBall x₀ N) Set.univ := by
            rw [Measure.restrict_apply_univ]
            exact measure_mono hN
        _ ≤ (η n ω).withDensity (fun s ↦ (radialCutoff x₀ N s : ℝ≥0∞)) Set.univ := restrict_le_withDensity_radialCutoff x₀ N _ _
        _ = _ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hRr : R ≤ r := by
      rw [← ENNReal.coe_toNNReal hRt]
      exact ENNReal.coe_le_coe.2 hr
    exact (hRr.trans_lt hω).trans_le hle
  · -- the tails
    obtain ⟨N, hN⟩ := hrad B hb
    have : Nonempty S := ⟨x₀⟩
    let x : ℕ → S := TopologicalSpace.denseSeq S
    have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq S
    have hφ : ∀ j k, IsVagueTestFunction (denseCutoff x₀ x N j k) := fun j k ↦ isVagueTestFunction_denseCutoff x₀ x N j k
    have hlim : ∀ (j : ℕ) (μ : Measure S), μ.IsBoundedlyFinite →
        Tendsto (fun k ↦ ∫⁻ s, ((c * denseCutoff x₀ x N j k s : ℝ≥0) : ℝ≥0∞) ∂μ) atTop (𝓝 0) := by
      intro j μ hμ
      simp_rw [hsmul _ (hφ j _).continuous]
      simpa using ENNReal.Tendsto.const_mul (tendsto_lintegral_denseCutoff x₀ hx N j hμ) (Or.inr (ENNReal.coe_ne_top (r := c)))
    have hunif : ∀ (j : ℕ) (δ : ℝ≥0∞), 0 < δ → ∃ k, ∀ n,
        ∫⁻ ω, ENNReal.oneSubExpNeg (c * ∫⁻ s, denseCutoff x₀ x N j k s ∂η n ω) ∂P n ≤ δ := by
      intro j δ hδ
      obtain ⟨k₀, hk₀⟩ := hmain (fun k s ↦ c * denseCutoff x₀ x N j k s) (fun k ↦ isVagueTestFunction_const_mul _ (hφ j k))
        (fun k s ↦ mul_le_of_le_one_right zero_le (denseCutoff_le_one x₀ x N j k s)) (hlim j) δ hδ
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hk₀
      have hsmall : ∀ᶠ k in atTop, ∀ n ∈ Finset.range n₀,
          ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, ((c * denseCutoff x₀ x N j k s : ℝ≥0) : ℝ≥0∞) ∂η n ω) ∂P n < δ := by
        refine (Finset.eventually_all _).2 fun n _ ↦ ?_
        exact (tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero (P := P n)
          (fun k ↦ measurable_lintegral_of_isRandomMeasure (hη n) (isVagueTestFunction_const_mul c (hφ j k)).continuous)
          ((hη n).ae_isBoundedlyFinite.mono fun ω hω ↦ hlim j _ hω)).eventually (gt_mem_nhds hδ)
      obtain ⟨k, hk, hkk⟩ := (hsmall.and (eventually_ge_atTop k₀)).exists
      refine ⟨k, fun n ↦ ?_⟩
      simp_rw [← hsmul c (hφ j k).continuous]
      by_cases hn : n < n₀
      · exact (hk n (Finset.mem_range.2 hn)).le
      · refine le_trans (lintegral_mono fun ω ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_mono (lintegral_mono fun s ↦ ?_))
          (hn₀ n (not_lt.1 hn)).le
        exact ENNReal.coe_le_coe.2 (mul_le_mul_right (antitone_denseCutoff x₀ x N j hkk s) c)
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    have h4 : (4 / c : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (ENNReal.coe_ne_zero.2 hc.ne')
    have h40 : (4 / c : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by simp) ENNReal.coe_ne_top).ne'
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.div_pos hε.ne' h4).ne' ℕ
    choose k hk using fun j ↦ hunif j (δ j) (hδ j)
    refine iInf₂_le_of_le (denseCompact x₀ x N k) (isCompact_denseCompact x₀ x N k) (iSup_le fun n ↦ ?_)
    have hpt : ∀ ω, min (η n ω (B \ denseCompact x₀ x N k)) 1 ≤
        4 / c * ∑' j, ENNReal.oneSubExpNeg (c * ∫⁻ s, denseCutoff x₀ x N j (k j) s ∂η n ω) := by
      intro ω
      calc min (η n ω (B \ denseCompact x₀ x N k)) 1 ≤ min (2 * ∑' j, ∫⁻ s, denseCutoff x₀ x N j (k j) s ∂η n ω) 1 :=
            min_le_min ((measure_mono (Set.sdiff_subset_sdiff_left hN)).trans
              (measure_closedBall_diff_denseCompact_le x₀ x N k _)) le_rfl
        _ ≤ _ := min_two_mul_le hc hc1 _
        _ ≤ _ := by
          rw [← ENNReal.tsum_mul_left]
          gcongr
          exact oneSubExpNeg_tsum_le _
    have hms : ∀ j, Measurable fun ω ↦ ENNReal.oneSubExpNeg (c * ∫⁻ s, denseCutoff x₀ x N j (k j) s ∂η n ω) := fun j ↦
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp
        ((measurable_lintegral_of_isRandomMeasure (hη n) (hφ j (k j)).continuous).const_mul _)
    calc ∫⁻ ω, min (η n ω (B \ denseCompact x₀ x N k)) 1 ∂P n
        ≤ ∫⁻ ω, 4 / c * ∑' j, ENNReal.oneSubExpNeg (c * ∫⁻ s, denseCutoff x₀ x N j (k j) s ∂η n ω) ∂P n := lintegral_mono hpt
      _ = 4 / c * ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (c * ∫⁻ s, denseCutoff x₀ x N j (k j) s ∂η n ω) ∂P n := by
          rw [lintegral_const_mul _ (Measurable.tsum hms), lintegral_tsum fun j ↦ (hms j).aemeasurable]
      _ ≤ 4 / c * ∑' j, δ j := by
          gcongr with j
          exact hk j n
      _ ≤ 4 / c * (ε / (4 / c)) := by gcongr
      _ = ε := ENNReal.mul_div_cancel h40 h4

/-- The Laplace criterion for the convergence in law of random measures: if
`E e^{-ξ_n f} → E e^{-ζ f}` for every test function `f ≤ c`, for one constant `c > 0`, then
`ξ_n → ζ` in law for the vague topology. No tightness is assumed. -/
theorem tendstoInLawVague_of_laplace {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    (hζ : IsRandomMeasure ζ P') {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ c) →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P'))) :
    TendstoInLawVague ξ atTop ζ P P' := by
  have := metrizableSpace_boundedlyFiniteMeasure (S := S)
  have := secondCountableTopology_boundedlyFiniteMeasure (S := S)
  have := borelSpace_boundedlyFiniteMeasure (S := S)
  refine tendstoInLawVague_of_laplace_of_tight hξ hζ c hc (isVaguelyTight_of_laplace_le_liminf hξ hζ hc 1 fun g hg hgc ↦ ?_) h
  simpa using (h g hg hgc).liminf_eq.ge

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] in
/-- Convergence in law in `[0, ∞]` implies the convergence of the Laplace transforms. -/
theorem tendsto_integral_expNeg_of_tendstoInLaw {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (h : TendstoInLaw X atTop Y P P') :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (Y ω) ∂P')) :=
  h ENNReal.expNegBCF

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] [CompleteSpace S] [SecondCountableTopology S] [BorelSpace S] in
/-- If `ξ_n → ζ` in law for the vague topology, then `ξ_n f → ζ f` in law for every test function
`f`. -/
theorem tendstoInLaw_lintegral_of_tendstoInLawVague {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P') (h : TendstoInLawVague ξ atTop ζ P P') {f : S → ℝ≥0}
    (hf : IsVagueTestFunction f) : TendstoInLaw (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P' := by
  refine (tendstoInLaw_congr_ae (fun n ↦ ?_) ?_).1 (tendstoInLaw_comp (continuous_lintegral_of_isVagueTestFunction hf) h)
  · filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hξ n)] with ω hω
    rw [hω]
  · filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hζ] with ω hω
    rw [hω]

/-- A sequence of random measures that converges in law for the vague topology is vaguely tight. -/
theorem isVaguelyTight_of_tendstoInLawVague {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P') (h : TendstoInLawVague ξ atTop ζ P P') :
    IsVaguelyTight ξ P := by
  refine isVaguelyTight_of_laplace_le_liminf hξ hζ one_pos 1 fun g hg _ ↦ ?_
  simpa using (tendsto_integral_expNeg_of_tendstoInLaw (tendstoInLaw_lintegral_of_tendstoInLawVague hξ hζ h hg)).liminf_eq.ge

end LaplaceTight

/-! ### Measures on a disjoint union -/

section SumMeasure

/-- The σ-field of a disjoint union of two Borel spaces is its Borel σ-field. -/
theorem borelSpace_sum {S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] : BorelSpace (S ⊕ T) := by
  refine ⟨le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)⟩
  · obtain ⟨h1, h2⟩ := measurableSet_sum_iff.1 hs
    let _ : MeasurableSpace (S ⊕ T) := borel (S ⊕ T)
    have : BorelSpace (S ⊕ T) := ⟨rfl⟩
    have h1' := (Topology.IsOpenEmbedding.inl (X := S) (Y := T)).measurableEmbedding.measurableSet_image.2 h1
    have h2' := (Topology.IsOpenEmbedding.inr (X := S) (Y := T)).measurableEmbedding.measurableSet_image.2 h2
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    exact h1'.union h2'
  · have h := isOpen_sum_iff.1 hs
    exact measurableSet_sum_iff.2 ⟨h.1.measurableSet, h.2.measurableSet⟩

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

private lemma measurableEmbedding_sumInl : MeasurableEmbedding (Sum.inl : S → S ⊕ T) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

private lemma measurableEmbedding_sumInr : MeasurableEmbedding (Sum.inr : T → S ⊕ T) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩

/-- The measure on the disjoint union `S ⊕ T` with the parts `μ` on `S` and `ν` on `T`. -/
noncomputable def sumMeasure (μ : Measure S) (ν : Measure T) : Measure (S ⊕ T) := μ.map Sum.inl + ν.map Sum.inr

/-- The integral for the measure with the parts `μ` and `ν` is the sum of the integrals over the
parts. -/
theorem lintegral_sumMeasure (μ : Measure S) (ν : Measure T) (h : S ⊕ T → ℝ≥0∞) :
    ∫⁻ x, h x ∂sumMeasure μ ν = ∫⁻ s, h (Sum.inl s) ∂μ + ∫⁻ t, h (Sum.inr t) ∂ν := by
  rw [sumMeasure, lintegral_add_measure, measurableEmbedding_sumInl.lintegral_map, measurableEmbedding_sumInr.lintegral_map]

/-- The map `(μ, ν) ↦ sumMeasure μ ν` is measurable. -/
theorem measurable_sumMeasure : Measurable fun p : Measure S × Measure T ↦ sumMeasure p.1 p.2 :=
  ((Measure.measurable_map _ measurable_inl).comp measurable_fst).add ((Measure.measurable_map _ measurable_inr).comp measurable_snd)

/-- The part on `S` of `sumMeasure μ ν` is `μ`. -/
theorem comap_inl_sumMeasure (μ : Measure S) (ν : Measure T) : (sumMeasure μ ν).comap Sum.inl = μ := by
  ext B _
  rw [measurableEmbedding_sumInl.comap_apply, sumMeasure, Measure.add_apply, measurableEmbedding_sumInl.map_apply,
    measurableEmbedding_sumInr.map_apply, Set.preimage_image_eq _ Sum.inl_injective, Set.preimage_inr_image_inl, measure_empty,
    add_zero]

/-- The part on `T` of `sumMeasure μ ν` is `ν`. -/
theorem comap_inr_sumMeasure (μ : Measure S) (ν : Measure T) : (sumMeasure μ ν).comap Sum.inr = ν := by
  ext B _
  rw [measurableEmbedding_sumInr.comap_apply, sumMeasure, Measure.add_apply, measurableEmbedding_sumInl.map_apply,
    measurableEmbedding_sumInr.map_apply, Set.preimage_image_eq _ Sum.inr_injective, Set.preimage_inl_image_inr, measure_empty,
    zero_add]

private lemma lintegral_comap_inl (L : Measure (S ⊕ T)) (f : S → ℝ≥0) :
    ∫⁻ s, f s ∂L.comap Sum.inl = ∫⁻ x, (Sum.elim f (fun _ ↦ 0) x : ℝ≥0) ∂L := by
  have h := (measurableEmbedding_sumInl (S := S) (T := T)).lintegral_map (μ := L.comap (Sum.inl : S → S ⊕ T))
    fun x ↦ ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞)
  rw [measurableEmbedding_sumInl.map_comap, setLIntegral_eq_of_support_subset] at h
  · exact h.symm
  · rintro (s | t) hx
    · exact ⟨s, rfl⟩
    · simp at hx

private lemma lintegral_comap_inr (L : Measure (S ⊕ T)) (g : T → ℝ≥0) :
    ∫⁻ t, g t ∂L.comap Sum.inr = ∫⁻ x, (Sum.elim (fun _ ↦ 0) g x : ℝ≥0) ∂L := by
  have h := (measurableEmbedding_sumInr (S := S) (T := T)).lintegral_map (μ := L.comap (Sum.inr : T → S ⊕ T))
    fun x ↦ ((Sum.elim (fun _ ↦ 0) g x : ℝ≥0) : ℝ≥0∞)
  rw [measurableEmbedding_sumInr.map_comap, setLIntegral_eq_of_support_subset] at h
  · exact h.symm
  · rintro (s | t) hx
    · simp at hx
    · exact ⟨t, rfl⟩

end SumMeasure

/-! ### The vague topology on a disjoint union -/

section SumVague

attribute [local instance] Metric.metricSpaceSum

variable {S T : Type*} [MetricSpace S] [MetricSpace T]

/-- Two test functions on `S` and `T` form a test function on the disjoint union `S ⊕ T`. -/
private lemma isVagueTestFunction_sumElim {f : S → ℝ≥0} {g : T → ℝ≥0} (hf : IsVagueTestFunction f) (hg : IsVagueTestFunction g) :
    IsVagueTestFunction (Sum.elim f g) where
  continuous := hf.continuous.sumElim hg.continuous
  exists_le := by
    obtain ⟨C, hC⟩ := hf.exists_le
    obtain ⟨D, hD⟩ := hg.exists_le
    refine ⟨max C D, ?_⟩
    rintro (s | t)
    · exact (hC s).trans (le_max_left _ _)
    · exact (hD t).trans (le_max_right _ _)
  isBounded_support := by
    refine ((Metric.isometry_inl.lipschitzWith.isBounded_image hf.isBounded_support).union
      (Metric.isometry_inr.lipschitzWith.isBounded_image hg.isBounded_support)).subset ?_
    rintro (s | t) hx
    · exact Or.inl ⟨s, hx, rfl⟩
    · exact Or.inr ⟨t, hx, rfl⟩

private lemma isVagueTestFunction_comp_inl {h : S ⊕ T → ℝ≥0} (hh : IsVagueTestFunction h) :
    IsVagueTestFunction fun s ↦ h (Sum.inl s) where
  continuous := hh.continuous.comp continuous_inl
  exists_le := hh.exists_le.imp fun _ hC _ ↦ hC _
  isBounded_support := Metric.isometry_inl.antilipschitzWith.isBounded_preimage hh.isBounded_support

private lemma isVagueTestFunction_comp_inr {h : S ⊕ T → ℝ≥0} (hh : IsVagueTestFunction h) :
    IsVagueTestFunction fun t ↦ h (Sum.inr t) where
  continuous := hh.continuous.comp continuous_inr
  exists_le := hh.exists_le.imp fun _ hC _ ↦ hC _
  isBounded_support := Metric.isometry_inr.antilipschitzWith.isBounded_preimage hh.isBounded_support

variable [MeasurableSpace S] [MeasurableSpace T]

private lemma isBoundedlyFinite_sumMeasure {μ : Measure S} {ν : Measure T} (hμ : μ.IsBoundedlyFinite) (hν : ν.IsBoundedlyFinite) :
    (sumMeasure μ ν).IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  rw [sumMeasure, Measure.add_apply, measurableEmbedding_sumInl.map_apply, measurableEmbedding_sumInr.map_apply]
  exact ENNReal.add_lt_top.2 ⟨hμ.measure_lt_top_of_isBounded (Metric.isometry_inl.antilipschitzWith.isBounded_preimage hB),
    hν.measure_lt_top_of_isBounded (Metric.isometry_inr.antilipschitzWith.isBounded_preimage hB)⟩

/-- The two parts of a measure on `S ⊕ T` that is finite on bounded sets. -/
private noncomputable def sumParts (L : BoundedlyFiniteMeasure (S ⊕ T)) : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure T :=
  (⟨(L : Measure (S ⊕ T)).comap Sum.inl, ⟨fun B hB ↦ by
      rw [measurableEmbedding_sumInl.comap_apply]
      exact L.2.measure_lt_top_of_isBounded (Metric.isometry_inl.lipschitzWith.isBounded_image hB)⟩⟩,
    ⟨(L : Measure (S ⊕ T)).comap Sum.inr, ⟨fun B hB ↦ by
      rw [measurableEmbedding_sumInr.comap_apply]
      exact L.2.measure_lt_top_of_isBounded (Metric.isometry_inr.lipschitzWith.isBounded_image hB)⟩⟩)

private lemma continuous_sumParts : Continuous (sumParts (S := S) (T := T)) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_iff_continuousAt.2 fun L ↦ tendsto_boundedlyFiniteMeasure_iff.2 fun f hf ↦ ?_
    change Tendsto (fun L : BoundedlyFiniteMeasure (S ⊕ T) ↦ ∫⁻ s, f s ∂(L : Measure (S ⊕ T)).comap Sum.inl) (𝓝 L)
      (𝓝 (∫⁻ s, f s ∂(L : Measure (S ⊕ T)).comap Sum.inl))
    simp_rw [lintegral_comap_inl]
    exact (continuous_lintegral_of_isVagueTestFunction (isVagueTestFunction_sumElim hf isVagueTestFunction_zero)).tendsto L
  · refine continuous_iff_continuousAt.2 fun L ↦ tendsto_boundedlyFiniteMeasure_iff.2 fun g hg ↦ ?_
    change Tendsto (fun L : BoundedlyFiniteMeasure (S ⊕ T) ↦ ∫⁻ t, g t ∂(L : Measure (S ⊕ T)).comap Sum.inr) (𝓝 L)
      (𝓝 (∫⁻ t, g t ∂(L : Measure (S ⊕ T)).comap Sum.inr))
    simp_rw [lintegral_comap_inr]
    exact (continuous_lintegral_of_isVagueTestFunction (isVagueTestFunction_sumElim isVagueTestFunction_zero hg)).tendsto L

private lemma sumParts_version {μ : Measure S} {ν : Measure T} (hμ : μ.IsBoundedlyFinite) (hν : ν.IsBoundedlyFinite) :
    sumParts (sumMeasure μ ν).boundedlyFiniteVersion = (μ.boundedlyFiniteVersion, ν.boundedlyFiniteVersion) := by
  have h := coe_boundedlyFiniteVersion_of_isBoundedlyFinite (isBoundedlyFinite_sumMeasure hμ hν)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((sumMeasure μ ν).boundedlyFiniteVersion : Measure (S ⊕ T)).comap Sum.inl = (μ.boundedlyFiniteVersion : Measure S)
    rw [h, comap_inl_sumMeasure, coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ]
  · change ((sumMeasure μ ν).boundedlyFiniteVersion : Measure (S ⊕ T)).comap Sum.inr = (ν.boundedlyFiniteVersion : Measure T)
    rw [h, comap_inr_sumMeasure, coe_boundedlyFiniteVersion_of_isBoundedlyFinite hν]

private lemma isRandomMeasure_sumMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T}
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P) : IsRandomMeasure (fun ω ↦ sumMeasure (ξ ω) (η ω)) P where
  measurable := measurable_sumMeasure.comp (hξ.measurable.prodMk hη.measurable)
  ae_isBoundedlyFinite := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hη.ae_isBoundedlyFinite] with ω h1 h2
    exact isBoundedlyFinite_sumMeasure h1 h2

variable [CompleteSpace S] [SecondCountableTopology S] [BorelSpace S] [CompleteSpace T] [SecondCountableTopology T] [BorelSpace T]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} {ζ : Ω' → Measure S} {θ : Ω' → Measure T}

/-- The Laplace criterion for the joint convergence in law of two random measures: if
`E e^{-ξ_n f - η_n g} → E e^{-ζ f - θ g}` for all test functions `f ≤ c` on `S` and `g ≤ c` on `T`,
for one constant `c > 0`, then `(ξ_n, η_n) → (ζ, θ)` in law for the product of the vague topologies.
No independence and no tightness are assumed. -/
theorem tendstoInLawVaguePair_of_laplace (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P n))
    (hζ : IsRandomMeasure ζ P') (hθ : IsRandomMeasure θ P') {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ (f : S → ℝ≥0) (g : T → ℝ≥0), IsVagueTestFunction f → IsVagueTestFunction g → (∀ s, f s ≤ c) → (∀ t, g t ≤ c) →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω + ∫⁻ t, g t ∂η n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω + ∫⁻ t, g t ∂θ ω) ∂P'))) :
    TendstoInLawVaguePair ξ η atTop ζ θ P P' := by
  have := borelSpace_sum (S := S) (T := T)
  have hJ : TendstoInLawVague (fun n ω ↦ sumMeasure (ξ n ω) (η n ω)) atTop (fun ω ↦ sumMeasure (ζ ω) (θ ω)) P P' := by
    refine tendstoInLawVague_of_laplace (fun n ↦ isRandomMeasure_sumMeasure (hξ n) (hη n)) (isRandomMeasure_sumMeasure hζ hθ) hc
      fun u hu huc ↦ ?_
    simp_rw [lintegral_sumMeasure]
    exact h _ _ (isVagueTestFunction_comp_inl hu) (isVagueTestFunction_comp_inr hu) (fun s ↦ huc _) fun t ↦ huc _
  refine (tendstoInLaw_congr_ae (fun n ↦ ?_) ?_).1 (tendstoInLaw_comp continuous_sumParts hJ)
  · filter_upwards [(hξ n).ae_isBoundedlyFinite, (hη n).ae_isBoundedlyFinite] with ω h1 h2 using sumParts_version h1 h2
  · filter_upwards [hζ.ae_isBoundedlyFinite, hθ.ae_isBoundedlyFinite] with ω h1 h2 using sumParts_version h1 h2

end SumVague

/-! ### Joint convergence -/

section Pair

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Check of `TendstoInLawVaguePair`: the joint convergence `(ξ_n, η_n) → (ζ, θ)` holds iff
`ξ_n f + η_n g → ζ f + θ g` in distribution for all `f` and `g` in `Ĉ_S` and `Ĉ_T`. -/
theorem tendstoInLawVaguePair_iff {S T : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] [MetricSpace T] [CompleteSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} {ζ : Ω' → Measure S} {θ : Ω' → Measure T}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hθ : IsRandomMeasure θ P') :
    TendstoInLawVaguePair ξ η atTop ζ θ P P' ↔
      ∀ (f : S → ℝ≥0) (g : T → ℝ≥0), IsVagueTestFunction f → IsVagueTestFunction g →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω + ∫⁻ t, g t ∂η n ω) atTop
          (fun ω ↦ ∫⁻ s, f s ∂ζ ω + ∫⁻ t, g t ∂θ ω) P P' := by
  have hiff : ∀ (f : S → ℝ≥0) (g : T → ℝ≥0), IsVagueTestFunction f → IsVagueTestFunction g →
      (TendstoInLaw (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω + ∫⁻ t, g t ∂η n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω + ∫⁻ t, g t ∂θ ω) P P' ↔
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω + ∫⁻ t, g t ∂η n ω) atTop
          (fun ω ↦ ∫⁻ s, f s ∂ζ ω + ∫⁻ t, g t ∂θ ω) P P') := fun f g hf hg ↦
    tendstoInLaw_iff_tendstoInDistribution
      (fun n ↦ ((measurable_lintegral_of_isRandomMeasure (hξ n) hf.continuous).add
        (measurable_lintegral_of_isRandomMeasure (hη n) hg.continuous)).aemeasurable)
      ((measurable_lintegral_of_isRandomMeasure hζ hf.continuous).add
        (measurable_lintegral_of_isRandomMeasure hθ hg.continuous)).aemeasurable
  constructor
  · intro h f g hf hg
    rw [← hiff f g hf hg]
    have hcont : Continuous fun p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure T ↦
        ∫⁻ s, f s ∂(p.1 : Measure S) + ∫⁻ t, g t ∂(p.2 : Measure T) :=
      ((continuous_lintegral_of_isVagueTestFunction hf).comp continuous_fst).add
        ((continuous_lintegral_of_isVagueTestFunction hg).comp continuous_snd)
    refine (tendstoInLaw_congr_ae (fun n ↦ ?_) ?_).1 (tendstoInLaw_comp hcont h)
    · filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hξ n),
        ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hη n)] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hζ,
        ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hθ] with ω h1 h2
      rw [h1, h2]
  · intro h
    exact tendstoInLawVaguePair_of_laplace hξ hη hζ hθ one_pos fun f g hf hg _ _ ↦
      tendsto_integral_expNeg_of_tendstoInLaw ((hiff f g hf hg).2 (h f g hf hg))

end Pair

end Kallenberg.Internal.VagueConvergence
