/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.ConeBoundaryRegularity
public import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.BrownianCalculus.PlanarMaps

/-! # Auxiliary results: Regular boundary points and boundary limits of exit expectations

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Two estimates that are uniform in the starting point -/

section Tools

private lemma continuous_brownianDensity_right (h : ℝ≥0) : Continuous (brownianDensity d h) := by
  unfold brownianDensity
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- The strong Feller property of Brownian motion: for `h > 0` and a bounded measurable `g`, the
function `x ↦ E_x g(X_h)` is continuous. -/
private lemma continuous_lintegral_eval (hQ : IsBrownianFamily Q) {h : ℝ≥0} (hh : 0 < h) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) (hg1 : ∀ y, g y ≤ 1) : Continuous fun x ↦ ∫⁻ ω, g (ω.1 h) ∂Q x := by
  have hMK := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hm (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : Measurable fun y ↦ brownianDensity d s (x - y) :=
    ((continuous_brownianDensity_right s).comp (continuous_const.sub continuous_id)).measurable
  simp only [lintegral_brownianFamily_eval hQ hh hg]
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun y ↦ ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (1 / (h : ℝ))) * brownianDensity d (2 * h) (x₀ - y))
    (Eventually.of_forall fun x ↦ (hm h x).mul hg) ?_ ?_ (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
    exact ae_of_all _ fun y ↦ (mul_le_of_le_one_right' (hg1 y)).trans (brownianDensity_le_of_dist_le_one hh hx)
  · have h1 := lintegral_brownianFamily_eval hQ (mul_pos two_pos hh) (g := fun _ ↦ 1) measurable_const x₀
    simp only [mul_one, lintegral_const, measure_univ] at h1
    rw [lintegral_const_mul _ (hm _ _), ← h1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top
  · refine ENNReal.Tendsto.mul_const ?_ (.inr ((hg1 y).trans_lt ENNReal.one_lt_top).ne)
    exact ((continuous_brownianDensity_right h).comp (continuous_id.sub continuous_const)).tendsto x₀

private lemma domainExitTime_ball_translatePath (x : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    domainExitTime (Metric.ball x δ) (Kallenberg.Internal.LocalTime.translatePath x ω) = domainExitTime (Metric.ball 0 δ) ω := by
  unfold domainExitTime hittingPos Kallenberg.Internal.LocalTime.translatePath
  simp only [Set.mem_compl_iff, mem_ball_iff_norm, add_sub_cancel_left, sub_zero]

/-- The probability that the path leaves the ball of radius `δ` around its starting point before the
time `h` is small for small `h`, uniformly in the starting point. -/
private lemma exists_forall_measure_domainExitTime_ball_le (hQ : IsBrownianFamily Q) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h : ℝ≥0, 0 < h ∧ ∀ x, Q x {ω | domainExitTime (Metric.ball x δ) ω ≤ h} < ε := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu : Tendsto (fun n ↦ (u n : WithTop ℝ≥0)) atTop (𝓝 0) :=
    (WithTop.continuous_coe.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hm (x : EuclideanSpace ℝ (Fin d)) (h : ℝ≥0) : MeasurableSet {ω | domainExitTime (Metric.ball x δ) ω ≤ h} :=
    measurableSet_le (measurable_domainExitTime Metric.isOpen_ball) measurable_const
  have h1 : Tendsto (fun n ↦ Q 0 {ω | domainExitTime (Metric.ball 0 δ) ω ≤ u n}) atTop (𝓝 (Q 0 ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty (fun n ↦ hm 0 (u n)) ?_
    filter_upwards [hT.ae_eval_zero 0] with ω hω
    have h0 : ω.1 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
      rw [hω]
      exact Metric.mem_ball_self hδ
    have hpos := ((isTerminalTime_domainExitTime_and_mem_frontier Metric.isOpen_ball).2 ω h0).1
    filter_upwards [hu.eventually_lt_const hpos] with n hn
    exact iff_of_false (not_le.2 hn) (Set.notMem_empty ω)
  rw [measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
  refine ⟨u n, by simp [u], fun x ↦ ?_⟩
  rw [hT.eq_map_zero x, Measure.map_apply (Kallenberg.Internal.LocalTime.measurable_translatePath x) (hm x (u n))]
  simpa only [Set.preimage_ofPred_eq, domainExitTime_ball_translatePath] using hn

end Tools

/-! ### The exit time near a regular boundary point -/

section Regular

/-- Step for [kallenberg2021], Lemma 34.6: if `a` is a regular boundary point of the open set `D`,
then for every `t > 0`, `P_x {ζ_D > t} → 0` as `x → a`. The point `x` need not be in `D`. -/
theorem tendsto_measure_lt_domainExitTime_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {a : EuclideanSpace ℝ (Fin d)} (ha : IsRegularBoundaryPoint Q D a) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x ↦ Q x {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}) (𝓝 a) (𝓝 0) := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  let A : ℝ≥0 → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun r ↦ {ω | (r : WithTop ℝ≥0) < domainExitTime D ω}
  have hA (r : ℝ≥0) : MeasurableSet (A r) := measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hs (h : ℝ≥0) : Measurable (ContinuousPath.shift h : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  let u : ℕ → ℝ≥0 := fun n ↦ t / ((n + 2 : ℕ) : ℝ≥0)
  have hu0 (n : ℕ) : 0 < u n := div_pos ht (by positivity)
  have hut (n : ℕ) : u n ≤ t := div_le_self bot_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hu : Tendsto u atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
  let k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n x ↦ ∫⁻ ω, Q (ω.1 (u n)) (A (t - u n)) ∂Q x
  have hk (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Q x (ContinuousPath.shift (u n) ⁻¹' A (t - u n)) = k n x := by
    have h := hT.lintegral_shift x (u n) (measurable_one.indicator (hA (t - u n)))
    simp only [lintegral_indicator_one (hA _)] at h
    rw [← lintegral_indicator_one (hs _ (hA _))]
    exact h
  have hle (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Q x (A t) ≤ k n x := by
    rw [← hk]
    refine measure_mono fun ω hω ↦ ?_
    have hω' : (t : WithTop ℝ≥0) < domainExitTime D ω := hω
    have h1 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift (u n) ω ((WithTop.coe_le_coe.2 (hut n)).trans_lt hω')
    change ((t - u n : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift (u n))
    by_contra hcon
    refine hω'.not_ge ?_
    rw [h1]
    refine (add_le_add_right (not_lt.1 hcon) _).trans ?_
    rw [← WithTop.coe_add, add_tsub_cancel_of_le (hut n)]
  have hcont (n : ℕ) : Continuous (k n) :=
    continuous_lintegral_eval hQ (hu0 n) (Q.measurable_coe (hA (t - u n))) fun y ↦ prob_le_one
  have hlim : Tendsto (fun n ↦ k n a) atTop (𝓝 0) := by
    simp only [← hk]
    rw [← measure_empty (μ := Q a)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty (fun n ↦ hs _ (hA _)) ?_
    filter_upwards [ha.2] with ω hω
    have hlt : domainExitTime D ω < (t : WithTop ℝ≥0) := by
      rw [hω]
      exact WithTop.coe_pos.2 ht
    obtain ⟨s, hs0, hsD, hst⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
    have hst' : s < t := WithTop.coe_lt_coe.1 hst
    filter_upwards [hu.eventually_lt_const hs0] with n hn
    refine iff_of_false (fun hmem ↦ ?_) (Set.notMem_empty ω)
    have hmem' : ((t - u n : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift (u n)) := hmem
    have h1 := domainExitTime_mem_of_lt (ω.shift (u n)) (tsub_pos_of_lt hn)
      ((WithTop.coe_le_coe.2 (tsub_le_tsub_right hst'.le (u n))).trans_lt hmem')
    have h2 : (ω.shift (u n)).1 (s - u n) = ω.1 s := congrArg ω.1 (tsub_add_cancel_of_le hn.le)
    rw [h2] at h1
    exact hsD h1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  filter_upwards [((hcont n).tendsto a).eventually_lt_const hn] with x hx
  exact (hle n x).trans hx.le

/-- Step for [kallenberg2021], Lemma 34.6, the direct part on the closure of `D`: if `a` is a
regular boundary point of the open set `D`, and `f` is bounded and continuous on the boundary, then
`E_x (f(X_{ζ_D}) ; ζ_D < ∞) → f(a)` as `x → a` in the closure of `D`. -/
theorem tendsto_exitExpectation_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {a : EuclideanSpace ℝ (Fin d)} (ha : IsRegularBoundaryPoint Q D a) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (frontier D)) (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C) :
    Tendsto (exitExpectation Q D f) (𝓝[closure D] a) (𝓝 (f a)) := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  obtain ⟨C, hC⟩ := hfb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha.1)
  have hζ := measurable_domainExitTime hD
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator f
  have hg : Measurable g := by
    classical
    have h := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (frontier D)ᶜ)) isClosed_frontier.measurableSet
    have e : (frontier D).piecewise f (fun _ ↦ 0) = g := Set.piecewise_eq_indicator
    rwa [e] at h
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω < ⊤}
  have hS : MeasurableSet S := measurableSet_lt hζ measurable_const
  let Φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := S.indicator fun ω ↦ g (ω.1 ((domainExitTime D ω).untopD 0))
  have hΦm : Measurable Φ := (hg.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0))).indicator hS
  have hgC (y : EuclideanSpace ℝ (Fin d)) : |g y| ≤ C := by
    by_cases hy : y ∈ frontier D
    · simpa only [g, Set.indicator_of_mem hy] using hC y hy
    · simpa only [g, Set.indicator_of_notMem hy, abs_zero] using hC0
  have hΦC (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : |Φ ω| ≤ C := by
    by_cases hω : ω ∈ S
    · simpa only [Φ, Set.indicator_of_mem hω] using hgC _
    · simpa only [Φ, Set.indicator_of_notMem hω, abs_zero] using hC0
  have hu (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ closure D) : exitExpectation Q D f x = ∫ ω, Φ ω ∂Q x := by
    rw [integral_indicator hS]
    refine setIntegral_congr_ae hS ((hT.ae_eval_zero x).mono fun ω hω hωS ↦ ?_)
    exact (Set.indicator_of_mem (domainExitTime_mem_frontier_of_mem_closure hD (hω ▸ hx) hωS) f).symm
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 (hf a ha.1) (ε / 2) (half_pos hε)
  have hη : 0 < ε / (8 * (C + 1)) := by positivity
  obtain ⟨h, hh, hB⟩ := exists_forall_measure_domainExitTime_ball_le hQ (half_pos hδ) (ENNReal.ofReal_pos.2 hη)
  have hA := (tendsto_measure_lt_domainExitTime_of_isRegularBoundaryPoint hQ hD ha hh).eventually_lt_const (ENNReal.ofReal_pos.2 hη)
  filter_upwards [nhdsWithin_le_nhds hA, nhdsWithin_le_nhds (Metric.ball_mem_nhds a (half_pos hδ)), self_mem_nhdsWithin]
    with x hxA hxa hxD
  let N : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (h : WithTop ℝ≥0) < domainExitTime D ω} ∪ {ω | domainExitTime (Metric.ball x (δ / 2)) ω ≤ h}
  have hN : MeasurableSet N := (measurableSet_lt measurable_const hζ).union
    (measurableSet_le (measurable_domainExitTime Metric.isOpen_ball) measurable_const)
  have hNle : (Q x).real N ≤ 2 * (ε / (8 * (C + 1))) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (ENNReal.toReal_le_of_le_ofReal hη.le hxA.le) (ENNReal.toReal_le_of_le_ofReal hη.le (hB x).le)
  have hbound : ∀ᵐ ω ∂Q x, ‖Φ ω - f a‖ ≤ ε / 2 + N.indicator (fun _ ↦ 2 * C) ω := by
    filter_upwards [hT.ae_eval_zero x] with ω hω
    rw [Real.norm_eq_abs]
    by_cases hωN : ω ∈ N
    · rw [Set.indicator_of_mem hωN]
      have h1 := abs_sub (Φ ω) (f a)
      have h2 := hΦC ω
      have h3 := hC a ha.1
      linarith
    · rw [Set.indicator_of_notMem hωN, add_zero]
      have h1 : domainExitTime D ω ≤ h := not_lt.1 fun h' ↦ hωN (.inl h')
      have h2 : (h : WithTop ℝ≥0) < domainExitTime (Metric.ball x (δ / 2)) ω := not_le.1 fun h' ↦ hωN (.inr h')
      have hωS : ω ∈ S := h1.trans_lt (WithTop.coe_lt_top h)
      have hfr := domainExitTime_mem_frontier_of_mem_closure hD (hω ▸ hxD) hωS
      have h0 : ω.1 0 ∈ Metric.ball x (δ / 2) := by
        rw [hω]
        exact Metric.mem_ball_self (half_pos hδ)
      have h3 : (domainExitTime D ω).untopD 0 ≤ h := WithTop.untopD_le h1
      have h4 := (lt_domainExitTime_iff Metric.isOpen_ball h0 h).1 h2 _ h3
      have h5 : dist (ω.1 ((domainExitTime D ω).untopD 0)) a < δ := by
        have h6 := dist_triangle (ω.1 ((domainExitTime D ω).untopD 0)) x a
        have h7 := Metric.mem_ball.1 h4
        have h8 := Metric.mem_ball.1 hxa
        linarith
      have h9 : Φ ω = f (ω.1 ((domainExitTime D ω).untopD 0)) := by
        simp only [Φ, Set.indicator_of_mem hωS, g, Set.indicator_of_mem hfr]
      rw [h9, ← Real.dist_eq]
      exact (hfδ hfr h5).le
  have hΦi : Integrable Φ (Q x) := Integrable.of_bound hΦm.aestronglyMeasurable C (ae_of_all _ hΦC)
  have hNi : Integrable (N.indicator fun _ ↦ 2 * C) (Q x) := (integrable_const _).indicator hN
  have h1 := norm_integral_le_of_norm_le ((integrable_const (ε / 2)).add hNi) hbound
  rw [integral_sub hΦi (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _) hNi, integral_const, probReal_univ, one_smul, integral_indicator_const _ hN, smul_eq_mul] at h1
  rw [hu x hxD, dist_eq_norm]
  refine h1.trans_lt ?_
  have h2 : (Q x).real N * (2 * C) ≤ 2 * (ε / (8 * (C + 1))) * (2 * C) := by gcongr
  have h3 : 2 * (ε / (8 * (C + 1))) * (2 * C) < ε / 2 := by
    have h4 : 2 * (ε / (8 * (C + 1))) * (2 * C) = ε / 2 * (C / (C + 1)) := by
      field_simp
      ring
    rw [h4]
    exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by positivity)).2 (lt_add_one C))
  linarith

end Regular

/-! ### Boundary limits characterize regularity -/

section Converse

/-- In dimension `1`, Brownian motion returns to its starting point at arbitrarily small times, so
every boundary point is regular. -/
private lemma not_ae_domainExitTime_pos_of_dim_one {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    {D : Set (EuclideanSpace ℝ (Fin 1))} (hQ : IsBrownianFamily Q) {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∉ D)
    (hpos : ∀ᵐ ω ∂Q a, 0 < domainExitTime D ω) : False := by
  have hMK := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  obtain ⟨ω, h1, h2⟩ := (hpos.and (ae_forall_exists_inner_eval_sub_eq_zero hQ a (EuclideanSpace.single 0 1) (by simp))).exists
  obtain ⟨r, hr0, hr⟩ := WithTop.lt_iff_exists_coe_btwn.1 h1
  obtain ⟨s, hs0, hsr, hs⟩ := h2 r (WithTop.coe_pos.1 hr0)
  have h3 : ω.1 s = a := by
    ext i
    rw [Subsingleton.elim i 0]
    simpa [EuclideanSpace.inner_single_right, sub_eq_zero] using hs
  exact ha (h3 ▸ domainExitTime_mem_of_lt ω hs0 ((WithTop.coe_lt_coe.2 hsr).trans hr))

/-- If `u(x) = E_x (e^{-|X_ζ - a|} ; ζ < ∞)` tends to `1` as `x → a` in `D`, and if the exit time
`ζ` is positive under `P_a`, then under `P_a` the path is at `a` at the time `ζ < ∞`. -/
private lemma ae_eval_domainExitTime_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {a : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ᵐ ω ∂Q a, 0 < domainExitTime D ω)
    (hlim : Tendsto (exitExpectation Q D fun y ↦ Real.exp (-‖y - a‖)) (𝓝[D] a) (𝓝 1)) :
    ∀ᵐ ω ∂Q a, domainExitTime D ω < ⊤ ∧ ω.1 ((domainExitTime D ω).untopD 0) = a := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  have hζ := measurable_domainExitTime hD
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-‖y - a‖)
  have hf : Measurable f := by
    have h : Continuous f := by
      unfold f
      fun_prop
    exact h.measurable
  have hf0 (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ f y := (Real.exp_pos _).le
  have hf1 (y : EuclideanSpace ℝ (Fin d)) : f y ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω < ⊤}
  have hS : MeasurableSet S := measurableSet_lt hζ measurable_const
  let V : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1 ((domainExitTime D ω).untopD 0)
  have hV : Measurable V := Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hζ.untopD 0)
  let ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := S.indicator fun ω ↦ ENNReal.ofReal (f (V ω))
  have hξ : Measurable ξ := (hf.comp hV).ennreal_ofReal.indicator hS
  have hξ1 (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ξ ω ≤ 1 :=
    Set.indicator_le' (fun _ _ ↦ ENNReal.ofReal_le_one.2 (hf1 _)) (fun _ _ ↦ zero_le) ω
  let U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ∫⁻ ω, ξ ω ∂Q x
  have hU : Measurable U := hξ.lintegral_kernel
  have hU1 (x : EuclideanSpace ℝ (Fin d)) : U x ≤ 1 := by
    refine (lintegral_mono hξ1).trans ?_
    simp
  have hUu (x : EuclideanSpace ℝ (Fin d)) : U x = ENNReal.ofReal (exitExpectation Q D f x) := by
    have hi : Integrable (fun ω ↦ f (V ω)) ((Q x).restrict S) := Integrable.of_bound (hf.comp hV).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
    exact (lintegral_indicator hS _).trans (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ hf0 _)).symm
  have hUlim : Tendsto U (𝓝[D] a) (𝓝 1) := by
    simp only [funext hUu]
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp hlim
    rw [ENNReal.ofReal_one] at h
    exact h
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu0 (n : ℕ) : 0 < u n := by simp [u]
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦ {ω | (u n : WithTop ℝ≥0) < domainExitTime D ω}
  have hA' (n : ℕ) : MeasurableSet[Filtration.pathRightCont Continuous (u n)] (A n) := by
    have h : A n = {ω | domainExitTime D ω ≤ u n}ᶜ := by
      ext ω
      change (u n : WithTop ℝ≥0) < domainExitTime D ω ↔ ¬domainExitTime D ω ≤ u n
      exact not_le.symm
    rw [h]
    exact (isStoppingTime_domainExitTime hD (u n)).compl
  have hA (n : ℕ) : MeasurableSet (A n) := (Filtration.pathRightCont Continuous).le (u n) _ (hA' n)
  have hstep (n : ℕ) : ∫⁻ ω, (A n).indicator (fun ω ↦ U (ω.1 (u n))) ω ∂Q a ≤ U a := by
    rw [lintegral_indicator (hA n)]
    change ∫⁻ ω in A n, ∫⁻ ω', ξ ω' ∂Q (ω.1 (u n)) ∂Q a ≤ U a
    rw [← hT.setLIntegral_shift_const a (u n) (hA' n) hξ]
    refine le_trans (le_of_eq (setLIntegral_congr_fun (hA n) fun ω hω ↦ ?_)) (setLIntegral_le_lintegral (A n) ξ)
    have h1 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift (u n) ω hω
    change ξ (ω.shift (u n)) = ξ ω
    by_cases hfin : domainExitTime D (ω.shift (u n)) = ⊤
    · have h2 : domainExitTime D ω = ⊤ := by rw [h1, hfin, WithTop.add_top]
      have h3 : ω.shift (u n) ∉ S := fun h ↦ (ne_of_lt h) hfin
      have h4 : ω ∉ S := fun h ↦ (ne_of_lt h) h2
      simp only [ξ, Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin
      have h2 : domainExitTime D ω = ((u n + r : ℝ≥0) : WithTop ℝ≥0) := by rw [h1, ← hr, WithTop.coe_add]
      have h3 : ω.shift (u n) ∈ S := lt_top_iff_ne_top.2 hfin
      have h4 : ω ∈ S := lt_top_iff_ne_top.2 (h2 ▸ WithTop.coe_ne_top)
      have h5 : V (ω.shift (u n)) = V ω := by
        change ω.1 ((domainExitTime D (ω.shift (u n))).untopD 0 + u n) = ω.1 ((domainExitTime D ω).untopD 0)
        rw [h2, ← hr, WithTop.untopD_coe, WithTop.untopD_coe, add_comm]
      simp only [ξ, Set.indicator_of_mem h3, Set.indicator_of_mem h4, h5]
  have hconv : Tendsto (fun n ↦ ∫⁻ ω, (A n).indicator (fun ω ↦ U (ω.1 (u n))) ω ∂Q a) atTop (𝓝 (∫⁻ _, 1 ∂Q a)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun n ↦ (hU.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (u n))).indicator (hA n))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ Set.indicator_le' (fun _ _ ↦ hU1 _) (fun _ _ ↦ zero_le) ω) (by simp) ?_
    filter_upwards [hpos, hT.ae_eval_zero a] with ω h1 h2
    have h3 : ∀ᶠ n in atTop, ω ∈ A n := ((WithTop.continuous_coe.tendsto 0).comp hu).eventually_lt_const h1
    have h4 : Tendsto (fun n ↦ ω.1 (u n)) atTop (𝓝[D] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h3.mono fun n hn ↦ domainExitTime_mem_of_lt ω (hu0 n) hn⟩
      have h5 := (ω.2.tendsto 0).comp hu
      rwa [h2] at h5
    exact (hUlim.comp h4).congr' (h3.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
  have hUa : ∫⁻ _, 1 ∂Q a ≤ ∫⁻ ω, ξ ω ∂Q a := le_of_tendsto' hconv hstep
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all (Q a) hξ1) ((hU1 a).trans_lt ENNReal.one_lt_top).ne aemeasurable_const hUa
  filter_upwards [hae] with ω hω
  have hωS : ω ∈ S := by
    by_contra h
    simp only [ξ, Set.indicator_of_notMem h] at hω
    exact zero_ne_one hω
  refine ⟨hωS, ?_⟩
  simp only [ξ, Set.indicator_of_mem hωS, ENNReal.ofReal_eq_one] at hω
  have h1 : -‖V ω - a‖ = 0 := Real.exp_eq_one_iff _ |>.1 hω
  exact sub_eq_zero.1 (norm_eq_zero.1 (neg_eq_zero.1 h1))

/-- [kallenberg2021], Lemma 34.6 (Doob): a boundary point `a` of an open set `D` is regular iff, for
every `f` which is bounded and continuous on the boundary, `E_x (f(X_{ζ_D}) ; ζ_D < ∞) → f(a)` as
`x → a` in `D`. -/
theorem isRegularBoundaryPoint_iff_tendsto_exitExpectation (hQ : IsBrownianFamily Q) (hD : IsOpen D) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ frontier D) :
    IsRegularBoundaryPoint Q D a ↔ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (frontier D) → (∃ C, ∀ x ∈ frontier D, |f x| ≤ C) →
      Tendsto (exitExpectation Q D f) (𝓝[D] a) (𝓝 (f a)) := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  refine ⟨fun h f hf hfb ↦ (tendsto_exitExpectation_of_isRegularBoundaryPoint hQ hD h hf hfb).mono_left (nhdsWithin_mono a subset_closure),
    fun h ↦ ⟨ha, ?_⟩⟩
  have hm : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = 0} :=
    measurable_domainExitTime hD (measurableSet_singleton 0)
  rcases measure_domainExitTime_eq_zero_eq_zero_or_one hQ hD a with h0 | h1
  swap
  · exact (mem_ae_iff_prob_eq_one hm).2 h1
  exfalso
  have hpos : ∀ᵐ ω ∂Q a, 0 < domainExitTime D ω :=
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω ↦ pos_iff_ne_zero.2 hω
  have haD : a ∉ D := by
    rw [hD.frontier_eq] at ha
    exact ha.2
  have hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
  rcases hd with rfl | rfl | hd
  · have hs : IsClopen D := isClopen_discrete D
    rw [hs.frontier_eq] at ha
    exact ha
  · exact not_ae_domainExitTime_pos_of_dim_one hQ haD hpos
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖y - a‖) := by fun_prop
    have hlim := h _ hc.continuousOn ⟨1, fun x _ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))⟩
    simp only [sub_self, norm_zero, neg_zero, Real.exp_zero] at hlim
    obtain ⟨ω, h1, ⟨h2, h3⟩, h4⟩ := (hpos.and ((ae_eval_domainExitTime_eq hQ hD hpos hlim).and
      (Kallenberg.ae_hittingPos_singleton_eq_top hd (hQ a) 0))).exists
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h2.ne
    rw [← hr, WithTop.untopD_coe] at h3
    have hr0 : 0 < r := WithTop.coe_pos.1 (hr ▸ h1)
    have h5 : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t - a) {0} ω < ((r + 1 : ℝ≥0) : WithTop ℝ≥0) :=
      Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨r, hr0, sub_eq_zero.2 h3, WithTop.coe_lt_coe.2 (lt_add_one r)⟩
    rw [h4] at h5
    exact not_top_lt h5

end Converse

end Kallenberg.Internal.PotentialTheory
