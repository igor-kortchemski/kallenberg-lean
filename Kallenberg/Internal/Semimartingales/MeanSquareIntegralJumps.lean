/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.MartingaleJumpSquares
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralContinuity
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Jumps of the L² integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Jumps of paths -/

section Paths

/-- A jump is at most twice the running supremum. -/
private lemma enorm_pathJump_le {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : IsCadlag fun s ↦ X s ω) (t : ℝ≥0) :
    ‖pathJump (fun s ↦ X s ω) t‖ₑ ≤ 2 * runningSup X t ω := by
  have h1 (s : ℝ≥0) (hs : s ≤ t) : ‖X s ω‖ₑ ≤ runningSup X t ω :=
    le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) ↦ ‖X u ω‖ₑ) s hs le_rfl
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp only [Kallenberg.Internal.Compensator.pathJump_zero, enorm_zero, zero_le]
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have h2 : ‖Function.leftLim (fun s ↦ X s ω) t‖ₑ ≤ runningSup X t ω := by
      refine le_of_tendsto (hX.tendsto_nhdsLT_leftLim t).enorm ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using h1 s (le_of_lt hs)
    rw [pathJump, two_mul]
    exact enorm_sub_le.trans (add_le_add (h1 t le_rfl) h2)

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

open Classical in
/-- The left limit of a stopped path at `t`: the jump at `t` is kept if `t ≤ τ`, and lost if
`τ < t`. -/
private lemma tendsto_stoppedProcess_nhdsLT {M : ℝ≥0 → Ω → ℝ} {ω : Ω} (hM : IsCadlag fun s ↦ M s ω) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) :
    Tendsto (fun s ↦ stoppedProcess M τ s ω) (𝓝[<] t)
      (𝓝 (stoppedProcess M τ t ω - if (t : WithTop ℝ≥0) ≤ τ ω then pathJump (fun s ↦ M s ω) t else 0)) := by
  by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left h, stoppedProcess_eq_of_le h, pathJump, sub_sub_cancel]
    refine (hM.tendsto_nhdsLT_leftLim t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (le_of_lt hs)
    exact (stoppedProcess_eq_of_le (h1.trans h)).symm
  · rw [ite_eq_right h, sub_zero]
    have h1 : τ ω < t := not_le.1 h
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
    have h2 : c < t := by rwa [← hc, WithTop.coe_lt_coe] at h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_gt_nhds h2).filter_mono nhdsWithin_le_nhds] with s hs
    have h3 : τ ω ≤ s := by
      rw [← hc]
      exact WithTop.coe_le_coe.2 hs.le
    rw [stoppedProcess_eq_of_ge h1.le, stoppedProcess_eq_of_ge h3]

/-- Step for [kallenberg2021], Theorem 20.2 (iv): the jumps of the elementary integral of a step
process `V`, with respect to a process `M` with a regular path at `ω`, are `Δ(V · M) = V ΔM`, at all
times. -/
theorem pathJump_stepProcess_integral (V : StepProcess 𝓕) {M : ℝ≥0 → Ω → ℝ} {ω : Ω} (hM : IsCadlag fun s ↦ M s ω) (t : ℝ≥0) :
    pathJump (fun s ↦ V.integral M s ω) t = V.toProcess t ω * pathJump (fun s ↦ M s ω) t := by
  classical
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp only [Kallenberg.Internal.Compensator.pathJump_zero, mul_zero]
  have h1 := tendsto_finsetSum Finset.univ fun k _ ↦
    ((tendsto_stoppedProcess_nhdsLT hM (V.time (Fin.succ k)) t).sub
      (tendsto_stoppedProcess_nhdsLT hM (V.time (Fin.castSucc k)) t)).const_mul (V.coeff k ω)
  refine (pathJump_eq_of_tendsto_nhdsLT (x := fun s ↦ V.integral M s ω) ht h1).trans ?_
  simp only [StepProcess.integral, StepProcess.toProcess]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : V.time k.castSucc ω ≤ V.time k.succ ω := V.mono ω (Fin.castSucc_le_succ k)
  by_cases h3 : (t : WithTop ℝ≥0) ≤ V.time k.castSucc ω
  · have h4 : ω ∉ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} := fun h ↦ absurd h.1 (not_lt.2 h3)
    rw [ite_eq_left h3, ite_eq_left (h3.trans h2), Set.indicator_of_notMem h4]
    ring
  · by_cases h5 : (t : WithTop ℝ≥0) ≤ V.time k.succ ω
    · have h4 : ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} := ⟨not_le.1 h3, h5⟩
      rw [ite_eq_right h3, ite_eq_left h5, Set.indicator_of_mem h4]
      ring
    · have h4 : ω ∉ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} := fun h ↦ h5 h.2
      rw [ite_eq_right h3, ite_eq_right h5, Set.indicator_of_notMem h4]
      ring

end Paths

/-! ### Truncation of the integrand -/

section Truncation

/-- The truncation of `x` at the levels `-k` and `k`. -/
private noncomputable def cutAt (k : ℕ) (x : ℝ) : ℝ := max (-(k : ℝ)) (min x k)

private lemma continuous_cutAt (k : ℕ) : Continuous (cutAt k) := by
  unfold cutAt
  fun_prop

private lemma abs_cutAt_le (k : ℕ) (x : ℝ) : |cutAt k x| ≤ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma cutAt_eq_self {k : ℕ} {x : ℝ} (h : |x| ≤ k) : cutAt k x = x := by
  rw [cutAt, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

private lemma abs_cutAt_le_abs (k : ℕ) (x : ℝ) : |cutAt k x| ≤ |x| := by
  by_cases h : |x| ≤ k
  · rw [cutAt_eq_self h]
  · exact (abs_cutAt_le k x).trans (not_le.1 h).le

private lemma abs_cutAt_sub_le (k : ℕ) (x : ℝ) : |cutAt k x - x| ≤ |x| := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cutAt
  rcases le_total 0 x with hx | hx
  · have h1 : 0 ≤ min x k := le_min hx hk
    rw [max_eq_right (by linarith), abs_of_nonneg hx, abs_le]
    exact ⟨by linarith, by linarith [min_le_left x (k : ℝ)]⟩
  · have h1 : min x k = x := min_eq_left (hx.trans hk)
    rw [h1, abs_of_nonpos hx, abs_le]
    exact ⟨by linarith [le_max_right (-(k : ℝ)) x], by linarith [max_le (by linarith : -(k : ℝ) ≤ 0) hx]⟩

private lemma eventually_cutAt_eq (x : ℝ) : ∀ᶠ k : ℕ in atTop, cutAt k x = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with k hk
  exact cutAt_eq_self (hN.trans (Nat.cast_le.2 hk))

/-- A truncated predictable process is predictable. -/
private lemma isPredictableProcess_cutAt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) (k : ℕ) : IsPredictableProcess 𝓕 P fun t ω ↦ cutAt k (V t ω) := by
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ cutAt k (V' t ω), (continuous_cutAt k).comp_stronglyMeasurable hV', ?_⟩
  filter_upwards [hVV'] with ω h t
  rw [h t]

end Truncation

/-! ### Passage to the limit in the jump identity -/

section Limit

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Almost every path of a local `L²`-martingale is right-continuous with left limits. -/
private lemma ae_isCadlag_of_isLocalL2Martingale {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
  obtain ⟨τ, hτ, hb⟩ := hM.exists_localizing
  exact ae_isCadlag_of_forall_stoppedProcess hτ fun n ↦ (hb n).isCadlag

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.2 (iv): passage to the limit in the jump identity. Let
`J n = U n · M` and `I = V · M`, with `((U n - V)² · ⟨M⟩)_t → 0` for all `t` and `U n ΔM → V ΔM` at
all times, almost surely. If `Δ(J n) = U n ΔM` for every `n`, then `ΔI = V ΔM`, almost surely at all
times together. -/
theorem ae_pathJump_l2MartingaleIntegral_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ} {U J : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hJ : ∀ n, IsL2MartingaleIntegral 𝓕 P M (U n) (J n))
    (hQ : IsPredictableCovariation 𝓕 P M M Q) (hQi : IsIncreasingProcess 𝓕 Q)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖U n s ω - V s ω‖ₑ ^ 2) Q t ω) atTop (𝓝 0))
    (hpt : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ U n t ω * pathJump (fun s ↦ M s ω) t) atTop (𝓝 (V t ω * pathJump (fun s ↦ M s ω) t)))
    (hjump : ∀ n, ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ J n s ω) t = U n t ω * pathJump (fun s ↦ M s ω) t) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * U n t ω + (-1) * V t ω
  let E : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * J n t ω + (-1) * I t ω
  have hD (n : ℕ) (s : ℝ≥0) (ω : Ω) : D n s ω = U n s ω - V s ω := by
    simp only [D]
    ring
  have hE (n : ℕ) (s : ℝ≥0) (ω : Ω) : E n s ω = J n s ω - I s ω := by
    simp only [E]
    ring
  have hDE (n : ℕ) : IsL2MartingaleIntegral 𝓕 P M (D n) (E n) := (isL2MartingaleIntegral_linear h𝓕 (hJ n) hI hI 1 (-1)).1
  have hDlim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖D n s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae
      (fun n ↦ aemeasurable_increasingIntegral_sq hQi (hDE n).integrand.isPredictableProcess t) ?_
    filter_upwards [hlim] with ω h
    simpa only [hD] using h t
  have hsup (t : ℝ≥0) : TendstoInMeasure P (fun n ↦ runningSup (E n) t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ ?_)
      (tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (M := fun _ ↦ M) (Q := fun _ ↦ Q) hDE (fun _ ↦ hQ)
        (t := t + 1) (hDlim (t + 1)))
    exact (monotone_runningSup_and_iSup_eq (E n) ω).1 (le_add_of_nonneg_right zero_le_one)
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_ae_tendsto_runningSup hsup
  filter_upwards [hφlim, hpt, ae_all_iff.2 hjump, ae_isCadlag_of_isLocalL2Martingale hI.isLocalL2Martingale,
    ae_all_iff.2 fun n ↦ ae_isCadlag_of_isLocalL2Martingale (hJ n).isLocalL2Martingale] with ω h1 h2 h3 h4 h5 t
  have h6 (n : ℕ) : pathJump (fun s ↦ E n s ω) t = U n t ω * pathJump (fun s ↦ M s ω) t - pathJump (fun s ↦ I s ω) t := by
    simp only [hE]
    rw [pathJump_sub_of_isCadlag (h5 n) h4 t, h3 n t]
  have h7 (n : ℕ) : IsCadlag fun s ↦ E n s ω := by
    simp only [hE]
    exact (h5 n).fun_sub h4
  have h8 : Tendsto (fun n ↦ ‖pathJump (fun s ↦ E (φ n) s ω) t‖ₑ) atTop (𝓝 0) := by
    have h9 : Tendsto (fun n ↦ 2 * runningSup (E (φ n)) t ω) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (h1 t) (Or.inr ENNReal.ofNat_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h9 (fun _ ↦ zero_le) fun n ↦ enorm_pathJump_le (h7 _) t
  have h9 : Tendsto (fun n ↦ pathJump (fun s ↦ E (φ n) s ω) t) atTop (𝓝 0) := tendsto_zero_iff_enorm_tendsto_zero.2 h8
  have h10 := ((h2 t).comp hφ.tendsto_atTop).sub_const (pathJump (fun s ↦ I s ω) t)
  have h11 := tendsto_nhds_unique (h9.congr fun n ↦ h6 (φ n)) h10
  linarith

end Limit

/-! ### The jumps of the integral -/

section Jumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- If `(a n - a)² c² → 0` in `[0, ∞]`, then `a n c → a c`. -/
private lemma tendsto_mul_of_tendsto_enorm_sq {a : ℕ → ℝ} {b c : ℝ}
    (h : Tendsto (fun n ↦ ‖a n - b‖ₑ ^ 2 * ENNReal.ofReal (c ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ a n * c) atTop (𝓝 (b * c)) := by
  have h1 (n : ℕ) : (‖a n - b‖ₑ ^ 2 * ENNReal.ofReal (c ^ 2)).toReal = (a n * c - b * c) ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (sq_nonneg c)]
    ring
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, h1, ENNReal.toReal_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
  have h4 := ((tendsto_zero_iff_abs_tendsto_zero _).2 h3).add_const (b * c)
  simpa only [sub_add_cancel, zero_add] using h4

/-- Step for [kallenberg2021], Theorem 20.2 (iv), for a bounded integrand: the approximation by
elementary processes is taken for the clock `⟨M⟩_t + ∑_{s ≤ t} (ΔM_s)²`. -/
private lemma ae_pathJump_l2MartingaleIntegral_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hQ : IsPredictableCovariation 𝓕 P M M Q) (hQi : IsIncreasingProcess 𝓕 Q)
    {C : ℝ} (hC : ∀ t ω, |V t ω| ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  have hM := hI.integrator
  have hMcad := ae_isCadlag_of_isLocalL2Martingale hM
  obtain ⟨hSad, hSmono, hSrc, hSjump⟩ := adapted_tsum_sq_pathJump h𝓕 (fun t ↦ (hM.stronglyAdapted t).measurable) hMcad
    (lintegral_tsum_sq_pathJump_le.2 hM)
  set S : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ M r ω) (s : ℝ≥0)) ^ 2
  obtain ⟨W, hW, hWlim⟩ := exists_isElementary_bounded_tendsto_increasingIntegral (𝓕 := 𝓕) (P := P)
    (A := fun t ω ↦ Q t ω + S t ω) (V := V)
    (fun t ↦ ((hQi.adapted t).mono (𝓕.le t) le_rfl).add ((hSad t).mono (𝓕.le t) le_rfl))
    (by
      filter_upwards [hSmono, hSrc] with ω h1 h2
      exact ⟨(hQi.mono ω).add h1, (hQi.isRightContinuous ω).fun_add h2⟩)
    one_le_two hI.integrand.isPredictableProcess (.of_forall fun ω t ↦ hC t ω)
  simp only [ENNReal.rpow_two] at hWlim
  -- the integral for the clock is the sum of the integrals for `Q` and `S`
  have hsum : ∀ᵐ ω ∂P, ∀ n t, increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) (fun t ω ↦ Q t ω + S t ω) t ω =
      increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω +
        increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) S t ω := by
    filter_upwards [hSmono, hSrc] with ω h1 h2 n t
    simp only [increasingIntegral]
    rw [pathMeasure_add (hQi.mono ω) (hQi.isRightContinuous ω) h1 h2, Measure.restrict_add, lintegral_add_measure]
  refine ae_pathJump_l2MartingaleIntegral_of_tendsto h𝓕 hI (fun n ↦ isL2MartingaleIntegral_of_isElementary h𝓕 hM (hW n).1) hQ hQi
    ?_ ?_ fun n ↦ ?_
  · filter_upwards [hWlim, hsum] with ω h1 h2 t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 t) (fun _ ↦ zero_le) fun n ↦ ?_
    simp only [h2 n t]
    exact le_self_add
  · filter_upwards [hWlim, hsum, hSmono, hSrc, hSjump] with ω h1 h2 h3 h4 h5 t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · simp only [Kallenberg.Internal.Compensator.pathJump_zero, mul_zero, tendsto_const_nhds]
    refine tendsto_mul_of_tendsto_enorm_sq ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 t) (fun _ ↦ zero_le) fun n ↦ ?_
    have h6 : pathMeasure (fun s ↦ S s ω) {t} = ENNReal.ofReal (pathJump (fun s ↦ M s ω) t ^ 2) := by
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec h3 h4).2.1 t]
      exact congrArg ENNReal.ofReal (h5 t)
    simp only [h2 n t]
    refine le_trans ?_ le_add_self
    calc ‖(W n).toProcess t ω - V t ω‖ₑ ^ 2 * ENNReal.ofReal (pathJump (fun s ↦ M s ω) t ^ 2)
        = ∫⁻ s in {t}, ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure fun s ↦ S s ω := by
          rw [lintegral_singleton, h6]
      _ ≤ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) S t ω :=
          lintegral_mono_set (Set.singleton_subset_iff.2 ⟨ht, le_rfl⟩)
  · filter_upwards [hMcad] with ω h t
    exact pathJump_stepProcess_integral (W n) h t

/-- [kallenberg2021], Theorem 20.2 (iv): `Δ(V · M) = V ΔM`, almost surely at all times together. -/
theorem ae_pathJump_l2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  have hM := hI.integrator
  have hV := hI.integrand
  obtain ⟨-, Q, hQc, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hQi := hQc.isIncreasingProcess
  have hQ : IsPredictableCovariation 𝓕 P M M Q := (hiff Q).2 (.of_forall fun _ _ ↦ rfl)
  have hcut (k : ℕ) : IsPredictableL2Integrand 𝓕 P M fun t ω ↦ cutAt k (V t ω) := by
    refine isPredictableL2Integrand_of_enorm_le (isPredictableProcess_cutAt hV.isPredictableProcess k) hV (.of_forall fun ω t _ ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_cutAt_le_abs k _)
  choose J hJ using fun k ↦ exists_isL2MartingaleIntegral h𝓕 hM (hcut k)
  refine ae_pathJump_l2MartingaleIntegral_of_tendsto h𝓕 hI hJ hQ hQi ?_ (.of_forall fun ω t ↦ ?_) fun k ↦
    ae_pathJump_l2MartingaleIntegral_of_bounded h𝓕 (hJ k) hQ hQi fun t ω ↦ abs_cutAt_le k (V t ω)
  · filter_upwards [ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hQ,
      ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess] with ω h1 h2 t
    have h3 := tendsto_lintegral_of_dominated_convergence (μ := (pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 t))
      (F := fun (k : ℕ) s ↦ ‖cutAt k (V s ω) - V s ω‖ₑ ^ 2) (f := fun _ ↦ 0) (fun s ↦ ‖V s ω‖ₑ ^ 2)
      (fun k ↦ (((continuous_cutAt k).measurable.comp h2).sub h2).enorm.pow_const 2)
      (fun k ↦ .of_forall fun s ↦ by
        refine pow_le_pow_left' ?_ 2
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_cutAt_sub_le k _))
      (h1 t).ne
      (.of_forall fun s ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_cutAt_eq (V s ω)] with k hk
        simp [hk]))
    simpa only [lintegral_zero, increasingIntegral] using h3
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutAt_eq (V t ω)] with k hk
    rw [hk]

end Jumps

end Kallenberg.Internal.Semimartingales
