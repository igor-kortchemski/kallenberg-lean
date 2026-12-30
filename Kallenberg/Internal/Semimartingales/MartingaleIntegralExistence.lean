/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FirstMomentNormComparison
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.StepIntegralBilinearity
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Semimartingales.OptionalCovariationCauchySchwarz
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.CovariationEnergy
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates

/-! # Existence of the integral of a process of L(M)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Limits of paths and of sequences -/

section Paths

/-- A uniform limit of regular paths is regular. -/
private lemma isCadlag_of_forall_enorm_sub_le {x : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ} (hx : ∀ n, IsCadlag (x n)) {r : ℕ → ℝ≥0∞}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ n t, ‖x n t - y t‖ₑ ≤ r n) : IsCadlag y := by
  have hunif (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ t, |x n t - y t| < ε := by
    obtain ⟨n, hn⟩ := (hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨n, fun t ↦ ?_⟩
    have h1 := (h n t).trans_lt hn
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at h1
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hunif (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 ((hx n).isRightContinuous a).tendsto (ε / 3) (by positivity)] with s hs
    have h1 := abs_lt.1 (hn s)
    have h2 := abs_lt.1 (hn a)
    rw [Real.dist_eq] at hs ⊢
    have h3 := abs_lt.1 hs
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rcases eq_or_neBot (𝓝[<] a) with h0 | h0
    · exact ⟨0, by rw [h0]; exact tendsto_bot⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨n, hn⟩ := hunif (ε / 4) (by positivity)
    obtain ⟨l, hl⟩ := (hx n).tendsto_nhdsLT a
    refine ⟨y '' {s | dist (x n s) l < ε / 4}, image_mem_map (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩
    have h1 := abs_lt.1 (hn s)
    have h2 := abs_lt.1 (hn u)
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hs hu
    have h3 := abs_lt.1 hs
    have h4 := abs_lt.1 hu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- A real sequence whose increments have a finite sum of bounds converges to its upper limit, with
a bound of the distance by the tails. -/
private lemma tendsto_limsup_and_enorm_sub_le {x : ℕ → ℝ} {b : ℕ → ℝ≥0∞} (h : ∀ n, ‖x (n + 1) - x n‖ₑ ≤ b n) (hb : ∑' n, b n ≠ ∞) :
    Tendsto x atTop (𝓝 (limsup x atTop)) ∧ ∀ n, ‖x n - limsup x atTop‖ₑ ≤ ∑' i, b (i + n) := by
  have h1 (n : ℕ) : edist (x n) (x n.succ) ≤ b n := by
    rw [edist_comm, edist_eq_enorm_sub]
    exact h n
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top b h1 hb)
  rw [hl.limsup_eq]
  refine ⟨hl, fun n ↦ ?_⟩
  have h2 := edist_le_tsum_of_edist_le_of_tendsto b h1 hl n
  rw [edist_eq_enorm_sub] at h2
  simpa only [add_comm n] using h2

/-- Nonnegative variables whose means have a finite sum have almost surely a finite sum. -/
private lemma ae_tsum_ne_top_of_lintegral_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : ℕ → Ω → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) P) {a : ℕ → ℝ≥0∞} (h : ∀ n, ∫⁻ ω, F n ω ∂P ≤ a n) (ha : ∑' n, a n ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' n, F n ω ≠ ∞ := by
  have h1 : ∫⁻ ω, ∑' n, F n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum hF]
    exact ne_top_of_le_ne_top ha (ENNReal.tsum_le_tsum h)
  exact (ae_lt_top' (AEMeasurable.tsum hF) h1).mono fun ω h ↦ h.ne

end Paths

/-! ### Limits of local martingales -/

section Limits

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- The maximum of a stopped regular local martingale is a random variable. -/
private lemma aemeasurable_totalSup_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {L : ℝ≥0 → Ω → ℝ} (hL : IsLocalMartingale 𝓕 P L)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (totalSup (stoppedProcess L τ)) P := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω := hc.mono fun ω h ↦ h.isRightContinuous
  exact aemeasurable_totalSup _
    (fun t ↦ ((stronglyAdapted_stoppedProcess_of_rc h𝓕 hL.stronglyAdapted hrc hτ t).mono (𝓕.le t)).aemeasurable)
    (hrc.mono fun ω h ↦ isRightContinuous_stoppedProcess h τ)

/-- Step for [kallenberg2021], Theorem 20.13, completeness: let `J n` be regular local martingales,
`0` at time `0`, and `σ k` a localizing sequence such that the maximum of `J n` on `[0, σ k]` has a
finite mean, and that of `J i - J j` has a mean at most `a j`, for `k ≤ j ≤ i`, where `∑ a j < ∞`.
Then `J n` converges to a regular local martingale `I`, `0` at time `0`, and the maximum of
`I - J j` on `[0, σ k]` has a mean at most `a j`, for `k ≤ j`. -/
theorem exists_isLocalMartingale_of_lintegral_totalSup_sub_le (h𝓕 : 𝓕.IsCompleteFor P) {J : ℕ → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ n, IsLocalMartingale 𝓕 P (J n)) (hJc : ∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ J n t ω) (hJ0 : ∀ n, ∀ᵐ ω ∂P, J n 0 ω = 0)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P)
    (hfin : ∀ k n, ∫⁻ ω, totalSup (stoppedProcess (J n) (σ k)) ω ∂P < ∞) {a : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ∞)
    (hstep : ∀ k j i, k ≤ j → j ≤ i → ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ J i t ω - J j t ω) (σ k)) ω ∂P ≤ a j) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P I ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω) ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧
      ∀ k j, k ≤ j → ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ I t ω - J j t ω) (σ k)) ω ∂P ≤ a j := by
  have hJrc (n : ℕ) : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ J n t ω := (hJc n).mono fun ω h ↦ h.isRightContinuous
  have hDm (k i j : ℕ) : AEMeasurable (totalSup (stoppedProcess (fun t ω ↦ J i t ω - J j t ω) (σ k))) P := by
    refine aemeasurable_totalSup_stoppedProcess h𝓕 (IsLocalMartingale.sub h𝓕 (hJ i) (hJ j) (hJrc i) (hJrc j)) ?_ (hσ.isStoppingTime k)
    filter_upwards [hJc i, hJc j] with ω h1 h2 using h1.fun_sub h2
  let b : ℕ → ℕ → Ω → ℝ≥0∞ := fun k n ω ↦ totalSup (stoppedProcess (fun t ω ↦ J (n + 1 + k) t ω - J (n + k) t ω) (σ k)) ω
  have hb : ∀ᵐ ω ∂P, ∀ k, ∑' n, b k n ω ≠ ∞ := ae_all_iff.2 fun k ↦ by
    refine ae_tsum_ne_top_of_lintegral_le (fun n ↦ hDm k _ _) (a := fun n ↦ a (n + k)) (fun n ↦ hstep k _ _ (by omega) (by omega)) ?_
    exact ne_top_of_le_ne_top ha (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k) a)
  let I : ℝ≥0 → Ω → ℝ := fun t ω ↦ limsup (fun n ↦ J n t ω) atTop
  -- the limit, uniform on `[0, σ k]`
  have hlim : ∀ᵐ ω ∂P, ∀ k t, Tendsto (fun n ↦ stoppedProcess (J (n + k)) (σ k) t ω) atTop (𝓝 (stoppedProcess I (σ k) t ω)) ∧
      ∀ n, ‖stoppedProcess (J (n + k)) (σ k) t ω - stoppedProcess I (σ k) t ω‖ₑ ≤ ∑' i, b k (i + n) ω := by
    filter_upwards [hb] with ω h k t
    simp only [stoppedProcess]
    set v : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ k ω)).untopA with hv
    have h1 := tendsto_limsup_and_enorm_sub_le (x := fun n ↦ J (n + k) v ω) (b := fun n ↦ b k n ω)
      (fun n ↦ le_iSup (fun s ↦ ‖stoppedProcess (fun t ω ↦ J (n + 1 + k) t ω - J (n + k) t ω) (σ k) s ω‖ₑ) t) (h k)
    have h2 : limsup (fun n ↦ J (n + k) v ω) atTop = I v ω := limsup_nat_add (fun n ↦ J n v ω) k
    rw [h2] at h1
    exact h1
  have hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ J n t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [hlim, hσ.tendsto_top] with ω h1 h2 t
    obtain ⟨k, hk⟩ := (h2.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have h3 := (h1 k t).1
    simp only [stoppedProcess_eq_of_le (le_of_lt hk)] at h3
    exact (tendsto_add_atTop_iff_nat k).1 h3
  have hIc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω := by
    refine ae_isCadlag_of_forall_stoppedProcess hσ fun k ↦ ?_
    filter_upwards [hlim, hb, ae_all_iff.2 hJc] with ω h1 h2 h3
    exact isCadlag_of_forall_enorm_sub_le (x := fun n t ↦ stoppedProcess (J (n + k)) (σ k) t ω)
      (fun n ↦ isCadlag_stoppedProcess (h3 _) _) (ENNReal.tendsto_sum_nat_add _ (h2 k)) fun n t ↦ (h1 k t).2 n
  have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω := hIc.mono fun ω h ↦ h.isRightContinuous
  have hIa : StronglyAdapted 𝓕 I := fun t ↦
    stronglyMeasurable_of_tendsto_ae h𝓕 (fun n ↦ (hJ n).stronglyAdapted t) (hconv.mono fun ω h ↦ h t)
  -- the bound of the means
  have hbound (k j : ℕ) (hkj : k ≤ j) : ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ I t ω - J j t ω) (σ k)) ω ∂P ≤ a j := by
    calc ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ I t ω - J j t ω) (σ k)) ω ∂P
        ≤ ∫⁻ ω, liminf (fun i ↦ totalSup (stoppedProcess (fun t ω ↦ J i t ω - J j t ω) (σ k)) ω) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hconv] with ω h
          refine iSup_le fun t ↦ ?_
          have h1 := ((h (min (t : WithTop ℝ≥0) (σ k ω)).untopA).sub_const
            (J j (min (t : WithTop ℝ≥0) (σ k ω)).untopA ω)).enorm
          refine h1.liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun i ↦ ?_))
          exact le_iSup (fun s ↦ ‖stoppedProcess (fun t ω ↦ J i t ω - J j t ω) (σ k) s ω‖ₑ) t
      _ ≤ liminf (fun i ↦ ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ J i t ω - J j t ω) (σ k)) ω ∂P) atTop :=
          lintegral_liminf_le' fun i ↦ hDm k i j
      _ ≤ a j := liminf_le_of_le (by isBoundedDefault) fun c hc ↦ by
          obtain ⟨i, h1, h2⟩ := (hc.and (eventually_ge_atTop j)).exists
          exact h1.trans (hstep k j i hkj h2)
  refine ⟨I, (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hIrc hσ).2 fun k ↦ isLocalMartingale_of_martingale ?_, hIc, ?_, hbound⟩
  · refine martingale_of_tendsto_lintegral (f := fun n ↦ stoppedProcess (J (n + k)) (σ k)) (fun n ↦ ?_)
      (stronglyAdapted_stoppedProcess_of_rc h𝓕 hIa hIrc (hσ.isStoppingTime k)) fun t ↦ ?_
    · refine (martingale_and_uniformIntegrable_of_lintegral_totalSup_lt_top
        (isLocalMartingale_stoppedProcess h𝓕 (hJ _) (hJrc _) (hσ.isStoppingTime k)) ?_ ?_ (hfin k _)).1
      · filter_upwards [hJc (n + k)] with ω h using isCadlag_stoppedProcess h _
      · filter_upwards [hJ0 (n + k)] with ω h
        rwa [stoppedProcess_zero_time]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_add_atTop_iff_nat k).2 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha)) (fun _ ↦ zero_le) fun n ↦ ?_
      refine le_trans (lintegral_mono fun ω ↦ ?_) (hbound k (n + k) (by omega))
      rw [enorm_sub_rev]
      exact le_iSup (fun s ↦ ‖stoppedProcess (fun t ω ↦ I t ω - J (n + k) t ω) (σ k) s ω‖ₑ) t
  · filter_upwards [hconv, ae_all_iff.2 hJ0] with ω h1 h2
    have h3 := h1 0
    simp only [h2] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds

end Limits

/-! ### The maximum of `(V² · Q)^{1/2}` up to an optional time -/

section Energy

variable {Ω : Type*}

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

end Energy

/-! ### The norm comparison up to an optional time -/

section Norm

/-- Step for [kallenberg2021], Theorem 20.13, from Theorem 20.12 for `p = 1`: there is a constant
`c` such that, for every integral `I = V · M`, with `Q = [M]`, and every optional time `τ`, the
maximum of `I` on `[0, τ]` has a mean at most `c E (V² · Q)_τ^{1/2}`. The expectations are in
`[0, ∞]`. -/
theorem exists_lintegral_totalSup_stoppedProcess_localMartingaleIntegral_le :
    ∃ c : ℝ≥0, ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ (M V I Q : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0),
        IsLocalMartingaleIntegral 𝓕 P M V I → IsOptionalCovariation 𝓕 P M M Q → IsStoppingTime 𝓕 τ →
          ∫⁻ ω, totalSup (stoppedProcess I τ) ω ∂P ≤ c * ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
            increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P := by
  obtain ⟨c, -, hc⟩ := exists_lintegral_totalSup_rpow_one_le_optionalCovariation.{u}
  refine ⟨c, fun Ω m P _ 𝓕 _ h𝓕 M V I Q τ hI hQ hτ ↦ ?_⟩
  have hR := isOptionalCovariation_localMartingaleIntegral_self h𝓕 hI hQ
  have h1 := (hc Ω m P 𝓕 h𝓕 _ _ (isLocalMartingale_stoppedProcess h𝓕 hI.isLocalMartingale
    (hI.isCadlag.mono fun ω h ↦ h.isRightContinuous) hτ) (hI.isCadlag.mono fun ω h ↦ isCadlag_stoppedProcess h τ)
    (hI.zero.mono fun ω h ↦ by rwa [stoppedProcess_zero_time]) (isOptionalCovariation_stoppedProcess h𝓕 hR hτ).2).1
  simp only [ENNReal.rpow_one] at h1
  refine h1.trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
  filter_upwards [ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 hI hQ] with ω h2
  refine rpow_half_le_iff.2 (iSup_le fun t ↦ ?_)
  simp only [stoppedProcess]
  rw [h2, ← rpow_half_le_iff]
  refine le_iSup₂_of_le (min (t : WithTop ℝ≥0) (τ ω)).untopA ?_ le_rfl
  rw [coe_untopA_min]
  exact min_le_right _ _

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The terminal value of `[X]` is a random variable. -/
private lemma aemeasurable_terminalValue_of_isOptionalCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) : AEMeasurable (terminalValue Q) P := by
  have hX := (isSemimartingale_of_isOptionalCovariation hQ).1
  have ha := ((exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ).1
  have hP : P.IsComplete := h𝓕.isComplete
  exact aemeasurable_terminalValue_of_ae_mono (fun t ↦ ((ha t).mono (𝓕.le t) le_rfl).aemeasurable)
    (ae_monotone_of_isOptionalCovariation_self h𝓕 hQ)

end Norm

/-! ### Truncation of the integrand -/

section Cutoff

private lemma abs_cutoff_sub_cutoff_le {i j : ℕ} (hij : j ≤ i) (x : ℝ) : |cutoff i x - cutoff j x| ≤ |x - cutoff j x| := by
  have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
  unfold cutoff
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact le_rfl
  · exact absurd (h2.trans hij') h1
  · simp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

end Cutoff

/-! ### Existence of the integral -/

section Existence

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.13, property (iii) in the limit: let `J n = U n · M` with
`U n → V` and `|U n| ≤ |V|`, for `V` in `L(M)`, and let the maximum of `I - J n` on `[0, σ k]` have
a mean at most `a n` for `k ≤ n`, where `∑ a n < ∞`. Then `[I, N] = V · [M, N]`. -/
private lemma isOptionalCovariation_of_lintegral_totalSup_sub_le (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    {U J : ℕ → ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hU : ∀ n, IsPredictableProcess 𝓕 P (U n)) (hUV : ∀ n s ω, |U n s ω| ≤ |V s ω|)
    (hlim : ∀ s ω, Tendsto (fun n ↦ U n s ω) atTop (𝓝 (V s ω))) (hJ : ∀ n, IsLocalMartingaleIntegral 𝓕 P M (U n) (J n))
    (hI : IsLocalMartingale 𝓕 P I) (hIc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω) (hI0 : ∀ᵐ ω ∂P, I 0 ω = 0)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P) {a : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ∞)
    (hbound : ∀ k j, k ≤ j → ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ I t ω - J j t ω) (σ k)) ω ∂P ≤ a j)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsLocalMartingale 𝓕 P N) (hNc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω)
    (hC : IsOptionalCovariation 𝓕 P M N C) : IsOptionalCovariation 𝓕 P I N (finiteVariationIntegral V C) := by
  have hsm := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1
  have hNs := hsm N hN hNc
  obtain ⟨D, hD⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (hsm I hI hIc) hNs).1
  obtain ⟨R, hR⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNs hNs).1
  let L : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * I t ω + (-1) * J n t ω
  have hLe (n : ℕ) : L n = fun t ω ↦ I t ω - J n t ω := funext fun t ↦ funext fun ω ↦ by simp only [L]; ring
  have hL (n : ℕ) : IsLocalMartingale 𝓕 P (L n) := by
    rw [hLe]
    exact IsLocalMartingale.sub h𝓕 hI (hJ n).isLocalMartingale (hIc.mono fun ω h ↦ h.isRightContinuous)
      ((hJ n).isCadlag.mono fun ω h ↦ h.isRightContinuous)
  have hLc (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L n t ω := by
    rw [hLe]
    filter_upwards [hIc, (hJ n).isCadlag] with ω h1 h2 using h1.fun_sub h2
  have hL0 (n : ℕ) : ∀ᵐ ω ∂P, L n 0 ω = 0 := by
    filter_upwards [hI0, (hJ n).zero] with ω h1 h2
    simp only [L, h1, h2, mul_zero, add_zero]
  have hLN (n : ℕ) : IsOptionalCovariation 𝓕 P (L n) N fun t ω ↦ 1 * D t ω + (-1) * finiteVariationIntegral (U n) C t ω :=
    isOptionalCovariation_linear h𝓕 hD ((hJ n).isOptionalCovariation N C hN hNc hC) 1 (-1)
  choose S hS using fun n ↦ (exists_isOptionalCovariation_and_unique h𝓕 (hsm _ (hL n) (hLc n)) (hsm _ (hL n) (hLc n))).1
  -- the brackets of the differences tend to `0` on `[0, σ k]`
  obtain ⟨c, -, hc⟩ := exists_lintegral_totalSup_rpow_one_le_optionalCovariation.{u}
  have hSσ (k n : ℕ) := (isOptionalCovariation_stoppedProcess h𝓕 (hS n) (hσ.isStoppingTime k)).2
  have hSle (k n : ℕ) (hkn : k ≤ n) : ∫⁻ ω, terminalValue (stoppedProcess (S n) (σ k)) ω ^ (1 / 2 : ℝ) ∂P ≤ c * a n := by
    have h1 := (hc Ω m P 𝓕 h𝓕 _ _ (isLocalMartingale_stoppedProcess h𝓕 (hL n)
      ((hLc n).mono fun ω h ↦ h.isRightContinuous) (hσ.isStoppingTime k)) ((hLc n).mono fun ω h ↦ isCadlag_stoppedProcess h _)
      ((hL0 n).mono fun ω h ↦ by rwa [stoppedProcess_zero_time]) (hSσ k n)).2
    simp only [ENNReal.rpow_one] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    rw [hLe]
    exact hbound k n hkn
  have hS0 : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun n ↦ terminalValue (stoppedProcess (S n) (σ k)) ω ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h1 : ∑' n, c * a (n + k) ≠ ∞ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top ha (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k) a))
    filter_upwards [ae_tsum_ne_top_of_lintegral_le (F := fun n ω ↦ terminalValue (stoppedProcess (S (n + k)) (σ k)) ω ^ (1 / 2 : ℝ))
      (fun n ↦ (aemeasurable_terminalValue_of_isOptionalCovariation_self h𝓕 (hSσ k _)).pow_const _)
      (fun n ↦ hSle k (n + k) (by omega)) h1] with ω h2
    exact (tendsto_add_atTop_iff_nat k).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2)
  -- identification of `[I, N]`
  obtain ⟨-, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (isSemimartingale_of_isOptionalCovariation hC).1 hNs).2.2 C hC
  refine IsOptionalCovariation.congr h𝓕 hD (.refl P I) (.refl P N) ?_
  filter_upwards [hS0, hσ.tendsto_top, ae_all_iff.2 fun n ↦ ae_enorm_optionalCovariation_le h𝓕 (hLN n) (hS n) hR, hCc, hCv,
    ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hM hV hC, ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess,
    ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hU n)] with ω h1 h2 h3 h4 h5 h6 h7 h8 t
  obtain ⟨k, hk⟩ := (h2.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h9 : Tendsto (fun n ↦ finiteVariationIntegral (U n) C t ω) atTop (𝓝 (finiteVariationIntegral V C t ω)) :=
    (tendsto_pathIntegral_of_dominated (t := t) (g := fun s ↦ |V s ω|) h5 h4.isRightContinuous
      (fun n ↦ (h8 n).aestronglyMeasurable) (integrableOn_of_lintegral_lt_top h7 (h6 t)).abs
      (fun n ↦ .of_forall fun s ↦ hUV n s ω) (.of_forall fun s ↦ hlim s ω)).2 t le_rfl
  have h10 : Tendsto (fun n ↦ ‖1 * D t ω + (-1) * finiteVariationIntegral (U n) C t ω‖ₑ) atTop (𝓝 0) := by
    have h11 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (R t ω) ^ (1 / 2 : ℝ)) (h1 k)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    rw [zero_mul] at h11
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h11 (fun _ ↦ zero_le) fun n ↦ ?_
    refine ((h3 n t).1.trans (h3 n t).2).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) _
    have h12 := le_iSup (fun s ↦ ENNReal.ofReal (stoppedProcess (S n) (σ k) s ω)) t
    simp only [stoppedProcess_eq_of_le (le_of_lt hk)] at h12
    exact h12
  have h13 := ((h9.const_mul (-1)).const_add (1 * D t ω)).enorm
  have h14 := tendsto_nhds_unique h13 h10
  rw [enorm_eq_zero] at h14
  linarith

/-- [kallenberg2021], Theorem 20.13 (Meyer), existence and (iii): for a regular local martingale `M`
and `V` in `L(M)`, there is a regular local martingale `V · M`, `0` at time `0`, with
`[V · M, N] = V · [M, N]` for every regular local martingale `N`. -/
theorem exists_isLocalMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I := by
  obtain ⟨Q, hQ, σ, hσ, hfin⟩ := hV.exists_localizing
  have hVp := hV.isPredictableProcess
  have hMs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad
  -- the integrals of the truncations
  choose J₀ hJ₀ using fun n ↦ (exists_isPredictableIntegral_and_unique h𝓕 hMs (isLocallyBoundedPredictable_cutoff hVp n)).1
  have hJ₀' (n : ℕ) := isLocalMartingaleIntegral_of_isPredictableIntegral h𝓕 hM (hJ₀ n)
  obtain ⟨c, hc⟩ := exists_lintegral_totalSup_stoppedProcess_localMartingaleIntegral_le.{u}
  have hlim (k : ℕ) : Tendsto (fun n ↦ c * ∫⁻ ω, energy (fun s ω ↦ V s ω - cutoff n (V s ω)) Q (σ k) ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_energy h𝓕 (W := fun n s ω ↦ V s ω - cutoff n (V s ω)) hQ hVp
      (fun n ↦ isPredictableProcess_comp hVp (measurable_id.sub (measurable_cutoff n))) (hσ.isStoppingTime k) (hfin k)
      (fun n s ω ↦ abs_sub_cutoff_le_abs n _) fun s ω ↦ (eventually_cutoff_eq (V s ω)).mono fun n hn ↦ by rw [hn, sub_self]
    have h2 := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h2
  obtain ⟨φ, hφ, hφle⟩ := extraction_forall_of_eventually (P := fun j n ↦ ∀ k ∈ Set.Iic j,
    c * ∫⁻ ω, energy (fun s ω ↦ V s ω - cutoff n (V s ω)) Q (σ k) ω ∂P ≤ 2⁻¹ ^ j) fun j ↦
      (eventually_all_finite (Set.finite_Iic j)).2 fun k _ ↦
        ((hlim k).eventually (gt_mem_nhds (ENNReal.pow_pos (by norm_num) j))).mono fun n hn ↦ hn.le
  have ha : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j ≠ ∞ := (tsum_geometric_lt_top.2 (by norm_num)).ne
  have hstep (k j i : ℕ) (hkj : k ≤ j) (hji : j ≤ i) :
      ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ J₀ (φ i) t ω - J₀ (φ j) t ω) (σ k)) ω ∂P ≤ 2⁻¹ ^ j := by
    have h1 := (isLocalMartingaleIntegral_linear h𝓕 (hJ₀' (φ i)) (hJ₀' (φ j)) (hJ₀' (φ j)) 1 (-1)).1
    have h2 := hc Ω m P 𝓕 h𝓕 _ _ _ Q (σ k) h1 hQ (hσ.isStoppingTime k)
    rw [show (fun t ω ↦ 1 * J₀ (φ i) t ω + (-1) * J₀ (φ j) t ω) = fun t ω ↦ J₀ (φ i) t ω - J₀ (φ j) t ω from
      funext fun t ↦ funext fun ω ↦ by ring] at h2
    refine (h2.trans (mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _)).trans (hφle j k hkj)
    refine energy_mono (V := fun s ω ↦ V s ω - cutoff (φ j) (V s ω)) fun s ↦ ?_
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact abs_cutoff_sub_cutoff_le (hφ.monotone hji) _
  have hJfin (k n : ℕ) : ∫⁻ ω, totalSup (stoppedProcess (J₀ (φ n)) (σ k)) ω ∂P < ∞ := by
    refine (hc Ω m P 𝓕 h𝓕 _ _ _ Q (σ k) (hJ₀' (φ n)) hQ (hσ.isStoppingTime k)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono fun ω ↦ ?_).trans_lt (hfin k)))
    exact energy_mono (V := V) fun s ↦ abs_cutoff_le_abs _ _
  obtain ⟨I, hI, hIc, hI0, hIb⟩ := exists_isLocalMartingale_of_lintegral_totalSup_sub_le h𝓕
    (fun n ↦ (hJ₀' (φ n)).isLocalMartingale) (fun n ↦ (hJ₀' (φ n)).isCadlag) (fun n ↦ (hJ₀' (φ n)).zero) hσ hJfin ha hstep
  exact ⟨I, hM, hcad, hV, hI, hIc, hI0, fun N C hN hNc hC ↦
    isOptionalCovariation_of_lintegral_totalSup_sub_le h𝓕 (U := fun n s ω ↦ cutoff (φ n) (V s ω)) hM hV
      (fun n ↦ isPredictableProcess_comp hVp (measurable_cutoff _)) (fun n s ω ↦ abs_cutoff_le_abs _ _)
      (fun s ω ↦ tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (eventually_cutoff_eq (V s ω))).mono fun n hn ↦ hn.symm))
      (fun n ↦ hJ₀' (φ n)) hI hIc hI0 hσ ha hIb hN hNc hC⟩

end Existence

end Kallenberg.Internal.Semimartingales
