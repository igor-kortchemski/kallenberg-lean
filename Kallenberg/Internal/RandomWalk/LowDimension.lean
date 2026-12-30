/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.Definitions
import Kallenberg.Internal.RandomWalk.Occupation
import Mathlib.Probability.StrongLaw

/-! # Auxiliary results ([kallenberg2021], 12.2)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RecurrenceCriteria`.

* Recurrence when `X n / n → 0` in probability: if the walk is not recurrent, the expected number of
  visits to `[-1, 1]` is finite, so by 12.3 the one to `[-r, r]` is at most linear in `r`, with some
  slope `s`. But for `K > s`, the walk is in `[-r, r]` with probability at least `1 / 2` at most of
  the times `n ≤ K r`.
* Mean zero: the strong law of large numbers.
* Mean in `(0, ∞]`: the strong law for the steps truncated from above at a level where the mean is
  still positive. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The condition `E ξ ∈ (0, ∞]` for a real variable: the integral of the negative part is less than
the integral of the positive part, in `[0, ∞]`. It means that `ξ` is integrable with positive mean,
or that its negative part is integrable and its positive part is not. -/
theorem lintegral_neg_lt_lintegral_pos_iff {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) :
    ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P < ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P ↔
      (Integrable ξ P ∧ 0 < ∫ ω, ξ ω ∂P) ∨
        (∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P < ∞ ∧ ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P = ∞) := by
  constructor
  · intro h
    by_cases htop : ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P = ∞
    · exact Or.inr ⟨h.trans_le le_top, htop⟩
    · have hle : ∫⁻ ω, ‖ξ ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P + ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P := by
        rw [← lintegral_add_left' hξ.ennreal_ofReal]
        refine lintegral_mono fun ω ↦ ?_
        rw [Real.enorm_eq_ofReal_abs]
        rcases abs_cases (ξ ω) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact le_self_add
        · rw [h1]; exact le_add_self
      have hint : Integrable ξ P :=
        ⟨hξ.aestronglyMeasurable, hle.trans_lt (ENNReal.add_lt_top.2 ⟨Ne.lt_top htop, h.trans_le le_top⟩)⟩
      refine Or.inl ⟨hint, ?_⟩
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_pos]
      exact (ENNReal.toReal_lt_toReal h.ne_top htop).2 h
  · rintro (⟨hint, hpos⟩ | ⟨h1, h2⟩)
    · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_pos] at hpos
      exact (ENNReal.toReal_lt_toReal hint.neg.lintegral_lt_top.ne hint.lintegral_lt_top.ne).1 hpos
    · rwa [h2]

end Checks

section Items

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma ae_eq_sum_step {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = ∑ i ∈ Finset.range n, (X (i + 1) ω - X i ω) := by
  filter_upwards [hX.zero_ae] with ω hω n
  rw [Finset.sum_range_sub (fun i ↦ X i ω), hω, sub_zero]

private lemma ae_step_zero_eq {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    (fun ω ↦ X (0 + 1) ω - X 0 ω) =ᵐ[P] X 1 := by
  filter_upwards [hX.zero_ae] with ω hω
  simp [hω]

private lemma aemeasurable_walk {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) : AEMeasurable (X n) P := by
  have h : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, (X (i + 1) ω - X i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX.identDistrib_step i).aemeasurable_fst
  exact h.congr ((ae_eq_sum_step hX).mono fun ω hω ↦ (hω n).symm)

/-- The strong law of large numbers for a measurable function of the steps of a random walk. -/
private lemma strong_law_step {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X 1 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, g (X (i + 1) ω - X i ω)) / n) atTop
      (𝓝 (∫ ω, g (X 1 ω) ∂P)) := by
  have h0 : (fun ω ↦ g (X (0 + 1) ω - X 0 ω)) =ᵐ[P] fun ω ↦ g (X 1 ω) := (ae_step_zero_eq hX).fun_comp g
  have h := strong_law_ae_real (fun i ω ↦ g (X (i + 1) ω - X i ω)) (hint.congr h0.symm)
    (fun i j hij ↦ (hX.iIndepFun_step.indepFun hij).comp hg hg) fun i ↦ (hX.identDistrib_step i).comp hg
  rwa [integral_congr_ae h0] at h

variable [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 12.2, `d = 1`: a random walk in `ℝ` with `X n / n → 0` in probability
is recurrent. -/
theorem isRecurrentWalk_of_tendstoInMeasure_div {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P)
    (hlim : TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω / n) atTop fun _ ↦ 0) : IsRecurrentWalk X P := by
  by_contra hrec
  have hT := isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX
  have hfin := (hT.2.1 (hT.1.2 hrec)).measure_lt_top_of_isBounded
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1))
  -- the expected number of visits to `[-1, 1]` is finite
  have hS : ∑' n, P {ω | ‖X n ω‖ ≤ 1} ≠ ∞ := by
    rw [(lintegral_occupationIntensity (aemeasurable_walk hX)).2,
      Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet] at hfin
    refine ne_of_eq_of_ne (tsum_congr fun n ↦ ?_) hfin.ne
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_walk hX n) Metric.isClosed_closedBall.measurableSet]
    congr 1
    ext ω
    simp
  set s := ∑' n, P {ω | ‖X n ω‖ ≤ 1} with hs
  obtain ⟨K, hK⟩ := exists_nat_gt (10 * s.toReal + 1)
  have hs0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  have hlim' := (tendstoInMeasure_iff_measureReal_norm.1 hlim) (1 / K) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim'.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let r : ℕ := N + 2
  have hr : (1 : ℝ) ≤ r := by simp only [r]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  -- most of the times `n ≤ K r` are likely visits to `[-r, r]`
  have hhalf : ∀ n ∈ Finset.Ico (N + 1) (K * r), 1 / 2 ≤ P.real {ω | ‖X n ω‖ ≤ r * 1} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn3 : (n : ℝ) ≤ K * r := by exact_mod_cast hn2.le
    have h1 := hN n (by omega)
    have h2 : (1 : ℝ) ≤ P.real {ω | 1 / (K : ℝ) ≤ ‖X n ω / n - 0‖} + P.real {ω | ‖X n ω‖ ≤ r * 1} := by
      refine (probReal_univ (μ := P)).symm.le.trans ?_
      refine (measureReal_mono fun ω _ ↦ ?_).trans (measureReal_union_le _ _)
      rcases le_or_gt (1 / (K : ℝ)) ‖X n ω / n - 0‖ with h | h
      · exact Or.inl h
      · right
        rw [sub_zero, norm_div, Real.norm_natCast, div_lt_div_iff₀ hn0 hK0, one_mul] at h
        change ‖X n ω‖ ≤ r * 1
        rw [mul_one]
        by_contra! h3
        nlinarith
    linarith
  -- comparison with 12.3
  have h3 := tsum_measure_norm_le_mul_le hX hr one_pos
  rw [Module.finrank_self, pow_one, pow_one, ← hs] at h3
  have htop : 5 * ENNReal.ofReal r * s ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hS
  have h4 : ∑ n ∈ Finset.Ico (N + 1) (K * r), P.real {ω | ‖X n ω‖ ≤ r * 1} ≤ 5 * r * s.toReal := by
    have h5 := ENNReal.toReal_mono htop ((ENNReal.sum_le_tsum (Finset.Ico (N + 1) (K * r))).trans h3)
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h5
    exact h5
  have h6 := (Finset.card_nsmul_le_sum _ _ _ hhalf).trans h4
  have hle : N + 1 ≤ K * r := by simp only [r]; nlinarith
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hle] at h6
  have hrN : (r : ℝ) = N + 2 := by simp [r]
  push_cast at h6
  have h7 : (10 * s.toReal + 1) * r ≤ K * r := by gcongr
  nlinarith

/-- [kallenberg2021], after Theorem 12.2: in dimension one, the condition `X n / n → 0` in
probability holds when the steps are integrable with mean zero, and the walk is then recurrent. -/
theorem tendstoInMeasure_div_and_isRecurrentWalk_of_integral_eq_zero {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) (hint : Integrable (X 1) P) (hmean : ∫ ω, X 1 ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω / n) atTop (fun _ ↦ 0) ∧ IsRecurrentWalk X P := by
  have h : TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω / n) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((aemeasurable_walk hX n).div_const _).aestronglyMeasurable) ?_
    have hlaw := strong_law_step hX measurable_id hint
    filter_upwards [hlaw, ae_eq_sum_step hX] with ω h1 h2
    simp only [id_eq, hmean] at h1
    exact h1.congr fun n ↦ by rw [← h2 n]
  exact ⟨h, isRecurrentWalk_of_tendstoInMeasure_div hX h⟩

/-- A variable with mean in `(0, ∞]` still has a positive mean after truncation from above at a high
level. -/
private lemma exists_integrable_min {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P)
    (h : ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P < ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P) :
    ∃ c : ℕ, Integrable (fun ω ↦ min (ξ ω) c) P ∧ 0 < ∫ ω, min (ξ ω) c ∂P := by
  have hm (c : ℕ) : AEMeasurable (fun ω ↦ min (ξ ω) (c : ℝ)) P := hξ.min aemeasurable_const
  have hsup : ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P = ⨆ c : ℕ, ∫⁻ ω, ENNReal.ofReal (min (ξ ω) c) ∂P := by
    rw [← lintegral_iSup' fun c ↦ (hm c).ennreal_ofReal]
    · refine lintegral_congr fun ω ↦ le_antisymm ?_ (iSup_le fun c ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨c, hc⟩ := exists_nat_ge (ξ ω)
      exact le_iSup_of_le c (by rw [min_eq_left hc])
    · refine Eventually.of_forall fun ω a b hab ↦ ENNReal.ofReal_le_ofReal ?_
      exact min_le_min_left _ (by exact_mod_cast hab)
  rw [hsup, lt_iSup_iff] at h
  obtain ⟨c, hc⟩ := h
  have hneg : ∫⁻ ω, ENNReal.ofReal (-min (ξ ω) (c : ℝ)) ∂P = ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rcases le_total (ξ ω) c with h1 | h1
    · rw [min_eq_left h1]
    · have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      rw [min_eq_right h1, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith)]
  rw [← hneg] at hc
  refine ⟨c, ((lintegral_neg_lt_lintegral_pos_iff (hm c)).1 hc).resolve_right fun h2 ↦ ?_⟩
  refine absurd h2.2 (ne_of_lt ?_)
  calc ∫⁻ ω, ENNReal.ofReal (min (ξ ω) c) ∂P ≤ ∫⁻ _, ENNReal.ofReal c ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ < ∞ := by simp

/-- [kallenberg2021], after Theorem 12.2: in dimension one, if the mean of the steps is in `(0, ∞]`,
then `X n → ∞` almost surely, and the walk is transient. The hypothesis is explained by
`lintegral_neg_lt_lintegral_pos_iff`. -/
theorem ae_tendsto_atTop_and_isTransientWalk_of_mean_pos {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P)
    (hmean : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧ IsTransientWalk X P := by
  have h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop := by
    obtain ⟨c, hint, hpos⟩ := exists_integrable_min (aemeasurable_walk hX 1) hmean
    have hlaw := strong_law_step hX (g := fun x ↦ min x (c : ℝ)) (measurable_id.min measurable_const) hint
    filter_upwards [hlaw, ae_eq_sum_step hX] with ω h1 h2
    have h3 := h1.pos_mul_atTop hpos (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn), h2 n]
    exact Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  exact ⟨h, h.mono fun ω hω ↦ tendsto_norm_atTop_atTop.comp hω⟩

end Items

end Kallenberg.Internal.RandomWalk
