/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.FiniteStepMartingaleBounds

/-! # Auxiliary results ([kallenberg2021], 18.3 for infinitely many steps)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SquareIntegrable`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-! ### Pathwise helpers -/

/-- Clipping a real number to `[-c, c]`. -/
private def clip (c x : ℝ) : ℝ := max (-c) (min c x)

private lemma abs_clip_le {c x : ℝ} (hc : 0 ≤ c) : |clip c x| ≤ c := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clip_eq_of_abs_le {c x : ℝ} (h : |x| ≤ c) : clip c x = x := by
  have h1 : -c ≤ x := (abs_le.1 h).1
  have h2 : x ≤ c := (abs_le.1 h).2
  rw [clip, min_eq_right h2, max_eq_right h1]

/-- If `a < b` in `WithTop ℝ≥0`, there is a finite time `s` with `a < s ≤ b`. -/
private lemma exists_coe_between {a b : WithTop ℝ≥0} (h : a < b) :
    ∃ s : ℝ≥0, a < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ b := by
  cases b with
  | top =>
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    refine ⟨r + 1, ?_, le_top⟩
    rw [← hr]
    exact WithTop.coe_lt_coe.2 (lt_add_one r)
  | coe r => exact ⟨r, h, le_rfl⟩

private lemma indicator_sub_indicator {a b : WithTop ℝ≥0} {s : ℝ≥0} (hab : a ≤ b) (x : ℝ) :
    (if a < (s : WithTop ℝ≥0) then x else 0) + (if b < (s : WithTop ℝ≥0) then -x else 0) =
      if a < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ b then x else 0 := by
  by_cases ha : a < (s : WithTop ℝ≥0)
  · by_cases hb : b < (s : WithTop ℝ≥0)
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right (not_and_of_not_right _ (not_le.2 hb))]
      ring
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ⟨ha, le_of_not_gt hb⟩, add_zero]
  · have hb : ¬ b < (s : WithTop ℝ≥0) := fun h => ha (lt_of_le_of_lt hab h)
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (not_and_of_not_left _ ha), add_zero]

/-! ### Truncated steps and partial sums -/

private lemma sum_sum_elim_eq_sum_fin {K : ℕ} (M : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (η' : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ∑ j : Fin K ⊕ Fin K,
      (Sum.elim (fun k : Fin K => η' k) (fun k : Fin K => fun ω' => -η' k ω') j) ω *
        (M t ω - stoppedProcess M (Sum.elim (fun k : Fin K => τ k) (fun k : Fin K => τ (k + 1)) j) t ω) =
      ∑ k : Fin K, η' k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

private lemma sum_elim_indicator_eq_sum_fin {K : ℕ} (τ : ℕ → Ω → WithTop ℝ≥0)
    (η' : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (hmono : Monotone fun k => τ k ω) :
    ∑ j : Fin K ⊕ Fin K,
      {ω' | (Sum.elim (fun k : Fin K => τ k) (fun k : Fin K => τ (k + 1)) j) ω' <
          (s : WithTop ℝ≥0)}.indicator
        (Sum.elim (fun k : Fin K => η' k) (fun k : Fin K => fun ω' => -η' k ω') j) ω =
      ∑ k : Fin K,
        (if τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω then η' k ω else 0) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Set.indicator_apply, Set.mem_ofPred_eq]
  exact indicator_sub_indicator (hmono (Nat.le_succ k)) (η' k ω)

private lemma abs_sum_fin_ite_le {K : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0} {b : ℕ → ℝ} {s : ℝ≥0} {ω : Ω}
    (hmono : Monotone fun k => τ k ω) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ k, |b k| ≤ c) :
    |∑ k : Fin K,
        (if τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω then b k else 0)| ≤ c := by
  classical
  by_cases h : ∃ k : Fin K, τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω
  · obtain ⟨k0, hk0⟩ := h
    have hsum : (∑ k : Fin K,
        (if τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω then b k else 0)) =
        (if τ k0 ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k0 + 1) ω then b k0 else 0) := by
      refine Finset.sum_eq_single k0 ?_ ?_
      · intro j _ hjk
        have hnot : ¬ (τ j ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (j + 1) ω) := by
          rcases lt_or_gt_of_ne hjk with hlt | hlt
          · intro hj
            have h1 : τ ((j : ℕ) + 1) ω ≤ τ (k0 : ℕ) ω := hmono (Nat.succ_le_of_lt hlt)
            exact not_lt_of_ge (hj.2.trans h1) hk0.1
          · intro hj
            have h1 : τ ((k0 : ℕ) + 1) ω ≤ τ (j : ℕ) ω := hmono (Nat.succ_le_of_lt hlt)
            exact not_lt_of_ge (hk0.2.trans h1) hj.1
        rw [ite_eq_right hnot]
      · intro hk0not
        exact absurd (Finset.mem_univ k0) hk0not
    rw [ite_eq_left hk0] at hsum
    rw [hsum]
    exact hb k0
  · have hzero : (∑ k : Fin K,
        (if τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω then b k else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right (show ¬ (τ k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (k + 1) ω)
        from fun hk => h ⟨k, hk⟩)]
    rw [hzero, abs_zero]
    exact hc

/-! ### Ambient σ-fields of almost surely ordered optional times -/

private lemma ambientSpace_mono_of_ae_le {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hle : ∀ᵐ ω ∂P, σ ω ≤ τ ω) :
    hσ.ambientSpace ≤ hτ.ambientSpace := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  have hN : P {ω | ¬ σ ω ≤ τ ω} = 0 := ae_iff.1 hle
  have hB : MeasurableSet[𝓕 t] (A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) :=
    (hA.2 t).inter (hτ t)
  have hS : MeasurableSet[𝓕 t]
      ((A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) \
        (A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)})) := by
    refine h𝓕.measurableSet_of_null t _ (measure_mono_null ?_ hN)
    intro ω hω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
    exact fun h => hω.2 ⟨⟨hω.1.1, h.trans hω.1.2⟩, hω.1.2⟩
  have hunion : A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      (A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) ∪
        ((A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) \
          (A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)})) := by
    ext ω
    constructor
    · intro hω
      by_cases hBmem : ω ∈ A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}
      · exact Or.inl hBmem
      · exact Or.inr ⟨hω, hBmem⟩
    · rintro (hω | hω)
      · exact ⟨hω.1.1, hω.2⟩
      · exact hω.1
  rw [hunion]
  exact hB.union hS

/-! ### Continuity of the infinite step integral -/

private lemma exists_support_stepIntegral {M : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    {η : ℕ → Ω → ℝ} {ω : Ω} (hmono : Monotone fun k => τ k ω)
    (htop : Tendsto (fun k => τ k ω) atTop (𝓝 ⊤)) (T : ℝ≥0) :
    ∃ K : ℕ, ∀ t : ℝ≥0, t ≤ T → ∀ k ≥ K,
      η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) = 0 := by
  have hEv : ∀ᶠ k in atTop, (T : WithTop ℝ≥0) < τ k ω :=
    (WithTop.tendsto_nhds_top_iff (fun k => τ k ω)).1 htop T
  obtain ⟨K, hK⟩ := eventually_atTop.1 hEv
  refine ⟨K, fun t ht k hk => ?_⟩
  have hTk : (T : WithTop ℝ≥0) < τ k ω := hK k hk
  have htk : (t : WithTop ℝ≥0) ≤ τ k ω := (WithTop.coe_le_coe.2 ht).trans hTk.le
  have htk1 : (t : WithTop ℝ≥0) ≤ τ (k + 1) ω := htk.trans (hmono (Nat.le_succ k))
  have h1 : stoppedProcess M (τ k) t ω = M t ω := stoppedProcess_eq_of_le htk
  have h2 : stoppedProcess M (τ (k + 1)) t ω = M t ω := stoppedProcess_eq_of_le htk1
  rw [h1, h2, sub_self, mul_zero]

private lemma tsum_stepIntegral_eq_sum_range {M : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    {η : ℕ → Ω → ℝ} {ω : Ω} {T : ℝ≥0} {K : ℕ}
    (hzero : ∀ t : ℝ≥0, t ≤ T → ∀ k ≥ K,
      η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) =
      ∑ k ∈ Finset.range K, η k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) := by
  refine tsum_eq_sum (s := Finset.range K) fun k hk => ?_
  exact hzero t ht k (by simpa using Nat.le_of_not_lt (by simpa using hk))

/-- Auxiliary result for [kallenberg2021], Lemma 18.3: For a process `M` with almost surely
continuous paths and a localizing sequence `τ`, almost surely the process
`t ↦ ∑' k, η_k (M_{t ∧ τ_{k+1}} - M_{t ∧ τ_k})` is continuous, vanishes at time `0`, and on each
interval `[0, T]` is a finite sum with a single cutoff `K` for all `t ≤ T`. -/
theorem ae_continuous_tsum_stepIntegral {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) (η : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ≥0 ↦ ∑' k, η k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) ∧
      (∀ T : ℝ≥0, ∃ K : ℕ, ∀ t : ℝ≥0, t ≤ T →
        (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) =
          ∑ k ∈ Finset.range K, η k ω *
            (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) ∧
      (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) 0 ω - stoppedProcess M (τ k) 0 ω)) = 0 := by
  filter_upwards [hcont, hτ.mono, hτ.tendsto_top] with ω hcontω hmono htop
  have hsum_repr (T : ℝ≥0) : ∃ K : ℕ, ∀ t : ℝ≥0, t ≤ T →
      (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) =
        ∑ k ∈ Finset.range K, η k ω *
          (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) := by
    obtain ⟨K, hK⟩ := exists_support_stepIntegral hmono htop T
    exact ⟨K, fun t ht => tsum_stepIntegral_eq_sum_range hK ht⟩
  have hzero0 : (∑' k, η k ω *
      (stoppedProcess M (τ (k + 1)) 0 ω - stoppedProcess M (τ k) 0 ω)) = 0 := by
    have hzero_terms : (fun k => η k ω *
        (stoppedProcess M (τ (k + 1)) 0 ω - stoppedProcess M (τ k) 0 ω)) = fun _ => (0 : ℝ) := by
      funext k
      simp [stoppedProcess_zero_time]
    rw [hzero_terms, tsum_zero]
  have hcont_all : Continuous (fun t : ℝ≥0 ↦ ∑' k, η k ω *
      (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) := by
    rw [continuous_iff_continuousAt]
    intro t0
    obtain ⟨K, hK⟩ := hsum_repr (t0 + 1)
    have hFinCont : Continuous (fun t : ℝ≥0 => ∑ k ∈ Finset.range K, η k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) := by
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul ((continuous_stoppedProcess hcontω (τ (k + 1))).sub
        (continuous_stoppedProcess hcontω (τ k)))
    refine hFinCont.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t0)] with t ht
    exact hK t ht.le
  exact ⟨hcont_all, hsum_repr, hzero0⟩

/-! ### Second-moment limits -/

/-- Fatou's lemma for second moments. Adapted from the private lemma
`memLp_and_integral_sq_le_of_tendsto` of another module. -/
private lemma memLp_two_and_integral_sq_le_of_tendsto {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hB : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ B) (hg : AEStronglyMeasurable g P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) : MemLp g 2 P ∧ ∫ ω, g ω ^ 2 ∂P ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg fun ω ↦ sq_nonneg _).trans (hB 0)
  have h1 : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (f n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hf n).integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hf n).integrable_sq (.of_forall fun ω ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hB n)
  have h2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    ⟨hg.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ sq_nonneg _)).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hg).2 h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun ω ↦ sq_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 h1

private lemma eLpNorm_two_le_of_integral_sq_le {P : Measure Ω} {f : Ω → ℝ} {B : ℝ}
    (hf : MemLp f 2 P) (hint : ∫ ω, f ω ^ 2 ∂P ≤ B) :
    eLpNorm f 2 P ≤ (ENNReal.ofReal B) ^ (1 / 2 : ℝ) := by
  have hf_m : AEStronglyMeasurable f P := hf.aestronglyMeasurable
  have hnorm := eLpNorm_norm_rpow (p := 1) f hf_m (q := 2) (by norm_num : (0 : ℝ) < 2)
  have hnorm' : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 1 P = eLpNorm f 2 P ^ (2 : ℝ) := by
    simpa using hnorm
  have hL : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 1 P = eLpNorm (fun x => f x ^ 2) 1 P := by
    refine eLpNorm_congr_ae (.of_forall fun x => ?_)
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    change ‖f x‖ ^ (2 : ℝ) = f x ^ 2
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have hEq : eLpNorm (fun x => f x ^ 2) 1 P = ENNReal.ofReal (∫ x, f x ^ 2 ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.integrable_sq.aestronglyMeasurable]
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun x => sq_nonneg (f x))]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
  have hpoweq : eLpNorm f 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂P) := by
    rw [← hnorm', hL, hEq]
  have hle : eLpNorm f 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal B := by
    rw [hpoweq]
    exact ENNReal.ofReal_le_ofReal hint
  have hle2 := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (eLpNorm f 2 P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm f 2 P := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rwa [hlhs] at hle2

private lemma unifIntegrable_one_of_integral_sq_le {P : Measure Ω} {ι : Type*} {f : ι → Ω → ℝ} {B : ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) (hint : ∀ i, ∫ ω, (f i ω) ^ 2 ∂P ≤ B) :
    UnifIntegrable f 1 P := by
  refine unifIntegrable_iff'.2 fun ε hε => ?_
  by_cases hε_top : ε = ∞
  · exact ⟨1, zero_lt_one, fun i s _ _ => by simp [hε_top]⟩
  let C : ℝ≥0∞ := (ENNReal.ofReal B) ^ (1 / 2 : ℝ)
  have hC_lt_top : C < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ENNReal.ofReal_lt_top.ne
  let D : ℝ≥0∞ := C + 1
  have hD_ne_top : D ≠ ∞ := ENNReal.add_ne_top.2 ⟨hC_lt_top.ne, ENNReal.one_ne_top⟩
  have hD_ne_zero : D ≠ 0 := by
    have : (0 : ℝ≥0∞) < D := lt_of_lt_of_le zero_lt_one (by simp [D])
    exact ne_of_gt this
  let x : ℝ≥0∞ := ε / D
  have hx_pos : 0 < x := ENNReal.div_pos hε.ne' hD_ne_top
  let δ : ℝ≥0∞ := x ^ (2 : ℕ)
  have hδ_pos : 0 < δ := by
    change 0 < x ^ 2
    rw [sq]
    exact ENNReal.mul_pos_iff.mpr ⟨hx_pos, hx_pos⟩
  have hδ_rpow : δ ^ (1 / 2 : ℝ) = x := by
    have h := ENNReal.pow_rpow_inv_natCast (x := x) (n := 2) (by norm_num)
    simpa [δ, one_div] using h
  refine ⟨δ, hδ_pos, fun i s hs hps => ?_⟩
  have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := P.restrict s) (f := f i) (p := 1) (q := 2) (by norm_num) (by norm_num)
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    norm_num
  have hstep1 : eLpNorm (f i) 1 (P.restrict s) ≤
      eLpNorm (f i) 2 (P.restrict s) * (P s) ^ (1 / 2 : ℝ) := by
    rw [Measure.restrict_apply_univ, hexp] at hmono
    exact hmono
  have hstep2 : eLpNorm (f i) 2 (P.restrict s) ≤ C := by
    refine (eLpNorm_mono_measure (f i) Measure.restrict_le_self).trans ?_
    exact eLpNorm_two_le_of_integral_sq_le (hf i) (hint i)
  have hstep3 : (P s) ^ (1 / 2 : ℝ) ≤ x := by
    exact (ENNReal.rpow_le_rpow hps (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq hδ_rpow
  have hstep4 : eLpNorm (f i) 1 (P.restrict s) ≤ C * x := by
    exact hstep1.trans (mul_le_mul hstep2 hstep3 zero_le zero_le)
  have hC_le_D : C ≤ D := by simp [D]
  refine hstep4.trans ?_
  calc
    C * x ≤ D * x := mul_le_mul hC_le_D le_rfl zero_le zero_le
    _ = ε := by
      simp only [x]
      rw [ENNReal.mul_div_cancel hD_ne_zero hD_ne_top]

private lemma tendsto_eLpNorm_one_of_tendsto_ae_of_integral_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (hint : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ B)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => eLpNorm (fun ω => f n ω - g ω) 1 P) atTop (𝓝 0) := by
  have hg1 : MemLp g 1 P := hg.mono_exponent (by norm_num)
  exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hf n).aestronglyMeasurable) hg1 (unifIntegrable_one_of_integral_sq_le hf hint) hae

/-! ### Pathwise support and truncation of step sums -/

private lemma abs_coeff_le_of_step_tsum {τ : ℕ → Ω → WithTop ℝ≥0} {η : ℕ → Ω → ℝ} {ω : Ω}
    (hmono : Monotone fun k => τ k ω) {c : ℝ}
    (hV : ∀ t : ℝ≥0,
      |∑' j, {ω' | τ j ω' < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ (j + 1) ω'}.indicator
        (η j) ω| ≤ c)
    {k : ℕ} (hk : τ k ω < τ (k + 1) ω) : |η k ω| ≤ c := by
  obtain ⟨s, hs1, hs2⟩ := exists_coe_between hk
  have h1 := hV s
  have hsum : (∑' j, {ω' | τ j ω' < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (j + 1) ω'}.indicator
      (η j) ω) = η k ω := by
    rw [tsum_eq_sum (s := {k})]
    · simp only [Finset.sum_singleton, Set.indicator_apply, Set.mem_ofPred_eq, hs1, hs2, and_self,
        ite_true]
    · intro j hj
      have hjk : j ≠ k := by simpa using hj
      have hnot : ¬ (τ j ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ (j + 1) ω) := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · intro hjmem
          have hle : τ (j + 1) ω ≤ τ k ω := hmono (Nat.succ_le_of_lt hlt)
          exact not_lt_of_ge (hjmem.2.trans hle) hs1
        · intro hjmem
          have hle : τ (k + 1) ω ≤ τ j ω := hmono (Nat.succ_le_of_lt hgt)
          exact not_lt_of_ge (hs2.trans hle) hjmem.1
      have hnotmem : ω ∉ {ω' | τ j ω' < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ τ (j + 1) ω'} := hnot
      exact Set.indicator_of_notMem hnotmem (η j)
  rwa [hsum] at h1

private lemma tsum_stepIntegral_eq_tsum_clip {M : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    {η : ℕ → Ω → ℝ} {ω : Ω} {c : ℝ} (hmono : Monotone fun k => τ k ω)
    (hη_le : ∀ k, τ k ω < τ (k + 1) ω → |η k ω| ≤ c) (t : ℝ≥0) :
    (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) =
      ∑' k, clip c (η k ω) * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω) := by
  refine tsum_congr fun k => ?_
  by_cases hlt : τ k ω < τ (k + 1) ω
  · rw [clip_eq_of_abs_le (hη_le k hlt)]
  · have heq : τ (k + 1) ω = τ k ω :=
      le_antisymm (le_of_not_gt hlt) (hmono (Nat.le_succ k))
    have hΔ : stoppedProcess M (τ (k + 1)) t ω = stoppedProcess M (τ k) t ω :=
      stoppedProcess_congr_time heq t
    rw [hΔ, sub_self, mul_zero, mul_zero]

private lemma eventually_sum_fin_eq_tsum {f : ℕ → ℝ} {K0 : ℕ} (hzero : ∀ k ≥ K0, f k = 0) :
    ∀ᶠ K in atTop, (∑ k : Fin K, f k) = ∑' k, f k := by
  filter_upwards [eventually_ge_atTop K0] with K hK
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.range K0 ⊆ Finset.range K := Finset.range_mono hK
  have hsum : (∑ k ∈ Finset.range K, f k) = ∑ k ∈ Finset.range K0, f k := by
    refine (Finset.sum_subset hsub fun k _ hk0 => ?_).symm
    exact hzero k (by simpa using hk0)
  rw [hsum]
  refine (tsum_eq_sum (s := Finset.range K0) fun k hk0 => ?_).symm
  exact hzero k (by simpa using hk0)

/-! ### Lemma 18.3 for infinitely many steps -/

/-- Variant of [kallenberg2021], Lemma 18.3, for infinitely many steps and a nonnegative bound `c`:
If `M` is a continuous `L²`-martingale, `τ_k` is a localizing sequence, `η_k` is measurable for the
σ-field at `τ_k`, and `|∑_k η_k 1_{(τ_k, τ_{k+1}]}| ≤ c`, then
`N_t = ∑_k η_k (M_{t ∧ τ_{k+1}} - M_{t ∧ τ_k})` is an `L²`-martingale with
`E N_t² ≤ c² E (M_t - M_0)² ≤ c² E M_t²`. -/
theorem martingale_tsum_stepIntegral_of_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) {η : ℕ → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ.isStoppingTime k).ambientSpace] (η k)) {c : ℝ} (hc0 : 0 ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |∑' k, {ω | τ k ω < t ∧ t ≤ τ (k + 1) ω}.indicator (η k) ω| ≤ c) :
    Martingale (fun t ω ↦ ∑' k, η k ω *
      (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 𝓕 P ∧
      ∀ t, MemLp (fun ω ↦ ∑' k, η k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 2 P ∧
        ∫ ω, (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) ^ 2 ∂P ≤
          c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ∧
          c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, M t ω ^ 2 ∂P := by
  classical
  let η' : ℕ → Ω → ℝ := fun k ω => clip c (η k ω)
  let Δ : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω =>
    stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω
  let N : ℝ≥0 → Ω → ℝ := fun t ω => ∑' k, η k ω * Δ k t ω
  let NK : ℕ → ℝ≥0 → Ω → ℝ := fun K t ω => ∑ k : Fin K, η' k ω * Δ k t ω
  have hη' (k : ℕ) : Measurable[(hτ.isStoppingTime k).ambientSpace] (η' k) := by
    change Measurable[(hτ.isStoppingTime k).ambientSpace] (fun ω => max (-c) (min c (η k ω)))
    exact measurable_const.max (measurable_const.min (hη k))
  have hη'_next (k : ℕ) : Measurable[(hτ.isStoppingTime (k + 1)).ambientSpace] (η' k) := by
    have hle : ∀ᵐ ω ∂P, τ k ω ≤ τ (k + 1) ω := hτ.mono.mono fun ω hω => hω (Nat.le_succ k)
    exact (hη' k).mono (ambientSpace_mono_of_ae_le h𝓕 (hτ.isStoppingTime k) (hτ.isStoppingTime (k + 1)) hle)
      le_rfl
  have hpartial (K : ℕ) :
      Martingale (NK K) 𝓕 P ∧
        ∀ t, MemLp (NK K t) 2 P ∧
          ∫ ω, (NK K t ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ∧
            c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, M t ω ^ 2 ∂P := by
    let σ : Fin K ⊕ Fin K → Ω → WithTop ℝ≥0 :=
      Sum.elim (fun k : Fin K => τ k) (fun k : Fin K => τ (k + 1))
    let ξ : Fin K ⊕ Fin K → Ω → ℝ :=
      Sum.elim (fun k : Fin K => η' k) (fun k : Fin K => fun ω => -η' k ω)
    have hσ (j : Fin K ⊕ Fin K) : IsStoppingTime 𝓕 (σ j) := by
      rcases j with k | k
      · exact hτ.isStoppingTime k
      · exact hτ.isStoppingTime (k + 1)
    have hξ (j : Fin K ⊕ Fin K) : Measurable[(hσ j).ambientSpace] (ξ j) := by
      rcases j with k | k
      · exact hη' k
      · exact (hη'_next k).neg
    have hb (j : Fin K ⊕ Fin K) : ∃ C : ℝ, ∀ᵐ ω ∂P, |ξ j ω| ≤ C := by
      refine ⟨c, .of_forall fun ω => ?_⟩
      rcases j with k | k
      · change |clip c (η k ω)| ≤ c
        exact abs_clip_le hc0
      · change |-clip c (η k ω)| ≤ c
        rw [abs_neg]
        exact abs_clip_le hc0
    have hc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        |∑ j : Fin K ⊕ Fin K, {ω | σ j ω < (s : WithTop ℝ≥0)}.indicator (ξ j) ω| ≤ c := by
      filter_upwards [hτ.mono] with ω hmono s
      change |∑ j : Fin K ⊕ Fin K,
        {ω' | (Sum.elim (fun k : Fin K => τ k) (fun k : Fin K => τ (k + 1)) j) ω' <
            (s : WithTop ℝ≥0)}.indicator
          (Sum.elim (fun k : Fin K => η' k) (fun k : Fin K => fun ω' => -η' k ω') j) ω| ≤ c
      rw [sum_elim_indicator_eq_sum_fin τ η' s ω hmono]
      exact abs_sum_fin_ite_le (τ := τ) (b := fun k => η' k ω) (s := s) (ω := ω) hmono hc0
        (fun k => abs_clip_le hc0)
    have hfun : (fun t ω => ∑ j : Fin K ⊕ Fin K, ξ j ω * (M t ω - stoppedProcess M (σ j) t ω)) =
        NK K := by
      funext t ω
      change ∑ j : Fin K ⊕ Fin K,
        (Sum.elim (fun k : Fin K => η' k) (fun k : Fin K => fun ω' => -η' k ω') j) ω *
          (M t ω - stoppedProcess M (Sum.elim (fun k : Fin K => τ k)
            (fun k : Fin K => τ (k + 1)) j) t ω) =
        ∑ k : Fin K, η' k ω *
          (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)
      exact sum_sum_elim_eq_sum_fin M τ η' t ω
    obtain ⟨h1, h2⟩ := martingale_sum_mul_sub_and_sq_le h𝓕 hM hcont hL2 hσ hξ hb hc
    rw [hfun] at h1
    refine ⟨h1, fun t => ?_⟩
    obtain ⟨hmem, hI1, hI2⟩ := h2 t
    have ht := congrFun hfun t
    refine ⟨?_, ?_, hI2⟩
    · rwa [ht] at hmem
    · have hint_eq : ∫ ω, (NK K t ω) ^ 2 ∂P =
          ∫ ω, (∑ j : Fin K ⊕ Fin K, ξ j ω * (M t ω - stoppedProcess M (σ j) t ω)) ^ 2 ∂P := by
        refine integral_congr_ae (.of_forall fun ω => ?_)
        change NK K t ω ^ 2 =
          (∑ j : Fin K ⊕ Fin K, ξ j ω * (M t ω - stoppedProcess M (σ j) t ω)) ^ 2
        rw [congrFun ht ω]
      rw [hint_eq]
      exact hI1
  have hmain_t (t : ℝ≥0) :
      MemLp (N t) 2 P ∧
        ∫ ω, (N t ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ∧
          c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω) ^ 2 ∂P ∧
            ∀ᵐ ω ∂P, Tendsto (fun K => NK K t ω) atTop (𝓝 (N t ω)) := by
    have hlim_t : ∀ᵐ ω ∂P, Tendsto (fun K => NK K t ω) atTop (𝓝 (N t ω)) := by
      filter_upwards [hτ.mono, hτ.tendsto_top, hV] with ω hmono htop hVω
      have hη_le : ∀ k, τ k ω < τ (k + 1) ω → |η k ω| ≤ c :=
        fun k hk => abs_coeff_le_of_step_tsum hmono hVω hk
      have htrunc : N t ω = ∑' k, η' k ω * Δ k t ω := by
        change (∑' k, η k ω * Δ k t ω) = ∑' k, η' k ω * Δ k t ω
        exact tsum_stepIntegral_eq_tsum_clip hmono hη_le t
      obtain ⟨K0, hK0⟩ := exists_support_stepIntegral (M := M) (τ := τ) (η := η') hmono htop t
      have hev := eventually_sum_fin_eq_tsum (f := fun k => η' k ω * Δ k t ω) (K0 := K0)
        (fun k hk => hK0 t le_rfl k hk)
      have hev' : (fun _ : ℕ => ∑' k, η' k ω * Δ k t ω) =ᶠ[atTop]
          fun K => ∑ k : Fin K, η' k ω * Δ k t ω := hev.mono fun K hK => hK.symm
      have hTo : Tendsto (fun K => ∑ k : Fin K, η' k ω * Δ k t ω) atTop
          (𝓝 (∑' k, η' k ω * Δ k t ω)) :=
        (tendsto_const_nhds (x := ∑' k, η' k ω * Δ k t ω)).congr' hev' 
      have hTo' : Tendsto (fun K => NK K t ω) atTop (𝓝 (∑' k, η' k ω * Δ k t ω)) := hTo
      rw [← htrunc] at hTo'
      exact hTo'
    have hNK_mem : ∀ K, MemLp (NK K t) 2 P := fun K => ((hpartial K).2 t).1
    have hNK_int : ∀ K, ∫ ω, (NK K t ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P :=
      fun K => ((hpartial K).2 t).2.1
    have hN_strong : StronglyMeasurable[𝓕 t] (N t) :=
      stronglyMeasurable_of_tendsto_ae h𝓕 (fun K => (hpartial K).1.stronglyAdapted t) hlim_t
    have hN_aesm : AEStronglyMeasurable (N t) P :=
      AEStronglyMeasurable.mono (𝓕.le t) hN_strong.aestronglyMeasurable
    obtain ⟨hN_mem_t, hN_int_t⟩ :=
      memLp_two_and_integral_sq_le_of_tendsto hNK_mem hNK_int hN_aesm hlim_t
    refine ⟨hN_mem_t, hN_int_t, ?_, hlim_t⟩
    exact ((hpartial 0).2 t).2.2
  have hN_mem : ∀ t, MemLp (N t) 2 P := fun t => (hmain_t t).1
  have hN_bound : ∀ t, ∫ ω, (N t ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P :=
    fun t => (hmain_t t).2.1
  have hN_bound' : ∀ t, c ^ 2 * ∫ ω, (M t ω - M 0 ω) ^ 2 ∂P ≤ c ^ 2 * ∫ ω, (M t ω) ^ 2 ∂P :=
    fun t => (hmain_t t).2.2.1
  have hN_conv : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun K => NK K t ω) atTop (𝓝 (N t ω)) :=
    fun t => (hmain_t t).2.2.2
  have hN_adapted : StronglyAdapted 𝓕 N := by
    intro t
    exact stronglyMeasurable_of_tendsto_ae h𝓕 (fun K => (hpartial K).1.stronglyAdapted t) (hN_conv t)
  have hL1 (u : ℝ≥0) :
      Tendsto (fun K => eLpNorm (fun ω => NK K u ω - N u ω) 1 P) atTop (𝓝 0) := by
    exact tendsto_eLpNorm_one_of_tendsto_ae_of_integral_sq_le
      (fun K => ((hpartial K).2 u).1) (hN_mem u) (fun K => ((hpartial K).2 u).2.1) (hN_conv u)
  have hN_mart : Martingale N 𝓕 P := by
    refine ⟨hN_adapted, fun s t hst => ?_⟩
    have hcond (K : ℕ) : P[NK K t | 𝓕 s] =ᵐ[P] NK K s :=
      (hpartial K).1.condExp_ae_eq hst
    have hbound (K : ℕ) :
        eLpNorm (fun ω => P[N t | 𝓕 s] ω - N s ω) 1 P ≤
          eLpNorm (fun ω => NK K t ω - N t ω) 1 P +
            eLpNorm (fun ω => NK K s ω - N s ω) 1 P := by
      have hcond_sub : (fun ω => P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) =ᵐ[P]
          P[N t - NK K t | 𝓕 s] := by
        filter_upwards [condExp_sub ((hN_mem t).integrable (by norm_num))
          ((hpartial K).1.integrable t) (𝓕 s)] with ω hω
        exact hω.symm
      have hcond_bound : eLpNorm (fun ω => P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) 1 P ≤
          eLpNorm (fun ω => NK K t ω - N t ω) 1 P := by
        calc
          eLpNorm (fun ω => P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) 1 P
              = eLpNorm (fun ω => P[N t - NK K t | 𝓕 s] ω) 1 P := eLpNorm_congr_ae hcond_sub
          _ ≤ eLpNorm (fun ω => N t ω - NK K t ω) 1 P :=
              eLpNorm_condExp_le_eLpNorm (μ := P) (m := 𝓕 s) (N t - NK K t) (le_refl 1)
          _ = eLpNorm (fun ω => NK K t ω - N t ω) 1 P := by
              have hneg : (fun ω => N t ω - NK K t ω) = -(fun ω => NK K t ω - N t ω) := by
                funext ω
                change N t ω - NK K t ω = -(NK K t ω - N t ω)
                ring
              rw [hneg, eLpNorm_neg]
      have hmid : eLpNorm (fun ω => P[NK K t | 𝓕 s] ω - N s ω) 1 P =
          eLpNorm (fun ω => NK K s ω - N s ω) 1 P := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hcond K] with ω hω
        rw [hω]
      have htri : eLpNorm (fun ω => P[N t | 𝓕 s] ω - N s ω) 1 P ≤
          eLpNorm (fun ω => P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) 1 P +
            eLpNorm (fun ω => P[NK K t | 𝓕 s] ω - N s ω) 1 P := by
        have hsum : (fun ω => P[N t | 𝓕 s] ω - N s ω) =
            fun ω => (P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) +
              (P[NK K t | 𝓕 s] ω - N s ω) := by
          funext ω
          ring
        rw [hsum]
        exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
      calc
        eLpNorm (fun ω => P[N t | 𝓕 s] ω - N s ω) 1 P
            ≤ eLpNorm (fun ω => P[N t | 𝓕 s] ω - P[NK K t | 𝓕 s] ω) 1 P +
                eLpNorm (fun ω => P[NK K t | 𝓕 s] ω - N s ω) 1 P := htri
        _ ≤ eLpNorm (fun ω => NK K t ω - N t ω) 1 P +
              eLpNorm (fun ω => NK K s ω - N s ω) 1 P := by
              rw [hmid]
              exact add_le_add_left hcond_bound _
    have hle_zero : eLpNorm (fun ω => P[N t | 𝓕 s] ω - N s ω) 1 P ≤ 0 := by
      have hsum0 : Tendsto (fun K => eLpNorm (fun ω => NK K t ω - N t ω) 1 P +
          eLpNorm (fun ω => NK K s ω - N s ω) 1 P) atTop (𝓝 (0 + 0)) :=
        (hL1 t).add (hL1 s)
      have hsum0' : Tendsto (fun K => eLpNorm (fun ω => NK K t ω - N t ω) 1 P +
          eLpNorm (fun ω => NK K s ω - N s ω) 1 P) atTop (𝓝 0) := by
        simpa using hsum0
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hsum0'
        (Filter.Eventually.of_forall hbound)
    have hzero : eLpNorm (fun ω => P[N t | 𝓕 s] ω - N s ω) 1 P = 0 :=
      le_antisymm hle_zero zero_le
    have hae : (fun ω => P[N t | 𝓕 s] ω - N s ω) =ᵐ[P] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).1 hzero
    filter_upwards [hae] with ω hω
    have h0 : P[N t | 𝓕 s] ω - N s ω = 0 := by simpa using hω
    linarith
  refine ⟨hN_mart, fun t => ⟨hN_mem t, ?_, ?_⟩⟩
  · exact hN_bound t
  · exact hN_bound' t

/-- [kallenberg2021], Lemma 18.3, for infinitely many steps: the optional times `τ k` increase to
infinity almost surely, `η k` is measurable for the σ-field at `τ k`, and
`V = ∑_k η_k 1_{(τ_k, τ_{k+1}]}` satisfies `|V| ≤ 1`. Then
`V · M = ∑_k η_k (M_{t ∧ τ_{k+1}} - M_{t ∧ τ_k})` is an `L²`-martingale and `E (V · M)_t² ≤ E M_t²`.
Almost surely, for each `t`, the sums have finitely many nonzero terms. -/
theorem martingale_tsum_stepIntegral {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hL2 : ∀ t, MemLp (M t) 2 P)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) {η : ℕ → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ.isStoppingTime k).ambientSpace] (η k))
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |∑' k, {ω | τ k ω < t ∧ t ≤ τ (k + 1) ω}.indicator (η k) ω| ≤ 1) :
    Martingale (fun t ω ↦ ∑' k, η k ω *
      (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 𝓕 P ∧
      ∀ t, MemLp (fun ω ↦ ∑' k, η k ω *
        (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) 2 P ∧
        ∫ ω, (∑' k, η k ω * (stoppedProcess M (τ (k + 1)) t ω - stoppedProcess M (τ k) t ω)) ^ 2 ∂P ≤
          ∫ ω, M t ω ^ 2 ∂P := by
  obtain ⟨h1, h2⟩ := martingale_tsum_stepIntegral_of_abs_le h𝓕 hM hcont hL2 hτ hη
    (c := 1) zero_le_one hV
  refine ⟨h1, fun t => ⟨(h2 t).1, ?_⟩⟩
  simpa using ((h2 t).2.1).trans (h2 t).2.2

end Kallenberg.Internal.StochasticCalculus
