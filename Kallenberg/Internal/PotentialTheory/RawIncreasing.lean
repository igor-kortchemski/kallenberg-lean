/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
-- `import all` for the private `RationalUC`, `measurableSet_rationalUC`, `rationalUC_and_rationalExt_eq`
import all Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.Semimartingales.RationalTimes

/-! # Auxiliary results: Rational reconstruction before explosion

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

/-! ### The strict supremum over the rational times -/

/-- The supremum of the positive parts of `f` over the rational times strictly before `t`. -/
private noncomputable def strictSup (f : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) < t), ENNReal.ofReal (f q)

private lemma le_strictSup (f : ℚ≥0 → ℝ) {q : ℚ≥0} {t : ℝ≥0} (h : (q : ℝ≥0) < t) : ENNReal.ofReal (f q) ≤ strictSup f t :=
  le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) < t) ↦ ENNReal.ofReal (f q)) q h

private lemma strictSup_mono (f : ℚ≥0 → ℝ) : Monotone (strictSup f) :=
  fun _ _ h ↦ iSup₂_le fun _ hq ↦ le_strictSup f (hq.trans_le h)

private lemma strictSup_zero (f : ℚ≥0 → ℝ) : strictSup f 0 = 0 :=
  le_antisymm (iSup₂_le fun _ hq ↦ absurd hq not_lt_zero) zero_le

private lemma strictSup_le_add {f : ℚ≥0 → ℝ} (h0 : f 0 = 0) {T : ℝ≥0} {n k : ℕ}
    (hk : ∀ q r : ℚ≥0, (q : ℝ≥0) ≤ T → (r : ℝ≥0) ≤ T → dist (q : ℝ≥0) (r : ℝ≥0) ≤ 1 / ((k : ℝ) + 1) →
      dist (f q) (f r) ≤ 1 / ((n : ℝ) + 1)) {s t : ℝ≥0} (ht : t ≤ T) (hst : (t : ℝ) < s + 1 / ((k : ℝ) + 1)) :
    strictSup f t ≤ strictSup f s + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  refine iSup₂_le fun q hq ↦ ?_
  rcases lt_or_ge (q : ℝ≥0) s with hqs | hsq
  · exact (le_strictSup f hqs).trans le_self_add
  have hq' : ((q : ℝ≥0) : ℝ) < t := hq
  obtain ⟨r, hrq, hqr, hr⟩ : ∃ r : ℚ≥0, (r : ℝ≥0) ≤ (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ) - ((r : ℝ≥0) : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
      ENNReal.ofReal (f r) ≤ strictSup f s := by
    rcases eq_zero_or_pos s with rfl | hs
    · refine ⟨0, by simp, ?_, by simp [h0]⟩
      simp only [NNReal.coe_zero, zero_add] at hst
      simp only [NNRat.cast_zero, NNReal.coe_zero, sub_zero]
      exact (hq'.trans hst).le
    · have hd : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h1 : Real.toNNReal ((t : ℝ) - 1 / ((k : ℝ) + 1)) < s := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
        exact max_lt (by linarith) (NNReal.coe_pos.2 hs)
      obtain ⟨r, hr1, hr2⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between h1
      have h2 : (t : ℝ) - 1 / ((k : ℝ) + 1) < ((r : ℝ≥0) : ℝ) := (Real.le_coe_toNNReal _).trans_lt hr1
      exact ⟨r, (hr2.trans_le hsq).le, by linarith, le_strictSup f hr2⟩
  have hrq' : ((r : ℝ≥0) : ℝ) ≤ ((q : ℝ≥0) : ℝ) := hrq
  have h1 := hk q r (hq.le.trans ht) (hrq.trans (hq.le.trans ht)) (by
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    exact hqr)
  have h2 : f q ≤ f r + 1 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (f q - f r)]
  exact (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans (add_le_add_left hr _))

/-- If `f` is uniformly continuous on the rational times of `[0, T]` for every rational `T < c`, the
strict supremum stopped at `c` is continuous. -/
private lemma continuous_strictSup_min {f : ℚ≥0 → ℝ} (h0 : f 0 = 0) {c : WithTop ℝ≥0}
    (hf : ∀ T : ℚ≥0, ((T : ℝ≥0) : WithTop ℝ≥0) < c → RationalUC f (T : ℝ≥0)) :
    Continuous fun t : ℝ≥0 ↦ strictSup f (min (t : WithTop ℝ≥0) c).untopA := by
  refine continuous_iff_continuousAt.2 fun t ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [strictSup, lt_iSup_iff] at ha
    obtain ⟨q, hq, haq⟩ := ha
    rw [← WithTop.coe_lt_coe, coe_untopA_min, lt_min_iff, WithTop.coe_lt_coe] at hq
    filter_upwards [lt_mem_nhds hq.1] with s hs
    refine haq.trans_le (le_strictSup f ?_)
    rw [← WithTop.coe_lt_coe, coe_untopA_min]
    exact lt_min (WithTop.coe_lt_coe.2 hs) hq.2
  · rcases le_or_gt c (t : WithTop ℝ≥0) with hc | hc
    · refine .of_forall fun s ↦ (strictSup_mono f ?_).trans_lt hb
      rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min, min_eq_right hc]
      exact min_le_right _ _
    · obtain ⟨u, htu, huc⟩ : ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) ≤ c := by
        cases c with
        | top => exact ⟨t + 1, lt_add_one t, le_top⟩
        | coe v => exact ⟨v, WithTop.coe_lt_coe.1 hc, le_rfl⟩
      obtain ⟨T, htT, hTu⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between htu
      have hTc : ((T : ℝ≥0) : WithTop ℝ≥0) < c := (WithTop.coe_lt_coe.2 hTu).trans_le huc
      have hval {s : ℝ≥0} (hs : s ≤ (T : ℝ≥0)) : (min (s : WithTop ℝ≥0) c).untopA = s := WithTop.coe_injective (by
        rw [coe_untopA_min, min_eq_left ((WithTop.coe_le_coe.2 hs).trans hTc.le)])
      simp only [hval htT.le] at hb
      obtain ⟨r, hr, hrb⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < r from hr)
      obtain ⟨k, hk⟩ := hf T hTc n
      have hd : (t : ℝ) < t + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
      filter_upwards [gt_mem_nhds htT, NNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hd)] with s hs1 hs2
      rw [hval hs1.le]
      refine (strictSup_le_add h0 hk hs1.le hs2).trans_lt (lt_of_le_of_lt ?_ hrb)
      refine add_le_add_right ?_ _
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hn.le

/-- On a path that starts at `0` and is nondecreasing and continuous before `ζ`, the strict supremum
gives the path back. -/
private lemma toReal_strictSup_eq {f : ℚ≥0 → ℝ} {x : ℝ≥0 → ℝ} {ζ : WithTop ℝ≥0} (hfx : ∀ q : ℚ≥0, f q = x (q : ℝ≥0)) (h0 : x 0 = 0)
    (hm : MonotoneOn x {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ}) (hc : ContinuousOn x {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ})
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < ζ) : (strictSup f t).toReal = x t := by
  have hlt {s : ℝ≥0} (hs : s ≤ t) : (s : WithTop ℝ≥0) < ζ := (WithTop.coe_le_coe.2 hs).trans_lt ht
  have hx0 : 0 ≤ x t := h0 ▸ hm (hlt zero_le) ht zero_le
  suffices h : strictSup f t = ENNReal.ofReal (x t) by rw [h, ENNReal.toReal_ofReal hx0]
  refine le_antisymm (iSup₂_le fun q hq ↦ ENNReal.ofReal_le_ofReal ?_) (le_of_forall_lt fun a ha ↦ ?_)
  · rw [hfx]
    exact hm (hlt hq.le) ht hq.le
  · rcases eq_zero_or_pos t with rfl | ht0
    · simp [h0] at ha
    have h1 : Tendsto (fun s ↦ ENNReal.ofReal (x s)) (𝓝[<] t) (𝓝 (ENNReal.ofReal (x t))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hc t ht).mono fun s hs ↦ hlt (le_of_lt hs))
    obtain ⟨l, hl, hls⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 (h1.eventually (lt_mem_nhds ha))
    obtain ⟨q, hq1, hq2⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between (show l < t from hl)
    have h2 : a < ENNReal.ofReal (x (q : ℝ≥0)) := hls ⟨hq1, hq2⟩
    exact h2.trans_le (hfx q ▸ le_strictSup f hq2)

/-! ### The rational times before which the path is good -/

/-- The path `f` is uniformly continuous on the rational times of `[0, T]`, and at most `n + 1`
there. -/
private def IsGoodUntil (f : ℚ≥0 → ℝ) (n : ℕ) (T : ℝ≥0) : Prop :=
  RationalUC f T ∧ ∀ q : ℚ≥0, (q : ℝ≥0) ≤ T → f q ≤ (n : ℝ) + 1

private lemma IsGoodUntil.mono {f : ℚ≥0 → ℝ} {n k : ℕ} {S T : ℝ≥0} (h : IsGoodUntil f n T) (hnk : n ≤ k) (hST : S ≤ T) :
    IsGoodUntil f k S := by
  refine ⟨fun j ↦ ?_, fun q hq ↦ (h.2 q (hq.trans hST)).trans (by gcongr)⟩
  obtain ⟨i, hi⟩ := h.1 j
  exact ⟨i, fun q r hq hr ↦ hi q r (hq.trans hST) (hr.trans hST)⟩

open Classical in
/-- The infimum of the rational times `T` such that the path is not good on `[0, T]`. -/
private noncomputable def goodTime (f : ℚ≥0 → ℝ) (n : ℕ) : WithTop ℝ≥0 :=
  ⨅ T : ℚ≥0, if IsGoodUntil f n (T : ℝ≥0) then ⊤ else ((T : ℝ≥0) : WithTop ℝ≥0)

private lemma isGoodUntil_of_lt_goodTime {f : ℚ≥0 → ℝ} {n : ℕ} {T : ℚ≥0} (h : ((T : ℝ≥0) : WithTop ℝ≥0) < goodTime f n) :
    IsGoodUntil f n (T : ℝ≥0) := by
  by_contra hT
  have h1 := h.trans_le (iInf_le _ T)
  rw [ite_eq_right hT] at h1
  exact lt_irrefl _ h1

private lemma le_goodTime {f : ℚ≥0 → ℝ} {n : ℕ} {T : ℝ≥0} (h : IsGoodUntil f n T) : (T : WithTop ℝ≥0) ≤ goodTime f n := by
  refine le_iInf fun S ↦ ?_
  split_ifs with hS
  · exact le_top
  · exact WithTop.coe_le_coe.2 (le_of_not_ge fun hST ↦ hS (h.mono le_rfl hST))

private lemma goodTime_mono (f : ℚ≥0 → ℝ) : Monotone (goodTime f) := by
  refine fun n k hnk ↦ le_iInf fun S ↦ ?_
  split_ifs with hS
  · exact le_top
  · refine (iInf_le _ S).trans (le_of_eq (ite_eq_right fun h ↦ hS (h.mono hnk le_rfl)))

private lemma isStoppingTime_goodTime {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    {y : ℚ≥0 → Ω → ℝ} (hy : ∀ q : ℚ≥0, Measurable[F (q : ℝ≥0)] (y q)) (n : ℕ) :
    IsStoppingTime F fun ω ↦ goodTime (fun q ↦ y q ω) n := by
  classical
  refine IsStoppingTime.iInf fun T t ↦ ?_
  have hG : MeasurableSet[F (T : ℝ≥0)] {ω | IsGoodUntil (fun q ↦ y q ω) n (T : ℝ≥0)} := by
    have h : {ω | IsGoodUntil (fun q ↦ y q ω) n (T : ℝ≥0)} = {ω | RationalUC (fun q ↦ y q ω) (T : ℝ≥0)} ∩
        ⋂ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ (T : ℝ≥0)), y q ⁻¹' Set.Iic ((n : ℝ) + 1) := by
      ext ω
      simp only [IsGoodUntil, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rw [h]
    exact (measurableSet_rationalUC hy _).inter
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq ↦ F.mono hq _ (hy q measurableSet_Iic))
  have htop : ¬ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := fun h ↦ WithTop.coe_ne_top (top_le_iff.1 h)
  by_cases hT : (T : ℝ≥0) ≤ t
  · convert! F.mono hT _ hG.compl using 1
    ext ω
    by_cases h : IsGoodUntil (fun q ↦ y q ω) n (T : ℝ≥0)
    · simpa [h] using htop
    · simpa [h] using WithTop.coe_le_coe.2 hT
  · convert! @MeasurableSet.empty Ω (F t) using 1
    ext ω
    by_cases h : IsGoodUntil (fun q ↦ y q ω) n (T : ℝ≥0)
    · simpa [h] using htop
    · simpa [h] using fun h' ↦ hT (WithTop.coe_le_coe.1 h')

/-! ### The reconstruction -/

/-- A process adapted to the completed filtration which, almost surely, starts at `0` and is
nondecreasing and continuous before a time `ζ` announced by `σ n` agrees almost surely on `[0, ζ)`
with a process `B` which, stopped at suitable times `τ n ≤ σ n` announcing `ζ`, is for every `ω` a
continuous increasing process for the filtration itself, predictable and bounded by `n + 1`. -/
theorem RawIncreasing.refineClock {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {C : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0} (hs : IsAnnouncedBy F P ζ σ)
    (ha : Adapted (F.completed P) C)
    (hc : ∀ᵐ ω ∂P, (0 < ζ ω → C 0 ω = 0) ∧ MonotoneOn (fun t ↦ C t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ C t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) :
    ∃ (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy F P ζ τ ∧ (∀ n, τ n ≤ σ n) ∧
      (∀ n, IsIncreasingProcess F (stoppedProcess B (τ n)) ∧ IsStronglyPredictable F (stoppedProcess B (τ n)) ∧
        (∀ ω, Continuous fun t ↦ stoppedProcess B (τ n) t ω) ∧ ∀ ω t, stoppedProcess B (τ n) t ω ≤ (n : ℝ) + 1) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → B t ω = C t ω := by
  classical
  have h (q : ℚ≥0) := (P.measurable_completionWithin_iff (F (q : ℝ≥0)) (F.le _) (C (q : ℝ≥0))).1 (ha (q : ℝ≥0))
  choose y' hy' hyC' using h
  let y : ℚ≥0 → Ω → ℝ := fun q ω ↦ if q = 0 then 0 else y' q ω
  have hy (q : ℚ≥0) : Measurable[F (q : ℝ≥0)] (y q) := by
    by_cases hq : q = 0
    · simp only [y, hq, ite_true]
      exact measurable_const
    · simp only [y, hq, ite_false]
      exact hy' q
  have hy0 (ω : Ω) : y 0 ω = 0 := ite_eq_left rfl
  have hyC : ∀ᵐ ω ∂P, 0 < ζ ω → ∀ q : ℚ≥0, y q ω = C (q : ℝ≥0) ω := by
    filter_upwards [ae_all_iff.2 hyC', hc] with ω h1 h2 hζ q
    by_cases hq : q = 0
    · rw [hq, hy0, NNRat.cast_zero, h2.1 hζ]
    · simp only [y, hq, ite_false]
      exact (h1 q).symm
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ (strictSup (fun q ↦ y q ω) t).toReal
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ n ω) (goodTime (fun q ↦ y q ω) n)
  have hτ (n : ℕ) : IsStoppingTime F (τ n) := (hs.isStoppingTime n).min (isStoppingTime_goodTime hy n)
  have hτσ (n : ℕ) : τ n ≤ σ n := fun ω ↦ min_le_left _ _
  have hgood {n : ℕ} {ω : Ω} {T : ℚ≥0} (hT : ((T : ℝ≥0) : WithTop ℝ≥0) < τ n ω) : IsGoodUntil (fun q ↦ y q ω) n (T : ℝ≥0) :=
    isGoodUntil_of_lt_goodTime (hT.trans_le (min_le_right _ _))
  -- the stopped process
  have hle (n : ℕ) (ω : Ω) (t : ℝ≥0) :
      strictSup (fun q ↦ y q ω) (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    refine iSup₂_le fun q hq ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← WithTop.coe_lt_coe, coe_untopA_min] at hq
    exact (hgood (hq.trans_le (min_le_right _ _))).2 q le_rfl
  have hne (n : ℕ) (ω : Ω) (t : ℝ≥0) : strictSup (fun q ↦ y q ω) (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n ω t)
  have hcont (n : ℕ) (ω : Ω) : Continuous fun t ↦ stoppedProcess B (τ n) t ω :=
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_strictSup_min (hy0 ω) fun T hT ↦ (hgood hT).1) (hne n ω)
  have hadapt (n : ℕ) : Adapted F (stoppedProcess B (τ n)) := by
    intro t
    have heq : stoppedProcess B (τ n) t = fun ω ↦ (⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) < t),
        {ω | ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω}.indicator (fun ω ↦ ENNReal.ofReal (y q ω)) ω).toReal := by
      funext ω
      refine congrArg ENNReal.toReal (le_antisymm (iSup₂_le fun q hq ↦ ?_) (iSup₂_le fun q hq ↦ ?_))
      · rw [← WithTop.coe_lt_coe, coe_untopA_min, lt_min_iff, WithTop.coe_lt_coe] at hq
        refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) < t) ↦
          {ω | ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω}.indicator (fun ω ↦ ENNReal.ofReal (y q ω)) ω) q hq.1)
        exact (Set.indicator_of_mem (s := {ω | ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω}) hq.2 fun ω ↦ ENNReal.ofReal (y q ω)).symm
      · by_cases hqτ : ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω
        · rw [Set.indicator_of_mem (s := {ω | ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω}) hqτ]
          refine le_strictSup (fun q ↦ y q ω) ?_
          rw [← WithTop.coe_lt_coe, coe_untopA_min]
          exact lt_min (WithTop.coe_lt_coe.2 hq) hqτ
        · rw [Set.indicator_of_notMem (s := {ω | ((q : ℝ≥0) : WithTop ℝ≥0) < τ n ω}) hqτ]
          exact zero_le
    rw [heq]
    refine Measurable.ennreal_toReal (Measurable.iSup fun q ↦ Measurable.iSup fun hq ↦ ?_)
    exact Measurable.indicator ((hy q).mono (F.mono hq.le) le_rfl).ennreal_ofReal (F.mono hq.le _ ((hτ n).measurableSet_gt _))
  refine ⟨B, τ, ⟨hτ, ?_, ?_, ?_⟩, hτσ, fun n ↦ ⟨⟨hadapt n, fun ω ↦ ?_, fun ω s t hst ↦ ?_, fun ω ↦ (hcont n ω).isRightContinuous⟩, ?_,
    hcont n, fun ω t ↦ ?_⟩, ?_⟩
  · filter_upwards [hs.mono] with ω h n k hnk
    exact min_le_min (h hnk) (goodTime_mono _ hnk)
  · filter_upwards [hs.tendsto, hs.lt, hyC, hc] with ω h1 h2 h3 h4
    rcases eq_zero_or_pos (ζ ω) with hζ | hζ
    · rw [hζ] at h1 ⊢
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ zero_le) fun n ↦ hτσ n ω
    refine tendsto_order.2 ⟨fun a haζ ↦ ?_, fun b hb ↦ (h1.eventually (gt_mem_nhds hb)).mono fun n hn ↦ (hτσ n ω).trans_lt hn⟩
    obtain ⟨T, haT, hTζ⟩ := exists_between haζ
    lift T to ℝ≥0 using hTζ.ne_top
    have hlt {s : ℝ≥0} (hs : s ≤ T) : (s : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.2 hs).trans_lt hTζ
    have hUC := (rationalUC_and_rationalExt_eq (T := T) (h4.2.2.mono fun s hs ↦ hlt hs.2) (h3 hζ)).1
    obtain ⟨N, hN⟩ := exists_nat_ge (C T ω)
    filter_upwards [h1.eventually (lt_mem_nhds hTζ), eventually_ge_atTop N] with n hn hNn
    refine haT.trans_le (le_min hn.le (le_goodTime ⟨hUC, fun q hq ↦ ?_⟩))
    have h5 : C (q : ℝ≥0) ω ≤ C T ω := h4.2.1 (hlt hq) hTζ hq
    have h6 : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have h7 : y q ω = C (q : ℝ≥0) ω := h3 hζ q
    change y q ω ≤ _
    linarith
  · filter_upwards [hs.lt] with ω h hζ n
    exact (hτσ n ω).trans_lt (h hζ n)
  · rw [stoppedProcess_zero_time]
    simp only [B, strictSup_zero, ENNReal.toReal_zero]
  · refine ENNReal.toReal_mono (hne n ω t) (strictSup_mono _ ?_)
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  · exact Kallenberg.isStronglyPredictable_of_isLeftContinuous (fun t ↦ (hadapt n t).stronglyMeasurable)
      fun ω t ↦ (hcont n ω).continuousAt.continuousWithinAt
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hle n ω t)
  · filter_upwards [hyC, hc] with ω h1 h2 t ht
    have hζ : 0 < ζ ω := zero_le.trans_lt ht
    exact toReal_strictSup_eq (h1 hζ) (h2.1 hζ) h2.2.1 h2.2.2 ht

end Kallenberg.Internal.PotentialTheory
