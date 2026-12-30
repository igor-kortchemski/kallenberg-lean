/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.FiniteGreen
-- `import all` for the private `intervalGreenFunction_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `isOccupationDensityField_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `cap_le`, `mean_capped`, `stop_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.FiniteGreen
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Green function with infinite ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`: the mean
of the local time at the exit time of an interval with possibly infinite ends is the Green function.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace BrownianGreen

/-- The first hitting time of a real level by a real path is that of its image in the extended line.
-/
theorem firstHitTime_coe (f : ℝ≥0 → ℝ) (r : ℝ) :
    firstHitTime (r : EReal) (fun t ↦ (f t : EReal)) = firstHitTime r f := by
  simp only [firstHitTime]
  congr 2 with t
  exact EReal.coe_eq_coe_iff

/-- For a continuous real path started in `[a, b]`, the first time it leaves the open interval
`(a, b)` is the smaller of the first hitting times of the two endpoints, for endpoints in the
extended line. -/
theorem sInf_notMem_Ioo_eq_min_firstHitTime (f : ℝ≥0 → ℝ) (hf : Continuous f) {a b : EReal}
    (h0 : a ≤ (f 0 : EReal)) (h1 : (f 0 : EReal) ≤ b) :
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (f t : EReal) ∉ Set.Ioo a b}) =
      min (firstHitTime a (fun t ↦ (f t : EReal))) (firstHitTime b (fun t ↦ (f t : EReal))) := by
  have hcont : Continuous fun t : ℝ≥0 ↦ (f t : EReal) := continuous_coe_real_ereal.comp hf
  refine le_antisymm (le_min ?_ ?_) (le_sInf fun y hy => ?_)
  · rw [firstHitTime]
    refine sInf_le_sInf (Set.image_mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [ht]
    intro h
    simp only [Set.mem_Ioo] at h
    exact absurd h.1 (lt_irrefl a)
  · rw [firstHitTime]
    refine sInf_le_sInf (Set.image_mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [ht]
    intro h
    simp only [Set.mem_Ioo] at h
    exact absurd h.2 (lt_irrefl b)
  · obtain ⟨t, ht, rfl⟩ := hy
    simp only [Set.mem_ofPred_eq] at ht
    rcases not_and_or.1 ht with hle | hge
    · have hft : (f t : EReal) ≤ a := le_of_not_gt hle
      by_cases ha : a = ⊥
      · exact absurd (le_bot_iff.1 (ha ▸ hft)) (EReal.coe_ne_bot _)
      · have hmem : a ∈ Set.uIcc ((f 0 : ℝ) : EReal) ((f t : ℝ) : EReal) :=
          Set.mem_uIcc.2 (Or.inr ⟨hft, h0⟩)
        obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc (a := (0 : ℝ≥0)) (b := t) hcont.continuousOn hmem
        have hst : s ≤ t := (Set.uIcc_of_le (by positivity : (0 : ℝ≥0) ≤ t) ▸ hs).2
        refine le_trans (min_le_left _ _) (le_trans (sInf_le ⟨s, hfs, rfl⟩) ?_)
        exact WithTop.coe_le_coe.2 hst
    · have hbt : b ≤ (f t : EReal) := le_of_not_gt hge
      have hmem : b ∈ Set.uIcc ((f 0 : ℝ) : EReal) ((f t : ℝ) : EReal) :=
        Set.mem_uIcc.2 (Or.inl ⟨h1, hbt⟩)
      obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc (a := (0 : ℝ≥0)) (b := t) hcont.continuousOn hmem
      have hst : s ≤ t := (Set.uIcc_of_le (by positivity : (0 : ℝ≥0) ≤ t) ▸ hs).2
      refine le_trans (min_le_right _ _) (le_trans (sInf_le ⟨s, hfs, rfl⟩) ?_)
      exact WithTop.coe_le_coe.2 hst

/-- For a continuous real path started in `[a, b]`, the first time it leaves the open interval
`(a, b)` is the first hitting time of `a` or `b`. -/
theorem sInf_notMem_Ioo_coe_eq_firstHitTimePair (f : ℝ≥0 → ℝ) (hf : Continuous f) {a b : ℝ}
    (h0 : a ≤ f 0) (h1 : f 0 ≤ b) :
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (f t : EReal) ∉ Set.Ioo (a : EReal) (b : EReal)}) =
      firstHitTimePair a b f := by
  rw [sInf_notMem_Ioo_eq_min_firstHitTime f hf (EReal.coe_le_coe h0) (EReal.coe_le_coe h1),
    firstHitTimePair, firstHitTime_coe, firstHitTime_coe]

/-- The first entry time of the complement of an open interval of the extended line by a continuous
real path started in the closed interval is the first hitting time of one of the endpoints. -/
theorem debut_interval_eq_firstHitTimePair (ω : ContinuousPath ℝ) {a b : ℝ} (h0 : a ≤ ω.1 0) (h1 : ω.1 0 ≤ b) :
    debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo (a : EReal) (b : EReal)} ω =
      firstHitTimePair a b ω.1 := by
  rw [debut]
  have h : {t : ℝ≥0 | (t, ω) ∈ {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo (a : EReal) (b : EReal)}}
      = {t : ℝ≥0 | (ω.1 t : EReal) ∉ Set.Ioo (a : EReal) (b : EReal)} := by
    ext t
    rfl
  rw [h]
  exact sInf_notMem_Ioo_coe_eq_firstHitTimePair ω.1 ω.2 h0 h1

/-- If `(t, ω) ∈ A`, the first entry time of `A` at `ω` is at most `t`. -/
theorem debut_le_of_mem {Ω : Type*} (A : Set (ℝ≥0 × Ω)) {t : ℝ≥0} {ω : Ω} (h : (t, ω) ∈ A) :
    debut A ω ≤ t := by
  rw [debut]
  exact sInf_le ⟨t, h, rfl⟩

/-- If no time strictly before `s` belongs to `A` at `ω`, the first entry time of `A` at `ω` is at
least `s`. -/
theorem le_debut_of_forall_lt_notMem {Ω : Type*} (A : Set (ℝ≥0 × Ω)) {s : ℝ≥0} {ω : Ω}
    (h : ∀ t : ℝ≥0, t < s → (t, ω) ∉ A) : s ≤ debut A ω := by
  rw [debut]
  refine le_sInf fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := hy
  exact WithTop.coe_le_coe.2 (le_of_not_gt fun hlt => h t hlt ht)

/-- The first entry time of a larger set is smaller. -/
theorem debut_mono {Ω : Type*} {A B : Set (ℝ≥0 × Ω)} (h : A ⊆ B) (ω : Ω) : debut B ω ≤ debut A ω := by
  rw [debut, debut]
  exact sInf_le_sInf (Set.image_mono fun t ht => h ht)

open Kallenberg.Internal.LocalTime Kallenberg.Internal.StochasticCalculus

/-- The supremum of the occupation density up to the exit time of a bounded interval is almost
everywhere measurable. -/
theorem aemeasurable_iSup_exit {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hL : IsOccupationDensityField W L) (a b x y : ℝ) :
    AEMeasurable (fun w ↦ ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1), ENNReal.ofReal (L y s w)) (W x) := by
  let τ : ContinuousPath ℝ → WithTop ℝ≥0 := fun w ↦ firstHitTimePair a b w.1
  have hm : AEMeasurable (fun w ↦ ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess (occDensity y) τ (n : ℝ≥0) w)) (W x) :=
    AEMeasurable.iSup fun n ↦ (FiniteGreen.mean_capped hW x y (FiniteGreen.stop_pair a b) n).2.1.ennreal_ofReal
  refine hm.congr ?_
  filter_upwards [ae_isOccGood hW x, (exists_isOccupationDensityField_and_unique hW).2 L occDensity hL (isOccupationDensityField_occDensity hW) x]
    with w hw hLw
  simp only [hLw]
  refine le_antisymm (iSup_le fun n ↦ le_iSup₂_of_le (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ w)).untopA (FiniteGreen.cap_le _ _) le_rfl)
    (iSup₂_le fun s hs ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge s
  refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal (occDensity_mono hw y (WithTop.coe_le_coe.1 ?_)))
  rw [coe_untopA_min]
  exact le_min (WithTop.coe_le_coe.2 hn) hs

/-- The mean of the local time at the exit time of `(a, b)` is the limit of the Green functions of
bounded intervals `(c n, d n)` which exhaust `(a, b)`: on every half-line bounded from below, some
`c n` cuts nothing more than `a`, and similarly for `d n` and `b`. -/
theorem lintegral_eq_of_exhaustion {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hL : IsOccupationDensityField W L) {a b : EReal} {x : ℝ} (y : ℝ) {c d : ℕ → ℝ} (hc : Antitone c) (hd : Monotone d) (hcx : ∀ n, c n ≤ x)
    (hxd : ∀ n, x ≤ d n) (hac : ∀ n, a ≤ c n) (hdb : ∀ n, (d n : EReal) ≤ b) (hca : ∀ r : ℝ, ∃ n, ∀ u : ℝ, r ≤ u → a < u → c n < u)
    (hbd : ∀ r : ℝ, ∃ n, ∀ u : ℝ, u ≤ r → (u : EReal) < b → u < d n) {g : ℝ≥0∞}
    (hg : Tendsto (fun n ↦ intervalGreenFunction (c n) (d n) x y) atTop (𝓝 g)) :
    ∫⁻ ω, ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo a b} ω),
      ENNReal.ofReal (L y s ω) ∂W x = g := by
  let F : ℕ → ContinuousPath ℝ → ℝ≥0∞ := fun n w ↦
    ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ firstHitTimePair (c n) (d n) w.1), ENNReal.ofReal (L y s w)
  have hstart := (isTranslationFamily_of_isRealBrownianFamily hW).ae_eval_zero x
  have hpair {w : ContinuousPath ℝ} (h0 : w.1 0 = x) (n : ℕ) := debut_interval_eq_firstHitTimePair w (h0 ▸ hcx n) (h0 ▸ hxd n)
  have hmono : ∀ᵐ w ∂W x, Monotone fun n ↦ F n w := by
    filter_upwards [hstart] with w h0 n k hnk
    refine biSup_mono fun s hs ↦ hs.trans ?_
    rw [← hpair h0 n, ← hpair h0 k]
    refine debut_mono (Set.ofPred_subset_ofPred.2 fun q hq h ↦ hq ?_) w
    exact Set.Ioo_subset_Ioo (EReal.coe_le_coe (hc hnk)) (EReal.coe_le_coe (hd hnk)) h
  have hsup : ∀ᵐ w ∂W x, (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo a b} w),
      ENNReal.ofReal (L y s w)) = ⨆ n, F n w := by
    filter_upwards [hstart] with w h0
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun n ↦ biSup_mono fun s hs ↦ hs.trans ?_)
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (w.2.continuousOn (s := Set.Icc 0 s))
      obtain ⟨n, hn⟩ := hca (-C)
      obtain ⟨k, hk⟩ := hbd C
      refine le_iSup_of_le (max n k) (le_iSup₂_of_le s ?_ le_rfl)
      rw [← hpair h0]
      refine le_debut_of_forall_lt_notMem _ fun t ht hmem ↦ hmem ?_
      have hin : (w.1 t : EReal) ∈ Set.Ioo a b := by
        by_contra h
        exact absurd (WithTop.coe_le_coe.1 (hs.trans (debut_le_of_mem _ h))) (not_le.2 ht)
      have hb := abs_le.1 (hC t ⟨zero_le, ht.le⟩)
      exact ⟨EReal.coe_lt_coe ((hc (le_max_left n k)).trans_lt (hn _ hb.1 hin.1)),
        EReal.coe_lt_coe ((hk _ hb.2 hin.2).trans_le (hd (le_max_right n k)))⟩
    · rw [← hpair h0 n]
      exact debut_mono (Set.ofPred_subset_ofPred.2 fun q hq h ↦ hq (Set.Ioo_subset_Ioo (hac n) (hdb n) h)) w
  rw [lintegral_congr_ae hsup, lintegral_iSup' (fun n ↦ aemeasurable_iSup_exit hW hL _ _ x y) hmono]
  have hmono' : Monotone fun n ↦ ∫⁻ w, F n w ∂W x := fun n k hnk ↦ lintegral_mono_ae (hmono.mono fun w h ↦ h hnk)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono') (hg.congr fun n ↦ (FiniteGreen.finite hW hL (hcx n) (hxd n) y).symm)

/-- The sequence `n + 1 + r` tends to infinity. -/
private lemma tendsto_shift (r : ℝ) : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 + r) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The Green functions of the intervals `(x - (n + 1), b)` tend to that of `(-∞, b)`. -/
private lemma tendsto_green_bot {b x : ℝ} (hb : x ≤ b) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ intervalGreenFunction ((x - (n + 1) : ℝ) : EReal) b x y) atTop (𝓝 (intervalGreenFunction ⊥ b x y)) := by
  have h0 : intervalGreenFunction ⊥ b x y = ENNReal.ofReal (2 * (b - max x y)) := by simp [intervalGreenFunction]
  simp only [OccupationRows.intervalGreenFunction_coe, h0]
  refine ENNReal.tendsto_ofReal ?_
  have h := (((tendsto_shift (b - x)).const_div_atTop (b - min x y)).const_sub 1).const_mul (2 * (b - max x y))
  rw [sub_zero, mul_one] at h
  refine h.congr fun n ↦ ?_
  have h1 : (0 : ℝ) < n + 1 + (b - x) := by have := n.cast_nonneg (α := ℝ); linarith
  have h2 : b - (x - ((n : ℝ) + 1)) = n + 1 + (b - x) := by ring
  rw [h2]
  field_simp
  ring

/-- The Green functions of the intervals `(a, x + (n + 1))` tend to that of `(a, ∞)`. -/
private lemma tendsto_green_top {a x : ℝ} (ha : a ≤ x) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ intervalGreenFunction a ((x + (n + 1) : ℝ) : EReal) x y) atTop (𝓝 (intervalGreenFunction a ⊤ x y)) := by
  have h0 : intervalGreenFunction a ⊤ x y = ENNReal.ofReal (2 * (min x y - a)) := by simp [intervalGreenFunction]
  simp only [OccupationRows.intervalGreenFunction_coe, h0]
  refine ENNReal.tendsto_ofReal ?_
  have h := (((tendsto_shift (x - a)).const_div_atTop (max x y - a)).const_sub 1).const_mul (2 * (min x y - a))
  rw [sub_zero, mul_one] at h
  refine h.congr fun n ↦ ?_
  have h1 : (0 : ℝ) < n + 1 + (x - a) := by have := n.cast_nonneg (α := ℝ); linarith
  have h2 : x + ((n : ℝ) + 1) - a = n + 1 + (x - a) := by ring
  rw [h2]
  field_simp
  ring

/-- The Green functions of the intervals `(x - (n + 1), x + (n + 1))` tend to infinity. -/
private lemma tendsto_green_bot_top (x y : ℝ) :
    Tendsto (fun n : ℕ ↦ intervalGreenFunction ((x - (n + 1) : ℝ) : EReal) ((x + (n + 1) : ℝ) : EReal) x y) atTop
      (𝓝 (intervalGreenFunction ⊥ ⊤ x y)) := by
  have h0 : intervalGreenFunction ⊥ ⊤ x y = ∞ := by simp [intervalGreenFunction]
  simp only [OccupationRows.intervalGreenFunction_coe, h0]
  refine ENNReal.tendsto_ofReal_atTop.comp ((tendsto_shift (-|x - y|)).congr fun n ↦ ?_)
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : x + ((n : ℝ) + 1) - (x - (n + 1)) = 2 * (n + 1) := by ring
  rw [h2]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    field_simp
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    field_simp
    ring

/-- The artificial lower ends `x - (n + 1)` decrease. -/
private lemma antitone_low (x : ℝ) : Antitone fun n : ℕ ↦ x - ((n : ℝ) + 1) := fun n k h ↦ by
  have : (n : ℝ) ≤ k := Nat.cast_le.2 h
  dsimp only
  linarith

/-- The artificial upper ends `x + (n + 1)` increase. -/
private lemma monotone_high (x : ℝ) : Monotone fun n : ℕ ↦ x + ((n : ℝ) + 1) := fun n k h ↦ by
  have : (n : ℝ) ≤ k := Nat.cast_le.2 h
  dsimp only
  linarith

/-- The artificial lower ends `x - (n + 1)` pass below every level. -/
private lemma exists_low (x r : ℝ) (a : EReal) : ∃ n : ℕ, ∀ u : ℝ, r ≤ u → a < u → x - ((n : ℝ) + 1) < u := by
  obtain ⟨n, hn⟩ := exists_nat_ge (x - r)
  exact ⟨n, fun u hu _ ↦ by linarith⟩

/-- The artificial upper ends `x + (n + 1)` pass above every level. -/
private lemma exists_high (x r : ℝ) (b : EReal) : ∃ n : ℕ, ∀ u : ℝ, u ≤ r → (u : EReal) < b → u < x + ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (r - x)
  exact ⟨n, fun u hu _ ↦ by linarith⟩

end BrownianGreen

/-- [kallenberg2021], Lemma 33.10, formula (13). For Brownian motion with occupation-density local
time `L` and `x ∈ [a, b]`, `E_x L^y_σ = g_{a,b}(x, y)`, where `σ` is the first time when `B` is not
in `(a, b)`. Either or both endpoints can be infinite. At time `∞`, `L^y_∞` is `sup_s L^y_s`. The
equality holds for every real `y`, and both sides are zero for `y ∉ [a, b]`. -/
theorem lintegral_localTime_exit_eq_intervalGreenFunction {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} (hL : IsOccupationDensityField W L) {a b : EReal} {x : ℝ} (hax : a ≤ x) (hxb : (x : EReal) ≤ b) (y : ℝ) :
    ∫⁻ ω, ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo a b} ω),
      ENNReal.ofReal (L y s ω) ∂W x = intervalGreenFunction a b x y := by
  have hlow (n : ℕ) : x - ((n : ℝ) + 1) ≤ x := by have := n.cast_nonneg (α := ℝ); linarith
  have hhigh (n : ℕ) : x ≤ x + ((n : ℝ) + 1) := by have := n.cast_nonneg (α := ℝ); linarith
  induction a with
  | top => exact absurd (top_le_iff.1 hax) (EReal.coe_ne_top x)
  | bot =>
    induction b with
    | bot => exact absurd (le_bot_iff.1 hxb) (EReal.coe_ne_bot x)
    | top =>
      exact BrownianGreen.lintegral_eq_of_exhaustion hW hL y (BrownianGreen.antitone_low x) (BrownianGreen.monotone_high x) hlow hhigh
        (fun _ ↦ bot_le) (fun _ ↦ le_top) (fun r ↦ BrownianGreen.exists_low x r _) (fun r ↦ BrownianGreen.exists_high x r _)
        (BrownianGreen.tendsto_green_bot_top x y)
    | coe b =>
      have hb : x ≤ b := EReal.coe_le_coe_iff.1 hxb
      exact BrownianGreen.lintegral_eq_of_exhaustion hW hL y (BrownianGreen.antitone_low x) (d := fun _ ↦ b) monotone_const hlow (fun _ ↦ hb)
        (fun _ ↦ bot_le) (fun _ ↦ le_rfl) (fun r ↦ BrownianGreen.exists_low x r _) (fun _ ↦ ⟨0, fun _ _ h ↦ EReal.coe_lt_coe_iff.1 h⟩)
        (BrownianGreen.tendsto_green_bot hb y)
  | coe a =>
    have ha : a ≤ x := EReal.coe_le_coe_iff.1 hax
    induction b with
    | bot => exact absurd (le_bot_iff.1 hxb) (EReal.coe_ne_bot x)
    | top =>
      exact BrownianGreen.lintegral_eq_of_exhaustion hW hL y (c := fun _ ↦ a) antitone_const (BrownianGreen.monotone_high x) (fun _ ↦ ha) hhigh
        (fun _ ↦ le_rfl) (fun _ ↦ le_top) (fun _ ↦ ⟨0, fun _ _ h ↦ EReal.coe_lt_coe_iff.1 h⟩) (fun r ↦ BrownianGreen.exists_high x r _)
        (BrownianGreen.tendsto_green_top ha y)
    | coe b =>
      have hb : x ≤ b := EReal.coe_le_coe_iff.1 hxb
      exact BrownianGreen.lintegral_eq_of_exhaustion hW hL y (c := fun _ ↦ a) (d := fun _ ↦ b) antitone_const monotone_const (fun _ ↦ ha)
        (fun _ ↦ hb) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ ⟨0, fun _ _ h ↦ EReal.coe_lt_coe_iff.1 h⟩)
        (fun _ ↦ ⟨0, fun _ _ h ↦ EReal.coe_lt_coe_iff.1 h⟩) tendsto_const_nhds

end Internal.OneDimensionalDiffusions
end Kallenberg
