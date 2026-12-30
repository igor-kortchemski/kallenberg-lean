/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Discounted.PointCompensator

/-! # Feller processes: càdlàg paths which jump only when a given path jumps

The predicate `IsGoodPath X f`: the real path `f` is càdlàg, and all its jump times are jump times
of the path `X` in `S ∪ {∞}`. It is stable under sums, multiples, local modifications and fast
uniform limits. Used for [kallenberg2021], Theorem 17.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Feller

/-- A path equal to a càdlàg path before `r` and to another càdlàg path from `r` on is càdlàg. -/
theorem isCadlag_ite_of_lt {Y : Type*} [TopologicalSpace Y] {f g : ℝ≥0 → Y} (r : ℝ≥0)
    (hf : IsCadlag f) (hg : IsCadlag g) :
    IsCadlag (fun t : ℝ≥0 => if t < r then f t else g t) := by
  constructor
  · intro t
    by_cases ht : t < r
    · have hev : (fun u : ℝ≥0 => if u < r then f u else g u) =ᶠ[𝓝[>] t] f := by
        filter_upwards [Ioo_mem_nhdsGT ht] with u hu
        exact ite_eq_left hu.2
      have h0 : (if t < r then f t else g t) = f t := ite_eq_left ht
      rw [ContinuousWithinAt, h0]
      exact (hf.isRightContinuous t).congr' hev.symm
    · have hev : (fun u : ℝ≥0 => if u < r then f u else g u) =ᶠ[𝓝[>] t] g := by
        refine eventually_nhdsWithin_of_forall fun u hu => ?_
        have htu : t < u := hu
        have hnot : ¬ u < r := not_lt.mpr (le_of_not_gt ht |>.trans htu.le)
        exact ite_eq_right hnot
      have h0 : (if t < r then f t else g t) = g t := ite_eq_right ht
      rw [ContinuousWithinAt, h0]
      exact (hg.isRightContinuous t).congr' hev.symm
  · intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨if (0 : ℝ≥0) < r then f 0 else g 0, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
      rw [hbot]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      by_cases htr : t ≤ r
      · refine ⟨Function.leftLim f t, ?_⟩
        have hev : (fun u : ℝ≥0 => if u < r then f u else g u) =ᶠ[𝓝[<] t] f := by
          refine eventually_nhdsWithin_of_forall fun u hu => ?_
          have hut : u < t := hu
          exact ite_eq_left (hut.trans_le htr)
        exact (hf.tendsto_nhdsLT_leftLim t).congr' hev.symm
      · have hrt : r < t := lt_of_not_ge htr
        refine ⟨Function.leftLim g t, ?_⟩
        have hev : (fun u : ℝ≥0 => if u < r then f u else g u) =ᶠ[𝓝[<] t] g := by
          have hmem : Set.Ioi r ∈ 𝓝 t := Ioi_mem_nhds hrt
          filter_upwards [nhdsWithin_le_nhds (Filter.eventually_of_mem hmem fun u hu => hu)] with u hu
          exact ite_eq_right (not_lt.mpr (le_of_lt hu))
        exact (hg.tendsto_nhdsLT_leftLim t).congr' hev.symm

/-- Stopping a càdlàg path at a deterministic time keeps it càdlàg. -/
theorem isCadlag_min_const {Y : Type*} [TopologicalSpace Y] {f : ℝ≥0 → Y} (hf : IsCadlag f)
    (n : ℝ≥0) : IsCadlag fun t : ℝ≥0 ↦ f (min t n) := by
  convert isCadlag_ite_of_lt n hf (continuous_const (y := f n)).isCadlag using 2 with t
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h)]

variable {S : Type*} [TopologicalSpace S]

/-- A path `f` is good for a canonical path `X` if it is càdlàg and all its jump times are jump
times of `X`. -/
def IsGoodPath (X : ℝ≥0 → OnePoint S) (f : ℝ≥0 → ℝ) : Prop :=
  IsCadlag f ∧ ∀ t, pathJump f t ≠ 0 → Function.leftLim X t ≠ X t

/-- A càdlàg path without a jump at the times where `X` has no jump is good. -/
theorem IsGoodPath.of_forall_continuousAt_leftLim {X : ℝ≥0 → OnePoint S} {f : ℝ≥0 → ℝ}
    (hf : IsCadlag f) (hcont : ∀ t, Function.leftLim X t = X t → pathJump f t = 0) :
    IsGoodPath X f :=
  ⟨hf, fun t ht hleft => ht (hcont t hleft)⟩

/-- A càdlàg path is continuous at each time where it is equal to its left limit. -/
theorem continuousAt_of_isCadlag_leftLim_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : ℝ≥0 → Y} {t : ℝ≥0}
    (hf : IsCadlag f) (hleft : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · by_cases ht : t = 0
    · subst t
      change Tendsto f (𝓝[<] (0 : ℝ≥0)) (𝓝 (f 0))
      rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      change Tendsto f (𝓝[<] t) (𝓝 (f t))
      simpa only [hleft] using hf.tendsto_nhdsLT_leftLim t
  · exact hf.isRightContinuous t

/-- A good path is continuous at each time where `X` has no jump. -/
theorem IsGoodPath.continuousAt {X : ℝ≥0 → OnePoint S} {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IsGoodPath X f) (hX : Function.leftLim X t = X t) : ContinuousAt f t := by
  refine continuousAt_of_isCadlag_leftLim_eq hf.1 ?_
  have h0 : pathJump f t = 0 := by
    by_contra hne
    exact hf.2 t hne hX
  rw [pathJump] at h0
  exact (sub_eq_zero.mp h0).symm

/-- A real path has no jump at a time where it is continuous. -/
theorem pathJump_eq_zero_of_continuousAt {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hc : ContinuousAt f t) : pathJump f t = 0 := by
  have hl : Function.leftLim f t = f t := (hc.continuousWithinAt (s := Set.Iic t)).leftLim_eq
  rw [pathJump, hl, sub_self]

/-- The sum of two good paths is good. -/
theorem IsGoodPath.add {X : ℝ≥0 → OnePoint S} {f g : ℝ≥0 → ℝ}
    (hf : IsGoodPath X f) (hg : IsGoodPath X g) : IsGoodPath X (f + g) := by
  refine IsGoodPath.of_forall_continuousAt_leftLim (hf.1.add hg.1) fun t hX => ?_
  exact pathJump_eq_zero_of_continuousAt ((hf.continuousAt hX).add (hg.continuousAt hX))

/-- The opposite of a good path is good. -/
theorem IsGoodPath.neg {X : ℝ≥0 → OnePoint S} {f : ℝ≥0 → ℝ}
    (hf : IsGoodPath X f) : IsGoodPath X (-f) := by
  have hcad : IsCadlag (-f) := hf.1.continuous_comp continuous_neg
  refine IsGoodPath.of_forall_continuousAt_leftLim hcad fun t hX => ?_
  exact pathJump_eq_zero_of_continuousAt (hf.continuousAt hX).neg

/-- The difference of two good paths is good. -/
theorem IsGoodPath.sub {X : ℝ≥0 → OnePoint S} {f g : ℝ≥0 → ℝ}
    (hf : IsGoodPath X f) (hg : IsGoodPath X g) : IsGoodPath X (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A multiple of a good path is good. -/
theorem IsGoodPath.const_mul {X : ℝ≥0 → OnePoint S} {f : ℝ≥0 → ℝ}
    (c : ℝ) (hf : IsGoodPath X f) : IsGoodPath X (fun t => c * f t) := by
  refine IsGoodPath.of_forall_continuousAt_leftLim (IsCadlag.const.mul hf.1) fun t hX => ?_
  exact pathJump_eq_zero_of_continuousAt (continuousAt_const.mul (hf.continuousAt hX))

/-- A constant path is good. -/
theorem isGoodPath_const (X : ℝ≥0 → OnePoint S) (c : ℝ) : IsGoodPath X (fun _ => c) := by
  refine IsGoodPath.of_forall_continuousAt_leftLim IsCadlag.const fun t _ => ?_
  exact pathJump_eq_zero_of_continuousAt continuousAt_const

private lemma exists_nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq
  have he : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_cast
  exact ⟨q, he ▸ h1, he ▸ h2⟩

/-- A bound at the rational times passes to all times for a right-continuous path. -/
private lemma abs_le_of_forall_rat {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) {c : ℝ}
    (h : ∀ q : ℚ≥0, |f (q : ℝ≥0)| ≤ c) (t : ℝ≥0) : |f t| ≤ c := by
  by_contra hlt
  have hev : ∀ᶠ s in 𝓝[>] t, c < |f s| :=
    ((continuous_abs.tendsto _).comp (hf t)).eventually (lt_mem_nhds (not_le.mp hlt))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn hu
  exact absurd (h q) (not_le.mpr (hsub ⟨hq1, hq2⟩))

/-- Two right-continuous paths which agree at the rational times before `n` agree at all times
before `n`. -/
theorem eq_of_forall_rat_lt {f g : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    {n : ℝ≥0} (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ n → f q = g q) {t : ℝ≥0} (ht : t < n) : f t = g t := by
  by_contra hne
  have hev : ∀ᶠ s in 𝓝[>] t, f s ≠ g s := ((hf t).prodMk_nhds (hg t)).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hev.and (Ioo_mem_nhdsGT ht))
  obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn hu
  have hq := hsub ⟨hq1, hq2⟩
  exact hq.1 (h q hq.2.2.le)

/-- Being good is a local property of the path. -/
theorem isGoodPath_of_forall_eventuallyEq {X : ℝ≥0 → OnePoint S} {f : ℝ≥0 → ℝ}
    (h : ∀ t, ∃ g, IsGoodPath X g ∧ f =ᶠ[𝓝 t] g) : IsGoodPath X f := by
  refine IsGoodPath.of_forall_continuousAt_leftLim ⟨fun t => ?_, fun t => ?_⟩ fun t hX => ?_
  · obtain ⟨g, hg, hfg⟩ := h t
    exact (hg.1.isRightContinuous t).congr_of_eventuallyEq (hfg.filter_mono nhdsWithin_le_nhds) hfg.eq_of_nhds
  · obtain ⟨g, hg, hfg⟩ := h t
    obtain ⟨l, hl⟩ := hg.1.tendsto_nhdsLT t
    exact ⟨l, hl.congr' (hfg.filter_mono nhdsWithin_le_nhds).symm⟩
  · obtain ⟨g, hg, hfg⟩ := h t
    exact pathJump_eq_zero_of_continuousAt ((hg.continuousAt hX).congr hfg.symm)

/-- A sequence of good paths whose increments are eventually bounded by `2⁻ᵏ` at the rational times
converges at all times, and the limit is good. -/
theorem isGoodPath_limUnder {X : ℝ≥0 → OnePoint S} {f : ℕ → ℝ≥0 → ℝ} (hf : ∀ k, IsGoodPath X (f k))
    {K : ℕ} (hK : ∀ k ≥ K, ∀ q : ℚ≥0, |f (k + 1) q - f k q| ≤ (1 / 2 : ℝ) ^ k) :
    (∀ t, Tendsto (fun k => f k t) atTop (𝓝 (limUnder atTop fun k => f k t))) ∧
      IsGoodPath X (fun t => limUnder atTop fun k => f k t) := by
  have hall : ∀ k ≥ K, ∀ t, |f (k + 1) t - f k t| ≤ (1 / 2 : ℝ) ^ k := fun k hk =>
    abs_le_of_forall_rat ((hf (k + 1)).sub (hf k)).1.isRightContinuous (hK k hk)
  have hdist : ∀ t j, dist (f (K + j) t) (f (K + (j + 1)) t) ≤ (1 / 2 : ℝ) ^ K / 1 * (1 / 2) ^ j := by
    intro t j
    rw [Real.dist_eq, abs_sub_comm, div_one, ← pow_add]
    exact hall (K + j) (Nat.le_add_right _ _) t
  have hlim : ∀ t, Tendsto (fun k => f k t) atTop (𝓝 (limUnder atTop fun k => f k t)) := by
    intro t
    have hc : CauchySeq fun j => f (K + j) t :=
      cauchySeq_of_le_geometric (1 / 2) _ (by norm_num) (hdist t)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    have hl' : Tendsto (fun k => f k t) atTop (𝓝 l) := by
      refine (tendsto_add_atTop_iff_nat K).1 ?_
      simpa only [add_comm] using hl
    exact tendsto_nhds_limUnder ⟨l, hl'⟩
  refine ⟨hlim, ?_⟩
  have hunif : TendstoUniformly (fun j => f (K + j)) (fun t => limUnder atTop fun k => f k t) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ K / 1 * (1 / 2) ^ j / (1 - 1 / 2)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
        ((1 / 2 : ℝ) ^ K / 1)).div_const (1 - 1 / 2)
      simpa using this
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with j hj t
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ hj
    refine dist_le_of_le_geometric_of_tendsto (1 / 2) _ (by norm_num) (hdist t) ?_ j
    exact (hlim t).comp (tendsto_add_atTop_nat K |>.congr fun j => add_comm j K)
  refine IsGoodPath.of_forall_continuousAt_leftLim ?_ fun t hX => ?_
  · refine Kallenberg.Internal.Discounted.isCadlag_of_uniform_limit (fun j => (hf (K + j)).1) fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif ε hε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [← Real.dist_eq, dist_comm]
    exact (hN n hn t).le
  · refine pathJump_eq_zero_of_continuousAt (continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_)
    obtain ⟨j, hj⟩ := (hunif u hu).exists
    exact ⟨Set.univ, univ_mem, f (K + j), (hf (K + j)).continuousAt hX, fun y _ => hj y⟩

end Kallenberg.Internal.Feller
