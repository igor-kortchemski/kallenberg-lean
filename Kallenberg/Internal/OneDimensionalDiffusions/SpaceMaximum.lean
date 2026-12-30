/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Affine barriers for a space-time maximum

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`.

* `SpaceMaximum.maximum`: a continuous function on a closed interval, bounded above and positive
  somewhere, has a positive value at which it is touched from above by an affine function, constant
  if the point is an endpoint.
* `SpaceMaximum.contact`: the version for a function of space and time, at a point where the time
  derivative is positive. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace SpaceMaximum

/-- If `J` is unbounded above and `v` takes two increasing positive values, then `v` has an affine
barrier at an interior point: maximize `v` minus a line of small positive slope. -/
private theorem exists_barrier_of_lt {J : Set ℝ} (hi : J.OrdConnected) {v : ℝ → ℝ} (hc : ContinuousOn v J) (hb : BddAbove (v '' J))
    (hJ : ¬ BddAbove J) {a b : ℝ} (ha : a ∈ J) (hbJ : b ∈ J) (hab : a < b) (hva : 0 < v a) (hv : v a < v b) :
    ∃ x ∈ interior J, 0 < v x ∧ ∃ m : ℝ, ∀ᶠ y in 𝓝[J] x, v y ≤ v x + m * (y - x) := by
  have hsub : Ici a ⊆ J := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.1 hJ y
    exact hi.out ha hz ⟨hy, hyz.le⟩
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ y ∈ J, v y ≤ C := fun y hy ↦ hC (mem_image_of_mem v hy)
  have hCb := hC' b hbJ
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (b - a) < v b - v a := by
    refine ⟨(v b - v a) / (2 * (b - a)), div_pos (by linarith) (by linarith), ?_⟩
    have h0 : b - a ≠ 0 := by linarith
    have : (v b - v a) / (2 * (b - a)) * (b - a) = (v b - v a) / 2 := by field_simp
    linarith
  have hCε : 0 < C / ε := div_pos (by linarith) hε
  set c : ℝ := b + C / ε with hcdef
  have hbc : b < c := by linarith
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := a) (b := c)).exists_isMaxOn ⟨a, by constructor <;> linarith⟩
    (f := fun y ↦ v y - ε * (y - a))
    ((hc.mono fun y hy ↦ hsub hy.1).sub (by fun_prop))
  have hmax' : ∀ y ∈ Icc a c, v y - ε * (y - a) ≤ v x - ε * (x - a) := fun y hy ↦ hmax hy
  have hxb := hmax' b ⟨hab.le, hbc.le⟩
  have hxa : a < x := by
    refine lt_of_le_of_ne hx.1 fun h ↦ ?_
    subst h
    simp only [sub_self, mul_zero, sub_zero] at hxb
    linarith
  have hxc : x < c := by
    refine lt_of_le_of_ne hx.2 fun h ↦ ?_
    have h1 := hC' x (hsub hx.1)
    have h2 : ε * (x - a) = ε * (b - a) + C := by
      rw [h, hcdef]
      field_simp
      ring
    have h3 : 0 < ε * (b - a) := mul_pos hε (by linarith)
    linarith
  have h4 : 0 < ε * (x - a) := mul_pos hε (by linarith)
  refine ⟨x, mem_interior_iff_mem_nhds.2 (mem_of_superset (Ici_mem_nhds hxa) hsub), by linarith, ε, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxa hxc)] with y hy
  have := hmax' y hy
  linarith

/-- The mirror image of `exists_barrier_of_lt`. -/
private theorem exists_barrier_of_gt {J : Set ℝ} (hi : J.OrdConnected) {v : ℝ → ℝ} (hc : ContinuousOn v J) (hb : BddAbove (v '' J))
    (hJ : ¬ BddBelow J) {a b : ℝ} (ha : a ∈ J) (hbJ : b ∈ J) (hab : b < a) (hva : 0 < v a) (hv : v a < v b) :
    ∃ x ∈ interior J, 0 < v x ∧ ∃ m : ℝ, ∀ᶠ y in 𝓝[J] x, v y ≤ v x + m * (y - x) := by
  have hi' : (-J).OrdConnected := ⟨fun x hx y hy z hz ↦ hi.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  have hb' : BddAbove ((fun y ↦ v (-y)) '' (-J)) := by
    refine hb.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hy, rfl⟩
  obtain ⟨x, hx, hpos, m, hm⟩ := exists_barrier_of_lt (J := -J) (v := fun y ↦ v (-y)) hi'
    (hc.comp continuous_neg.continuousOn fun y hy ↦ hy) hb' (by rwa [bddAbove_neg]) (a := -a) (b := -b)
    (by simpa using ha) (by simpa using hbJ) (by linarith) (by simpa using hva) (by simpa using hv)
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝[J] (-x)) (𝓝[-J] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto (-x)
      rw [neg_neg] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa using hy
  refine ⟨-x, ?_, hpos, -m, ?_⟩
  · rw [mem_interior_iff_mem_nhds] at hx ⊢
    have h := (continuous_neg (G := ℝ)).tendsto (-x)
    rw [neg_neg] at h
    filter_upwards [h hx] with y hy
    simpa using hy
  · filter_upwards [hneg.eventually hm] with y hy
    simp only [neg_neg] at hy
    linarith

/-- A continuous function `v` on a closed interval `J`, bounded above and positive somewhere, is
touched from above, near some point `x` of `J` with `0 < v x`, by an affine function. The slope is
`0` if `x` is an endpoint of `J`. -/
theorem maximum {J : Set ℝ} (hj : IsClosed J) (hi : J.OrdConnected) {v : ℝ → ℝ} (hc : ContinuousOn v J) (hb : BddAbove (v '' J))
    (hp : ∃ x ∈ J, 0 < v x) :
    ∃ x ∈ J, 0 < v x ∧ ∃ m : ℝ, (x ∉ interior J → m = 0) ∧ ∀ᶠ y in 𝓝[J] x, v y ≤ v x + m * (y - x) := by
  obtain ⟨a, ha, hva⟩ := hp
  by_cases hmax : ∃ x ∈ J, 0 < v x ∧ ∀ y ∈ J, v y ≤ v x
  · obtain ⟨x, hx, hpos, h⟩ := hmax
    refine ⟨x, hx, hpos, 0, fun _ ↦ rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using h y hy
  push Not at hmax
  suffices h : ∃ x ∈ interior J, 0 < v x ∧ ∃ m : ℝ, ∀ᶠ y in 𝓝[J] x, v y ≤ v x + m * (y - x) by
    obtain ⟨x, hx, hpos, m, hm⟩ := h
    exact ⟨x, interior_subset hx, hpos, m, fun h ↦ absurd hx h, hm⟩
  -- on a compact part `K` of `J` that contains `a`, the maximum is beaten outside `K`
  have key : ∀ K : Set ℝ, IsCompact (J ∩ K) → a ∈ K → ∃ b ∈ J, b ∉ K ∧ v a < v b := by
    intro K hK haK
    obtain ⟨p, hp, hpm⟩ := hK.exists_isMaxOn ⟨a, ha, haK⟩ (hc.mono inter_subset_left)
    have hap : v a ≤ v p := hpm ⟨ha, haK⟩
    obtain ⟨b, hbJ, hvb⟩ := hmax p hp.1 (by linarith)
    refine ⟨b, hbJ, fun hbK ↦ ?_, by linarith⟩
    have : v b ≤ v p := hpm ⟨hbJ, hbK⟩
    linarith
  by_cases hA : BddAbove J <;> by_cases hB : BddBelow J
  · obtain ⟨b, -, hbn, -⟩ := key univ (by simpa using Metric.isCompact_of_isClosed_isBounded hj (hB.isBounded hA)) (mem_univ a)
    exact absurd (mem_univ b) hbn
  · obtain ⟨b, hbJ, hbn, hvb⟩ := key (Ici a) (Metric.isCompact_of_isClosed_isBounded (hj.inter isClosed_Ici)
      ((bddBelow_Ici.mono inter_subset_right).isBounded (hA.mono inter_subset_left))) self_mem_Ici
    exact exists_barrier_of_gt hi hc hb hB ha hbJ (not_le.1 hbn) hva hvb
  · obtain ⟨b, hbJ, hbn, hvb⟩ := key (Iic a) (Metric.isCompact_of_isClosed_isBounded (hj.inter isClosed_Iic)
      ((hB.mono inter_subset_left).isBounded (bddAbove_Iic.mono inter_subset_right))) self_mem_Iic
    exact exists_barrier_of_lt hi hc hb hA ha hbJ (not_le.1 hbn) hva hvb
  · obtain ⟨b, hbJ, hvb⟩ := hmax a ha hva
    rcases lt_trichotomy a b with h | h | h
    · exact exists_barrier_of_lt hi hc hb hA ha hbJ h hva hvb
    · exact absurd hvb (by rw [h]; exact lt_irrefl _)
    · exact exists_barrier_of_gt hi hc hb hB ha hbJ h hva hvb

/-- A derivative at `t` is at least `ε` if the function minus `ε s` is maximal at `t` among the
times `s ∈ [0, t]`. -/
private theorem le_deriv_of_left_max {f : ℝ → ℝ} {f' t ε : ℝ} (ht : 0 < t) (hf : HasDerivAt f f' t)
    (h : ∀ s ∈ Icc 0 t, f s - ε * s ≤ f t - ε * t) : ε ≤ f' := by
  have h1 : Tendsto (slope f t) (𝓝[<] t) (𝓝 f') := (hasDerivAt_iff_tendsto_slope_left_right.1 hf).1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have h2 := h s ⟨hs.1.le, hs.2.le⟩
  rw [slope_def_field, le_div_iff_of_neg (by linarith [hs.2])]
  linarith

/-- Let `F` be continuous on `J × [0, ∞)`, for a closed interval `J`, bounded above on every
`J × [0, T]`, zero at time `0`, with time derivative `G` at positive times. If `F` is positive
somewhere, then there are `x ∈ J` and `t > 0` with `0 < F x t` and `0 < G x t`, such that `F · t` is
touched from above near `x` by an affine function, constant if `x` is an endpoint of `J`. -/
theorem contact {J : Set ℝ} (hj : IsClosed J) (hi : J.OrdConnected) {F G : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (J ×ˢ Set.Ici 0)) (hb : ∀ T : ℝ, BddAbove (Function.uncurry F '' (J ×ˢ Set.Icc 0 T)))
    (hz : ∀ x ∈ J, F x 0 = 0) (hd : ∀ x ∈ J, ∀ t : ℝ, 0 < t → HasDerivAt (F x) (G x t) t) (hp : ∃ x ∈ J, ∃ t, 0 < t ∧ 0 < F x t) :
    ∃ x ∈ J, ∃ t, 0 < t ∧ 0 < F x t ∧ 0 < G x t ∧
      ∃ m : ℝ, (x ∉ interior J → m = 0) ∧ ∀ᶠ y in 𝓝[J] x, F y t ≤ F x t + m * (y - x) := by
  obtain ⟨a, ha, T, hT, hFa⟩ := hp
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * T < F a T := by
    refine ⟨F a T / (2 * T), by positivity, ?_⟩
    have : F a T / (2 * T) * T = F a T / 2 := by field_simp
    linarith
  set f : ℝ → ℝ → ℝ := fun x t ↦ F x t - ε * t with hf
  set v : ℝ → ℝ := fun x ↦ sSup (f x '' Icc 0 T) with hv
  have hfc : ContinuousOn (Function.uncurry f) (J ×ˢ Icc 0 T) :=
    (hc.mono (prod_mono subset_rfl fun t ht ↦ ht.1)).sub (by fun_prop)
  have hfx : ∀ x ∈ J, ContinuousOn (f x) (Icc 0 T) := fun x hx ↦
    hfc.comp (f := fun t ↦ (x, t)) (by fun_prop) fun t ht ↦ ⟨hx, ht⟩
  have hle : ∀ x ∈ J, ∀ t ∈ Icc 0 T, f x t ≤ v x := fun x hx t ht ↦
    le_csSup (isCompact_Icc.image_of_continuousOn (hfx x hx)).bddAbove (mem_image_of_mem _ ht)
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hatt : ∀ x ∈ J, ∃ t ∈ Icc 0 T, v x = f x t := fun x hx ↦ by
    obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_sSup_image_eq hne (hfx x hx)
    exact ⟨t, ht, h⟩
  have hvc : ContinuousOn v J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (Function.uncurry fun (x : J) (t : Icc (0 : ℝ) T) ↦ f x t) :=
      hfc.comp_continuous (f := fun p : J × Icc (0 : ℝ) T ↦ ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop) fun p ↦ ⟨p.1.2, p.2.2⟩
    have h2 : Continuous fun x : J ↦ sSup ((fun t : Icc (0 : ℝ) T ↦ f x t) '' univ) := isCompact_univ.continuous_sSup h1
    refine h2.congr fun x ↦ ?_
    change sSup _ = sSup (f x '' Icc 0 T)
    congr 1
    ext r
    simp
  have hvb : BddAbove (v '' J) := by
    obtain ⟨C, hC⟩ := hb T
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, h⟩ := hatt x hx
    have h1 : F x t ≤ C := hC ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    have h2 : 0 ≤ ε * t := mul_nonneg hε.le ht.1
    rw [h, hf]
    dsimp only
    linarith
  have hva : 0 < v a := lt_of_lt_of_le (by simp only [hf]; linarith) (hle a ha T ⟨hT.le, le_rfl⟩)
  obtain ⟨x, hx, hpos, m, hm, hev⟩ := maximum hj hi hvc hvb ⟨a, ha, hva⟩
  obtain ⟨t, ht, hxt⟩ := hatt x hx
  have hxt' : v x = F x t - ε * t := hxt
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h ↦ ?_
    rw [hxt', ← h, hz x hx] at hpos
    simp at hpos
  have h2 : 0 < ε * t := mul_pos hε ht0
  refine ⟨x, hx, t, ht0, by linarith, ?_, m, hm, ?_⟩
  · refine hε.trans_le (le_deriv_of_left_max ht0 (hd x hx t ht0) fun s hs ↦ ?_)
    rw [← hxt']
    exact hle x hx s ⟨hs.1, hs.2.trans ht.2⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with y hy hyJ
    have h3 : F y t - ε * t ≤ v y := hle y hyJ t ht
    linarith

end SpaceMaximum

end Kallenberg.Internal.OneDimensionalDiffusions
