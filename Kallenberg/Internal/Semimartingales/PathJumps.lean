/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Jumps and left limits of real paths

The jump `pathJump x t = x t - x (t-)` and the left limit of sums, differences, multiples and limits
of paths `ℝ≥0 → ℝ` that are right-continuous with left limits, and the jumps of increasing paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Left limits -/

/-- The coordinates of the left limits of a càdlàg path in `ℝᵈ` are the left limits of its
coordinates. -/
theorem leftLim_apply_of_isCadlag {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x)
    (i : Fin d) (s : ℝ≥0) :
    (Function.leftLim x s) i = Function.leftLim (fun r => x r i) s := by
  rcases eq_or_neBot (𝓝[<] s) with hbot | hne
  · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot]
  · have h1 : Tendsto x (𝓝[<] s) (𝓝 (Function.leftLim x s)) := hx.tendsto_nhdsLT_leftLim s
    have h2 : Tendsto (fun r => x r i) (𝓝[<] s) (𝓝 ((Function.leftLim x s) i)) :=
      (continuous_apply i).continuousAt.tendsto.comp h1
    exact (leftLim_eq_of_tendsto h2).symm

/-- Left limits are linear, for regular paths. -/
theorem leftLim_linear {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (a b : ℝ) (t : ℝ≥0) :
    Function.leftLim (fun s ↦ a * x s + b * y s) t = a * Function.leftLim x t + b * Function.leftLim y t := by
  by_cases h : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h)
      (((hx.tendsto_nhdsLT_leftLim t).const_mul a).add ((hy.tendsto_nhdsLT_leftLim t).const_mul b))

/-! ### Jumps of sums, differences and multiples -/

/-- A regular path is bounded on `[0, t]`, and so are its left limits. -/
theorem exists_bound_leftLim_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s ≤ t, |x s| ≤ C) ∧ ∀ s ≤ t, |Function.leftLim x s| ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hx (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  have h1 : ∀ s ≤ t, |x s| ≤ C := fun s hs ↦ hC _ ⟨s, ⟨zero_le, hs⟩, rfl⟩
  refine ⟨C, (abs_nonneg _).trans (h1 0 zero_le), h1, fun s hs ↦ ?_⟩
  by_cases h : 𝓝[<] s = ⊥
  · rw [leftLim_eq_of_eq_bot _ h]
    exact h1 s hs
  · have hne : (𝓝[<] s).NeBot := neBot_iff.2 h
    refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).abs ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h1 r ((le_of_lt hr).trans hs)

/-- The jump at `t > 0` is read off from the left limit. -/
theorem pathJump_eq_of_tendsto_nhdsLT {x : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t) {l : ℝ}
    (h : Tendsto x (𝓝[<] t) (𝓝 l)) : pathJump x t = x t - l := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [pathJump, leftLim_eq_of_tendsto (h := hne) h]

/-- The jump at `t > 0` of a difference of two paths that have left limits at `t`. -/
theorem pathJump_sub_of_tendsto_leftLim {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ht : 0 < t)
    (hf : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hg : Tendsto g (𝓝[<] t) (𝓝 (Function.leftLim g t))) :
    pathJump (fun r ↦ f r - g r) t = pathJump f t - pathJump g t := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hlim := hf.sub hg
  have hleft : Function.leftLim (fun r ↦ f r - g r) t =
      Function.leftLim f t - Function.leftLim g t :=
    leftLim_eq_of_tendsto (h := hne) hlim
  rw [pathJump, hleft, pathJump, pathJump]
  ring

/-- The jump of a difference of regular paths. -/
theorem pathJump_sub_of_isCadlag {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (t : ℝ≥0) :
    pathJump (fun s ↦ x s - y s) t = pathJump x t - pathJump y t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp only [Kallenberg.Internal.Compensator.pathJump_zero, sub_zero]
  · rw [pathJump_eq_of_tendsto_nhdsLT ht ((hx.tendsto_nhdsLT_leftLim t).sub (hy.tendsto_nhdsLT_leftLim t)), pathJump, pathJump]
    ring

/-- The jump of a sum of càdlàg paths. -/
theorem pathJump_add_of_isCadlag {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (t : ℝ≥0) :
    pathJump (fun s ↦ x s + y s) t = pathJump x t + pathJump y t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp only [Kallenberg.Internal.Compensator.pathJump_zero, add_zero]
  · rw [pathJump_eq_of_tendsto_nhdsLT ht ((hx.tendsto_nhdsLT_leftLim t).add (hy.tendsto_nhdsLT_leftLim t)),
      pathJump, pathJump]
    ring

/-- A constant path has no jump. -/
theorem pathJump_const (a : ℝ) (t : ℝ≥0) : pathJump (fun _ : ℝ≥0 ↦ a) t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Kallenberg.Internal.Compensator.pathJump_zero _
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    unfold pathJump
    rw [leftLim_eq_of_tendsto tendsto_const_nhds, sub_self]

/-- Subtracting a constant does not change the jumps of a regular path. -/
theorem pathJump_sub_const_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (c : ℝ) (t : ℝ≥0) :
    pathJump (fun s ↦ x s - c) t = pathJump x t := by
  rw [pathJump_sub_of_isCadlag hx IsCadlag.const, pathJump_const, sub_zero]

/-- The jumps of a constant multiple of a regular path are the constant multiples of the jumps. -/
theorem pathJump_const_mul_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a : ℝ) (t : ℝ≥0) :
    pathJump (fun s ↦ a * x s) t = a * pathJump x t := by
  by_cases h : 𝓝[<] t = ⊥
  · simp only [pathJump, leftLim_eq_of_eq_bot _ h]
    ring
  · have hleft : Function.leftLim (fun s ↦ a * x s) t = a * Function.leftLim x t :=
      leftLim_eq_of_tendsto (h := neBot_iff.2 h) ((hx.tendsto_nhdsLT_leftLim t).const_mul a)
    unfold pathJump
    rw [hleft]
    ring

/-- The jumps of a linear combination of two regular paths. -/
theorem pathJump_linear {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (a b : ℝ) (t : ℝ≥0) :
    pathJump (fun s ↦ a * x s + b * y s) t = a * pathJump x t + b * pathJump y t := by
  have h1 : Function.leftLim (fun s ↦ a * x s + b * y s) t = a * Function.leftLim x t + b * Function.leftLim y t := by
    by_cases h : 𝓝[<] t = ⊥
    · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
    · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h)
        (((hx.tendsto_nhdsLT_leftLim t).const_mul a).add ((hy.tendsto_nhdsLT_leftLim t).const_mul b))
  simp only [pathJump, h1]
  ring

/-! ### Size of the jumps, paths without jumps -/

/-- If a càdlàg path is bounded by `C` on `[0, t]`, its jumps on `[0, t]` are bounded by `2 * C`. -/
theorem abs_pathJump_le_of_isCadlag_of_bound {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t : ℝ≥0} {C : ℝ}
    (hC : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, |x r| ≤ C) :
    ∀ s ∈ Set.Iic t, |pathJump x s| ≤ 2 * C := by
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg (x 0)) (hC 0 ⟨le_rfl, zero_le⟩)
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero]
    linarith
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    have hleft : |Function.leftLim x s| ≤ C := by
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hspos⟩
      have h0 : ∀ᶠ r in 𝓝[<] s, (0 : ℝ≥0) < r := (eventually_gt_nhds hspos).filter_mono nhdsWithin_le_nhds
      have hlt_s : ∀ᶠ r in 𝓝[<] s, r < s := self_mem_nhdsWithin
      have hmem : ∀ᶠ r in 𝓝[<] s, r ∈ Set.Icc (0 : ℝ≥0) t :=
        (h0.and hlt_s).mono fun r hr ↦ ⟨le_of_lt hr.1, hr.2.le.trans hs⟩
      have hlim : Tendsto (fun r ↦ |x r|) (𝓝[<] s) (𝓝 |Function.leftLim x s|) :=
        (hx.tendsto_nhdsLT_leftLim s).abs
      exact le_of_tendsto hlim (hmem.mono fun r hr ↦ hC r hr)
    have htri : |x s - Function.leftLim x s| ≤ |x s| + |Function.leftLim x s| := abs_sub _ _
    have hxs : |x s| ≤ C := hC s ⟨zero_le, hs⟩
    rw [pathJump]
    linarith

/-- A regular path without jumps is continuous. -/
theorem continuous_of_isCadlag_of_pathJump_eq_zero {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hj : ∀ t, pathJump x t = 0) :
    Continuous x :=
  continuous_iff_continuousAt.2 fun t ↦ Kallenberg.Internal.Feller.continuousAt_of_isCadlag_leftLim_eq hx (sub_eq_zero.1 (hj t)).symm

/-! ### Increasing paths -/

/-- The jumps of a nondecreasing path are nonnegative. -/
theorem pathJump_nonneg_of_monotone {a : ℝ≥0 → ℝ} (ha : Monotone a) (t : ℝ≥0) :
    0 ≤ pathJump a t := by
  have h := ha.leftLim_le (le_refl t)
  simpa [pathJump, sub_nonneg] using h

/-- The jumps of a path `x0 + p - q`, where `p` and `q` are nondecreasing. -/
theorem pathJump_sub_eq_of_monotone {x p q : ℝ≥0 → ℝ} {x0 : ℝ}
    (hx : ∀ t, x t = x0 + p t - q t) (hp : Monotone p) (hq : Monotone q) (t : ℝ≥0) :
    pathJump x t = pathJump p t - pathJump q t := by
  by_cases ht0 : t = 0
  · subst t
    rw [Kallenberg.Internal.Compensator.pathJump_zero, Kallenberg.Internal.Compensator.pathJump_zero,
      Kallenberg.Internal.Compensator.pathJump_zero, sub_self]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hlim : Tendsto (fun r ↦ x0 + p r - q r) (𝓝[<] t)
        (𝓝 (x0 + Function.leftLim p t - Function.leftLim q t)) :=
      ((hp.tendsto_leftLim t).const_add x0).sub (hq.tendsto_leftLim t)
    have hfun : x = fun r ↦ x0 + p r - q r := funext hx
    have hleft : Function.leftLim x t = x0 + Function.leftLim p t - Function.leftLim q t := by
      rw [hfun]
      exact leftLim_eq_of_tendsto hlim
    rw [pathJump, hleft, pathJump, pathJump, hx t]
    ring

/-- A finite sum of jumps of a nondecreasing right-continuous path on `(s, t]` is at most its
increment. -/
theorem sum_pathJump_Ioc_le_of_monotone {x : ℝ≥0 → ℝ} (hx : Monotone x)
    (hrc : IsRightContinuous x) {s t : ℝ≥0} (hst : s ≤ t) (F : Finset (Set.Ioc s t)) :
    ∑ r ∈ F, pathJump x (r : ℝ≥0) ≤ x t - x s := by
  obtain ⟨h1, h2, -⟩ := Kallenberg.Internal.Compensator.pathMeasure_spec hx hrc
  have h0 (r : ℝ≥0) : 0 ≤ pathJump x r := sub_nonneg.2 (hx.leftLim_le le_rfl)
  refine (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hx hst))).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun r : Set.Ioc s t ↦ pathJump x (r : ℝ≥0)) fun r _ ↦ h0 r, ← h1 s t]
  calc
    ∑ r ∈ F, ENNReal.ofReal (pathJump x (r : ℝ≥0)) ≤
        ∑ r ∈ F, (pathMeasure x).restrict (Set.Ioc s t) {(r : ℝ≥0)} := Finset.sum_le_sum fun r _ ↦ by
      have h3 : {(r : ℝ≥0)} ⊆ Set.Ioc s t := Set.singleton_subset_iff.2 ⟨r.2.1, r.2.2⟩
      rw [Measure.restrict_eq_self _ h3, h2]
    _ = (pathMeasure x).restrict (Set.Ioc s t) (F.map (Function.Embedding.subtype _) : Finset ℝ≥0) := by
      rw [← sum_measure_singleton, Finset.sum_map]
      rfl
    _ ≤ (pathMeasure x).restrict (Set.Ioc s t) Set.univ := measure_mono (Set.subset_univ _)
    _ = pathMeasure x (Set.Ioc s t) := Measure.restrict_apply_univ _

/-! ### Counting paths -/

/-- A pure jump path with values in `ℕ` is càdlàg as a real path. -/
theorem isCadlag_natCast_of_isPureJumpPath {x : ℝ≥0 → ℕ} (hx : IsPureJumpPath x) :
    IsCadlag (fun t : ℝ≥0 => (x t : ℝ)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hev : (fun s : ℝ≥0 => (x s : ℝ)) =ᶠ[𝓝[>] t] fun _ => (x t : ℝ) := by
      filter_upwards [hx.eventually_right t] with s hs
      rw [hs]
    exact tendsto_const_nhds.congr' hev.symm
  · obtain ⟨a, ha⟩ := hx.eventually_left t
    refine ⟨(a : ℝ), ?_⟩
    have hev : (fun s : ℝ≥0 => (x s : ℝ)) =ᶠ[𝓝[<] t] fun _ => (a : ℝ) := by
      filter_upwards [ha] with s hs
      rw [hs]
    exact tendsto_const_nhds.congr' hev.symm

end Kallenberg.Internal.Semimartingales
