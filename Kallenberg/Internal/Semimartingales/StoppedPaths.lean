/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness

/-! # Stopped paths

A path `x : ℝ≥0 → ℝ` stopped at a time `c` in `[0, ∞]`, that is `t ↦ x (t ∧ c)`: regularity,
variation and jumps, and the same facts for the paths of a stopped process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A càdlàg path stopped at a time `c ≤ ∞` is càdlàg. -/
theorem isCadlag_stoppedPath {x : ℝ≥0 → ℝ} {c : WithTop ℝ≥0} (hx : IsCadlag x) :
    IsCadlag fun t : ℝ≥0 ↦ x (min (t : WithTop ℝ≥0) c).untopA := by
  cases c with
  | top => simpa only [untopA_min_top] using hx
  | coe c =>
    simp only [untopA_min_coe]
    have hrc : IsRightContinuous fun t : ℝ≥0 ↦ x (min t c) := by
      intro a
      rcases lt_or_ge a c with hac | hca
      · refine (hx.isRightContinuous a).congr_of_eventuallyEq ?_ (by rw [min_eq_left hac.le])
        filter_upwards [Ioo_mem_nhdsGT hac] with s hs
        rw [min_eq_left hs.2.le]
      · refine (continuousWithinAt_const (b := x c)).congr (fun s hs ↦ ?_) (by rw [min_eq_right hca])
        rw [min_eq_right (hca.trans (le_of_lt hs))]
    refine ⟨hrc, fun t ↦ ?_⟩
    by_cases htc : t ≤ c
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (congrArg x (min_eq_left (le_trans (le_of_lt hs) htc))).symm
    · refine ⟨x c, ?_⟩
      have ht : (c : ℝ≥0) < t := lt_of_not_ge htc
      refine (tendsto_const_nhds (x := x c)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact (congrArg x (min_eq_right (le_of_lt hs.1))).symm

/-- The paths of a stopped process are càdlàg where those of the process are. -/
theorem isCadlag_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : IsCadlag fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) :
    IsCadlag fun t ↦ stoppedProcess X τ t ω := by
  simpa only [stoppedProcess] using isCadlag_stoppedPath (x := fun t ↦ X t ω) (c := τ ω) hX

/-- A stopped path has locally bounded variation on `[0, ∞)`. -/
theorem locallyBoundedVariationOn_stoppedPath {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) {c : WithTop ℝ≥0} :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ x (min (t : WithTop ℝ≥0) c).untopA) Set.univ := by
  intro a b _ _
  let g : ℝ≥0 → ℝ≥0 := fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) c).untopA
  have hgmono : Monotone g := fun s t hst ↦ by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  have hcomp : (fun t : ℝ≥0 ↦ x (min (t : WithTop ℝ≥0) c).untopA) = x ∘ g := rfl
  rw [hcomp, Set.univ_inter]
  refine ne_top_of_le_ne_top ?_ (eVariationOn.comp_le_of_monotoneOn (s := Set.Icc (g a) (g b))
    (t := Set.Icc a b) x g (hgmono.monotoneOn _) fun y hy ↦ ⟨hgmono hy.1, hgmono hy.2⟩)
  have hbound := hx (g a) (g b) (by simp) (by simp)
  simpa only [Set.univ_inter, BoundedVariationOn] using hbound

/-- The left limit of a path stopped at `c`, at time `t`. -/
theorem tendsto_stoppedPath_nhdsLT {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (c : WithTop ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) c).untopA) (𝓝[<] t)
      (𝓝 (x (min (t : WithTop ℝ≥0) c).untopA -
        if (t : WithTop ℝ≥0) ≤ c then pathJump x t else 0)) := by
  by_cases h : (t : WithTop ℝ≥0) ≤ c
  · rw [ite_eq_left h]
    have hmin : (min (t : WithTop ℝ≥0) c) = (t : WithTop ℝ≥0) := min_eq_left h
    have hmin' : x (min (t : WithTop ℝ≥0) c).untopA = x t := by rw [hmin, WithTop.untopA_coe_nnreal]
    rw [hmin', show x t - pathJump x t = Function.leftLim x t by rw [pathJump]; ring]
    refine (hx.tendsto_nhdsLT_leftLim t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (le_of_lt hs)
    rw [min_eq_left (h1.trans h), WithTop.untopA_coe_nnreal]
  · rw [ite_eq_right h, sub_zero]
    have h1 : c < (t : WithTop ℝ≥0) := not_le.1 h
    obtain ⟨c0, hc0⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
    have h2 : c0 < t := by rwa [← hc0, WithTop.coe_lt_coe] at h1
    have hev : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, c0 < s :=
      (eventually_gt_nhds h2).filter_mono nhdsWithin_le_nhds
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with s hs
    have h3 : c ≤ (s : WithTop ℝ≥0) := by
      rw [← hc0]
      exact WithTop.coe_le_coe.2 hs.le
    have hmin : min (s : WithTop ℝ≥0) c = c := min_eq_right h3
    have hmin_t : min (t : WithTop ℝ≥0) c = c := min_eq_right h1.le
    rw [hmin, hmin_t]

/-- The jump of a stopped path is the original jump if the time is at most the stopping time, and
`0` after. -/
theorem pathJump_stoppedPath {x : ℝ≥0 → ℝ} {ω : Ω} (hx : IsCadlag fun s ↦ x s)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    pathJump (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) (τ ω)).untopA) t =
      if (t : WithTop ℝ≥0) ≤ τ ω then pathJump (fun s ↦ x s) t else 0 := by
  by_cases ht : t = 0
  · subst t
    rw [Kallenberg.Internal.Compensator.pathJump_zero, Kallenberg.Internal.Compensator.pathJump_zero]
    simp
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hlim := tendsto_stoppedPath_nhdsLT hx (τ ω) t
    have heq := pathJump_eq_of_tendsto_nhdsLT htpos hlim
    refine heq.trans ?_
    ring

/-- A stopped process of a process minus a constant is the difference of the stopped process and the
constant. -/
theorem stoppedProcess_sub_const (A : ℝ≥0 → Ω → ℝ) (c : Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω ↦ A t ω - c ω) τ = fun t ω ↦ stoppedProcess A τ t ω - c ω :=
  rfl

end Kallenberg.Internal.Semimartingales
