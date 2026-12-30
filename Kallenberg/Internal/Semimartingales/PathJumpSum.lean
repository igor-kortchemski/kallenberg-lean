/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # The sum of the jumps of an increasing path

For an increasing right-continuous path `a`, the path `pathJumpSum a` of the sums `∑_{s ≤ t} Δa_s`,
the continuous path `a - pathJumpSum a`, and their Lebesgue–Stieltjes measures: they are the
restrictions of the measure of `a` to its atoms and to their complement. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- The sum of the jumps of a path up to time `t`. -/
noncomputable def pathJumpSum (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∑' s : Set.Iic t, pathJump x (s : ℝ≥0)

/-- The sum of the jumps vanishes at time `0`. -/
theorem pathJumpSum_zero (a : ℝ≥0 → ℝ) : pathJumpSum a 0 = 0 :=
  tsum_Iic_zero (Kallenberg.Internal.Compensator.pathJump_zero a)

/-- The sum of the jumps of an increasing right-continuous path is nondecreasing. -/
theorem monotone_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a) :
    Monotone (pathJumpSum a) :=
  monotone_tsum_Iic_of_nonneg (fun s ↦ pathJump_nonneg_of_monotone ha s) (summable_pathJump_of_monotone ha hrc)

/-- The increment over `(u, v]` of the sum of the jumps of an increasing right-continuous path is
the sum of the jumps in `(u, v]`. -/
theorem pathJumpSum_sub_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a)
    {u v : ℝ≥0} (huv : u ≤ v) :
    pathJumpSum a v - pathJumpSum a u = ∑' s : Set.Ioc u v, pathJump a (s : ℝ≥0) :=
  tsum_Iic_sub_Iic huv (summable_pathJump_of_monotone ha hrc v)

/-- The sum of the jumps of an increasing right-continuous path is right-continuous with left
limits. -/
theorem isCadlag_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a) : IsCadlag (pathJumpSum a) :=
  isCadlag_tsum_Iic fun t ↦ (summable_pathJump_of_monotone ha hrc t).abs

/-- The sum of the jumps of an increasing right-continuous path has the same jumps as the path. -/
theorem pathJump_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a) (t : ℝ≥0) :
    pathJump (pathJumpSum a) t = pathJump a t :=
  pathJump_tsum_Iic (Kallenberg.Internal.Compensator.pathJump_zero a) (fun t ↦ (summable_pathJump_of_monotone ha hrc t).abs) t

/-- An increasing right-continuous path minus the sum of its jumps is continuous. -/
theorem continuous_sub_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) : Continuous fun t => a t - pathJumpSum a t := by
  have hcad := Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous ha hrc
  refine continuous_of_isCadlag_of_pathJump_eq_zero (hcad.fun_sub (isCadlag_pathJumpSum ha hrc)) fun t ↦ ?_
  rw [pathJump_sub_of_isCadlag hcad (isCadlag_pathJumpSum ha hrc), pathJump_pathJumpSum ha hrc, sub_self]

/-- An increasing right-continuous path minus the sum of its jumps is nondecreasing. -/
theorem monotone_sub_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) : Monotone fun t => a t - pathJumpSum a t := by
  intro s t hst
  have hsub := pathJumpSum_sub_pathJumpSum ha hrc hst
  have hle := tsum_pathJump_le_pathMeasure ha hrc (S := Set.Ioc s t) (by
    intro r hr
    exact hr.2)
  have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).1 s t
  have hnonneg : 0 ≤ a t - a s := sub_nonneg.mpr (ha hst)
  have hle' : ∑' r : Set.Ioc s t, pathJump a (r : ℝ≥0) ≤ a t - a s := by
    have hle'' : ∑' r : Set.Ioc s t, pathJump a (r : ℝ≥0) ≤ (ENNReal.ofReal (a t - a s)).toReal := by
      rw [← hspec]
      exact hle
    rwa [ENNReal.toReal_ofReal hnonneg] at hle''
  linarith

/-- The Lebesgue–Stieltjes measure of the sum of the jumps of an increasing right-continuous path is
the sum of the point masses of the measure of the path. -/
theorem pathMeasure_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) :
    pathMeasure (pathJumpSum a) =
      Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s) := by
  have hSmono := monotone_pathJumpSum ha hrc
  have hSrc := (isCadlag_pathJumpSum ha hrc).isRightContinuous
  have hspecS := Kallenberg.Internal.Compensator.pathMeasure_spec hSmono hSrc
  have hspeca := Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc
  let μ : Measure ℝ≥0 := Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s)
  have hμ0 : μ {0} = 0 := by
    simp only [μ]
    rw [Measure.sum_smul_dirac_singleton, hspeca.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero,
      ENNReal.ofReal_zero]
  have hS0 : pathMeasure (pathJumpSum a) {0} = 0 := by
    rw [hspecS.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero (pathJumpSum a), ENNReal.ofReal_zero]
  have hSfin : ∀ t : ℝ≥0, pathMeasure (pathJumpSum a) (Set.Ioc 0 t) ≠ ∞ := by
    intro t
    rw [hspecS.1 0 t]
    exact ENNReal.ofReal_lt_top.ne
  refine Kallenberg.Internal.PointProcesses.measure_ext_Ioc_zero hS0 hμ0 hSfin fun t => ?_
  rw [hspecS.1 0 t, pathJumpSum_sub_pathJumpSum ha hrc (zero_le : (0 : ℝ≥0) ≤ t)]
  have hsum : Summable fun s : Set.Ioc 0 t => pathJump a (s : ℝ≥0) := by
    have hIic := summable_pathJump_of_monotone ha hrc t
    have hind : Summable ((Set.Iic t).indicator (fun s : ℝ≥0 => pathJump a s)) :=
      summable_subtype_iff_indicator.mp hIic
    have hind' : Summable ((Set.Ioc 0 t).indicator (fun s : ℝ≥0 => pathJump a s)) := by
      refine (hind.indicator (Set.Ioc 0 t)).congr ?_
      intro x
      by_cases hx : x ∈ Set.Ioc 0 t
      · have hxv : x ∈ Set.Iic t := hx.2
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxv]
      · simp [Set.indicator_of_notMem hx]
    exact summable_subtype_iff_indicator.mpr hind'
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun s : Set.Ioc 0 t => pathJump a (s : ℝ≥0)) (fun s => pathJump_nonneg_of_monotone ha (s : ℝ≥0)) hsum]
  rw [Measure.sum_apply _ measurableSet_Ioc]
  have h2 : ∀ s : ℝ≥0,
      (pathMeasure a {s} • Measure.dirac s) (Set.Ioc 0 t) =
        (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => pathMeasure a {r}) s := by
    intro s
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hs : s ∈ Set.Ioc 0 t <;> simp [hs]
  simp_rw [h2]
  rw [← tsum_subtype (Set.Ioc 0 t) (fun s : ℝ≥0 => pathMeasure a {s})]
  simp only [hspeca.2.1]

/-- The Lebesgue–Stieltjes measure of an increasing right-continuous path is the sum of the measures
of the path minus its jumps and of the sum of the jumps. -/
theorem pathMeasure_eq_sub_add_pathJumpSum {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) :
    pathMeasure a = pathMeasure (fun t => a t - pathJumpSum a t) + pathMeasure (pathJumpSum a) := by
  have hadd := Kallenberg.Internal.StochasticCalculus.pathMeasure_add (monotone_sub_pathJumpSum ha hrc)
    (continuous_sub_pathJumpSum ha hrc).isRightContinuous (monotone_pathJumpSum ha hrc)
    (isCadlag_pathJumpSum ha hrc).isRightContinuous
  simpa only [sub_add_cancel] using hadd

/-- The Lebesgue–Stieltjes measure of an increasing right-continuous path is the sum of the measure
of the path minus its jumps and of its point masses. -/
theorem pathMeasure_eq_sub_add_atoms {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) :
    pathMeasure a = pathMeasure (fun t => a t - pathJumpSum a t) +
      Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s) := by
  rw [← pathMeasure_pathJumpSum ha hrc]
  exact pathMeasure_eq_sub_add_pathJumpSum ha hrc

/-- The set of jump times of a nondecreasing path is countable. -/
theorem countable_setOf_pathJump_ne_zero_of_monotone {x : ℝ≥0 → ℝ} (hmono : Monotone x) :
    Set.Countable {s : ℝ≥0 | pathJump x s ≠ 0} := by
  refine (hmono.countable_not_continuousAt).mono ?_
  intro s hs hcont
  apply hs
  by_cases hs0 : s = 0
  · subst s
    exact Kallenberg.Internal.Compensator.pathJump_zero x
  · have htpos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs0)
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hlim : Tendsto x (𝓝[<] s) (𝓝 (x s)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [pathJump, leftLim_eq_of_tendsto (h := hne) hlim, sub_self]

/-- The atoms of the Lebesgue–Stieltjes measure of an increasing right-continuous path are its jump
times. -/
theorem atoms_pathMeasure_eq_setOf_pathJump_ne_zero {a : ℝ≥0 → ℝ}
    (ha : Monotone a) (hrc : IsRightContinuous a) :
    Measure.atoms (pathMeasure a) = {s : ℝ≥0 | pathJump a s ≠ 0} := by
  ext s
  simp only [Measure.atoms, Set.mem_ofPred_eq]
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).2.1 s, ENNReal.ofReal_pos]
  have hnonneg : 0 ≤ pathJump a s := pathJump_nonneg_of_monotone ha s
  exact ⟨ne_of_gt, fun hne => lt_of_le_of_ne hnonneg (Ne.symm hne)⟩

/-- The set of the atoms of the Lebesgue–Stieltjes measure of an increasing right-continuous path is
measurable. -/
theorem measurableSet_atoms_pathMeasure_of_monotone {a : ℝ≥0 → ℝ}
    (ha : Monotone a) (hrc : IsRightContinuous a) :
    MeasurableSet (Measure.atoms (pathMeasure a)) := by
  rw [atoms_pathMeasure_eq_setOf_pathJump_ne_zero ha hrc]
  exact (countable_setOf_pathJump_ne_zero_of_monotone ha).measurableSet

/-- The Lebesgue–Stieltjes measures of the sum of the jumps of an increasing right-continuous path
`a`, and of `a` minus this sum, are the restrictions of the measure of `a` to its atoms and to their
complement. -/
theorem restrict_atoms_pathMeasure {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a) :
    (pathMeasure a).restrict (Measure.atoms (pathMeasure a)) = pathMeasure (pathJumpSum a) ∧
      (pathMeasure a).restrict (Measure.atoms (pathMeasure a))ᶜ = pathMeasure (fun t => a t - pathJumpSum a t) := by
  set A := Measure.atoms (pathMeasure a) with hA
  have hAm : MeasurableSet A := measurableSet_atoms_pathMeasure_of_monotone ha hrc
  have hAc : A.Countable := by
    rw [hA, atoms_pathMeasure_eq_setOf_pathJump_ne_zero ha hrc]
    exact countable_setOf_pathJump_ne_zero_of_monotone ha
  have hcont := continuous_sub_pathJumpSum ha hrc
  have h1 : pathMeasure (fun t => a t - pathJumpSum a t) A = 0 := by
    refine (measure_null_iff_singleton hAc).2 fun s _ ↦ ?_
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (monotone_sub_pathJumpSum ha hrc) hcont.isRightContinuous).2.1 s,
      Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hcont.continuousAt, ENNReal.ofReal_zero]
  have h2 : pathMeasure (pathJumpSum a) Aᶜ = 0 := by
    rw [pathMeasure_pathJumpSum ha hrc, Measure.sum_apply _ hAm.compl, ENNReal.tsum_eq_zero]
    intro s
    by_cases hs : s ∈ A
    · simp [Measure.dirac_apply' _ hAm.compl, hs]
    · have h3 : pathMeasure a {s} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hs)
      simp [h3]
  have hsum := pathMeasure_eq_sub_add_pathJumpSum ha hrc
  constructor
  · rw [hsum, Measure.restrict_add, Measure.restrict_eq_zero.2 h1, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h2)
  · rw [hsum, Measure.restrict_add, Measure.restrict_eq_zero.2 h2, add_zero]
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    simpa using h1

end Kallenberg.Internal.Semimartingales
