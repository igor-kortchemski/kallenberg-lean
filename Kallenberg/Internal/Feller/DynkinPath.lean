/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.DynkinFormula

/-! # Feller processes: the Dynkin process along one path

Pathwise properties of `f(x_t) - f(x_0) - ∫_0^t A f(x_s) ds`, for a càdlàg path `x` in `S ∪ {∞}`:
bound, left limits and jumps. Used for [kallenberg2021], Proposition 17.29. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [T2Space S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- A bound for the Dynkin process in terms of the Lebesgue measure of the time interval. -/
theorem abs_dynkinProcess_le_measure (f : (semigroupGenerator T).domain)
    {x : ℝ≥0 → OnePoint S} (t : ℝ≥0) :
    |dynkinProcess T f x t| ≤
      2 * ‖(f : C₀(S, ℝ))‖ +
        ‖(semigroupGenerator T f : C₀(S, ℝ))‖ * lebesgueNNReal.real (Set.Iic t) := by
  change |((f : C₀(S, ℝ)).toOnePoint (x t) -
      (f : C₀(S, ℝ)).toOnePoint (x 0)) -
      ∫ s in Set.Iic t, (semigroupGenerator T f).toOnePoint (x s) ∂lebesgueNNReal| ≤
    2 * ‖(f : C₀(S, ℝ))‖ +
      ‖(semigroupGenerator T f : C₀(S, ℝ))‖ * lebesgueNNReal.real (Set.Iic t)
  refine (norm_sub_le
    (a := ((f : C₀(S, ℝ)).toOnePoint (x t) - (f : C₀(S, ℝ)).toOnePoint (x 0)))
    (b := ∫ s in Set.Iic t, (semigroupGenerator T f).toOnePoint (x s) ∂lebesgueNNReal)).trans
    (add_le_add ?_ ?_)
  · refine (norm_sub_le
      (a := (f : C₀(S, ℝ)).toOnePoint (x t))
      (b := (f : C₀(S, ℝ)).toOnePoint (x 0))).trans ?_
    calc
      ‖(f : C₀(S, ℝ)).toOnePoint (x t)‖ + ‖(f : C₀(S, ℝ)).toOnePoint (x 0)‖
          = |(f : C₀(S, ℝ)).toOnePoint (x t)| + |(f : C₀(S, ℝ)).toOnePoint (x 0)| := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖(f : C₀(S, ℝ))‖ + ‖(f : C₀(S, ℝ))‖ :=
            add_le_add (abs_toOnePoint_le (f : C₀(S, ℝ)) (x t))
              (abs_toOnePoint_le (f : C₀(S, ℝ)) (x 0))
      _ = 2 * ‖(f : C₀(S, ℝ))‖ := (two_mul _).symm
  · exact norm_setIntegral_le_of_norm_le_const (lebesgueNNReal_Iic_lt_top t)
      fun s _ ↦ abs_toOnePoint_le (semigroupGenerator T f : C₀(S, ℝ)) (x s)

/-- Along a càdlàg path in `S ∪ {∞}`, the integral of `g` is a continuous function of the upper
bound, for `g ∈ C₀(S)`. -/
private lemma continuous_setIntegral_toOnePoint (g : C₀(S, ℝ)) {x : ℝ≥0 → OnePoint S} (hx : IsCadlag x) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, g.toOnePoint (x s) ∂lebesgueNNReal :=
  continuous_setIntegral_Iic
    (measurable_of_isRightContinuous_nnreal (hx.isRightContinuous.continuous_comp g.toOnePoint.continuous))
    fun _ ↦ abs_toOnePoint_le g _

/-- Along a càdlàg path in `S ∪ {∞}`, the Dynkin process is càdlàg. -/
theorem isCadlag_dynkinProcess (f : (semigroupGenerator T).domain)
    {x : ℝ≥0 → OnePoint S} (hx : IsCadlag x) :
    IsCadlag (dynkinProcess T f x) := by
  have h1 : IsCadlag fun t : ℝ≥0 ↦ (f : C₀(S, ℝ)).toOnePoint (x t) :=
    hx.continuous_comp (f : C₀(S, ℝ)).toOnePoint.continuous
  have h2 : IsCadlag fun t : ℝ≥0 ↦ (f : C₀(S, ℝ)).toOnePoint (x 0) := continuous_const.isCadlag
  exact (h1.continuous_comp₂ h2 continuous_sub).continuous_comp₂
    (continuous_setIntegral_toOnePoint (semigroupGenerator T f) hx).isCadlag continuous_sub

/-- The left limit of a Dynkin process at a positive time is given by the same formula with
the left limit of the underlying path. -/
theorem leftLim_dynkinProcess (f : (semigroupGenerator T).domain)
    {x : ℝ≥0 → OnePoint S} (hx : IsCadlag x) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (dynkinProcess T f x) t =
      (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x t) -
        (f : C₀(S, ℝ)).toOnePoint (x 0) -
        ∫ s in Set.Iic t, (semigroupGenerator T f).toOnePoint (x s) ∂lebesgueNNReal := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine leftLim_eq_of_tendsto (h := hne) ?_
  have hf_lim : Tendsto (fun s : ℝ≥0 ↦ (f : C₀(S, ℝ)).toOnePoint (x s)) (𝓝[<] t)
      (𝓝 ((f : C₀(S, ℝ)).toOnePoint (Function.leftLim x t))) :=
    (f : C₀(S, ℝ)).toOnePoint.continuous.tendsto _ |>.comp (hx.tendsto_nhdsLT_leftLim t)
  exact (hf_lim.sub tendsto_const_nhds).sub
    ((continuous_setIntegral_toOnePoint (semigroupGenerator T f) hx).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

/-- The jump at time `t` of a Dynkin process stopped at a deterministic time `n` is the jump of
`f` along the path when `t ≤ n`, and is zero after `n`. -/
theorem pathJump_dynkinProcess_min (f : (semigroupGenerator T).domain)
    {x : ℝ≥0 → OnePoint S} (hx : IsCadlag x) (n : ℕ) (t : ℝ≥0) :
    pathJump (fun s : ℝ≥0 ↦ dynkinProcess T f x (min s (n : ℝ≥0))) t =
      if t ≤ (n : ℝ≥0) then
        (f : C₀(S, ℝ)).toOnePoint (x t) -
          (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x t)
      else 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    have hleft : Function.leftLim x 0 = x 0 :=
      leftLim_eq_of_isBot (by intro b; exact bot_le)
    rw [pathJump, leftLim_eq_of_isBot (fun _ ↦ zero_le), sub_self]
    simp [hleft]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    by_cases htn : t ≤ (n : ℝ≥0)
    · have hNlim : Function.leftLim
          (fun s : ℝ≥0 ↦ dynkinProcess T f x (min s (n : ℝ≥0))) t =
          Function.leftLim (dynkinProcess T f x) t := by
        refine leftLim_eq_of_tendsto (h := hne) ?_
        have hM := (isCadlag_dynkinProcess f hx).tendsto_nhdsLT_leftLim t
        have heq : (fun s : ℝ≥0 ↦ dynkinProcess T f x (min s (n : ℝ≥0))) =ᶠ[𝓝[<] t]
            fun s : ℝ≥0 ↦ dynkinProcess T f x s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact congrArg (dynkinProcess T f x)
            (min_eq_left (le_trans (le_of_lt hs) htn))
        exact hM.congr' heq.symm
      rw [ite_eq_left htn, pathJump, hNlim, leftLim_dynkinProcess f hx htpos,
        show min t (n : ℝ≥0) = t from min_eq_left htn]
      unfold dynkinProcess
      ring
    · have hnt : (n : ℝ≥0) < t := lt_of_not_ge htn
      have hNlim : Function.leftLim
          (fun s : ℝ≥0 ↦ dynkinProcess T f x (min s (n : ℝ≥0))) t =
          dynkinProcess T f x n := by
        refine leftLim_eq_of_tendsto (h := hne) ?_
        have hev : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, (n : ℝ≥0) < s := by
          have hmem : Set.Ioi (n : ℝ≥0) ∈ 𝓝 t := isOpen_Ioi.mem_nhds hnt
          exact nhdsWithin_le_nhds hmem
        have heq : (fun s : ℝ≥0 ↦ dynkinProcess T f x (min s (n : ℝ≥0))) =ᶠ[𝓝[<] t]
            fun _ : ℝ≥0 ↦ dynkinProcess T f x n := by
          filter_upwards [hev] with s hs
          exact congrArg (dynkinProcess T f x) (min_eq_right (le_of_lt hs))
        exact tendsto_const_nhds.congr' heq.symm
      rw [ite_eq_right htn, pathJump, hNlim, show min t (n : ℝ≥0) = n from min_eq_right hnt.le]
      ring

end Kallenberg.Internal.Feller
