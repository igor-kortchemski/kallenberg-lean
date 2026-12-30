/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Elementary bounds for the killed transition operators

The transition operators of Brownian motion killed at the exit from `D`: positivity, monotonicity,
bounds, and the fact that they only see the values of the function in `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The killed transition of a nonnegative function is nonnegative. -/
lemma killedTransition_nonneg (t : ℝ≥0) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x :=
  integral_nonneg fun _ ↦ hg0 _

/-- If `0 ≤ g ≤ C`, then the killed transition of `g` is at most `C`. -/
lemma killedTransition_le_const (hQ : IsBrownianFamily Q) (t : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {C : ℝ} (hgC : ∀ x, g x ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x ≤ C := by
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  have hC0 : 0 ≤ C := (hg0 x).trans (hgC x)
  have hfi : Integrable (fun ω ↦ g (ω.1 t))
      ((Q x).restrict {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}) :=
    (integrable_const C).mono (hg.comp (Internal.LocalTime.measurable_continuousPath_eval t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hg0 _)]
        simpa [Real.norm_of_nonneg hC0] using hgC (ω.1 t))
  calc
    killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x ≤
        ∫ _ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, C ∂Q x := by
      apply integral_mono_ae hfi (integrable_const C)
      exact ae_of_all _ fun ω ↦ hgC _
    _ = C * (Q x).real {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ C := mul_le_of_le_one_right hC0 measureReal_le_one

/-- The killed transition operator at time `t` is monotone in the function. -/
lemma killedTransitionENNReal_mono (t : ℝ≥0) {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfg : f ≤ g) (x : EuclideanSpace ℝ (Fin d)) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ≤
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x :=
  lintegral_mono fun ω => hfg (ω.1 t)

/-- For an open set `D` and `x ∈ D`, the killed transition of `f` at `(t, x)` depends only on the
values of `f` in `D`. -/
lemma killedTransitionENNReal_indicator_eq_of_mem (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (t : ℝ≥0) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (D.indicator f) x := by
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    (measurable_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD) measurableSet_Ioi
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0 hωt
  have hmem : ω.1 t ∈ D := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
    · rw [← ht, hω0]
      exact hx
    · exact domainExitTime_mem_of_lt ω ht hωt
  exact (Set.indicator_of_mem hmem f).symm

end Kallenberg.Internal.PotentialTheory
