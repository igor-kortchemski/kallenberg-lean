/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Order.Compact
public import Kallenberg.LocalTime.Definitions

/-! # Auxiliary results: Local absolute continuity and densities

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ConvexMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- Adding a constant preserves absolute continuity on an interval. -/
private lemma absolutelyContinuousOnInterval_const_add {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ c + f x) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  simpa [Real.dist_eq] using h E hE hlen

/-- A function on `ℝ` is absolutely continuous on every bounded interval iff it is the integral
of a locally integrable density. -/
theorem locallyAbsolutelyContinuousFunction_iff_exists_density (F : ℝ → ℝ) :
    LocallyAbsolutelyContinuousFunction F ↔
      ∃ g : ℝ → ℝ, LocallyIntegrable g ∧ ∀ a b : ℝ, F b - F a = ∫ x in a..b, g x := by
  constructor
  · intro hF
    refine ⟨deriv F, ?_, ?_⟩
    · intro x
      have h_int : IntervalIntegrable (deriv F) volume (x - 1) (x + 1) :=
        (hF (x - 1) (x + 1)).intervalIntegrable_deriv
      have h_Ioc : IntegrableOn (deriv F) (Set.Ioc (x - 1) (x + 1)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h_int
      refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      exact h_Ioc.mono_set fun y hy ↦ ⟨hy.1, hy.2.le⟩
    · intro a b
      exact (hF a b).integral_deriv_eq_sub.symm
  · rintro ⟨g, hg, hF⟩ a b
    have hg_int : IntervalIntegrable g volume a b :=
      (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have h_int_ac : AbsolutelyContinuousOnInterval (fun x ↦ ∫ v in a..x, g v) a b :=
      hg_int.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have h_add_ac : AbsolutelyContinuousOnInterval (fun x ↦ F a + ∫ v in a..x, g v) a b :=
      absolutelyContinuousOnInterval_const_add (f := fun x ↦ ∫ v in a..x, g v) h_int_ac
    refine h_add_ac.congr fun x _ ↦ ?_
    have hx := hF a x
    linarith

end Kallenberg.Internal.LocalTime
