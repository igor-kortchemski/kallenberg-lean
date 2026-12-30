/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Mathlib.Probability.Process.HittingTime

/-! # The quadratic and predictable variations as clocks

* `forall_lt_le_iff_coe_le_hittingAfter`: the indices up to the first passage of a sequence above a
  level.
* `measurable_iSup_of_forall_lt_mem`, `measurable_edist_ennreal`: measurability of suprema up to
  such a random index.
* `pathQuadraticVariation`: the quadratic variation of a sequence of real numbers.
* Measurability, adaptedness and monotonicity of `discreteQuadraticVariation` and
  `discretePredictableVariation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.FunctionalConvergence

/-- All terms of a sequence before `k` are at most `t` iff `k` is at most the first index at which
the sequence exceeds `t`. -/
theorem forall_lt_le_iff_coe_le_hittingAfter {Ω β : Type*} [LinearOrder β] (C : ℕ → Ω → β) (t : β) (k : ℕ) (ω : Ω) :
    (∀ j < k, C j ω ≤ t) ↔ (k : WithTop ℕ) ≤ hittingAfter C (Set.Ioi t) 0 ω := by
  rw [← not_iff_not, not_le]
  refine Iff.trans ?_ (hittingAfter_lt_iff (u := C) (s := Set.Ioi t) (n := 0) (i := k) (ω := ω)).symm
  simp

/-- The supremum of `V k` over the indices `k` such that the point is in all `S j` with `j < k` is
measurable. -/
theorem measurable_iSup_of_forall_lt_mem {α : Type*} [MeasurableSpace α] {V : ℕ → α → ℝ≥0∞} {S : ℕ → Set α}
    (hV : ∀ k, Measurable (V k)) (hS : ∀ k, MeasurableSet (S k)) :
    Measurable fun x ↦ ⨆ k, ⨆ (_ : ∀ j < k, x ∈ S j), V k x := by
  classical
  refine Measurable.iSup fun k ↦ ?_
  have h : MeasurableSet {x | ∀ j < k, x ∈ S j} := by measurability
  have e : (fun x ↦ ⨆ (_ : ∀ j < k, x ∈ S j), V k x) = {x | ∀ j < k, x ∈ S j}.indicator (V k) := by
    funext x
    simp only [Set.indicator, Set.mem_ofPred_eq, iSup_eq_if, bot_eq_zero]
    congr
  rw [e]
  exact (hV k).indicator h

/-- The extended distance of two measurable functions with values in `[0, ∞]` is measurable. -/
theorem measurable_edist_ennreal {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ edist (f x) (g x) := by
  simp_rw [ENNReal.edist_eq_max]
  exact (hf.sub hg).max (hg.sub hf)

/-! ### The quadratic variation of a sequence of real numbers -/

/-- The sum of the squares of the first `k` increments of a sequence of real numbers. By definition,
`discreteQuadraticVariation M k ω = pathQuadraticVariation (fun j ↦ M j ω) k`. -/
noncomputable def pathQuadraticVariation (x : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ₑ ^ 2

/-- The increment of the quadratic variation is the square of the increment of the sequence. -/
theorem pathQuadraticVariation_succ (x : ℕ → ℝ) (k : ℕ) :
    pathQuadraticVariation x (k + 1) = pathQuadraticVariation x k + ‖x (k + 1) - x k‖ₑ ^ 2 :=
  Finset.sum_range_succ _ _

/-- The quadratic variation of a sequence is nondecreasing. -/
theorem monotone_pathQuadraticVariation (x : ℕ → ℝ) : Monotone (pathQuadraticVariation x) :=
  monotone_nat_of_le_succ fun k ↦ (pathQuadraticVariation_succ x k).symm ▸ le_self_add

/-- The quadratic variation up to `k` is a measurable function of the sequence. -/
theorem measurable_pathQuadraticVariation (k : ℕ) : Measurable fun x : ℕ → ℝ ↦ pathQuadraticVariation x k :=
  Finset.measurable_fun_sum _ fun j _ ↦ ((measurable_pi_apply (j + 1)).sub (measurable_pi_apply j)).enorm.pow_const 2

/-! ### The variations of a sequence of random variables -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {M : ℕ → Ω → ℝ} {𝓕 : Filtration ℕ m} {P : Measure Ω}

/-- The quadratic variation up to a finite index is finite. -/
theorem discreteQuadraticVariation_ne_top {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    discreteQuadraticVariation M k ω ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top enorm_ne_top

/-- The quadratic variation as a sum of real numbers. -/
theorem toReal_discreteQuadraticVariation {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (discreteQuadraticVariation M k ω).toReal = ∑ j ∈ Finset.range k, (M (j + 1) ω - M j ω) ^ 2 := by
  simp [discreteQuadraticVariation, ENNReal.toReal_sum, Real.enorm_eq_ofReal_abs, sq_abs]

/-- The quadratic variation of a sequence of random variables is measurable. -/
theorem measurable_discreteQuadraticVariation (hM : ∀ k, Measurable (M k)) (k : ℕ) :
    Measurable (discreteQuadraticVariation M k) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact ((hM (j + 1)).sub (hM j)).enorm.pow_const 2

/-- The quadratic variation of an adapted process is adapted. -/
theorem adapted_discreteQuadraticVariation (hM : Adapted 𝓕 M) : Adapted 𝓕 (discreteQuadraticVariation M) := by
  intro n
  apply Finset.measurable_sum
  intro j hj
  have h1 : Measurable[𝓕 n] (M (j + 1)) := (hM (j + 1)).mono (𝓕.mono (Finset.mem_range.1 hj)) le_rfl
  have h2 : Measurable[𝓕 n] (M j) := (hM j).mono (𝓕.mono (Finset.mem_range.1 hj).le) le_rfl
  exact (measurable_enorm.comp (h1.sub h2)).pow_const 2

/-- The predictable variation starts at zero. -/
theorem discretePredictableVariation_zero (𝓕 : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (ω : Ω) :
    discretePredictableVariation 𝓕 P M 0 ω = 0 := rfl

/-- The paths of the predictable variation are nondecreasing. -/
theorem monotone_discretePredictableVariation (𝓕 : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone fun k ↦ discretePredictableVariation 𝓕 P M k ω :=
  monotone_nat_of_le_succ fun k ↦ by
    simp only [discretePredictableVariation, Finset.sum_range_succ]
    exact le_self_add

/-- The predictable variation is adapted. -/
theorem adapted_discretePredictableVariation (𝓕 : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) :
    Adapted 𝓕 (discretePredictableVariation 𝓕 P M) := by
  intro n
  apply Finset.measurable_sum
  intro j hj
  exact (measurable_condLExp (𝓕 j) P _).mono (𝓕.mono (Finset.mem_range.1 hj).le) le_rfl

/-- The predictable variation is measurable. -/
theorem measurable_discretePredictableVariation (𝓕 : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable (discretePredictableVariation 𝓕 P M k) :=
  (adapted_discretePredictableVariation 𝓕 P M k).mono (𝓕.le k) le_rfl

end Kallenberg.Internal.FunctionalConvergence
