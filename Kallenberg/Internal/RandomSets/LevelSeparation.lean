/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Bases
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UrysohnsLemma

/-! # Auxiliary results: Continuity sets of a monotone function

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.SeparatingClasses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

namespace LevelSeparation

variable {S : Type*} [TopologicalSpace S]

/-- For a continuous real-valued function `f` and a positive `t`, the closure of `{x | t < f x}` is
contained in `tsupport f`. -/
private lemma closure_setOf_lt_subset_tsupport {f : C(S, ℝ)} {t : ℝ} (ht : 0 < t) :
    closure {x | t < f x} ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  exact subset_tsupport f (Function.mem_support.mpr (ne_of_gt (lt_trans ht hx)))

/-- For a continuous real-valued function `f` with compact support and a positive `t`, the closure
of `{x | t < f x}` is compact. -/
private lemma isCompact_closure_setOf_lt {f : C(S, ℝ)} (hf : IsCompact (tsupport f)) {t : ℝ} (ht : 0 < t) :
    IsCompact (closure {x | t < f x}) :=
  hf.of_isClosed_subset isClosed_closure (closure_setOf_lt_subset_tsupport ht)

/-- For `s < t`, the closure of `{x | t < f x}` is contained in `{x | s < f x}`. -/
private lemma closure_setOf_lt_subset_setOf_lt {f : C(S, ℝ)} {s t : ℝ} (hst : s < t) :
    closure {x | t < f x} ⊆ {x | s < f x} := by
  refine (closure_minimal (fun x hx => le_of_lt hx) (isClosed_le continuous_const f.continuous)).trans ?_
  intro x hx
  exact lt_of_lt_of_le hst hx

end LevelSeparation

/-- [kallenberg2021], Lemma A6.2: for a real, non-decreasing function `h` of the relatively compact
Borel sets, the sets `B` with `h(interior B) = h(closure B)` form a separating class. -/
theorem isSeparatingClass_setOf_interior_eq_closure {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [T2Space S] [MeasurableSpace S] [BorelSpace S] {h : Set S → ℝ}
    (hh : MonotoneOn h {B | MeasurableSet B ∧ IsCompact (closure B)}) :
    IsSeparatingClass {B : Set S | (MeasurableSet B ∧ IsCompact (closure B)) ∧ h (interior B) = h (closure B)} := by
  refine ⟨fun B hB => hB.1.2, ?_⟩
  intro K G hK hG hKG
  obtain ⟨f, hfK, hf_supp, hf_supp_sub, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hG hKG
  let B : ℝ → Set S := fun t => {x | t < f x}
  have hBopen : ∀ t, IsOpen (B t) := fun t => isOpen_lt continuous_const f.continuous
  have hBmeas : ∀ t, MeasurableSet (B t) := fun t => (hBopen t).measurableSet
  have hBcomp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsCompact (closure (B t)) :=
    fun t ht => LevelSeparation.isCompact_closure_setOf_lt hf_supp ht.1
  have hclmeas : ∀ t, MeasurableSet (closure (B t)) := fun _ => isClosed_closure.measurableSet
  have hclcomp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsCompact (closure (closure (B t))) := by
    intro t ht
    rw [closure_closure]
    exact hBcomp t ht
  have hBint : ∀ t, interior (B t) = B t := fun t => (hBopen t).interior_eq
  have hcont : ∃ t ∈ Set.Ioo (0 : ℝ) 1, h (interior (B t)) = h (closure (B t)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h (B t) < h (closure (B t)) := by
      intro t ht
      have hle : h (B t) ≤ h (closure (B t)) :=
        hh ⟨hBmeas t, hBcomp t ht⟩ ⟨hclmeas t, hclcomp t ht⟩ subset_closure
      have hne : h (B t) ≠ h (closure (B t)) := by
        simpa [hBint t] using hnone t ht
      exact lt_of_le_of_ne hle hne
    let J : ℝ → Set ℝ := fun t => Set.Ioo (h (B t)) (h (closure (B t)))
    have hdisj : (Set.Ioo (0 : ℝ) 1).PairwiseDisjoint J := by
      intro s hs t ht hst
      rcases lt_or_gt_of_ne hst with hlt | hlt
      · have hle : h (closure (B t)) ≤ h (B s) :=
          hh ⟨hclmeas t, hclcomp t ht⟩ ⟨hBmeas s, hBcomp s hs⟩
            (LevelSeparation.closure_setOf_lt_subset_setOf_lt hlt)
        rw [Function.onFun, Set.disjoint_left]
        intro r hr hr'
        change r ∈ Set.Ioo (h (B s)) (h (closure (B s))) at hr
        change r ∈ Set.Ioo (h (B t)) (h (closure (B t))) at hr'
        linarith [hr.1, hr'.2, hle]
      · have hle : h (closure (B s)) ≤ h (B t) :=
          hh ⟨hclmeas s, hclcomp s hs⟩ ⟨hBmeas t, hBcomp t ht⟩
            (LevelSeparation.closure_setOf_lt_subset_setOf_lt hlt)
        rw [Function.onFun, Set.disjoint_left]
        intro r hr hr'
        change r ∈ Set.Ioo (h (B s)) (h (closure (B s))) at hr
        change r ∈ Set.Ioo (h (B t)) (h (closure (B t))) at hr'
        linarith [hr.2, hr'.1, hle]
    have hcount : (Set.Ioo (0 : ℝ) 1).Countable :=
      hdisj.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun t ht => Set.nonempty_Ioo.2 (hlt t ht))
    exact absurd (Cardinal.Real.Ioo_countable_iff.mp hcount) (by norm_num)
  obtain ⟨t, ht, h_eq⟩ := hcont
  refine ⟨B t, ⟨⟨hBmeas t, hBcomp t ht⟩, h_eq⟩, ?_, ?_⟩
  · intro x hx
    have hfx : f x = 1 := hfK hx
    change t < f x
    rw [hfx]
    exact ht.2
  · intro x hx
    have hne : f x ≠ 0 := ne_of_gt (lt_trans ht.1 hx)
    exact hf_supp_sub (subset_tsupport f (Function.mem_support.mpr hne))

end Kallenberg.Internal.RandomSets
