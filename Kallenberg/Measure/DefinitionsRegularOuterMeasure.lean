/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
public import Kallenberg.Measure.InnerContent

/-! # Regular outer measures

[kallenberg2021], Chapter 2.

Regularity requires finite additivity on open sets and the two regularity conditions, without
requiring finiteness on compact sets. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-! ### Definition -/

namespace MeasureTheory

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], before Lemma 2.28: an outer measure `μ` on `S` is regular if it is finitely
additive on the open sets, if `μ A` is the infimum of `μ G` over the open sets `G ⊇ A`, for every
set `A ⊆ S` (8), and if `μ G` is the supremum of `μ K` over the compact sets `K ⊆ G`, for every open
set `G` (9). No finiteness is asked for: `μ K` may be infinite for a compact set `K`. -/
structure OuterMeasure.IsRegular (μ : OuterMeasure S) : Prop where
  union_eq_add_of_disjoint : ∀ G H : Set S, IsOpen G → IsOpen H → Disjoint G H → μ (G ∪ H) = μ G + μ H
  eq_iInf_isOpen : ∀ A : Set S, μ A = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), μ G
  eq_iSup_isCompact : ∀ G : Set S, IsOpen G → μ G = ⨆ (K : Set S) (_ : IsCompact K) (_ : K ⊆ G), μ K

end MeasureTheory
