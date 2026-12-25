/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.Probability.Kernel.Basic

/-! # Auxiliary results: Localized

Lemmas for the statements of `Kallenberg.Measure.Localized` (general lemmas only: this module cannot
import that file). -/

@[expose] public section

open scoped ENNReal Function

namespace MeasureTheory.VectorMeasure

variable {S : Type*} [MeasurableSpace S] {K : ℕ → Set S} {m : ℕ → SignedMeasure S}

/-- Restrictions from a compatible family agree with earlier members along a monotone
measurable exhaustion. -/
theorem restrict_eq_of_monotone_compatible (hmono : Monotone K) (hmeas : ∀ n, MeasurableSet (K n))
    (hself : ∀ n, m n = (m n).restrict (K n))
    (hstep : ∀ n, (m (n + 1)).restrict (K n) = m n) {k n : ℕ} (hkn : k ≤ n) :
    (m n).restrict (K k) = m k := by
  induction n, hkn using Nat.le_induction with
  | base => exact (hself k).symm
  | succ n hkn ih =>
      rw [← Set.inter_eq_left.2 (hmono hkn), ← restrict_restrict (m (n + 1))
        (hmeas k) (hmeas n), hstep n]
      exact ih

/-- Members of a compatible family give the same value to any measurable set contained in
an earlier exhaustion set. -/
theorem apply_eq_of_monotone_compatible (hmono : Monotone K) (hmeas : ∀ n, MeasurableSet (K n))
    (hself : ∀ n, m n = (m n).restrict (K n))
    (hstep : ∀ n, (m (n + 1)).restrict (K n) = m n) {A : Set S} {k n : ℕ}
    (hA : MeasurableSet A) (hAk : A ⊆ K k) (hkn : k ≤ n) : m n A = m k A := by
  have h := restrict_eq_of_monotone_compatible hmono hmeas hself hstep hkn
  calc
    m n A = m n (A ∩ K k) := congrArg (m n) (Set.inter_eq_left.2 hAk).symm
    _ = ((m n).restrict (K k)) A := (restrict_apply (m n) (hmeas k) hA).symm
    _ = m k A := congrArg (fun v : SignedMeasure S ↦ v A) h

end MeasureTheory.VectorMeasure

namespace ProbabilityTheory

open Set

/-- A kernel whose masses are finite on a fixed measurable disjoint cover is s-finite.
The finite pieces are obtained by stratifying the parameter space according to these masses. -/
theorem isSFiniteKernel_of_isFinite_on_disjoint_cover {α S : Type*}
    [MeasurableSpace α] [MeasurableSpace S] (κ : Kernel α S) (D : ℕ → Set S)
    (hD : ∀ n, MeasurableSet (D n)) (hdisj : Pairwise (Disjoint on D))
    (hUnion : ⋃ n, D n = Set.univ) (hfin : ∀ n a, κ a (D n) < ∞) :
    IsSFiniteKernel κ := by
  classical
  let F : ℕ → ℕ → Set α := fun n k ↦ {a | κ a (D n) < (k : ℝ≥0∞) + 1}
  have hF (n k : ℕ) : MeasurableSet (F n k) :=
    (Kernel.measurable_coe κ (hD n)) (measurableSet_Iio)
  have hFexists (n : ℕ) (a : α) : ∃ k, a ∈ F n k := by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hfin n a).ne
    exact ⟨k, hk.trans_le (by simp)⟩
  let E : ℕ → ℕ → Set α := fun n k ↦ disjointed (F n) k
  have hE (n k : ℕ) : MeasurableSet (E n k) := MeasurableSet.disjointed (hF n) k
  let q : ℕ × ℕ → Kernel α S := fun p ↦
    Kernel.piecewise (hE p.1 p.2) (κ.restrict (hD p.1)) 0
  have hq (p : ℕ × ℕ) : IsFiniteKernel (q p) := by
    refine ⟨⟨(p.2 : ℝ≥0∞) + 1, by simp, fun a ↦ ?_⟩⟩
    simp only [q, Kernel.piecewise_apply']
    split_ifs with ha
    · rw [Kernel.restrict_apply' _ _ _ MeasurableSet.univ, Set.univ_inter]
      exact (disjointed_subset (F p.1) p.2 ha).le
    · simp
  refine ⟨⟨fun r ↦ q (Nat.pairEquiv.symm r), fun _ ↦ hq _, ?_⟩⟩
  have hinner (a : α) (n : ℕ) {A : Set S} (hA : MeasurableSet A) :
      ∑' k, q (n, k) a A = (κ a).restrict (D n) A := by
    let k := Nat.find (hFexists n a)
    have ha : a ∈ E n k := by
      change a ∈ disjointed (F n) k
      rw [← preimage_find_eq_disjointed (F n) (hFexists n) k]
      rfl
    rw [tsum_eq_single k]
    · simp only [q, Kernel.piecewise_apply']

      rw [ite_eq_left ha]
      rfl
    · intro k' hk'
      simp only [q, Kernel.piecewise_apply']
      split_ifs with hak'
      · exact (Set.disjoint_left.1 (disjoint_disjointed (F n) (Ne.symm hk')) ha hak').elim
      · rfl
  ext a A hA
  rw [Kernel.sum_apply' _ _ hA]
  change κ a A = ∑' r, (fun p : ℕ × ℕ ↦ q p a A) (Nat.pairEquiv.symm r)
  rw [Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ q p a A), ENNReal.tsum_prod']
  simp_rw [hinner a _ hA]
  rw [← MeasureTheory.Measure.sum_apply _ hA, ← MeasureTheory.Measure.restrict_iUnion hdisj hD, hUnion,
    MeasureTheory.Measure.restrict_univ]

end ProbabilityTheory
