/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.PoissonUnions
public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.RandomSets.CapacityLimits
public import Kallenberg.Internal.RandomSets.TruncatedLaw
public import Kallenberg.Internal.RandomSets.LocalUniqueness

import Kallenberg.Measure.Supplements
import Kallenberg.PotentialTheory.LastExit
import Kallenberg.Internal.RandomSets.HitSubbasis
import Kallenberg.Internal.RandomSets.LawDetermination
import Kallenberg.Internal.RandomSets.RegularWindows
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.SetAccumulate
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Auxiliary results: Compatible restrictions and the Green intensity

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`.

An alternating function on a separating class of compact sets, continuous from above, is the
function of the hitting masses of a measure on the nonempty closed sets: this measure is the
increasing limit of the finite measures given by the truncations of the function along an
exhaustion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

/-- A separating class closed under finite unions contains a non-decreasing sequence of sets such
that every compact set is contained in one of them. -/
private lemma exists_monotone_exhaustion {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] {R : Set (Set S)}
    (hs : IsSeparatingClass R) (hu : ∀ B ∈ R, ∀ V ∈ R, B ∪ V ∈ R) :
    ∃ A : ℕ → Set S, (∀ n, A n ∈ R) ∧ Monotone A ∧ ∀ L, IsCompact L → ∃ n, L ⊆ A n := by
  let K : CompactExhaustion S := CompactExhaustion.choice S
  have hB : ∀ n, ∃ B ∈ R, K n ⊆ B ∧ B ⊆ Set.univ := fun n ↦ hs.exists_between (K n) Set.univ (K.isCompact n) isOpen_univ (Set.subset_univ _)
  choose B hBR hKB _ using hB
  refine ⟨Set.accumulate B, fun n ↦ ?_, Set.monotone_accumulate, fun L hL ↦ ?_⟩
  · induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact hBR 0
    | succ n ih => rw [Set.accumulate_succ]; exact hu _ ih _ (hBR (n + 1))
  · obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    exact ⟨n, (hn.trans (hKB n)).trans Set.subset_accumulate⟩

/-- Let `R` be a separating class of compact sets, closed under finite unions, and let `c` be
alternating on `R`, with `c ∅ = 0` and continuous from above on `R`. Then there is a measure on the
space of closed sets, null on the empty closed set, which gives the mass `c B` to the set of the
closed sets that hit `B`, for every `B` in `R`. -/
theorem GreenIntensity.exists_measure_hit_eq {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {R : Set (Set S)}
    (hs : IsSeparatingClass R) (hk : ∀ B ∈ R, IsCompact B) (hu : ∀ B ∈ R, ∀ V ∈ R, B ∪ V ∈ R) {c : Set S → ℝ} (hc : IsAlternatingOn c R) (hz : c ∅ = 0)
    (hr : ∀ B ∈ R, ∀ r : ℝ, c B < r → ∃ V ∈ R, B ⊆ interior V ∧ c V < r) :
    ∃ ν : Measure (FellCloseds S), ν {F | (F : Set S) = ∅} = 0 ∧ ∀ B ∈ R, ν (FellCloseds.hit B) = ENNReal.ofReal (c B) := by
  obtain ⟨A, hAR, hAm, hAc⟩ := exists_monotone_exhaustion hs hu
  choose μ hfin hμu hμh using fun n ↦ TruncatedLaw.localLaw hs hk hu hc hz hr (hAR n)
  -- the mass of the sets that hit a set contained in the window
  have hin : ∀ n, ∀ B ∈ R, B ⊆ A n → (μ n).real (FellCloseds.hit B) = c B := by
    intro n B hB hBA
    rw [hμh n B hB, Set.union_eq_self_of_subset_right hBA]
    ring
  have hin' : ∀ n, ∀ B ∈ R, B ⊆ A n → μ n (FellCloseds.hit B) = ENNReal.ofReal (c B) := by
    intro n B hB hBA
    rw [← hin n B hB hBA, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μ n) _)]
  -- the measures are compatible
  have hres : ∀ m n, m ≤ n → (μ n).restrict (FellCloseds.hit (A m)) = μ m := by
    intro m n hmn
    refine LawDetermination.finite_ext hs ?_ fun B hB ↦ ?_
    · rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hin n (A m) (hAR m) (hAm hmn), hμu m]
    · rw [LocalUniqueness.hit_restrict (hk _ (hAR m)) (hk B hB) (measure_ne_top (μ n) _) (measure_ne_top (μ n) _), hin n (A m) (hAR m) (hAm hmn), hμh n B hB,
        hμh n _ (hu _ (hAR m) B hB), hμh m B hB, ← Set.union_assoc, Set.union_eq_self_of_subset_right (hAm hmn)]
      ring
  have hmono : Monotone μ := by
    intro m n hmn
    rw [← hres m n hmn]
    exact Measure.restrict_le_self
  obtain ⟨ν, hν⟩ := MeasureTheory.exists_measure_eq_iSup_of_monotone μ fun s _ m n hmn ↦ hmono hmn s
  have hempty : {F : FellCloseds S | (F : Set S) = ∅} = (FellCloseds.hit Set.univ)ᶜ := by
    ext F
    change (F : Set S) = ∅ ↔ ¬ ((F : Set S) ∩ Set.univ).Nonempty
    rw [Set.inter_univ, Set.not_nonempty_iff_eq_empty]
  refine ⟨ν, ?_, fun B hB ↦ ?_⟩
  · rw [hempty, hν _ (HitSubbasis.open_hit isOpen_univ).measurableSet.compl, ENNReal.iSup_eq_zero]
    intro n
    have hAmeas : MeasurableSet (FellCloseds.hit (A n)) := (HitSubbasis.closed_hit (hk _ (hAR n))).measurableSet
    have hfull : μ n (FellCloseds.hit (A n)) = μ n Set.univ :=
      (measureReal_eq_measureReal_iff (measure_ne_top (μ n) _) (measure_ne_top (μ n) _)).1 ((hin n (A n) (hAR n) subset_rfl).trans (hμu n).symm)
    refine measure_mono_null (Set.compl_subset_compl.2 (HitSubbasis.mono (Set.subset_univ (A n)))) ?_
    rw [measure_compl hAmeas (measure_ne_top (μ n) _), hfull, tsub_self]
  · rw [hν _ (HitSubbasis.closed_hit (hk B hB)).measurableSet]
    obtain ⟨n, hn⟩ := hAc B (hk B hB)
    refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le n (hin' n B hB hn).ge)
    exact (hmono (le_max_left k n) _).trans_eq (hin' _ B hB (hn.trans (hAm (le_max_right k n))))

/-- [kallenberg2021], Theorem 34.21, first equality: for an open Greenian set `D`, there is exactly
one measure `ν` on the nonempty closed subsets of `D` with `C_K^D = ν {F ; F ∩ K ≠ ∅}` for all
compact sets `K ⊆ D` with regular boundary. Uniqueness is among all measures. The total mass of `ν`
can be infinite. -/
theorem existsUnique_measure_greenCapacity_eq_hit {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    ∃! ν : Measure (FellCloseds D), ν {F | (F : Set D) = ∅} = 0 ∧
      ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K)) := by
  have hloc : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨hs, hk, hu⟩ := RegularWindows.isSeparatingClass_tests_and_unionClosed (Q := Q) (D := D) hQ hD
  obtain ⟨hc, hz, hr⟩ := CapacityLimits.isAlternatingOn_cost_and_outerRegular hQ hD hG
  have hfin : ∀ K, greenCapacity Q D K < ∞ := fun K ↦ measure_lt_top (equilibriumMeasure Q D K) Set.univ
  obtain ⟨ν, hν0, hν⟩ := GreenIntensity.exists_measure_hit_eq hs hk hu hc hz hr
  have hνK : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K)) := by
    intro K hK
    have himage : Subtype.val '' (Subtype.val ⁻¹' K : Set D) = K :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact ((Kallenberg.mem_regularCompacts_iff Q).1 hK).2.1)
    have hmem : (Subtype.val ⁻¹' K : Set D) ∈ RegularWindows.tests Q D := by
      change Subtype.val '' (Subtype.val ⁻¹' K : Set D) ∈ regularCompacts Q D
      rwa [himage]
    rw [hν _ hmem, CapacityLimits.cost, himage, ENNReal.ofReal_toReal (hfin K).ne]
  refine ⟨ν, ⟨hν0, hνK⟩, ?_⟩
  rintro ν' ⟨hν'0, hν'K⟩
  refine LocalUniqueness.unique hs hk hu hν'0 hν0 fun B hB ↦ ?_
  have h' := hν'K _ hB
  have h := hνK _ hB
  rw [Set.preimage_image_eq B Subtype.val_injective] at h h'
  exact ⟨h'.symm.trans h, h' ▸ hfin _⟩

end Kallenberg.Internal.RandomSets
