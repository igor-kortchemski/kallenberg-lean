/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.PoissonUnions
public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import Kallenberg.PotentialTheory.LastExit
import Kallenberg.Internal.RandomSets.RegularWindows
import Kallenberg.Internal.RandomSets.VoidMass
import Kallenberg.Internal.RandomSets.HitSubbasis
import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Data.Set.Image
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic

/-! # Auxiliary results: Poisson realization and the logarithmic identity

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma hit_lt_top_of_greenCapacity_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {ν : Measure (FellCloseds D)}
    (hν : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K))) :
    ∀ K : Set D, IsCompact K → ν (FellCloseds.hit K) < ∞ := by
  intro K hK
  obtain ⟨hsep, -, -⟩ := RegularWindows.isSeparatingClass_tests_and_unionClosed (Q := Q) (D := D) hQ hD
  obtain ⟨A, hA, hKA, -⟩ := hsep.exists_between K Set.univ hK isOpen_univ (Set.subset_univ K)
  have hAreg : Subtype.val '' A ∈ regularCompacts Q D := hA
  have hpre : Subtype.val ⁻¹' (Subtype.val '' A) = A := Set.preimage_image_eq A Subtype.val_injective
  have hfin : ν (FellCloseds.hit A) < ∞ := by
    rw [← hpre, ← hν _ hAreg]
    exact measure_lt_top (equilibriumMeasure Q D (Subtype.val '' A)) Set.univ
  exact lt_of_le_of_lt (measure_mono (HitSubbasis.mono hKA)) hfin

/-- [kallenberg2021], before Theorem 34.21: the measure `ν` of the theorem is finite on the sets
`{F ; F ∩ K ≠ ∅}` for every compact subset `K` of `D`, with regular boundary or not, and there is a
Poisson process with intensity `ν`. So the random closed set of the next statement exists. -/
theorem hit_lt_top_and_exists_isPoissonProcess_of_greenCapacity_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {ν : Measure (FellCloseds D)}
    (h0 : ν {F | (F : Set D) = ∅} = 0) (hν : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K))) :
    (∀ K : Set D, IsCompact K → ν (FellCloseds.hit K) < ∞) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure (FellCloseds D)), IsProbabilityMeasure P ∧ IsPoissonProcess η ν P := by
  have hbound : ∀ K : Set D, IsCompact K → ν (FellCloseds.hit K) < ∞ :=
    hit_lt_top_of_greenCapacity_eq hQ hD hν
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let K : CompactExhaustion D := CompactExhaustion.choice D
  have hsigma : SigmaFinite ν := by
    refine Measure.sigmaFinite_of_countable (S := Set.range (fun n : ℕ =>
      FellCloseds.hit (K n) ∪ {F : FellCloseds D | (F : Set D) = ∅})) ?_ ?_ ?_
    · exact Set.countable_range _
    · rintro _ ⟨n, rfl⟩
      exact measure_union_lt_top (hbound (K n) (K.isCompact n)) (by rw [h0]; exact ENNReal.zero_lt_top)
    · rw [Set.sUnion_range]
      ext F
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hF : (F : Set D) = ∅
      · exact ⟨0, Or.inr hF⟩
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hF
        obtain ⟨n, hn⟩ := K.exists_mem x
        exact ⟨n, Or.inl ⟨x, hx, hn⟩⟩
  have : SigmaFinite ν := hsigma
  exact ⟨hbound, Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (S := FellCloseds D) ν⟩

/-- [kallenberg2021], Theorem 34.21, second equality: let `ν` be the measure of the theorem, and
`π_ν` the law of the union of a Poisson process of closed sets with intensity `ν`. Then
`C_K^D = -log π_ν {F ; F ∩ K = ∅}` for all compact sets `K ⊆ D` with regular boundary. The logarithm
has values in `[-∞, ∞]`, with `log 0 = -∞`. -/
theorem greenCapacity_eq_neg_log_map_atomUnion (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {ν : Measure (FellCloseds D)}
    (hν : ∀ K ∈ regularCompacts Q D, greenCapacity Q D K = ν (FellCloseds.hit (Subtype.val ⁻¹' K))) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → Measure (FellCloseds D)} (hη : IsPoissonProcess η ν P) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    ((greenCapacity Q D K : ℝ≥0∞) : EReal) =
      -ENNReal.log (P.map (fun ω ↦ FellCloseds.atomUnion (η ω)) (FellCloseds.hit (Subtype.val ⁻¹' K))ᶜ) := by
  have hbound : ∀ K : Set D, IsCompact K → ν (FellCloseds.hit K) < ∞ :=
    hit_lt_top_of_greenCapacity_eq hQ hD hν
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  have hKD : K ⊆ D := (Kallenberg.mem_regularCompacts_iff Q).mp hK |>.2.1
  have hKcomp : IsCompact K := (Kallenberg.mem_regularCompacts_iff Q).mp hK |>.1
  have hKDcomp : IsCompact (Subtype.val ⁻¹' K : Set D) := by
    rw [Subtype.isCompact_iff]
    have himg : (Subtype.val '' (Subtype.val ⁻¹' K : Set D) : Set (EuclideanSpace ℝ (Fin d))) = K :=
      Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
    rw [himg]
    exact hKcomp
  have hvoid := map_atomUnion_compl_hit_eq (hη := hη) (hν := hbound) (K := Subtype.val ⁻¹' K) hKDcomp
  have hmap : P.map (fun ω ↦ FellCloseds.atomUnion (η ω)) (FellCloseds.hit (Subtype.val ⁻¹' K))ᶜ =
      ENNReal.ofReal (Real.exp (-(ν (FellCloseds.hit (Subtype.val ⁻¹' K))).toReal)) :=
    hvoid.1.trans hvoid.2
  rw [hmap, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hν K hK]
  have hfin : ν (FellCloseds.hit (Subtype.val ⁻¹' K)) ≠ ∞ :=
    ne_of_lt (hbound (Subtype.val ⁻¹' K) hKDcomp)
  rw [← EReal.coe_ennreal_toReal hfin]
  simp

end Kallenberg.Internal.RandomSets
