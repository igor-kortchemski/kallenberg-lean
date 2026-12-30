/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmDeletion
public import Kallenberg.Internal.PalmMeasures.MeasurablePointDeletions

/-! # σ-finiteness of the compound Campbell measure

For a bounded set `K`, the pairs `(removed points, remaining points)` such that `n` points of `K`,
and no other point, are removed, and `m` points remain in `K`, form a deletion cell. The compound
Campbell measure of such a cell is `binom(m + n, n) P(ξ K = m + n)`, and countably many cells carry
this measure. The file proves statements of `Kallenberg.PalmMeasures.CompoundCampbell`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The pairs whose removed points lie in `K`, with prescribed removed and remaining masses in `K`.
-/
private def deletionCell (K : Set S) (n m : ℕ) :
    Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  {z | (z.1 : Measure S) Kᶜ = 0 ∧ (z.1 : Measure S) K = n ∧ (z.2 : Measure S) K = m}

/-- Deletion cells are measurable. -/
private theorem measurableSet_deletionCell {K : Set S} (hK : MeasurableSet K) (n m : ℕ) :
    MeasurableSet (deletionCell K n m) := by
  have hfst : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
      (z.1 : Measure S) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst
  have hsnd : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
      (z.2 : Measure S) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_snd
  exact (((Measure.measurable_coe hK.compl).comp hfst) (measurableSet_singleton 0)).inter
    ((((Measure.measurable_coe hK).comp hfst) (measurableSet_singleton (n : ℝ≥0∞))).inter
      (((Measure.measurable_coe hK).comp hsnd) (measurableSet_singleton (m : ℝ≥0∞))))

/-- The deletion labelled by a finite set of indices. -/
private noncomputable def atomDeletion {ι : Type*} (σ : ι → S) (J : Finset ι) :
    BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S :=
  ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion,
    (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion)

omit [LocalizedSpace S] in
/-- The two coordinates of a labelled deletion, their sum, and the fact that the remaining points
form a point measure. -/
private theorem atomDeletion_spec {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) (J : Finset ι) :
    ((atomDeletion σ J).1 : Measure S) = ∑ i ∈ J, Measure.dirac (σ i) ∧
      ((atomDeletion σ J).2 : Measure S) = (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)) ∧
      ((atomDeletion σ J).1 : Measure S) + ((atomDeletion σ J).2 : Measure S) =
        (Measure.sum fun i ↦ Measure.dirac (σ i)) ∧
      ((atomDeletion σ J).2 : Measure S).IsPointMeasure := by
  have hfst : ((atomDeletion σ J).1 : Measure S) = _ := coe_boundedlyFiniteVersion_finsetSum_dirac σ J
  have hsnd : ((atomDeletion σ J).2 : Measure S) = _ := coe_boundedlyFiniteVersion_sum_dirac_notMem hσ J
  rw [hfst, hsnd]
  exact ⟨rfl, rfl, finsetSum_dirac_add_sum_dirac σ J, Internal.PointProcesses.isPointMeasure_sum_dirac _ (isBoundedlyFinite_sum_dirac_notMem hσ J)⟩

omit [Bornology S] [LocalizedSpace S] in
open Classical in
/-- The mass in `K` of a finite sum of Dirac masses is the cardinality of the selected indices. -/
private theorem finsetSum_dirac_apply {ι : Type*} (σ : ι → S) (J : Finset ι)
    {K : Set S} (hK : MeasurableSet K) :
    (∑ i ∈ J, Measure.dirac (σ i)) K = ((J.filter fun i ↦ σ i ∈ K).card : ℝ≥0∞) := by
  classical
  simp_rw [Measure.finsetSum_apply, Measure.dirac_apply' _ hK]
  simp [Set.indicator, Finset.sum_boole]

omit [Bornology S] [LocalizedSpace S] in
/-- The total mass in `K` is the cardinality of the finite label set in `K`. -/
private theorem sum_dirac_apply_eq_card_toFinset {ι : Type*} [Countable ι] (σ : ι → S)
    {K : Set S} (hK : MeasurableSet K) (hfin : {i | σ i ∈ K}.Finite) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (hfin.toFinset.card : ℝ≥0∞) := by
  rw [Internal.PointProcesses.sum_dirac_apply_eq_encard σ hK]
  exact congrArg ENat.toENNReal hfin.encard_eq_coe_toFinset_card

omit [LocalizedSpace S] in
/-- Membership of a labelled deletion in a cell, in terms of its selected labels. -/
private theorem atomDeletion_mem_deletionCell_iff {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    {K : Set S} (hK : MeasurableSet K) (J : Finset ι) (n m : ℕ) :
    atomDeletion σ J ∈ deletionCell K n m ↔
      (∀ i ∈ J, σ i ∈ K) ∧ J.card = n ∧
        (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (m + n : ℕ) := by
  classical
  obtain ⟨hfst, hsnd, hadd, -⟩ := atomDeletion_spec σ hσ J
  have hsum := congrArg (fun μ : Measure S ↦ μ K) hadd
  simp only [Measure.add_apply] at hsum
  rw [hfst, hsnd] at hsum
  change ((atomDeletion σ J).1 : Measure S) Kᶜ = 0 ∧
    ((atomDeletion σ J).1 : Measure S) K = n ∧ ((atomDeletion σ J).2 : Measure S) K = m ↔ _
  rw [hfst, hsnd]
  constructor
  · rintro ⟨hzero, hn, hm⟩
    have hsub : ∀ i ∈ J, σ i ∈ K := fun i hi ↦
      Set.notMem_compl_iff.1 ((finsetSum_dirac_eq_zero_iff σ J hK.compl).1 hzero i hi)
    have hnMass := hn
    rw [finsetSum_dirac_apply σ J hK, Finset.filter_true_of_mem hsub] at hnMass
    have hn' : J.card = n := by exact_mod_cast hnMass
    refine ⟨hsub, hn', ?_⟩
    rw [hn, hm] at hsum
    calc
      (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (n : ℝ≥0∞) + (m : ℝ≥0∞) := hsum.symm
      _ = (m + n : ℕ) := by simp only [Nat.cast_add, add_comm]
  · rintro ⟨hsub, hn, htotal⟩
    have hzero := (finsetSum_dirac_eq_zero_iff σ J hK.compl).2 fun i hi ↦ Set.notMem_compl_iff.2 (hsub i hi)
    have hnMass : (∑ i ∈ J, Measure.dirac (σ i)) K = (n : ℝ≥0∞) := by
      rw [finsetSum_dirac_apply σ J hK, Finset.filter_true_of_mem hsub, hn]
    refine ⟨hzero, hnMass, ?_⟩
    apply (WithTop.add_left_inj (ENNReal.natCast_ne_top n)).1
    calc
      (n : ℝ≥0∞) + (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)) K =
          (Measure.sum fun i ↦ Measure.dirac (σ i)) K := by rw [← hnMass]; exact hsum
      _ = (m + n : ℕ) := htotal
      _ = (n : ℝ≥0∞) + (m : ℝ≥0∞) := by simp only [Nat.cast_add, add_comm]

/-- On a deletion cell, the atomic deletion measure counts the `n`-subsets of the labels in `K`. -/
private theorem deletionsOfAtoms_apply_deletionCell {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    {K : Set S} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (n m : ℕ) :
    Measure.deletionsOfAtoms σ (deletionCell K n m) =
      if (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (m + n : ℕ) then
        (Nat.choose (m + n) n : ℝ≥0∞) else 0 := by
  classical
  let hfin := finite_setOf_mem_of_isBoundedlyFinite hσ hK hKb
  let I := hfin.toFinset
  have hcard : (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (I.card : ℝ≥0∞) :=
    sum_dirac_apply_eq_card_toFinset σ hK hfin
  rw [Measure.deletionsOfAtoms, Measure.sum_apply _ (measurableSet_deletionCell hK n m)]
  simp_rw [Measure.dirac_apply' _ (measurableSet_deletionCell hK n m)]
  change (∑' J : Finset ι, (deletionCell K n m).indicator 1 (atomDeletion σ J)) = _
  by_cases htotal : (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (m + n : ℕ)
  · rw [ite_eq_left htotal]
    have hcardnat : I.card = m + n := by
      have hc : (I.card : ℝ≥0∞) = (m + n : ℕ) := hcard.symm.trans htotal
      exact_mod_cast hc
    have hterm (J : Finset ι) : (deletionCell K n m).indicator 1 (atomDeletion σ J) =
        if J ∈ I.powersetCard n then (1 : ℝ≥0∞) else (0 : ℝ≥0∞) := by
      by_cases hJ : J ∈ I.powersetCard n
      · have hmem : atomDeletion σ J ∈ deletionCell K n m := by
          obtain ⟨hsub, hn⟩ := Finset.mem_powersetCard.1 hJ
          apply (atomDeletion_mem_deletionCell_iff σ hσ hK J n m).2
          refine ⟨?_, hn, htotal⟩
          intro i hi
          have hiI : i ∈ I := hsub hi
          simpa [I] using hiI
        simp [Set.indicator, hmem, hJ]
      · have hnot : atomDeletion σ J ∉ deletionCell K n m := by
          intro hz
          obtain ⟨hsub, hn, -⟩ := (atomDeletion_mem_deletionCell_iff σ hσ hK J n m).1 hz
          apply hJ
          apply Finset.mem_powersetCard.2
          refine ⟨?_, hn⟩
          intro i hi
          have hiI : i ∈ I := by simpa [I] using hsub i hi
          exact hiI
        simp [Set.indicator, hnot, hJ]
    refine (tsum_congr hterm).trans ?_
    rw [tsum_eq_sum (s := I.powersetCard n) (fun J hJ ↦ by simp [hJ])]
    calc
      (∑ J ∈ I.powersetCard n, if J ∈ I.powersetCard n then (1 : ℝ≥0∞) else 0) =
          ∑ J ∈ I.powersetCard n, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro J hJ
        rw [ite_eq_left hJ]
      _ = (Nat.choose (m + n) n : ℝ≥0∞) := by
        simp [Finset.card_powersetCard, hcardnat]
  · rw [ite_eq_right htotal, ENNReal.tsum_eq_zero]
    intro J
    apply Set.indicator_of_notMem
    intro hz
    exact htotal ((atomDeletion_mem_deletionCell_iff σ hσ hK J n m).1 hz).2.2

/-- The deletion-cell formula for `Measure.finiteDeletions` of an enumerated point measure. -/
private theorem finiteDeletions_sum_dirac_apply_deletionCell [StandardBorelSpace S]
    {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    {K : Set S} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (n m : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).finiteDeletions (deletionCell K n m) =
      if (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (m + n : ℕ) then
        (Nat.choose (m + n) n : ℝ≥0∞) else 0 := by
  rw [finiteDeletions_sum_dirac σ hσ]
  exact deletionsOfAtoms_apply_deletionCell σ hσ hK hKb n m

/-- The compound Campbell mass of a bounded deletion cell is the binomial count times the
probability of the corresponding total-mass event. -/
theorem compoundCampbellMeasure_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure S} [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    {K : Set S} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (n m : ℕ) :
    compoundCampbellMeasure ξ P {z | (z.1 : Measure S) Kᶜ = 0 ∧
      (z.1 : Measure S) K = n ∧ (z.2 : Measure S) K = m} =
        (Nat.choose (m + n) n : ℝ≥0∞) * P {ω | ξ ω K = (m + n : ℕ)} := by
  classical
  have hcell : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.1 : Measure S) Kᶜ = 0 ∧ (z.1 : Measure S) K = n ∧ (z.2 : Measure S) K = m} :=
    measurableSet_deletionCell hK n m
  have hE : MeasurableSet {ω | ξ ω K = (m + n : ℕ)} :=
    ((Measure.measurable_coe hK).comp hξ.measurable) (measurableSet_singleton _)
  rw [compoundCampbellMeasure, Measure.bind_apply hcell (aemeasurable_finiteDeletions hξ)]
  change (∫⁻ ω, (ξ ω).finiteDeletions (deletionCell K n m) ∂P) = _
  calc
    (∫⁻ ω, (ξ ω).finiteDeletions (deletionCell K n m) ∂P) =
        ∫⁻ ω, {ω | ξ ω K = (m + n : ℕ)}.indicator
          (fun _ ↦ (Nat.choose (m + n) n : ℝ≥0∞)) ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hbf hpt
      obtain ⟨ι, _, σ, hσ⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
      rw [← hσ] at hbf
      simp only [← hσ]
      rw [finiteDeletions_sum_dirac_apply_deletionCell σ hbf hK hKb n m]
      by_cases h : (Measure.sum fun i ↦ Measure.dirac (σ i)) K = (m + n : ℕ)
      · rw [ite_eq_left h]
        symm
        apply Set.indicator_of_mem
        change ξ ω K = (m + n : ℕ)
        rwa [← hσ]
      · rw [ite_eq_right h]
        symm
        apply Set.indicator_of_notMem
        change ¬ ξ ω K = (m + n : ℕ)
        rwa [← hσ]
    _ = (Nat.choose (m + n) n : ℝ≥0∞) * P {ω | ξ ω K = (m + n : ℕ)} :=
      lintegral_indicator_const hE _

/-- The countable family of deletion cells based on the chosen bounded exhaustion. -/
private def deletionCellFamily : Set (Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S)) :=
  Set.range fun i : ℕ × ℕ × ℕ ↦ deletionCell (LocalizedSpace.seq S i.1) i.2.1 i.2.2

/-- The union of all deletion cells based on the chosen bounded exhaustion. -/
private def deletionCover : Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  ⋃₀ deletionCellFamily (S := S)

/-- The countable deletion-cell family is measurable, and so is its union. -/
private theorem measurableSet_deletionCover : MeasurableSet (deletionCover (S := S)) := by
  apply MeasurableSet.sUnion (Set.countable_range _)
  rintro B ⟨⟨k, n, m⟩, rfl⟩
  exact measurableSet_deletionCell (LocalizedSpace.measurableSet_seq k) n m

/-- Every labelled deletion belongs to some cell of the countable exhaustion family. -/
private theorem atomDeletion_mem_deletionCover {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) (J : Finset ι) :
    atomDeletion σ J ∈ deletionCover (S := S) := by
  classical
  let T : Set S := σ '' (J : Set ι)
  have hTf : T.Finite := J.finite_toSet.image σ
  obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hTf.isBounded
  have hsub : ∀ i ∈ J, σ i ∈ LocalizedSpace.seq S k := by
    intro i hi
    exact hk ⟨i, hi, rfl⟩
  obtain ⟨hfst, hsnd, -, hpt⟩ := atomDeletion_spec σ hσ J
  obtain ⟨m, hm⟩ := hpt (LocalizedSpace.seq S k) (LocalizedSpace.measurableSet_seq k)
    (LocalizedSpace.isBounded_seq k)
  have hzero : ((atomDeletion σ J).1 : Measure S) (LocalizedSpace.seq S k)ᶜ = 0 := by
    rw [hfst]
    exact (finsetSum_dirac_eq_zero_iff σ J (LocalizedSpace.measurableSet_seq k).compl).2 fun i hi ↦ Set.notMem_compl_iff.2 (hsub i hi)
  have hn : ((atomDeletion σ J).1 : Measure S) (LocalizedSpace.seq S k) = (J.card : ℝ≥0∞) := by
    rw [hfst, finsetSum_dirac_apply σ J (LocalizedSpace.measurableSet_seq k),
      Finset.filter_true_of_mem hsub]
  apply Set.mem_sUnion.2
  refine ⟨deletionCell (LocalizedSpace.seq S k) J.card m, ⟨(k, J.card, m), rfl⟩, ?_⟩
  exact ⟨hzero, hn, hm⟩

/-- The complement of the deletion-cell cover is null for every atomic deletion measure. -/
private theorem deletionsOfAtoms_compl_deletionCover {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) :
    Measure.deletionsOfAtoms σ (deletionCover (S := S))ᶜ = 0 := by
  rw [Measure.deletionsOfAtoms, Measure.sum_apply _ measurableSet_deletionCover.compl,
    ENNReal.tsum_eq_zero]
  intro J
  rw [Measure.dirac_apply' _ measurableSet_deletionCover.compl]
  apply Set.indicator_of_notMem
  exact Set.notMem_compl_iff.2 (atomDeletion_mem_deletionCover σ hσ J)

/-- The complement of the deletion-cell cover is null for the deletions of an enumerated point
measure. -/
private theorem finiteDeletions_sum_dirac_compl_deletionCover [StandardBorelSpace S]
    {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).finiteDeletions (deletionCover (S := S))ᶜ = 0 := by
  rw [finiteDeletions_sum_dirac σ hσ]
  exact deletionsOfAtoms_compl_deletionCover σ hσ

/-- The complement of the deletion-cell cover is null for the compound Campbell measure. -/
private theorem compoundCampbellMeasure_compl_deletionCover {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure S} [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    compoundCampbellMeasure ξ P (deletionCover (S := S))ᶜ = 0 := by
  rw [compoundCampbellMeasure,
    Measure.bind_apply measurableSet_deletionCover.compl (aemeasurable_finiteDeletions hξ)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hbf hpt
  obtain ⟨ι, _, σ, hσ⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  rw [← hσ] at hbf ⊢
  exact finiteDeletions_sum_dirac_compl_deletionCover σ hbf

/-- Check of `compoundCampbellMeasure`: it is σ-finite when `P` is a finite measure. -/
theorem sigmaFinite_compoundCampbellMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure S} [StandardBorelSpace S] [IsFiniteMeasure P] (hξ : IsPointProcess ξ P) :
    SigmaFinite (compoundCampbellMeasure ξ P) := by
  refine Measure.sigmaFinite_of_countable
    (S := insert (deletionCover (S := S))ᶜ (deletionCellFamily (S := S)))
    ((Set.countable_range _).insert _) ?_ ?_
  · intro B hB
    rcases hB with rfl | hB
    · simp [compoundCampbellMeasure_compl_deletionCover hξ]
    · obtain ⟨⟨k, n, m⟩, rfl⟩ := hB
      change compoundCampbellMeasure ξ P {z | (z.1 : Measure S) (LocalizedSpace.seq S k)ᶜ = 0 ∧
        (z.1 : Measure S) (LocalizedSpace.seq S k) = n ∧
          (z.2 : Measure S) (LocalizedSpace.seq S k) = m} < ∞
      rw [compoundCampbellMeasure_apply hξ (LocalizedSpace.measurableSet_seq k)
        (LocalizedSpace.isBounded_seq k) n m]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)
  · rw [Set.sUnion_insert]
    exact Set.compl_union_self _

end Kallenberg.Internal.PalmMeasures
