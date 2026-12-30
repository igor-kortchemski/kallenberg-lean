/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.VagueConvergence.LaplaceFunctional
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results

The measurable notion of a dissecting ring is too weak; non-random total variation.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval MeasureTheory

namespace Kallenberg.Internal.VagueConvergence

section ConstTotalVariation

variable {ι : Type*} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι}

/-- For non-random measures, convergence in measure of the local total variation is convergence in
the distance `etvDist` on each bounded measurable set. -/
theorem tendstoInMeasureLocalTotalVariation_const_iff {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : ι → Measure S} {ν : Measure S} :
    TendstoInMeasureLocalTotalVariation (fun i (_ : Ω') ↦ μ i) l (fun _ ↦ ν) P' ↔
      Measure.TendstoLocallyInTotalVariation μ l ν := by
  constructor
  · intro h B hB hb
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have h' := h B hB hb η hη
    rw [ENNReal.tendsto_nhds_zero] at h'
    filter_upwards [h' (1 / 2) (by norm_num : (0 : ℝ≥0∞) < 1 / 2)] with i hi
    have hnot : ¬ η ≤ etvDist ((μ i).restrict B) (ν.restrict B) := by
      intro hle
      have hsetuniv : {ω : Ω' | η ≤ etvDist ((μ i).restrict B) (ν.restrict B)} = Set.univ := by
        ext ω
        simp [hle]
      rw [hsetuniv, measure_univ] at hi
      norm_num at hi
    exact le_of_lt (lt_of_not_ge hnot)
  · intro h B hB hb ε hε
    apply ENNReal.tendsto_nhds_zero.mpr
    intro δ hδ
    have hμ := h B hB hb
    rw [ENNReal.tendsto_nhds_zero] at hμ
    by_cases htop : ε = ∞
    · subst htop
      filter_upwards [hμ 1 (by norm_num : (0 : ℝ≥0∞) < 1)] with i hi
      have hnot : ¬ (∞ : ℝ≥0∞) ≤ etvDist ((μ i).restrict B) (ν.restrict B) := by
        intro hle
        exact absurd (hle.trans hi) (by norm_num)
      have hset : {ω : Ω' | (∞ : ℝ≥0∞) ≤ etvDist ((μ i).restrict B) (ν.restrict B)} = ∅ := by
        ext ω
        simp [hnot]
      rw [hset, measure_empty]
      simp
    · have hhalfpos : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      have hhalf_lt : ε / 2 < ε := ENNReal.half_lt_self hε.ne' htop
      filter_upwards [hμ (ε / 2) hhalfpos] with i hi
      have hnot : ¬ ε ≤ etvDist ((μ i).restrict B) (ν.restrict B) := by
        intro hle
        exact (not_le_of_gt hhalf_lt) (hle.trans hi)
      have hset : {ω : Ω' | ε ≤ etvDist ((μ i).restrict B) (ν.restrict B)} = ∅ := by
        ext ω
        simp [hnot]
      rw [hset, measure_empty]
      simp

end ConstTotalVariation

section RingExample

/-- The topological and eventual-membership conditions defining the example ring of bounded Borel
subsets of `ℝ`. -/
private def ringGood (U : Set ℝ) : Prop :=
  (1 : ℝ) ∉ frontier U ∧
    ((1 : ℝ) ∈ U → ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ∈ U) ∧
    ((1 : ℝ) ∉ U → ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ∉ U)

/-- The example ring of bounded Borel sets `U` on the line with `1 ∉ frontier U` and eventual
membership of `1/(n+1)` matching membership of `1`. -/
private def dissectingRingExample : Set (Set ℝ) :=
  {U | MeasurableSet U ∧ Bornology.IsBounded U ∧ ringGood U}

/-- For a set `U`, `1 ∉ frontier U` means that `1` is in the interior of `U` or of its complement.
-/
private lemma mem_interior_or_compl_of_notMem_frontier {U : Set ℝ} (h : (1 : ℝ) ∉ frontier U) :
    (1 : ℝ) ∈ interior U ∨ (1 : ℝ) ∈ interior Uᶜ := by
  have h' : (1 : ℝ) ∈ (frontier U)ᶜ := by simpa using h
  rwa [compl_frontier_eq_union_interior] at h'

/-- A point in the interior of `U` is not in the frontier of `U`. -/
private lemma notMem_frontier_of_mem_interior {U : Set ℝ} (h : (1 : ℝ) ∈ interior U) :
    (1 : ℝ) ∉ frontier U := by
  have h' : (1 : ℝ) ∈ (frontier U)ᶜ := by
    rw [compl_frontier_eq_union_interior]
    exact Or.inl h
  simpa using h'

/-- A point in the interior of the complement of `U` is not in the frontier of `U`. -/
private lemma notMem_frontier_of_mem_interior_compl {U : Set ℝ} (h : (1 : ℝ) ∈ interior Uᶜ) :
    (1 : ℝ) ∉ frontier U := by
  have h' : (1 : ℝ) ∈ (frontier U)ᶜ := by
    rw [compl_frontier_eq_union_interior]
    exact Or.inr h
  simpa using h'

/-- The empty set satisfies the topological and eventual-membership conditions. -/
private lemma ringGood_empty : ringGood ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [frontier_empty]
  · intro h
    simp at h
  · intro _
    exact Filter.Eventually.of_forall fun _ => by simp

/-- The topological and eventual-membership conditions are stable under finite unions. -/
private lemma ringGood_union {U V : Set ℝ} (hU : ringGood U) (hV : ringGood V) :
    ringGood (U ∪ V) := by
  rcases hU with ⟨hUf, hUin, hUout⟩
  rcases hV with ⟨hVf, hVin, hVout⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases mem_interior_or_compl_of_notMem_frontier hUf with hUi | hUic
    · exact notMem_frontier_of_mem_interior (interior_mono Set.subset_union_left hUi)
    · rcases mem_interior_or_compl_of_notMem_frontier hVf with hVi | hVic
      · exact notMem_frontier_of_mem_interior (interior_mono Set.subset_union_right hVi)
      · refine notMem_frontier_of_mem_interior_compl (mem_interior.mpr ?_)
        refine ⟨interior Uᶜ ∩ interior Vᶜ, ?_, isOpen_interior.inter isOpen_interior, ⟨hUic, hVic⟩⟩
        rw [Set.compl_union]
        exact Set.inter_subset_inter interior_subset interior_subset
  · intro h1
    rcases h1 with h1 | h1
    · filter_upwards [hUin h1] with n hn
      exact Or.inl hn
    · filter_upwards [hVin h1] with n hn
      exact Or.inr hn
  · intro h1
    have h1U : (1 : ℝ) ∉ U := fun h => h1 (Set.mem_union_left V h)
    have h1V : (1 : ℝ) ∉ V := fun h => h1 (Set.mem_union_right U h)
    filter_upwards [hUout h1U, hVout h1V] with n hnU hnV
    simp only [Set.mem_union, not_or]
    exact ⟨hnU, hnV⟩

/-- The topological and eventual-membership conditions are stable under set differences. -/
private lemma ringGood_sdiff {U V : Set ℝ} (hU : ringGood U) (hV : ringGood V) :
    ringGood (U \ V) := by
  rcases hU with ⟨hUf, hUin, hUout⟩
  rcases hV with ⟨hVf, hVin, hVout⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases mem_interior_or_compl_of_notMem_frontier hVf with hVi | hVic
    · refine notMem_frontier_of_mem_interior_compl (interior_mono ?_ hVi)
      intro x hxV hxUV
      exact hxUV.2 hxV
    · rcases mem_interior_or_compl_of_notMem_frontier hUf with hUi | hUic
      · refine notMem_frontier_of_mem_interior (mem_interior.mpr ?_)
        refine ⟨interior U ∩ interior Vᶜ, ?_, isOpen_interior.inter isOpen_interior, ⟨hUi, hVic⟩⟩
        intro x hx
        exact ⟨interior_subset hx.1, by simpa using interior_subset hx.2⟩
      · refine notMem_frontier_of_mem_interior_compl (interior_mono ?_ hUic)
        intro x hxU hxUV
        exact hxU hxUV.1
  · intro h1
    have h1U : (1 : ℝ) ∈ U := h1.1
    have h1V : (1 : ℝ) ∉ V := h1.2
    filter_upwards [hUin h1U, hVout h1V] with n hnU hnV
    exact ⟨hnU, hnV⟩
  · intro h1
    by_cases h1U : (1 : ℝ) ∈ U
    · have h1V : (1 : ℝ) ∈ V := by
        by_contra h1V
        exact h1 ⟨h1U, h1V⟩
      filter_upwards [hVin h1V] with n hnV
      intro hmem
      exact hmem.2 hnV
    · filter_upwards [hUout h1U] with n hnU
      intro hmem
      exact hnU hmem.1

/-- The empty set belongs to the example ring. -/
private lemma empty_mem_dissectingRingExample : (∅ : Set ℝ) ∈ dissectingRingExample :=
  ⟨MeasurableSet.empty, Bornology.isBounded_empty, ringGood_empty⟩

/-- The example ring is closed under finite unions. -/
private lemma union_mem_dissectingRingExample {U V : Set ℝ} (hU : U ∈ dissectingRingExample)
    (hV : V ∈ dissectingRingExample) : U ∪ V ∈ dissectingRingExample :=
  ⟨hU.1.union hV.1, hU.2.1.union hV.2.1, ringGood_union hU.2.2 hV.2.2⟩

/-- The example ring is closed under set differences. -/
private lemma sdiff_mem_dissectingRingExample {U V : Set ℝ} (hU : U ∈ dissectingRingExample)
    (hV : V ∈ dissectingRingExample) : U \ V ∈ dissectingRingExample :=
  ⟨hU.1.diff hV.1, hU.2.1.subset Set.sdiff_subset, ringGood_sdiff hU.2.2 hV.2.2⟩

end RingExample

section RingExampleMembers

/-- The numbers `1/(n+1)` lie in `[0, 1]`. -/
private lemma one_div_nat_add_one_mem_Icc (n : ℕ) :
    1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith

/-- The numbers `1/(n+1)` are eventually nonzero. -/
private lemma eventually_one_div_nat_add_one_ne_zero :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≠ 0 := by
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ne_of_gt hpos

/-- For every positive real `a`, some `1/(n+2)` is smaller than `a`. -/
private lemma exists_nat_one_div_add_two_lt {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 2) < a := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  exact ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn⟩

/-- The singleton `{0}` belongs to the example ring. -/
private lemma zero_mem_dissectingRingExample : ({0} : Set ℝ) ∈ dissectingRingExample := by
  refine ⟨measurableSet_singleton 0, Bornology.isBounded_singleton, ?_, ?_, ?_⟩
  · refine notMem_frontier_of_mem_interior_compl (mem_interior.mpr ?_)
    refine ⟨Set.Ioo (1 / 2 : ℝ) (3 / 2), ?_, isOpen_Ioo, by norm_num⟩
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hx.1]
  · intro h1
    simp at h1
  · intro _
    simpa [Set.mem_singleton_iff] using eventually_one_div_nat_add_one_ne_zero

/-- A closed interval `[-r, r]` with `r > 2` belongs to the example ring. -/
private lemma boundedIcc_mem_dissectingRingExample {r : ℝ} (hr : 2 < r) :
    (Set.Icc (-r) r) ∈ dissectingRingExample := by
  refine ⟨measurableSet_Icc, Metric.isBounded_Icc (-r) r, ?_, ?_, ?_⟩
  · refine notMem_frontier_of_mem_interior (mem_interior.mpr ?_)
    refine ⟨Set.Ioo (-r) r, Set.Ioo_subset_Icc_self, isOpen_Ioo, ?_⟩
    exact ⟨by linarith, by linarith⟩
  · intro _
    apply Filter.Eventually.of_forall
    intro n
    have hn := one_div_nat_add_one_mem_Icc n
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  · intro hnot
    exfalso
    exact hnot ⟨by linarith, by linarith⟩

/-- The two-interval envelope used to recover `{0, 1}` in the generated `σ`-field. -/
private def twoPointEnvelope (n : ℕ) : Set ℝ :=
  Set.Icc (1 - 1 / ((n : ℝ) + 2)) (1 + 1 / ((n : ℝ) + 2)) ∪
    Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 2))

/-- The two-interval envelope belongs to the example ring. -/
private lemma twoPointEnvelope_mem_dissectingRingExample (n : ℕ) :
    twoPointEnvelope n ∈ dissectingRingExample := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  refine ⟨measurableSet_Icc.union measurableSet_Icc,
    (Metric.isBounded_Icc _ _).union (Metric.isBounded_Icc _ _), ?_, ?_, ?_⟩
  · refine notMem_frontier_of_mem_interior (mem_interior.mpr ?_)
    refine ⟨Set.Ioo (1 - 1 / ((n : ℝ) + 2)) (1 + 1 / ((n : ℝ) + 2)),
      Set.Ioo_subset_Icc_self.trans Set.subset_union_left, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  · intro _
    filter_upwards [eventually_ge_atTop (n + 1)] with j hj
    have hj' : (n : ℝ) + 2 ≤ (j : ℝ) + 1 := by
      have : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hj'
    exact Or.inr ⟨by positivity, hle⟩
  · intro hnot
    exfalso
    exact hnot (Or.inl ⟨by linarith [hpos], by linarith [hpos]⟩)

/-- The intersection of the two-interval envelopes is `{0, 1}`. -/
private lemma iInter_twoPointEnvelope :
    (⋂ n : ℕ, twoPointEnvelope n) = ({0, 1} : Set ℝ) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rw [Set.mem_iInter] at hx
    have hx0le : 0 ≤ x := by
      rcases hx 0 with h | h
      · linarith [h.1]
      · linarith [h.1]
    by_contra h01
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h01
    obtain ⟨hx0, hx1⟩ := h01
    rcases lt_trichotomy x 1 with hxlt | hxeq | hxgt
    · have hxpos : 0 < x := lt_of_le_of_ne hx0le (Ne.symm hx0)
      have hpos : 0 < min x (1 - x) := lt_min hxpos (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_one_div_add_two_lt hpos
      have hltx : 1 / ((n : ℝ) + 2) < x := hn.trans_le (min_le_left _ _)
      have hlt1 : 1 / ((n : ℝ) + 2) < 1 - x := hn.trans_le (min_le_right _ _)
      rcases hx n with h | h
      · linarith [h.1]
      · linarith [h.2]
    · exact hx1 hxeq
    · have hpos : 0 < x - 1 := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_add_two_lt hpos
      rcases hx n with h | h
      · linarith [h.2]
      · linarith [h.2, hn]
  · intro hx
    rw [Set.mem_iInter]
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rcases hx with rfl | rfl
    · exact Or.inr ⟨le_rfl, by positivity⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

end RingExampleMembers

section RingExampleGeneration

open scoped MeasureTheory

/-- A bounded measurable set at positive distance from both `0` and `1` belongs to the example ring.
-/
private lemma mem_dissectingRingExample_of_posDist {E : Set ℝ}
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E)
    (h0 : ∃ δ > 0, ∀ x ∈ E, δ ≤ |x|)
    (h1 : ∃ δ > 0, ∀ x ∈ E, δ ≤ |x - 1|) :
    E ∈ dissectingRingExample := by
  rcases h0 with ⟨δ0, hδ0pos, hδ0⟩
  rcases h1 with ⟨δ1, hδ1pos, hδ1⟩
  refine ⟨hE, hb, ?_, ?_, ?_⟩
  · have hclosed : IsClosed {x : ℝ | δ1 ≤ |x - 1|} :=
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hsub : E ⊆ {x : ℝ | δ1 ≤ |x - 1|} := fun x hx => hδ1 x hx
    have hclosure : closure E ⊆ {x : ℝ | δ1 ≤ |x - 1|} := closure_minimal hsub hclosed
    have h1not : (1 : ℝ) ∉ closure E := by
      intro hmem
      have hmem' := hclosure hmem
      simp at hmem'
      linarith
    exact fun hf => h1not (frontier_subset_closure hf)
  · intro h1E
    exfalso
    have hmem := hδ1 1 h1E
    simp at hmem
    linarith
  · intro _
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0pos
    filter_upwards [eventually_ge_atTop N] with n hn
    intro hmem
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact one_div_le_one_div_of_le (by positivity) hcast
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hdist := hδ0 _ hmem
    rw [abs_of_pos hpos] at hdist
    linarith

/-- The part of a set in the gaps away from `0` and `1`, and inside `[-n-1, n+1]`. -/
private def gapPiece (E : Set ℝ) (n : ℕ) : Set ℝ :=
  E ∩ {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x|} ∩ {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x - 1|} ∩
    {x : ℝ | |x| ≤ (n : ℝ) + 1}

/-- Every gap piece of a measurable set belongs to the example ring. -/
private lemma gapPiece_mem_dissectingRingExample {E : Set ℝ} (hE : MeasurableSet E) (n : ℕ) :
    gapPiece E n ∈ dissectingRingExample := by
  have hm1 : MeasurableSet {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hm2 : MeasurableSet {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x - 1|} :=
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hm3 : MeasurableSet {x : ℝ | |x| ≤ (n : ℝ) + 1} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hmeas : MeasurableSet (gapPiece E n) := ((hE.inter hm1).inter hm2).inter hm3
  have hbdd : Bornology.IsBounded (gapPiece E n) := by
    refine (Metric.isBounded_Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).subset ?_
    intro x hx
    simp only [gapPiece, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
    exact abs_le.mp hx.2
  refine mem_dissectingRingExample_of_posDist hmeas hbdd ?_ ?_
  · refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro x hx
    simp only [gapPiece, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
    exact hx.1.1.2
  · refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro x hx
    simp only [gapPiece, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
    exact hx.1.2

/-- For `x` different from `0` and `1`, some `n` puts `x` in the `n`-th gap piece. -/
private lemma exists_nat_one_div_lt_and_ge_abs {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < |x| ∧ 1 / ((n : ℝ) + 1) < |x - 1| ∧
      |x| ≤ (n : ℝ) + 1 := by
  have ha : 0 < min |x| |x - 1| :=
    lt_min (abs_pos.mpr hx0) (abs_pos.mpr (sub_ne_zero.mpr hx1))
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / min |x| |x - 1|) |x|)
  have hN1 : 1 / min |x| |x - 1| < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hN2 : |x| < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hNpos : (0 : ℝ) < N := by linarith [abs_nonneg x]
  have h1N : 1 / (N : ℝ) < min |x| |x - 1| := by
    rw [div_lt_iff₀ hNpos]
    have h := (div_lt_iff₀ ha).mp hN1
    simpa [mul_comm] using h
  have hNlt : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) :=
    one_div_lt_one_div_of_lt hNpos (by linarith)
  have hlt : 1 / ((N : ℝ) + 1) < min |x| |x - 1| := hNlt.trans h1N
  exact ⟨N, hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _), by linarith⟩

/-- The `σ`-field generated by the example ring is the Borel `σ`-field of `ℝ`. -/
private lemma generateFrom_dissectingRingExample :
    MeasurableSpace.generateFrom dissectingRingExample = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le (fun U hU => hU.1)
  · rw [MeasurableSpace.le_def]
    intro E hE
    let m := MeasurableSpace.generateFrom dissectingRingExample
    have h0 : MeasurableSet[m] ({0} : Set ℝ) :=
      MeasurableSpace.measurableSet_generateFrom zero_mem_dissectingRingExample
    have h01 : MeasurableSet[m] ({0, 1} : Set ℝ) := by
      rw [← iInter_twoPointEnvelope]
      exact MeasurableSet.iInter fun n =>
        MeasurableSpace.measurableSet_generateFrom (twoPointEnvelope_mem_dissectingRingExample n)
    have h1 : MeasurableSet[m] ({1} : Set ℝ) := by
      have hdiff := h01.diff h0
      convert hdiff using 1
      ext x
      simp
    have hE0 : MeasurableSet[m] (E ∩ {0} : Set ℝ) := by
      by_cases h0E : (0 : ℝ) ∈ E
      · have : E ∩ {0} = {0} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, rfl⟩
            rfl
          · rintro rfl
            exact ⟨h0E, rfl⟩
        rw [this]
        exact h0
      · have : E ∩ {0} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hx
          subst hx
          exact h0E ‹_›
        rw [this]
        exact MeasurableSet.empty
    have hE1 : MeasurableSet[m] (E ∩ {1} : Set ℝ) := by
      by_cases h1E : (1 : ℝ) ∈ E
      · have : E ∩ {1} = {1} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, rfl⟩
            rfl
          · rintro rfl
            exact ⟨h1E, rfl⟩
        rw [this]
        exact h1
      · have : E ∩ {1} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hx
          subst hx
          exact h1E ‹_›
        rw [this]
        exact MeasurableSet.empty
    have hgapMeas : ∀ n : ℕ, MeasurableSet[m] (gapPiece E n) :=
      fun n => MeasurableSpace.measurableSet_generateFrom (gapPiece_mem_dissectingRingExample hE n)
    have hUnion : MeasurableSet[m] (⋃ n : ℕ, gapPiece E n) :=
      MeasurableSet.iUnion hgapMeas
    have hcover : E ⊆ (E ∩ {0}) ∪ (E ∩ {1}) ∪ ⋃ n : ℕ, gapPiece E n := by
      intro x hxE
      by_cases hx0 : x = 0
      · exact Or.inl (Or.inl ⟨hxE, by simp [hx0]⟩)
      · by_cases hx1 : x = 1
        · exact Or.inl (Or.inr ⟨hxE, by simp [hx1]⟩)
        · right
          obtain ⟨n, hnx, hn1, hnb⟩ := exists_nat_one_div_lt_and_ge_abs hx0 hx1
          exact Set.mem_iUnion.mpr ⟨n, by
            simp only [gapPiece, Set.mem_inter_iff, Set.mem_ofPred_eq]
            exact ⟨⟨⟨hxE, le_of_lt hnx⟩, le_of_lt hn1⟩, hnb⟩⟩
    have hsub : (E ∩ {0}) ∪ (E ∩ {1}) ∪ ⋃ n : ℕ, gapPiece E n ⊆ E := by
      intro x hx
      rcases hx with hx | hx
      · rcases hx with hx | hx
        · exact hx.1
        · exact hx.1
      · rw [Set.mem_iUnion] at hx
        rcases hx with ⟨n, hx⟩
        simp only [gapPiece, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
        exact hx.1.1.1
    have hEeq : E = (E ∩ {0}) ∪ (E ∩ {1}) ∪ ⋃ n : ℕ, gapPiece E n :=
      Set.Subset.antisymm hcover hsub
    rw [hEeq]
    exact (hE0.union hE1).union hUnion

end RingExampleGeneration

section RingExampleDissecting

/-- The example ring is a dissecting ring. -/
private lemma isDissectingRing_dissectingRingExample :
    IsDissectingRing dissectingRingExample := by
  classical
  have hring : IsSetRing dissectingRingExample :=
    { empty_mem := empty_mem_dissectingRingExample
      union_mem := fun {_ _} hU hV => union_mem_dissectingRingExample hU hV
      sdiff_mem := fun {_ _} hU hV => sdiff_mem_dissectingRingExample hU hV }
  refine ⟨hring, ?_⟩
  refine ⟨hring.isSetSemiring, ?_, generateFrom_dissectingRingExample, ?_⟩
  · intro B hB
    exact ⟨hB.1, hB.2.1⟩
  · intro B _ hb
    obtain ⟨r, hr2, hBsub⟩ := hb.subset_closedBall_lt 2 0
    refine ⟨{Set.Icc (-r) r}, ?_, ?_⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact boundedIcc_mem_dissectingRingExample hr2
    · intro x hx
      refine Set.mem_sUnion.mpr ⟨Set.Icc (-r) r, ?_, ?_⟩
      · simp
      · have hxball := hBsub hx
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxball
        exact abs_le.mp hxball

/-- The example ring is contained in the bounded continuity sets of the Dirac mass at `1`. -/
private lemma dissectingRingExample_subset_boundedContinuitySets :
    dissectingRingExample ⊆
      boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (1 : ℝ)) (Measure.dirac ()) := by
  intro U hU
  refine ⟨hU.1, hU.2.1, ?_⟩
  apply Filter.Eventually.of_forall
  intro _
  rw [Measure.dirac_apply' 1 measurableSet_frontier]
  simp [hU.2.2.1]

/-- On the example ring, the Dirac masses at `1/(n+1)` converge to the Dirac mass at `1`. -/
private lemma tendsto_dirac_dissectingRingExample :
    ∀ U ∈ dissectingRingExample,
      Tendsto (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1)) U) atTop
        (𝓝 (Measure.dirac (1 : ℝ) U)) := by
  intro U hU
  rcases hU with ⟨hmeas, _, hfront, hin, hout⟩
  by_cases h1 : (1 : ℝ) ∈ U
  · have hlim : Measure.dirac (1 : ℝ) U = 1 := Measure.dirac_apply_of_mem h1
    have hev : (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1)) U) =ᶠ[atTop]
        fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hin h1] with n hn
      exact Measure.dirac_apply_of_mem hn
    rw [hlim]
    exact (tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr' hev.symm
  · have hlim : Measure.dirac (1 : ℝ) U = 0 := (dirac_eq_zero_iff_notMem hmeas).2 h1
    have hev : (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1)) U) =ᶠ[atTop]
        fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hout h1] with n hn
      exact (dirac_eq_zero_iff_notMem hmeas).2 hn
    rw [hlim]
    exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' hev.symm

end RingExampleDissecting

section TentTestFunction

/-- The tent test function `x ↦ max(0, 1 - 2|x - 1|)`. -/
private def tentTestFunction (x : ℝ) : ℝ≥0 :=
  Real.toNNReal (max 0 (1 - 2 * |x - 1|))

/-- The tent test function is continuous. -/
private lemma continuous_tentTestFunction : Continuous tentTestFunction := by
  unfold tentTestFunction
  exact continuous_real_toNNReal.comp
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_abs.comp (continuous_id.sub continuous_const)))))

/-- The tent test function is bounded by `1`. -/
private lemma tentTestFunction_le_one (x : ℝ) : tentTestFunction x ≤ 1 := by
  unfold tentTestFunction
  rw [← Real.toNNReal_one]
  exact Real.toNNReal_mono (max_le zero_le_one (by linarith [abs_nonneg (x - 1)]))

/-- The tent test function takes the value `1` at `1`. -/
private lemma tentTestFunction_one : tentTestFunction 1 = 1 := by
  simp [tentTestFunction]

/-- The tent test function vanishes where `1 ≤ 2|x - 1|`. -/
private lemma tentTestFunction_eq_zero_of_one_le {x : ℝ} (hx : (1 : ℝ) ≤ 2 * |x - 1|) :
    tentTestFunction x = 0 := by
  unfold tentTestFunction
  have hmax : max (0 : ℝ) (1 - 2 * |x - 1|) = 0 := max_eq_left (by linarith)
  rw [hmax]
  simp

/-- The tent test function vanishes at `1/(n+1)` for positive `n`. -/
private lemma tentTestFunction_eq_zero_of_nat_pos {n : ℕ} (hn : 1 ≤ n) :
    tentTestFunction (1 / ((n : ℝ) + 1)) = 0 := by
  apply tentTestFunction_eq_zero_of_one_le
  have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [one_div_le_one_div hpos (by norm_num : (0 : ℝ) < 2)]
    exact hn'
  have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hleft : 1 / ((n : ℝ) + 1) - 1 ≤ 0 := by linarith
  have hdiff : |1 / ((n : ℝ) + 1) - 1| = 1 - 1 / ((n : ℝ) + 1) := by
    rw [abs_of_nonpos hleft]
    ring
  rw [hdiff]
  linarith

/-- The tent test function has bounded support. -/
private lemma isBounded_support_tentTestFunction :
    Bornology.IsBounded (Function.support tentTestFunction) := by
  refine (Metric.isBounded_Icc (1 / 2 : ℝ) (3 / 2)).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hmaxpos : 0 < max (0 : ℝ) (1 - 2 * |x - 1|) := by
    apply lt_of_not_ge
    intro h
    exact hx (by unfold tentTestFunction; exact Real.toNNReal_eq_zero.mpr h)
  have hgt : 0 < 1 - 2 * |x - 1| := by
    apply lt_of_not_ge
    intro h
    have : max (0 : ℝ) (1 - 2 * |x - 1|) = 0 := max_eq_left h
    linarith
  have hlt : |x - 1| < 1 / 2 := by linarith
  rw [Set.mem_Icc]
  rw [abs_lt] at hlt
  constructor <;> linarith [hlt.1, hlt.2]

/-- The tent test function is a vague test function. -/
private lemma isVagueTestFunction_tentTestFunction :
    IsVagueTestFunction tentTestFunction where
  continuous := continuous_tentTestFunction
  exists_le := ⟨1, tentTestFunction_le_one⟩
  isBounded_support := isBounded_support_tentTestFunction

/-- The bounded continuous functional `μ ↦ exp(-∫ f dμ)` associated with the tent test function. -/
private noncomputable def testFunctional : BoundedlyFiniteMeasure ℝ →ᵇ ℝ :=
  laplaceFunctional isVagueTestFunction_tentTestFunction

/-- The test functional on the boundedly finite version of a Dirac mass. -/
private lemma testFunctional_apply_dirac (a : ℝ) :
    testFunctional ((Measure.dirac a).boundedlyFiniteVersion) =
      ENNReal.expNeg (tentTestFunction a) := by
  rw [testFunctional, laplaceFunctional_apply, coe_boundedlyFiniteVersion_dirac]
  simp

/-- The test functional at `δ_1` equals `e⁻¹`. -/
private lemma testFunctional_apply_dirac_one :
    testFunctional ((Measure.dirac (1 : ℝ)).boundedlyFiniteVersion) = Real.exp (-1) := by
  rw [testFunctional_apply_dirac, tentTestFunction_one]
  rw [ENNReal.expNeg_coe]
  norm_num

/-- The test functional at `δ_{1/(n+1)}` equals `1` for positive `n`. -/
private lemma testFunctional_apply_dirac_nat_pos {n : ℕ} (hn : 1 ≤ n) :
    testFunctional ((Measure.dirac (1 / ((n : ℝ) + 1))).boundedlyFiniteVersion) = 1 := by
  rw [testFunctional_apply_dirac, tentTestFunction_eq_zero_of_nat_pos hn]
  exact Kallenberg.Internal.PointProcesses.expNeg_zero

end TentTestFunction

section Counterexample

/-- The sequence of Dirac masses at `1/(n+1)` does not converge vaguely in law to `δ_1`. -/
private lemma not_tendstoInLawVague_dirac :
    ¬ TendstoInLawVague
        (fun (n : ℕ) (_ : Unit) ↦ Measure.dirac (1 / ((n : ℝ) + 1))) atTop
        (fun _ : Unit ↦ Measure.dirac (1 : ℝ))
        (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  intro h
  have hF : Tendsto (fun n : ℕ =>
      testFunctional ((Measure.dirac (1 / ((n : ℝ) + 1))).boundedlyFiniteVersion)) atTop
      (𝓝 (testFunctional ((Measure.dirac (1 : ℝ)).boundedlyFiniteVersion))) := by
    have h' := h testFunctional
    simpa only [integral_dirac] using h'
  have hlim : Tendsto (fun n : ℕ =>
      testFunctional ((Measure.dirac (1 / ((n : ℝ) + 1))).boundedlyFiniteVersion)) atTop
      (𝓝 (1 : ℝ)) := by
    have hev : (fun n : ℕ =>
        testFunctional ((Measure.dirac (1 / ((n : ℝ) + 1))).boundedlyFiniteVersion)) =ᶠ[atTop]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact testFunctional_apply_dirac_nat_pos hn
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr' hev.symm
  have hval : testFunctional ((Measure.dirac (1 : ℝ)).boundedlyFiniteVersion) = 1 :=
    tendsto_nhds_unique hF hlim
  rw [testFunctional_apply_dirac_one] at hval
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- The measurable notion of a dissecting ring, used in Chapter 15, is too weak for 23.16 and 23.25.
On the line, let `𝒰` be the ring of the bounded Borel sets `U` with `1 ∉ ∂U` that contain `1` iff
they contain `1/n` for all large `n`, and do not contain `1` iff they contain `1/n` for no large
`n`. It generates the Borel sets and covers every bounded set, and `δ_{1/n} U → δ_1 U` for all `U`
in `𝒰`, but `δ_{1/n}` converges to `δ_0`, not to `δ_1`. -/
theorem exists_isDissectingRing_not_tendstoInLawVague :
    ∃ 𝒰 : Set (Set ℝ), IsDissectingRing 𝒰 ∧
      𝒰 ⊆ boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (1 : ℝ)) (Measure.dirac ()) ∧
        (∀ U ∈ 𝒰, Tendsto (fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1)) U) atTop (𝓝 (Measure.dirac (1 : ℝ) U))) ∧
          ¬ TendstoInLawVague (fun (n : ℕ) (_ : Unit) ↦ Measure.dirac (1 / ((n : ℝ) + 1))) atTop
            (fun _ : Unit ↦ Measure.dirac (1 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) :=
  ⟨dissectingRingExample, isDissectingRing_dissectingRingExample,
    dissectingRingExample_subset_boundedContinuitySets,
    tendsto_dirac_dissectingRingExample, not_tendstoInLawVague_dirac⟩

end Counterexample

end Kallenberg.Internal.VagueConvergence
