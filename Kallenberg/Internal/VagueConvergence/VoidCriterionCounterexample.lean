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

The convergence criterion of point processes fails if only the ring is dissecting.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.PointProcessConvergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

/-! ### The bump test function and its Laplace transform -/

/-- The continuous bump function `x ↦ max (1 - |x|) 0`, as a nonnegative real. -/
private noncomputable def bump (x : ℝ) : ℝ≥0 := Real.toNNReal (1 - |x|)

/-- The bump function has value `1` at `0`. -/
private lemma bump_zero : bump 0 = 1 := by
  simp [bump]

/-- The bump function is bounded by `1`. -/
private lemma bump_le_one (x : ℝ) : bump x ≤ 1 := by
  rw [bump, Real.toNNReal_le_iff_le_coe]
  simp only [NNReal.coe_one]
  linarith [abs_nonneg x]

/-- The bump function is continuous. -/
private lemma continuous_bump : Continuous bump :=
  continuous_real_toNNReal.comp (continuous_const.sub continuous_abs)

/-- The support of the bump function is contained in the closed unit ball. -/
private lemma support_bump_subset_closedBall :
    Function.support bump ⊆ Metric.closedBall (0 : ℝ) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hpos : 0 < 1 - |x| := by
    by_contra h
    exact hx (Real.toNNReal_eq_zero.mpr (le_of_not_gt h))
  linarith [abs_nonneg x]

/-- The bump function is a vague test function. -/
private lemma isVagueTestFunction_bump : IsVagueTestFunction bump where
  continuous := continuous_bump
  exists_le := ⟨1, bump_le_one⟩
  isBounded_support :=
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (1 : ℝ))).subset
      support_bump_subset_closedBall

/-- The functional `μ ↦ e^{-μ f}`, for the bump function `f`, has the value `e^{-1}` at the Dirac
mass at `0`. -/
private lemma laplaceFunctional_bump_dirac :
    laplaceFunctional isVagueTestFunction_bump (Measure.dirac (0 : ℝ)).boundedlyFiniteVersion = Real.exp (-1) := by
  rw [laplaceFunctional_apply, coe_boundedlyFiniteVersion_dirac, lintegral_dirac, bump_zero, ENNReal.expNeg_coe]
  norm_num

/-- The functional `μ ↦ e^{-μ f}`, for the bump function `f`, has the value `e^{-2}` at `2 δ_0`. -/
private lemma laplaceFunctional_bump_two_smul_dirac (h2 : ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).IsBoundedlyFinite) :
    laplaceFunctional isVagueTestFunction_bump ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).boundedlyFiniteVersion = Real.exp (-2) := by
  rw [laplaceFunctional_apply, coe_boundedlyFiniteVersion_of_isBoundedlyFinite h2, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac, bump_zero, show (2 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.expNeg_coe]
  norm_num

/-! ### Point measures given by Dirac masses -/

/-- The Dirac mass at `0` on the line is a point measure. -/
private lemma dirac_zero_isPointMeasure : (Measure.dirac (0 : ℝ)).IsPointMeasure := by
  intro B hB _
  by_cases h0 : (0 : ℝ) ∈ B
  · refine ⟨1, ?_⟩
    rw [Measure.dirac_apply' 0 hB]
    simp [Set.indicator, h0]
  · refine ⟨0, ?_⟩
    rw [Measure.dirac_apply' 0 hB]
    simp [Set.indicator, h0]

/-- Twice the Dirac mass at `0` on the line is a point measure. -/
private lemma two_smul_dirac_zero_isPointMeasure :
    ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).IsPointMeasure := by
  intro B hB _
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h0 : (0 : ℝ) ∈ B
  · refine ⟨2, ?_⟩
    rw [Measure.dirac_apply' 0 hB]
    simp [Set.indicator, h0]
  · refine ⟨0, ?_⟩
    rw [Measure.dirac_apply' 0 hB]
    simp [Set.indicator, h0]

/-- Twice the Dirac mass at `0` is finite on bounded sets. -/
private lemma two_smul_dirac_zero_isBoundedlyFinite :
    ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).IsBoundedlyFinite := by
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite (Measure.dirac (0 : ℝ)) (by norm_num)
  refine ⟨fun B _ => ?_⟩
  exact (measure_mono (Set.subset_univ B)).trans_lt hfin.measure_univ_lt_top

/-- The Dirac mass at `0` on the line is a simple point measure. -/
private lemma isSimplePointMeasure_dirac_zero :
    (Measure.dirac (0 : ℝ)).IsSimplePointMeasure := by
  refine ⟨dirac_zero_isPointMeasure, fun s ↦ ?_⟩
  rw [Measure.dirac_apply' 0 (measurableSet_singleton s)]
  by_cases h : (0 : ℝ) ∈ ({s} : Set ℝ)
  · right
    simp [Set.indicator, h]
  · left
    simp [Set.indicator, h]

/-! ### The ring of bounded Borel sets whose frontier avoids `0` -/

/-- The ring of bounded Borel subsets of the line whose frontier does not contain `0`. -/
private def continuityRing : Set (Set ℝ) :=
  {U | MeasurableSet U ∧ Bornology.IsBounded U ∧ (0 : ℝ) ∉ frontier U}

/-- The union of two sets whose frontiers avoid `x` also has frontier avoiding `x`. -/
private lemma notMem_frontier_union {x : ℝ} {s t : Set ℝ} (hs : x ∉ frontier s) (ht : x ∉ frontier t) : x ∉ frontier (s ∪ t) :=
  fun h ↦ (frontier_union_subset s t h).elim (fun h ↦ hs h.1) fun h ↦ ht h.2

/-- The set difference of two sets whose frontiers avoid `x` also has frontier avoiding `x`. -/
private lemma notMem_frontier_sdiff {x : ℝ} {s t : Set ℝ} (hs : x ∉ frontier s) (ht : x ∉ frontier t) : x ∉ frontier (s \ t) := by
  intro h
  rw [Set.sdiff_eq] at h
  rcases frontier_inter_subset _ _ h with h | h
  · exact hs h.1
  · rw [frontier_compl] at h
    exact ht h.2

/-- `continuityRing` is a ring of sets. -/
private lemma isSetRing_continuityRing : IsSetRing continuityRing := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨MeasurableSet.empty, Bornology.isBounded_empty, ?_⟩
    rw [frontier_empty]
    exact Set.notMem_empty 0
  · intro s t hs ht
    exact ⟨hs.1.union ht.1, hs.2.1.union ht.2.1, notMem_frontier_union hs.2.2 ht.2.2⟩
  · intro s t hs ht
    exact ⟨hs.1.diff ht.1, hs.2.1.subset Set.sdiff_subset,
      notMem_frontier_sdiff hs.2.2 ht.2.2⟩

/-- `continuityRing` is topologically dissecting. -/
private lemma isTopologicallyDissecting_continuityRing : IsTopologicallyDissecting continuityRing := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    exact ⟨hB.1, hB.2.1⟩
  · intro G hG
    let A : Set (Set ℝ) :=
      {U | ∃ a b : ℚ, (a : ℝ) < b ∧ (a : ℝ) ≠ 0 ∧ (b : ℝ) ≠ 0 ∧
        U = Set.Ioo (a : ℝ) (b : ℝ) ∧ U ⊆ G}
    refine ⟨A, ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨a, b, hab, ha0, hb0, rfl, _⟩ := hU
      refine ⟨isOpen_Ioo.measurableSet, Metric.isBounded_Ioo (a : ℝ) b, ?_⟩
      rw [frontier_Ioo hab]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h)
      · exact ha0 h.symm
      · exact hb0 h.symm
    · have hsub_range :
          A ⊆ Set.range (fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) := by
        intro U hU
        obtain ⟨a, b, _, _, _, rfl, _⟩ := hU
        exact ⟨(a, b), rfl⟩
      exact (Set.countable_range
        (fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ))).mono hsub_range
    · ext x
      constructor
      · intro hx
        have hnhds : G ∈ 𝓝 x := hG.mem_nhds hx
        obtain ⟨l, u, ⟨hlx, hxu⟩, hlu⟩ :=
          (mem_nhds_iff_exists_Ioo_subset (a := x) (s := G)).1 hnhds
        obtain ⟨a, hla, hax, ha0⟩ :
            ∃ a : ℚ, l < (a : ℝ) ∧ (a : ℝ) < x ∧ (a : ℝ) ≠ 0 := by
          obtain ⟨q, hlq, hqx⟩ := exists_rat_btwn hlx
          by_cases hq0 : (q : ℝ) = 0
          · have hl0 : l < (0 : ℝ) := by simpa [hq0] using hlq
            have h0x : (0 : ℝ) < x := by simpa [hq0] using hqx
            obtain ⟨q', hlq', hq'0⟩ := exists_rat_btwn hl0
            exact ⟨q', hlq', lt_trans hq'0 h0x, ne_of_lt hq'0⟩
          · exact ⟨q, hlq, hqx, hq0⟩
        obtain ⟨b, hxb, hbu, hb0⟩ :
            ∃ b : ℚ, x < (b : ℝ) ∧ (b : ℝ) < u ∧ (b : ℝ) ≠ 0 := by
          obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn hxu
          by_cases hq0 : (q : ℝ) = 0
          · have hx0 : x < (0 : ℝ) := by simpa [hq0] using hxq
            have h0u : (0 : ℝ) < u := by simpa [hq0] using hqu
            obtain ⟨q', h0q', hq'u⟩ := exists_rat_btwn h0u
            exact ⟨q', lt_trans hx0 h0q', hq'u, ne_of_gt h0q'⟩
          · exact ⟨q, hxq, hqu, hq0⟩
        refine ⟨Set.Ioo (a : ℝ) (b : ℝ), ?_, ⟨hax, hxb⟩⟩
        refine ⟨a, b, lt_trans hax hxb, ha0, hb0, rfl, ?_⟩
        exact (Set.Ioo_subset_Ioo (le_of_lt hla) (le_of_lt hbu)).trans hlu
      · intro hx
        rcases hx with ⟨U, hUA, hxU⟩
        obtain ⟨a, b, _, _, _, rfl, hsub⟩ := hUA
        exact hsub hxU
  · intro B hB hBound
    obtain ⟨l, hl⟩ := hBound.bddBelow
    obtain ⟨u, hu⟩ := hBound.bddAbove
    set R : ℝ := max |l| |u| + 1 with hRdef
    have hRpos : 0 < R := by
      rw [hRdef]
      linarith [le_max_left |l| |u|, abs_nonneg l]
    have hIoo_mem : Set.Ioo (-R) R ∈ continuityRing := by
      refine ⟨isOpen_Ioo.measurableSet, Metric.isBounded_Ioo (-R) R, ?_⟩
      rw [frontier_Ioo (by linarith)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h) <;> linarith
    have hBsub : B ⊆ Set.Ioo (-R) R := by
      intro x hx
      have hlx : l ≤ x := hl hx
      have hxu : x ≤ u := hu hx
      constructor
      · rw [hRdef]
        linarith [neg_abs_le l, le_max_left |l| |u|, hlx]
      · rw [hRdef]
        linarith [le_abs_self u, le_max_right |l| |u|, hxu]
    refine ⟨{Set.Ioo (-R) R}, ?_, ?_⟩
    · intro U hU
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hU
      rw [hU]
      exact hIoo_mem
    · intro x hx
      exact ⟨Set.Ioo (-R) R, by simp, hBsub hx⟩

/-- Every set in `continuityRing` is a bounded continuity set for the Dirac mass at `0`. -/
private lemma continuityRing_subset_boundedContinuitySets :
    continuityRing ⊆ boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) := by
  intro U hU
  refine ⟨hU.1, hU.2.1, ?_⟩
  have hd : Measure.dirac (0 : ℝ) (frontier U) = 0 := by
    rw [Measure.dirac_apply' 0 isClosed_frontier.measurableSet]
    simp [Set.indicator, hU.2.2]
  have hp : MeasurableSet
      {ω : Unit | (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) ω (frontier U) = 0} := by
    by_cases h : Measure.dirac (0 : ℝ) (frontier U) = 0
    · have hset :
          {ω : Unit | (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) ω (frontier U) = 0} =
            Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact h
      rw [hset]
      exact MeasurableSet.univ
    · have hset :
          {ω : Unit | (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) ω (frontier U) = 0} =
            ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact h
      rw [hset]
      exact MeasurableSet.empty
  rw [ae_dirac_iff hp]
  exact hd

/-! ### The trivial semiring and the two point processes -/

/-- The singleton family `{∅}` is a semiring of sets. -/
private lemma isSetSemiring_singleton_empty : IsSetSemiring ({∅} : Set (Set ℝ)) := by
  refine ⟨Set.mem_singleton ∅, ?_, ?_⟩
  · intro s hs t ht
    rw [Set.mem_singleton_iff] at hs ht
    rw [hs, ht]
    simp
  · intro s hs t ht
    rw [Set.mem_singleton_iff] at hs ht
    rw [hs, ht]
    refine ⟨∅, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp

/-- The singleton family `{∅}` is contained in `continuityRing`. -/
private lemma singleton_empty_subset_continuityRing : ({∅} : Set (Set ℝ)) ⊆ continuityRing := by
  intro U hU
  rw [Set.mem_singleton_iff] at hU
  subst hU
  refine ⟨MeasurableSet.empty, Bornology.isBounded_empty, ?_⟩
  rw [frontier_empty]
  exact Set.notMem_empty 0

/-- The constant process `δ_0` on the unit space is a point process. -/
private lemma isPointProcess_dirac_zero :
    IsPointProcess (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) := by
  refine ⟨⟨measurable_const, Filter.Eventually.of_forall fun _ ↦ inferInstance⟩, ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ dirac_zero_isPointMeasure

/-- The constant process `2 δ_0` on the unit space is a point process. -/
private lemma isPointProcess_two_smul_dirac_zero :
    IsPointProcess (fun _ : Unit ↦ (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Measure.dirac ()) := by
  refine ⟨⟨measurable_const, Filter.Eventually.of_forall fun _ ↦ two_smul_dirac_zero_isBoundedlyFinite⟩, ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ two_smul_dirac_zero_isPointMeasure

/-! ### The counterexample to the criterion with only a dissecting ring -/

/-- Check of [kallenberg2021], Theorem 23.25: the convergence criterion for point processes fails if
only the ring `𝒰` is dissecting. On the line, the non-random point processes `δ_0` and `2 δ_0`, the
ring of the bounded Borel sets whose frontier avoids `0`, and the semiring `{∅}` satisfy the two
convergence conditions, but `2 δ_0` does not converge to `δ_0` vaguely. -/
theorem exists_isSetSemiring_tendsto_measure_eq_zero_not_tendstoInLawVague :
    ∃ 𝒰 C : Set (Set ℝ), IsSetRing 𝒰 ∧ IsTopologicallyDissecting 𝒰 ∧
      𝒰 ⊆ boundedContinuitySets (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧ IsSetSemiring C ∧ C ⊆ 𝒰 ∧
      IsPointProcess (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧
      (Measure.dirac (0 : ℝ)).IsSimplePointMeasure ∧
      IsPointProcess (fun _ : Unit ↦ (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Measure.dirac ()) ∧
      (∀ U ∈ 𝒰, Tendsto (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit) {_ω | ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) U = 0}) atTop
        (𝓝 ((Measure.dirac () : Measure Unit) {_ω | Measure.dirac (0 : ℝ) U = 0}))) ∧
      (∀ J ∈ C, limsup (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit) {_ω | 1 < ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) J}) atTop ≤
        (Measure.dirac () : Measure Unit) {_ω | 1 < Measure.dirac (0 : ℝ) J}) ∧
      ¬ TendstoInLawVague (fun (_ : ℕ) (_ : Unit) ↦ (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) atTop
        (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  classical
  have hTendsto : ∀ U ∈ continuityRing,
      Tendsto (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit)
        {_ω | ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) U = 0}) atTop
        (𝓝 ((Measure.dirac () : Measure Unit)
          {_ω | Measure.dirac (0 : ℝ) U = 0})) := by
    intro U _
    have hmul : ∀ x : ℝ≥0∞, (2 : ℝ≥0∞) * x = 0 ↔ x = 0 := by
      intro x
      simp
    have hset : {_ω : Unit | ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) U = 0} =
        {_ω : Unit | Measure.dirac (0 : ℝ) U = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [Measure.smul_apply, smul_eq_mul]
      exact hmul _
    rw [hset]
    exact tendsto_const_nhds
  have hLimsup : ∀ J ∈ ({∅} : Set (Set ℝ)),
      limsup (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit)
        {_ω | 1 < ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) J}) atTop ≤
      (Measure.dirac () : Measure Unit) {_ω | 1 < Measure.dirac (0 : ℝ) J} := by
    intro J hJ
    rw [Set.mem_singleton_iff] at hJ
    subst hJ
    have h1 : (Measure.dirac () : Measure Unit)
        {_ω : Unit | 1 < ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) ∅} = 0 := by simp
    have h2 : (Measure.dirac () : Measure Unit)
        {_ω : Unit | 1 < Measure.dirac (0 : ℝ) ∅} = 0 := by simp
    rw [h1, h2]
    simp
  have hNotConv : ¬ TendstoInLawVague (fun (_ : ℕ) (_ : Unit) ↦
      (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) atTop
      (fun _ : Unit ↦ Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
    intro hconv
    let F := laplaceFunctional isVagueTestFunction_bump
    have hF : Tendsto (fun _ : ℕ ↦ F ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).boundedlyFiniteVersion) atTop
        (𝓝 (F (Measure.dirac (0 : ℝ)).boundedlyFiniteVersion)) := by
      simpa using hconv F
    have heq := tendsto_nhds_unique hF tendsto_const_nhds
    rw [laplaceFunctional_bump_dirac, laplaceFunctional_bump_two_smul_dirac two_smul_dirac_zero_isBoundedlyFinite] at heq
    have hwrong : (-1 : ℝ) = -2 := Real.exp_injective heq
    norm_num at hwrong
  exact ⟨continuityRing, {∅}, isSetRing_continuityRing, isTopologicallyDissecting_continuityRing,
    continuityRing_subset_boundedContinuitySets, isSetSemiring_singleton_empty,
    singleton_empty_subset_continuityRing, isPointProcess_dirac_zero,
    isSimplePointMeasure_dirac_zero, isPointProcess_two_smul_dirac_zero,
    hTendsto, hLimsup, hNotConv⟩
