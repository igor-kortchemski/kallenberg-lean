/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.VagueConvergence.VoidProbabilityConvergence
public import Kallenberg.Internal.LevyProcesses.LebesgueTime

/-! # The semiring of the intervals of the half-line

The sets `[0, b]` and `(a, b]` form a topologically dissecting semiring on `ℝ≥0`, whose sets have
boundaries of measure zero for a Poisson process with Lebesgue intensity. The simple functions over
this semiring are the test functions for the convergence to a Poisson process; for such a function
`f`, the function `1 - e^{-f}` is simple too. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### The semiring -/

/-- The sets `[0, b]` and `(a, b]` of `ℝ≥0`, the empty set included. -/
def intervalSets : Set (Set ℝ≥0) :=
  Set.range (fun b : ℝ≥0 ↦ Set.Iic b) ∪ Set.range (fun p : ℝ≥0 × ℝ≥0 ↦ Set.Ioc p.1 p.2)

/-- The members of `intervalSets` are the sets `[0, b]` and `(a, b]`. -/
lemma mem_intervalSets_iff {B : Set ℝ≥0} :
    B ∈ intervalSets ↔ (∃ b : ℝ≥0, B = Set.Iic b) ∨ ∃ a b : ℝ≥0, B = Set.Ioc a b := by
  simp only [intervalSets, Set.mem_union, Set.mem_range]
  constructor
  · rintro (⟨b, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨a, b, rfl⟩
  · rintro (⟨b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨(a, b), rfl⟩

/-- The sets of `intervalSets` are measurable. -/
lemma measurableSet_of_mem_intervalSets {B : Set ℝ≥0} (hB : B ∈ intervalSets) : MeasurableSet B := by
  rcases mem_intervalSets_iff.1 hB with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
  · exact measurableSet_Iic
  · exact measurableSet_Ioc

/-- The family of two disjoint sets is pairwise disjoint. -/
private lemma pairwiseDisjoint_pair_id {α : Type*} {A B : Set α} (h : Disjoint A B) :
    ({A, B} : Set (Set α)).PairwiseDisjoint id := by
  rw [Set.pairwiseDisjoint_insert]
  exact ⟨Set.pairwiseDisjoint_singleton _ _, fun C hC _ => by rwa [Set.mem_singleton_iff.1 hC]⟩

/-- The difference of `[0, b]` and `(d, e]` is the union of an interval `[0, ·]` and an interval
`(·, b]`. -/
private lemma Iic_sdiff_Ioc (b d e : ℝ≥0) :
    Set.Iic b \ Set.Ioc d e = Set.Iic (min b d) ∪ Set.Ioc (max d e) b := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_union]
  constructor
  · rintro ⟨hxb, hnot⟩
    by_cases hxd : x ≤ d
    · exact Or.inl (le_min hxb hxd)
    · right
      refine ⟨max_lt (lt_of_not_ge hxd) ?_, hxb⟩
      by_contra hxe
      exact hnot ⟨lt_of_not_ge hxd, le_of_not_gt hxe⟩
  · rintro (hxle | ⟨hx, hxb⟩)
    · refine ⟨le_trans hxle (min_le_left _ _), ?_⟩
      rintro ⟨hdx, -⟩
      exact not_lt_of_ge (le_trans hxle (min_le_right _ _)) hdx
    · refine ⟨hxb, ?_⟩
      rintro ⟨-, hxe⟩
      exact not_lt_of_ge (le_trans hxe (le_max_right _ _)) hx

/-- The difference of `(a, b]` and `(c, d]` is the union of an interval `(a, ·]` and an interval
`(·, b]`. -/
private lemma Ioc_sdiff_Ioc (a b c d : ℝ≥0) :
    Set.Ioc a b \ Set.Ioc c d = Set.Ioc a (min b c) ∪ Set.Ioc (max a d) b := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_union]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hnot⟩
    by_cases hxc : x ≤ c
    · exact Or.inl ⟨hax, le_min hxb hxc⟩
    · right
      refine ⟨max_lt hax ?_, hxb⟩
      by_contra hxd
      exact hnot ⟨lt_of_not_ge hxc, le_of_not_gt hxd⟩
  · rintro (⟨hax, hxc⟩ | ⟨hmax, hxb⟩)
    · refine ⟨⟨hax, le_trans hxc (min_le_left _ _)⟩, ?_⟩
      rintro ⟨hcx, -⟩
      exact not_lt_of_ge (le_trans hxc (min_le_right b c)) hcx
    · refine ⟨⟨lt_of_le_of_lt (le_max_left a d) hmax, hxb⟩, ?_⟩
      rintro ⟨-, hxd⟩
      exact not_lt_of_ge (le_trans hxd (le_max_right _ _)) hmax

/-- The intervals `[0, b]` and `(a, b]` form a semiring. -/
lemma isSetSemiring_intervalSets : IsSetSemiring intervalSets where
  empty_mem := by
    rw [mem_intervalSets_iff]
    exact Or.inr ⟨0, 0, by ext x; simp⟩
  inter_mem := by
    intro s hs t ht
    rw [mem_intervalSets_iff] at hs ht ⊢
    rcases hs with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases ht with ⟨c, rfl⟩ | ⟨d, e, rfl⟩
      · refine Or.inl ⟨min b c, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
      · refine Or.inr ⟨d, min b e, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
        tauto
    · rcases ht with ⟨c, rfl⟩ | ⟨d, e, rfl⟩
      · refine Or.inr ⟨a, min b c, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
        tauto
      · refine Or.inr ⟨max a d, min b e, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
        tauto
  sdiff_eq_sUnion' := by
    intro s hs t ht
    rw [mem_intervalSets_iff] at hs ht
    rcases hs with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases ht with ⟨c, rfl⟩ | ⟨d, e, rfl⟩
      · refine ⟨{Set.Ioc c b}, ?_, ?_, ?_⟩
        · rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_intervalSets_iff]
          exact Or.inr ⟨c, b, rfl⟩
        · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
        · ext x; simp only [Finset.coe_singleton, Set.sUnion_singleton, Set.mem_sdiff,
            Set.mem_Iic, Set.mem_Ioc]; constructor
          · rintro ⟨hxb, hxc⟩; exact ⟨lt_of_not_ge hxc, hxb⟩
          · rintro ⟨hcx, hxb⟩; exact ⟨hxb, not_le_of_gt hcx⟩
      · refine ⟨{Set.Iic (min b d), Set.Ioc (max d e) b}, ?_, ?_, ?_⟩
        · intro B hB
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · rw [mem_intervalSets_iff]; exact Or.inl ⟨_, rfl⟩
          · rw [mem_intervalSets_iff]; exact Or.inr ⟨_, _, rfl⟩
        · rw [Finset.coe_insert, Finset.coe_singleton]; refine pairwiseDisjoint_pair_id ?_
          rw [Set.disjoint_left]
          intro x hx1 hx2
          exact not_lt_of_ge (le_trans hx1 (le_trans (min_le_right b d) (le_max_left d e))) hx2.1
        · rw [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_pair, Iic_sdiff_Ioc]
    · rcases ht with ⟨c, rfl⟩ | ⟨d, e, rfl⟩
      · refine ⟨{Set.Ioc (max a c) b}, ?_, ?_, ?_⟩
        · rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_intervalSets_iff]
          exact Or.inr ⟨_, _, rfl⟩
        · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
        · ext x; simp only [Finset.coe_singleton, Set.sUnion_singleton, Set.mem_sdiff,
            Set.mem_Iic, Set.mem_Ioc, max_lt_iff]
          constructor
          · rintro ⟨⟨hax, hxb⟩, hcx⟩; exact ⟨⟨hax, lt_of_not_ge hcx⟩, hxb⟩
          · rintro ⟨⟨hax, hcx⟩, hxb⟩; exact ⟨⟨hax, hxb⟩, not_le_of_gt hcx⟩
      · by_cases hde : d ≤ e
        · refine ⟨{Set.Ioc a (min b d), Set.Ioc (max a e) b}, ?_, ?_, ?_⟩
          · intro B hB
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hB
            rcases hB with rfl | rfl
            · rw [mem_intervalSets_iff]; exact Or.inr ⟨_, _, rfl⟩
            · rw [mem_intervalSets_iff]; exact Or.inr ⟨_, _, rfl⟩
          · rw [Finset.coe_insert, Finset.coe_singleton]; refine pairwiseDisjoint_pair_id ?_
            rw [Set.disjoint_left]
            intro x hx1 hx2
            exact not_lt_of_ge (le_trans hx1.2 (le_trans (min_le_right b d) (le_trans hde (le_max_right a e)))) hx2.1
          · rw [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_pair, Ioc_sdiff_Ioc]
        · have hempty : Set.Ioc d e = ∅ := by
            ext x
            simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
            exact fun hdx hxe => hde (le_trans hdx.le hxe)
          rw [hempty, Set.sdiff_empty]
          refine ⟨{Set.Ioc a b}, ?_, ?_, ?_⟩
          · rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_intervalSets_iff]
            exact Or.inr ⟨a, b, rfl⟩
          · rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
          · simp

/-- The intervals `[0, b]` and `(a, b]` form a topologically dissecting class. -/
lemma isTopologicallyDissecting_intervalSets : IsTopologicallyDissecting intervalSets where
  measurableSet_and_isBounded := by
    intro B hB
    rw [mem_intervalSets_iff] at hB
    rcases hB with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
    · refine ⟨measurableSet_Iic, ?_⟩
      have hset : Set.Iic b = Set.Icc (0 : ℝ≥0) b := by ext x; simp
      rw [hset]
      exact Metric.isBounded_Icc 0 b
    · exact ⟨measurableSet_Ioc, (Metric.isBounded_Icc a b).subset Set.Ioc_subset_Icc_self⟩
  exists_countable_eq_sUnion := by
    intro G hG
    let A : Set (Set ℝ≥0) :=
      {B | (∃ p : ℚ≥0 × ℚ≥0, B = Set.Ioc (p.1 : ℝ≥0) (p.2 : ℝ≥0)) ∧ B ⊆ G} ∪
        {B | (∃ q : ℚ≥0, B = Set.Iic (q : ℝ≥0)) ∧ B ⊆ G}
    refine ⟨A, ?_, ?_, ?_⟩
    · rintro B (⟨⟨p, rfl⟩, -⟩ | ⟨⟨q, rfl⟩, -⟩)
      · rw [mem_intervalSets_iff]; exact Or.inr ⟨_, _, rfl⟩
      · rw [mem_intervalSets_iff]; exact Or.inl ⟨_, rfl⟩
    · refine ((Set.countable_range (fun p : ℚ≥0 × ℚ≥0 => (Set.Ioc (p.1 : ℝ≥0) (p.2 : ℝ≥0) : Set ℝ≥0))).union
        (Set.countable_range (fun q : ℚ≥0 => (Set.Iic (q : ℝ≥0) : Set ℝ≥0)))).mono ?_
      rintro B (⟨⟨p, rfl⟩, -⟩ | ⟨⟨q, rfl⟩, -⟩)
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨q, rfl⟩
    · refine Set.Subset.antisymm ?_ ?_
      · -- `G` is covered by `A`
        intro x hxG
        by_cases hx0 : x = 0
        · subst hx0
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG 0 hxG
          obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
          have hr0q : (0 : ℚ) ≤ r := by exact_mod_cast hr0.le
          let q : ℚ≥0 := ⟨r, hr0q⟩
          have hsub : Set.Iic (q : ℝ≥0) ⊆ G := by
            intro y hy
            apply hball
            rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg y.coe_nonneg]
            exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr hy) hrε
          refine ⟨Set.Iic (q : ℝ≥0), Or.inr ⟨⟨q, rfl⟩, hsub⟩, (by positivity : (0 : ℝ≥0) ≤ (q : ℝ≥0))⟩
        · have hxpos : (0 : ℝ≥0) < x := pos_iff_ne_zero.mpr hx0
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hxG
          have h0lt : max (0 : ℝ) ((x : ℝ) - ε) < (x : ℝ) := by
            rcases le_total 0 ((x : ℝ) - ε) with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; exact_mod_cast hxpos
          obtain ⟨r1, hr1max, hr1x⟩ := exists_rat_btwn h0lt
          obtain ⟨r2, hr2x, hr2ε⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + ε by linarith)
          have hr1nn : (0 : ℝ) ≤ (r1 : ℝ) := le_trans (le_max_left 0 _) hr1max.le
          have hr1nn' : (0 : ℝ) ≤ (r2 : ℝ) := le_trans (le_trans hr1nn hr1x.le) hr2x.le
          have hr1q : (0 : ℚ) ≤ r1 := by exact_mod_cast hr1nn
          have hr2q : (0 : ℚ) ≤ r2 := by exact_mod_cast hr1nn'
          let q1 : ℚ≥0 := ⟨r1, hr1q⟩
          let q2 : ℚ≥0 := ⟨r2, hr2q⟩
          have hsub : Set.Ioc (q1 : ℝ≥0) (q2 : ℝ≥0) ⊆ G := by
            intro y hy
            apply hball
            rw [Metric.mem_ball, NNReal.dist_eq]
            have hy1 : (r1 : ℝ) < (y : ℝ) := NNReal.coe_lt_coe.mpr hy.1
            have hy2 : (y : ℝ) ≤ (r2 : ℝ) := NNReal.coe_le_coe.mpr hy.2
            rw [abs_lt]
            have hxε : (x : ℝ) - ε < r1 := by
              rcases le_total 0 ((x : ℝ) - ε) with h | h
              · simpa [max_eq_right h] using hr1max
              · rw [max_eq_left h] at hr1max
                linarith
            have h1 : -(ε : ℝ) < (y : ℝ) - (x : ℝ) := by linarith
            have h2 : (y : ℝ) - (x : ℝ) < ε := by linarith
            exact ⟨h1, h2⟩
          have hxmem : x ∈ Set.Ioc (q1 : ℝ≥0) (q2 : ℝ≥0) := by
            refine ⟨?_, ?_⟩
            · exact_mod_cast hr1x
            · exact_mod_cast hr2x.le
          refine ⟨Set.Ioc (q1 : ℝ≥0) (q2 : ℝ≥0), Or.inl ⟨⟨(q1, q2), rfl⟩, hsub⟩, hxmem⟩
      · -- every set of `A` is contained in `G`
        rintro x ⟨B, hB, hxB⟩
        rcases hB with ⟨⟨p, rfl⟩, hBG⟩ | ⟨⟨q, rfl⟩, hBG⟩
        · exact hBG hxB
        · exact hBG hxB
  exists_finset_subset_sUnion := by
    intro B _ hB
    obtain ⟨T, hT⟩ := hB.bddAbove
    refine ⟨{Set.Iic T}, ?_, fun x hx => ⟨Set.Iic T, by simp, hT hx⟩⟩
    rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_intervalSets_iff]
    exact Or.inl ⟨T, rfl⟩

/-! ### Simple functions over the semiring -/

/-- The integral over `A` of a function `∑ c_B 1_B` is `∑ c_B μ(B ∩ A)`. -/
lemma setLIntegral_sum_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Finset (Set α)}
    (hF : ∀ B ∈ F, MeasurableSet B) (c : Set α → ℝ≥0) (A : Set α) :
    ∫⁻ r in A, ((∑ B ∈ F, B.indicator (fun _ => c B) r : ℝ≥0) : ℝ≥0∞) ∂μ =
      ∑ B ∈ F, (c B : ℝ≥0∞) * μ (B ∩ A) := by
  have hpt : (fun r : α => ((∑ B ∈ F, B.indicator (fun _ => c B) r : ℝ≥0) : ℝ≥0∞)) =
      fun r => ∑ B ∈ F, (B.indicator (fun _ => (c B : ℝ≥0∞)) r) := by
    funext r
    simp
  rw [hpt, lintegral_finsetSum _ fun B hB => measurable_const.indicator (hF B hB)]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [setLIntegral_indicator (hF B hB), setLIntegral_const]

/-- A simple function over `intervalSets` is measurable. -/
lemma measurable_of_isSimpleOver_intervalSets {f : ℝ≥0 → ℝ≥0} (hf : IsSimpleOver intervalSets f) :
    Measurable f := by
  rcases hf with ⟨F, c, hFC, rfl⟩
  exact Finset.measurable_fun_sum F fun B hB =>
    measurable_const.indicator (measurableSet_of_mem_intervalSets (hFC hB))

/-- A simple function over `intervalSets` vanishes after some time. -/
lemma exists_forall_lt_eq_zero_of_isSimpleOver_intervalSets {f : ℝ≥0 → ℝ≥0}
    (hf : IsSimpleOver intervalSets f) : ∃ T : ℝ≥0, ∀ s, T < s → f s = 0 := by
  have hsem : IsDissectingSemiring intervalSets :=
    Kallenberg.Internal.VagueConvergence.isDissectingSemiring_of_isTopologicallyDissecting
      isSetSemiring_intervalSets isTopologicallyDissecting_intervalSets
  obtain ⟨T, hT⟩ := ((Kallenberg.isSimpleOver_spec hsem).1 f hf).2.2.bddAbove
  exact ⟨T, fun s hsT => by_contra fun hfs => not_lt_of_ge (hT hfs) hsT⟩

/-- For a simple function `f` over `intervalSets`, the function `1 - e^{-f}` is a finite combination
of indicators of sets of `intervalSets`. -/
lemma exists_oneSubExpNeg_eq_sum_indicator {f : ℝ≥0 → ℝ≥0} (hf : IsSimpleOver intervalSets f) :
    ∃ (G : Finset (Set ℝ≥0)) (γ : Set ℝ≥0 → ℝ≥0∞), (∀ J ∈ G, J ∈ intervalSets) ∧
      ∀ s, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) = ∑ J ∈ G, J.indicator (fun _ => γ J) s := by
  classical
  rcases hf with ⟨F, c, hFC, hfeq⟩
  obtain ⟨G, hGC, hGdis, hGref, hGunion⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_finset_refinement isSetSemiring_intervalSets hFC
  let val : Set ℝ≥0 → ℝ≥0 := fun J => ∑ B ∈ F, if J ⊆ B then c B else 0
  let γ : Set ℝ≥0 → ℝ≥0∞ := fun J => ENNReal.oneSubExpNeg (val J : ℝ≥0∞)
  have hval : ∀ J ∈ G, ∀ s ∈ J, f s = val J := by
    intro J hJ s hs
    rw [hfeq]
    change (∑ B ∈ F, B.indicator (fun _ => c B) s) = ∑ B ∈ F, if J ⊆ B then c B else 0
    apply Finset.sum_congr rfl
    intro B hB
    by_cases hsub : J ⊆ B
    · have hsB : s ∈ B := hsub hs
      simp [hsub, hsB]
    · have hdisj : Disjoint J B := (hGref J hJ B hB).resolve_left hsub
      have hsB : s ∉ B := Set.disjoint_left.mp hdisj hs
      simp [hsub, hsB]
  refine ⟨G, γ, fun J hJ => hGC hJ, fun s => ?_⟩
  by_cases hsG : s ∈ ⋃₀ (↑G : Set (Set ℝ≥0))
  · obtain ⟨J, hJ, hsJ⟩ := hsG
    have hval_s : f s = val J := hval J hJ s hsJ
    have hsum : ∑ K ∈ G, K.indicator (fun _ => γ K) s = γ J := by
      rw [Finset.sum_eq_single J]
      · simp [hsJ]
      · intro K hK hKne
        have hdisj : Disjoint J K := hGdis hJ hK (Ne.symm hKne)
        have hsK : s ∉ K := Set.disjoint_left.mp hdisj hsJ
        simp [hsK]
      · intro hJnot
        exact absurd hJ hJnot
    rw [hval_s, hsum]
  · have hsF : s ∉ ⋃₀ (↑F : Set (Set ℝ≥0)) := by
      rwa [hGunion] at hsG
    have hfs0 : f s = 0 := by
      rw [hfeq]
      apply Finset.sum_eq_zero
      intro B hB
      have hsB : s ∉ B := fun h => hsF ⟨B, hB, h⟩
      simp [hsB]
    have hsum0 : ∑ K ∈ G, K.indicator (fun _ => γ K) s = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      have hsK : s ∉ K := fun h => hsG ⟨K, hK, h⟩
      simp [hsK]
    rw [hfs0, hsum0]
    exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero

/-- The integral over `(0, t]` of a product `Z ∑ γ_J 1_J` is the sum of the integrals of `γ_J Z`
over `(0, t] ∩ J`. -/
lemma setLIntegral_Ioc_mul_eq_sum {μ : Measure ℝ≥0} {Z g : ℝ≥0 → ℝ≥0∞} (hZ : Measurable Z)
    {D : Finset (Set ℝ≥0)} (hD : ∀ J ∈ D, MeasurableSet J) {γ : Set ℝ≥0 → ℝ≥0∞}
    (hg : ∀ s, g s = ∑ J ∈ D, J.indicator (fun _ => γ J) s) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, Z s * g s ∂μ = ∑ J ∈ D, γ J * ∫⁻ s in Set.Ioc 0 t ∩ J, Z s ∂μ := by
  simp only [hg, Finset.mul_sum]
  have hmeas (J : Set ℝ≥0) (hJ : J ∈ D) : Measurable fun s => Z s * J.indicator (fun _ => γ J) s :=
    hZ.mul (measurable_const.indicator (hD J hJ))
  rw [lintegral_finsetSum _ hmeas]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have h1 : (fun s => Z s * J.indicator (fun _ => γ J) s) = J.indicator (fun s => γ J * Z s) := by
    funext s
    by_cases hs : s ∈ J <;> simp [hs, mul_comm]
  rw [h1, setLIntegral_indicator (hD J hJ), lintegral_const_mul _ hZ, Set.inter_comm]

/-! ### The boundaries are null for a Poisson process -/

section PoissonBoundaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Ω → Measure ℝ≥0}

/-- A Poisson process with Lebesgue intensity has almost surely no point at a given time. -/
lemma ae_singleton_eq_zero_of_isPoissonProcess (hζ : IsPoissonProcess ζ lebesgueNNReal P) (b : ℝ≥0) :
    ∀ᵐ ω ∂P, ζ ω {b} = 0 := by
  have : lebesgueNNReal.IsBoundedlyFinite := Kallenberg.Internal.LevyProcesses.isBoundedlyFinite_lebesgueNNReal
  have hlaw := hζ.hasLaw_apply {b} (measurableSet_singleton b)
    (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]; exact ENNReal.zero_ne_top)
  have h0 : (lebesgueNNReal {b}).toNNReal = 0 := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]; simp
  have hmap : P.map (fun ω ↦ ζ ω {b}) = Measure.dirac (0 : ℝ≥0∞) := by
    rw [hlaw.map_eq, h0, Kallenberg.Internal.PointProcesses.poissonMeasure_zero]
    simp
  have hae : ∀ᵐ y ∂(P.map (fun ω ↦ ζ ω {b})), y = 0 := by
    rw [hmap]
    simp
  exact ae_of_ae_map (p := fun y : ℝ≥0∞ ↦ y = 0) hlaw.aemeasurable hae

/-- The sets of `intervalSets` are continuity sets of a Poisson process with Lebesgue intensity. -/
lemma intervalSets_subset_boundedContinuitySets (hζ : IsPoissonProcess ζ lebesgueNNReal P) :
    intervalSets ⊆ boundedContinuitySets ζ P := by
  intro B hB
  refine ⟨measurableSet_of_mem_intervalSets hB,
    (isTopologicallyDissecting_intervalSets.measurableSet_and_isBounded B hB).2, ?_⟩
  rcases mem_intervalSets_iff.1 hB with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
  · filter_upwards [ae_singleton_eq_zero_of_isPoissonProcess hζ b] with ω hω
    exact measure_mono_null (frontier_Iic_subset b) hω
  · by_cases hab : a < b
    · filter_upwards [ae_singleton_eq_zero_of_isPoissonProcess hζ a,
        ae_singleton_eq_zero_of_isPoissonProcess hζ b] with ω ha hb
      rw [frontier_Ioc hab]
      exact measure_union_null ha hb
    · simp [Set.Ioc_eq_empty hab]

end PoissonBoundaries

end Kallenberg.Internal.StochasticIntegrators
