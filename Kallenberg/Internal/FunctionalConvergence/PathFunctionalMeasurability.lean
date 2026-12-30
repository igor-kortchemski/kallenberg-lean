/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks

/-! # Auxiliary results

The last opposite time by rational times, and measurability of the three functionals.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Values of a càdlàg path near a time -/

/-- If an open set contains the value and the left limit of a càdlàg path at `t`, then it contains
the values at all times near `t`. -/
theorem eventually_mem_of_isOpen (x : CadlagMap I ℝ) {t : I} {U : Set ℝ} (hU : IsOpen U) (h1 : x t ∈ U)
    (h2 : Function.leftLim x t ∈ U) : ∀ᶠ s in 𝓝 t, x s ∈ U := by
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  refine ⟨(x.isCadlag.tendsto_nhdsLT_leftLim t).eventually (hU.mem_nhds h2), ?_⟩
  have h : ContinuousWithinAt x (Set.Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (x.isCadlag.isRightContinuous t)
  exact h.eventually (hU.mem_nhds h1)

/-- An upper bound of a càdlàg path on `[0, t]` is an upper bound of its left limit at `t`. -/
theorem leftLim_le_of_forall_le (x : CadlagMap I ℝ) {t : I} {c : ℝ} (h : ∀ s ≤ t, x s ≤ c) : Function.leftLim x t ≤ c := by
  rcases eq_or_neBot (𝓝[<] t) with h' | h'
  · rw [leftLim_eq_of_eq_bot _ h']
    exact h t le_rfl
  · exact le_of_tendsto (x.isCadlag.tendsto_nhdsLT_leftLim t) (eventually_nhdsWithin_of_forall fun s hs ↦ h s (le_of_lt hs))

private lemma exists_rat_mem_Ioo {a b : I} (h : a < b) : ∃ u : I, (∃ q : ℚ, (q : ℝ) = u) ∧ a < u ∧ u < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from h)
  exact ⟨⟨q, a.2.1.trans h1.le, h2.le.trans b.2.2⟩, ⟨q, rfl⟩, h1, h2⟩

private lemma exists_rat_gt {t c : I} (ht : t < c) {p : I → Prop} (h : ∀ᶠ u in 𝓝[>] t, p u) :
    ∃ u : I, (∃ q : ℚ, (q : ℝ) = u) ∧ t < u ∧ u < c ∧ p u := by
  obtain ⟨b, hb, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 h
  obtain ⟨u, hu, h1, h2⟩ := exists_rat_mem_Ioo (lt_min hb ht)
  exact ⟨u, hu, h1, h2.trans_le (min_le_right _ _), hs ⟨h1, h2.trans_le (min_le_left _ _)⟩⟩

private lemma exists_rat_lt {t c : I} (ht : c < t) {p : I → Prop} (h : ∀ᶠ u in 𝓝[<] t, p u) :
    ∃ u : I, (∃ q : ℚ, (q : ℝ) = u) ∧ c < u ∧ u < t ∧ p u := by
  obtain ⟨b, hb, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 h
  obtain ⟨u, hu, h1, h2⟩ := exists_rat_mem_Ioo (max_lt hb ht)
  exact ⟨u, hu, (le_max_right _ _).trans_lt h1, h2, hs ⟨(le_max_left _ _).trans_lt h1, h2⟩⟩

private lemma countable_rat : {t : I | ∃ q : ℚ, (q : ℝ) = t}.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

/-! ### The maximal times -/

/-- The function `x t ∨ x (t-)` is upper semicontinuous. -/
theorem upperSemicontinuous_max_leftLim (x : CadlagMap I ℝ) :
    UpperSemicontinuous fun t ↦ max (x t) (Function.leftLim x t) := by
  intro t b hb
  obtain ⟨c, h1, h2⟩ := exists_between hb
  have h := eventually_mem_of_isOpen x (t := t) (U := Set.Iio c) isOpen_Iio ((le_max_left _ _).trans_lt h1)
    ((le_max_right _ _).trans_lt h1)
  filter_upwards [h.eventually_nhds] with s hs
  refine lt_of_le_of_lt (max_le (le_of_lt hs.self_of_nhds) ?_) h2
  rcases eq_or_neBot (𝓝[<] s) with h' | h'
  · rw [leftLim_eq_of_eq_bot _ h']
    exact le_of_lt hs.self_of_nhds
  · refine le_of_tendsto (x.isCadlag.tendsto_nhdsLT_leftLim s) ?_
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with u hu using le_of_lt hu

/-- The function `x t ∨ x (t-)` attains its maximum on `[0, r]`. -/
theorem exists_forall_le_max_leftLim (x : CadlagMap I ℝ) (r : I) :
    ∃ t ≤ r, ∀ s ≤ r, max (x s) (Function.leftLim x s) ≤ max (x t) (Function.leftLim x t) := by
  obtain ⟨t, ht, h⟩ := UpperSemicontinuousOn.exists_isMaxOn (s := Set.Iic r) ⟨r, le_rfl⟩ isClosed_Iic.isCompact
    ((upperSemicontinuous_max_leftLim x).upperSemicontinuousOn _)
  exact ⟨t, ht, fun s hs ↦ h hs⟩

/-- The function `x t ∨ x (t-)` is bounded by the supremum of `x`. -/
theorem max_leftLim_le_iSup (x : CadlagMap I ℝ) (t : I) : max (x t) (Function.leftLim x t) ≤ ⨆ s, x s := by
  have h : ∀ s, x s ≤ ⨆ s, x s := le_ciSup (isBounded_range_cadlagMap x).bddAbove
  exact max_le (h t) (leftLim_le_of_forall_le x fun s _ ↦ h s)

/-- The functions `x t ∨ x (t-)` and `x` have the same supremum. -/
theorem iSup_max_leftLim_eq_iSup (x : CadlagMap I ℝ) : (⨆ t, max (x t) (Function.leftLim x t)) = ⨆ t, x t := by
  refine le_antisymm (ciSup_le (max_leftLim_le_iSup x)) (ciSup_mono ⟨⨆ s, x s, ?_⟩ fun t ↦ le_max_left _ _)
  rintro _ ⟨t, rfl⟩
  exact max_leftLim_le_iSup x t

/-- The function `x t ∨ x (t-)` attains its supremum. -/
theorem exists_eq_iSup_max_leftLim (x : CadlagMap I ℝ) :
    ∃ t, max (x t) (Function.leftLim x t) = ⨆ s, max (x s) (Function.leftLim x s) := by
  obtain ⟨t, -, h⟩ := exists_forall_le_max_leftLim x 1
  refine ⟨t, le_antisymm ?_ (ciSup_le fun s ↦ h s s.2.2)⟩
  rw [iSup_max_leftLim_eq_iSup]
  exact max_leftLim_le_iSup x t

/-- The set of the times where `x t ∨ x (t-)` is the supremum of `x` is closed. -/
theorem isClosed_maximumTimes (x : CadlagMap I ℝ) :
    IsClosed {t : I | max (x t) (Function.leftLim x t) = ⨆ s, x s} := by
  convert (upperSemicontinuous_max_leftLim x).isClosed_preimage (⨆ s, x s) using 1
  ext t
  exact ⟨fun h ↦ ge_of_eq h, fun h ↦ le_antisymm (max_leftLim_le_iSup x t) h⟩

/-- Used for [kallenberg2021], Lemma 22.12: the first time of the maximum is a time of the maximum.
-/
theorem firstMaximumTime_mem (x : CadlagMap I ℝ) :
    x.firstMaximumTime ∈ ((↑) '' {t : I | max (x t) (Function.leftLim x t) = ⨆ s, x s} : Set ℝ) := by
  refine ((isClosed_maximumTimes x).isCompact.image continuous_subtype_val).sInf_mem ?_
  obtain ⟨t, ht⟩ := exists_eq_iSup_max_leftLim x
  exact ⟨t, t, ht.trans (iSup_max_leftLim_eq_iSup x), rfl⟩

/-- The first time of the maximum is at most every time of the maximum. -/
theorem firstMaximumTime_le (x : CadlagMap I ℝ) {t : I} (ht : max (x t) (Function.leftLim x t) = ⨆ s, x s) :
    x.firstMaximumTime ≤ t :=
  csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact s.2.1⟩ ⟨t, ht, rfl⟩

/-! ### The last opposite time -/

/-- A subset of `[0, 1]`, seen in `ℝ`, is bounded above. -/
theorem bddAbove_image_unitInterval (S : Set I) : BddAbove ((↑) '' S : Set ℝ) :=
  ⟨1, by rintro _ ⟨t, -, rfl⟩; exact t.2.2⟩

/-- The supremum in `ℝ` of a subset of `[0, 1]` is nonnegative. -/
theorem sSup_image_unitInterval_nonneg (S : Set I) : 0 ≤ sSup ((↑) '' S : Set ℝ) :=
  Real.sSup_nonneg (by rintro _ ⟨t, -, rfl⟩; exact t.2.1)

/-- The supremum in `ℝ` of a subset of `[0, 1]` is at most `1`. -/
theorem sSup_image_unitInterval_le_one (S : Set I) : sSup ((↑) '' S : Set ℝ) ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨t, -, rfl⟩; exact t.2.2) zero_le_one

private lemma le_sSup_rat (x : CadlagMap I ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) {t : I}
    (ht : x t * c ≤ 0 ∨ Function.leftLim x t * c ≤ 0) :
    (t : ℝ) ≤ sSup ((↑) '' {t : I | (∃ q : ℚ, (q : ℝ) = t) ∧ x t * c < ε}) := by
  have hU : IsOpen {v : ℝ | v * c < ε} := isOpen_lt (by fun_prop) continuous_const
  rcases ht with ht | ht
  · rcases eq_or_lt_of_le (show t ≤ 1 from t.2.2) with rfl | hlt
    · exact le_csSup (bddAbove_image_unitInterval _) ⟨1, ⟨⟨1, by simp⟩, ht.trans_lt hε⟩, rfl⟩
    · have h := (x.isCadlag.isRightContinuous t).eventually (hU.mem_nhds (show x t * c < ε from ht.trans_lt hε))
      obtain ⟨u, hu, h2, -, h3⟩ := exists_rat_gt hlt h
      exact (show (t : ℝ) ≤ u from h2.le).trans (le_csSup (bddAbove_image_unitInterval _) ⟨u, ⟨hu, h3⟩, rfl⟩)
  · by_contra! hlt
    have h := (x.isCadlag.tendsto_nhdsLT_leftLim t).eventually
      (hU.mem_nhds (show Function.leftLim x t * c < ε from ht.trans_lt hε))
    obtain ⟨u, hu, h2, -, h3⟩ := exists_rat_lt (c := ⟨_, sSup_image_unitInterval_nonneg _, sSup_image_unitInterval_le_one _⟩) (t := t) hlt h
    have h4 : (u : ℝ) ≤ sSup ((↑) '' {t : I | (∃ q : ℚ, (q : ℝ) = t) ∧ x t * c < ε}) :=
      le_csSup (bddAbove_image_unitInterval _) ⟨u, ⟨hu, h3⟩, rfl⟩
    exact absurd h4 (not_le.2 h2)

/-- [kallenberg2021], before Lemma 22.12: the last opposite time can be computed from the values at
rational times, and for a continuous path the left limits can be omitted. -/
theorem lastOppositeTime_eq_iInf_sSup_and_eq_of_continuous (x : CadlagMap I ℝ) :
    x.lastOppositeTime = ⨅ j : ℕ, sSup ((↑) '' {t : I | (∃ q : ℚ, (q : ℝ) = t) ∧ x t * x 1 < 1 / ((j : ℝ) + 1)}) ∧
      (Continuous x → x.lastOppositeTime = sSup ((↑) '' {t : I | x t * x 1 ≤ 0})) := by
  constructor
  · set Q : ℕ → Set I := fun j ↦ {t : I | (∃ q : ℚ, (q : ℝ) = t) ∧ x t * x 1 < 1 / ((j : ℝ) + 1)} with hQ
    change x.lastOppositeTime = ⨅ j : ℕ, sSup ((↑) '' Q j : Set ℝ)
    have hbdd : BddBelow (Set.range fun j : ℕ ↦ sSup ((↑) '' Q j : Set ℝ)) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact sSup_image_unitInterval_nonneg _⟩
    apply le_antisymm
    · refine le_ciInf fun j ↦ Real.sSup_le ?_ (sSup_image_unitInterval_nonneg _)
      rintro _ ⟨t, ht, rfl⟩
      exact le_sSup_rat x (x 1) Nat.one_div_pos_of_nat ht
    · by_contra! hlt
      set s : ℝ := ⨅ j : ℕ, sSup ((↑) '' Q j : Set ℝ) with hs
      have hT0 : 0 ≤ x.lastOppositeTime := sSup_image_unitInterval_nonneg _
      have hs0 : 0 < s := hT0.trans_lt hlt
      have hs1 : s ≤ 1 := (ciInf_le hbdd 0).trans (sSup_image_unitInterval_le_one _)
      let u : I := ⟨s, hs0.le, hs1⟩
      have hu : ¬ (x u * x 1 ≤ 0 ∨ Function.leftLim x u * x 1 ≤ 0) := fun h ↦
        absurd (le_csSup (bddAbove_image_unitInterval _) ⟨u, h, rfl⟩ : s ≤ x.lastOppositeTime) (not_le.2 hlt)
      push Not at hu
      obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hu.1 hu.2)
      have hU : IsOpen {v : ℝ | ε < v * x 1} := isOpen_lt continuous_const (by fun_prop)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (eventually_mem_of_isOpen x (t := u) hU (hε.trans_le (min_le_left _ _)) (hε.trans_le (min_le_right _ _)))
      obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt (show (⨅ j : ℕ, sSup ((↑) '' Q j : Set ℝ)) < s + δ by linarith)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε0
      have hanti : ∀ {m n : ℕ}, m ≤ n → Q n ⊆ Q m := fun hmn t ht ↦
        ⟨ht.1, ht.2.trans_le (Nat.one_div_le_one_div hmn)⟩
      have hsn : s ≤ sSup ((↑) '' Q (max j k) : Set ℝ) := ciInf_le hbdd _
      have hne : ((↑) '' Q (max j k) : Set ℝ).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hsn
        linarith
      obtain ⟨_, ⟨q, hq, rfl⟩, hq1⟩ := exists_lt_of_lt_csSup hne (show s - δ < _ by linarith)
      have hq2 : (q : ℝ) < s + δ := (le_csSup (bddAbove_image_unitInterval _) ⟨q, hanti (le_max_left j k) hq, rfl⟩).trans_lt hj
      have h1 : ε < x q * x 1 := hball (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> simp only [u] <;> linarith)
      exact lt_irrefl _ (h1.trans ((hanti (le_max_right j k) hq).2.trans hk))
  · intro hx
    have h : ∀ t, Function.leftLim x t = x t := fun t ↦ hx.continuousWithinAt.leftLim_eq
    simp only [CadlagMap.lastOppositeTime, h, or_self]

/-! ### Measurability -/

private lemma measurable_evalAt (t : I) : Measurable fun x : CadlagMap I ℝ ↦ x t :=
  measurable_cadlagMap_iff.1 measurable_id t

/-- The evaluation of a real càdlàg path on `[0, 1]` is jointly measurable in the time and the path.
-/
theorem measurable_cadlagMap_eval_prod : Measurable fun p : I × CadlagMap I ℝ ↦ p.2 p.1 := by
  let g : ℕ → ℕ → I := fun n k ↦ Set.projIcc 0 1 zero_le_one (((k : ℝ) + 1) / ((n : ℝ) + 1))
  let a : ℕ → I → ℕ := fun n t ↦ ⌊((n : ℝ) + 1) * t⌋₊
  refine measurable_of_tendsto_metrizable (f := fun n p ↦ p.2 (g n (a n p.1))) (fun n ↦ ?_) (tendsto_pi_nhds.2 ?_)
  · have h1 : Measurable fun q : ℕ × CadlagMap I ℝ ↦ q.2 (g n q.1) :=
      measurable_from_prod_countable_right fun k ↦ measurable_evalAt (g n k)
    have h2 : Measurable (a n) := Nat.measurable_floor.comp (measurable_subtype_coe.const_mul _)
    exact h1.comp ((h2.comp measurable_fst).prodMk measurable_snd)
  · rintro ⟨t, x⟩
    have hc : ContinuousWithinAt x (Set.Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (x.isCadlag.isRightContinuous t)
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
    · have h : Tendsto (fun n : ℕ ↦ ((a n t : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n ↦ ?_) fun n ↦ ?_
        · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          change (t : ℝ) ≤ _
          rw [le_div_iff₀ hn, mul_comm]
          exact (Nat.lt_floor_add_one _).le
        · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          change _ ≤ (t : ℝ) + 1 / ((n : ℝ) + 1)
          rw [div_le_iff₀ hn, add_mul, one_div_mul_cancel hn.ne', mul_comm (t : ℝ)]
          have := Nat.floor_le (mul_nonneg hn.le t.2.1)
          simp only [a]
          linarith
      have h3 := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt.tendsto.comp h
      rwa [Set.projIcc_val] at h3
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h : (t : ℝ) ≤ ((a n t : ℝ) + 1) / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hn, mul_comm]
        exact (Nat.lt_floor_add_one _).le
      have h3 := Set.monotone_projIcc (zero_le_one (α := ℝ)) h
      rwa [Set.projIcc_val] at h3

private lemma measurable_positiveTime : Measurable CadlagMap.positiveTime := by
  have h : MeasurableSet {p : I × CadlagMap I ℝ | 0 < p.2 p.1} :=
    measurableSet_lt measurable_const measurable_cadlagMap_eval_prod
  exact (measurable_measure_prodMk_right (μ := (volume : Measure I)) h).ennreal_toReal

private lemma exists_rat_or_eq_lt (x : CadlagMap I ℝ) {t r : I} (htr : t ≤ r) {b : ℝ}
    (hb : b < max (x t) (Function.leftLim x t)) :
    ∃ u : I, ((∃ q : ℚ, (q : ℝ) = u) ∨ u = r) ∧ u ≤ r ∧ b < x u := by
  have key : b < x t → ∃ u : I, ((∃ q : ℚ, (q : ℝ) = u) ∨ u = r) ∧ u ≤ r ∧ b < x u := by
    intro h
    rcases eq_or_lt_of_le htr with rfl | hlt
    · exact ⟨t, .inr rfl, le_rfl, h⟩
    · obtain ⟨u, hu, -, h2, h3⟩ := exists_rat_gt hlt ((x.isCadlag.isRightContinuous t).eventually (lt_mem_nhds h))
      exact ⟨u, .inl hu, h2.le, h3⟩
  rcases lt_max_iff.1 hb with h | h
  · exact key h
  · rcases eq_or_lt_of_le (show 0 ≤ t from t.2.1) with rfl | hlt
    · rw [leftLim_eq_of_isBot fun s ↦ s.2.1] at h
      exact key h
    · obtain ⟨u, hu, -, h2, h3⟩ := exists_rat_lt hlt ((x.isCadlag.tendsto_nhdsLT_leftLim t).eventually (lt_mem_nhds h))
      exact ⟨u, .inl hu, h2.le.trans htr, h3⟩

private lemma firstMaximumTime_le_iff (x : CadlagMap I ℝ) (r : I) :
    x.firstMaximumTime ≤ r ↔ ∀ s ∈ {t : I | ∃ q : ℚ, (q : ℝ) = t}, ∀ n : ℕ,
      ∃ u ∈ {t : I | ∃ q : ℚ, (q : ℝ) = t} ∪ {r}, u ≤ r ∧ x s - 1 / ((n : ℝ) + 1) < x u := by
  constructor
  · intro h s _ n
    obtain ⟨t, ht, hte⟩ := firstMaximumTime_mem x
    have htr : t ≤ r := by rw [← hte] at h; exact h
    have hb : x s - 1 / ((n : ℝ) + 1) < max (x t) (Function.leftLim x t) := by
      rw [show max (x t) (Function.leftLim x t) = ⨆ s, x s from ht]
      have h1 : x s ≤ ⨆ s, x s := le_ciSup (isBounded_range_cadlagMap x).bddAbove s
      have h2 : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
    exact exists_rat_or_eq_lt x htr hb
  · intro h
    obtain ⟨t, htr, ht⟩ := exists_forall_le_max_leftLim x r
    have h1 : ∀ s ∈ {t : I | ∃ q : ℚ, (q : ℝ) = t}, x s ≤ max (x t) (Function.leftLim x t) := by
      intro s hs
      by_contra! hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨u, -, hur, hu⟩ := h s hs n
      have := (le_max_left _ _).trans (ht u hur)
      linarith
    have h2 : ∀ s, x s ≤ max (x t) (Function.leftLim x t) := by
      intro s
      by_contra! hlt
      rcases eq_or_lt_of_le (show s ≤ 1 from s.2.2) with rfl | hs
      · exact absurd (h1 1 ⟨1, by simp⟩) (not_le.2 hlt)
      · obtain ⟨u, hu, -, -, h3⟩ := exists_rat_gt hs ((x.isCadlag.isRightContinuous s).eventually (lt_mem_nhds hlt))
        exact absurd (h1 u hu) (not_le.2 h3)
    exact (firstMaximumTime_le x (le_antisymm (max_leftLim_le_iSup x t) (ciSup_le h2))).trans htr

private lemma measurable_firstMaximumTime : Measurable CadlagMap.firstMaximumTime := by
  refine measurable_of_Iic fun r ↦ ?_
  have hmem : ∀ x : CadlagMap I ℝ, 0 ≤ x.firstMaximumTime ∧ x.firstMaximumTime ≤ 1 := by
    intro x
    obtain ⟨t, -, ht⟩ := firstMaximumTime_mem x
    rw [← ht]
    exact t.2
  rcases lt_or_ge r 0 with hr | hr
  · convert MeasurableSet.empty
    ext x
    simpa using hr.trans_le (hmem x).1
  rcases lt_or_ge 1 r with hr1 | hr1
  · convert MeasurableSet.univ
    ext x
    simpa using (hmem x).2.trans hr1.le
  let ρ : I := ⟨r, hr, hr1⟩
  have h : CadlagMap.firstMaximumTime ⁻¹' Set.Iic r = ⋂ s ∈ {t : I | ∃ q : ℚ, (q : ℝ) = t}, ⋂ n : ℕ,
      ⋃ u ∈ {t : I | ∃ q : ℚ, (q : ℝ) = t} ∪ {ρ}, {x : CadlagMap I ℝ | u ≤ ρ ∧ x s - 1 / ((n : ℝ) + 1) < x u} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
    exact firstMaximumTime_le_iff x ρ
  rw [h]
  refine MeasurableSet.biInter countable_rat fun s _ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.biUnion (countable_rat.union (Set.countable_singleton _)) fun u _ ↦ ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_lt ((measurable_evalAt s).sub_const _) (measurable_evalAt u))

private lemma measurable_lastOppositeTime : Measurable CadlagMap.lastOppositeTime := by
  classical
  have : Countable {t : I | ∃ q : ℚ, (q : ℝ) = t} := countable_rat.to_subtype
  have h0 : Nonempty {t : I | ∃ q : ℚ, (q : ℝ) = t} := ⟨⟨0, 0, by simp⟩⟩
  have h : CadlagMap.lastOppositeTime = fun x : CadlagMap I ℝ ↦ ⨅ j : ℕ, ⨆ s : {t : I | ∃ q : ℚ, (q : ℝ) = t},
      if x s * x 1 < 1 / ((j : ℝ) + 1) then ((s : I) : ℝ) else 0 := by
    ext x
    rw [(lastOppositeTime_eq_iInf_sSup_and_eq_of_continuous x).1]
    congr 1
    ext j
    have hb : BddAbove (Set.range fun s : {t : I | ∃ q : ℚ, (q : ℝ) = t} ↦
        if x s * x 1 < 1 / ((j : ℝ) + 1) then ((s : I) : ℝ) else 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      dsimp only
      split_ifs
      exacts [s.1.2.2, zero_le_one]
    apply le_antisymm
    · refine Real.sSup_le ?_ (Real.iSup_nonneg fun s ↦ ?_)
      · rintro _ ⟨t, ht, rfl⟩
        have := le_ciSup hb ⟨t, ht.1⟩
        simpa only [ite_eq_left ht.2] using this
      · split_ifs
        exacts [s.1.2.1, le_rfl]
    · refine ciSup_le fun s ↦ ?_
      split_ifs with hs
      · exact le_csSup (bddAbove_image_unitInterval _) ⟨s, ⟨s.2, hs⟩, rfl⟩
      · exact sSup_image_unitInterval_nonneg _
  rw [h]
  refine Measurable.iInf fun j ↦ Measurable.iSup fun s ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt ((measurable_evalAt s).mul (measurable_evalAt 1)) measurable_const

/-- [kallenberg2021], Lemma 22.12, measurability: the time spent in `(0, ∞)`, the first time of the
maximum and the last opposite time are measurable for the σ-field of the evaluations. -/
theorem measurable_positiveTime_and_firstMaximumTime_and_lastOppositeTime :
    Measurable CadlagMap.positiveTime ∧ Measurable CadlagMap.firstMaximumTime ∧ Measurable CadlagMap.lastOppositeTime :=
  ⟨measurable_positiveTime, measurable_firstMaximumTime, measurable_lastOppositeTime⟩

end Kallenberg.Internal.FunctionalConvergence
