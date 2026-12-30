/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Discounted.Hazard
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Auxiliary results: Theorem 10.24

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Discounted

/-! ### Measurability and basic facts for càdlàg paths -/

/-! ### Atoms and summability of the atom masses -/

section Atoms

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

omit [IsFiniteMeasure a] in
private lemma node_measure_singleton_eq_zero_of_notMem_atoms {s : ℝ≥0}
    (hs : s ∉ Measure.atoms a) : a {s} = 0 := by
  exact nonpos_iff_eq_zero.mp (le_of_not_gt hs)

private lemma node_tsum_measure_singleton_eq :
    (∑' s : ℝ≥0, a {s}) = a (Measure.atoms a) := by
  have hcount := countable_atoms a
  have hfib : (∑' b : (Measure.atoms a : Set ℝ≥0), a {↑b}) = a (Measure.atoms a) := by
    simpa using MeasureTheory.tsum_measure_preimage_singleton (μ := a) hcount
      (f := id) (fun y _ => measurableSet_singleton y)
  rw [← hfib]
  rw [tsum_subtype (Measure.atoms a) (fun s : ℝ≥0 => a {s})]
  refine tsum_congr fun s => ?_
  by_cases hs : s ∈ Measure.atoms a
  · simp [Set.indicator_of_mem hs]
  · have h0 : a {s} = 0 := node_measure_singleton_eq_zero_of_notMem_atoms hs
    simp [Set.indicator_of_notMem hs, h0]

private lemma node_summable_atoms_toReal :
    Summable (fun s : ℝ≥0 => (a {s}).toReal) := by
  have htsum : (∑' s : ℝ≥0, a {s}) ≠ ∞ := by
    rw [node_tsum_measure_singleton_eq]
    exact measure_ne_top a _
  exact ENNReal.summable_toReal htsum

private lemma node_multipliable_one_sub_atoms (S : Set ℝ≥0) :
    Multipliable (fun s : S => 1 - (a {(s : ℝ≥0)}).toReal) := by
  have hsum : Summable (fun s : S => (a {(s : ℝ≥0)}).toReal) :=
    (node_summable_atoms_toReal (a := a)).comp_injective Subtype.coe_injective
  have hsum_neg : Summable (fun s : S => -((a {(s : ℝ≥0)}).toReal)) := hsum.neg
  have := Real.multipliable_one_add_of_summable hsum_neg
  simpa [sub_eq_add_neg] using this

end Atoms

/-! ### The distribution function of a diffuse finite measure -/

section DiffuseCdf

/-- The distribution function `s ↦ b (0, s]` of a finite measure `b` on `ℝ≥0`. -/
private noncomputable def nodeCdf (b : Measure ℝ≥0) (s : ℝ≥0) : ℝ :=
  (b (Set.Ioc 0 s)).toReal

private lemma nodeCdf_mono (b : Measure ℝ≥0) [IsFiniteMeasure b] : Monotone (nodeCdf b) := by
  intro s t hst
  dsimp [nodeCdf]
  have h : b (Set.Ioc 0 s) ≤ b (Set.Ioc 0 t) :=
    measure_mono (Set.Ioc_subset_Ioc_right hst)
  exact ENNReal.toReal_mono (measure_ne_top b _) h

private lemma nodeCdf_zero (b : Measure ℝ≥0) : nodeCdf b 0 = 0 := by
  simp [nodeCdf]

private lemma nodeCdf_nonneg (b : Measure ℝ≥0) [IsFiniteMeasure b] (s : ℝ≥0) :
    0 ≤ nodeCdf b s :=
  ENNReal.toReal_nonneg

private lemma nodeCdf_le_univ (b : Measure ℝ≥0) [IsFiniteMeasure b] (s : ℝ≥0) :
    nodeCdf b s ≤ (b Set.univ).toReal := by
  dsimp [nodeCdf]
  exact ENNReal.toReal_mono (measure_ne_top b _) (measure_mono (Set.subset_univ _))

/-- If `f : ℝ≥0 → ℝ` is monotone, a sequence strictly above `x` tending to `x` and along
which `f` tends to `f x`, then `f` is right-continuous at `x` within `(x, ∞)`. -/
private lemma node_tendsto_nhdsGT_of_monotone {f : ℝ≥0 → ℝ} (hf : Monotone f) {x : ℝ≥0}
    {u : ℕ → ℝ≥0} (hu_gt : ∀ n, x < u n)
    (hf_lim : Tendsto (f ∘ u) atTop (𝓝 (f x))) :
    Tendsto f (𝓝[>] x) (𝓝 (f x)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lt_of_lt_of_le ha (hf hy.le)
  · intro b hb
    have hev : ∀ᶠ n : ℕ in atTop, f (u n) < b := (tendsto_order.1 hf_lim).2 b hb
    obtain ⟨N, hN⟩ := hev.exists
    filter_upwards [Ioo_mem_nhdsGT (hu_gt N)] with y hy
    exact (hf hy.2.le).trans_lt hN

/-- If `f : ℝ≥0 → ℝ` is monotone, a sequence strictly below `x` tending to `x` and along
which `f` tends to `f x`, then `f` is left-continuous at `x` within `(-∞, x)`. -/
private lemma node_tendsto_nhdsLT_of_monotone {f : ℝ≥0 → ℝ} (hf : Monotone f) {x : ℝ≥0}
    {v : ℕ → ℝ≥0} (hv_lt : ∀ n, v n < x)
    (hf_lim : Tendsto (f ∘ v) atTop (𝓝 (f x))) :
    Tendsto f (𝓝[<] x) (𝓝 (f x)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hev : ∀ᶠ n : ℕ in atTop, a < f (v n) := (tendsto_order.1 hf_lim).1 a ha
    obtain ⟨N, hN⟩ := hev.exists
    filter_upwards [Ioo_mem_nhdsLT (hv_lt N)] with y hy
    exact hN.trans_le (hf hy.1.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf hy.le).trans_lt hb

/-- The distribution function of a finite measure without atoms is right-continuous. -/
private lemma nodeCdf_tendsto_nhdsGT (b : Measure ℝ≥0) [IsFiniteMeasure b] (x : ℝ≥0) :
    Tendsto (nodeCdf b) (𝓝[>] x) (𝓝 (nodeCdf b x)) := by
  have hmono := nodeCdf_mono b
  let u : ℕ → ℝ≥0 := fun n => x + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hu_gt : ∀ n, x < u n := by
    intro n
    dsimp [u]
    have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    exact lt_add_of_pos_right x hpos
  have hu_cdf : Tendsto (nodeCdf b ∘ u) atTop (𝓝 (nodeCdf b x)) := by
    have hanti : Antitone (fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n)) := by
      intro m n hmn y hy
      refine ⟨hy.1, hy.2.trans ?_⟩
      have hle : (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 / ((m : ℝ≥0) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.succ_le_succ hmn
      exact add_le_add_right hle x
    have hinter : (⋂ n : ℕ, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioc (0 : ℝ≥0) x := by
      ext y
      simp only [Set.mem_iInter, Set.mem_Ioc]
      constructor
      · rintro hy
        refine ⟨(hy 0).1, ?_⟩
        by_contra hlt
        push Not at hlt
        have hlim : Tendsto u atTop (𝓝 x) := by
          have hlim_inv : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [u] using tendsto_const_nhds.add hlim_inv
        have hev : ∀ᶠ n : ℕ in atTop, u n < y := (tendsto_order.1 hlim).2 y hlt
        obtain ⟨N, hN⟩ := hev.exists
        exact (lt_irrefl (u N)) (lt_of_lt_of_le hN (hy N).2)
      · rintro ⟨hy0, hyx⟩ n
        exact ⟨hy0, hyx.trans (hu_gt n).le⟩
    have hmeas : Tendsto (fun n : ℕ => b (Set.Ioc (0 : ℝ≥0) (u n))) atTop
        (𝓝 (b (Set.Ioc (0 : ℝ≥0) x))) := by
      have h := tendsto_measure_iInter_atTop (μ := b)
        (s := fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n))
        (fun n => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top b _⟩
      simpa [hinter, Function.comp_def] using h
    have hreal : Tendsto (fun n : ℕ => (b (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
        (𝓝 ((b (Set.Ioc (0 : ℝ≥0) x)).toReal)) :=
      (ENNReal.tendsto_toReal (measure_ne_top b _)).comp hmeas
    simpa [Function.comp_def, nodeCdf] using hreal
  exact node_tendsto_nhdsGT_of_monotone hmono hu_gt hu_cdf

/-- The distribution function of a finite measure without atoms is left-continuous. -/
private lemma nodeCdf_tendsto_nhdsLT (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) (x : ℝ≥0) :
    Tendsto (nodeCdf b) (𝓝[<] x) (𝓝 (nodeCdf b x)) := by
  have hmono := nodeCdf_mono b
  by_cases hx : x = 0
  · subst x
    have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      rw [nhdsLT_eq_bot_iff]
      exact Or.inl (fun y => by positivity)
    rw [hbot]
    exact tendsto_bot
  · have hx_pos : 0 < x := lt_of_le_of_ne (by positivity) (Ne.symm hx)
    let v : ℕ → ℝ≥0 := fun n => x - x / ((n : ℝ≥0) + 1)
    have hv_lt : ∀ n, v n < x := by
      intro n
      dsimp [v]
      apply tsub_lt_self hx_pos
      positivity
    have hv_cdf : Tendsto (nodeCdf b ∘ v) atTop (𝓝 (nodeCdf b x)) := by
      have hmono_inc : Monotone (fun n : ℕ => Set.Ioc (0 : ℝ≥0) (v n)) := by
        intro m n hmn y hy
        refine ⟨hy.1, hy.2.trans ?_⟩
        dsimp [v]
        have hle : x / ((n : ℝ≥0) + 1) ≤ x / ((m : ℝ≥0) + 1) := by
          apply div_le_div_of_nonneg_left hx_pos.le (by positivity)
          exact_mod_cast Nat.succ_le_succ hmn
        exact tsub_le_tsub_left hle x
      have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (v n)) =
          Set.Ioc (0 : ℝ≥0) x \ {x} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hy0, hyn⟩
          have hvy : v n < x := hv_lt n
          exact ⟨⟨hy0, (hyn.trans_lt hvy).le⟩, (hyn.trans_lt hvy).ne⟩
        · rintro ⟨⟨hy0, hyx⟩, hyne⟩
          have hyx' : y < x := lt_of_le_of_ne hyx hyne
          have hratio : 0 < (x - y) / x := div_pos (tsub_pos_of_lt hyx') hx_pos
          have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0) / ((n : ℝ≥0) + 1) < (x - y) / x :=
            tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hratio)
          obtain ⟨n, hn⟩ := hev.exists
          refine ⟨n, hy0, ?_⟩
          dsimp [v]
          have hle_x : x / ((n : ℝ≥0) + 1) ≤ x := by
            rw [div_le_iff₀ (by positivity)]
            calc x = x * 1 := (mul_one x).symm
              _ ≤ x * ((n : ℝ≥0) + 1) := by
                gcongr
                exact le_add_of_nonneg_left (by positivity)
          rw [le_tsub_iff_left hle_x]
          have hmul : x * ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) < x * ((x - y) / x) :=
            mul_lt_mul_of_pos_left hn hx_pos
          rw [mul_one_div, mul_div_cancel₀ _ hx] at hmul
          have hsum : x / ((n : ℝ≥0) + 1) + y < (x - y) + y := add_lt_add_left hmul y
          have hsum' : x / ((n : ℝ≥0) + 1) + y < x := by
            simpa [tsub_add_cancel_of_le hyx'.le] using hsum
          exact hsum'.le
      have hmeas_union : Tendsto (fun n : ℕ => b (Set.Ioc (0 : ℝ≥0) (v n))) atTop
          (𝓝 (b (Set.Ioc (0 : ℝ≥0) x \ {x}))) := by
        have h := tendsto_measure_iUnion_atTop (μ := b)
          (s := fun n : ℕ => Set.Ioc (0 : ℝ≥0) (v n)) hmono_inc
        simpa [hunion, Function.comp_def] using h
      have hnull : b (Set.Ioc (0 : ℝ≥0) x \ {x}) = b (Set.Ioc (0 : ℝ≥0) x) := by
        have hdiff : Set.Ioc (0 : ℝ≥0) x = (Set.Ioc (0 : ℝ≥0) x \ {x}) ∪ {x} := by
          ext y
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Ioc]
          constructor
          · intro hy
            by_cases hyx : y = x
            · exact Or.inr hyx
            · exact Or.inl ⟨hy, hyx⟩
          · rintro (⟨hy, _⟩ | rfl)
            · exact hy
            · exact ⟨hx_pos, le_rfl⟩
        have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) x \ {x}) {x} := by
          rw [Set.disjoint_left]
          intro y hy hyx
          exact hy.2 hyx
        have hval := measure_union (μ := b) hdisj (measurableSet_singleton x)
        rw [← hdiff, hb x, add_zero] at hval
        exact hval.symm
      have hlim : Tendsto (fun n : ℕ => (b (Set.Ioc (0 : ℝ≥0) (v n))).toReal) atTop
          (𝓝 ((b (Set.Ioc (0 : ℝ≥0) x)).toReal)) := by
        have h := (ENNReal.tendsto_toReal (measure_ne_top b _)).comp hmeas_union
        rwa [hnull] at h
      simpa [Function.comp_def, nodeCdf] using hlim
    exact node_tendsto_nhdsLT_of_monotone hmono hv_lt hv_cdf

private lemma node_measure_Ioc_sub (b : Measure ℝ≥0) [IsFiniteMeasure b] {r t : ℝ≥0}
    (hrt : r ≤ t) :
    b (Set.Ioc r t) = b (Set.Ioc 0 t) - b (Set.Ioc 0 r) := by
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) r) (Set.Ioc r t) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    exact not_lt_of_ge hs1.2 hs2.1
  have hunion : Set.Ioc (0 : ℝ≥0) r ∪ Set.Ioc r t = Set.Ioc (0 : ℝ≥0) t := by
    ext s
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (⟨h0, hsr⟩ | ⟨hrs, hst⟩)
      · exact ⟨h0, hsr.trans hrt⟩
      · exact ⟨bot_le.trans_lt hrs, hst⟩
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs.1, hsr⟩
      · exact Or.inr ⟨lt_of_not_ge hsr, hs.2⟩
  have hsum : b (Set.Ioc 0 r) + b (Set.Ioc r t) = b (Set.Ioc 0 t) := by
    rw [← measure_union hdisj measurableSet_Ioc, hunion]
  exact (ENNReal.sub_eq_of_eq_add_rev' (measure_ne_top b _) hsum.symm).symm

/-- For a diffuse finite measure `b`, the measure of `{s ∈ (0, t] : y ≤ b (0, s]}` is
`(b (0, t] - y)⁺`. -/
private lemma nodeCdf_superlevel_measure (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) (t : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    b (Set.Ioc 0 t ∩ {s : ℝ≥0 | y ≤ nodeCdf b s}) =
      ENNReal.ofReal (max (nodeCdf b t - y) 0) := by
  have hmono := nodeCdf_mono b
  by_cases hyt : nodeCdf b t < y
  · have hempty : Set.Ioc (0 : ℝ≥0) t ∩ {s : ℝ≥0 | y ≤ nodeCdf b s} = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false]
      constructor
      · intro hs
        rcases hs with ⟨⟨h0, hst⟩, hsy⟩
        rw [Set.mem_ofPred_eq] at hsy
        have : nodeCdf b s ≤ nodeCdf b t := hmono hst
        linarith
      · intro hs
        exact False.elim hs
    rw [hempty, measure_empty, max_eq_right (by linarith : nodeCdf b t - y ≤ 0),
      ENNReal.ofReal_zero]
  · push Not at hyt
    let T : Set ℝ≥0 := {s : ℝ≥0 | y ≤ nodeCdf b s}
    have hT_nonempty : T.Nonempty := ⟨t, hyt⟩
    let r : ℝ≥0 := sInf T
    have hrt : r ≤ t := csInf_le' hyt
    have hnotT : ∀ s < r, ¬ y ≤ nodeCdf b s := by
      intro s hsr hy_s
      have hr_le : r ≤ s := csInf_le' (show s ∈ T from hy_s)
      exact not_lt_of_ge hr_le hsr
    have hmem_gt : ∀ s, r < s → y ≤ nodeCdf b s := by
      intro s hsr
      obtain ⟨u, huT, hus⟩ := exists_lt_of_csInf_lt hT_nonempty hsr
      exact huT.trans (hmono hus.le)
    have hBr_ge : y ≤ nodeCdf b r := by
      by_contra hlt
      push Not at hlt
      have hgt : (𝓝[>] r).NeBot := nhdsGT_neBot_of_exists_gt ⟨r + 1, lt_add_one r⟩
      have hev : ∀ᶠ s in 𝓝[>] r, nodeCdf b s < y :=
        (tendsto_order.1 (nodeCdf_tendsto_nhdsGT b r)).2 y hlt
      obtain ⟨s, hs_lt, hsr⟩ := (hev.and self_mem_nhdsWithin).exists
      exact not_lt_of_ge (hmem_gt s hsr) hs_lt
    have hBr_le : nodeCdf b r ≤ y := by
      by_cases hr0 : r = 0
      · rw [hr0, nodeCdf_zero]
        exact hy
      · have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
        by_contra hlt
        push Not at hlt
        have hlt_nb : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr_pos⟩
        have hev : ∀ᶠ s in 𝓝[<] r, y < nodeCdf b s :=
          (tendsto_order.1 (nodeCdf_tendsto_nhdsLT b hb r)).1 y hlt
        obtain ⟨s, hs_gt, hsr⟩ := (hev.and self_mem_nhdsWithin).exists
        exact (hnotT s hsr) hs_gt.le
    have hBr : nodeCdf b r = y := le_antisymm hBr_le hBr_ge
    have hTeq : T = Set.Ici r := by
      ext s
      simp only [Set.mem_Ici]
      constructor
      · exact fun hs => csInf_le' hs
      · intro hsr
        rcases eq_or_lt_of_le hsr with h_eq | hlt
        · rw [← h_eq]
          exact hBr.ge
        · exact hmem_gt s hlt
    have hset : Set.Ioc (0 : ℝ≥0) t ∩ {s : ℝ≥0 | y ≤ nodeCdf b s} =
        Set.Ioc (0 : ℝ≥0) t ∩ Set.Ici r := by
      rw [← hTeq]
    rw [hset]
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ r from by positivity) with hr0 | hr_pos
    · rw [← hr0]
      have hy0 : y = 0 := by rw [← hBr, ← hr0, nodeCdf_zero]
      have hIci0 : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ici 0 = Set.Ioc 0 t := by
        ext s
        simp
      rw [hIci0, hy0, sub_zero, max_eq_left (nodeCdf_nonneg b t)]
      simp [nodeCdf, ENNReal.ofReal_toReal (measure_ne_top b _)]
    · have hset2 : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ici r = {r} ∪ Set.Ioc r t := by
        ext s
        constructor
        · intro hs
          rcases hs with ⟨⟨h0, hst⟩, hrs⟩
          have hrs' : r ≤ s := Set.mem_Ici.mp hrs
          rcases eq_or_lt_of_le hrs' with h_eq | hlt
          · exact Or.inl h_eq.symm
          · exact Or.inr ⟨hlt, hst⟩
        · intro hs
          rcases hs with hsr | ⟨hrs, hst⟩
          · rw [hsr]
            exact ⟨⟨hr_pos, hrt⟩, Set.mem_Ici.mpr le_rfl⟩
          · exact ⟨⟨bot_le.trans_lt hrs, hst⟩, Set.mem_Ici.mpr hrs.le⟩
      have hdisj : Disjoint ({r} : Set ℝ≥0) (Set.Ioc r t) := by
        rw [Set.disjoint_left]
        intro s hs1 hs2
        rw [Set.mem_singleton_iff] at hs1
        rw [hs1] at hs2
        exact (lt_irrefl r) hs2.1
      have hmeas : b (Set.Ioc (0 : ℝ≥0) t ∩ Set.Ici r) = b (Set.Ioc r t) := by
        rw [hset2, measure_union hdisj measurableSet_Ioc, hb r, zero_add]
      rw [hmeas, node_measure_Ioc_sub b hrt]
      have hmax : max (nodeCdf b t - y) 0 = nodeCdf b t - nodeCdf b r := by
        rw [← hBr]
        exact max_eq_left (by linarith [hmono hrt])
      rw [hmax, ENNReal.ofReal_sub (nodeCdf b t) (nodeCdf_nonneg b r)]
      have h1 : b (Set.Ioc 0 t) = ENNReal.ofReal (nodeCdf b t) := by
        simp [nodeCdf, ENNReal.ofReal_toReal (measure_ne_top b _)]
      have h2 : b (Set.Ioc 0 r) = ENNReal.ofReal (nodeCdf b r) := by
        simp [nodeCdf, ENNReal.ofReal_toReal (measure_ne_top b _)]
      rw [h1, h2]

private lemma node_intervalIntegral_exp_neg (x : ℝ) :
    ∫ y in (0 : ℝ)..x, Real.exp (-y) = 1 - Real.exp (-x) := by
  have h2 : (∫ y in (0 : ℝ)..x, Real.exp (-y)) = ∫ y in -x..-(0 : ℝ), Real.exp y := by
    simp [intervalIntegral.integral_comp_neg]
  rw [h2, integral_exp]
  simp

private lemma node_intervalIntegral_mul_exp_neg (c : ℝ) :
    ∫ y in (0 : ℝ)..c, (c - y) * Real.exp (-y) = c - 1 + Real.exp (-c) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y - c + 1) * Real.exp (-y))
      ((c - y) * Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y - c + 1) 1 y := by
      simpa using ((hasDerivAt_id y).sub_const c).add_const 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
      have h := (Real.hasDerivAt_exp (-y)).comp y ((hasDerivAt_id y).neg)
      have h_eq : (Real.exp ∘ Neg.neg) = fun y : ℝ => Real.exp (-y) := rfl
      rw [h_eq] at h
      convert h using 1
      ring
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hderiv_f : deriv (fun y : ℝ => (y - c + 1) * Real.exp (-y)) =
      fun y : ℝ => (c - y) * Real.exp (-y) := by
    funext y
    exact (hderiv y).deriv
  have hcont : Continuous fun y : ℝ => (c - y) * Real.exp (-y) := by fun_prop
  have h := intervalIntegral.integral_deriv_eq_sub' (f := fun y : ℝ => (y - c + 1) * Real.exp (-y))
    (a := (0 : ℝ)) (b := c) hderiv_f (fun x _ => (hderiv x).differentiableAt) hcont.continuousOn
  convert h using 1
  simp
  ring

private lemma node_integral_exp_neg_cdf (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, Real.exp (-(nodeCdf b s)) ∂b =
      1 - Real.exp (-(nodeCdf b t)) := by
  classical
  let B : ℝ≥0 → ℝ := nodeCdf b
  let c : ℝ := B t
  let μ : Measure ℝ≥0 := b.restrict (Set.Ioc 0 t)
  have hc_nonneg : 0 ≤ c := nodeCdf_nonneg b t
  have hB_meas : Measurable B := (nodeCdf_mono b).measurable
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul (μ := μ) (f := B)
    (g := fun y : ℝ => Real.exp (-y))
    (Eventually.of_forall fun s : ℝ≥0 => nodeCdf_nonneg b s)
    hB_meas.aemeasurable
    (fun x _ => (by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).intervalIntegrable 0 x)
    (Eventually.of_forall fun y : ℝ => (Real.exp_pos _).le)
  have hLHS : (∫⁻ s, ENNReal.ofReal (∫ y in (0 : ℝ)..B s, Real.exp (-y)) ∂μ) =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (1 - Real.exp (-B s)) ∂b := by
    refine lintegral_congr fun s => ?_
    rw [node_intervalIntegral_exp_neg]
  have hRHS : (∫⁻ y in Set.Ioi (0 : ℝ), μ {s : ℝ≥0 | y ≤ B s} * ENNReal.ofReal (Real.exp (-y))) =
      ∫⁻ y in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((c - y) * Real.exp (-y)) := by
    have hstep1 : (∫⁻ y in Set.Ioi (0 : ℝ), μ {s : ℝ≥0 | y ≤ B s} * ENNReal.ofReal (Real.exp (-y))) =
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (c - y) 0) * ENNReal.ofReal (Real.exp (-y)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hmeas : MeasurableSet {s : ℝ≥0 | y ≤ B s} := measurableSet_le measurable_const hB_meas
      have hμ : μ {s : ℝ≥0 | y ≤ B s} = b (Set.Ioc 0 t ∩ {s : ℝ≥0 | y ≤ B s}) := by
        rw [Measure.restrict_apply hmeas, Set.inter_comm]
      rw [hμ, nodeCdf_superlevel_measure b hb t (le_of_lt hy)]
    rw [hstep1]
    let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (max (c - y) 0) * ENNReal.ofReal (Real.exp (-y))
    have hstep2 : (∫⁻ y in Set.Ioi (0 : ℝ), F y) = ∫⁻ y in Set.Ioc (0 : ℝ) c, F y := by
      have hcongr : (∫⁻ y in Set.Ioi (0 : ℝ), F y) =
          ∫⁻ y in Set.Ioi (0 : ℝ), (Set.Iic c).indicator F y := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        by_cases hyc : y ≤ c
        · rw [Set.indicator_of_mem (show y ∈ Set.Iic c from hyc)]
        · have hmax0 : max (c - y) 0 = 0 := max_eq_right (by linarith : c - y ≤ 0)
          have hnot : y ∉ Set.Iic c := hyc
          rw [Set.indicator_of_notMem hnot]
          dsimp only [F]
          rw [hmax0]
          simp
      rw [hcongr]
      have h := lintegral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ))) (measurableSet_Iic : MeasurableSet (Set.Iic c)) F
      rw [h]
      rw [Measure.restrict_restrict measurableSet_Iic]
      have hset : Set.Iic c ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c := by
        ext y
        simp [Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc, and_comm]
      rw [hset]
    rw [hstep2]
    have hstep3 : (∫⁻ y in Set.Ioc (0 : ℝ) c, F y) =
        ∫⁻ y in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((c - y) * Real.exp (-y)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyc : y ≤ c := hy.2
      simp only [F]
      rw [max_eq_left (sub_nonneg.mpr hyc), ENNReal.ofReal_mul (sub_nonneg.mpr hyc)]
    rw [hstep3]
  have hlayer' : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (1 - Real.exp (-B s)) ∂b) =
      ∫⁻ y in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((c - y) * Real.exp (-y)) := by
    rw [← hLHS, hlayer, hRHS]
  have h_int_mul : IntegrableOn (fun y : ℝ => (c - y) * Real.exp (-y)) (Set.Ioc (0 : ℝ) c) volume := by
    have hcont : Continuous fun y : ℝ => (c - y) * Real.exp (-y) := by fun_prop
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc_nonneg).mp (hcont.intervalIntegrable 0 c)
  have h_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) c)] (fun y : ℝ => (c - y) * Real.exp (-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_nonneg (sub_nonneg.mpr hy.2) (Real.exp_pos _).le
  have hRHS_ofReal : (∫⁻ y in Set.Ioc (0 : ℝ) c, ENNReal.ofReal ((c - y) * Real.exp (-y))) =
      ENNReal.ofReal (c - 1 + Real.exp (-c)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_mul h_nn]
    have h1 : (∫ y in Set.Ioc (0 : ℝ) c, (c - y) * Real.exp (-y)) =
        ∫ y in (0 : ℝ)..c, (c - y) * Real.exp (-y) := by
      rw [intervalIntegral.integral_of_le hc_nonneg]
    rw [h1, node_intervalIntegral_mul_exp_neg]
  have h_exp_int : Integrable (fun s : ℝ≥0 => Real.exp (-B s)) (b.restrict (Set.Ioc 0 t)) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((Real.measurable_exp.comp (hB_meas.neg)).aestronglyMeasurable)
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [nodeCdf_nonneg b s])
  have h_one_int : Integrable (fun s : ℝ≥0 => (1 : ℝ)) (b.restrict (Set.Ioc 0 t)) :=
    integrable_const (1 : ℝ)
  have h_sub_int : Integrable (fun s : ℝ≥0 => 1 - Real.exp (-B s)) (b.restrict (Set.Ioc 0 t)) := by
    have h := h_one_int.sub h_exp_int
    convert h using 1
  have h_exp_le_one : ∀ s : ℝ≥0, Real.exp (-B s) ≤ 1 := by
    intro s
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [nodeCdf_nonneg b s])
  have h_nn1 : 0 ≤ᵐ[b.restrict (Set.Ioc 0 t)] (fun s : ℝ≥0 => 1 - Real.exp (-B s)) := by
    filter_upwards with s
    exact sub_nonneg.mpr (h_exp_le_one s)
  have hLHS_ofReal : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (1 - Real.exp (-B s)) ∂b) =
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, (1 - Real.exp (-B s)) ∂b) := by
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_sub_int h_nn1).symm
  have h_eq_lintegral : (∫ s in Set.Ioc 0 t, (1 - Real.exp (-B s)) ∂b) = c - 1 + Real.exp (-c) := by
    have h := congrArg ENNReal.toReal hlayer'
    rw [hLHS_ofReal, hRHS_ofReal] at h
    have hnn_rhs : 0 ≤ c - 1 + Real.exp (-c) := by
      have := Real.add_one_le_exp (-c)
      linarith
    have hnn_lhs : 0 ≤ ∫ s in Set.Ioc 0 t, (1 - Real.exp (-B s)) ∂b :=
      integral_nonneg_of_ae h_nn1
    rw [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs] at h
    exact h
  have hconst : (∫ s in Set.Ioc 0 t, (1 : ℝ) ∂b) = c := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have h_eq_exp : (∫ s in Set.Ioc 0 t, Real.exp (-B s) ∂b) = 1 - Real.exp (-c) := by
    have hsub : (∫ s in Set.Ioc 0 t, Real.exp (-B s) ∂b) =
        (∫ s in Set.Ioc 0 t, (1 : ℝ) ∂b) -
          (∫ s in Set.Ioc 0 t, (1 - Real.exp (-B s)) ∂b) := by
      rw [← integral_sub h_one_int h_sub_int]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
      ring
    rw [hsub, hconst, h_eq_lintegral]
    ring
  exact h_eq_exp

private lemma node_leftLim_exp_neg_cdf (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) :
    Function.leftLim (fun s : ℝ≥0 => Real.exp (-(nodeCdf b s))) =
      fun s => Real.exp (-(nodeCdf b s)) := by
  funext x
  by_cases hx : x = 0
  · subst x
    exact leftLim_eq_of_isBot (f := fun s : ℝ≥0 => Real.exp (-(nodeCdf b s))) (a := 0)
      (fun y => by positivity)
  · have hx_pos : 0 < x := lt_of_le_of_ne (by positivity) (Ne.symm hx)
    have hcont : Tendsto (fun s : ℝ≥0 => Real.exp (-(nodeCdf b s))) (𝓝[<] x)
        (𝓝 (Real.exp (-(nodeCdf b x)))) := by
      have hleft := nodeCdf_tendsto_nhdsLT b hb x
      have hneg : Tendsto (fun s : ℝ≥0 => -(nodeCdf b s)) (𝓝[<] x) (𝓝 (-(nodeCdf b x))) :=
        hleft.neg
      exact (Real.continuous_exp.tendsto _).comp hneg
    have hnb : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx_pos⟩
    exact leftLim_eq_of_tendsto hcont

private lemma node_exp_neg_cdf_isCadlag (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) :
    IsCadlag (fun s : ℝ≥0 => Real.exp (-(nodeCdf b s))) := by
  refine ⟨?_, ?_⟩
  · intro x
    have hright := nodeCdf_tendsto_nhdsGT b x
    have hneg : Tendsto (fun s : ℝ≥0 => -(nodeCdf b s)) (𝓝[>] x) (𝓝 (-(nodeCdf b x))) :=
      hright.neg
    exact (Real.continuous_exp.tendsto _).comp hneg
  · intro x
    by_cases hx : x = 0
    · refine ⟨Real.exp (-(nodeCdf b 0)), ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [nhdsLT_eq_bot_iff]
        exact Or.inl (fun y => by positivity)
      rw [hx, hbot]
      exact tendsto_bot
    · have hx_pos : 0 < x := lt_of_le_of_ne (by positivity) (Ne.symm hx)
      refine ⟨Real.exp (-(nodeCdf b x)), ?_⟩
      have hleft := nodeCdf_tendsto_nhdsLT b hb x
      have hneg : Tendsto (fun s : ℝ≥0 => -(nodeCdf b s)) (𝓝[<] x) (𝓝 (-(nodeCdf b x))) :=
        hleft.neg
      exact (Real.continuous_exp.tendsto _).comp hneg

private lemma node_diffuse_solution (b : Measure ℝ≥0) [IsFiniteMeasure b]
    (hb : ∀ s : ℝ≥0, b {s} = 0) :
    IsCadlag (fun s : ℝ≥0 => Real.exp (-(nodeCdf b s))) ∧
      ∀ t, Real.exp (-(nodeCdf b t)) =
        1 - ∫ s in Set.Ioc 0 t,
          Function.leftLim (fun r : ℝ≥0 => Real.exp (-(nodeCdf b r))) s ∂b := by
  refine ⟨node_exp_neg_cdf_isCadlag b hb, fun t => ?_⟩
  rw [node_leftLim_exp_neg_cdf b hb, node_integral_exp_neg_cdf b hb t]
  ring

end DiffuseCdf

/-! ### Infinite product estimates -/

section ProductBounds

private lemma node_abs_one_sub_le_exp {w : ℝ} (hw : 0 ≤ w) : |1 - w| ≤ Real.exp w := by
  rcases le_total w 1 with hw1 | hw1
  · rw [abs_of_nonneg (sub_nonneg.mpr hw1)]
    have h1 : 1 - w ≤ 1 := by linarith
    have h2 : 1 ≤ Real.exp w := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hw
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hw1)]
    have h2 : w ≤ Real.exp w := by
      have := Real.add_one_le_exp w
      linarith
    linarith

private lemma node_norm_tprod_one_sub_sub_one_le {ι : Type*} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable w) :
    |∏' i, (1 - w i) - 1| ≤ Real.exp (∑' i, w i) - 1 := by
  have hsum_norm : Summable (fun i => ‖w i‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hw _)] using hsum
  have hmult : Multipliable (fun i => 1 - w i) := multipliable_one_sub_of_summable hsum_norm
  have hT := hmult.hasProd
  have hlim_abs : Tendsto (fun s : Finset ι => |∏ i ∈ s, (1 - w i) - 1|) atTop
      (𝓝 |∏' i, (1 - w i) - 1|) :=
    (continuous_abs.tendsto _).comp (hT.sub tendsto_const_nhds)
  have hlim_exp : Tendsto (fun s : Finset ι => Real.exp (∑ i ∈ s, w i) - 1) atTop
      (𝓝 (Real.exp (∑' i, w i) - 1)) := by
    have hsum_finset : Tendsto (fun s : Finset ι => ∑ i ∈ s, w i) atTop (𝓝 (∑' i, w i)) :=
      hsum.hasSum
    exact ((Real.continuous_exp.tendsto _).comp hsum_finset).sub tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlim_abs hlim_exp (Eventually.of_forall fun s => ?_)
  have h := Finset.norm_prod_one_add_sub_one_le s (fun i => -w i)
  have h2 : ∑ i ∈ s, ‖-w i‖ = ∑ i ∈ s, w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (hw i)]
  rw [h2] at h
  simpa [Real.norm_eq_abs, sub_eq_add_neg] using h

private lemma node_tprod_le_one {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) : (∏' i, f i) ≤ 1 := by
  have hprod : ∀ s : Finset ι, 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine ⟨mul_nonneg (hf0 a) ih.1, ?_⟩
      calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i :=
            mul_le_mul_of_nonneg_right (hf1 a) ih.1
        _ = ∏ i ∈ s, f i := one_mul _
        _ ≤ 1 := ih.2
  by_cases h : Multipliable f
  · exact le_of_tendsto_of_tendsto h.hasProd tendsto_const_nhds
      (Eventually.of_forall fun s => (hprod s).2)
  · rw [tprod_eq_one_of_not_multipliable h]

private lemma node_tprod_subset_le_one_sub {w : ℝ≥0 → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hsum : Summable w)
    {S T : Set ℝ≥0} (hST : S ⊆ T) :
    (∏' x : T, (1 - w (x : ℝ≥0))) ≤ ∏' x : S, (1 - w (x : ℝ≥0)) := by
  have hmult : ∀ U : Set ℝ≥0, Multipliable (fun x : U => 1 - w (x : ℝ≥0)) := by
    intro U
    have hsumU : Summable (fun x : U => w (x : ℝ≥0)) :=
      hsum.comp_injective Subtype.coe_injective
    have h := Real.multipliable_one_add_of_summable (f := fun x : U => -w (x : ℝ≥0)) hsumU.neg
    simpa [sub_eq_add_neg] using h
  let U : Set ℝ≥0 := T \ S
  have hdisj : Disjoint S U := by
    rw [Set.disjoint_left]
    intro x hxS hxU
    exact hxU.2 hxS
  have hunion : S ∪ U = T := by
    ext x
    simp only [U, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (hx | ⟨hxT, _⟩)
      · exact hST hx
      · exact hxT
    · intro hxT
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hxT, hxS⟩
  have hT_eq := Multipliable.tprod_union_disjoint (f := fun x : ℝ≥0 => 1 - w x)
    (s := S) (t := U) hdisj (hmult S) (hmult U)
  rw [hunion] at hT_eq
  have hnonneg : 0 ≤ ∏' x : S, (1 - w (x : ℝ≥0)) :=
    tprod_nonneg (fun x : S => sub_nonneg.mpr (hw1 (x : ℝ≥0)))
  have hle1 : ∏' x : U, (1 - w (x : ℝ≥0)) ≤ 1 :=
    node_tprod_le_one (fun x : U => sub_nonneg.mpr (hw1 (x : ℝ≥0)))
      (fun x : U => by linarith [hw0 (x : ℝ≥0)])
  rw [hT_eq]
  exact mul_le_of_le_one_right hnonneg hle1

private lemma node_tprod_pos {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 < f i)
    (hlog : Summable fun i => Real.log (f i)) : 0 < ∏' i, f i := by
  rw [← Real.rexp_tsum_eq_tprod hf hlog]
  exact Real.exp_pos _

private lemma node_summable_log_one_sub {ι : Type*} {w : ι → ℝ} (hw : Summable w) :
    Summable (fun i => Real.log (1 - w i)) := by
  have h := Real.summable_log_one_add_of_summable (f := fun i => -w i) hw.neg
  simpa [sub_eq_add_neg] using h

end ProductBounds

/-! ### Continuity at non-atoms of a càdlàg solution -/

section NonAtomContinuity

private lemma node_bdd_abs_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      |f t| ≤ C ∧ |Function.leftLim f t| ≤ C := by
  have hb : Bornology.IsBounded (f '' Set.Icc (0 : ℝ≥0) T) :=
    isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := by
    have h0 : f 0 ∈ Metric.closedBall (0 : ℝ) C := hC ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h0
    exact (abs_nonneg _).trans h0
  have hC_f : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, |f t| ≤ C := by
    intro t ht
    have h := hC ⟨t, ht, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  refine ⟨C, hC_nonneg, fun t ht => ⟨hC_f t ht, ?_⟩⟩
  by_cases ht0 : t = 0
  · rw [ht0, leftLim_eq_of_isBot (f := f) (a := 0) (fun b => by positivity)]
    exact hC_f 0 ⟨le_rfl, by positivity⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne (by positivity) (Ne.symm ht0)
    have hnb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht_pos⟩
    have hlim : Tendsto (fun r : ℝ≥0 => |f r|) (𝓝[<] t) (𝓝 |Function.leftLim f t|) :=
      (continuous_abs.tendsto _).comp (hf.tendsto_nhdsLT_leftLim t)
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrI : r ∈ Set.Icc (0 : ℝ≥0) T := ⟨by positivity, hr.le.trans ht.2⟩
    exact hC_f r hrI

private lemma node_integrableOn_leftLim_of_isCadlag {m : Measure ℝ≥0} [IsFiniteMeasure m]
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    IntegrableOn (Function.leftLim f) (Set.Ioc 0 T) m := by
  obtain ⟨C, _, hC⟩ := node_bdd_abs_of_isCadlag hf T
  refine Integrable.of_bound (measurable_leftLim_of_isCadlag hf).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact (hC s ⟨by positivity, hs.2⟩).2

private lemma node_integrableOn_leftLim_Ioc_sub {m : Measure ℝ≥0} [IsFiniteMeasure m]
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (L T : ℝ≥0) :
    IntegrableOn (Function.leftLim f) (Set.Ioc L T) m := by
  obtain ⟨C, _, hC⟩ := node_bdd_abs_of_isCadlag hf T
  refine Integrable.of_bound (measurable_leftLim_of_isCadlag hf).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact (hC s ⟨by positivity, hs.2⟩).2

private lemma node_leftLim_eq_of_measure_singleton_eq_zero {m : Measure ℝ≥0} [IsFiniteMeasure m]
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf_eq : ∀ t, f t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂m)
    {s₀ : ℝ≥0} (hs₀ : 0 < s₀) (hm : m {s₀} = 0) :
    Function.leftLim f s₀ = f s₀ := by
  let r : ℕ → ℝ≥0 := fun n => s₀ - s₀ / ((n : ℝ≥0) + 1)
  have hr_lt : ∀ n, r n < s₀ := by
    intro n
    dsimp [r]
    exact tsub_lt_self hs₀ (div_pos hs₀ (by positivity))
  have hr_le : ∀ n, r n ≤ s₀ := fun n => (hr_lt n).le
  have hr_mono : Monotone r := by
    intro m n hmn
    dsimp [r]
    have hle : s₀ / ((n : ℝ≥0) + 1) ≤ s₀ / ((m : ℝ≥0) + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.succ_le_succ hmn
    exact tsub_le_tsub_left hle s₀
  have hr_lim : Tendsto r atTop (𝓝 s₀) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun n : ℕ => s₀ * ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv
    have hdiv : Tendsto (fun n : ℕ => s₀ / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using hmul
    simpa [r] using tendsto_const_nhds.sub hdiv
  have hleft_tend : Tendsto (fun n : ℕ => f (r n)) atTop (𝓝 (Function.leftLim f s₀)) := by
    have hwithin : Tendsto r atTop (𝓝[<] s₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
        (Eventually.of_forall hr_lt)
    exact (hf.tendsto_nhdsLT_leftLim s₀).comp hwithin
  obtain ⟨C, hC0, hC⟩ := node_bdd_abs_of_isCadlag hf s₀
  have hI_eq : ∀ n : ℕ, f s₀ - f (r n) = - ∫ s in Set.Ioc (r n) s₀, Function.leftLim f s ∂m := by
    intro n
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (r n)) (Set.Ioc (r n) s₀) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1.2 hx2.1
    have hunion : Set.Ioc (0 : ℝ≥0) (r n) ∪ Set.Ioc (r n) s₀ = Set.Ioc (0 : ℝ≥0) s₀ := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro (⟨h0, hxr⟩ | ⟨hrx, hxs⟩)
        · exact ⟨h0, hxr.trans (hr_le n)⟩
        · exact ⟨bot_le.trans_lt hrx, hxs⟩
      · intro hx
        by_cases hxr : x ≤ r n
        · exact Or.inl ⟨hx.1, hxr⟩
        · exact Or.inr ⟨lt_of_not_ge hxr, hx.2⟩
    have hInt1 : IntegrableOn (Function.leftLim f) (Set.Ioc 0 (r n)) m :=
      node_integrableOn_leftLim_of_isCadlag hf (r n)
    have hInt2 : IntegrableOn (Function.leftLim f) (Set.Ioc (r n) s₀) m :=
      node_integrableOn_leftLim_Ioc_sub hf (r n) s₀
    have hsum := setIntegral_union hdisj measurableSet_Ioc hInt1 hInt2
    rw [hunion] at hsum
    have h1 := hf_eq s₀
    have h2 := hf_eq (r n)
    linarith
  have hbound_le : ∀ n : ℕ, |f s₀ - f (r n)| ≤ C * m.real (Set.Ioc (r n) s₀) := by
    intro n
    have hInt2 : IntegrableOn (Function.leftLim f) (Set.Ioc (r n) s₀) m :=
      node_integrableOn_leftLim_Ioc_sub hf (r n) s₀
    rw [hI_eq n, abs_neg]
    simpa [Real.norm_eq_abs] using
      norm_setIntegral_le_of_norm_le_const (μ := m) (s := Set.Ioc (r n) s₀)
        (f := Function.leftLim f) (measure_lt_top m _) (fun s hs => by
          rw [Real.norm_eq_abs]
          exact (hC s ⟨by positivity, hs.2⟩).2)
  have hmeasure_tend : Tendsto (fun n : ℕ => m (Set.Ioc (r n) s₀)) atTop (𝓝 (m {s₀})) := by
    have hanti : Antitone (fun n : ℕ => Set.Ioc (r n) s₀) :=
      fun m n hmn => Set.Ioc_subset_Ioc_left (hr_mono hmn)
    have hinter : (⋂ n : ℕ, Set.Ioc (r n) s₀) = {s₀} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · rintro hx
        refine le_antisymm (hx 0).2 ?_
        by_contra hlt
        push Not at hlt
        have hev : ∀ᶠ n : ℕ in atTop, x < r n := hr_lim.eventually (Ioi_mem_nhds hlt)
        obtain ⟨N, hN⟩ := hev.exists
        exact (not_lt_of_ge (hx N).1.le) hN
      · rintro rfl
        exact fun n => ⟨hr_lt n, le_rfl⟩
    have h := tendsto_measure_iInter_atTop (μ := m)
      (s := fun n : ℕ => Set.Ioc (r n) s₀)
      (fun n => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top m _⟩
    simpa [hinter, Function.comp_def] using h
  have hreal_tend : Tendsto (fun n : ℕ => m.real (Set.Ioc (r n) s₀)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top m _)).comp hmeasure_tend
    simpa [Measure.real, hm, Function.comp_def] using h
  have hdiff_tend : Tendsto (fun n : ℕ => |f s₀ - f (r n)|) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ => C * m.real (Set.Ioc (r n) s₀)) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul hreal_tend
    exact squeeze_zero (fun n => abs_nonneg _) hbound_le (by simpa using hmul)
  have hf_tend : Tendsto (fun n : ℕ => f (r n)) atTop (𝓝 (f s₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq, abs_sub_comm] using hdiff_tend
  exact tendsto_nhds_unique hleft_tend hf_tend

end NonAtomContinuity

/-! ### Extending a solution by one atom -/

section FiniteExtension

open Classical in
private lemma node_setIntegral_add_smul_dirac {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : Measure α} [IsFiniteMeasure m] (f : α → E) (s : Set α)
    (a : α) {w : ℝ} (hw : 0 ≤ w) (hf_int : Integrable f (m.restrict s))
    (hf_fin : ‖f a‖ₑ < ⊤) :
    ∫ x in s, f x ∂(m + ENNReal.ofReal w • Measure.dirac a) =
      (∫ x in s, f x ∂m) + w • (if a ∈ s then f a else 0) := by
  classical
  rw [Measure.restrict_add, Measure.restrict_smul]
  have hdirac_int : Integrable f (ENNReal.ofReal w • (Measure.dirac a).restrict s) := by
    rw [restrict_dirac]
    split_ifs with ha
    · exact (integrable_dirac hf_fin).smul_measure ENNReal.ofReal_ne_top
    · simp
  rw [integral_add_measure hf_int hdirac_int]
  rw [integral_smul_measure]
  have htoReal : (ENNReal.ofReal w).toReal = w := ENNReal.toReal_ofReal hw
  rw [htoReal]
  congr 1
  rw [← setIntegral_dirac f a s]

private lemma node_extend_solution {m : Measure ℝ≥0} [IsFiniteMeasure m]
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hf_eq : ∀ t, f t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂m)
    {s₀ : ℝ≥0} (hs₀ : 0 < s₀) (hm : m {s₀} = 0) (w : ℝ) (hw : 0 ≤ w) :
    IsCadlag (fun t : ℝ≥0 => if t < s₀ then f t else (1 - w) * f t) ∧
      ∀ t, (if t < s₀ then f t else (1 - w) * f t) =
        1 - ∫ s in Set.Ioc 0 t, Function.leftLim
          (fun r : ℝ≥0 => if r < s₀ then f r else (1 - w) * f r) s ∂
            (m + ENNReal.ofReal w • Measure.dirac s₀) := by
  let g : ℝ≥0 → ℝ := fun t => if t < s₀ then f t else (1 - w) * f t
  let m' : Measure ℝ≥0 := m + ENNReal.ofReal w • Measure.dirac s₀
  have hleft_g : ∀ s, Function.leftLim g s =
      if s ≤ s₀ then Function.leftLim f s else (1 - w) * Function.leftLim f s := by
    intro s
    by_cases hs : s ≤ s₀
    · rw [ite_eq_left hs]
      by_cases hs0 : s = 0
      · subst s
        rw [leftLim_eq_of_isBot (f := g) (a := 0) (fun y => by positivity),
          leftLim_eq_of_isBot (f := f) (a := 0) (fun y => by positivity)]
        simp [g, show (0 : ℝ≥0) < s₀ from hs₀]
      · have hcongr : g =ᶠ[𝓝[<] s] f := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr_s₀ : r < s₀ := lt_of_lt_of_le hr hs
          simp [g, hr_s₀]
        have hf_lim : Tendsto f (𝓝[<] s) (𝓝 (Function.leftLim f s)) :=
          hf.tendsto_nhdsLT_leftLim s
        have hg_lim : Tendsto g (𝓝[<] s) (𝓝 (Function.leftLim f s)) :=
          Tendsto.congr' hcongr.symm hf_lim
        have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
        have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
        exact leftLim_eq_of_tendsto hg_lim
    · push Not at hs
      rw [ite_eq_right (not_le.mpr hs)]
      have hcongr : g =ᶠ[𝓝[<] s] (fun r : ℝ≥0 => (1 - w) * f r) := by
        filter_upwards [Ioo_mem_nhdsLT hs] with r hr
        dsimp [g]
        rw [ite_eq_right (not_lt_of_ge hr.1.le)]
      have hf_lim : Tendsto (fun r : ℝ≥0 => (1 - w) * f r) (𝓝[<] s)
          (𝓝 ((1 - w) * Function.leftLim f s)) :=
        (hf.tendsto_nhdsLT_leftLim s).const_mul (1 - w)
      have hg_lim : Tendsto g (𝓝[<] s) (𝓝 ((1 - w) * Function.leftLim f s)) :=
        Tendsto.congr' hcongr.symm hf_lim
      have hs_pos : 0 < s := lt_trans hs₀ hs
      have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
      exact leftLim_eq_of_tendsto hg_lim
  have hg_cadlag : IsCadlag g := by
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hx : x < s₀
      · have hcongr : g =ᶠ[𝓝[>] x] f := by
          filter_upwards [Ioo_mem_nhdsGT hx] with y hy
          dsimp [g]
          rw [ite_eq_left hy.2]
        have hg_tend : Tendsto g (𝓝[>] x) (𝓝 (f x)) :=
          Tendsto.congr' hcongr.symm (hf.isRightContinuous x).tendsto
        change Tendsto g (𝓝[>] x) (𝓝 (g x))
        have hgx : g x = f x := by simp [g, hx]
        rw [hgx]
        exact hg_tend
      · push Not at hx
        have hcongr : g =ᶠ[𝓝[>] x] (fun y : ℝ≥0 => (1 - w) * f y) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          dsimp [g]
          rw [ite_eq_right (not_lt_of_ge (hx.trans hy.le))]
        have hg_tend : Tendsto g (𝓝[>] x) (𝓝 ((1 - w) * f x)) :=
          Tendsto.congr' hcongr.symm ((hf.isRightContinuous x).tendsto.const_mul (1 - w))
        change Tendsto g (𝓝[>] x) (𝓝 (g x))
        have hgx : g x = (1 - w) * f x := by simp [g, not_lt_of_ge hx]
        rw [hgx]
        exact hg_tend
    · intro x
      by_cases hx : x ≤ s₀
      · refine ⟨Function.leftLim f x, ?_⟩
        rcases eq_or_neBot (𝓝[<] x) with hbot | hnb
        · rw [hbot]
          exact tendsto_bot
        · have hcongr : g =ᶠ[𝓝[<] x] f := by
            filter_upwards [self_mem_nhdsWithin] with y hy
            have hy_s₀ : y < s₀ := lt_of_lt_of_le hy hx
            simp [g, hy_s₀]
          exact Tendsto.congr' hcongr.symm (hf.tendsto_nhdsLT_leftLim x)
      · push Not at hx
        refine ⟨(1 - w) * Function.leftLim f x, ?_⟩
        have hcongr : g =ᶠ[𝓝[<] x] (fun y : ℝ≥0 => (1 - w) * f y) := by
          filter_upwards [Ioo_mem_nhdsLT hx] with y hy
          simp [g, not_lt_of_ge hy.1.le]
        exact Tendsto.congr' hcongr.symm ((hf.tendsto_nhdsLT_leftLim x).const_mul (1 - w))
  have hcont_s₀ : Function.leftLim f s₀ = f s₀ :=
    node_leftLim_eq_of_measure_singleton_eq_zero hf hf_eq hs₀ hm
  refine ⟨hg_cadlag, fun t => ?_⟩
  have h_int_formula : ∫ s in Set.Ioc 0 t, Function.leftLim g s ∂m' =
      (∫ s in Set.Ioc 0 t, Function.leftLim g s ∂m) +
        w * (if s₀ ∈ Set.Ioc (0 : ℝ≥0) t then Function.leftLim g s₀ else 0) := by
    have h := node_setIntegral_add_smul_dirac (m := m) (Function.leftLim g) (Set.Ioc 0 t) s₀ hw
      (node_integrableOn_leftLim_Ioc_sub (m := m) hg_cadlag 0 t) (by simp)
    simpa [m', smul_eq_mul] using h
  by_cases ht : t < s₀
  · have hs0_not : s₀ ∉ Set.Ioc (0 : ℝ≥0) t := by
      simp only [Set.mem_Ioc]
      rintro ⟨_, hle⟩
      exact not_lt_of_ge hle ht
    rw [ite_eq_left ht]
    rw [h_int_formula, ite_eq_right hs0_not, mul_zero, add_zero]
    have hset : (∫ s in Set.Ioc 0 t, Function.leftLim g s ∂m) =
        ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂m := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      rw [hleft_g s, ite_eq_left (hs.2.trans ht.le)]
    rw [hset, hf_eq t]
  · push Not at ht
    have hs0_mem : s₀ ∈ Set.Ioc (0 : ℝ≥0) t := ⟨hs₀, ht⟩
    have hleft_s₀ : Function.leftLim g s₀ = Function.leftLim f s₀ := by
      rw [hleft_g s₀, ite_eq_left le_rfl]
    rw [ite_eq_right (not_lt_of_ge ht), h_int_formula, ite_eq_left hs0_mem, hleft_s₀, hcont_s₀]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s₀) (Set.Ioc s₀ t) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1.2 hx2.1
    have hunion : Set.Ioc (0 : ℝ≥0) s₀ ∪ Set.Ioc s₀ t = Set.Ioc (0 : ℝ≥0) t := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro (⟨h0, hxs⟩ | ⟨hsx, hxt⟩)
        · exact ⟨h0, hxs.trans ht⟩
        · exact ⟨bot_le.trans_lt hsx, hxt⟩
      · intro hx
        by_cases hxs : x ≤ s₀
        · exact Or.inl ⟨hx.1, hxs⟩
        · exact Or.inr ⟨lt_of_not_ge hxs, hx.2⟩
    have hInt1 : IntegrableOn (Function.leftLim g) (Set.Ioc 0 s₀) m :=
      node_integrableOn_leftLim_Ioc_sub hg_cadlag 0 s₀
    have hInt2 : IntegrableOn (Function.leftLim g) (Set.Ioc s₀ t) m :=
      node_integrableOn_leftLim_Ioc_sub hg_cadlag s₀ t
    have hsum := setIntegral_union hdisj measurableSet_Ioc hInt1 hInt2
    rw [hunion] at hsum
    have hI0 : (∫ s in Set.Ioc (0 : ℝ≥0) s₀, Function.leftLim g s ∂m) =
        ∫ s in Set.Ioc (0 : ℝ≥0) s₀, Function.leftLim f s ∂m := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      rw [hleft_g s, ite_eq_left hs.2]
    have hI1 : (∫ s in Set.Ioc s₀ t, Function.leftLim g s ∂m) =
        (1 - w) * ∫ s in Set.Ioc s₀ t, Function.leftLim f s ∂m := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      rw [hleft_g s, ite_eq_right (not_le.mpr hs.1)]
    have hI0' : (∫ s in Set.Ioc (0 : ℝ≥0) s₀, Function.leftLim f s ∂m) = 1 - f s₀ := by
      have := hf_eq s₀
      linarith
    have hI1' : (∫ s in Set.Ioc s₀ t, Function.leftLim f s ∂m) =
        (∫ s in Set.Ioc (0 : ℝ≥0) t, Function.leftLim f s ∂m) - (1 - f s₀) := by
      have hsum_f := setIntegral_union hdisj measurableSet_Ioc
        (node_integrableOn_leftLim_Ioc_sub (m := m) hf 0 s₀)
        (node_integrableOn_leftLim_Ioc_sub (m := m) hf s₀ t)
      rw [hunion] at hsum_f
      linarith
    rw [hsum, hI0, hI1, hI0', hI1', hf_eq t]
    ring

end FiniteExtension

/-! ### Finite atomic approximations of the solution -/

section FiniteSolution

open Classical in
/-- The diffuse part of a finite measure `a`. -/
private noncomputable def nodeDiffuse (a : Measure ℝ≥0) : Measure ℝ≥0 :=
  a.restrict (Measure.atoms a)ᶜ

open Classical in
/-- The measure `a_F`: the diffuse part plus the mass of the atoms in `F`. -/
private noncomputable def nodeFiniteMeasure (a : Measure ℝ≥0) (F : Finset ℝ≥0) : Measure ℝ≥0 :=
  nodeDiffuse a + a.restrict (F : Set ℝ≥0)

/-- The mass at an atom of `a`, as a real number. -/
private noncomputable def nodeAtomWeight (a : Measure ℝ≥0) (s : ℝ≥0) : ℝ :=
  (a {s}).toReal

open Classical in
/-- The candidate solution for the finite atomic approximation `a_F`. -/
private noncomputable def nodeFiniteSolution (a : Measure ℝ≥0) (F : Finset ℝ≥0) (t : ℝ≥0) : ℝ :=
  Real.exp (-(nodeCdf (nodeDiffuse a) t)) *
    ∏ s ∈ F.filter (fun s => s ≤ t), (1 - nodeAtomWeight a s)

private lemma nodeCdf_diffuse (a : Measure ℝ≥0) (t : ℝ≥0) :
    nodeCdf (nodeDiffuse a) t = (a (Set.Ioc 0 t \ Measure.atoms a)).toReal := by
  rw [nodeCdf, nodeDiffuse, Measure.restrict_apply measurableSet_Ioc]
  rfl

private lemma nodeDiffuse_singleton_eq_zero (a : Measure ℝ≥0) [IsFiniteMeasure a] (s : ℝ≥0) :
    nodeDiffuse a {s} = 0 := by
  by_cases hs : s ∈ Measure.atoms a
  · rw [nodeDiffuse, Measure.restrict_apply (measurableSet_singleton s)]
    have hdisj : ({s} : Set ℝ≥0) ∩ (Measure.atoms a)ᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact hx.2 (by simpa [Set.mem_singleton_iff.mp hx.1] using hs)
    rw [hdisj, measure_empty]
  · rw [nodeDiffuse, Measure.restrict_apply (measurableSet_singleton s)]
    have h0 : a {s} = 0 := node_measure_singleton_eq_zero_of_notMem_atoms hs
    have hsub : ({s} : Set ℝ≥0) ∩ (Measure.atoms a)ᶜ ⊆ {s} := Set.inter_subset_left
    exact measure_mono_null hsub (by rw [h0])

private lemma nodeAtomWeight_nonneg (a : Measure ℝ≥0) (s : ℝ≥0) :
    0 ≤ nodeAtomWeight a s := ENNReal.toReal_nonneg

private lemma nodeFiniteMeasure_empty (a : Measure ℝ≥0) :
    nodeFiniteMeasure a ∅ = nodeDiffuse a := by
  simp [nodeFiniteMeasure]

private lemma nodeFiniteMeasure_insert (a : Measure ℝ≥0) [IsFiniteMeasure a]
    {F : Finset ℝ≥0} {s₀ : ℝ≥0} (hs₀ : s₀ ∉ F) :
    nodeFiniteMeasure a (insert s₀ F) =
      nodeFiniteMeasure a F + ENNReal.ofReal (nodeAtomWeight a s₀) • Measure.dirac s₀ := by
  have hdisj : Disjoint (F : Set ℝ≥0) ({s₀} : Set ℝ≥0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_singleton_iff] at hx'
    exact hs₀ (hx' ▸ hx)
  have hmeas : MeasurableSet ({s₀} : Set ℝ≥0) := measurableSet_singleton s₀
  have hunion : ((insert s₀ F : Finset ℝ≥0) : Set ℝ≥0) = (F : Set ℝ≥0) ∪ {s₀} := by
    simp [Finset.coe_insert]
  have hrestrict : a.restrict ((insert s₀ F : Finset ℝ≥0) : Set ℝ≥0) =
      a.restrict (F : Set ℝ≥0) + a.restrict ({s₀} : Set ℝ≥0) := by
    rw [hunion, Measure.restrict_union hdisj hmeas]
  have hsingle : a.restrict ({s₀} : Set ℝ≥0) =
      ENNReal.ofReal (nodeAtomWeight a s₀) • Measure.dirac s₀ := by
    rw [Measure.restrict_singleton]
    congr 1
    simp [nodeAtomWeight, ENNReal.ofReal_toReal (measure_ne_top a _)]
  simp only [nodeFiniteMeasure]
  rw [hrestrict, hsingle, add_assoc]

private lemma nodeFiniteMeasure_singleton_eq_zero (a : Measure ℝ≥0) {F : Finset ℝ≥0}
    {s₀ : ℝ≥0} (hs₀F : s₀ ∉ F) (hs₀_atom : s₀ ∈ Measure.atoms a) :
    nodeFiniteMeasure a F {s₀} = 0 := by
  simp only [nodeFiniteMeasure, Measure.add_apply]
  have hdiff : nodeDiffuse a {s₀} = 0 := by
    rw [nodeDiffuse, Measure.restrict_apply (measurableSet_singleton s₀)]
    have hdisj : ({s₀} : Set ℝ≥0) ∩ (Measure.atoms a)ᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact hx.2 (by simpa [Set.mem_singleton_iff.mp hx.1] using hs₀_atom)
    rw [hdisj, measure_empty]
  have hrest : a.restrict (F : Set ℝ≥0) {s₀} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton s₀)]
    have hdisj : ({s₀} : Set ℝ≥0) ∩ (F : Set ℝ≥0) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx1, hx2⟩
      rw [Set.mem_singleton_iff] at hx1
      exact hs₀F (hx1 ▸ hx2)
    rw [hdisj, measure_empty]
  rw [hdiff, hrest, add_zero]

private lemma nodeFiniteSolution_empty (a : Measure ℝ≥0) (t : ℝ≥0) :
    nodeFiniteSolution a ∅ t = Real.exp (-(nodeCdf (nodeDiffuse a) t)) := by
  simp [nodeFiniteSolution]

private lemma nodeFiniteSolution_insert (a : Measure ℝ≥0) {F : Finset ℝ≥0} {s₀ : ℝ≥0}
    (hs₀ : s₀ ∉ F) (t : ℝ≥0) :
    nodeFiniteSolution a (insert s₀ F) t =
      if t < s₀ then nodeFiniteSolution a F t
      else (1 - nodeAtomWeight a s₀) * nodeFiniteSolution a F t := by
  unfold nodeFiniteSolution
  rw [Finset.filter_insert]
  by_cases hts : s₀ ≤ t
  · have hnot : ¬ t < s₀ := not_lt_of_ge hts
    rw [ite_eq_left hts, ite_eq_right hnot]
    have hnotfilter : s₀ ∉ F.filter (fun s => s ≤ t) := by
      intro hmem
      exact hs₀ (Finset.mem_filter.mp hmem).1
    rw [Finset.prod_insert hnotfilter]
    ring
  · have ht_lt : t < s₀ := lt_of_not_ge hts
    rw [ite_eq_right hts, ite_eq_left ht_lt]

private lemma nodeFiniteSolution_spec (a : Measure ℝ≥0) [IsFiniteMeasure a] :
    ∀ F : Finset ℝ≥0, (∀ s ∈ F, 0 < s ∧ s ∈ Measure.atoms a) →
      IsCadlag (nodeFiniteSolution a F) ∧
        ∀ t, nodeFiniteSolution a F t =
          1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeFiniteSolution a F) s ∂
            (nodeFiniteMeasure a F) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have hdiff_fin : IsFiniteMeasure (nodeDiffuse a) := by
      unfold nodeDiffuse; infer_instance
    have hdiff : IsCadlag (fun t : ℝ≥0 => Real.exp (-(nodeCdf (nodeDiffuse a) t))) ∧
        ∀ t, Real.exp (-(nodeCdf (nodeDiffuse a) t)) =
          1 - ∫ s in Set.Ioc 0 t,
            Function.leftLim (fun r : ℝ≥0 => Real.exp (-(nodeCdf (nodeDiffuse a) r))) s ∂
              (nodeDiffuse a) :=
      node_diffuse_solution (nodeDiffuse a) (nodeDiffuse_singleton_eq_zero a)
    have hfun_empty : nodeFiniteSolution a ∅ =
        fun t : ℝ≥0 => Real.exp (-(nodeCdf (nodeDiffuse a) t)) := by
      funext t
      exact nodeFiniteSolution_empty a t
    rw [nodeFiniteMeasure_empty, hfun_empty]
    exact hdiff
  | insert s₀ F hs₀ ih =>
    intro hcond
    have hcondF : ∀ s ∈ F, 0 < s ∧ s ∈ Measure.atoms a :=
      fun s hs => hcond s (Finset.mem_insert_of_mem hs)
    have hs₀_cond : 0 < s₀ ∧ s₀ ∈ Measure.atoms a := hcond s₀ (Finset.mem_insert_self s₀ F)
    obtain ⟨hf_cadlag, hf_eq⟩ := ih hcondF
    have hm_diff_fin : IsFiniteMeasure (nodeDiffuse a) := by
      unfold nodeDiffuse; infer_instance
    have hm_fin : IsFiniteMeasure (nodeFiniteMeasure a F) := by
      unfold nodeFiniteMeasure; infer_instance
    have hm0 : nodeFiniteMeasure a F {s₀} = 0 :=
      nodeFiniteMeasure_singleton_eq_zero a hs₀ hs₀_cond.2
    have hw0 : 0 ≤ nodeAtomWeight a s₀ := nodeAtomWeight_nonneg a s₀
    have hext := node_extend_solution hf_cadlag hf_eq hs₀_cond.1 hm0
      (nodeAtomWeight a s₀) hw0
    have hmeas_eq : nodeFiniteMeasure a (insert s₀ F) =
        nodeFiniteMeasure a F + ENNReal.ofReal (nodeAtomWeight a s₀) • Measure.dirac s₀ :=
      nodeFiniteMeasure_insert a hs₀
    have hfun_eq : nodeFiniteSolution a (insert s₀ F) =
        fun t : ℝ≥0 => if t < s₀ then nodeFiniteSolution a F t
          else (1 - nodeAtomWeight a s₀) * nodeFiniteSolution a F t := by
      funext t
      exact nodeFiniteSolution_insert a hs₀ t
    obtain ⟨hg_cadlag, hg_eq⟩ := hext
    constructor
    · simpa [hfun_eq] using hg_cadlag
    · intro t
      have h1 : nodeFiniteSolution a (insert s₀ F) t =
          (if t < s₀ then nodeFiniteSolution a F t
            else (1 - nodeAtomWeight a s₀) * nodeFiniteSolution a F t) := by
        rw [hfun_eq]
      have h2 : Function.leftLim (nodeFiniteSolution a (insert s₀ F)) =
          Function.leftLim (fun r : ℝ≥0 => if r < s₀ then nodeFiniteSolution a F r
            else (1 - nodeAtomWeight a s₀) * nodeFiniteSolution a F r) := by
        rw [hfun_eq]
      rw [h1, h2]
      have h := hg_eq t
      rwa [← hmeas_eq] at h

private noncomputable def nodeLimitSolution (a : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  Real.exp (-(nodeCdf (nodeDiffuse a) t)) *
    ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - nodeAtomWeight a s)

private lemma node_exists_finset_exhaust (A : Set ℝ≥0) (hA : A.Countable) :
    ∃ F : ℕ → Finset ℝ≥0, (∀ n, ∀ s ∈ F n, s ∈ A) ∧ Monotone F ∧
      (∀ s ∈ A, ∃ n, s ∈ F n) := by
  by_cases hne : A.Nonempty
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    let F : ℕ → Finset ℝ≥0 := fun n => (Finset.range (n + 1)).image e
    refine ⟨F, ?_, ?_, ?_⟩
    · intro n s hs
      rw [Finset.mem_image] at hs
      rw [he]
      exact ⟨hs.choose, hs.choose_spec.2⟩
    · intro m n hmn s hs
      rw [Finset.mem_image] at hs ⊢
      obtain ⟨k, hk, rfl⟩ := hs
      exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
        (Nat.succ_le_succ hmn)), rfl⟩
    · intro s hs
      rw [he] at hs
      obtain ⟨k, rfl⟩ := hs
      exact ⟨k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · simp
    · intro m n hmn; simp
    · intro s hs
      rw [hAempty] at hs
      exact hs.elim

private lemma node_tsum_atomWeight_le_univ (a : Measure ℝ≥0) [IsFiniteMeasure a] :
    (∑' s : ℝ≥0, nodeAtomWeight a s) ≤ (a Set.univ).toReal := by
  have hsum : Summable (fun s : ℝ≥0 => nodeAtomWeight a s) := node_summable_atoms_toReal
  have hle : (∑' s : ℝ≥0, a {s}) ≤ a Set.univ := by
    rw [node_tsum_measure_singleton_eq]
    exact measure_mono (Set.subset_univ _)
  have htsum_eq : (∑' s : ℝ≥0, nodeAtomWeight a s) = (a (Measure.atoms a)).toReal := by
    calc
      (∑' s : ℝ≥0, nodeAtomWeight a s) = (∑' s : ℝ≥0, a {s}).toReal :=
        (ENNReal.tsum_toReal_eq (fun s => measure_ne_top a _)).symm
      _ = (a (Measure.atoms a)).toReal := by rw [node_tsum_measure_singleton_eq]
  rw [htsum_eq]
  exact ENNReal.toReal_mono (measure_ne_top a _) (measure_mono (Set.subset_univ _))

private lemma node_abs_finset_prod_one_sub_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (F : Finset ι) : |∏ i ∈ F, (1 - w i)| ≤ Real.exp (∑ i ∈ F, w i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add, abs_mul]
    calc
      |1 - w a| * |∏ i ∈ s, (1 - w i)| ≤ Real.exp (w a) * Real.exp (∑ i ∈ s, w i) :=
        mul_le_mul (node_abs_one_sub_le_exp (hw a)) ih (abs_nonneg _) (Real.exp_pos _).le

private lemma node_tprod_split_finset {w : ℝ≥0 → ℝ} (hsum : Summable w)
    (F : Finset ℝ≥0) {S : Set ℝ≥0} (hFS : (F : Set ℝ≥0) ⊆ S) :
    (∏' x : S, (1 - w (x : ℝ≥0))) =
      (∏ x ∈ F, (1 - w x)) *
        ∏' x : ((S \ (F : Set ℝ≥0)) : Set ℝ≥0), (1 - w (x : ℝ≥0)) := by
  have hmult : ∀ U : Set ℝ≥0, Multipliable (fun x : U => 1 - w (x : ℝ≥0)) := by
    intro U
    have hsumU : Summable (fun x : U => w (x : ℝ≥0)) :=
      hsum.comp_injective Subtype.coe_injective
    have h := Real.multipliable_one_add_of_summable (f := fun x : U => -w (x : ℝ≥0)) hsumU.neg
    simpa [sub_eq_add_neg] using h
  have hdisj : Disjoint (F : Set ℝ≥0) (S \ (F : Set ℝ≥0)) := by
    rw [Set.disjoint_left]
    intro x hxF hxSF
    exact hxSF.2 hxF
  have hunion : (F : Set ℝ≥0) ∪ (S \ (F : Set ℝ≥0)) = S := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (hxF | ⟨hxS, _⟩)
      · exact hFS hxF
      · exact hxS
    · intro hxS
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · exact Or.inr ⟨hxS, hxF⟩
  have h := Multipliable.tprod_union_disjoint (f := fun x : ℝ≥0 => 1 - w x)
    (s := (F : Set ℝ≥0)) (t := (S \ (F : Set ℝ≥0) : Set ℝ≥0)) hdisj (hmult _) (hmult _)
  rw [hunion] at h
  rw [h]
  congr 1
  simpa using (Finset.tprod_subtype F (fun x : ℝ≥0 => 1 - w x))

private lemma node_exp_sub_one_le_exp_mul {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ Real.exp M * x := by
  have h1 : 1 - Real.exp (-x) ≤ x := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have h2 : 0 ≤ 1 - Real.exp (-x) := by
    have h := Real.exp_le_exp.mpr (by linarith : -x ≤ 0)
    have h0 : Real.exp (0 : ℝ) = 1 := Real.exp_zero
    linarith
  have h3 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    simp
  rw [h3]
  have hxexp : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr hxM
  calc
    Real.exp x * (1 - Real.exp (-x)) ≤ Real.exp M * (1 - Real.exp (-x)) :=
      mul_le_mul_of_nonneg_right hxexp h2
    _ ≤ Real.exp M * x := mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le

private lemma node_tsum_subset_le {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : Summable w) {S T : Set α} (hST : S ⊆ T) :
    (∑' x : S, w x) ≤ ∑' x : T, w x := by
  let e : S → T := fun x => ⟨x.1, hST x.2⟩
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : T => (z : α)) hxy
  have hsS : Summable (fun x : S => w x) := hsum.comp_injective Subtype.coe_injective
  have hsT : Summable (fun x : T => w x) := hsum.comp_injective Subtype.coe_injective
  exact Summable.tsum_le_tsum_of_inj e he (fun y _ => hw y.1) (fun x => le_rfl) hsS hsT

private lemma node_tsum_subtype_le_tsum {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : Summable w) (S : Set α) :
    (∑' x : S, w x) ≤ ∑' x : α, w x := by
  rw [tsum_subtype]
  refine Summable.tsum_le_tsum (fun x => ?_) (hsum.indicator S) hsum
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hw x]

private lemma node_tendsto_finset_atTop_of_exhaust {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) (hmono : Monotone F)
    (hcov : ∀ s : α, ∃ n, s ∈ F n) :
    Tendsto F atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro S0
  have hfinite : ∃ N, ∀ s ∈ S0, s ∈ F N := by
    induction S0 using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert s S _ ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := hcov s
      refine ⟨max N M, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with hxs | hxS
      · rw [hxs]
        exact hmono (le_max_right N M) hM
      · exact hmono (le_max_left N M) (hN x hxS)
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := hfinite
  refine ⟨N, fun n hn => ?_⟩
  rw [Finset.subset_iff]
  intro x hx
  exact hmono hn (hN x hx)

private lemma node_tendsto_tsum_compl_atoms_Ioi_zero (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : ℕ → Finset ℝ≥0) (hF : ∀ n, ∀ s ∈ F n, 0 < s ∧ s ∈ Measure.atoms a)
    (hmono : Monotone F)
    (hcover : ∀ s : ℝ≥0, 0 < s → s ∈ Measure.atoms a → ∃ n, s ∈ F n) :
    Tendsto (fun n => ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
      (a {(s : ℝ≥0)}).toReal) atTop (𝓝 0) := by
  classical
  let w : ℝ≥0 → ℝ := fun s => (a {s}).toReal
  let S : Set ℝ≥0 := Set.Ioi (0 : ℝ≥0) ∩ Measure.atoms a
  let F' : ℕ → Finset S := fun n =>
    (F n).attach.image (fun x => (⟨x.1, hF n x.1 x.2⟩ : S))
  have hF'_mem : ∀ n (s : S), s ∈ F' n ↔ s.1 ∈ F n := by
    intro n s
    dsimp [F']
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxs⟩
      have hx' : x.1 ∈ F n := x.2
      have hv : x.1 = s.1 := congrArg Subtype.val hxs
      rwa [← hv]
    · intro hs
      refine ⟨⟨s.1, hs⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      rfl
  have hF'_mono : Monotone F' := by
    intro m n hmn s hs
    rw [hF'_mem] at hs ⊢
    exact hmono hmn hs
  have hF'_cov : ∀ s : S, ∃ n, s ∈ F' n := by
    intro s
    obtain ⟨n, hn⟩ := hcover s.1 s.2.1 s.2.2
    exact ⟨n, (hF'_mem n s).mpr hn⟩
  have hF'_atTop : Tendsto F' atTop atTop :=
    node_tendsto_finset_atTop_of_exhaust F' hF'_mono hF'_cov
  have hcomp : Tendsto (fun n => ∑' x : {x : S // x ∉ F' n}, w (x : S)) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (fun x : S => w (x : ℝ≥0))).comp hF'_atTop
  have h_eq : ∀ n : ℕ,
      (∑' x : {x : S // x ∉ F' n}, w (x : S)) =
        ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0), w s := by
    intro n
    let g : ℝ≥0 → ℝ := fun x =>
      if hx : x ∈ S then (if x ∈ F n then (0 : ℝ) else w x) else 0
    have h1 : (∑' x : {x : S // x ∉ F' n}, w (x : S)) =
        ∑' x : S, ({x : S | x ∉ F' n}).indicator (fun y : S => w (y : ℝ≥0)) x := by
      exact tsum_subtype ({x : S | x ∉ F' n} : Set S) (fun y : S => w (y : ℝ≥0))
    have h2 : (∑' x : S, ({x : S | x ∉ F' n}).indicator (fun y : S => w (y : ℝ≥0)) x) =
        ∑' x : S, (if x ∈ F' n then (0 : ℝ) else w (x : ℝ≥0)) := by
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ F' n
      · simp [hx]
      · simp [hx]
    have h3a : (∑' x : S, (if x ∈ F' n then (0 : ℝ) else w (x : ℝ≥0))) =
        ∑' x : S, g (x : ℝ≥0) := by
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ F' n
      · have hxF : (x : ℝ≥0) ∈ F n := (hF'_mem n x).mp hx
        simp [g, x.2, hx, hxF]
      · have hxF : (x : ℝ≥0) ∉ F n := fun h => hx ((hF'_mem n x).mpr h)
        simp [g, x.2, hx, hxF]
    have h3 : (∑' x : S, (if x ∈ F' n then (0 : ℝ) else w (x : ℝ≥0))) =
        ∑' x : ℝ≥0, S.indicator g x := by
      rw [h3a, tsum_subtype S g]
    have h4 : (∑' x : ℝ≥0, S.indicator g x) =
        ∑' x : ℝ≥0, (Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)).indicator w x := by
      refine tsum_congr fun x => ?_
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ≥0)
      · by_cases hxF : x ∈ F n
        · have hxdiff : x ∉ Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0) := fun h => h.2 hxF
          simp [Set.indicator_of_notMem, hxdiff, g, hxF]
        · by_cases hxA : x ∈ Measure.atoms a
          · have hxS : x ∈ S := ⟨hx0, hxA⟩
            simp [Set.indicator_of_mem, hx0, hxF, g, hxS]
          · have hw0 : w x = 0 := by
              have h0 : a {x} = 0 := node_measure_singleton_eq_zero_of_notMem_atoms hxA
              simp [w, h0]
            have hxS : x ∉ S := fun h => hxA h.2
            simp [Set.indicator_of_mem, hx0, hxF, g, hxS, hw0]
      · have hxdiff : x ∉ Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0) := fun h => hx0 h.1
        have hxS : x ∉ S := fun h => hx0 h.1
        simp [Set.indicator_of_notMem, hxdiff, g, hxS]
    calc
      (∑' x : {x : S // x ∉ F' n}, w (x : S)) =
          ∑' x : S, ({x : S | x ∉ F' n}).indicator (fun y : S => w (y : ℝ≥0)) x := h1
      _ = ∑' x : S, (if x ∈ F' n then (0 : ℝ) else w (x : ℝ≥0)) := h2
      _ = ∑' x : ℝ≥0, S.indicator g x := h3
      _ = ∑' x : ℝ≥0, (Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)).indicator w x := h4
      _ = ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0), w s := by rw [tsum_subtype]
  exact hcomp.congr' (Eventually.of_forall fun n => h_eq n)

private lemma node_finiteSolution_sub_limit_bound (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : Finset ℝ≥0) (hF : ∀ s ∈ F, 0 < s) (t : ℝ≥0) :
    |nodeFiniteSolution a F t - nodeLimitSolution a t| ≤
      Real.exp (2 * (a Set.univ).toReal) *
        ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s := by
  classical
  let w : ℝ≥0 → ℝ := nodeAtomWeight a
  let G : Finset ℝ≥0 := F.filter (fun s => s ≤ t)
  let E : ℝ := Real.exp (-(nodeCdf (nodeDiffuse a) t))
  let P : ℝ := ∏ s ∈ G, (1 - w s)
  let T : Set ℝ≥0 := (Set.Ioc (0 : ℝ≥0) t \ (G : Set ℝ≥0) : Set ℝ≥0)
  let R : ℝ := ∏' s : T, (1 - w (s : ℝ≥0))
  have hGsub : (G : Set ℝ≥0) ⊆ Set.Ioc (0 : ℝ≥0) t := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨hF x hx.1, hx.2⟩
  have hsum : Summable w := node_summable_atoms_toReal
  have hw0 : ∀ s, 0 ≤ w s := nodeAtomWeight_nonneg a
  have hM0 : 0 ≤ (a Set.univ).toReal := ENNReal.toReal_nonneg
  have htotal : (∑' s : ℝ≥0, w s) ≤ (a Set.univ).toReal := node_tsum_atomWeight_le_univ a
  have hS_eq : (∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - w (s : ℝ≥0))) = P * R := by
    exact node_tprod_split_finset hsum G hGsub
  have hlim_eq : nodeLimitSolution a t = E * (P * R) := by
    simp only [nodeLimitSolution, E, P, R, T, w, hS_eq]
  have hfin_eq : nodeFiniteSolution a F t = E * P := by
    simp [nodeFiniteSolution, E, P, G, w]
  have hdiff_fin : IsFiniteMeasure (nodeDiffuse a) := by
    unfold nodeDiffuse; infer_instance
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [nodeCdf_nonneg (nodeDiffuse a) t])
  have hP_bound : |P| ≤ Real.exp (∑ s ∈ G, w s) := node_abs_finset_prod_one_sub_le hw0 G
  have hG_le_total : ∑ s ∈ G, w s ≤ ∑' s : ℝ≥0, w s := hsum.sum_le_tsum G (fun i _ => hw0 i)
  have hP_bound2 : |P| ≤ Real.exp (a Set.univ).toReal :=
    hP_bound.trans (Real.exp_le_exp.mpr (hG_le_total.trans htotal))
  have hsumT : Summable (fun s : T => w (s : ℝ≥0)) :=
    hsum.comp_injective Subtype.coe_injective
  have hR_bound : |R - 1| ≤ Real.exp (∑' s : T, w (s : ℝ≥0)) - 1 :=
    node_norm_tprod_one_sub_sub_one_le (fun s => hw0 (s : ℝ≥0)) hsumT
  have hT_sub : T ⊆ ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0) := by
    intro x hx
    rw [Set.mem_sdiff] at hx
    refine ⟨hx.1.1, ?_⟩
    intro hxF
    apply hx.2
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hxF, hx.1.2⟩
  have hsumT_le : (∑' s : T, w (s : ℝ≥0)) ≤
      ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), w s :=
    node_tsum_subset_le hw0 hsum hT_sub
  have hsumT_le_M : (∑' s : T, w (s : ℝ≥0)) ≤ (a Set.univ).toReal :=
    hsumT_le.trans ((node_tsum_subtype_le_tsum hw0 hsum _).trans htotal)
  have hsumT_nonneg : 0 ≤ ∑' s : T, w (s : ℝ≥0) :=
    tsum_nonneg (fun s => hw0 (s : ℝ≥0))
  have hR_bound2 : |R - 1| ≤ Real.exp (a Set.univ).toReal * ∑' s : T, w (s : ℝ≥0) :=
    hR_bound.trans (node_exp_sub_one_le_exp_mul hsumT_nonneg hsumT_le_M)
  have hdiff_eq : nodeFiniteSolution a F t - nodeLimitSolution a t = E * P * (1 - R) := by
    rw [hfin_eq, hlim_eq]
    ring
  have hPR : |P| * |R - 1| ≤
      Real.exp (a Set.univ).toReal * (Real.exp (a Set.univ).toReal * ∑' s : T, w (s : ℝ≥0)) :=
    mul_le_mul hP_bound2 hR_bound2 (abs_nonneg _) (by positivity)
  have hfinal : E * (|P| * |R - 1|) ≤
      Real.exp (2 * (a Set.univ).toReal) * ∑' s : T, w (s : ℝ≥0) := by
    calc
      E * (|P| * |R - 1|) ≤ 1 * (Real.exp (a Set.univ).toReal *
          (Real.exp (a Set.univ).toReal * ∑' s : T, w (s : ℝ≥0))) := by
        gcongr
      _ = Real.exp (2 * (a Set.univ).toReal) * ∑' s : T, w (s : ℝ≥0) := by
        rw [show 2 * (a Set.univ).toReal = (a Set.univ).toReal + (a Set.univ).toReal by ring,
          Real.exp_add]
        ring
  calc
    |nodeFiniteSolution a F t - nodeLimitSolution a t|
        = |E * P * (1 - R)| := by rw [hdiff_eq]
    _ = E * (|P| * |R - 1|) := by
      rw [abs_mul, abs_mul, abs_of_pos hE_pos, abs_sub_comm (1 : ℝ) R]
      ring
    _ ≤ Real.exp (2 * (a Set.univ).toReal) * ∑' s : T, w (s : ℝ≥0) := hfinal
    _ ≤ Real.exp (2 * (a Set.univ).toReal) *
        ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s := by
      exact mul_le_mul_of_nonneg_left hsumT_le (Real.exp_pos _).le

private lemma node_abs_leftLim_sub_leftLim_le_of_uniform {f g : ℝ≥0 → ℝ}
    (hf : IsCadlag f) (hg : IsCadlag g) {ε : ℝ}
    (h : ∀ t, |f t - g t| ≤ ε) (t : ℝ≥0) :
    |Function.leftLim f t - Function.leftLim g t| ≤ ε := by
  by_cases ht : t = 0
  · subst ht
    rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := g) (a := 0) (fun _ => zero_le)]
    exact h 0
  · have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    by_contra hgt
    push Not at hgt
    let δ : ℝ := (|Function.leftLim f t - Function.leftLim g t| - ε) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hfl := Metric.tendsto_nhds.mp (hf.tendsto_nhdsLT_leftLim t) δ hδ
    have hgl := Metric.tendsto_nhds.mp (hg.tendsto_nhdsLT_leftLim t) δ hδ
    obtain ⟨r, hrfl, hrgl⟩ := (hfl.and hgl).exists
    rw [Real.dist_eq] at hrfl hrgl
    have hrfl' : |Function.leftLim f t - f r| < δ := by
      rwa [abs_sub_comm] at hrfl
    have hfrg : |f r - g r| ≤ ε := h r
    have htri1 : |Function.leftLim f t - Function.leftLim g t| ≤
        |Function.leftLim f t - f r| + |f r - Function.leftLim g t| :=
      abs_sub_le (Function.leftLim f t) (f r) (Function.leftLim g t)
    have htri2 : |f r - Function.leftLim g t| ≤
        |f r - g r| + |g r - Function.leftLim g t| :=
      abs_sub_le (f r) (g r) (Function.leftLim g t)
    dsimp [δ] at hδ hrfl' hrgl
    linarith

private lemma node_limitSolution_cadlag_and_uniform (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : ℕ → Finset ℝ≥0) (hF : ∀ n, ∀ s ∈ F n, 0 < s ∧ s ∈ Measure.atoms a)
    (hmono : Monotone F)
    (hcover : ∀ s : ℝ≥0, 0 < s → s ∈ Measure.atoms a → ∃ n, s ∈ F n) :
    IsCadlag (nodeLimitSolution a) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t,
        |nodeFiniteSolution a (F n) t - nodeLimitSolution a t| ≤ ε := by
  let M : ℝ := (a Set.univ).toReal
  let C : ℝ := Real.exp (2 * M)
  have hCpos : 0 < C := Real.exp_pos _
  have hlimsum : Tendsto (fun n => ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
      nodeAtomWeight a s) atTop (𝓝 0) :=
    node_tendsto_tsum_compl_atoms_Ioi_zero a F hF hmono hcover
  have hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t,
      |nodeFiniteSolution a (F n) t - nodeLimitSolution a t| ≤ ε := by
    intro ε hε
    have hev : ∀ᶠ n in atTop,
        dist (∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
          nodeAtomWeight a s) 0 < ε / C :=
      Metric.tendsto_nhds.mp hlimsum (ε / C) (div_pos hε hCpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn t => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    have hsum_nonneg : 0 ≤ ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
        nodeAtomWeight a s := tsum_nonneg (fun s => nodeAtomWeight_nonneg a s)
    have hsum_lt : ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
        nodeAtomWeight a s < ε / C := by
      rwa [abs_of_nonneg hsum_nonneg] at hdist
    have hbound := node_finiteSolution_sub_limit_bound a (F n) (fun s hs => (hF n s hs).1) t
    exact (calc
      |nodeFiniteSolution a (F n) t - nodeLimitSolution a t|
          ≤ C * ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
              nodeAtomWeight a s := hbound
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hsum_lt hCpos
      _ = ε := by field_simp).le
  have hcad_n : ∀ n, IsCadlag (nodeFiniteSolution a (F n)) := fun n =>
    (nodeFiniteSolution_spec a (F n) (hF n)).1
  exact ⟨isCadlag_of_uniform_limit hcad_n hconv, hconv⟩

private lemma node_exists_finset_exhaust_Ioi (a : Measure ℝ≥0) [IsFiniteMeasure a] :
    ∃ F : ℕ → Finset ℝ≥0,
      (∀ n, ∀ s ∈ F n, 0 < s ∧ s ∈ Measure.atoms a) ∧
      Monotone F ∧
      (∀ s : ℝ≥0, 0 < s → s ∈ Measure.atoms a → ∃ n, s ∈ F n) := by
  let A : Set ℝ≥0 := Set.Ioi (0 : ℝ≥0) ∩ Measure.atoms a
  have hA : A.Countable := (countable_atoms a).mono Set.inter_subset_right
  obtain ⟨F, hFsub, hmono, hcov⟩ := node_exists_finset_exhaust A hA
  refine ⟨F, ?_, hmono, ?_⟩
  · intro n s hs
    have hsA : s ∈ A := hFsub n s hs
    exact ⟨hsA.1, hsA.2⟩
  · intro s hs0 hsA
    exact hcov s ⟨hs0, hsA⟩

private lemma node_measure_subset_atoms_toReal (a : Measure ℝ≥0) [IsFiniteMeasure a]
    {S : Set ℝ≥0} (_hS : S ⊆ Measure.atoms a) (hSc : S.Countable) :
    (a S).toReal = ∑' s : S, (a {(s : ℝ≥0)}).toReal := by
  have hsum : (∑' s : S, a {(s : ℝ≥0)}) = a S := by
    have h0 := MeasureTheory.tsum_measure_preimage_singleton (μ := a) hSc
      (f := id) (fun y _ => measurableSet_singleton y)
    simpa using h0
  rw [← hsum, ENNReal.tsum_toReal_eq (fun s => measure_ne_top a _)]

private lemma nodeFiniteMeasure_add_residual (a : Measure ℝ≥0) [IsFiniteMeasure a]
    {F : Finset ℝ≥0} (hF : (F : Set ℝ≥0) ⊆ Measure.atoms a) :
    nodeFiniteMeasure a F + a.restrict (Measure.atoms a \ (F : Set ℝ≥0)) = a := by
  classical
  have hatoms_count : (Measure.atoms a).Countable := countable_atoms a
  have hatoms_meas : MeasurableSet (Measure.atoms a) := hatoms_count.measurableSet
  have hres_meas : MeasurableSet (Measure.atoms a \ (F : Set ℝ≥0)) :=
    (hatoms_count.mono Set.sdiff_subset).measurableSet
  have hdisj : Disjoint (F : Set ℝ≥0) (Measure.atoms a \ (F : Set ℝ≥0)) := by
    rw [Set.disjoint_left]
    intro x hxF hx
    exact hx.2 hxF
  have hun : (F : Set ℝ≥0) ∪ (Measure.atoms a \ (F : Set ℝ≥0)) = Measure.atoms a := by
    ext x
    constructor
    · rintro (hxF | ⟨hxA, _⟩)
      · exact hF hxF
      · exact hxA
    · intro hxA
      by_cases hxF : x ∈ (F : Set ℝ≥0)
      · exact Or.inl hxF
      · exact Or.inr ⟨hxA, hxF⟩
  have hrestrict_atoms : a.restrict (Measure.atoms a) =
      a.restrict (F : Set ℝ≥0) + a.restrict (Measure.atoms a \ (F : Set ℝ≥0)) := by
    calc
      a.restrict (Measure.atoms a) =
          a.restrict ((F : Set ℝ≥0) ∪ (Measure.atoms a \ (F : Set ℝ≥0))) := by rw [hun]
      _ = _ := Measure.restrict_union hdisj hres_meas
  calc
    nodeFiniteMeasure a F + a.restrict (Measure.atoms a \ (F : Set ℝ≥0))
        = (a.restrict (Measure.atoms a)ᶜ + a.restrict (F : Set ℝ≥0)) +
            a.restrict (Measure.atoms a \ (F : Set ℝ≥0)) := by
          rw [nodeFiniteMeasure, nodeDiffuse]
    _ = a.restrict (Measure.atoms a)ᶜ +
          (a.restrict (F : Set ℝ≥0) + a.restrict (Measure.atoms a \ (F : Set ℝ≥0))) := by
          rw [add_assoc]
    _ = a.restrict (Measure.atoms a)ᶜ + a.restrict (Measure.atoms a) := by
          rw [hrestrict_atoms]
    _ = a.restrict (Measure.atoms a) + a.restrict (Measure.atoms a)ᶜ := by rw [add_comm]
    _ = a := Measure.restrict_add_restrict_compl hatoms_meas

private lemma node_residual_measure_real_le_tsum (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : Finset ℝ≥0) (t : ℝ≥0) :
    (a.restrict (Measure.atoms a \ (F : Set ℝ≥0))).real (Set.Ioc 0 t) ≤
      ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s := by
  classical
  let S : Set ℝ≥0 := (Set.Ioi (0 : ℝ≥0) ∩ Measure.atoms a) \ (F : Set ℝ≥0)
  have hSsub : S ⊆ Measure.atoms a := fun x hx => hx.1.2
  have hScount : S.Countable := (countable_atoms a).mono hSsub
  have hsub : Set.Ioc (0 : ℝ≥0) t ∩ (Measure.atoms a \ (F : Set ℝ≥0)) ⊆ S := by
    intro x hx
    exact ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩
  have hmeasure_le : (a.restrict (Measure.atoms a \ (F : Set ℝ≥0))) (Set.Ioc 0 t) ≤ a S := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact measure_mono hsub
  have hreal_le : (a.restrict (Measure.atoms a \ (F : Set ℝ≥0))).real (Set.Ioc 0 t) ≤
      (a S).toReal := by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top a _) hmeasure_le
  have hEq : (a S).toReal = ∑' s : S, nodeAtomWeight a s := by
    simpa [nodeAtomWeight] using node_measure_subset_atoms_toReal a hSsub hScount
  have hS_sub : S ⊆ ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0) := by
    intro x hx
    exact ⟨hx.1.1, hx.2⟩
  have hsum_le : (∑' s : S, nodeAtomWeight a s) ≤
      ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s :=
    node_tsum_subset_le (fun s => nodeAtomWeight_nonneg a s)
      node_summable_atoms_toReal hS_sub
  exact hreal_le.trans (hEq.le.trans hsum_le)

private lemma node_integral_diff_nodeFiniteMeasure_le (a : Measure ℝ≥0) [IsFiniteMeasure a]
    {F : Finset ℝ≥0} (hF : (F : Set ℝ≥0) ⊆ Measure.atoms a)
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) {C : ℝ}
    (hC : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, |Function.leftLim f s| ≤ C) :
    |(∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a) -
      (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂nodeFiniteMeasure a F)| ≤
        C * ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s := by
  classical
  let ν := nodeFiniteMeasure a F
  let ρ := a.restrict (Measure.atoms a \ (F : Set ℝ≥0))
  have hdecomp : a = ν + ρ := (nodeFiniteMeasure_add_residual a hF).symm
  have hν_fin : IsFiniteMeasure ν := by
    unfold ν nodeFiniteMeasure nodeDiffuse
    infer_instance
  have hρ_fin : IsFiniteMeasure ρ := by
    unfold ρ
    infer_instance
  have hν_int : Integrable (Function.leftLim f) (ν.restrict (Set.Ioc 0 t)) :=
    node_integrableOn_leftLim_Ioc_sub (m := ν) hf 0 t
  have hρ_int : Integrable (Function.leftLim f) (ρ.restrict (Set.Ioc 0 t)) :=
    node_integrableOn_leftLim_Ioc_sub (m := ρ) hf 0 t
  have hsplit : (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a) =
      (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ν) +
        ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ρ := by
    have hrest : a.restrict (Set.Ioc 0 t) =
        ν.restrict (Set.Ioc 0 t) + ρ.restrict (Set.Ioc 0 t) := by
      rw [← Measure.restrict_add, hdecomp]
    calc
      (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a)
          = ∫ s, Function.leftLim f s ∂(a.restrict (Set.Ioc 0 t)) := rfl
      _ = ∫ s, Function.leftLim f s ∂(ν.restrict (Set.Ioc 0 t) + ρ.restrict (Set.Ioc 0 t)) := by
            rw [hrest]
      _ = (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ν) +
            ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ρ :=
            integral_add_measure hν_int hρ_int
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 ⟨le_rfl, by positivity⟩)
  have hdiff : (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a) -
      (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ν) =
        ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ρ := by linarith
  have hbound : |∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ρ| ≤ C * ρ.real (Set.Ioc 0 t) := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ _) (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hC s ⟨by positivity, hs.2⟩)
  have hρ_le := node_residual_measure_real_le_tsum a F t
  calc
    |(∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a) -
      (∫ s in Set.Ioc 0 t, Function.leftLim f s ∂nodeFiniteMeasure a F)|
        = |∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ρ| := by
          rw [hdiff]
    _ ≤ C * ρ.real (Set.Ioc 0 t) := hbound
    _ ≤ C * ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s :=
          mul_le_mul_of_nonneg_left hρ_le hC0

private lemma node_tendsto_integral_leftLim_nodeFiniteMeasure (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : ℕ → Finset ℝ≥0) (hF : ∀ n, ∀ s ∈ F n, 0 < s ∧ s ∈ Measure.atoms a)
    (hmono : Monotone F)
    (hcover : ∀ s : ℝ≥0, 0 < s → s ∈ Measure.atoms a → ∃ n, s ∈ F n)
    (t : ℝ≥0) :
    Tendsto (fun n => ∫ s in Set.Ioc 0 t,
      Function.leftLim (nodeFiniteSolution a (F n)) s ∂nodeFiniteMeasure a (F n))
      atTop (𝓝 (∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a)) := by
  classical
  obtain ⟨hcad, hconv⟩ := node_limitSolution_cadlag_and_uniform a F hF hmono hcover
  let M : ℝ := (a Set.univ).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨C, hC0, hC⟩ := node_bdd_abs_of_isCadlag hcad t
  let g : ℝ≥0 → ℝ := Function.leftLim (nodeLimitSolution a)
  have hsum_tend : Tendsto (fun n => ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
      nodeAtomWeight a s) atTop (𝓝 0) :=
    node_tendsto_tsum_compl_atoms_Ioi_zero a F hF hmono hcover
  have hsum_nonneg : ∀ n : ℕ, 0 ≤
      ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0), nodeAtomWeight a s :=
    fun n => tsum_nonneg (fun s => nodeAtomWeight_nonneg a s)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ1 : ℝ := ε / (3 * (M + 1))
  let δ2 : ℝ := ε / (3 * (C + 1))
  have hδ1pos : 0 < δ1 := by dsimp [δ1]; positivity
  have hδ2pos : 0 < δ2 := by dsimp [δ2]; positivity
  obtain ⟨N1, hN1⟩ := hconv δ1 hδ1pos
  have hev2 : ∀ᶠ n in atTop,
      dist (∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
        nodeAtomWeight a s) 0 < δ2 :=
    Metric.tendsto_nhds.mp hsum_tend δ2 hδ2pos
  rw [Filter.eventually_atTop] at hev2
  obtain ⟨N2, hN2⟩ := hev2
  refine eventually_atTop.2 ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  let fₙ : ℝ≥0 → ℝ := nodeFiniteSolution a (F n)
  let f : ℝ≥0 → ℝ := nodeLimitSolution a
  let ν : Measure ℝ≥0 := nodeFiniteMeasure a (F n)
  let In : ℝ := ∫ s in Set.Ioc 0 t, Function.leftLim fₙ s ∂ν
  let Jn : ℝ := ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂ν
  let I : ℝ := ∫ s in Set.Ioc 0 t, Function.leftLim f s ∂a
  have hfₙ_cad : IsCadlag fₙ := (nodeFiniteSolution_spec a (F n) (hF n)).1
  have hν_fin : IsFiniteMeasure ν := by
    unfold ν nodeFiniteMeasure nodeDiffuse
    infer_instance
  have hgn_diff : ∀ s, |Function.leftLim fₙ s - Function.leftLim f s| ≤ δ1 :=
    node_abs_leftLim_sub_leftLim_le_of_uniform hfₙ_cad hcad (hN1 n hn1)
  have hgn_int : Integrable (Function.leftLim fₙ) (ν.restrict (Set.Ioc 0 t)) :=
    node_integrableOn_leftLim_Ioc_sub (m := ν) hfₙ_cad 0 t
  have hgν_int : Integrable (Function.leftLim f) (ν.restrict (Set.Ioc 0 t)) :=
    node_integrableOn_leftLim_Ioc_sub (m := ν) hcad 0 t
  have hfirst_eq : In - Jn = ∫ s in Set.Ioc 0 t, (Function.leftLim fₙ s - g s) ∂ν := by
    dsimp [In, Jn, g]
    rw [← integral_sub hgn_int hgν_int]
  have hfirst_bound : |In - Jn| ≤ δ1 * ν.real (Set.Ioc 0 t) := by
    rw [hfirst_eq, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) (fun s _ => by
      rw [Real.norm_eq_abs]
      exact hgn_diff s)
  have hν_le_M : ν.real (Set.Ioc 0 t) ≤ M := by
    have hdecomp : a = ν + a.restrict (Measure.atoms a \ (F n : Set ℝ≥0)) := by
      dsimp [ν]
      exact (nodeFiniteMeasure_add_residual a (fun s hs => (hF n s hs).2)).symm
    have hmeasure_le : ν (Set.Ioc 0 t) ≤ a (Set.Ioc 0 t) := by
      rw [hdecomp, Measure.add_apply]
      exact le_add_right le_rfl
    have hreal_le : ν.real (Set.Ioc 0 t) ≤ (a (Set.Ioc 0 t)).toReal :=
      ENNReal.toReal_mono (measure_ne_top a _) hmeasure_le
    have hmono : (a (Set.Ioc 0 t)).toReal ≤ (a Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top a _) (measure_mono (Set.subset_univ _))
    simpa [Measure.real, M] using hreal_le.trans hmono
  have hfirst_lt : |In - Jn| < ε / 3 := by
    have h1 : δ1 * ν.real (Set.Ioc 0 t) ≤ δ1 * M :=
      mul_le_mul_of_nonneg_left hν_le_M hδ1pos.le
    have h2 : δ1 * M < δ1 * (M + 1) :=
      mul_lt_mul_of_pos_left (by linarith : M < M + 1) hδ1pos
    have h3 : δ1 * (M + 1) = ε / 3 := by
      dsimp [δ1]
      field_simp
    linarith
  have hsecond_bound : |Jn - I| ≤
      C * ∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
        nodeAtomWeight a s := by
    have h := node_integral_diff_nodeFiniteMeasure_le a (F := F n)
      (fun s hs => (hF n s hs).2) hcad t (C := C) (fun s hs => (hC s hs).2)
    dsimp [Jn, I, g, ν]
    rw [abs_sub_comm]
    exact h
  have hsum_lt : (∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
      nodeAtomWeight a s) < δ2 := by
    have hdist := hN2 n hn2
    rw [Real.dist_eq, sub_zero] at hdist
    rwa [abs_of_nonneg (hsum_nonneg n)] at hdist
  have hsecond_lt : |Jn - I| < ε / 3 := by
    have h1 : C * (∑' s : ((Set.Ioi (0 : ℝ≥0) \ (F n : Set ℝ≥0)) : Set ℝ≥0),
        nodeAtomWeight a s) ≤ C * δ2 :=
      mul_le_mul_of_nonneg_left hsum_lt.le hC0
    have h2 : C * δ2 < (C + 1) * δ2 :=
      mul_lt_mul_of_pos_right (by linarith : C < C + 1) hδ2pos
    have h3 : (C + 1) * δ2 = ε / 3 := by
      dsimp [δ2]
      field_simp
    linarith
  rw [Real.dist_eq]
  change |In - I| < ε
  have htri : |(∫ s in Set.Ioc 0 t, Function.leftLim (nodeFiniteSolution a (F n)) s
        ∂nodeFiniteMeasure a (F n)) -
      (∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a)| ≤
      |In - Jn| + |Jn - I| :=
    abs_sub_le In Jn I
  have h2ε : ε / 3 + ε / 3 < ε := by linarith
  linarith

private lemma nodeLimitSolution_eq_one_sub_integral (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (F : ℕ → Finset ℝ≥0) (hF : ∀ n, ∀ s ∈ F n, 0 < s ∧ s ∈ Measure.atoms a)
    (hmono : Monotone F)
    (hcover : ∀ s : ℝ≥0, 0 < s → s ∈ Measure.atoms a → ∃ n, s ∈ F n)
    (t : ℝ≥0) :
    nodeLimitSolution a t =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a := by
  obtain ⟨_, hconv⟩ := node_limitSolution_cadlag_and_uniform a F hF hmono hcover
  have hint := node_tendsto_integral_leftLim_nodeFiniteMeasure a F hF hmono hcover t
  have hconv_t : Tendsto (fun n => nodeFiniteSolution a (F n) t) atTop
      (𝓝 (nodeLimitSolution a t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 2) (by linarith)
    exact eventually_atTop.2 ⟨N, fun n hn => by
      rw [Real.dist_eq]
      have h := hN n hn t
      linarith⟩
  have hright : Tendsto (fun n => 1 - ∫ s in Set.Ioc 0 t,
      Function.leftLim (nodeFiniteSolution a (F n)) s ∂nodeFiniteMeasure a (F n))
      atTop (𝓝 (1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a)) :=
    tendsto_const_nhds.sub hint
  have hleft : Tendsto (fun n => nodeFiniteSolution a (F n) t) atTop
      (𝓝 (1 - ∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a)) :=
    hright.congr' (Eventually.of_forall fun n =>
      ((nodeFiniteSolution_spec a (F n) (hF n)).2 t).symm)
  exact tendsto_nhds_unique hconv_t hleft

end FiniteSolution

section PublicTargets

variable {a : Measure ℝ≥0} [IsFiniteMeasure a] {z : ℝ≥0 → ℝ}

private lemma node_leftLim_sub {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (s : ℝ≥0) :
    Function.leftLim (fun t : ℝ≥0 => f t - g t) s =
      Function.leftLim f s - Function.leftLim g s := by
  by_cases hs : s = 0
  · subst s
    rw [leftLim_eq_of_isBot (f := fun t => f t - g t) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => zero_le),
      leftLim_eq_of_isBot (f := g) (a := 0) (fun _ => zero_le)]
  · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).sub (hg.tendsto_nhdsLT_leftLim s))

/-- [kallenberg2021], Theorem 10.24: formula for the linear solution of the survival equation
with respect to a finite measure on `ℝ≥0`. -/
theorem linearSolution_eq_exp_mul_tprod (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) (t : ℝ≥0) :
    Multipliable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ 1 - (a {(s : ℝ≥0)}).toReal) ∧
      z t = Real.exp (-(a (Set.Ioc 0 t \ Measure.atoms a)).toReal) *
        ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - (a {(s : ℝ≥0)}).toReal) := by
  classical
  obtain ⟨F, hF, hmono, hcover⟩ := node_exists_finset_exhaust_Ioi a
  have hlim_eq := nodeLimitSolution_eq_one_sub_integral a F hF hmono hcover
  have hlim_cad : IsCadlag (nodeLimitSolution a) :=
    (node_limitSolution_cadlag_and_uniform a F hF hmono hcover).1
  let d : ℝ≥0 → ℝ := z - nodeLimitSolution a
  have hd_cad : IsCadlag d := by
    dsimp [d]
    exact hz.sub hlim_cad
  have hd_eq : ∀ t, d t = - ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a := by
    intro t
    have hInt_d : (∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a) =
        (∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) -
          ∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a := by
      have hleft : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
          Function.leftLim d s = Function.leftLim z s -
            Function.leftLim (nodeLimitSolution a) s := by
        intro s _
        exact node_leftLim_sub hz hlim_cad s
      rw [setIntegral_congr_fun measurableSet_Ioc hleft]
      exact integral_sub (node_integrableOn_leftLim_Ioc_sub (m := a) hz 0 t)
        (node_integrableOn_leftLim_Ioc_sub (m := a) hlim_cad 0 t)
    dsimp [d]
    rw [hz_eq t, hlim_eq t, hInt_d]
    ring
  have hd_zero : d = 0 := eq_zero_of_cadlag_eq_neg_integral_leftLim d hd_cad hd_eq
  have hfun : z = nodeLimitSolution a := by
    funext t
    have ht := congrFun hd_zero t
    dsimp [d] at ht
    linarith
  refine ⟨node_multipliable_one_sub_atoms (a := a) (Set.Ioc (0 : ℝ≥0) t), ?_⟩
  rw [hfun]
  simp [nodeLimitSolution, nodeCdf_diffuse, nodeAtomWeight]

private lemma node_linearSolution_eq_limit (a : Measure ℝ≥0) [IsFiniteMeasure a]
    {z : ℝ≥0 → ℝ} (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) :
    z = nodeLimitSolution a := by
  classical
  obtain ⟨F, hF, hmono, hcover⟩ := node_exists_finset_exhaust_Ioi a
  have hlim_eq := nodeLimitSolution_eq_one_sub_integral a F hF hmono hcover
  have hlim_cad : IsCadlag (nodeLimitSolution a) :=
    (node_limitSolution_cadlag_and_uniform a F hF hmono hcover).1
  let d : ℝ≥0 → ℝ := z - nodeLimitSolution a
  have hd_cad : IsCadlag d := by
    dsimp [d]
    exact hz.sub hlim_cad
  have hd_eq : ∀ t, d t = - ∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a := by
    intro t
    have hInt_d : (∫ s in Set.Ioc 0 t, Function.leftLim d s ∂a) =
        (∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) -
          ∫ s in Set.Ioc 0 t, Function.leftLim (nodeLimitSolution a) s ∂a := by
      have hleft : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
          Function.leftLim d s = Function.leftLim z s -
            Function.leftLim (nodeLimitSolution a) s := by
        intro s _
        exact node_leftLim_sub hz hlim_cad s
      rw [setIntegral_congr_fun measurableSet_Ioc hleft]
      exact integral_sub (node_integrableOn_leftLim_Ioc_sub (m := a) hz 0 t)
        (node_integrableOn_leftLim_Ioc_sub (m := a) hlim_cad 0 t)
    dsimp [d]
    rw [hz_eq t, hlim_eq t, hInt_d]
    ring
  have hd_zero : d = 0 := eq_zero_of_cadlag_eq_neg_integral_leftLim d hd_cad hd_eq
  funext t
  have ht := congrFun hd_zero t
  dsimp [d] at ht
  linarith

/-- [kallenberg2021], Theorem 10.24: when all atom masses are at most `1`, the linear solution
is nonnegative and nonincreasing. -/
theorem antitone_linearSolution (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) (hle : ∀ s, a {s} ≤ 1) :
    Antitone z ∧ ∀ t, 0 ≤ z t := by
  classical
  have hw0 : ∀ s, 0 ≤ nodeAtomWeight a s := nodeAtomWeight_nonneg a
  have hw1 : ∀ s, nodeAtomWeight a s ≤ 1 := fun s => by
    simpa [nodeAtomWeight] using ENNReal.toReal_mono ENNReal.one_ne_top (hle s)
  have hprod_nonneg : ∀ t : ℝ≥0,
      0 ≤ ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - nodeAtomWeight a (s : ℝ≥0)) :=
    fun t => tprod_nonneg (fun s => sub_nonneg.mpr (hw1 (s : ℝ≥0)))
  have hanti : Antitone (nodeLimitSolution a) := by
    intro s t hst
    have hdiff_fin : IsFiniteMeasure (nodeDiffuse a) := by
      unfold nodeDiffuse; infer_instance
    have hExp : Real.exp (-(nodeCdf (nodeDiffuse a) t)) ≤
        Real.exp (-(nodeCdf (nodeDiffuse a) s)) := by
      apply Real.exp_le_exp.mpr
      have hcd := nodeCdf_mono (nodeDiffuse a) hst
      linarith
    have hST : Set.Ioc (0 : ℝ≥0) s ⊆ Set.Ioc (0 : ℝ≥0) t := Set.Ioc_subset_Ioc_right hst
    have hProd : (∏' x : Set.Ioc (0 : ℝ≥0) t,
          (1 - nodeAtomWeight a (x : ℝ≥0))) ≤
        ∏' x : Set.Ioc (0 : ℝ≥0) s, (1 - nodeAtomWeight a (x : ℝ≥0)) :=
      node_tprod_subset_le_one_sub hw0 hw1 node_summable_atoms_toReal hST
    calc
      nodeLimitSolution a t = Real.exp (-(nodeCdf (nodeDiffuse a) t)) *
          ∏' x : Set.Ioc (0 : ℝ≥0) t, (1 - nodeAtomWeight a (x : ℝ≥0)) := rfl
      _ ≤ Real.exp (-(nodeCdf (nodeDiffuse a) s)) *
          ∏' x : Set.Ioc (0 : ℝ≥0) s, (1 - nodeAtomWeight a (x : ℝ≥0)) :=
            mul_le_mul hExp hProd (hprod_nonneg t) (Real.exp_pos _).le
      _ = nodeLimitSolution a s := rfl
  have hrepr : z = nodeLimitSolution a := node_linearSolution_eq_limit a hz hz_eq
  constructor
  · intro s t hst
    rw [hrepr]
    exact hanti hst
  · intro t
    rw [hrepr]
    unfold nodeLimitSolution
    exact mul_nonneg (Real.exp_pos _).le (hprod_nonneg t)

/-- [kallenberg2021], Theorem 10.24: the linear solution is positive at `t` whenever no atom
mass in `(0, t]` equals `1`. -/
theorem linearSolution_pos (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) {t : ℝ≥0}
    (hlt : ∀ s, 0 < s → s ≤ t → a {s} < 1) :
    0 < z t := by
  classical
  have hrepr : z = nodeLimitSolution a := node_linearSolution_eq_limit a hz hz_eq
  rw [hrepr]
  unfold nodeLimitSolution
  let S : Set ℝ≥0 := Set.Ioc (0 : ℝ≥0) t
  have hS_sum : Summable (fun s : S => nodeAtomWeight a (s : ℝ≥0)) :=
    node_summable_atoms_toReal.comp_injective Subtype.coe_injective
  have hpos : ∀ s : S, 0 < 1 - nodeAtomWeight a (s : ℝ≥0) := by
    intro s
    have hlt_s : nodeAtomWeight a (s : ℝ≥0) < 1 := by
      have h := (ENNReal.toReal_lt_toReal (measure_ne_top a {s.1}) ENNReal.one_ne_top).mpr
        (hlt s.1 s.2.1 s.2.2)
      simpa [nodeAtomWeight] using h
    linarith
  have hprod_pos : 0 < ∏' s : S, (1 - nodeAtomWeight a (s : ℝ≥0)) :=
    node_tprod_pos hpos (node_summable_log_one_sub hS_sum)
  exact mul_pos (Real.exp_pos _) hprod_pos

private lemma node_log_one_sub_ge_neg_two_mul {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    -2 * w ≤ Real.log (1 - w) := by
  have hpos : 0 < 1 - w := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv_le : (1 - w)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have h1 : 1 - (1 - w)⁻¹ = -w * (1 - w)⁻¹ := by
    calc
      1 - (1 - w)⁻¹ = (1 - w) * (1 - w)⁻¹ - (1 - w)⁻¹ := by
        rw [mul_inv_cancel₀ (ne_of_gt hpos)]
      _ = -w * (1 - w)⁻¹ := by ring
  have h2 : -2 * w ≤ 1 - (1 - w)⁻¹ := by
    rw [h1]
    have hmul : w * (1 - w)⁻¹ ≤ w * 2 := mul_le_mul_of_nonneg_left hinv_le hw0
    nlinarith
  exact h2.trans hlog

private lemma node_finset_prod_le_one_of_mem {f : ℝ≥0 → ℝ} (s : Finset ℝ≥0)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0s : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    have h1s : ∏ x ∈ s, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    calc
      f a * ∏ x ∈ s, f x ≤ 1 * ∏ x ∈ s, f x :=
        mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) h0s
      _ = ∏ x ∈ s, f x := one_mul _
      _ ≤ 1 := h1s

private lemma node_finset_prod_le_prod_subset_of_le_one {f : ℝ≥0 → ℝ}
    (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1)
    {B S : Finset ℝ≥0} (hBS : B ⊆ S) :
    ∏ s ∈ S, f s ≤ ∏ s ∈ B, f s := by
  classical
  have h := Finset.prod_sdiff hBS (f := f)
  rw [← h]
  have hdiff1 : ∏ s ∈ S \ B, f s ≤ 1 :=
    node_finset_prod_le_one_of_mem (S \ B) (fun s _ => hf0 s) (fun s _ => hf1 s)
  have hB0 : 0 ≤ ∏ s ∈ B, f s := Finset.prod_nonneg (fun s _ => hf0 s)
  calc
    (∏ s ∈ S \ B, f s) * ∏ s ∈ B, f s ≤ 1 * ∏ s ∈ B, f s :=
      mul_le_mul_of_nonneg_right hdiff1 hB0
    _ = ∏ s ∈ B, f s := one_mul _

private lemma nodeLimitSolution_uniform_pos_lower (a : Measure ℝ≥0) [IsFiniteMeasure a]
    (hlt : ∀ s, a {s} < 1) :
    ∃ c > 0, ∀ t, c ≤ nodeLimitSolution a t := by
  classical
  let w : ℝ≥0 → ℝ := nodeAtomWeight a
  have hw0 : ∀ s, 0 ≤ w s := fun s => nodeAtomWeight_nonneg a s
  have hwlt : ∀ s, w s < 1 := fun s => by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top a {s}) ENNReal.one_ne_top).mpr (hlt s)
    simpa [w, nodeAtomWeight] using h
  have hw1 : ∀ s, w s ≤ 1 := fun s => (hwlt s).le
  have hsum : Summable w := node_summable_atoms_toReal
  let M : ℝ := (a Set.univ).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have htotal : (∑' s : ℝ≥0, w s) ≤ M := node_tsum_atomWeight_le_univ a
  have hfin : {s : ℝ≥0 | (1 / 2 : ℝ) ≤ w s}.Finite := by
    have hev : ∀ᶠ s in cofinite, w s < 1 / 2 :=
      (hsum.tendsto_cofinite_zero).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at hev
    simpa [not_lt] using hev
  let Sbig : Finset ℝ≥0 := hfin.toFinset
  have hmem_Sbig : ∀ s : ℝ≥0, s ∈ Sbig ↔ (1 / 2 : ℝ) ≤ w s := by
    intro s
    dsimp [Sbig]
    rw [Set.Finite.mem_toFinset]
    rfl
  let Pbig : ℝ := ∏ s ∈ Sbig, (1 - w s)
  have hPbig_pos : 0 < Pbig :=
    Finset.prod_pos (fun s _ => sub_pos.mpr (hwlt s))
  let c : ℝ := Real.exp (-M) * (Pbig * Real.exp (-2 * M))
  have hcpos : 0 < c := mul_pos (Real.exp_pos _) (mul_pos hPbig_pos (Real.exp_pos _))
  refine ⟨c, hcpos, fun t => ?_⟩
  let S : Set ℝ≥0 := Set.Ioc (0 : ℝ≥0) t
  let B : Finset ℝ≥0 := Sbig.filter (fun s => 0 < s ∧ s ≤ t)
  let R : Set ℝ≥0 := ((S \ (B : Set ℝ≥0)) : Set ℝ≥0)
  have hBsub : (B : Set ℝ≥0) ⊆ S := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    exact ⟨hs.2.1, hs.2.2⟩
  let PB : ℝ := ∏ s ∈ B, (1 - w s)
  let Rprod : ℝ := ∏' s : R, (1 - w (s : ℝ≥0))
  have hS_eq : (∏' s : S, (1 - w (s : ℝ≥0))) = PB * Rprod := by
    dsimp [PB, Rprod, R]
    exact node_tprod_split_finset hsum B hBsub
  have hBprod_ge : Pbig ≤ PB := by
    dsimp [PB, Pbig]
    exact node_finset_prod_le_prod_subset_of_le_one
      (fun s => sub_nonneg.mpr (hw1 s)) (fun s => by linarith [hw0 s])
      (Finset.filter_subset _ _)
  have hBprod_nonneg : 0 ≤ PB :=
    Finset.prod_nonneg (fun s _ => sub_nonneg.mpr (hw1 s))
  have hR_lt_half : ∀ s : R, w (s : ℝ≥0) < 1 / 2 := by
    intro s
    by_contra hnot
    have hge : (1 / 2 : ℝ) ≤ w s.1 := le_of_not_gt hnot
    have hsSbig : s.1 ∈ Sbig := (hmem_Sbig s.1).mpr hge
    have hsB : s.1 ∈ B := by
      dsimp [B]
      rw [Finset.mem_filter]
      exact ⟨hsSbig, s.2.1.1, s.2.1.2⟩
    exact s.2.2 hsB
  have hR_pos : ∀ s : R, 0 < 1 - w (s : ℝ≥0) := by
    intro s
    have := hR_lt_half s
    linarith
  have hsumR : Summable (fun s : R => w (s : ℝ≥0)) :=
    hsum.comp_injective Subtype.coe_injective
  have hlog_sum : Summable (fun s : R => Real.log (1 - w (s : ℝ≥0))) :=
    node_summable_log_one_sub hsumR
  have hlog_ge : ∀ s : R, -2 * w (s : ℝ≥0) ≤ Real.log (1 - w (s : ℝ≥0)) := by
    intro s
    exact node_log_one_sub_ge_neg_two_mul (hw0 s.1) (hR_lt_half s).le
  have hsum_log_ge : (∑' s : R, -2 * w (s : ℝ≥0)) ≤
      ∑' s : R, Real.log (1 - w (s : ℝ≥0)) :=
    Summable.tsum_le_tsum hlog_ge (hsumR.mul_left (-2)) hlog_sum
  have hR_sum_le_M : (∑' s : R, w (s : ℝ≥0)) ≤ M := by
    have h1 : (∑' s : R, w (s : ℝ≥0)) ≤ ∑' s : ℝ≥0, w s :=
      node_tsum_subtype_le_tsum hw0 hsum R
    exact h1.trans htotal
  have hRprod_ge : Real.exp (-2 * M) ≤ Rprod := by
    have hneg_eq : (∑' s : R, -2 * w (s : ℝ≥0)) = -2 * ∑' s : R, w (s : ℝ≥0) := by
      rw [tsum_mul_left]
    have h1 : -2 * M ≤ ∑' s : R, Real.log (1 - w (s : ℝ≥0)) := by
      have h2 : -2 * (∑' s : R, w (s : ℝ≥0)) ≤
          ∑' s : R, Real.log (1 - w (s : ℝ≥0)) := by
        rwa [hneg_eq] at hsum_log_ge
      have h3 : -2 * M ≤ -2 * (∑' s : R, w (s : ℝ≥0)) := by linarith
      exact h3.trans h2
    calc
      Real.exp (-2 * M) ≤ Real.exp (∑' s : R, Real.log (1 - w (s : ℝ≥0))) :=
        Real.exp_le_exp.mpr h1
      _ = Rprod := Real.rexp_tsum_eq_tprod hR_pos hlog_sum
  have hRprod_nonneg : 0 ≤ Rprod := tprod_nonneg (fun s : R => (hR_pos s).le)
  have hdiff_fin : IsFiniteMeasure (nodeDiffuse a) := by
    unfold nodeDiffuse; infer_instance
  have hA_le_M : nodeCdf (nodeDiffuse a) t ≤ M := by
    have h1 := nodeCdf_le_univ (nodeDiffuse a) t
    have h2 : ((nodeDiffuse a) Set.univ).toReal ≤ M := by
      have hrestrict : nodeDiffuse a ≤ a := by
        dsimp [nodeDiffuse]
        exact Measure.restrict_le_self
      exact ENNReal.toReal_mono (measure_ne_top a _) (hrestrict Set.univ)
    exact h1.trans h2
  have hExp_ge : Real.exp (-M) ≤ Real.exp (-(nodeCdf (nodeDiffuse a) t)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hBR : Pbig * Real.exp (-2 * M) ≤ PB * Rprod :=
    mul_le_mul hBprod_ge hRprod_ge (Real.exp_pos _).le hBprod_nonneg
  have hcomb : Real.exp (-M) * (Pbig * Real.exp (-2 * M)) ≤
      Real.exp (-(nodeCdf (nodeDiffuse a) t)) * (PB * Rprod) :=
    mul_le_mul hExp_ge hBR (mul_nonneg hPbig_pos.le (Real.exp_pos _).le) (Real.exp_pos _).le
  calc
    c = Real.exp (-M) * (Pbig * Real.exp (-2 * M)) := rfl
    _ ≤ Real.exp (-(nodeCdf (nodeDiffuse a) t)) * (PB * Rprod) := hcomb
    _ = nodeLimitSolution a t := by
      rw [nodeLimitSolution]
      have hprod : (∏' s : Set.Ioc (0 : ℝ≥0) t,
          (1 - nodeAtomWeight a (s : ℝ≥0))) = PB * Rprod := by
        dsimp [PB, Rprod, R]
        exact hS_eq
      rw [hprod]

/-- [kallenberg2021], Theorem 10.24: if every atom of `a` has mass strictly less than `1`,
the linear solution is bounded below by a positive constant, uniformly in time. -/
theorem exists_pos_forall_le_linearSolution (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) (hlt : ∀ s, a {s} < 1) :
    ∃ c > 0, ∀ t, c ≤ z t := by
  obtain ⟨c, hcpos, hc⟩ := nodeLimitSolution_uniform_pos_lower a hlt
  refine ⟨c, hcpos, fun t => ?_⟩
  have hrepr : z = nodeLimitSolution a := node_linearSolution_eq_limit a hz hz_eq
  rw [hrepr]
  exact hc t

end PublicTargets

end Kallenberg.Internal.Discounted
