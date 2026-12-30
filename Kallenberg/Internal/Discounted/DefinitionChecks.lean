/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Auxiliary results: the definitions for discounted compensators

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

set_option linter.unusedSectionVars false

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- Comparison of coerced nonnegative reals in `WithTop`. -/
private lemma node_coe_lt_coe_iff {a b : ℝ≥0} :
    (a : WithTop ℝ≥0) < (b : WithTop ℝ≥0) ↔ a < b := by
  rw [WithTop.coe_lt_coe]

/-- Comparison of coerced nonnegative reals in `WithTop`. -/
private lemma node_coe_le_coe_iff {a b : ℝ≥0} :
    (a : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0) ↔ a ≤ b := by
  rw [WithTop.coe_le_coe]

/-- Check of `valueAtPair`: `V_{τ, χ} 1 {τ < ∞}` is the integral of `V` with respect to `δ_{τ, χ}`.
-/
theorem indicator_valueAtPair_eq_integral {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V) (ω : Ω) :
    {ω | τ ω < ⊤}.indicator (valueAtPair V τ χ) ω = ∫ p, V p.1 ω p.2 ∂singlePointMeasure τ χ ω := by
  by_cases h : τ ω = ⊤
  · simp [singlePointMeasure, h]
  · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr h
    have hmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦ V p.1 ω p.2 :=
      (measurable_prodMk_of_isPredictableOnMarks hV ω).stronglyMeasurable
    simp [singlePointMeasure, h, hlt, valueAtPair, integral_dirac' _ _ hmeas]

/-- Check of `discountedIntegrand` and `markedIntegral`: for `V = 1`, `U_t = 1 / Z_t` where
`Z_t ≠ 0`. -/
theorem discountedIntegrand_one {t : ℝ≥0} {ω : Ω} (h : survivalProcess ζ t ω ≠ 0) (x : S) :
    discountedIntegrand (fun _ _ _ ↦ 1) ζ t ω x = (survivalProcess ζ t ω)⁻¹ := by
  have hint : markedIntegral (fun _ _ _ ↦ (1 : ℝ)) ζ t ω =
      (ζ ω (Set.Ioc 0 t ×ˢ Set.univ)).toReal := by
    rw [markedIntegral]
    have hmeas : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have := setIntegral_const (μ := ζ ω) (s := Set.Ioc 0 t ×ˢ (Set.univ : Set S)) (c := (1 : ℝ))
    simp [Measure.real]
  have hZ : survivalProcess ζ t ω = 1 - (ζ ω (Set.Ioc 0 t ×ˢ Set.univ)).toReal := rfl
  rw [discountedIntegrand, hint, hZ]
  have h1 : (1 : ℝ) - (ζ ω (Set.Ioc 0 t ×ˢ Set.univ)).toReal ≠ 0 := by rwa [← hZ]
  field_simp [h1]
  ring

/-- Check of `fundamentalProcess`: `M_t = ∫_{(0, t] × S} U dδ_{τ, χ} - ∫_{(0, t] × S} U dη`, for
`τ > 0`. -/
theorem fundamentalProcess_eq_sub (hpos : ∀ ω, 0 < τ ω) {U : ℝ≥0 → Ω → S → ℝ} (hU : IsPredictableOnMarks 𝓕 U) (t : ℝ≥0)
    (ω : Ω) :
    fundamentalProcess τ χ η U t ω = markedIntegral U (singlePointMeasure τ χ) t ω - markedIntegral U η t ω := by
  rw [fundamentalProcess]
  congr 1
  classical
  rw [markedIntegral]
  have hmeas : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hUmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦ U p.1 ω p.2 :=
    (measurable_prodMk_of_isPredictableOnMarks hU ω).stronglyMeasurable
  cases hτ : τ ω with
  | top =>
    have hnot : ¬ (τ ω ≤ (t : WithTop ℝ≥0)) := by
      rw [hτ]
      intro h
      exact (lt_irrefl _ (lt_of_le_of_lt h (WithTop.coe_lt_top t)))
    rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hnot)]
    have hsp : singlePointMeasure τ χ ω = 0 := by
      simp [singlePointMeasure, hτ]
    rw [hsp]
    simp
  | coe s =>
    have hsp : singlePointMeasure τ χ ω = Measure.dirac (s, χ ω) := by
      rw [singlePointMeasure, hτ]
      rw [ite_eq_right (WithTop.coe_ne_top (a := s)), WithTop.untopD_coe]
    rw [hsp, setIntegral_dirac' hUmeas (s, χ ω) hmeas]
    by_cases hst : s ≤ t
    · have hpos' : (0 : ℝ≥0) < s :=
        node_coe_lt_coe_iff.mp (by simpa [hτ] using hpos ω)
      have hmem : (s, χ ω) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set S) :=
        ⟨⟨hpos', hst⟩, trivial⟩
      have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
        rw [hτ]
        exact node_coe_le_coe_iff.mpr hst
      rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hle)]
      rw [ite_eq_left hmem]
      simp only [valueAtPair, hτ, WithTop.untopD_coe]
    · have hnotmem : (s, χ ω) ∉ Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
        intro hp
        exact hst hp.1.2
      have hnotle : ¬ (τ ω ≤ (t : WithTop ℝ≥0)) := by
        rw [hτ]
        exact fun h => hst (node_coe_le_coe_iff.mp h)
      rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hnotle)]
      simp [hnotmem]

/-- Taking `1 -` preserves limits of real-valued functions. -/
private lemma node_tendsto_one_sub {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun x => 1 - f x) l (𝓝 (1 - a)) :=
  (tendsto_const_nhds : Tendsto (fun _ : α => (1 : ℝ)) l (𝓝 1)).sub hf

/-- Convergence at infinity of the measure of `(0, t] × S` for a measure with no mass at `0`. -/
private lemma node_tendsto_measure_Ioc_atTop {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hzero : μ (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0) :
    Tendsto (fun s : ℝ≥0 => μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))) atTop (𝓝 (μ Set.univ)) := by
  have hmono : Monotone fun r : ℝ≥0 =>
      Set.Ioc 0 r ×ˢ (Set.univ : Set S) := by
    intro r s hrs
    exact Set.prod_mono (Set.Ioc_subset_Ioc_right hrs) (Set.Subset.refl _)
  have hunion : (⋃ r : ℝ≥0, Set.Ioc 0 r ×ˢ (Set.univ : Set S)) =
      Set.Ioi 0 ×ˢ (Set.univ : Set S) := by
    rw [← Set.iUnion_prod_const, Set.iUnion_Ioc_right]
  have hEq : μ (Set.Ioi 0 ×ˢ (Set.univ : Set S)) = μ Set.univ := by
    have huniv : (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) ∪
        (Set.Ioi 0 ×ˢ (Set.univ : Set S)) = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
        and_true]
      constructor
      · intro _; trivial
      · intro _
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ p.1) with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
    have hdisj : Disjoint (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S))
        (Set.Ioi 0 ×ˢ (Set.univ : Set S)) := by
      rw [Set.disjoint_left]
      intro p hp hp'
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hp
      have h0 : 0 < p.1 := hp'.1
      exact h0.ne' hp
    rw [← huniv, measure_union hdisj (measurableSet_Ioi.prod MeasurableSet.univ), hzero, zero_add]
  have h := tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun r : ℝ≥0 => Set.Ioc 0 r ×ˢ (Set.univ : Set S)) hmono
  rw [hunion, hEq] at h
  simpa [Function.comp_def] using h

/-- The real-valued right limit of the cumulative measure along `(0, t] × S`. -/
private lemma node_tendsto_markReal_Ioi {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hfin : μ Set.univ < ∞) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => (μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal) (𝓝[>] t)
      (𝓝 ((μ (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal)) := by
  have hne : μ (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) ≠ ∞ :=
    ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hfin)
  exact (ENNReal.tendsto_toReal hne).comp (tendsto_measure_Ioc_prod_univ_nhdsGT μ hfin t)

/-- The real-valued left limit of the cumulative measure along `(0, t] × S`. -/
private lemma node_tendsto_markReal_lt {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hfin : μ Set.univ < ∞)
    (hzero : μ (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun s : ℝ≥0 => (μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal) (𝓝[<] t)
      (𝓝 ((μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal)) := by
  have hne : μ (Set.Iio t ×ˢ (Set.univ : Set S)) ≠ ∞ :=
    ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hfin)
  exact (ENNReal.tendsto_toReal hne).comp (tendsto_measure_Ioc_prod_univ_nhdsLT μ hzero ht)

/-- The real-valued limit at infinity of the cumulative measure along `(0, t] × S`. -/
private lemma node_tendsto_markReal_atTop {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hfin : μ Set.univ < ∞)
    (hzero : μ (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0) :
    Tendsto (fun s : ℝ≥0 => (μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal) atTop
      (𝓝 ((μ Set.univ).toReal)) := by
  exact (ENNReal.tendsto_toReal (ne_of_lt hfin)).comp (node_tendsto_measure_Ioc_atTop μ hzero)

/-- Check of `survivalProcess`, `leftSurvival`, `terminalSurvival` and `survivalBefore`, for a
finite measure without mass at time `0`: the path `Z` is right-continuous with left limits `Z_{t-}`,
it tends to `Z_∞`, and `Z_{τ-}` is the left limit at `τ` if `τ < ∞`, and `Z_∞` if `τ = ∞`. -/
theorem isCadlag_survivalProcess {ω : Ω} (hfin : ζ ω Set.univ < ∞) (hzero : ζ ω ({0} ×ˢ Set.univ) = 0) :
    IsCadlag (fun t ↦ survivalProcess ζ t ω) ∧
      (∀ t, Function.leftLim (fun s ↦ survivalProcess ζ s ω) t = leftSurvival ζ t ω) ∧
        Tendsto (fun t ↦ survivalProcess ζ t ω) atTop (𝓝 (terminalSurvival ζ ω)) ∧
          (∀ t : ℝ≥0, τ ω = t → survivalBefore ζ τ ω = leftSurvival ζ t ω) ∧
            (τ ω = ⊤ → survivalBefore ζ τ ω = terminalSurvival ζ ω) := by
  have hright : ∀ t : ℝ≥0, Tendsto (fun s ↦ survivalProcess ζ s ω) (𝓝[>] t)
      (𝓝 (survivalProcess ζ t ω)) := by
    intro t
    have h := node_tendsto_one_sub (node_tendsto_markReal_Ioi (ζ ω) hfin t)
    simpa [survivalProcess, markProcess] using h
  have hleft : ∀ t : ℝ≥0, Tendsto (fun s ↦ survivalProcess ζ s ω) (𝓝[<] t)
      (𝓝 (leftSurvival ζ t ω)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [show (Set.Iio (0:ℝ≥0)) = ∅ from by simp]
        simp [nhdsWithin]
      rw [hbot]
      exact tendsto_bot
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      have h := node_tendsto_one_sub (node_tendsto_markReal_lt (ζ ω) hfin hzero htpos)
      have h' : Tendsto (fun s ↦ survivalProcess ζ s ω) (𝓝[<] t)
          (𝓝 (1 - (ζ ω (Set.Iio t ×ˢ (Set.univ : Set S))).toReal)) := by
        simpa [survivalProcess, markProcess] using h
      simpa [leftSurvival] using h'
  have hleftlim : ∀ t : ℝ≥0,
      Function.leftLim (fun s ↦ survivalProcess ζ s ω) t = leftSurvival ζ t ω := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [leftLim_eq_of_isBot (f := fun s ↦ survivalProcess ζ s ω) (a := 0)
        (fun _ => zero_le)]
      simp [survivalProcess, markProcess, leftSurvival]
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      have hnb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      exact leftLim_eq_of_tendsto (f := fun s ↦ survivalProcess ζ s ω) (a := t)
        (y := leftSurvival ζ t ω) (h := hnb) (hleft t)
  have htop : Tendsto (fun t ↦ survivalProcess ζ t ω) atTop (𝓝 (terminalSurvival ζ ω)) := by
    have h := node_tendsto_one_sub (node_tendsto_markReal_atTop (ζ ω) hfin hzero)
    simpa [survivalProcess, markProcess, terminalSurvival] using h
  refine ⟨⟨fun t => hright t, fun t => ⟨leftSurvival ζ t ω, hleft t⟩⟩, hleftlim, htop, ?_, ?_⟩
  · intro t ht
    rw [survivalBefore, leftSurvival, ht]
    congr 1
    congr 1
    have hset : {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) < (t : WithTop ℝ≥0)} =
        Set.Iio t ×ˢ (Set.univ : Set S) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
      exact node_coe_lt_coe_iff
    rw [hset]
  · intro ht
    rw [survivalBefore, terminalSurvival, ht]
    congr 1
    congr 1
    have hset : {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0)} =
        (Set.univ : Set (ℝ≥0 × S)) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact WithTop.coe_lt_top p.1
    rw [hset]

/-- Check of `terminalSurvival`: for a discounted compensator, almost surely `Z_t = Z_∞` for all
`t ≥ τ`. In particular `Z_τ = Z_∞` where `τ < ∞`. -/
theorem ae_survivalProcess_eq_terminalSurvival [Bornology S] (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t → survivalProcess ζ t ω = terminalSurvival ζ ω := by
  filter_upwards [hζ.measure_gt_eq_zero] with ω hsupp
  intro t ht
  have hzero : ζ ω (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) = 0 :=
    hζ.isMarkedRandomMeasure.measure_zero ω
  have hC0 : ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S))ᶜ = 0 := by
    apply measure_mono_null _ (measure_union_null hzero hsupp)
    intro p hp
    have hp' : ¬ (0 < p.1 ∧ p.1 ≤ t) := by
      intro h
      exact hp ⟨h, trivial⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Set.mem_ofPred_eq]
    rcases not_and_or.mp hp' with hle | hgt
    · left
      exact le_antisymm (not_lt.mp hle) zero_le
    · right
      have htp : t < p.1 := lt_of_not_ge hgt
      exact lt_of_le_of_lt ht (node_coe_lt_coe_iff.mpr htp)
  have hIoc : ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = ζ ω Set.univ := by
    have h := measure_union (μ := ζ ω) (s₁ := Set.Ioc 0 t ×ˢ (Set.univ : Set S))
      (s₂ := (Set.Ioc 0 t ×ˢ (Set.univ : Set S))ᶜ)
      disjoint_compl_right (measurableSet_Ioc.prod MeasurableSet.univ).compl
    rw [Set.union_compl_self] at h
    rw [h, hC0, add_zero]
  simp [survivalProcess, markProcess, terminalSurvival, hIoc]

/-- The π-system of products `(a, b] × B` and `{0} × B` used to identify measures on `ℝ≥0 × S`. -/
private def nodeGenC (S : Type*) [MeasurableSpace S] : Set (Set (ℝ≥0 × S)) :=
  {s : Set (ℝ≥0 × S) |
      ∃ (a b : ℝ≥0) (B : Set S), a < b ∧ MeasurableSet B ∧ s = Set.Ioc a b ×ˢ B} ∪
    {s : Set (ℝ≥0 × S) |
      ∃ B : Set S, MeasurableSet B ∧ s = ({0} : Set ℝ≥0) ×ˢ B}

/-- The collection `nodeGenC` is a π-system. -/
private lemma node_isPiSystem_genC (S : Type*) [MeasurableSpace S] :
    IsPiSystem (nodeGenC S) := by
  classical
  rintro s (⟨a1, b1, B1, _h1, hB1, rfl⟩ | ⟨B1, hB1, rfl⟩)
    t (⟨a2, b2, B2, _h2, hB2, rfl⟩ | ⟨B2, hB2, rfl⟩) hne
  · have hmaxlt : max a1 a2 < min b1 b2 := by
      rcases hne with ⟨p, hp⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc] at hp
      exact (max_lt hp.1.1.1 hp.2.1.1).trans_le (le_min hp.1.1.2 hp.2.1.2)
    refine Or.inl ⟨max a1 a2, min b1 b2, B1 ∩ B2, hmaxlt, hB1.inter hB2, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, hpB1⟩, ⟨⟨hq1, hq2⟩, hqB2⟩⟩
      exact ⟨⟨max_lt hp1 hq1, le_min hp2 hq2⟩, hpB1, hqB2⟩
    · rintro ⟨⟨hmax, hmin⟩, hpB1, hpB2⟩
      exact ⟨⟨⟨lt_of_le_of_lt (le_max_left _ _) hmax,
          hmin.trans (min_le_left _ _)⟩, hpB1⟩,
        ⟨⟨lt_of_le_of_lt (le_max_right _ _) hmax,
          hmin.trans (min_le_right _ _)⟩, hpB2⟩⟩
  · exfalso
    rcases hne with ⟨p, hp⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff] at hp
    have h0 : p.1 = 0 := hp.2.1
    exact (not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ a1)) (by simpa [h0] using hp.1.1.1)
  · exfalso
    rcases hne with ⟨p, hp⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff] at hp
    have h0 : p.1 = 0 := hp.1.1
    exact (not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ a2)) (by simpa [h0] using hp.2.1.1)
  · refine Or.inr ⟨B1 ∩ B2, hB1.inter hB2, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff]
    tauto

/-- The product σ-algebra on `ℝ≥0 × S` is generated by `nodeGenC`. -/
private lemma node_generateFrom_genC (S : Type*) [MeasurableSpace S] :
    MeasurableSpace.generateFrom (nodeGenC S) =
      (Prod.instMeasurableSpace : MeasurableSpace (ℝ≥0 × S)) := by
  classical
  set C := nodeGenC S
  set mC : MeasurableSpace (ℝ≥0 × S) := MeasurableSpace.generateFrom C
  have hC_le : mC ≤ Prod.instMeasurableSpace := by
    apply MeasurableSpace.generateFrom_le
    rintro s (⟨a, b, B, _hab, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact measurableSet_Ioc.prod hB
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod hB
  refine le_antisymm hC_le ?_
  rw [← generateFrom_prod]
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨A, hA, B, hB, rfl⟩
  have huniv : MeasurableSet[mC] ((Set.univ : Set ℝ≥0) ×ˢ B) := by
    have hIoi : MeasurableSet[mC] ((Set.Ioi 0 : Set ℝ≥0) ×ˢ B) := by
      have hunion : (Set.Ioi 0 : Set ℝ≥0) = ⋃ n : ℕ, Set.Ioc 0 ((n : ℝ≥0) + 1) := by
        ext x
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_ge x
          exact ⟨n, hx, hn.trans (by exact_mod_cast Nat.le_succ n)⟩
        · rintro ⟨_, hx, _⟩
          exact hx
      have hprod : (Set.Ioi 0 : Set ℝ≥0) ×ˢ B =
          ⋃ n : ℕ, Set.Ioc 0 ((n : ℝ≥0) + 1) ×ˢ B := by
        rw [hunion, Set.iUnion_prod_const]
      rw [hprod]
      apply MeasurableSet.iUnion
      intro n
      exact MeasurableSpace.measurableSet_generateFrom
        (Or.inl ⟨0, (n : ℝ≥0) + 1, B, by simp, hB, rfl⟩)
    have hzero : MeasurableSet[mC] (({0} : Set ℝ≥0) ×ˢ B) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
    have hunion2 : (Set.univ : Set ℝ≥0) ×ˢ B =
        (({0} : Set ℝ≥0) ×ˢ B) ∪ ((Set.Ioi 0 : Set ℝ≥0) ×ˢ B) := by
      rw [← Set.union_prod]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ]
      constructor
      · intro _
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · intro _; trivial
    rw [hunion2]
    exact hzero.union hIoi
  let mS : MeasurableSpace ℝ≥0 :=
    { MeasurableSet' := fun A => MeasurableSet[mC] (A ×ˢ B)
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro A hA
        have hcomp : Aᶜ ×ˢ B = (A ×ˢ B)ᶜ ∩ (Set.univ ×ˢ B) := by
          ext p
          simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, true_and]
          constructor
          · rintro ⟨hp1, hp2⟩
            exact ⟨fun h => hp1 h.1, hp2⟩
          · rintro ⟨hcomp, hp2⟩
            exact ⟨fun hp1 => hcomp ⟨hp1, hp2⟩, hp2⟩
        rw [hcomp]
        exact hA.compl.inter huniv
      measurableSet_iUnion := by
        intro f hf
        have hcomp : (⋃ i, f i) ×ˢ B = ⋃ i, f i ×ˢ B := Set.iUnion_prod_const
        rw [hcomp]
        exact MeasurableSet.iUnion hf }
  have hle : NNReal.measurableSpace ≤ mS := by
    have hborel : NNReal.measurableSpace = borel ℝ≥0 := BorelSpace.measurable_eq
    rw [hborel, borel_eq_generateFrom_Ioc ℝ≥0]
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨a, b, hab, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (Or.inl ⟨a, b, B, hab, hB, rfl⟩)
  exact hle A hA

/-- The intersection `(a, b] ∩ [0, n]` is `(min a n, min b n]`. -/
private lemma node_Ioc_inter_Icc_eq (a b n : ℝ≥0) :
    Set.Ioc a b ∩ Set.Icc 0 n = Set.Ioc (min a n) (min b n) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hax, hxb⟩, ⟨_, hxn⟩⟩
    have han : a < n := lt_of_lt_of_le hax hxn
    exact ⟨by rwa [min_eq_left han.le], le_min hxb hxn⟩
  · rintro ⟨hmin, hminb⟩
    have hxb : x ≤ b := hminb.trans (min_le_left _ _)
    have hxn : x ≤ n := hminb.trans (min_le_right _ _)
    have han : a < n := by
      rcases le_total a n with h | h
      · have hax : a < x := by rwa [min_eq_left h] at hmin
        exact lt_of_lt_of_le hax hxn
      · exfalso
        have hnx : n < x := by rwa [min_eq_right h] at hmin
        exact not_lt_of_ge hxn hnx
    have hax : a < x := by rwa [min_eq_left han.le] at hmin
    exact ⟨⟨hax, hxb⟩, ⟨zero_le, hxn⟩⟩

/-- `[0, n]` is the disjoint union of `{0}` and `(0, n]`. -/
private lemma node_Icc_eq_singleton_union_Ioc (n : ℝ≥0) :
    Set.Icc 0 n = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 n := by
  ext x
  simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨_, hxn⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hxn⟩
  · rintro (rfl | ⟨h0, hxn⟩)
    · exact ⟨le_rfl, zero_le⟩
    · exact ⟨h0.le, hxn⟩

/-- `{0} × B` and `(0, n] × B` are disjoint. -/
private lemma node_disjoint_singleton_Ioc_prod {S : Type*} (n : ℝ≥0) (B : Set S) :
    Disjoint (({0} : Set ℝ≥0) ×ˢ B) (Set.Ioc 0 n ×ˢ B) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
  exact hp'.1.1.ne' hp.1

/-- A weight `1 / Z_{t-}` attached to a measure `μ`. -/
private noncomputable abbrev nodeWeight {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (p : ℝ≥0 × S) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - (μ (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal))⁻¹

/-- Evaluation of the weight `nodeWeight`. -/
@[local simp] private lemma nodeWeight_apply {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (p : ℝ≥0 × S) :
    nodeWeight μ p =
      (ENNReal.ofReal (1 - (μ (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal))⁻¹ := rfl

/-- `Z_{t-}` is nonnegative when `μ univ ≤ 1`. -/
private lemma node_g_nonneg {S : Type*} [MeasurableSpace S]
    {μ : Measure (ℝ≥0 × S)} (hμle : μ Set.univ ≤ 1) (t : ℝ≥0) :
    0 ≤ 1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal := by
  have hle : μ (Set.Iio t ×ˢ (Set.univ : Set S)) ≤ μ Set.univ :=
    measure_mono (Set.subset_univ _)
  have hne : μ Set.univ ≠ ∞ := ne_of_lt (lt_of_le_of_lt hμle ENNReal.one_lt_top)
  have htr : (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono hne hle
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hμle
    simpa using h1.trans h2
  linarith

/-- If `Z_{t-} = 0` then `μ` gives no mass to `[t, ∞) × S`. -/
private lemma node_g_zero_measure {S : Type*} [MeasurableSpace S]
    {μ : Measure (ℝ≥0 × S)} (hμle : μ Set.univ ≤ 1) {t : ℝ≥0}
    (hgt : 1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal = 0) :
    μ (Set.Ici t ×ˢ (Set.univ : Set S)) = 0 := by
  have hval : (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal = 1 := by linarith
  have hmeas1 : μ (Set.Iio t ×ˢ (Set.univ : Set S)) = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp hval
  have hmeas3 : MeasurableSet (Set.Ici t ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hdisj : Disjoint (Set.Iio t ×ˢ (Set.univ : Set S))
      (Set.Ici t ×ˢ (Set.univ : Set S)) := by
    rw [Set.disjoint_left]
    intro p hp hp'
    exact (not_lt_of_ge hp'.1) hp.1
  have hunion : (Set.Iio t ×ˢ (Set.univ : Set S)) ∪
      (Set.Ici t ×ˢ (Set.univ : Set S)) = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_Ici, Set.mem_univ, and_true]
    exact ⟨fun _ => trivial, fun _ => lt_or_ge p.1 t⟩
  have hsum : μ Set.univ = μ (Set.Iio t ×ˢ (Set.univ : Set S)) +
      μ (Set.Ici t ×ˢ (Set.univ : Set S)) := by
    rw [← hunion]
    exact measure_union hdisj hmeas3
  have hleadd : 1 + μ (Set.Ici t ×ˢ (Set.univ : Set S)) ≤ 1 + 0 := by
    rw [add_zero]
    calc 1 + μ (Set.Ici t ×ˢ (Set.univ : Set S)) = μ Set.univ := by rw [hsum, hmeas1]
      _ ≤ 1 := hμle
  have hle0 : μ (Set.Ici t ×ˢ (Set.univ : Set S)) ≤ 0 :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hleadd
  exact le_antisymm hle0 zero_le

/-- The weighted measure on `(0, t] × B` agrees with the integral over the capped set. -/
private lemma node_withDensity_Ioc_eq_setLIntegral {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (τ0 : WithTop ℝ≥0)
    (hsupp : μ {p : ℝ≥0 × S | τ0 < (p.1 : WithTop ℝ≥0)} = 0)
    (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) (f : ℝ≥0 × S → ℝ≥0∞) :
    μ.withDensity f (Set.Ioc 0 t ×ˢ B) =
      ∫⁻ p in {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤
        min (t : WithTop ℝ≥0) τ0 ∧ p.2 ∈ B}, f p ∂μ := by
  have hmeas : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
  rw [withDensity_apply f hmeas]
  have hsub : Set.Ioc 0 t ×ˢ B ⊆
      {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) τ0 ∧ p.2 ∈ B} ∪
      {p : ℝ≥0 × S | τ0 < (p.1 : WithTop ℝ≥0)} := by
    intro p hp
    rw [Set.mem_prod, Set.mem_Ioc] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ0
    · left
      exact ⟨hp.1.1, le_min (node_coe_le_coe_iff.mpr hp.1.2) hle, hp.2⟩
    · right
      exact lt_of_not_ge hle
  have hsub' : {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤
      min (t : WithTop ℝ≥0) τ0 ∧ p.2 ∈ B} ⊆ Set.Ioc 0 t ×ˢ B := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    rw [Set.mem_prod, Set.mem_Ioc]
    refine ⟨⟨hp.1, ?_⟩, hp.2.2⟩
    have hle : (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := le_trans hp.2.1 (min_le_left _ _)
    exact node_coe_le_coe_iff.mp hle
  have hae : (Set.Ioc 0 t ×ˢ B) =ᵐ[μ]
      {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) τ0 ∧ p.2 ∈ B} := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hsupp
      intro p hp
      rcases hsub hp.1 with h | h
      · exact absurd h hp.2
      · exact h
    · have : {p : ℝ≥0 × S | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤
          min (t : WithTop ℝ≥0) τ0 ∧ p.2 ∈ B} \ Set.Ioc 0 t ×ˢ B = ∅ :=
        Set.sdiff_eq_empty.mpr hsub'
      rw [this, measure_empty]
  exact setLIntegral_congr (μ := μ) (f := f) hae

/-- The weighted measure is finite on `(0, t] × seq S n`. -/
private lemma node_withDensity_Ioc_seq_lt_top {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {μ ν : Measure (ℝ≥0 × S)} (hμle : μ Set.univ ≤ 1)
    (hνbf : ν.IsBoundedlyFinite)
    (hEq : ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B →
      ν (Set.Ioc 0 t ×ˢ B) = (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 t ×ˢ B))
    (n : ℕ) (t : ℝ≥0) :
    (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) < ∞ := by
  have hμfin : μ Set.univ < ∞ := lt_of_le_of_lt hμle ENNReal.one_lt_top
  have hseq_meas := LocalizedSpace.measurableSet_seq (S := S) n
  have hseq_bdd := LocalizedSpace.isBounded_seq (S := S) n
  have hmeas_set : MeasurableSet (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) :=
    measurableSet_Ioc.prod hseq_meas
  have hνfin : ν (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) < ∞ :=
    hνbf.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hseq_bdd)
  by_cases hg : 0 < 1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal
  · have hbound : ∀ p ∈ Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n,
        nodeWeight μ p ≤
          (ENNReal.ofReal (1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal))⁻¹ := by
      intro p hp
      have hpt : p.1 ≤ t := hp.1.2
      have hle_meas : μ (Set.Iio p.1 ×ˢ (Set.univ : Set S)) ≤
          μ (Set.Iio t ×ˢ (Set.univ : Set S)) :=
        measure_mono (Set.prod_mono (Set.Iio_subset_Iio hpt) (Set.Subset.refl _))
      have hne : μ (Set.Iio t ×ˢ (Set.univ : Set S)) ≠ ∞ :=
        ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hμfin)
      have hle_s : 1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal ≤
          1 - (μ (Set.Iio p.1 ×ˢ (Set.univ : Set S))).toReal := by
        have := ENNReal.toReal_mono hne hle_meas
        linarith
      exact ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal hle_s)
    have hle_bound : (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) ≤
        (ENNReal.ofReal (1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal))⁻¹ *
          μ (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) := by
      rw [withDensity_apply (nodeWeight μ) hmeas_set]
      calc ∫⁻ p in Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n, nodeWeight μ p ∂μ
          ≤ ∫⁻ _p in Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n,
              (ENNReal.ofReal (1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal))⁻¹ ∂μ :=
            setLIntegral_mono' hmeas_set hbound
        _ = (ENNReal.ofReal (1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal))⁻¹ *
              μ (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) := by
            rw [setLIntegral_const]
    have hμfin_set : μ (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) < ∞ :=
      (measure_mono (Set.subset_univ _)).trans_lt hμfin
    have hinv_ne_top : (ENNReal.ofReal (1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hg))
    exact lt_of_le_of_lt hle_bound (ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr hinv_ne_top) (lt_top_iff_ne_top.mpr (ne_of_lt hμfin_set)))
  · have hg0 : 1 - (μ (Set.Iio t ×ˢ (Set.univ : Set S))).toReal = 0 :=
      le_antisymm (not_lt.mp hg) (node_g_nonneg hμle t)
    have hmu_ge : μ (Set.Ici t ×ˢ (Set.univ : Set S)) = 0 := node_g_zero_measure hμle hg0
    have hmeas_ge : MeasurableSet (Set.Ici t ×ˢ (Set.univ : Set S)) :=
      measurableSet_Ici.prod MeasurableSet.univ
    have hρ_ge : (μ.withDensity (nodeWeight μ)) (Set.Ici t ×ˢ (Set.univ : Set S)) = 0 := by
      rw [withDensity_apply _ hmeas_ge]
      exact setLIntegral_measure_zero _ _ hmu_ge
    have htpos : 0 < t := by
      by_contra hnot
      have ht0 : t = 0 := le_antisymm (le_of_not_gt hnot) zero_le
      subst ht0
      have hval : 1 - (μ (Set.Iio 0 ×ˢ (Set.univ : Set S))).toReal = 1 := by
        have hIio : (Set.Iio (0 : ℝ≥0)) = ∅ := by simp
        rw [hIio, Set.empty_prod, measure_empty]
        simp
      linarith
    have hsplit : Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n =
        (Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n) ∪
          (({t} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      ext p
      simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨hp0, hpt⟩, hpB⟩
        rcases lt_or_eq_of_le hpt with hlt | heq
        · exact Or.inl ⟨⟨hp0, hlt⟩, hpB⟩
        · exact Or.inr ⟨heq, hpB⟩
      · rintro (⟨⟨hp0, hlt⟩, hpB⟩ | ⟨heq, hpB⟩)
        · exact ⟨⟨hp0, hlt.le⟩, hpB⟩
        · exact ⟨⟨by simpa [heq] using htpos, heq.le⟩, hpB⟩
    have hdisj : Disjoint (Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n)
        (({t} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      rw [Set.disjoint_left]
      intro p hp hp'
      simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff] at hp hp'
      exact (not_lt_of_ge hp'.1.symm.le) hp.1.2
    have hρ_t : (μ.withDensity (nodeWeight μ)) (({t} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) = 0 := by
      refine measure_mono_null (fun p hp => ?_) hρ_ge
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true]
      exact hp.1.ge
    have hρ_Ioc_eq : (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) =
        (μ.withDensity (nodeWeight μ)) (Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n) := by
      have h := measure_union (μ := μ.withDensity (nodeWeight μ))
        (s₁ := Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n)
        (s₂ := (({t} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n))
        hdisj (measurableSet_singleton t |>.prod hseq_meas)
      rw [← hsplit] at h
      rw [h, hρ_t, add_zero]
    have hunion : (Set.Ioo 0 t : Set ℝ≥0) = ⋃ r : Set.Iio t, Set.Ioc 0 (r : ℝ≥0) := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · rintro ⟨hx0, hxt⟩
        exact ⟨⟨x, hxt⟩, hx0, le_rfl⟩
      · rintro ⟨r, hx0, hxr⟩
        exact ⟨hx0, hxr.trans_lt r.2⟩
    have hmono : Monotone fun r : Set.Iio t =>
        Set.Ioc 0 (r : ℝ≥0) ×ˢ LocalizedSpace.seq S n := by
      intro r s hrs
      exact Set.prod_mono (Set.Ioc_subset_Ioc_right hrs) (Set.Subset.refl _)
    have hρ_iSup : (μ.withDensity (nodeWeight μ)) (Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n) =
        ⨆ r : Set.Iio t,
          (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 (r : ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      rw [hunion, Set.iUnion_prod_const]
      exact hmono.measure_iUnion
    have hbound : ∀ r : Set.Iio t,
        (μ.withDensity (nodeWeight μ)) (Set.Ioc 0 (r : ℝ≥0) ×ˢ LocalizedSpace.seq S n) ≤
          ν (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) := by
      intro r
      rw [← hEq (r : ℝ≥0) (LocalizedSpace.seq S n) hseq_meas]
      exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right r.2.le) (Set.Subset.refl _))
    have hle_fin : (μ.withDensity (nodeWeight μ)) (Set.Ioo 0 t ×ˢ LocalizedSpace.seq S n) ≤
        ν (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) := by
      rw [hρ_iSup]
      exact iSup_le hbound
    rw [hρ_Ioc_eq]
    exact lt_of_le_of_lt hle_fin hνfin

/-- Check of `IsDiscountedCompensator`: its last condition is formula (5) with the denominator
`Z_{r-}`. Almost surely, for all `t` and all measurable `B`, `η_t B` is the integral of `1 / Z_{r-}`
over `r ∈ (0, t ∧ τ]` with respect to `ζ (dr × B)`. -/
theorem ae_eq_weightedMeasure_iff [Bornology S] [LocalizedSpace S] (hη : IsMarkedRandomMeasure η)
    (hζ : IsMarkedRandomMeasure ζ) (hle : ∀ᵐ ω ∂P, ζ ω Set.univ ≤ 1) (hsupp : ∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0) :
    (∀ᵐ ω ∂P, η ω = weightedMeasure (fun t ω _ ↦ (ENNReal.ofReal (leftSurvival ζ t ω))⁻¹) ζ ω) ↔
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → η ω (Set.Ioc 0 t ×ˢ B) =
        ∫⁻ p in {p | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) ∧ p.2 ∈ B},
          (ENNReal.ofReal (leftSurvival ζ p.1 ω))⁻¹ ∂ζ ω := by
  constructor
  · intro hL
    filter_upwards [hL, hsupp] with ω hηeq hsuppω
    intro t B hB
    rw [hηeq]
    have h := node_withDensity_Ioc_eq_setLIntegral (μ := ζ ω) (τ0 := τ ω) hsuppω t hB
      (nodeWeight (ζ ω))
    exact h
  · intro hR
    filter_upwards [hR, hle, hsupp] with ω hRω hleω hsuppω
    set ρ : Measure (ℝ≥0 × S) := (ζ ω).withDensity (nodeWeight (ζ ω)) with hρdef
    have hνzero : η ω (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0 := hη.measure_zero ω
    have hνbf : (η ω).IsBoundedlyFinite := hη.isBoundedlyFinite ω
    have hEq : ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B →
        η ω (Set.Ioc 0 t ×ˢ B) = ρ (Set.Ioc 0 t ×ˢ B) := by
      intro t B hB
      rw [hRω t B hB, hρdef]
      have h := node_withDensity_Ioc_eq_setLIntegral (μ := ζ ω) (τ0 := τ ω) hsuppω t hB
        (nodeWeight (ζ ω))
      rw [h]
      rfl
    have hρ_zero_univ : ρ (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0 := by
      rw [hρdef, withDensity_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
      exact setLIntegral_measure_zero _ _ (hζ.measure_zero ω)
    have hρ_zero_seq : ∀ n : ℕ, ρ (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) = 0 := by
      intro n
      exact measure_mono_null (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)) hρ_zero_univ
    have hη_zero_seq : ∀ n : ℕ, η ω (({0} : Set ℝ≥0) ×ˢ LocalizedSpace.seq S n) = 0 := by
      intro n
      exact measure_mono_null (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)) hνzero
    have hDfin : ∀ n : ℕ, ρ (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) < ∞ := by
      intro n
      have hIocfin := node_withDensity_Ioc_seq_lt_top (μ := ζ ω) (ν := η ω) hleω hνbf hEq n (n : ℝ≥0)
      have hseq_meas := LocalizedSpace.measurableSet_seq (S := S) n
      rw [node_Icc_eq_singleton_union_Ioc, Set.union_prod,
        measure_union (node_disjoint_singleton_Ioc_prod (n : ℝ≥0) (LocalizedSpace.seq S n))
          (measurableSet_Ioc.prod hseq_meas), hρ_zero_seq n, zero_add]
      simpa [hρdef] using hIocfin
    have hrestr : ∀ n : ℕ,
        (η ω).restrict (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) =
          ρ.restrict (Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) := by
      intro n
      set D := Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n with hDdef
      have hseq_meas := LocalizedSpace.measurableSet_seq (S := S) n
      have hDmeas : MeasurableSet D := measurableSet_Icc.prod hseq_meas
      have hνDfin : η ω D < ∞ :=
        hνbf.measure_lt_top_of_isBounded
          ((Metric.isBounded_Icc 0 (n : ℝ≥0)).prod (LocalizedSpace.isBounded_seq n))
      have hρDfin : ρ D < ∞ := hDfin n
      have hfinν : IsFiniteMeasure ((η ω).restrict D) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hνDfin⟩
      have hfinρ : IsFiniteMeasure (ρ.restrict D) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hρDfin⟩
      have hD_univ : ((η ω).restrict D) Set.univ = (ρ.restrict D) Set.univ := by
        rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hDdef,
          node_Icc_eq_singleton_union_Ioc, Set.union_prod,
          measure_union (node_disjoint_singleton_Ioc_prod (n : ℝ≥0) (LocalizedSpace.seq S n))
            (measurableSet_Ioc.prod hseq_meas),
          measure_union (node_disjoint_singleton_Ioc_prod (n : ℝ≥0) (LocalizedSpace.seq S n))
            (measurableSet_Ioc.prod hseq_meas),
          hη_zero_seq n, hρ_zero_seq n, zero_add, zero_add,
          hEq (n : ℝ≥0) (LocalizedSpace.seq S n) hseq_meas]
      refine ext_of_generate_finite (μ := (η ω).restrict D) (ν := ρ.restrict D)
        (nodeGenC S) (node_generateFrom_genC S).symm (node_isPiSystem_genC S) ?_ hD_univ
      rintro s (⟨a, b, B, hab, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · set a' := min a (n : ℝ≥0)
        set b' := min b (n : ℝ≥0)
        set B' := B ∩ LocalizedSpace.seq S n
        have hB'meas : MeasurableSet B' := hB.inter hseq_meas
        have hInt : (Set.Ioc a b ×ˢ B) ∩ D = Set.Ioc a' b' ×ˢ B' := by
          rw [hDdef, Set.prod_inter_prod, node_Ioc_inter_Icc_eq]
        have hmeas_gen : MeasurableSet (Set.Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
        rw [Measure.restrict_apply hmeas_gen, Measure.restrict_apply hmeas_gen, hInt]
        have hle_ab : a' ≤ b' := min_le_min hab.le le_rfl
        rcases lt_or_eq_of_le hle_ab with hlt | heq
        · by_cases ha0 : a' = 0
          · rw [ha0] at hlt ⊢
            exact hEq b' B' hB'meas
          · have hapos : 0 < a' := lt_of_le_of_ne zero_le (Ne.symm ha0)
            have hdiff : Set.Ioc a' b' ×ˢ B' =
                (Set.Ioc 0 b' ×ˢ B') \ (Set.Ioc 0 a' ×ˢ B') := by
              ext p
              simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_sdiff]
              constructor
              · rintro ⟨⟨ha'p, hpb⟩, hpB⟩
                refine ⟨⟨⟨lt_trans hapos ha'p, hpb⟩, hpB⟩, ?_⟩
                rintro ⟨⟨_, hpa'⟩, _⟩
                exact not_lt_of_ge hpa' ha'p
              · rintro ⟨⟨⟨hp0, hpb⟩, hpB⟩, hnot⟩
                have ha'p : a' < p.1 := by
                  by_contra hle
                  exact hnot ⟨⟨hp0, le_of_not_gt hle⟩, hpB⟩
                exact ⟨⟨ha'p, hpb⟩, hpB⟩
            have hmeas_b : MeasurableSet (Set.Ioc 0 b' ×ˢ B') := measurableSet_Ioc.prod hB'meas
            have hmeas_a : MeasurableSet (Set.Ioc 0 a' ×ˢ B') := measurableSet_Ioc.prod hB'meas
            have hsub : Set.Ioc 0 a' ×ˢ B' ⊆ Set.Ioc 0 b' ×ˢ B' :=
              Set.prod_mono (Set.Ioc_subset_Ioc_right hlt.le) (Set.Subset.refl _)
            have hν_fin : η ω (Set.Ioc 0 a' ×ˢ B') ≠ ∞ := by
              have hbdd : Bornology.IsBounded (Set.Ioc 0 a' ×ˢ B') :=
                (Metric.isBounded_Ioc (0 : ℝ≥0) a').prod
                  ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)
              exact ne_of_lt (hνbf.measure_lt_top_of_isBounded hbdd)
            have hρ_fin : ρ (Set.Ioc 0 a' ×ˢ B') ≠ ∞ := by
              have hsubsetD : Set.Ioc 0 a' ×ˢ B' ⊆ D := by
                intro p hp
                rw [hDdef]
                simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Icc] at hp ⊢
                exact ⟨⟨hp.1.1.le, hp.1.2.trans (min_le_right _ _)⟩, hp.2.2⟩
              exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubsetD) hρDfin)
            rw [hdiff, measure_sdiff hsub hmeas_a.nullMeasurableSet hν_fin,
              measure_sdiff hsub hmeas_a.nullMeasurableSet hρ_fin,
              hEq b' B' hB'meas, hEq a' B' hB'meas]
        · have hempty : Set.Ioc a' b' ×ˢ B' = ∅ := by
            rw [← heq]
            have hIoc0 : Set.Ioc a' a' = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro x hx
              exact lt_irrefl _ (lt_of_lt_of_le hx.1 hx.2)
            rw [hIoc0, Set.empty_prod]
          rw [hempty]
          simp
      · have hmeas0 : MeasurableSet (({0} : Set ℝ≥0) ×ˢ B) :=
          (measurableSet_singleton (0 : ℝ≥0)).prod hB
        rw [Measure.restrict_apply hmeas0, Measure.restrict_apply hmeas0]
        have hsub : (({0} : Set ℝ≥0) ×ˢ B) ∩ D ⊆ ({0} : Set ℝ≥0) ×ˢ Set.univ := by
          intro p hp
          exact ⟨hp.1.1, trivial⟩
        have h1 : η ω ((({0} : Set ℝ≥0) ×ˢ B) ∩ D) = 0 :=
          measure_mono_null hsub hνzero
        have h2 : ρ ((({0} : Set ℝ≥0) ×ˢ B) ∩ D) = 0 :=
          measure_mono_null hsub hρ_zero_univ
        rw [h1, h2]
    have hcover : (⋃ n : ℕ, Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n) = Set.univ := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n1, hn1⟩ := exists_nat_ge p.1
      obtain ⟨n2, hn2⟩ := LocalizedSpace.exists_subset_seq
        (Bornology.isBounded_singleton (x := p.2))
      refine ⟨max n1 n2, ⟨zero_le, hn1.trans (by exact_mod_cast Nat.le_max_left n1 n2)⟩, ?_⟩
      exact (LocalizedSpace.monotone_seq (Nat.le_max_right n1 n2)) (hn2 (Set.mem_singleton p.2))
    have hν_eq_ρ : η ω = ρ :=
      Measure.ext_of_iUnion_eq_univ hcover hrestr
    exact hν_eq_ρ

/-- Check of `IsOrthogonalTimes`: distinct constant times `c j` are orthogonal, with the unit masses
at `c j` as compensators (they are the compensators if `c j > 0`, see
`isDiscountedCompensator_const`). -/
theorem isOrthogonalTimes_const {J : Type*} {c : J → ℝ≥0} (hc : Function.Injective c) :
    IsOrthogonalTimes P (fun j _ ↦ (c j : WithTop ℝ≥0)) fun j _ ↦ Measure.dirac (c j) := by
  constructor
  · intro i j hij
    refine Eventually.of_forall fun ω hlt hEq => ?_
    apply hij
    apply hc
    exact WithTop.coe_inj.mp hEq
  · intro i j hij
    refine Eventually.of_forall fun ω => ?_
    have hne : c i ≠ c j := fun h => hij (hc h)
    have hats_i : Measure.atoms (Measure.dirac (c i)) = {c i} := by
      ext x
      simp only [Measure.atoms, Set.mem_ofPred_eq, Measure.dirac_apply, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply]
      by_cases h : c i = x
      · subst h; simp
      · simp [h, Ne.symm h]
    have hats_j : Measure.atoms (Measure.dirac (c j)) = {c j} := by
      ext x
      simp only [Measure.atoms, Set.mem_ofPred_eq, Measure.dirac_apply, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply]
      by_cases h : c j = x
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hats_i, hats_j]
    rw [Set.disjoint_singleton_left]
    simpa using hne

end Checks

end Kallenberg.Internal.Discounted
