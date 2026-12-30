/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorIncreasingProcesses
public import Kallenberg.Internal.StochasticIntegrators.IntegratorIntervalSemiring
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.PointProcesses.CompensatorFromIncrements

/-! # Masses of intervals for a random measure on the half-line

For a set `B` of the semiring `intervalSets` and a random measure `ξ` on `ℝ≥0`, the masses
`ξ (B ∩ (0, s])` and `ξ (B ∩ (0, s))` depend measurably on `(s, ω)`, and the second one is
predictable when `ξ` has a compensator. The same holds for the integrals over `(0, s]` and `(0, s)`
of a simple function over `intervalSets`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### Intervals cut at a time -/

/-- The mass of `(a, u]` is the difference of the masses of `(0, u]` and `(0, a]`, also for `u < a`.
-/
lemma measure_Ioc_eq_tsub {μ : Measure ℝ≥0} (hμ : μ.IsBoundedlyFinite) (a u : ℝ≥0) :
    μ (Set.Ioc a u) = μ (Set.Ioc 0 u) - μ (Set.Ioc 0 a) := by
  rcases le_total a u with hau | hua
  · have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a u) :=
      Set.disjoint_left.2 fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
    refine (ENNReal.sub_eq_of_eq_add_rev
      (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 a)).ne ?_).symm
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hau, measure_union hdisj measurableSet_Ioc]
  · rw [Set.Ioc_eq_empty (not_lt.2 hua), measure_empty,
      tsub_eq_zero_of_le (measure_mono (Set.Ioc_subset_Ioc_right hua))]

/-- A set of `intervalSets` cut at a time `q` is an interval whose endpoints are cut at `q`. -/
lemma exists_inter_Ioc_eq_Ioc_min {B : Set ℝ≥0} (hB : B ∈ intervalSets) :
    ∃ a b : ℝ≥0, ∀ q : ℝ≥0, B ∩ Set.Ioc 0 q = Set.Ioc (min a q) (min b q) := by
  rcases mem_intervalSets_iff.1 hB with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
  · refine ⟨0, b, fun q => ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff, min_lt_iff]
    constructor
    · rintro ⟨hxb, h0, hxq⟩
      exact ⟨Or.inl h0, hxb, hxq⟩
    · rintro ⟨h0 | hqx, hxb, hxq⟩
      · exact ⟨hxb, h0, hxq⟩
      · exact absurd hqx (not_lt_of_ge hxq)
  · refine ⟨a, b, fun q => ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff, min_lt_iff]
    constructor
    · rintro ⟨⟨hax, hxb⟩, -, hxq⟩
      exact ⟨Or.inl hax, hxb, hxq⟩
    · rintro ⟨hax | hqx, hxb, hxq⟩
      · exact ⟨⟨hax, hxb⟩, lt_of_le_of_lt zero_le hax, hxq⟩
      · exact absurd hqx (not_lt_of_ge hxq)

/-- The mass of `B ∩ (0, s)` is the supremum of the masses of `B ∩ (0, q]` over the rational times
`q < s`. -/
lemma measure_inter_Ioo_eq_iSup (μ : Measure ℝ≥0) (B : Set ℝ≥0) (s : ℝ≥0) :
    μ (B ∩ Set.Ioo 0 s) =
      ⨆ q : ℚ≥0, if (q : ℝ≥0) < s then μ (B ∩ Set.Ioc 0 (q : ℝ≥0)) else 0 := by
    let t : Set (ℚ≥0) := {q : ℚ≥0 | (q : ℝ≥0) < s}
    have hdir : DirectedOn (Function.onFun (fun x1 x2 : Set ℝ≥0 => x1 ⊆ x2)
        fun q : ℚ≥0 => B ∩ Set.Ioc 0 (q : ℝ≥0)) t := by
      intro q hq q' hq'
      have hmax : (max q q' : ℚ≥0) ∈ t := by
        have h := max_lt (show (q : ℝ≥0) < s from hq) (show (q' : ℝ≥0) < s from hq')
        simpa [t] using h
      refine ⟨max q q', hmax, ?_, ?_⟩
      · exact Set.inter_subset_inter_right B
          (Set.Ioc_subset_Ioc_right (by exact_mod_cast (le_max_left (q : ℚ) (q' : ℚ))))
      · exact Set.inter_subset_inter_right B
          (Set.Ioc_subset_Ioc_right (by exact_mod_cast (le_max_right (q : ℚ) (q' : ℚ))))
    have hunion : (⋃ q ∈ t, B ∩ Set.Ioc 0 (q : ℝ≥0)) = B ∩ Set.Ioo 0 s := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, t, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, hxB, hx0, hxq⟩
        exact ⟨hxB, hx0, lt_of_le_of_lt hxq hq⟩
      · rintro ⟨hxB, hx0, hxs⟩
        obtain ⟨r, hrx, hrs⟩ := exists_rat_btwn (show (x : ℝ) < (s : ℝ) by exact_mod_cast hxs)
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := le_trans x.coe_nonneg hrx.le
        let q : ℚ≥0 := ⟨r, by exact_mod_cast hr0⟩
        refine ⟨q, ?_, hxB, hx0, ?_⟩
        · exact_mod_cast hrs
        · exact_mod_cast hrx.le
    rw [← hunion, measure_biUnion_eq_iSup (Set.countable_univ.mono (Set.subset_univ t)) hdir]
    refine iSup_congr fun q => ?_
    by_cases hq : (q : ℝ≥0) < s
    · rw [ite_eq_left hq]
      exact iSup_pos hq
    · rw [ite_eq_right hq]
      exact iSup_neg hq

/-- If `F` vanishes after `t` and `0` is not an atom, then the integral of `F` is its integral over
`(0, t]`. -/
lemma lintegral_eq_setLIntegral_Ioc {μ : Measure ℝ≥0} (h0 : μ {0} = 0) {t : ℝ≥0} {F : ℝ≥0 → ℝ≥0∞}
    (hF : ∀ s, t < s → F s = 0) : ∫⁻ s, F s ∂μ = ∫⁻ s in Set.Ioc 0 t, F s ∂μ := by
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
  by_cases hst : s ≤ t
  · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨pos_iff_ne_zero.2 hs, hst⟩)]
  · rw [Set.indicator_of_notMem fun h : s ∈ Set.Ioc 0 t => hst h.2, hF s (lt_of_not_ge hst)]

/-! ### Joint measurability -/

section Joint

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → Measure ℝ≥0}

/-- The mass of `(0, s]` is measurable in `(s, ω)`. -/
lemma measurable_measure_Ioc_prod (hξ : Measurable ξ) (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite) :
    Measurable fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1) := by
  have h : Measurable fun p : ℝ≥0 × Ω => massProcess ξ p.1 p.2 :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (Y := fun t (p : ℝ≥0 × Ω) => massProcess ξ t p.2)
      (fun t => ENNReal.measurable_toReal.comp
        (((Measure.measurable_coe measurableSet_Ioc).comp hξ).comp measurable_snd))
      (fun p => Kallenberg.Internal.PointProcesses.rightContinuous_Ioc_toReal_of_isBoundedlyFinite (hbf p.2))
      measurable_fst
  simpa only [ofReal_massProcess (hbf _)] using h.ennreal_ofReal

/-- For `B` in `intervalSets`, the mass of `B ∩ (0, s]` is measurable in `(s, ω)`. -/
lemma measurable_measure_inter_Ioc_prod (hξ : Measurable ξ) (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    {B : Set ℝ≥0} (hB : B ∈ intervalSets) :
    Measurable fun p : ℝ≥0 × Ω => ξ p.2 (B ∩ Set.Ioc 0 p.1) := by
  obtain ⟨a, b, hab⟩ := exists_inter_Ioc_eq_Ioc_min hB
  have h (c : ℝ≥0) : Measurable fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 (min c p.1)) :=
    (measurable_measure_Ioc_prod hξ hbf).comp ((measurable_const.min measurable_fst).prodMk measurable_snd)
  have hEq : (fun p : ℝ≥0 × Ω => ξ p.2 (B ∩ Set.Ioc 0 p.1)) = fun p =>
      ξ p.2 (Set.Ioc 0 (min b p.1)) - ξ p.2 (Set.Ioc 0 (min a p.1)) :=
    funext fun p => by rw [hab, measure_Ioc_eq_tsub (hbf p.2)]
  rw [hEq]
  exact (h b).sub (h a)

/-- An integral of a simple function over `intervalSets`, over a set depending on a parameter, is
measurable in the parameter when it is so for the masses of the sets of `intervalSets`. -/
lemma measurable_setLIntegral_of_isSimpleOver_intervalSets {α : Type*} {mα : MeasurableSpace α}
    {ν : α → Measure ℝ≥0} {A : α → Set ℝ≥0} {f : ℝ≥0 → ℝ≥0} (hf : IsSimpleOver intervalSets f)
    (h : ∀ B ∈ intervalSets, Measurable fun a => ν a (B ∩ A a)) :
    Measurable fun a => ∫⁻ r in A a, (f r : ℝ≥0∞) ∂ν a := by
  rcases hf with ⟨F, c, hFC, rfl⟩
  simp only [setLIntegral_sum_indicator fun B hB => measurableSet_of_mem_intervalSets (hFC hB)]
  exact Finset.measurable_sum F fun B hB => (h B (hFC hB)).const_mul _

/-- The integral over `(0, s]` of a simple function over `intervalSets` is measurable in `(s, ω)`.
-/
lemma measurable_setLIntegral_Ioc_of_isSimpleOver (hξ : Measurable ξ)
    (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite) {f : ℝ≥0 → ℝ≥0} (hf : IsSimpleOver intervalSets f) :
    Measurable fun p : ℝ≥0 × Ω => ∫⁻ r in Set.Ioc 0 p.1, (f r : ℝ≥0∞) ∂ξ p.2 :=
  measurable_setLIntegral_of_isSimpleOver_intervalSets hf fun _ hB =>
    measurable_measure_inter_Ioc_prod hξ hbf hB

end Joint

/-! ### Predictability -/

section Predictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The process equal to `0` up to the time `q` and to an `𝓕_q`-measurable variable after `q` is
predictable. -/
lemma measurable_predictable_ite_lt {q : ℝ≥0} {Y : Ω → ℝ≥0∞} (hY : Measurable[𝓕 q] Y) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => if q < p.1 then Y p.2 else 0 := by
  intro C hC
  have h1 : MeasurableSet[𝓕.predictable] (Set.Ioi q ×ˢ (Y ⁻¹' C)) := measurableSet_predictable_Ioi_prod (hY hC)
  have h2 : MeasurableSet[𝓕.predictable] (Set.Ioi q ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod MeasurableSet.univ
  by_cases h0 : (0 : ℝ≥0∞) ∈ C
  · convert h1.union h2.compl using 1
    ext p
    by_cases hp : q < p.1 <;> simp [hp, h0]
  · convert h1 using 1
    ext p
    by_cases hp : q < p.1 <;> simp [hp, h0]

/-- If `ξ` has a compensator and `B` is in `intervalSets`, then the mass of `B ∩ (0, q]` is
`𝓕_q`-measurable. -/
lemma measurable_measure_inter_Ioc_of_isTimeCompensator {ξ η : Ω → Measure ℝ≥0}
    (h : IsTimeCompensator 𝓕 P ξ η) {B : Set ℝ≥0} (hB : B ∈ intervalSets) (q : ℝ≥0) :
    Measurable[𝓕 q] fun ω => ξ ω (B ∩ Set.Ioc 0 q) := by
  obtain ⟨a, b, hab⟩ := exists_inter_Ioc_eq_Ioc_min hB
  have hbf := h.source.isBoundedlyFinite
  have hmeas (c : ℝ≥0) : Measurable[𝓕 q] fun ω => ξ ω (Set.Ioc 0 (min c q)) := by
    have h1 := ((adapted_massProcess_of_isTimeCompensator h (min c q)).mono
      (𝓕.mono (min_le_right c q)) le_rfl).ennreal_ofReal
    simpa only [ofReal_massProcess (hbf _)] using h1
  have hEq : (fun ω => ξ ω (B ∩ Set.Ioc 0 q)) = fun ω =>
      ξ ω (Set.Ioc 0 (min b q)) - ξ ω (Set.Ioc 0 (min a q)) :=
    funext fun ω => by rw [hab, measure_Ioc_eq_tsub (hbf ω)]
  rw [hEq]
  exact (hmeas b).sub (hmeas a)

/-- If `ξ` has a compensator, then the integral over `(0, s)` of a simple function over
`intervalSets` is a predictable process. -/
lemma measurable_predictable_setLIntegral_Ioo_of_isSimpleOver {ξ η : Ω → Measure ℝ≥0}
    (h : IsTimeCompensator 𝓕 P ξ η) {f : ℝ≥0 → ℝ≥0} (hf : IsSimpleOver intervalSets f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => ∫⁻ r in Set.Ioo 0 p.1, (f r : ℝ≥0∞) ∂ξ p.2 := by
  refine measurable_setLIntegral_of_isSimpleOver_intervalSets hf fun B hB => ?_
  simp only [measure_inter_Ioo_eq_iSup]
  exact Measurable.iSup fun q : ℚ≥0 =>
    measurable_predictable_ite_lt (measurable_measure_inter_Ioc_of_isTimeCompensator h hB (q : ℝ≥0))

end Predictable

end Kallenberg.Internal.StochasticIntegrators
