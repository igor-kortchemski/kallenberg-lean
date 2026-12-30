/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.MarkTests
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Order.AtTopBotIxx

/-! # Auxiliary results: Exhaustion and change of scale

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionIntensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- The step `k / (n + 1)` used to exhaust positive thresholds. -/
private noncomputable def seqStep (k : ℝ≥0) (n : ℕ) : ℝ≥0 := k / ((n : ℝ≥0) + 1)

/-- The step `k / (n + 1)` is positive when `k > 0`. -/
private lemma seqStep_pos {k : ℝ≥0} (hk : 0 < k) (n : ℕ) : 0 < seqStep k n := by
  dsimp [seqStep]
  have hden : (0 : ℝ≥0) < ((n : ℝ≥0) + 1) := by positivity
  exact div_pos hk hden

/-- For every positive extended nonnegative real, `1 / (n + 1)` eventually lies below it. -/
private lemma exists_nat_one_div_lt_of_pos_ennreal {x : ℝ≥0∞} (hx : 0 < x) :
    ∃ n : ℕ, (seqStep 1 n : ℝ≥0∞) < x := by
  by_cases htop : x = ⊤
  · refine ⟨0, ?_⟩
    rw [htop]
    exact ENNReal.coe_lt_top
  · have hxNN0 : x.toNNReal ≠ 0 := by
      intro h
      have hc : (x.toNNReal : ℝ≥0∞) = 0 := by rw [h]; simp
      rw [ENNReal.coe_toNNReal htop] at hc
      exact ne_of_gt hx hc
    have hxNN : 0 < x.toNNReal := pos_iff_ne_zero.mpr hxNN0
    have hε : (0 : ℝ) < (x.toNNReal : ℝ) := by exact_mod_cast hxNN
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, ?_⟩
    rw [← ENNReal.coe_toNNReal htop]
    apply ENNReal.coe_lt_coe.mpr
    dsimp [seqStep]
    exact_mod_cast hn

/-- For positive `k` and positive `x`, `k / (n + 1)` eventually lies below `x`. -/
private lemma exists_nat_div_lt_of_pos_ennreal {k : ℝ≥0} (hk : 0 < k) {x : ℝ≥0∞} (hx : 0 < x) :
    ∃ n : ℕ, (seqStep k n : ℝ≥0∞) < x := by
  by_cases htop : x = ⊤
  · refine ⟨0, ?_⟩
    rw [htop]
    exact ENNReal.coe_lt_top
  · have hxNN0 : x.toNNReal ≠ 0 := by
      intro h
      have hc : (x.toNNReal : ℝ≥0∞) = 0 := by rw [h]; simp
      rw [ENNReal.coe_toNNReal htop] at hc
      exact ne_of_gt hx hc
    have hxNN : 0 < x.toNNReal := pos_iff_ne_zero.mpr hxNN0
    have hε : (0 : ℝ) < (x.toNNReal : ℝ) / (k : ℝ) := by
      apply div_pos
      · exact_mod_cast hxNN
      · exact_mod_cast hk
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hltR : (k : ℝ) / ((n : ℝ) + 1) < (x.toNNReal : ℝ) := by
      have h1 : (k : ℝ) * (1 / ((n : ℝ) + 1)) < (k : ℝ) * ((x.toNNReal : ℝ) / (k : ℝ)) :=
        mul_lt_mul_of_pos_left hn hkR
      have h2 : (k : ℝ) * ((x.toNNReal : ℝ) / (k : ℝ)) = (x.toNNReal : ℝ) := by
        field_simp
      rw [h2, mul_one_div] at h1
      exact h1
    refine ⟨n, ?_⟩
    rw [← ENNReal.coe_toNNReal htop]
    apply ENNReal.coe_lt_coe.mpr
    dsimp [seqStep]
    exact_mod_cast hltR

/-- The sets where the proxy lifetime exceeds `k / (n + 1)` exhaust the set where it is positive. -/
private lemma iUnion_lifetime_gt_div {S : Type v} [TopologicalSpace S] (a : S) {k : ℝ≥0}
    (hk : 0 < k) :
    (⋃ n : ℕ, {u : CadlagPath S | (seqStep k n : ℝ≥0∞) < lifetime a u}) =
      {u : CadlagPath S | (0 : ℝ≥0∞) < lifetime a u} := by
  ext u
  constructor
  · intro hu
    rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
    have hpos : (0 : ℝ≥0∞) < (seqStep k n : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (seqStep_pos hk n)
    exact lt_of_lt_of_le hpos hn.le
  · intro hu
    obtain ⟨n, hn⟩ := exists_nat_div_lt_of_pos_ennreal hk hu
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The excursions longer than `h` are the excursions whose proxy lifetime exceeds `h`. -/
private lemma longExcursions_eq_inter_lifetime {S : Type v} [TopologicalSpace S] (a : S)
    (h : ℝ≥0) :
    longExcursions a h = excursionPaths a ∩ {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} := by
  ext u
  constructor
  · intro hu
    refine ⟨hu.1, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [lifetime_eq_excursionLength hu.1]
    exact hu.2
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    rw [← lifetime_eq_excursionLength hu1]
    exact hu2

/-- Elementary extended nonnegative real cancellation: from `a⁻¹ * c = b⁻¹ * d` with finite
positive `a, b, c`, one gets `b = a * (d / c)`. -/
private lemma ennreal_eq_mul_of_inv_mul_eq {a b c d : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (hb0 : b ≠ 0) (hbt : b ≠ ∞)
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (h : a⁻¹ * c = b⁻¹ * d) :
    b = a * (d / c) := by
  have h1 : b * c = a * d := by
    calc
      b * c = (a * a⁻¹) * (b * c) := by rw [ENNReal.mul_inv_cancel ha0 hat, one_mul]
      _ = (a * b) * (a⁻¹ * c) := by ac_rfl
      _ = (a * b) * (b⁻¹ * d) := by rw [h]
      _ = (b * b⁻¹) * (a * d) := by ac_rfl
      _ = a * d := by rw [ENNReal.mul_inv_cancel hb0 hbt, one_mul]
  calc
    b = b * c / c := (ENNReal.mul_div_cancel_right hc0 hct).symm
    _ = a * d / c := by rw [h1]
    _ = a * (d / c) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Elementary extended nonnegative real cancellation: from `b = r * a` and
`a⁻¹ * x = b⁻¹ * y`, with finite positive `a, r`, one gets `y = r * x`. -/
private lemma ennreal_eq_mul_of_inv_mul_eq' {a b r x y : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (hr0 : r ≠ 0) (hrt : r ≠ ∞)
    (hb : b = r * a) (h : a⁻¹ * x = b⁻¹ * y) : y = r * x := by
  have hb_inv : b⁻¹ = r⁻¹ * a⁻¹ := by
    rw [hb, ENNReal.mul_inv (Or.inl hr0) (Or.inl hrt)]
  rw [hb_inv] at h
  have hx : x = r⁻¹ * y := by
    have ha_cancel : a * a⁻¹ = 1 := ENNReal.mul_inv_cancel ha0 hat
    calc x = (a * a⁻¹) * x := by rw [ha_cancel, one_mul]
      _ = a * (a⁻¹ * x) := by ac_rfl
      _ = a * (r⁻¹ * a⁻¹ * y) := by rw [h]
      _ = (a * a⁻¹) * (r⁻¹ * y) := by ac_rfl
      _ = r⁻¹ * y := by rw [ha_cancel, one_mul]
  calc y = (r * r⁻¹) * y := by rw [ENNReal.mul_inv_cancel hr0 hrt, one_mul]
    _ = r * (r⁻¹ * y) := by ac_rfl
    _ = r * x := by rw [hx]

/-- Scaling a set inside an extended nonnegative real inverse product. -/
private lemma ennreal_inv_mul_mul_eq {R a x : ℝ≥0∞} (hR0 : R ≠ 0) (hRt : R ≠ ∞) :
    (R * a)⁻¹ * (R * x) = a⁻¹ * x := by
  rw [ENNReal.mul_inv (Or.inl hR0) (Or.inl hRt)]
  calc
    (R⁻¹ * a⁻¹) * (R * x) = (R⁻¹ * R) * (a⁻¹ * x) := by ac_rfl
    _ = a⁻¹ * x := by rw [ENNReal.inv_mul_cancel hR0 hRt, one_mul]

/-- Conditional probability is invariant under positive nnreal scaling of the measure. -/
private lemma cond_nnreal_smul_eq_cond {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {r : ℝ≥0} (hr : 0 < r) :
    cond (r • μ) s = cond μ s := by
  have hsm : r • μ = (r : ℝ≥0∞) • μ := Measure.coe_nnreal_smul r μ
  ext t ht
  rw [hsm, cond_apply' ht ((r : ℝ≥0∞) • μ), cond_apply' ht μ]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ennreal_inv_mul_mul_eq (ENNReal.coe_ne_zero.mpr hr.ne') ENNReal.coe_ne_top]

/-- Every excursion law is a σ-finite measure. -/
theorem isExcursionLaw_sigmaFinite {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Type v} [TopologicalSpace S] [MeasurableSpace S] {a : S} {X : Ω → CadlagPath S}
    {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) : SigmaFinite ν := by
  let f : ℕ → Set (CadlagPath S) := fun n => longExcursions a (seqStep 1 n)
  have hC : (insert (excursionPaths a)ᶜ (Set.range f)).Countable :=
    Set.Countable.insert ((excursionPaths a)ᶜ) (Set.countable_range f)
  refine Measure.sigmaFinite_of_countable hC ?_ ?_
  · intro s hs
    rcases hs with rfl | ⟨n, rfl⟩
    · rw [hν.measure_compl]
      simp
    · dsimp [f]
      by_cases hlt : seqStep 1 n < criticalExcursionLength a X P
      · exact lt_top_iff_ne_top.mpr (hν.measure_ne_top (seqStep 1 n) (seqStep_pos one_pos n) hlt)
      · have hle : criticalExcursionLength a X P ≤ seqStep 1 n := le_of_not_gt hlt
        rw [hν.measure_eq_zero (seqStep 1 n) (seqStep_pos one_pos n) hle]
        exact ENNReal.zero_lt_top
  · apply Set.eq_univ_of_forall
    intro u
    by_cases hu : u ∈ excursionPaths a
    · have hlen : 0 < u.excursionLength a := hu.1
      rw [← lifetime_eq_excursionLength (a := a) hu] at hlen
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt_of_pos_ennreal hlen
      have hmem : u ∈ f n := by
        dsimp [f]
        exact ⟨hu, by rw [← lifetime_eq_excursionLength (a := a) hu]; exact hn⟩
      exact Set.mem_sUnion.mpr
        ⟨f n, Set.mem_insert_iff.mpr (Or.inr (Set.mem_range_self n)), hmem⟩
    · refine Set.mem_sUnion.mpr
        ⟨(excursionPaths a)ᶜ, Set.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
      simpa using hu

/-- The mass of the excursions longer than `h` tends to the mass of the excursion space as
`h ↓ 0`, on the positive subtype. -/
private lemma tendsto_measure_longExcursions_atBot_subtype {S : Type v} [TopologicalSpace S]
    [MeasurableSpace S] (a : S) (ν : Measure (CadlagPath S)) :
    Tendsto (fun h : Set.Ioi (0 : ℝ≥0) => ν (longExcursions a (h : ℝ≥0))) atBot
      (𝓝 (ν (excursionPaths a))) := by
  have hanti : Antitone fun h : Set.Ioi (0 : ℝ≥0) => longExcursions a (h : ℝ≥0) := by
    intro h1 h2 hle u hu
    exact ⟨hu.1, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hu.2⟩
  have hU : (⋃ h : Set.Ioi (0 : ℝ≥0), longExcursions a (h : ℝ≥0)) = excursionPaths a := by
    ext u
    constructor
    · intro hu
      rcases Set.mem_iUnion.mp hu with ⟨h, hh⟩
      exact hh.1
    · intro hu
      have hlen : 0 < u.excursionLength a := hu.1
      rw [← lifetime_eq_excursionLength (a := a) hu] at hlen
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt_of_pos_ennreal hlen
      let h : Set.Ioi (0 : ℝ≥0) := ⟨seqStep 1 n, seqStep_pos one_pos n⟩
      have hmem : u ∈ longExcursions a (h : ℝ≥0) := by
        refine ⟨hu, ?_⟩
        rw [← lifetime_eq_excursionLength (a := a) hu]
        exact hn
      exact Set.mem_iUnion.mpr ⟨h, hmem⟩
  have hlim := tendsto_measure_iUnion_atBot (μ := ν) hanti
  rw [hU] at hlim
  exact hlim

/-- For any measure on the path space, the mass of the excursions longer than `h` tends to the
mass of the excursion space as `h ↓ 0`. -/
theorem tendsto_measure_longExcursions_nhdsGT_zero {S : Type v} [TopologicalSpace S]
    [MeasurableSpace S] (a : S) (ν : Measure (CadlagPath S)) :
    Tendsto (fun h : ℝ≥0 => ν (longExcursions a h)) (𝓝[>] (0 : ℝ≥0))
      (𝓝 (ν (excursionPaths a))) :=
  (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ≥0))).mp
    (tendsto_measure_longExcursions_atBot_subtype a ν)

/-- An excursion law with critical excursion length `0` is the zero measure. -/
theorem eq_zero_of_criticalExcursionLength_eq_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {S : Type v} [TopologicalSpace S] [MeasurableSpace S] {a : S}
    {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P)
    (hcrit : criticalExcursionLength a X P = 0) : ν = 0 := by
  have hlim := tendsto_measure_longExcursions_atBot_subtype a ν
  have hzero_fun : (fun h : Set.Ioi (0 : ℝ≥0) => ν (longExcursions a (h : ℝ≥0))) = fun _ => 0 := by
    funext h
    exact hν.measure_eq_zero h.1 h.2 (by rw [hcrit]; exact bot_le)
  have hlim0 : Tendsto (fun h : Set.Ioi (0 : ℝ≥0) => ν (longExcursions a (h : ℝ≥0)))
      atBot (𝓝 0) := by
    simp only [hzero_fun]
    exact tendsto_const_nhds
  have hD0 : ν (excursionPaths a) = 0 := (tendsto_nhds_unique hlim0 hlim).symm
  have huniv : ν Set.univ = 0 := by
    rw [← Set.union_compl_self (excursionPaths a), measure_union_null hD0 hν.measure_compl]
  exact Measure.measure_univ_eq_zero.mp huniv

section ExcursionLaw

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
  [BorelSpace S] {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Lemma 29.10 (ii): the excursion law is unique up to a normalization, which is
a factor in `(0, ∞)`. -/
theorem exists_eq_smul_of_isExcursionLaw {ν ν' : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (hν' : IsExcursionLaw a X ν' P) :
    ∃ r : ℝ≥0, 0 < r ∧ ν' = r • ν := by
  by_cases hcrit : criticalExcursionLength a X P = 0
  · have hν0 : ν = 0 := eq_zero_of_criticalExcursionLength_eq_zero hν hcrit
    have hν'0 : ν' = 0 := eq_zero_of_criticalExcursionLength_eq_zero hν' hcrit
    refine ⟨1, one_pos, ?_⟩
    simp [hν0, hν'0]
  · have hcritpos : 0 < criticalExcursionLength a X P := lt_of_le_of_ne bot_le (Ne.symm hcrit)
    obtain ⟨k, hk0E, hklt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcritpos
    have hk0 : 0 < k := ENNReal.coe_pos.mp hk0E
    let c : ℝ≥0∞ := ν (longExcursions a k)
    let d : ℝ≥0∞ := ν' (longExcursions a k)
    have hc0 : c ≠ 0 := hν.measure_ne_zero k hk0 hklt
    have hct : c ≠ ∞ := hν.measure_ne_top k hk0 hklt
    have hd0 : d ≠ 0 := hν'.measure_ne_zero k hk0 hklt
    have hdt : d ≠ ∞ := hν'.measure_ne_top k hk0 hklt
    let rE : ℝ≥0∞ := d / c
    have hrE0 : rE ≠ 0 := (ENNReal.div_ne_zero).mpr ⟨hd0, hct⟩
    have hrEt : rE ≠ ∞ := ENNReal.div_ne_top hdt hc0
    have hEmeas : ∀ h : ℝ≥0,
        MeasurableSet {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} := fun h =>
      measurableSet_lt measurable_const (measurable_lifetime a)
    have hDinter : ∀ h : ℝ≥0, h ≤ k →
        longExcursions a h ∩ {u : CadlagPath S | (k : ℝ≥0∞) < lifetime a u} =
          longExcursions a k := by
      intro h hhk
      ext u
      rw [longExcursions_eq_inter_lifetime a h, longExcursions_eq_inter_lifetime a k]
      constructor
      · rintro ⟨⟨hu0, _⟩, hku⟩
        exact ⟨hu0, hku⟩
      · rintro ⟨hu0, hku⟩
        exact ⟨⟨hu0, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hhk) hku⟩, hku⟩
    have hratio : ∀ h : ℝ≥0, 0 < h → h ≤ k →
        ν' (longExcursions a h) = rE * ν (longExcursions a h) := by
      intro h hh hhk
      have hhk_lt : (h : ℝ≥0∞) < criticalExcursionLength a X P :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hhk) hklt
      have hcond : cond ν (longExcursions a h) = cond ν' (longExcursions a h) := by
        rw [← (hν.hasLaw_first h hh hhk_lt).map_eq,
          ← (hν'.hasLaw_first h hh hhk_lt).map_eq]
      have hval := congrArg (fun μ : Measure (CadlagPath S) =>
        μ {u : CadlagPath S | (k : ℝ≥0∞) < lifetime a u}) hcond
      simp only [cond_apply' (hEmeas k)] at hval
      rw [hDinter h hhk] at hval
      have ha0 : ν (longExcursions a h) ≠ 0 := hν.measure_ne_zero h hh hhk_lt
      have hat : ν (longExcursions a h) ≠ ∞ := hν.measure_ne_top h hh hhk_lt
      have hb0 : ν' (longExcursions a h) ≠ 0 := hν'.measure_ne_zero h hh hhk_lt
      have hbt : ν' (longExcursions a h) ≠ ∞ := hν'.measure_ne_top h hh hhk_lt
      simpa [rE, mul_comm] using
        (ennreal_eq_mul_of_inv_mul_eq ha0 hat hb0 hbt hc0 hct hval)
    have hpt : ∀ h : ℝ≥0, 0 < h → h ≤ k → ∀ s : Set (CadlagPath S), MeasurableSet s →
        s ⊆ {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} →
        ν' s = rE * ν s := by
      intro h hh hhk s hs hsub
      have hhk_lt : (h : ℝ≥0∞) < criticalExcursionLength a X P :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hhk) hklt
      have hcond : cond ν (longExcursions a h) = cond ν' (longExcursions a h) := by
        rw [← (hν.hasLaw_first h hh hhk_lt).map_eq,
          ← (hν'.hasLaw_first h hh hhk_lt).map_eq]
      have hval := congrArg (fun μ : Measure (CadlagPath S) => μ s) hcond
      simp only [cond_apply' hs] at hval
      have hDinter_s : longExcursions a h ∩ s = excursionPaths a ∩ s := by
        rw [longExcursions_eq_inter_lifetime a h]
        ext u
        constructor
        · rintro ⟨⟨hu0, _⟩, hus⟩
          exact ⟨hu0, hus⟩
        · rintro ⟨hu0, hus⟩
          exact ⟨⟨hu0, hsub hus⟩, hus⟩
      rw [hDinter_s, Set.inter_comm (excursionPaths a), measure_inter_conull hν.measure_compl,
        measure_inter_conull hν'.measure_compl] at hval
      have ha0 : ν (longExcursions a h) ≠ 0 := hν.measure_ne_zero h hh hhk_lt
      have hat : ν (longExcursions a h) ≠ ∞ := hν.measure_ne_top h hh hhk_lt
      exact ennreal_eq_mul_of_inv_mul_eq' ha0 hat hrE0 hrEt (hratio h hh hhk) hval
    have hres : ∀ h : ℝ≥0, 0 < h → h ≤ k →
        ν'.restrict {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} =
          rE • ν.restrict {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} := by
      intro h hh hhk
      apply Measure.ext
      intro t ht
      rw [Measure.restrict_apply ht, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply ht]
      have hsub : t ∩ {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} ⊆
          {u : CadlagPath S | (h : ℝ≥0∞) < lifetime a u} := Set.inter_subset_right
      exact hpt h hh hhk _ (ht.inter (hEmeas h)) hsub
    let hseq : ℕ → ℝ≥0 := fun n => seqStep k n
    have hU : ν'.restrict (⋃ n : ℕ, {u : CadlagPath S | (hseq n : ℝ≥0∞) < lifetime a u}) =
        (rE • ν).restrict
          (⋃ n : ℕ, {u : CadlagPath S | (hseq n : ℝ≥0∞) < lifetime a u}) := by
      rw [Measure.restrict_iUnion_congr]
      intro n
      rw [hres (hseq n) (seqStep_pos hk0 n) (by
        dsimp [hseq, seqStep]
        have hden : (1 : ℝ≥0) ≤ ((n : ℝ≥0) + 1) := by simp
        exact div_le_self hk0.le hden)]
      rw [Measure.restrict_smul]
    have hmono_union : (⋃ n : ℕ, {u : CadlagPath S | (hseq n : ℝ≥0∞) < lifetime a u}) =
        {u : CadlagPath S | (0 : ℝ≥0∞) < lifetime a u} :=
      iUnion_lifetime_gt_div a hk0
    rw [hmono_union] at hU
    have hνE0 : ν.restrict {u : CadlagPath S | (0 : ℝ≥0∞) < lifetime a u} = ν := by
      apply Measure.restrict_eq_self_of_ae_mem
      have hD0 : ∀ᵐ u ∂ν, u ∈ excursionPaths a := by
        filter_upwards [ae_eq_univ.mpr hν.measure_compl] with u hu
        simpa using hu
      refine hD0.mono ?_
      intro u hu
      simp only [Set.mem_ofPred_eq]
      rw [lifetime_eq_excursionLength (a := a) hu]
      exact hu.1
    have hν'E0 : ν'.restrict {u : CadlagPath S | (0 : ℝ≥0∞) < lifetime a u} = ν' := by
      apply Measure.restrict_eq_self_of_ae_mem
      have hD0 : ∀ᵐ u ∂ν', u ∈ excursionPaths a := by
        filter_upwards [ae_eq_univ.mpr hν'.measure_compl] with u hu
        simpa using hu
      refine hD0.mono ?_
      intro u hu
      simp only [Set.mem_ofPred_eq]
      rw [lifetime_eq_excursionLength (a := a) hu]
      exact hu.1
    rw [Measure.restrict_smul, hνE0, hν'E0] at hU
    let r : ℝ≥0 := rE.toNNReal
    have hr0 : 0 < r := by
      apply pos_iff_ne_zero.mpr
      intro h
      have hz : rE.toNNReal = 0 := h
      rw [ENNReal.toNNReal_eq_zero_iff] at hz
      rcases hz with hz | hz
      · exact hrE0 hz
      · exact hrEt hz
    have hrcoe : (r : ℝ≥0∞) = rE := ENNReal.coe_toNNReal hrEt
    refine ⟨r, hr0, ?_⟩
    have hsm : r • ν = rE • ν := by
      rw [← Measure.coe_nnreal_smul r ν, hrcoe]
    rw [hsm]
    exact hU

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- Check of `IsExcursionLaw`: every normalization of an excursion law is an excursion law. -/
theorem isExcursionLaw_smul {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P)
    {r : ℝ≥0} (hr : 0 < r) :
    IsExcursionLaw a X (r • ν) P := by
  have hsmul : ∀ s : Set (CadlagPath S), (r • ν) s = (r : ℝ≥0∞) * ν s := fun s => by
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsmul, hν.measure_compl, mul_zero]
  · intro h hh hhlt
    rw [hsmul]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hr.ne') (hν.measure_ne_zero h hh hhlt)
  · intro h hh hhlt
    rw [hsmul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hν.measure_ne_top h hh hhlt)
  · intro h hh hhlt
    rw [cond_nnreal_smul_eq_cond hr]
    exact hν.hasLaw_first h hh hhlt
  · intro h hh hhle
    rw [hsmul, hν.measure_eq_zero h hh hhle, mul_zero]

end ExcursionLaw

end Kallenberg.Internal.LocalTime
