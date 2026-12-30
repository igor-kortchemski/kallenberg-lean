/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Kallenberg.Internal.PalmMeasures.OrderedPointsVoronoiAtoms
public import Kallenberg.Internal.PalmMeasures.StationaryZeroInfinityLaws

/-! # Auxiliary results: Inversion by the first point on the line

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Shifts of measures on `ℝ` -/

private lemma map_add_apply_singleton_zero (μ : Measure ℝ) (r : ℝ) :
    (μ.map (fun s : ℝ => r + s)) ({0} : Set ℝ) = μ {-r} := by
  rw [Measure.map_apply (measurable_const_add r) (measurableSet_singleton 0)]
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor <;> intro h <;> linarith

private lemma measure_singleton_ne_one_eq_zero {μ : Measure ℝ}
    (hbf : μ.IsBoundedlyFinite) (hsimple : μ.IsSimplePointMeasure) :
    μ {x : ℝ | μ {x} ≠ 1} = 0 := by
  classical
  obtain ⟨ι, hcount, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hsimple.1
  let _ : Countable ι := hcount
  have hmem_range : ∀ x ∈ Set.range s, μ {x} = 1 := by
    rintro x ⟨i, rfl⟩
    have hle : (1 : ℝ≥0∞) ≤ μ {s i} := by
      rw [← hs, Measure.sum_apply _ (measurableSet_singleton (s i))]
      calc
        (1 : ℝ≥0∞) = (Measure.dirac (s i)) {s i} := by simp
        _ ≤ ∑' j, (Measure.dirac (s j)) {s i} :=
          ENNReal.le_tsum (f := fun j => (Measure.dirac (s j)) {s i}) i
    rcases hsimple.2 (s i) with h0 | h1
    · rw [h0] at hle
      exact absurd hle (by simp)
    · exact h1
  have hnot_range : ∀ x ∉ Set.range s, μ {x} = 0 := by
    intro x hx
    rw [← hs, Measure.sum_apply _ (measurableSet_singleton x)]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    have hne : s j ≠ x := fun h => hx ⟨j, h⟩
    simp [Set.indicator, hne]
  have hset : {x : ℝ | μ {x} ≠ 1} = (Set.range s)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro hx hmem
      exact hx (hmem_range x hmem)
    · intro hx hmem
      rw [hnot_range x hx] at hmem
      exact zero_ne_one hmem
  rw [hset, ← hs, Measure.sum_apply _ (Set.countable_range s).measurableSet.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [Measure.dirac_apply' _ (Set.countable_range s).measurableSet.compl]
  simp [Set.indicator]

/-! ### The ordered point at `0` and the first positive ordered point -/

/-- The `0`-th ordered point of a simple point measure with infinite mass on both half-lines is
attained at a point of mass `1`. -/
private lemma mass_set_orderedPoint_zero_eq_one {μ : Measure ℝ}
    (hbf : μ.IsBoundedlyFinite) (hsimple : μ.IsSimplePointMeasure)
    (hpos : μ (Set.Ioi 0) = ∞) (hneg : μ (Set.Iic 0) = ∞) :
    μ {x : ℝ | orderedPoint μ 0 = (x : EReal)} = 1 := by
  obtain ⟨a, ha, ha0, ha1, htop, hbot, hμ⟩ :=
    exists_strictMono_sum_dirac_of_isSimplePointMeasure hbf hsimple hpos hneg
  have hord0 : orderedPoint μ 0 = (a 0 : EReal) := by
    rw [hμ]
    exact orderedPoint_sum_dirac ha ha0 ha1 0
  have hset : {x : ℝ | orderedPoint μ 0 = (x : EReal)} = {a 0} := by
    ext x
    rw [hord0]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [EReal.coe_eq_coe_iff, eq_comm]
  rw [hset, hμ, Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard a
    (measurableSet_singleton (a 0))]
  have hpre : {k : ℤ | a k ∈ ({a 0} : Set ℝ)} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ha.injective h
    · intro h
      rw [h]
  rw [hpre]
  simp

/-- For a strictly increasing real sequence tending to `±∞`, there is an integer `k` with
`a k ≤ y < a (k + 1)`. -/
private lemma exists_int_floor_lt {a : ℤ → ℝ} (ha : StrictMono a)
    (htop : Tendsto a atTop atTop) (hbot : Tendsto a atBot atBot) (y : ℝ) :
    ∃ k : ℤ, a k ≤ y ∧ y < a (k + 1) := by
  classical
  obtain ⟨j0, hj0all⟩ := tendsto_atBot_atBot.1 hbot y
  have hj0 : a j0 ≤ y := hj0all j0 le_rfl
  obtain ⟨j1, hj1all⟩ := tendsto_atTop_atTop.1 htop y
  have hj1 : y ≤ a j1 := hj1all j1 le_rfl
  have hex : ∃ j : ℤ, y < a j := by
    by_cases h : y < a j1
    · exact ⟨j1, h⟩
    · have hyj1 : y = a j1 := le_antisymm hj1 (le_of_not_gt h)
      exact ⟨j1 + 1, by rw [hyj1]; exact ha (by omega)⟩
  obtain ⟨j2, hj2⟩ := hex
  let T : Finset ℤ := (Finset.Icc j0 j2).filter fun j => a j ≤ y
  have hj0_mem : j0 ∈ T := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ?_⟩, hj0⟩
    by_contra h
    have hlt : j2 < j0 := lt_of_not_ge h
    have := ha.monotone hlt.le
    linarith
  have hTne : T.Nonempty := ⟨j0, hj0_mem⟩
  let k : ℤ := T.max' hTne
  have hk_mem : k ∈ T := Finset.max'_mem T hTne
  have hkIcc : k ∈ Finset.Icc j0 j2 := (Finset.mem_filter.1 hk_mem).1
  have hj0_le_k : j0 ≤ k := (Finset.mem_Icc.1 hkIcc).1
  refine ⟨k, (Finset.mem_filter.1 hk_mem).2, ?_⟩
  by_contra hnot
  have hak1 : a (k + 1) ≤ y := le_of_not_gt hnot
  have hk_le_j2 : k ≤ j2 := (Finset.mem_Icc.1 hkIcc).2
  have hk1_le_j2 : k + 1 ≤ j2 := by
    by_contra hgt
    have hj2_le_k : j2 ≤ k := by omega
    have hk_eq : k = j2 := le_antisymm hk_le_j2 hj2_le_k
    have hlt : a j2 < a (k + 1) := by
      rw [← hk_eq]
      exact ha (by omega)
    linarith
  have hk1_mem : k + 1 ∈ T := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hk1_le_j2⟩, hak1⟩
  have := Finset.le_max' T (k + 1) hk1_mem
  omega

/-- Shifting a strictly increasing Dirac sum so that a floor point `a k` lands at `-x` moves
the `0`-th ordered point to `x + a k`. -/
private lemma orderedPoint_map_add_sum_dirac_of_floor
    {a : ℤ → ℝ} (ha : StrictMono a) {x : ℝ} {k : ℤ}
    (hk0 : a k ≤ -x) (hk1 : -x < a (k + 1)) :
    orderedPoint ((Measure.sum fun j : ℤ => Measure.dirac (a j)).map fun s : ℝ => x + s) 0 =
      ((x + a k : ℝ) : EReal) := by
  let c : ℤ → ℝ := fun n => x + a (n + k)
  have hc : StrictMono c := by
    intro i j hij
    have h := ha (show i + k < j + k by omega)
    dsimp only [c]
    linarith
  have hc0 : c 0 ≤ 0 := by
    dsimp only [c]
    simp only [zero_add]
    linarith
  have hc1 : 0 < c 1 := by
    dsimp only [c]
    have h1 : (1 : ℤ) + k = k + 1 := by omega
    rw [h1]
    linarith
  have hmap : (Measure.sum fun j : ℤ => Measure.dirac (a j)).map (fun s : ℝ => x + s) =
      Measure.sum fun n : ℤ => Measure.dirac (c n) := by
    have hmeas : Measurable (fun s : ℝ => x + s) := measurable_const.add measurable_id
    rw [Measure.map_sum hmeas.aemeasurable]
    calc
      (Measure.sum fun j ↦ Measure.map (fun s : ℝ => x + s) (Measure.dirac (a j))) =
          Measure.sum fun j ↦ Measure.dirac (x + a j) := by
        apply congrArg Measure.sum
        funext j
        rw [Measure.map_dirac]
      _ = Measure.sum fun n ↦ Measure.dirac (c n) := by
        rw [← Measure.sum_comp_equiv (Equiv.addRight k) (fun j : ℤ ↦ Measure.dirac (x + a j))]
        apply congrArg Measure.sum
        funext n
        congr 1
  rw [hmap, orderedPoint_sum_dirac hc hc0 hc1 0]
  congr 1
  dsimp only [c]
  simp only [zero_add]

/-- For a simple point measure with infinite mass on both half-lines and an atom of mass `1` at
`0`, the condition `t_0(θ_x μ) = x` is equivalent to `x ≤ 0` and `-x < t_1(μ)`. -/
private lemma orderedPoint_vaddPair_eq_iff_of_simple {T : Type*} [MeasurableSpace T]
    [AddAction ℝ T] {μ : Measure ℝ} {t : T}
    (hbf : μ.IsBoundedlyFinite) (hsimple : μ.IsSimplePointMeasure)
    (hpos : μ (Set.Ioi 0) = ∞) (hneg : μ (Set.Iic 0) = ∞)
    (h0 : μ {0} = 1) {x : ℝ} :
    orderedPoint (Measure.vaddPair x (μ, t)).1 0 = (x : EReal) ↔
      x ≤ 0 ∧ ((-x : ℝ) : EReal) < orderedPoint μ 1 := by
  obtain ⟨a, ha, ha0, ha1, htop, hbot, hμ⟩ :=
    exists_strictMono_sum_dirac_of_isSimplePointMeasure hbf hsimple hpos hneg
  have ha0eq : a 0 = 0 := by
    apply eq_zero_of_sum_dirac_singleton_zero_eq_one ha ha0 ha1
    rwa [← hμ]
  have hord1 : orderedPoint μ 1 = (a 1 : EReal) := by
    rw [hμ]
    exact orderedPoint_sum_dirac ha ha0 ha1 1
  have hshift : (Measure.vaddPair x (μ, t)).1 = μ.map (fun s : ℝ => x + s) := by
    rw [Measure.vaddPair]
    simp [vadd_eq_add]
  rw [hshift]
  obtain ⟨k, hk0, hk1⟩ := exists_int_floor_lt ha htop hbot (-x)
  have hval : orderedPoint (μ.map (fun s : ℝ => x + s)) 0 = ((x + a k : ℝ) : EReal) := by
    rw [hμ]
    exact orderedPoint_map_add_sum_dirac_of_floor ha hk0 hk1
  rw [hval]
  constructor
  · intro h
    have hxak : x + a k = x := EReal.coe_eq_coe_iff.mp h
    have hak : a k = 0 := by linarith
    have hk_eq : k = 0 := by
      have h0' : a k = a 0 := by rw [ha0eq]; exact hak
      exact ha.injective h0'
    subst hk_eq
    rw [ha0eq] at hk0
    simp only [zero_add] at hk1
    refine ⟨by linarith, ?_⟩
    rw [hord1]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · rintro ⟨hxle, hlt⟩
    rw [hord1] at hlt
    have hlt' : -x < a 1 := EReal.coe_lt_coe_iff.mp hlt
    have hnonneg : 0 ≤ -x := by linarith
    have hk_eq : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hltk | hgtk
      · have hle : a (k + 1) ≤ a 0 := ha.monotone (by omega)
        rw [ha0eq] at hle
        linarith
      · have hle : a 1 ≤ a k := ha.monotone (by omega)
        linarith
    subst hk_eq
    rw [ha0eq]
    simp only [add_zero]

/-- Almost surely, the first coordinate of a sample of `palmMeasureOn` on `ℝ` is boundedly finite,
simple, has infinite mass on both half-lines, and has an atom of mass `1` at `0`. -/
private lemma ae_properties_palmMeasureOn_real
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]
    {ξ : Ω → Measure ℝ} {η : Ω → T}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hη : Measurable η)
    (hpos : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Ioi 0) = ∞)
    (hneg : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Iic 0) = ∞)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(palmMeasureOn B ξ η P),
      z.1.IsBoundedlyFinite ∧ z.1.IsSimplePointMeasure ∧ z.1 (Set.Ioi 0) = ∞ ∧
        z.1 (Set.Iic 0) = ∞ ∧ z.1 {0} = 1 := by
  rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ.toIsRandomMeasure B]
  let Good : Set (Measure ℝ × T) :=
    {z | z.1.IsBoundedlyFinite ∧ z.1.IsSimplePointMeasure ∧ z.1 (Set.Ioi 0) = ∞ ∧
      z.1 (Set.Iic 0) = ∞ ∧ z.1 {0} = 1}
  have hGood_meas : MeasurableSet Good := by
    have hbf : MeasurableSet {z : Measure ℝ × T | z.1.IsBoundedlyFinite} :=
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := ℝ)).preimage measurable_fst
    have hsimp : MeasurableSet {z : Measure ℝ × T | z.1.IsSimplePointMeasure} :=
      (Kallenberg.Internal.PointProcesses.measurableSet_isSimplePointMeasure (S := ℝ)).preimage measurable_fst
    have hIoi_meas : Measurable (fun z : Measure ℝ × T => z.1 (Set.Ioi 0)) :=
      (Measure.measurable_coe measurableSet_Ioi).comp measurable_fst
    have hIoi : MeasurableSet {z : Measure ℝ × T | z.1 (Set.Ioi 0) = (∞ : ℝ≥0∞)} :=
      (measurableSet_singleton (∞ : ℝ≥0∞)).preimage hIoi_meas
    have hIic_meas : Measurable (fun z : Measure ℝ × T => z.1 (Set.Iic 0)) :=
      (Measure.measurable_coe measurableSet_Iic).comp measurable_fst
    have hIic : MeasurableSet {z : Measure ℝ × T | z.1 (Set.Iic 0) = (∞ : ℝ≥0∞)} :=
      (measurableSet_singleton (∞ : ℝ≥0∞)).preimage hIic_meas
    have hzero_meas : Measurable (fun z : Measure ℝ × T => z.1 ({0} : Set ℝ)) :=
      (Measure.measurable_coe (measurableSet_singleton (0 : ℝ))).comp measurable_fst
    have hzero : MeasurableSet {z : Measure ℝ × T | z.1 ({0} : Set ℝ) = (1 : ℝ≥0∞)} :=
      (measurableSet_singleton (1 : ℝ≥0∞)).preimage hzero_meas
    exact hbf.inter (hsimp.inter (hIoi.inter (hIic.inter hzero)))
  have hmeas_bind := aemeasurable_palmMeasureOnMap (T := T) hξ.toIsRandomMeasure hη hB
  rw [ae_iff]
  change (P.bind fun ω => palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω)) Goodᶜ = 0
  rw [Measure.bind_apply hGood_meas.compl hmeas_bind]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hξ.toIsRandomMeasure.ae_isBoundedlyFinite, hsimple, hpos, hneg] with
    ω hbfω hsimpω hposω hnegω
  let μ0 : BoundedlyFiniteMeasure ℝ := (ξ ω).boundedlyFiniteVersion
  have hμ0 : (μ0 : Measure ℝ) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbfω
  let t : T := η ω
  have hfy : Measurable (fun y : ℝ => Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite μ0.2
  change (((μ0 : Measure ℝ).restrict B).map
    (fun y : ℝ => Measure.vaddPair (-y) ((μ0 : Measure ℝ), t))) Goodᶜ = 0
  by_cases hzero : ξ ω = 0
  · have hμ0_zero : (μ0 : Measure ℝ) = 0 := hμ0.trans hzero
    simp [hμ0_zero]
  · have hbf0 : (μ0 : Measure ℝ).IsBoundedlyFinite := μ0.2
    have hsimp0 : (μ0 : Measure ℝ).IsSimplePointMeasure := by
      rw [hμ0]
      exact hsimpω
    have hpos0 : (μ0 : Measure ℝ) (Set.Ioi 0) = ∞ := by
      rw [hμ0]
      exact hposω hzero
    have hneg0 : (μ0 : Measure ℝ) (Set.Iic 0) = ∞ := by
      rw [hμ0]
      exact hnegω hzero
    have hv1 : ∀ y : ℝ, (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1 =
        (μ0 : Measure ℝ).map (fun s : ℝ => -y + s) := by
      intro y
      rw [Measure.vaddPair]
      simp [vadd_eq_add]
    have hbf_y : ∀ y : ℝ, (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1.IsBoundedlyFinite := by
      intro y
      rw [hv1 y]
      exact isBoundedlyFinite_map_add_left hbf0 (-y)
    have hsimp_y : ∀ y : ℝ,
        (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1.IsSimplePointMeasure := by
      intro y
      rw [hv1 y]
      exact isSimplePointMeasure_map_add_left hsimp0 (-y)
    have hioi_y : ∀ y : ℝ,
        (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1 (Set.Ioi 0) = ∞ := by
      intro y
      rw [hv1 y]
      exact measure_Ioi_map_add_eq_top hbf0 (-y) hpos0
    have hiic_y : ∀ y : ℝ,
        (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1 (Set.Iic 0) = ∞ := by
      intro y
      rw [hv1 y]
      exact measure_Iic_map_add_eq_top hbf0 (-y) hneg0
    let A : Set ℝ := {y | (μ0 : Measure ℝ) {y} ≠ 1}
    have hA0 : (μ0 : Measure ℝ) A = 0 := measure_singleton_ne_one_eq_zero hbf0 hsimp0
    have hpre_eq : (fun y : ℝ => Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)) ⁻¹' Goodᶜ = A := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Good, A, Set.mem_ofPred_eq]
      constructor
      · intro hnot hy
        apply hnot
        refine ⟨hbf_y y, hsimp_y y, hioi_y y, hiic_y y, ?_⟩
        rw [hv1 y, map_add_apply_singleton_zero]
        simpa using hy
      · intro hy hgood
        have hmass : (Measure.vaddPair (-y) ((μ0 : Measure ℝ), t)).1 ({0} : Set ℝ) = 1 :=
          hgood.2.2.2.2
        rw [hv1 y, map_add_apply_singleton_zero] at hmass
        exact hy (by simpa using hmass)
    rw [Measure.map_apply hfy hGood_meas.compl, hpre_eq]
    have hle : ((μ0 : Measure ℝ).restrict B) A ≤ (μ0 : Measure ℝ) A :=
      Measure.restrict_apply_le B A
    rw [hA0] at hle
    exact le_antisymm hle zero_le

/-! ### The inversion formula on `ℝ` -/

/-- Step for Theorems 31.3 (iii) and 31.4 of [kallenberg2021], for an s-finite `P`: for a stationary
pair on `ℝ` whose first coordinate is a simple point process with infinite mass on both half-lines
almost surely on `{ξ ≠ 0}`, `E{f(ζ); ξ ≠ 0} = E^ξ ∫_0^{t_1(ξ)} f(θ_{-r} ζ) dr`. -/
theorem setLIntegral_ne_zero_eq_lintegral_orderedPoint_of_ae_eq_top
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]
    {ξ : Ω → Measure ℝ} {η : Ω → T} (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η)
    (hst : IsVAddStationaryPair ℝ ξ η P)
    (hpos : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Ioi 0) = ∞)
    (hneg : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Iic 0) = ∞)
    {f : Measure ℝ × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1},
        f (Measure.vaddPair (-r) z) ∂volume ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) := by
  let S : Set ((Measure ℝ × T) × ℝ) :=
    {q | orderedPoint (q.1 : Measure ℝ × T).1 0 = (q.2 : EReal)}
  have hS_meas : MeasurableSet S := by
    have h1 : Measurable fun q : (Measure ℝ × T) × ℝ =>
        orderedPoint (q.1 : Measure ℝ × T).1 0 :=
      (measurable_orderedPoint 0).comp measurable_fst.fst
    have h2 : Measurable fun q : (Measure ℝ × T) × ℝ => ((q.2 : ℝ) : EReal) :=
      measurable_coe_real_ereal.comp measurable_snd
    exact measurableSet_eq_fun h1 h2
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q =>
    S.indicator (fun q : (Measure ℝ × T) × ℝ => f q.1) q
  have hh : Measurable h := (hf.comp measurable_fst).indicator hS_meas
  have hrefined := lintegral_palmMeasure_vaddPair_real hξ.toIsRandomMeasure hη hst hh
  have hinner : ∀ ω : Ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) =
      f (ξ ω, η ω) * (ξ ω) {x : ℝ | orderedPoint (ξ ω) 0 = (x : EReal)} := by
    intro ω
    have hx_meas : MeasurableSet {x : ℝ | orderedPoint (ξ ω) 0 = (x : EReal)} :=
      measurableSet_eq_fun measurable_const measurable_coe_real_ereal
    have hpt : ∀ x : ℝ, h ((ξ ω, η ω), x) =
        f (ξ ω, η ω) * ({x' : ℝ | orderedPoint (ξ ω) 0 = (x' : EReal)}).indicator 1 x := by
      intro x
      by_cases hx : orderedPoint (ξ ω) 0 = (x : EReal)
      · have hmem : ((ξ ω, η ω), x) ∈ S := hx
        have hxmem : x ∈ {x' : ℝ | orderedPoint (ξ ω) 0 = (x' : EReal)} := hx
        simp only [h, Set.indicator_of_mem hmem, Set.indicator_of_mem hxmem, Pi.one_apply,
          mul_one]
      · have hnot : ((ξ ω, η ω), x) ∉ S := fun h' => hx h'
        have hxmem : x ∉ {x' : ℝ | orderedPoint (ξ ω) 0 = (x' : EReal)} := fun h' => hx h'
        simp only [h, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxmem, mul_zero]
    calc
      ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω)
        = ∫⁻ x, f (ξ ω, η ω) *
            ({x' : ℝ | orderedPoint (ξ ω) 0 = (x' : EReal)}).indicator 1 x ∂(ξ ω) :=
          lintegral_congr hpt
      _ = f (ξ ω, η ω) *
            ∫⁻ x, ({x' : ℝ | orderedPoint (ξ ω) 0 = (x' : EReal)}).indicator 1 x ∂(ξ ω) :=
          lintegral_const_mul _ (measurable_const.indicator hx_meas)
      _ = f (ξ ω, η ω) * (ξ ω) {x : ℝ | orderedPoint (ξ ω) 0 = (x : EReal)} := by
          rw [lintegral_indicator_one hx_meas]
  have hset_ne : MeasurableSet {ω : Ω | ξ ω ≠ 0} :=
    measurableSet_measure_ne_zero.preimage hξ.measurable
  have hR : ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P =
      ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P := by
    have hpt : ∀ᵐ ω ∂P, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) =
        ({ω : Ω | ξ ω ≠ 0}.indicator (fun ω => f (ξ ω, η ω)) ω) := by
      filter_upwards [hξ.toIsRandomMeasure.ae_isBoundedlyFinite, hsimple, hpos, hneg] with
        ω hbf hsimp hposp hnegp
      rw [hinner ω]
      by_cases hzero : ξ ω = 0
      · simp [hzero]
      · have hpos' : ξ ω (Set.Ioi 0) = ∞ := hposp hzero
        have hneg' : ξ ω (Set.Iic 0) = ∞ := hnegp hzero
        rw [mass_set_orderedPoint_zero_eq_one hbf hsimp hpos' hneg']
        simp [hzero]
    calc
      ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P
        = ∫⁻ ω, ({ω : Ω | ξ ω ≠ 0}.indicator (fun ω => f (ξ ω, η ω)) ω) ∂P :=
          lintegral_congr_ae hpt
      _ = ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P := by
          rw [lintegral_indicator hset_ne]
  have hL : ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume
        ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) =
      ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1},
        f (Measure.vaddPair (-r) z) ∂volume ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) := by
    apply lintegral_congr_ae
    filter_upwards [ae_properties_palmMeasureOn_real hξ hsimple hη hpos hneg
      (B := Set.Ico 0 1) measurableSet_Ico] with z hz
    obtain ⟨hbf, hsimp, hposp, hnegp, h0⟩ := hz
    let S1 : Set ℝ := {x : ℝ | x ≤ 0 ∧ ((-x : ℝ) : EReal) < orderedPoint z.1 1}
    let S2 : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : EReal) < orderedPoint z.1 1}
    let S3 : Set ℝ := {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}
    have hS1_meas : MeasurableSet S1 := by
      exact measurableSet_Iic.inter (measurableSet_Iio.preimage
        (measurable_coe_real_ereal.comp measurable_neg))
    have hS2_meas : MeasurableSet S2 := by
      exact measurableSet_Ici.inter (measurableSet_Iio.preimage measurable_coe_real_ereal)
    have hS3_meas : MeasurableSet S3 := by
      exact measurableSet_Ioi.inter (measurableSet_Iio.preimage measurable_coe_real_ereal)
    have hstep1 : ∀ x : ℝ, h (Measure.vaddPair x z, x) =
        S1.indicator (fun x => f (Measure.vaddPair x z)) x := by
      intro x
      have hiff : ((Measure.vaddPair x z, x) ∈ S) ↔ x ∈ S1 := by
        simp only [S, S1, Set.mem_ofPred_eq]
        exact orderedPoint_vaddPair_eq_iff_of_simple hbf hsimp hposp hnegp h0
      by_cases hx : x ∈ S1
      · have hxS : (Measure.vaddPair x z, x) ∈ S := hiff.mpr hx
        simp only [h, Set.indicator_of_mem hxS, Set.indicator_of_mem hx]
      · have hxS : (Measure.vaddPair x z, x) ∉ S := fun h' => hx (hiff.mp h')
        simp only [h, Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx]
    have hinnerL : ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume =
        ∫⁻ x in S1, f (Measure.vaddPair x z) ∂volume := by
      rw [lintegral_congr hstep1, lintegral_indicator hS1_meas]
    have hinnerL2 : ∫⁻ x in S1, f (Measure.vaddPair x z) ∂volume =
        ∫⁻ r in S2, f (Measure.vaddPair (-r) z) ∂volume := by
      rw [← lintegral_indicator hS1_meas, ← lintegral_indicator hS2_meas]
      rw [← lintegral_neg_eq_self
        (f := fun r : ℝ => S2.indicator (fun r => f (Measure.vaddPair (-r) z)) r)]
      apply lintegral_congr
      intro x
      have hx : (-x ∈ S2) ↔ (x ∈ S1) := by
        simp only [S2, S1, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h, ht⟩
          exact ⟨by linarith, ht⟩
        · rintro ⟨h, ht⟩
          exact ⟨by linarith, ht⟩
      by_cases hxS : x ∈ S1
      · have hx2 : -x ∈ S2 := hx.mpr hxS
        simp only [Set.indicator_of_mem hxS, Set.indicator_of_mem hx2, neg_neg]
      · have hx2 : -x ∉ S2 := fun h' => hxS (hx.mp h')
        simp only [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx2]
    have hinnerL3 : ∫⁻ r in S2, f (Measure.vaddPair (-r) z) ∂volume =
        ∫⁻ r in S3, f (Measure.vaddPair (-r) z) ∂volume := by
      rw [← lintegral_indicator hS2_meas, ← lintegral_indicator hS3_meas]
      apply lintegral_congr_ae
      have hae_ne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hae_ne] with r hr
      have hmem : r ∈ S2 ↔ r ∈ S3 := by
        simp only [S2, S3, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hr0, ht⟩
          exact ⟨lt_of_le_of_ne hr0 (Ne.symm hr), ht⟩
        · rintro ⟨hr0, ht⟩
          exact ⟨le_of_lt hr0, ht⟩
      by_cases h3 : r ∈ S3
      · have h2 : r ∈ S2 := hmem.mpr h3
        simp only [Set.indicator_of_mem h3, Set.indicator_of_mem h2]
      · have h2 : r ∉ S2 := fun h' => h3 (hmem.mp h')
        simp only [Set.indicator_of_notMem h3, Set.indicator_of_notMem h2]
    calc
      ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume
        = ∫⁻ x in S1, f (Measure.vaddPair x z) ∂volume := hinnerL
      _ = ∫⁻ r in S2, f (Measure.vaddPair (-r) z) ∂volume := hinnerL2
      _ = ∫⁻ r in S3, f (Measure.vaddPair (-r) z) ∂volume := hinnerL3
  rw [← hR, ← hrefined, hL]

/-- [kallenberg2021], Theorem 31.3 (iii): for a simple point process on `ℝ`,
`E{f(ζ); ξ ≠ 0} = E^ξ ∫_0^{t_1(ξ)} f(θ_{-r} ζ) dr`. Here `P` must be finite: for a σ-finite
`P` a stationary process can have a last point. -/
theorem setLIntegral_ne_zero_eq_lintegral_orderedPoint
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T]
    [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]
    [IsFiniteMeasure P] {ξ : Ω → Measure ℝ} {η : Ω → T} (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η)
    (hst : IsVAddStationaryPair ℝ ξ η P) {f : Measure ℝ × T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}, f (Measure.vaddPair (-r) z) ∂volume
        ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) := by
  have hstξ : IsTranslationStationary ξ P :=
    isTranslationStationary_of_isVAddStationaryPair hst
  have hzero := ae_ne_zero_iff_apply_half_line_eq_top_real (P := P) hstξ
  have hbf_ae : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := hξ.toIsRandomMeasure.ae_isBoundedlyFinite
  have hpos : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Ioi 0) = ∞ := by
    filter_upwards [hzero, hbf_ae] with ω hω hbf
    exact fun h0 ↦ measure_Ioi_eq_top_of_measure_Ici_eq_top hbf (hω.1.mp h0) 0
  have hneg : ∀ᵐ ω ∂P, ξ ω ≠ 0 → ξ ω (Set.Iic 0) = ∞ := by
    filter_upwards [hzero] with ω hω h0
    exact (hω.2).mp h0
  exact setLIntegral_ne_zero_eq_lintegral_orderedPoint_of_ae_eq_top hξ hsimple hη hst hpos hneg hf

end Kallenberg.Internal.PalmMeasures
