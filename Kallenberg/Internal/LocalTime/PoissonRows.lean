/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.MarkedArrivals
import all Kallenberg.Internal.LocalTime.MarkedArrivals
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PalmMeasures.CampbellMeasures
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.WellFounded

/-! # Auxiliary results: Read a finite-rate row in level order

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

private def GoodRow {E : Type v} (w : ℕ → ℝ × E) : Prop :=
  0 < arrival w 0 ∧ StrictMono (arrival w) ∧ Tendsto (arrival w) atTop atTop

private noncomputable def pointPair {E : Type v} (w : ℕ → ℝ × E) (n : ℕ) : ℝ≥0 × E :=
  (arrival w n, (w n).2)

private lemma goodRow_spacing_pos {E : Type v} {w : ℕ → ℝ × E} (hw : GoodRow w) (n : ℕ) :
    0 < (w n).1 := by
  cases n with
  | zero =>
      have h0 : 0 < ((w 0).1).toNNReal := by
        simpa [arrival] using hw.1
      exact Real.toNNReal_pos.mp h0
  | succ n =>
      let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (w i).1
      have hlt : Real.toNNReal (S n) < Real.toNNReal (S (n + 1)) := by
        simpa [S, arrival] using hw.2.1 (Nat.lt_succ_self n)
      have hSlt : S n < S (n + 1) := Real.lt_of_toNNReal_lt hlt
      have hSsucc : S (n + 1) = S n + (w (n + 1)).1 := by
        dsimp [S]
        rw [Finset.sum_range_succ]
      rw [hSsucc] at hSlt
      linarith

private lemma goodRow_sum_nonneg {E : Type v} {w : ℕ → ℝ × E} (hw : GoodRow w) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), (w i).1 :=
  Finset.sum_nonneg fun i _ => (goodRow_spacing_pos hw i).le

private lemma measurableSet_goodRow {E : Type v} [MeasurableSpace E] :
    MeasurableSet {w : ℕ → ℝ × E | GoodRow w} := by
  have h0 : MeasurableSet {w : ℕ → ℝ × E | 0 < arrival w 0} :=
    measurableSet_lt measurable_const (measurable_arrival 0)
  have hst : MeasurableSet {w : ℕ → ℝ × E | StrictMono (arrival w) ∧ Tendsto (arrival w) atTop atTop} :=
    measurableSet_strictMono_tendsto_atTop.preimage measurable_arrivalSeq
  have hEq : {w : ℕ → ℝ × E | GoodRow w} =
      {w | 0 < arrival w 0} ∩ {w | StrictMono (arrival w) ∧ Tendsto (arrival w) atTop atTop} := rfl
  rw [hEq]
  exact h0.inter hst

private lemma isBoundedlyFinite_points {E : Type v} [MeasurableSpace E] [Bornology E]
    [LocalizedSpace E] {w : ℕ → ℝ × E} (htend : Tendsto (arrival w) atTop atTop) :
    (points w).IsBoundedlyFinite := by
  classical
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hBmeas hBbdd
  have hfst_bdd : Bornology.IsBounded (Prod.fst '' B) := hBbdd.image_fst
  rw [Metric.isBounded_iff_subset_ball (0 : ℝ≥0)] at hfst_bdd
  obtain ⟨r, hr⟩ := hfst_bdd
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hproj : ∀ p ∈ B, p.1 ≤ (N : ℝ≥0) := by
    intro p hp
    have hmem : p.1 ∈ Metric.ball (0 : ℝ≥0) r := hr ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg p.1.coe_nonneg] at hmem
    exact NNReal.coe_le_coe.mp (hmem.le.trans hN)
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp htend) ((N : ℝ≥0) + 1)
  have hzero : ∀ n, M ≤ n → Measure.dirac (arrival w n, (w n).2) B = 0 := by
    intro n hn
    rw [Measure.dirac_apply' _ hBmeas]
    have hnot : (arrival w n, (w n).2) ∉ B := by
      intro hmem
      have hle : arrival w n ≤ (N : ℝ≥0) := hproj _ hmem
      have hgt : (N : ℝ≥0) < arrival w n := by
        have := hM n hn
        exact lt_of_lt_of_le (lt_add_one (N : ℝ≥0)) this
      exact not_lt_of_ge hle hgt
    simp [hnot]
  rw [points, Measure.sum_apply _ hBmeas]
  have htsum : (∑' n : ℕ, Measure.dirac (arrival w n, (w n).2) B) =
      ∑ n ∈ Finset.range M, Measure.dirac (arrival w n, (w n).2) B := by
    rw [tsum_eq_sum (s := Finset.range M)]
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    exact hzero n hn
  rw [htsum]
  have hle : (∑ n ∈ Finset.range M, Measure.dirac (arrival w n, (w n).2) B) ≤
      ∑ _n ∈ Finset.range M, (1 : ℝ≥0∞) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Measure.dirac_apply' _ hBmeas]
    by_cases h : (arrival w n, (w n).2) ∈ B <;> simp [h]
  refine lt_of_le_of_lt hle ?_
  simp

private lemma points_singleton_goodRow {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]
    {w : ℕ → ℝ × E} (hw : GoodRow w) (p : ℝ≥0 × E) :
    points w {p} = if p ∈ Set.range (pointPair w) then 1 else 0 := by
  classical
  have hpair_inj : Function.Injective (pointPair w) := by
    intro m n h
    exact hw.2.1.injective (congrArg Prod.fst h)
  have hsum_fun : (fun n => Measure.dirac (pointPair w n) {p}) =
      fun n => if pointPair w n = p then (1 : ℝ≥0∞) else 0 := by
    funext n
    rw [Measure.dirac_apply]
    by_cases h : pointPair w n = p <;> simp [h]
  have hpmeas : MeasurableSet ({p} : Set (ℝ≥0 × E)) := measurableSet_singleton p
  rw [points, Measure.sum_apply _ hpmeas]
  change (∑' n, Measure.dirac (pointPair w n) {p}) = _
  rw [hsum_fun]
  by_cases hp : ∃ n, pointPair w n = p
  · obtain ⟨n₀, hn₀⟩ := hp
    have hp_mem : p ∈ Set.range (pointPair w) := by
      rw [Set.mem_range]
      exact ⟨n₀, hn₀⟩
    rw [ite_eq_left hp_mem, tsum_eq_single n₀]
    · simp [hn₀]
    · intro m hm
      have hne : pointPair w m ≠ p := by
        intro h
        apply hm
        apply hpair_inj
        rw [h, hn₀]
      simp [hne]
  · have hp_not : p ∉ Set.range (pointPair w) := by
      intro hmem
      rw [Set.mem_range] at hmem
      exact hp hmem
    rw [ite_eq_right hp_not]
    have hzero : ∀ n, (if pointPair w n = p then (1 : ℝ≥0∞) else 0) = 0 := by
      intro n
      rw [ite_eq_right]
      intro h
      exact hp ⟨n, h⟩
    simp [hzero]

private lemma points_injectiveOn_goodRow {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]
    {w₁ w₂ : ℕ → ℝ × E} (h₁ : GoodRow w₁) (h₂ : GoodRow w₂)
    (hpts : points w₁ = points w₂) : w₁ = w₂ := by
  classical
  have hrange_pair : Set.range (pointPair w₁) = Set.range (pointPair w₂) := by
    ext p
    have hp := congrArg (fun μ : Measure (ℝ≥0 × E) => μ {p}) hpts
    rw [points_singleton_goodRow h₁ p, points_singleton_goodRow h₂ p] at hp
    by_cases h1 : p ∈ Set.range (pointPair w₁)
    · have h2 : p ∈ Set.range (pointPair w₂) := by
        by_contra h2
        rw [ite_eq_left h1, ite_eq_right h2] at hp
        exact one_ne_zero hp
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have h2 : p ∉ Set.range (pointPair w₂) := by
        intro h2
        rw [ite_eq_right h1, ite_eq_left h2] at hp
        exact zero_ne_one hp
      exact ⟨fun h1' => absurd h1' h1, fun h2' => absurd h2' h2⟩
  have hrange_arr : Set.range (arrival w₁) = Set.range (arrival w₂) := by
    have himg : Prod.fst '' Set.range (pointPair w₁) = Prod.fst '' Set.range (pointPair w₂) :=
      congrArg (Prod.fst '' ·) hrange_pair
    rw [← Set.range_comp, ← Set.range_comp] at himg
    simpa [pointPair, Function.comp_def] using himg
  have harr_eq : arrival w₁ = arrival w₂ :=
    (h₁.2.1.range_inj_of_wellFoundedLT h₂.2.1).1 hrange_arr
  have hmark : ∀ n, (w₁ n).2 = (w₂ n).2 := by
    intro n
    have hmem : pointPair w₁ n ∈ Set.range (pointPair w₂) := by
      rw [← hrange_pair]
      exact Set.mem_range_self n
    obtain ⟨m, hm⟩ := Set.mem_range.mp hmem
    have harr_m : arrival w₂ m = arrival w₂ n := by
      have hfst := congrArg Prod.fst hm
      dsimp [pointPair] at hfst
      rw [harr_eq] at hfst
      exact hfst
    have hmn : m = n := h₂.2.1.injective harr_m
    have hsnd := congrArg Prod.snd hm
    rw [hmn] at hsnd
    exact hsnd.symm
  have hS : ∀ n, (∑ i ∈ Finset.range (n + 1), (w₁ i).1) =
      ∑ i ∈ Finset.range (n + 1), (w₂ i).1 := by
    intro n
    have hnn : Real.toNNReal (∑ i ∈ Finset.range (n + 1), (w₁ i).1) =
        Real.toNNReal (∑ i ∈ Finset.range (n + 1), (w₂ i).1) := by
      simpa [arrival] using congrFun harr_eq n
    have h1nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), (w₁ i).1 := goodRow_sum_nonneg h₁ n
    have h2nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), (w₂ i).1 := goodRow_sum_nonneg h₂ n
    have hreal := congrArg (fun x : ℝ≥0 => (x : ℝ)) hnn
    simpa [Real.coe_toNNReal _ h1nn, Real.coe_toNNReal _ h2nn] using hreal
  funext n
  apply Prod.ext
  · cases n with
    | zero =>
        simpa using hS 0
    | succ n =>
        have hsucc := hS (n + 1)
        have hn := hS n
        rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)] at hsucc
        linarith
  · exact hmark n

/-- Used for [kallenberg2021], Theorem 29.11: the points in a set `B` of finite positive intensity
of a Poisson process, read in increasing order of time, form an i.i.d. sequence of spacings and
marks; almost surely the accumulated spacings are positive, strictly increasing and tend to
infinity, and the point measure they define is the restriction of the Poisson process to
`univ ×ˢ B`. -/
theorem exists_ordered_row {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P)
    {B : Set E} (hB : MeasurableSet B) (hp : ν B ≠ 0) (hf : ν B ≠ ∞) :
    ∃ W : ℕ → Ω → ℝ × E, (∀ i, Measurable (W i)) ∧ iIndepFun W P ∧
      (∀ i, HasLaw (W i) ((expMeasure (ν B).toReal).prod (cond ν B)) P) ∧
      ∀ᵐ ω ∂P, 0 < arrival (fun i ↦ W i ω) 0 ∧
        StrictMono (arrival (fun i ↦ W i ω)) ∧
        Tendsto (arrival (fun i ↦ W i ω)) atTop atTop ∧
        (ξ ω).restrict (Set.univ ×ˢ B) = points (fun i ↦ W i ω) := by
  classical
  let bornE : Bornology E :=
    Bornology.ofBounded Set.univ trivial (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ => trivial)
  let locE : LocalizedSpace E := by
    refine ⟨fun _ => Set.univ, monotone_const, fun _ => MeasurableSet.univ, fun _ => ?_,
      fun {_} _ => ⟨0, Set.subset_univ _⟩⟩
    exact (Bornology.isBounded_ofBounded_iff Set.univ).2 trivial
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let r : ℝ≥0 := (ν B).toNNReal
  let μ : Measure E := cond ν B
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact cond_isProbabilityMeasure_of_finite hp hf
  have hr : 0 < r := by
    dsimp [r]
    exact ENNReal.toNNReal_pos hp hf
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hνB_eq : ν.restrict B = r • μ := by
    dsimp [r, μ]
    rw [ENNReal.smul_def]
    rw [ProbabilityTheory.cond]
    rw [smul_smul]
    have hcoe : ((ν B).toNNReal : ℝ≥0∞) = ν B := ENNReal.coe_toNNReal hf
    have hcancel : ((ν B).toNNReal : ℝ≥0∞) * (ν B)⁻¹ = 1 := by
      rw [hcoe]
      exact ENNReal.mul_inv_cancel hp hf
    rw [hcancel, one_smul]
  have hIntensity : (lebesgueNNReal.prod ν).restrict (Set.univ ×ˢ B) =
      (r • lebesgueNNReal).prod μ := by
    rw [← Measure.prod_restrict Set.univ B, Measure.restrict_univ, hνB_eq]
    rw [Measure.prod_smul_right, Measure.prod_smul_left]
  let G : Set (ℕ → ℝ × E) := {w | GoodRow w}
  have hGmeas : MeasurableSet G := measurableSet_goodRow
  let Ω' := ℕ → ℝ × E
  let ν₀ : Measure (ℝ × E) := (expMeasure (r : ℝ)).prod μ
  let P' : Measure Ω' := Measure.infinitePi fun _ : ℕ => ν₀
  have hExpProb : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hr_real
  have hν₀Prob : IsProbabilityMeasure ν₀ := by
    dsimp [ν₀]
    infer_instance
  have hP'prob : IsProbabilityMeasure P' := by
    dsimp [P']
    infer_instance
  have hExpIic0 : expMeasure (r : ℝ) (Set.Iic 0) = 0 := by
    have hcdf : cdf (expMeasure (r : ℝ)) 0 = 0 := by
      rw [cdf_expMeasure_eq hr_real]
      simp
    rw [← ofReal_cdf (expMeasure (r : ℝ)) 0, hcdf]
    simp
  have hExp_pos : ∀ᵐ y ∂(expMeasure (r : ℝ)), 0 < y := by
    rw [ae_iff]
    have hcomp : {y : ℝ | ¬ 0 < y} = Set.Iic 0 := by
      ext y
      simp [not_lt]
    rw [hcomp, hExpIic0]
  let V : ℕ → Ω' → ℝ × E := fun i ω' => ω' i
  have hVmeas : ∀ i, Measurable (V i) := fun i => measurable_pi_apply i
  have hVlaw_each : ∀ i, HasLaw (V i) ν₀ P' := by
    intro i
    refine ⟨(hVmeas i).aemeasurable, ?_⟩
    dsimp [P']
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν₀) i
  have hVind : iIndepFun V P' :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν₀) (X := fun _ (x : ℝ × E) => x)
      (fun _ => measurable_id)
  let ζ : Ω' → Measure (ℝ≥0 × E) := fun ω' => points (fun i => V i ω')
  obtain ⟨hPoisζ, hVarr_prop⟩ :=
    poisson_points (E := E) (μ := μ) (r := r) hr hVmeas hVind hVlaw_each
  have hV0_law : HasLaw (fun ω' : Ω' => (V 0 ω').1) (expMeasure (r : ℝ)) P' := by
    have hfstLaw : HasLaw Prod.fst (expMeasure (r : ℝ)) ν₀ := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      dsimp [ν₀]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hfstLaw.comp (hVlaw_each 0)
  have hV0_pos : ∀ᵐ ω' ∂P', 0 < (V 0 ω').1 :=
    (hV0_law.ae_iff (by simpa using measurableSet_setOfPred.1 measurableSet_Ioi)).2 hExp_pos
  have hGae : ∀ᵐ ω' ∂P', ω' ∈ G := by
    filter_upwards [hV0_pos, hVarr_prop] with ω' h0 harr
    refine ⟨?_, ?_, ?_⟩
    · have harr0 : arrival ω' 0 = ((V 0 ω').1).toNNReal := by
        simp [arrival, V]
      rw [harr0]
      exact Real.toNNReal_pos.mpr h0
    · simpa [V] using harr.1
    · simpa [V] using harr.2
  have hGfull : P' G = 1 := by
    have hcompl : P' Gᶜ = 0 := ae_iff.mp hGae
    have h := measure_add_measure_compl (μ := P') hGmeas
    rw [hcompl, measure_univ, add_zero] at h
    exact h
  have hGne : G.Nonempty := nonempty_of_measure_ne_zero (by rw [hGfull]; exact one_ne_zero)
  have : Nonempty G := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
  have : StandardBorelSpace G := hGmeas.standardBorel
  have : StandardBorelSpace (BoundedlyFiniteMeasure (ℝ≥0 × E)) :=
    Kallenberg.Internal.PalmMeasures.standardBorelSpace_boundedlyFiniteMeasure
  let pointsBF : G → BoundedlyFiniteMeasure (ℝ≥0 × E) :=
    fun w => ⟨points w.1, isBoundedlyFinite_points w.2.2.2⟩
  have hpointsBF_meas : Measurable pointsBF := by
    apply (BoundedlyFiniteMeasure.measurableEmbedding_val (S := ℝ≥0 × E)).measurable_comp_iff.1
    change Measurable fun w : G => points w.1
    exact measurable_points.comp measurable_subtype_coe
  have hpointsBF_inj : Function.Injective pointsBF := by
    intro w₁ w₂ h
    apply Subtype.ext
    exact points_injectiveOn_goodRow w₁.2 w₂.2 (congrArg Subtype.val h)
  have hPointsEmbedBF : MeasurableEmbedding pointsBF :=
    Measurable.measurableEmbedding hpointsBF_meas hpointsBF_inj
  let rowEmbed : G → Measure (ℝ≥0 × E) :=
    (fun μ : BoundedlyFiniteMeasure (ℝ≥0 × E) => (μ : Measure (ℝ≥0 × E))) ∘ pointsBF
  have hRowEmbed : MeasurableEmbedding rowEmbed :=
    (BoundedlyFiniteMeasure.measurableEmbedding_val (S := ℝ≥0 × E)).comp hPointsEmbedBF
  have hrow_apply : ∀ w : G, rowEmbed w = points w.1 := by
    intro w
    rfl
  let η : Ω → Measure (ℝ≥0 × E) := fun ω => (ξ ω).restrict (Set.univ ×ˢ B)
  have hξB : IsPoissonProcess η ((lebesgueNNReal.prod ν).restrict (Set.univ ×ˢ B)) P := by
    simpa [η] using Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hξ (MeasurableSet.univ.prod hB)
  have hξB' : IsPoissonProcess η ((r • lebesgueNNReal).prod μ) P := by
    rw [← hIntensity]
    exact hξB
  have hIdPois : IdentDistrib η ζ P P' :=
    Kallenberg.identDistrib_of_isPoissonProcess hξB' hPoisζ
  let seqW : Ω → ℕ → ℝ × E := fun ω => (hRowEmbed.invFun (η ω)).1
  let W : ℕ → Ω → ℝ × E := fun i ω => seqW ω i
  have hseqW_meas : Measurable seqW :=
    measurable_subtype_coe.comp (hRowEmbed.measurable_invFun.comp hξB.measurable)
  have hWmeas : ∀ i, Measurable (W i) := fun i =>
    (measurable_pi_apply i).comp hseqW_meas
  let seqW' : Ω' → ℕ → ℝ × E := fun ω' => (hRowEmbed.invFun (ζ ω')).1
  have hseqW'_ae : seqW' =ᵐ[P'] (fun ω' => fun i => V i ω') := by
    filter_upwards [hGae] with ω' hω'
    have hrow : rowEmbed (⟨ω', hω'⟩ : G) = ζ ω' := by
      rw [hrow_apply]
    have h1 : hRowEmbed.invFun (ζ ω') = ⟨ω', hω'⟩ := by
      have h2 := hRowEmbed.leftInverse_invFun (⟨ω', hω'⟩ : G)
      rwa [hrow] at h2
    funext i
    simp [seqW', V, h1]
  have hV_good : ∀ᵐ ω' ∂P', GoodRow (fun i => V i ω') := by
    filter_upwards [hGae] with ω' hω'
    change GoodRow ω' at hω'
    have hEqSeq : (fun i => V i ω') = ω' := by funext i; rfl
    rwa [hEqSeq]
  have hW'_good : ∀ᵐ ω' ∂P', GoodRow (seqW' ω') := by
    filter_upwards [hseqW'_ae, hV_good] with ω' heq hgood
    rwa [heq]
  have hIdInv : IdentDistrib (fun ω => hRowEmbed.invFun (η ω))
      (fun ω' => hRowEmbed.invFun (ζ ω')) P P' :=
    hIdPois.comp hRowEmbed.measurable_invFun
  have hIdSeq : IdentDistrib seqW seqW' P P' := by
    simpa [seqW, seqW', Function.comp_def] using hIdInv.comp measurable_subtype_coe
  have hW_good : ∀ᵐ ω ∂P, GoodRow (seqW ω) :=
    hIdSeq.symm.ae_mem_snd hGmeas hW'_good
  let seqV : Ω' → ℕ → ℝ × E := fun ω' i => V i ω'
  have hVlaw_seq : HasLaw seqV (Measure.infinitePi fun _ : ℕ => ν₀) P' :=
    hVind.hasLaw_infinitePi hVlaw_each
      (aemeasurable_pi_iff.2 fun n => (hVlaw_each n).aemeasurable)
  have hseqW'_law : HasLaw seqW' (Measure.infinitePi fun _ : ℕ => ν₀) P' :=
    hVlaw_seq.congr hseqW'_ae
  have hWlaw : HasLaw seqW (Measure.infinitePi fun _ : ℕ => ν₀) P :=
    ⟨hIdSeq.aemeasurable_fst, hIdSeq.map_eq.trans hseqW'_law.map_eq⟩
  have hW_each : ∀ i, HasLaw (fun ω => W i ω) ν₀ P := by
    intro i
    have heval : HasLaw (fun s : ℕ → ℝ × E => s i)
        ((Measure.infinitePi fun _ : ℕ => ν₀).map (fun s => s i))
        (Measure.infinitePi fun _ : ℕ => ν₀) :=
      hasLaw_map (measurable_pi_apply i).aemeasurable
    have h := heval.comp hWlaw
    rw [Measure.infinitePi_map_eval] at h
    simpa [W, seqW, Function.comp_def] using h
  have hW_each_target : ∀ i, HasLaw (W i) ((expMeasure (ν B).toReal).prod (cond ν B)) P := by
    intro i
    have hreal : (r : ℝ) = (ν B).toReal := by
      dsimp [r]
      exact ENNReal.coe_toNNReal_eq_toReal (ν B)
    simpa [ν₀, μ, hreal] using hW_each i
  have hWind : iIndepFun W P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWmeas]
    have hmap_eq : P.map (fun ω i => W i ω) = Measure.infinitePi (fun _ : ℕ => ν₀) := by
      simpa [W, seqW] using hWlaw.map_eq
    rw [hmap_eq]
    congr 1
    funext i
    exact (hW_each i).map_eq.symm
  have hζ_range : ∀ᵐ ω' ∂P', ζ ω' ∈ Set.range rowEmbed := by
    filter_upwards [hGae] with ω' hω'
    exact ⟨⟨ω', hω'⟩, by rw [hrow_apply]⟩
  have hη_range : ∀ᵐ ω ∂P, η ω ∈ Set.range rowEmbed :=
    hIdPois.symm.ae_mem_snd hRowEmbed.measurableSet_range hζ_range
  have hη_inv : ∀ᵐ ω ∂P, rowEmbed (hRowEmbed.invFun (η ω)) = η ω := by
    filter_upwards [hη_range] with ω hω
    obtain ⟨w, hw⟩ := Set.mem_range.mp hω
    rw [← hw, hRowEmbed.leftInverse_invFun w]
  have hpoints_W : ∀ᵐ ω ∂P, points (fun i => W i ω) = η ω := by
    filter_upwards [hη_inv] with ω hω
    have hrow : rowEmbed (hRowEmbed.invFun (η ω)) = points (fun i => W i ω) := by
      rw [hrow_apply]
    rw [← hrow]
    exact hω
  refine ⟨W, hWmeas, hWind, hW_each_target, ?_⟩
  have hW_good' : ∀ᵐ ω ∂P,
      0 < arrival (fun i => W i ω) 0 ∧
        StrictMono (arrival (fun i => W i ω)) ∧
        Tendsto (arrival (fun i => W i ω)) atTop atTop := by
    filter_upwards [hW_good] with ω hω
    simpa [GoodRow, W, seqW] using hω
  filter_upwards [hW_good', hpoints_W] with ω hgood hpts
  refine ⟨hgood.1, hgood.2.1, hgood.2.2, ?_⟩
  simpa [η] using hpts.symm

end Kallenberg.Internal.LocalTime
