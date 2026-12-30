/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! Summation and independence criteria for marked measures and zero-one series. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

/-! ### Poisson integral criterion -/

/-- `min x 1 ≤ 4 * oneSubExpNeg x` for every `x : ℝ≥0∞`. -/
lemma min_le_four_mul_oneSubExpNeg (x : ℝ≥0∞) : min x 1 ≤ 4 * ENNReal.oneSubExpNeg x :=
  (min_le_two_mul_oneSubExpNeg x).trans (by gcongr; norm_num)

/-! ### Measurement and decomposition helpers -/

/-- The marked-measure projection `marksOver B` is additive. -/
lemma marksOver_add {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ ν : Measure (S × T)) (B : Set S) :
    (μ + ν).marksOver B = μ.marksOver B + ν.marksOver B := by
  ext C hC
  simp [marksOver_apply_of_measurable _ hC]

/-- The marked-measure projection `marksOver B` commutes with countable sums. -/
lemma marksOver_sum {S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : ι → Measure (S × T)) {B : Set S} (hB : MeasurableSet B) :
    (Measure.sum μ).marksOver B = Measure.sum (fun i ↦ (μ i).marksOver B) := by
  ext C hC
  rw [marksOver_apply_of_measurable (Measure.sum μ) hC, Measure.sum_apply _ (hB.prod hC),
    Measure.sum_apply _ hC]
  exact tsum_congr fun i ↦ (marksOver_apply_of_measurable (μ i) hC).symm

/-- Restricting to `A ×ˢ univ` and projecting to `B` gives the same marked measure as projecting to
`B ∩ A`. -/
lemma marksOver_restrict_eq_inter {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure (S × T)) {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.restrict (A ×ˢ Set.univ)).marksOver B =
      (μ.restrict (A ×ˢ Set.univ)).marksOver (B ∩ A) := by
  rw [marksOver_restrict_prod_univ μ hA hB,
    marksOver_restrict_prod_univ μ hA (hB.inter hA)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff]
  tauto

/-- The `marksOver B` projection commutes with a measurable `bind`. -/
lemma bind_marksOver_measurable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {η : Ω → Measure (S × T)} (hη : Measurable η)
    {B : Set S} (hB : MeasurableSet B) :
    P.bind (fun ω ↦ (η ω).marksOver B) = (P.bind η).marksOver B := by
  ext C hC
  rw [Measure.bind_apply (m := P) (f := fun ω ↦ (η ω).marksOver B) (s := C) hC
      ((measurable_marksOver_of_measurableSet hB).comp hη).aemeasurable,
    marksOver_apply_of_measurable _ hC,
    Measure.bind_apply (m := P) (f := η) (s := B ×ˢ C) (hB.prod hC) hη.aemeasurable]
  apply lintegral_congr
  intro ω
  exact marksOver_apply_of_measurable (η ω) hC

/-! ### A zero-one measure is either zero or a Dirac measure -/

/-- For a point measure with mass at most `1` at `{s}`, the marked measure `marksOver {s}` is a
zero-one measure. -/
lemma isZeroOneMeasure_marksOver_singleton {S T : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T] {μ : Measure (S × T)}
    (hpt : μ.IsPointMeasure) {s : S} (hle : μ ({s} ×ˢ Set.univ) ≤ 1) :
    IsZeroOneMeasure (μ.marksOver {s}) := by
  constructor
  intro A hA
  let ν := μ.marksOver {s}
  have hdecomp : A = ⋃ n, A ∩ LocalizedSpace.seq T n := by
    rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  have hmonoSet : Monotone fun n => A ∩ LocalizedSpace.seq T n := fun m n hmn =>
    Set.inter_subset_inter_right A (LocalizedSpace.monotone_seq hmn)
  have hsup : ν A = ⨆ n, ν (A ∩ LocalizedSpace.seq T n) := by
    calc ν A = ν (⋃ n, A ∩ LocalizedSpace.seq T n) := congrArg ν hdecomp
      _ = ⨆ n, ν (A ∩ LocalizedSpace.seq T n) := hmonoSet.measure_iUnion
  have hterm : ∀ n, ν (A ∩ LocalizedSpace.seq T n) = 0 ∨
      ν (A ∩ LocalizedSpace.seq T n) = 1 := by
    intro n
    let E : Set (S × T) := {s} ×ˢ (A ∩ LocalizedSpace.seq T n)
    have hEmeas : MeasurableSet E :=
      (measurableSet_singleton s).prod (hA.inter (LocalizedSpace.measurableSet_seq n))
    have hEbdd : Bornology.IsBounded E :=
      (Bornology.isBounded_singleton (x := s)).prod
        ((LocalizedSpace.isBounded_seq (S := T) n).subset Set.inter_subset_right)
    obtain ⟨k, hk⟩ := hpt E hEmeas hEbdd
    have hνE : ν (A ∩ LocalizedSpace.seq T n) = μ E := by
      change (μ.marksOver {s}) (A ∩ LocalizedSpace.seq T n) =
        μ ({s} ×ˢ (A ∩ LocalizedSpace.seq T n))
      exact marksOver_apply_of_measurable μ (hA.inter (LocalizedSpace.measurableSet_seq n))
    rw [hνE, hk]
    have hkle : (k : ℝ≥0∞) ≤ 1 := by
      calc (k : ℝ≥0∞) = μ E := hk.symm
        _ ≤ μ ({s} ×ˢ Set.univ) := measure_mono (Set.prod_subset_prod_right (Set.subset_univ _))
        _ ≤ 1 := hle
    have hkNat : k ≤ 1 := by
      by_contra h
      have h2 : (2 : ℕ) ≤ k := by omega
      have h2e : (2 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast h2
      have : (2 : ℝ≥0∞) ≤ 1 := h2e.trans hkle
      norm_num at this
    interval_cases k <;> simp
  by_cases hsome : ∃ n, ν (A ∩ LocalizedSpace.seq T n) = 1
  · right
    rw [hsup]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      rcases hterm n with h0 | h1
      · simp [h0]
      · simp [h1]
    · exact le_iSup_of_le hsome.choose (le_of_eq hsome.choose_spec.symm)
  · left
    have hall : ∀ n, ν (A ∩ LocalizedSpace.seq T n) = 0 := by
      intro n
      rcases hterm n with h0 | h1
      · exact h0
      · exact absurd ⟨n, h1⟩ hsome
    rw [hsup]
    simp [hall]

private lemma zeroOne_lintegral_lt_top {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    {ν : Measure T} (h01 : IsZeroOneMeasure ν) {f : T → ℝ≥0∞}
    (hfin : ∀ x, f x ≠ ∞) : ∫⁻ x, f x ∂ν < ∞ := by
  have : IsZeroOneMeasure ν := h01
  rcases ν.zero_one Set.univ with h0 | h1
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    rw [hν0]
    simp
  · have : NeZero ν := ⟨fun h => by simp [h] at h1⟩
    obtain ⟨a, rfl⟩ := h01.exists_eq_dirac
    have hd : ∫⁻ x, f x ∂Measure.dirac a = f a := by simp
    rw [hd]
    exact lt_top_iff_ne_top.mpr (hfin a)

private lemma zeroOne_min_lintegral_eq {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    {ν : Measure T} (h01 : IsZeroOneMeasure ν) {f : T → ℝ≥0∞} :
    min (∫⁻ x, f x ∂ν) 1 = ∫⁻ x, min (f x) 1 ∂ν := by
  have : IsZeroOneMeasure ν := h01
  rcases ν.zero_one Set.univ with h0 | h1
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    rw [hν0]
    simp
  · have : NeZero ν := ⟨fun h => by simp [h] at h1⟩
    obtain ⟨a, rfl⟩ := h01.exists_eq_dirac
    have hd : ∫⁻ x, f x ∂Measure.dirac a = f a := by simp
    have hdm : ∫⁻ x, min (f x) 1 ∂Measure.dirac a = min (f a) 1 := by simp
    rw [hd, hdm]

/-! ### Independent nonnegative series -/

/-- For an independent sequence of a.s. finite nonnegative random variables, the series is a.s.
finite iff the sum of the integrals of `min (X n) 1` is finite. -/
lemma ae_tsum_lt_top_iff_tsum_lintegral_min_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    (hXm : ∀ n, Measurable (X n)) (hXind : iIndepFun X P)
    (hXfin : ∀ n, ∀ᵐ ω ∂P, X n ω < ∞) :
    (∀ᵐ ω ∂P, (∑' n, X n ω) < ∞) ↔
      ∑' n, ∫⁻ ω, min (X n ω) 1 ∂P < ∞ := by
  constructor
  · intro hsum
    have hYsum : ∀ᵐ ω ∂P, (∑' n, min (X n ω) 1) < ∞ := by
      filter_upwards [hsum] with ω hω
      exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => min_le_left _ _) hω
    let y : ℕ → Ω → ℝ := fun n ω => (min (X n ω) 1).toReal
    have hym : ∀ n, Measurable (y n) := fun n =>
      ENNReal.measurable_toReal.comp ((hXm n).min measurable_const)
    have hyind : iIndepFun y P :=
      hXind.comp (fun _ x => (min x 1).toReal)
        (fun _ => ENNReal.measurable_toReal.comp (measurable_id.min measurable_const))
    have hy01 : ∀ n ω, 0 ≤ y n ω ∧ y n ω ≤ 1 := by
      intro n ω
      have hYle : min (X n ω) 1 ≤ 1 := min_le_right _ _
      have hYfin : min (X n ω) 1 ≠ ∞ := ne_of_lt (lt_of_le_of_lt hYle ENNReal.one_lt_top)
      constructor
      · exact ENNReal.toReal_nonneg
      · rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top hYle
    have hyfin : ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (y n ω)) < ∞ := by
      filter_upwards [hYsum] with ω hω
      have heq : (fun n => ENNReal.ofReal (y n ω)) = fun n => min (X n ω) 1 := by
        funext n
        rw [show ENNReal.ofReal (y n ω) = ENNReal.ofReal ((min (X n ω) 1).toReal) from rfl]
        exact ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top))
      simpa [heq] using hω
    have hsumm : Summable fun n => ∫ ω, y n ω ∂P :=
      Kallenberg.Internal.LimitTheorems.ThreeSeries.summable_integral_of_ae_tsum_lt_top
        hym hyind (fun n ω => (hy01 n ω).1) (fun n ω => (hy01 n ω).2) hyfin
    have hlint_eq : ∀ n, ∫⁻ ω, min (X n ω) 1 ∂P =
        ENNReal.ofReal (∫ ω, y n ω ∂P) := by
      intro n
      let Y : Ω → ℝ≥0∞ := fun ω => min (X n ω) 1
      have hYm : Measurable Y := (hXm n).min measurable_const
      have hYbdd : ∀ ω, Y ω ≤ 1 := fun ω => min_le_right _ _
      have hintY : Integrable (y n) P := by
        refine Integrable.of_bound (hym n).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hy01 n ω).1]
        exact (hy01 n ω).2
      have hof := (ofReal_integral_eq_lintegral_ofReal hintY
        (ae_of_all _ fun ω => (hy01 n ω).1)).symm
      calc ∫⁻ ω, min (X n ω) 1 ∂P = ∫⁻ ω, ENNReal.ofReal (y n ω) ∂P := by
            congr with ω
            exact (ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (hYbdd ω) ENNReal.one_lt_top))).symm
        _ = ENNReal.ofReal (∫ ω, y n ω ∂P) := hof
    have hnonneg : ∀ n, 0 ≤ ∫ ω, y n ω ∂P := fun n =>
      integral_nonneg fun ω => (hy01 n ω).1
    rw [show (fun n => ∫⁻ ω, min (X n ω) 1 ∂P) = fun n =>
        ENNReal.ofReal (∫ ω, y n ω ∂P) from funext hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]
    exact ENNReal.ofReal_lt_top
  · intro hI
    have hYmeas : Measurable fun ω => ∑' n, min (X n ω) 1 :=
      Measurable.tsum fun n => (hXm n).min measurable_const
    have hYint : ∫⁻ ω, (∑' n, min (X n ω) 1) ∂P < ∞ := by
      rw [lintegral_tsum (fun n => ((hXm n).min measurable_const).aemeasurable)]
      exact hI
    have hYsum : ∀ᵐ ω ∂P, (∑' n, min (X n ω) 1) < ∞ := by
      filter_upwards [ae_lt_top' hYmeas.aemeasurable hYint.ne] with ω hω
      exact hω
    have hXallfin : ∀ᵐ ω ∂P, ∀ n, X n ω < ∞ := ae_all_iff.mpr hXfin
    filter_upwards [hYsum, hXallfin] with ω hYω hXω
    have hYreal : Summable fun n => (min (X n ω) 1).toReal :=
      ENNReal.summable_toReal hYω.ne
    have hev := hYreal.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have htail_eq : ∀ n, N ≤ n → min (X n ω) 1 = X n ω := by
      intro n hn
      have hlt : (min (X n ω) 1).toReal < 1 := hN n hn
      by_cases hle : X n ω ≤ 1
      · exact min_eq_left hle
      · have hgt : 1 < X n ω := lt_of_not_ge hle
        have hm : min (X n ω) 1 = 1 := min_eq_right hgt.le
        rw [hm] at hlt
        simp at hlt
    have hsplit := ENNReal.sum_add_tsum_compl (s := Finset.range N) (f := fun n => X n ω)
    rw [← hsplit]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ENNReal.sum_lt_top.mpr fun n _ => hXω n
    · have hcomp : (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, X n.1 ω) =
          ∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, min (X n.1 ω) 1 := by
        apply tsum_congr
        intro n
        refine Eq.symm (htail_eq n.1 ?_)
        by_contra hltN
        exact n.2 (Finset.mem_range.mpr (Nat.lt_of_not_ge hltN))
      change (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, X n.1 ω) < ∞
      rw [hcomp]
      have hsub : (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, min (X n.1 ω) 1) =
          ∑' n, if n ∈ Finset.range N then 0 else min (X n ω) 1 := by
        let s : Set ℕ := (Finset.range N : Finset ℕ)
        change (∑' n : (sᶜ : Set ℕ), min (X n.1 ω) 1) = _
        rw [tsum_subtype (sᶜ : Set ℕ) (fun n => min (X n ω) 1)]
        apply tsum_congr
        intro n
        by_cases hn : n ∈ Finset.range N
        · have hn' : n ∈ s := by simpa [s] using hn
          simp [Set.indicator, hn, hn']
        · have hn' : n ∉ s := by simpa [s] using hn
          simp [Set.indicator, hn, hn']
      rw [hsub]
      exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => by
        by_cases hn : n ∈ Finset.range N <;> simp [hn]) hYω

/-- For independent zero-one random measures, the series of integrals of `f` is a.s. finite iff the
sum of the `min f 1` integrals of the bound measures is finite. -/
lemma independent_zeroOne_series_iff {Ω T ι : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] {P : Measure Ω} [IsProbabilityMeasure P] [Countable ι]
    {ζ : ι → Ω → Measure T} (hζm : ∀ i, Measurable (ζ i))
    (hζind : iIndepFun ζ P) (hζ01 : ∀ᵐ ω ∂P, ∀ i, IsZeroOneMeasure (ζ i ω))
    {f : T → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ x, f x ≠ ∞) :
    (∀ᵐ ω ∂P, (∑' i, ∫⁻ x, f x ∂(ζ i ω)) < ∞) ↔
      ∑' i, ∫⁻ x, min (f x) 1 ∂(P.bind (ζ i)) < ∞ := by
  let X : ι → Ω → ℝ≥0∞ := fun i ω => ∫⁻ x, f x ∂(ζ i ω)
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (Measure.measurable_lintegral hf).comp (hζm i)
  have hXfin : ∀ i, ∀ᵐ ω ∂P, X i ω < ∞ := by
    intro i
    filter_upwards [hζ01] with ω hω
    exact zeroOne_lintegral_lt_top (hω i) hfin
  have hlint_eq : ∀ i, ∫⁻ ω, min (X i ω) 1 ∂P =
      ∫⁻ x, min (f x) 1 ∂(P.bind (ζ i)) := by
    intro i
    have hpoint : ∀ᵐ ω ∂P, min (X i ω) 1 =
        ∫⁻ x, min (f x) 1 ∂(ζ i ω) := by
      filter_upwards [hζ01] with ω hω
      exact zeroOne_min_lintegral_eq (hω i)
    calc
      ∫⁻ ω, min (X i ω) 1 ∂P =
          ∫⁻ ω, (∫⁻ x, min (f x) 1 ∂(ζ i ω)) ∂P := lintegral_congr_ae hpoint
      _ = ∫⁻ x, min (f x) 1 ∂(P.bind (ζ i)) :=
        (Measure.lintegral_bind (m := P) (μ := ζ i) (hζm i).aemeasurable
          ((hf.min measurable_const) : Measurable fun x => min (f x) 1).aemeasurable).symm
  rw [show (fun i => ∫⁻ x, min (f x) 1 ∂(P.bind (ζ i))) =
      fun i => ∫⁻ ω, min (X i ω) 1 ∂P from funext fun i => (hlint_eq i).symm]
  by_cases hfinI : Finite ι
  · cases nonempty_fintype ι
    constructor
    · intro _
      rw [tsum_fintype]
      refine ENNReal.sum_lt_top.mpr fun i _ => ?_
      have hle : ∫⁻ ω, min (X i ω) 1 ∂P ≤ 1 := by
        calc ∫⁻ ω, min (X i ω) 1 ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P :=
              lintegral_mono fun ω => min_le_right _ _
          _ = 1 := by simp
      exact hle.trans_lt ENNReal.one_lt_top
    · intro _
      filter_upwards [ae_all_iff.mpr hXfin] with ω hω
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ => hω i
  · have hInf : Infinite ι := not_finite_iff_infinite.mp hfinI
    cases nonempty_denumerable ι
    let e : ι ≃ ℕ := Denumerable.eqv ι
    let Y : ℕ → Ω → ℝ≥0∞ := fun n => X (e.symm n)
    have hYm : ∀ n, Measurable (Y n) := fun n => hXm _
    have hYind : iIndepFun Y P := by
      have h1 : iIndepFun (fun i ω => ∫⁻ x, f x ∂(ζ i ω)) P :=
        hζind.comp (fun _ (μ : Measure T) => ∫⁻ x, f x ∂μ)
          (fun _ => Measure.measurable_lintegral hf)
      exact h1.precomp (g := e.symm) e.symm.injective
    have hYfin : ∀ n, ∀ᵐ ω ∂P, Y n ω < ∞ := fun n => hXfin _
    have hcrit := ae_tsum_lt_top_iff_tsum_lintegral_min_lt_top hYm hYind hYfin
    have hleft_eq : (∀ᵐ ω ∂P, (∑' i, X i ω) < ∞) ↔
        ∀ᵐ ω ∂P, (∑' n, Y n ω) < ∞ := by
      have htsum_eq : ∀ ω, (∑' i, X i ω) = ∑' n, Y n ω := by
        intro ω
        exact (Equiv.tsum_eq e.symm (fun i => X i ω)).symm
      simp only [htsum_eq]
    have hright_eq : (∑' i, ∫⁻ ω, min (X i ω) 1 ∂P) < ∞ ↔
        (∑' n, ∫⁻ ω, min (Y n ω) 1 ∂P) < ∞ := by
      have htsum_eq : (∑' i, ∫⁻ ω, min (X i ω) 1 ∂P) =
          ∑' n, ∫⁻ ω, min (Y n ω) 1 ∂P :=
        (Equiv.tsum_eq e.symm (fun i => ∫⁻ ω, min (X i ω) 1 ∂P)).symm
      simp only [htsum_eq]
    exact hleft_eq.trans (hcrit.trans hright_eq.symm)

end Kallenberg.Internal.PointProcesses
