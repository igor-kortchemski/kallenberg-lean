/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.ElementaryProcesses
public import Kallenberg.Internal.Semimartingales.LpDensity

/-! # Approximation of predictable processes by elementary ones (Lemma 20.3)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Path measure measurability -/

private lemma bounded_subset_Iic_nnreal {S : Set ℝ≥0} (hS : Bornology.IsBounded S) :
    ∃ b : ℝ≥0, S ⊆ Set.Iic b :=
  ⟨sSup S, fun _ hx => (hS.subset_Icc_sInf_sSup hx).2⟩

private lemma pathMeasure_Iic_of_monotone_rightContinuous {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) (q : ℝ≥0) :
    pathMeasure x (Set.Iic q) = ENNReal.ofReal (x q - x 0) := by
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc
  have hset : Set.Iic q = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 q := by
    ext y
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hy
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hy⟩
    · rintro (rfl | ⟨_, hy⟩)
      · exact zero_le
      · exact hy
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 q) := by
    simp [Set.mem_Ioc]
  rw [hset, measure_union hdisj measurableSet_Ioc, hspec.2.1 0, hspec.1 0 q,
    Kallenberg.Internal.Compensator.pathJump_zero (fun t => x t), ENNReal.ofReal_zero, zero_add]

private lemma measurable_pathMeasure_of_monotone_rightContinuous {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω)
    (hmeas : ∀ t, Measurable (A t)) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) := by
  have hbdd : ∀ {C : Set ℝ≥0}, MeasurableSet C → Bornology.IsBounded C →
      Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) C := by
    intro C hC hCb
    obtain ⟨b, hb⟩ := bounded_subset_Iic_nnreal hCb
    let ν : Ω → Measure ℝ≥0 := fun ω => (pathMeasure (fun t ↦ A t ω)).restrict (Set.Iic b)
    have hν_finite : ∀ ω, IsFiniteMeasure (ν ω) := by
      intro ω
      refine ⟨?huni⟩
      rw [show ν ω Set.univ = (pathMeasure (fun t ↦ A t ω)) (Set.Iic b) from
        Measure.restrict_apply_univ _]
      rw [pathMeasure_Iic_of_monotone_rightContinuous (hmono ω) (hrc ω) b]
      exact ENNReal.ofReal_lt_top
    have hνmeas : Measurable ν := by
      have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
          MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) := by
        rw [BorelSpace.measurable_eq (α := ℝ≥0)]
        exact borel_eq_generateFrom_Iic ℝ≥0
      refine @Measurable.measure_of_isPiSystem Ω ℝ≥0 m (inferInstance : MeasurableSpace ℝ≥0) ν
        hν_finite (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) hgen isPiSystem_Iic ?_ ?_
      · rintro _ ⟨t, rfl⟩
        have hfun : (fun ω => ν ω (Set.Iic t)) =
            fun ω => ENNReal.ofReal (A (min t b) ω - A 0 ω) := by
          funext ω
          simp only [ν]
          rw [Measure.restrict_apply measurableSet_Iic]
          have hset : Set.Iic t ∩ Set.Iic b = Set.Iic (min t b) := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
          rw [hset, pathMeasure_Iic_of_monotone_rightContinuous (hmono ω) (hrc ω) (min t b)]
        rw [hfun]
        exact ENNReal.measurable_ofReal.comp ((hmeas (min t b)).sub (hmeas 0))
      · have hfun : (fun ω => ν ω Set.univ) =
            fun ω => ENNReal.ofReal (A b ω - A 0 ω) := by
          funext ω
          simp only [ν]
          rw [Measure.restrict_apply_univ,
            pathMeasure_Iic_of_monotone_rightContinuous (hmono ω) (hrc ω) b]
        rw [hfun]
        exact ENNReal.measurable_ofReal.comp ((hmeas b).sub (hmeas 0))
    have heq : (fun ω => pathMeasure (fun t ↦ A t ω) C) = fun ω => ν ω C := by
      funext ω
      simp only [ν]
      rw [Measure.restrict_apply hC]
      congr 1
      exact (Set.inter_eq_left.mpr hb).symm
    rw [heq]
    exact (Measure.measurable_coe hC).comp hνmeas
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hUnion : B = ⋃ n : ℕ, B ∩ Set.Iic ((n : ℕ) : ℝ≥0) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact ⟨n, hy, hn⟩
    · rintro ⟨n, hy, _⟩
      exact hy
  have hmonoB : Monotone (fun n : ℕ => B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) :=
    fun m n hmn => Set.inter_subset_inter_right B
      (Set.Iic_subset_Iic.mpr (by exact_mod_cast hmn))
  have heval : (fun ω => pathMeasure (fun t ↦ A t ω) B) =
      fun ω => ⨆ n : ℕ, pathMeasure (fun t ↦ A t ω) (B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) := by
    funext ω
    have h := hmonoB.measure_iUnion (μ := pathMeasure (fun t ↦ A t ω))
    rwa [← hUnion] at h
  rw [heval]
  refine Measurable.iSup fun n => ?_
  have hbounded : Bornology.IsBounded (Set.Iic ((n : ℕ) : ℝ≥0) : Set ℝ≥0) := by
    have hset : Set.Iic ((n : ℕ) : ℝ≥0) = Set.Icc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0) := by
      ext x; simp
    rw [hset]
    exact Metric.isBounded_Icc 0 _
  exact hbdd (hB.inter measurableSet_Iic) (hbounded.subset Set.inter_subset_right)

/-! ### Density of the elementary processes -/

private lemma predictable_le_prod :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact MeasurableSet.prod (measurableSet_singleton _) (𝓕.le 0 A hA)
  · exact MeasurableSet.prod (measurableSet_Ioi (a := i)) (𝓕.le i A hA)

/-- Step for [kallenberg2021], Lemma 20.3: density of the elementary processes in the space `L^p(ν)`
of a finite measure `ν` on `ℝ≥0 × Ω` vanishing on `{0} × Ω`, for strongly predictable processes. -/
public theorem exists_isElementary_tendsto_lintegral
    {ν : Measure (ℝ≥0 × Ω)} [IsFiniteMeasure ν]
    (hν0 : ν ({0} ×ˢ Set.univ) = 0) {p : ℝ} (hp : 1 ≤ p)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V)
    (hVmem : ∫⁻ x, ‖V x.1 x.2‖ₑ ^ p ∂ν < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : StepProcess 𝓕, W.IsElementary ∧
      ∫⁻ x, ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p ∂ν < ε := by
  classical
  by_cases hεtop : ε = ∞
  · obtain ⟨W, hW, hW0⟩ := exists_isElementary_eq_zero (Ω := Ω) (m := m) (𝓕 := 𝓕)
    refine ⟨W, hW, ?_⟩
    have hEq : (fun x : ℝ≥0 × Ω => ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p) =
        fun x : ℝ≥0 × Ω => ‖V x.1 x.2‖ₑ ^ p := by
      funext x
      rw [hW0 x.1 x.2, zero_sub, enorm_neg]
    rw [hEq, hεtop]
    exact hVmem
  by_cases hne : Nonempty Ω
  swap
  · have hEmptyΩ : IsEmpty Ω := not_nonempty_iff.mp hne
    have hEmptyProd : IsEmpty (ℝ≥0 × Ω) := ⟨fun x => isEmptyElim x.2⟩
    obtain ⟨W, hW, _⟩ := exists_isElementary_eq_zero (Ω := Ω) (m := m) (𝓕 := 𝓕)
    refine ⟨W, hW, ?_⟩
    rw [lintegral_of_isEmpty]
    exact hε
  have : Nonempty Ω := hne
  let mProd : MeasurableSpace (ℝ≥0 × Ω) := inferInstance
  let mPred : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hle : mPred ≤ mProd := predictable_le_prod
  let μ : @Measure (ℝ≥0 × Ω) mPred := @Measure.trim (ℝ≥0 × Ω) mPred mProd ν hle
  have hμfin : IsFiniteMeasure μ := isFiniteMeasure_trim hle
  have hμ0 : μ ({0} ×ˢ Set.univ) = 0 := by
    have hmeas0 : MeasurableSet[𝓕.predictable] ({0} ×ˢ Set.univ) := by
      simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := Set.univ)
        MeasurableSet.univ
    exact (trim_measurableSet_eq hle hmeas0).trans hν0
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hV_meas_pred : Measurable[mPred] (Function.uncurry V) := hV.measurable
  have hpow_meas_pred : Measurable[mPred]
      (fun x : ℝ≥0 × Ω => ‖V x.1 x.2‖ₑ ^ p) :=
    (ENNReal.continuous_rpow_const (y := p)).measurable.comp hV_meas_pred.enorm
  have hVmem_μ : ∫⁻ x, ‖V x.1 x.2‖ₑ ^ p ∂μ < ∞ := by
    rw [@lintegral_trim (ℝ≥0 × Ω) mPred mProd ν hle
      (fun x : ℝ≥0 × Ω => ‖V x.1 x.2‖ₑ ^ p) hpow_meas_pred]
    exact hVmem
  -- Work in the predictable σ-field from here on.
  let : MeasurableSpace (ℝ≥0 × Ω) := mPred
  let P : (ℝ≥0 × Ω → ℝ) → Prop := fun g =>
    ∃ W : StepProcess 𝓕, W.IsElementary ∧ ∀ x : ℝ≥0 × Ω, W.toProcess x.1 x.2 = g x
  have hP0 : P 0 := by
    obtain ⟨W, hW, hW0⟩ := exists_isElementary_eq_zero (Ω := Ω) (m := m) (𝓕 := 𝓕)
    exact ⟨W, hW, fun x => by simpa using hW0 x.1 x.2⟩
  have hPadd : ∀ f g : ℝ≥0 × Ω → ℝ, P f → P g → P (f + g) := by
    rintro f g ⟨W₁, hW₁, hf⟩ ⟨W₂, hW₂, hg⟩
    obtain ⟨W, hW, hWsum⟩ := exists_isElementary_eq_add W₁ W₂ hW₁ hW₂
    refine ⟨W, hW, fun x => ?_⟩
    rw [hWsum x.1 x.2, hf x, hg x]
    rfl
  have hPsmul : ∀ (r : ℝ) (f : ℝ≥0 × Ω → ℝ), P f → P ((r : ℝ) • f) := by
    rintro r f ⟨W, hW, hf⟩
    obtain ⟨W', hW', hW'eq⟩ := exists_isElementary_eq_const_mul W hW r
    refine ⟨W', hW', fun x => ?_⟩
    rw [hW'eq x.1 x.2, hf x]
    rfl
  have hconst : ∀ (c : ℝ) {δ : ℝ≥0∞}, 0 < δ →
      ∃ g : ℝ≥0 × Ω → ℝ, P g ∧ eLpNorm (g - (fun _ : ℝ≥0 × Ω => c))
        (ENNReal.ofReal p) μ ≤ δ := by
    intro c δ hδ
    obtain ⟨W, hW, hWproc⟩ := exists_isElementary_eq_const_of_pos (Ω := Ω) (m := m) (𝓕 := 𝓕) c
    let g : ℝ≥0 × Ω → ℝ := fun x => W.toProcess x.1 x.2
    have hPg : P g := ⟨W, hW, fun _ => rfl⟩
    refine ⟨g, hPg, ?_⟩
    let S : Set (ℝ≥0 × Ω) := {0} ×ˢ Set.univ
    have hSmeas : MeasurableSet S := by
      simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := Set.univ)
        MeasurableSet.univ
    have hS : NullMeasurableSet S μ := hSmeas.nullMeasurableSet
    have hSzero : μ S = 0 := hμ0
    have hWmeas : Measurable (Function.uncurry W.toProcess) :=
      (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero W).1.measurable
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ≥0 × Ω => W.toProcess x.1 x.2 - c) μ :=
      (hWmeas.sub measurable_const).aestronglyMeasurable
    have hbound : ∀ x, x ∉ S → W.toProcess x.1 x.2 - c = 0 := by
      intro x hx
      have hx0 : x.1 ≠ 0 := by
        intro h; exact hx ⟨h, trivial⟩
      have hpos : (0 : ℝ≥0) < x.1 := lt_of_le_of_ne zero_le (Ne.symm hx0)
      rw [hWproc x.1 x.2, ite_eq_left hpos]
      ring
    have habs : ∀ x : ℝ≥0 × Ω, |W.toProcess x.1 x.2 - c| ≤ |c| := by
      intro x
      by_cases hpos : (0 : ℝ≥0) < x.1
      · rw [hWproc x.1 x.2, ite_eq_left hpos, sub_self, abs_zero]
        exact abs_nonneg c
      · rw [hWproc x.1 x.2, ite_eq_right hpos, zero_sub, abs_neg]
    have hle := eLpNorm_le_of_forall_notMem_eq_zero hp hmeas hS (C := |c|) (abs_nonneg c) hbound habs
    have hzero : ENNReal.ofReal |c| * μ S ^ (1 / p) = 0 := by
      rw [hSzero, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    rw [hzero] at hle
    exact hle.trans hδ.le
  let pbox : Set (Set (ℝ≥0 × Ω)) :=
    {B | ∃ A : Set Ω, MeasurableSet[𝓕 ⊥] A ∧ B = {⊥} ×ˢ A} ∪
      {B | ∃ (i : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 i] A ∧ B = Set.Ioi i ×ˢ A}
  let pgen : Set (Set (ℝ≥0 × Ω)) := insert ∅ pbox
  have hgen : (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) =
      MeasurableSpace.generateFrom pgen := by
    change 𝓕.predictable = MeasurableSpace.generateFrom (insert ∅ pbox)
    rw [Filtration.predictable, ← MeasurableSpace.generateFrom_insert_empty pbox]
  have hpi : IsPiSystem pgen := by
    intro s hs t ht
    simp only [pgen, pbox, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq] at hs ht ⊢
    intro hne
    rcases hs with rfl | hs
    · rw [Set.empty_inter]
      exact Or.inl rfl
    rcases ht with rfl | ht
    · rw [Set.inter_empty]
      exact Or.inl rfl
    rcases hs with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩ <;>
      rcases ht with ⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩
    · have hEq : ({⊥} : Set ℝ≥0) ×ˢ A ∩ {⊥} ×ˢ B = {⊥} ×ˢ (A ∩ B) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff]; tauto
      rw [hEq]
      exact Or.inr (Or.inl ⟨A ∩ B, hA.inter hB, rfl⟩)
    · have hEq : ({⊥} : Set ℝ≥0) ×ˢ A ∩ Set.Ioi j ×ˢ B = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨⟨hs, _⟩, ⟨hj, _⟩⟩
          rw [hs] at hj
          simp only [Set.mem_Ioi] at hj
          exact (not_lt_of_ge bot_le hj).elim
        · intro hx
          exact hx.elim
      rw [hEq]
      exact Or.inl rfl
    · have hEq : (Set.Ioi i ×ˢ A) ∩ ({⊥} : Set ℝ≥0) ×ˢ B = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨⟨hi, _⟩, ⟨hs, _⟩⟩
          rw [hs] at hi
          simp only [Set.mem_Ioi] at hi
          exact (not_lt_of_ge bot_le hi).elim
        · intro hx
          exact hx.elim
      rw [hEq]
      exact Or.inl rfl
    · by_cases hij : i ≤ j
      · have hEq : (Set.Ioi i ×ˢ A) ∩ Set.Ioi j ×ˢ B = Set.Ioi j ×ˢ (A ∩ B) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨hix, hxA⟩, ⟨hjx, hxB⟩⟩
            exact ⟨hjx, hxA, hxB⟩
          · rintro ⟨hjx, hxA, hxB⟩
            exact ⟨⟨lt_of_le_of_lt hij hjx, hxA⟩, ⟨hjx, hxB⟩⟩
        rw [hEq]
        exact Or.inr (Or.inr ⟨j, A ∩ B, (𝓕.mono hij A hA).inter hB, rfl⟩)
      · have hji : j ≤ i := le_of_not_ge hij
        have hEq : (Set.Ioi i ×ˢ A) ∩ Set.Ioi j ×ˢ B = Set.Ioi i ×ˢ (A ∩ B) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨hix, hxA⟩, ⟨hjx, hxB⟩⟩
            exact ⟨hix, hxA, hxB⟩
          · rintro ⟨hix, hxA, hxB⟩
            exact ⟨⟨hix, hxA⟩, ⟨lt_of_le_of_lt hji hix, hxB⟩⟩
        rw [hEq]
        exact Or.inr (Or.inr ⟨i, A ∩ B, hA.inter (𝓕.mono hji B hB), rfl⟩)
  have hbasic : ∀ B ∈ pgen, ∀ (c : ℝ) {δ : ℝ≥0∞}, 0 < δ →
      ∃ g : ℝ≥0 × Ω → ℝ, P g ∧
        eLpNorm (g - B.indicator (fun _ => c)) (ENNReal.ofReal p) μ ≤ δ := by
    intro B hB c δ hδ
    simp only [pgen, Set.mem_insert_iff] at hB
    rcases hB with rfl | hB
    · refine ⟨0, hP0, ?_⟩
      have hzero : (0 : ℝ≥0 × Ω → ℝ) - (∅ : Set (ℝ≥0 × Ω)).indicator (fun _ => c) = 0 := by
        funext x; simp
      rw [hzero, eLpNorm_zero]
      exact hδ.le
    rcases hB with ⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩
    · refine ⟨0, hP0, ?_⟩
      let B' : Set (ℝ≥0 × Ω) := {⊥} ×ˢ A
      have hBmeas : MeasurableSet B' :=
        measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) hA
      have hBzero : μ B' = 0 := by
        have hsub : B' ⊆ ({0} : Set ℝ≥0) ×ˢ Set.univ := by
          rintro ⟨s, ω⟩ ⟨hs, _⟩
          refine ⟨?_, trivial⟩
          simpa using hs
        exact measure_mono_null hsub hμ0
      have hmeas : AEStronglyMeasurable
          ((0 : ℝ≥0 × Ω → ℝ) - B'.indicator (fun _ => c)) μ :=
        (measurable_const.sub (measurable_const.indicator hBmeas)).aestronglyMeasurable
      have hbound : ∀ x, x ∉ B' → (0 : ℝ) - B'.indicator (fun _ => c) x = 0 := by
        intro x hx
        rw [Set.indicator_of_notMem hx]
        ring
      have habs : ∀ x, |(0 : ℝ) - B'.indicator (fun _ => c) x| ≤ |c| := by
        intro x
        by_cases hx : x ∈ B'
        · rw [Set.indicator_of_mem hx, zero_sub, abs_neg]
        · rw [Set.indicator_of_notMem hx, sub_zero, abs_zero]
          exact abs_nonneg c
      have hle := eLpNorm_le_of_forall_notMem_eq_zero hp hmeas hBmeas.nullMeasurableSet
        (C := |c|) (abs_nonneg c) hbound habs
      have hzero : ENNReal.ofReal |c| * μ B' ^ (1 / p) = 0 := by
        rw [hBzero, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
      rw [hzero] at hle
      exact hle.trans hδ.le
    · let T : ℕ → Set (ℝ≥0 × Ω) := fun n => Set.Ioi ((n : ℕ) : ℝ≥0) ×ˢ Set.univ
      have hTmeas : ∀ n, NullMeasurableSet (T n) μ := fun n =>
        (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := ((n : ℕ) : ℝ≥0))
          MeasurableSet.univ).nullMeasurableSet
      have hTanti : Antitone T := by
        intro m n hmn x hx
        have hx' : ((n : ℕ) : ℝ≥0) < x.1 := hx.1
        have hmn' : ((m : ℕ) : ℝ≥0) ≤ ((n : ℕ) : ℝ≥0) := by exact_mod_cast hmn
        exact ⟨lt_of_le_of_lt hmn' hx', trivial⟩
      have hTinter : ⋂ n, T n = ∅ := by
        ext x
        simp only [T, Set.mem_iInter, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨n, hn⟩ := exists_nat_ge x.1
        exact ⟨n, not_lt.mpr hn⟩
      obtain ⟨N, hN⟩ := exists_ofReal_mul_measure_rpow_le hTmeas hTanti hTinter hp
        (C := |c|) (abs_nonneg c) hδ
      let u : ℝ≥0 := max t (N : ℝ≥0)
      have htu : t ≤ u := le_max_left _ _
      obtain ⟨W, hW, hWproc, -⟩ :=
        Kallenberg.Internal.StochasticCalculus.exists_isElementary_indicator (𝓕 := 𝓕) htu hA
      obtain ⟨Wc, hWc, hWceq⟩ := exists_isElementary_eq_const_mul W hW c
      let g : ℝ≥0 × Ω → ℝ := fun x => Wc.toProcess x.1 x.2
      have hPg : P g := ⟨Wc, hWc, fun _ => rfl⟩
      refine ⟨g, hPg, ?_⟩
      let B' : Set (ℝ≥0 × Ω) := Set.Ioi t ×ˢ A
      have hBmeas : MeasurableSet B' := measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) hA
      have hWcmeas : Measurable (Function.uncurry Wc.toProcess) :=
        (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero Wc).1.measurable
      have hmeas : AEStronglyMeasurable (g - B'.indicator (fun _ => c)) μ :=
        (hWcmeas.sub (measurable_const.indicator hBmeas)).aestronglyMeasurable
      have hWval : ∀ x : ℝ≥0 × Ω, g x =
          c * (Set.Ioc t u ×ˢ A).indicator (fun _ => (1 : ℝ)) x := by
        intro x
        change Wc.toProcess x.1 x.2 = c * (Set.Ioc t u ×ˢ A).indicator (fun _ => (1 : ℝ)) x
        rw [hWceq x.1 x.2, hWproc x.1 x.2]
      have hbound : ∀ x, x ∉ T N → g x - B'.indicator (fun _ => c) x = 0 := by
        intro x hx
        have hsN : x.1 ≤ (N : ℝ≥0) := le_of_not_gt (fun h => hx ⟨h, trivial⟩)
        have hsu : x.1 ≤ u := hsN.trans (le_max_right _ _)
        rw [hWval x]
        by_cases hts : t < x.1
        · by_cases hmemA : x.2 ∈ A
          · have hxW : x ∈ Set.Ioc t u ×ˢ A := ⟨⟨hts, hsu⟩, hmemA⟩
            have hxBs : x ∈ B' := ⟨hts, hmemA⟩
            rw [Set.indicator_of_mem hxW, Set.indicator_of_mem hxBs]
            ring
          · have hxW : x ∉ Set.Ioc t u ×ˢ A := fun h => hmemA h.2
            have hxBs : x ∉ B' := fun h => hmemA h.2
            rw [Set.indicator_of_notMem hxW, Set.indicator_of_notMem hxBs]
            ring
        · have hxW : x ∉ Set.Ioc t u ×ˢ A := fun h => hts h.1.1
          have hxBs : x ∉ B' := fun h => hts h.1
          rw [Set.indicator_of_notMem hxW, Set.indicator_of_notMem hxBs]
          ring
      have habs : ∀ x, |g x - B'.indicator (fun _ => c) x| ≤ |c| := by
        intro x
        rw [hWval x]
        by_cases hIn : x ∈ Set.Ioc t u ×ˢ A
        · have hxBs : x ∈ B' := ⟨hIn.1.1, hIn.2⟩
          rw [Set.indicator_of_mem hIn, Set.indicator_of_mem hxBs]
          simp
        · rw [Set.indicator_of_notMem hIn, mul_zero, zero_sub, abs_neg]
          by_cases hxBs : x ∈ B'
          · rw [Set.indicator_of_mem hxBs]
          · rw [Set.indicator_of_notMem hxBs, abs_zero]
            exact abs_nonneg c
      have hle := eLpNorm_le_of_forall_notMem_eq_zero hp hmeas (hTmeas N)
        (C := |c|) (abs_nonneg c) hbound habs
      exact hle.trans hN
  have hV_Lp_μ : MemLp (fun x : ℝ≥0 × Ω => V x.1 x.2) (ENNReal.ofReal p) μ := by
    change MemLp (Function.uncurry V) (ENNReal.ofReal p) μ
    rw [memLp_iff, eLpNorm_ofReal_eq_lintegral hp_pos hV_meas_pred.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt hVmem_μ)
  let tol : ℝ≥0∞ := (ε / 2) ^ (1 / p)
  have htolpos : 0 < tol := by
    refine ENNReal.rpow_pos_of_nonneg (ENNReal.half_pos hε.ne') ?_
    positivity
  obtain ⟨g, hPg, hgerr⟩ :=
    exists_eLpNorm_sub_le_of_isPiSystem hp hgen hpi hP0 hPadd hPsmul hbasic hconst hV_Lp_μ htolpos
  rcases hPg with ⟨W, hW, hWg⟩
  have hWmeas : Measurable (Function.uncurry W.toProcess) :=
    (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero W).1.measurable
  have hg_meas : Measurable g := by
    have hfun : g = Function.uncurry W.toProcess := by
      funext x
      exact (hWg x).symm
    rw [hfun]
    exact hWmeas
  have hVdiff_meas : Measurable (fun x : ℝ≥0 × Ω => V x.1 x.2 - g x) :=
    hV_meas_pred.sub hg_meas
  have hErr_le : ∫⁻ x, ‖V x.1 x.2 - g x‖ₑ ^ p ∂μ ≤ tol ^ p :=
    lintegral_rpow_le_of_eLpNorm_le hp_pos hVdiff_meas.aestronglyMeasurable hgerr
  have htolpow : tol ^ p = ε / 2 := by
    change ((ε / 2) ^ (1 / p)) ^ p = ε / 2
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ne_of_gt hp_pos), ENNReal.rpow_one]
  have hhalf_lt : ε / 2 < ε := ENNReal.half_lt_self hε.ne' hεtop
  have hErr_lt : ∫⁻ x, ‖V x.1 x.2 - g x‖ₑ ^ p ∂μ < ε := by
    rw [htolpow] at hErr_le
    exact hErr_le.trans_lt hhalf_lt
  have hpre : @lintegral (ℝ≥0 × Ω) mPred μ
      (fun x : ℝ≥0 × Ω => ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p) < ε := by
    have hcongr : @lintegral (ℝ≥0 × Ω) mPred μ
        (fun x : ℝ≥0 × Ω => ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p) =
        ∫⁻ x, ‖V x.1 x.2 - g x‖ₑ ^ p ∂μ := by
      refine lintegral_congr fun x => ?_
      have hneg : V x.1 x.2 - W.toProcess x.1 x.2 =
          -(W.toProcess x.1 x.2 - V x.1 x.2) := by ring
      rw [← hWg x, hneg, enorm_neg]
    rw [hcongr]
    exact hErr_lt
  have hWminusV_meas : Measurable (fun x : ℝ≥0 × Ω => W.toProcess x.1 x.2 - V x.1 x.2) :=
    hWmeas.sub hV_meas_pred
  have hmeas_pow : Measurable[mPred]
      (fun x : ℝ≥0 × Ω => ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p) :=
    (ENNReal.continuous_rpow_const (y := p)).measurable.comp hWminusV_meas.enorm
  have htrim := @lintegral_trim (ℝ≥0 × Ω) mPred mProd ν hle
    (fun x : ℝ≥0 × Ω => ‖W.toProcess x.1 x.2 - V x.1 x.2‖ₑ ^ p) hmeas_pow
  refine ⟨W, hW, ?_⟩
  rw [← htrim]
  exact hpre

private lemma tsum_half_pow_succ_le_one :
    ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hsum_nonneg : ∀ k ∈ Finset.range N, 0 ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    fun k _ => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg]
  have hgeom_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) =
      1 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hpow : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2) := pow_succ _ _
        rw [hpow]
        ring
  have hgeom : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    rw [hgeom_eq N]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  calc
    ENNReal.ofReal (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal hgeom
    _ = 1 := ENNReal.ofReal_one

/-- [kallenberg2021], Lemma 20.3: let `A` be a process with almost surely nondecreasing
right-continuous paths, `p ≥ 1`, and `V` a predictable process with `(|V|^p · A)_t < ∞` for all `t`,
almost surely. Then there are processes `W n` of the class `𝓔` such that, almost surely, for all `t`
together, `(|W n - V|^p · A)_t → 0`. The process `A` need not be adapted, and nothing is asked of
the filtration. -/
public theorem exists_isElementary_tendsto_increasingIntegral
    {A V : ℝ≥0 → Ω → ℝ} (hAm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) ∧ IsRightContinuous fun t ↦ A t ω) {p : ℝ} (hp : 1 ≤ p)
    (hV : IsPredictableProcess 𝓕 P V) (hint : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ p) A t ω < ∞) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω) atTop (𝓝 0) := by
  classical
  rcases hV with ⟨V', hV'pred, hV'indist⟩
  have hint' : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V' s ω‖ₑ ^ p) A t ω < ∞ := by
    filter_upwards [hint, hV'indist] with ω hω hind t
    have hEq : increasingIntegral (fun s ω => ‖V' s ω‖ₑ ^ p) A t ω =
        increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ p) A t ω := by
      simp only [increasingIntegral]
      congr 1
      funext s
      rw [← hind s]
    rw [hEq]
    exact hω t
  let good : Ω → Prop := fun ω =>
    Monotone (fun t ↦ A t ω) ∧ IsRightContinuous fun t ↦ A t ω
  have hbad_null : P {ω | ¬ good ω} = 0 := ae_iff.mp hA
  let N : Set Ω := toMeasurable P {ω | ¬ good ω}
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable P _
  have hNzero : P N = 0 := by rw [measure_toMeasurable]; exact hbad_null
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hNzero
  have hbad_sub : {ω | ¬ good ω} ⊆ N := subset_toMeasurable P _
  let Ahat : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else A t ω
  have hAhat_meas : ∀ t, Measurable (Ahat t) := by
    intro t
    exact Measurable.ite hNmeas measurable_const (hAm t)
  have hAhat_good : ∀ ω, Monotone (fun t => Ahat t ω) ∧ IsRightContinuous (fun t => Ahat t ω) := by
    intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t => Ahat t ω) = fun _ => 0 := by funext t; simp [Ahat, hω]
      rw [hconst]
      exact ⟨monotone_const, IsRightContinuous.const⟩
    · have hg : good ω := by
        by_contra hng
        exact hω (hbad_sub hng)
      simpa [Ahat, hω] using hg
  let κ : ℕ → Kernel Ω ℝ≥0 := fun k =>
    { toFun := fun ω => (pathMeasure (fun t => Ahat t ω)).restrict (Set.Ioc 0 (k : ℝ≥0))
      measurable' := by
        have hpm := measurable_pathMeasure_of_monotone_rightContinuous
          (fun ω => (hAhat_good ω).1) (fun ω => (hAhat_good ω).2) hAhat_meas
        refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
        simp only [Measure.restrict_apply hB]
        exact (Measure.measurable_coe (hB.inter measurableSet_Ioc)).comp hpm }
  have hκfin : ∀ k, ∀ ω, κ k ω Set.univ < ∞ := by
    intro k ω
    change (pathMeasure (fun t => Ahat t ω)).restrict (Set.Ioc 0 (k : ℝ≥0)) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec (hAhat_good ω).1 (hAhat_good ω).2
    rw [hspec.1 0 (k : ℝ≥0)]
    exact ENNReal.ofReal_lt_top
  have hκsfinite : ∀ k, IsSFiniteKernel (κ k) := fun k =>
    Kernel.isSFiniteKernel_of_forall_measure_univ_lt_top (κ := κ k) (hκfin k)
  have hV'_meas_prod : Measurable (Function.uncurry V') :=
    hV'pred.measurable.mono predictable_le_prod le_rfl
  let f : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ∫⁻ s, (‖V' s ω‖ₑ ^ p + 1) ∂κ k ω
  have hg_meas : Measurable (fun q : Ω × ℝ≥0 => ‖V' q.2 q.1‖ₑ ^ p + 1) :=
    ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (hV'_meas_prod.comp measurable_swap).enorm).add measurable_const
  have hf_meas : ∀ k, Measurable (f k) := fun k =>
    hg_meas.lintegral_kernel_prod_right' (κ := κ k)
  let cwt : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))
  let w : ℕ → Ω → ℝ≥0∞ := fun k ω => cwt k * (1 + f k ω)⁻¹
  have hw_meas : ∀ k, Measurable (w k) := fun k =>
    measurable_const.mul (measurable_const.add (hf_meas k)).inv
  have hwf_bound : ∀ k ω, w k ω * f k ω ≤ cwt k := by
    intro k ω
    calc
      w k ω * f k ω = cwt k * ((1 + f k ω)⁻¹ * f k ω) := by
        simp only [w]
        rw [mul_assoc]
      _ ≤ cwt k * 1 := by
        gcongr
        calc (1 + f k ω)⁻¹ * f k ω ≤ (1 + f k ω)⁻¹ * (1 + f k ω) := by
              gcongr
              exact le_add_self
          _ ≤ 1 := ENNReal.inv_mul_le_one (1 + f k ω)
      _ = cwt k := mul_one _
  let νk : ℕ → Measure (ℝ≥0 × Ω) := fun k =>
    Measure.map Prod.swap ((P.withDensity (w k)) ⊗ₘ (κ k))
  let ν : Measure (ℝ≥0 × Ω) := Measure.sum νk
  have hνlintegral (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x, g x ∂ν = ∫⁻ ω, ∑' k, w k ω * ∫⁻ s, g (s, ω) ∂κ k ω ∂P := by
    have hνk_int : ∀ k, ∫⁻ x, g x ∂νk k =
        ∫⁻ ω, w k ω * ∫⁻ s, g (s, ω) ∂κ k ω ∂P := by
      intro k
      simp only [νk]
      rw [lintegral_map hg measurable_swap]
      change ∫⁻ q : Ω × ℝ≥0, g (q.2, q.1) ∂((P.withDensity (w k)) ⊗ₘ (κ k)) = _
      rw [Measure.lintegral_compProd]
      · rw [lintegral_withDensity_eq_lintegral_mul P (hw_meas k)
          (g := fun ω => ∫⁻ s, g (s, ω) ∂κ k ω)
          ((hg.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ k))]
        rfl
      · exact hg.comp measurable_swap
    simp only [ν]
    rw [lintegral_sum_measure]
    simp_rw [hνk_int]
    exact (lintegral_tsum fun k =>
      (hw_meas k).mul ((hg.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ k))
        |>.aemeasurable).symm
  have hκ_one_le_f : ∀ k ω, ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω ≤ f k ω := by
    intro k ω
    refine lintegral_mono fun s => ?_
    exact le_add_of_nonneg_left zero_le
  have hνfin : IsFiniteMeasure ν := by
    refine ⟨?hfin⟩
    have hle : ν Set.univ ≤ 1 := by
      have h1 : ν Set.univ = ∫⁻ ω, ∑' k, w k ω * ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω ∂P := by
        calc ν Set.univ = ∫⁻ x, (1 : ℝ≥0∞) ∂ν := (lintegral_one (μ := ν)).symm
          _ = _ := hνlintegral (fun _ => 1) measurable_const
      rw [h1]
      have hinner : ∀ ω, (∑' k, w k ω * ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω) ≤ 1 := by
        intro ω
        calc ∑' k, w k ω * ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω
            ≤ ∑' k, cwt k := by
              refine ENNReal.tsum_le_tsum fun k => ?_
              calc w k ω * ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω
                  ≤ w k ω * f k ω := by
                    gcongr
                    exact hκ_one_le_f k ω
                _ ≤ cwt k := hwf_bound k ω
          _ ≤ 1 := tsum_half_pow_succ_le_one
      calc ∫⁻ ω, (∑' k, w k ω * ∫⁻ s, (1 : ℝ≥0∞) ∂κ k ω) ∂P
          ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hinner
        _ = 1 := by rw [lintegral_one, measure_univ]
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have : IsFiniteMeasure ν := hνfin
  have hν0 : ν ({0} ×ˢ Set.univ) = 0 := by
    let B : Set (ℝ≥0 × Ω) := {0} ×ˢ Set.univ
    have hBmeas : MeasurableSet B := MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ
    have hνB : ν B = ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by
      rw [lintegral_indicator hBmeas]
      simp
    rw [hνB, hνlintegral _ (measurable_const.indicator hBmeas)]
    have hinner_zero : ∀ ω, (∑' k, w k ω *
        ∫⁻ s, (B.indicator (fun _ => (1 : ℝ≥0∞))) (s, ω) ∂κ k ω) = 0 := by
      intro ω
      have hzero : ∀ k, w k ω *
          ∫⁻ s, (B.indicator (fun _ => (1 : ℝ≥0∞))) (s, ω) ∂κ k ω = 0 := by
        intro k
        have hsetmeas : MeasurableSet {s : ℝ≥0 | (s, ω) ∈ B} :=
          hBmeas.preimage (measurable_prodMk_right (y := ω))
        have hfun : (fun s : ℝ≥0 => (B.indicator (fun _ => (1 : ℝ≥0∞))) (s, ω)) =
            {s : ℝ≥0 | (s, ω) ∈ B}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext s
          by_cases h : (s, ω) ∈ B <;> simp [Set.indicator, h]
        rw [hfun, lintegral_indicator hsetmeas, lintegral_one,
          Measure.restrict_apply_univ]
        have hset0 : {s : ℝ≥0 | (s, ω) ∈ B} = {0} := by
          ext s; simp [B, Set.mem_prod]
        rw [hset0]
        have hκzero : κ k ω {0} = 0 := by
          change (pathMeasure (fun t => Ahat t ω)).restrict (Set.Ioc 0 (k : ℝ≥0)) {0} = 0
          rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
          have hdisj : ({0} : Set ℝ≥0) ∩ Set.Ioc 0 (k : ℝ≥0) = ∅ := by
            ext s
            constructor
            · intro hs
              have hs0 : s = 0 := hs.1
              have h0 : (0 : ℝ≥0) < s := hs.2.1
              rw [hs0] at h0
              exact (lt_irrefl (0 : ℝ≥0) h0).elim
            · intro hs
              exact hs.elim
          rw [hdisj, measure_empty]
        rw [hκzero]
        simp
      rw [ENNReal.tsum_eq_zero]
      exact hzero
    rw [lintegral_congr hinner_zero, lintegral_zero]
  have hVmemν : ∫⁻ x, ‖V' x.1 x.2‖ₑ ^ p ∂ν < ∞ := by
    have hg : Measurable (fun x : ℝ≥0 × Ω => ‖V' x.1 x.2‖ₑ ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).measurable.comp hV'_meas_prod.enorm
    rw [hνlintegral _ hg]
    have hbound : ∀ k ω, w k ω * (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω) ≤ cwt k := by
      intro k ω
      have hle : (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω) ≤ f k ω := by
        refine lintegral_mono fun s => ?_
        exact le_add_of_nonneg_right zero_le
      calc w k ω * (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω) ≤ w k ω * f k ω := by gcongr
        _ ≤ cwt k := hwf_bound k ω
    have hinner : ∀ ω, (∑' k, w k ω * (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω)) ≤ 1 := by
      intro ω
      calc ∑' k, w k ω * (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω)
          ≤ ∑' k, cwt k := ENNReal.tsum_le_tsum fun k => hbound k ω
        _ ≤ 1 := tsum_half_pow_succ_le_one
    calc ∫⁻ ω, (∑' k, w k ω * (∫⁻ s, ‖V' s ω‖ₑ ^ p ∂κ k ω)) ∂P
        ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hinner
      _ = 1 := by rw [lintegral_one, measure_univ]
      _ < ∞ := ENNReal.one_lt_top
  have hWex (n : ℕ) : ∃ W : StepProcess 𝓕, W.IsElementary ∧
      ∫⁻ x, ‖W.toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ p ∂ν < cwt n := by
    refine exists_isElementary_tendsto_lintegral hν0 hp hV'pred hVmemν ?_
    exact ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 1))
  choose W hWelem hWint using hWex
  let E : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∑' k, w k ω * ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω
  have hE_meas : ∀ n, Measurable (E n) := by
    intro n
    refine Measurable.tsum fun k => ?_
    have hWprod : Measurable (Function.uncurry (W n).toProcess) :=
      (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero (W n)).1.measurable.mono
        predictable_le_prod le_rfl
    have hgm : Measurable (fun q : Ω × ℝ≥0 =>
        ‖(W n).toProcess q.2 q.1 - V' q.2 q.1‖ₑ ^ p) :=
      ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
        ((hWprod.comp measurable_swap).sub (hV'_meas_prod.comp measurable_swap)).enorm)
    exact (hw_meas k).mul (hgm.lintegral_kernel_prod_right' (κ := κ k))
  have hE_eq (n : ℕ) : ∫⁻ ω, E n ω ∂P =
      ∫⁻ x, ‖(W n).toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ p ∂ν := by
    symm
    have hWprod : Measurable (Function.uncurry (W n).toProcess) :=
      (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero (W n)).1.measurable.mono
        predictable_le_prod le_rfl
    have hgm : Measurable (fun x : ℝ≥0 × Ω =>
        ‖(W n).toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ p) :=
      ((ENNReal.continuous_rpow_const (y := p)).measurable.comp
        ((hWprod.sub hV'_meas_prod)).enorm)
    exact hνlintegral _ hgm
  have hE_lt (n : ℕ) : ∫⁻ ω, E n ω ∂P < cwt n := by
    rw [hE_eq n]
    exact hWint n
  have hsumE_fin : ∫⁻ ω, ∑' n, E n ω ∂P < ∞ := by
    rw [lintegral_tsum fun n => (hE_meas n).aemeasurable]
    have hle : ∑' n, ∫⁻ ω, E n ω ∂P ≤ ∑' n, cwt n :=
      ENNReal.tsum_le_tsum fun n => (hE_lt n).le
    exact lt_of_le_of_lt (hle.trans tsum_half_pow_succ_le_one) ENNReal.one_lt_top
  have hsumE_ae : ∀ᵐ ω ∂P, ∑' n, E n ω < ∞ :=
    ae_lt_top (Measurable.tsum hE_meas) hsumE_fin.ne
  have hf_fin_ae : ∀ᵐ ω ∂P, ∀ k, f k ω < ∞ := by
    filter_upwards [hint', hNae] with ω hω hωN k
    have hsec : Measurable (fun s : ℝ≥0 => ‖V' s ω‖ₑ ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).measurable.comp
        (hV'_meas_prod.of_uncurry_right (y := ω)).enorm
    have hApath : (fun t => Ahat t ω) = fun t => A t ω := by
      funext t; simp [Ahat, hωN]
    have hκeq : κ k ω = (pathMeasure (fun t => A t ω)).restrict (Set.Ioc 0 (k : ℝ≥0)) := by
      change (pathMeasure (fun t => Ahat t ω)).restrict _ = _
      rw [hApath]
    have hgood : good ω := by
      by_contra hng
      exact hωN (hbad_sub hng)
    have hsplit : f k ω =
        increasingIntegral (fun s ω => ‖V' s ω‖ₑ ^ p) A k ω +
          ∫⁻ s in Set.Ioc 0 (k : ℝ≥0), (1 : ℝ≥0∞) ∂pathMeasure (fun t => A t ω) := by
      simp only [f, increasingIntegral]
      rw [hκeq]
      exact lintegral_add_left (μ := (pathMeasure (fun t => A t ω)).restrict
        (Set.Ioc 0 (k : ℝ≥0))) hsec 1
    have h2 : ∫⁻ s in Set.Ioc 0 (k : ℝ≥0), (1 : ℝ≥0∞) ∂pathMeasure (fun t => A t ω) < ∞ := by
      rw [lintegral_one]
      rw [Measure.restrict_apply_univ]
      have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hgood.1 hgood.2
      rw [hspec.1 0 (k : ℝ≥0)]
      exact ENNReal.ofReal_lt_top
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr ⟨hω k, h2⟩
  have hconv' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n => increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A t ω)
        atTop (𝓝 0) := by
    filter_upwards [hsumE_ae, hf_fin_ae, hNae] with ω hsumω hfω hωN
    have hEtend : Tendsto (fun n => E n ω) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsumω.ne
    have hterm_tend : ∀ k, Tendsto (fun n =>
        w k ω * ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω) atTop (𝓝 0) := by
      intro k
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEtend
        (fun _ => zero_le) (fun n => ?_)
      simp only [E]
      exact ENNReal.le_tsum (f := fun j => w j ω *
        ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ j ω) k
    have hterm_full : ∀ k, Tendsto (fun n =>
        ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω) atTop (𝓝 0) := by
      intro k
      have hw0 : w k ω ≠ 0 := by
        have hf_lt := hfω k
        have h1f_ne : (1 + f k ω) ≠ ∞ := by
          refine ne_of_lt ?_
          rw [add_comm]
          exact ENNReal.add_lt_top.mpr ⟨hf_lt, by simp⟩
        have h1f0 : (1 + f k ω) ≠ 0 := by
          have : (1 : ℝ≥0∞) ≤ 1 + f k ω := le_add_of_nonneg_right zero_le
          exact ne_of_gt (lt_of_lt_of_le (by simp) this)
        have hc0 : cwt k ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
        exact mul_ne_zero hc0 (ENNReal.inv_ne_zero.mpr h1f_ne)
      have hwtop : w k ω ≠ ∞ := by
        have h1f0 : (1 + f k ω) ≠ 0 := by
          have : (1 : ℝ≥0∞) ≤ 1 + f k ω := le_add_of_nonneg_right zero_le
          exact ne_of_gt (lt_of_lt_of_le (by simp) this)
        have hc_top : cwt k ≠ ∞ := ENNReal.ofReal_ne_top
        exact ENNReal.mul_ne_top hc_top (ENNReal.inv_ne_top.mpr h1f0)
      have hinv := ENNReal.Tendsto.const_mul (hterm_tend k) (a := (w k ω)⁻¹)
        (Or.inr (ENNReal.inv_ne_top.mpr hw0))
      have hEq : ∀ n, (w k ω)⁻¹ *
          (w k ω * ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω) =
          ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω := by
        intro n
        exact ENNReal.inv_mul_cancel_left hw0 hwtop
      simpa only [hEq, mul_zero] using hinv
    have hκI (k n : ℕ) : ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω =
        increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A (k : ℝ≥0) ω := by
      have hApath : (fun t => Ahat t ω) = fun t => A t ω := by
        funext t; simp [Ahat, hωN]
      simp only [increasingIntegral]
      change ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂
        (pathMeasure (fun t => Ahat t ω)).restrict (Set.Ioc 0 (k : ℝ≥0)) = _
      rw [hApath]
    have hAtend : ∀ k : ℕ, Tendsto (fun n =>
        increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A (k : ℝ≥0) ω)
          atTop (𝓝 0) := fun k => by
      have hEqfun : (fun n => increasingIntegral
          (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A (k : ℝ≥0) ω) =
          fun n => ∫⁻ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p ∂κ k ω := by
        funext n
        exact (hκI k n).symm
      rw [hEqfun]
      exact hterm_full k
    intro t
    obtain ⟨k, htk⟩ := exists_nat_ge t
    have hmono : ∀ n, increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A t ω ≤
        increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A (k : ℝ≥0) ω := by
      intro n
      simp only [increasingIntegral]
      refine lintegral_mono_set ?_
      exact Set.Ioc_subset_Ioc_right (by exact_mod_cast htk)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hAtend k)
      (fun _ => zero_le) hmono
  refine ⟨W, hWelem, ?_⟩
  filter_upwards [hconv', hV'indist] with ω hω hind
  intro t
  have hfun : (fun n => increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω) =
      fun n => increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ ^ p) A t ω := by
    funext n
    simp only [increasingIntegral]
    refine lintegral_congr fun s => ?_
    rw [hind s]
  rw [hfun]
  exact hω t

private noncomputable def clamp (C x : ℝ) : ℝ := max (-C) (min x C)

private lemma abs_clamp_sub_le (C x y : ℝ) : |clamp C x - clamp C y| ≤ |x - y| := by
  have hL : LipschitzWith 1 (fun z : ℝ => clamp C z) :=
    ((LipschitzWith.id (α := ℝ)).min_const C).const_max (-C)
  have h := hL.dist_le_mul x y
  simpa [clamp, Real.dist_eq, NNReal.coe_one] using h

private lemma clamp_eq_self {C x : ℝ} (hx : |x| ≤ C) : clamp C x = x := by
  have hxC : x ≤ C := (le_abs_self x).trans hx
  have hCx : -C ≤ x := by linarith [neg_abs_le x]
  simp [clamp, min_eq_left hxC, max_eq_right hCx]

private lemma abs_clamp_le {C x : ℝ} (hC : 0 ≤ C) : |clamp C x| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_max_left (-C) (min x C)
  · exact max_le (by linarith) (min_le_right x C)

private noncomputable def truncStepProcess (C : ℝ) (V : StepProcess 𝓕) : StepProcess 𝓕 where
  length := V.length
  time := V.time
  coeff := fun k ω => clamp C (V.coeff k ω)
  isStoppingTime := V.isStoppingTime
  mono := V.mono
  measurable_coeff := fun k =>
    (continuous_const.max (continuous_id.min continuous_const)).measurable.comp (V.measurable_coeff k)

private lemma truncStepProcess_toProcess (C : ℝ) (hC : 0 ≤ C) (V : StepProcess 𝓕)
    (t : ℝ≥0) (ω : Ω) :
    (truncStepProcess C V).toProcess t ω = clamp C (V.toProcess t ω) := by
  classical
  let s : Finset (Fin V.length) := Finset.univ.filter fun k =>
    V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ V.time k.succ ω
  have hcard : s.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk l hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · have hmemk : V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω := (Finset.mem_filter.mp hk).2
      have hmeml : V.time l.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time l.succ ω := (Finset.mem_filter.mp hl).2
      have hsucc_le : k.succ ≤ l.castSucc := by
        rw [Fin.succ_le_castSucc_iff]; exact hkl
      have hmono' : V.time k.succ ω ≤ V.time l.castSucc ω := V.mono ω hsucc_le
      exact not_lt_of_ge (hmemk.2.trans hmono') hmeml.1
    · have hmemk : V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω := (Finset.mem_filter.mp hk).2
      have hmeml : V.time l.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time l.succ ω := (Finset.mem_filter.mp hl).2
      have hsucc_le : l.succ ≤ k.castSucc := by
        rw [Fin.succ_le_castSucc_iff]; exact hlk
      have hmono' : V.time l.succ ω ≤ V.time k.castSucc ω := V.mono ω hsucc_le
      exact not_lt_of_ge (hmeml.2.trans hmono') hmemk.1
  have hsumClamp : clamp C (∑ k ∈ s, V.coeff k ω) = ∑ k ∈ s, clamp C (V.coeff k ω) := by
    rcases Finset.eq_empty_or_nonempty s with h | ⟨a, ha⟩
    · rw [h]
      exact clamp_eq_self (x := 0) (by simpa using hC)
    · have hsingle : s = {a} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun k hk => ?_⟩
        exact Finset.card_le_one.1 hcard k hk a ha
      rw [hsingle]
      simp
  have hproc : V.toProcess t ω = ∑ k ∈ s, V.coeff k ω := by
    simp only [StepProcess.toProcess, s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ V.time k.succ ω
    · rw [ite_eq_left hk, Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω} from hk)]
    · rw [ite_eq_right hk, Set.indicator_of_notMem (show ω ∉
          {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧
          (t : WithTop ℝ≥0) ≤ V.time k.succ ω} from hk)]
  have htrunc : (truncStepProcess C V).toProcess t ω =
      ∑ k ∈ s, clamp C (V.coeff k ω) := by
    simp only [StepProcess.toProcess, truncStepProcess, s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [htrunc, hproc, hsumClamp]

/-- [kallenberg2021], Lemma 20.3, as used in the proof of Theorem 20.4 (iii): if moreover `|V| ≤ C`,
the processes `W n` may be chosen with `|W n| ≤ C`. -/
public theorem exists_isElementary_bounded_tendsto_increasingIntegral
    {A V : ℝ≥0 → Ω → ℝ} (hAm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) ∧ IsRightContinuous fun t ↦ A t ω) {p : ℝ} (hp : 1 ≤ p)
    (hV : IsPredictableProcess 𝓕 P V) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, |V t ω| ≤ C) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary ∧ ∀ t ω, |(W n).toProcess t ω| ≤ C) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω) atTop (𝓝 0) := by
  classical
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hC] with ω hω
      have h0 := hω 0
      have := abs_nonneg (V 0 ω)
      linarith
    have hzero : P Set.univ = 0 := by
      have h := ae_iff.mp hfalse
      convert h using 2
      ext ω
      simp
    have hone : P Set.univ = 1 := measure_univ
    rw [hzero] at hone
    exact zero_ne_one hone
  have hint : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ p) A t ω < ∞ := by
    filter_upwards [hA, hC] with ω hωA hωC t
    have hle : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ p) A t ω ≤
        ENNReal.ofReal (C ^ p) * pathMeasure (fun s => A s ω) (Set.Ioc 0 t) := by
      simp only [increasingIntegral]
      calc
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ p ∂pathMeasure (fun s => A s ω)
            ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (C ^ p) ∂pathMeasure (fun s => A s ω) := by
              refine lintegral_mono fun s => ?_
              have h1 : ‖V s ω‖ₑ ≤ ENNReal.ofReal C := by
                rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (hωC s)
              calc
                ‖V s ω‖ₑ ^ p ≤ (ENNReal.ofReal C) ^ p :=
                  ENNReal.rpow_le_rpow h1 (le_of_lt (lt_of_lt_of_le zero_lt_one hp))
                _ = ENNReal.ofReal (C ^ p) := by
                  rw [← ENNReal.ofReal_rpow_of_nonneg hC0 (le_of_lt (lt_of_lt_of_le zero_lt_one hp))]
        _ = ENNReal.ofReal (C ^ p) * pathMeasure (fun s => A s ω) (Set.Ioc 0 t) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
    have hpmfin : pathMeasure (fun s => A s ω) (Set.Ioc 0 t) < ∞ := by
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hωA.1 hωA.2).1 0 t]
      exact ENNReal.ofReal_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpmfin)
  obtain ⟨W₀, hW₀elem, hW₀conv⟩ := exists_isElementary_tendsto_increasingIntegral hAm hA hp hV hint
  let W : ℕ → StepProcess 𝓕 := fun n => truncStepProcess C (W₀ n)
  have hWproc : ∀ n t ω, (W n).toProcess t ω = clamp C ((W₀ n).toProcess t ω) :=
    fun n t ω => truncStepProcess_toProcess C hC0 (W₀ n) t ω
  have hWbound : ∀ n t ω, |(W n).toProcess t ω| ≤ C := by
    intro n t ω
    rw [hWproc n t ω]
    exact abs_clamp_le hC0
  have hWelem : ∀ n, (W n).IsElementary := by
    intro n
    refine ⟨?_, ?_⟩
    · intro k
      exact (hW₀elem n).1 k
    · refine ⟨C, fun t ω => ?_⟩
      exact hWbound n t ω
  refine ⟨W, fun n => ⟨hWelem n, fun t ω => hWbound n t ω⟩, ?_⟩
  filter_upwards [hW₀conv, hC] with ω hωCconv hωC
  intro t
  have hle : ∀ n, increasingIntegral
      (fun s ω => ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω ≤
      increasingIntegral (fun s ω => ‖(W₀ n).toProcess s ω - V s ω‖ₑ ^ p) A t ω := by
    intro n
    simp only [increasingIntegral]
    refine lintegral_mono fun s => ?_
    have hclampV : clamp C (V s ω) = V s ω := clamp_eq_self (hωC s)
    have hdiff : (W n).toProcess s ω - V s ω =
        clamp C ((W₀ n).toProcess s ω) - clamp C (V s ω) := by
      rw [hWproc n s ω, hclampV]
    have hleabs : |clamp C ((W₀ n).toProcess s ω) - clamp C (V s ω)| ≤
        |(W₀ n).toProcess s ω - V s ω| := abs_clamp_sub_le C _ _
    rw [← hdiff] at hleabs
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hleabs)
      (le_of_lt (lt_of_lt_of_le zero_lt_one hp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hωCconv t)
    (fun _ => zero_le) hle

end Kallenberg.Internal.Semimartingales
