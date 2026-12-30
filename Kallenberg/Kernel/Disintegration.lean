/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Kallenberg.Measure.Localized
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Kallenberg.Internal.Measure.Kernels

/-! # Composition and disintegration of kernels

[kallenberg2021], 3.1 to 3.7. -/

@[expose] public section

open scoped ENNReal NNReal ProbabilityTheory MeasureTheory
open Set Filter Function
open Classical

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Uniform σ-finiteness in [kallenberg2021], Lemma 3.2 (vi): one measurable partition of the
target serves for every source point, with finite mass on each cell. -/
def IsUniformlySigmaFinite (κ : ProbabilityTheory.Kernel S T) : Prop :=
  ∃ B : ℕ → Set T, (∀ n, MeasurableSet (B n)) ∧
    (∀ m n, m ≠ n → Disjoint (B m) (B n)) ∧ (⋃ n, B n) = Set.univ ∧
    ∀ s n, κ s (B n) < ∞

example : IsUniformlySigmaFinite (0 : ProbabilityTheory.Kernel S T) := by
  refine ⟨fun n ↦ if n = 0 then Set.univ else ∅, ?_, ?_, ?_, ?_⟩
  · intro n
    change MeasurableSet (if n = 0 then (Set.univ : Set T) else ∅)
    split_ifs <;> simp
  · intro m n hmn
    by_cases hm : m = 0
    · subst m
      simp [hmn.symm]
    · simp [hm]
  · rw [show (⋃ n, (if n = 0 then (Set.univ : Set T) else ∅)) = Set.univ by
      apply Set.eq_univ_of_forall
      intro t
      exact Set.mem_iUnion.2 ⟨0, by simp⟩]
  · simp

end ProbabilityTheory.Kernel

namespace Kallenberg

open ProbabilityTheory.Kernel

section Lemma_3_1

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [Bornology T] [LocalizedSpace T]

/-- [kallenberg2021], Lemma 3.1 (iii). Measurability of a boundedly finite kernel can be tested
on an abstract dissecting semiring. -/
theorem _root_.MeasureTheory.IsDissectingSemiring.measurable_iff_measurable_eval (μ : S → Measure T) (hμ : ∀ s, (μ s).IsBoundedlyFinite)
    {I : Set (Set T)} (hI : IsDissectingSemiring I) :
    Measurable μ ↔ ∀ i ∈ I, Measurable fun s ↦ μ s i := by
  constructor
  · intro h i hi
    exact (Measure.measurable_coe (hI.measurableAndBounded i hi).1).comp h
  · intro h
    -- step 1: for each `i₀ ∈ I`, every `A ↦ μ s (A ∩ i₀)` is measurable in `s`
    have step1 : ∀ i₀ ∈ I, ∀ A, MeasurableSet A → Measurable fun s ↦ μ s (A ∩ i₀) := by
      intro i₀ hi₀ A hA
      have hi₀m := (hI.measurableAndBounded i₀ hi₀).1
      have hfin : ∀ s, μ s i₀ ≠ ∞ := fun s ↦
        (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded _ _ _ (μ s) (hμ s) _
          (hI.measurableAndBounded i₀ hi₀).2).ne
      induction A, hA using MeasurableSpace.induction_on_inter hI.generate.symm
          hI.isSetSemiring.isPiSystem with
      | empty => simp
      | basic A hA' => exact h _ (hI.isSetSemiring.inter_mem A hA' i₀ hi₀)
      | compl A hAm ihA =>
        have heq : ∀ s, μ s (Aᶜ ∩ i₀) = μ s i₀ - μ s (A ∩ i₀) := by
          intro s
          rw [← measure_sdiff (Set.inter_subset_right) ((hAm.inter hi₀m).nullMeasurableSet)
            (measure_ne_top_of_subset Set.inter_subset_right (hfin s))]
          congr 1
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        simp_rw [heq]
        exact (h i₀ hi₀).sub ihA
      | iUnion f hfd hfm ihf =>
        have heq : ∀ s, μ s ((⋃ n, f n) ∩ i₀) = ∑' n, μ s (f n ∩ i₀) := by
          intro s
          rw [Set.iUnion_inter, measure_iUnion]
          · exact fun m n hmn ↦ ((hfd hmn).inter_right i₀).inter_left i₀
          · exact fun n ↦ (hfm n).inter hi₀m
        simp_rw [heq]
        exact Measurable.tsum ihf
    -- step 2: finite unions of elements of `I`
    have step2 : ∀ J : Finset (Set T), (↑J : Set (Set T)) ⊆ I →
        ∀ A, MeasurableSet A → Measurable fun s ↦ μ s (A ∩ ⋃₀ (↑J : Set (Set T))) := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _ A _; simp
      | insert i J hiJ ih =>
        intro hJ A hA
        have hiI : i ∈ I := hJ (by simp)
        have hJI : (↑J : Set (Set T)) ⊆ I := fun x hx ↦ hJ (by simp [Finset.mem_coe.1 hx])
        have hEm : MeasurableSet (⋃₀ (↑J : Set (Set T))) :=
          MeasurableSet.sUnion J.countable_toSet fun x hx ↦ (hI.measurableAndBounded x (hJI hx)).1
        have heq : ∀ s, μ s (A ∩ ⋃₀ (↑(insert i J) : Set (Set T))) =
            μ s (A ∩ ⋃₀ (↑J : Set (Set T))) + μ s ((A \ ⋃₀ (↑J : Set (Set T))) ∩ i) := by
          intro s
          rw [← measure_union]
          · congr 1
            ext x
            simp only [Finset.coe_insert, Set.sUnion_insert, Set.mem_inter_iff, Set.mem_union,
              Set.mem_sdiff]
            tauto
          · rw [Set.disjoint_left]
            intro x hx hx'
            exact hx'.1.2 hx.2
          · exact (hA.diff hEm).inter (hI.measurableAndBounded i hiI).1
        simp_rw [heq]
        exact (ih hJI A hA).add (step1 i hiI _ (hA.diff hEm))
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hcov : ∀ n, ∃ J : Finset (Set T), (↑J : Set (Set T)) ⊆ I ∧
        LocalizedSpace.seq T n ⊆ ⋃₀ (↑J : Set (Set T)) := fun n ↦
      hI.finiteCover _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)
    choose J hJI hJcov using hcov
    have heq : ∀ s, μ s A = ⨆ n, μ s ((A ∩ LocalizedSpace.seq T n) ∩ ⋃₀ (↑(J n) : Set (Set T))) := by
      intro s
      have h1 : ∀ n, (A ∩ LocalizedSpace.seq T n) ∩ ⋃₀ (↑(J n) : Set (Set T)) =
          A ∩ LocalizedSpace.seq T n := fun n ↦
        Set.inter_eq_left.2 (Set.inter_subset_right.trans (hJcov n))
      simp_rw [h1]
      have hmono : Monotone fun n ↦ A ∩ LocalizedSpace.seq T n :=
        fun m n hmn ↦ Set.inter_subset_inter_right A (LocalizedSpace.monotone_seq hmn)
      rw [← hmono.measure_iUnion, ← Set.inter_iUnion, LocalizedSpace.iUnion_seq,
        Set.inter_univ]
    simp_rw [heq]
    exact Measurable.iSup fun n ↦ step2 (J n) (hJI n) _
      (hA.inter (LocalizedSpace.measurableSet_seq n))

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- [kallenberg2021], Lemma 3.1 (iv). The measurable-operator criterion is expressed with
nonnegative extended-real functions and their lower integrals. -/
theorem _root_.MeasureTheory.Measure.measurable_iff_measurable_lintegral (μ : S → Measure T) (hμ : ∀ s, (μ s).IsBoundedlyFinite) :
    Measurable μ ↔ ∀ f : T → ℝ≥0∞, Measurable f →
      Measurable fun s ↦ ∫⁻ t, f t ∂(μ s) := by
  constructor
  · intro h f hf
    exact (Measure.measurable_lintegral hf).comp h
  · intro h
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have := h (A.indicator 1) (measurable_one.indicator hA)
    simp only [lintegral_indicator_one hA] at this
    exact this

end Lemma_3_1

section Lemma_3_2

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], Lemma 3.2 (iv). Mutual singularity is encoded by pairwise disjoint,
jointly measurable carriers on which the finite summands are supported. -/
theorem _root_.ProbabilityTheory.Kernel.isJointlySigmaFinite_iff_exists_sum_disjoint_carriers (κ : Kernel S T) [IsSFiniteKernel κ] :
    IsJointlySigmaFinite κ ↔
      ∃ κs : ℕ → Kernel S T, (∀ n, IsPointwiseFinite (κs n)) ∧ κ = Kernel.sum κs ∧
        ∃ B : ℕ → Set (S × T), (∀ n, MeasurableSet (B n)) ∧
          (∀ m n, m ≠ n → Disjoint (B m) (B n)) ∧
          ∀ n s, κs n s = (κs n s).restrict {t | (s, t) ∈ B n} := by
  have hwsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  constructor
  · rintro ⟨f, hfm, hfpos, hfin⟩
    let C : ℕ → Set (S × T) := fun n ↦ {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x}
    have hCm : ∀ n, MeasurableSet (C n) := fun n ↦ measurableSet_lt measurable_const hfm
    let B := disjointed C
    have hBm : ∀ n, MeasurableSet (B n) := MeasurableSet.disjointed hCm
    have hBC : ∀ n, B n ⊆ C n := disjointed_subset C
    have hBU : ⋃ n, B n = Set.univ := by
      rw [iUnion_disjointed]
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hfpos x).ne'
      exact ⟨n, lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hn⟩
    have hBd : ∀ m n, m ≠ n → Disjoint (B m) (B n) := fun m n h ↦ disjoint_disjointed C h
    let κs : ℕ → Kernel S T := fun n ↦
      Kernel.withDensity κ (fun s t ↦ {t | (s, t) ∈ B n}.indicator 1 t)
    have hκsm : ∀ n, Measurable (Function.uncurry
        fun s t ↦ {t | (s, t) ∈ B n}.indicator (1 : T → ℝ≥0∞) t) := fun n ↦
      measurable_one.indicator (hBm n)
    have hsl : ∀ n s, MeasurableSet {t | (s, t) ∈ B n} := fun n s ↦
      measurable_prodMk_left (hBm n)
    have hκs : ∀ n s, κs n s = (κ s).restrict {t | (s, t) ∈ B n} := by
      intro n s
      rw [Kernel.withDensity_apply _ (hκsm n)]
      exact withDensity_indicator_one (hsl n s)
    refine ⟨κs, fun n s ↦ ?_, ?_, B, hBm, hBd, fun n s ↦ ?_⟩
    · rw [hκs, Measure.restrict_apply_univ]
      calc κ s {t | (s, t) ∈ B n} ≤ κ s {t | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f (s, t)} :=
            measure_mono fun t ht ↦
              show ((n : ℝ≥0∞) + 1)⁻¹ ≤ f (s, t) from
                (show ((n : ℝ≥0∞) + 1)⁻¹ < f (s, t) from hBC n ht).le
        _ ≤ (∫⁻ t, f (s, t) ∂κ s) / ((n : ℝ≥0∞) + 1)⁻¹ :=
            meas_ge_le_lintegral_div (hfm.comp measurable_prodMk_left).aemeasurable
              (by simp) (by simp)
        _ < ∞ := ENNReal.div_lt_top (hfin s).ne (by simp)
    · ext s A hA
      rw [Kernel.sum_apply' _ _ hA]
      simp_rw [hκs, Measure.restrict_apply hA]
      have hU : ⋃ n, {t | (s, t) ∈ B n} = Set.univ := by
        refine Set.eq_univ_of_forall fun t ↦ ?_
        have hst : (s, t) ∈ ⋃ n, B n := hBU ▸ Set.mem_univ (s, t)
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hst
        exact Set.mem_iUnion.2 ⟨k, hk⟩
      have hdisj : Pairwise (Disjoint on fun n ↦ A ∩ {t | (s, t) ∈ B n}) := fun m n h ↦
        (((hBd m n h).preimage (Prod.mk s)).inter_left' A).inter_right' A
      rw [← measure_iUnion hdisj (fun n ↦ hA.inter (hsl n s)),
        ← Set.inter_iUnion, hU, Set.inter_univ]
    · rw [hκs, Measure.restrict_restrict (hsl n s), Set.inter_self]
  · rintro ⟨κs, hfin, hsum, B, hBm, hBd, hsupp⟩
    let φ : ℕ → S × T → ℝ≥0∞ := fun n x ↦
      (2⁻¹ : ℝ≥0∞) ^ n * (1 + κs n x.1 Set.univ)⁻¹ * (B n).indicator 1 x
    let f : S × T → ℝ≥0∞ := fun x ↦ (∑' n, φ n x) + (⋃ n, B n)ᶜ.indicator 1 x
    have hφm : ∀ n, Measurable (φ n) := fun n ↦
      (measurable_const.mul (measurable_const.add
        (((κs n).measurable_coe MeasurableSet.univ).comp measurable_fst)).inv).mul
        (measurable_one.indicator (hBm n))
    have hBUm : MeasurableSet (⋃ n, B n) := MeasurableSet.iUnion hBm
    refine ⟨f, (Measurable.tsum hφm).add (measurable_one.indicator hBUm.compl), fun x ↦ ?_,
      fun s ↦ ?_⟩
    · by_cases hx : x ∈ ⋃ n, B n
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        refine lt_of_lt_of_le ?_ (le_trans (ENNReal.le_tsum k) le_self_add)
        simp only [φ, Set.indicator_of_mem hk, Pi.one_apply, mul_one]
        exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
          (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hfin k x.1).ne⟩))
      · refine lt_of_lt_of_le ?_ le_add_self
        rw [Set.indicator_of_mem (show x ∈ (⋃ n, B n)ᶜ from hx), Pi.one_apply]
        exact one_pos
    · have hκ : κ s = Measure.sum fun n ↦ κs n s := by rw [hsum, Kernel.sum_apply]
      rw [hκ, lintegral_sum_measure]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m ↦ ?_) hwsum
      have hsl : MeasurableSet {t | (s, t) ∈ B m} := measurable_prodMk_left (hBm m)
      calc ∫⁻ t, f (s, t) ∂(κs m s)
          = ∫⁻ t, f (s, t) ∂((κs m s).restrict {t | (s, t) ∈ B m}) := by
            conv_lhs => rw [hsupp m s]
        _ ≤ ∫⁻ _, (2⁻¹ : ℝ≥0∞) ^ m * (1 + κs m s Set.univ)⁻¹
              ∂((κs m s).restrict {t | (s, t) ∈ B m}) := by
            refine lintegral_mono_ae ((ae_restrict_mem hsl).mono fun t ht ↦ ?_)
            have h1 : ∑' n, φ n (s, t) = φ m (s, t) := tsum_eq_single m fun n hn ↦ by
              simp only [φ, Set.indicator_of_notMem
                (Set.disjoint_left.1 (hBd m n (Ne.symm hn)) ht), mul_zero]
            have h2 : (⋃ n, B n)ᶜ.indicator (1 : S × T → ℝ≥0∞) (s, t) = 0 :=
              Set.indicator_of_notMem
                (fun h : (s, t) ∈ (⋃ n, B n)ᶜ ↦ h (Set.mem_iUnion.2 ⟨m, ht⟩)) _
            show (∑' n, φ n (s, t)) + _ ≤ _
            rw [h1, h2, add_zero]
            simp only [φ, Set.indicator_of_mem (show (s, t) ∈ B m from ht), Pi.one_apply,
              mul_one, le_refl]
        _ = (2⁻¹ : ℝ≥0∞) ^ m * ((1 + κs m s Set.univ)⁻¹ * κs m s {t | (s, t) ∈ B m}) := by
            rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, mul_assoc]
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
            refine mul_le_of_le_one_right' ?_
            calc (1 + κs m s Set.univ)⁻¹ * κs m s {t | (s, t) ∈ B m}
                ≤ (1 + κs m s Set.univ)⁻¹ * κs m s Set.univ := by
                  gcongr
                  exact Set.subset_univ _
              _ ≤ 1 := by
                rw [mul_comm, ← div_eq_mul_inv]
                exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

/-- [kallenberg2021], Lemma 3.2 (v). The normalizing density has integral zero on zero rows
and one on every nonzero row. -/
theorem _root_.ProbabilityTheory.Kernel.isJointlySigmaFinite_iff_exists_pos_normalizing_density (κ : Kernel S T) [IsSFiniteKernel κ] :
    IsJointlySigmaFinite κ ↔
      ∃ f : S × T → ℝ≥0∞, Measurable f ∧ (∀ x, 0 < f x) ∧
        ∀ s, ∫⁻ t, f (s, t) ∂(κ s) = if κ s = 0 then 0 else 1 := by
  constructor
  · rintro ⟨f, hfm, hfpos, hfin⟩
    have hcm : Measurable fun s ↦ ∫⁻ t, f (s, t) ∂(κ s) := hfm.lintegral_kernel_prod_right'
    refine ⟨fun x ↦ if ∫⁻ t, f (x.1, t) ∂(κ x.1) = 0 then f x
      else f x * (∫⁻ t, f (x.1, t) ∂(κ x.1))⁻¹, ?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_eq_fun (hcm.comp measurable_fst) measurable_const) hfm
        (hfm.mul (hcm.comp measurable_fst).inv)
    · intro x
      dsimp only
      split_ifs with h
      · exact hfpos x
      · exact ENNReal.mul_pos (hfpos x).ne' (ENNReal.inv_ne_zero.2 (hfin x.1).ne)
    · intro s
      by_cases h0 : κ s = 0
      · simp [h0]
      · have hcne : ∫⁻ t, f (s, t) ∂(κ s) ≠ 0 := by
          intro hc0
          rw [lintegral_eq_zero_iff (show Measurable fun t ↦ f (s, t) from
            hfm.comp measurable_prodMk_left)] at hc0
          have hfalse : ∀ᵐ t ∂(κ s), False :=
            hc0.mono fun t ht ↦ (hfpos (s, t)).ne' ht
          exact h0 (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse))
        have hrw : ∀ t, (if ∫⁻ t, f ((s, t).1, t) ∂(κ (s, t).1) = 0 then f (s, t)
            else f (s, t) * (∫⁻ t, f ((s, t).1, t) ∂(κ (s, t).1))⁻¹) =
            f (s, t) * (∫⁻ t, f (s, t) ∂(κ s))⁻¹ := fun t ↦ by
          split_ifs with H
          · exact absurd H hcne
          · rfl
        simp only [hrw, h0, ↓reduceIte]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hcne)]
        exact ENNReal.mul_inv_cancel hcne (hfin s).ne
  · rintro ⟨f, hfm, hfpos, hf⟩
    refine ⟨f, hfm, hfpos, fun s ↦ ?_⟩
    rw [hf s]
    split_ifs <;> simp

/-- [kallenberg2021], Lemma 3.2 (vi), with the measure argument on `Measure T`. A uniformly
σ-finite kernel has a normalized density factoring measurably through the Giry space. -/
theorem _root_.ProbabilityTheory.Kernel.IsUniformlySigmaFinite.isJointlySigmaFinite_and_exists_normalizing_density
    (κ : Kernel S T) [IsSFiniteKernel κ]
    (hκ : IsUniformlySigmaFinite κ) :
    IsJointlySigmaFinite κ ∧
      ∃ h : Measure T × T → ℝ≥0∞, Measurable h ∧ (∀ x, 0 < h x) ∧
        ∀ s, ∫⁻ t, h (κ s, t) ∂(κ s) = if κ s = 0 then 0 else 1 := by
  obtain ⟨B, hBm, -, hBu, hBfin⟩ := hκ
  have hwsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  have hw0 : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := fun n ↦
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  let ψ : ℕ → Measure T → ℝ≥0∞ := fun n m ↦ if m (B n) = ∞ then 1 else (1 + m (B n))⁻¹
  have hψm : ∀ n, Measurable (ψ n) := fun n ↦
    Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe (hBm n)) measurable_const)
      measurable_const (measurable_const.add (Measure.measurable_coe (hBm n))).inv
  have hψ0 : ∀ n m, ψ n m ≠ 0 := by
    intro n m
    simp only [ψ]
    split_ifs with h
    · exact one_ne_zero
    · exact ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩)
  let g : Measure T × T → ℝ≥0∞ := fun x ↦
    ∑' n, (2⁻¹ : ℝ≥0∞) ^ n * ψ n x.1 * (B n).indicator 1 x.2
  have hgm : Measurable g := Measurable.tsum fun n ↦
    (measurable_const.mul ((hψm n).comp measurable_fst)).mul
      ((measurable_one.indicator (hBm n)).comp measurable_snd)
  have hgpos : ∀ x, 0 < g x := by
    intro x
    obtain ⟨k, hk⟩ : ∃ k, x.2 ∈ B k := Set.mem_iUnion.1 (hBu ▸ Set.mem_univ x.2)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum k)
    rw [Set.indicator_of_mem hk, Pi.one_apply, mul_one]
    exact ENNReal.mul_pos (hw0 k) (hψ0 k x.1)
  let G : Measure T → ℝ≥0∞ := fun m ↦ ∑' n, (2⁻¹ : ℝ≥0∞) ^ n * ψ n m * m (B n)
  have hGm : Measurable G := Measurable.tsum fun n ↦
    (measurable_const.mul (hψm n)).mul (Measure.measurable_coe (hBm n))
  have hG : ∀ m : Measure T, ∫⁻ t, g (m, t) ∂m = G m := by
    intro m
    simp only [g, G]
    rw [lintegral_tsum fun n ↦ ((measurable_one.indicator (hBm n)).const_mul _).aemeasurable]
    congr 1
    funext n
    rw [lintegral_const_mul _ (measurable_one.indicator (hBm n)), lintegral_indicator_one (hBm n)]
  have hGfin : ∀ s, G (κ s) ≠ ∞ := by
    intro s
    refine ne_top_of_le_ne_top hwsum.ne (ENNReal.tsum_le_tsum fun n ↦ ?_)
    rw [mul_assoc]
    refine mul_le_of_le_one_right' ?_
    simp only [ψ, (hBfin s n).ne, ↓reduceIte]
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have hGpos : ∀ s, κ s ≠ 0 → G (κ s) ≠ 0 := by
    intro s h0 hc0
    rw [← hG, lintegral_eq_zero_iff (show Measurable fun t ↦ g (κ s, t) from
      hgm.comp measurable_prodMk_left)] at hc0
    have hfalse : ∀ᵐ t ∂(κ s), False := hc0.mono fun t ht ↦ (hgpos (κ s, t)).ne' ht
    exact h0 (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse))
  let h : Measure T × T → ℝ≥0∞ := fun x ↦
    if G x.1 = 0 ∨ G x.1 = ∞ then g x else g x * (G x.1)⁻¹
  have hhm : Measurable h := by
    refine Measurable.ite ?_ hgm (hgm.mul (hGm.comp measurable_fst).inv)
    exact (measurableSet_eq_fun (hGm.comp measurable_fst) measurable_const).union
      (measurableSet_eq_fun (hGm.comp measurable_fst) measurable_const)
  have hhpos : ∀ x, 0 < h x := by
    intro x
    simp only [h]
    split_ifs with hx
    · exact hgpos x
    · exact ENNReal.mul_pos (hgpos x).ne' (ENNReal.inv_ne_zero.2 (not_or.1 hx).2)
  have hnorm : ∀ s, ∫⁻ t, h (κ s, t) ∂(κ s) = if κ s = 0 then 0 else 1 := by
    intro s
    by_cases h0 : κ s = 0
    · simp [h0]
    · have hc : ¬ (G (κ s) = 0 ∨ G (κ s) = ∞) := not_or.2 ⟨hGpos s h0, hGfin s⟩
      have hrw : ∀ t, h (κ s, t) = g (κ s, t) * (G (κ s))⁻¹ := fun t ↦ by
        simp only [h]
        split_ifs
        rfl
      simp only [hrw, h0, ↓reduceIte]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hGpos s h0)), hG]
      exact ENNReal.mul_inv_cancel (hGpos s h0) (hGfin s)
  refine ⟨⟨fun x ↦ h (κ x.1, x.2),
    hhm.comp ((κ.measurable.comp measurable_fst).prodMk measurable_snd),
    fun x ↦ hhpos _, fun s ↦ ?_⟩, h, hhm, hhpos, hnorm⟩
  show ∫⁻ t, h (κ s, t) ∂(κ s) < ∞
  rw [hnorm s]
  split_ifs <;> simp

end Lemma_3_2

section Lemma_3_3

variable {S T U V : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [MeasurableSpace V]

/-- [kallenberg2021], Lemma 3.3 (i). The composition-product and its second marginal are s-finite;
composition is `(μ ⊗ₖ ν).snd`. -/
theorem _root_.ProbabilityTheory.Kernel.isSFiniteKernel_compProd_and_snd (μ : Kernel S T) (ν : Kernel (S × T) U)
    [IsSFiniteKernel μ] [IsSFiniteKernel ν] :
    IsSFiniteKernel (μ ⊗ₖ ν) ∧ IsSFiniteKernel (μ ⊗ₖ ν).snd := by
  constructor <;> infer_instance

/-- [kallenberg2021], Lemma 3.3 (ii). Joint σ-finiteness is preserved by the dependent
kernel product. -/
theorem _root_.ProbabilityTheory.Kernel.IsJointlySigmaFinite.compProd (μ : Kernel S T) (ν : Kernel (S × T) U)
    [IsSFiniteKernel μ] [IsSFiniteKernel ν]
    (hμ : IsJointlySigmaFinite μ) (hν : IsJointlySigmaFinite ν) :
    IsJointlySigmaFinite (μ ⊗ₖ ν) := by
  obtain ⟨f, hfm, hfpos, hfin⟩ := hμ
  obtain ⟨g, hgm, hgpos, hgfin⟩ := hν
  have hGm : Measurable fun st : S × T ↦ ∫⁻ u, g (st, u) ∂(ν st) :=
    hgm.lintegral_kernel_prod_right'
  have hφ : Measurable fun x : S × (T × U) ↦ (x.1, x.2.1) := measurable_fst.prodMk measurable_snd.fst
  have hψ : Measurable fun x : S × (T × U) ↦ ((x.1, x.2.1), x.2.2) := hφ.prodMk measurable_snd.snd
  have hinv : ∀ st : S × T, (1 + ∫⁻ u, g (st, u) ∂(ν st))⁻¹ ≠ ∞ := fun st ↦
    ENNReal.inv_ne_top.2 (by simp)
  refine ⟨fun x ↦ f (x.1, x.2.1) * g ((x.1, x.2.1), x.2.2) *
    (1 + ∫⁻ u, g ((x.1, x.2.1), u) ∂(ν (x.1, x.2.1)))⁻¹, ?_, ?_, ?_⟩
  · exact ((hfm.comp hφ).mul (hgm.comp hψ)).mul ((measurable_const.add (hGm.comp hφ)).inv)
  · intro x
    refine ENNReal.mul_pos (ENNReal.mul_pos (hfpos _).ne' (hgpos _).ne').ne' ?_
    exact ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hgfin _).ne⟩)
  · intro s
    have hmeas : Measurable fun tu : T × U ↦ f (s, tu.1) * g ((s, tu.1), tu.2) *
        (1 + ∫⁻ u, g ((s, tu.1), u) ∂(ν (s, tu.1)))⁻¹ := by
      refine Measurable.mul (Measurable.mul ?_ ?_) ?_
      · exact hfm.comp (hφ.comp measurable_prodMk_left)
      · exact hgm.comp (hψ.comp measurable_prodMk_left)
      · exact (measurable_const.add (hGm.comp (hφ.comp measurable_prodMk_left))).inv
    rw [Kernel.lintegral_compProd _ _ _ hmeas]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) (hfin s)
    dsimp only
    have hle : (∫⁻ u, g ((s, t), u) ∂(ν (s, t))) * (1 + ∫⁻ u, g ((s, t), u) ∂(ν (s, t)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
    rw [lintegral_mul_const' _ _ (hinv _),
      lintegral_const_mul _ (show Measurable fun u ↦ g ((s, t), u) from
        hgm.comp measurable_prodMk_left), mul_assoc]
    exact mul_le_of_le_one_right' hle

/-- [kallenberg2021], Lemma 3.3 (iii), modified statement. The product identity includes Mathlib's
reassociation maps. The composition identity retains `T` until the final projection, so all three
dependent kernels have their declared sources. -/
theorem _root_.ProbabilityTheory.Kernel.compProd_assoc_and_snd (μ : Kernel S T) (ν : Kernel (S × T) U)
    (ρ : Kernel (S × T × U) V) [IsSFiniteKernel μ] [IsSFiniteKernel ν]
    [IsSFiniteKernel ρ] :
    ((μ ⊗ₖ (ν ⊗ₖ (ρ.comap MeasurableEquiv.prodAssoc
        (MeasurableEquiv.measurable _)))).map MeasurableEquiv.prodAssoc.symm =
      μ ⊗ₖ ν ⊗ₖ ρ) ∧
    (((μ ⊗ₖ ν) ⊗ₖ ρ).snd = (μ ⊗ₖ (ν ⊗ₖ (ρ.comap MeasurableEquiv.prodAssoc
        (MeasurableEquiv.measurable _))).snd).snd) := by
  refine ⟨Kernel.compProd_assoc, ?_⟩
  ext s A hA
  rw [Kernel.snd_apply' _ _ hA, Kernel.snd_apply' _ _ hA,
    Kernel.compProd_apply (measurable_snd hA), Kernel.compProd_apply (measurable_snd hA)]
  have hm : Measurable fun tu : T × U ↦ ρ (s, tu) A :=
    (ρ.measurable_coe hA).comp measurable_prodMk_left
  show ∫⁻ tu, ρ (s, tu) A ∂(μ ⊗ₖ ν) s = _
  rw [Kernel.lintegral_compProd _ _ _ hm]
  refine lintegral_congr fun t ↦ ?_
  show _ = Kernel.snd _ (s, t) A
  rw [Kernel.snd_apply' _ _ hA, Kernel.compProd_apply (measurable_snd hA)]
  rfl

/-- [kallenberg2021], Lemma 3.3 (iv), modified statement. The first lifted kernel retains only `t`;
the later lifts retain all coordinates required by the dependent product. The final identity
therefore uses product associativity with an explicit reassociation. -/
theorem _root_.ProbabilityTheory.Kernel.snd_compProd_lift_eq_compProd_and_map_prodAssoc (μ : Kernel S T) (ν : Kernel (S × T) U)
    [IsSFiniteKernel μ] [IsSFiniteKernel ν] :
    let νhat : Kernel (S × T) (T × U) :=
      Kernel.deterministic (fun st : S × T ↦ st.2) measurable_snd ⊗ₖ Kernel.prodMkRight T ν
    let μhat : Kernel S (S × T) :=
      Kernel.deterministic id measurable_id ⊗ₖ Kernel.prodMkRight S μ
    let νhat' : Kernel (S × (S × T)) ((S × T) × U) :=
      Kernel.deterministic (fun x : S × (S × T) ↦ x.2) measurable_snd ⊗ₖ
        Kernel.prodMkLeft (S × (S × T)) ν
    let productHat : Kernel S (S × (T × U)) :=
      Kernel.deterministic id measurable_id ⊗ₖ Kernel.prodMkRight S (μ ⊗ₖ ν)
    ((μ ⊗ₖ νhat).snd = μ ⊗ₖ ν) ∧
      ((μhat ⊗ₖ νhat').snd = productHat.map MeasurableEquiv.prodAssoc.symm) := by
  dsimp only
  constructor
  · ext s A hA
    rw [Kernel.snd_apply' _ _ hA, Kernel.compProd_apply (measurable_snd hA),
      Kernel.compProd_apply hA]
    refine lintegral_congr fun t ↦ ?_
    rw [Kernel.compProd_apply (show MeasurableSet
      (Prod.mk t ⁻¹' (Prod.snd ⁻¹' A : Set (T × (T × U)))) from
        measurable_prodMk_left (show MeasurableSet (Prod.snd ⁻¹' A : Set (T × (T × U))) from
          measurable_snd hA))]
    have hm : Measurable fun b ↦ ν (s, t) (Prod.mk b ⁻¹' A) := measurable_measure_prodMk_left hA
    exact lintegral_dirac' t hm
  · ext s A hA
    have hA' : MeasurableSet (MeasurableEquiv.prodAssoc.symm ⁻¹' A) :=
      hA.preimage (MeasurableEquiv.measurable _)
    rw [Kernel.snd_apply' _ _ hA, Kernel.compProd_apply (measurable_snd hA),
      Kernel.map_apply' _ (MeasurableEquiv.measurable _) _ hA, Kernel.compProd_apply hA']
    have hφ : Measurable fun y : S × T ↦ ν y (Prod.mk y ⁻¹' A) :=
      Kernel.measurable_kernel_prodMk_left hA
    have h1 : ∀ y : S × T, (Kernel.deterministic (fun x : S × (S × T) ↦ x.2) measurable_snd ⊗ₖ
        Kernel.prodMkLeft (S × (S × T)) ν) (s, y) (Prod.mk y ⁻¹' (Prod.snd ⁻¹' A)) =
        ν y (Prod.mk y ⁻¹' A) := by
      intro y
      rw [Kernel.compProd_apply (show MeasurableSet
        (Prod.mk y ⁻¹' (Prod.snd ⁻¹' A : Set ((S × T) × ((S × T) × U)))) from
          measurable_prodMk_left (show MeasurableSet
            (Prod.snd ⁻¹' A : Set ((S × T) × ((S × T) × U))) from measurable_snd hA))]
      exact lintegral_dirac' y hφ
    refine (lintegral_congr h1).trans ?_
    refine (Kernel.lintegral_compProd _ _ _ hφ).trans ?_
    refine (lintegral_dirac' s (show Measurable fun s' ↦
      ∫⁻ t, ν (s', t) (Prod.mk (s', t) ⁻¹' A) ∂(μ s) from hφ.lintegral_prod_right')).trans ?_
    refine Eq.trans ?_ (lintegral_dirac' s (show Measurable fun s' ↦
      (μ ⊗ₖ ν) s (Prod.mk s' ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' A)) from
        measurable_measure_prodMk_left hA')).symm
    rw [Kernel.compProd_apply (measurable_prodMk_left hA')]
    rfl

/-- [kallenberg2021], Lemma 3.3 (v). For a second kernel independent of `s`, the associated positive
operators compose in the order of the book. -/
theorem _root_.ProbabilityTheory.Kernel.lintegral_snd_compProd_prodMkLeft (μ : Kernel S T) (ν : Kernel T U)
    [IsSFiniteKernel μ] [IsSFiniteKernel ν]
    (f : U → ℝ≥0∞) (hf : Measurable f) (s : S) :
    ∫⁻ u, f u ∂(((μ ⊗ₖ Kernel.prodMkLeft S ν).snd) s) =
      ∫⁻ t, (∫⁻ u, f u ∂(ν t)) ∂(μ s) := by
  rw [Kernel.lintegral_snd _ _ hf,
    Kernel.lintegral_compProd _ _ _ (f := fun bc : T × U ↦ f bc.2) (hf.comp measurable_snd)]
  rfl

end Lemma_3_3

section Theorem_3_4

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [StandardBorelSpace T]

/-- [kallenberg2021], Theorem 3.4 (i). A supporting measure is mutually absolutely continuous
with the first marginal, and its disintegration kernel is jointly σ-finite. -/
theorem _root_.MeasureTheory.Measure.exists_isJointlySigmaFinite_eq_compProd (ρ : Measure (S × T)) [SigmaFinite ρ] :
    ∃ ν : Measure S, ∃ μ : Kernel S T, SigmaFinite ν ∧
      (ν ≪ ρ.fst ∧ ρ.fst ≪ ν) ∧ IsSFiniteKernel μ ∧ IsJointlySigmaFinite μ ∧
      ρ = ν ⊗ₘ μ := by
  obtain ⟨f, hfpos, hfm, hfint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ one_ne_zero
  have hfm' : Measurable fun p ↦ (f p : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hfm
  have hfne : ∀ p, (f p : ℝ≥0∞) ≠ 0 := fun p ↦ by simpa using (hfpos p).ne'
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Measure (S × T), ρ' = ρ.withDensity fun p ↦ (f p : ℝ≥0∞) :=
    ⟨_, rfl⟩
  have : IsFiniteMeasure ρ' := by
    rw [hρ']
    exact isFiniteMeasure_withDensity (hfint.trans ENNReal.one_lt_top).ne
  have hac1 : ρ' ≪ ρ := hρ' ▸ withDensity_absolutelyContinuous _ _
  have hac2 : ρ ≪ ρ' := hρ' ▸
    withDensity_absolutelyContinuous' hfm'.aemeasurable (Eventually.of_forall hfne)
  have hρback : ρ'.withDensity (fun p ↦ ((f p : ℝ≥0∞))⁻¹) = ρ := by
    rw [hρ', ← withDensity_mul _ hfm'
      (show Measurable fun p : S × T ↦ ((f p : ℝ≥0∞))⁻¹ from hfm'.inv)]
    have : ((fun p ↦ (f p : ℝ≥0∞)) * fun p ↦ ((f p : ℝ≥0∞))⁻¹) = 1 := by
      funext p
      simp only [Pi.mul_apply, Pi.one_apply]
      exact ENNReal.mul_inv_cancel (hfne p) ENNReal.coe_ne_top
    rw [this, MeasureTheory.withDensity_one]
  rcases isEmpty_or_nonempty T with hT | hT
  · have hρ0 : ρ = 0 := Subsingleton.elim _ _
    refine ⟨0, 0, inferInstance, ⟨Measure.AbsolutelyContinuous.zero _, ?_⟩, inferInstance, ?_, ?_⟩
    · rw [hρ0]
      simp
    · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ one_pos, fun s ↦ by simp⟩
    · rw [hρ0]
      simp
  · let k : S → T → ℝ≥0∞ := fun s t ↦ ((f (s, t) : ℝ≥0∞))⁻¹
    have hkm : Measurable (Function.uncurry k) := hfm'.inv
    have : IsSFiniteKernel (ρ'.condKernel.withDensity k) :=
      Kernel.IsSFiniteKernel.withDensity _ (fun s t ↦ ENNReal.inv_ne_top.2 (hfne _))
    refine ⟨ρ'.fst, ρ'.condKernel.withDensity k, inferInstance, ⟨?_, ?_⟩, inferInstance, ?_, ?_⟩
    · exact hac1.map measurable_fst
    · exact hac2.map measurable_fst
    · refine ⟨fun p ↦ (f p : ℝ≥0∞), hfm', fun p ↦ by simpa using hfpos p, fun s ↦ ?_⟩
      beta_reduce
      rw [Kernel.lintegral_withDensity _ hkm _
        (show Measurable fun t ↦ (f (s, t) : ℝ≥0∞) from hfm'.comp measurable_prodMk_left)]
      have : ∀ t, k s t * (f (s, t) : ℝ≥0∞) = 1 := fun t ↦
        ENNReal.inv_mul_cancel (hfne _) ENNReal.coe_ne_top
      simp only [this, MeasureTheory.lintegral_const, measure_univ, one_mul]
      exact ENNReal.one_lt_top
    · rw [Measure.compProd_withDensity hkm, Measure.disintegrate]
      exact hρback.symm

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 3.4 (ii). Uniqueness up to normalization means equality almost
everywhere after multiplication by a measurable, everywhere finite and positive function of the
source point. Boundedness is compared with σ-finiteness of the actual first marginal. -/
theorem _root_.MeasureTheory.Measure.exists_ae_eq_smul_and_ae_lt_top_iff_sigmaFinite_fst (ρ : Measure (S × T)) [SigmaFinite ρ]
    (ν ν' : Measure S) (μ μ' : Kernel S T) (hν : SigmaFinite ν) (hν' : SigmaFinite ν')
    (hμ : IsJointlySigmaFinite μ) (hμ' : IsJointlySigmaFinite μ')
    (hνρ : ν ≪ ρ.fst ∧ ρ.fst ≪ ν) (hνρ' : ν' ≪ ρ.fst ∧ ρ.fst ≪ ν')
    (hρμ : ν ⊗ₘ μ = ρ) (hρμ' : ν' ⊗ₘ μ' = ρ) :
    (∃ c : S → ℝ≥0∞, Measurable c ∧ (∀ s, 0 < c s ∧ c s < ∞) ∧
      ∀ᵐ s ∂ν, μ' s = c s • μ s) ∧
    ((∀ᵐ s ∂ν, μ s Set.univ < ∞) ↔ SigmaFinite ρ.fst) := by
  have := hν
  have := hν'
  have hνν' : ν ≪ ν' := hνρ.1.trans hνρ'.2
  have hν'ν : ν' ≪ ν := hνρ'.1.trans hνρ.2
  by_cases hμs : IsSFiniteKernel μ
  swap
  · have hρ0 : ρ = 0 := by rw [← hρμ, Measure.compProd_of_not_isSFiniteKernel _ _ hμs]
    have hν0 : ν = 0 := Measure.absolutelyContinuous_zero_iff.1 (by simpa [hρ0] using hνρ.1)
    subst hν0
    refine ⟨⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩, by simp⟩, ?_⟩
    simp only [ae_zero, Filter.eventually_bot, true_iff, hρ0]
    infer_instance
  by_cases hμs' : IsSFiniteKernel μ'
  swap
  · have hρ0 : ρ = 0 := by rw [← hρμ', Measure.compProd_of_not_isSFiniteKernel _ _ hμs']
    have hν0 : ν = 0 := Measure.absolutelyContinuous_zero_iff.1 (by simpa [hρ0] using hνρ.1)
    subst hν0
    refine ⟨⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩, by simp⟩, ?_⟩
    simp only [ae_zero, Filter.eventually_bot, true_iff, hρ0]
    infer_instance
  constructor
  · -- the density of `ν'` with respect to `ν`
    let d : S → ℝ≥0∞ := ν'.rnDeriv ν
    have hdm : Measurable d := Measure.measurable_rnDeriv ν' ν
    let d₁ : S → ℝ≥0∞ := fun s ↦ ((d s).toNNReal : ℝ≥0∞)
    have hd₁m : Measurable d₁ := measurable_coe_nnreal_ennreal.comp hdm.ennreal_toNNReal
    have hdfin : ∀ᵐ s ∂ν, d s < ∞ := Measure.rnDeriv_lt_top ν' ν
    have hdpos : ∀ᵐ s ∂ν, 0 < d s := hνν'.ae_le (Measure.rnDeriv_pos hν'ν)
    have hdd₁ : d =ᵐ[ν] d₁ := hdfin.mono fun s hs ↦ (ENNReal.coe_toNNReal hs.ne).symm
    have hν'eq : ν.withDensity d₁ = ν' := by
      rw [← withDensity_congr_ae hdd₁]
      exact Measure.withDensity_rnDeriv_eq ν' ν hν'ν
    let k : S → T → ℝ≥0∞ := fun s _ ↦ d₁ s
    have hkm : Measurable (Function.uncurry k) := hd₁m.comp measurable_fst
    have : IsSFiniteKernel (μ'.withDensity k) :=
      Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.coe_ne_top
    have hcomp : ν ⊗ₘ μ = ν ⊗ₘ μ'.withDensity k := by
      rw [hρμ, Measure.compProd_withDensity hkm, ← Measure.withDensity_compProd hd₁m, hν'eq,
        hρμ']
    obtain ⟨f, hfm, hfpos, hfin⟩ := hμ
    have hae := Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_density f hfm hfpos hfin
      hcomp
    let c : S → ℝ≥0∞ := fun s ↦ if 0 < d s ∧ d s < ∞ then (d s)⁻¹ else 1
    refine ⟨c, ?_, fun s ↦ ?_, ?_⟩
    · exact Measurable.ite ((measurableSet_lt measurable_const hdm).inter
        (measurableSet_lt hdm measurable_const)) hdm.inv measurable_const
    · simp only [c]
      split_ifs with h
      · exact ⟨ENNReal.inv_pos.2 h.2.ne, ENNReal.inv_lt_top.2 h.1⟩
      · exact ⟨one_pos, ENNReal.one_lt_top⟩
    · filter_upwards [hae, hdfin, hdpos] with s hs hsfin hspos
      have hc : c s = (d s)⁻¹ := by
        simp only [c, hspos, hsfin, and_self, ↓reduceIte]
      rw [hc, hs, Kernel.withDensity_apply _ hkm]
      have hk : k s = fun _ ↦ d s := by
        funext t
        exact ENNReal.coe_toNNReal hsfin.ne
      rw [hk, withDensity_const, smul_smul, ENNReal.inv_mul_cancel hspos.ne' hsfin.ne, one_smul]
  · -- σ-finiteness of the first marginal
    have hfst : ρ.fst = ν.withDensity fun s ↦ μ s Set.univ := by
      ext A hA
      rw [Measure.fst_apply hA, withDensity_apply _ hA, ← hρμ, ← Set.prod_univ,
        Measure.compProd_apply_prod hA MeasurableSet.univ]
    constructor
    · intro h
      rw [hfst]
      exact SigmaFinite.withDensity_of_ne_top (h.mono fun s hs ↦ hs.ne)
    · intro h
      have hm : Measurable fun s ↦ μ s Set.univ := μ.measurable_coe MeasurableSet.univ
      let N : Set S := {s | μ s Set.univ = ∞}
      have hN : MeasurableSet N := hm (measurableSet_singleton ∞)
      have hNn : ∀ n, ν (N ∩ spanningSets ρ.fst n) = 0 := by
        intro n
        have hmeas := hN.inter (measurableSet_spanningSets ρ.fst n)
        have h1 : ρ.fst (N ∩ spanningSets ρ.fst n) < ∞ :=
          (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)
        have h1' : (ν.withDensity fun s ↦ μ s Set.univ) (N ∩ spanningSets ρ.fst n) < ∞ := by
          rw [← hfst]
          exact h1
        rw [withDensity_apply _ hmeas] at h1'
        have h2 : ∫⁻ _ in N ∩ spanningSets ρ.fst n, ∞ ∂ν ≤
            ∫⁻ s in N ∩ spanningSets ρ.fst n, μ s Set.univ ∂ν :=
          lintegral_mono_ae ((ae_restrict_mem hmeas).mono fun s hs ↦ le_of_eq hs.1.symm)
        rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ] at h2
        by_contra hne
        rw [ENNReal.top_mul hne] at h2
        exact (lt_of_le_of_lt h2 h1').ne rfl
      have hNsub : N ⊆ ⋃ n, N ∩ spanningSets ρ.fst n := by
        rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
      have hN0 : ν N = 0 := measure_mono_null hNsub (measure_iUnion_null hNn)
      rw [ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) hN0
      simpa [N, lt_top_iff_ne_top] using hs

/-- [kallenberg2021], Theorem 3.4 (iii), modified for an empty target. The supporting measure is
exactly the first marginal and the rows are probability measures. -/
theorem _root_.MeasureTheory.Measure.exists_isMarkovKernel_fst_compProd_eq (ρ : Measure (S × T)) [SigmaFinite ρ]
    [SigmaFinite ρ.fst] (hT : Nonempty T ∨ IsEmpty S) :
    ∃ μ : Kernel S T, IsMarkovKernel μ ∧ ρ.fst ⊗ₘ μ = ρ := by
  rcases hT with hT | hS
  · obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ.fst one_ne_zero
    have hgm' : Measurable fun s ↦ (g s : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
    have hhm : Measurable fun p : S × T ↦ (g p.1 : ℝ≥0∞) := hgm'.comp measurable_fst
    have hint : ∫⁻ p, (g p.1 : ℝ≥0∞) ∂ρ ≠ ∞ := by
      have : ∫⁻ p, (g p.1 : ℝ≥0∞) ∂ρ = ∫⁻ s, (g s : ℝ≥0∞) ∂ρ.fst := by
        rw [Measure.fst, lintegral_map hgm' measurable_fst]
      rw [this]
      exact (hgint.trans ENNReal.one_lt_top).ne
    have : IsFiniteMeasure (ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)) :=
      isFiniteMeasure_withDensity hint
    have hkm : Measurable fun s ↦ ((g s : ℝ≥0∞))⁻¹ := hgm'.inv
    have hρback : (ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)).withDensity
        (fun p ↦ ((g p.1 : ℝ≥0∞))⁻¹) = ρ := by
      rw [← withDensity_mul _ hhm
        (show Measurable fun p : S × T ↦ ((g p.1 : ℝ≥0∞))⁻¹ from hkm.comp measurable_fst)]
      have : ((fun p : S × T ↦ (g p.1 : ℝ≥0∞)) * fun p ↦ ((g p.1 : ℝ≥0∞))⁻¹) = 1 := by
        funext p
        simp only [Pi.mul_apply, Pi.one_apply]
        exact ENNReal.mul_inv_cancel (by simpa using (hgpos p.1).ne') ENNReal.coe_ne_top
      rw [this, MeasureTheory.withDensity_one]
    have hdis : ρ = ((ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)).fst.withDensity
        fun s ↦ ((g s : ℝ≥0∞))⁻¹) ⊗ₘ (ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)).condKernel := by
      rw [Measure.withDensity_compProd hkm, Measure.disintegrate]
      exact hρback.symm
    refine ⟨(ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)).condKernel, inferInstance, ?_⟩
    have hfst : ρ.fst = (ρ.withDensity fun p ↦ (g p.1 : ℝ≥0∞)).fst.withDensity
        fun s ↦ ((g s : ℝ≥0∞))⁻¹ := by
      conv_lhs => rw [hdis]
      exact Measure.fst_compProd _ _
    rw [hfst]
    exact hdis.symm
  · refine ⟨0, ⟨fun s ↦ isEmptyElim s⟩, ?_⟩
    exact Subsingleton.elim _ _

end Theorem_3_4

section Corollary_3_5

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [StandardBorelSpace T]

/-- [kallenberg2021], Corollary 3.5. Competitors and alternative maximal kernels range over
s-finite kernels; their joint σ-finiteness is a conclusion of the proof, not an assumption. -/
theorem _root_.MeasureTheory.Measure.exists_maximal_kernel_compProd_le (ν : Measure S) (ρ : Measure (S × T))
    [SigmaFinite ν] [SigmaFinite ρ] :
    let IsMaximal := fun κ : Kernel S T ↦ IsSFiniteKernel κ ∧ ν ⊗ₘ κ ≤ ρ ∧
      ∀ κ' : Kernel S T, IsSFiniteKernel κ' → ν ⊗ₘ κ' ≤ ρ →
        ∀ᵐ s ∂ν, κ' s ≤ κ s
    ∃ μ : Kernel S T, IsJointlySigmaFinite μ ∧ IsMaximal μ ∧
      ∀ μ' : Kernel S T, IsMaximal μ' → ∀ᵐ s ∂ν, μ' s = μ s := by
  dsimp only
  -- a finite measure equivalent to `ρ`
  obtain ⟨f, hfpos, hfm, hfint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ one_ne_zero
  have hfm' : Measurable fun p ↦ (f p : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hfm
  obtain ⟨ρh, hρh⟩ : ∃ m : Measure (S × T), m = ρ.withDensity fun p ↦ (f p : ℝ≥0∞) :=
    ⟨_, rfl⟩
  have : IsFiniteMeasure ρh := by
    rw [hρh]
    exact isFiniteMeasure_withDensity (hfint.trans ENNReal.one_lt_top).ne
  have hρac : ρ ≪ ρh := hρh ▸ withDensity_absolutelyContinuous' hfm'.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ by simpa using (hfpos p).ne')
  -- a set carrying the part of `ρh.fst` absolutely continuous with respect to `ν`
  have hsing := Measure.mutuallySingular_singularPart ρh.fst ν
  obtain ⟨G, hGm, hsG, hνG⟩ : ∃ G : Set S, MeasurableSet G ∧
      (ρh.fst.singularPart ν) G = 0 ∧ ν Gᶜ = 0 :=
    ⟨hsing.nullSet, hsing.measurableSet_nullSet, hsing.measure_nullSet,
      hsing.measure_compl_nullSet⟩
  have hGm' : MeasurableSet (Prod.fst ⁻¹' G : Set (S × T)) := measurable_fst hGm
  have hρ'ac : (ρ.restrict (Prod.fst ⁻¹' G)).fst ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_
    rw [Measure.fst_apply hA, Measure.restrict_apply
      (show MeasurableSet (Prod.fst ⁻¹' A : Set (S × T)) from measurable_fst hA),
      ← Set.preimage_inter]
    refine hρac ?_
    rw [← Measure.fst_apply (hA.inter hGm), Measure.haveLebesgueDecomposition_add ρh.fst ν,
      Measure.add_apply, measure_mono_null Set.inter_subset_right hsG, zero_add]
    exact withDensity_absolutelyContinuous _ _ (measure_mono_null Set.inter_subset_left hνA)
  -- disintegration of the restricted measure, then change of base measure to `ν`
  obtain ⟨ν', μ0, hν'σ, ⟨hν'ac, -⟩, hμ0s, hμ0j, hρ'eq⟩ :=
    MeasureTheory.Measure.exists_isJointlySigmaFinite_eq_compProd (ρ.restrict (Prod.fst ⁻¹' G))
  have := hν'σ
  have := hμ0s
  have hν'ν : ν' ≪ ν := hν'ac.trans hρ'ac
  let d : S → ℝ≥0∞ := ν'.rnDeriv ν
  have hdm : Measurable d := Measure.measurable_rnDeriv ν' ν
  let d₁ : S → ℝ≥0∞ := fun s ↦ ((d s).toNNReal : ℝ≥0∞)
  have hd₁m : Measurable d₁ := measurable_coe_nnreal_ennreal.comp hdm.ennreal_toNNReal
  have hdfin : ∀ᵐ s ∂ν, d s < ∞ := Measure.rnDeriv_lt_top ν' ν
  have hdd₁ : d =ᵐ[ν] d₁ := hdfin.mono fun s hs ↦ (ENNReal.coe_toNNReal hs.ne).symm
  have hν'eq : ν.withDensity d₁ = ν' := by
    rw [← withDensity_congr_ae hdd₁]
    exact Measure.withDensity_rnDeriv_eq ν' ν hν'ν
  let k : S → T → ℝ≥0∞ := fun s _ ↦ d₁ s
  have hkm : Measurable (Function.uncurry k) := hd₁m.comp measurable_fst
  have : IsSFiniteKernel (μ0.withDensity k) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.coe_ne_top
  have hdis : ν ⊗ₘ μ0.withDensity k = ρ.restrict (Prod.fst ⁻¹' G) := by
    rw [Measure.compProd_withDensity hkm, ← Measure.withDensity_compProd hd₁m, hν'eq]
    exact hρ'eq.symm
  have hjoint : IsJointlySigmaFinite (μ0.withDensity k) := by
    obtain ⟨f0, hf0m, hf0pos, hf0fin⟩ := hμ0j
    refine ⟨fun x ↦ f0 x * (1 + d₁ x.1)⁻¹,
      hf0m.mul (measurable_const.add (hd₁m.comp measurable_fst)).inv,
      fun x ↦ ENNReal.mul_pos (hf0pos x).ne'
        (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)),
      fun s ↦ ?_⟩
    show ∫⁻ t, f0 (s, t) * (1 + d₁ s)⁻¹ ∂(μ0.withDensity k s) < ∞
    rw [Kernel.lintegral_withDensity _ hkm _ (show Measurable fun t ↦ f0 (s, t) * (1 + d₁ s)⁻¹
      from (hf0m.comp measurable_prodMk_left).mul_const _)]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) (hf0fin s)
    calc k s t * (f0 (s, t) * (1 + d₁ s)⁻¹) = f0 (s, t) * (d₁ s * (1 + d₁ s)⁻¹) :=
          mul_left_comm _ _ _
      _ ≤ f0 (s, t) := mul_le_of_le_one_right' (by
          rw [← div_eq_mul_inv]
          exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self))
  have hmax : ∀ κ' : Kernel S T, IsSFiniteKernel κ' → ν ⊗ₘ κ' ≤ ρ →
      ∀ᵐ s ∂ν, κ' s ≤ (μ0.withDensity k) s := by
    intro κ' hκ' hle
    have hle' : ν ⊗ₘ κ' ≤ ν ⊗ₘ μ0.withDensity k := by
      rw [hdis]
      have hae : ∀ᵐ x ∂(ν ⊗ₘ κ'), x ∈ (Prod.fst ⁻¹' G : Set (S × T)) := by
        rw [Measure.ae_compProd_iff (p := fun x ↦ x ∈ (Prod.fst ⁻¹' G : Set (S × T))) hGm']
        exact (measure_eq_zero_iff_ae_notMem.1 hνG).mono fun s hs ↦
          Filter.Eventually.of_forall fun _ ↦ by simpa using hs
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact Measure.restrict_mono subset_rfl hle
    obtain ⟨fμ, hfμm, hfμpos, hfμfin⟩ := hjoint
    exact Kallenberg.Internal.Measure.ae_le_of_compProd_le_of_density fμ hfμm hfμpos hfμfin
      hle'
  refine ⟨μ0.withDensity k, hjoint,
    ⟨inferInstance, hdis.le.trans Measure.restrict_le_self, hmax⟩, fun μ' hμ' ↦ ?_⟩
  obtain ⟨hμ's, hμ'le, hμ'max⟩ := hμ'
  filter_upwards [hμ'max _ inferInstance (hdis.le.trans Measure.restrict_le_self),
    hmax μ' hμ's hμ'le] with s h1 h2
  exact le_antisymm h2 h1

end Corollary_3_5

section Corollary_3_6

variable {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [StandardBorelSpace T] [StandardBorelSpace U]

/-- [kallenberg2021], Corollary 3.6. Both directions of absolute continuity with every first
marginal are retained, and the resulting dependent kernel is jointly σ-finite. The kernels are
s-finite, as in the book's framework for σ-finite kernels (Lemma 3.2): Mathlib's `⊗ₖ` is `0`
otherwise, and joint σ-finiteness alone does not give s-finiteness in Lean. -/
theorem _root_.ProbabilityTheory.Kernel.exists_eq_compProd_of_equivalent_fst (ν : Kernel S T) (ρ : Kernel S (T × U))
    [IsSFiniteKernel ν] [IsSFiniteKernel ρ]
    (hν : IsJointlySigmaFinite ν) (hρ : IsJointlySigmaFinite ρ)
    (hνρ : ∀ s, ν s ≪ (ρ s).fst ∧ (ρ s).fst ≪ ν s) :
    ∃ μ : Kernel (S × T) U, IsSFiniteKernel μ ∧ IsJointlySigmaFinite μ ∧ ρ = ν ⊗ₖ μ := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have hρ0 : ρ = 0 := by
      ext s : 1
      exact Subsingleton.elim _ _
    have hν0 : ν = 0 := by
      ext s : 1
      exact Measure.absolutelyContinuous_zero_iff.1 (by simpa [hρ0] using (hνρ s).1)
    refine ⟨0, inferInstance, ⟨fun _ ↦ 1, measurable_const, fun _ ↦ one_pos, fun s ↦ by simp⟩,
      ?_⟩
    rw [hρ0, hν0, Kernel.compProd_zero_left]
  obtain ⟨g, hgm, hgpos, hgfin⟩ := hρ
  obtain ⟨k, hkm, hk0, hktop, hkfin⟩ :=
    Kallenberg.Internal.Measure.exists_density_isFiniteKernel g hgm hgpos hgfin
  obtain ⟨fν, hfνm, hfνpos, hfνfin⟩ := hν
  obtain ⟨j, hjm, hj0, hjtop, hjfin⟩ :=
    Kallenberg.Internal.Measure.exists_density_isFiniteKernel fν hfνm hfνpos hfνfin
  -- the first marginal of the tilted kernel has a density with respect to `ν`
  have hac : ∀ s, (ρ.withDensity k).fst s ≪ (ν.withDensity j) s := by
    intro s
    have hjs : Measurable (j s) := hjm.comp measurable_prodMk_left
    rw [Kernel.fst_apply, Kernel.withDensity_apply _ hkm, Kernel.withDensity_apply _ hjm]
    exact ((withDensity_absolutelyContinuous _ _).map measurable_fst).trans ((hνρ s).2.trans
      (withDensity_absolutelyContinuous' hjs.aemeasurable
        (Filter.Eventually.of_forall fun t ↦ hj0 s t)))
  have hrm : Measurable (Function.uncurry
      ((ρ.withDensity k).fst.rnDeriv (ν.withDensity j))) := Kernel.measurable_rnDeriv _ _
  let q : S → T → ℝ≥0∞ := fun s t ↦ j s t * (ρ.withDensity k).fst.rnDeriv (ν.withDensity j) s t
  have hqm : Measurable (Function.uncurry q) := hjm.mul hrm
  have hfstq : ∀ s, (ρ.withDensity k).fst s = (ν s).withDensity (q s) := by
    intro s
    have hjs : Measurable (j s) := hjm.comp measurable_prodMk_left
    have hrs : Measurable ((ρ.withDensity k).fst.rnDeriv (ν.withDensity j) s) :=
      hrm.comp measurable_prodMk_left
    rw [← Kernel.withDensity_rnDeriv_eq (hac s), Kernel.withDensity_apply _ hrm,
      Kernel.withDensity_apply _ hjm, ← withDensity_mul _ hjs hrs]
    rfl
  have hqfin : ∀ s, ∀ᵐ t ∂ν s, q s t < ∞ := by
    intro s
    have hqs : Measurable (q s) := hqm.comp measurable_prodMk_left
    refine ae_lt_top hqs ?_
    have := measure_ne_top ((ρ.withDensity k).fst s) Set.univ
    rwa [hfstq s, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  let q' : S → T → ℝ≥0∞ := fun s t ↦ if q s t < ∞ then q s t else 0
  have hq'm : Measurable (Function.uncurry q') :=
    Measurable.ite (measurableSet_lt hqm measurable_const) hqm measurable_const
  have hq'top : ∀ s t, q' s t ≠ ∞ := by
    intro s t
    simp only [q']
    split_ifs with h
    · exact h.ne
    · exact ENNReal.zero_ne_top
  have hfstEq : (ρ.withDensity k).fst = ν.withDensity q' := by
    ext s : 1
    rw [hfstq s, Kernel.withDensity_apply _ hq'm]
    refine withDensity_congr_ae ((hqfin s).mono fun t ht ↦ ?_)
    simp [q', ht]
  have : IsSFiniteKernel (ν.withDensity q') := Kernel.IsSFiniteKernel.withDensity _ hq'top
  -- the dependent kernel
  let kinv : S × T → U → ℝ≥0∞ := fun st u ↦ (k st.1 (st.2, u))⁻¹
  have hkinvm : Measurable (Function.uncurry kinv) :=
    (hkm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).inv
  have : IsSFiniteKernel ((Kernel.condKernel (ρ.withDensity k)).withDensity kinv) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.inv_ne_top.2 (hk0 _ _)
  let w : S × T → U → ℝ≥0∞ := fun st _ ↦ q' st.1 st.2
  have hwm : Measurable (Function.uncurry w) := hq'm.comp measurable_fst
  have : IsSFiniteKernel
      (((Kernel.condKernel (ρ.withDensity k)).withDensity kinv).withDensity w) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ hq'top _ _
  have h1 : ρ = (ρ.withDensity k).withDensity (fun s tu ↦ (k s tu)⁻¹) := by
    ext s : 1
    rw [Kernel.withDensity_apply _
        (show Measurable (Function.uncurry fun s tu ↦ (k s tu)⁻¹) from hkm.inv),
      Kallenberg.Internal.Measure.withDensity_withDensity_inv_apply hkm s (hk0 s) (hktop s)]
  have e2 : (ρ.withDensity k).fst ⊗ₖ (Kernel.condKernel (ρ.withDensity k)).withDensity kinv =
      ρ := by
    refine (Kernel.compProd_withDensity hkinvm).trans ?_
    simp only [Kernel.disintegrate]
    exact h1.symm
  have e3 : ν ⊗ₖ ((Kernel.condKernel (ρ.withDensity k)).withDensity kinv).withDensity w =
      (ν.withDensity q') ⊗ₖ (Kernel.condKernel (ρ.withDensity k)).withDensity kinv :=
    (Kernel.compProd_withDensity hwm).trans (Kernel.withDensity_compProd hq'm).symm
  refine ⟨((Kernel.condKernel (ρ.withDensity k)).withDensity kinv).withDensity w,
    inferInstance, ?_, ?_⟩
  · refine ⟨fun x ↦ k x.1.1 (x.1.2, x.2) * (1 + q' x.1.1 x.1.2)⁻¹, ?_, fun x ↦ ?_, fun st ↦ ?_⟩
    · exact (hkm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
        (measurable_const.add (hq'm.comp measurable_fst)).inv
    · exact ENNReal.mul_pos (hk0 _ _)
        (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hq'top _ _⟩))
    · have hk1 : Measurable fun u ↦ k st.1 (st.2, u) :=
        hkm.comp (show Measurable fun u : U ↦ (st.1, (st.2, u)) by fun_prop)
      have hg1 : Measurable fun u ↦ k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹ :=
        hk1.mul_const _
      have hg2 : Measurable fun u ↦ w st u * (k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹) :=
        hg1.const_mul _
      show ∫⁻ u, k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹
        ∂(((Kernel.condKernel (ρ.withDensity k)).withDensity kinv).withDensity w st) < ∞
      rw [Kernel.lintegral_withDensity _ hwm _ hg1, Kernel.lintegral_withDensity _ hkinvm _ hg2]
      have hpt : ∀ u, kinv st u * (w st u * (k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹)) =
          q' st.1 st.2 * (1 + q' st.1 st.2)⁻¹ := by
        intro u
        calc kinv st u * (w st u * (k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹))
            = w st u * (kinv st u * (k st.1 (st.2, u) * (1 + q' st.1 st.2)⁻¹)) :=
              mul_left_comm _ _ _
          _ = w st u * (1 + q' st.1 st.2)⁻¹ := by
              have hkk : kinv st u * k st.1 (st.2, u) = 1 :=
                ENNReal.inv_mul_cancel (hk0 _ _) (hktop _ _)
              rw [← mul_assoc (kinv st u), hkk, one_mul]
          _ = q' st.1 st.2 * (1 + q' st.1 st.2)⁻¹ := rfl
      simp only [hpt, MeasureTheory.lintegral_const, measure_univ, mul_one]
      refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
      rw [← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  · calc ρ = (ρ.withDensity k).fst ⊗ₖ (Kernel.condKernel (ρ.withDensity k)).withDensity kinv :=
          e2.symm
      _ = (ν.withDensity q') ⊗ₖ (Kernel.condKernel (ρ.withDensity k)).withDensity kinv := by
          rw [hfstEq]
      _ = _ := e3.symm

end Corollary_3_6

/-- Projective families in [kallenberg2021], Theorem 3.7: every listed marginal is mutually
absolutely continuous with its corresponding measure. -/
def HasEquivalentMarginals {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U]
    (μ1 : Measure S) (μ2 : Measure T) (μ3 : Measure U)
    (μ12 : Measure (S × T)) (μ13 : Measure (S × U)) (μ23 : Measure (T × U))
    (μ123 : Measure ((S × T) × U)) : Prop :=
  (μ1 ≪ μ12.fst ∧ μ12.fst ≪ μ1) ∧
  (μ2 ≪ μ12.snd ∧ μ12.snd ≪ μ2) ∧
  (μ1 ≪ μ13.fst ∧ μ13.fst ≪ μ1) ∧
  (μ3 ≪ μ13.snd ∧ μ13.snd ≪ μ3) ∧
  (μ2 ≪ μ23.fst ∧ μ23.fst ≪ μ2) ∧
  (μ3 ≪ μ23.snd ∧ μ23.snd ≪ μ3) ∧
  (μ12 ≪ μ123.fst ∧ μ123.fst ≪ μ12) ∧
  (μ13 ≪ μ123.map (fun stu ↦ (stu.1.1, stu.2)) ∧
    μ123.map (fun stu ↦ (stu.1.1, stu.2)) ≪ μ13) ∧
  (μ23 ≪ μ123.map (fun stu ↦ (stu.1.2, stu.2)) ∧
    μ123.map (fun stu ↦ (stu.1.2, stu.2)) ≪ μ23) ∧
  (μ1 ≪ μ123.map (fun stu ↦ stu.1.1) ∧ μ123.map (fun stu ↦ stu.1.1) ≪ μ1) ∧
  (μ2 ≪ μ123.map (fun stu ↦ stu.1.2) ∧ μ123.map (fun stu ↦ stu.1.2) ≪ μ2) ∧
  (μ3 ≪ μ123.map (fun stu ↦ stu.2) ∧ μ123.map (fun stu ↦ stu.2) ≪ μ3)

example {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] :
    HasEquivalentMarginals (0 : Measure S) (0 : Measure T) (0 : Measure U)
      (0 : Measure (S × T)) (0 : Measure (S × U)) (0 : Measure (T × U))
      (0 : Measure ((S × T) × U)) := by
  simp [HasEquivalentMarginals]

section Theorem_3_7

variable {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [StandardBorelSpace S] [StandardBorelSpace T]
  [StandardBorelSpace U]

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Theorem 3.7 (i). The support equivalences are stated directly for the
first marginals of the two intermediate disintegration kernels. -/
theorem HasEquivalentMarginals.ae_equivalent_fst_of_disintegration
    (μ1 : Measure S) (μ2 : Measure T) (μ3 : Measure U)
    (μ12 : Measure (S × T)) (μ13 : Measure (S × U)) (μ23 : Measure (T × U))
    (μ123 : Measure ((S × T) × U))
    (hSigma : SigmaFinite μ1 ∧ SigmaFinite μ2 ∧ SigmaFinite μ3 ∧ SigmaFinite μ12 ∧
      SigmaFinite μ13 ∧ SigmaFinite μ23 ∧ SigmaFinite μ123)
    (hproj : HasEquivalentMarginals μ1 μ2 μ3 μ12 μ13 μ23 μ123)
    (κ21 : Kernel S T) (κ12 : Kernel T S)
    (κ231 : Kernel S (T × U)) (κ132 : Kernel T (S × U))
    (hκ : IsJointlySigmaFinite κ21 ∧ IsJointlySigmaFinite κ12 ∧
      IsJointlySigmaFinite κ231 ∧ IsJointlySigmaFinite κ132)
    (h21 : μ1 ⊗ₘ κ21 = μ12)
    (h12 : (μ2 ⊗ₘ κ12).map Prod.swap = μ12)
    (h231 : (μ1 ⊗ₘ κ231).map MeasurableEquiv.prodAssoc.symm = μ123)
    (h132 : (μ2 ⊗ₘ κ132).map (fun tsu ↦ ((tsu.2.1, tsu.1), tsu.2.2)) = μ123) :
    (∀ᵐ s ∂μ1, κ21 s ≪ (κ231 s).fst ∧ (κ231 s).fst ≪ κ21 s) ∧
    (∀ᵐ t ∂μ2, κ12 t ≪ (κ132 t).fst ∧ (κ132 t).fst ≪ κ12 t) := by
  obtain ⟨h1σ, h2σ, -, h12σ, -, -, h123σ⟩ := hSigma
  obtain ⟨hc1, hc2, -, -, -, -, hc7, -⟩ := hproj
  obtain ⟨hκ21, hκ12, hκ231, hκ132⟩ := hκ
  have hz12 : μ123 = 0 → μ12 = 0 := fun h ↦
    Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc7.1)
  constructor
  · by_cases h0 : μ1 = 0
    · simp [h0]
    have hz1 : μ12 ≠ 0 := fun h ↦
      h0 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc1.1))
    have s21 : IsSFiniteKernel κ21 := by
      by_contra hn
      exact hz1 (by rw [← h21, Measure.compProd_of_not_isSFiniteKernel _ _ hn])
    have s231 : IsSFiniteKernel κ231 := by
      by_contra hn
      exact hz1 (hz12 (by
        rw [← h231, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero]))
    have hfst : μ123.fst = μ1 ⊗ₘ κ231.fst := by
      rw [← h231, Measure.fst, Measure.map_map measurable_fst (MeasurableEquiv.measurable _),
        ← Kallenberg.Internal.Measure.compProd_map_fst]
      rfl
    have hκe : ∃ κ' : Kernel S T, IsFiniteKernel κ' ∧ ∀ a, κ21 a ≪ κ' a ∧ κ' a ≪ κ21 a := by
      obtain ⟨f, hfm, hfpos, hfin⟩ := hκ21
      exact Kallenberg.Internal.Measure.exists_isFiniteKernel_equiv f hfm hfpos hfin
    have hηe : ∃ η' : Kernel S T, IsFiniteKernel η' ∧
        ∀ a, κ231.fst a ≪ η' a ∧ η' a ≪ κ231.fst a := by
      obtain ⟨g, hgm, hgpos, hgfin⟩ := hκ231
      exact Kallenberg.Internal.Measure.exists_isFiniteKernel_equiv_fst g hgm hgpos hgfin
    have hac1 : μ1 ⊗ₘ κ21 ≪ μ1 ⊗ₘ κ231.fst := by
      rw [h21, ← hfst]
      exact hc7.1
    have hac2 : μ1 ⊗ₘ κ231.fst ≪ μ1 ⊗ₘ κ21 := by
      rw [h21, ← hfst]
      exact hc7.2
    filter_upwards [Kallenberg.Internal.Measure.ae_absolutelyContinuous_of_compProd hκe hηe hac1,
      Kallenberg.Internal.Measure.ae_absolutelyContinuous_of_compProd hηe hκe hac2]
      with s h1 h2
    rw [Kernel.fst_apply] at h1 h2
    exact ⟨h1, h2⟩
  · by_cases h0 : μ2 = 0
    · simp [h0]
    have hz1 : μ12 ≠ 0 := fun h ↦
      h0 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc2.1))
    have s12 : IsSFiniteKernel κ12 := by
      by_contra hn
      exact hz1 (by rw [← h12, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
    have s132 : IsSFiniteKernel κ132 := by
      by_contra hn
      exact hz1 (hz12 (by
        rw [← h132, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero]))
    have hfst : μ123.fst = (μ2 ⊗ₘ κ132.fst).map Prod.swap := by
      rw [← h132, Measure.fst, Measure.map_map measurable_fst (by fun_prop),
        ← Kallenberg.Internal.Measure.compProd_map_fst,
        Measure.map_map measurable_swap (by fun_prop)]
      rfl
    have hsw : ∀ X : Measure (T × S), (X.map Prod.swap).map Prod.swap = X := fun X ↦ by
      rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    have hκe : ∃ κ' : Kernel T S, IsFiniteKernel κ' ∧ ∀ a, κ12 a ≪ κ' a ∧ κ' a ≪ κ12 a := by
      obtain ⟨f, hfm, hfpos, hfin⟩ := hκ12
      exact Kallenberg.Internal.Measure.exists_isFiniteKernel_equiv f hfm hfpos hfin
    have hηe : ∃ η' : Kernel T S, IsFiniteKernel η' ∧
        ∀ a, κ132.fst a ≪ η' a ∧ η' a ≪ κ132.fst a := by
      obtain ⟨g, hgm, hgpos, hgfin⟩ := hκ132
      exact Kallenberg.Internal.Measure.exists_isFiniteKernel_equiv_fst g hgm hgpos hgfin
    have hac1 : μ2 ⊗ₘ κ12 ≪ μ2 ⊗ₘ κ132.fst := by
      have := hc7.1.map measurable_swap
      rwa [← h12, hfst, hsw, hsw] at this
    have hac2 : μ2 ⊗ₘ κ132.fst ≪ μ2 ⊗ₘ κ12 := by
      have := hc7.2.map measurable_swap
      rwa [← h12, hfst, hsw, hsw] at this
    filter_upwards [Kallenberg.Internal.Measure.ae_absolutelyContinuous_of_compProd hκe hηe hac1,
      Kallenberg.Internal.Measure.ae_absolutelyContinuous_of_compProd hηe hκe hac2]
      with s h1 h2
    rw [Kernel.fst_apply] at h1 h2
    exact ⟨h1, h2⟩

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Theorem 3.7 (ii). The second iterated kernel is transported to `S × T`
in its defining equation, making the order convention and associativity explicit. -/
theorem HasEquivalentMarginals.ae_eq_of_iterated_disintegration
    (μ1 : Measure S) (μ2 : Measure T) (μ3 : Measure U)
    (μ12 : Measure (S × T)) (μ13 : Measure (S × U)) (μ23 : Measure (T × U))
    (μ123 : Measure ((S × T) × U))
    (hSigma : SigmaFinite μ1 ∧ SigmaFinite μ2 ∧ SigmaFinite μ3 ∧ SigmaFinite μ12 ∧
      SigmaFinite μ13 ∧ SigmaFinite μ23 ∧ SigmaFinite μ123)
    (hproj : HasEquivalentMarginals μ1 μ2 μ3 μ12 μ13 μ23 μ123)
    (κ21 : Kernel S T) (κ12 : Kernel T S) (κ312 : Kernel (S × T) U)
    (κ231 : Kernel S (T × U)) (κ132 : Kernel T (S × U))
    (κ321 κ312' : Kernel (S × T) U)
    (hκ : IsJointlySigmaFinite κ21 ∧ IsJointlySigmaFinite κ12 ∧
      IsJointlySigmaFinite κ312 ∧ IsJointlySigmaFinite κ231 ∧
      IsJointlySigmaFinite κ132 ∧ IsJointlySigmaFinite κ321 ∧
      IsJointlySigmaFinite κ312')
    (h21 : μ1 ⊗ₘ κ21 = μ12)
    (h12 : (μ2 ⊗ₘ κ12).map Prod.swap = μ12)
    (h312 : μ12 ⊗ₘ κ312 = μ123)
    (h231 : (μ1 ⊗ₘ κ231).map MeasurableEquiv.prodAssoc.symm = μ123)
    (h132 : (μ2 ⊗ₘ κ132).map (fun tsu ↦ ((tsu.2.1, tsu.1), tsu.2.2)) = μ123)
    (hiter1 : ∀ᵐ s ∂μ1, κ231 s = (κ21 ⊗ₖ κ321) s)
    (hiter2 : ∀ᵐ t ∂μ2, κ132 t =
      (κ12 ⊗ₖ κ312'.comap Prod.swap measurable_swap) t) :
    ∀ᵐ st ∂μ12, κ312 st = κ321 st ∧ κ312 st = κ312' st := by
  obtain ⟨h1σ, h2σ, -, h12σ, -, -, h123σ⟩ := hSigma
  obtain ⟨hc1, hc2, -, -, -, -, hc7, -⟩ := hproj
  obtain ⟨-, -, hκ312, -, -, -, -⟩ := hκ
  by_cases h0 : μ12 = 0
  · simp [h0]
  have hz : μ123 ≠ 0 := fun h ↦
    h0 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc7.1))
  have s21 : IsSFiniteKernel κ21 := by
    by_contra hn
    exact h0 (by rw [← h21, Measure.compProd_of_not_isSFiniteKernel _ _ hn])
  have s12 : IsSFiniteKernel κ12 := by
    by_contra hn
    exact h0 (by rw [← h12, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
  have s312 : IsSFiniteKernel κ312 := by
    by_contra hn
    exact hz (by rw [← h312, Measure.compProd_of_not_isSFiniteKernel _ _ hn])
  have s231 : IsSFiniteKernel κ231 := by
    by_contra hn
    exact hz (by rw [← h231, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
  have s132 : IsSFiniteKernel κ132 := by
    by_contra hn
    exact hz (by rw [← h132, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
  have s321 : IsSFiniteKernel κ321 := by
    by_contra hn
    apply hz
    rw [← h231, Measure.compProd_congr hiter1, Kernel.compProd_of_not_isSFiniteKernel_right _ _ hn,
      Measure.compProd_zero_right, Measure.map_zero]
  have s'' : IsSFiniteKernel (κ312'.comap Prod.swap measurable_swap) := by
    by_contra hn
    apply hz
    rw [← h132, Measure.compProd_congr hiter2,
      Kernel.compProd_of_not_isSFiniteKernel_right _ _ hn, Measure.compProd_zero_right,
      Measure.map_zero]
  have s312' : IsSFiniteKernel κ312' := by
    have e : κ312' = (κ312'.comap Prod.swap measurable_swap).comap Prod.swap measurable_swap := by
      ext x : 1
      rfl
    rw [e]
    infer_instance
  have hA : μ12 ⊗ₘ κ321 = μ123 := by
    rw [← h231, Measure.compProd_congr hiter1, Measure.compProd_assoc, h21]
  have hB : μ12 ⊗ₘ κ312' = μ123 := by
    rw [← h132, Measure.compProd_congr hiter2, ← Measure.compProd_assoc',
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), ← h12,
      ← Kallenberg.Internal.Measure.compProd_comap_swap_map]
    rfl
  obtain ⟨f, hfm, hfpos, hfin⟩ := hκ312
  have hu1 := Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_density f hfm hfpos hfin
    (h312.trans hA.symm)
  have hu2 := Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_density f hfm hfpos hfin
    (h312.trans hB.symm)
  filter_upwards [hu1, hu2] with st h1 h2
  exact ⟨h1, h2⟩

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 3.7 (iii). Composition retains `T` through `κ312'`; the
reversed-coordinate construction in `hiter2` avoids any commutativity assertion. -/
theorem HasEquivalentMarginals.ae_eq_snd_compProd_of_disintegration
    (μ1 : Measure S) (μ2 : Measure T) (μ3 : Measure U)
    (μ12 : Measure (S × T)) (μ13 : Measure (S × U)) (μ23 : Measure (T × U))
    (μ123 : Measure ((S × T) × U))
    (hSigma : SigmaFinite μ1 ∧ SigmaFinite μ2 ∧ SigmaFinite μ3 ∧ SigmaFinite μ12 ∧
      SigmaFinite μ13 ∧ SigmaFinite μ23 ∧ SigmaFinite μ123)
    (hproj : HasEquivalentMarginals μ1 μ2 μ3 μ12 μ13 μ23 μ123)
    (κ21 : Kernel S T) (κ12 : Kernel T S) (κ31 : Kernel S U)
    (κ312 : Kernel (S × T) U) (κ231 : Kernel S (T × U))
    (κ132 : Kernel T (S × U)) (κ321 κ312' : Kernel (S × T) U)
    (hκ : IsJointlySigmaFinite κ21 ∧ IsJointlySigmaFinite κ12 ∧
      IsJointlySigmaFinite κ31 ∧ IsJointlySigmaFinite κ312 ∧
      IsJointlySigmaFinite κ231 ∧ IsJointlySigmaFinite κ132 ∧
      IsJointlySigmaFinite κ321 ∧ IsJointlySigmaFinite κ312')
    (h21 : μ1 ⊗ₘ κ21 = μ12)
    (h12 : (μ2 ⊗ₘ κ12).map Prod.swap = μ12)
    (h31 : μ1 ⊗ₘ κ31 = μ13)
    (h312 : μ12 ⊗ₘ κ312 = μ123)
    (h231 : (μ1 ⊗ₘ κ231).map MeasurableEquiv.prodAssoc.symm = μ123)
    (h132 : (μ2 ⊗ₘ κ132).map (fun tsu ↦ ((tsu.2.1, tsu.1), tsu.2.2)) = μ123)
    (hiter1 : ∀ᵐ s ∂μ1, κ231 s = (κ21 ⊗ₖ κ321) s)
    (hiter2 : ∀ᵐ t ∂μ2, κ132 t =
      (κ12 ⊗ₖ κ312'.comap Prod.swap measurable_swap) t)
    (hμ13 : μ13 = μ123.map (fun stu ↦ (stu.1.1, stu.2))) :
    ∀ᵐ s ∂μ1, κ31 s = ((κ21 ⊗ₖ κ312').snd) s := by
  obtain ⟨h1σ, h2σ, -, h12σ, h13σ, -, h123σ⟩ := hSigma
  obtain ⟨hc1, hc2, hc3, -, -, -, hc7, -⟩ := hproj
  obtain ⟨-, -, hκ31, -⟩ := hκ
  by_cases h0 : μ1 = 0
  · simp [h0]
  have hz12 : μ12 ≠ 0 := fun h ↦
    h0 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc1.1))
  have hz13 : μ13 ≠ 0 := fun h ↦
    h0 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc3.1))
  have hz : μ123 ≠ 0 := fun h ↦
    hz12 (Measure.absolutelyContinuous_zero_iff.1 (by simpa [h] using hc7.1))
  have s21 : IsSFiniteKernel κ21 := by
    by_contra hn
    exact hz12 (by rw [← h21, Measure.compProd_of_not_isSFiniteKernel _ _ hn])
  have s12 : IsSFiniteKernel κ12 := by
    by_contra hn
    exact hz12 (by rw [← h12, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
  have s31 : IsSFiniteKernel κ31 := by
    by_contra hn
    exact hz13 (by rw [← h31, Measure.compProd_of_not_isSFiniteKernel _ _ hn])
  have s132 : IsSFiniteKernel κ132 := by
    by_contra hn
    exact hz (by rw [← h132, Measure.compProd_of_not_isSFiniteKernel _ _ hn, Measure.map_zero])
  have s'' : IsSFiniteKernel (κ312'.comap Prod.swap measurable_swap) := by
    by_contra hn
    apply hz
    rw [← h132, Measure.compProd_congr hiter2,
      Kernel.compProd_of_not_isSFiniteKernel_right _ _ hn, Measure.compProd_zero_right,
      Measure.map_zero]
  have s312' : IsSFiniteKernel κ312' := by
    have e : κ312' = (κ312'.comap Prod.swap measurable_swap).comap Prod.swap measurable_swap := by
      ext x : 1
      rfl
    rw [e]
    infer_instance
  have hB : μ12 ⊗ₘ κ312' = μ123 := by
    rw [← h132, Measure.compProd_congr hiter2, ← Measure.compProd_assoc',
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), ← h12,
      ← Kallenberg.Internal.Measure.compProd_comap_swap_map]
    rfl
  have heq : μ1 ⊗ₘ κ31 = μ1 ⊗ₘ (κ21 ⊗ₖ κ312').snd := by
    rw [h31, hμ13, ← hB, ← h21, ← Measure.compProd_assoc,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
      ← Kallenberg.Internal.Measure.compProd_map_snd]
    rfl
  obtain ⟨f, hfm, hfpos, hfin⟩ := hκ31
  exact Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_density f hfm hfpos hfin heq

end Theorem_3_7

end Kallenberg
