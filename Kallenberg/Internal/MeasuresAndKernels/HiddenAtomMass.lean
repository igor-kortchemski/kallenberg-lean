/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Kallenberg.Invariance.Disintegration
import Mathlib.Analysis.Real.Cardinality

/-! # Auxiliary results: A measurable family of measures with a hidden atom mass

Lemmas for the proofs of the statements of `Kallenberg.Counterexamples.Disintegration`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped Classical ENNReal NNReal

namespace Kallenberg.Internal.MeasuresAndKernels

private structure Params where
  x : ℝ
  y : ℕ → ℝ
  b : Bool
  h : ∀ n, 0 < |y n - x| ∧ |y n - x| < (2⁻¹ : ℝ) ^ n

private noncomputable def A (s : Params) : Measure ℝ :=
  Measure.dirac s.x + Measure.sum (fun n => ((2⁻¹ : ℝ≥0∞) ^ n) • Measure.dirac (s.y n))

private noncomputable def H (s : Params) : Measure ℝ :=
  (if s.b then (2 : ℝ≥0∞) else 1) • Measure.dirac s.x +
    Measure.sum (fun n => Measure.dirac (s.y n))

private def genSet : Set (Set Params) :=
  { B | (∃ t : Set ℝ, MeasurableSet t ∧ B = (fun s : Params => s.x) ⁻¹' t) ∨
        (∃ (n : ℕ) (t : Set ℝ), MeasurableSet t ∧ B = (fun s : Params => s.y n) ⁻¹' t) ∨
        (∃ (t : Set ℝ) (E : Set ℝ≥0∞), MeasurableSet t ∧ MeasurableSet E ∧
          B = (fun s : Params => H s t) ⁻¹' E) }

@[instance_reducible]
private def hiddenAtomMassMeasurableSpace : MeasurableSpace Params :=
  MeasurableSpace.generateFrom genSet

attribute [local instance] hiddenAtomMassMeasurableSpace

private lemma measurable_x : Measurable (fun s : Params => s.x) := by
  intro t ht
  exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨t, ht, rfl⟩)

private lemma measurable_y (n : ℕ) : Measurable (fun s : Params => s.y n) := by
  intro t ht
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr (Or.inl ⟨n, t, ht, rfl⟩))

private lemma measurable_H {t : Set ℝ} (ht : MeasurableSet t) :
    Measurable (fun s : Params => H s t) := by
  intro E hE
  exact MeasurableSpace.measurableSet_generateFrom
    (Or.inr (Or.inr ⟨t, E, ht, hE, rfl⟩))

private lemma A_apply (s : Params) {t : Set ℝ} (ht : MeasurableSet t) :
    A s t = (if s.x ∈ t then (1 : ℝ≥0∞) else 0) +
      ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n) * (if s.y n ∈ t then 1 else 0) := by
  simp only [A, Measure.add_apply, Measure.sum_apply _ ht, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]

private lemma H_apply (s : Params) {t : Set ℝ} (ht : MeasurableSet t) :
    H s t = (if s.b then (2 : ℝ≥0∞) else 1) * (if s.x ∈ t then 1 else 0) +
      ∑' n, (if s.y n ∈ t then 1 else 0) := by
  simp only [H, Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ ht,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul]

private lemma measurable_A : Measurable A := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [A_apply _ ht]
  have hx : Measurable (fun s : Params => if s.x ∈ t then (1 : ℝ≥0∞) else 0) :=
    (Measurable.indicator measurable_const ht).comp measurable_x
  have hy : ∀ n, Measurable (fun s : Params => ((2⁻¹ : ℝ≥0∞) ^ n) * (if s.y n ∈ t then 1 else 0)) := by
    intro n
    exact measurable_const.mul ((Measurable.indicator measurable_const ht).comp (measurable_y n))
  exact hx.add (Measurable.tsum hy)

private lemma measurable_H_kernel : Measurable H :=
  Measure.measurable_of_measurable_coe _ fun t ht => measurable_H (t := t) ht

private noncomputable def kernA : Kernel Params ℝ := ⟨A, measurable_A⟩
private noncomputable def kernH : Kernel Params ℝ := ⟨H, measurable_H_kernel⟩
private noncomputable def liftReal (t : ℝ) : ℝ × Unit := (t, ())
private lemma measurable_liftReal : Measurable liftReal := measurable_id.prodMk measurable_const

private noncomputable def kernLiftA : Kernel Params (ℝ × Unit) := kernA.map liftReal
private noncomputable def kernLiftH : Kernel Params (ℝ × Unit) := kernH.map liftReal

private lemma fst_map_liftReal (μ : Measure ℝ) : (μ.map liftReal).fst = μ := by
  change (μ.map (fun t : ℝ => (id t, ()))).fst = μ
  rw [Measure.fst_map_prodMk measurable_id measurable_const, Measure.map_id]

private lemma kernLiftA_apply (s : Params) : kernLiftA s = (A s).map liftReal := by
  rw [kernLiftA, Kernel.map_apply _ measurable_liftReal, kernA]
  rfl

private lemma kernLiftH_apply (s : Params) : kernLiftH s = (H s).map liftReal := by
  rw [kernLiftH, Kernel.map_apply _ measurable_liftReal, kernH]
  rfl

private instance hiddenAtomMassIsFiniteKernelA : IsFiniteKernel kernA := by
  refine ⟨⟨3, by norm_num, fun s => ?_⟩⟩
  change A s Set.univ ≤ 3
  rw [A_apply s MeasurableSet.univ]
  simp only [Set.mem_univ, ite_true, mul_one]
  rw [ENNReal.tsum_geometric_two]
  norm_num

private lemma isJointlySigmaFinite_of_isFiniteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] : IsJointlySigmaFinite κ := by
  refine ⟨fun _ => 1, measurable_const, fun _ => zero_lt_one, fun a => ?_⟩
  rw [lintegral_one]
  exact (measure_le_bound κ a Set.univ).trans_lt (Kernel.bound_lt_top κ)

private lemma isJointlySigmaFinite_kernA : IsJointlySigmaFinite kernA :=
  isJointlySigmaFinite_of_isFiniteKernel kernA

private noncomputable def hDensity (s : Params) (t : ℝ) : ℝ≥0∞ :=
  if t = s.x then 1 else ENNReal.ofReal |t - s.x|

private lemma measurable_hDensity :
    Measurable (fun p : Params × ℝ => hDensity p.1 p.2) := by
  have hdiff : Measurable (fun p : Params × ℝ => p.2 - p.1.x) :=
    measurable_snd.sub (measurable_x.comp measurable_fst)
  have hof : Measurable (fun p : Params × ℝ => ENNReal.ofReal |p.2 - p.1.x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hdiff)
  have hset : MeasurableSet {p : Params × ℝ | p.2 = p.1.x} := by
    have : {p : Params × ℝ | p.2 = p.1.x} = (fun p : Params × ℝ => p.2 - p.1.x) ⁻¹' {0} := by
      ext p
      simp [sub_eq_zero]
    rw [this]
    exact hdiff (MeasurableSet.singleton 0)
  have hite : Measurable (fun p : Params × ℝ =>
      if p.2 = p.1.x then (1 : ℝ≥0∞) else ENNReal.ofReal |p.2 - p.1.x|) :=
    Measurable.ite hset measurable_const hof
  simpa only [hDensity] using hite

private lemma hDensity_pos (p : Params × ℝ) : 0 < hDensity p.1 p.2 := by
  unfold hDensity
  split_ifs with h
  · exact zero_lt_one
  · exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr h))

private lemma hDensity_self (s : Params) : hDensity s s.x = 1 := by
  simp [hDensity]

private lemma hDensity_y (s : Params) (n : ℕ) :
    hDensity s (s.y n) = ENNReal.ofReal |s.y n - s.x| := by
  have hne : s.y n ≠ s.x := by
    intro h
    have hpos := (s.h n).1
    rw [h, sub_self, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  simp [hDensity, hne]

private lemma lintegral_hDensity_H_le (s : Params) :
    ∫⁻ t, hDensity s t ∂(H s) ≤ 4 := by
  have hcalc : ∫⁻ t, hDensity s t ∂(H s) =
      (if s.b then (2 : ℝ≥0∞) else 1) * hDensity s s.x +
        ∑' n, hDensity s (s.y n) := by
    rw [H, lintegral_add_measure, lintegral_smul_measure, lintegral_sum_measure]
    simp only [lintegral_dirac, smul_eq_mul]
  rw [hcalc, hDensity_self]
  simp_rw [hDensity_y]
  have hc : (if s.b then (2 : ℝ≥0∞) else 1) ≤ 2 := by cases s.b <;> simp
  have hterm (n : ℕ) : ENNReal.ofReal |s.y n - s.x| ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    calc ENNReal.ofReal |s.y n - s.x|
        ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := ENNReal.ofReal_le_ofReal (s.h n).2.le
      _ = (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [show (2⁻¹ : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
  have hsum : (∑' n : ℕ, ENNReal.ofReal |s.y n - s.x|) ≤ (2 : ℝ≥0∞) := by
    calc (∑' n : ℕ, ENNReal.ofReal |s.y n - s.x|)
        ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum hterm
      _ = 2 := ENNReal.tsum_geometric_two
  calc (if s.b then (2 : ℝ≥0∞) else 1) * 1 + ∑' n, ENNReal.ofReal |s.y n - s.x|
      = (if s.b then (2 : ℝ≥0∞) else 1) + ∑' n, ENNReal.ofReal |s.y n - s.x| := by rw [mul_one]
    _ ≤ 2 + 2 := add_le_add hc hsum
    _ = 4 := by norm_num

private lemma isJointlySigmaFinite_kernH : IsJointlySigmaFinite kernH := by
  refine ⟨fun p : Params × ℝ => hDensity p.1 p.2, measurable_hDensity, hDensity_pos, fun s => ?_⟩
  change ∫⁻ t, hDensity s t ∂(H s) < ∞
  exact (lintegral_hDensity_H_le s).trans_lt (by norm_num)

private lemma isJointlySigmaFinite_kernLiftH : IsJointlySigmaFinite kernLiftH := by
  refine ⟨fun p : Params × (ℝ × Unit) => hDensity p.1 p.2.1, ?_, ?_, fun s => ?_⟩
  · exact measurable_hDensity.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · intro p
    exact hDensity_pos (p.1, p.2.1)
  · simp only [kernLiftH_apply]
    rw [lintegral_map (μ := H s) (f := fun t : ℝ × Unit => hDensity s t.1) (g := liftReal)
      (measurable_hDensity.comp (measurable_const.prodMk measurable_fst)) measurable_liftReal]
    simp only [liftReal]
    exact (lintegral_hDensity_H_le s).trans_lt (by norm_num)

private instance hiddenAtomMassIsFiniteKernelLiftA : IsFiniteKernel kernLiftA :=
  IsFiniteKernel.map kernA liftReal

private lemma isJointlySigmaFinite_kernLiftA : IsJointlySigmaFinite kernLiftA :=
  isJointlySigmaFinite_of_isFiniteKernel kernLiftA

private lemma A_singleton (s : Params) : A s {s.x} = 1 := by
  rw [A_apply s (MeasurableSet.singleton s.x)]
  have hy : ∀ n, s.y n ∉ ({s.x} : Set ℝ) := by
    intro n hn
    have hne : s.y n ≠ s.x := by
      intro h
      have hpos := (s.h n).1
      rw [h, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    exact hne (Set.mem_singleton_iff.mp hn)
  simp [hy]

private lemma H_singleton (s : Params) : H s {s.x} = if s.b then (2 : ℝ≥0∞) else 1 := by
  rw [H_apply s (MeasurableSet.singleton s.x)]
  have hy : ∀ n, s.y n ∉ ({s.x} : Set ℝ) := by
    intro n hn
    have hne : s.y n ≠ s.x := by
      intro h
      have hpos := (s.h n).1
      rw [h, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    exact hne (Set.mem_singleton_iff.mp hn)
  simp [hy]

private lemma A_absolutelyContinuous_H (s : Params) : A s ≪ H s := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hHt => ?_
  rw [H_apply s ht] at hHt
  have h1 := (add_eq_zero.mp hHt).1
  have h2 := (add_eq_zero.mp hHt).2
  have hx : s.x ∉ t := by
    intro hx
    have hcoef : (if s.b then (2 : ℝ≥0∞) else 1) = 0 := by
      simpa [hx] using h1
    split_ifs at hcoef <;> norm_num at hcoef
  have hy : ∀ n, s.y n ∉ t := by
    intro n hn
    rw [ENNReal.tsum_eq_zero] at h2
    have h := h2 n
    simp [hn] at h
  rw [A_apply s ht]
  simp [hx, hy]

private lemma H_absolutelyContinuous_A (s : Params) : H s ≪ A s := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hAt => ?_
  rw [A_apply s ht] at hAt
  have h1 := (add_eq_zero.mp hAt).1
  have h2 := (add_eq_zero.mp hAt).2
  have hx : s.x ∉ t := by
    intro hx
    simp [hx] at h1
  have hy : ∀ n, s.y n ∉ t := by
    intro n hn
    rw [ENNReal.tsum_eq_zero] at h2
    have h := h2 n
    have hc : ((2⁻¹ : ℝ≥0∞) ^ n) ≠ 0 := ENNReal.pow_ne_zero (by norm_num) n
    have : (if s.y n ∈ t then (1 : ℝ≥0∞) else 0) = 0 := by
      by_contra hne
      have h1' : ((2⁻¹ : ℝ≥0∞) ^ n) * (if s.y n ∈ t then 1 else 0) ≠ 0 :=
        mul_ne_zero hc hne
      exact h1' h
    simp [hn] at this
  rw [H_apply s ht]
  simp [hx, hy]

private lemma exists_not_mem_of_countable {C : Set ℝ} (hC : C.Countable) : ∃ x : ℝ, x ∉ C := by
  by_contra h
  have hCuniv : C = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, hx⟩
  rw [hCuniv] at hC
  exact Cardinal.not_countable_real hC

private lemma tsum_ite_mem_eq_top_of_pair_mem {B : Set ℝ} {y : ℕ → ℝ} {m : ℕ}
    (h : ∀ k, y (Nat.pair m k) ∈ B) :
    (∑' n : ℕ, (if y n ∈ B then (1 : ℝ≥0∞) else 0)) = ∞ := by
  have hinj : Function.Injective (fun k : ℕ => Nat.pair m k) := by
    intro k l hkl
    have := congrArg Nat.unpair hkl
    simpa using this
  have hle : (∑' k : ℕ, (if y (Nat.pair m k) ∈ B then (1 : ℝ≥0∞) else 0)) ≤
      ∑' n : ℕ, (if y n ∈ B then (1 : ℝ≥0∞) else 0) :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj (fun n => if y n ∈ B then (1 : ℝ≥0∞) else 0)
  have hconst : (∑' k : ℕ, (if y (Nat.pair m k) ∈ B then (1 : ℝ≥0∞) else 0)) = ∞ := by
    calc (∑' k : ℕ, (if y (Nat.pair m k) ∈ B then (1 : ℝ≥0∞) else 0))
        = ∑' _ : ℕ, (1 : ℝ≥0∞) := by simp [h]
      _ = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  rw [hconst] at hle
  exact le_antisymm le_top hle

private lemma H_true_eq_H_false_on (x : ℝ) (y : ℕ → ℝ)
    (hS : ∀ n, 0 < |y n - x| ∧ |y n - x| < (2⁻¹ : ℝ) ^ n)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hinf : x ∈ B → (∑' n : ℕ, (if y n ∈ B then (1 : ℝ≥0∞) else 0)) = ∞) :
    H ⟨x, y, true, hS⟩ B = H ⟨x, y, false, hS⟩ B := by
  by_cases hx : x ∈ B
  · have htop := hinf hx
    rw [H_apply _ hB, H_apply _ hB]
    simp [htop, hx]
  · rw [H_apply _ hB, H_apply _ hB]
    simp [hx]

private lemma not_measurableSet_b : ¬ MeasurableSet {s : Params | s.b = true} := by
  intro hmeas
  obtain ⟨D, hDC, hDc, hDmeas⟩ :=
    Kallenberg.Internal.Measure.exists_countable_subset_measurableSet_generateFrom hmeas
  obtain ⟨e, he⟩ := (hDc.insert (Set.univ : Set Params)).exists_eq_range (Set.insert_nonempty _ _)
  classical
  let extractB : Set Params → Set ℝ := fun t =>
    if h : ∃ (B : Set ℝ) (E : Set ℝ≥0∞), MeasurableSet B ∧ MeasurableSet E ∧
        t = (fun s : Params => H s B) ⁻¹' E then
      Classical.choose h
    else ∅
  let Bseq : ℕ → Set ℝ := fun n => extractB (e n)
  have hBseq_meas : ∀ n, MeasurableSet (Bseq n) := by
    intro n
    dsimp [Bseq, extractB]
    split_ifs with h
    · obtain ⟨hB', _, _⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact hB'
    · exact MeasurableSet.empty
  have hBseq_spec : ∀ {t : Set Params} {B : Set ℝ} {E : Set ℝ≥0∞},
      MeasurableSet B → MeasurableSet E → t = (fun s : Params => H s B) ⁻¹' E →
      ∃ E' : Set ℝ≥0∞, MeasurableSet E' ∧
        t = (fun s : Params => H s (extractB t)) ⁻¹' E' := by
    intro t B E hB hE ht
    have h : ∃ (B' : Set ℝ) (E' : Set ℝ≥0∞), MeasurableSet B' ∧ MeasurableSet E' ∧
        t = (fun s : Params => H s B') ⁻¹' E' := ⟨B, E, hB, hE, ht⟩
    dsimp [extractB]
    rw [dite_eq_left h]
    obtain ⟨hB', hE', ht'⟩ := Classical.choose_spec (Classical.choose_spec h)
    exact ⟨Classical.choose (Classical.choose_spec h), hE', ht'⟩
  have hDense : ∀ n, ∃ D : Set ℝ, D.Countable ∧ D ⊆ Bseq n ∧ Bseq n ⊆ closure D :=
    fun n => TopologicalSpace.exists_countable_dense_subset (Bseq n)
  choose Dseq hDseq using hDense
  have hDseq_count : ∀ n, (Dseq n).Countable := fun n => (hDseq n).1
  have hDseq_sub : ∀ n, Dseq n ⊆ Bseq n := fun n => (hDseq n).2.1
  have hDseq_dense : ∀ n, Bseq n ⊆ closure (Dseq n) := fun n => (hDseq n).2.2
  have hU_count : (⋃ n, Dseq n).Countable := Set.countable_iUnion hDseq_count
  obtain ⟨x, hxU⟩ := exists_not_mem_of_countable hU_count
  have hx_not_mem_D : ∀ n, x ∉ Dseq n := fun n h => hxU (Set.mem_iUnion.mpr ⟨n, h⟩)
  have hy_exists : ∀ n : ℕ, ∃ z : ℝ, 0 < |z - x| ∧ |z - x| < (2⁻¹ : ℝ) ^ n ∧
      (x ∈ Bseq (Nat.unpair n).1 → z ∈ Bseq (Nat.unpair n).1) := by
    intro n
    by_cases h : x ∈ Bseq (Nat.unpair n).1
    · have hx_cl : x ∈ closure (Dseq (Nat.unpair n).1) := hDseq_dense _ h
      obtain ⟨z, hzD, hdist⟩ := Metric.mem_closure_iff.mp hx_cl ((2⁻¹ : ℝ) ^ n) (by positivity)
      have hz_ne : z ≠ x := fun hzx => hx_not_mem_D _ (hzx ▸ hzD)
      have hzx_abs : |z - x| < (2⁻¹ : ℝ) ^ n := by
        rw [abs_sub_comm]
        exact hdist
      exact ⟨z, abs_pos.mpr (sub_ne_zero.mpr hz_ne), hzx_abs, fun _ => hDseq_sub _ hzD⟩
    · refine ⟨x + (2⁻¹ : ℝ) ^ (n + 1), ?_, ?_, fun hx => absurd hx h⟩
      · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        positivity
      · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
  choose y hy using hy_exists
  have hy_pos : ∀ n, 0 < |y n - x| := fun n => (hy n).1
  have hy_lt : ∀ n, |y n - x| < (2⁻¹ : ℝ) ^ n := fun n => (hy n).2.1
  have hy_mem : ∀ n, x ∈ Bseq (Nat.unpair n).1 → y n ∈ Bseq (Nat.unpair n).1 := fun n => (hy n).2.2
  have hS : ∀ n, 0 < |y n - x| ∧ |y n - x| < (2⁻¹ : ℝ) ^ n := fun n => ⟨hy_pos n, hy_lt n⟩
  let s_true : Params := ⟨x, y, true, hS⟩
  let s_false : Params := ⟨x, y, false, hS⟩
  have hagree : ∀ t ∈ D, s_true ∈ t ↔ s_false ∈ t := by
    intro t htD
    have htg := hDC htD
    rcases htg with ⟨B, hB, rfl⟩ | ⟨k, B, hB, rfl⟩ | ⟨B, E, hB, hE, rfl⟩
    · simp [s_true, s_false]
    · simp [s_true, s_false]
    · have ht_range : (fun s : Params => H s B) ⁻¹' E ∈ Set.range e := by
        rw [← he]
        exact Set.mem_insert_of_mem Set.univ htD
      obtain ⟨m, hm⟩ := ht_range
      have hspec := hBseq_spec hB hE rfl
      obtain ⟨E', hE', hteq⟩ := hspec
      have hBseq_eq : Bseq m = extractB ((fun s : Params => H s B) ⁻¹' E) := by
        dsimp only [Bseq]
        rw [hm]
      have hsum_top : x ∈ Bseq m →
          (∑' n : ℕ, (if y n ∈ Bseq m then (1 : ℝ≥0∞) else 0)) = ∞ := by
        intro hx
        apply tsum_ite_mem_eq_top_of_pair_mem
        intro k
        have hpair : (Nat.unpair (Nat.pair m k)).1 = m := by rw [Nat.unpair_pair]
        have hmem := hy_mem (Nat.pair m k) (by rw [hpair]; exact hx)
        simpa [hpair] using hmem
      have hH_eq : H s_true (Bseq m) = H s_false (Bseq m) :=
        H_true_eq_H_false_on x y hS (Bseq m) (hBseq_meas m) hsum_top
      rw [hteq, ← hBseq_eq]
      simp only [Set.mem_preimage]
      rw [hH_eq]
  have hsame := MeasurableSpace.forall_generateFrom_mem_iff_mem_iff.mpr hagree _ hDmeas
  have h1 : s_true ∈ {s : Params | s.b = true} := by simp [s_true]
  have h2 : s_false ∉ {s : Params | s.b = true} := by simp [s_false]
  exact h2 (hsame.mp h1)

private lemma map_liftReal_singleton (μ : Measure ℝ) (a : ℝ) :
    (μ.map liftReal) ({(a, ())} : Set (ℝ × Unit)) = μ {a} := by
  rw [Measure.map_apply measurable_liftReal (MeasurableSet.singleton _)]
  congr 1
  ext t
  simp [liftReal, Prod.mk.injEq]

private lemma lintegral_preimage_singleton (ν : Measure ℝ) (μ : Kernel (Params × ℝ) Unit)
    (s : Params) :
    ∫⁻ t, μ (s, t) (Prod.mk t ⁻¹' ({(s.x, ())} : Set (ℝ × Unit))) ∂ν =
      ν {s.x} * μ (s, s.x) Set.univ := by
  have hpre : ∀ t : ℝ, Prod.mk t ⁻¹' ({(s.x, ())} : Set (ℝ × Unit)) =
      if t = s.x then Set.univ else ∅ := by
    intro t
    ext u
    by_cases ht : t = s.x
    · simp [ht]
    · simp [ht]
  have hind : (fun t : ℝ => μ (s, t) (Prod.mk t ⁻¹' ({(s.x, ())} : Set (ℝ × Unit)))) =
      ({s.x} : Set ℝ).indicator (fun _ => μ (s, s.x) Set.univ) := by
    funext t
    rw [hpre t]
    by_cases ht : t = s.x
    · simp [ht, Set.indicator, Set.mem_singleton_iff]
    · simp [ht, Set.indicator, Set.mem_singleton_iff]
  rw [hind, lintegral_indicator_const (MeasurableSet.singleton s.x), mul_comm]

/-- A counterexample for the reading of [kallenberg2021], Corollary 3.6, that allows an arbitrary
measurable parameter space. There are jointly σ-finite kernels `ν` from `S` to `ℝ` and `ρ` from `S`
to `ℝ × Unit`, with `ν` uniformly finite, such that `ν s` and the first marginal of `ρ s` are
mutually absolutely continuous for every `s`. No kernel from `S × ℝ` to `Unit` gives `ρ` as a
section product over `ν`. -/
theorem exists_isFiniteKernel_base_not_exists_disintegration :
    ∃ (S : Type) (_ : MeasurableSpace S) (ν : Kernel S ℝ) (ρ : Kernel S (ℝ × Unit)),
      IsFiniteKernel ν ∧ IsJointlySigmaFinite ν ∧ IsJointlySigmaFinite ρ ∧
      (∀ s, ν s ≪ (ρ s).fst ∧ (ρ s).fst ≪ ν s) ∧
      ¬ ∃ μ : Kernel (S × ℝ) Unit, ∀ (s : S) (C : Set (ℝ × Unit)), MeasurableSet C →
        ρ s C = ∫⁻ t, μ (s, t) (Prod.mk t ⁻¹' C) ∂(ν s) := by
  refine ⟨Params, hiddenAtomMassMeasurableSpace, kernA, kernLiftH, hiddenAtomMassIsFiniteKernelA,
    isJointlySigmaFinite_kernA, isJointlySigmaFinite_kernLiftH, ?_, ?_⟩
  · intro s
    have hfst : (kernLiftH s).fst = H s := by
      rw [kernLiftH_apply, fst_map_liftReal]
    rw [hfst]
    exact ⟨A_absolutelyContinuous_H s, H_absolutelyContinuous_A s⟩
  · rintro ⟨μ, hμ⟩
    let q : Params → ℝ≥0∞ := fun s => μ (s, s.x) Set.univ
    have hq_meas : Measurable q := by
      have hpair : Measurable (fun s : Params => (s, s.x)) := measurable_id.prodMk measurable_x
      exact (Kernel.measurable_coe μ MeasurableSet.univ).comp hpair
    have hq_eq : ∀ s : Params, q s = if s.b then (2 : ℝ≥0∞) else 1 := by
      intro s
      have htest := hμ s ({(s.x, ())} : Set (ℝ × Unit)) (MeasurableSet.singleton _)
      have hρC : kernLiftH s ({(s.x, ())} : Set (ℝ × Unit)) = H s {s.x} := by
        rw [kernLiftH_apply, map_liftReal_singleton]
      have hνs : kernA s {s.x} = 1 := by
        change A s {s.x} = 1
        exact A_singleton s
      rw [hρC, H_singleton s, lintegral_preimage_singleton (kernA s) μ s, hνs, one_mul] at htest
      exact htest.symm
    have hmeas_set : MeasurableSet {s : Params | s.b = true} := by
      have hpre : {s : Params | s.b = true} = q ⁻¹' ({2} : Set ℝ≥0∞) := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hq_eq s]
        cases s.b <;> simp
      rw [hpre]
      exact hq_meas (MeasurableSet.singleton (2 : ℝ≥0∞))
    exact not_measurableSet_b hmeas_set

/-- A counterexample for the reading of [kallenberg2021], Corollary 3.6, that allows an arbitrary
measurable parameter space. There are jointly σ-finite kernels `ν` from `S` to `ℝ` and `ρ` from `S`
to `ℝ × Unit`, with `ρ` uniformly finite, such that `ν s` and the first marginal of `ρ s` are
mutually absolutely continuous for every `s`. No kernel from `S × ℝ` to `Unit` gives `ρ` as a
section product over `ν`. -/
theorem exists_isFiniteKernel_joint_not_exists_disintegration :
    ∃ (S : Type) (_ : MeasurableSpace S) (ν : Kernel S ℝ) (ρ : Kernel S (ℝ × Unit)),
      IsFiniteKernel ρ ∧ IsJointlySigmaFinite ν ∧ IsJointlySigmaFinite ρ ∧
      (∀ s, ν s ≪ (ρ s).fst ∧ (ρ s).fst ≪ ν s) ∧
      ¬ ∃ μ : Kernel (S × ℝ) Unit, ∀ (s : S) (C : Set (ℝ × Unit)), MeasurableSet C →
        ρ s C = ∫⁻ t, μ (s, t) (Prod.mk t ⁻¹' C) ∂(ν s) := by
  refine ⟨Params, hiddenAtomMassMeasurableSpace, kernH, kernLiftA, hiddenAtomMassIsFiniteKernelLiftA,
    isJointlySigmaFinite_kernH, isJointlySigmaFinite_kernLiftA, ?_, ?_⟩
  · intro s
    have hfst : (kernLiftA s).fst = A s := by
      rw [kernLiftA_apply, fst_map_liftReal]
    rw [hfst]
    exact ⟨H_absolutelyContinuous_A s, A_absolutelyContinuous_H s⟩
  · rintro ⟨μ, hμ⟩
    let q : Params → ℝ≥0∞ := fun s => μ (s, s.x) Set.univ
    have hq_meas : Measurable q := by
      have hpair : Measurable (fun s : Params => (s, s.x)) := measurable_id.prodMk measurable_x
      exact (Kernel.measurable_coe μ MeasurableSet.univ).comp hpair
    have hq_eq : ∀ s : Params, (if s.b then (2 : ℝ≥0∞) else 1) * q s = 1 := by
      intro s
      have htest := hμ s ({(s.x, ())} : Set (ℝ × Unit)) (MeasurableSet.singleton _)
      have hρC : kernLiftA s ({(s.x, ())} : Set (ℝ × Unit)) = A s {s.x} := by
        rw [kernLiftA_apply, map_liftReal_singleton]
      have hνs : kernH s {s.x} = if s.b then (2 : ℝ≥0∞) else 1 := by
        change H s {s.x} = _
        exact H_singleton s
      rw [hρC, A_singleton s, lintegral_preimage_singleton (kernH s) μ s, hνs] at htest
      exact htest.symm
    have hmeas_set : MeasurableSet {s : Params | s.b = true} := by
      have hpre : {s : Params | s.b = true} = q ⁻¹' ({(2 : ℝ≥0∞)⁻¹} : Set ℝ≥0∞) := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hb
          have h := hq_eq s
          rw [hb] at h
          simp at h
          have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
          have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
          have h1 : q s * 2 = (2 : ℝ≥0∞)⁻¹ * 2 := by
            rw [mul_comm (q s) 2, h, ENNReal.inv_mul_cancel h2 h2top]
          exact (ENNReal.mul_left_inj h2 h2top).mp h1
        · intro hq
          cases hb : s.b with
          | true => rfl
          | false =>
            have h := hq_eq s
            rw [hb] at h
            simp at h
            rw [h] at hq
            have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
            exact (hlt.ne hq.symm).elim
      rw [hpre]
      exact hq_meas (MeasurableSet.singleton (2 : ℝ≥0∞)⁻¹)
    exact not_measurableSet_b hmeas_set

end Kallenberg.Internal.MeasuresAndKernels
