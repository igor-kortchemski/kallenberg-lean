/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.LimitTheorems.Attraction
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Auxiliary results: Theorem 12.17

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WienerHopf`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 2100

namespace Kallenberg.Internal.Renewal

/-- The function `p ↦ s ^ p.1` on `ℕ × ℝ` is measurable. -/
private lemma measurable_spow_fst (s : ℝ) :
    Measurable fun p : ℕ × ℝ => s ^ p.1 :=
  (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst

/-- For `|s| < 1`, the function `p ↦ s ^ p.1` is bounded by `1`. -/
private lemma norm_spow_fst_le_one {s : ℝ} (hs : |s| < 1) (p : ℕ × ℝ) :
    ‖s ^ p.1‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (n := p.1) (abs_nonneg s) hs.le

/-! ### Time slices of measures on `ℕ × ℝ` -/

/-- The slice at time `n` of a measure on `ℕ × ℝ`: the measure `B ↦ α ({n} ×ˢ B)` on `ℝ`. -/
private noncomputable def slice (α : Measure (ℕ × ℝ)) (n : ℕ) : Measure ℝ :=
  (α.restrict ({n} ×ˢ Set.univ)).map Prod.snd

/-- Time slices of an `s`-finite measure are `s`-finite. -/
private instance baxterAlgebraSliceSFinite (α : Measure (ℕ × ℝ)) [SFinite α] (n : ℕ) :
    SFinite (slice α n) := by
  rw [slice]
  infer_instance

/-- Time slices of a finite measure are finite. -/
private instance baxterAlgebraSliceIsFiniteMeasure (α : Measure (ℕ × ℝ)) [IsFiniteMeasure α] (n : ℕ) :
    IsFiniteMeasure (slice α n) := by
  rw [slice]
  infer_instance

/-- The value of a time slice on a measurable set. -/
private lemma slice_apply (α : Measure (ℕ × ℝ)) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    slice α n B = α ({n} ×ˢ B) := by
  rw [slice, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (hB.preimage measurable_snd)]
  congr 1
  ext p
  simp [and_comm]

/-- The slice at time `n`, pushed back into `ℕ × ℝ`, is the restriction to the time slice. -/
private lemma restrict_slice_map (α : Measure (ℕ × ℝ)) (n : ℕ) :
    (slice α n).map (fun x : ℝ => (n, x)) = α.restrict ({n} ×ˢ Set.univ) := by
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply measurable_prodMk_left hE,
    slice_apply _ _ (measurable_prodMk_left hE), Measure.restrict_apply hE]
  congr 1
  ext p
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_inter_iff,
    Set.mem_preimage]
  constructor
  · rintro ⟨hp1, hmem⟩
    exact ⟨by simpa [← hp1] using hmem, hp1⟩
  · rintro ⟨hmem, hp1⟩
    exact ⟨hp1, by simpa [← hp1] using hmem⟩

/-- The measure of time-slice pieces of a product is the convolution of the corresponding
time slices. -/
private lemma prod_measure_time_slice (α β : Measure (ℕ × ℝ)) [SFinite α] [SFinite β]
    (k l : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (α.prod β) {q : (ℕ × ℝ) × (ℕ × ℝ) |
        q.1.1 = k ∧ q.2.1 = l ∧ q.1.2 + q.2.2 ∈ B} =
      (slice α k ∗ slice β l) B := by
  let R : Set ((ℕ × ℝ) × (ℕ × ℝ)) := ({k} ×ˢ Set.univ) ×ˢ ({l} ×ˢ Set.univ)
  let S : Set ((ℕ × ℝ) × (ℕ × ℝ)) :=
    {q | q.1.1 = k ∧ q.2.1 = l ∧ q.1.2 + q.2.2 ∈ B}
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    measurability
  have hsub : S ⊆ R := by
    intro q hq
    simp only [S, R, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true] at hq ⊢
    exact hq.elim (fun h1 h2 => ⟨h1, h2.1⟩)
  have hS : S = {q : (ℕ × ℝ) × (ℕ × ℝ) |
      q.1.1 = k ∧ q.2.1 = l ∧ q.1.2 + q.2.2 ∈ B} := rfl
  rw [show (α.prod β) {q : (ℕ × ℝ) × (ℕ × ℝ) |
        q.1.1 = k ∧ q.2.1 = l ∧ q.1.2 + q.2.2 ∈ B} = (α.prod β) S from rfl]
  rw [show (α.prod β) S = (α.prod β) (S ∩ R) by
    rw [Set.inter_eq_self_of_subset_left hsub]]
  rw [← Measure.restrict_apply hSmeas]
  rw [show R = ({k} ×ˢ Set.univ) ×ˢ ({l} ×ˢ Set.univ) from rfl, ← Measure.prod_restrict]
  rw [← restrict_slice_map, ← restrict_slice_map]
  rw [Measure.map_prod_map (μa := slice α k) (μc := slice β l)
    (f := fun x : ℝ => (k, x)) (g := fun y : ℝ => (l, y))
    measurable_prodMk_left measurable_prodMk_left]
  rw [Measure.map_apply]
  · have hpre : (Prod.map (fun x : ℝ => (k, x)) (fun y : ℝ => (l, y))) ⁻¹' S =
        (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' B := by
      ext p
      simp [S]
    rw [hpre]
    rw [Measure.conv, Measure.map_apply measurable_add hB]
  · exact measurable_prodMk_left.prodMap measurable_prodMk_left
  · exact hSmeas

/-- Time slices of a convolution are the finite convolutions of the time slices. -/
private lemma slice_conv (α β : Measure (ℕ × ℝ)) [SFinite α] [SFinite β] (n : ℕ) :
    slice (α ∗ β) n = ∑ k ∈ Finset.range (n + 1), slice α k ∗ slice β (n - k) := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.finsetSum_apply]
  rw [slice_apply _ _ hB, Measure.conv,
    Measure.map_apply measurable_add ((measurableSet_singleton n).prod hB)]
  let S : ℕ → Set ((ℕ × ℝ) × (ℕ × ℝ)) := fun k =>
    {q | q.1.1 = k ∧ q.2.1 = n - k ∧ q.1.2 + q.2.2 ∈ B}
  have hpre : (fun q : (ℕ × ℝ) × (ℕ × ℝ) => q.1 + q.2) ⁻¹' ({n} ×ˢ B) =
      ⋃ k ∈ Finset.range (n + 1), S k := by
    ext q
    simp only [S, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion,
      Finset.mem_range, Set.mem_ofPred_eq, Prod.fst_add]
    constructor
    · rintro ⟨hq1, hq2⟩
      exact ⟨q.1.1, by omega, rfl, by omega, hq2⟩
    · rintro ⟨k, hk, hq1, hq2, hq3⟩
      subst hq1
      exact ⟨by omega, hq3⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) S := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    intro q hqi hqj
    simp only [S, Set.mem_ofPred_eq] at hqi hqj
    exact hij (hqi.1.symm.trans hqj.1)
  have hmeas : ∀ k ∈ Finset.range (n + 1), MeasurableSet (S k) := by
    intro k _
    dsimp [S]
    measurability
  rw [hpre, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun k _ =>
    prod_measure_time_slice α β k (n - k) hB

/-- A measure on `ℕ × ℝ` is the sum of its time slices pushed back into `ℕ × ℝ`. -/
private lemma measure_eq_sum_slice_map (α : Measure (ℕ × ℝ)) [SFinite α] :
    α = Measure.sum fun n => (slice α n).map (fun x : ℝ => (n, x)) := by
  refine Measure.ext fun E hE => ?_
  rw [Measure.sum_apply _ hE]
  have hpre : (⋃ n, {n} ×ˢ (Prod.mk n ⁻¹' E)) = E := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro ⟨n, hn, hmem⟩
      rcases hn with rfl
      exact hmem
    · intro hmem
      exact ⟨p.1, rfl, hmem⟩
  have hdisj : Pairwise (fun i j => Disjoint ({i} ×ˢ (Prod.mk i ⁻¹' E))
      ({j} ×ˢ (Prod.mk j ⁻¹' E))) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro p hpi hpj
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hpi hpj
    exact hij (hpi.1.symm.trans hpj.1)
  have hmeas : ∀ n, MeasurableSet ({n} ×ˢ (Prod.mk n ⁻¹' E)) := by
    intro n
    exact (measurableSet_singleton n).prod (hE.preimage measurable_prodMk_left)
  simp_rw [Measure.map_apply measurable_prodMk_left hE,
    slice_apply _ _ (measurable_prodMk_left hE)]
  rw [← measure_iUnion hdisj hmeas, hpre]

/-- Time slices are additive in the measure. -/
private lemma slice_add (α β : Measure (ℕ × ℝ)) (n : ℕ) :
    slice (α + β) n = slice α n + slice β n := by
  refine Measure.ext fun B hB => ?_
  simp only [slice_apply _ _ hB, Measure.add_apply]

/-! ### Sequences of measures on `ℝ` and convolution powers -/

/-- Convolution of two sequences of measures on `ℝ`, truncated at time `n`. -/
private noncomputable def seqConv (a b : ℕ → Measure ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k ∗ b (n - k)

/-- The sequence with `δ₀` at time `0` and `0` at positive times. -/
private noncomputable def deltaSeq : ℕ → Measure ℝ
  | 0 => Measure.dirac (0 : ℝ)
  | _ + 1 => 0

/-- `deltaSeq` vanishes at positive times. -/
private lemma deltaSeq_eq_zero_of_ne_zero {n : ℕ} (hn : n ≠ 0) : deltaSeq n = 0 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => rfl

/-- Multiplication of a sequence of measures by the time index. -/
private noncomputable def Dseq (a : ℕ → Measure ℝ) (n : ℕ) : Measure ℝ :=
  n • a n

/-- The resolvent of a sequence `c` with `c 0 = 0`, solving `ρ = δ₀ + c ∗ ρ`. -/
private noncomputable def rhoSeq (c : ℕ → Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac (0 : ℝ)
  | n + 1 => ∑ k ∈ Finset.range (n + 1), c (k + 1) ∗ rhoSeq c (n - k)
termination_by n => n
decreasing_by
  simp_wf

/-- The resolvent sequence starts at `δ₀`. -/
private lemma rhoSeq_zero (c : ℕ → Measure ℝ) : rhoSeq c 0 = Measure.dirac 0 := by
  rw [rhoSeq]

/-- The measure on `ℕ × ℝ` obtained by reindexing a sequence of measures on `ℝ` by time. -/
private noncomputable def liftSeq (a : ℕ → Measure ℝ) : Measure (ℕ × ℝ) :=
  Measure.sum fun n => (a n).map (fun x : ℝ => (n, x))

/-- Lifting a sequence of finite measures gives an `s`-finite measure. -/
private lemma liftSeq_sfinite (a : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)] :
    SFinite (liftSeq a) := by
  unfold liftSeq
  infer_instance

/-- The time slices of a lifted sequence recover the sequence. -/
private lemma slice_liftSeq (a : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)] (n : ℕ) :
    slice (liftSeq a) n = a n := by
  refine Measure.ext fun B hB => ?_
  rw [slice_apply _ _ hB, liftSeq, Measure.sum_apply _ ((measurableSet_singleton n).prod hB)]
  rw [tsum_eq_single n]
  · rw [Measure.map_apply measurable_prodMk_left ((measurableSet_singleton n).prod hB)]
    congr 1
    ext x
    simp
  · intro k hk
    rw [Measure.map_apply measurable_prodMk_left ((measurableSet_singleton n).prod hB)]
    have hpre : (Prod.mk k) ⁻¹' ({n} ×ˢ B) = ∅ := by
      ext x
      simp [hk]
    rw [hpre, measure_empty]

/-- Lifting a sequence convolution is the convolution of the lifted measures. -/
private lemma liftSeq_conv (a b : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] :
    liftSeq (seqConv a b) = liftSeq a ∗ liftSeq b := by
  let ha : SFinite (liftSeq a) := liftSeq_sfinite a
  let hb : SFinite (liftSeq b) := liftSeq_sfinite b
  have h := measure_eq_sum_slice_map (liftSeq a ∗ liftSeq b)
  rw [h]
  congr 1
  funext n
  rw [slice_conv]
  simp only [slice_liftSeq]
  rfl

/-- A finite sum of finite measures is finite. -/
private lemma isFiniteMeasure_finsetSum {ι α : Type*} [MeasurableSpace α] (t : Finset ι)
    (f : ι → Measure α) (h : ∀ i ∈ t, IsFiniteMeasure (f i)) :
    IsFiniteMeasure (∑ i ∈ t, f i) := by
  refine ⟨?_⟩
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i hi => (h i hi).measure_univ_lt_top

/-- A truncated sequence convolution of finite measures is finite. -/
private lemma seqConv_isFiniteMeasure (a b : ℕ → Measure ℝ)
    (ha : ∀ n, IsFiniteMeasure (a n)) (hb : ∀ n, IsFiniteMeasure (b n)) (n : ℕ) :
    IsFiniteMeasure (seqConv a b n) := by
  unfold seqConv
  exact isFiniteMeasure_finsetSum _ _ fun k _ => by
    let ha' := ha k
    let hb' := hb (n - k)
    infer_instance

/-- The resolvent sequence of finite measures is finite. -/
private lemma rhoSeq_isFiniteMeasure (c : ℕ → Measure ℝ) (hc : ∀ n, IsFiniteMeasure (c n)) :
    ∀ n, IsFiniteMeasure (rhoSeq c n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          rw [rhoSeq]
          infer_instance
      | succ n =>
          rw [rhoSeq]
          apply isFiniteMeasure_finsetSum
          intro k hk
          have hklt : k < n + 1 := Finset.mem_range.mp hk
          have hlt : n - k < n + 1 := by omega
          have hfin_rho : IsFiniteMeasure (rhoSeq c (n - k)) := ih (n - k) hlt
          have hfin_c : IsFiniteMeasure (c (k + 1)) := hc (k + 1)
          infer_instance

/-- The resolvent sequence `rhoSeq c` solves `ρ = δ₀ + c ∗ ρ`. -/
private lemma rhoSeq_eq (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] (hc0 : c 0 = 0)
    (n : ℕ) :
    rhoSeq c n = deltaSeq n + seqConv c (rhoSeq c) n := by
  induction n with
  | zero =>
      simp [rhoSeq, deltaSeq, seqConv, hc0]
  | succ n ih =>
      rw [rhoSeq, deltaSeq, zero_add, seqConv]
      rw [Finset.sum_range_succ' (fun x => c x ∗ rhoSeq c (n + 1 - x)) (n + 1)]
      simp [hc0, Nat.add_sub_add_right]

/-- Lifting to `ℕ × ℝ` is injective on sequences of finite measures. -/
private lemma liftSeq_injective (a b : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] (h : liftSeq a = liftSeq b) : a = b := by
  funext n
  have hn := congrArg (fun α : Measure (ℕ × ℝ) => slice α n) h
  simpa only [slice_liftSeq] using hn

/-- Sequence convolution is associative. -/
private lemma seqConv_assoc (a b c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] [∀ n, IsFiniteMeasure (c n)] (n : ℕ) :
    seqConv (seqConv a b) c n = seqConv a (seqConv b c) n := by
  let hab : ∀ k, IsFiniteMeasure (seqConv a b k) := fun k =>
    seqConv_isFiniteMeasure a b (fun _ => inferInstance) (fun _ => inferInstance) k
  let hbc : ∀ k, IsFiniteMeasure (seqConv b c k) := fun k =>
    seqConv_isFiniteMeasure b c (fun _ => inferInstance) (fun _ => inferInstance) k
  let habc : ∀ k, IsFiniteMeasure (seqConv (seqConv a b) c k) := fun k =>
    seqConv_isFiniteMeasure (seqConv a b) c hab (fun _ => inferInstance) k
  let habc' : ∀ k, IsFiniteMeasure (seqConv a (seqConv b c) k) := fun k =>
    seqConv_isFiniteMeasure a (seqConv b c) (fun _ => inferInstance) hbc k
  let hSa : SFinite (liftSeq a) := liftSeq_sfinite a
  let hSb : SFinite (liftSeq b) := liftSeq_sfinite b
  let hSc : SFinite (liftSeq c) := liftSeq_sfinite c
  have hlift : liftSeq (seqConv (seqConv a b) c) = liftSeq (seqConv a (seqConv b c)) := by
    rw [liftSeq_conv, liftSeq_conv, liftSeq_conv, liftSeq_conv]
    exact Measure.conv_assoc (liftSeq a) (liftSeq b) (liftSeq c)
  exact congrFun (liftSeq_injective _ _ hlift) n

/-- Sequence convolution is commutative. -/
private lemma seqConv_comm (a b : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] (n : ℕ) :
    seqConv a b n = seqConv b a n := by
  let hab : ∀ k, IsFiniteMeasure (seqConv a b k) := fun k =>
    seqConv_isFiniteMeasure a b (fun _ => inferInstance) (fun _ => inferInstance) k
  let hba : ∀ k, IsFiniteMeasure (seqConv b a k) := fun k =>
    seqConv_isFiniteMeasure b a (fun _ => inferInstance) (fun _ => inferInstance) k
  let hSa : SFinite (liftSeq a) := liftSeq_sfinite a
  let hSb : SFinite (liftSeq b) := liftSeq_sfinite b
  have hlift : liftSeq (seqConv a b) = liftSeq (seqConv b a) := by
    rw [liftSeq_conv, liftSeq_conv, Measure.conv_comm]
  exact congrFun (liftSeq_injective _ _ hlift) n

/-- The Dirac sequence is a left identity for sequence convolution. -/
private lemma seqConv_delta_left (a : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)] (n : ℕ) :
    seqConv deltaSeq a n = a n := by
  unfold seqConv
  rw [Finset.sum_eq_single 0]
  · simp [deltaSeq]
  · intro k hk hk0
    rw [deltaSeq_eq_zero_of_ne_zero hk0, Measure.zero_conv]
  · intro h0
    simp at h0

/-- The Dirac sequence is a right identity for sequence convolution. -/
private lemma seqConv_delta_right (a : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)] (n : ℕ) :
    seqConv a deltaSeq n = a n := by
  unfold seqConv
  rw [Finset.sum_eq_single n]
  · simp [deltaSeq]
  · intro k hk hkn
    have hsub : n - k ≠ 0 := by
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      omega
    rw [deltaSeq_eq_zero_of_ne_zero hsub, Measure.conv_zero]
  · intro hn
    simp at hn

/-- Sequence convolution is additive in the second argument. -/
private lemma seqConv_add_right (a b c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] [∀ n, IsFiniteMeasure (c n)] (n : ℕ) :
    seqConv a (fun k => b k + c k) n = seqConv a b n + seqConv a c n := by
  unfold seqConv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Measure.conv_add (a k) (b (n - k)) (c (n - k))

/-- Sequence convolution is additive in the first argument. -/
private lemma seqConv_add_left (a b c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] [∀ n, IsFiniteMeasure (c n)] (n : ℕ) :
    seqConv (fun k => a k + b k) c n = seqConv a c n + seqConv b c n := by
  unfold seqConv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Measure.add_conv (a k) (b k) (c (n - k))

/-- Natural scalar multiplication commutes with convolution on the left. -/
private lemma nsmul_conv_left (k : ℕ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (k • μ) ∗ ν = k • (μ ∗ ν) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, Measure.add_conv, ih, succ_nsmul]

/-- Natural scalar multiplication commutes with convolution on the right. -/
private lemma nsmul_conv_right (k : ℕ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    μ ∗ (k • ν) = k • (μ ∗ ν) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, Measure.conv_add, ih, succ_nsmul]

/-- The time-weighted sequence convolution obeys the product rule. -/
private lemma Dseq_conv (a b : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] (n : ℕ) :
    Dseq (seqConv a b) n = seqConv (Dseq a) b n + seqConv a (Dseq b) n := by
  change n • (∑ k ∈ Finset.range (n + 1), a k ∗ b (n - k)) =
    (∑ k ∈ Finset.range (n + 1), (k • a k) ∗ b (n - k)) +
      (∑ k ∈ Finset.range (n + 1), a k ∗ ((n - k) • b (n - k)))
  rw [← Finset.sum_nsmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    n • (a k ∗ b (n - k)) = (k + (n - k)) • (a k ∗ b (n - k)) := by
      rw [Nat.add_sub_of_le hkn]
    _ = k • (a k ∗ b (n - k)) + (n - k) • (a k ∗ b (n - k)) := add_nsmul _ _ _
    _ = (k • a k) ∗ b (n - k) + a k ∗ ((n - k) • b (n - k)) := by
      rw [nsmul_conv_left, nsmul_conv_right]

private instance baxterAlgebraConvPowerIsProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (μ.convPower n) :=
  isProbabilityMeasure_convPower μ n

private instance baxterAlgebraConvPowerIsFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) : IsFiniteMeasure (μ.convPower n) :=
  Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower μ n

/-- The sequence of slices of `δ₁ ⊗ μ`: the measure `μ` at time `1` and `0` elsewhere. -/
private noncomputable def mSeq (μ : Measure ℝ) : ℕ → Measure ℝ :=
  fun n => if n = 1 then μ else 0

/-- The time slices of `δ₁ ⊗ μ` are `mSeq μ`. -/
private lemma slice_dirac_prod (μ : Measure ℝ) [SFinite μ] (n : ℕ) :
    slice ((Measure.dirac (1 : ℕ)).prod μ) n = mSeq μ n := by
  refine Measure.ext fun B hB => ?_
  rw [slice_apply _ _ hB, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left ((measurableSet_singleton n).prod hB)]
  by_cases hn : n = 1
  · subst hn
    simp [mSeq]
  · have hpre : (Prod.mk (1 : ℕ) : ℝ → ℕ × ℝ) ⁻¹' ({n} ×ˢ B) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 _
      exact hn h1.symm
    rw [hpre, measure_empty]
    simp [mSeq, hn]

/-- Convolution with `mSeq μ` shifts time by one and convolves by `μ`. -/
private lemma seqConv_mSeq_apply (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)] (n : ℕ) :
    seqConv (mSeq μ) a n = if n = 0 then 0 else μ ∗ a (n - 1) := by
  unfold seqConv
  by_cases hn : n = 0
  · subst n
    simp [mSeq]
  · rw [Finset.sum_eq_single 1]
    · have hm1 : mSeq μ 1 = μ := by simp [mSeq]
      rw [hm1, ite_eq_right hn]
    · intro k hk hk1
      simp [mSeq, hk1]
    · intro h1
      exfalso
      exact h1 (Finset.mem_range.mpr (by omega))

/-- The time-slice factorization obtained from the measure identity. -/
private lemma slice_factorization_eq {χ ψ : Measure (ℕ × ℝ)} [IsFiniteMeasure χ]
    [IsFiniteMeasure ψ] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : χ + ψ = (Measure.dirac 1).prod μ + χ ∗ ψ) (n : ℕ) :
    slice χ n + slice ψ n = mSeq μ n + seqConv (slice χ) (slice ψ) n := by
  have hs := congrArg (fun α : Measure (ℕ × ℝ) => slice α n) h
  simpa only [slice_add, slice_conv, slice_dirac_prod, seqConv] using hs

/-- Convolution distributes on the right over a finite sum of measures. -/
private lemma conv_finsetSum_right {ι : Type*} (μ : Measure ℝ) (t : Finset ι)
    (f : ι → Measure ℝ) [SFinite μ] [∀ i, IsFiniteMeasure (f i)] :
    μ ∗ (∑ i ∈ t, f i) = ∑ i ∈ t, μ ∗ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.conv_add, ih]

/-- The sequence with `0` at time `0` and `μ.convPower n` at positive times. -/
private noncomputable def Upos (μ : Measure ℝ) : ℕ → Measure ℝ :=
  fun n => if n = 0 then 0 else μ.convPower n

/-- The time-weighted convolution powers equal their convolution with `Upos`. -/
private lemma Dseq_convPower_eq_seqConv (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n, Dseq (fun k => μ.convPower k) n =
      seqConv (fun k => μ.convPower k) (Upos μ) n := by
  intro n
  let hUpos : ∀ k, IsFiniteMeasure (Upos μ k) := fun k => by
    dsimp [Upos]
    split_ifs <;> infer_instance
  induction n with
  | zero =>
      simp [Dseq, Upos, seqConv, Measure.convPower]
  | succ n ih =>
      have hf0 : (fun k => μ.convPower k) 0 ∗ Upos μ (n + 1) = μ.convPower (n + 1) := by
        change Measure.dirac (0 : ℝ) ∗ Upos μ (n + 1) = μ.convPower (n + 1)
        have hpos : Upos μ (n + 1) = μ.convPower (n + 1) := by
          simp [Upos]
        rw [hpos]
        exact Measure.dirac_zero_conv _
      have hsum : (∑ k ∈ Finset.range (n + 1),
          (fun k => μ.convPower k) (k + 1) ∗ Upos μ (n - k)) =
          μ ∗ (∑ k ∈ Finset.range (n + 1), μ.convPower k ∗ Upos μ (n - k)) := by
        rw [conv_finsetSum_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : μ.convPower (k + 1) = μ ∗ μ.convPower k := by
          change (μ.convPower k) ∗ μ = μ ∗ μ.convPower k
          rw [Measure.conv_comm]
        dsimp only
        rw [hpow, Measure.conv_assoc]
      have hih : seqConv (fun k => μ.convPower k) (Upos μ) n = n • μ.convPower n := ih.symm
      have hRHS : seqConv (fun k => μ.convPower k) (Upos μ) (n + 1) =
          (n + 1) • μ.convPower (n + 1) := by
        unfold seqConv
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_add_right, Nat.sub_zero]
        rw [hsum, hf0]
        change μ ∗ seqConv (fun k => μ.convPower k) (Upos μ) n + μ.convPower (n + 1) =
          (n + 1) • μ.convPower (n + 1)
        rw [hih]
        rw [nsmul_conv_right]
        have hconv : μ ∗ μ.convPower n = μ.convPower (n + 1) := by
          change μ ∗ μ.convPower n = (μ.convPower n) ∗ μ
          rw [Measure.conv_comm]
        rw [hconv, ← succ_nsmul]
      rw [Dseq]
      exact hRHS.symm

/-- Time weighting preserves finiteness. -/
private lemma Dseq_isFiniteMeasure (a : ℕ → Measure ℝ) (ha : ∀ n, IsFiniteMeasure (a n)) (n : ℕ) :
    IsFiniteMeasure (Dseq a n) := by
  unfold Dseq
  let h := ha n
  infer_instance

/-- The time derivative of the resolvent satisfies `Dρ = ρ ∗ ρ ∗ Dc`. -/
private lemma Dseq_rhoSeq_eq (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] (hc0 : c 0 = 0) :
    ∀ n, Dseq (rhoSeq c) n =
      seqConv (seqConv (rhoSeq c) (rhoSeq c)) (Dseq c) n := by
  let R := rhoSeq c
  let D := Dseq c
  let S := seqConv (seqConv R R) D
  let hR : ∀ n, IsFiniteMeasure (R n) := rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hΔ : ∀ n, IsFiniteMeasure (deltaSeq n) := fun n => by
    cases n with
    | zero =>
        change IsFiniteMeasure (Measure.dirac (0 : ℝ))
        infer_instance
    | succ n =>
        change IsFiniteMeasure (0 : Measure ℝ)
        infer_instance
  let hD : ∀ n, IsFiniteMeasure (D n) := fun n => Dseq_isFiniteMeasure c (fun _ => inferInstance) n
  let hRR : ∀ n, IsFiniteMeasure (seqConv R R n) := fun n =>
    seqConv_isFiniteMeasure R R hR hR n
  let hS : ∀ n, IsFiniteMeasure (S n) := fun n =>
    seqConv_isFiniteMeasure (seqConv R R) D hRR hD n
  let hcR : ∀ n, IsFiniteMeasure (seqConv c R n) := fun n =>
    seqConv_isFiniteMeasure c R (fun _ => inferInstance) hR n
  let hcRR : ∀ n, IsFiniteMeasure (seqConv c (seqConv R R) n) := fun n =>
    seqConv_isFiniteMeasure c (seqConv R R) (fun _ => inferInstance) hRR n
  let hRcRR : ∀ n, IsFiniteMeasure (seqConv (seqConv c (seqConv R R)) D n) := fun n =>
    seqConv_isFiniteMeasure (seqConv c (seqConv R R)) D hcRR hD n
  let hcS : ∀ n, IsFiniteMeasure (seqConv c S n) := fun n =>
    seqConv_isFiniteMeasure c S (fun _ => inferInstance) hS n
  let hRD : ∀ n, IsFiniteMeasure (seqConv R D n) := fun n =>
    seqConv_isFiniteMeasure R D hR hD n
  let hDR : ∀ n, IsFiniteMeasure (seqConv D R n) := fun n =>
    seqConv_isFiniteMeasure D R hD hR n
  let hR_fun : R = fun k => deltaSeq k + seqConv c R k := funext (rhoSeq_eq c hc0)
  have hRR_eq : ∀ m, seqConv R R m = R m + seqConv c (seqConv R R) m := by
    intro m
    calc
      seqConv R R m = seqConv (fun k => deltaSeq k + seqConv c R k) R m := by
        exact congrArg (fun f : ℕ → Measure ℝ => seqConv f R m) hR_fun
      _ = seqConv deltaSeq R m + seqConv (seqConv c R) R m := seqConv_add_left _ _ _ m
      _ = R m + seqConv c (seqConv R R) m := by
        rw [seqConv_delta_left, seqConv_assoc]
  have hS_rec : ∀ m, S m = seqConv D R m + seqConv c S m := by
    intro m
    calc
      S m = seqConv (fun k => R k + seqConv c (seqConv R R) k) D m := by
        change seqConv (seqConv R R) D m = _
        exact congrArg (fun f : ℕ → Measure ℝ => seqConv f D m) (funext hRR_eq)
      _ = seqConv R D m + seqConv (seqConv c (seqConv R R)) D m := seqConv_add_left _ _ _ m
      _ = seqConv R D m + seqConv c S m := by
        rw [seqConv_assoc]
      _ = seqConv D R m + seqConv c S m := by
        rw [show seqConv R D = seqConv D R from funext (seqConv_comm R D)]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          simp [Dseq, seqConv]
      | succ n =>
          have hRsucc : R (n + 1) = seqConv c R (n + 1) := by
            have h := rhoSeq_eq c hc0 (n + 1)
            simpa [R, deltaSeq_eq_zero_of_ne_zero (Nat.succ_ne_zero n)] using h
          have hmain : Dseq R (n + 1) =
              seqConv D R (n + 1) + seqConv c (Dseq R) (n + 1) := by
            unfold Dseq
            rw [hRsucc]
            exact Dseq_conv c R (n + 1)
          have hcD : seqConv c (Dseq R) (n + 1) = seqConv c S (n + 1) := by
            unfold seqConv
            conv_lhs => rw [Finset.sum_range_succ']
            conv_rhs => rw [Finset.sum_range_succ']
            rw [hc0]
            simp only [Measure.zero_conv, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : n - j < n + 1 := by
              have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              omega
            rw [show n + 1 - (j + 1) = n - j from by omega, ih (n - j) hlt]
          rw [hmain, hcD]
          exact (hS_rec (n + 1)).symm

/-! ### Support of the resolvent slices -/

/-- The set `A` in Theorem 12.17 is measurable. -/
private lemma measurableSet_A_of_eq {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0) :
    MeasurableSet A := by
  rcases hA with rfl | rfl
  · exact measurableSet_Ioi
  · exact measurableSet_Ici

/-- `A` is closed under addition. -/
private lemma add_mem_A_of_eq {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ A := by
  rcases hA with rfl | rfl
  · exact add_pos hx hy
  · exact add_nonneg hx hy

/-- The complement of `A` is closed under addition. -/
private lemma add_not_mem_A_of_eq {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    {x y : ℝ} (hx : x ∉ A) (hy : y ∉ A) : x + y ∉ A := by
  rcases hA with rfl | rfl
  · simp only [Set.mem_Ioi, not_lt] at hx hy ⊢
    linarith
  · simp only [Set.mem_Ici, not_le] at hx hy ⊢
    linarith

/-- Convolution of measures supported in an additive semigroup stays supported there. -/
private lemma conv_compl_eq_zero_of_add_closed {α β : Measure ℝ} [SFinite α] [SFinite β]
    {S : Set ℝ} (hS : MeasurableSet S)
    (hadd : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x + y ∈ S)
    (hα : α Sᶜ = 0) (hβ : β Sᶜ = 0) :
    (α ∗ β) Sᶜ = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add hS.compl]
  refine measure_mono_null (t := (Sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Sᶜ)) ?_ ?_
  · intro q hq
    simp only [Set.mem_preimage, Set.mem_compl_iff] at hq
    by_cases hx : q.1 ∈ S
    · right
      refine ⟨trivial, ?_⟩
      simp only [Set.mem_compl_iff]
      intro hy
      exact hq (hadd hx hy)
    · exact Or.inl ⟨by simpa using hx, trivial⟩
  · refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hα, zero_mul]
    · rw [Measure.prod_prod, hβ, mul_zero]

/-- A finite sum of measures supported in a set stays supported there. -/
private lemma finsetSum_apply_compl_eq_zero {ι : Type*} (t : Finset ι) (f : ι → Measure ℝ)
    {S : Set ℝ} (h : ∀ i ∈ t, f i Sᶜ = 0) : (∑ i ∈ t, f i) Sᶜ = 0 := by
  rw [Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi

/-- Natural scalar multiplication preserves support. -/
private lemma nsmul_apply_eq_zero (k : ℕ) (μ : Measure ℝ) {S : Set ℝ} (h : μ S = 0) :
    (k • μ) S = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, Measure.add_apply, ih, h, add_zero]

/-- Time weighting preserves support. -/
private lemma Dseq_compl_eq_zero (c : ℕ → Measure ℝ) {S : Set ℝ}
    (hc : ∀ n, c n S = 0) (n : ℕ) : Dseq c n S = 0 := by
  unfold Dseq
  exact nsmul_apply_eq_zero n (c n) (hc n)

/-- The resolvent slices at positive times are supported in `A`. -/
private lemma rhoSeq_compl_eq_zero (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)]
    (hc0 : c 0 = 0) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n Aᶜ = 0) :
    ∀ n, n ≠ 0 → rhoSeq c n Aᶜ = 0 := by
  let hRfin : ∀ k, IsFiniteMeasure (rhoSeq c k) :=
    rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n =>
          have hRsucc : rhoSeq c (n + 1) = seqConv c (rhoSeq c) (n + 1) := by
            have h := rhoSeq_eq c hc0 (n + 1)
            simpa [deltaSeq_eq_zero_of_ne_zero (Nat.succ_ne_zero n)] using h
          rw [hRsucc]
          unfold seqConv
          rw [Measure.finsetSum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          by_cases hk0 : k = 0
          · subst k
            rw [hc0]
            simp
          · have hck : c k Aᶜ = 0 := hcA k
            by_cases hlast : n + 1 - k = 0
            · have hR0 : rhoSeq c (n + 1 - k) = Measure.dirac 0 := by
                rw [hlast]
                exact rhoSeq_zero c
              rw [hR0, Measure.conv_dirac_zero]
              exact hck
            · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
              have hlt : n + 1 - k < n + 1 := by omega
              have hRsub : rhoSeq c (n + 1 - k) Aᶜ = 0 := ih (n + 1 - k) hlt hlast
              exact conv_compl_eq_zero_of_add_closed (measurableSet_A_of_eq hA)
                (fun x y hx hy => add_mem_A_of_eq hA hx hy) hck hRsub

/-- The resolvent slices at positive times are supported in the complement of `A`. -/
private lemma rhoSeq_A_eq_zero (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)]
    (hc0 : c 0 = 0) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n A = 0) :
    ∀ n, n ≠ 0 → rhoSeq c n A = 0 := by
  let hRfin : ∀ k, IsFiniteMeasure (rhoSeq c k) :=
    rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n =>
          have hRsucc : rhoSeq c (n + 1) = seqConv c (rhoSeq c) (n + 1) := by
            have h := rhoSeq_eq c hc0 (n + 1)
            simpa [deltaSeq_eq_zero_of_ne_zero (Nat.succ_ne_zero n)] using h
          rw [hRsucc]
          unfold seqConv
          rw [Measure.finsetSum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          by_cases hk0 : k = 0
          · subst k
            rw [hc0]
            simp
          · have hck : c k A = 0 := hcA k
            by_cases hlast : n + 1 - k = 0
            · have hR0 : rhoSeq c (n + 1 - k) = Measure.dirac 0 := by
                rw [hlast]
                exact rhoSeq_zero c
              rw [hR0, Measure.conv_dirac_zero]
              exact hck
            · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
              have hlt : n + 1 - k < n + 1 := by omega
              have hRsub : rhoSeq c (n + 1 - k) A = 0 := ih (n + 1 - k) hlt hlast
              have hconv := conv_compl_eq_zero_of_add_closed
                (S := Aᶜ) (measurableSet_A_of_eq hA).compl
                (fun x y hx hy => by
                  have hx' : x ∉ A := by simpa using hx
                  have hy' : y ∉ A := by simpa using hy
                  simpa using add_not_mem_A_of_eq hA hx' hy')
                (by simpa using hck) (by simpa using hRsub)
              simpa using hconv

/-- The first summand `ρ ∗ Dχ` is supported in `A`. -/
private lemma seqConv_rho_Dseq_compl_eq_zero (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)]
    (hc0 : c 0 = 0) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n Aᶜ = 0) (n : ℕ) :
    seqConv (rhoSeq c) (Dseq c) n Aᶜ = 0 := by
  let hRfin : ∀ k, IsFiniteMeasure (rhoSeq c k) :=
    rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hDfin : ∀ k, IsFiniteMeasure (Dseq c k) :=
    fun k => Dseq_isFiniteMeasure c (fun _ => inferInstance) k
  have hR : ∀ k, k ≠ 0 → rhoSeq c k Aᶜ = 0 := rhoSeq_compl_eq_zero c hc0 hA hcA
  have hD : ∀ k, Dseq c k Aᶜ = 0 := fun k => Dseq_compl_eq_zero c hcA k
  unfold seqConv
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases hk0 : k = 0
  · subst k
    change (rhoSeq c 0 ∗ Dseq c n) Aᶜ = 0
    rw [rhoSeq_zero c, Measure.dirac_zero_conv]
    exact hD n
  · exact conv_compl_eq_zero_of_add_closed (measurableSet_A_of_eq hA)
      (fun x y hx hy => add_mem_A_of_eq hA hx hy) (hR k hk0) (hD (n - k))

/-- The second summand `ρ' ∗ Dψ` is supported in the complement of `A`. -/
private lemma seqConv_rho_Dseq_A_eq_zero (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)]
    (hc0 : c 0 = 0) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n A = 0) (n : ℕ) :
    seqConv (rhoSeq c) (Dseq c) n A = 0 := by
  let hRfin : ∀ k, IsFiniteMeasure (rhoSeq c k) :=
    rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hDfin : ∀ k, IsFiniteMeasure (Dseq c k) :=
    fun k => Dseq_isFiniteMeasure c (fun _ => inferInstance) k
  have hR : ∀ k, k ≠ 0 → rhoSeq c k A = 0 := rhoSeq_A_eq_zero c hc0 hA hcA
  have hD : ∀ k, Dseq c k A = 0 := fun k => Dseq_compl_eq_zero c hcA k
  unfold seqConv
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases hk0 : k = 0
  · subst k
    change (rhoSeq c 0 ∗ Dseq c n) A = 0
    rw [rhoSeq_zero c, Measure.dirac_zero_conv]
    exact hD n
  · have hconv := conv_compl_eq_zero_of_add_closed
      (S := Aᶜ) (measurableSet_A_of_eq hA).compl
      (fun x y hx hy => by
        have hx' : x ∉ A := by simpa using hx
        have hy' : y ∉ A := by simpa using hy
        simpa using add_not_mem_A_of_eq hA hx' hy')
      (by simpa using hR k hk0) (by simpa using hD (n - k))
    simpa using hconv

/-- Sequence convolution can be cancelled on the left when the left sequence starts at `δ₀`. -/
private lemma seqConv_left_cancel_delta (U X Y : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (U n)] [∀ n, IsFiniteMeasure (X n)] [∀ n, IsFiniteMeasure (Y n)]
    (hU0 : U 0 = Measure.dirac (0 : ℝ))
    (h : ∀ n, seqConv U X n = seqConv U Y n) :
    ∀ n, X n = Y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          have h0 := h 0
          simpa [seqConv, hU0] using h0
      | succ n =>
          have hXsum : seqConv U X (n + 1) =
              (∑ k ∈ Finset.range (n + 1), U (k + 1) ∗ X (n - k)) + X (n + 1) := by
            unfold seqConv
            rw [Finset.sum_range_succ']
            simp only [Nat.add_sub_add_right, Nat.sub_zero]
            have hf0 : U 0 ∗ X (n + 1) = X (n + 1) := by
              rw [hU0]
              exact Measure.dirac_zero_conv _
            rw [hf0]
          have hYsum : seqConv U Y (n + 1) =
              (∑ k ∈ Finset.range (n + 1), U (k + 1) ∗ Y (n - k)) + Y (n + 1) := by
            unfold seqConv
            rw [Finset.sum_range_succ']
            simp only [Nat.add_sub_add_right, Nat.sub_zero]
            have hf0 : U 0 ∗ Y (n + 1) = Y (n + 1) := by
              rw [hU0]
              exact Measure.dirac_zero_conv _
            rw [hf0]
          have hS : (∑ k ∈ Finset.range (n + 1), U (k + 1) ∗ X (n - k)) =
              (∑ k ∈ Finset.range (n + 1), U (k + 1) ∗ Y (n - k)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hklt : k < n + 1 := Finset.mem_range.mp hk
            have hlt : n - k < n + 1 := by omega
            rw [ih (n - k) hlt]
          let hSX : IsFiniteMeasure (∑ k ∈ Finset.range (n + 1), U (k + 1) ∗ X (n - k)) := by
            apply isFiniteMeasure_finsetSum
            intro k _
            let h1 : IsFiniteMeasure (U (k + 1)) := inferInstance
            let h2 : IsFiniteMeasure (X (n - k)) := inferInstance
            infer_instance
          have hXY := h (n + 1)
          rw [hXsum, hYsum, hS] at hXY
          exact (Measure.add_right_inj _ _ _).1 hXY

/-- Function-level commutativity of sequence convolution. -/
private lemma seqConv_comm_fun (a b : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (a n)]
    [∀ n, IsFiniteMeasure (b n)] :
    seqConv a b = seqConv b a :=
  funext (seqConv_comm a b)

/-- The equation `U ∗ Upos = U ∗ (ρ ∗ Dc + ρ' ∗ Dd)` obtained from the product rule. -/
private lemma seqConv_Upos_eq_seqConv_rho_D (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n) (n : ℕ) :
    seqConv (fun k => μ.convPower k) (Upos μ) n =
      seqConv (fun k => μ.convPower k)
        (fun k => seqConv (rhoSeq c) (Dseq c) k + seqConv (rhoSeq d) (Dseq d) k) n := by
  let U : ℕ → Measure ℝ := fun k => μ.convPower k
  let R := rhoSeq c
  let R' := rhoSeq d
  let V := seqConv R R'
  let Dc := Dseq c
  let Dd := Dseq d
  let S : ℕ → Measure ℝ := fun k => seqConv R Dc k + seqConv R' Dd k
  let hU : ∀ k, IsFiniteMeasure (U k) := fun _ => inferInstance
  let hR : ∀ k, IsFiniteMeasure (R k) := rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hR' : ∀ k, IsFiniteMeasure (R' k) := rhoSeq_isFiniteMeasure d (fun _ => inferInstance)
  let hDc : ∀ k, IsFiniteMeasure (Dc k) := fun k => Dseq_isFiniteMeasure c (fun _ => inferInstance) k
  let hDd : ∀ k, IsFiniteMeasure (Dd k) := fun k => Dseq_isFiniteMeasure d (fun _ => inferInstance) k
  let hV : ∀ k, IsFiniteMeasure (V k) := fun k =>
    seqConv_isFiniteMeasure R R' hR hR' k
  let hRR : ∀ k, IsFiniteMeasure (seqConv R R k) := fun k =>
    seqConv_isFiniteMeasure R R hR hR k
  let hR'R' : ∀ k, IsFiniteMeasure (seqConv R' R' k) := fun k =>
    seqConv_isFiniteMeasure R' R' hR' hR' k
  let hUpos : ∀ k, IsFiniteMeasure (Upos μ k) := fun k => by
    dsimp [Upos]
    split_ifs <;> infer_instance
  let hRDc : ∀ k, IsFiniteMeasure (seqConv R Dc k) := fun k =>
    seqConv_isFiniteMeasure R Dc hR hDc k
  let hR'Dd : ∀ k, IsFiniteMeasure (seqConv R' Dd k) := fun k =>
    seqConv_isFiniteMeasure R' Dd hR' hDd k
  let hS : ∀ k, IsFiniteMeasure (S k) := fun k => by
    let h1 : IsFiniteMeasure (seqConv R Dc k) := hRDc k
    let h2 : IsFiniteMeasure (seqConv R' Dd k) := hR'Dd k
    infer_instance
  let hRRDc : ∀ k, IsFiniteMeasure (seqConv (seqConv R R) Dc k) := fun k =>
    seqConv_isFiniteMeasure (seqConv R R) Dc hRR hDc k
  let hR'R'Dd : ∀ k, IsFiniteMeasure (seqConv (seqConv R' R') Dd k) := fun k =>
    seqConv_isFiniteMeasure (seqConv R' R') Dd hR'R' hDd k
  let hDseqV : ∀ k, IsFiniteMeasure (Dseq (seqConv R R') k) := fun k => by
    unfold Dseq
    let h1 : IsFiniteMeasure (seqConv R R' k) := hV k
    infer_instance
  -- The two product-rule terms, re-associated.
  have hAeq : seqConv (seqConv (seqConv R R) Dc) R' n =
      seqConv V (seqConv R Dc) n := by
    calc
      seqConv (seqConv (seqConv R R) Dc) R' n =
          seqConv (seqConv R R) (seqConv Dc R') n := seqConv_assoc _ _ _ n
      _ = seqConv (seqConv R R) (seqConv R' Dc) n := by
        rw [seqConv_comm_fun Dc R']
      _ = seqConv (seqConv (seqConv R R) R') Dc n :=
        (seqConv_assoc (seqConv R R) R' Dc n).symm
      _ = seqConv (seqConv R V) Dc n := by
        congr 1
        exact show seqConv (seqConv R R) R' = seqConv R V from
          funext (seqConv_assoc R R R')
      _ = seqConv (seqConv V R) Dc n := by
        rw [seqConv_comm_fun R V]
      _ = seqConv V (seqConv R Dc) n := seqConv_assoc V R Dc n
  have hBeq : seqConv R (seqConv (seqConv R' R') Dd) n =
      seqConv V (seqConv R' Dd) n := by
    calc
      seqConv R (seqConv (seqConv R' R') Dd) n =
          seqConv (seqConv R (seqConv R' R')) Dd n :=
        (seqConv_assoc R (seqConv R' R') Dd n).symm
      _ = seqConv (seqConv V R') Dd n := by
        congr 1
        exact show seqConv R (seqConv R' R') = seqConv V R' from
          funext fun k => (seqConv_assoc R R' R' k).symm
      _ = seqConv V (seqConv R' Dd) n := seqConv_assoc V R' Dd n
  -- D U = D V = D(R ∗ R') = A + B.
  have hDU : Dseq U n = Dseq V n := by
    unfold Dseq
    rw [show U n = V n from (hVeqU n).symm]
  have hDR_fun : Dseq R = seqConv (seqConv R R) Dc := by
    funext k
    change Dseq (rhoSeq c) k = seqConv (seqConv (rhoSeq c) (rhoSeq c)) (Dseq c) k
    exact Dseq_rhoSeq_eq c hc0 k
  have hDR'_fun : Dseq R' = seqConv (seqConv R' R') Dd := by
    funext k
    change Dseq (rhoSeq d) k = seqConv (seqConv (rhoSeq d) (rhoSeq d)) (Dseq d) k
    exact Dseq_rhoSeq_eq d hd0 k
  have hDconv : Dseq V n =
      seqConv (seqConv (seqConv R R) Dc) R' n +
        seqConv R (seqConv (seqConv R' R') Dd) n := by
    change Dseq (seqConv R R') n = _
    rw [Dseq_conv, hDR_fun, hDR'_fun]
  -- Combine with U = V.
  have hRHS : seqConv U S n =
      seqConv V (seqConv R Dc) n + seqConv V (seqConv R' Dd) n := by
    unfold S
    rw [seqConv_add_right U (seqConv R Dc) (seqConv R' Dd) n]
    rw [show U = V from funext fun k => (hVeqU k).symm]
  rw [← Dseq_convPower_eq_seqConv μ n, hDU, hDconv, hAeq, hBeq, hRHS]

/-- The positive-time convolution powers split into the two resolvent summands. -/
private lemma Upos_eq_seqConv_rho_D (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n) :
    ∀ n, Upos μ n = seqConv (rhoSeq c) (Dseq c) n + seqConv (rhoSeq d) (Dseq d) n := by
  let U : ℕ → Measure ℝ := fun k => μ.convPower k
  let S : ℕ → Measure ℝ := fun k =>
    seqConv (rhoSeq c) (Dseq c) k + seqConv (rhoSeq d) (Dseq d) k
  let hU : ∀ k, IsFiniteMeasure (U k) := fun _ => inferInstance
  let hUpos : ∀ k, IsFiniteMeasure (Upos μ k) := fun k => by
    dsimp [Upos]
    split_ifs <;> infer_instance
  let hR : ∀ k, IsFiniteMeasure (rhoSeq c k) := rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hR' : ∀ k, IsFiniteMeasure (rhoSeq d k) := rhoSeq_isFiniteMeasure d (fun _ => inferInstance)
  let hDc : ∀ k, IsFiniteMeasure (Dseq c k) := fun k => Dseq_isFiniteMeasure c (fun _ => inferInstance) k
  let hDd : ∀ k, IsFiniteMeasure (Dseq d k) := fun k => Dseq_isFiniteMeasure d (fun _ => inferInstance) k
  let hRDc : ∀ k, IsFiniteMeasure (seqConv (rhoSeq c) (Dseq c) k) := fun k =>
    seqConv_isFiniteMeasure (rhoSeq c) (Dseq c) hR hDc k
  let hR'Dd : ∀ k, IsFiniteMeasure (seqConv (rhoSeq d) (Dseq d) k) := fun k =>
    seqConv_isFiniteMeasure (rhoSeq d) (Dseq d) hR' hDd k
  let hS : ∀ k, IsFiniteMeasure (S k) := fun k => by
    let h1 : IsFiniteMeasure (seqConv (rhoSeq c) (Dseq c) k) := hRDc k
    let h2 : IsFiniteMeasure (seqConv (rhoSeq d) (Dseq d) k) := hR'Dd k
    infer_instance
  have hU0 : U 0 = Measure.dirac (0 : ℝ) := rfl
  have heq : ∀ n, seqConv U (Upos μ) n = seqConv U S n := by
    intro n
    exact seqConv_Upos_eq_seqConv_rho_D μ c d hc0 hd0 hVeqU n
  exact seqConv_left_cancel_delta U (Upos μ) S hU0 heq

/-- The resolvent product of `c` and `d` gives the convolution powers of `μ`. -/
private lemma rhoSeq_conv_eq_convPower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hcd : ∀ n, c n + d n = mSeq μ n + seqConv c d n) :
    ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n := by
  let R := rhoSeq c
  let R' := rhoSeq d
  let V := seqConv R R'
  let m := mSeq μ
  let hR : ∀ n, IsFiniteMeasure (R n) := rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hR' : ∀ n, IsFiniteMeasure (R' n) := rhoSeq_isFiniteMeasure d (fun _ => inferInstance)
  let hV : ∀ n, IsFiniteMeasure (V n) :=
    fun n => seqConv_isFiniteMeasure R R' hR hR' n
  let hΔ : ∀ n, IsFiniteMeasure (deltaSeq n) := fun n => by
    cases n with
    | zero =>
        change IsFiniteMeasure (Measure.dirac (0 : ℝ))
        infer_instance
    | succ n =>
        change IsFiniteMeasure (0 : Measure ℝ)
        infer_instance
  let hm : ∀ n, IsFiniteMeasure (m n) := fun n => by
    dsimp [m, mSeq]
    split_ifs <;> infer_instance
  let h_cR : ∀ n, IsFiniteMeasure (seqConv c R n) := fun n =>
    seqConv_isFiniteMeasure c R (fun _ => inferInstance) hR n
  let h_dR' : ∀ n, IsFiniteMeasure (seqConv d R' n) := fun n =>
    seqConv_isFiniteMeasure d R' (fun _ => inferInstance) hR' n
  let h_cd : ∀ n, IsFiniteMeasure (seqConv c d n) := fun n =>
    seqConv_isFiniteMeasure c d (fun _ => inferInstance) (fun _ => inferInstance) n
  let h_dV : ∀ n, IsFiniteMeasure (seqConv d V n) := fun n =>
    seqConv_isFiniteMeasure d V (fun _ => inferInstance) hV n
  let h_cV : ∀ n, IsFiniteMeasure (seqConv c V n) := fun n =>
    seqConv_isFiniteMeasure c V (fun _ => inferInstance) hV n
  let hRdV : ∀ n, IsFiniteMeasure (R n + seqConv d V n) := fun n => by
    let h1 : IsFiniteMeasure (R n) := hR n
    let h2 : IsFiniteMeasure (seqConv d V n) := h_dV n
    infer_instance
  have hA : ∀ n, V n = R' n + seqConv c V n := by
    intro n
    have hR_eq : R = fun k => deltaSeq k + seqConv c R k := funext (rhoSeq_eq c hc0)
    calc
      V n = seqConv (fun k => deltaSeq k + seqConv c R k) R' n := by
        change seqConv R R' n = _
        exact congrArg (fun f : ℕ → Measure ℝ => seqConv f R' n) hR_eq
      _ = seqConv deltaSeq R' n + seqConv (seqConv c R) R' n := seqConv_add_left _ _ _ n
      _ = R' n + seqConv c V n := by
        rw [seqConv_delta_left, seqConv_assoc]
  have hB : ∀ n, V n = R n + seqConv d V n := by
    intro n
    have hR'_eq : R' = fun k => deltaSeq k + seqConv d R' k := funext (rhoSeq_eq d hd0)
    calc
      V n = seqConv R (fun k => deltaSeq k + seqConv d R' k) n := by
        change seqConv R R' n = _
        exact congrArg (fun f : ℕ → Measure ℝ => seqConv R f n) hR'_eq
      _ = seqConv R deltaSeq n + seqConv R (seqConv d R') n := seqConv_add_right _ _ _ n
      _ = R n + seqConv d V n := by
        rw [seqConv_delta_right]
        have hconv : seqConv R (seqConv d R') n = seqConv d V n := by
          rw [← seqConv_assoc R d R']
          rw [show seqConv R d = seqConv d R from funext (seqConv_comm R d)]
          rw [seqConv_assoc d R R']
        rw [hconv]
  have hVrec : ∀ n, V n = deltaSeq n + seqConv m V n := by
    intro n
    have h2a : V n + V n = (R n + seqConv d V n) + (R' n + seqConv c V n) := by
      rw [← hB n, ← hA n]
    have h2b : (R n + seqConv d V n) + (R' n + seqConv c V n) =
        R n + R' n + seqConv c V n + seqConv d V n := by ac_rfl
    have hcd_fun : (fun k => c k + d k) = fun k => m k + seqConv c d k := funext hcd
    have h2c : R n + R' n + seqConv c V n + seqConv d V n =
        R n + R' n + seqConv m V n + seqConv (seqConv c d) V n := by
      calc
        R n + R' n + seqConv c V n + seqConv d V n =
            R n + R' n + (seqConv c V n + seqConv d V n) := by ac_rfl
        _ = R n + R' n + seqConv (fun k => c k + d k) V n := by
          rw [← seqConv_add_left c d V n]
        _ = R n + R' n + seqConv (fun k => m k + seqConv c d k) V n := by
          rw [hcd_fun]
        _ = R n + R' n + (seqConv m V n + seqConv (seqConv c d) V n) := by
          rw [seqConv_add_left m (seqConv c d) V n]
        _ = R n + R' n + seqConv m V n + seqConv (seqConv c d) V n := by ac_rfl
    have hR_n : R n = deltaSeq n + seqConv c R n := rhoSeq_eq c hc0 n
    have h4 : R n + R' n + seqConv m V n + seqConv (seqConv c d) V n =
        deltaSeq n + seqConv m V n + V n := by
      calc
        R n + R' n + seqConv m V n + seqConv (seqConv c d) V n =
            R n + R' n + seqConv m V n + seqConv c (seqConv d V) n := by
          rw [seqConv_assoc c d V n]
        _ = (deltaSeq n + seqConv c R n) + R' n + seqConv m V n +
              seqConv c (seqConv d V) n := by
          rw [hR_n]
        _ = deltaSeq n + seqConv m V n + R' n +
              (seqConv c R n + seqConv c (seqConv d V) n) := by ac_rfl
        _ = deltaSeq n + seqConv m V n + R' n +
              seqConv c (fun k => R k + seqConv d V k) n := by
          rw [← seqConv_add_right c R (seqConv d V) n]
        _ = deltaSeq n + seqConv m V n + R' n + seqConv c V n := by
          have hsumR : (fun k => R k + seqConv d V k) = V :=
            funext fun k => (hB k).symm
          rw [hsumR]
        _ = deltaSeq n + seqConv m V n + (R' n + seqConv c V n) := by ac_rfl
        _ = deltaSeq n + seqConv m V n + V n := by
          rw [hA n]
    have hVV : V n + V n = deltaSeq n + seqConv m V n + V n :=
      h2a.trans (h2b.trans (h2c.trans h4))
    exact (Measure.add_left_inj _ _ _).1 hVV
  intro n
  induction n with
  | zero =>
      have h0 := hVrec 0
      rw [seqConv_mSeq_apply] at h0
      simpa [deltaSeq, Measure.convPower] using h0
  | succ n ih =>
      change V (n + 1) = μ.convPower (n + 1)
      have ih' : V n = μ.convPower n := ih
      have hs := hVrec (n + 1)
      rw [seqConv_mSeq_apply] at hs
      rw [ite_eq_right (Nat.succ_ne_zero n)] at hs
      simp only [Nat.add_sub_cancel, deltaSeq_eq_zero_of_ne_zero (Nat.succ_ne_zero n),
        zero_add] at hs
      rw [hs, ih']
      change μ ∗ μ.convPower n = (μ.convPower n) ∗ μ
      rw [Measure.conv_comm]

/-- Restricting `α + β` to `S` recovers `α` when `α` is supported in `S` and `β` in `Sᶜ`. -/
private lemma restrict_eq_left_of_support {α β : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hα : α Sᶜ = 0) (hβ : β S = 0) :
    (α + β).restrict S = α := by
  have hα_restrict : α.restrict S = α := by
    have hzero : α.restrict Sᶜ = (0 : Measure ℝ) := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply MeasurableSet.univ]
      simpa using hα
    have hsplit := Measure.restrict_add_restrict_compl hS (μ := α)
    rw [hzero, add_zero] at hsplit
    exact hsplit
  have hβ_restrict : β.restrict S = (0 : Measure ℝ) := by
    rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply MeasurableSet.univ]
    simpa using hβ
  rw [Measure.restrict_add, hβ_restrict, add_zero, hα_restrict]

/-- The resolvent summand `P = ρ ∗ Dχ` solves `P = Dχ + c ∗ P`. -/
private lemma seqConv_rho_Dseq_eq (c : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)]
    (hc0 : c 0 = 0) (n : ℕ) :
    seqConv (rhoSeq c) (Dseq c) n =
      Dseq c n + seqConv c (seqConv (rhoSeq c) (Dseq c)) n := by
  let R := rhoSeq c
  let D := Dseq c
  let hR : ∀ k, IsFiniteMeasure (R k) := rhoSeq_isFiniteMeasure c (fun _ => inferInstance)
  let hD : ∀ k, IsFiniteMeasure (D k) := fun k => Dseq_isFiniteMeasure c (fun _ => inferInstance) k
  let hΔ : ∀ k, IsFiniteMeasure (deltaSeq k) := fun k => by
    cases k with
    | zero =>
        change IsFiniteMeasure (Measure.dirac (0 : ℝ))
        infer_instance
    | succ k =>
        change IsFiniteMeasure (0 : Measure ℝ)
        infer_instance
  let hcR : ∀ k, IsFiniteMeasure (seqConv c R k) := fun k =>
    seqConv_isFiniteMeasure c R (fun _ => inferInstance) hR k
  let hR_eq : R = fun k => deltaSeq k + seqConv c R k := funext (rhoSeq_eq c hc0)
  calc
    seqConv R D n = seqConv (fun k => deltaSeq k + seqConv c R k) D n := by
      exact congrArg (fun f : ℕ → Measure ℝ => seqConv f D n) hR_eq
    _ = seqConv deltaSeq D n + seqConv (seqConv c R) D n := seqConv_add_left _ _ _ n
    _ = D n + seqConv c (seqConv R D) n := by
      rw [seqConv_delta_left, seqConv_assoc]

/-- The value of `P = ρ ∗ Dχ` at time `0` vanishes. -/
private lemma seqConv_rho_Dseq_zero (c : ℕ → Measure ℝ) :
    seqConv (rhoSeq c) (Dseq c) 0 = 0 := by
  unfold seqConv Dseq
  simp

/-- The restricted convolution powers used in Theorem 12.17 (set to `0` at time `0`). -/
private noncomputable def aSeq (μ : Measure ℝ) (A : Set ℝ) : ℕ → Measure ℝ :=
  fun n => if n = 0 then 0 else (μ.convPower n).restrict A

/-- The sequence `aSeq` consists of finite measures. -/
private lemma aSeq_isFiniteMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set ℝ) (n : ℕ) :
    IsFiniteMeasure (aSeq μ A n) := by
  dsimp [aSeq]
  split_ifs with h0
  · infer_instance
  · infer_instance

/-- The sequence `aSeq` is supported in `A`. -/
private lemma aSeq_compl_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) (n : ℕ) : aSeq μ A n Aᶜ = 0 := by
  dsimp [aSeq]
  split_ifs with h0
  · simp
  · rw [Measure.restrict_apply hA.compl]
    have hd : Aᶜ ∩ A = (∅ : Set ℝ) := by ext x; simp
    rw [hd, measure_empty]

/-- The slices of `μ.convPower` restricted to `A` equal `ρ ∗ Dχ` at positive times. -/
private lemma aSeq_eq_seqConv_rho_D (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n)
    {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n Aᶜ = 0) (hdA : ∀ n, d n A = 0) :
    ∀ n, n ≠ 0 → aSeq μ A n = seqConv (rhoSeq c) (Dseq c) n := by
  intro n hn
  have hsplit : ∀ m, Upos μ m =
      seqConv (rhoSeq c) (Dseq c) m + seqConv (rhoSeq d) (Dseq d) m :=
    Upos_eq_seqConv_rho_D μ c d hc0 hd0 hVeqU
  have hP : ∀ m, seqConv (rhoSeq c) (Dseq c) m Aᶜ = 0 :=
    seqConv_rho_Dseq_compl_eq_zero c hc0 hA hcA
  have hQ : ∀ m, seqConv (rhoSeq d) (Dseq d) m A = 0 :=
    seqConv_rho_Dseq_A_eq_zero d hd0 hA hdA
  have hpow : μ.convPower n =
      seqConv (rhoSeq c) (Dseq c) n + seqConv (rhoSeq d) (Dseq d) n := by
    have hu : Upos μ n = μ.convPower n := by
      dsimp [Upos]
      rw [ite_eq_right hn]
    have h := hsplit n
    rw [hu] at h
    exact h
  rw [aSeq, ite_eq_right hn, hpow]
  exact restrict_eq_left_of_support (measurableSet_A_of_eq hA) (hP n) (hQ n)

/-- The recursion for the `A`-restricted convolution powers. -/
private lemma aSeq_succ_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n)
    {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n Aᶜ = 0) (hdA : ∀ n, d n A = 0) (n : ℕ) :
    aSeq μ A (n + 1) = Dseq c (n + 1) +
      ∑ j ∈ Finset.range n, c (j + 1) ∗ aSeq μ A (n - j) := by
  let R := rhoSeq c
  let D := Dseq c
  let P := seqConv R D
  have hP : ∀ m, seqConv (rhoSeq c) (Dseq c) m Aᶜ = 0 :=
    seqConv_rho_Dseq_compl_eq_zero c hc0 hA hcA
  have haP : ∀ m, m ≠ 0 → aSeq μ A m = P m := fun m hm =>
    aSeq_eq_seqConv_rho_D μ c d hc0 hd0 hVeqU hA hcA hdA m hm
  have hrec : P (n + 1) = D (n + 1) + seqConv c P (n + 1) :=
    seqConv_rho_Dseq_eq c hc0 (n + 1)
  have hseq : seqConv c P (n + 1) =
      ∑ j ∈ Finset.range n, c (j + 1) ∗ aSeq μ A (n - j) := by
    unfold seqConv
    rw [Finset.sum_range_succ']
    rw [hc0]
    simp only [Measure.zero_conv, add_zero]
    simp only [Nat.add_sub_add_right]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
    have hP0 : P 0 = 0 := seqConv_rho_Dseq_zero c
    rw [hP0, Measure.conv_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpos : n - j ≠ 0 := by
      have hjlt : j < n := Finset.mem_range.mp hj
      omega
    rw [haP (n - j) hpos]
  rw [haP (n + 1) (Nat.succ_ne_zero n), hrec, hseq]

/-! ### Integrals of `exp (-u x)` and the coefficient recurrence -/

/-- Elements of `A` are nonnegative. -/
private lemma nonneg_of_mem_A {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    {x : ℝ} (hx : x ∈ A) : 0 ≤ x := by
  rcases hA with rfl | rfl
  · exact le_of_lt hx
  · exact hx

/-- The exponential `x ↦ exp (-u x)`, `u ≥ 0`, is integrable against a finite measure supported
on `A`. -/
private lemma integrable_exp_neg_of_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 ≤ u) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hμ : μ Aᶜ = 0) :
    Integrable (fun x : ℝ => Real.exp (-u * x)) μ := by
  have hmeas : Measurable fun x : ℝ => Real.exp (-u * x) := by fun_prop
  have hae : ∀ᵐ x ∂μ, x ∈ A := by
    rw [ae_iff]
    change μ Aᶜ = 0
    exact hμ
  have hbound : ∀ᵐ x ∂μ, ‖Real.exp (-u * x)‖ ≤ 1 := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have hx0 : 0 ≤ x := nonneg_of_mem_A hA hx
    nlinarith
  exact Integrable.of_bound hmeas.aestronglyMeasurable 1 hbound

/-- The `exp (-u x)` transform of a convolution of measures supported on `A` factorizes. -/
private lemma integral_exp_neg_conv {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {u : ℝ} (hu : 0 ≤ u) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hα : α Aᶜ = 0) (hβ : β Aᶜ = 0) :
    ∫ x, Real.exp (-u * x) ∂(α ∗ β) =
      (∫ x, Real.exp (-u * x) ∂α) * (∫ x, Real.exp (-u * x) ∂β) := by
  have hsupp : (α ∗ β) Aᶜ = 0 :=
    conv_compl_eq_zero_of_add_closed (measurableSet_A_of_eq hA)
      (fun x y hx hy => add_mem_A_of_eq hA hx hy) hα hβ
  have hint : Integrable (fun x : ℝ => Real.exp (-u * x)) (α ∗ β) :=
    integrable_exp_neg_of_support hu hA hsupp
  rw [integral_conv hint]
  simp_rw [show ∀ x y : ℝ, Real.exp (-u * (x + y)) =
      Real.exp (-u * x) * Real.exp (-u * y) by
    intro x y
    rw [show -u * (x + y) = -u * x + -u * y by ring, Real.exp_add]]
  simp_rw [integral_const_mul, integral_mul_const]

/-- The `exp (-u x)` transform of a natural scalar multiple of a measure is scaled. -/
private lemma integral_exp_neg_nsmul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 ≤ u) {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hμ : μ Aᶜ = 0) (k : ℕ) :
    ∫ x, Real.exp (-u * x) ∂(k • μ) = (k : ℝ) * ∫ x, Real.exp (-u * x) ∂μ := by
  have hintμ : Integrable (fun x : ℝ => Real.exp (-u * x)) μ :=
    integrable_exp_neg_of_support hu hA hμ
  have hsuppk : ∀ j, (j • μ) Aᶜ = 0 := fun j => nsmul_apply_eq_zero j μ hμ
  induction k with
  | zero => simp
  | succ k ih =>
      have hintk : Integrable (fun x : ℝ => Real.exp (-u * x)) (k • μ) :=
        integrable_exp_neg_of_support hu hA (hsuppk k)
      rw [succ_nsmul, integral_add_measure hintk hintμ, ih]
      push_cast
      ring

/-- The `exp (-u x)` transforms of the slices of `χ`. -/
private noncomputable def fSeq (u : ℝ) (c : ℕ → Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-u * x) ∂ c n

/-- The `exp (-u x)` transforms of the `A`-restricted convolution powers. -/
private noncomputable def gSeq (μ : Measure ℝ) (A : Set ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  ∫ x, Real.exp (-u * x) ∂ aSeq μ A n

/-- The integrated recursion for the `A`-restricted convolution powers. -/
private lemma gSeq_succ_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c d : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (c n)] [∀ n, IsFiniteMeasure (d n)]
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n)
    {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hcA : ∀ n, c n Aᶜ = 0) (hdA : ∀ n, d n A = 0)
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    gSeq μ A u (n + 1) = ((n + 1 : ℕ) : ℝ) * fSeq u c (n + 1) +
      ∑ j ∈ Finset.range n, fSeq u c (j + 1) * gSeq μ A u (n - j) := by
  let hAseq : ∀ m, IsFiniteMeasure (aSeq μ A m) := fun m =>
    aSeq_isFiniteMeasure μ A m
  let hDfin : IsFiniteMeasure (Dseq c (n + 1)) :=
    Dseq_isFiniteMeasure c (fun _ => inferInstance) (n + 1)
  have hrec := aSeq_succ_eq μ c d hc0 hd0 hVeqU hA hcA hdA n
  have hD : Dseq c (n + 1) = (n + 1) • c (n + 1) := rfl
  have hDsupp : Dseq c (n + 1) Aᶜ = 0 :=
    Dseq_compl_eq_zero c hcA (n + 1)
  have hDint : Integrable (fun x : ℝ => Real.exp (-u * x)) (Dseq c (n + 1)) :=
    integrable_exp_neg_of_support hu hA hDsupp
  have htermInt : ∀ j ∈ Finset.range n,
      Integrable (fun x : ℝ => Real.exp (-u * x)) (c (j + 1) ∗ aSeq μ A (n - j)) := by
    intro j hj
    have hAsupp : aSeq μ A (n - j) Aᶜ = 0 :=
      aSeq_compl_eq_zero μ (measurableSet_A_of_eq hA) (n - j)
    have hconv_supp : (c (j + 1) ∗ aSeq μ A (n - j)) Aᶜ = 0 :=
      conv_compl_eq_zero_of_add_closed (measurableSet_A_of_eq hA)
        (fun x y hx hy => add_mem_A_of_eq hA hx hy) (hcA (j + 1)) hAsupp
    exact integrable_exp_neg_of_support hu hA hconv_supp
  have hsumFin : IsFiniteMeasure
      (∑ j ∈ Finset.range n, c (j + 1) ∗ aSeq μ A (n - j)) := by
    apply isFiniteMeasure_finsetSum
    intro j hj
    let h1 : IsFiniteMeasure (c (j + 1)) := inferInstance
    have h2 : IsFiniteMeasure (aSeq μ A (n - j)) := by
      dsimp [aSeq]
      split_ifs with h0
      · infer_instance
      · infer_instance
    infer_instance
  have hsumSupp : (∑ j ∈ Finset.range n, c (j + 1) ∗ aSeq μ A (n - j)) Aᶜ = 0 := by
    apply finsetSum_apply_compl_eq_zero
    intro j hj
    have hAsupp : aSeq μ A (n - j) Aᶜ = 0 :=
      aSeq_compl_eq_zero μ (measurableSet_A_of_eq hA) (n - j)
    exact conv_compl_eq_zero_of_add_closed (measurableSet_A_of_eq hA)
      (fun x y hx hy => add_mem_A_of_eq hA hx hy) (hcA (j + 1)) hAsupp
  have hsumInt : Integrable (fun x : ℝ => Real.exp (-u * x))
      (∑ j ∈ Finset.range n, c (j + 1) ∗ aSeq μ A (n - j)) :=
    integrable_exp_neg_of_support hu hA hsumSupp
  have hfinEq := congrArg (fun ν : Measure ℝ =>
    ∫ x, Real.exp (-u * x) ∂ν) hrec
  rw [integral_add_measure hDint hsumInt, integral_finsetSum_measure htermInt] at hfinEq
  dsimp [gSeq, fSeq]
  rw [hfinEq]
  rw [hD, integral_exp_neg_nsmul hu hA (hcA (n + 1)) (n + 1)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simpa [fSeq, gSeq] using
    integral_exp_neg_conv hu hA (hcA (j + 1))
      (aSeq_compl_eq_zero μ (measurableSet_A_of_eq hA) (n - j))

/-- A bounded sequence times a geometric sequence is summable. -/
private lemma summable_pow_mul_of_bound {a : ℕ → ℝ} {M r : ℝ} (ha : ∀ n, |a n| ≤ M)
    (hr : |r| < 1) :
    Summable fun n : ℕ => a n * r ^ n := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have hgeom : Summable fun n : ℕ => |r| ^ n := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_norm_geometric_of_norm_lt_one hnorm
  have hbound : Summable fun n : ℕ => M * |r| ^ n := hgeom.mul_left M
  refine Summable.of_norm_bounded hbound fun n => ?_
  calc
    ‖a n * r ^ n‖ = |a n| * |r| ^ n := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    _ ≤ M * |r| ^ n := by gcongr; exact ha n

/-- Bound for the derivative of a term in a power series. -/
private lemma norm_fderiv_term_le {f : ℕ → ℝ} {M r z : ℝ} (hfM : ∀ n, |f n| ≤ M)
    (hz : |z| < r) (n : ℕ) :
    ‖f n * ((n : ℝ) * z ^ (n - 1))‖ ≤ (M / r) * ((n : ℝ) * r ^ n) := by
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg z) hz
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hfM 0)
  cases n with
  | zero => simp
  | succ n =>
      have hzpow : |z| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg z) hz.le n
      calc
        ‖f (n + 1) * (((n + 1 : ℕ) : ℝ) * z ^ ((n + 1) - 1))‖ =
            |f (n + 1)| * (((n + 1 : ℕ) : ℝ) * |z| ^ n) := by
          rw [Nat.add_sub_cancel, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_pow, Nat.abs_cast]
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * |z| ^ n) := by
          exact mul_le_mul_of_nonneg_right (hfM (n + 1))
            (mul_nonneg (Nat.cast_nonneg (n + 1 : ℕ)) (pow_nonneg (abs_nonneg z) n))
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * r ^ n) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hzpow (Nat.cast_nonneg (n + 1 : ℕ))) hM0
        _ = (M / r) * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by
          rw [pow_succ']
          field_simp [ne_of_gt hrpos]

/-- The raw derivative series of `∑ f n z^n` equals its shifted derivative series when `f 0 = 0`. -/
private lemma raw_deriv_tsum_eq_shift (f : ℕ → ℝ) (hf0 : f 0 = 0) {z : ℝ}
    (hsum : Summable fun n : ℕ => f n * ((n : ℝ) * z ^ (n - 1))) :
    (∑' n : ℕ, f n * ((n : ℝ) * z ^ (n - 1))) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n := by
  have h := hsum.sum_add_tsum_nat_add 1
  have h0 : f 0 * (((0 : ℕ) : ℝ) * z ^ ((0 : ℕ) - 1)) = 0 := by simp [hf0]
  rw [Finset.sum_range_one, h0, zero_add] at h
  calc
    (∑' n : ℕ, f n * ((n : ℝ) * z ^ (n - 1))) =
        ∑' n : ℕ, f (n + 1) * (((n + 1 : ℕ) : ℝ) * z ^ ((n + 1) - 1)) := h.symm
    _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n := by
      refine tsum_congr fun n => ?_
      rw [Nat.add_sub_cancel]
      ring

/-- The coefficient identity obtained from the recurrence. -/
private lemma sum_range_mul_g_eq (f g : ℕ → ℝ) (hf0 : f 0 = 0)
    (hrec : ∀ n, g (n + 1) = ((n + 1 : ℕ) : ℝ) * f (n + 1) +
      ∑ i ∈ Finset.range n, f (i + 1) * g (n - i)) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k * g (n - k + 1)) =
      g (n + 1) - ((n + 1 : ℕ) : ℝ) * f (n + 1) := by
  have hsum : (∑ k ∈ Finset.range (n + 1), f k * g (n - k + 1)) =
      ∑ i ∈ Finset.range n, f (i + 1) * g (n - i) := by
    rw [Finset.sum_range_succ']
    have h0 : f 0 * g (n - 0 + 1) = 0 := by rw [hf0, zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub]
  rw [hsum]
  linarith [hrec n]

/-- Norm version of `summable_pow_mul_of_bound`. -/
private lemma summable_norm_pow_mul_of_bound {a : ℕ → ℝ} {M r : ℝ} (ha : ∀ n, |a n| ≤ M)
    (hr : |r| < 1) :
    Summable fun n : ℕ => ‖a n * r ^ n‖ := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  have hgeom : Summable fun n : ℕ => |r| ^ n := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_norm_geometric_of_norm_lt_one hnorm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left M)
  calc
    ‖a n * r ^ n‖ = |a n| * |r| ^ n := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    _ ≤ M * |r| ^ n := mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg r) n)

/-- If `g` obeys the convolution-power recursion with respect to `f`, then the generating series
solve the differential equation `(1 - f) exp G = 1`. -/
private lemma powerSeries_solution (f g : ℕ → ℝ) (M : ℝ)
    (hf0 : f 0 = 0) (hfM : ∀ n, |f n| ≤ M)
    (hg1 : ∀ n, |g n| ≤ 1)
    (hrec : ∀ n, g (n + 1) = ((n + 1 : ℕ) : ℝ) * f (n + 1) +
      ∑ i ∈ Finset.range n, f (i + 1) * g (n - i))
    {s : ℝ} (hs : |s| < 1) :
    Summable (fun n : ℕ => (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * s ^ (n + 1)) ∧
      (∑' n : ℕ, f n * s ^ n) =
        1 - Real.exp (-∑' n : ℕ, (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * s ^ (n + 1)) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hfM 0)
  let r : ℝ := (1 + |s|) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; nlinarith [abs_nonneg s]
  have hrpos : 0 < r := by dsimp [r]; nlinarith [abs_nonneg s]
  have hsr : |s| < r := by dsimp [r]; nlinarith [abs_nonneg s]
  have hr1 : r < 1 := by dsimp [r]; linarith [hs]
  have hnormr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hgeom_nr : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) hnormr
  have huF : Summable fun n : ℕ => (M / r) * ((n : ℝ) * r ^ n) :=
    hgeom_nr.mul_left (M / r)
  have huG : Summable fun n : ℕ => r ^ n := summable_geometric_of_norm_lt_one hnormr
  have hgeom_succ : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n := by
    refine (hgeom_nr.add huG).congr fun n => ?_
    push_cast
    ring
  have huFd : Summable fun n : ℕ => M * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
    hgeom_succ.mul_left M
  have hg_coef : ∀ (n : ℕ) (x : ℝ), |(g (n + 1) / ((n + 1 : ℕ) : ℝ)) * x| ≤ |x| := by
    intro n x
    have hden : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : |g (n + 1) / ((n + 1 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden]
      have hone : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (div_le_one hden).mpr (le_trans (hg1 (n + 1)) hone)
    rw [abs_mul]
    calc
      |g (n + 1) / ((n + 1 : ℕ) : ℝ)| * |x| ≤ 1 * |x| := by gcongr
      _ = |x| := by ring
  have hsum_target : Summable (fun n : ℕ => (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * s ^ (n + 1)) := by
    have h := summable_pow_mul_of_bound (a := fun n =>
      (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * s) (M := |s|)
      (fun n => hg_coef n s) hs
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using h
  have hball_open : IsOpen (Metric.ball (0 : ℝ) r) := Metric.isOpen_ball
  have hball_conn : IsPreconnected (Metric.ball (0 : ℝ) r) :=
    (convex_ball (0 : ℝ) r).isPreconnected
  have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hrpos
  let fFun : ℝ → ℝ := fun z => ∑' n : ℕ, f n * z ^ n
  let GFun : ℝ → ℝ := fun z => ∑' n : ℕ, (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * z ^ (n + 1)
  let fDer : ℝ → ℝ := fun z => ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n
  let GDer : ℝ → ℝ := fun z => ∑' n : ℕ, g (n + 1) * z ^ n
  -- Derivative of the `f` series.
  have hf_deriv_bound : ∀ z ∈ Metric.ball (0 : ℝ) r,
      Summable fun n : ℕ => ‖f n * ((n : ℝ) * z ^ (n - 1))‖ := by
    intro z hz
    have hzab : |z| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) huF
    exact norm_fderiv_term_le hfM hzab n
  have hf_hasDerivAt_raw : ∀ z ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt fFun (∑' n : ℕ, f n * ((n : ℝ) * z ^ (n - 1))) z := by
    intro z hz
    have hzero : (fun n : ℕ => f n * (0 : ℝ) ^ n) = fun _ => 0 := by
      funext n
      rcases n with _ | n
      · simp [hf0]
      · rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
    have hsum0 : Summable fun n : ℕ => f n * (0 : ℝ) ^ n := by
      rw [hzero]; exact summable_zero
    have hd : HasDerivAt (fun y : ℝ => ∑' n : ℕ, f n * y ^ n)
        (∑' n : ℕ, f n * ((n : ℝ) * z ^ (n - 1))) z :=
      hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℝ) (F := ℝ)
        (u := fun n : ℕ => (M / r) * ((n : ℝ) * r ^ n))
        (g := fun n : ℕ => fun y : ℝ => f n * y ^ n)
        (g' := fun n : ℕ => fun y : ℝ => f n * ((n : ℝ) * y ^ (n - 1)))
        huF hball_open hball_conn
        (fun n y _ => HasDerivAt.const_mul (f n) (hasDerivAt_pow n y))
        (fun n y hy => norm_fderiv_term_le hfM
          (by simpa [Metric.mem_ball, Real.dist_eq] using hy) n)
        h0ball hsum0 hz
    simpa [fFun] using hd
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℝ) r, HasDerivAt fFun (fDer z) z := by
    intro z hz
    have hsum := (hf_deriv_bound z hz).of_norm
    have hraw := hf_hasDerivAt_raw z hz
    have heq := raw_deriv_tsum_eq_shift f hf0 hsum
    rwa [heq] at hraw
  -- Derivative of the `G` series.
  have hG_hasDerivAt : ∀ z ∈ Metric.ball (0 : ℝ) r, HasDerivAt GFun (GDer z) z := by
    intro z hz
    have hzero : (fun n : ℕ => (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * (0 : ℝ) ^ (n + 1)) =
        fun _ => 0 := by
      funext n
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
    have hsum0 : Summable fun n : ℕ =>
        (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * (0 : ℝ) ^ (n + 1) := by
      rw [hzero]; exact summable_zero
    have hderiv_term : ∀ n : ℕ, ∀ y : ℝ, HasDerivAt
        (fun w : ℝ => (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * w ^ (n + 1))
        (g (n + 1) * y ^ n) y := by
      intro n y
      have h := HasDerivAt.const_mul (g (n + 1) / ((n + 1 : ℕ) : ℝ))
        (hasDerivAt_pow (n + 1) y)
      convert h using 1
      rw [Nat.add_sub_cancel]
      have hc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    have hd : HasDerivAt (fun y : ℝ => ∑' n : ℕ,
        (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * y ^ (n + 1))
        (∑' n : ℕ, g (n + 1) * z ^ n) z :=
      hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℝ) (F := ℝ)
        (u := fun n : ℕ => r ^ n)
        (g := fun n : ℕ => fun y : ℝ =>
          (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * y ^ (n + 1))
        (g' := fun n : ℕ => fun y : ℝ => g (n + 1) * y ^ n)
        huG hball_open hball_conn
        (fun n y _ => hderiv_term n y)
        (fun n y hy => by
          have hyab : |y| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          calc
            ‖g (n + 1) * y ^ n‖ = |g (n + 1)| * |y| ^ n := by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
            _ ≤ 1 * r ^ n := by
              exact mul_le_mul (hg1 (n + 1)) (pow_le_pow_left₀ (abs_nonneg y) hyab.le n)
                (pow_nonneg (abs_nonneg y) n) zero_le_one
            _ = r ^ n := by ring)
        h0ball hsum0 hz
    simpa [GFun, GDer] using hd
  -- The formal differential equation `f' = (1 - f) G'`.
  have hODE : ∀ z ∈ Metric.ball (0 : ℝ) r, fDer z = (1 - fFun z) * GDer z := by
    intro z hz
    have hzab : |z| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hz1 : |z| < 1 := lt_trans hzab hr1
    have hFnorm : Summable fun n : ℕ => ‖f n * z ^ n‖ :=
      summable_norm_pow_mul_of_bound hfM hz1
    have hGnorm : Summable fun n : ℕ => ‖g (n + 1) * z ^ n‖ :=
      summable_norm_pow_mul_of_bound (fun n => hg1 (n + 1)) hz1
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hFnorm hGnorm
    have hinner : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
        (f k * z ^ k) * (g (n - k + 1) * z ^ (n - k))) =
        (g (n + 1) - ((n + 1 : ℕ) : ℝ) * f (n + 1)) * z ^ n := by
      intro n
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (f k * z ^ k) * (g (n - k + 1) * z ^ (n - k)) =
            f k * g (n - k + 1) * z ^ n := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : z ^ k * z ^ (n - k) = z ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc
          (f k * z ^ k) * (g (n - k + 1) * z ^ (n - k)) =
              f k * g (n - k + 1) * (z ^ k * z ^ (n - k)) := by ring
          _ = f k * g (n - k + 1) * z ^ n := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_mul_g_eq f g hf0 hrec n]
    have hRHS : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (f k * z ^ k) * (g (n - k + 1) * z ^ (n - k))) =
        ∑' n : ℕ, (g (n + 1) - ((n + 1 : ℕ) : ℝ) * f (n + 1)) * z ^ n :=
      tsum_congr hinner
    have hGterm : Summable fun n : ℕ => g (n + 1) * z ^ n := hGnorm.of_norm
    have hFdterm_norm : Summable fun n : ℕ => ‖((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) huFd
      have hzpow : |z| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg z) hzab.le n
      calc
        ‖((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n‖ =
            ((n + 1 : ℕ) : ℝ) * |f (n + 1)| * |z| ^ n := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_pow, Nat.abs_cast]
        _ ≤ ((n + 1 : ℕ) : ℝ) * M * |z| ^ n := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hfM (n + 1)) (Nat.cast_nonneg _))
            (pow_nonneg (abs_nonneg z) n)
        _ ≤ ((n + 1 : ℕ) : ℝ) * M * r ^ n := by
          exact mul_le_mul_of_nonneg_left hzpow
            (mul_nonneg (Nat.cast_nonneg _) hM0)
        _ = M * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
    have hFdterm : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n :=
      hFdterm_norm.of_norm
    have hprod' : fFun z * GDer z = GDer z - fDer z := by
      calc
        fFun z * GDer z = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
            (f k * z ^ k) * (g (n - k + 1) * z ^ (n - k)) := hprod
        _ = ∑' n : ℕ, (g (n + 1) - ((n + 1 : ℕ) : ℝ) * f (n + 1)) * z ^ n := hRHS
        _ = ∑' n : ℕ, (g (n + 1) * z ^ n + (-(((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n))) := by
          refine tsum_congr fun n => ?_
          ring
        _ = (∑' n : ℕ, g (n + 1) * z ^ n) +
              ∑' n : ℕ, (-(((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n)) :=
          hGterm.tsum_add hFdterm.neg
        _ = GDer z - fDer z := by
          dsimp [GDer, fDer]
          simp only [tsum_neg]
          rw [sub_eq_add_neg]
    calc
      fDer z = GDer z - (GDer z - fDer z) := by ring
      _ = GDer z - fFun z * GDer z := by rw [hprod']
      _ = (1 - fFun z) * GDer z := by ring
  -- The product `(1 - f) exp G` is constant on the ball.
  let H : ℝ → ℝ := ((fun _ : ℝ => (1 : ℝ)) - fFun) * fun z => Real.exp (GFun z)
  have hH_deriv : ∀ z ∈ Metric.ball (0 : ℝ) r, HasDerivAt H 0 z := by
    intro z hz
    have hf := hf_deriv z hz
    have hG := hG_hasDerivAt z hz
    have hsub0 := (hasDerivAt_const z (1 : ℝ)).sub hf
    have hsub := hsub0.congr_deriv (by ring : (0 : ℝ) - fDer z = -fDer z)
    have hexp : HasDerivAt (fun w => Real.exp (GFun w)) (Real.exp (GFun z) * GDer z) z :=
      hG.exp
    have hprod := hsub.mul hexp
    convert hprod using 1
    simp only [Pi.sub_apply]
    rw [hODE z hz]
    ring
  have hH_diff : DifferentiableOn ℝ H (Metric.ball (0 : ℝ) r) := fun z hz =>
    (hH_deriv z hz).differentiableAt.differentiableWithinAt
  have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq] using hsr
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) r).isPreconnected hH_diff
    (fun z hz => (hH_deriv z hz).deriv) (Metric.mem_ball_self hrpos) hs_ball
  have hH0 : H 0 = 1 := by
    simp only [H, Pi.mul_apply, Pi.sub_apply]
    dsimp [fFun, GFun]
    have hf0sum : (∑' n : ℕ, f n * (0 : ℝ) ^ n) = 0 := by
      rw [tsum_eq_single 0]
      · simp [hf0]
      · intro n hn
        have hn0 : n ≠ 0 := hn
        rw [zero_pow hn0, mul_zero]
    have hG0 : (∑' n : ℕ, (g (n + 1) / ((n + 1 : ℕ) : ℝ)) * (0 : ℝ) ^ (n + 1)) = 0 := by
      simp
    rw [hf0sum, hG0]
    simp
  have hHs : (1 - fFun s) * Real.exp (GFun s) = 1 := by
    have := hconst
    rw [hH0] at this
    simpa [H] using this.symm
  have hfs : fFun s = 1 - Real.exp (-GFun s) := by
    have h1 : 1 - fFun s = Real.exp (-GFun s) := by
      rw [Real.exp_neg]
      exact eq_inv_of_mul_eq_one_left hHs
    linarith
  refine ⟨hsum_target, ?_⟩
  simpa [fFun, GFun] using hfs

/-- The `A`-integral of `exp (-u x)` against a convolution power is `gSeq`. -/
private lemma integral_restrict_convPower_eq_gSeq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (u : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∫ x in A, Real.exp (-u * x) ∂ μ.convPower n = gSeq μ A u n := by
  dsimp [gSeq, aSeq]
  rw [ite_eq_right hn]

/-- The `u`-exponential `s`-generating integral over `χ` is the sum of its time slices. -/
private lemma integral_spow_exp_eq_tsum_fSeq {χ : Measure (ℕ × ℝ)} [IsFiniteMeasure χ]
    {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hχA : χ {p | p.2 ∉ A} = 0) {u s : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    ∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂χ =
      ∑' n : ℕ, s ^ n * fSeq u (slice χ) n := by
  let F : ℕ × ℝ → ℝ := fun p => s ^ p.1 * Real.exp (-u * p.2)
  have hmeas : Measurable F := by
    dsimp [F]
    exact (measurable_spow_fst s).mul (by fun_prop)
  have haeA : ∀ᵐ p ∂χ, p.2 ∈ A := by
    rw [ae_iff]
    change χ {p : ℕ × ℝ | p.2 ∉ A} = 0
    exact hχA
  have hbound : ∀ᵐ p ∂χ, ‖F p‖ ≤ 1 := by
    filter_upwards [haeA] with p hp
    have h1 : ‖s ^ p.1‖ ≤ 1 := norm_spow_fst_le_one hs p
    have h2 : ‖Real.exp (-u * p.2)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      have hp0 : 0 ≤ p.2 := nonneg_of_mem_A hA hp
      nlinarith
    calc
      ‖F p‖ = ‖s ^ p.1‖ * ‖Real.exp (-u * p.2)‖ := by
        simp [F, Real.norm_eq_abs]
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have hχint : Integrable F χ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 hbound
  have hχeq : χ = Measure.sum fun n : ℕ => (slice χ n).map (fun x : ℝ => (n, x)) :=
    measure_eq_sum_slice_map χ
  have hsumint : Integrable F (Measure.sum fun n : ℕ =>
      (slice χ n).map (fun x : ℝ => (n, x))) := by
    rw [hχeq] at hχint
    exact hχint
  calc
    ∫ p, F p ∂χ =
        ∫ p, F p ∂(Measure.sum fun n : ℕ =>
          (slice χ n).map (fun x : ℝ => (n, x))) :=
      congrArg (fun ν : Measure (ℕ × ℝ) => ∫ p, F p ∂ν) hχeq
    _ = ∑' n : ℕ, ∫ p, F p ∂((slice χ n).map (fun x : ℝ => (n, x))) :=
      integral_sum_measure hsumint
    _ = ∑' n : ℕ, s ^ n * fSeq u (slice χ) n := by
      refine tsum_congr fun n => ?_
      rw [integral_map measurable_prodMk_left.aemeasurable hmeas.aestronglyMeasurable]
      dsimp [F]
      rw [integral_const_mul]
      rfl

/-- The `exp (-u x)` integral over `aSeq` is bounded by one. -/
private lemma abs_gSeq_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set ℝ} (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0) (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    |gSeq μ A u n| ≤ 1 := by
  have hAmeas : MeasurableSet A := measurableSet_A_of_eq hA
  have hsupp : aSeq μ A n Aᶜ = 0 := aSeq_compl_eq_zero μ hAmeas n
  have hfin : IsFiniteMeasure (aSeq μ A n) := aSeq_isFiniteMeasure μ A n
  have haeA : ∀ᵐ x ∂aSeq μ A n, x ∈ A := by
    rw [ae_iff]
    change aSeq μ A n Aᶜ = 0
    exact hsupp
  have hbound : ∀ᵐ x ∂aSeq μ A n, ‖Real.exp (-u * x)‖ ≤ 1 := by
    filter_upwards [haeA] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have hx0 : 0 ≤ x := nonneg_of_mem_A hA hx
    nlinarith
  have hle : (aSeq μ A n).real Set.univ ≤ 1 := by
    dsimp [aSeq]
    split_ifs with h0
    · simp
    · rw [Measure.real_def]
      have hA_le : (μ.convPower n).restrict A Set.univ ≤ 1 := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        calc
          (μ.convPower n) A ≤ (μ.convPower n) Set.univ :=
            measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have := ENNReal.toReal_mono (ENNReal.one_ne_top) hA_le
      simpa using this
  have hint : Integrable (fun x : ℝ => Real.exp (-u * x)) (aSeq μ A n) :=
    integrable_exp_neg_of_support hu hA hsupp
  calc
    |gSeq μ A u n| = ‖∫ x, Real.exp (-u * x) ∂ aSeq μ A n‖ := rfl
    _ ≤ 1 * (aSeq μ A n).real Set.univ := norm_integral_le_of_norm_le_const hbound
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- [kallenberg2021], Theorem 12.17: integrating `s ^ p.1` against the Wiener–Hopf
factorization of measures on `ℕ × ℝ` gives the scalar factorization. -/
theorem one_sub_mul_eq_of_factorization
    {χ ψ : Measure (ℕ × ℝ)} [IsFiniteMeasure χ] [IsFiniteMeasure ψ]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : χ + ψ = (Measure.dirac 1).prod μ + χ ∗ ψ) {s : ℝ} (hs : |s| < 1) :
    1 - s = (1 - ∫ p, s ^ p.1 ∂χ) * (1 - ∫ p, s ^ p.1 ∂ψ) := by
  have hmeas : Measurable fun p : ℕ × ℝ => s ^ p.1 := measurable_spow_fst s
  have hbound : ∀ p : ℕ × ℝ, ‖s ^ p.1‖ ≤ 1 := norm_spow_fst_le_one hs
  have hχ_int : Integrable (fun p : ℕ × ℝ => s ^ p.1) χ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hψ_int : Integrable (fun p : ℕ × ℝ => s ^ p.1) ψ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hm_int : Integrable (fun p : ℕ × ℝ => s ^ p.1) ((Measure.dirac 1).prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hconv_int : Integrable (fun p : ℕ × ℝ => s ^ p.1) (χ ∗ ψ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hint : (∫ p, s ^ p.1 ∂χ) + (∫ p, s ^ p.1 ∂ψ) =
      (∫ p, s ^ p.1 ∂((Measure.dirac 1).prod μ)) + (∫ p, s ^ p.1 ∂(χ ∗ ψ)) := by
    have h' := congrArg (fun ν : Measure (ℕ × ℝ) => ∫ p, s ^ p.1 ∂ν) h
    simpa only [integral_add_measure hχ_int hψ_int,
      integral_add_measure hm_int hconv_int] using h'
  have hdirac : (∫ p, s ^ p.1 ∂((Measure.dirac 1).prod μ)) = s := by
    rw [Measure.dirac_prod,
      integral_map measurable_prodMk_left.aemeasurable hmeas.aestronglyMeasurable]
    simp [integral_const, Measure.real_def]
  have hconv : (∫ p, s ^ p.1 ∂(χ ∗ ψ)) =
      (∫ p, s ^ p.1 ∂χ) * (∫ p, s ^ p.1 ∂ψ) := by
    rw [integral_conv hconv_int]
    simp_rw [Prod.fst_add, pow_add, integral_const_mul, integral_mul_const]
  rw [hdirac, hconv] at hint
  linarith

/-- [kallenberg2021], Theorem 12.17: the `s`-generating integral over `χ` is the exponential of
the time series of `A`-restricted convolution powers of `μ`. -/
theorem integral_transform_eq_one_sub_exp
    {χ ψ : Measure (ℕ × ℝ)} [IsFiniteMeasure χ] [IsFiniteMeasure ψ]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : A = Set.Ioi 0 ∨ A = Set.Ici 0)
    (hχ0 : χ ({0} ×ˢ Set.univ) = 0) (hψ0 : ψ ({0} ×ˢ Set.univ) = 0)
    (hχA : χ {p | p.2 ∉ A} = 0) (hψA : ψ {p | p.2 ∈ A} = 0)
    (h : χ + ψ = (Measure.dirac 1).prod μ + χ ∗ ψ) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    (Summable fun n : ℕ ↦
        s ^ (n + 1) / (n + 1) * ∫ x in A, Real.exp (-u * x) ∂μ.convPower (n + 1)) ∧
      ∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂χ =
        1 - Real.exp (-∑' n : ℕ,
          s ^ (n + 1) / (n + 1) * ∫ x in A, Real.exp (-u * x) ∂μ.convPower (n + 1)) := by
  let c : ℕ → Measure ℝ := slice χ
  let d : ℕ → Measure ℝ := slice ψ
  let hcfin : ∀ n, IsFiniteMeasure (c n) := fun n => baxterAlgebraSliceIsFiniteMeasure χ n
  let hdfin : ∀ n, IsFiniteMeasure (d n) := fun n => baxterAlgebraSliceIsFiniteMeasure ψ n
  have hAmeas : MeasurableSet A := measurableSet_A_of_eq hA
  have hc0 : c 0 = 0 := by
    change slice χ 0 = 0
    rw [← Measure.measure_univ_eq_zero, slice_apply _ _ MeasurableSet.univ]
    simpa using hχ0
  have hd0 : d 0 = 0 := by
    change slice ψ 0 = 0
    rw [← Measure.measure_univ_eq_zero, slice_apply _ _ MeasurableSet.univ]
    simpa using hψ0
  have hcA : ∀ n, c n Aᶜ = 0 := by
    intro n
    change slice χ n Aᶜ = 0
    rw [slice_apply _ _ hAmeas.compl]
    refine measure_mono_null ?_ hχA
    intro p hp
    exact hp.2
  have hdA : ∀ n, d n A = 0 := by
    intro n
    change slice ψ n A = 0
    rw [slice_apply _ _ hAmeas]
    refine measure_mono_null ?_ hψA
    intro p hp
    exact hp.2
  have hcd : ∀ n, c n + d n = mSeq μ n + seqConv c d n := by
    intro n
    exact slice_factorization_eq h n
  have hVeqU : ∀ n, seqConv (rhoSeq c) (rhoSeq d) n = μ.convPower n :=
    rhoSeq_conv_eq_convPower μ c d hc0 hd0 hcd
  have hg_rec : ∀ n : ℕ, gSeq μ A u (n + 1) = ((n + 1 : ℕ) : ℝ) * fSeq u c (n + 1) +
      ∑ i ∈ Finset.range n, fSeq u c (i + 1) * gSeq μ A u (n - i) := by
    intro n
    exact gSeq_succ_eq μ c d hc0 hd0 hVeqU hA hcA hdA hu n
  have hf0 : fSeq u c 0 = 0 := by
    dsimp [fSeq]
    rw [hc0]
    simp
  have hf_bound : ∀ n : ℕ, |fSeq u c n| ≤ χ.real Set.univ := by
    intro n
    have hsupp : c n Aᶜ = 0 := hcA n
    have haeA : ∀ᵐ x ∂c n, x ∈ A := by
      rw [ae_iff]
      change c n Aᶜ = 0
      exact hsupp
    have hb : ∀ᵐ x ∂c n, ‖Real.exp (-u * x)‖ ≤ 1 := by
      filter_upwards [haeA] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      have hx0 : 0 ≤ x := nonneg_of_mem_A hA hx
      nlinarith
    have hle1 : |fSeq u c n| ≤ (c n).real Set.univ := by
      calc
        |fSeq u c n| = ‖∫ x, Real.exp (-u * x) ∂ c n‖ := rfl
        _ ≤ 1 * (c n).real Set.univ := norm_integral_le_of_norm_le_const hb
        _ = (c n).real Set.univ := one_mul _
    have hcle : c n Set.univ ≤ χ Set.univ := by
      change slice χ n Set.univ ≤ χ Set.univ
      rw [slice_apply _ _ MeasurableSet.univ]
      exact measure_mono (Set.subset_univ _)
    have hreal : (c n).real Set.univ ≤ χ.real Set.univ := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top χ Set.univ) hcle
    exact hle1.trans hreal
  have hg_bound : ∀ n : ℕ, |gSeq μ A u n| ≤ 1 :=
    fun n => abs_gSeq_le_one μ hA u hu n
  have hps := powerSeries_solution (fun n => fSeq u c n) (fun n => gSeq μ A u n)
    (χ.real Set.univ) hf0 hf_bound hg_bound hg_rec hs
  have hsumm : Summable fun n : ℕ ↦
      s ^ (n + 1) / (n + 1) * ∫ x in A, Real.exp (-u * x) ∂μ.convPower (n + 1) := by
    refine hps.1.congr fun n => ?_
    rw [integral_restrict_convPower_eq_gSeq μ u (n + 1) (Nat.succ_ne_zero n)]
    push_cast
    ring
  refine ⟨hsumm, ?_⟩
  have hleft : (∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂χ) =
      ∑' n : ℕ, fSeq u c n * s ^ n := by
    calc
      ∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂χ =
          ∑' n : ℕ, s ^ n * fSeq u (slice χ) n :=
        integral_spow_exp_eq_tsum_fSeq hA hχA hs hu
      _ = ∑' n : ℕ, fSeq u (slice χ) n * s ^ n := tsum_congr fun n => mul_comm _ _
      _ = ∑' n : ℕ, fSeq u c n * s ^ n := rfl
  have htsum_eq : (∑' n : ℕ, s ^ (n + 1) / (n + 1) *
      ∫ x in A, Real.exp (-u * x) ∂μ.convPower (n + 1)) =
      ∑' n : ℕ, (gSeq μ A u (n + 1) / ((n + 1 : ℕ) : ℝ)) * s ^ (n + 1) := by
    refine tsum_congr fun n => ?_
    rw [integral_restrict_convPower_eq_gSeq μ u (n + 1) (Nat.succ_ne_zero n)]
    push_cast
    ring
  rw [hleft, htsum_eq, hps.2]

end Kallenberg.Internal.Renewal
