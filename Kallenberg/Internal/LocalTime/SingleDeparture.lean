/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.ClockExistence
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.LocalTime.RegenerativeSets
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.JumpProcess.Basic
public import Kallenberg.Internal.PointProcesses.ExponentialSpacing
import all Kallenberg.Internal.PointProcesses.ExponentialSpacing
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Probability.Distributions.Exponential
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: One infinite excursion with unit mass

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionLimits`. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

private abbrev ExpSpace : Type := NullMeasurableSpace ℝ (expMeasure 1)

private noncomputable def expP : Measure ExpSpace := (expMeasure 1).completion

private noncomputable def toR (ω : ExpSpace) : ℝ := ω

private lemma measurable_toR : Measurable toR := by
  intro A hA
  have h : toR ⁻¹' A = (show Set ExpSpace from A) := by
    ext x
    rfl
  rw [h]
  exact MeasurableSet.nullMeasurableSet hA

noncomputable section

private lemma expP_isProbability : IsProbabilityMeasure expP := by
  refine ⟨?_⟩
  have h : expP Set.univ = expMeasure 1 Set.univ :=
    Measure.completion_apply (expMeasure 1) (Set.univ : Set ℝ)
  rw [h]
  exact (isProbabilityMeasure_expMeasure one_pos).measure_univ

local instance singleDepartureExpPIsProbability : IsProbabilityMeasure expP :=
  expP_isProbability

private lemma expP_isComplete : expP.IsComplete := by
  refine ⟨fun s hs => ?_⟩
  have h : expP s = (expMeasure 1 : Measure ℝ) s :=
    Measure.completion_apply (expMeasure 1) s
  rw [h] at hs
  exact NullMeasurableSet.of_null hs

private noncomputable def tail (s : ℝ≥0) : Set ExpSpace := {ω | (s : ℝ) < toR ω}

private noncomputable def head (s : ℝ≥0) : Set ExpSpace := {ω | toR ω ≤ (s : ℝ)}

private lemma tail_eq_Ioi (s : ℝ≥0) : (tail s : Set ℝ) = Set.Ioi (s : ℝ) := by
  ext x
  rfl

private lemma expP_tail (s : ℝ≥0) : expP (tail s) = ENNReal.ofReal (Real.exp (-(s : ℝ))) := by
  have h : expP (tail s) = (expMeasure 1 : Measure ℝ) (tail s) :=
    Measure.completion_apply (expMeasure 1) (tail s)
  rw [h, tail_eq_Ioi, Kallenberg.Internal.PointProcesses.expMeasure_Ioi_eq 1 one_pos (NNReal.coe_nonneg s)]
  norm_num

private lemma expP_tail_real (s : ℝ≥0) : expP.real (tail s) = Real.exp (-(s : ℝ)) := by
  rw [measureReal_def, expP_tail]
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

private lemma tail_measurable (s : ℝ≥0) : MeasurableSet (tail s) :=
  measurable_toR measurableSet_Ioi

private lemma head_eq_compl_tail (s : ℝ≥0) : head s = (tail s)ᶜ := by
  ext ω
  simp [head, tail, not_lt]

private lemma head_measurable (s : ℝ≥0) : MeasurableSet (head s) := by
  rw [head_eq_compl_tail]
  exact (tail_measurable s).compl

private lemma tail_compl_null {s : ℝ≥0} {A : Set ExpSpace} (hA : MeasurableSet A)
    (h : expP (A ∩ tail s) = 0) :
    expP (Aᶜ ∩ tail s) = expP (tail s) := by
  have hAset : A ∩ tail s ⊆ tail s := Set.inter_subset_right
  have hmeas : NullMeasurableSet (A ∩ tail s) expP := (hA.inter (tail_measurable s)).nullMeasurableSet
  have hdiff := measure_sdiff (μ := expP) hAset hmeas (measure_ne_top expP _)
  have hset : tail s \ (A ∩ tail s) = Aᶜ ∩ tail s := by
    ext x
    simp [and_comm]
  rw [hset, h] at hdiff
  simpa using hdiff

private lemma tail_compl_conull {s : ℝ≥0} {A : Set ExpSpace} (hA : MeasurableSet A)
    (h : expP (A ∩ tail s) = expP (tail s)) :
    expP (Aᶜ ∩ tail s) = 0 := by
  have hAset : A ∩ tail s ⊆ tail s := Set.inter_subset_right
  have hmeas : NullMeasurableSet (A ∩ tail s) expP := (hA.inter (tail_measurable s)).nullMeasurableSet
  have hdiff := measure_sdiff (μ := expP) hAset hmeas (measure_ne_top expP _)
  have hset : tail s \ (A ∩ tail s) = Aᶜ ∩ tail s := by
    ext x
    simp [and_comm]
  rw [hset, h, tsub_self] at hdiff
  exact hdiff

@[instance_reducible]
private noncomputable def traceMS (s : ℝ≥0) : MeasurableSpace ExpSpace where
  MeasurableSet' A := MeasurableSet A ∧
    (expP (A ∩ tail s) = 0 ∨ expP (A ∩ tail s) = expP (tail s))
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, Or.inl ?_⟩
    simp
  measurableSet_compl := by
    rintro A ⟨hA, htr⟩
    refine ⟨hA.compl, ?_⟩
    rcases htr with h0 | h1
    · exact Or.inr (tail_compl_null hA h0)
    · exact Or.inl (tail_compl_conull hA h1)
  measurableSet_iUnion := by
    intro f hf
    have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ (hf n).1
    refine ⟨MeasurableSet.iUnion hfm, ?_⟩
    by_cases hex : ∃ n, expP (f n ∩ tail s) = expP (tail s)
    · obtain ⟨n, hn⟩ := hex
      refine Or.inr ?_
      have hsub1 : f n ∩ tail s ⊆ (⋃ k, f k) ∩ tail s := by
        intro x hx
        exact ⟨Set.mem_iUnion.2 ⟨n, hx.1⟩, hx.2⟩
      have hsub2 : (⋃ k, f k) ∩ tail s ⊆ tail s := Set.inter_subset_right
      apply le_antisymm (measure_mono hsub2)
      rw [← hn]
      exact measure_mono hsub1
    · refine Or.inl ?_
      have hset : (⋃ k, f k) ∩ tail s = ⋃ k, (f k ∩ tail s) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨k, hk⟩, hx⟩; exact ⟨k, hk, hx⟩
        · rintro ⟨k, hk, hx⟩; exact ⟨⟨k, hk⟩, hx⟩
      rw [hset]
      exact measure_iUnion_null fun k ↦ by
        rcases (hf k).2 with h0 | h1
        · exact h0
        · exact absurd h1 (fun h ↦ hex ⟨k, h⟩)

private lemma traceMS_mono {s t : ℝ≥0} (hst : s ≤ t) : traceMS s ≤ traceMS t := by
  intro A ⟨hA, htr⟩
  refine ⟨hA, ?_⟩
  have hTt_sub : tail t ⊆ tail s := by
    intro ω hω
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    exact lt_of_le_of_lt hstR hω
  rcases htr with h0 | h1
  · left
    exact measure_mono_null (Set.inter_subset_inter_right _ hTt_sub) h0
  · right
    have hAset : A ∩ tail s ⊆ tail s := Set.inter_subset_right
    have hmeas : NullMeasurableSet (A ∩ tail s) expP :=
      (hA.inter (tail_measurable s)).nullMeasurableSet
    have hdiff := measure_sdiff (μ := expP) hAset hmeas (measure_ne_top expP _)
    have hset : tail s \ (A ∩ tail s) = Aᶜ ∩ tail s := by
      ext x
      simp [and_comm]
    rw [hset, h1, tsub_self] at hdiff
    have hTt_diff : tail t \ A ⊆ Aᶜ ∩ tail s := by
      intro x hx
      exact ⟨hx.2, hTt_sub hx.1⟩
    have hnull : expP (tail t \ A) = 0 := measure_mono_null hTt_diff hdiff
    have hsub : A ∩ tail t ⊆ tail t := Set.inter_subset_right
    have hmiss : tail t \ (A ∩ tail t) = tail t \ A := by
      ext x
      simp [and_comm]
    rw [measure_eq_measure_of_null_sdiff hsub (by rw [hmiss]; exact hnull)]

private noncomputable def filt0 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ExpSpace) where
  seq := traceMS
  mono' := fun _ _ hst ↦ traceMS_mono hst
  le' := fun _ _ hA ↦ hA.1

private lemma filt0_complete : filt0.IsCompleteFor expP where
  isComplete := expP_isComplete
  measurableSet_of_null := fun s A hA ↦ by
    refine ⟨(expP_isComplete.out A hA), Or.inl ?_⟩
    exact measure_mono_null Set.inter_subset_left hA

private lemma rightCont_complete : filt0.rightCont.IsCompleteFor expP where
  isComplete := expP_isComplete
  measurableSet_of_null := fun s A hA ↦ by
    rw [Filtration.rightCont_eq]
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    rw [MeasurableSpace.measurableSet_iInf]
    intro hj
    exact (filt0_complete.measurableSet_of_null j A hA)

private noncomputable def probStay (d : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(d : ℝ)))

private lemma probStay_le_one (d : ℝ≥0) : probStay d ≤ 1 := by
  rw [probStay, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg d)))

private lemma probStay_add_compl (d : ℝ≥0) : probStay d + (1 - probStay d) = 1 := by
  rw [add_comm]
  exact tsub_add_cancel_of_le (probStay_le_one d)

private noncomputable def stayKernel (d : ℝ≥0) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun b ↦
    if b then Measure.dirac true
    else probStay d • Measure.dirac false + (1 - probStay d) • Measure.dirac true

private lemma stayKernel_true (d : ℝ≥0) : stayKernel d true = Measure.dirac true := by
  unfold stayKernel
  rfl

private lemma stayKernel_false (d : ℝ≥0) :
    stayKernel d false = probStay d • Measure.dirac false + (1 - probStay d) • Measure.dirac true := by
  unfold stayKernel
  rfl

private lemma stayKernel_false_univ (d : ℝ≥0) :
    (probStay d • Measure.dirac false + (1 - probStay d) • Measure.dirac true) Set.univ = 1 := by
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact add_comm (probStay d) (1 - probStay d) ▸ probStay_add_compl d

private lemma isMarkovKernel_stayKernel (d : ℝ≥0) : IsMarkovKernel (stayKernel d) := by
  refine ⟨fun b ↦ ?_⟩
  cases b with
  | true =>
    rw [stayKernel_true]
    infer_instance
  | false =>
    rw [stayKernel_false]
    exact ⟨stayKernel_false_univ d⟩

private noncomputable def gamma (ω : ExpSpace) : ℝ≥0 := Real.toNNReal (toR ω)

private noncomputable def xProc (t : ℝ≥0) (ω : ExpSpace) : Bool := decide (toR ω ≤ (t : ℝ))

private lemma lt_gamma_iff (t : ℝ≥0) (ω : ExpSpace) : t < gamma ω ↔ (t : ℝ) < toR ω := by
  unfold gamma
  rw [lt_iff_not_ge, Real.toNNReal_le_iff_le_coe]
  exact not_le

private lemma xProc_eq_false_iff (t : ℝ≥0) (ω : ExpSpace) : xProc t ω = false ↔ t < gamma ω := by
  unfold xProc
  rw [decide_eq_false_iff_not, lt_gamma_iff]
  exact not_le

private lemma xProc_eq_true_iff (t : ℝ≥0) (ω : ExpSpace) :
    xProc t ω = true ↔ gamma ω ≤ t := by
  unfold xProc gamma
  rw [decide_eq_true_iff]
  exact Real.toNNReal_le_iff_le_coe.symm

private lemma measurable_xProc (t : ℝ≥0) : Measurable[filt0 t] (xProc t) := by
  apply measurable_to_bool
  change MeasurableSet[traceMS t] (xProc t ⁻¹' {true})
  have hset : xProc t ⁻¹' {true} = head t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, head, Set.mem_ofPred_eq]
    rw [xProc, decide_eq_true_iff]
  rw [hset]
  refine ⟨head_measurable t, Or.inl ?_⟩
  have hnil : head t ∩ tail t = ∅ := by
    ext x
    simp [head, tail, not_lt]
  rw [hnil]
  exact measure_empty

private lemma adapted_xProc : Adapted filt0 xProc := fun t ↦ measurable_xProc t

private lemma eventually_right_xProc (ω : ExpSpace) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, xProc s ω = xProc t ω := by
  by_cases h : gamma ω ≤ t
  · have hXt : xProc t ω = true := (xProc_eq_true_iff t ω).2 h
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hXt]
    have hts : t < s := hs
    exact (xProc_eq_true_iff s ω).2 (le_of_lt (lt_of_le_of_lt h hts))
  · have hlt : t < gamma ω := lt_of_not_ge h
    have hXt : xProc t ω = false := (xProc_eq_false_iff t ω).2 hlt
    have hmem : Set.Ioi t ∩ Set.Iio (gamma ω) ∈ 𝓝[>] t := by
      refine Filter.inter_mem self_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)
    filter_upwards [hmem] with s hs
    rw [hXt]
    exact (xProc_eq_false_iff s ω).2 hs.2

private lemma eventually_left_xProc (ω : ExpSpace) (t : ℝ≥0) :
    ∃ a : Bool, ∀ᶠ s in 𝓝[<] t, xProc s ω = a := by
  by_cases h : gamma ω < t
  · refine ⟨true, ?_⟩
    have hmem : Set.Iio t ∩ Set.Ioi (gamma ω) ∈ 𝓝[<] t := by
      refine Filter.inter_mem self_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds h)
    filter_upwards [hmem] with s hs
    exact (xProc_eq_true_iff s ω).2 (le_of_lt hs.2)
  · refine ⟨false, ?_⟩
    have hle : t ≤ gamma ω := le_of_not_gt h
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (xProc_eq_false_iff s ω).2 (lt_of_lt_of_le hs hle)

private lemma isPureJumpPath_xProc (ω : ExpSpace) :
    IsPureJumpPath (fun t ↦ xProc t ω) :=
  ⟨eventually_right_xProc ω, eventually_left_xProc ω⟩

private lemma expP_tail_real_step {s t : ℝ≥0} (hst : s ≤ t) :
    expP.real (tail t) = Real.exp (-((t - s : ℝ≥0) : ℝ)) * Real.exp (-(s : ℝ)) := by
  rw [expP_tail_real t, ← Real.exp_add]
  congr 1
  rw [NNReal.coe_sub hst]
  ring

private lemma tail_inter_step {s t : ℝ≥0} (hst : s ≤ t) {A : Set ExpSpace}
    (hA : MeasurableSet[filt0 s] A) :
    (expP (A ∩ tail t) = 0 ∧ expP (A ∩ tail s) = 0) ∨
    (expP (A ∩ tail t) = expP (tail t) ∧ expP (A ∩ tail s) = expP (tail s)) := by
  have hTt_sub : tail t ⊆ tail s := by
    intro ω hω
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    exact lt_of_le_of_lt hstR hω
  rcases hA.2 with h0 | h1
  · left
    exact ⟨measure_mono_null (Set.inter_subset_inter_right _ hTt_sub) h0, h0⟩
  · right
    refine ⟨?_, h1⟩
    have hcompl : expP (Aᶜ ∩ tail s) = 0 := tail_compl_conull hA.1 h1
    have hdiff : expP (tail t \ A) = 0 := by
      refine measure_mono_null ?_ hcompl
      intro x hx
      exact ⟨hx.2, hTt_sub hx.1⟩
    have hsub : A ∩ tail t ⊆ tail t := Set.inter_subset_right
    have hmiss : tail t \ (A ∩ tail t) = tail t \ A := by
      ext x
      simp [and_comm]
    rw [measure_eq_measure_of_null_sdiff hsub (by rw [hmiss]; exact hdiff)]

private lemma real_inter_head_add {s : ℝ≥0} {A : Set ExpSpace} (hA : MeasurableSet A) :
    expP.real (A ∩ head s) + expP.real (A ∩ tail s) = expP.real A := by
  have hcover : head s ∪ tail s = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_univ, iff_true, head, tail, Set.mem_ofPred_eq]
    by_cases h : toR ω ≤ (s : ℝ)
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge h)
  have hunion : A = (A ∩ head s) ∪ (A ∩ tail s) := by
    rw [← Set.inter_union_distrib_left, hcover, Set.inter_univ]
  have hdis : Disjoint (A ∩ head s) (A ∩ tail s) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact (not_lt_of_ge (show toR x ≤ (s : ℝ) from hx.2)) hx'.2
  have hmeas2 : MeasurableSet (A ∩ tail s) := hA.inter (tail_measurable s)
  calc
    expP.real (A ∩ head s) + expP.real (A ∩ tail s)
        = expP.real ((A ∩ head s) ∪ (A ∩ tail s)) := (measureReal_union hdis hmeas2).symm
    _ = expP.real A := by rw [← hunion]

private lemma head_measurable_filt0 (s : ℝ≥0) : MeasurableSet[filt0 s] (head s) := by
  change MeasurableSet[traceMS s] (head s)
  refine ⟨head_measurable s, Or.inl ?_⟩
  have hnil : head s ∩ tail s = ∅ := by
    ext x
    simp [head, tail]
  rw [hnil]
  exact measure_empty

private lemma real_inter_values {s t : ℝ≥0} (hst : s ≤ t) {A : Set ExpSpace}
    (hA : MeasurableSet[filt0 s] A) :
    (expP.real (A ∩ tail s) = 0 ∧ expP.real (A ∩ tail t) = 0 ∧
      expP.real (A ∩ head s) = expP.real A ∧ expP.real (A ∩ head t) = expP.real A) ∨
    (expP.real (A ∩ tail s) = Real.exp (-(s : ℝ)) ∧
      expP.real (A ∩ tail t) = Real.exp (-(t : ℝ)) ∧
      expP.real (A ∩ head s) = expP.real A - Real.exp (-(s : ℝ)) ∧
      expP.real (A ∩ head t) = expP.real A - Real.exp (-(t : ℝ))) := by
  rcases tail_inter_step hst hA with ⟨ht0, hs0⟩ | ⟨ht1, hs1⟩
  · left
    have ht0r : expP.real (A ∩ tail t) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top expP _)).mpr ht0
    have hs0r : expP.real (A ∩ tail s) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top expP _)).mpr hs0
    refine ⟨hs0r, ht0r, ?_, ?_⟩
    · have hadd := real_inter_head_add hA.1 (s := s)
      linarith
    · have hadd := real_inter_head_add hA.1 (s := t)
      linarith
  · right
    have hs1r : expP.real (A ∩ tail s) = Real.exp (-(s : ℝ)) := by
      have h := expP_tail_real s
      rw [measureReal_def] at h ⊢
      rw [hs1]
      exact h
    have ht1r : expP.real (A ∩ tail t) = Real.exp (-(t : ℝ)) := by
      have h := expP_tail_real t
      rw [measureReal_def] at h ⊢
      rw [ht1]
      exact h
    refine ⟨hs1r, ht1r, ?_, ?_⟩
    · have hadd := real_inter_head_add hA.1 (s := s)
      linarith
    · have hadd := real_inter_head_add hA.1 (s := t)
      linarith

private lemma setIntegral_indicator_head (A : Set ExpSpace) (s : ℝ≥0) :
    ∫ ω in A, (head s).indicator (fun _ : ExpSpace ↦ (1 : ℝ)) ω ∂expP =
      expP.real (A ∩ head s) := by
  rw [setIntegral_indicator (head_measurable s), setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_indicator_tail (A : Set ExpSpace) (s : ℝ≥0) :
    ∫ ω in A, (tail s).indicator (fun _ : ExpSpace ↦ (1 : ℝ)) ω ∂expP =
      expP.real (A ∩ tail s) := by
  rw [setIntegral_indicator (tail_measurable s), setIntegral_const, smul_eq_mul, mul_one]

private lemma setIntegral_ite_head {s : ℝ≥0} {A : Set ExpSpace} (c1 c2 : ℝ) :
    ∫ ω in A, (if toR ω ≤ (s : ℝ) then c1 else c2) ∂expP
      = c2 * expP.real A + (c1 - c2) * expP.real (A ∩ head s) := by
  have hfun : (fun ω : ExpSpace ↦ if toR ω ≤ (s : ℝ) then c1 else c2)
      = fun ω ↦ c2 + (c1 - c2) * (head s).indicator (fun _ : ExpSpace ↦ (1 : ℝ)) ω := by
    funext ω
    by_cases h : toR ω ≤ (s : ℝ) <;> simp [head, h]
  have hmeas : MeasurableSet (head s) := head_measurable s
  have h_ind_int : IntegrableOn ((head s).indicator (fun _ : ExpSpace ↦ (1 : ℝ))) A expP := by
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (measure_ne_top expP A)) ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact ((integrable_const (1 : ℝ)).indicator hmeas).aestronglyMeasurable
    · by_cases h : toR ω ≤ (s : ℝ)
      · simp [head, h]
      · simp [head, h]
  rw [hfun]
  rw [integral_add (integrable_const c2) (h_ind_int.const_mul (c1 - c2))]
  rw [integral_const, integral_const_mul, setIntegral_indicator_head]
  simp [smul_eq_mul, mul_comm]

private lemma condExp_indicator_head {s t : ℝ≥0} (hst : s ≤ t) :
    expP⟦head t | filt0 s⟧ =ᵐ[expP]
      fun ω ↦ if toR ω ≤ (s : ℝ) then (1 : ℝ) else 1 - Real.exp (-((t - s : ℝ≥0) : ℝ)) := by
  let r : ℝ := Real.exp (-((t - s : ℝ≥0) : ℝ))
  let g : ExpSpace → ℝ := fun ω ↦ if toR ω ≤ (s : ℝ) then (1 : ℝ) else 1 - r
  have hg_filt : Measurable[filt0 s] g :=
    Measurable.ite (head_measurable_filt0 s) measurable_const measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite (head_measurable s) measurable_const measurable_const
  have hrpos : 0 < r := Real.exp_pos _
  have hrle : r ≤ 1 := by
    dsimp [r]
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (NNReal.coe_nonneg _)
  have hgbound : ∀ ω, ‖g ω‖ ≤ 1 := by
    intro ω
    dsimp [g]
    by_cases h : toR ω ≤ (s : ℝ)
    · simp [h]
    · simp only [h, ite_false]
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hf : Integrable ((head t).indicator (fun _ : ExpSpace ↦ (1 : ℝ))) expP :=
    (integrable_const (1 : ℝ)).indicator (head_measurable t)
  have h := ae_eq_condExp_of_forall_setIntegral_eq (μ := expP) (m := filt0 s)
    (m₀ := (inferInstance : MeasurableSpace ExpSpace)) (filt0.le s)
    (f := (head t).indicator (fun _ : ExpSpace ↦ (1 : ℝ))) (g := g) hf
    (fun A _ hA_fin ↦ IntegrableOn.of_bound hA_fin hg_meas.aestronglyMeasurable.restrict 1
      (ae_of_all _ hgbound))
    ?_ hg_filt.aestronglyMeasurable
  · exact h.symm
  · intro A hA _
    rw [setIntegral_ite_head (s := s) (A := A) 1 (1 - r)]
    simp only [sub_sub_cancel]
    rw [setIntegral_indicator_head]
    rcases real_inter_values hst hA with ⟨_, _, hsH, htH⟩ | ⟨_, _, hsH, htH⟩
    · rw [hsH, htH]
      ring
    · rw [hsH, htH]
      have hstep : Real.exp (-(t : ℝ)) = r * Real.exp (-(s : ℝ)) := by
        simpa [r, expP_tail_real t] using expP_tail_real_step hst
      rw [hstep]
      ring

private lemma condExp_indicator_tail {s t : ℝ≥0} (hst : s ≤ t) :
    expP⟦tail t | filt0 s⟧ =ᵐ[expP]
      fun ω ↦ if toR ω ≤ (s : ℝ) then (0 : ℝ) else Real.exp (-((t - s : ℝ≥0) : ℝ)) := by
  have hcomp : (tail t).indicator (fun _ : ExpSpace ↦ (1 : ℝ)) =
      (fun _ : ExpSpace ↦ (1 : ℝ)) - (head t).indicator (fun _ : ExpSpace ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : toR ω ≤ (t : ℝ) <;> simp [head, tail, h]
  rw [hcomp]
  have h := condExp_sub (μ := expP) (f := fun _ : ExpSpace ↦ (1 : ℝ))
    (g := (head t).indicator (fun _ : ExpSpace ↦ (1 : ℝ)))
    (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator (head_measurable t)) (filt0 s)
  rw [condExp_const (filt0.le s) (1 : ℝ)] at h
  filter_upwards [h, condExp_indicator_head hst] with ω hω hh
  rw [hω, Pi.sub_apply, hh]
  by_cases hle : toR ω ≤ (s : ℝ) <;> simp [hle]

private lemma stayKernel_real_true_true (d : ℝ≥0) :
    (stayKernel d true).real {true} = 1 := by
  rw [stayKernel_true, Measure.dirac_real_apply]
  simp

private lemma stayKernel_real_true_false (d : ℝ≥0) :
    (stayKernel d true).real {false} = 0 := by
  rw [stayKernel_true, Measure.dirac_real_apply]
  simp

private lemma stayKernel_real_false_true (d : ℝ≥0) :
    (stayKernel d false).real {true} = 1 - Real.exp (-(d : ℝ)) := by
  rw [stayKernel_false, measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  have hfalse : (Measure.dirac false : Measure Bool) {true} = 0 := by
    simp [Measure.dirac, OuterMeasure.dirac]
  have htrue : (Measure.dirac true : Measure Bool) {true} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton true)
  simp only [hfalse, htrue, smul_eq_mul, mul_zero, mul_one, zero_add]
  rw [ENNReal.toReal_sub_of_le (probStay_le_one d) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [probStay, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma stayKernel_real_false_false (d : ℝ≥0) :
    (stayKernel d false).real {false} = Real.exp (-(d : ℝ)) := by
  rw [stayKernel_false, measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  have hfalse : (Measure.dirac false : Measure Bool) {false} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton false)
  have htrue : (Measure.dirac true : Measure Bool) {false} = 0 := by
    simp [Measure.dirac, OuterMeasure.dirac]
  simp only [hfalse, htrue, smul_eq_mul, mul_zero, mul_one, add_zero]
  rw [probStay, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma stayKernel_real_univ (d : ℝ≥0) (b : Bool) :
    (stayKernel d b).real Set.univ = 1 := by
  rw [measureReal_def]
  cases b with
  | true =>
    rw [stayKernel_true, Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.toReal_one]
  | false =>
    rw [stayKernel_false, stayKernel_false_univ, ENNReal.toReal_one]

private lemma stayKernel_real_empty (d : ℝ≥0) (b : Bool) :
    (stayKernel d b).real ∅ = 0 := by
  rw [measureReal_def, measure_empty, ENNReal.toReal_zero]

private lemma condProb_xProc {s t : ℝ≥0} (hst : s ≤ t) (B : Set Bool) :
    expP⟦xProc t ⁻¹' B | filt0 s⟧ =ᵐ[expP]
      fun ω ↦ (stayKernel (t - s) (xProc s ω)).real B := by
  let d : ℝ≥0 := t - s
  let r : ℝ := Real.exp (-((t - s : ℝ≥0) : ℝ))
  have hrdef : r = Real.exp (-(d : ℝ)) := rfl
  by_cases htrue : true ∈ B <;> by_cases hfalse : false ∈ B
  · -- B = univ
    have hB_eq : B = Set.univ := by
      ext b
      cases b <;> simp [htrue, hfalse]
    have hBset : xProc t ⁻¹' B = Set.univ := by
      rw [hB_eq, Set.preimage_univ]
    have hL : expP⟦Set.univ | filt0 s⟧ = fun _ ↦ (1 : ℝ) := by
      change condExp (filt0 s) expP (Set.indicator Set.univ (fun _ : ExpSpace ↦ (1 : ℝ))) = _
      rw [Set.indicator_univ]
      exact condExp_const (filt0.le s) (1 : ℝ)
    have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (xProc s ω)).real B) = fun _ ↦ (1 : ℝ) := by
      funext ω
      rw [hB_eq, stayKernel_real_univ]
    rw [hBset, hL]
    exact EventuallyEq.of_eq hR.symm
  · -- B = {true}
    have hB_eq : B = {true} := by
      ext b
      cases b <;> simp [htrue, hfalse]
    have hBset : xProc t ⁻¹' B = head t := by
      rw [hB_eq]
      ext ω
      simp [xProc, head]
    have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (xProc s ω)).real B) =
        fun ω ↦ if toR ω ≤ (s : ℝ) then (1 : ℝ) else 1 - r := by
      funext ω
      by_cases h : toR ω ≤ (s : ℝ)
      · have hX : xProc s ω = true := by
          rw [xProc, decide_eq_true_iff]
          exact h
        rw [hB_eq, hX, stayKernel_real_true_true]
        simp [h]
      · have hX : xProc s ω = false := by
          rw [xProc, decide_eq_false_iff_not]
          exact h
        rw [hB_eq, hX, stayKernel_real_false_true]
        simp [h, r]
    rw [hBset]
    exact (condExp_indicator_head hst).trans (EventuallyEq.of_eq hR.symm)
  · -- B = {false}
    have hB_eq : B = {false} := by
      ext b
      cases b <;> simp [htrue, hfalse]
    have hBset : xProc t ⁻¹' B = tail t := by
      rw [hB_eq]
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, tail, Set.mem_ofPred_eq]
      rw [xProc, decide_eq_false_iff_not]
      exact lt_iff_not_ge.symm
    have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (xProc s ω)).real B) =
        fun ω ↦ if toR ω ≤ (s : ℝ) then (0 : ℝ) else r := by
      funext ω
      by_cases h : toR ω ≤ (s : ℝ)
      · have hX : xProc s ω = true := by
          rw [xProc, decide_eq_true_iff]
          exact h
        rw [hB_eq, hX, stayKernel_real_true_false]
        simp [h]
      · have hX : xProc s ω = false := by
          rw [xProc, decide_eq_false_iff_not]
          exact h
        rw [hB_eq, hX, stayKernel_real_false_false]
        simp [h, hrdef]
        rfl
    rw [hBset]
    exact (condExp_indicator_tail hst).trans (EventuallyEq.of_eq hR.symm)
  · -- B = ∅
    have hB_eq : B = ∅ := by
      ext b
      cases b <;> simp [htrue, hfalse]
    have hBset : xProc t ⁻¹' B = ∅ := by
      rw [hB_eq]; simp
    have hL : expP⟦∅ | filt0 s⟧ = fun _ ↦ (0 : ℝ) := by
      change condExp (filt0 s) expP (Set.indicator ∅ (fun _ : ExpSpace ↦ (1 : ℝ))) = _
      rw [Set.indicator_empty]
      exact condExp_zero
    have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (xProc s ω)).real B) = fun _ ↦ (0 : ℝ) := by
      funext ω
      rw [hB_eq, stayKernel_real_empty]
    rw [hBset, hL]
    exact EventuallyEq.of_eq hR.symm

private lemma hasTransitionKernels_filt0 :
    HasTransitionKernels xProc filt0 (fun s t ↦ stayKernel (t - s)) expP where
  adapted := adapted_xProc
  isMarkovKernel := fun s t _ ↦ isMarkovKernel_stayKernel (t - s)
  condProb := fun _ _ hst B _ ↦ condProb_xProc hst B

private lemma hasTransitionKernels_rightCont :
    HasTransitionKernels xProc filt0.rightCont (fun s t ↦ stayKernel (t - s)) expP :=
  Kallenberg.Internal.JumpProcess.hasTransitionKernels_rightCont hasTransitionKernels_filt0
    (ae_of_all expP isPureJumpPath_xProc)

private lemma isCadlag_xProc (ω : ExpSpace) : IsCadlag (fun t ↦ xProc t ω) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h : (fun _ : ℝ≥0 ↦ xProc t ω) =ᶠ[𝓝[>] t] (fun s : ℝ≥0 ↦ xProc s ω) :=
      ((isPureJumpPath_xProc ω).eventually_right t).mono fun _ h ↦ h.symm
    exact tendsto_const_nhds.congr' h
  · obtain ⟨a, ha⟩ := (isPureJumpPath_xProc ω).eventually_left t
    have h : (fun _ : ℝ≥0 ↦ a) =ᶠ[𝓝[<] t] (fun s : ℝ≥0 ↦ xProc s ω) :=
      ha.mono fun _ h ↦ h.symm
    exact ⟨a, tendsto_const_nhds.congr' h⟩

private noncomputable def xPath (ω : ExpSpace) : CadlagPath Bool :=
  ⟨fun t ↦ xProc t ω, isCadlag_xProc ω⟩

private lemma xPath_apply (ω : ExpSpace) (t : ℝ≥0) : (xPath ω).1 t = xProc t ω := rfl

private lemma expP_head_zero : expP (head 0) = 0 := by
  have h : expP (head 0) = (expMeasure 1 : Measure ℝ) (head 0) :=
    Measure.completion_apply (expMeasure 1) (head 0)
  rw [h]
  have hset : (head 0 : Set ℝ) = Set.Iic (0 : ℝ) := by
    ext x
    rfl
  rw [hset, Kallenberg.Internal.PointProcesses.expMeasure_Iic_eq 1 one_pos 0]
  simp

private lemma ae_xProc_zero_false : ∀ᵐ ω ∂expP, xProc 0 ω = false := by
  rw [ae_iff]
  have hset : {ω : ExpSpace | ¬ xProc 0 ω = false} = head 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, head]
    rw [xProc, decide_eq_false_iff_not, not_not]
  rw [hset]
  exact expP_head_zero

private noncomputable def pathLaw : Measure (ℝ≥0 → Bool) :=
  expP.map fun ω t ↦ xProc t ω

private noncomputable def constPathLaw : Measure (ℝ≥0 → Bool) :=
  Measure.dirac (fun _ : ℝ≥0 ↦ true)

private lemma isPathLaw_pathLaw :
    IsPathLaw (fun s t ↦ stayKernel (t - s)) (Measure.dirac false) pathLaw := by
  have h := Kallenberg.Internal.Markov.isPathLaw_map hasTransitionKernels_rightCont
  have h0 : expP.map (xProc 0) = Measure.dirac false := by
    calc
      expP.map (xProc 0) = expP.map (fun _ : ExpSpace ↦ false) := Measure.map_congr ae_xProc_zero_false
      _ = (expP Set.univ) • Measure.dirac false := Measure.map_const expP false
      _ = Measure.dirac false := by rw [measure_univ, one_smul]
  simpa [pathLaw, h0] using h

private noncomputable def yProc (_t : ℝ≥0) (_ω : ExpSpace) : Bool := true

private lemma isPureJumpPath_yProc (ω : ExpSpace) : IsPureJumpPath (fun t ↦ yProc t ω) :=
  ⟨fun _ ↦ .of_forall fun _ ↦ rfl, fun _ ↦ ⟨true, .of_forall fun _ ↦ rfl⟩⟩

private lemma hasTransitionKernels_yProc :
    HasTransitionKernels yProc filt0 (fun s t ↦ stayKernel (t - s)) expP where
  adapted := fun _ ↦ measurable_const
  isMarkovKernel := fun s t _ ↦ isMarkovKernel_stayKernel (t - s)
  condProb := by
    intro s t hst B hB
    by_cases htrue : true ∈ B
    · have hBset : yProc t ⁻¹' B = Set.univ := by
        ext ω
        simp [yProc, htrue]
      have hL : expP⟦Set.univ | filt0 s⟧ = fun _ ↦ (1 : ℝ) := by
        change condExp (filt0 s) expP (Set.indicator Set.univ (fun _ : ExpSpace ↦ (1 : ℝ))) = _
        rw [Set.indicator_univ]
        exact condExp_const (filt0.le s) (1 : ℝ)
      have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (yProc s ω)).real B) =
          fun _ ↦ (1 : ℝ) := by
        funext ω
        simp only [yProc]
        rw [stayKernel_true, measureReal_def, Measure.dirac_apply_of_mem htrue, ENNReal.toReal_one]
      rw [hBset, hL]
      exact EventuallyEq.of_eq hR.symm
    · have hBset : yProc t ⁻¹' B = ∅ := by
        ext ω
        simp [yProc, htrue]
      have hL : expP⟦∅ | filt0 s⟧ = fun _ ↦ (0 : ℝ) := by
        change condExp (filt0 s) expP (Set.indicator ∅ (fun _ : ExpSpace ↦ (1 : ℝ))) = _
        rw [Set.indicator_empty]
        exact condExp_zero
      have hR : (fun ω : ExpSpace ↦ (stayKernel (t - s) (yProc s ω)).real B) =
          fun _ ↦ (0 : ℝ) := by
        funext ω
        simp only [yProc]
        rw [stayKernel_true, measureReal_def]
        have h0 : (Measure.dirac true : Measure Bool) B = 0 := by
          simp [Measure.dirac, OuterMeasure.dirac, htrue]
        rw [h0, ENNReal.toReal_zero]
      rw [hBset, hL]
      exact EventuallyEq.of_eq hR.symm

private lemma hasTransitionKernels_yProc_rightCont :
    HasTransitionKernels yProc filt0.rightCont (fun s t ↦ stayKernel (t - s)) expP :=
  Kallenberg.Internal.JumpProcess.hasTransitionKernels_rightCont hasTransitionKernels_yProc
    (ae_of_all expP isPureJumpPath_yProc)

private lemma isPathLaw_constPathLaw :
    IsPathLaw (fun s t ↦ stayKernel (t - s)) (Measure.dirac true) constPathLaw := by
  have h := Kallenberg.Internal.Markov.isPathLaw_map hasTransitionKernels_yProc
  have h0 : expP.map (yProc 0) = Measure.dirac true := by
    calc
      expP.map (yProc 0) = expP.map (fun _ : ExpSpace ↦ true) := rfl
      _ = (expP Set.univ) • Measure.dirac true := Measure.map_const expP true
      _ = Measure.dirac true := by rw [measure_univ, one_smul]
  have hpath : expP.map (fun ω t ↦ yProc t ω) = constPathLaw := by
    calc
      expP.map (fun ω t ↦ yProc t ω) =
          expP.map (fun _ : ExpSpace ↦ (fun _ : ℝ≥0 ↦ true)) := rfl
      _ = (expP Set.univ) • Measure.dirac (fun _ : ℝ≥0 ↦ true) := Measure.map_const expP _
      _ = constPathLaw := by rw [measure_univ, one_smul]; rfl
  simpa [h0, hpath] using h

private noncomputable def pathKernel : Kernel Bool (ℝ≥0 → Bool) :=
  Kernel.ofFunOfCountable fun b ↦ if b then constPathLaw else pathLaw

private lemma pathKernel_true : pathKernel true = constPathLaw := by
  unfold pathKernel
  rfl

private lemma pathKernel_false : pathKernel false = pathLaw := by
  unfold pathKernel
  rfl

private lemma isMarkovKernel_pathKernel : IsMarkovKernel pathKernel := by
  refine ⟨fun b ↦ ?_⟩
  cases b with
  | true =>
    rw [pathKernel_true]
    unfold constPathLaw
    infer_instance
  | false =>
    rw [pathKernel_false]
    unfold pathLaw
    infer_instance

private lemma isRegenerativeAt_xProc :
    IsRegenerativeAt (fun t ω ↦ (xPath ω).1 t) filt0.rightCont false pathLaw expP := by
  have hQ : ∀ x : Bool, IsPathLaw (fun s t ↦ stayKernel (t - s)) (Measure.dirac x) (pathKernel x) := by
    intro x
    cases x with
    | true => simpa [pathKernel_true] using isPathLaw_constPathLaw
    | false => simpa [pathKernel_false] using isPathLaw_pathLaw
  have : IsMarkovKernel pathKernel := isMarkovKernel_pathKernel
  have hSM := Kallenberg.Internal.LocalTime.isRegenerativeAt_of_hasStrongMarkovAt
    (Q := pathKernel) (X := fun t ω ↦ (xPath ω).1 t) (𝓕 := filt0.rightCont) (P := expP) (a := false)
    (fun t ↦ (adapted_xProc t).mono (filt0.le_rightCont t) le_rfl)
    (fun ω ↦ isCadlag_xProc ω)
    (fun τ hτ ↦ Kallenberg.Internal.JumpProcess.hasStrongMarkovAt_of_isRightContinuous
      hasTransitionKernels_rightCont (ae_of_all expP isPureJumpPath_xProc) hQ hτ)
  simpa [pathKernel_false] using hSM

private noncomputable def constCadlag : CadlagPath Bool :=
  ⟨fun _ : ℝ≥0 ↦ true, IsCadlag.const⟩

private lemma timesAt_xPath_false (ω : ExpSpace) :
    (xPath ω).timesAt false = Set.Iio (gamma ω) := by
  ext t
  simp only [CadlagPath.timesAt, Set.mem_ofPred_eq, Set.mem_Iio, xPath_apply]
  exact xProc_eq_false_iff t ω

private lemma ae_xPath_zero_false : ∀ᵐ ω ∂expP, (xPath ω).1 0 = false := by
  filter_upwards [ae_xProc_zero_false] with ω hω
  exact hω

private lemma ae_gamma_pos : ∀ᵐ ω ∂expP, 0 < gamma ω := by
  rw [ae_iff]
  have hset : {ω : ExpSpace | ¬ 0 < gamma ω} = head 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, head]
    rw [not_lt, gamma, Real.toNNReal_le_iff_le_coe, NNReal.coe_zero]
  rw [hset]
  exact expP_head_zero

private lemma closure_timesAt_xPath_false {ω : ExpSpace} (hγ : 0 < gamma ω) :
    closure ((xPath ω).timesAt false) = Set.Iic (gamma ω) := by
  rw [timesAt_xPath_false]
  exact closure_Iio' ⟨0, hγ⟩

private lemma perfect_Iic_nnreal {g : ℝ≥0} (hg : 0 < g) : Perfect (Set.Iic g) := by
  rw [← Set.Icc_bot]
  refine ⟨isClosed_Icc, ?_⟩
  rw [preperfect_iff_nhds]
  intro x hx U hU
  by_cases hxlt : x < g
  · have hIic : Set.Iic g ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds hxlt) (fun z hz ↦ le_of_lt hz)
    have hU' : U ∩ Set.Iic g ∈ 𝓝 x := Filter.inter_mem hU hIic
    have hnotmax : ¬ IsMax x := not_isMax_iff.mpr ⟨g, hxlt⟩
    obtain ⟨y, hyU, hygt⟩ := nonempty_nhds_inter_Ioi hU' hnotmax
    refine ⟨y, ?_, ?_⟩
    · refine ⟨hyU.1, ?_⟩
      exact ⟨le_of_lt (lt_of_le_of_lt (show (0 : ℝ≥0) ≤ x from hx.1) hygt), hyU.2⟩
    · exact ne_of_gt hygt
  · have hxge : x = g := le_antisymm hx.2 (le_of_not_gt hxlt)
    subst hxge
    have hnotmin : ¬ IsMin x := not_isMin_iff.mpr ⟨0, hg⟩
    obtain ⟨y, hyU, hylt⟩ := nonempty_nhds_inter_Iio hU hnotmin
    refine ⟨y, ?_, ?_⟩
    · refine ⟨hyU, ?_⟩
      exact ⟨bot_le, le_of_lt hylt⟩
    · exact ne_of_lt hylt

private lemma ae_perfect_closure_timesAt_false :
    ∀ᵐ ω ∂expP, Perfect (closure ((xPath ω).timesAt false)) := by
  filter_upwards [ae_gamma_pos] with ω hγ
  rw [closure_timesAt_xPath_false hγ]
  exact perfect_Iic_nnreal hγ

private lemma timesAt_constCadlag_false : constCadlag.timesAt false = ∅ := by
  ext t
  simp [CadlagPath.timesAt, constCadlag]

private lemma excursionLength_constCadlag_false :
    constCadlag.excursionLength false = ⊤ := by
  unfold CadlagPath.excursionLength
  rw [timesAt_constCadlag_false, gapEnd]
  simp

private lemma constCadlag_mem_excursionPaths :
    constCadlag ∈ excursionPaths false := by
  refine ⟨?_, ?_⟩
  · rw [excursionLength_constCadlag_false]
    exact ENNReal.zero_lt_top
  · intro t ht
    rw [excursionLength_constCadlag_false] at ht
    exact absurd ht (not_le_of_gt ENNReal.coe_lt_top)

private lemma constCadlag_mem_longExcursions (h : ℝ≥0) :
    constCadlag ∈ longExcursions false h := by
  refine ⟨constCadlag_mem_excursionPaths, ?_⟩
  rw [excursionLength_constCadlag_false]
  exact ENNReal.coe_lt_top

private lemma measurableSet_singleton_cadlagBool (x : CadlagPath Bool) :
    MeasurableSet ({x} : Set (CadlagPath Bool)) := by
  let S : Set (CadlagPath Bool) :=
    ⋂ q : ℚ≥0, {y : CadlagPath Bool | y.1 (q : ℝ≥0) = x.1 (q : ℝ≥0)}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun q ↦ ?_
    exact measurableSet_eq_fun
      ((measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe)
      measurable_const
  have hS_eq : S = {x} := by
    ext y
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      exact Kallenberg.Internal.LevyProcesses.eq_of_isRightContinuous_of_eq_on_nnrat y.2.isRightContinuous x.2.isRightContinuous h
    · intro h
      subst h
      intro q
      rfl
  rw [← hS_eq]
  exact hS_meas

local instance singleDepartureCadlagBoolMeasurableSingleton :
    MeasurableSingletonClass (CadlagPath Bool) :=
  ⟨measurableSet_singleton_cadlagBool⟩

private noncomputable def nu : Measure (CadlagPath Bool) :=
  Measure.dirac constCadlag

private lemma nu_longExcursions (h : ℝ≥0) :
    nu (longExcursions false h) = 1 := by
  exact Measure.dirac_apply_of_mem (constCadlag_mem_longExcursions h)

private lemma nu_excursionPaths_compl :
    nu (excursionPaths false)ᶜ = 0 := by
  rw [nu, Measure.dirac_apply, Set.indicator_of_notMem]
  exact Set.notMem_compl_iff.mpr constCadlag_mem_excursionPaths

private lemma nu_ae_longExcursions (h : ℝ≥0) :
    ∀ᵐ x ∂nu, x ∈ longExcursions false h := by
  rw [ae_iff]
  have hnot : constCadlag ∉ (longExcursions false h)ᶜ :=
    Set.notMem_compl_iff.mpr (constCadlag_mem_longExcursions h)
  rw [show {x : CadlagPath Bool | ¬ x ∈ longExcursions false h} = (longExcursions false h)ᶜ from rfl]
  rw [nu, Measure.dirac_apply, Set.indicator_of_notMem hnot]

private lemma gapEnd_Iio_self {g : ℝ≥0} : gapEnd (Set.Iio g) g = ⊤ := by
  unfold gapEnd
  have h : {t : ℝ≥0 | g < t ∧ t ∈ Set.Iio g} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
    intro hgt hlt
    exact (not_lt_of_gt hgt) hlt
  rw [h]
  simp

private lemma gapStarts_Iio_eq {g : ℝ≥0} (hg : 0 < g) :
    gapStarts (Set.Iio g) = {g} := by
  ext s
  constructor
  · intro hs
    have hscl : s ∈ closure (Set.Iio g) := hs.1
    rw [closure_Iio' (α := ℝ≥0) (a := g) ⟨0, hg⟩] at hscl
    have hsg : s ≤ g := hscl
    have hlt : (s : ℝ≥0∞) < gapEnd (Set.Iio g) s := hs.2
    rcases lt_or_eq_of_le hsg with hsg' | rfl
    · exfalso
      have hle : gapEnd (Set.Iio g) s ≤ (g : ℝ≥0∞) :=
        gapEnd_le_of_mem_closure hsg' (by
          rw [closure_Iio' (α := ℝ≥0) (a := g) ⟨0, hg⟩]
          exact Set.mem_Iic.mpr le_rfl)
      obtain ⟨r, hsr, hrgap⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
      have hsr' : s < r := ENNReal.coe_lt_coe.1 hsr
      have hrgap' : (r : ℝ≥0∞) < (g : ℝ≥0∞) := lt_of_lt_of_le hrgap hle
      have hrg : r < g := ENNReal.coe_lt_coe.1 hrgap'
      have hmem : (r : ℝ≥0∞) ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | s < t ∧ t ∈ Set.Iio g} :=
        ⟨r, ⟨hsr', hrg⟩, rfl⟩
      exact (not_lt_of_ge (sInf_le hmem)) hrgap
    · simp
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    subst s
    refine ⟨?_, ?_⟩
    · rw [closure_Iio' (α := ℝ≥0) (a := g) ⟨0, hg⟩]
      exact Set.mem_Iic.mpr le_rfl
    · rw [gapEnd_Iio_self]
      exact ENNReal.coe_lt_top

private lemma longGapStarts_Iio_eq {g h : ℝ≥0} (hg : 0 < g) :
    longGapStarts (Set.Iio g) h = {g} := by
  ext s
  rw [longGapStarts, Set.mem_ofPred_eq, gapStarts_Iio_eq hg]
  constructor
  · rintro ⟨hs, -⟩
    exact hs
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨rfl, ?_⟩
    rw [gapEnd_Iio_self]
    exact ENNReal.coe_lt_top

private lemma nthLongGapStart_Iio_zero {g h : ℝ≥0} (hg : 0 < g) :
    nthLongGapStart (Set.Iio g) h 0 = (g : ℝ≥0∞) := by
  rw [GapRanks.nth_eq_coe_iff, longGapStarts_Iio_eq hg]
  refine ⟨by simp, ?_⟩
  simp

private lemma shift_gamma_eq_constCadlag {ω : ExpSpace} {g : ℝ≥0} (hg : gamma ω ≤ g) :
    (xPath ω).shift g = constCadlag := by
  ext t
  simp only [CadlagPath.shift, shiftPath, constCadlag, xPath_apply]
  rw [xProc_eq_true_iff]
  refine le_trans hg ?_
  simp

private lemma absorbAt_constCadlag_false :
    constCadlag.absorbAt false = constCadlag := by
  ext t
  change (if (t : ℝ≥0∞) < constCadlag.excursionLength false then constCadlag.1 t else false) = true
  rw [excursionLength_constCadlag_false]
  simp [constCadlag]

private lemma excursionFrom_gamma_eq_constCadlag {ω : ExpSpace} {g : ℝ≥0} (hg : gamma ω ≤ g) :
    (xPath ω).excursionFrom false g = constCadlag := by
  unfold CadlagPath.excursionFrom
  rw [shift_gamma_eq_constCadlag hg]
  exact absorbAt_constCadlag_false

private lemma longExcursionCount_xPath_eq_one {ω : ExpSpace} (hγ : 0 < gamma ω) (h : ℝ≥0) :
    (xPath ω).longExcursionCount false h = 1 := by
  unfold CadlagPath.longExcursionCount CadlagPath.excursionCount
  have hset : {s ∈ gapStarts ((xPath ω).timesAt false) |
      gapEnd ((xPath ω).timesAt false) s ≤ (⊤ : ℝ≥0∞) ∧
        (xPath ω).excursionFrom false s ∈ longExcursions false h} = {gamma ω} := by
    rw [timesAt_xPath_false, gapStarts_Iio_eq hγ]
    ext s
    constructor
    · rintro ⟨hs, _, _⟩
      rw [Set.mem_singleton_iff] at hs
      exact hs
    · intro hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      refine ⟨rfl, le_top, ?_⟩
      rw [excursionFrom_gamma_eq_constCadlag le_rfl]
      exact constCadlag_mem_longExcursions h
  rw [hset]
  simp

private lemma criticalExcursionLength_xPath :
    criticalExcursionLength false xPath expP = ⊤ := by
  unfold criticalExcursionLength
  have hset : {h : ℝ≥0 | 0 < h ∧
      ∀ᵐ ω ∂expP, (xPath ω).longExcursionCount false h = 0} = ∅ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hh hae
    have hae1 : ∀ᵐ ω ∂expP, (xPath ω).longExcursionCount false h = 1 := by
      filter_upwards [ae_gamma_pos] with ω hγ
      exact longExcursionCount_xPath_eq_one hγ h
    have hfalse : ∀ᵐ ω ∂expP, (0 : ℕ∞) = 1 := by
      filter_upwards [hae, hae1] with ω h0 h1
      exact h0.symm.trans h1
    rw [ae_iff] at hfalse
    have huniv : {ω : ExpSpace | ¬ (0 : ℕ∞) = 1} = Set.univ := by
      ext ω
      simp
    rw [huniv, measure_univ] at hfalse
    exact one_ne_zero hfalse
  rw [hset, Set.image_empty]
  simp

private lemma nthLongExcursion_xPath_eq_constCadlag {h : ℝ≥0} (ω : ExpSpace) :
    (xPath ω).nthLongExcursion false h 0 = constCadlag := by
  by_cases hγ : 0 < gamma ω
  · rw [CadlagPath.nthLongExcursion, timesAt_xPath_false ω, nthLongGapStart_Iio_zero hγ,
      ENNReal.toNNReal_coe]
    exact excursionFrom_gamma_eq_constCadlag le_rfl
  · have hγ0 : gamma ω = 0 := le_antisymm (le_of_not_gt hγ) bot_le
    have htimes : (xPath ω).timesAt false = ∅ := by
      rw [timesAt_xPath_false, hγ0]
      ext t
      simp
    have hgapstarts_empty : gapStarts ((xPath ω).timesAt false) = ∅ := by
      rw [htimes]
      ext s
      simp [gapStarts]
    have hlong_empty : longGapStarts ((xPath ω).timesAt false) h = ∅ := by
      rw [longGapStarts, hgapstarts_empty]
      simp
    have hnth : nthLongGapStart ((xPath ω).timesAt false) h 0 = ⊤ := by
      unfold nthLongGapStart
      rw [hlong_empty]
      simp
    rw [CadlagPath.nthLongExcursion, hnth, ENNReal.toNNReal_top]
    have hpath_const : xPath ω = constCadlag := by
      ext t
      change xProc t ω = true
      rw [xProc_eq_true_iff, hγ0]
      exact bot_le
    rw [hpath_const]
    unfold CadlagPath.excursionFrom
    have hshift0 : constCadlag.shift 0 = constCadlag := by
      ext t
      simp [CadlagPath.shift, shiftPath, constCadlag]
    rw [hshift0]
    exact absorbAt_constCadlag_false

private lemma cond_nu_longExcursions (h : ℝ≥0) :
    cond nu (longExcursions false h) = nu := by
  rw [ProbabilityTheory.cond]
  have hnu : nu (longExcursions false h) = 1 := nu_longExcursions h
  have h := Measure.restrict_eq_self_of_ae_mem (nu_ae_longExcursions h)
  rw [hnu]
  simpa using h

private lemma isExcursionLaw_xPath :
    IsExcursionLaw false xPath nu expP where
  measure_compl := nu_excursionPaths_compl
  measure_ne_zero := by
    intro h _ _
    rw [nu_longExcursions h]
    exact one_ne_zero
  measure_ne_top := by
    intro h _ _
    rw [nu_longExcursions h]
    exact ENNReal.one_ne_top
  hasLaw_first := by
    intro h _ _
    have hconst : (fun ω ↦ (xPath ω).nthLongExcursion false h 0) = fun _ ↦ constCadlag := by
      funext ω
      exact nthLongExcursion_xPath_eq_constCadlag ω
    rw [cond_nu_longExcursions h, hconst]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, nu]
  measure_eq_zero := by
    intro h _ hcrit
    rw [criticalExcursionLength_xPath] at hcrit
    exact absurd hcrit (not_le_of_gt ENNReal.coe_lt_top)

end

private lemma excursionCount_xPath_eq_zero (ω : ExpSpace) (t : ℝ≥0) (h : ℝ≥0) :
    (xPath ω).excursionCount false (t : ℝ≥0∞) (longExcursions false h) = 0 := by
  by_cases hγ : 0 < gamma ω
  · unfold CadlagPath.excursionCount
    have hset : {s ∈ gapStarts ((xPath ω).timesAt false) |
        gapEnd ((xPath ω).timesAt false) s ≤ (t : ℝ≥0∞) ∧
          (xPath ω).excursionFrom false s ∈ longExcursions false h} = ∅ := by
      rw [timesAt_xPath_false ω, gapStarts_Iio_eq hγ]
      ext s
      constructor
      · rintro ⟨hs, hle, _⟩
        rw [Set.mem_singleton_iff] at hs
        subst s
        rw [gapEnd_Iio_self] at hle
        exact absurd hle (not_le.mpr ENNReal.coe_lt_top)
      · intro hs
        simp at hs
    rw [hset]
    simp
  · have hγ0 : gamma ω = 0 := le_antisymm (le_of_not_gt hγ) bot_le
    have htimes : (xPath ω).timesAt false = ∅ := by
      rw [timesAt_xPath_false, hγ0]
      ext t
      simp
    have hgapstarts_empty : gapStarts ((xPath ω).timesAt false) = ∅ := by
      rw [htimes]
      ext s
      simp [gapStarts]
    unfold CadlagPath.excursionCount
    rw [hgapstarts_empty]
    simp

private lemma ae_L_pos {c : ℝ≥0} {L : ℝ≥0 → ExpSpace → ℝ}
    (hL : IsExcursionLocalTime filt0.rightCont expP false xPath nu c L)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂expP, 0 < L t ω := by
  filter_upwards [hL.ae_zero, hL.ae_monotone, hL.ae_continuous, hL.ae_support_eq,
    ae_xPath_zero_false] with ω h0 hmono hcont hsupp hx0
  exact Kallenberg.Internal.LocalTime.ClockSupport.pos_of_pos h0 hmono hcont hsupp hx0 ht

private lemma excursionCount_div_eq_zero (ω : ExpSpace) (t : ℝ≥0) :
    (fun h : ℝ≥0 ↦ ((xPath ω).excursionCount false (t : ℝ≥0∞) (longExcursions false h) : ℝ≥0∞) /
      nu (longExcursions false h)) = fun _ ↦ (0 : ℝ≥0∞) := by
  funext h
  rw [excursionCount_xPath_eq_zero ω t h, nu_longExcursions h]
  simp

@[expose] public section

/-- [kallenberg2021], Proposition 29.12: the limit of `η_t D_h / ν D_h` in the last assertion can
fail if `ν` is finite, even with `ν D_h = 1` for all `h`. The process holds at `false` for an
`Exp(1)` time and then jumps to the absorbing state `true`. -/
theorem exists_not_ae_tendsto_excursionCount_longExcursions :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : Ω → CadlagPath Bool) (R : Measure (ℝ≥0 → Bool))
      (ν : Measure (CadlagPath Bool)) (c : ℝ≥0) (L : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 false R P ∧
        (∀ᵐ ω ∂P, (X ω).1 0 = false) ∧ (∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt false))) ∧
        IsExcursionLaw false X ν P ∧
        IsExcursionLocalTime 𝓕 P false X ν c L ∧ (∀ h : ℝ≥0, ν (longExcursions false h) = 1) ∧
        ∀ t : ℝ≥0, 0 < t → ¬ ∀ᵐ ω ∂P, Tendsto
          (fun h : ℝ≥0 ↦ ((X ω).excursionCount false t (longExcursions false h) : ℝ≥0∞) / ν (longExcursions false h)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (L t ω))) := by
  have : IsProbabilityMeasure expP := expP_isProbability
  have hEx := Kallenberg.Internal.LocalTime.exists_isExcursionLocalTime rightCont_complete
    (R := pathLaw) isRegenerativeAt_xProc ae_xPath_zero_false ae_perfect_closure_timesAt_false
    isExcursionLaw_xPath
  obtain ⟨c, L, hL⟩ := hEx
  refine ⟨ExpSpace, (inferInstance : MeasurableSpace ExpSpace), expP, filt0.rightCont, xPath,
    pathLaw, nu, c, L, expP_isProbability, inferInstance, rightCont_complete, isRegenerativeAt_xProc,
    ae_xPath_zero_false, ae_perfect_closure_timesAt_false, isExcursionLaw_xPath, hL,
    nu_longExcursions, ?_⟩
  intro t ht hlim
  have hzero : ∀ᵐ ω ∂expP, Tendsto
      (fun h : ℝ≥0 ↦ ((xPath ω).excursionCount false t (longExcursions false h) : ℝ≥0∞) /
        nu (longExcursions false h)) (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards with ω
    rw [excursionCount_div_eq_zero ω t]
    exact tendsto_const_nhds
  have hlim0 : ∀ᵐ ω ∂expP, ENNReal.ofReal (L t ω) = 0 := by
    filter_upwards [hlim, hzero] with ω hω h0
    exact tendsto_nhds_unique hω h0
  have hpos : ∀ᵐ ω ∂expP, 0 < ENNReal.ofReal (L t ω) := by
    filter_upwards [ae_L_pos hL ht] with ω hω
    exact ENNReal.ofReal_pos.mpr hω
  have hfalse : ∀ᵐ ω ∂expP, False := by
    filter_upwards [hlim0, hpos] with ω h0 hp
    rw [h0] at hp
    exact lt_irrefl 0 hp
  rw [ae_iff] at hfalse
  have huniv : {ω : ExpSpace | ¬ False} = Set.univ := by
    ext ω
    simp
  rw [huniv] at hfalse
  have h1 : expP Set.univ = 1 := expP_isProbability.measure_univ
  exact zero_ne_one (hfalse.symm.trans h1)

end

end Kallenberg.Internal.LocalTime

