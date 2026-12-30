/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.Meeting
public import Kallenberg.Internal.OneDimensionalDiffusions.MeetingRestart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Total variation of shifted paths

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

private noncomputable abbrev shiftKernel (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) :
    Kernel I (ContinuousPath EReal) :=
  P.comap (fun x : I ↦ ((x : ℝ) : EReal))
    (measurable_coe_real_ereal.comp measurable_subtype_coe)

namespace ShiftDistance

private lemma H_lt_top_iff {p : ContinuousPath EReal × ContinuousPath EReal} :
    MeetingRestart.H p < ⊤ ↔ ∃ t, p.1.1 t = p.2.1 t := by
  constructor
  · intro hlt
    by_contra hne
    have hempty : {t : ℝ≥0 | (t, p) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
        q.2.1.1 q.1 = q.2.2.1 q.1}} = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      exact fun ht => hne ⟨t, ht⟩
    have htop : MeetingRestart.H p = ⊤ := by
      unfold MeetingRestart.H debut
      rw [hempty, Set.image_empty, sInf_empty]
    exact (ne_of_lt hlt) htop
  · rintro ⟨t, ht⟩
    have hle : MeetingRestart.H p ≤ (t : WithTop ℝ≥0) := by
      unfold MeetingRestart.H debut
      exact sInf_le ⟨t, ht, rfl⟩
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top t)

private lemma prod_bind_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Kernel α γ} {η : Kernel β γ}
    [IsMarkovKernel κ] [IsMarkovKernel η] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (γ × γ)} (hs : MeasurableSet s) :
    ((μ.bind κ).prod (ν.bind η)) s = ∫⁻ x, ∫⁻ y, ((κ x).prod (η y)) s ∂ν ∂μ := by
  have hμκ : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind κ.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  have hνη : IsProbabilityMeasure (ν.bind η) :=
    isProbabilityMeasure_bind η.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  rw [Measure.prod_apply hs]
  have h1_meas : Measurable fun w : γ => (ν.bind η) (Prod.mk w ⁻¹' s) :=
    measurable_measure_prodMk_left (ν := ν.bind η) hs
  rw [Measure.lintegral_bind κ.aemeasurable h1_meas.aemeasurable]
  have hinner1 (x : α) : ∫⁻ w : γ, (ν.bind η) (Prod.mk w ⁻¹' s) ∂κ x =
      ∫⁻ w : γ, ∫⁻ y : β, η y (Prod.mk w ⁻¹' s) ∂ν ∂κ x := by
    refine lintegral_congr fun w => ?_
    exact Measure.bind_apply (measurable_prodMk_left hs) η.aemeasurable
  simp_rw [hinner1]
  have hFmeas : Measurable (Function.uncurry (fun (w : γ) (y : β) =>
      η y (Prod.mk w ⁻¹' s))) := by
    let κ' : Kernel (γ × β) γ := Kernel.comap η Prod.snd measurable_snd
    have hκ' : IsSFiniteKernel κ' := inferInstance
    have huncurry : Measurable (Function.uncurry (fun (z : γ × β) (v : γ) =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) (z.1, v))) := by
      have hg : Measurable fun p : (γ × β) × γ => (p.1.1, p.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact (measurable_const.indicator hs).comp hg
    have hmeas : Measurable fun z : γ × β =>
        ∫⁻ v : γ, s.indicator (fun _ => (1 : ℝ≥0∞)) (z.1, v) ∂κ' z :=
      huncurry.lintegral_kernel_prod_right (κ := κ')
    have hEq : (fun z : γ × β => ∫⁻ v : γ,
        s.indicator (fun _ => (1 : ℝ≥0∞)) (z.1, v) ∂κ' z) =
        fun z : γ × β => η z.2 (Prod.mk z.1 ⁻¹' s) := by
      ext z
      change ∫⁻ v : γ, (Prod.mk z.1 ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) v ∂η z.2 = _
      rw [lintegral_indicator (measurable_prodMk_left (x := z.1) hs), setLIntegral_one]
    rwa [hEq] at hmeas
  have hstep4 (x : α) :
      ∫⁻ w : γ, ∫⁻ y : β, η y (Prod.mk w ⁻¹' s) ∂ν ∂κ x =
      ∫⁻ y : β, ∫⁻ w : γ, η y (Prod.mk w ⁻¹' s) ∂κ x ∂ν := by
    refine lintegral_lintegral_swap (μ := κ x) (ν := ν)
      (f := fun (w : γ) (y : β) => η y (Prod.mk w ⁻¹' s)) ?_
    exact hFmeas.aemeasurable
  simp_rw [hstep4]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  exact (Measure.prod_apply (μ := κ x) (ν := η y) hs).symm

private lemma ae_H_lt_top {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂(((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))),
      MeetingRestart.H p < ⊤ := by
  have hPmarkov : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  have hQmarkov : IsMarkovKernel (shiftKernel I P) := by
    unfold shiftKernel
    infer_instance
  have hset : MeasurableSet {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p = ⊤} :=
    MeetingRestart.meas (measurableSet_singleton ⊤)
  have hinner (x y : I) :
      ((shiftKernel I P x).prod (shiftKernel I P y)) {p | MeetingRestart.H p = ⊤} = 0 := by
    change ((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal)))
      {p : ContinuousPath EReal × ContinuousPath EReal | MeetingRestart.H p = ⊤} = 0
    have hmeet := Meeting.meet hP hr x.2 y.2
    have hae : ∀ᵐ p ∂((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))),
        MeetingRestart.H p < ⊤ := by
      filter_upwards [hmeet] with p hp
      exact H_lt_top_iff.2 hp
    have h0 := ae_iff.1 hae
    have hset' : {p : ContinuousPath EReal × ContinuousPath EReal | ¬ MeetingRestart.H p < ⊤} =
        {p : ContinuousPath EReal × ContinuousPath EReal | MeetingRestart.H p = ⊤} := by
      ext p
      simp [lt_top_iff_ne_top]
    rwa [hset'] at h0
  have hzero : ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
      {p | MeetingRestart.H p = ⊤} = 0 := by
    rw [prod_bind_apply (κ := shiftKernel I P) (η := shiftKernel I P) hset]
    simp_rw [hinner]
    simp
  rw [ae_iff]
  have hcompl : {p : ContinuousPath EReal × ContinuousPath EReal | ¬ MeetingRestart.H p < ⊤} =
      {p | MeetingRestart.H p = ⊤} := by
    ext p
    simp [lt_top_iff_ne_top]
  rw [hcompl]
  exact hzero

private lemma restrict_shift_eq {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P)
    {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ≥0) :
    let νx := μ.bind (shiftKernel I P)
    let νy := ν.bind (shiftKernel I P)
    let E := {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}
    ((νx.prod νy).restrict E).map (fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.1.shift t) =
    ((νx.prod νy).restrict E).map (fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.2.shift t) := by
  intro νx νy E
  have hPmarkov : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  have hQmarkov : IsMarkovKernel (shiftKernel I P) := by
    unfold shiftKernel
    infer_instance
  have hE : MeasurableSet E := MeetingRestart.meas measurableSet_Iic
  have hsh1 : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_fst)
  have hsh2 : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal => p.2.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_snd)
  refine Measure.ext fun A hA => ?_
  have hIA1 : MeasurableSet ((fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.1.shift t) ⁻¹' A) := hsh1 hA
  have hIA2 : MeasurableSet ((fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.2.shift t) ⁻¹' A) := hsh2 hA
  have hinner (x y : I) :
      ((shiftKernel I P x).prod (shiftKernel I P y)) (E ∩ (fun p => p.1.shift t) ⁻¹' A) =
      ((shiftKernel I P x).prod (shiftKernel I P y)) (E ∩ (fun p => p.2.shift t) ⁻¹' A) := by
    change ((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal)))
      (E ∩ (fun p => p.1.shift t) ⁻¹' A) =
      ((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal)))
      (E ∩ (fun p => p.2.shift t) ⁻¹' A)
    have hcommon : (((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E).map
        (fun p => p.1.shift t) =
        (((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E).map
        (fun p => p.2.shift t) := by
      simpa [E] using MeetingRestart.common hP ((x : ℝ) : EReal) ((y : ℝ) : EReal) t
    calc ((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))) (E ∩ (fun p => p.1.shift t) ⁻¹' A)
        = (((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E)
            ((fun p => p.1.shift t) ⁻¹' A) := by
            rw [Measure.restrict_apply hIA1, Set.inter_comm]
      _ = ((((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E).map
            (fun p => p.1.shift t)) A := by rw [Measure.map_apply hsh1 hA]
      _ = ((((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E).map
            (fun p => p.2.shift t)) A := by rw [hcommon]
      _ = (((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))).restrict E)
            ((fun p => p.2.shift t) ⁻¹' A) := by rw [Measure.map_apply hsh2 hA]
      _ = ((P ((x : ℝ) : EReal)).prod (P ((y : ℝ) : EReal))) (E ∩ (fun p => p.2.shift t) ⁻¹' A) := by
            rw [Measure.restrict_apply hIA2, Set.inter_comm]
  calc (((νx.prod νy).restrict E).map (fun p : ContinuousPath EReal × ContinuousPath EReal =>
        p.1.shift t)) A
      = ((νx.prod νy).restrict E) ((fun p => p.1.shift t) ⁻¹' A) := by
          rw [Measure.map_apply hsh1 hA]
    _ = (νx.prod νy) (E ∩ (fun p => p.1.shift t) ⁻¹' A) := by
          rw [Measure.restrict_apply hIA1, Set.inter_comm]
    _ = ∫⁻ x, ∫⁻ y, ((shiftKernel I P x).prod (shiftKernel I P y))
          (E ∩ (fun p => p.1.shift t) ⁻¹' A) ∂ν ∂μ := by
          rw [prod_bind_apply (κ := shiftKernel I P) (η := shiftKernel I P) (hE.inter hIA1)]
    _ = ∫⁻ x, ∫⁻ y, ((shiftKernel I P x).prod (shiftKernel I P y))
          (E ∩ (fun p => p.2.shift t) ⁻¹' A) ∂ν ∂μ := by
          refine lintegral_congr fun x => lintegral_congr fun y => hinner x y
    _ = (νx.prod νy) (E ∩ (fun p => p.2.shift t) ⁻¹' A) := by
          rw [prod_bind_apply (κ := shiftKernel I P) (η := shiftKernel I P) (hE.inter hIA2)]
    _ = ((νx.prod νy).restrict E) ((fun p => p.2.shift t) ⁻¹' A) := by
          rw [Measure.restrict_apply hIA2, Set.inter_comm]
    _ = (((νx.prod νy).restrict E).map (fun p : ContinuousPath EReal × ContinuousPath EReal =>
        p.2.shift t)) A := by
          rw [Measure.map_apply hsh2 hA]

private lemma restrict_map_le_fst {νx νy : Measure (ContinuousPath EReal)}
    [IsProbabilityMeasure νx] [IsProbabilityMeasure νy] (t : ℝ≥0) :
    ((νx.prod νy).restrict {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}).map
        (fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t) ≤
      νx.map (fun w : ContinuousPath EReal => w.shift t) := by
  have hshT : Measurable fun w : ContinuousPath EReal => w.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_id)
  have hsh1 : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_fst)
  refine Measure.le_iff.2 fun A hA => ?_
  have hA' : MeasurableSet ((fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.1.shift t) ⁻¹' A) := hsh1 hA
  calc (((νx.prod νy).restrict {p : ContinuousPath EReal × ContinuousPath EReal |
        MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}).map
        (fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t)) A
      = ((νx.prod νy).restrict {p | MeetingRestart.H p ≤ (t : WithTop ℝ≥0)})
          ((fun p => p.1.shift t) ⁻¹' A) := by rw [Measure.map_apply hsh1 hA]
    _ = (νx.prod νy) ({p | MeetingRestart.H p ≤ (t : WithTop ℝ≥0)} ∩
          (fun p => p.1.shift t) ⁻¹' A) := by
          rw [Measure.restrict_apply hA', Set.inter_comm]
    _ ≤ (νx.prod νy) ((fun p => p.1.shift t) ⁻¹' A) := measure_mono Set.inter_subset_right
    _ = (νx.prod νy) (Prod.fst ⁻¹' ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A)) := rfl
    _ = (νx.prod νy).fst ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A) := by
          rw [Measure.fst_apply (hshT hA)]
    _ = νx ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A) := by rw [Measure.fst_prod]
    _ = (νx.map (fun w : ContinuousPath EReal => w.shift t)) A := by
          rw [Measure.map_apply hshT hA]

private lemma restrict_map_le_snd {νx νy : Measure (ContinuousPath EReal)}
    [IsProbabilityMeasure νx] [IsProbabilityMeasure νy] (t : ℝ≥0) :
    ((νx.prod νy).restrict {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}).map
        (fun p : ContinuousPath EReal × ContinuousPath EReal => p.2.shift t) ≤
      νy.map (fun w : ContinuousPath EReal => w.shift t) := by
  have hshT : Measurable fun w : ContinuousPath EReal => w.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_id)
  have hsh2 : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal => p.2.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_snd)
  refine Measure.le_iff.2 fun A hA => ?_
  have hA' : MeasurableSet ((fun p : ContinuousPath EReal × ContinuousPath EReal =>
      p.2.shift t) ⁻¹' A) := hsh2 hA
  calc (((νx.prod νy).restrict {p : ContinuousPath EReal × ContinuousPath EReal |
        MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}).map
        (fun p : ContinuousPath EReal × ContinuousPath EReal => p.2.shift t)) A
      = ((νx.prod νy).restrict {p | MeetingRestart.H p ≤ (t : WithTop ℝ≥0)})
          ((fun p => p.2.shift t) ⁻¹' A) := by rw [Measure.map_apply hsh2 hA]
    _ = (νx.prod νy) ({p | MeetingRestart.H p ≤ (t : WithTop ℝ≥0)} ∩
          (fun p => p.2.shift t) ⁻¹' A) := by
          rw [Measure.restrict_apply hA', Set.inter_comm]
    _ ≤ (νx.prod νy) ((fun p => p.2.shift t) ⁻¹' A) := measure_mono Set.inter_subset_right
    _ = (νx.prod νy) (Prod.snd ⁻¹' ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A)) := rfl
    _ = (νx.prod νy).snd ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A) := by
          rw [Measure.snd_apply (hshT hA)]
    _ = νy ((fun w : ContinuousPath EReal => w.shift t) ⁻¹' A) := by rw [Measure.snd_prod]
    _ = (νy.map (fun w : ContinuousPath EReal => w.shift t)) A := by
          rw [Measure.map_apply hshT hA]

private lemma isProbabilityMeasure_bind_shiftKernel {I : Set ℝ}
    {P : Kernel EReal (ContinuousPath EReal)} (hP : IsRegularDiffusion I P)
    {μ : Measure I} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.bind (shiftKernel I P)) := by
  have hPmarkov : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  have hQmarkov : IsMarkovKernel (shiftKernel I P) := by
    unfold shiftKernel
    infer_instance
  exact isProbabilityMeasure_bind (shiftKernel I P).aemeasurable
    (Eventually.of_forall fun _ => inferInstance)

private lemma tendsto_measure_H_gt {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ≥0 ↦ ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
      {p | MeetingRestart.H p > (t : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  have hνx : IsProbabilityMeasure (μ.bind (shiftKernel I P)) :=
    isProbabilityMeasure_bind_shiftKernel hP
  have hνy : IsProbabilityMeasure (ν.bind (shiftKernel I P)) :=
    isProbabilityMeasure_bind_shiftKernel hP
  let S : ℝ≥0 → Set (ContinuousPath EReal × ContinuousPath EReal) :=
    fun t => {p | MeetingRestart.H p > (t : WithTop ℝ≥0)}
  have hmeasures : ∀ t, MeasurableSet (S t) := by
    intro t
    have hE : MeasurableSet {p : ContinuousPath EReal × ContinuousPath EReal |
        MeetingRestart.H p ≤ (t : WithTop ℝ≥0)} :=
      MeetingRestart.meas measurableSet_Iic
    have heq : S t = {p : ContinuousPath EReal × ContinuousPath EReal |
        MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, gt_iff_lt]
      exact (not_le (a := MeetingRestart.H p) (b := (t : WithTop ℝ≥0))).symm
    rw [heq]
    exact hE.compl
  have hm : Antitone S := by
    intro s t hst p hp
    change MeetingRestart.H p > (t : WithTop ℝ≥0) at hp
    change MeetingRestart.H p > (s : WithTop ℝ≥0)
    exact lt_of_le_of_lt (WithTop.coe_le_coe.2 hst) hp
  have hinter : (⋂ t : ℝ≥0, S t) = {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p = ⊤} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    constructor
    · intro hp
      by_contra hne
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
      have h1 : MeetingRestart.H p > (r : WithTop ℝ≥0) := hp r
      rw [hr] at h1
      exact lt_irrefl _ h1
    · intro hp t
      rw [hp]
      exact WithTop.coe_lt_top t
  have hlim := tendsto_measure_iInter_atTop (μ := (μ.bind (shiftKernel I P)).prod
      (ν.bind (shiftKernel I P))) (s := S)
    (fun t => (hmeasures t).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  have hzero : ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
      (⋂ t : ℝ≥0, S t) = 0 := by
    rw [hinter]
    simpa [lt_top_iff_ne_top] using ae_iff.1 (ae_H_lt_top hP hr)
  rw [hzero] at hlim
  simpa only [S, Function.comp_def] using hlim

private lemma etvDist_map_shift_le {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P)
    {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ≥0) :
    etvDist ((μ.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t))
      ((ν.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t)) ≤
      2 * ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
        {p | MeetingRestart.H p > (t : WithTop ℝ≥0)} := by
  have hνx : IsProbabilityMeasure (μ.bind (shiftKernel I P)) :=
    isProbabilityMeasure_bind_shiftKernel hP
  have hνy : IsProbabilityMeasure (ν.bind (shiftKernel I P)) :=
    isProbabilityMeasure_bind_shiftKernel hP
  let E : Set (ContinuousPath EReal × ContinuousPath EReal) :=
    {p | MeetingRestart.H p ≤ (t : WithTop ℝ≥0)}
  let lam : Measure (ContinuousPath EReal) :=
    (((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))).restrict E).map
      (fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t)
  have hE : MeasurableSet E := MeetingRestart.meas measurableSet_Iic
  have hshT : Measurable fun w : ContinuousPath EReal => w.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_id)
  have hsh1 : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_fst)
  have hlam_le_x : lam ≤ (μ.bind (shiftKernel I P)).map
      (fun w : ContinuousPath EReal => w.shift t) :=
    restrict_map_le_fst t
  have hlam_le_y : lam ≤ (ν.bind (shiftKernel I P)).map
      (fun w : ContinuousPath EReal => w.shift t) := by
    have hEq : lam = (((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))).restrict E).map
        (fun p : ContinuousPath EReal × ContinuousPath EReal => p.2.shift t) :=
      restrict_shift_eq hP t
    rw [hEq]
    exact restrict_map_le_snd t
  have hlam_univ : lam Set.univ = ((μ.bind (shiftKernel I P)).prod
      (ν.bind (shiftKernel I P))) E := by
    calc lam Set.univ
        = (((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))).restrict E)
            ((fun p : ContinuousPath EReal × ContinuousPath EReal => p.1.shift t) ⁻¹' Set.univ) := by
            rw [Measure.map_apply hsh1 MeasurableSet.univ]
      _ = (((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))).restrict E) Set.univ := by
            rw [Set.preimage_univ]
      _ = ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) E :=
            Measure.restrict_apply_univ E
  have hmap_univ_x : ((μ.bind (shiftKernel I P)).map
      (fun w : ContinuousPath EReal => w.shift t)) Set.univ = 1 := by
    rw [Measure.map_apply hshT MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmap_univ_y : ((ν.bind (shiftKernel I P)).map
      (fun w : ContinuousPath EReal => w.shift t)) Set.univ = 1 := by
    rw [Measure.map_apply hshT MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hsub : (1 : ℝ≥0∞) - ((μ.bind (shiftKernel I P)).prod
      (ν.bind (shiftKernel I P))) E =
      ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) Eᶜ := by
    refine ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) ?_
    rw [add_comm, measure_add_measure_compl hE, measure_univ]
  have hEcompl : Eᶜ = {p : ContinuousPath EReal × ContinuousPath EReal |
      MeetingRestart.H p > (t : WithTop ℝ≥0)} := by
    ext p
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, gt_iff_lt]
    exact not_le (a := MeetingRestart.H p) (b := (t : WithTop ℝ≥0))
  calc etvDist ((μ.bind (shiftKernel I P)).map
        (fun w : ContinuousPath EReal => w.shift t))
        ((ν.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t))
      ≤ etvDist ((μ.bind (shiftKernel I P)).map (fun w => w.shift t)) lam +
          etvDist lam ((ν.bind (shiftKernel I P)).map (fun w => w.shift t)) :=
          etvDist_triangle _ _ _
    _ = etvDist lam ((μ.bind (shiftKernel I P)).map (fun w => w.shift t)) +
          etvDist lam ((ν.bind (shiftKernel I P)).map (fun w => w.shift t)) := by
          rw [etvDist_comm ((μ.bind (shiftKernel I P)).map (fun w => w.shift t)) lam]
    _ = (((μ.bind (shiftKernel I P)).map (fun w => w.shift t)) Set.univ - lam Set.univ) +
          (((ν.bind (shiftKernel I P)).map (fun w => w.shift t)) Set.univ - lam Set.univ) := by
          rw [etvDist_of_le hlam_le_x, etvDist_of_le hlam_le_y]
    _ = (1 - ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) E) +
          (1 - ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) E) := by
          rw [hlam_univ, hmap_univ_x, hmap_univ_y]
    _ = ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) Eᶜ +
          ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) Eᶜ := by
          rw [hsub]
    _ = 2 * ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P))) Eᶜ := by
          rw [two_mul]
    _ = 2 * ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
          {p | MeetingRestart.H p > (t : WithTop ℝ≥0)} := by
          rw [hEcompl]

end ShiftDistance

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Lemma 33.17: a regular, recurrent diffusion, on any scale, is strongly
ergodic: for any two initial laws `μ₁` and `μ₂` on `I`, the distance in total variation between the
laws of the shifted path `θ_t X` under `P_{μ₁}` and `P_{μ₂}` tends to `0` as `t → ∞`. -/
theorem isStronglyErgodic_of_isRecurrentDiffusion
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) :
    IsStronglyErgodic ContinuousPath.shift
      (P.comap (fun x : I ↦ ((x : ℝ) : EReal))
        (measurable_coe_real_ereal.comp measurable_subtype_coe)) := by
  intro μ ν hμ hν
  have hνx : IsProbabilityMeasure (μ.bind (shiftKernel I P)) :=
    ShiftDistance.isProbabilityMeasure_bind_shiftKernel hP
  have hνy : IsProbabilityMeasure (ν.bind (shiftKernel I P)) :=
    ShiftDistance.isProbabilityMeasure_bind_shiftKernel hP
  change Tendsto (fun t : ℝ≥0 ↦
    etvDist ((μ.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t))
      ((ν.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t)))
    atTop (𝓝 0)
  have hbound (t : ℝ≥0) :
      etvDist ((μ.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t))
        ((ν.bind (shiftKernel I P)).map (fun w : ContinuousPath EReal => w.shift t)) ≤
        2 * ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
          {p | MeetingRestart.H p > (t : WithTop ℝ≥0)} :=
    ShiftDistance.etvDist_map_shift_le (P := P) (μ := μ) (ν := ν) hP t
  have hlim : Tendsto (fun t : ℝ≥0 ↦
      2 * ((μ.bind (shiftKernel I P)).prod (ν.bind (shiftKernel I P)))
        {p | MeetingRestart.H p > (t : WithTop ℝ≥0)}) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2)
      (ShiftDistance.tendsto_measure_H_gt (P := P) (μ := μ) (ν := ν) hP hr) (Or.inr ENNReal.ofNat_ne_top)
    rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hbound

end Kallenberg.Internal.OneDimensionalDiffusions
