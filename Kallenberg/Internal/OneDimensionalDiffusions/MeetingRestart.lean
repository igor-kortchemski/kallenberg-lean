/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Martingale.HittingTimes
import Kallenberg.Markov.Definitions
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Auxiliary results: Restart by sections at the first meeting

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace MeetingRestart

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The first meeting time of two continuous paths in the extended line. -/
noncomputable def H (p : ContinuousPath EReal × ContinuousPath EReal) : WithTop ℝ≥0 :=
  debut {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
    q.2.1.1 q.1 = q.2.2.1 q.1} p

/-- The first meeting time is symmetric in the two paths. -/
private lemma H_swap (w v : ContinuousPath EReal) : H (w, v) = H (v, w) := by
  unfold H debut
  have hsets : {t : ℝ≥0 | (t, w, v) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
      q.2.1.1 q.1 = q.2.2.1 q.1}} =
      {t : ℝ≥0 | (t, v, w) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
      q.2.1.1 q.1 = q.2.2.1 q.1}} := by
    ext t
    exact eq_comm
  rw [hsets]

/-- For a fixed second path, the first meeting time is an optional time of the first path. -/
private lemma isStoppingTime_fixed (v : ContinuousPath EReal) :
    IsStoppingTime (Filtration.pathRightCont Continuous)
      (fun w : ContinuousPath EReal ↦ H (w, v)) := by
  let : MetricSpace EReal := TopologicalSpace.metrizableSpaceMetric EReal
  let Z : ℝ≥0 → ContinuousPath EReal → EReal × EReal := fun s w ↦ (w.1 s, v.1 s)
  have hm (t : ℝ≥0) : Measurable (fun w : ContinuousPath EReal ↦ w.1 t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath EReal)) :=
    Filtration.induced (fun t (w : ContinuousPath EReal) ↦ w.1 t) hm
  have hX : Adapted 𝓕 (fun t (w : ContinuousPath EReal) ↦ w.1 t) :=
    fun t ↦ measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  have hZ : Adapted 𝓕 Z := fun t ↦ (hX t).prodMk measurable_const
  have hZcont : ∀ w, Continuous fun s ↦ Z s w := fun w ↦ w.2.prodMk v.2
  let D : Set (EReal × EReal) := {q | q.1 = q.2}
  have hD : IsClosed D := isClosed_eq continuous_fst continuous_snd
  have hpos : IsStoppingTime 𝓕.rightCont (hittingPos Z D) :=
    Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1
      (isWeaklyOptional_hittingPos_of_isClosed hZ hZcont hD)
  intro t
  have h0 : MeasurableSet[𝓕.rightCont t] {w | Z 0 w ∈ D} :=
    𝓕.rightCont.mono (zero_le : (0 : ℝ≥0) ≤ t) _
      (Filtration.le_rightCont (𝓕 := 𝓕) 0 _ (hZ 0 hD.measurableSet))
  have heq : {w | H (w, v) ≤ t} = {w | Z 0 w ∈ D} ∪ {w | hittingPos Z D w ≤ t} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hw : Z 0 w ∈ D
    · have h : H (w, v) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        exact sInf_le ⟨0, hw, rfl⟩
      exact ⟨fun _ ↦ Or.inl hw, fun _ ↦ h.trans (WithTop.coe_le_coe.2 zero_le)⟩
    · have h : H (w, v) = hittingPos Z D w := by
        have hs : {s : ℝ≥0 | (s, w, v) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
            q.2.1.1 q.1 = q.2.2.1 q.1}} =
            {s : ℝ≥0 | 0 < s ∧ Z s w ∈ D} := by
          ext s
          refine ⟨fun hs ↦ ⟨pos_iff_ne_zero.2 ?_, hs⟩, fun hs ↦ hs.2⟩
          rintro rfl
          exact hw hs
        unfold H debut hittingPos
        rw [hs]
      rw [h]
      exact ⟨Or.inr, fun h' ↦ h'.resolve_left hw⟩
  change MeasurableSet[𝓕.rightCont t] _
  rw [heq]
  exact h0.union (hpos t)

/-- At a finite first meeting time, the two paths are equal. -/
private lemma eq_at_H {p : ContinuousPath EReal × ContinuousPath EReal} (hfin : H p ≠ ⊤) :
    p.1.1 ((H p).untopD 0) = p.2.1 ((H p).untopD 0) := by
  let S : Set ℝ≥0 := {s | p.1.1 s = p.2.1 s}
  have hSne : S.Nonempty := by
    by_contra hne
    have hTempty : {s : ℝ≥0 | (s, p) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
        q.2.1.1 q.1 = q.2.2.1 q.1}} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro hs
      exact hne ⟨s, hs⟩
    have htop : H p = ⊤ := by
      unfold H debut
      rw [hTempty, Set.image_empty, sInf_empty]
    exact hfin htop
  have hSclosed : IsClosed S := by
    have hcont : Continuous fun s : ℝ≥0 ↦ (p.1.1 s, p.2.1 s) := p.1.2.prodMk p.2.2
    exact (isClosed_eq continuous_fst continuous_snd).preimage hcont
  have hdebut : H p = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
    unfold H debut
    rw [show {t : ℝ≥0 | (t, p) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
        q.2.1.1 q.1 = q.2.2.1 q.1}} = S from rfl]
    exact (WithTop.coe_sInf' hSne (OrderBot.bddBelow S)).symm
  have huntop : (H p).untopD 0 = sInf S := by
    rw [hdebut, WithTop.untopD_coe]
  rw [huntop]
  exact hSclosed.csInf_mem hSne (OrderBot.bddBelow S)

/-- A shift by `τ` followed by a shift by `t - τ` is the shift by `t`. -/
private lemma shift_shift_eq (w : ContinuousPath EReal) {τ t : ℝ≥0} (hτt : τ ≤ t) :
    (w.shift τ).shift (t - τ) = w.shift t := by
  ext s
  simp only [ContinuousPath.shift, shiftPath]
  rw [add_assoc, add_comm (t - τ) τ, add_tsub_cancel_of_le hτt]

/-- The measure of an intersection with a preimage is the integral of the indicator. -/
private lemma measure_inter_preimage_eq_lintegral_indicator {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) {G : Set Ω} {f : Ω → Ω'} (hf : Measurable f)
    {B : Set Ω'} (hB : MeasurableSet B) :
    μ (G ∩ f ⁻¹' B) = ∫⁻ w in G, ((B.indicator (fun _ ↦ 1)) (f w)) ∂μ := by
  rw [Set.inter_comm G (f ⁻¹' B), ← setLIntegral_one (f ⁻¹' B ∩ G)]
  have hind : (fun w ↦ ((B.indicator (fun _ ↦ (1 : ℝ≥0∞))) (f w))) =
      (f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext w
    by_cases h : f w ∈ B <;> simp [Set.indicator, h]
  rw [hind, setLIntegral_indicator (hf hB) (fun _ ↦ (1 : ℝ≥0∞)), setLIntegral_one]

/-- Restarting the first path at the meeting time, for a fixed second path. -/
private lemma fixed_path_restart (h : IsDiffusion I P) (x : EReal) (v : ContinuousPath EReal)
    (t : ℝ≥0) {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) :
    ∫⁻ w in {w | H (w, v) ≤ (t : WithTop ℝ≥0)}, ((A.indicator (fun _ ↦ 1)) (w.shift t)) ∂P x =
      ∫⁻ w in {w | H (w, v) ≤ (t : WithTop ℝ≥0)},
        P (w.1 ((H (w, v)).untopD 0))
          {u | u.shift (t - (H (w, v)).untopD 0) ∈ A} ∂P x := by
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w ↦ H (w, v)
  let F : Set (ContinuousPath EReal) := {w | τ w ≤ (t : WithTop ℝ≥0)}
  let ρ : ContinuousPath EReal → ℝ≥0 :=
    fun w ↦ if τ w ≤ (t : WithTop ℝ≥0) then t - (τ w).untopD 0 else 0
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ := isStoppingTime_fixed v
  have hτ_amb : Measurable[hτ.ambientSpace] τ :=
    hτ.measurable.mono (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
  have hF : MeasurableSet[hτ.ambientSpace] F := by
    simpa [F, τ] using (Kallenberg.Internal.Martingale.measurableSet_ambientSpace_inter_le hτ
      (isStoppingTime_const (Filtration.pathRightCont Continuous) t)).1
  have hρ_amb : Measurable[hτ.ambientSpace] ρ := by
    have hset : MeasurableSet {r : WithTop ℝ≥0 | r ≤ (t : WithTop ℝ≥0)} := measurableSet_Iic
    have hsub : Measurable fun x : ℝ≥0 ↦ t - x := by fun_prop
    have hfun : Measurable fun r : WithTop ℝ≥0 ↦
        (if r ≤ (t : WithTop ℝ≥0) then t - r.untopD 0 else 0) :=
      Measurable.ite hset (hsub.comp (WithTop.measurable_untopD 0)) measurable_const
    exact hfun.comp hτ_amb
  have hρ : Measurable ρ := hρ_amb.mono (fun _ hB ↦ hB.1) le_rfl
  have hfin : ∀ w ∈ F, τ w ≠ ⊤ := fun w hw ↦ ne_top_of_le_ne_top (WithTop.coe_ne_top) hw
  let state : ContinuousPath EReal → EReal := fun w ↦ w.1 ((τ w).untopD 0)
  have hstate : Measurable state := by
    have hpair : Measurable fun w : ContinuousPath EReal ↦ (((τ w).untopD 0), w) :=
      (hτ.measurable'.untopD 0).prodMk measurable_id
    exact TimeValues.joint.comp hpair
  let shiftMap : ContinuousPath EReal → ℝ≥0 × ContinuousPath EReal :=
    fun w ↦ (ρ w, w.shift ((τ w).untopD 0))
  have hshiftFun : Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp (((hτ.measurable'.untopD 0).prodMk measurable_id))
  have hshiftMap : Measurable shiftMap := hρ.prodMk hshiftFun
  let ν : Measure (ContinuousPath EReal) := (P x).restrict F
  let κ : Measure (ℝ≥0 × ContinuousPath EReal) := ν.map shiftMap
  let K : Kernel (ContinuousPath EReal) (ℝ≥0 × ContinuousPath EReal) :=
    (Kernel.deterministic ρ hρ).prod (P.comap state hstate)
  let η : Measure (ℝ≥0 × ContinuousPath EReal) := ν.bind K
  have : IsMarkovKernel P := h.isMarkovKernel
  have : IsProbabilityMeasure (P x) := h.isMarkovKernel.isProbabilityMeasure x
  have : IsFiniteMeasure ν := inferInstance
  have : IsFiniteMeasure κ := Measure.isFiniteMeasure_map ν shiftMap
  have hκη : κ = η := by
    refine MeasureTheory.ext_of_generate_finite
      (Set.image2 (· ×ˢ ·) {s : Set ℝ≥0 | MeasurableSet s}
        {s : Set (ContinuousPath EReal) | MeasurableSet s})
      generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨C, hC, B, hB, rfl⟩
      have hC' : MeasurableSet C := hC
      have hB' : MeasurableSet B := hB
      have hCB : MeasurableSet (C ×ˢ B) := hC'.prod hB'
      have hpre : shiftMap ⁻¹' (C ×ˢ B) =
          ρ ⁻¹' C ∩ (fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' B := by
        ext w
        simp only [shiftMap, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]
      have hG : MeasurableSet[hτ.ambientSpace] (F ∩ ρ ⁻¹' C) := hF.inter (hρ_amb hC')
      have hGfin : ∀ w ∈ F ∩ ρ ⁻¹' C, τ w ≠ ⊤ := fun w hw ↦ hfin w hw.1
      have hBmeas : Measurable (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) := Measurable.indicator measurable_const hB'
      have hrestart := Kallenberg.Internal.OneDimensionalDiffusions.Restart.restart h x hτ hG hGfin hBmeas
      have hleft : κ (C ×ˢ B) =
          ∫⁻ w in F ∩ ρ ⁻¹' C, ((B.indicator (fun _ ↦ 1)) (w.shift ((τ w).untopD 0))) ∂P x := by
        change (ν.map shiftMap) (C ×ˢ B) = _
        rw [Measure.map_apply hshiftMap hCB, Measure.restrict_apply (hshiftMap hCB), hpre,
          Set.inter_comm (ρ ⁻¹' C ∩ (fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' B) F,
          ← Set.inter_assoc]
        exact measure_inter_preimage_eq_lintegral_indicator (P x) hshiftFun hB'
      have hright : η (C ×ˢ B) =
          ∫⁻ w in F ∩ ρ ⁻¹' C, P (state w) B ∂P x := by
        change (ν.bind K) (C ×ˢ B) = _
        rw [Measure.bind_apply hCB (Kernel.aemeasurable K)]
        change ∫⁻ w, K w (C ×ˢ B) ∂ν = _
        have hKrect : ∀ w, K w (C ×ˢ B) =
            (C.indicator (fun _ ↦ 1) (ρ w)) * P (state w) B := by
          intro w
          change ((Kernel.deterministic ρ hρ).prod (P.comap state hstate)) w (C ×ˢ B) = _
          rw [Kernel.prod_apply_prod (κ := Kernel.deterministic ρ hρ)
            (η := P.comap state hstate) (a := w)]
          simp only [Kernel.deterministic_apply, Kernel.comap_apply]
          rw [Measure.dirac_apply' _ hC']
          simp [Set.indicator]
        simp_rw [hKrect]
        have hind : (fun w ↦ (C.indicator (fun _ ↦ (1 : ℝ≥0∞))) (ρ w) * P (state w) B) =
            (ρ ⁻¹' C).indicator (fun w ↦ P (state w) B) := by
          funext w
          by_cases hw : ρ w ∈ C <;> simp [Set.indicator, hw]
        rw [hind, lintegral_indicator (hρ hC'), Measure.restrict_restrict (hρ hC'), Set.inter_comm]
      rw [hleft, hright, hrestart]
      refine lintegral_congr fun w ↦ ?_
      rw [lintegral_indicator hB', setLIntegral_one]
    · change (ν.map shiftMap) Set.univ = (ν.bind K) Set.univ
      rw [Measure.map_apply hshiftMap MeasurableSet.univ, Set.preimage_univ,
        Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable K)]
      rw [← lintegral_one (μ := ν)]
      refine lintegral_congr fun w ↦ ?_
      change 1 = ((Kernel.deterministic ρ hρ).prod (P.comap state hstate)) w Set.univ
      rw [Kernel.prod_apply (κ := Kernel.deterministic ρ hρ)
        (η := P.comap state hstate) (a := w)]
      simp only [Kernel.deterministic_apply, Kernel.comap_apply]
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      simp
  let S : Set (ℝ≥0 × ContinuousPath EReal) := {q | q.2.shift q.1 ∈ A}
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun z : ℝ≥0 × ContinuousPath EReal ↦ z.2.shift z.1) ⁻¹' A)
    exact TimeValues.shift hA
  have hset : F ∩ shiftMap ⁻¹' S = F ∩ (fun w ↦ w.shift t) ⁻¹' A := by
    ext w
    constructor
    · rintro ⟨hw, hwS⟩
      have hwle : τ w ≤ (t : WithTop ℝ≥0) := hw
      have hτle : (τ w).untopD 0 ≤ t := WithTop.untopD_le hwle
      have hρeq : ρ w = t - (τ w).untopD 0 := by
        change (if τ w ≤ (t : WithTop ℝ≥0) then t - (τ w).untopD 0 else 0) = _
        rw [ite_eq_left hwle]
      refine ⟨hw, ?_⟩
      change (w.shift ((τ w).untopD 0)).shift (ρ w) ∈ A at hwS
      rwa [hρeq, shift_shift_eq w hτle] at hwS
    · rintro ⟨hw, hwA⟩
      have hwle : τ w ≤ (t : WithTop ℝ≥0) := hw
      have hτle : (τ w).untopD 0 ≤ t := WithTop.untopD_le hwle
      have hρeq : ρ w = t - (τ w).untopD 0 := by
        change (if τ w ≤ (t : WithTop ℝ≥0) then t - (τ w).untopD 0 else 0) = _
        rw [ite_eq_left hwle]
      refine ⟨hw, ?_⟩
      change (w.shift ((τ w).untopD 0)).shift (ρ w) ∈ A
      rw [hρeq, shift_shift_eq w hτle]
      simpa using hwA
  have hκS : κ S = ∫⁻ w in F, ((A.indicator (fun _ ↦ 1)) (w.shift t)) ∂P x := by
    change (ν.map shiftMap) S = _
    rw [Measure.map_apply hshiftMap hS, Measure.restrict_apply (hshiftMap hS),
      Set.inter_comm (shiftMap ⁻¹' S) F, hset]
    exact measure_inter_preimage_eq_lintegral_indicator (P x)
      (TimeValues.shift.comp (measurable_const.prodMk measurable_id)) hA
  have hηS : η S = ∫⁻ w in F, P (state w) {u | u.shift (t - (τ w).untopD 0) ∈ A} ∂P x := by
    change (ν.bind K) S = _
    rw [Measure.bind_apply hS (Kernel.aemeasurable K)]
    have hK : ∀ᵐ w ∂ν, K w S = P (state w) {u | u.shift (t - (τ w).untopD 0) ∈ A} := by
      filter_upwards [ae_restrict_mem hF.1] with w hw
      change ((Kernel.deterministic ρ hρ).prod (P.comap state hstate)) w S = _
      rw [Kernel.prod_apply (κ := Kernel.deterministic ρ hρ) (η := P.comap state hstate) (a := w)]
      simp only [Kernel.deterministic_apply, Kernel.comap_apply]
      rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
      congr 1
      ext u
      have hwle : τ w ≤ (t : WithTop ℝ≥0) := hw
      have hρeq : ρ w = t - (τ w).untopD 0 := by
        change (if τ w ≤ (t : WithTop ℝ≥0) then t - (τ w).untopD 0 else 0) = _
        rw [ite_eq_left hwle]
      simp [S, hρeq]
    exact lintegral_congr_ae hK
  rw [← hκS, ← hηS, hκη]
/-- The first meeting time of two continuous paths in the extended line is measurable. -/
theorem meas : Measurable H := by
  let : MetricSpace EReal := TopologicalSpace.metrizableSpaceMetric EReal
  let Z : ℝ≥0 → ContinuousPath EReal × ContinuousPath EReal → EReal × EReal :=
    fun s p ↦ (p.1.1 s, p.2.1 s)
  have hZ (t : ℝ≥0) : Measurable (Z t) := by
    exact ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (ContinuousPath EReal × ContinuousPath EReal)) := Filtration.induced Z hZ
  have hadapted : Adapted 𝓕 Z := fun t ↦ measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  have hZcont : ∀ p, Continuous fun s ↦ Z s p := fun p ↦ p.1.2.prodMk p.2.2
  let D : Set (EReal × EReal) := {q | q.1 = q.2}
  have hD : IsClosed D := isClosed_eq continuous_fst continuous_snd
  have hpos : IsStoppingTime 𝓕.rightCont (hittingPos Z D) :=
    Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1
      (isWeaklyOptional_hittingPos_of_isClosed hadapted hZcont hD)
  have hHstop : IsStoppingTime 𝓕.rightCont (fun p ↦ H p) := by
    intro t
    have h0 : MeasurableSet[𝓕.rightCont t] {p | Z 0 p ∈ D} :=
      𝓕.rightCont.mono (zero_le : (0 : ℝ≥0) ≤ t) _
        (Filtration.le_rightCont (𝓕 := 𝓕) 0 _ (hadapted 0 hD.measurableSet))
    have heq : {p | H p ≤ t} = {p | Z 0 p ∈ D} ∪ {p | hittingPos Z D p ≤ t} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases hp : Z 0 p ∈ D
      · have h : H p ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
          exact sInf_le ⟨0, hp, rfl⟩
        exact ⟨fun _ ↦ Or.inl hp, fun _ ↦ h.trans (WithTop.coe_le_coe.2 zero_le)⟩
      · have h : H p = hittingPos Z D p := by
          have hs : {s : ℝ≥0 | (s, p) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
              q.2.1.1 q.1 = q.2.2.1 q.1}} =
              {s : ℝ≥0 | 0 < s ∧ Z s p ∈ D} := by
            ext s
            refine ⟨fun hs ↦ ⟨pos_iff_ne_zero.2 ?_, hs⟩, fun hs ↦ hs.2⟩
            rintro rfl
            exact hp hs
          unfold H debut hittingPos
          rw [hs]
        rw [h]
        exact ⟨Or.inr, fun h' ↦ h'.resolve_left hp⟩
    change MeasurableSet[𝓕.rightCont t] _
    rw [heq]
    exact h0.union (hpos t)
  exact hHstop.measurable'

/-- Restarting either coordinate at the first meeting time gives the same law after the time `t`. -/
theorem common (hp : IsRegularDiffusion I P) (x y : EReal) (t : ℝ≥0) :
    let μ := ((P x).prod (P y)).restrict {p | H p ≤ (t : WithTop ℝ≥0)}
    μ.map (fun p ↦ p.1.shift t) = μ.map (fun p ↦ p.2.shift t) := by
  let Path := ContinuousPath EReal
  let νx : Measure Path := P x
  let νy : Measure Path := P y
  have : IsMarkovKernel P := hp.toIsDiffusion.isMarkovKernel
  have : IsProbabilityMeasure (P x) := hp.toIsDiffusion.isMarkovKernel.isProbabilityMeasure x
  have : IsProbabilityMeasure (P y) := hp.toIsDiffusion.isMarkovKernel.isProbabilityMeasure y
  let E : Set (Path × Path) := {p | H p ≤ (t : WithTop ℝ≥0)}
  have hE : MeasurableSet E := by
    change MeasurableSet (H ⁻¹' Set.Iic (t : WithTop ℝ≥0))
    exact meas (measurableSet_Iic)
  let μ : Measure (Path × Path) := (νx.prod νy).restrict E
  refine Measure.ext fun A hA ↦ ?_
  let state : Path × Path → EReal := fun p ↦ p.1.1 ((H p).untopD 0)
  have hstate : Measurable state := by
    have hpair : Measurable fun p : Path × Path ↦ (((H p).untopD 0), p.1) :=
      (meas.untopD 0).prodMk measurable_fst
    exact TimeValues.joint.comp hpair
  let Q : Kernel (Path × Path) Path := P.comap state hstate
  let f : Path × Path → Path → ℝ≥0∞ :=
    fun p u ↦ (A.indicator (fun _ ↦ 1)) (u.shift (t - (H p).untopD 0))
  have hf : Measurable (Function.uncurry f) := by
    have hres : Measurable fun q : (Path × Path) × Path ↦ t - (H q.1).untopD 0 :=
      measurable_const.sub ((meas.untopD 0).comp measurable_fst)
    have hshift : Measurable fun q : (Path × Path) × Path ↦
        q.2.shift (t - (H q.1).untopD 0) :=
      TimeValues.shift.comp (hres.prodMk measurable_snd)
    exact (Measurable.indicator measurable_const hA).comp hshift
  let Φ : Path × Path → ℝ≥0∞ := fun p ↦ ∫⁻ u, f p u ∂Q p
  have hΦ : Measurable Φ := hf.lintegral_kernel_prod_right (κ := Q)
  let F1 : Path × Path → ℝ≥0∞ := fun p ↦ if H p ≤ (t : WithTop ℝ≥0) then Φ p else 0
  have hF1 : Measurable F1 := by
    simpa [F1] using Measurable.ite hE hΦ measurable_const
  have hshift1 : Measurable fun p : Path × Path ↦ p.1.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_fst)
  have hshift2 : Measurable fun p : Path × Path ↦ p.2.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_snd)
  have hshiftT : Measurable fun w : Path ↦ w.shift t :=
    TimeValues.shift.comp (measurable_const.prodMk measurable_id)
  have hFv (v : Path) : MeasurableSet {w : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} := by
    change MeasurableSet ((fun w : Path ↦ H (w, v)) ⁻¹' Set.Iic (t : WithTop ℝ≥0))
    exact (meas (measurableSet_Iic)).preimage (measurable_id.prodMk measurable_const)
  have hFw (w : Path) : MeasurableSet {v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} := by
    change MeasurableSet ((fun v : Path ↦ H (w, v)) ⁻¹' Set.Iic (t : WithTop ℝ≥0))
    exact (meas (measurableSet_Iic)).preimage (measurable_const.prodMk measurable_id)
  have hmeasure (r : ℝ≥0) (z : EReal) :
      P z {u : Path | u.shift r ∈ A} = ∫⁻ u, (A.indicator (fun _ ↦ 1)) (u.shift r) ∂P z := by
    have hmeas : MeasurableSet ((fun u : Path ↦ u.shift r) ⁻¹' A) :=
      (TimeValues.shift.comp (measurable_const.prodMk measurable_id)) hA
    change P z ((fun u : Path ↦ u.shift r) ⁻¹' A) =
      ∫⁻ u, ((fun u : Path ↦ u.shift r) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂P z
    rw [lintegral_indicator hmeas, setLIntegral_one]
  have hL : μ.map (fun p ↦ p.1.shift t) A = ∫⁻ v, ∫⁻ w, F1 (w, v) ∂νx ∂νy := by
    rw [Measure.map_apply hshift1 hA]
    change ((νx.prod νy).restrict E) ((fun p : Path × Path ↦ p.1.shift t) ⁻¹' A) = _
    rw [Measure.restrict_apply (hshift1 hA)]
    rw [Set.inter_comm ((fun p : Path × Path ↦ p.1.shift t) ⁻¹' A) E]
    rw [Measure.prod_apply_symm (hE.inter (hshift1 hA))]
    refine lintegral_congr fun v ↦ ?_
    change νx ({w : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} ∩
        (fun w : Path ↦ w.shift t) ⁻¹' A) = _
    rw [measure_inter_preimage_eq_lintegral_indicator (μ := νx)
      (f := fun w : Path ↦ w.shift t) hshiftT hA]
    rw [fixed_path_restart hp.toIsDiffusion x v t hA]
    rw [← lintegral_indicator (hFv v)]
    refine lintegral_congr fun w ↦ ?_
    simp only [F1, Φ, f, Q, Set.indicator]
    rw [hmeasure (t - (H (w, v)).untopD 0) (w.1 ((H (w, v)).untopD 0))]
    rfl
  have hR : μ.map (fun p ↦ p.2.shift t) A = ∫⁻ w, ∫⁻ v, F1 (w, v) ∂νy ∂νx := by
    rw [Measure.map_apply hshift2 hA]
    change ((νx.prod νy).restrict E) ((fun p : Path × Path ↦ p.2.shift t) ⁻¹' A) = _
    rw [Measure.restrict_apply (hshift2 hA)]
    rw [Set.inter_comm ((fun p : Path × Path ↦ p.2.shift t) ⁻¹' A) E]
    rw [Measure.prod_apply (hE.inter (hshift2 hA))]
    refine lintegral_congr fun w ↦ ?_
    change νy ({v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} ∩
        (fun v : Path ↦ v.shift t) ⁻¹' A) = _
    rw [show {v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} =
        {v : Path | H (v, w) ≤ (t : WithTop ℝ≥0)} from by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [H_swap w v]]
    rw [measure_inter_preimage_eq_lintegral_indicator (μ := νy)
      (f := fun v : Path ↦ v.shift t) hshiftT hA]
    rw [fixed_path_restart (h := hp.toIsDiffusion) (x := y) (v := w) (t := t) hA]
    rw [show {v : Path | H (v, w) ≤ (t : WithTop ℝ≥0)} =
        {v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} from by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [H_swap v w]]
    rw [← lintegral_indicator (hFw w)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : H (w, v) ≤ (t : WithTop ℝ≥0)
    · have hvmem : v ∈ {v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} := hv
      rw [Set.indicator_of_mem hvmem]
      rw [show H (v, w) = H (w, v) from H_swap v w]
      have hfin : H (v, w) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (by simpa [H_swap] using hv)
      have heq : v.1 ((H (w, v)).untopD 0) = w.1 ((H (w, v)).untopD 0) := by
        have h := eq_at_H (p := (v, w)) hfin
        simpa [H_swap] using h
      simp only [F1, Φ, f, Q, Set.indicator, hv]
      rw [heq, hmeasure (t - (H (w, v)).untopD 0) (w.1 ((H (w, v)).untopD 0))]
      rfl
    · have hvmem : v ∉ {v : Path | H (w, v) ≤ (t : WithTop ℝ≥0)} := hv
      rw [Set.indicator_of_notMem hvmem]
      change 0 = (if H (w, v) ≤ (t : WithTop ℝ≥0) then Φ (w, v) else 0)
      rw [ite_eq_right hv]
  rw [hL, hR]
  exact (lintegral_lintegral_swap (μ := νx) (ν := νy) (f := fun w v ↦ F1 (w, v))
    (hF1.aemeasurable)).symm

end MeetingRestart
end Internal.OneDimensionalDiffusions
end Kallenberg
