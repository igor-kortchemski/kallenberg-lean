/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.PatchScale
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleTransfer
public import Kallenberg.Internal.OneDimensionalDiffusions.GapEstimate
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
-- `import all` for the private `measurable_pushPath`, `pushPath`
import all Kallenberg.Internal.OneDimensionalDiffusions.ScaleTransfer
-- `import all` for the private `eval_firstHitTime_of_ne_top`
import all Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.MeetingRestart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Meeting on all recurrent intervals

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x y : ℝ}

private lemma exists_meet_of_left_endpoint {J : Set ℝ} {e : ℝ} (hleft : ∀ z ∈ J, e ≤ z)
    {w v : ContinuousPath EReal}
    (hw : ∀ t, w.1 t ∈ ((↑) '' J : Set EReal))
    (hv : ∀ t, v.1 t ∈ ((↑) '' J : Set EReal))
    (hτw : firstHitTime (e : EReal) w.1 < ⊤)
    (hτv : firstHitTime (e : EReal) v.1 < ⊤) :
    ∃ t, w.1 t = v.1 t := by
  let tw : ℝ≥0 := (firstHitTime (e : EReal) w.1).untopD 0
  let tv : ℝ≥0 := (firstHitTime (e : EReal) v.1).untopD 0
  have hw_tw : w.1 tw = (e : EReal) := eval_firstHitTime_of_ne_top (ne_of_lt hτw)
  have hv_tv : v.1 tv = (e : EReal) := eval_firstHitTime_of_ne_top (ne_of_lt hτv)
  have hw_fin : ∀ t, w.1 t ≠ ⊥ ∧ w.1 t ≠ ⊤ := by
    intro t
    obtain ⟨z, _, hz⟩ := hw t
    rw [← hz]
    exact ⟨EReal.coe_ne_bot z, EReal.coe_ne_top z⟩
  have hv_fin : ∀ t, v.1 t ≠ ⊥ ∧ v.1 t ≠ ⊤ := by
    intro t
    obtain ⟨z, _, hz⟩ := hv t
    rw [← hz]
    exact ⟨EReal.coe_ne_bot z, EReal.coe_ne_top z⟩
  obtain ⟨hcontw, hcoe_w⟩ := TimeValues.finite w.1 w.2 hw_fin
  obtain ⟨hcontv, hcoe_v⟩ := TimeValues.finite v.1 v.2 hv_fin
  let f : ℝ≥0 → ℝ := fun t ↦ (w.1 t).toReal - (v.1 t).toReal
  have hf : Continuous f := hcontw.sub hcontv
  have hw_ge : ∀ t, e ≤ (w.1 t).toReal := by
    intro t
    obtain ⟨z, hz, hzt⟩ := hw t
    rw [← hzt, EReal.toReal_coe]
    exact hleft z hz
  have hv_ge : ∀ t, e ≤ (v.1 t).toReal := by
    intro t
    obtain ⟨z, hz, hzt⟩ := hv t
    rw [← hzt, EReal.toReal_coe]
    exact hleft z hz
  have htw_val : (w.1 tw).toReal = e := by rw [hw_tw, EReal.toReal_coe]
  have htv_val : (v.1 tv).toReal = e := by rw [hv_tv, EReal.toReal_coe]
  have h0 : (0 : ℝ) ∈ Set.uIcc (f tw) (f tv) := by
    simp only [f]
    rw [htw_val, htv_val]
    refine Set.mem_uIcc.2 (Or.inl ⟨?_, ?_⟩) <;> linarith [hv_ge tw, hw_ge tv]
  have hmem : (0 : ℝ) ∈ f '' Set.uIcc tw tv :=
    intermediate_value_uIcc hf.continuousOn h0
  obtain ⟨s, _, hs⟩ := hmem
  refine ⟨s, ?_⟩
  have hreal : (w.1 s).toReal = (v.1 s).toReal := sub_eq_zero.1 hs
  rw [← hcoe_w s, ← hcoe_v s, hreal]

private lemma exists_meet_of_right_endpoint {J : Set ℝ} {e : ℝ} (hright : ∀ z ∈ J, z ≤ e)
    {w v : ContinuousPath EReal}
    (hw : ∀ t, w.1 t ∈ ((↑) '' J : Set EReal))
    (hv : ∀ t, v.1 t ∈ ((↑) '' J : Set EReal))
    (hτw : firstHitTime (e : EReal) w.1 < ⊤)
    (hτv : firstHitTime (e : EReal) v.1 < ⊤) :
    ∃ t, w.1 t = v.1 t := by
  let tw : ℝ≥0 := (firstHitTime (e : EReal) w.1).untopD 0
  let tv : ℝ≥0 := (firstHitTime (e : EReal) v.1).untopD 0
  have hw_tw : w.1 tw = (e : EReal) := eval_firstHitTime_of_ne_top (ne_of_lt hτw)
  have hv_tv : v.1 tv = (e : EReal) := eval_firstHitTime_of_ne_top (ne_of_lt hτv)
  have hw_fin : ∀ t, w.1 t ≠ ⊥ ∧ w.1 t ≠ ⊤ := by
    intro t
    obtain ⟨z, _, hz⟩ := hw t
    rw [← hz]
    exact ⟨EReal.coe_ne_bot z, EReal.coe_ne_top z⟩
  have hv_fin : ∀ t, v.1 t ≠ ⊥ ∧ v.1 t ≠ ⊤ := by
    intro t
    obtain ⟨z, _, hz⟩ := hv t
    rw [← hz]
    exact ⟨EReal.coe_ne_bot z, EReal.coe_ne_top z⟩
  obtain ⟨hcontw, hcoe_w⟩ := TimeValues.finite w.1 w.2 hw_fin
  obtain ⟨hcontv, hcoe_v⟩ := TimeValues.finite v.1 v.2 hv_fin
  let f : ℝ≥0 → ℝ := fun t ↦ (w.1 t).toReal - (v.1 t).toReal
  have hf : Continuous f := hcontw.sub hcontv
  have hw_le : ∀ t, (w.1 t).toReal ≤ e := by
    intro t
    obtain ⟨z, hz, hzt⟩ := hw t
    rw [← hzt, EReal.toReal_coe]
    exact hright z hz
  have hv_le : ∀ t, (v.1 t).toReal ≤ e := by
    intro t
    obtain ⟨z, hz, hzt⟩ := hv t
    rw [← hzt, EReal.toReal_coe]
    exact hright z hz
  have htw_val : (w.1 tw).toReal = e := by rw [hw_tw, EReal.toReal_coe]
  have htv_val : (v.1 tv).toReal = e := by rw [hv_tv, EReal.toReal_coe]
  have h0 : (0 : ℝ) ∈ Set.uIcc (f tw) (f tv) := by
    simp only [f]
    rw [htw_val, htv_val]
    refine Set.mem_uIcc.2 (Or.inr ⟨?_, ?_⟩) <;> linarith [hv_le tw, hw_le tv]
  have hmem : (0 : ℝ) ∈ f '' Set.uIcc tw tv :=
    intermediate_value_uIcc hf.continuousOn h0
  obtain ⟨s, _, hs⟩ := hmem
  refine ⟨s, ?_⟩
  have hreal : (w.1 s).toReal = (v.1 s).toReal := sub_eq_zero.1 hs
  rw [← hcoe_w s, ← hcoe_v s, hreal]

private lemma ae_meet_of_left_endpoint {J : Set ℝ} {Q : Kernel EReal (ContinuousPath EReal)} {e x y : ℝ}
    (hQ : IsRegularDiffusion J Q) (hrec : IsRecurrentDiffusion J Q)
    (he : e ∈ J) (hleft : ∀ z ∈ J, e ≤ z) (hx : x ∈ J) (hy : y ∈ J) :
    ∀ᵐ p ∂(Q (x : EReal)).prod (Q (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  have hconfx := NaturalReturn.confined hQ hrec hx
  have hconfy := NaturalReturn.confined hQ hrec hy
  have hhitx := hrec x hx e he
  have hhity := hrec y hy e he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconfx,
    Measure.quasiMeasurePreserving_snd.ae hconfy,
    Measure.quasiMeasurePreserving_fst.ae hhitx,
    Measure.quasiMeasurePreserving_snd.ae hhity] with p hp1 hp2 hp3 hp4
  exact exists_meet_of_left_endpoint hleft hp1 hp2 hp3 hp4

private lemma ae_meet_of_right_endpoint {J : Set ℝ} {Q : Kernel EReal (ContinuousPath EReal)} {e x y : ℝ}
    (hQ : IsRegularDiffusion J Q) (hrec : IsRecurrentDiffusion J Q)
    (he : e ∈ J) (hright : ∀ z ∈ J, z ≤ e) (hx : x ∈ J) (hy : y ∈ J) :
    ∀ᵐ p ∂(Q (x : EReal)).prod (Q (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  have hconfx := NaturalReturn.confined hQ hrec hx
  have hconfy := NaturalReturn.confined hQ hrec hy
  have hhitx := hrec x hx e he
  have hhity := hrec y hy e he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconfx,
    Measure.quasiMeasurePreserving_snd.ae hconfy,
    Measure.quasiMeasurePreserving_fst.ae hhitx,
    Measure.quasiMeasurePreserving_snd.ae hhity] with p hp1 hp2 hp3 hp4
  exact exists_meet_of_right_endpoint hright hp1 hp2 hp3 hp4

private lemma ae_meet_of_natural_scale {J : Set ℝ} {Q : Kernel EReal (ContinuousPath EReal)} {x y : ℝ}
    (hQ : IsRegularDiffusion J Q) (hs : IsOnNaturalScale J Q) (hrec : IsRecurrentDiffusion J Q)
    (hx : x ∈ J) (hy : y ∈ J) :
    ∀ᵐ p ∂(Q (x : EReal)).prod (Q (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  rcases NaturalReturn.shapes hQ hs hrec with rfl | ⟨l, rfl⟩ | ⟨r, rfl⟩ | ⟨l, r, hlr, rfl⟩
  · exact GapEstimate.meet hQ hs hrec x y
  · exact ae_meet_of_left_endpoint hQ hrec (Set.mem_Ici.2 le_rfl) (fun z hz => hz) hx hy
  · exact ae_meet_of_right_endpoint hQ hrec (Set.mem_Iic.2 le_rfl) (fun z hz => hz) hx hy
  · exact ae_meet_of_left_endpoint hQ hrec (Set.mem_Icc.2 ⟨le_rfl, hlr.le⟩) (fun z hz => hz.1) hx hy

private lemma meeting_event_measurable :
    MeasurableSet {p : ContinuousPath EReal × ContinuousPath EReal | ∃ t, p.1.1 t = p.2.1 t} := by
  have hset : {p : ContinuousPath EReal × ContinuousPath EReal | ∃ t, p.1.1 t = p.2.1 t}
      = {p | MeetingRestart.H p < ⊤} := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      have hle : MeetingRestart.H p ≤ (t : WithTop ℝ≥0) :=
        sInf_le (Set.mem_image_of_mem (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) ht)
      exact lt_of_le_of_lt hle (WithTop.coe_lt_top t)
    · intro hp
      by_contra hne
      have hempty : {s : ℝ≥0 | (s, p) ∈ {q : ℝ≥0 × (ContinuousPath EReal × ContinuousPath EReal) |
          q.2.1.1 q.1 = q.2.2.1 q.1}} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hs
        exact hne ⟨s, hs⟩
      change MeetingRestart.H p < ⊤ at hp
      unfold MeetingRestart.H debut at hp
      rw [hempty, Set.image_empty, sInf_empty] at hp
      exact lt_irrefl ⊤ hp
  rw [hset]
  have hlt : MeasurableSet {z : WithTop ℝ≥0 | z < ⊤} := by
    rw [show {z : WithTop ℝ≥0 | z < ⊤} = {⊤}ᶜ by
      ext z
      simp [lt_top_iff_ne_top]]
    exact measurableSet_singleton ⊤ |>.compl
  exact MeetingRestart.meas hlt

/-- Two independent copies of a regular recurrent diffusion in `I`, started at two points of `I`,
meet almost surely. -/
theorem Meeting.meet (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hx : x ∈ I) (hy : y ∈ I) :
    ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  have : IsMarkovKernel P := hp.toIsDiffusion.isMarkovKernel
  obtain ⟨s, hs⟩ := exists_isScaleFunction hp
  obtain ⟨q, r, Q, hq, _, hqs, hleftinv, hQreg, hQmap, hQnat, hQrec⟩ :=
    ScaleTransfer.transport hp hs.continuousOn hs.strictMonoOn
  have hQmeet : ∀ᵐ p ∂(Q (s x : EReal)).prod (Q (s y : EReal)), ∃ t, p.1.1 t = p.2.1 t :=
    ae_meet_of_natural_scale hQreg (hQnat hs) (hQrec hr) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hmapX : (P (x : EReal)).map (pushPath q hq) = Q (s x : EReal) := by
    apply TimeValues.inj
    change Measure.map Subtype.val (Measure.map (pushPath q hq) (P (x : EReal))) =
      Measure.map Subtype.val (Q (s x : EReal))
    rw [Measure.map_map measurable_subtype_coe (measurable_pushPath hq)]
    have hcomp : Subtype.val ∘ pushPath q hq = fun w : ContinuousPath EReal => fun t => q (w.1 t) := rfl
    rw [hcomp]
    exact (hQmap x hx).symm
  have hmapY : (P (y : EReal)).map (pushPath q hq) = Q (s y : EReal) := by
    apply TimeValues.inj
    change Measure.map Subtype.val (Measure.map (pushPath q hq) (P (y : EReal))) =
      Measure.map Subtype.val (Q (s y : EReal))
    rw [Measure.map_map measurable_subtype_coe (measurable_pushPath hq)]
    have hcomp : Subtype.val ∘ pushPath q hq = fun w : ContinuousPath EReal => fun t => q (w.1 t) := rfl
    rw [hcomp]
    exact (hQmap y hy).symm
  have hprod : ((P (x : EReal)).prod (P (y : EReal))).map
      (Prod.map (pushPath q hq) (pushPath q hq)) =
      (Q (s x : EReal)).prod (Q (s y : EReal)) := by
    rw [← Measure.map_prod_map (P (x : EReal)) (P (y : EReal))
      (measurable_pushPath hq) (measurable_pushPath hq), hmapX, hmapY]
  have hF : Measurable (Prod.map (pushPath q hq) (pushPath q hq)) :=
    (measurable_pushPath hq).prodMap (measurable_pushPath hq)
  have hpush : ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)),
      ∃ t, (pushPath q hq p.1).1 t = (pushPath q hq p.2).1 t := by
    have hQmeet' : ∀ᵐ p ∂((P (x : EReal)).prod (P (y : EReal))).map
        (Prod.map (pushPath q hq) (pushPath q hq)),
        ∃ t, p.1.1 t = p.2.1 t := by
      rwa [hprod]
    exact (ae_map_iff hF.aemeasurable meeting_event_measurable).1 hQmeet'
  have hconfX : ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)),
      ∀ t, p.1.1 t ∈ ((↑) '' I : Set EReal) :=
    Measure.quasiMeasurePreserving_fst.ae (NaturalReturn.confined hp hr hx)
  have hconfY : ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)),
      ∀ t, p.2.1 t ∈ ((↑) '' I : Set EReal) :=
    Measure.quasiMeasurePreserving_snd.ae (NaturalReturn.confined hp hr hy)
  filter_upwards [hpush, hconfX, hconfY] with p hp_push hp_x hp_y
  obtain ⟨t, ht⟩ := hp_push
  have htq : q (p.1.1 t) = q (p.2.1 t) := ht
  refine ⟨t, ?_⟩
  have ha : p.1.1 t ∈ closure ((↑) '' I : Set EReal) := subset_closure (hp_x t)
  have hb : p.2.1 t ∈ closure ((↑) '' I : Set EReal) := subset_closure (hp_y t)
  rw [← hleftinv ha, ← hleftinv hb]
  exact congrArg r htq

end Kallenberg.Internal.OneDimensionalDiffusions
