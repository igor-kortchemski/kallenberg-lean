/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Martingale.HittingTimes

/-! # Auxiliary results: Departure from a state

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`.

The first departure from a state is an optional time. By the restart formula at this time, a state
which is not absorbing is left immediately; by the restart formula at the times of a countable dense
set, the path then stays at this state during no interval of time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The first departure of a continuous path from a state `e`, the infimum of the times `t > 0` at
which the path is not at `e`, is optional for the right-continuous filtration of the paths. -/
theorem NoHolding.stop (e : EReal) :
    IsStoppingTime (Filtration.pathRightCont Continuous) (hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ) := by
  let X : ℝ≥0 → ContinuousPath EReal → EReal := fun t w ↦ w.1 t
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply t).comp measurable_subtype_coe
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath EReal)) := Filtration.induced X hm
  have hX : Adapted 𝓕 X := fun t ↦ measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  exact isWeaklyOptional_iff.1 (isWeaklyOptional_hittingPos_of_isOpen hX (fun w t ↦ w.2.continuousAt.continuousWithinAt)
    (measurableSet_singleton e).compl isOpen_compl_singleton)

/-- The first departure from `e` is before `c` iff the path is not at `e` at some positive time
before `c`. -/
private lemma departure_lt_iff {e : EReal} {w : ContinuousPath EReal} {c : WithTop ℝ≥0} :
    hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w < c ↔ ∃ t : ℝ≥0, 0 < t ∧ w.1 t ≠ e ∧ (t : WithTop ℝ≥0) < c := by
  unfold hittingPos
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht.1, ht.2, h⟩
  · rintro ⟨t, h0, h1, h⟩
    exact ⟨t, ⟨t, ⟨h0, h1⟩, rfl⟩, h⟩

/-- A path started at `e` is at `e` at every time up to a finite first departure. -/
private lemma eval_departure {e : EReal} {w : ContinuousPath EReal} (h0 : w.1 0 = e) {r : ℝ≥0}
    (hr : hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w = r) : w.1 r = e := by
  have hlt : ∀ t < r, w.1 t = e := by
    intro t ht
    by_contra hne
    have hpos : 0 < t := pos_iff_ne_zero.2 fun h ↦ hne (h ▸ h0)
    have h := departure_lt_iff.2 ⟨t, hpos, hne, WithTop.coe_lt_coe.2 ht⟩
    exact h.ne hr
  rcases eq_or_ne r 0 with rfl | hr0
  · exact h0
  · have hcl : IsClosed {t : ℝ≥0 | w.1 t = e} := isClosed_singleton.preimage w.2
    have hmem : r ∈ closure (Set.Iio r) := by
      rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hr0⟩]
      exact Set.self_mem_Iic
    exact closure_minimal hlt hcl hmem

/-- After a finite first departure from `e`, a path started at `e` leaves `e` immediately. -/
private lemma departure_shift {e : EReal} {w : ContinuousPath EReal} (h0 : w.1 0 = e) {r : ℝ≥0}
    (hr : hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w = r) :
    hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ (w.shift r) = 0 := by
  by_contra hne
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧
      (c : WithTop ℝ≥0) ≤ hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ (w.shift r) := by
    cases h : hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ (w.shift r) with
    | top => exact ⟨1, one_pos, le_top⟩
    | coe s => exact ⟨s, pos_iff_ne_zero.2 fun hs ↦ hne (by rw [h, hs]; rfl), le_rfl⟩
  have h1 : hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w < ((r + c : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hr]
    exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right r hc0)
  obtain ⟨t, ht0, hte, htc⟩ := departure_lt_iff.1 h1
  have hrt : r < t := by
    refine lt_of_le_of_ne ?_ fun h ↦ hte (h ▸ eval_departure h0 hr)
    by_contra! h
    exact (departure_lt_iff.2 ⟨t, ht0, hte, WithTop.coe_lt_coe.2 h⟩).ne hr
  refine hc.not_gt (departure_lt_iff.2 ⟨t - r, tsub_pos_of_lt hrt, ?_, WithTop.coe_lt_coe.2 ?_⟩)
  · change w.1 (t - r + r) ≠ e
    rwa [tsub_add_cancel_of_le hrt.le]
  · rw [tsub_lt_iff_left hrt.le]
    exact WithTop.coe_lt_coe.1 htc

/-- The event of an immediate departure is measurable. -/
private lemma measurableSet_departure (e : EReal) :
    MeasurableSet {w : ContinuousPath EReal | hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w = 0} :=
  (NoHolding.stop e).measurable' (measurableSet_singleton 0)

/-- A state of a diffusion which is not absorbing is left immediately: almost surely, the first
departure from it is at the time `0`. -/
theorem NoHolding.immediate (h : IsDiffusion I P) {e : EReal} (he : ¬ IsAbsorbingPoint P e) :
    ∀ᵐ w ∂P e, hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w = 0 := by
  have := h.isMarkovKernel
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ := NoHolding.stop e
  let G : Set (ContinuousPath EReal) := {w | τ w = 0}
  have hG : MeasurableSet G := measurableSet_departure e
  have hF : MeasurableSet[hτ.ambientSpace] {w | τ w ≠ ⊤} := measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
  have hF' : MeasurableSet {w | τ w ≠ ⊤} := hF.1
  have hpos : P e {w | τ w ≠ ⊤} ≠ 0 := by
    intro h0
    apply he
    have h1 : ∀ᵐ w ∂P e, τ w = ⊤ := by
      rw [ae_iff]
      exact h0
    filter_upwards [h1, h.ae_eval_zero e] with w hw hw0 t
    by_contra hne
    have ht : 0 < t := pos_iff_ne_zero.2 fun ht ↦ hne (ht ▸ hw0)
    exact (departure_lt_iff.2 ⟨t, ht, hne, WithTop.coe_lt_top t⟩).ne hw
  have key := Restart.restart h e hτ hF (fun w hw ↦ hw) (measurable_const.indicator hG : Measurable (G.indicator fun _ ↦ (1 : ℝ≥0∞)))
  have hl : ∫⁻ w in {w | τ w ≠ ⊤}, G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.shift ((τ w).untopD 0)) ∂P e = P e {w | τ w ≠ ⊤} := by
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun_ae hF' ?_
    filter_upwards [h.ae_eval_zero e] with w hw0 hw
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
    rw [← hr, WithTop.untopD_coe]
    exact Set.indicator_of_mem (show w.shift r ∈ G from departure_shift hw0 hr.symm) _
  have hr : ∫⁻ w in {w | τ w ≠ ⊤}, ∫⁻ v, G.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ∂P (w.1 ((τ w).untopD 0)) ∂P e =
      P e G * P e {w | τ w ≠ ⊤} := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun_ae hF' ?_
    filter_upwards [h.ae_eval_zero e] with w hw0 hw
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
    rw [← hr, WithTop.untopD_coe, eval_departure hw0 hr.symm, lintegral_indicator_const hG, one_mul]
  rw [hl, hr] at key
  have h1 : P e G = 1 := by
    refine (ENNReal.mul_left_inj hpos (measure_ne_top _ _)).1 ?_
    rw [one_mul]
    exact key.symm
  exact (prob_compl_eq_zero_iff hG).2 h1

/-- If the first departure of a continuous path from `e` is at the time `0` after every time of a
dense set at which the path is at `e`, then the path stays at `e` during no interval of time. -/
private lemma interior_eq_empty {e : EReal} {w : ContinuousPath EReal} {D : Set ℝ≥0} (hD : Dense D)
    (h : ∀ q ∈ D, w.1 q = e → hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ (w.shift q) = 0) :
    interior {t : ℝ≥0 | w.1 t = e} = ∅ := by
  by_contra hne
  obtain ⟨q, hq, hqD⟩ := hD.inter_open_nonempty _ isOpen_interior (Set.nonempty_iff_ne_empty.2 hne)
  have hc : Continuous fun s : ℝ≥0 ↦ s + q := continuous_id.add continuous_const
  have hU : (fun s : ℝ≥0 ↦ s + q) ⁻¹' interior {t : ℝ≥0 | w.1 t = e} ∈ 𝓝 (0 : ℝ≥0) := by
    refine (isOpen_interior.preimage hc).mem_nhds ?_
    rw [Set.mem_preimage, zero_add]
    exact hq
  obtain ⟨c, hc0, hcU⟩ := (nhds_bot_basis (α := ℝ≥0)).mem_iff.1 hU
  have h1 : hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ (w.shift q) < (c : WithTop ℝ≥0) := by
    rw [h q hqD (show q ∈ {t : ℝ≥0 | w.1 t = e} from interior_subset hq)]
    exact WithTop.coe_lt_coe.2 hc0
  obtain ⟨t, _, hte, htc⟩ := departure_lt_iff.1 h1
  have htc' : t < c := WithTop.coe_lt_coe.1 htc
  have h2 : t + q ∈ {t : ℝ≥0 | w.1 t = e} := interior_subset (hcU (Set.mem_Iio.2 htc'))
  exact hte h2

/-- A state of a diffusion which is not absorbing is reflecting: almost surely, the path stays there
during no interval of time. -/
theorem NoHolding.reflecting (h : IsDiffusion I P) {e : EReal} (he : ¬ IsAbsorbingPoint P e) : IsReflectingPoint P e := by
  have := h.isMarkovKernel
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let G : Set (ContinuousPath EReal) := {w | hittingPos (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) {e}ᶜ w = 0}
  have hG : MeasurableSet G := measurableSet_departure e
  have hG0 : P e Gᶜ = 0 := NoHolding.immediate h he
  have key : ∀ᵐ w ∂P e, ∀ q ∈ D, w.1 q = e → w.shift q ∈ G := by
    refine (ae_ball_iff hDc).2 fun q _ ↦ ?_
    obtain ⟨hτ, hamb⟩ := ambientSpace_const (Filtration.pathRightCont (S := EReal) Continuous) q
    have hF : MeasurableSet[hτ.ambientSpace] {w : ContinuousPath EReal | w.1 q = e} := by
      rw [hamb]
      exact (Restart.family h).adapted q (measurableSet_singleton e)
    have h1 := Restart.restart h e hτ hF (fun _ _ ↦ WithTop.coe_ne_top)
      (measurable_const.indicator hG.compl : Measurable (Gᶜ.indicator fun _ ↦ (1 : ℝ≥0∞)))
    simp only [WithTop.untopD_coe, lintegral_indicator_const hG.compl, one_mul] at h1
    have h2 : ∫⁻ w in {w : ContinuousPath EReal | w.1 q = e}, P (w.1 q) Gᶜ ∂P e = 0 := by
      rw [setLIntegral_congr_fun hF.1 fun w hw ↦ show P (w.1 q) Gᶜ = 0 by rw [show w.1 q = e from hw, hG0], lintegral_zero]
    have hs : Measurable fun w : ContinuousPath EReal ↦ w.shift q := TimeValues.shift.comp measurable_prodMk_left
    have hi : Measurable fun w : ContinuousPath EReal ↦ Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.shift q) :=
      (measurable_const.indicator hG.compl).comp hs
    rw [h2, lintegral_eq_zero_iff hi, EventuallyEq, ae_restrict_iff' hF.1] at h1
    filter_upwards [h1] with w hw hwq
    by_contra hn
    have h3 := hw hwq
    rw [Set.indicator_of_mem (show w.shift q ∈ Gᶜ from hn)] at h3
    exact one_ne_zero h3
  filter_upwards [key] with w hw
  exact interior_eq_empty hD hw

/-- Check of `IsAbsorbingPoint` and `IsReflectingPoint`: for a regular diffusion, a state is either
absorbing or reflecting, and not both; a reflecting state belongs to `I`. -/
theorem isReflectingPoint_iff_not_isAbsorbingPoint (hP : IsRegularDiffusion I P) (e : EReal) :
    (IsReflectingPoint P e ↔ ¬ IsAbsorbingPoint P e) ∧ (IsReflectingPoint P e → e ∈ ((↑) '' I : Set EReal)) := by
  have := hP.isMarkovKernel
  have h1 : IsReflectingPoint P e → ¬ IsAbsorbingPoint P e := by
    intro hr ha
    obtain ⟨w, hw, hw'⟩ := (hr.and ha).exists
    rw [show {t : ℝ≥0 | w.1 t = e} = Set.univ from Set.eq_univ_of_forall hw', interior_univ] at hw
    exact Set.univ_nonempty.ne_empty hw
  refine ⟨⟨h1, NoHolding.reflecting hP.toIsDiffusion⟩, fun hr ↦ ?_⟩
  by_contra hn
  exact h1 hr (hP.ae_eq_of_notMem e hn)

end Internal.OneDimensionalDiffusions
end Kallenberg
