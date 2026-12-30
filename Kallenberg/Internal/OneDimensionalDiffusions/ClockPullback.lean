/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.Shift
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Pull back optional times and past events

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

An optional time `τ` of the time-changed path, with an event `D` of its past on which it is finite,
is pulled back to an optional time of the original path. The event `D ∩ {τ < q}` depends only on the
time-changed path up to `q`, hence it can be tested on the coordinates of the raw time change, which
need not be continuous. The pulled-back time is the infimum of the inverse clock over the rational
levels `q` that pass the test. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ClockPullback

/-- Evaluate the path `w` at the inverse of the clock based on `ν`, using `w 0` when the inverse is
infinite. This path can be discontinuous before taking a continuous version. -/
private noncomputable def raw (ν : Measure ℝ) (w : ContinuousPath ℝ) (t : ℝ≥0) : EReal :=
  (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal)

/-- The coordinates of the raw time change, with the inverse of the clock capped by `u`. -/
private noncomputable def capped (ν : Measure ℝ) (u : ℝ≥0) (w : ContinuousPath ℝ) (t : ℝ≥0) : EReal :=
  (w.1 ((min (ClockInverse.inv ν t w) (u : WithTop ℝ≥0)).untopD 0) : EReal)

/-- The capped coordinates are measurable for the past at the cap. -/
private theorem measurable_capped (ν : Measure ℝ) (u t : ℝ≥0) :
    Measurable[Filtration.pathRightCont (S := ℝ) Continuous u] fun w ↦ capped ν u w t := by
  have hs : IsStoppingTime (Filtration.pathRightCont (S := ℝ) Continuous)
      fun w ↦ min (ClockInverse.inv ν t w) (u : WithTop ℝ≥0) := (ClockInverse.stop ν t).min_const u
  refine measurable_coe_real_ereal.comp
    ((Internal.LocalTime.measurable_ambientSpace_continuousPath_eval hs).mono (fun A hA ↦ ?_) le_rfl)
  have h : {w : ContinuousPath ℝ | min (ClockInverse.inv ν t w) (u : WithTop ℝ≥0) ≤ u} = Set.univ := by
    ext w
    simp only [Set.mem_ofPred_eq, min_le_right, Set.mem_univ]
  have h' := hA.2 u
  rwa [h, Set.inter_univ] at h'

/-- An event that depends only on the coordinates up to `q`, tested on the raw time change, belongs
to the past at `u` on the event that the inverse of the clock at `q` is less than `u`. -/
private theorem measurableSet_raw (ν : Measure ℝ) (q u : ℝ≥0) {B : Set (ℝ≥0 → EReal)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ EReal) q] B) :
    MeasurableSet[Filtration.pathRightCont (S := ℝ) Continuous u]
      ({w | raw ν w ∈ B} ∩ {w | ClockInverse.inv ν q w < (u : WithTop ℝ≥0)}) := by
  obtain ⟨C, hC, rfl⟩ := hB
  have h : {w | raw ν w ∈ Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q ⁻¹' C} ∩
        {w | ClockInverse.inv ν q w < (u : WithTop ℝ≥0)} =
      (fun w ↦ Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q (capped ν u w)) ⁻¹' C ∩
        {w | ClockInverse.inv ν q w < (u : WithTop ℝ≥0)} := by
    ext w
    refine and_congr_left fun hw ↦ ?_
    have he : Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q (raw ν w) =
        Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q (capped ν u w) := by
      funext s
      have hs : ClockInverse.inv ν s w ≤ (u : WithTop ℝ≥0) := (ClockInverse.mono ν w s.2).trans (le_of_lt hw)
      change raw ν w s = capped ν u w s
      rw [raw, capped, min_eq_left hs]
    change Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q (raw ν w) ∈ C ↔ _
    rw [he]
    rfl
  rw [h]
  refine MeasurableSet.inter ?_ ((ClockInverse.stop ν q).measurableSet_lt u)
  have hm : Measurable[Filtration.pathRightCont (S := ℝ) Continuous u]
      fun w ↦ Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ EReal) q (capped ν u w) :=
    @Measurable.of_eval _ _ _ (Filtration.pathRightCont (S := ℝ) Continuous u) _ _ fun s ↦ measurable_capped ν u s
  exact hm hC

/-- For an event `D` of the past of the optional time `τ`, the event `D ∩ {τ < q}` depends only on
the coordinates up to `q`. -/
private theorem exists_test {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {D : Set (ContinuousPath EReal)}
    (hd : MeasurableSet[ht.ambientSpace] D) (q : ℝ≥0) :
    ∃ B : Set (ℝ≥0 → EReal), MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ EReal) q] B ∧
      Subtype.val ⁻¹' B = D ∩ {z | τ z < (q : WithTop ℝ≥0)} := by
  have h : D ∩ {z | τ z < (q : WithTop ℝ≥0)} =
      ⋃ r : ℚ≥0, ⋃ _ : (r : ℝ≥0) < q, D ∩ {z | τ z ≤ ((r : ℝ≥0) : WithTop ℝ≥0)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, hlt⟩
      obtain ⟨s, hs, hsq⟩ := WithTop.lt_iff_exists_coe.1 hlt
      obtain ⟨r, hr0, hsr, hrq⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (WithTop.coe_lt_coe.1 (hs ▸ hlt))
      lift r to ℚ≥0 using hr0
      have hr : Real.toNNReal ((r : ℚ) : ℝ) = (r : ℝ≥0) := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
        norm_cast
      rw [hr] at hsr hrq
      exact ⟨r, hrq, hz, hs ▸ WithTop.coe_le_coe.2 hsr.le⟩
    · rintro ⟨r, hrq, hz, hle⟩
      exact ⟨hz, hle.trans_lt (WithTop.coe_lt_coe.2 hrq)⟩
  have hm : MeasurableSet[MeasurableSpace.comap Subtype.val (Filtration.piLE (X := fun _ : ℝ≥0 ↦ EReal) q)]
      (D ∩ {z | τ z < (q : WithTop ℝ≥0)}) := by
    rw [h]
    refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun hr ↦ ?_
    obtain ⟨B, hB, he⟩ := (Internal.Markov.Filtration_measurableSet_pathRightCont_iff _ _ _).1 (hd.2 r) q hr
    exact ⟨B, hB, he.symm⟩
  exact hm

/-- Pull-back of an optional time and of an event of its past by the inverse of the clock. Let `Z`
be almost surely the path read at the inverse `ClockInverse.inv ν` of the clock, which is almost
surely finite. For an optional time `τ` and an event `D` of its past on which it is finite, there
are an optional time `ρ` of the original path and an event `F` of its past, on which it is finite,
such that `F` is almost surely the event `Z ∈ D`, and almost surely on `F` the time `ρ` is the
inverse of the clock at the level `τ ∘ Z`. -/
theorem pull (ν : Measure ℝ) {Z : ContinuousPath ℝ → ContinuousPath EReal} {μ : Measure (ContinuousPath ℝ)}
    (he : ∀ᵐ w ∂μ, ∀ t, (Z w).1 t = (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal))
    (hf : ∀ᵐ w ∂μ, ∀ t, ClockInverse.inv ν t w < ⊤) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {D : Set (ContinuousPath EReal)}
    (hd : MeasurableSet[ht.ambientSpace] D) (hfin : ∀ z ∈ D, τ z ≠ ⊤) :
    ∃ (ρ : ContinuousPath ℝ → WithTop ℝ≥0) (hr : IsStoppingTime (Filtration.pathRightCont Continuous) ρ) (F : Set (ContinuousPath ℝ)),
      MeasurableSet[hr.ambientSpace] F ∧ (∀ w ∈ F, ρ w ≠ ⊤) ∧ (F =ᵐ[μ] Z ⁻¹' D) ∧
        ∀ᵐ w ∂μ, w ∈ F → ρ w = ClockInverse.inv ν ((τ (Z w)).untopD 0) w := by
  choose B hB hBD using fun q : ℚ≥0 ↦ exists_test ht hd (q : ℝ≥0)
  let ρ : ContinuousPath ℝ → WithTop ℝ≥0 := fun w ↦ ⨅ q : ℚ≥0, ⨅ (_ : raw ν w ∈ B q), ClockInverse.inv ν q w
  have hr : IsStoppingTime (Filtration.pathRightCont Continuous) ρ := by
    have : (Filtration.pathRightCont (S := ℝ) Continuous).IsRightContinuous := by
      unfold Filtration.pathRightCont
      infer_instance
    refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun u ↦ ?_
    have h : {w | ρ w < (u : WithTop ℝ≥0)} =
        ⋃ q : ℚ≥0, {w | raw ν w ∈ B q} ∩ {w | ClockInverse.inv ν q w < (u : WithTop ℝ≥0)} := by
      ext w
      simp only [ρ, Set.mem_ofPred_eq, iInf_lt_iff, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rw [h]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_raw ν q u (hB q)
  -- On the good set, the tests are those of the event `D ∩ {τ < q}` at the path `Z w`.
  have htest {w : ContinuousPath ℝ} (hw : ∀ t, (Z w).1 t = (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal)) (q : ℚ≥0) :
      raw ν w ∈ B q ↔ Z w ∈ D ∧ τ (Z w) < ((q : ℝ≥0) : WithTop ℝ≥0) := by
    have h : raw ν w = (Z w).1 := funext fun t ↦ (hw t).symm
    rw [h]
    exact Set.ext_iff.1 (hBD q) (Z w)
  have hin {w : ContinuousPath ℝ} (hw : ∀ t, (Z w).1 t = (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal)) (hD : Z w ∈ D) :
      ρ w = ClockInverse.inv ν ((τ (Z w)).untopD 0) w := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hfin _ hD)
    rw [← hs, WithTop.untopD_coe, ClockInverse.rc]
    refine iInf_congr fun q ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    rw [htest hw, ← hs, WithTop.coe_lt_coe]
    exact and_iff_right hD
  have hout {w : ContinuousPath ℝ} (hw : ∀ t, (Z w).1 t = (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal)) (hD : Z w ∉ D) :
      ρ w = ⊤ :=
    iInf₂_eq_top.2 fun q hq ↦ absurd ((htest hw q).1 hq).1 hD
  refine ⟨ρ, hr, {w | ρ w ≠ ⊤}, ?_, fun _ hw ↦ hw, ?_, ?_⟩
  · exact Internal.Martingale.measurable_ambientSpace hr (measurableSet_singleton ⊤).compl
  · filter_upwards [he, hf] with w hw hfw
    refine propext ⟨fun h ↦ ?_, fun hD ↦ ?_⟩
    · by_contra hD
      exact h (hout hw hD)
    · rw [hin hw hD]
      exact (hfw _).ne
  · filter_upwards [he] with w hw h
    by_cases hD : Z w ∈ D
    · exact hin hw hD
    · exact absurd (hout hw hD) h

end ClockPullback

end Kallenberg.Internal.OneDimensionalDiffusions
