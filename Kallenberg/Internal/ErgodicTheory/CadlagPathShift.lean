/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Markov.StrongMarkov
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: the path space: joint measurability, surjective shifts, the filtration

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConservativeFeller`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The coordinate process on the space of right-continuous paths with left limits is adapted to the
right-continuous filtration. -/
theorem adapted_eval_cadlagPath {S : Type*} [TopologicalSpace S] [MeasurableSpace S] :
    Adapted (Filtration.pathRightCont (S := S) IsCadlag) fun t (ω : CadlagPath S) ↦ ω.1 t := by
  intro t
  refine Measurable.mono ?_ (Filtration.le_rightCont (𝓕 := Filtration.induced
    (fun (t : ℝ≥0) (ω : CadlagPath S) ↦ ω.1 t)
    (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)) t) le_rfl
  exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)

/-- The right-continuous filtration of the space of right-continuous paths with left limits
generates its σ-field. -/
private theorem iSup_pathRightCont_eq {S : Type*} [TopologicalSpace S] [MeasurableSpace S] :
    ⨆ t, (Filtration.pathRightCont (S := S) IsCadlag) t = (inferInstance : MeasurableSpace (CadlagPath S)) := by
  refine le_antisymm (iSup_le fun t ↦ (Filtration.pathRightCont (S := S) IsCadlag).le t) ?_
  change MeasurableSpace.comap Subtype.val (inferInstance : MeasurableSpace (ℝ≥0 → S)) ≤
    ⨆ t, (Filtration.pathRightCont (S := S) IsCadlag) t
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun t ↦ ?_
  simpa only [Function.comp_def] using (adapted_eval_cadlagPath (S := S) t).comap_le.trans (le_iSup _ t)

/-- The path that equals `ω 0` before `t` and `ω (s - t)` from `t` on is right-continuous with left
limits. -/
private lemma isCadlag_shiftPreimage {S : Type*} [TopologicalSpace S] (t : ℝ≥0) (ω : CadlagPath S) :
    IsCadlag (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · change Tendsto (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) (𝓝[>] a)
      (𝓝 (if a < t then ω.1 0 else ω.1 (a - t)))
    by_cases ha : a < t
    · have hIoo : Set.Ioo a t ∈ 𝓝[>] a :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ha))
      have hconst : (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) =ᶠ[𝓝[>] a] fun _ ↦ ω.1 0 :=
        Filter.eventually_of_mem hIoo fun s hs ↦ by simp [hs.2]
      have htarget : (if a < t then ω.1 0 else ω.1 (a - t)) = ω.1 0 := by simp [ha]
      rw [htarget]
      exact Tendsto.congr' hconst.symm tendsto_const_nhds
    · have hge : t ≤ a := le_of_not_gt ha
      have hsub : Tendsto (fun s : ℝ≥0 ↦ s - t) (𝓝[>] a) (𝓝[>] (a - t)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_sub_right t).tendsto a).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun s hs ↦
            tsub_lt_tsub_right_of_le hge (Set.mem_Ioi.mp hs)
      have hcomp : Tendsto (fun s : ℝ≥0 ↦ ω.1 (s - t)) (𝓝[>] a) (𝓝 (ω.1 (a - t))) :=
        (ω.2.isRightContinuous (a - t)).tendsto.comp hsub
      have heq : (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) =ᶠ[𝓝[>] a]
          fun s ↦ ω.1 (s - t) :=
        eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [not_lt.mpr (le_trans hge (le_of_lt (Set.mem_Ioi.mp hs)))]
      have htarget : (if a < t then ω.1 0 else ω.1 (a - t)) = ω.1 (a - t) := by simp [ha]
      rw [htarget]
      exact Tendsto.congr' heq.symm hcomp
  · by_cases ha : a ≤ t
    · refine ⟨ω.1 0, ?_⟩
      have hconst : (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) =ᶠ[𝓝[<] a] fun _ ↦ ω.1 0 :=
        eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [lt_of_lt_of_le (Set.mem_Iio.mp hs) ha]
      exact Tendsto.congr' hconst.symm tendsto_const_nhds
    · have hta : t < a := lt_of_not_ge ha
      obtain ⟨l, hl⟩ := ω.2.tendsto_nhdsLT (a - t)
      refine ⟨l, ?_⟩
      have hsub : Tendsto (fun s : ℝ≥0 ↦ s - t) (𝓝[<] a) (𝓝[<] (a - t)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_sub_right t).tendsto a).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
          have hs' : s < a := Set.mem_Iio.mp hs
          by_cases hst : s ≤ t
          · rw [tsub_eq_zero_of_le hst]
            exact tsub_pos_of_lt hta
          · exact tsub_lt_tsub_right_of_le (le_of_lt (lt_of_not_ge hst)) hs'
      have hcomp : Tendsto (fun s : ℝ≥0 ↦ ω.1 (s - t)) (𝓝[<] a) (𝓝 l) := hl.comp hsub
      have hIoi : Set.Ioi t ∈ 𝓝[<] a :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hta)
      have heq : (fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t)) =ᶠ[𝓝[<] a]
          fun s ↦ ω.1 (s - t) :=
        Filter.eventually_of_mem hIoi fun s hs ↦ by
          simp [not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hs))]
      exact Tendsto.congr' heq.symm hcomp

/-- Shifting the path that equals `ω 0` before `t` and `ω (s - t)` from `t` on by `t` recovers `ω`.
-/
private lemma shift_shiftPreimage {S : Type*} [TopologicalSpace S] (t : ℝ≥0) (ω : CadlagPath S) :
    CadlagPath.shift t ⟨fun s : ℝ≥0 ↦ if s < t then ω.1 0 else ω.1 (s - t), isCadlag_shiftPreimage t ω⟩ = ω := by
  ext s
  have hge : ¬ (s + t < t) := not_lt.mpr (le_add_of_nonneg_left zero_le)
  simp [CadlagPath.shift, shiftPath, hge, add_tsub_cancel_right]

/-- The shift of a path by `u`, followed by the shift by `s`, is the shift by `s + u`. -/
theorem shift_shift_cadlagPath {S : Type*} [TopologicalSpace S] (ω : CadlagPath S) (u s : ℝ≥0) :
    (ω.shift u).shift s = ω.shift (s + u) := by
  ext r
  simp only [CadlagPath.shift, shiftPath, add_assoc]

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

/-- The space of right-continuous paths with left limits has the properties used in Theorem 26.10
and Lemma 26.13: the evaluations and the shifts are measurable in the pair of the time and the path,
the shifts are surjective, and the filtration generates the σ-field. -/
theorem measurable_eval_and_shift_cadlagPath :
    (Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1) ∧ (Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.shift p.1) ∧
      (∀ t, Function.Surjective (CadlagPath.shift t : CadlagPath S → CadlagPath S)) ∧
      ⨆ t, (Filtration.pathRightCont (S := S) IsCadlag) t = (inferInstance : MeasurableSpace (CadlagPath S)) := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hY : ∀ t : ℝ≥0, Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 t :=
    fun t ↦ ((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_snd
  have hrc : ∀ p : ℝ≥0 × CadlagPath S, IsRightContinuous fun t : ℝ≥0 ↦ p.2.1 t :=
    fun p ↦ p.2.2.isRightContinuous
  have heval : Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1 :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (Y := fun (t : ℝ≥0) (p : ℝ≥0 × CadlagPath S) ↦ p.2.1 t) hY hrc measurable_fst
  have hshiftVal : Measurable fun p : ℝ≥0 × CadlagPath S ↦ (p.2.shift p.1).1 :=
    Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous
      (X := fun (t : ℝ≥0) (p : ℝ≥0 × CadlagPath S) ↦ p.2.1 t) hY hrc measurable_fst
  have hshift : Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.shift p.1 :=
    hshiftVal.subtype_mk
  have hsurj : ∀ t, Function.Surjective (CadlagPath.shift t : CadlagPath S → CadlagPath S) := by
    intro t ω
    exact ⟨⟨_, isCadlag_shiftPreimage t ω⟩, shift_shiftPreimage t ω⟩
  exact ⟨heval, hshift, hsurj, iSup_pathRightCont_eq⟩

/-- A right-continuous path with left limits is a measurable function of the time. -/
theorem measurable_cadlagPath_apply (ω : CadlagPath S) : Measurable fun t : ℝ≥0 ↦ ω.1 t :=
  measurable_eval_and_shift_cadlagPath.1.comp (measurable_id.prodMk measurable_const)

/-- The shift by a fixed time is measurable on the space of right-continuous paths with left limits.
-/
theorem measurable_shift_cadlagPath (t : ℝ≥0) : Measurable (CadlagPath.shift t : CadlagPath S → CadlagPath S) :=
  measurable_eval_and_shift_cadlagPath.2.1.comp (measurable_const.prodMk measurable_id)

/-- The shifts of the space of right-continuous paths with left limits form a measurable flow:
`θ_{s+t} = θ_s ∘ θ_t`, and the shift is jointly measurable in the path and the time. -/
theorem isMeasurableFlow_shift_cadlagPath :
    IsMeasurableFlow (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S) where
  add := fun s t ↦ funext fun ω ↦ (shift_shift_cadlagPath ω t s).symm
  measurable_uncurry :=
    (measurable_eval_and_shift_cadlagPath (S := S)).2.1.comp (measurable_snd.prodMk measurable_fst)

end Kallenberg.Internal.ErgodicTheory
