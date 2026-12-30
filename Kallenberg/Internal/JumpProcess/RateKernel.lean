/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.StrongMarkov
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results ([kallenberg2021], 13.2 and the rate kernel)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Basic`. -/

@[expose] public section

set_option linter.style.longFile 1800

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Paths and shifts -/

section PathShift

variable {S : Type*}

/-- A shift of a path of pure jump type is again of pure jump type. -/
private theorem isPureJumpPath_shiftPath {x : ℝ≥0 → S} (hx : IsPureJumpPath x) (t : ℝ≥0) :
    IsPureJumpPath (shiftPath t x) := by
  constructor
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[>] r) (𝓝[>] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    exact hcont.eventually (hx.eventually_right (r + t))
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[<] r) (𝓝[<] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    obtain ⟨a, ha⟩ := hx.eventually_left (r + t)
    exact ⟨a, hcont.eventually ha⟩

/-- Two successive shifts add their times. -/
private theorem shiftPath_comp_shiftPath (t r : ℝ≥0) (x : ℝ≥0 → S) :
    shiftPath r (shiftPath t x) = shiftPath (r + t) x := by
  funext s
  simp [shiftPath, add_assoc]

/-- If the first jump time is infinite, then so is the first jump time after any shift. -/
private theorem jumpTime_shiftPath_eq_top {x : ℝ≥0 → S} {t : ℝ≥0}
    (ht : jumpTime x 1 = ⊤) : jumpTime (shiftPath t x) 1 = ⊤ := by
  have hconst : ∀ r : ℝ≥0, (shiftPath t x) r = (shiftPath t x) 0 := by
    intro r
    have h1 : x (r + t) = x 0 := eq_of_lt_nextJump (zero_le) (by
      rw [← jumpTime_one, ht]; exact WithTop.coe_lt_top _)
    have h2 : x t = x 0 := eq_of_lt_nextJump (zero_le) (by
      rw [← jumpTime_one, ht]; exact WithTop.coe_lt_top _)
    simp [shiftPath, h1, h2]
  rw [jumpTime_one]
  refine le_antisymm le_top ?_
  refine le_nextJump fun r _ hne => ?_
  exact absurd (hconst r) hne

/-- If the first jump is at `s` and the shift is `t < s`, the shifted first jump is at `s - t`. -/
private theorem jumpTime_shiftPath_one_eq {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {s t : ℝ≥0}
    (h : jumpTime x 1 = (s : WithTop ℝ≥0)) (hts : t < s) :
    jumpTime (shiftPath t x) 1 = ((s - t : ℝ≥0) : WithTop ℝ≥0) := by
  have hshift := isPureJumpPath_shiftPath hx t
  have hst : t ≤ s := hts.le
  have hx0 : x t = x 0 := by
    refine eq_of_lt_nextJump zero_le ?_
    rw [← jumpTime_one, h]; exact WithTop.coe_lt_coe.2 hts
  have hxs : x s ≠ x 0 :=
    ((nextJump_eq_coe_iff hx 0 s).1 (jumpTime_one x ▸ h)).2.1
  rw [jumpTime_one, nextJump_eq_coe_iff hshift 0 (s - t)]
  refine ⟨tsub_pos_of_lt hts, ?_, ?_⟩
  · simp only [shiftPath, zero_add]
    rw [tsub_add_cancel_of_le hst, hx0]
    exact hxs
  · intro r _ hrlt
    have hlt : r + t < s := lt_tsub_iff_right.1 hrlt
    simp only [shiftPath, zero_add]
    exact (eq_of_lt_nextJump zero_le (by
      rw [← jumpTime_one, h]; exact WithTop.coe_lt_coe.2 hlt)).trans hx0.symm

/-- A shift by `t` below the first jump time shifts the post-first-jump path: the path after its
first jump does not depend on the choice of an earlier time. -/
private theorem shiftPath_shift_jumpTime {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < jumpTime x 1) :
    shiftPath ((jumpTime (shiftPath t x) 1).untopD 0) (shiftPath t x) =
      shiftPath ((jumpTime x 1).untopD 0) x := by
  by_cases htop : jumpTime x 1 = ⊤
  · have hshift_top : jumpTime (shiftPath t x) 1 = ⊤ := jumpTime_shiftPath_eq_top htop
    simp only [hshift_top, htop, WithTop.untopD_top]
    have hconst : ∀ r : ℝ≥0, x (r + t) = x r := by
      intro r
      have h1 : x (r + t) = x 0 := eq_of_lt_nextJump zero_le (by
        rw [← jumpTime_one, htop]; exact WithTop.coe_lt_top _)
      have h2 : x r = x 0 := eq_of_lt_nextJump zero_le (by
        rw [← jumpTime_one, htop]; exact WithTop.coe_lt_top _)
      exact h1.trans h2.symm
    funext r
    simp [shiftPath, hconst]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 htop
    have htop' : jumpTime x 1 = (s : WithTop ℝ≥0) := hs.symm
    have hts : t < s := by
      rw [htop'] at ht; exact WithTop.coe_lt_coe.1 ht
    rw [jumpTime_shiftPath_one_eq hx htop' hts, htop', WithTop.untopD_coe, WithTop.untopD_coe,
      shiftPath_comp_shiftPath, tsub_add_cancel_of_le hts.le]

/-- On pure jump paths, the condition that the first jump time exceeds `t` is equivalent to the
absence of a jump among rational times up to `t`. -/
private theorem raw_jumpTime_gt_iff {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {D : Set ℝ≥0}
    (hD : Dense D) (t : ℝ≥0) :
    (∀ u ∈ insert t D, ∀ v ∈ insert t D, u < v → v ≤ t → x u = x v) ↔
      (t : WithTop ℝ≥0) < jumpTime x 1 := by
  have h := jumpTime_succ_le_iff hx hD 0 t
  simp only [jumpTime_zero, zero_add] at h
  constructor
  · intro hall
    by_contra hle
    obtain ⟨u, hu, v, hv, huv, hvt, -, hne⟩ := h.1 (le_of_not_gt hle)
    exact hne (hall u hu v hv huv hvt)
  · intro hgt u hu v hv huv hvt
    by_contra hne
    exact not_lt.2 (h.2 ⟨u, hu, v, hv, huv, hvt, zero_le, hne⟩) hgt

/-- The set of paths with no declared jump among rational times up to `t` is measurable in the
product σ-field. -/
private theorem measurableSet_raw_jumpTime_gt {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {D : Set ℝ≥0} (hDc : D.Countable) (t : ℝ≥0) :
    MeasurableSet {z : ℝ≥0 → S | ∀ u ∈ insert t D, ∀ v ∈ insert t D, u < v → v ≤ t → z u = z v} := by
  have h : {z : ℝ≥0 → S | ∀ u ∈ insert t D, ∀ v ∈ insert t D, u < v → v ≤ t → z u = z v} =
      (⋃ u ∈ insert t D, ⋃ v ∈ insert t D,
        {z : ℝ≥0 → S | u < v ∧ v ≤ t ∧ z u ≠ z v})ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists,
      not_and, not_not]
  rw [h]
  refine MeasurableSet.compl (MeasurableSet.biUnion (hDc.insert t) fun u _ => ?_)
  refine MeasurableSet.biUnion (hDc.insert t) fun v _ => ?_
  by_cases huv : u < v ∧ v ≤ t
  · have hmeas : MeasurableSet {z : ℝ≥0 → S | z u ≠ z v} :=
      (measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).compl
    convert hmeas using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => h.2.2, fun h => ⟨huv.1, huv.2, h⟩⟩
  · have : {z : ℝ≥0 → S | u < v ∧ v ≤ t ∧ z u ≠ z v} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 _ => huv ⟨h1, h2⟩
    rw [this]
    exact MeasurableSet.empty

/-- Shifting a pure jump path by `t` as a pure jump path. -/
private noncomputable def shiftPure {S : Type*} [MeasurableSpace S] (t : ℝ≥0)
    (y : PureJumpPath S) : PureJumpPath S :=
  ⟨shiftPath t y.1, isPureJumpPath_shiftPath y.2 t⟩

/-- Shifting a pure jump path by its first jump time. -/
private noncomputable def shiftTail {S : Type*} [MeasurableSpace S] (y : PureJumpPath S) :
    PureJumpPath S :=
  ⟨shiftPath ((jumpTime y.1 1).untopD 0) y.1, isPureJumpPath_shiftPath y.2 _⟩

/-- Below the first jump time, the post-first-jump path of a shifted path is the same. -/
private theorem shiftTail_shiftPure {S : Type*} [MeasurableSpace S] {y : PureJumpPath S} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < jumpTime y.1 1) :
    shiftTail (shiftPure t y) = shiftTail y := by
  refine Subtype.ext ?_
  simpa [shiftTail, shiftPure] using shiftPath_shift_jumpTime y.2 ht

/-- The map shifting a pure jump path by a fixed time is measurable. -/
private theorem measurable_shiftPure {S : Type*} [MeasurableSpace S] (t : ℝ≥0) :
    Measurable (shiftPure (S := S) t) := by
  change Measurable fun y : PureJumpPath S =>
    (⟨shiftPath t y.1, isPureJumpPath_shiftPath y.2 t⟩ : PureJumpPath S)
  have hf : Measurable fun y : PureJumpPath S => shiftPath t y.1 := by
    refine measurable_pi_iff.2 fun s => ?_
    simpa [shiftPath] using measurable_pureJumpPath_apply (S := S) (s + t)
  exact Measurable.subtype_mk (p := IsPureJumpPath)
    (f := fun y : PureJumpPath S => shiftPath t y.1)
    (h := fun y => isPureJumpPath_shiftPath y.2 t) hf

/-- The map shifting a pure jump path by its first jump time is measurable. -/
private theorem measurable_shiftTail {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable (shiftTail (S := S)) := by
  change Measurable fun y : PureJumpPath S =>
    (⟨shiftPath ((jumpTime y.1 1).untopD 0) y.1,
      isPureJumpPath_shiftPath y.2 ((jumpTime y.1 1).untopD 0)⟩ : PureJumpPath S)
  have hf : Measurable fun y : PureJumpPath S =>
      shiftPath ((jumpTime y.1 1).untopD 0) y.1 := by
    refine measurable_pi_iff.2 fun r => ?_
    have hτ : Measurable fun y : PureJumpPath S => r + (jumpTime y.1 1).untopD 0 :=
      measurable_const.add ((measurable_jumpTime (S := S) 1).untopD 0)
    have h := measurable_comp_time_of_isPureJumpPath
      (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
      (measurable_pureJumpPath_apply (S := S)) (fun y => y.2) hτ
    simpa [shiftPath] using h
  exact Measurable.subtype_mk (p := IsPureJumpPath)
    (f := fun y : PureJumpPath S => shiftPath ((jumpTime y.1 1).untopD 0) y.1)
    (h := fun y => isPureJumpPath_shiftPath y.2 ((jumpTime y.1 1).untopD 0)) hf

/-- For a path of pure jump type and a time below its first jump, the first jump after the shift is
shifted by minus `t`. -/
private theorem lt_jumpTime_shiftPath_iff {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {s t : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < jumpTime x 1) :
    (t : WithTop ℝ≥0) < jumpTime (shiftPath s x) 1 ↔
      ((s + t : ℝ≥0) : WithTop ℝ≥0) < jumpTime x 1 := by
  by_cases htop : jumpTime x 1 = ⊤
  · rw [jumpTime_shiftPath_eq_top htop, htop]
    exact ⟨fun _ => WithTop.coe_lt_top _, fun _ => WithTop.coe_lt_top _⟩
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 htop
    have htop' : jumpTime x 1 = (u : WithTop ℝ≥0) := hu.symm
    have hsu : s < u := by
      rw [htop'] at hs; exact WithTop.coe_lt_coe.1 hs
    rw [jumpTime_shiftPath_one_eq hx htop' hsu, htop']
    rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    rw [lt_tsub_iff_right, add_comm t s]

end PathShift

/-! ### Absorbing states -/

section Absorbing

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- Under `P_x`, the path starts at `x` almost surely. -/
private theorem ae_apply_zero_eq_of_isPureJumpFamily [MeasurableEq S] (hQ : IsPureJumpFamily μ Q)
    (x : S) : ∀ᵐ y ∂Q x, y.1 0 = x := by
  have hcomp : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
    have h1 : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} =
        ((Q x).map fun y => y.1 0) {x}ᶜ := by
      rw [Measure.map_apply (measurable_pureJumpPath_apply (S := S) 0)
        (measurableSet_singleton x).compl]
      rfl
    rw [h1, map_apply_zero_of_isPureJumpFamily hQ x]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcomp] with y hy
  exact not_not.1 hy

/-- [kallenberg2021], before Lemma 13.2: the two forms of the definition of an absorbing state
agree. -/
theorem isAbsorbing_iff_jumpTime [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) (x : S) :
    IsAbsorbing (Q x) x ↔ ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := by
  constructor
  · intro h
    filter_upwards [h] with y hy
    by_contra hne
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    obtain ⟨s, hs, hst, hne', -⟩ := (jumpTime_succ_eq_coe_iff y.2 0 t).1 ht.symm
    have hs0 : s = 0 := WithTop.coe_eq_coe.1 (by simpa using hs.symm)
    exact hne' (by rw [hs0]; exact (hy t).trans (hy 0).symm)
  · intro h
    filter_upwards [h, ae_apply_zero_eq_of_isPureJumpFamily hQ x] with y hy hy0 t
    rw [← hy0]
    exact eq_of_jumpTime_eq_coe (n := 0) (s := 0) (r := t) (by simp) zero_le
      (by rw [zero_add, hy]; exact WithTop.coe_lt_top t)

end Absorbing

/-! ### The Markov property at deterministic times -/

section Markov

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- The natural filtration of the coordinate process on the space of paths of pure jump type. -/
private noncomputable def pathFiltr (S : Type*) [MeasurableSpace S] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
  Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) measurable_pureJumpPath_apply

/-- The coordinate process on the space of paths of pure jump type has the transition kernels `μ`
under `P_x`. -/
private theorem hasTransitionKernels_pureJumpPath (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) (pathFiltr S)
      (fun s t => μ (t - s)) (Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
    (μ := fun s t => μ (t - s))
    (fun t => measurable_pureJumpPath_apply (S := S) t) ?_
  have h := (hQ.isPathLaw x).hasTransitionKernels
  simpa [pathFiltr] using h

/-- A deterministic time is a weakly optional time. -/
private theorem isWeaklyOptional_const {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (t : ℝ≥0) :
    IsWeaklyOptional 𝓕 (fun _ : Ω => (t : WithTop ℝ≥0)) := by
  intro s _
  by_cases hts : t < s
  · have hset : {ω : Ω | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      rw [WithTop.coe_lt_coe]
      simp [hts]
    rw [hset]
    exact @MeasurableSet.univ Ω (𝓕 s)
  · have hset : {ω : Ω | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0)} = ∅ := by
      ext ω
      rw [WithTop.coe_lt_coe]
      simp [hts]
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 s)

/-- An event of `𝓕_t` belongs to `𝓕_{t+}`. -/
private theorem measurableSet_rightSpace_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 t] F) :
    MeasurableSet[(isWeaklyOptional_const 𝓕 t).rightSpace] F := by
  rw [IsWeaklyOptional.rightSpace]
  refine MeasurableSpace.measurableSet_iInf.2 fun h => MeasurableSpace.measurableSet_iInf.2 fun hh => ?_
  refine ⟨𝓕.le t F hF, fun s => ?_⟩
  by_cases hts : t + h ≤ s
  · have hset : {ω : Ω | ((t : WithTop ℝ≥0) + (h : WithTop ℝ≥0)) ≤ (s : WithTop ℝ≥0)} =
        Set.univ := by
      ext ω
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      simp [hts]
    rw [hset, Set.inter_univ]
    exact 𝓕.mono (le_trans (le_add_of_nonneg_right zero_le) hts) F hF
  · have hset : {ω : Ω | ((t : WithTop ℝ≥0) + (h : WithTop ℝ≥0)) ≤ (s : WithTop ℝ≥0)} =
        ∅ := by
      ext ω
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      simp [hts]
    rw [hset, Set.inter_empty]
    exact @MeasurableSet.empty Ω (𝓕 s)

/-- The Markov property at a deterministic time `s`, in integral form, on the canonical path
space. -/
private theorem measure_shiftPath_const_eq (hQ : IsPureJumpFamily μ Q) (x : S) (s : ℝ≥0)
    {A : Set (ℝ≥0 → S)} (hA : MeasurableSet A)
    {F : Set (PureJumpPath S)} (hF : MeasurableSet[pathFiltr S s] F) :
    (Q x) ((fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' A ∩ F) =
      ∫⁻ y in F, ((Q.map Subtype.val) (y.1 s)) A ∂(Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hτ : IsWeaklyOptional (pathFiltr S) (fun _ : PureJumpPath S => (s : WithTop ℝ≥0)) :=
    isWeaklyOptional_const _ s
  have hF' : MeasurableSet[hτ.rightSpace] F := measurableSet_rightSpace_const s hF
  have hX := hasTransitionKernels_pureJumpPath (Q := Q) (μ := μ) hQ x
  have hQlaw : ∀ z : S, IsPathLaw (fun a b => μ (b - a)) (Measure.dirac z)
      ((Q.map Subtype.val) z) := by
    intro z
    rw [Kernel.map_apply Q measurable_subtype_coe z]
    exact hQ.isPathLaw z
  have h := measure_shiftPath_inter_eq_lintegral
    (Ω := PureJumpPath S) (P := Q x) (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
    (𝓕 := pathFiltr S) (hX := hX) (hj := ae_of_all _ fun y => y.2) (hQ := hQlaw)
    (hτ := hτ) (hF := hF') (hFt := fun y _ => WithTop.coe_ne_top) (hA := hA)
  rw [WithTop.untopD_coe] at h
  simpa only [Function.comp_apply] using h

/-- The tail probability of the first jump time. -/
noncomputable def tailProb {S : Type*} [MeasurableSpace S] (P : Measure (PureJumpPath S)) :
    ℝ≥0 → ℝ≥0∞ :=
  fun t => P {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1}

/-- The tail probability of the first jump time is multiplicative: the Markov property at a
deterministic time gives independence of the past and the future. -/
private theorem tailProb_add [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) (x : S)
    (s t : ℝ≥0) :
    tailProb (Q x) (s + t) = tailProb (Q x) s * tailProb (Q x) t := by
  classical
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let P : Measure (PureJumpPath S) := Q x
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) := pathFiltr S
  let X : ℝ≥0 → PureJumpPath S → S := fun r y => y.1 r
  let E : Set (PureJumpPath S) := {y | (s : WithTop ℝ≥0) < jumpTime y.1 1}
  let G : Set (PureJumpPath S) := {y | y.1 0 = x}
  let F : Set (PureJumpPath S) := E ∩ G
  let A : Set (ℝ≥0 → S) :=
    {z | ∀ u ∈ insert t D, ∀ v ∈ insert t D, u < v → v ≤ t → z u = z v}
  have hX : HasTransitionKernels X 𝓕 (fun a b => μ (b - a)) P :=
    hasTransitionKernels_pureJumpPath hQ x
  have hτ1 : IsStoppingTime 𝓕 (fun y : PureJumpPath S => jumpTime y.1 1) :=
    isStoppingTime_jumpTime_of_measurableEq hX.adapted (fun y => y.2) 1
  have hE : MeasurableSet[𝓕 s] E := by
    change MeasurableSet[𝓕 s] {y : PureJumpPath S | (s : WithTop ℝ≥0) < jumpTime y.1 1}
    have hle : MeasurableSet[𝓕 s] {y : PureJumpPath S | jumpTime y.1 1 ≤ (s : WithTop ℝ≥0)} :=
      hτ1 s
    convert hle.compl using 1
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hX0 : Measurable[𝓕 s] (fun y : PureJumpPath S => y.1 0) :=
    (hX.adapted 0).mono (𝓕.mono zero_le) le_rfl
  have hG : MeasurableSet[𝓕 s] G := hX0 (measurableSet_singleton x)
  have hF : MeasurableSet[𝓕 s] F := hE.inter hG
  have hA : MeasurableSet A := measurableSet_raw_jumpTime_gt hDc t
  have hGae : ∀ᵐ y ∂P, y ∈ G := ae_apply_zero_eq_of_isPureJumpFamily hQ x
  have hsx : ∀ y ∈ F, y.1 s = x := by
    rintro y ⟨hyE, hyG⟩
    change y.1 0 = x at hyG
    rw [← hyG]
    refine eq_of_jumpTime_eq_coe (n := 0) (s := 0) (r := s) (by simp) zero_le ?_
    change (s : WithTop ℝ≥0) < jumpTime y.1 1 at hyE
    simpa using hyE
  have hIn : ∫⁻ y in F, ((Q.map Subtype.val) (y.1 s)) A ∂P =
      ((Q.map Subtype.val) x) A * P F := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun (𝓕.le s F hF) fun y hy => ?_
    rw [hsx y hy]
  have hmapA : ((Q.map Subtype.val) x) A = tailProb P t := by
    rw [Kernel.map_apply Q measurable_subtype_coe x, Measure.map_apply measurable_subtype_coe hA]
    congr 1
    ext y
    simp only [Set.mem_preimage]
    exact raw_jumpTime_gt_iff y.2 hD t
  have hFmeas : P F = tailProb P s := by
    have hFG : F = G ∩ E := by
      ext y
      simp only [F, Set.mem_inter_iff]
      exact and_comm
    rw [hFG, Measure.measure_inter_eq_of_ae hGae]
    rfl
  have hmarkov := measure_shiftPath_const_eq hQ x s (A := A) hA (F := F) hF
  have hset : (fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' A ∩ F =
      {y : PureJumpPath S | ((s + t : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1} ∩ G := by
    ext y
    constructor
    · rintro ⟨hyA, hyE, hyG⟩
      have hyE' : (s : WithTop ℝ≥0) < jumpTime y.1 1 := hyE
      have hlt := (raw_jumpTime_gt_iff (isPureJumpPath_shiftPath y.2 s) hD t).1 hyA
      exact ⟨(lt_jumpTime_shiftPath_iff y.2 hyE').1 hlt, hyG⟩
    · rintro ⟨hlt, hyG⟩
      have hyE : (s : WithTop ℝ≥0) < jumpTime y.1 1 :=
        lt_of_le_of_lt (WithTop.coe_le_coe.2 (le_add_of_nonneg_right zero_le)) hlt
      have hlt' := (lt_jumpTime_shiftPath_iff y.2 hyE).2 hlt
      exact ⟨(raw_jumpTime_gt_iff (isPureJumpPath_shiftPath y.2 s) hD t).2 hlt', hyE, hyG⟩
  have hL : P ((fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' A ∩ F) =
      tailProb P (s + t) := by
    rw [hset, Set.inter_comm, Measure.measure_inter_eq_of_ae hGae]
    rfl
  calc
    tailProb P (s + t) = P ((fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' A ∩ F) := hL.symm
    _ = ∫⁻ y in F, ((Q.map Subtype.val) (y.1 s)) A ∂P := hmarkov
    _ = ((Q.map Subtype.val) x) A * P F := hIn
    _ = tailProb P t * tailProb P s := by rw [hmapA, hFmeas]
    _ = tailProb P s * tailProb P t := mul_comm _ _

end Markov

/-! ### The tail probability of the first jump time -/

section TailProb

variable {S : Type*} [MeasurableSpace S]

/-- At time `0`, the first jump time has not occurred. -/
private theorem tailProb_zero (P : Measure (PureJumpPath S)) : tailProb P 0 = P Set.univ := by
  simp only [tailProb]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [jumpTime_one]
  exact lt_nextJump y.2 0

/-- The tail probability of the first jump time is nonincreasing. -/
private theorem tailProb_antitone (P : Measure (PureJumpPath S)) : Antitone (tailProb P) := by
  intro s t hst
  refine measure_mono ?_
  intro y hy
  exact lt_of_le_of_lt (WithTop.coe_le_coe.2 hst) hy

/-- The tail probability is right-continuous: `P(τ_1 > t)` is the limit of `P(τ_1 > t + 1/(n+1))`.
-/
private theorem tendsto_tailProb_add_nat (P : Measure (PureJumpPath S)) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => tailProb P (t + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (tailProb P t)) := by
  let A : ℕ → Set (PureJumpPath S) := fun n =>
    {y | ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1}
  have hunion : (⋃ n, A n) = {y | (t : WithTop ℝ≥0) < jumpTime y.1 1} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨n, hn⟩
      refine lt_of_le_of_lt ?_ hn
      exact WithTop.coe_le_coe.2 (le_add_of_nonneg_right zero_le)
    · intro ht
      by_cases htop : jumpTime y.1 1 = ⊤
      · exact ⟨0, by rw [htop]; exact WithTop.coe_lt_top _⟩
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [← hs] at ht ⊢
        have hts : t < s := WithTop.coe_lt_coe.1 ht
        have hd : 0 < s - t := tsub_pos_of_lt hts
        obtain ⟨n, hn⟩ :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually_lt_const hd |>.exists
        have hmul : t + 1 / ((n : ℝ≥0) + 1) < s := by
          have h1 := add_lt_add_left hn t
          have h2 : t + 1 / ((n : ℝ≥0) + 1) = 1 / ((n : ℝ≥0) + 1) + t := add_comm _ _
          rw [h2, ← tsub_add_cancel_of_le hts.le]
          exact h1
        exact ⟨n, WithTop.coe_lt_coe.2 hmul⟩
  have hmono : Monotone A := by
    intro m n hmn y hy
    have hu : (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 / ((m : ℝ≥0) + 1) := by
      gcongr
    change ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1
    change ((t + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1 at hy
    have hc : ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) ≤
        ((t + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_le_coe]
      simpa [add_comm] using add_le_add_left hu t
    exact lt_of_le_of_lt hc hy
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at h
  simpa [tailProb, A, Function.comp_def] using h

/-- Along multiples, the tail probability is a power. -/
private theorem tailProb_nat_mul (P : Measure (PureJumpPath S))
    (hmul : ∀ s t : ℝ≥0, tailProb P (s + t) = tailProb P s * tailProb P t)
    (h0 : tailProb P 0 = 1) (a : ℝ≥0) :
    ∀ n : ℕ, tailProb P ((n : ℝ≥0) * a) = (tailProb P a) ^ n
  | 0 => by simpa using h0
  | n + 1 => by
      have h := hmul ((n : ℝ≥0) * a) a
      have e : ((n + 1 : ℕ) : ℝ≥0) * a = (n : ℝ≥0) * a + a := by
        rw [Nat.cast_succ, add_mul, one_mul]
      rw [e, h, tailProb_nat_mul P hmul h0 a n, pow_succ]

/-- For a probability measure, the tail probability at time `1` is positive. -/
private theorem tailProb_one_pos (P : Measure (PureJumpPath S)) [IsProbabilityMeasure P]
    (hmul : ∀ s t : ℝ≥0, tailProb P (s + t) = tailProb P s * tailProb P t)
    (h0 : tailProb P 0 = 1) : 0 < tailProb P 1 := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ tailProb P 1) with h | h
  · exfalso
    have hg1 : tailProb P 1 = 0 := h.symm
    have hgn : ∀ n : ℕ, tailProb P (1 / ((n : ℝ≥0) + 1)) = 0 := by
      intro n
      let a : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
      have ha : ((n + 1 : ℕ) : ℝ≥0) * a = 1 := by
        have hcast : ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 := by push_cast; rfl
        dsimp [a]
        rw [hcast]
        exact mul_one_div_cancel (by positivity)
      have hp := tailProb_nat_mul P hmul h0 a (n + 1)
      rw [ha, hg1] at hp
      exact (pow_eq_zero_iff (Nat.succ_ne_zero n)).1 hp.symm
    have hlim : Tendsto (fun n : ℕ => tailProb P (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (tailProb P 0)) := by
      simpa using tendsto_tailProb_add_nat P 0
    rw [h0] at hlim
    have hzero : Tendsto (fun n : ℕ => tailProb P (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
      simp only [hgn]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique hlim hzero
    exact one_ne_zero this
  · exact h

/-- The tail probability is at most `1`. -/
private theorem tailProb_le_one (P : Measure (PureJumpPath S)) [IsProbabilityMeasure P] (t : ℝ≥0) :
    tailProb P t ≤ 1 := by
  calc tailProb P t ≤ P Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := by simp

/-- The rate `-log P(τ_1 > 1)` associated with a tail probability. -/
noncomputable def rateOf (P : Measure (PureJumpPath S)) : ℝ :=
  -Real.log (tailProb P 1).toReal

/-- At rational times `m / N`, the tail probability is `exp(-c m / N)` with `c = rateOf P`. -/
private theorem tailProb_div (P : Measure (PureJumpPath S)) [IsProbabilityMeasure P]
    (hmul : ∀ s t : ℝ≥0, tailProb P (s + t) = tailProb P s * tailProb P t)
    (h0 : tailProb P 0 = 1) (m N : ℕ) (hN : 0 < N) :
    tailProb P ((m : ℝ≥0) / (N : ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-rateOf P * ((m : ℝ) / (N : ℝ)))) := by
  let a : ℝ := (tailProb P 1).toReal
  have ha_ne_top : tailProb P 1 ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (tailProb_le_one P 1) ENNReal.one_lt_top)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact ENNReal.toReal_pos (ne_of_gt (tailProb_one_pos P hmul h0)) ha_ne_top
  let q : ℝ≥0 := (m : ℝ≥0) / (N : ℝ≥0)
  have hNpos : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast hN
  have hNq : (N : ℝ≥0) * q = (m : ℝ≥0) := by
    dsimp [q]
    exact mul_div_cancel₀ (m : ℝ≥0) hNpos.ne'
  have hpow : (tailProb P q) ^ N = (tailProb P 1) ^ m := by
    have h1 := tailProb_nat_mul P hmul h0 q N
    rw [hNq] at h1
    have h2 := tailProb_nat_mul P hmul h0 1 m
    rw [mul_one] at h2
    exact h1.symm.trans h2
  have hq_ne_top : tailProb P q ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (tailProb_le_one P q) ENNReal.one_lt_top)
  have hto : (tailProb P q).toReal ^ N = a ^ m := by
    have h := congrArg ENNReal.toReal hpow
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at h
    simpa [a] using h
  have hq_pos : 0 < (tailProb P q).toReal := by
    by_contra hle
    have hq0 : (tailProb P q).toReal = 0 := le_antisymm (not_lt.1 hle) ENNReal.toReal_nonneg
    rw [hq0, zero_pow hN.ne'] at hto
    have hpos : 0 < a ^ m := pow_pos ha_pos m
    exact absurd hto.symm (ne_of_gt hpos)
  have hlog := congrArg Real.log hto
  rw [Real.log_pow, Real.log_pow] at hlog
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogq : Real.log (tailProb P q).toReal = ((m : ℝ) / (N : ℝ)) * Real.log a := by
    have hNne : (N : ℝ) ≠ 0 := hNreal_pos.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hNne, mul_comm (Real.log _) (N : ℝ)]
    exact hlog
  have hqexp : (tailProb P q).toReal =
      Real.exp (-rateOf P * ((m : ℝ) / (N : ℝ))) := by
    rw [← Real.exp_log hq_pos, hlogq]
    congr 1
    dsimp [rateOf, a]
    ring
  have hq_eq : tailProb P q = ENNReal.ofReal (Real.exp (-rateOf P * ((m : ℝ) / (N : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal hq_ne_top, hqexp]
  simpa [q] using hq_eq

/-- The tail probability is exponential at all times for a probability measure. -/
private theorem tailProb_eq_exp (P : Measure (PureJumpPath S)) [IsProbabilityMeasure P]
    (hmul : ∀ s t : ℝ≥0, tailProb P (s + t) = tailProb P s * tailProb P t)
    (h0 : tailProb P 0 = 1) (t : ℝ≥0) :
    tailProb P t = ENNReal.ofReal (Real.exp (-rateOf P * (t : ℝ))) := by
  classical
  let m : ℕ → ℕ := fun n => ⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1
  let q : ℕ → ℝ≥0 := fun n => (m n : ℝ≥0) / ((2 : ℝ≥0) ^ n)
  have hpowpos : ∀ n : ℕ, (0 : ℕ) < 2 ^ n := fun n => pow_pos (by norm_num) n
  have hcastpow : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n := by
    intro n
    push_cast
    ring
  have hfloor_lt : ∀ n : ℕ, t < q n := by
    intro n
    dsimp [q, m]
    have hden : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    rw [lt_div_iff₀ hden]
    have hcast : (((⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1 : ℕ) : ℝ≥0)) =
        ((⌊((2 : ℝ≥0) ^ n) * t⌋₊ : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    rw [hcast]
    have hlt := Nat.lt_floor_add_one (((2 : ℝ≥0) ^ n) * t)
    simpa [mul_comm t ((2 : ℝ≥0) ^ n)] using hlt
  have hlepow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        calc n + 2 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := by gcongr
          _ = 2 ^ (n + 1) := by ring
  have hq_ub : ∀ n : ℕ, q n ≤ t + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    dsimp [q, m]
    have hden : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    have h1 : (((⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1 : ℕ) : ℝ≥0)) / ((2 : ℝ≥0) ^ n) ≤
        t + 1 / ((2 : ℝ≥0) ^ n) := by
      rw [div_le_iff₀ hden]
      have hcast : (((⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1 : ℕ) : ℝ≥0)) =
          ((⌊((2 : ℝ≥0) ^ n) * t⌋₊ : ℕ) : ℝ≥0) + 1 := by push_cast; ring
      rw [hcast]
      have hfloor : ((⌊((2 : ℝ≥0) ^ n) * t⌋₊ : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * t :=
        Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ _)
      have heq : (t + 1 / ((2 : ℝ≥0) ^ n)) * (2 : ℝ≥0) ^ n =
          (2 : ℝ≥0) ^ n * t + 1 := by
        rw [add_mul, one_div, inv_mul_cancel₀ hden.ne', mul_comm t ((2 : ℝ≥0) ^ n)]
      rw [heq]
      exact add_le_add hfloor le_rfl
    refine h1.trans ?_
    have h2 : (1 : ℝ≥0) / ((2 : ℝ≥0) ^ n) ≤ 1 / ((n : ℝ≥0) + 1) := by
      gcongr
      exact_mod_cast hlepow n
    exact add_le_add le_rfl h2
  have hq_tendsto : Tendsto q atTop (𝓝 t) := by
    have hlow : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hhigh : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0) : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n => (hfloor_lt n).le) hq_ub
  have hq_real : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    NNReal.tendsto_coe.2 hq_tendsto
  have hL : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-rateOf P * (q n : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-rateOf P * (t : ℝ))))) := by
    refine ENNReal.tendsto_ofReal ?_
    exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hq_real)
  have hq_eq : ∀ n : ℕ, tailProb P (q n) =
      ENNReal.ofReal (Real.exp (-rateOf P * (q n : ℝ))) := by
    intro n
    have hdiv := tailProb_div P hmul h0 (m n) (2 ^ n) (hpowpos n)
    rw [hcastpow n] at hdiv
    refine hdiv.trans ?_
    congr 2
    simp only [q]
    norm_num [NNReal.coe_div, NNReal.coe_natCast]
  have hlim1 : Tendsto (fun n : ℕ => tailProb P (q n)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-rateOf P * (t : ℝ))))) := by
    refine hL.congr' ?_
    exact Eventually.of_forall fun n => (hq_eq n).symm
  have hle1 : (fun n : ℕ => tailProb P (t + 1 / ((n : ℝ≥0) + 1))) ≤ fun n => tailProb P (q n) := by
    intro n
    exact tailProb_antitone P (hq_ub n)
  have hle2 : (fun n => tailProb P (q n)) ≤ fun _ => tailProb P t := by
    intro n
    exact tailProb_antitone P (hfloor_lt n).le
  have hlim2 : Tendsto (fun n : ℕ => tailProb P (q n)) atTop (𝓝 (tailProb P t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_tailProb_add_nat P t) tendsto_const_nhds hle1 hle2
  exact tendsto_nhds_unique hlim2 hlim1

end TailProb

/-! ### The rate and the holding rate -/

section Rate

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- The tail probability at `0` is `1` for a pure jump family. -/
private theorem tailProb_zero_of_isPureJumpFamily (hQ : IsPureJumpFamily μ Q) (x : S) :
    tailProb (Q x) 0 = 1 := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  rw [tailProb_zero]
  simp

/-- [kallenberg2021], Lemma 13.2 (i): the tail probability of the first jump time is `exp(-c t)`. -/
theorem tailProb_eq_exp_of_isPureJumpFamily [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) :
    tailProb (Q x) t = ENNReal.ofReal (Real.exp (-rateOf (Q x) * (t : ℝ))) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  exact tailProb_eq_exp (Q x) (tailProb_add hQ x) (tailProb_zero_of_isPureJumpFamily hQ x) t

/-- Two pure jump paths have the same first jump time iff they have the same set of jumps below `t`.
-/
private theorem iInter_jumpTime_gt_eq_top (S : Type*) [MeasurableSpace S] :
    (⋂ n : ℕ, {y : PureJumpPath S | ((n : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1}) =
      {y : PureJumpPath S | jumpTime y.1 1 = ⊤} := by
  ext y
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    have hlt := hall (⌊s⌋₊ + 1)
    rw [← hs] at hlt
    have hle : s ≤ ((⌊s⌋₊ + 1 : ℕ) : ℝ≥0) := by
      push_cast
      exact (Nat.lt_floor_add_one s).le
    exact not_lt_of_ge (WithTop.coe_le_coe.2 hle) hlt
  · intro htop n
    rw [htop]
    exact WithTop.coe_lt_top (n : ℝ≥0)

/-- The rate `-log P(τ_1 > 1)` is nonnegative. -/
theorem rateOf_nonneg [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) (x : S) :
    0 ≤ rateOf (Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hpos : 0 < (tailProb (Q x) 1).toReal :=
    ENNReal.toReal_pos
      (ne_of_gt (tailProb_one_pos (Q x) (tailProb_add hQ x) (tailProb_zero_of_isPureJumpFamily hQ x)))
      (ne_of_lt (lt_of_le_of_lt (tailProb_le_one (Q x) 1) ENNReal.one_lt_top))
  have hle : (tailProb (Q x) 1).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (tailProb_le_one (Q x) 1)
  have hlog := Real.log_nonpos hpos.le hle
  dsimp [rateOf]
  linarith

/-- A state is absorbing iff its rate vanishes. -/
private theorem isAbsorbing_iff_rateOf_eq_zero [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    IsAbsorbing (Q x) x ↔ rateOf (Q x) = 0 := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hTmeas : MeasurableSet {y : PureJumpPath S | jumpTime y.1 1 = ⊤} :=
    (measurable_jumpTime (S := S) 1) (measurableSet_singleton ⊤)
  constructor
  · intro hAbs
    have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := (isAbsorbing_iff_jumpTime hQ x).1 hAbs
    have hzero : (Q x) ({y : PureJumpPath S | jumpTime y.1 1 = ⊤}ᶜ) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hτ] with y hy
      simp [hy]
    have hT : (Q x) {y : PureJumpPath S | jumpTime y.1 1 = ⊤} = 1 := by
      have hsum := measure_add_measure_compl (μ := Q x) hTmeas
      rw [hzero] at hsum
      simpa using hsum
    have hsub : {y : PureJumpPath S | jumpTime y.1 1 = ⊤} ⊆
        {y : PureJumpPath S | ((1 : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1} := by
      intro y hy
      change jumpTime y.1 1 = ⊤ at hy
      change ((1 : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1
      rw [hy]
      exact WithTop.coe_lt_top (1 : ℝ≥0)
    have htail : tailProb (Q x) 1 = 1 := by
      refine le_antisymm (tailProb_le_one (Q x) 1) ?_
      calc (1 : ℝ≥0∞) = (Q x) {y : PureJumpPath S | jumpTime y.1 1 = ⊤} := hT.symm
        _ ≤ (Q x) {y : PureJumpPath S | ((1 : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1} :=
            measure_mono hsub
        _ = tailProb (Q x) 1 := rfl
    dsimp [rateOf]
    rw [htail]
    simp
  · intro hrate
    have hmul := tailProb_add hQ x
    have h0 := tailProb_zero_of_isPureJumpFamily hQ x
    have hpos : 0 < (tailProb (Q x) 1).toReal :=
      ENNReal.toReal_pos
        (ne_of_gt (tailProb_one_pos (Q x) hmul h0))
        (ne_of_lt (lt_of_le_of_lt (tailProb_le_one (Q x) 1) ENNReal.one_lt_top))
    have hlog : Real.log (tailProb (Q x) 1).toReal = 0 := by
      dsimp [rateOf] at hrate
      linarith
    have hx : (tailProb (Q x) 1).toReal = 1 := by
      rcases Real.log_eq_zero.1 hlog with h0' | h1 | hneg
      · linarith
      · exact h1
      · linarith
    have htail1 : tailProb (Q x) 1 = 1 := by
      have hne_top : tailProb (Q x) 1 ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (tailProb_le_one (Q x) 1) ENNReal.one_lt_top)
      rw [← ENNReal.ofReal_toReal hne_top, hx]
      simp
    let A : ℕ → Set (PureJumpPath S) := fun n =>
      {y | ((n : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1}
    have hAmeas : ∀ n, MeasurableSet (A n) := by
      intro n
      exact (measurable_jumpTime (S := S) 1) (measurableSet_Ioi (a := ((n : ℝ≥0) : WithTop ℝ≥0)))
    have hAanti : Antitone A := by
      intro m n hmn y hy
      change ((m : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1
      change ((n : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1 at hy
      exact lt_of_le_of_lt (WithTop.coe_le_coe.2 (by exact_mod_cast hmn)) hy
    have hAn : ∀ n : ℕ, (Q x) (A n) = 1 := by
      intro n
      have h := tailProb_nat_mul (Q x) hmul h0 1 n
      rw [mul_one, htail1, one_pow] at h
      exact h
    have hT : (Q x) (⋂ n, A n) = 1 := by
      have htend := tendsto_measure_iInter_atTop (μ := Q x) (s := A)
        (fun n => (hAmeas n).nullMeasurableSet) hAanti ⟨0, by rw [hAn 0]; exact ENNReal.one_ne_top⟩
      have hlim : Tendsto (fun n : ℕ => (Q x) (A n)) atTop (𝓝 1) := by
        have hconst : (fun n : ℕ => (Q x) (A n)) = fun _ => (1 : ℝ≥0∞) := funext hAn
        rw [hconst]
        exact tendsto_const_nhds
      exact (tendsto_nhds_unique hlim htend).symm
    have hcomp : (Q x) ({y : PureJumpPath S | jumpTime y.1 1 = ⊤}ᶜ) = 0 := by
      have h := measure_compl (μ := Q x) hTmeas (by simp)
      rw [h]
      have hT' : (Q x) {y : PureJumpPath S | jumpTime y.1 1 = ⊤} = 1 := by
        rw [← iInter_jumpTime_gt_eq_top S]
        exact hT
      rw [hT']
      simp
    have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcomp] with y hy
      simpa [Set.mem_compl_iff] using hy
    exact (isAbsorbing_iff_jumpTime hQ x).2 hτ

/-- A positive rate forces the first jump time to be finite almost surely. -/
private theorem ae_jumpTime_ne_top_of_rateOf_pos [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (hc : 0 < rateOf (Q x)) :
    ∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤ := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  let A : ℕ → Set (PureJumpPath S) := fun n =>
    {y | ((n : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1}
  have hAmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    exact (measurable_jumpTime (S := S) 1) (measurableSet_Ioi (a := ((n : ℝ≥0) : WithTop ℝ≥0)))
  have hAanti : Antitone A := by
    intro m n hmn y hy
    change ((m : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1
    change ((n : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1 at hy
    exact lt_of_le_of_lt (WithTop.coe_le_coe.2 (by exact_mod_cast hmn)) hy
  have hlim_real : Tendsto (fun n : ℕ => Real.exp (-rateOf (Q x) * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (-rateOf (Q x)) * (n : ℝ)) atTop atBot := by
      have hpos : Tendsto (fun n : ℕ => rateOf (Q x) * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hc
      have hneg := tendsto_neg_atTop_atBot.comp hpos
      refine hneg.congr' (Eventually.of_forall fun n => ?_)
      simp [Function.comp]
    exact Real.tendsto_exp_atBot.comp h1
  have hlim_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-rateOf (Q x) * (n : ℝ))))
      atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hlim_real
    simpa using this
  have hAn_lim : Tendsto (fun n => (Q x) (A n)) atTop (𝓝 ((Q x) (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (fun n => (hAmeas n).nullMeasurableSet) hAanti
      ⟨0, measure_ne_top (Q x) (A 0)⟩
  have hAn_eq : ∀ n : ℕ, (Q x) (A n) =
      ENNReal.ofReal (Real.exp (-rateOf (Q x) * (n : ℝ))) := by
    intro n
    exact tailProb_eq_exp_of_isPureJumpFamily hQ x n
  have hlim1 : Tendsto (fun n => (Q x) (A n)) atTop (𝓝 0) := by
    refine hlim_enn.congr' ?_
    exact Eventually.of_forall fun n => (hAn_eq n).symm
  have hzero : (Q x) (⋂ n, A n) = 0 := tendsto_nhds_unique hAn_lim hlim1
  rw [iInter_jumpTime_gt_eq_top S] at hzero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
  exact hy

/-- For an absorbing state the holding rate is zero. -/
private theorem holdingRate_eq_zero_of_isAbsorbing [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (habs : IsAbsorbing (Q x) x) :
    holdingRate (Q x) = 0 := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := (isAbsorbing_iff_jumpTime hQ x).1 habs
  have hcongr : (fun y => timeToENNReal (jumpTime y.1 1)) =ᵐ[Q x] fun _ => (∞ : ℝ≥0∞) := by
    filter_upwards [hτ] with y hy
    rw [hy]
    rfl
  have hlin : ∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂(Q x) = ∞ := by
    rw [lintegral_congr_ae hcongr, lintegral_const]
    simp
  rw [holdingRate, hlin, ENNReal.inv_top]

omit [MeasurableSpace S] in
/-- A path of pure jump type with finite first jump time: `s < X_{τ_1}` iff `s' < τ_1`. -/
private theorem lt_untopD_iff {y : PureJumpPath S} {s : ℝ} (hs : 0 < s)
    (hy : jumpTime y.1 1 ≠ ⊤) :
    s < ((((jumpTime y.1 1).untopD 0 : ℝ≥0)) : ℝ) ↔
      ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1 := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 hy
  rw [← hτ, WithTop.untopD_coe, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
  have hsco : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  rw [hsco]

/-- For a non-absorbing state, the holding rate equals the rate `rateOf`. -/
theorem holdingRate_eq_ofReal_rateOf [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (hne : ¬ IsAbsorbing (Q x) x) :
    holdingRate (Q x) = ENNReal.ofReal (rateOf (Q x)) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hc0 : 0 ≤ rateOf (Q x) := rateOf_nonneg hQ x
  have hcne : rateOf (Q x) ≠ 0 := by
    intro h0
    exact hne ((isAbsorbing_iff_rateOf_eq_zero hQ x).2 h0)
  have hc : 0 < rateOf (Q x) := lt_of_le_of_ne hc0 (Ne.symm hcne)
  have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤ := ae_jumpTime_ne_top_of_rateOf_pos hQ x hc
  let f : PureJumpPath S → ℝ := fun y => (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)
  have hfm : Measurable f := by
    dsimp [f]
    exact measurable_subtype_coe.comp ((measurable_jumpTime (S := S) 1).untopD 0)
  have hfun : (fun y => timeToENNReal (jumpTime y.1 1)) =ᵐ[Q x] fun y => ENNReal.ofReal (f y) := by
    filter_upwards [hτ] with y hy
    obtain ⟨τ, hτeq⟩ := WithTop.ne_top_iff_exists.1 hy
    dsimp [f]
    rw [← hτeq]
    dsimp [timeToENNReal, WithTop.untopD]
    exact (ENNReal.ofReal_coe_nnreal (p := τ)).symm
  have hmeas_eq : (fun s : ℝ => (Q x) {y | s < f y}) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun s => tailProb (Q x) s.toNNReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hset : {y : PureJumpPath S | s < f y} =ᵐ[Q x]
        {y : PureJumpPath S | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < jumpTime y.1 1} := by
      filter_upwards [hτ] with y hy
      simpa [f] using propext (lt_untopD_iff (S := S) hs hy)
    exact measure_congr hset
  have h1 : ∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂(Q x) =
      ∫⁻ s in Set.Ioi (0 : ℝ), tailProb (Q x) s.toNNReal ∂volume := by
    rw [lintegral_congr_ae hfun,
      lintegral_eq_lintegral_meas_lt (Q x) (ae_of_all _ fun y => by dsimp [f]; positivity)
        hfm.aemeasurable]
    exact lintegral_congr_ae hmeas_eq
  have h2 : ∫⁻ s in Set.Ioi (0 : ℝ), tailProb (Q x) s.toNNReal ∂volume =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rateOf (Q x) * s)) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [tailProb_eq_exp_of_isPureJumpFamily hQ x s.toNNReal, Real.coe_toNNReal s hs.le]
  have h3 : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rateOf (Q x) * s)) ∂volume =
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), Real.exp (-rateOf (Q x) * s) ∂volume) := by
    symm
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · have hint : Integrable (fun s : ℝ => Real.exp (-rateOf (Q x) * s))
          (volume.restrict (Set.Ioi 0)) := by
        simpa [IntegrableOn] using exp_neg_integrableOn_Ioi (a := 0) hc
      exact hint
    · exact ae_of_all _ fun s => (Real.exp_pos _).le
  have h4 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-rateOf (Q x) * s) ∂volume =
      (rateOf (Q x))⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -rateOf (Q x)) (c := 0) (by linarith)
    rw [h]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hc.ne']
  have hlin : ∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂(Q x) =
      ENNReal.ofReal ((rateOf (Q x))⁻¹) := by
    rw [h1, h2, h3, h4]
  rw [holdingRate, hlin, ENNReal.ofReal_inv_of_pos hc, inv_inv]

end Rate

/-! ### Law of the first jump time -/

section FirstJumpLaw

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- [kallenberg2021], Lemma 13.2 (i): for a non-absorbing state `x`, the first jump time `τ_1` is,
under `P_x`, almost surely finite and exponentially distributed, with rate `c(x) = (E_x τ_1)⁻¹` in
`(0, ∞)`: `P_x(τ_1 > t) = exp(-c(x) t)`. -/
theorem hasLaw_jumpTime_one [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    0 < holdingRate (Q x) ∧ holdingRate (Q x) < ∞ ∧ (∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤) ∧
      HasLaw (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ))
        (expMeasure (holdingRate (Q x)).toReal) (Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  set c : ℝ := rateOf (Q x) with hc_def
  have hc0 : 0 ≤ c := rateOf_nonneg hQ x
  have hcne : c ≠ 0 := by
    intro h0
    exact hx ((isAbsorbing_iff_rateOf_eq_zero hQ x).2 h0)
  have hc : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
  have hhold : holdingRate (Q x) = ENNReal.ofReal c := holdingRate_eq_ofReal_rateOf hQ x hx
  have hcr : (holdingRate (Q x)).toReal = c := by
    rw [hhold, ENNReal.toReal_ofReal hc0]
  have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤ := ae_jumpTime_ne_top_of_rateOf_pos hQ x hc
  refine ⟨?_, ?_, hτ, ?_⟩
  · rw [hhold]
    exact ENNReal.ofReal_pos.2 hc
  · rw [hhold]
    exact ENNReal.ofReal_lt_top
  · let X : PureJumpPath S → ℝ := fun y => (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)
    have hXm : Measurable X := by
      dsimp [X]
      exact measurable_subtype_coe.comp ((measurable_jumpTime (S := S) 1).untopD 0)
    refine ⟨hXm.aemeasurable, ?_⟩
    rw [hcr]
    have hprob : IsProbabilityMeasure ((Q x).map X) := inferInstance
    have hexpprob : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
    refine Measure.ext_of_Iic _ _ fun a => ?_
    by_cases ha : 0 ≤ a
    · set t : ℝ≥0 := a.toNNReal with ht_def
      have hat : (t : ℝ) = a := Real.coe_toNNReal a ha
      have hset : {y : PureJumpPath S | X y ≤ a} =ᵐ[Q x]
          {y : PureJumpPath S | jumpTime y.1 1 ≤ (t : WithTop ℝ≥0)} := by
        filter_upwards [hτ] with y hy
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hy
        have hs' : jumpTime y.1 1 = (s : WithTop ℝ≥0) := hs.symm
        have hXy : X y = (s : ℝ) := by
          dsimp [X]
          rw [hs', WithTop.untopD_coe]
        rw [hXy, hs', WithTop.coe_le_coe]
        exact propext (by rw [← NNReal.coe_le_coe, ← hat])
      have hLHS : ((Q x).map X) (Set.Iic a) = 1 - tailProb (Q x) t := by
        rw [Measure.map_apply hXm measurableSet_Iic]
        change (Q x) {y : PureJumpPath S | X y ≤ a} = 1 - tailProb (Q x) t
        rw [measure_congr hset]
        have hcompl : {y : PureJumpPath S | jumpTime y.1 1 ≤ (t : WithTop ℝ≥0)} =
            {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1}ᶜ := by
          ext y
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
        rw [hcompl]
        have hmeas : MeasurableSet {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1} :=
          (measurable_jumpTime (S := S) 1) (measurableSet_Ioi (a := (t : WithTop ℝ≥0)))
        rw [measure_compl hmeas (measure_ne_top _ _), measure_univ]
        rfl
      have htail : tailProb (Q x) t = ENNReal.ofReal (Real.exp (-c * a)) := by
        rw [tailProb_eq_exp_of_isPureJumpFamily hQ x t, ← hat]
      have hLHS' : ((Q x).map X) (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-c * a)) := by
        rw [hLHS, htail, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
      have hRHS : expMeasure c (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-c * a)) := by
        rw [← ofReal_cdf (expMeasure c) a, cdf_expMeasure_eq hc a, ite_eq_left ha]
        congr 1
        ring_nf
      rw [hLHS', hRHS]
    · have hneg : a < 0 := lt_of_not_ge ha
      have hLHS : ((Q x).map X) (Set.Iic a) = 0 := by
        rw [Measure.map_apply hXm measurableSet_Iic]
        have hset : X ⁻¹' Set.Iic a = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro y
          simp only [Set.mem_preimage, Set.mem_Iic, not_le, X]
          have hnonneg : (0 : ℝ) ≤ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) := by positivity
          linarith
        rw [hset, measure_empty]
      have hRHS : expMeasure c (Set.Iic a) = 0 := by
        rw [← ofReal_cdf (expMeasure c) a, cdf_expMeasure_eq hc a, ite_eq_right ha]
        simp
      rw [hLHS, hRHS]

end FirstJumpLaw

/-! ### The rate kernel -/

section RateKernel

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

omit [MeasurableSpace S] in
/-- The set of paths at which the first jump occurs in a measurable set is the complement of an
absorbing path. -/
private theorem set_jumpTime_fin_apply_univ :
    {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ (Set.univ : Set S)} =
      {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht]
    exact WithTop.coe_ne_top
  · intro hne
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    exact ⟨t, ht.symm⟩

/-- Under `P_x`, the path starts away from `x` only on a null set. -/
private theorem measure_apply_zero_ne_of_isPureJumpFamily [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_apply_zero_eq_of_isPureJumpFamily hQ x] with y hy
  simpa using hy

/-- If the first jump time is finite almost surely, the set of paths with a finite first jump has
measure one. -/
private theorem measure_jumpTime_ne_top_eq_one {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] {P : Measure (PureJumpPath S)} [IsProbabilityMeasure P]
    (h : ∀ᵐ y ∂P, jumpTime y.1 1 ≠ ⊤) :
    P {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = 1 := by
  have hmeas : MeasurableSet {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} :=
    (measurable_jumpTime (S := S) 1) (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hzero : P ({y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤}ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with y hy
    simpa [Set.mem_compl_iff] using hy
  have hsum := measure_add_measure_compl (μ := P) hmeas
  rw [hzero] at hsum
  simpa using hsum

/-- A non-absorbing state has positive rate. -/
private theorem rateOf_pos_of_not_isAbsorbing [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (hna : ¬ IsAbsorbing (Q x) x) :
    0 < rateOf (Q x) := by
  have hc0 := rateOf_nonneg hQ x
  have hne : rateOf (Q x) ≠ 0 := by
    intro h0
    exact hna ((isAbsorbing_iff_rateOf_eq_zero hQ x).2 h0)
  exact lt_of_le_of_ne hc0 (Ne.symm hne)

/-- A state does not charge itself: the first jump changes the state. -/
private theorem rateKernel_self_zero [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) (x : S) :
    (Q x) {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t = x} = 0 := by
  have hsubset : {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t = x} ⊆
      {y : PureJumpPath S | y.1 0 ≠ x} := by
    rintro y ⟨t, ht, hyx⟩ h0
    obtain ⟨s, hs, hst, hne, -⟩ := (jumpTime_succ_eq_coe_iff y.2 0 t).1 ht
    have hs0 : s = 0 := WithTop.coe_eq_coe.1 (by simpa using hs.symm)
    exact hne (by rw [hs0]; exact hyx.trans h0.symm)
  exact measure_mono_null hsubset (measure_apply_zero_ne_of_isPureJumpFamily hQ x)

/-- The kernel `x ↦ c(x) P_x(X_{τ_1} ∈ ·)` associated with a pure jump family. -/
private noncomputable def rateKernelOfFamily [MeasurableEq S] (_hQ : IsPureJumpFamily μ Q) :
    Kernel S S where
  toFun x := holdingRate (Q x) •
    ((Q x).restrict {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤}).map
      (fun y : PureJumpPath S => y.1 ((jumpTime y.1 1).untopD 0))
  measurable' := by
    have htime : Measurable timeToENNReal := by
      refine WithTop.measurable_of_measurable_comp_coe ?_
      change Measurable fun p : ℝ≥0 => (p : ℝ≥0∞)
      exact ENNReal.continuous_coe.measurable
    have hf : Measurable fun y : PureJumpPath S => timeToENNReal (jumpTime y.1 1) :=
      htime.comp (measurable_jumpTime (S := S) 1)
    have h1 : Measurable fun x : S => holdingRate (Q x) := by
      dsimp [holdingRate]
      exact ((Measure.measurable_lintegral hf).comp Q.measurable).inv
    let A : Set (PureJumpPath S) := {y | jumpTime y.1 1 ≠ ⊤}
    have hA : MeasurableSet A :=
      (measurable_jumpTime (S := S) 1) (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
    let g : PureJumpPath S → S := fun y => y.1 ((jumpTime y.1 1).untopD 0)
    have hg : Measurable g := measurable_apply_jumpTime (S := S) 1 0
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hpre : MeasurableSet (g ⁻¹' B) := hg hB
    have h2 : Measurable fun x : S => (((Q x).restrict A).map g) B := by
      have hEq : (fun x : S => (((Q x).restrict A).map g) B) =
          fun x => Q x (A ∩ g ⁻¹' B) := by
        funext x
        rw [Measure.map_apply hg hB, Measure.restrict_apply hpre, Set.inter_comm]
      rw [hEq]
      exact Q.measurable_coe (hA.inter hpre)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact h1.mul h2

/-- The value of the rate kernel of a pure jump family on a measurable set. -/
private theorem rateKernelOfFamily_apply [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    rateKernelOfFamily hQ x B =
      holdingRate (Q x) * Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} := by
  dsimp [rateKernelOfFamily]
  congr 1
  let A : Set (PureJumpPath S) := {y | jumpTime y.1 1 ≠ ⊤}
  let g : PureJumpPath S → S := fun y => y.1 ((jumpTime y.1 1).untopD 0)
  have hg : Measurable g := measurable_apply_jumpTime (S := S) 1 0
  rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB)]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, g]
  constructor
  · rintro ⟨hyB, hyne⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hyne
    refine ⟨t, ht.symm, ?_⟩
    rw [← ht, WithTop.untopD_coe] at hyB
    exact hyB
  · rintro ⟨t, ht, hyB⟩
    constructor
    · have hgy : g y = y.1 t := by
        dsimp [g]
        have harg : WithTop.untopD (0 : ℝ≥0) (jumpTime y.1 1) = t := by
          rw [ht]
          exact WithTop.untopD_coe (0 : ℝ≥0) t
        exact congrArg y.1 harg
      change g y ∈ B
      rw [hgy]
      exact hyB
    · rw [ht]
      exact WithTop.coe_ne_top

/-- [kallenberg2021], after Lemma 13.2: the rate kernel is determined by the semigroup, it is finite
at each state, and it does not charge the state itself. -/
theorem HasRateKernel_properties [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) :
    α.IsPointwiseFinite ∧ (∀ x, α x {x} = 0) ∧ ∀ α', HasRateKernel μ α' → α' = α := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hprob : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hfin_hold : ∀ x, holdingRate (Q x) < ∞ := by
    intro x
    by_cases habs : IsAbsorbing (Q x) x
    · rw [holdingRate_eq_zero_of_isAbsorbing hQ x habs]
      exact ENNReal.zero_lt_top
    · rw [holdingRate_eq_ofReal_rateOf hQ x habs]
      exact ENNReal.ofReal_lt_top
  have hpoint : α.IsPointwiseFinite := by
    intro x
    have h_eq : α x Set.univ = holdingRate (Q x) * (Q x) {y | jumpTime y.1 1 ≠ ⊤} := by
      rw [hαeq x Set.univ MeasurableSet.univ, set_jumpTime_fin_apply_univ]
    have hle : α x Set.univ ≤ holdingRate (Q x) := by
      rw [h_eq]
      calc holdingRate (Q x) * (Q x) {y | jumpTime y.1 1 ≠ ⊤}
          ≤ holdingRate (Q x) * 1 := by
            gcongr
            simpa using measure_mono (Set.subset_univ (s := {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤})) (μ := Q x)
        _ = holdingRate (Q x) := mul_one _
    exact lt_of_le_of_lt hle (hfin_hold x)
  have hself : ∀ x, α x {x} = 0 := by
    intro x
    have hset : {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ ({x} : Set S)} =
        {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t = x} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [hαeq x {x} (measurableSet_singleton x), hset, rateKernel_self_zero hQ x, mul_zero]
  have huniq : ∀ α', HasRateKernel μ α' → α' = α := by
    intro α' hα'
    obtain ⟨Q', hQ', hα'eq⟩ := hα'
    have hQ'Q : Q' = Q := IsPureJumpFamily_unique hQ' hQ
    refine Kernel.ext fun x => Measure.ext fun B hB => ?_
    have h1 := hα'eq x B hB
    have h2 := hαeq x B hB
    rw [h1, h2, hQ'Q]
  exact ⟨hpoint, hself, huniq⟩

/-- [kallenberg2021], after Lemma 13.2: the rate kernel exists, that is, it is a measurable function
of the state. It is determined by the semigroup, it is finite at each state, and it does not charge
the state itself. -/
theorem existsUnique_hasRateKernel [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) :
    ∃! α : Kernel S S, HasRateKernel μ α ∧ α.IsPointwiseFinite ∧ ∀ x, α x {x} = 0 := by
  let α := rateKernelOfFamily hQ
  have hα : HasRateKernel μ α := ⟨Q, hQ, fun x B hB => rateKernelOfFamily_apply hQ x hB⟩
  have hprops := HasRateKernel_properties hα
  refine ⟨α, ⟨hα, hprops.1, hprops.2.1⟩, ?_⟩
  intro β hβ
  exact hprops.2.2 β hβ.1

/-- [kallenberg2021], after Lemma 13.2: `α = c μ`, where `c(x) = α(x, S)` is the rate function and
`μ` is the jump transition kernel, `μ(x, B) = P_x(X_{τ_1} ∈ B)`, with the convention `X_∞ = x` for
an absorbing state `x`. A state is absorbing iff its rate is `0`. -/
theorem HasRateKernel_jumpKernel_spec [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) (x : S) :
    α x Set.univ = holdingRate (Q x) ∧ (α x = α x Set.univ • α.jumpKernel x) ∧
      (IsAbsorbing (Q x) x ↔ α x Set.univ = 0) ∧
      (IsAbsorbing (Q x) x → α.jumpKernel x = Measure.dirac x) ∧
      (¬ IsAbsorbing (Q x) x → ∀ B, MeasurableSet B →
        α.jumpKernel x B = Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}) := by
  obtain ⟨Q', hQ', hαeq⟩ := hα
  have hprob : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hQ'Q : Q' = Q := IsPureJumpFamily_unique hQ' hQ
  have hformula : ∀ B, MeasurableSet B → α x B =
      holdingRate (Q x) * Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} := by
    intro B hB
    have h := hαeq x B hB
    rwa [hQ'Q] at h
  have hord : α x Set.univ = holdingRate (Q x) := by
    rw [hformula Set.univ MeasurableSet.univ, set_jumpTime_fin_apply_univ]
    by_cases habs : IsAbsorbing (Q x) x
    · have hτ : ∀ᵐ y ∂Q x, jumpTime y.1 1 = ⊤ := (isAbsorbing_iff_jumpTime hQ x).1 habs
      have hzero : (Q x) {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hτ] with y hy
        simpa using hy
      rw [hzero, mul_zero, holdingRate_eq_zero_of_isAbsorbing hQ x habs]
    · have hc := rateOf_pos_of_not_isAbsorbing hQ x habs
      have hτ := ae_jumpTime_ne_top_of_rateOf_pos hQ x hc
      rw [measure_jumpTime_ne_top_eq_one hτ, mul_one]
  have hfinit : α x Set.univ ≠ ∞ := by
    rw [hord]
    by_cases habs : IsAbsorbing (Q x) x
    · rw [holdingRate_eq_zero_of_isAbsorbing hQ x habs]
      exact ENNReal.zero_ne_top
    · rw [holdingRate_eq_ofReal_rateOf hQ x habs]
      exact ENNReal.ofReal_ne_top
  have hself_abs : IsAbsorbing (Q x) x ↔ α x Set.univ = 0 := by
    constructor
    · intro habs
      rw [hord, holdingRate_eq_zero_of_isAbsorbing hQ x habs]
    · intro h0
      by_contra hna
      have hc := rateOf_pos_of_not_isAbsorbing hQ x hna
      have hhold := holdingRate_eq_ofReal_rateOf hQ x hna
      rw [hord, hhold] at h0
      exact (ne_of_gt (ENNReal.ofReal_pos.2 hc)) h0
  have hsymm : α x = α x Set.univ • α.jumpKernel x := by
    by_cases h0 : α x Set.univ = 0
    · have hzero : α x = 0 := by
        refine Measure.ext fun B hB => ?_
        have hle : α x B ≤ α x Set.univ := measure_mono (Set.subset_univ _)
        rw [h0] at hle
        exact le_antisymm hle zero_le
      have hjump : α.jumpKernel x = Measure.dirac x := by
        dsimp [Kernel.jumpKernel]
        simp [h0]
      have hscalar : α x Set.univ = 0 := h0
      rw [hjump, hscalar, zero_smul]
      exact hzero
    · have hjump : α.jumpKernel x = (α x Set.univ)⁻¹ • α x := by
        dsimp [Kernel.jumpKernel]
        simp [h0, hfinit]
      rw [hjump]
      refine Measure.ext fun B hB => ?_
      rw [Measure.smul_apply, Measure.smul_apply]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hfinit, one_mul]
  have hdirac : IsAbsorbing (Q x) x → α.jumpKernel x = Measure.dirac x := by
    intro habs
    have h0 : α x Set.univ = 0 := hself_abs.1 habs
    dsimp [Kernel.jumpKernel]
    simp [h0]
  have hjump_spec : ¬ IsAbsorbing (Q x) x → ∀ B, MeasurableSet B →
      α.jumpKernel x B = Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} := by
    intro hna B hB
    have hc := rateOf_pos_of_not_isAbsorbing hQ x hna
    have hhold := holdingRate_eq_ofReal_rateOf hQ x hna
    have h0 : α x Set.univ ≠ 0 := by
      intro h0; exact hna (hself_abs.2 h0)
    have hjump : α.jumpKernel x = (α x Set.univ)⁻¹ • α x := by
      dsimp [Kernel.jumpKernel]
      simp [h0, hfinit]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hformula B hB, hord]
    have hnonzero : holdingRate (Q x) ≠ 0 := by
      rw [hhold]; exact ne_of_gt (ENNReal.ofReal_pos.2 hc)
    have hne_top : holdingRate (Q x) ≠ ∞ := by
      rw [hhold]; exact ENNReal.ofReal_ne_top
    rw [← mul_assoc, ENNReal.inv_mul_cancel hnonzero hne_top, one_mul]
  exact ⟨hord, hsymm, hself_abs, hdirac, hjump_spec⟩

/-- The constant path at `x`. -/
private noncomputable def constPurePath (x : S) : PureJumpPath S :=
  ⟨fun _ : ℝ≥0 => x, ⟨fun _ => .of_forall fun _ => rfl, fun _ => ⟨x, .of_forall fun _ => rfl⟩⟩⟩

/-- The map sending a state to the constant path at that state is measurable. -/
private theorem measurable_constPurePath : Measurable (constPurePath (S := S)) := by
  have hf : Measurable fun (x : S) (t : ℝ≥0) => x := measurable_pi_iff.2 fun _ => measurable_id
  exact Measurable.subtype_mk (p := IsPureJumpPath) (f := fun (x : S) (t : ℝ≥0) => x)
    (h := fun x => ⟨fun _ => .of_forall fun _ => rfl, fun _ => ⟨x, .of_forall fun _ => rfl⟩⟩) hf

/-- Check on constant processes: the identity semigroup has rate kernel `0`. -/
theorem hasRateKernel_id [MeasurableEq S] :
    HasRateKernel (fun _ : ℝ≥0 ↦ (Kernel.id : Kernel S S)) 0 := by
  classical
  let Q₀ : Kernel S (PureJumpPath S) :=
    ⟨fun x => Measure.dirac (constPurePath x), Measure.measurable_dirac.comp measurable_constPurePath⟩
  have hQ₀ : IsPureJumpFamily (fun _ : ℝ≥0 ↦ (Kernel.id : Kernel S S)) Q₀ := by
    refine ⟨?_, fun x => ?_⟩
    · refine ⟨fun _ => inferInstance, rfl, fun s t => ?_⟩
      simp
    · have hQx : (Q₀ x).map Subtype.val = Measure.dirac (fun _ : ℝ≥0 => x) := by
        dsimp [Q₀]
        rw [Measure.map_dirac' measurable_subtype_coe]
        rfl
      have : IsProbabilityMeasure (Q₀ x) := by
        dsimp [Q₀]
        infer_instance
      refine ⟨inferInstance, ?_, ?_⟩
      · rw [hQx]
        change Measure.map (fun (z : ℝ≥0 → S) => z 0) (Measure.dirac (fun _ : ℝ≥0 => x)) = Measure.dirac x
        rw [Measure.map_dirac' (measurable_pi_apply (0 : ℝ≥0))]
      · rw [hQx]
        have hadapted : Adapted (Filtration.piLE (X := fun _ : ℝ≥0 => S))
            fun t (z : ℝ≥0 → S) => z t :=
          (Kallenberg.Internal.Markov.Filtration_induced_le_iff fun t => measurable_pi_apply t).1
            Kallenberg.Internal.Markov.Filtration_induced_eval_eq_piLE.le
        refine ⟨hadapted, fun _ _ => inferInstance, fun s t hst => ?_⟩
        refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
          (P := Measure.dirac (fun _ : ℝ≥0 => x))
          (ξ := fun (z : ℝ≥0 → S) => z s) (η := fun (z : ℝ≥0 → S) => z t)
          (Filtration.piLE.le s) (hadapted s) (measurable_pi_apply t)
          (Kernel.id : Kernel S S)).2 fun A hA => ?_
        have hAmeas : MeasurableSet A := Filtration.piLE.le s A hA
        have hrest : (Measure.dirac (fun _ : ℝ≥0 => x)).restrict A =
            if (fun _ : ℝ≥0 => x) ∈ A then Measure.dirac (fun _ : ℝ≥0 => x) else 0 :=
          MeasureTheory.restrict_dirac' hAmeas
        have hid : (Kernel.id : Kernel S S) ∘ₘ
            (Measure.dirac (fun _ : ℝ≥0 => x)).map (fun z : ℝ≥0 → S => z s) =
            (Measure.dirac (fun _ : ℝ≥0 => x)).map (fun z : ℝ≥0 → S => z s) := by
          simp
        rw [hrest]
        by_cases hmem : (fun _ : ℝ≥0 => x) ∈ A
        · rw [ite_eq_left hmem, hid]
          rw [Measure.map_dirac' (measurable_pi_apply t), Measure.map_dirac' (measurable_pi_apply s)]
        · rw [ite_eq_right hmem]
          simp
  have hconst_jump : ∀ x : S, jumpTime (constPurePath x).1 1 = ⊤ := by
    intro x
    rw [jumpTime_one]
    refine le_antisymm le_top ?_
    refine le_nextJump fun r _ hne => ?_
    exact absurd rfl hne
  refine ⟨Q₀, hQ₀, fun x B _ => ?_⟩
  have hmeas : MeasurableSet {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} :=
    (measurable_jumpTime (S := S) 1) (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hzero : (Q₀ x) {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = 0 := by
    dsimp [Q₀]
    rw [Measure.dirac_apply' _ hmeas]
    simp [hconst_jump x]
  have hη : ∀ᵐ y ∂Q₀ x, jumpTime y.1 1 = ⊤ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
    simpa using hy
  have habs : IsAbsorbing (Q₀ x) x := (isAbsorbing_iff_jumpTime hQ₀ x).2 hη
  rw [holdingRate_eq_zero_of_isAbsorbing hQ₀ x habs]
  simp

end RateKernel

/-! ### Independence of the shift and the first jump time -/

section IndepShift

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- On `{τ_1 > s}`, the post-first-jump path is the post-first-jump path of the shifted path. -/
private theorem measure_shiftTail_inter_jumpTime_gt [MeasurableEq S]
    (hQ : IsPureJumpFamily μ Q) (x : S) (hx : ¬ IsAbsorbing (Q x) x)
    (s : ℝ≥0) {A : Set (PureJumpPath S)} (hA : MeasurableSet A) :
    (Q x) {y | shiftTail y ∈ A ∧ (s : WithTop ℝ≥0) < jumpTime y.1 1} =
      (Q x) {y | shiftTail y ∈ A} * tailProb (Q x) s := by
  have hprob : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hc := rateOf_pos_of_not_isAbsorbing hQ x hx
  have hτne := ae_jumpTime_ne_top_of_rateOf_pos hQ x hc
  let D : Set (PureJumpPath S) := shiftTail ⁻¹' A
  have hD : MeasurableSet D := measurable_shiftTail hA
  obtain ⟨BD, hBD, hBDpre⟩ := MeasurableSpace.measurableSet_comap.1 hD
  let E : Set (PureJumpPath S) := {y | (s : WithTop ℝ≥0) < jumpTime y.1 1}
  let G : Set (PureJumpPath S) := {y | y.1 0 = x}
  let F : Set (PureJumpPath S) := E ∩ G
  have hX : HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) (pathFiltr S)
      (fun a b => μ (b - a)) (Q x) := hasTransitionKernels_pureJumpPath hQ x
  have hτ1 : IsStoppingTime (pathFiltr S) (fun y : PureJumpPath S => jumpTime y.1 1) :=
    isStoppingTime_jumpTime_of_measurableEq hX.adapted (fun y => y.2) 1
  have hE : MeasurableSet[pathFiltr S s] E := by
    change MeasurableSet[pathFiltr S s] {y : PureJumpPath S | (s : WithTop ℝ≥0) < jumpTime y.1 1}
    convert (hτ1 s).compl using 1
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hG : MeasurableSet[pathFiltr S s] G := by
    have hX0 : Measurable[pathFiltr S s] (fun y : PureJumpPath S => y.1 0) :=
      (hX.adapted 0).mono ((pathFiltr S).mono zero_le) le_rfl
    exact hX0 (measurableSet_singleton x)
  have hF : MeasurableSet[pathFiltr S s] F := hE.inter hG
  have hGae : ∀ᵐ y ∂Q x, y ∈ G := ae_apply_zero_eq_of_isPureJumpFamily hQ x
  have hsx : ∀ y ∈ F, y.1 s = x := by
    rintro y ⟨hyE, hyG⟩
    change y.1 0 = x at hyG
    rw [← hyG]
    refine eq_of_jumpTime_eq_coe (n := 0) (s := 0) (r := s) (by simp) zero_le ?_
    change (s : WithTop ℝ≥0) < jumpTime y.1 1 at hyE
    simpa using hyE
  have hmarkov := measure_shiftPath_const_eq hQ x s (A := BD) hBD (F := F) hF
  have hLHS : (Q x) ((fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' BD ∩ F) =
      (Q x) {y | shiftTail y ∈ A ∧ (s : WithTop ℝ≥0) < jumpTime y.1 1} := by
    have hset : (fun y : PureJumpPath S => shiftPath s y.1) ⁻¹' BD ∩ F =
        {y | shiftTail y ∈ A ∧ (s : WithTop ℝ≥0) < jumpTime y.1 1} ∩ G := by
      ext y
      constructor
      · rintro ⟨hyBD, hyE, hyG⟩
        refine ⟨⟨?_, hyE⟩, hyG⟩
        have hyD : shiftPure s y ∈ D := by
          rw [← hBDpre]
          exact hyBD
        have hslt : (s : WithTop ℝ≥0) < jumpTime y.1 1 := hyE
        have hshift : shiftTail (shiftPure s y) ∈ A := by
          change shiftPure s y ∈ shiftTail ⁻¹' A
          exact hyD
        rwa [shiftTail_shiftPure hslt] at hshift
      · rintro ⟨⟨hyA, hyE⟩, hyG⟩
        refine ⟨?_, hyE, hyG⟩
        have hslt : (s : WithTop ℝ≥0) < jumpTime y.1 1 := hyE
        have hshift : shiftTail (shiftPure s y) ∈ A := by
          rw [shiftTail_shiftPure hslt]
          exact hyA
        have hBD' : shiftPath s y.1 ∈ BD := by
          have hDmem : shiftPure s y ∈ D := hshift
          rw [← hBDpre] at hDmem
          exact hDmem
        exact hBD' 
    rw [hset, Set.inter_comm, Measure.measure_inter_eq_of_ae hGae]
  have hRHS : ∫⁻ y in F, ((Q.map Subtype.val) (y.1 s)) BD ∂(Q x) =
      (Q x) {y | shiftTail y ∈ A} * tailProb (Q x) s := by
    have hInt : ∫⁻ y in F, ((Q.map Subtype.val) (y.1 s)) BD ∂(Q x) =
        ((Q.map Subtype.val) x) BD * (Q x) F := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun ((pathFiltr S).le s F hF) fun y hy => ?_
      rw [hsx y hy]
    rw [hInt]
    have hBDx : ((Q.map Subtype.val) x) BD = (Q x) D := by
      rw [Kernel.map_apply Q measurable_subtype_coe x, Measure.map_apply measurable_subtype_coe hBD]
      rw [hBDpre]
    have hFmeas : (Q x) F = tailProb (Q x) s := by
      have hFG : F = G ∩ E := by
        ext y
        simp only [F, Set.mem_inter_iff]
        exact and_comm
      rw [hFG, Measure.measure_inter_eq_of_ae hGae]
      rfl
    rw [hBDx, hFmeas]
    rfl
  rw [← hLHS, hmarkov, hRHS]

/-- [kallenberg2021], Lemma 13.2 (ii): for a non-absorbing state `x`, the shifted path `θ_{τ_1} X`
and the first jump time `τ_1` are independent under `P_x`. The time is almost surely finite, so the
value used where `τ_1 = ⊤` plays no role. -/
theorem indepFun_shiftPath_jumpTime_one [MeasurableEq S] (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1)
      (fun y : PureJumpPath S ↦ jumpTime y.1 1) (Q x) := by
  have hprob : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hc := rateOf_pos_of_not_isAbsorbing hQ x hx
  have hτne := ae_jumpTime_ne_top_of_rateOf_pos hQ x hc
  let f : PureJumpPath S → PureJumpPath S := shiftTail
  let g : PureJumpPath S → ℝ≥0 := fun y => (jumpTime y.1 1).untopD 0
  have hg : Measurable g := (measurable_jumpTime (S := S) 1).untopD 0
  have hfg : IndepFun f g (Q x) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    let D : Set (PureJumpPath S) := f ⁻¹' A
    have hD : MeasurableSet D := measurable_shiftTail hA
    let ν₁ : Measure ℝ≥0 := ((Q x).restrict D).map g
    let ν₂ : Measure ℝ≥0 := (Q x) D • ((Q x).map g)
    have hν₁ : ∀ B, MeasurableSet B → ν₁ B = (Q x) (D ∩ g ⁻¹' B) := by
      intro B hB
      rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB), Set.inter_comm]
    have hν₂ : ∀ B, MeasurableSet B → ν₂ B = (Q x) D * (Q x) (g ⁻¹' B) := by
      intro B hB
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hg hB]
    have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
        MeasurableSpace.generateFrom (Set.range (Set.Ioi : ℝ≥0 → Set ℝ≥0) ∪ {Set.univ}) := by
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi]
      refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs0 =>
        MeasurableSpace.measurableSet_generateFrom (Or.inl hs0)) ?_
      refine MeasurableSpace.generateFrom_le fun s hs0 => ?_
      rcases hs0 with ⟨a, rfl⟩ | rfl
      · exact MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩
      · exact MeasurableSet.univ
    have hpi : IsPiSystem (Set.range (Set.Ioi : ℝ≥0 → Set ℝ≥0) ∪ {Set.univ}) := by
      intro s hs0 t ht0 _
      rcases hs0 with ⟨a, rfl⟩ | rfl
      · rcases ht0 with ⟨b, rfl⟩ | rfl
        · refine Or.inl ⟨max a b, ?_⟩
          ext x
          rw [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioi, Set.mem_Ioi, max_lt_iff]
        · exact Or.inl ⟨a, (Set.inter_univ _).symm⟩
      · rcases ht0 with ⟨b, rfl⟩ | rfl
        · exact Or.inl ⟨b, (Set.univ_inter _).symm⟩
        · exact Or.inr (Set.univ_inter Set.univ)
    have hνeq : ν₁ = ν₂ := by
      refine Measure.ext_of_generateFrom_of_cover hgen (T := {Set.univ}) (by simp) hpi (by simp)
        (fun t _ => measure_ne_top ν₁ t) (fun t ht s hs0 => ?_) (fun t ht => ?_)
      · have ht' : t = Set.univ := by simpa using ht
        rw [ht', Set.inter_univ]
        have hsmeas : MeasurableSet s := by
          rcases hs0 with ⟨a, rfl⟩ | rfl
          · exact measurableSet_Ioi
          · exact MeasurableSet.univ
        rw [hν₁ s hsmeas, hν₂ s hsmeas]
        rcases hs0 with ⟨a, rfl⟩ | rfl
        · have h1 : (Q x) (D ∩ g ⁻¹' Set.Ioi a) =
              (Q x) (D ∩ {y : PureJumpPath S | (a : WithTop ℝ≥0) < jumpTime y.1 1}) := by
            apply measure_congr
            filter_upwards [hτne] with y hy
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hy
            have hgt : g y = t := by
              dsimp [g]
              rw [← ht]
              exact WithTop.untopD_coe (0 : ℝ≥0) t
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
            rw [hgt, ← ht, WithTop.coe_lt_coe]
          have h2 : (Q x) (g ⁻¹' Set.Ioi a) = tailProb (Q x) a := by
            apply measure_congr
            filter_upwards [hτne] with y hy
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hy
            have hgt : g y = t := by
              dsimp [g]
              rw [← ht]
              exact WithTop.untopD_coe (0 : ℝ≥0) t
            simp only [Set.mem_preimage, Set.mem_Ioi]
            rw [hgt, ← ht, WithTop.coe_lt_coe]
          rw [h1, h2]
          have hkey := measure_shiftTail_inter_jumpTime_gt hQ x hx a hA
          have hset1 : D ∩ {y : PureJumpPath S | (a : WithTop ℝ≥0) < jumpTime y.1 1} =
              {y : PureJumpPath S | shiftTail y ∈ A ∧ (a : WithTop ℝ≥0) < jumpTime y.1 1} := by
            ext y
            simp [D, f, Set.mem_inter_iff]
          have hset2 : D = {y : PureJumpPath S | shiftTail y ∈ A} := by
            ext y
            simp [D, f]
          rw [hset1, hset2]
          exact hkey
        · simp
      · have ht' : t = Set.univ := by simpa using ht
        rw [ht', hν₁ Set.univ MeasurableSet.univ, hν₂ Set.univ MeasurableSet.univ]
        simp
    have h := congrArg (fun ν : Measure ℝ≥0 => ν B) hνeq
    rw [hν₁ B hB, hν₂ B hB] at h
    simpa [D, f] using h
  have hcoeg : IndepFun f (fun y : PureJumpPath S => ((g y : ℝ≥0) : WithTop ℝ≥0)) (Q x) := by
    have hcomp := hfg.comp (φ := id) (ψ := fun (r : ℝ≥0) => (r : WithTop ℝ≥0))
      measurable_id WithTop.continuous_coe.measurable
    exact hcomp
  have hae : (fun y : PureJumpPath S => ((g y : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[Q x]
      fun y : PureJumpPath S => jumpTime y.1 1 := by
    filter_upwards [hτne] with y hy
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hy
    have hgt : g y = t := by
      dsimp [g]
      rw [← ht]
      exact WithTop.untopD_coe (0 : ℝ≥0) t
    rw [hgt, ← ht]
  have hres : IndepFun f (fun y : PureJumpPath S => jumpTime y.1 1) (Q x) :=
    hcoeg.congr EventuallyEq.rfl hae
  have hcomp := hres.comp (φ := Subtype.val) (ψ := id) measurable_subtype_coe measurable_id
  exact hcomp

end IndepShift

end Kallenberg.Internal.JumpProcess
