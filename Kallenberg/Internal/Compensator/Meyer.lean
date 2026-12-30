/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.NaturalProcesses
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.ClassD
public import Kallenberg.Internal.Compensator.Rao
public import Kallenberg.Internal.Compensator.ConstantMartingales
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.5)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.DoobMeyer`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0
set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.Compensator

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- For real-valued processes, adaptedness implies strong adaptedness. -/
private lemma stronglyAdapted_of_adapted {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    StronglyAdapted 𝓕 X :=
  fun t ↦ (hX t).stronglyMeasurable

/-- The difference of two strongly predictable processes is strongly predictable. -/
lemma isStronglyPredictable_sub {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X t ω - Y t ω) := by
  change StronglyMeasurable[𝓕.predictable]
    (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Y p.1 p.2)
  exact hX.sub hY

/-- The sum of two strongly predictable processes is strongly predictable. -/
private lemma isStronglyPredictable_add {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X t ω + Y t ω) := by
  change StronglyMeasurable[𝓕.predictable]
    (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 + Y p.1 p.2)
  exact hX.add hY

/-- The product of two strongly predictable processes is strongly predictable. -/
private lemma isStronglyPredictable_mul {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X t ω * Y t ω) := by
  change StronglyMeasurable[𝓕.predictable]
    (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 * Y p.1 p.2)
  exact hX.mul hY

/-- A process indistinguishable from a strongly predictable process, with right-continuous paths
everywhere, is strongly predictable, for a complete filtration. -/
private lemma isStronglyPredictable_of_indistinguishable'
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyPredictable 𝓕 Y) (hXY : Indistinguishable P X Y)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsStronglyPredictable 𝓕 X :=
  isStronglyPredictable_of_indistinguishable h𝓕 hY hXY hrc

/-- The σ-field at the constant optional time `s` is `𝓕 s`. -/
private lemma ambientSpace_const_eq [𝓕.IsRightContinuous] (s : ℝ≥0) :
    (isStoppingTime_const 𝓕 s).ambientSpace = 𝓕 s := by
  obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 s
  have hEq : h = isStoppingTime_const 𝓕 s := Subsingleton.elim _ _
  rwa [hEq] at hh

/-- A right-continuous process measurable at each time is jointly measurable up to each fixed
time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous' {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

/-- An adapted right-continuous process is progressive. -/
private lemma isProgressive_of_adapted_isRightContinuous' {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  exact measurable_uncurry_of_isRightContinuous'
    (fun s hs ↦ (hX s).mono (𝓕.mono hs) le_rfl) hrc

/-- Any function supported on a `P`-null set of `𝓕 t` is strongly measurable for `𝓕 t`. -/
private lemma stronglyMeasurable_indicator_null_any
    (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} {E : Set Ω} (hE : P E = 0)
    (hEt : MeasurableSet[𝓕 t] E) (f : Ω → ℝ) :
    StronglyMeasurable[𝓕 t] (E.indicator f) := by
  have hmeas : Measurable[𝓕 t] (E.indicator f) := by
    intro B hB
    by_cases h0 : (0 : ℝ) ∈ B
    · have hpre : (E.indicator f) ⁻¹' B = (E ∩ f ⁻¹' B) ∪ Eᶜ := by
        ext ω
        by_cases hω : ω ∈ E <;> simp [Set.indicator, hω, h0]
      rw [hpre]
      exact (h𝓕.measurableSet_of_null t _ (measure_mono_null
        (Set.inter_subset_left) hE)).union hEt.compl
    · have hpre : (E.indicator f) ⁻¹' B = E ∩ f ⁻¹' B := by
        ext ω
        by_cases hω : ω ∈ E <;> simp [Set.indicator, hω, h0]
      rw [hpre]
      exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_left hE)
  exact hmeas.stronglyMeasurable

/-- Stopping a strongly adapted process whose paths are almost surely right-continuous preserves
strong adaptedness, for a complete filtration. -/
private lemma stronglyAdapted_stoppedProcess_of_complete
    (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℝ} (hN : StronglyAdapted 𝓕 N)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    StronglyAdapted 𝓕 (stoppedProcess N ρ) := by
  classical
  let E : Set Ω := {ω | ¬ IsRightContinuous fun t ↦ N t ω}
  have hE0 : P E = 0 := by
    have h := ae_iff.mp hrc
    simpa [E] using h
  have hE0m : MeasurableSet[𝓕 0] E := h𝓕.measurableSet_of_null 0 E hE0
  let N1 : ℝ≥0 → Ω → ℝ := fun s ω => if ω ∈ E then 0 else N s ω
  have hN1ad : StronglyAdapted 𝓕 N1 := by
    intro s
    have hfun : N1 s = Eᶜ.indicator (N s) := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [N1, hω]
    rw [hfun]
    exact (hN s).indicator (𝓕.mono zero_le E hE0m).compl
  have hN1_prog : IsProgressive 𝓕 N1 := by
    refine isProgressive_of_adapted_isRightContinuous' ?_ ?_
    · intro s
      exact (hN1ad s).measurable
    · intro ω
      by_cases hω : ω ∈ E
      · have hfun : (fun s ↦ N1 s ω) = fun _ => (0 : ℝ) := by
          funext s; simp [N1, hω]
        rw [hfun]
        exact IsRightContinuous.const
      · have hfun : (fun s ↦ N1 s ω) = fun s ↦ N s ω := by
          funext s; simp [N1, hω]
        rw [hfun]
        exact not_not.mp hω
  have hN1stop : StronglyAdapted 𝓕 (stoppedProcess N1 ρ) :=
    (hN1_prog.isStronglyProgressive.stoppedProcess hρ).stronglyAdapted
  intro t
  have hEt : MeasurableSet[𝓕 t] E := 𝓕.mono zero_le E hE0m
  have hsplit : stoppedProcess N ρ t =
      Eᶜ.indicator (stoppedProcess N1 ρ t) + E.indicator (stoppedProcess N ρ t) := by
    funext ω
    by_cases hω : ω ∈ E
    · simp [Set.indicator, hω]
    · have hEq : stoppedProcess N1 ρ t ω = stoppedProcess N ρ t ω := by
        simp [stoppedProcess, N1, hω]
      simp [Set.indicator, hω, hEq]
  rw [hsplit]
  exact ((hN1stop t).indicator hEt.compl).add
    (stronglyMeasurable_indicator_null_any h𝓕 hE0 hEt (stoppedProcess N ρ t))

/-- The step function `t ↦ 1_{t ≤ c}` is left-continuous. -/
private lemma isLeftContinuous_indicator_le_time (c : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 => if (t : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0 := by
  let F : ℝ≥0 → ℝ := fun t => if (t : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  cases c with
  | top =>
    have hfun : F = fun _ => (1 : ℝ) := by
      funext t
      simp only [F]
      rw [ite_eq_left le_top]
    rw [hfun]
    exact tendsto_const_nhds
  | coe c =>
    by_cases ha : a = 0
    · subst a
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by simp
      rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
      exact tendsto_bot
    · by_cases hle : a ≤ c
      · have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsle : s ≤ c := (le_of_lt hs).trans hle
          simp only [F]
          rw [ite_eq_left (WithTop.coe_le_coe.2 hsle), ite_eq_left (WithTop.coe_le_coe.2 hle)]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          simp only [F]
          rw [ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.2 hs.1)),
            ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.2 hca))]
        exact tendsto_nhds_of_eventually_eq hev

/-- The step function `t ↦ x 1_{c < t}` is left-continuous. -/
private lemma isLeftContinuous_indicator_lt_time (c : WithTop ℝ≥0) (x : ℝ) :
    IsLeftContinuous fun t : ℝ≥0 => if c < (t : WithTop ℝ≥0) then x else 0 := by
  let F : ℝ≥0 → ℝ := fun t => if c < (t : WithTop ℝ≥0) then x else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  cases c with
  | top =>
    have hfun : F = fun _ => (0 : ℝ) := by
      funext t
      simp only [F]
      rw [ite_eq_right (not_top_lt)]
    rw [hfun]
    exact tendsto_const_nhds
  | coe c =>
    by_cases ha : a = 0
    · subst a
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by simp
      rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
      exact tendsto_bot
    · by_cases hle : a ≤ c
      · have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsle : s ≤ c := (le_of_lt hs).trans hle
          have hsc : ¬ (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hsle)
          have hac : ¬ (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            not_lt.mpr (WithTop.coe_le_coe.2 hle)
          simp only [F]
          rw [ite_eq_right hsc, ite_eq_right hac]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          have hsc : (c : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hs.1
          have hac : (c : WithTop ℝ≥0) < (a : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.2 hca
          simp only [F]
          rw [ite_eq_left hsc, ite_eq_left hac]
        exact tendsto_nhds_of_eventually_eq hev

end Basic

section StoppedPredictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a stopping time `τ` and a set `B` of its strict past, the trace of `B` on `{τ < t}` belongs
to `𝓕 t`. -/
private lemma measurableSet_strictPast_inter_lt_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) {B : Set Ω}
    (hB : MeasurableSet[𝓕.strictPast τ] B) :
    MeasurableSet[𝓕 t] (B ∩ {ω | τ ω < (t : WithTop ℝ≥0)}) := by
  classical
  let E : Set Ω := {ω | τ ω < (t : WithTop ℝ≥0)}
  have hE : MeasurableSet[𝓕 t] E := hτ.measurableSet_lt t
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun C => MeasurableSet[𝓕 t] (C ∩ E)
      measurableSet_empty := by simp
      measurableSet_compl := fun C hC => by
        have hEq : Cᶜ ∩ E = E \ (C ∩ E) := by
          ext ω; simp [Set.mem_sdiff]; tauto
        rw [hEq]
        exact hE.diff hC
      measurableSet_iUnion := fun C hC => by
        have hEq : (⋃ i, C i) ∩ E = ⋃ i, (C i ∩ E) := Set.iUnion_inter E C
        rw [hEq]
        exact MeasurableSet.iUnion hC }
  have hle : 𝓕.strictPast τ ≤ m' := by
    rw [Filtration.strictPast]
    refine sup_le ?_ ?_
    · intro C hC
      exact (𝓕.mono zero_le C hC).inter hE
    · apply MeasurableSpace.generateFrom_le
      rintro C ⟨s, A, hA, rfl⟩
      by_cases hst : s ≤ t
      · have hAt : MeasurableSet[𝓕 t] A := 𝓕.mono hst A hA
        have hs_lt : MeasurableSet[𝓕 t] {ω | (s : WithTop ℝ≥0) < τ ω} := by
          have hset : {ω | (s : WithTop ℝ≥0) < τ ω} =
              {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
            ext ω
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
            exact ⟨fun h => not_le.mpr h, fun h => lt_of_not_ge h⟩
          rw [hset]
          exact 𝓕.mono hst _ (hτ.measurableSet_le s).compl
        exact (hAt.inter hs_lt).inter hE
      · have hts : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
          WithTop.coe_lt_coe.2 (lt_of_not_ge hst)
        have hEq : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ E = ∅ := by
          ext ω
          constructor
          · intro hω
            rcases hω with ⟨⟨_, hωs⟩, hωt⟩
            exact absurd (hωt.trans hts) (not_lt_of_ge hωs.le)
          · intro hω
            exact hω.elim
        show MeasurableSet[𝓕 t] ((A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ E)
        rw [hEq]
        exact @MeasurableSet.empty Ω (𝓕 t)
  exact (MeasurableSpace.le_def.mp hle) B hB

/-- Stopping a real strongly predictable process at a stopping time preserves strong predictability.
-/
private lemma isStronglyPredictable_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stoppedProcess A τ) := by
  classical
  let g : ℝ≥0 → Ω → ℝ := fun t ω => if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0
  have hg : IsStronglyPredictable 𝓕 g := by
    refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
    · intro t
      have hset : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) ≤ τ ω} := hτ.measurableSet_ge t
      have hfun : g t = {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (fun _ : Ω => (1 : ℝ)) := by
        funext ω
        by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
        · have hmem : ω ∈ {ω | (t : WithTop ℝ≥0) ≤ τ ω} := h
          rw [Set.indicator_of_mem hmem]
          simp only [g]
          rw [ite_eq_left h]
        · have hmem : ω ∉ {ω | (t : WithTop ℝ≥0) ≤ τ ω} := h
          rw [Set.indicator_of_notMem hmem]
          simp only [g]
          rw [ite_eq_right h]
      rw [hfun]
      exact (measurable_const.indicator hset).stronglyMeasurable
    · intro ω
      exact isLeftContinuous_indicator_le_time (τ ω)
  let α : Ω → ℝ := stoppedValueWithTop A (fun _ => (0 : ℝ)) τ
  have hAmeas : Measurable[𝓕.predictable] (Function.uncurry A) := hA.measurable
  have hαmeas : Measurable[𝓕.strictPast τ] α :=
    measurable_strictPast_stoppedValueWithTop hAmeas hτ (0 : ℝ)
  let h : ℝ≥0 → Ω → ℝ := fun t ω => if τ ω < (t : WithTop ℝ≥0) then α ω else 0
  have hh : IsStronglyPredictable 𝓕 h := by
    refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
    · intro t
      let E : Set Ω := {ω | τ ω < (t : WithTop ℝ≥0)}
      have hEt : MeasurableSet[𝓕 t] E := hτ.measurableSet_lt t
      have hinter : ∀ (C : Set Ω), MeasurableSet[𝓕.strictPast τ] C →
          MeasurableSet[𝓕 t] (E ∩ C) := by
        intro C hC
        have hC' := measurableSet_strictPast_inter_lt_time (τ := τ) hτ t hC
        rwa [Set.inter_comm]
      have hmeas : Measurable[𝓕 t] (h t) := by
        intro B hB
        by_cases h0 : (0 : ℝ) ∈ B
        · have hpre : (h t) ⁻¹' B = (E ∩ α ⁻¹' B) ∪ Eᶜ := by
            ext ω
            change h t ω ∈ B ↔ ω ∈ (E ∩ α ⁻¹' B) ∪ Eᶜ
            by_cases hω : τ ω < (t : WithTop ℝ≥0)
            · have hval : h t ω = α ω := by
                simp only [h]
                exact ite_eq_left hω
              rw [hval]
              constructor
              · intro hmem
                exact Or.inl ⟨hω, hmem⟩
              · rintro (⟨_, hmem⟩ | hnc)
                · exact hmem
                · exact absurd hω (by simpa [E] using hnc)
            · have hval : h t ω = 0 := by
                simp only [h]
                exact ite_eq_right hω
              rw [hval]
              constructor
              · intro _
                exact Or.inr (by simpa [E] using hω)
              · intro _
                exact h0
          rw [hpre]
          exact (hinter (α ⁻¹' B) (hαmeas (t := B) hB)).union hEt.compl
        · have hpre : (h t) ⁻¹' B = E ∩ α ⁻¹' B := by
            ext ω
            change h t ω ∈ B ↔ ω ∈ E ∩ α ⁻¹' B
            by_cases hω : τ ω < (t : WithTop ℝ≥0)
            · have hval : h t ω = α ω := by
                simp only [h]
                exact ite_eq_left hω
              rw [hval]
              constructor
              · intro hmem
                exact ⟨hω, hmem⟩
              · rintro ⟨_, hmem⟩
                exact hmem
            · have hval : h t ω = 0 := by
                simp only [h]
                exact ite_eq_right hω
              rw [hval]
              constructor
              · intro h0mem
                exact absurd h0mem h0
              · rintro ⟨hE, _⟩
                exact absurd hE hω
          rw [hpre]
          exact hinter (α ⁻¹' B) (hαmeas (t := B) hB)
      exact hmeas.stronglyMeasurable
    · intro ω
      exact isLeftContinuous_indicator_lt_time (τ ω) (α ω)
  have hEq : stoppedProcess A τ = fun t ω => A t ω * g t ω + h t ω := by
    funext t ω
    cases hτω : τ ω with
    | top =>
      have hαω : α ω = 0 := by simp [α, stoppedValueWithTop, hτω]
      simp only [stoppedProcess, hτω, g, h, α, stoppedValueWithTop]
      rw [min_top_right]
      rw [show WithTop.untopA (t : WithTop ℝ≥0) = t from rfl, ite_eq_left le_top]
      rw [ite_eq_right not_top_lt]
      ring
    | coe c =>
      have hαω : α ω = A c ω := by
        simp only [α, stoppedValueWithTop, hτω]
        rfl
      by_cases htc : t ≤ c
      · have htle : (t : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := WithTop.coe_le_coe.2 htc
        have hmin : min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (t : WithTop ℝ≥0) :=
          min_eq_left htle
        simp only [stoppedProcess, hτω, g, h, hαω]
        rw [hmin, show WithTop.untopA (t : WithTop ℝ≥0) = t from rfl]
        rw [ite_eq_left htle, ite_eq_right (not_lt.mpr htle)]
        ring
      · have hlt : c < t := lt_of_not_ge htc
        have hcle : (c : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.2 hlt.le
        have hmin : min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (c : WithTop ℝ≥0) :=
          min_eq_right hcle
        have hnotle : ¬ (t : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) :=
          not_le.mpr (WithTop.coe_lt_coe.2 hlt)
        simp only [stoppedProcess, hτω, g, h, hαω]
        rw [hmin, show WithTop.untopA (c : WithTop ℝ≥0) = c from rfl]
        rw [ite_eq_left (WithTop.coe_lt_coe.2 hlt), ite_eq_right hnotle]
        ring
  rw [hEq]
  exact (hA.mul hg).add hh

end StoppedPredictable

section StoppedMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Stopping a right-continuous sub-martingale at a stopping time preserves the sub-martingale
property, for a complete filtration. -/
private lemma submartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {S : ℝ≥0 → Ω → ℝ} (hS : Submartingale S 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ S t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Submartingale (stoppedProcess S τ) 𝓕 P := by
  refine ⟨stronglyAdapted_stoppedProcess_of_complete h𝓕 hS.stronglyAdapted hrc hτ, ?_, ?_⟩
  · intro s t hst
    let hσ : IsStoppingTime 𝓕 (fun _ : Ω => (s : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 s
    let ρ : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (τ ω)
    have hρ : IsStoppingTime 𝓕 ρ := (isStoppingTime_const 𝓕 t).min hτ
    have hbdd : IsAEBoundedTime P ρ :=
      ⟨t, Filter.Eventually.of_forall fun ω => min_le_left _ _⟩
    have h := (Kallenberg.submartingale_stoppedValue_min_le_condExp hS hrc hσ hρ hbdd).2
    have hamb : hσ.ambientSpace = 𝓕 s := ambientSpace_const_eq s
    rw [hamb] at h
    have hmin_eq : (fun ω => min (s : WithTop ℝ≥0) (ρ ω)) =
        fun ω => min (s : WithTop ℝ≥0) (τ ω) := by
      funext ω
      simp only [ρ]
      rw [← min_assoc]
      have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
      rw [min_eq_left hst']
    have hval1 : stoppedValue S (fun ω => min (s : WithTop ℝ≥0) (ρ ω)) =
        stoppedProcess S τ s := by
      rw [hmin_eq]
      funext ω
      rfl
    have hval2 : stoppedValue S ρ = stoppedProcess S τ t := rfl
    rwa [hval1, hval2] at h
  · intro t
    let hσ : IsStoppingTime 𝓕 (fun _ : Ω => (t : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 t
    let ρ : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (τ ω)
    have hρ : IsStoppingTime 𝓕 ρ := (isStoppingTime_const 𝓕 t).min hτ
    have hbdd : IsAEBoundedTime P ρ :=
      ⟨t, Filter.Eventually.of_forall fun ω => min_le_left _ _⟩
    have h := (Kallenberg.submartingale_stoppedValue_min_le_condExp hS hrc hσ hρ hbdd).1
    have hval : stoppedValue S ρ = stoppedProcess S τ t := by
      funext ω
      rfl
    rwa [hval] at h

/-- Stopping a right-continuous martingale at a stopping time preserves the martingale property,
for a complete filtration. -/
private lemma martingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess M τ) 𝓕 P := by
  have hsubPos := submartingale_stoppedProcess h𝓕 hM.submartingale hrc hτ
  have hrcNeg : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-M t ω) := by
    filter_upwards [hrc] with ω hω
    simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hsubNeg := submartingale_stoppedProcess h𝓕 hM.neg.submartingale hrcNeg hτ
  have hneg : stoppedProcess (-M) τ = fun t ω => -stoppedProcess M τ t ω := by
    funext t ω
    simp [stoppedProcess]
  rw [hneg] at hsubNeg
  refine ⟨hsubPos.1, fun s t hst => ?_⟩
  have hle := hsubPos.2.1 s t hst
  have hge := hsubNeg.2.1 s t hst
  have hint : Integrable (stoppedProcess M τ t) P := hsubPos.2.2 t
  have hnegcond : P[(fun ω => -stoppedProcess M τ t ω) | 𝓕 s] =ᵐ[P]
      fun ω => -P[stoppedProcess M τ t | 𝓕 s] ω :=
    condExp_neg (μ := P) (stoppedProcess M τ t) (𝓕 s)
  filter_upwards [hle, hge, hnegcond] with ω hleω hgeω hnegω
  rw [hnegω] at hgeω
  linarith

end StoppedMartingale

section UniquenessHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The stopped time `min t τ` never exceeds `t`. -/
private lemma untopA_min_le (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) τ).untopA ≤ t := by
  cases τ with
  | top =>
    rw [min_top_right]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑t) ≤ t
    rw [WithTop.untopD_coe]
  | coe c =>
    rw [show min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min t c) from WithTop.coe_min t c]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min t c)) ≤ t
    rw [WithTop.untopD_coe]
    exact min_le_left _ _

/-- The stopped time `min t τ` is monotone in `t`. -/
private lemma untopA_min_mono {s t : ℝ≥0} (hst : s ≤ t) (τ : WithTop ℝ≥0) :
    (min (s : WithTop ℝ≥0) τ).untopA ≤ (min (t : WithTop ℝ≥0) τ).untopA := by
  cases τ with
  | top =>
    rw [min_top_right, min_top_right]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑s) ≤
      WithTop.untopD (Classical.arbitrary ℝ≥0) (↑t)
    rw [WithTop.untopD_coe, WithTop.untopD_coe]
    exact hst
  | coe c =>
    rw [show min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min s c) from WithTop.coe_min s c,
      show min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min t c) from WithTop.coe_min t c]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min s c)) ≤
      WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min t c))
    rw [WithTop.untopD_coe, WithTop.untopD_coe]
    exact min_le_min hst le_rfl

/-- `terminalValue` is monotone in the process. -/
private lemma terminalValue_mono {A B : ℝ≥0 → Ω → ℝ} (h : ∀ t ω, A t ω ≤ B t ω) (ω : Ω) :
    terminalValue A ω ≤ terminalValue B ω :=
  iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal (h t ω)

/-- Integrability of the terminal value passes to a smaller nonnegative process. -/
lemma hasIntegrableLimit_of_le {A B : ℝ≥0 → Ω → ℝ} (hA : HasIntegrableLimit P A)
    (hBA : ∀ t ω, B t ω ≤ A t ω) : HasIntegrableLimit P B := by
  unfold HasIntegrableLimit at *
  exact lt_of_le_of_lt (lintegral_mono fun ω ↦ terminalValue_mono hBA ω) hA

/-- If `τ ≤ σ` almost surely, stopping an increasing process at `τ` has an integrable limit
whenever stopping at `σ` does. -/
private lemma hasIntegrableLimit_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {τ σ : Ω → WithTop ℝ≥0}
    (hle : ∀ᵐ ω ∂P, τ ω ≤ σ ω) (hσ : HasIntegrableLimit P (stoppedProcess A σ)) :
    HasIntegrableLimit P (stoppedProcess A τ) := by
  unfold HasIntegrableLimit at *
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hσ
  filter_upwards [hle] with ω hω
  refine iSup_le fun t ↦ ?_
  have hmin : min (t : WithTop ℝ≥0) (τ ω) ≤ min (t : WithTop ℝ≥0) (σ ω) :=
    min_le_min le_rfl hω
  have hne : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hu : (min (t : WithTop ℝ≥0) (τ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (σ ω)).untopA :=
    WithTop.untopA_mono hne hmin
  calc
    ENNReal.ofReal (stoppedProcess A τ t ω)
        ≤ ENNReal.ofReal (stoppedProcess A σ t ω) :=
          ENNReal.ofReal_le_ofReal (hA.mono ω hu)
    _ ≤ terminalValue (stoppedProcess A σ) ω :=
          le_iSup (fun s ↦ ENNReal.ofReal (stoppedProcess A σ s ω)) t

omit [𝓕.IsRightContinuous] in
/-- The pointwise supremum of countably many strongly predictable processes is strongly
predictable. -/
private lemma isStronglyPredictable_iSup {A : ℕ → ℝ≥0 → Ω → ℝ}
    (hA : ∀ n, IsStronglyPredictable 𝓕 (A n)) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ ⨆ n, A n t ω) := by
  have hmeas : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω ↦ ⨆ n, A n p.1 p.2) := by
    have hf : ∀ n, Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω ↦ A n p.1 p.2) :=
      fun n => (hA n).measurable
    exact Measurable.iSup hf
  exact hmeas.stronglyMeasurable

/-- Variation of a nondecreasing nonnegative path is at most its terminal value. -/
private lemma eVariationOn_monotone_le_terminalValue {a : ℝ≥0 → ℝ} (hmono : Monotone a)
    (ha0 : 0 ≤ a 0) :
    eVariationOn a Set.univ ≤ ⨆ t, ENNReal.ofReal (a t) := by
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (a (u (i + 1))) (a (u i)) = ENNReal.ofReal (a (u (i + 1)) - a (u i)) := by
    intro i _
    rw [edist_dist, Real.dist_eq, abs_of_nonneg]
    exact sub_nonneg_of_le (hmono (hu (Nat.le_succ i)))
  calc
    ∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal (a (u (i + 1)) - a (u i)) :=
          Finset.sum_congr rfl hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (a (u (i + 1)) - a (u i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact sub_nonneg_of_le (hmono (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (a (u n) - a (u 0)) := by
          rw [Finset.sum_range_sub (fun i => a (u i)) n]
    _ ≤ ENNReal.ofReal (a (u n)) := by
          apply ENNReal.ofReal_le_ofReal
          have ha_u0 : 0 ≤ a (u 0) := ha0.trans (hmono zero_le)
          linarith
    _ ≤ ⨆ t, ENNReal.ofReal (a t) := le_iSup (fun t => ENNReal.ofReal (a t)) (u n)

/-- The variation of a difference of two nondecreasing nonnegative paths is at most the sum of
their terminal values. -/
private lemma eVariationOn_sub_le_terminalValue {a b : ℝ≥0 → ℝ} (hmonoa : Monotone a)
    (ha0 : 0 ≤ a 0) (hmonob : Monotone b) (hb0 : 0 ≤ b 0) :
    eVariationOn (fun t ↦ a t - b t) Set.univ ≤
      (⨆ t, ENNReal.ofReal (a t)) + (⨆ t, ENNReal.ofReal (b t)) := by
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, ⟨u, hu, _⟩⟩
  have hstep : ∀ i ∈ Finset.range n,
      edist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i)) ≤
        edist (a (u (i + 1))) (a (u i)) + edist (b (u (i + 1))) (b (u i)) := by
    intro i _
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      dist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i))
          = |(a (u (i + 1)) - a (u i)) - (b (u (i + 1)) - b (u i))| := by
            rw [Real.dist_eq]
            congr 1
            ring
      _ ≤ |a (u (i + 1)) - a (u i)| + |b (u (i + 1)) - b (u i)| := by
            rw [abs_sub_le_iff]
            constructor <;> linarith [le_abs_self (a (u (i + 1)) - a (u i)),
              neg_le_abs (a (u (i + 1)) - a (u i)),
              le_abs_self (b (u (i + 1)) - b (u i)),
              neg_le_abs (b (u (i + 1)) - b (u i))]
      _ = dist (a (u (i + 1))) (a (u i)) + dist (b (u (i + 1))) (b (u i)) := by
            rw [Real.dist_eq, Real.dist_eq]
  calc
    ∑ i ∈ Finset.range n, edist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (a (u (i + 1))) (a (u i)) + edist (b (u (i + 1))) (b (u i))) :=
          Finset.sum_le_sum hstep
    _ = (∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i))) +
          ∑ i ∈ Finset.range n, edist (b (u (i + 1))) (b (u i)) :=
          Finset.sum_add_distrib
    _ ≤ (⨆ t, ENNReal.ofReal (a t)) + (⨆ t, ENNReal.ofReal (b t)) := by
          apply add_le_add
          · -- termwise bound for a, as in the previous lemma
            have hterm : ∀ i ∈ Finset.range n,
                edist (a (u (i + 1))) (a (u i)) = ENNReal.ofReal (a (u (i + 1)) - a (u i)) := by
              intro i _
              rw [edist_dist, Real.dist_eq, abs_of_nonneg]
              exact sub_nonneg_of_le (hmonoa (hu (Nat.le_succ i)))
            calc
              ∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i))
                  = ∑ i ∈ Finset.range n, ENNReal.ofReal (a (u (i + 1)) - a (u i)) :=
                    Finset.sum_congr rfl hterm
              _ = ENNReal.ofReal (a (u n) - a (u 0)) := by
                    rw [← ENNReal.ofReal_sum_of_nonneg
                      (fun i _ ↦ sub_nonneg_of_le (hmonoa (hu (Nat.le_succ i))))]
                    rw [Finset.sum_range_sub (fun i => a (u i)) n]
              _ ≤ ENNReal.ofReal (a (u n)) := by
                    apply ENNReal.ofReal_le_ofReal
                    have ha_u0 : 0 ≤ a (u 0) := ha0.trans (hmonoa zero_le)
                    linarith
              _ ≤ ⨆ t, ENNReal.ofReal (a t) := le_iSup (fun t => ENNReal.ofReal (a t)) (u n)
          · have hterm : ∀ i ∈ Finset.range n,
                edist (b (u (i + 1))) (b (u i)) = ENNReal.ofReal (b (u (i + 1)) - b (u i)) := by
              intro i _
              rw [edist_dist, Real.dist_eq, abs_of_nonneg]
              exact sub_nonneg_of_le (hmonob (hu (Nat.le_succ i)))
            calc
              ∑ i ∈ Finset.range n, edist (b (u (i + 1))) (b (u i))
                  = ∑ i ∈ Finset.range n, ENNReal.ofReal (b (u (i + 1)) - b (u i)) :=
                    Finset.sum_congr rfl hterm
              _ = ENNReal.ofReal (b (u n) - b (u 0)) := by
                    rw [← ENNReal.ofReal_sum_of_nonneg
                      (fun i _ ↦ sub_nonneg_of_le (hmonob (hu (Nat.le_succ i))))]
                    rw [Finset.sum_range_sub (fun i => b (u i)) n]
              _ ≤ ENNReal.ofReal (b (u n)) := by
                    apply ENNReal.ofReal_le_ofReal
                    have hb_u0 : 0 ≤ b (u 0) := hb0.trans (hmonob zero_le)
                    linarith
              _ ≤ ⨆ t, ENNReal.ofReal (b t) := le_iSup (fun t => ENNReal.ofReal (b t)) (u n)

/-- The total variation of a difference of two stopped increasing processes is integrable when
each stopped process has integrable terminal value. -/
private lemma lintegral_eVariationOn_stopped_sub_lt_top {A A' : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hA' : IsIncreasingProcess 𝓕 A')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hintA : HasIntegrableLimit P (stoppedProcess A τ))
    (hintA' : HasIntegrableLimit P (stoppedProcess A' τ)) :
    ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A τ t ω - stoppedProcess A' τ t ω) Set.univ ∂P < ∞ := by
  have hmonoA : ∀ ω, Monotone fun t : ℝ≥0 ↦ stoppedProcess A τ t ω := by
    intro ω s t hst
    exact hA.mono ω (untopA_min_mono hst (τ ω))
  have hnonnegA : ∀ ω, 0 ≤ stoppedProcess A τ 0 ω := by
    intro ω
    have h0 : A 0 ω = 0 := hA.zero ω
    have hle : (0 : ℝ≥0) ≤ (min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA := zero_le
    have := hA.mono ω hle
    simp [stoppedProcess, h0]
  have hmonoA' : ∀ ω, Monotone fun t : ℝ≥0 ↦ stoppedProcess A' τ t ω := by
    intro ω s t hst
    exact hA'.mono ω (untopA_min_mono hst (τ ω))
  have hnonnegA' : ∀ ω, 0 ≤ stoppedProcess A' τ 0 ω := by
    intro ω
    have h0 : A' 0 ω = 0 := hA'.zero ω
    have hle : (0 : ℝ≥0) ≤ (min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA := zero_le
    have := hA'.mono ω hle
    simp [stoppedProcess, h0]
  have hbound : ∀ ω, eVariationOn (fun t ↦ stoppedProcess A τ t ω - stoppedProcess A' τ t ω)
      Set.univ ≤ terminalValue (stoppedProcess A τ) ω + terminalValue (stoppedProcess A' τ) ω := by
    intro ω
    simpa [terminalValue] using
      eVariationOn_sub_le_terminalValue (hmonoA ω) (hnonnegA ω) (hmonoA' ω) (hnonnegA' ω)
  have hmeasA : ∀ t : ℝ≥0, Measurable (stoppedProcess A τ t) := by
    intro t
    have hprog : IsProgressive 𝓕 (stoppedProcess A τ) :=
      ((isProgressive_of_adapted_isRightContinuous' hA.adapted hA.isRightContinuous).isStronglyProgressive.stoppedProcess hτ).isProgressive
    exact (hprog.adapted t).mono (𝓕.le t) le_rfl
  have hmeasA' : ∀ t : ℝ≥0, Measurable (stoppedProcess A' τ t) := by
    intro t
    have hprog : IsProgressive 𝓕 (stoppedProcess A' τ) :=
      ((isProgressive_of_adapted_isRightContinuous' hA'.adapted hA'.isRightContinuous).isStronglyProgressive.stoppedProcess hτ).isProgressive
    exact (hprog.adapted t).mono (𝓕.le t) le_rfl
  have hmeasTV : Measurable (terminalValue (stoppedProcess A τ)) := by
    have hEq : terminalValue (stoppedProcess A τ) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess A τ (n : ℝ≥0) ω) := by
      funext ω
      unfold terminalValue
      refine le_antisymm ?_ ?_
      · refine iSup_le fun t ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hmonoA ω hn))
      · refine iSup_le fun n ↦ ?_
        exact le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess A τ t ω)) (n : ℝ≥0)
    rw [hEq]
    exact Measurable.iSup fun n ↦ (hmeasA (n : ℝ≥0)).ennreal_ofReal
  have hmeasTV' : Measurable (terminalValue (stoppedProcess A' τ)) := by
    have hEq : terminalValue (stoppedProcess A' τ) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess A' τ (n : ℝ≥0) ω) := by
      funext ω
      unfold terminalValue
      refine le_antisymm ?_ ?_
      · refine iSup_le fun t ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hmonoA' ω hn))
      · refine iSup_le fun n ↦ ?_
        exact le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess A' τ t ω)) (n : ℝ≥0)
    rw [hEq]
    exact Measurable.iSup fun n ↦ (hmeasA' (n : ℝ≥0)).ennreal_ofReal
  calc
    ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A τ t ω - stoppedProcess A' τ t ω) Set.univ ∂P
        ≤ ∫⁻ ω, (terminalValue (stoppedProcess A τ) ω + terminalValue (stoppedProcess A' τ) ω) ∂P :=
          lintegral_mono hbound
    _ = (∫⁻ ω, terminalValue (stoppedProcess A τ) ω ∂P) +
          ∫⁻ ω, terminalValue (stoppedProcess A' τ) ω ∂P :=
          lintegral_add_left hmeasTV _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hintA, hintA'⟩

end UniquenessHelpers

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Stopping a right-continuous path preserves right-continuity. -/
private lemma isRightContinuous_stoppedProcess' {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) :
    IsRightContinuous fun t ↦ stoppedProcess X τ t ω := by
  intro a
  rcases hτ : τ ω with _ | c
  · have hfun : (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω := by
      funext t
      simp only [stoppedProcess, hτ]
      rfl
    rw [hfun]
    exact hrc a
  · by_cases hac : a < c
    · have ha_eq : stoppedProcess X τ a ω = X a ω := by
        have h : (a : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hac.le
        rw [stoppedProcess_eq_of_le h]
      have hfun : (fun t : ℝ≥0 ↦ X t ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [Ioo_mem_nhdsGT hac] with t ht
        have h : (t : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 ht.2.le
        exact (stoppedProcess_eq_of_le h).symm
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact hrc a |>.congr' hfun
    · have hca : c ≤ a := le_of_not_gt hac
      have ha_eq : stoppedProcess X τ a ω = X c ω := by
        have h : τ ω ≤ (a : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hca
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      have hfun : (fun _ : ℝ≥0 ↦ X c ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h : τ ω ≤ (t : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 (hca.trans ht.le)
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact tendsto_const_nhds.congr' hfun

/-- Stopping a localizing martingale at a smaller stopping time gives a martingale. -/
private lemma local_martingale_stopped_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hMad : StronglyAdapted 𝓕 M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    {σ ρ : ℕ → Ω → WithTop ℝ≥0}
    (hσmart : ∀ n, Martingale (fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω) 𝓕 P)
    (hρstop : ∀ n, IsStoppingTime 𝓕 (ρ n))
    (hle : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ σ n ω) (n : ℕ) :
    Martingale (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P := by
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω
  have hN : Martingale N 𝓕 P := hσmart n
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := by
    filter_upwards [hrc] with ω hω
    have h1 : IsRightContinuous fun t : ℝ≥0 ↦ stoppedProcess M (σ n) t ω :=
      isRightContinuous_stoppedProcess' hω (σ n)
    have h2 : IsRightContinuous fun _ : ℝ≥0 ↦ M 0 ω := IsRightContinuous.const
    have hsub := h1.sub h2
    have hfun : ((fun t : ℝ≥0 ↦ stoppedProcess M (σ n) t ω) - fun _ : ℝ≥0 ↦ M 0 ω) =
        fun t : ℝ≥0 ↦ stoppedProcess M (σ n) t ω - M 0 ω := by
      funext t
      rfl
    rw [hfun] at hsub
    simpa [N] using hsub
  have hNstop : Martingale (stoppedProcess N (ρ n)) 𝓕 P :=
    martingale_stoppedProcess h𝓕 hN hNrc (hρstop n)
  have hconst : StronglyAdapted 𝓕 (fun _ ω ↦ M 0 ω) := by
    intro t
    exact (hMad 0).mono (𝓕.mono zero_le)
  have hTargetStrong : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) :=
    (stronglyAdapted_stoppedProcess_of_complete h𝓕 hMad hrc (hρstop n)).sub hconst
  have hEq_t : ∀ t : ℝ≥0, stoppedProcess N (ρ n) t =ᵐ[P]
      fun ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω := by
    intro t
    filter_upwards [hle n] with ω hω
    have hi_coe : (((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (ρ n ω) := by
      have hne : min (t : WithTop ℝ≥0) (ρ n ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      rw [WithTop.untopA_eq_untop hne]
      exact WithTop.coe_untop _ hne
    simp only [N, stoppedProcess]
    rw [hi_coe, min_eq_left (le_trans (min_le_right _ _) hω)]
  exact hNstop.congr hTargetStrong hEq_t

/-- [kallenberg2021], Theorem 10.5, uniqueness: the processes `M` and `A` are unique, almost
surely at all times together. -/
theorem isDoobMeyerDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) {X M A M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsDoobMeyerDecomposition 𝓕 P X M A) (h' : IsDoobMeyerDecomposition 𝓕 P X M' A') :
    Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  classical
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ A t ω - A' t ω
  have hB_eq : Indistinguishable P B (fun t ω ↦ M' t ω - M t ω) := by
    filter_upwards [h.indistinguishable, h'.indistinguishable] with ω hω h'ω
    intro t
    have h1 : X t ω = M t ω + A t ω := hω t
    have h2 : X t ω = M' t ω + A' t ω := h'ω t
    change A t ω - A' t ω = M' t ω - M t ω
    linarith
  have hB0 : ∀ ω, B 0 ω = 0 := by
    intro ω
    simp [B, h.isIncreasingProcess.zero, h'.isIncreasingProcess.zero]
  have hBpred : IsStronglyPredictable 𝓕 B :=
    isStronglyPredictable_sub h.isPredictable h'.isPredictable
  have hBrc : ∀ ω, IsRightContinuous fun t ↦ B t ω := by
    intro ω
    have h1 := h.isIncreasingProcess.isRightContinuous ω
    have h2 := h'.isIncreasingProcess.isRightContinuous ω
    have hsub := h1.sub h2
    have hfun : ((fun t : ℝ≥0 ↦ A t ω) - fun t : ℝ≥0 ↦ A' t ω) =
        fun t : ℝ≥0 ↦ A t ω - A' t ω := by
      funext t
      rfl
    rw [hfun] at hsub
    simpa [B] using hsub
  obtain ⟨σ, hσloc, hσmart⟩ := h.isLocalMartingale.exists_localizing
  obtain ⟨τ, hτloc, hτmart⟩ := h'.isLocalMartingale.exists_localizing
  obtain ⟨α, hαloc, hαint⟩ := h.hasLocallyIntegrableLimit
  obtain ⟨β, hβloc, hβint⟩ := h'.hasLocallyIntegrableLimit
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    min (min (σ n ω) (τ n ω)) (min (α n ω) (β n ω))
  have hρloc : IsLocalizingSequence 𝓕 ρ P :=
    (hσloc.min hτloc).min (hαloc.min hβloc)
  have hρσ : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ σ n ω :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦ le_trans (min_le_left _ _)
      (min_le_left _ _)
  have hρτ : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ τ n ω :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦ le_trans (min_le_left _ _)
      (min_le_right _ _)
  have hρα : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ α n ω :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦ le_trans (min_le_right _ _)
      (min_le_left _ _)
  have hρβ : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ β n ω :=
    fun n ↦ Filter.Eventually.of_forall fun ω ↦ le_trans (min_le_right _ _)
      (min_le_right _ _)
  have hρstop : ∀ n, IsStoppingTime 𝓕 (ρ n) := hρloc.isStoppingTime
  have hzero_n : ∀ n, ∀ᵐ ω ∂P, ∀ t, stoppedProcess B (ρ n) t ω = 0 := by
    intro n
    have hMρ : Martingale (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P :=
      local_martingale_stopped_le h𝓕 h.isLocalMartingale.stronglyAdapted
        h.isRightContinuous hσmart hρstop hρσ n
    have hM'ρ : Martingale (fun t ω ↦ stoppedProcess M' (ρ n) t ω - M' 0 ω) 𝓕 P :=
      local_martingale_stopped_le h𝓕 h'.isLocalMartingale.stronglyAdapted
        h'.isRightContinuous hτmart hρstop hρτ n
    have hDpred : IsStronglyPredictable 𝓕 (stoppedProcess B (ρ n)) :=
      isStronglyPredictable_stoppedProcess hBpred (hρstop n)
    have hDstrong : StronglyAdapted 𝓕 (stoppedProcess B (ρ n)) := hDpred.stronglyAdapted
    have hEq_t : ∀ t : ℝ≥0, stoppedProcess B (ρ n) t =ᵐ[P]
        fun ω ↦ (stoppedProcess M' (ρ n) t ω - M' 0 ω) -
          (stoppedProcess M (ρ n) t ω - M 0 ω) := by
      intro t
      filter_upwards [hB_eq] with ω hω
      have hstop_eq : stoppedProcess B (ρ n) t ω =
          stoppedProcess M' (ρ n) t ω - stoppedProcess M (ρ n) t ω := by
        simp only [stoppedProcess]
        rw [hω ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)]
      have hc : M' 0 ω - M 0 ω = 0 := by
        have h0 := hω 0
        have hb := hB0 ω
        simp only [B] at h0 hb
        linarith
      have hc0 : M' 0 ω = M 0 ω := by linarith
      rw [hstop_eq, hc0]
      ring
    have hDmart : Martingale (stoppedProcess B (ρ n)) 𝓕 P :=
      (hM'ρ.sub hMρ).congr hDstrong (fun t ↦ (hEq_t t).symm)
    have hDrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess B (ρ n) t ω := by
      filter_upwards [Filter.Eventually.of_forall hBrc] with ω hω
      exact isRightContinuous_stoppedProcess' hω (ρ n)
    have hintA : HasIntegrableLimit P (stoppedProcess A (ρ n)) :=
      hasIntegrableLimit_stoppedProcess_mono h.isIncreasingProcess (hρα n) (hαint n)
    have hintA' : HasIntegrableLimit P (stoppedProcess A' (ρ n)) :=
      hasIntegrableLimit_stoppedProcess_mono h'.isIncreasingProcess (hρβ n) (hβint n)
    have hDvar : ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ ∂P < ∞ := by
      have hconst : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ) =
          fun ω ↦ eVariationOn
            (fun t ↦ stoppedProcess A (ρ n) t ω - stoppedProcess A' (ρ n) t ω) Set.univ := by
        funext ω
        apply eVariationOn.congr
        intro t _
        simp only [B, stoppedProcess]
      rw [hconst]
      exact lintegral_eVariationOn_stopped_sub_lt_top h.isIncreasingProcess h'.isIncreasingProcess
        (hρstop n) hintA hintA'
    have hconst := ae_const_of_isStronglyPredictable h𝓕 hDmart hDrc hDvar hDpred
    filter_upwards [hconst] with ω hω t
    rw [hω t, stoppedProcess]
    simp [hB0]
  have hall : ∀ᵐ ω ∂P, ∀ n, ∀ t, stoppedProcess B (ρ n) t ω = 0 :=
    ae_all_iff.2 hzero_n
  have hBzero : ∀ᵐ ω ∂P, ∀ t, B t ω = 0 := by
    filter_upwards [hall, hρloc.tendsto_top] with ω hω htend
    intro t
    have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω :=
      htend.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hBt : stoppedProcess B (ρ N) t ω = B t ω :=
      stoppedProcess_eq_of_le (hN N le_rfl).le
    rw [← hBt]
    exact hω N t
  have hAeq : Indistinguishable P A A' := by
    filter_upwards [hBzero] with ω hω
    intro t
    have := hω t
    simp only [B] at this
    linarith
  have hMeq : Indistinguishable P M M' := by
    filter_upwards [h.indistinguishable, h'.indistinguishable, hAeq] with ω hω h'ω hAω
    intro t
    have h1 : X t ω = M t ω + A t ω := hω t
    have h2 : X t ω = M' t ω + A' t ω := h'ω t
    have h3 : A t ω = A' t ω := hAω t
    linarith
  exact ⟨hMeq, hAeq⟩

end Uniqueness

section CompensatorIff

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Indistinguishability passes to stopped processes. -/
private lemma indistinguishable_stoppedProcess {N M : ℝ≥0 → Ω → ℝ}
    (h : Indistinguishable P N M) (τ : Ω → WithTop ℝ≥0) :
    Indistinguishable P (stoppedProcess N τ) (stoppedProcess M τ) := by
  filter_upwards [h] with ω hω
  intro t
  simp only [stoppedProcess]
  rw [hω ((min (t : WithTop ℝ≥0) (τ ω)).untopA)]

/-- Indistinguishability passes to centered stopped processes. -/
private lemma indistinguishable_stoppedProcess_sub {N M : ℝ≥0 → Ω → ℝ}
    (h : Indistinguishable P N M) (τ : Ω → WithTop ℝ≥0) :
    Indistinguishable P (fun t ω ↦ stoppedProcess N τ t ω - N 0 ω)
      (fun t ω ↦ stoppedProcess M τ t ω - M 0 ω) := by
  filter_upwards [h] with ω hω
  intro t
  simp only [stoppedProcess]
  rw [hω ((min (t : WithTop ℝ≥0) (τ ω)).untopA), hω 0]

/-- [kallenberg2021], after Theorem 10.5: for an adapted process `X`, the process `A` of a
decomposition `X = M + A` is a compensator of `X`, and conversely. -/
theorem isCompensator_iff_exists_isDoobMeyerDecomposition (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    IsCompensator 𝓕 P X A ↔ ∃ M : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A := by
  constructor
  · rintro hcomp
    refine ⟨fun t ω ↦ X t ω - A t ω, ?_⟩
    refine
      { isLocalMartingale := hcomp.isLocalMartingale
        isRightContinuous := ?_
        isIncreasingProcess := hcomp.isIncreasingProcess
        hasLocallyIntegrableLimit := hcomp.hasLocallyIntegrableLimit
        isPredictable := hcomp.isPredictable
        indistinguishable := ?_ }
    · filter_upwards [hcomp.isRightContinuous] with ω hω
      have hA := hcomp.isIncreasingProcess.isRightContinuous ω
      have hsub := hω.sub hA
      have hfun : ((fun t : ℝ≥0 ↦ X t ω) - fun t : ℝ≥0 ↦ A t ω) =
          fun t : ℝ≥0 ↦ X t ω - A t ω := by
        funext t
        rfl
      rwa [hfun] at hsub
    · filter_upwards with ω t
      ring
  · rintro ⟨M, hM⟩
    have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := by
      filter_upwards [hM.isRightContinuous, hM.indistinguishable] with ω hMrc hind
      have hA := hM.isIncreasingProcess.isRightContinuous ω
      have hsum := hMrc.add hA
      have hfun : ((fun t : ℝ≥0 ↦ M t ω) + fun t : ℝ≥0 ↦ A t ω) =
          fun t : ℝ≥0 ↦ X t ω := by
        funext t
        rw [Pi.add_apply]
        exact (hind t).symm
      rwa [hfun] at hsum
    let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - A t ω
    have hNM : Indistinguishable P N M := by
      filter_upwards [hM.indistinguishable] with ω hω
      intro t
      have := hω t
      change X t ω - A t ω = M t ω
      linarith
    have hNstrong : StronglyAdapted 𝓕 N :=
      (stronglyAdapted_of_adapted hX).sub hM.isPredictable.stronglyAdapted
    have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := by
      filter_upwards [hXrc] with ω hXω
      have hA := hM.isIncreasingProcess.isRightContinuous ω
      have hsub := hXω.sub hA
      have hfun : ((fun t : ℝ≥0 ↦ X t ω) - fun t : ℝ≥0 ↦ A t ω) =
          fun t : ℝ≥0 ↦ X t ω - A t ω := by
        funext t
        rfl
      rwa [hfun] at hsub
    have hNlocal : IsLocalMartingale 𝓕 P N := by
      obtain ⟨σ, hσloc, hσmart⟩ := hM.isLocalMartingale.exists_localizing
      refine ⟨hNstrong, σ, hσloc, fun n ↦ ?_⟩
      have hM_n := hσmart n
      have hconstN : StronglyAdapted 𝓕 (fun _ ω ↦ N 0 ω) := by
        intro t
        exact (hNstrong 0).mono (𝓕.mono zero_le)
      have hTargetStrong : StronglyAdapted 𝓕
          (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) :=
        (stronglyAdapted_stoppedProcess_of_complete h𝓕 hNstrong hNrc (hσloc.isStoppingTime n)).sub
          hconstN
      have hEq_t : ∀ t : ℝ≥0,
          (fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω) t =ᵐ[P]
            (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) t := by
        intro t
        filter_upwards [indistinguishable_stoppedProcess_sub hNM (σ n)] with ω hω
        exact (hω t).symm
      exact hM_n.congr hTargetStrong hEq_t
    exact
      { isIncreasingProcess := hM.isIncreasingProcess
        hasLocallyIntegrableLimit := hM.hasLocallyIntegrableLimit
        isPredictable := hM.isPredictable
        isLocalMartingale := hNlocal
        isRightContinuous := hXrc }

end CompensatorIff

section ClassDDecomp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Reindexing preserves uniform integrability. -/
private lemma uniformIntegrable_comp {ι κ : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) (φ : κ → ι) :
    UniformIntegrable (fun k ↦ f (φ k)) 1 P := by
  obtain ⟨hunif, C, hC⟩ := hf
  refine ⟨?_, C, fun k ↦ hC (φ k)⟩
  rw [unifIntegrable_iff] at hunif ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hunif ε hε
  exact ⟨δ, hδ, fun k s hs ↦ h (φ k) s hs⟩

/-- A martingale is a local martingale. -/
private lemma martingale_isLocalMartingale {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) :
    IsLocalMartingale 𝓕 P M := by
  refine ⟨hM.stronglyAdapted, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  have hconst : Martingale (fun (_ : ℝ≥0) (ω : Ω) ↦ M 0 ω) 𝓕 P :=
    martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) (hM.integrable 0)
  have hsub : Martingale (fun t ω ↦ M t ω - M 0 ω) 𝓕 P := hM.sub hconst
  simpa [stoppedProcess_const_top] using hsub

/-- Stopping a process of class (D) at a stopping time preserves class (D). -/
private lemma isClassD_stoppedProcess {X : ℝ≥0 → Ω → ℝ} (hX : IsClassD 𝓕 P X)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsClassD 𝓕 P (stoppedProcess X σ) := by
  classical
  let Φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun p ↦ ((min (p.1 : WithTop ℝ≥0) (σ p.2)).untopA, p.2)
  have hΦ : Measurable Φ := by
    have h1 : Measurable fun p : ℝ≥0 × Ω ↦ (p.1 : WithTop ℝ≥0) :=
      WithTop.measurable_coe.comp measurable_fst
    have h2 : Measurable fun p : ℝ≥0 × Ω ↦ σ p.2 :=
      hσ.measurable'.comp measurable_snd
    have hm : Measurable fun p : ℝ≥0 × Ω ↦ min (p.1 : WithTop ℝ≥0) (σ p.2) :=
      h1.min h2
    exact hm.untopA.prodMk measurable_snd
  have hmeas : Measurable (Function.uncurry (stoppedProcess X σ)) := by
    have hcomp : Function.uncurry (stoppedProcess X σ) = Function.uncurry X ∘ Φ := by
      funext p
      rfl
    rw [hcomp]
    exact hX.measurable.comp hΦ
  let ι := {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)}
  let φ : ι → ι := fun θ ↦
    ⟨fun ω ↦ (min ((θ.1 ω : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA, by
      have hEq : (fun ω ↦
          (((min ((θ.1 ω : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : WithTop ℝ≥0)) =
          fun ω ↦ min ((θ.1 ω : ℝ≥0) : WithTop ℝ≥0) (σ ω) := by
        funext ω
        have hne : min ((θ.1 ω : ℝ≥0) : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
        rw [WithTop.untopA_eq_untop hne]
        exact WithTop.coe_untop _ hne
      rw [hEq]
      exact θ.2.min hσ⟩
  have hUI : UniformIntegrable
      (fun θ : ι ↦ fun ω ↦ X ((φ θ).1 ω) ω) 1 P :=
    uniformIntegrable_comp hX.uniformIntegrable φ
  refine ⟨hmeas, ?_⟩
  refine hUI.ae_eq fun θ ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  rfl

/-- [kallenberg2021], Lemma 10.7, in the form of the class (D) case of Theorem 10.5, keeping the
martingale and the natural increasing process for gluing. -/
private lemma exists_martingale_and_decomposition_of_isClassD
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (hD : IsClassD 𝓕 P X) :
    ∃ M A : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ IsNatural 𝓕 P A ∧
      IsDoobMeyerDecomposition 𝓕 P X M A := by
  obtain ⟨M, A, hM_mart, _hM_ui, hM_cad, hA_nat, hX_ind⟩ :=
    exists_martingale_add_isNatural h𝓕 hX hrc hD
  refine ⟨M, A, hM_mart, hA_nat, ?_⟩
  refine
    { isLocalMartingale := martingale_isLocalMartingale hM_mart
      isRightContinuous := Filter.Eventually.of_forall fun ω ↦ (hM_cad ω).isRightContinuous
      isIncreasingProcess := hA_nat.isIncreasingProcess
      hasLocallyIntegrableLimit := ?_
      isPredictable := h1010 A hA_nat
      indistinguishable := hX_ind }
  refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  simpa [stoppedProcess_const_top] using hA_nat.hasIntegrableLimit

end ClassDDecomp

section LocalDecomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Indistinguishability preserves the local sub-martingale property. -/
private lemma isLocalSubmartingale_of_indistinguishable
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hYad : Adapted 𝓕 Y) (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    (hXY : Indistinguishable P X Y) : IsLocalSubmartingale 𝓕 P Y := by
  obtain ⟨σ, hσloc, hσsub⟩ := hX.exists_localizing
  have hYstrong : StronglyAdapted 𝓕 Y := stronglyAdapted_of_adapted hYad
  refine ⟨hYad, ⟨σ, hσloc, fun n ↦ ?_⟩⟩
  have hprog : IsProgressive 𝓕 Y := isProgressive_of_adapted_isRightContinuous' hYad hYrc
  have hstopStrong : StronglyAdapted 𝓕 (stoppedProcess Y (σ n)) :=
    (hprog.isStronglyProgressive.stoppedProcess (hσloc.isStoppingTime n)).stronglyAdapted
  have hconst : StronglyAdapted 𝓕 (fun _ ω ↦ Y 0 ω) := by
    intro t
    exact (hYstrong 0).mono (𝓕.mono zero_le)
  have hTargetStrong : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess Y (σ n) t ω - Y 0 ω) := hstopStrong.sub hconst
  refine (hσsub n).congr hTargetStrong ?_
  intro t
  filter_upwards [hXY] with ω hω
  simp only [stoppedProcess]
  rw [hω ((min (t : WithTop ℝ≥0) (σ n ω)).untopA), hω 0]

/-- Stopping an increasing process at a stopping time gives an increasing process. -/
private lemma isIncreasingProcess_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    IsIncreasingProcess 𝓕 (stoppedProcess A ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hprog : IsProgressive 𝓕 (stoppedProcess A ρ) :=
      ((isProgressive_of_adapted_isRightContinuous' hA.adapted hA.isRightContinuous).isStronglyProgressive.stoppedProcess hρ).isProgressive
    exact hprog.adapted
  · intro ω
    simp [stoppedProcess, hA.zero ω]
  · intro ω s t hst
    exact hA.mono ω (untopA_min_mono hst (ρ ω))
  · intro ω
    exact isRightContinuous_stoppedProcess' (hA.isRightContinuous ω) ρ

/-- A stopped increasing process is pointwise bounded by the original process. -/
private lemma stoppedProcess_le_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0) :
    ∀ t ω, stoppedProcess A ρ t ω ≤ A t ω := by
  intro t ω
  exact hA.mono ω (untopA_min_le t (ρ ω))

/-- An increasing process with an integrable terminal value is a sub-martingale. -/
private lemma submartingale_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    Submartingale A 𝓕 P := by
  have hStrong : StronglyAdapted 𝓕 A := stronglyAdapted_of_adapted hA.adapted
  have hnonneg : ∀ t ω, 0 ≤ A t ω := by
    intro t ω
    simpa [hA.zero ω] using hA.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
  have hint_t : ∀ t, Integrable (A t) P := by
    intro t
    have hmeas : AEStronglyMeasurable (A t) P :=
      ((hStrong t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
    have hlint : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂P < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hint
      exact le_iSup (fun s ↦ ENNReal.ofReal (A s ω)) t
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall fun ω ↦ hnonneg t ω)).mp hlint.ne
  refine ⟨hStrong, fun s t hst ↦ ?_, hint_t⟩
  have hcond : P[A s | 𝓕 s] = A s :=
    condExp_of_stronglyMeasurable (𝓕.le s) (hStrong s) (hint_t s)
  have hmono : P[A s | 𝓕 s] ≤ᵐ[P] P[A t | 𝓕 s] :=
    condExp_mono (hint_t s) (hint_t t)
      (Filter.Eventually.of_forall fun ω ↦ hA.mono ω hst)
  rwa [hcond] at hmono

/-- Integrability of the terminal value is preserved by indistinguishability. -/
private lemma hasIntegrableLimit_congr_ae {A B : ℝ≥0 → Ω → ℝ}
    (h : Indistinguishable P A B) : HasIntegrableLimit P A ↔ HasIntegrableLimit P B := by
  unfold HasIntegrableLimit
  have hterm : ∀ᵐ ω ∂P, terminalValue A ω = terminalValue B ω := by
    filter_upwards [h] with ω hω
    exact iSup_congr fun t ↦ by rw [hω t]
  rw [lintegral_congr_ae hterm]

/-- Indistinguishability of two decompositions with the same first three arguments transfers the
`X` argument. -/
private lemma doobMeyerDecomposition_of_indistinguishable {X X' M A : ℝ≥0 → Ω → ℝ}
    (h : IsDoobMeyerDecomposition 𝓕 P X M A) (hXX' : Indistinguishable P X' X) :
    IsDoobMeyerDecomposition 𝓕 P X' M A :=
  { h with indistinguishable := hXX'.trans h.indistinguishable }

/-- Stopping a stopped centered process at a smaller stopping time keeps the same stopped process.
-/
private lemma stoppedProcess_stoppedProcess_sub_eq {V : ℝ≥0 → Ω → ℝ} {b : Ω → ℝ}
    {τ ρ : Ω → WithTop ℝ≥0} (hle : ∀ ω, ρ ω ≤ τ ω) :
    stoppedProcess (fun t ω ↦ stoppedProcess V τ t ω - b ω) ρ =
      fun t ω ↦ stoppedProcess V ρ t ω - b ω := by
  funext t ω
  have hmin_fin : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hcoe : (((min (t : WithTop ℝ≥0) (ρ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) =
      min (t : WithTop ℝ≥0) (ρ ω) := by
    rw [WithTop.untopA_eq_untop hmin_fin]
    exact WithTop.coe_untop _ hmin_fin
  have hmin : min (min (t : WithTop ℝ≥0) (ρ ω)) (τ ω) =
      min (t : WithTop ℝ≥0) (ρ ω) := by
    rw [min_eq_left]
    exact le_trans (min_le_right _ _) (hle ω)
  simp only [stoppedProcess]
  rw [hcoe, hmin]

/-- Glue an increasing sequence of stopped increasing processes into one increasing predictable
process. -/
private lemma glue_increasing
    (h𝓕 : 𝓕.IsCompleteFor P)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσloc : IsLocalizingSequence 𝓕 σ P)
    {A : ℕ → ℝ≥0 → Ω → ℝ}
    (hAinc : ∀ n, IsIncreasingProcess 𝓕 (A n))
    (hApred : ∀ n, IsStronglyPredictable 𝓕 (A n))
    (hAstop : ∀ n, stoppedProcess (A n) (σ n) = A n)
    (hAstab : ∀ n, Indistinguishable P (A n) (stoppedProcess (A (n + 1)) (σ n)))
    (hAint : ∀ n, HasIntegrableLimit P (A n)) :
    ∃ Abar : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 Abar ∧ IsStronglyPredictable 𝓕 Abar ∧
      (∀ n, HasIntegrableLimit P (stoppedProcess Abar (σ n))) ∧
      (∀ n, Indistinguishable P (stoppedProcess Abar (σ n)) (A n)) := by
  classical
  let A0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ⨆ n, A n t ω
  have hA0pred : IsStronglyPredictable 𝓕 A0 := isStronglyPredictable_iSup hApred
  have hA0ad : Adapted 𝓕 A0 := fun t ↦ (hA0pred.stronglyAdapted t).measurable
  have hgood : ∀ᵐ ω ∂P,
      Monotone (fun n ↦ σ n ω) ∧ Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) ∧
      (∀ n t, A n t ω = stoppedProcess (A (n + 1)) (σ n) t ω) := by
    filter_upwards [hσloc.mono, hσloc.tendsto_top, ae_all_iff.2 hAstab] with ω hm ht hr
    exact ⟨hm, ht, hr⟩
  have hgood_props : ∀ᵐ ω ∂P,
      (A0 0 ω = 0) ∧
      (∀ n t, A n t ω ≤ A (n + 1) t ω) ∧
      (∀ n m, n ≤ m → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ n ω → A n s ω = A m s ω) ∧
      (∀ n : ℕ, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ n ω → A0 s ω = A n s ω) ∧
      Monotone (fun t : ℝ≥0 ↦ A0 t ω) ∧
      IsRightContinuous (fun t : ℝ≥0 ↦ A0 t ω) ∧
      (∀ n t, stoppedProcess A0 (σ n) t ω = A n t ω) := by
    filter_upwards [hgood] with ω hgoodω
    rcases hgoodω with ⟨hmonoσ, htend, hrel⟩
    have hconst_on : ∀ n m, n ≤ m → ∀ s : ℝ≥0,
        (s : WithTop ℝ≥0) ≤ σ n ω → A n s ω = A m s ω := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base => intro s _; rfl
      | succ m hnm ih =>
          intro s hs
          have hsm : (s : WithTop ℝ≥0) ≤ σ m ω := hs.trans (hmonoσ hnm)
          have h1 := ih s hs
          have h2 : A m s ω = A (m + 1) s ω := by
            rw [hrel m s]
            exact stoppedProcess_eq_of_le hsm
          exact h1.trans h2
    have hmono_n : ∀ n t, A n t ω ≤ A (n + 1) t ω := by
      intro n t
      by_cases ht : (t : WithTop ℝ≥0) ≤ σ n ω
      · have h := hrel n t
        rw [h]
        exact (stoppedProcess_eq_of_le ht).le
      · have hlt : σ n ω < (t : WithTop ℝ≥0) := lt_of_not_ge ht
        have hσne : σ n ω ≠ ⊤ := ne_top_of_lt (lt_trans hlt (WithTop.coe_lt_top t))
        let c : ℝ≥0 := (σ n ω).untopA
        have hc_coe : (c : WithTop ℝ≥0) = σ n ω := by
          change (((σ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ n ω
          rw [WithTop.untopA_eq_untop hσne]
          exact WithTop.coe_untop _ hσne
        have hc_lt : c < t := WithTop.coe_lt_coe.1 (hc_coe.symm ▸ hlt)
        have hAn_t : A n t ω = A n c ω := by
          calc
            A n t ω = stoppedProcess (A n) (σ n) t ω := by rw [hAstop n]
            _ = A n (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω := rfl
            _ = A n (σ n ω).untopA ω := by rw [min_eq_right hlt.le]
        have hAn_c : A n c ω = A (n + 1) c ω :=
          hconst_on n (n + 1) (Nat.le_succ n) c (by rw [hc_coe])
        have hmono_next : A (n + 1) c ω ≤ A (n + 1) t ω :=
          (hAinc (n + 1)).mono ω hc_lt.le
        exact hAn_t.le.trans (hAn_c.le.trans hmono_next)
    have hmono_n_all : ∀ m n, m ≤ n → ∀ t, A m t ω ≤ A n t ω := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => intro t; rfl
      | succ n hmn ih =>
          intro t
          exact (ih t).trans (hmono_n n t)
    have hbdd_t : ∀ t : ℝ≥0, BddAbove (Set.range fun n ↦ A n t ω) := by
      intro t
      have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < σ n ω :=
        htend.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
      have hNt : (t : WithTop ℝ≥0) < σ N ω := hN N le_rfl
      refine ⟨A N t ω, ?_⟩
      rintro x ⟨n, rfl⟩
      by_cases hNn : N ≤ n
      · have hs : (t : WithTop ℝ≥0) ≤ σ N ω := hNt.le
        exact (hconst_on N n hNn t hs).ge
      · exact hmono_n_all n N (le_of_not_ge hNn) t
    have hsup_eq : ∀ n : ℕ, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ n ω → A0 s ω = A n s ω := by
      intro n s hs
      apply le_antisymm
      · apply ciSup_le
        intro m
        by_cases hnm : n ≤ m
        · rw [hconst_on n m hnm s hs]
        · have hmn : m ≤ n := le_of_not_ge hnm
          exact hmono_n_all m n hmn s
      · exact le_ciSup (hbdd_t s) n
    have hA0_zero : A0 0 ω = 0 := by
      change (⨆ n, A n 0 ω) = 0
      have hfun : (fun n ↦ A n 0 ω) = fun _ ↦ (0 : ℝ) :=
        funext fun n ↦ (hAinc n).zero ω
      simp [hfun]
    have hA0_mono : Monotone fun t : ℝ≥0 ↦ A0 t ω := by
      intro s t hst
      change (⨆ n, A n s ω) ≤ (⨆ m, A m t ω)
      apply ciSup_le
      intro n
      exact le_trans ((hAinc n).mono ω hst) (le_ciSup (hbdd_t t) n)
    have hA0_stop : ∀ n t, stoppedProcess A0 (σ n) t ω = A n t ω := by
      intro n t
      have hmin_fin : min (t : WithTop ℝ≥0) (σ n ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      have hcoe : (((min (t : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) =
          min (t : WithTop ℝ≥0) (σ n ω) := by
        rw [WithTop.untopA_eq_untop hmin_fin]
        exact WithTop.coe_untop _ hmin_fin
      have hsle : (((min (t : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω := by
        rw [hcoe]
        exact min_le_right _ _
      change A0 (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω = A n t ω
      rw [hsup_eq n ((min (t : WithTop ℝ≥0) (σ n ω)).untopA) hsle]
      have hstop_eq : A n ((min (t : WithTop ℝ≥0) (σ n ω)).untopA) ω =
          stoppedProcess (A n) (σ n) t ω := rfl
      rw [hstop_eq, hAstop n]
    have hA0_rc : IsRightContinuous fun t : ℝ≥0 ↦ A0 t ω := by
      intro t
      have hev : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < σ n ω :=
        htend.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
      have hNt : (t : WithTop ℝ≥0) < σ N ω := hN N le_rfl
      have htN : (t : WithTop ℝ≥0) ≤ σ N ω := hNt.le
      have hA0t : A0 t ω = A N t ω := hsup_eq N t htN
      change Tendsto (fun s : ℝ≥0 => A0 s ω) (𝓝[>] t) (𝓝 (A0 t ω))
      rw [hA0t]
      by_cases htop : σ N ω = ⊤
      · have heq_all : (fun s : ℝ≥0 ↦ A0 s ω) = fun s ↦ A N s ω := by
          funext s
          exact hsup_eq N s (by rw [htop]; exact le_top)
        have heq_all' : (fun s : ℝ≥0 ↦ A N s ω) =ᶠ[𝓝[>] t] fun s ↦ A0 s ω :=
          Filter.Eventually.of_forall fun s ↦ (congrFun heq_all s).symm
        exact (((hAinc N).isRightContinuous ω t).congr' heq_all')
      · have hσne : σ N ω ≠ ⊤ := htop
        let c : ℝ≥0 := (σ N ω).untopA
        have hc_coe : (c : WithTop ℝ≥0) = σ N ω := by
          change (((σ N ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ N ω
          rw [WithTop.untopA_eq_untop hσne]
          exact WithTop.coe_untop _ hσne
        have htc : t < c := WithTop.coe_lt_coe.1 (hc_coe.symm ▸ hNt)
        have heq_event : (fun s : ℝ≥0 ↦ A0 s ω) =ᶠ[𝓝[>] t] fun s ↦ A N s ω := by
          filter_upwards [Ioo_mem_nhdsGT htc] with s hs
          have hsle : (s : WithTop ℝ≥0) ≤ σ N ω := by
            rw [← hc_coe]
            exact WithTop.coe_le_coe.2 (le_of_lt hs.2)
          exact hsup_eq N s hsle
        exact (((hAinc N).isRightContinuous ω t).congr' heq_event.symm)
    exact ⟨hA0_zero, hmono_n, hconst_on, hsup_eq, hA0_mono, hA0_rc, hA0_stop⟩
  have hA0_rc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A0 t ω := by
    filter_upwards [hgood_props] with ω hω
    exact hω.2.2.2.2.2.1
  have hA0_good : ∀ᵐ ω ∂P, A0 0 ω = 0 ∧ Monotone fun t ↦ A0 t ω := by
    filter_upwards [hgood_props] with ω hω
    exact ⟨hω.1, hω.2.2.2.2.1⟩
  have hA0_stop_ae : ∀ n, Indistinguishable P (stoppedProcess A0 (σ n)) (A n) := by
    intro n
    filter_upwards [hgood_props] with ω hω
    intro t
    exact hω.2.2.2.2.2.2 n t
  obtain ⟨⟨Y, hYad, hYrc, hYeq⟩, hsecond⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 hA0ad hA0_rc_ae
  obtain ⟨Abar, hAbar_inc, hA0_Abar⟩ := hsecond hA0_good
  have hAbar_pred : IsStronglyPredictable 𝓕 Abar :=
    isStronglyPredictable_of_indistinguishable' h𝓕 hA0pred hA0_Abar.symm
      hAbar_inc.isRightContinuous
  have hstop_ae : ∀ n, Indistinguishable P (stoppedProcess Abar (σ n)) (A n) := by
    intro n
    have h1 : Indistinguishable P (stoppedProcess A0 (σ n)) (stoppedProcess Abar (σ n)) :=
      indistinguishable_stoppedProcess hA0_Abar (σ n)
    exact h1.symm.trans (hA0_stop_ae n)
  have hint_stop : ∀ n, HasIntegrableLimit P (stoppedProcess Abar (σ n)) := by
    intro n
    exact (hasIntegrableLimit_congr_ae (hstop_ae n)).mpr (hAint n)
  exact ⟨Abar, hAbar_inc, hAbar_pred, hint_stop, hstop_ae⟩

/-- [kallenberg2021], Theorem 10.5, the local existence direction, assuming Lemma 10.10 via `h1010`.
-/
private lemma exists_isDoobMeyerDecomposition_of_isLocalSubmartingale
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A := by
  classical
  obtain ⟨⟨Y, hYad, hYrc, hXY⟩, _⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 hX.adapted hrc
  have hYloc : IsLocalSubmartingale 𝓕 P Y :=
    isLocalSubmartingale_of_indistinguishable hX hYad hYrc hXY
  obtain ⟨ρ, hρloc, hρsub⟩ := hYloc.exists_localizing
  obtain ⟨τ, hτloc, hτD⟩ := isLocallyClassD_of_isLocalSubmartingale hYloc hYrc
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (ρ n ω) (τ n ω)
  have hσloc : IsLocalizingSequence 𝓕 σ P := hρloc.min hτloc
  have hσ_ρ : ∀ n ω, σ n ω ≤ ρ n ω := fun n ω ↦ min_le_left _ _
  have hσ_τ : ∀ n ω, σ n ω ≤ τ n ω := fun n ω ↦ min_le_right _ _
  have hσstop : ∀ n, IsStoppingTime 𝓕 (σ n) := hσloc.isStoppingTime
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess Y (σ n) t ω - Y 0 ω
  have hZsub : ∀ n, Submartingale (Z n) 𝓕 P := by
    intro n
    have hrcSub : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
        stoppedProcess Y (ρ n) t ω - Y 0 ω := by
      filter_upwards with ω
      have h1 : IsRightContinuous fun t : ℝ≥0 ↦ stoppedProcess Y (ρ n) t ω :=
        isRightContinuous_stoppedProcess' (hYrc ω) (ρ n)
      have h2 : IsRightContinuous fun _ : ℝ≥0 ↦ Y 0 ω := IsRightContinuous.const
      have hsub := h1.sub h2
      have hfun : ((fun t : ℝ≥0 ↦ stoppedProcess Y (ρ n) t ω) - fun _ : ℝ≥0 ↦ Y 0 ω) =
          fun t : ℝ≥0 ↦ stoppedProcess Y (ρ n) t ω - Y 0 ω := by
        funext t
        rfl
      rwa [hfun] at hsub
    have hsub0 := submartingale_stoppedProcess h𝓕 (hρsub n) hrcSub (hσstop n)
    have hEq := stoppedProcess_stoppedProcess_sub_eq (V := Y) (b := fun ω ↦ Y 0 ω)
      (τ := ρ n) (ρ := σ n) (hσ_ρ n)
    rw [hEq] at hsub0
    simpa [Z] using hsub0
  have hZrc : ∀ n ω, IsRightContinuous fun t ↦ Z n t ω := by
    intro n ω
    have h1 : IsRightContinuous fun t : ℝ≥0 ↦ stoppedProcess Y (σ n) t ω :=
      isRightContinuous_stoppedProcess' (hYrc ω) (σ n)
    have h2 : IsRightContinuous fun _ : ℝ≥0 ↦ Y 0 ω := IsRightContinuous.const
    have hsub := h1.sub h2
    have hfun : ((fun t : ℝ≥0 ↦ stoppedProcess Y (σ n) t ω) - fun _ : ℝ≥0 ↦ Y 0 ω) =
        fun t : ℝ≥0 ↦ stoppedProcess Y (σ n) t ω - Y 0 ω := by
      funext t
      rfl
    rw [hfun] at hsub
    simpa [Z] using hsub
  have hZD : ∀ n, IsClassD 𝓕 P (Z n) := by
    intro n
    have h0 := isClassD_stoppedProcess (hτD n) (hσstop n)
    have hEq := stoppedProcess_stoppedProcess_sub_eq (V := Y) (b := fun ω ↦ Y 0 ω)
      (τ := τ n) (ρ := σ n) (hσ_τ n)
    rw [hEq] at h0
    simpa [Z] using h0
  have hStep : ∀ n, ∃ Mₙ Aₙ : ℝ≥0 → Ω → ℝ,
      Martingale Mₙ 𝓕 P ∧ IsNatural 𝓕 P Aₙ ∧
        IsDoobMeyerDecomposition 𝓕 P (Z n) Mₙ Aₙ := fun n ↦
    exists_martingale_and_decomposition_of_isClassD h𝓕 h1010 (hZsub n)
      (Filter.Eventually.of_forall (hZrc n)) (hZD n)
  choose M₀ A₀ hrest using hStep
  have hM₀_mart : ∀ n, Martingale (M₀ n) 𝓕 P := fun n ↦ (hrest n).1
  have hA₀_nat : ∀ n, IsNatural 𝓕 P (A₀ n) := fun n ↦ (hrest n).2.1
  have hDec₀ : ∀ n, IsDoobMeyerDecomposition 𝓕 P (Z n) (M₀ n) (A₀ n) :=
    fun n ↦ (hrest n).2.2
  let M : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess (M₀ n) (σ n) t ω
  let A : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess (A₀ n) (σ n) t ω
  have hMn_mart : ∀ n, Martingale (M n) 𝓕 P := by
    intro n
    have h0 := martingale_stoppedProcess h𝓕 (hM₀_mart n) (hDec₀ n).isRightContinuous (hσstop n)
    simpa [M] using h0
  have hAn_inc : ∀ n, IsIncreasingProcess 𝓕 (A n) :=
    fun n ↦ isIncreasingProcess_stoppedProcess (hDec₀ n).isIncreasingProcess (hσstop n)
  have hAn_pred : ∀ n, IsStronglyPredictable 𝓕 (A n) :=
    fun n ↦ isStronglyPredictable_stoppedProcess (hDec₀ n).isPredictable (hσstop n)
  have hAn_int : ∀ n, HasIntegrableLimit P (A n) := by
    intro n
    have hle : ∀ t ω, stoppedProcess (A₀ n) (σ n) t ω ≤ A₀ n t ω :=
      stoppedProcess_le_of_isIncreasingProcess (hDec₀ n).isIncreasingProcess (σ n)
    have hlim := hasIntegrableLimit_of_le (hA₀_nat n).hasIntegrableLimit hle
    simpa [A] using hlim
  have hAn_stop : ∀ n, stoppedProcess (A n) (σ n) = A n := by
    intro n
    simp [A]
  have hDecStopped : ∀ n, IsDoobMeyerDecomposition 𝓕 P (Z n) (M n) (A n) := by
    intro n
    have hMloc : IsLocalMartingale 𝓕 P (M n) := martingale_isLocalMartingale (hMn_mart n)
    have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M n t ω := by
      filter_upwards [(hDec₀ n).isRightContinuous] with ω hω
      have h0 : IsRightContinuous fun t : ℝ≥0 ↦ stoppedProcess (M₀ n) (σ n) t ω :=
        isRightContinuous_stoppedProcess' hω (σ n)
      simpa [M] using h0
    have hZeq : Indistinguishable P (Z n) (fun t ω ↦ M n t ω + A n t ω) := by
      have hstop := indistinguishable_stoppedProcess (hDec₀ n).indistinguishable (σ n)
      have hZstop : Indistinguishable P (stoppedProcess (Z n) (σ n)) (Z n) := by
        have hEqfun : stoppedProcess (Z n) (σ n) = Z n := by
          have h := stoppedProcess_stoppedProcess_sub_eq (V := Y) (b := fun ω ↦ Y 0 ω)
            (τ := σ n) (ρ := σ n) (fun ω ↦ le_rfl)
          simpa [Z] using h
        rw [hEqfun]
      have hRHS : Indistinguishable P
          (stoppedProcess (fun t ω ↦ M₀ n t ω + A₀ n t ω) (σ n))
          (fun t ω ↦ M n t ω + A n t ω) := by
        filter_upwards with ω t
        rfl
      exact hZstop.symm.trans (hstop.trans hRHS)
    refine
      { isLocalMartingale := hMloc
        isRightContinuous := hMrc
        isIncreasingProcess := hAn_inc n
        hasLocallyIntegrableLimit := ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun k ↦ ?_⟩
        isPredictable := hAn_pred n
        indistinguishable := hZeq }
    simpa [stoppedProcess_const_top] using hAn_int n
  have hZrel : ∀ n, Indistinguishable P (stoppedProcess (Z (n + 1)) (σ n)) (Z n) := by
    intro n
    filter_upwards [hσloc.mono] with ω hmono
    intro t
    simp only [Z, stoppedProcess]
    have hle : σ n ω ≤ σ (n + 1) ω := hmono (Nat.le_succ n)
    have hmin_fin : min (t : WithTop ℝ≥0) (σ n ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    have hcoe : (((min (t : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (σ n ω) := by
      rw [WithTop.untopA_eq_untop hmin_fin]
      exact WithTop.coe_untop _ hmin_fin
    rw [hcoe]
    have hmin : min (min (t : WithTop ℝ≥0) (σ n ω)) (σ (n + 1) ω) =
        min (t : WithTop ℝ≥0) (σ n ω) := by
      rw [min_eq_left]
      exact le_trans (min_le_right _ _) hle
    rw [hmin]
  have hDecStoppedNext : ∀ n, IsDoobMeyerDecomposition 𝓕 P
      (stoppedProcess (Z (n + 1)) (σ n))
      (stoppedProcess (M (n + 1)) (σ n)) (stoppedProcess (A (n + 1)) (σ n)) := by
    intro n
    have hMloc : IsLocalMartingale 𝓕 P (stoppedProcess (M (n + 1)) (σ n)) := by
      exact martingale_isLocalMartingale
        (martingale_stoppedProcess h𝓕 (hMn_mart (n + 1))
          (hDecStopped (n + 1)).isRightContinuous (hσstop n))
    have hMrc : ∀ᵐ ω ∂P,
        IsRightContinuous fun t ↦ stoppedProcess (M (n + 1)) (σ n) t ω := by
      filter_upwards [(hDecStopped (n + 1)).isRightContinuous] with ω hω
      exact isRightContinuous_stoppedProcess' hω (σ n)
    have hAinc := isIncreasingProcess_stoppedProcess (hAn_inc (n + 1)) (hσstop n)
    have hint : HasIntegrableLimit P (stoppedProcess (A (n + 1)) (σ n)) := by
      have hle : ∀ t ω, stoppedProcess (A (n + 1)) (σ n) t ω ≤ A (n + 1) t ω :=
        stoppedProcess_le_of_isIncreasingProcess (hAn_inc (n + 1)) (σ n)
      exact hasIntegrableLimit_of_le (hAn_int (n + 1)) hle
    have hApred := isStronglyPredictable_stoppedProcess (hAn_pred (n + 1)) (hσstop n)
    have hZeq : Indistinguishable P (stoppedProcess (Z (n + 1)) (σ n))
        (fun t ω ↦ stoppedProcess (M (n + 1)) (σ n) t ω +
          stoppedProcess (A (n + 1)) (σ n) t ω) := by
      have hstop := indistinguishable_stoppedProcess (hDecStopped (n + 1)).indistinguishable (σ n)
      have hRHS : Indistinguishable P
          (stoppedProcess (fun t ω ↦ M (n + 1) t ω + A (n + 1) t ω) (σ n))
          (fun t ω ↦ stoppedProcess (M (n + 1)) (σ n) t ω +
            stoppedProcess (A (n + 1)) (σ n) t ω) := by
        filter_upwards with ω t
        rfl
      exact hstop.trans hRHS
    refine
      { isLocalMartingale := hMloc
        isRightContinuous := hMrc
        isIncreasingProcess := hAinc
        hasLocallyIntegrableLimit := ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun k ↦ ?_⟩
        isPredictable := hApred
        indistinguishable := hZeq }
    simpa [stoppedProcess_const_top] using hint
  have hAstab : ∀ n, Indistinguishable P (A n) (stoppedProcess (A (n + 1)) (σ n)) := by
    intro n
    have hnext := doobMeyerDecomposition_of_indistinguishable (hDecStoppedNext n) (hZrel n).symm
    exact (isDoobMeyerDecomposition_unique h𝓕 (hDecStopped n) hnext).2
  obtain ⟨Abar, hAbar_inc, hAbar_pred, hAbar_int_stop, hAbar_stop_An⟩ :=
    glue_increasing h𝓕 hσloc hAn_inc hAn_pred hAn_stop hAstab hAn_int
  let Mbar : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω - Abar t ω
  have hYstrong : StronglyAdapted 𝓕 Y := stronglyAdapted_of_adapted hYad
  have hMbarStrong : StronglyAdapted 𝓕 Mbar :=
    hYstrong.sub hAbar_pred.stronglyAdapted
  have hMbar_rc : ∀ ω, IsRightContinuous fun t ↦ Mbar t ω := by
    intro ω
    have h1 := hYrc ω
    have h2 := hAbar_inc.isRightContinuous ω
    have hsub := h1.sub h2
    have hfun : ((fun t : ℝ≥0 ↦ Y t ω) - fun t : ℝ≥0 ↦ Abar t ω) =
        fun t : ℝ≥0 ↦ Mbar t ω := by
      funext t
      rfl
    rwa [hfun] at hsub
  have hMbarloc : IsLocalMartingale 𝓕 P Mbar := by
    refine ⟨hMbarStrong, σ, hσloc, fun n ↦ ?_⟩
    have hconst : StronglyAdapted 𝓕 (fun _ ω ↦ Mbar 0 ω) := by
      intro t
      exact (hMbarStrong 0).mono (𝓕.mono zero_le)
    have hTargetStrong : StronglyAdapted 𝓕
        (fun t ω ↦ stoppedProcess Mbar (σ n) t ω - Mbar 0 ω) :=
      (stronglyAdapted_stoppedProcess_of_complete h𝓕 hMbarStrong
        (Filter.Eventually.of_forall hMbar_rc) (hσstop n)).sub hconst
    have hEq_n : Indistinguishable P
        (fun t ω ↦ stoppedProcess Mbar (σ n) t ω - Mbar 0 ω) (M n) := by
      have hMbar0 : ∀ ω, Mbar 0 ω = Y 0 ω := fun ω ↦ by simp [Mbar, hAbar_inc.zero ω]
      filter_upwards [hDecStopped n |>.indistinguishable, hAbar_stop_An n] with ω hZω hAω
      intro t
      have hstopM : stoppedProcess Mbar (σ n) t ω - Mbar 0 ω =
          (stoppedProcess Y (σ n) t ω - Y 0 ω) - stoppedProcess Abar (σ n) t ω := by
        rw [hMbar0 ω]
        simp only [Mbar, stoppedProcess]
        ring
      have hZ't : stoppedProcess Y (σ n) t ω - Y 0 ω = M n t ω + A n t ω := hZω t
      calc
        stoppedProcess Mbar (σ n) t ω - Mbar 0 ω
            = (stoppedProcess Y (σ n) t ω - Y 0 ω) - stoppedProcess Abar (σ n) t ω := hstopM
        _ = (M n t ω + A n t ω) - A n t ω := by rw [hZ't, hAω t]
        _ = M n t ω := by ring
    exact (hMn_mart n).congr hTargetStrong (fun t ↦ ((hEq_n.ae_eq_eval t).symm))
  have hDecY : IsDoobMeyerDecomposition 𝓕 P Y Mbar Abar := by
    refine
      { isLocalMartingale := hMbarloc
        isRightContinuous := Filter.Eventually.of_forall hMbar_rc
        isIncreasingProcess := hAbar_inc
        hasLocallyIntegrableLimit := ⟨σ, hσloc, hAbar_int_stop⟩
        isPredictable := hAbar_pred
        indistinguishable := ?_ }
    filter_upwards with ω t
    simp [Mbar]
  exact ⟨Mbar, Abar, doobMeyerDecomposition_of_indistinguishable hDecY hXY⟩

/-- [kallenberg2021], Theorem 10.5, the local sub-martingale direction from a decomposition. -/
private lemma isLocalSubmartingale_of_exists_isDoobMeyerDecomposition
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    {M A : ℝ≥0 → Ω → ℝ} (h : IsDoobMeyerDecomposition 𝓕 P X M A) :
    IsLocalSubmartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := by
  classical
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := by
    filter_upwards [h.isRightContinuous, h.indistinguishable] with ω hMrc hind
    have hA := h.isIncreasingProcess.isRightContinuous ω
    have hsum := hMrc.add hA
    have hfun : ((fun t : ℝ≥0 ↦ M t ω) + fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ X t ω := by
      funext t
      rw [Pi.add_apply]
      exact (hind t).symm
    rwa [hfun] at hsum
  obtain ⟨σ, hσloc, hσmart⟩ := h.isLocalMartingale.exists_localizing
  obtain ⟨α, hαloc, hαint⟩ := h.hasLocallyIntegrableLimit
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σ n ω) (α n ω)
  have hρloc : IsLocalizingSequence 𝓕 ρ P := hσloc.min hαloc
  have hρstop : ∀ n, IsStoppingTime 𝓕 (ρ n) := hρloc.isStoppingTime
  have hρσ : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ σ n ω :=
    fun _ ↦ Filter.Eventually.of_forall fun ω ↦ min_le_left _ _
  have hρα : ∀ n, ∀ᵐ ω ∂P, ρ n ω ≤ α n ω :=
    fun _ ↦ Filter.Eventually.of_forall fun ω ↦ min_le_right _ _
  have hXstrong : StronglyAdapted 𝓕 X := stronglyAdapted_of_adapted hX
  have hconstX : StronglyAdapted 𝓕 (fun _ ω ↦ X 0 ω) := by
    intro t
    exact (hXstrong 0).mono (𝓕.mono zero_le)
  refine ⟨⟨hX, ρ, hρloc, fun n ↦ ?_⟩, hXrc⟩
  have hMρ : Martingale (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P :=
    local_martingale_stopped_le h𝓕 h.isLocalMartingale.stronglyAdapted h.isRightContinuous
      hσmart hρstop hρσ n
  have hAincρ : IsIncreasingProcess 𝓕 (stoppedProcess A (ρ n)) :=
    isIncreasingProcess_stoppedProcess h.isIncreasingProcess (hρstop n)
  have hAintρ : HasIntegrableLimit P (stoppedProcess A (ρ n)) :=
    hasIntegrableLimit_stoppedProcess_mono h.isIncreasingProcess (hρα n) (hαint n)
  have hAsubρ : Submartingale (stoppedProcess A (ρ n)) 𝓕 P :=
    submartingale_of_isIncreasingProcess hAincρ hAintρ
  have hSum : Submartingale (fun t ω ↦ (stoppedProcess M (ρ n) t ω - M 0 ω) +
      stoppedProcess A (ρ n) t ω) 𝓕 P := hMρ.submartingale.add hAsubρ
  have hTargetStrong : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) :=
    (stronglyAdapted_stoppedProcess_of_complete h𝓕 hXstrong hXrc (hρstop n)).sub hconstX
  refine hSum.congr hTargetStrong ?_
  intro t
  filter_upwards [h.indistinguishable] with ω hω
  have hstopX : stoppedProcess X (ρ n) t ω =
      stoppedProcess (fun t ω ↦ M t ω + A t ω) (ρ n) t ω := by
    simp only [stoppedProcess]
    rw [hω ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)]
  have hstopSum : stoppedProcess (fun t ω ↦ M t ω + A t ω) (ρ n) t ω =
      stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω := by
    simp only [stoppedProcess]
  have hX0 : X 0 ω = M 0 ω + A 0 ω := hω 0
  have hA0 : A 0 ω = 0 := h.isIncreasingProcess.zero ω
  calc
    (stoppedProcess M (ρ n) t ω - M 0 ω) + stoppedProcess A (ρ n) t ω
        = (stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω) -
            (M 0 ω + A 0 ω) := by
          rw [hA0]
          ring
    _ = stoppedProcess X (ρ n) t ω - X 0 ω := by
          rw [← hstopSum, ← hstopX, hX0]

end LocalDecomposition

section DoobMeyerMain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.5, with Lemma 10.10 assumed via `h1010`: an adapted process is a
right-continuous local sub-martingale iff it is almost surely the sum of a right-continuous local
martingale and of a locally integrable, predictable increasing process. -/
theorem isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition_of_natural
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    (IsLocalSubmartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) ↔
      ∃ M A : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A := by
  constructor
  · rintro ⟨hsub, hrc⟩
    exact exists_isDoobMeyerDecomposition_of_isLocalSubmartingale h𝓕 h1010 hsub hrc
  · rintro ⟨M, A, hdec⟩
    exact isLocalSubmartingale_of_exists_isDoobMeyerDecomposition h𝓕 hX hdec

/-- [kallenberg2021], after Theorem 10.5, with Lemma 10.10 assumed via `h1010`: a
right-continuous local sub-martingale has a compensator, and two compensators are
indistinguishable. -/
theorem exists_isCompensator_and_unique_of_natural
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    (∃ A : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A) ∧
      ∀ A A' : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A → IsCompensator 𝓕 P X A' →
        Indistinguishable P A A' := by
  have hmain := isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition_of_natural h𝓕 h1010 hX.adapted
  obtain ⟨M, A, hdec⟩ := hmain.mp ⟨hX, hrc⟩
  have hcomp : IsCompensator 𝓕 P X A :=
    (isCompensator_iff_exists_isDoobMeyerDecomposition h𝓕 hX.adapted).mpr ⟨M, hdec⟩
  refine ⟨⟨A, hcomp⟩, ?_⟩
  intro A A' hA hA'
  obtain ⟨M, hdecA⟩ :=
    (isCompensator_iff_exists_isDoobMeyerDecomposition h𝓕 hX.adapted).mp hA
  obtain ⟨M', hdecA'⟩ :=
    (isCompensator_iff_exists_isDoobMeyerDecomposition h𝓕 hX.adapted).mp hA'
  exact (isDoobMeyerDecomposition_unique h𝓕 hdecA hdecA').2

end DoobMeyerMain

section Final

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.5: an adapted process is a right-continuous local sub-martingale
iff it is almost surely the sum of a right-continuous local martingale and of a locally integrable,
predictable increasing process. -/
theorem isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) :
    (IsLocalSubmartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) ↔
      ∃ M A : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A :=
  isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition_of_natural h𝓕
    (fun _ ↦ isStronglyPredictable_of_isNatural h𝓕) hX

/-- [kallenberg2021], after Theorem 10.5: a right-continuous local sub-martingale has a compensator,
and two compensators are indistinguishable. -/
theorem exists_isCompensator_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale 𝓕 P X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    (∃ A : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A) ∧
      ∀ A A' : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A → IsCompensator 𝓕 P X A' → Indistinguishable P A A' :=
  exists_isCompensator_and_unique_of_natural h𝓕 (fun _ ↦ isStronglyPredictable_of_isNatural h𝓕) hX hrc

end Final

end Kallenberg.Internal.Compensator
