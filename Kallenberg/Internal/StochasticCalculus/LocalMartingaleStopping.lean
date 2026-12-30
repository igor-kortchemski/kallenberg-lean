/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Compensator.PredictableTimes

/-! # Auxiliary results ([kallenberg2021], 18.1: stopping and localization of local martingales)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.LocalMartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Stopped paths -/

section Paths

variable {Ω E : Type*}

/-- The finite time `min t c`, seen again in `WithTop ℝ≥0`. -/
theorem coe_untopA_min (t : ℝ≥0) (c : WithTop ℝ≥0) :
    (((min (t : WithTop ℝ≥0) c).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) c := by
  have h : min (t : WithTop ℝ≥0) c ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  rw [WithTop.untopA_eq_untop h]
  exact WithTop.coe_untop _ h

/-- The finite time `min t c` for a finite `c`. -/
theorem untopA_min_coe (t c : ℝ≥0) : (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min t c :=
  WithTop.coe_injective (by rw [coe_untopA_min, WithTop.coe_min])

/-- The finite time `min t ⊤` is `t`. -/
theorem untopA_min_top (t : ℝ≥0) : (min (t : WithTop ℝ≥0) ⊤).untopA = t :=
  WithTop.coe_injective (by rw [coe_untopA_min, min_top_right])

/-- A stopped process starts at the value of the process. -/
theorem stoppedProcess_zero_time (M : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedProcess M τ 0 ω = M 0 ω :=
  stoppedProcess_eq_of_le (by simp)

attribute [local simp] stoppedProcess_zero_time

/-- The value of a stopped process depends only on the value of the time at `ω`. -/
theorem stoppedProcess_congr_time {M : ℝ≥0 → Ω → E} {σ τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω = τ ω) (t : ℝ≥0) :
    stoppedProcess M σ t ω = stoppedProcess M τ t ω := by
  simp only [stoppedProcess, h]

/-- Stopping a right-continuous path gives a right-continuous path. -/
theorem isRightContinuous_stoppedProcess [TopologicalSpace E] {M : ℝ≥0 → Ω → E} {ω : Ω}
    (h : IsRightContinuous fun t ↦ M t ω) (τ : Ω → WithTop ℝ≥0) :
    IsRightContinuous fun t ↦ stoppedProcess M τ t ω := by
  simp only [stoppedProcess]
  cases τ ω with
  | top => simpa only [untopA_min_top] using h
  | coe c =>
    simp only [untopA_min_coe]
    intro a
    rcases lt_or_ge a c with hac | hca
    · refine (h a).congr_of_eventuallyEq ?_ (by rw [min_eq_left hac.le])
      filter_upwards [Ioo_mem_nhdsGT hac] with s hs
      rw [min_eq_left hs.2.le]
    · refine (continuousWithinAt_const (b := M c ω)).congr (fun s hs ↦ ?_) (by rw [min_eq_right hca])
      rw [min_eq_right (hca.trans (le_of_lt hs))]

/-- Stopping a continuous path gives a continuous path. -/
theorem continuous_stoppedProcess [TopologicalSpace E] {M : ℝ≥0 → Ω → E} {ω : Ω}
    (h : Continuous fun t ↦ M t ω) (τ : Ω → WithTop ℝ≥0) : Continuous fun t ↦ stoppedProcess M τ t ω := by
  simp only [stoppedProcess]
  cases τ ω with
  | top => simpa only [untopA_min_top] using h
  | coe c =>
    simp only [untopA_min_coe]
    exact h.comp (continuous_id.min continuous_const)

/-- Stopping preserves indistinguishability. -/
theorem indistinguishable_stoppedProcess {m : MeasurableSpace Ω} {P : Measure Ω} {X Y : ℝ≥0 → Ω → E}
    (h : Indistinguishable P X Y) (τ : Ω → WithTop ℝ≥0) :
    Indistinguishable P (stoppedProcess X τ) (stoppedProcess Y τ) := by
  filter_upwards [h] with ω hω t using hω _

end Paths

/-! ### Null sets and versions -/

section Null

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]

/-- For a complete filtration, a variable almost surely equal to a variable of `𝓕 t` is measurable
for `𝓕 t`. -/
theorem stronglyMeasurable_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} {f g : Ω → E}
    (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) : StronglyMeasurable[𝓕 t] g := by
  borelize E
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- For a complete filtration, an almost sure limit of variables of `𝓕 t` is measurable for `𝓕 t`.
-/
theorem stronglyMeasurable_of_tendsto_ae (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, StronglyMeasurable[𝓕 t] (f n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    StronglyMeasurable[𝓕 t] g := by
  classical
  let N : Set Ω := {ω | ¬ Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))}
  have hN : P N = 0 := ae_iff.1 h
  have hf' (n : ℕ) : StronglyMeasurable[𝓕 t] fun ω ↦ if ω ∈ N then g ω else f n ω := by
    refine stronglyMeasurable_of_ae_eq h𝓕 (hf n) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    simp [hω]
  refine @stronglyMeasurable_of_tendsto _ _ _ (𝓕 t) _ _ atTop _ _ _ _ hf' (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : ω ∈ N
  · simp only [hω, ite_true]
    exact tendsto_const_nhds
  · simpa [hω] using not_not.1 hω

/-- For a complete filtration, a process indistinguishable from an adapted process is adapted. -/
theorem stronglyAdapted_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (h : Indistinguishable P X Y) : StronglyAdapted 𝓕 Y :=
  fun t ↦ stronglyMeasurable_of_ae_eq h𝓕 (hX t) (h.ae_eq_eval t)

/-- For a complete filtration, an adapted process whose paths have almost surely a property `p`,
true for the path `0`, is indistinguishable from an adapted process whose paths all have this
property. -/
theorem exists_indistinguishable_of_ae [Zero E] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted 𝓕 X) {p : (ℝ≥0 → E) → Prop} (h0 : p fun _ ↦ 0) (h : ∀ᵐ ω ∂P, p fun t ↦ X t ω) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, p fun t ↦ Y t ω) ∧ Indistinguishable P X Y := by
  classical
  have hXY : Indistinguishable P X fun t ω ↦ if p fun s ↦ X s ω then X t ω else 0 := by
    filter_upwards [h] with ω hω t
    simp only [hω, ite_true]
  refine ⟨_, stronglyAdapted_of_indistinguishable h𝓕 hX hXY, fun ω ↦ ?_, hXY⟩
  by_cases hω : p fun s ↦ X s ω
  · simp only [hω, ite_true]
  · simpa only [hω, ite_false] using h0

/-- For a complete filtration, an adapted process with almost surely continuous paths is
indistinguishable from an adapted process with continuous paths for every `ω`. -/
theorem exists_continuous_indistinguishable [Zero E] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧ Indistinguishable P X Y :=
  exists_indistinguishable_of_ae h𝓕 hX (p := fun x ↦ Continuous x) continuous_const hc

/-- For a complete filtration, an adapted process with almost surely continuous paths which have
almost surely a property `p`, true for the path `0`, is indistinguishable from an adapted process
whose paths are continuous and have this property for every `ω`. Examples of `p`: value `0` at time
`0`, monotone, locally of finite variation. -/
theorem exists_continuous_indistinguishable_of_ae [Zero E] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {p : (ℝ≥0 → E) → Prop} (h0 : p fun _ ↦ 0)
    (h : ∀ᵐ ω ∂P, p fun t ↦ X t ω) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, (Continuous fun t ↦ Y t ω) ∧ p fun t ↦ Y t ω) ∧
      Indistinguishable P X Y :=
  exists_indistinguishable_of_ae h𝓕 hX (p := fun x ↦ Continuous x ∧ p x) ⟨continuous_const, h0⟩ (hc.and h)

end Null

section Congr

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- For a complete filtration, a version of a martingale is a martingale: no adaptedness is asked.
-/
theorem Martingale.congr_ae (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → E} (hM : Martingale M 𝓕 P)
    (h : ∀ t, M t =ᵐ[P] N t) : Martingale N 𝓕 P :=
  hM.congr (fun t ↦ stronglyMeasurable_of_ae_eq h𝓕 (hM.stronglyAdapted t) (h t)) h

/-- For a complete filtration, a process indistinguishable from a local martingale is a local
martingale. -/
theorem IsLocalMartingale.congr_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → E}
    (hM : IsLocalMartingale 𝓕 P M) (h : Indistinguishable P M N) : IsLocalMartingale 𝓕 P N := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_of_indistinguishable h𝓕 hM.stronglyAdapted h, τ, hτ, fun n ↦ ?_⟩
  refine Martingale.congr_ae h𝓕 (hmart n) fun t ↦ ?_
  filter_upwards [h] with ω hω
  simp only [stoppedProcess, hω]

end Congr

/-! ### Stopping martingales -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A right-continuous process measurable at each time is jointly measurable up to each fixed time.
-/
private lemma measurable_uncurry_of_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω} {f : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s)) (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0, ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊, fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _),
      fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ hm (c k n) ((hc k n).trans_le (min_le_left _ _))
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
    simpa using (tendsto_const_nhds (x := s)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s := continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

omit [IsProbabilityMeasure P] in
/-- An adapted process with right-continuous paths is progressive. -/
theorem isStronglyProgressive_of_isRightContinuous {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsStronglyProgressive 𝓕 X := by
  have h : IsProgressive 𝓕 X := fun t ↦
    measurable_uncurry_of_isRightContinuous (fun s hs ↦ (hX s).measurable.mono (𝓕.mono hs) le_rfl) hrc
  exact h.isStronglyProgressive

/-- For a complete filtration, an adapted process with almost surely right-continuous paths, stopped
at an optional time, is adapted. -/
theorem stronglyAdapted_stoppedProcess_of_rc (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stoppedProcess X τ) := by
  obtain ⟨⟨Y, hY, hYrc, hXY⟩, -⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 (fun t ↦ (hX t).measurable) hrc
  exact stronglyAdapted_of_indistinguishable h𝓕
    ((isStronglyProgressive_of_isRightContinuous (fun t ↦ (hY t).stronglyMeasurable) hYrc).stronglyAdapted_stoppedProcess hτ)
    (indistinguishable_stoppedProcess hXY.symm τ)

omit [IsProbabilityMeasure P] in
/-- For `ξ` measurable for the σ-field at `τ`, the variable `ξ 1 {τ ≤ t}` is measurable for `𝓕 t`.
-/
theorem measurable_indicator_le_of_ambientSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) (t : ℝ≥0) :
    Measurable[𝓕 t] ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator ξ) := by
  intro B hB
  rw [Set.indicator_preimage, Set.ite]
  refine MeasurableSet.union ((hξ hB).2 t) (MeasurableSet.diff ?_ (hτ t))
  exact (measurable_const (a := (0 : ℝ))) hB

/-- For `M` adapted with almost surely right-continuous paths and `ξ` measurable for the σ-field at
`τ`, the process `ξ (M - M^τ)` is adapted. -/
theorem stronglyAdapted_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : StronglyAdapted 𝓕 M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ} (hξ : Measurable[hτ.ambientSpace] ξ) :
    StronglyAdapted 𝓕 fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
  intro t
  have h : (fun ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) =
      fun ω ↦ {ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator ξ ω * (M t ω - stoppedProcess M τ t ω) := by
    funext ω
    by_cases hω : τ ω ≤ (t : WithTop ℝ≥0)
    · rw [Set.indicator_of_mem (by exact hω)]
    · rw [stoppedProcess_eq_of_le (le_of_not_ge hω), sub_self, mul_zero, mul_zero]
  beta_reduce
  rw [h]
  exact (measurable_indicator_le_of_ambientSpace hτ hξ t).stronglyMeasurable.mul
    ((hM t).sub (stronglyAdapted_stoppedProcess_of_rc h𝓕 hM hrc hτ t))

variable [𝓕.IsRightContinuous]

/-- Optional sampling for a martingale with almost surely right-continuous paths: `M_{σ ∧ t}` is
integrable, and it is the conditional expectation of `M t` given the σ-field at `σ`. -/
theorem integrable_and_stoppedProcess_ae_eq_condExp {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) :
    Integrable (stoppedProcess M σ t) P ∧ stoppedProcess M σ t =ᵐ[P] P[M t | hσ.ambientSpace] := by
  have key {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P) (hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω) :
      Integrable (stoppedProcess N σ t) P ∧ stoppedProcess N σ t ≤ᵐ[P] P[N t | hσ.ambientSpace] := by
    constructor
    · exact (submartingale_stoppedValue_min_le_condExp hN.submartingale hNrc hσ
        ((isStoppingTime_const 𝓕 t).min hσ) ⟨t, .of_forall fun ω ↦ min_le_left _ _⟩).1
    · have h := (submartingale_stoppedValue_min_le_condExp hN.submartingale hNrc hσ
        (isStoppingTime_const 𝓕 t) ⟨t, .of_forall fun ω ↦ le_rfl⟩).2
      have h2 : stoppedValue N (fun ω ↦ min (σ ω) (t : WithTop ℝ≥0)) = stoppedProcess N σ t := by
        funext ω
        simp only [stoppedValue, stoppedProcess, min_comm]
      rwa [h2] at h
  obtain ⟨h1, h2⟩ := key hM hrc
  have h3 := (key (N := -M) hM.neg (hrc.mono fun ω hω ↦ hω.fun_continuous_comp continuous_neg)).2
  refine ⟨h1, ?_⟩
  filter_upwards [h2, h3, condExp_neg (μ := P) (M t) hσ.ambientSpace] with ω h2 h3 h4
  have h5 : stoppedProcess (-M) σ t ω = -stoppedProcess M σ t ω := rfl
  have h6 : (-M) t = -(M t) := rfl
  rw [h5, h6, h4, Pi.neg_apply] at h3
  linarith

/-- For a martingale `M` with almost surely right-continuous paths and `ξ` bounded and measurable
for the σ-field at an optional time `τ`, the process `ξ (M - M^τ)` is a martingale. -/
theorem martingale_mul_sub_stoppedProcess_of_rc (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) {C : ℝ} (hC : ∀ᵐ ω ∂P, |ξ ω| ≤ C) :
    Martingale (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) 𝓕 P := by
  have hξm : Measurable ξ := hξ.mono (fun A hA ↦ hA.1) le_rfl
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) P :=
    ((hM.integrable t).sub (integrable_and_stoppedProcess_ae_eq_condExp hM hrc hτ t).1).bdd_mul
      hξm.aestronglyMeasurable hC
  have had := stronglyAdapted_mul_sub_stoppedProcess h𝓕 hM.stronglyAdapted hrc hτ hξ
  refine ⟨had, fun s t hst ↦ ?_⟩
  have hs := isStoppingTime_const 𝓕 s
  have hσ : IsStoppingTime 𝓕 fun ω ↦ max (τ ω) (s : WithTop ℝ≥0) := hτ.max hs
  have hσm : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  have hsσ : 𝓕 s ≤ hσ.ambientSpace := by
    obtain ⟨h, hh⟩ := ambientSpace_const 𝓕 s
    rw [← hh]
    exact Kallenberg.Internal.Martingale.ambientSpace_mono h hσ fun ω ↦ le_max_right _ _
  have hξσ : Measurable[hσ.ambientSpace] ξ := hξ.mono (Kallenberg.Internal.Martingale.ambientSpace_mono hτ hσ fun ω ↦ le_max_left _ _) le_rfl
  obtain ⟨hi, he⟩ := integrable_and_stoppedProcess_ae_eq_condExp hM hrc hσ t
  let D : Ω → ℝ := M t - stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t
  have hD : Integrable D P := (hM.integrable t).sub hi
  have h0 : P[D | hσ.ambientSpace] =ᵐ[P] 0 := by
    have h1 : P[stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t | hσ.ambientSpace] =ᵐ[P]
        P[M t | hσ.ambientSpace] :=
      (condExp_congr_ae he).trans (condExp_condExp_of_le le_rfl hσm)
    filter_upwards [condExp_sub (hM.integrable t) hi hσ.ambientSpace, h1] with ω h2 h3
    rw [h2, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  have h1 : P[ξ * D | hσ.ambientSpace] =ᵐ[P] 0 := by
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound hσm hξσ.stronglyMeasurable hD C hC, h0] with ω h2 h3
    rw [h2, Pi.mul_apply, h3, Pi.zero_apply, mul_zero]
  have h2 : P[ξ * D | 𝓕 s] =ᵐ[P] 0 := by
    refine (condExp_condExp_of_le (f := ξ * D) hsσ hσm).symm.trans ((condExp_congr_ae h1).trans ?_)
    rw [condExp_zero]
  have hξD : Integrable (ξ * D) P := hD.bdd_mul hξm.aestronglyMeasurable hC
  have h3 : (fun ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) =
      (fun ω ↦ ξ ω * (M s ω - stoppedProcess M τ s ω)) + ξ * D := by
    funext ω
    have hst' : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 hst
    simp only [Pi.add_apply, Pi.mul_apply, D, Pi.sub_apply]
    rcases le_total (τ ω) (s : WithTop ℝ≥0) with h | h
    · have h4 : stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t ω = M s ω := by
        rw [stoppedProcess_congr_time (σ := fun ω ↦ max (τ ω) (s : WithTop ℝ≥0))
          (τ := fun _ ↦ (s : WithTop ℝ≥0)) (max_eq_right h)]
        simp only [stoppedProcess, untopA_min_coe, min_eq_right hst]
      rw [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge (h.trans hst'), h4]
      ring
    · have h4 : stoppedProcess M (fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) t ω = stoppedProcess M τ t ω :=
        stoppedProcess_congr_time (σ := fun ω ↦ max (τ ω) (s : WithTop ℝ≥0)) (max_eq_left h) t
      rw [stoppedProcess_eq_of_le h, h4]
      ring
  beta_reduce
  rw [h3]
  refine (condExp_add (hint s) hξD (𝓕 s)).trans ?_
  filter_upwards [h2] with ω h4
  rw [Pi.add_apply, h4, condExp_of_stronglyMeasurable (𝓕.le s) (had s) (hint s), Pi.zero_apply, add_zero]

/-- [kallenberg2021], Theorem 9.30: a martingale with almost surely right-continuous paths, stopped
at any optional time, is a martingale. -/
theorem martingale_stoppedProcess_of_rc (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess M τ) 𝓕 P := by
  have h := hM.sub (martingale_mul_sub_stoppedProcess_of_rc h𝓕 hM hrc hτ (ξ := fun _ ↦ 1) measurable_const (C := 1)
    (.of_forall fun ω ↦ by simp))
  convert h using 1
  funext t ω
  simp

/-- If `M^σ - M_0` is a martingale, so is `M^{ρ ∧ σ} - M_0` for every optional time `ρ`. -/
theorem martingale_stoppedProcess_inf_sub_initial (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {σ ρ : Ω → WithTop ℝ≥0}
    (hM : Martingale (fun t ω ↦ stoppedProcess M σ t ω - M 0 ω) 𝓕 P) (hρ : IsStoppingTime 𝓕 ρ) :
    Martingale (fun t ω ↦ stoppedProcess M (ρ ⊓ σ) t ω - M 0 ω) 𝓕 P := by
  have h := martingale_stoppedProcess_of_rc h𝓕 hM ?_ hρ
  · rw [← stoppedProcess_stoppedProcess]
    exact h
  · filter_upwards [hrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω σ).continuous_comp₂ (φ := fun x y ↦ x - y)
      (IsRightContinuous.const (c := M 0 ω)) continuous_sub

/-- If `M^σ - M_0` is a martingale, so is `M^ρ - M_0` for every optional time `ρ ≤ σ`. -/
theorem martingale_stoppedProcess_sub_initial_of_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {σ ρ : Ω → WithTop ℝ≥0}
    (hM : Martingale (fun t ω ↦ stoppedProcess M σ t ω - M 0 ω) 𝓕 P) (hρ : IsStoppingTime 𝓕 ρ) (h : ρ ≤ σ) :
    Martingale (fun t ω ↦ stoppedProcess M ρ t ω - M 0 ω) 𝓕 P := by
  simpa only [inf_eq_left.2 h] using martingale_stoppedProcess_inf_sub_initial h𝓕 hrc hM hρ

/-! ### Stopping and localization of local martingales -/

/-- [kallenberg2021], Lemma 18.1, the proof of (i) ⇒ (ii): a local martingale with almost surely
right-continuous paths, stopped at any optional time, is a local martingale. -/
theorem isLocalMartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingale 𝓕 P (stoppedProcess M τ) := by
  obtain ⟨σ, hσ, hmart⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_stoppedProcess_of_rc h𝓕 hM.stronglyAdapted hrc hτ, σ, hσ, fun n ↦ ?_⟩
  simp only [stoppedProcess_zero_time, stoppedProcess_stoppedProcess]
  rw [inf_comm]
  exact martingale_stoppedProcess_inf_sub_initial h𝓕 hrc (hmart n) hτ

/-- [kallenberg2021], Lemma 18.1, with a hypothesis on the paths: for a process `M` with almost
surely right-continuous paths and optional times `τ n ↑ ∞`, `M` is a local martingale iff every
`M^{τ n}` is one. The process `M` is not assumed adapted. -/
theorem isLocalMartingale_iff_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) :
    IsLocalMartingale 𝓕 P M ↔ ∀ n, IsLocalMartingale 𝓕 P (stoppedProcess M (τ n)) := by
  refine ⟨fun hM n ↦ isLocalMartingale_stoppedProcess h𝓕 hM hrc (hτ.isStoppingTime n), fun hM ↦ ?_⟩
  constructor
  · intro t
    refine stronglyMeasurable_of_tendsto_ae h𝓕 (fun n ↦ (hM n).stronglyAdapted t) ?_
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  · choose σ hσ hmart using fun n ↦ (hM n).exists_localizing
    obtain ⟨nk, -, hnk⟩ := hτ.isPrelocalizingSequence_inf_extraction hσ
    have hρ := hnk.isLocalizingSequence_biInf
    refine ⟨_, hρ, fun n ↦ ?_⟩
    have h := hmart n (nk n)
    simp only [stoppedProcess_zero_time, stoppedProcess_stoppedProcess] at h
    refine martingale_stoppedProcess_sub_initial_of_le h𝓕 hrc h (hρ.isStoppingTime n) fun ω ↦ ?_
    refine (iInf₂_le n le_rfl).trans ?_
    exact (inf_comm _ _).le

end Stopping

/-! ### Algebra of local martingales -/

section Algebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The opposite of a local martingale is a local martingale. -/
theorem IsLocalMartingale.neg {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓕 P fun t ω ↦ -M t ω := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).neg, σ, hσ, fun n ↦ ?_⟩
  convert (hm n).neg using 1
  funext t ω
  simp only [stoppedProcess, Pi.neg_apply]
  ring

/-- A constant multiple of a local martingale is a local martingale. -/
theorem IsLocalMartingale.const_mul {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (c : ℝ) :
    IsLocalMartingale 𝓕 P fun t ω ↦ c * M t ω := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).const_mul c, σ, hσ, fun n ↦ ?_⟩
  convert (hm n).smul c using 1
  funext t ω
  simp only [stoppedProcess, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `M` is a local martingale, so is the centered process `M - M_0`. -/
theorem IsLocalMartingale.sub_initial {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).sub ((hM.stronglyAdapted 0).mono (𝓕.mono zero_le)), σ, hσ, fun n ↦ ?_⟩
  convert hm n using 1
  funext t ω
  simp only [stoppedProcess]
  ring

/-- For `ξ` measurable for the σ-field at an optional time `τ`, the times equal to `τ` where
`|ξ| > n`, and to `⊤` elsewhere, are a localizing sequence. -/
theorem isLocalizingSequence_restrictTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ restrictTime τ {ω | (n : ℝ) < |ξ ω|}) P where
  isStoppingTime n := isStoppingTime_restrictTime hτ ((continuous_abs.measurable.comp hξ) measurableSet_Ioi)
  tendsto_top := by
    refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |ξ ω|
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : ¬ (n : ℝ) < |ξ ω| := not_lt.2 (hN.trans (Nat.cast_le.2 hn))
    simp [restrictTime, h]
  mono := by
    refine .of_forall fun ω n k hnk ↦ ?_
    by_cases h : (k : ℝ) < |ξ ω|
    · have h' : (n : ℝ) < |ξ ω| := (Nat.cast_le.2 hnk).trans_lt h
      simp [restrictTime, h, h']
    · simp [restrictTime, h]

variable [IsProbabilityMeasure P]

/-- A martingale multiplied by a bounded variable of `𝓕 0` is a martingale. -/
theorem martingale_mul_initial_of_bounded {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) {ξ : Ω → ℝ}
    (hξ : Measurable[𝓕 0] ξ) {C : ℝ} (hC : ∀ᵐ ω ∂P, |ξ ω| ≤ C) : Martingale (fun t ω ↦ ξ ω * M t ω) 𝓕 P := by
  have hξt (t : ℝ≥0) : StronglyMeasurable[𝓕 t] ξ := (hξ.mono (𝓕.mono zero_le) le_rfl).stronglyMeasurable
  refine ⟨fun t ↦ (hξt t).mul (hM.stronglyAdapted t), fun s t hst ↦ ?_⟩
  refine (condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) (hξt s) (hM.integrable t) C hC).trans ?_
  filter_upwards [hM.condExp_ae_eq hst] with ω hω
  rw [Pi.mul_apply, hω]

/-- A local martingale multiplied by any real variable of `𝓕 0` is a local martingale. -/
theorem IsLocalMartingale.mul_initial {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : Measurable[𝓕 0] ξ) : IsLocalMartingale 𝓕 P fun t ω ↦ ξ ω * M t ω := by
  classical
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  obtain ⟨h0, h0'⟩ := ambientSpace_const 𝓕 (0 : ℝ≥0)
  have hR := isLocalizingSequence_restrictTime (P := P) h0 (ξ := ξ) (by rw [h0']; exact hξ)
  refine ⟨fun t ↦ (hξ.mono (𝓕.mono zero_le) le_rfl).stronglyMeasurable.mul (hM.stronglyAdapted t), _,
    hσ.min hR, fun n ↦ ?_⟩
  have hξn : Measurable[𝓕 0] ({ω | |ξ ω| ≤ n}.indicator ξ) :=
    hξ.indicator ((continuous_abs.measurable.comp hξ) measurableSet_Iic)
  have hC : ∀ ω, |{ω | |ξ ω| ≤ n}.indicator ξ ω| ≤ n := by
    intro ω
    by_cases h : |ξ ω| ≤ n
    · rwa [Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h), abs_zero]
      exact Nat.cast_nonneg n
  convert martingale_mul_initial_of_bounded (hm n) hξn (.of_forall hC) using 1
  funext t ω
  have h1 : stoppedProcess (fun t ω ↦ ξ ω * M t ω) ((σ ⊓ fun n : ℕ ↦ restrictTime (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0))
      {ω | (n : ℝ) < |ξ ω|}) n) t ω = ξ ω * stoppedProcess M ((σ ⊓ fun n : ℕ ↦ restrictTime
        (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) {ω | (n : ℝ) < |ξ ω|}) n) t ω := rfl
  by_cases h : |ξ ω| ≤ n
  · have h2 : (σ ⊓ fun n : ℕ ↦ restrictTime (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) {ω | (n : ℝ) < |ξ ω|}) n ω = σ n ω := by
      simp [restrictTime, not_lt.2 h]
    rw [h1, stoppedProcess_congr_time h2, Set.indicator_of_mem (by exact h)]
    ring
  · have h2 : (σ ⊓ fun n : ℕ ↦ restrictTime (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) {ω | (n : ℝ) < |ξ ω|}) n ω =
        ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      simp [restrictTime, not_le.1 h]
    rw [h1, stoppedProcess_congr_time (τ := fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) h2,
      Set.indicator_of_notMem (by exact h)]
    simp only [stoppedProcess, untopA_min_coe, min_zero, zero_mul, sub_self]

variable [𝓕.IsRightContinuous]

/-- The sum of two local martingales with almost surely right-continuous paths is a local
martingale. -/
theorem IsLocalMartingale.add (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hN : IsLocalMartingale 𝓕 P N) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω) : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω + N t ω := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  obtain ⟨τ, hτ, hn⟩ := hN.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).add (hN.stronglyAdapted t), _, hσ.min hτ, fun n ↦ ?_⟩
  have h1 := martingale_stoppedProcess_sub_initial_of_le h𝓕 hMrc (hm n) ((hσ.min hτ).isStoppingTime n)
    (fun ω ↦ min_le_left _ _)
  have h2 := martingale_stoppedProcess_sub_initial_of_le h𝓕 hNrc (hn n) ((hσ.min hτ).isStoppingTime n)
    (fun ω ↦ min_le_right _ _)
  convert h1.add h2 using 1
  funext t ω
  simp only [stoppedProcess, Pi.add_apply]
  ring

/-- The difference of two local martingales with almost surely right-continuous paths is a local
martingale. -/
theorem IsLocalMartingale.sub (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hN : IsLocalMartingale 𝓕 P N) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω) : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - N t ω := by
  simpa only [sub_eq_add_neg] using IsLocalMartingale.add h𝓕 hM (IsLocalMartingale.neg hN) hMrc
    (hNrc.mono fun ω hω ↦ hω.fun_continuous_comp continuous_neg)

/-- For a local martingale `M` with almost surely right-continuous paths and any real variable `ξ`
measurable for the σ-field at an optional time `τ`, the process `ξ (M - M^τ)` is a local martingale.
-/
theorem isLocalMartingale_mul_sub_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ} (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsLocalMartingale 𝓕 P fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  have hR := isLocalizingSequence_restrictTime (P := P) hτ hξ
  refine ⟨stronglyAdapted_mul_sub_stoppedProcess h𝓕 hM.stronglyAdapted hrc hτ hξ, _, hσ.min hR, fun n ↦ ?_⟩
  have hξn : Measurable[hτ.ambientSpace] ({ω | |ξ ω| ≤ n}.indicator ξ) :=
    hξ.indicator ((continuous_abs.measurable.comp hξ) measurableSet_Iic)
  have hC : ∀ ω, |{ω | |ξ ω| ≤ n}.indicator ξ ω| ≤ n := by
    intro ω
    by_cases h : |ξ ω| ≤ n
    · rwa [Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h), abs_zero]
      exact Nat.cast_nonneg n
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M (σ n) t ω - M 0 ω := by
    filter_upwards [hrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω (σ n)).continuous_comp₂ (φ := fun x y ↦ x - y)
      (IsRightContinuous.const (c := M 0 ω)) continuous_sub
  convert martingale_mul_sub_stoppedProcess_of_rc h𝓕 (hm n) hNrc hτ hξn (.of_forall hC) using 1
  funext t ω
  set ρ : Ω → WithTop ℝ≥0 := (σ ⊓ fun n : ℕ ↦ restrictTime τ {ω | (n : ℝ) < |ξ ω|}) n with hρ
  have h1 : stoppedProcess (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω)) ρ t ω =
      ξ ω * (stoppedProcess M ρ t ω - stoppedProcess (stoppedProcess M τ) ρ t ω) := rfl
  have h2 : stoppedProcess (fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω) τ t ω =
      stoppedProcess (stoppedProcess M (σ n)) τ t ω - M 0 ω := rfl
  rw [h1, h2, stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, stoppedProcess_zero_time, sub_self, mul_zero,
    sub_zero]
  by_cases h : |ξ ω| ≤ n
  · have h3 : ρ ω = σ n ω := by simp [hρ, restrictTime, not_lt.2 h]
    have h4 : (ρ ⊓ τ) ω = (τ ⊓ σ n) ω := by rw [Pi.inf_apply, Pi.inf_apply, h3, inf_comm]
    rw [stoppedProcess_congr_time h3, stoppedProcess_congr_time h4, Set.indicator_of_mem (by exact h)]
    ring
  · have h3 : (ρ ⊓ τ) ω = ρ ω := by simp [hρ, restrictTime, not_le.1 h]
    rw [stoppedProcess_congr_time h3, Set.indicator_of_notMem (by exact h), sub_self, mul_zero, zero_mul]

end Algebra

/-! ### Gluing along a localizing sequence -/

section Glue

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A time strictly below `c` has a neighbourhood of times strictly below `c`. -/
theorem eventually_coe_lt {a : ℝ≥0} {c : WithTop ℝ≥0} (h : (a : WithTop ℝ≥0) < c) :
    ∀ᶠ s : ℝ≥0 in 𝓝 a, (s : WithTop ℝ≥0) < c := by
  cases c with
  | top => exact .of_forall fun s ↦ WithTop.coe_lt_top s
  | coe c =>
    filter_upwards [Iio_mem_nhds (WithTop.coe_lt_coe.1 h)] with s hs
    exact WithTop.coe_lt_coe.2 hs

/-- Processes `Z n` which are consistent along a localizing sequence `τ n`, in the sense that `Z n`
and `Z (n + 1)` agree up to `τ n`, are glued into one process `Y`, which agrees with `Z n` up to
`τ n` for every `n`. It is adapted if the `Z n` are, and its paths are almost surely continuous, or
right-continuous, if those of the `Z n` are. -/
theorem exists_glue [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [Zero E]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) {Z : ℕ → ℝ≥0 → Ω → E}
    (hZ : ∀ n, Indistinguishable P (stoppedProcess (Z n) (τ n)) (stoppedProcess (Z (n + 1)) (τ n))) :
    ∃ Y : ℝ≥0 → Ω → E,
      (∀ n, Indistinguishable P (stoppedProcess Y (τ n)) (stoppedProcess (Z n) (τ n))) ∧
      (∀ᵐ ω ∂P, ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ τ n ω → Y s ω = Z n s ω) ∧
      ((∀ n, StronglyAdapted 𝓕 (Z n)) → StronglyAdapted 𝓕 Y) ∧
      ((∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ Z n t ω) → ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) ∧
      ((∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z n t ω) → ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) := by
  classical
  let Y : ℝ≥0 → Ω → E := fun t ω ↦
    if h : ∃ n, (t : WithTop ℝ≥0) < τ n ω then Z (Nat.find h) t ω else 0
  have hY : ∀ᵐ ω ∂P, ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ τ n ω → Y s ω = Z n s ω := by
    filter_upwards [hτ.mono, hτ.tendsto_top, ae_all_iff.2 hZ] with ω hmono htop heq
    have hagree : ∀ n k, n ≤ k → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ n ω → Z n s ω = Z k s ω := by
      intro n k hnk
      induction k, hnk using Nat.le_induction with
      | base => intro s _; rfl
      | succ k hnk ih =>
        intro s hs
        have hsk : (s : WithTop ℝ≥0) ≤ τ k ω := hs.trans (hmono hnk)
        have h := heq k s
        rw [stoppedProcess_eq_of_le hsk, stoppedProcess_eq_of_le hsk] at h
        exact (ih s hs).trans h
    intro n s hs
    have hex : ∃ n, (s : WithTop ℝ≥0) < τ n ω :=
      (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))).exists
    have hval : Y s ω = Z (Nat.find hex) s ω := dite_eq_left hex
    rw [hval]
    rcases le_total (Nat.find hex) n with h | h
    · exact hagree _ _ h s (Nat.find_spec hex).le
    · exact (hagree _ _ h s hs).symm
  have hloc : ∀ᵐ ω ∂P, ∀ a : ℝ≥0, ∃ n, Z n a ω = Y a ω ∧ ∀ᶠ s in 𝓝 a, Y s ω = Z n s ω := by
    filter_upwards [hY, hτ.tendsto_top] with ω hω htop a
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top a))).exists
    exact ⟨n, (hω n a (le_of_lt hn)).symm, (eventually_coe_lt hn).mono fun s hs ↦ hω n s hs.le⟩
  refine ⟨Y, fun n ↦ ?_, hY, fun had t ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · filter_upwards [hY] with ω hω t
    exact hω n _ (by rw [coe_untopA_min]; exact min_le_right _ _)
  · refine stronglyMeasurable_of_tendsto_ae h𝓕 (fun n ↦ had n t) ?_
    filter_upwards [hY, hτ.tendsto_top] with ω hω htop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact hω n t (le_of_lt hn)
  · filter_upwards [hloc, ae_all_iff.2 hc] with ω hω hcω
    refine continuous_iff_continuousAt.2 fun a ↦ ?_
    obtain ⟨n, -, hn⟩ := hω a
    exact (hcω n).continuousAt.congr (hn.mono fun s hs ↦ hs.symm)
  · filter_upwards [hloc, ae_all_iff.2 hc] with ω hω hcω a
    obtain ⟨n, hna, hn⟩ := hω a
    exact (hcω n a).congr_of_eventuallyEq (hn.filter_mono nhdsWithin_le_nhds) hna.symm

end Glue

/-! ### First passage at a level -/

section FirstLevel

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ}

/-- Before the first time where `c ≤ Y`, one has `Y < c`. -/
theorem lt_of_lt_firstLevel {c : ℝ} {ω : Ω} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω) : Y t ω < c := by
  by_contra! h
  exact absurd ht (not_lt.2 (sInf_le ⟨t, h, rfl⟩))

/-- For a path continuous and at most `c` at time `0`, one has `Y ≤ c` up to the first time where
`c ≤ Y`, this time included. -/
theorem le_of_le_firstLevel {c : ℝ} {ω : Ω} (hc : Continuous fun t ↦ Y t ω) (h0 : Y 0 ω ≤ c) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω) : Y t ω ≤ c := by
  by_contra! h
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h1 ↦ ?_
    rw [h1] at h
    exact absurd h (not_lt.2 h0)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have h1 : ∀ᶠ s in 𝓝[<] t, c < Y s ω := (hc.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hst⟩ := (h1.and self_mem_nhdsWithin).exists
  exact absurd (lt_of_lt_firstLevel ((WithTop.coe_lt_coe.2 hst).trans_le ht)) (not_lt.2 hs.le)

/-- For a path continuous and at most `c` at time `0`, the process stopped at the first time where
`c ≤ Y` is at most `c`. -/
theorem stoppedProcess_firstLevel_le {c : ℝ} {ω : Ω} (hc : Continuous fun t ↦ Y t ω) (h0 : Y 0 ω ≤ c) (t : ℝ≥0) :
    stoppedProcess Y (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}) t ω ≤ c :=
  le_of_le_firstLevel hc h0 (by rw [coe_untopA_min]; exact min_le_right _ _)

private lemma measurable_indicator_level {α : Type*} {mα : MeasurableSpace α} {g : α → ℝ} (hg : Measurable g) (c : ℝ) :
    Measurable fun x ↦ {y : ℝ | c ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (g x) :=
  (measurable_const.indicator measurableSet_Ici).comp hg

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The first time where an adapted process with continuous paths reaches `[c, ∞)` is optional. -/
theorem isStoppingTime_firstLevel (h𝓕 : 𝓕.IsCompleteFor P) (hY : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) (c : ℝ) : IsStoppingTime 𝓕 (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}) :=
  isStoppingTime_debut h𝓕 fun t ↦
    measurable_indicator_level ((hY.isStronglyProgressive_of_continuous hc).isProgressive t) c

/-- For an adapted process `Y` with continuous paths, the first times where `n ≤ Y` are a localizing
sequence. -/
theorem isLocalizingSequence_firstLevel (h𝓕 : 𝓕.IsCompleteFor P) (hY : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2}) P where
  isStoppingTime n := isStoppingTime_firstLevel h𝓕 hY hc n
  tendsto_top := by
    refine .of_forall fun ω ↦ (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).bddAbove_image (hc ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (WithTop.coe_lt_coe.2 (lt_add_one T)).trans_le (le_sInf ?_)
    rintro _ ⟨s, hs, rfl⟩
    refine WithTop.coe_le_coe.2 (le_of_not_ge fun hsT ↦ ?_)
    have h1 : Y s ω ≤ B := hB ⟨s, ⟨zero_le, hsT⟩, rfl⟩
    have h2 : (n : ℝ) ≤ Y s ω := hs
    have h3 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  mono := by
    refine .of_forall fun ω n k hnk ↦ sInf_le_sInf (Set.image_mono fun s hs ↦ ?_)
    have h1 : (k : ℝ) ≤ Y s ω := hs
    exact (Nat.cast_le.2 hnk).trans h1

end FirstLevel

end Kallenberg.Internal.StochasticCalculus
