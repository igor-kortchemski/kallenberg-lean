/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.WithTop
public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses

/-! # The process of left limits is predictable and locally bounded

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a complete filtration, an adapted process whose paths are almost surely càdlàg is
indistinguishable from an adapted process whose paths are càdlàg for every `ω`. -/
theorem exists_adapted_isCadlag_indistinguishable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [Zero E] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → E} (hX : Adapted 𝓕 X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ Y : ℝ≥0 → Ω → E, Adapted 𝓕 Y ∧ (∀ ω, IsCadlag fun t ↦ Y t ω) ∧ Indistinguishable P X Y := by
  classical
  let N : Set Ω := {ω | ¬ IsCadlag fun t ↦ X t ω}
  have hN : P N = 0 := by
    rw [ae_iff] at hcad
    simpa [N] using hcad
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let Y : ℝ≥0 → Ω → E := fun t ω ↦ if ω ∈ N then 0 else X t ω
  have hYad : Adapted 𝓕 Y := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hNmeas
    exact Measurable.ite hNt measurable_const (hX t)
  have hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Y t ω) = fun _ ↦ (0 : E) := by
        funext t
        simp [Y, hω]
      rw [hfun]
      exact IsCadlag.const
    · have hfun : (fun t ↦ Y t ω) = fun t ↦ X t ω := by
        funext t
        simp [Y, hω]
      rw [hfun]
      have hcadω : IsCadlag fun t ↦ X t ω := by
        by_contra h
        exact hω (by simpa [N] using h)
      exact hcadω
  have hXY : Indistinguishable P X Y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    intro t
    simp [Y, hω]
  exact ⟨Y, hYad, hYcad, hXY⟩

/-- For a complete filtration, a stopping time almost surely equal to a stopping time is a stopping
time. -/
private lemma isStoppingTime_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (h : τ =ᵐ[P] σ) : IsStoppingTime 𝓕 σ := by
  intro t
  have hnull : P {ω | τ ω ≠ σ ω} = 0 := ae_iff.1 h
  have hA : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ t
  have hnull_t : MeasurableSet[𝓕 t] {ω | τ ω ≠ σ ω} := h𝓕.measurableSet_of_null t _ hnull
  have hdiff : {ω | σ ω ≤ (t : WithTop ℝ≥0)} =
      ({ω | τ ω ≤ (t : WithTop ℝ≥0)} \ {ω | τ ω ≠ σ ω}) ∪
        ({ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | τ ω ≠ σ ω}) := by
    ext ω
    by_cases hω : τ ω = σ ω <;> simp [hω]
  rw [hdiff]
  exact (hA.diff hnull_t).union
    (h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hnull))

/-- For a right-continuous path, the first time it enters an open set after time `0` is the same
as its first entry time including time `0`. -/
private lemma hittingPos_eq_debut_of_isRightContinuous {E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hrc : IsRightContinuous fun t ↦ X t ω) {B : Set E} (hB : IsOpen B) :
    hittingPos X B ω = debut {p : ℝ≥0 × Ω | X p.1 p.2 ∈ B} ω := by
  have hS : hittingPos X B ω =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ X t ω ∈ B}) := rfl
  have hD : debut {p : ℝ≥0 × Ω | X p.1 p.2 ∈ B} ω =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | X t ω ∈ B}) := rfl
  rw [hS, hD]
  by_cases h0 : X 0 ω ∈ B
  · have hD0 : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | X t ω ∈ B}) = 0 := by
      apply le_antisymm _ bot_le
      exact sInf_le ⟨0, h0, rfl⟩
    have hS0 : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ X t ω ∈ B}) = 0 := by
      apply sInf_eq_of_forall_ge_of_forall_gt_exists_lt
      · intro a _; exact bot_le
      · intro w hw
        obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
          (show (0 : ℝ≥0) < 1 by norm_num)).1
          ((hrc 0).eventually (hB.mem_nhds h0))
        have hu0 : 0 < u := hu
        cases w with
        | top =>
            have hmem : u / 2 ∈ Set.Ioo (0 : ℝ≥0) u :=
              ⟨half_pos hu0, half_lt_self hu0⟩
            refine ⟨((u / 2 : ℝ≥0) : WithTop ℝ≥0),
              ⟨u / 2, ⟨half_pos hu0, hsub hmem⟩, rfl⟩, ?_⟩
            exact WithTop.coe_lt_top _
        | coe r =>
            have hrpos : 0 < r := WithTop.coe_pos.1 hw
            have hminpos : 0 < min u r := lt_min hu0 hrpos
            have hhalfpos : 0 < min u r / 2 := half_pos hminpos
            have hhalf_lt_u : min u r / 2 < u :=
              (half_lt_self hminpos).trans_le (min_le_left _ _)
            have hhalf_lt_r : min u r / 2 < r :=
              (half_lt_self hminpos).trans_le (min_le_right _ _)
            refine ⟨((min u r / 2 : ℝ≥0) : WithTop ℝ≥0),
              ⟨min u r / 2, ⟨hhalfpos, hsub ⟨hhalfpos, hhalf_lt_u⟩⟩, rfl⟩, ?_⟩
            rw [WithTop.coe_lt_coe]
            exact hhalf_lt_r
    rw [hD0, hS0]
  · have hsets : {t : ℝ≥0 | X t ω ∈ B} = {t : ℝ≥0 | 0 < t ∧ X t ω ∈ B} := by
      ext t
      constructor
      · intro ht
        have htne : t ≠ 0 := by
          intro h; subst t; exact h0 ht
        exact ⟨lt_of_le_of_ne zero_le (Ne.symm htne), ht⟩
      · rintro ⟨-, ht⟩; exact ht
    rw [hsets]

/-- For an adapted process with càdlàg paths almost surely, in a complete and right-continuous
filtration, the first exit times from balls of radius `n` form a localizing sequence, and the paths
stay within the ball before the exit time. -/
theorem isLocalizingSequence_firstExit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → E} (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : Adapted 𝓕 X) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsLocalizingSequence 𝓕 (fun (n : ℕ) (ω : Ω) ↦
      debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖X p.1 p.2‖} ω) P ∧
      ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        (s : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖X p.1 p.2‖} ω → ‖X s ω‖ ≤ n := by
  classical
  obtain ⟨Y, hYad, hYcad, hXY⟩ := exists_adapted_isCadlag_indistinguishable h𝓕 hX hcad
  let A : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {p : ℝ≥0 × Ω | (n : ℝ) < ‖X p.1 p.2‖}
  let AY : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {p : ℝ≥0 × Ω | (n : ℝ) < ‖Y p.1 p.2‖}
  let B : ℕ → Set E := fun n ↦ {x : E | (n : ℝ) < ‖x‖}
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut (A n)
  let τY : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut (AY n)
  have hττY : ∀ n, τ n =ᵐ[P] τY n := by
    intro n
    filter_upwards [hXY] with ω hω
    simp only [τ, τY, A, AY, debut]
    congr 1
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by simpa [hω s] using hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by simpa [← hω s] using hs, rfl⟩
  have hτYhit : ∀ n ω, τY n ω = hittingPos Y (B n) ω := by
    intro n ω
    exact (hittingPos_eq_debut_of_isRightContinuous (hYcad ω).isRightContinuous
      (isOpen_lt continuous_const continuous_norm)).symm
  have hst : ∀ n, IsStoppingTime 𝓕 (τ n) := by
    intro n
    have hhit_st : IsStoppingTime 𝓕 (hittingPos Y (B n)) := by
      have hw : IsWeaklyOptional 𝓕 (hittingPos Y (B n)) :=
        Kallenberg.isWeaklyOptional_hittingPos_of_isOpen hYad
          (fun ω ↦ (hYcad ω).isRightContinuous)
          (isOpen_lt continuous_const continuous_norm).measurableSet
          (isOpen_lt continuous_const continuous_norm)
      have hst' : IsStoppingTime 𝓕.rightCont (hittingPos Y (B n)) :=
        Kallenberg.isWeaklyOptional_iff.1 hw
      have heq : 𝓕.rightCont = 𝓕 := MeasureTheory.Filtration.IsRightContinuous.eq
      rwa [heq] at hst'
    have hττhit : τ n =ᵐ[P] hittingPos Y (B n) := by
      filter_upwards [hττY n] with ω hω
      rw [hω, hτYhit n ω]
    exact isStoppingTime_of_ae_eq h𝓕 hhit_st hττhit.symm
  have hmono_all : ∀ ω, Monotone fun n ↦ τ n ω := by
    intro ω n m hnm
    apply sInf_le_sInf
    rintro a ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    simp only [A, Set.mem_ofPred_eq] at ht ⊢
    exact lt_of_le_of_lt (Nat.cast_le.2 hnm) ht
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [hXY] with ω hω
    rw [WithTop.tendsto_nhds_top_iff]
    intro T
    have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) (T + 1)) := isCompact_Icc
    obtain ⟨M, hM⟩ :=
      (isBounded_image_of_isCadlag_of_isCompact (hYcad ω) hcompact).exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
    have hbase : (T : WithTop ℝ≥0) < τ N ω := by
      have hle : ((T + 1 : ℝ≥0) : WithTop ℝ≥0) ≤ τ N ω := by
        have hmem : τ N ω =
            sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ A N}) := rfl
        rw [hmem]
        apply le_sInf
        rintro a ⟨s, hs, rfl⟩
        have hs' : T + 1 ≤ s := by
          by_contra hnot
          have hslt : s < T + 1 := not_le.mp hnot
          have hsle : s ≤ T + 1 := hslt.le
          have hsmem : s ∈ Set.Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, hsle⟩
          have hYle : ‖Y s ω‖ ≤ M := hM (Y s ω) ⟨s, hsmem, rfl⟩
          have hXle : ‖X s ω‖ ≤ M := by
            simpa [hω s] using hYle
          have hXlt : ‖X s ω‖ < (N : ℝ) := lt_of_le_of_lt hXle hN
          exact absurd hs (not_lt_of_ge hXlt.le)
        exact WithTop.coe_le_coe.2 hs'
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one T)) hle
    exact lt_of_lt_of_le hbase (hmono_all ω hm)
  have hbound : ∀ n, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) < τ n ω → ‖X s ω‖ ≤ n := by
    intro n
    refine ae_of_all P fun ω s hs ↦ ?_
    have hnot : ¬ ((n : ℝ) < ‖X s ω‖) := by
      intro hgt
      have hmem : (s : WithTop ℝ≥0) ∈
          (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ A n} :=
        ⟨s, hgt, rfl⟩
      have hle : τ n ω ≤ (s : WithTop ℝ≥0) := by
        simp only [τ, debut]
        exact sInf_le hmem
      exact (not_lt_of_ge hle) hs
    exact le_of_not_gt hnot
  have hloc : IsLocalizingSequence 𝓕 τ P :=
    { isStoppingTime := hst
      mono := ae_of_all P hmono_all
      tendsto_top := htend }
  exact ⟨hloc, hbound⟩

/-- A continuous function of a strongly predictable process is strongly predictable. -/
private lemma isStronglyPredictable_comp {E : Type*} [TopologicalSpace E]
    {V : ℝ≥0 → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {g : E → ℝ} (hg : Continuous g) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ g (V t ω)) := by
  have h : StronglyMeasurable[𝓕.predictable] (fun p ↦ g (Function.uncurry V p)) :=
    Continuous.comp_stronglyMeasurable hg hV
  exact h

/-- For an adapted, a.s. càdlàg process in a normed space and
a continuous real function, the composed left-limit process is locally bounded and predictable. -/
private lemma isLocallyBoundedPredictable_comp_leftLimProcess_of_continuous {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] [T3Space E] [ProperSpace E]
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → E} (hX : Adapted 𝓕 X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {g : E → ℝ} (hg : Continuous g) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ g (leftLimProcess X t ω) := by
  classical
  obtain ⟨Y, hYad, hYcad, hXY⟩ := exists_adapted_isCadlag_indistinguishable h𝓕 hX hcad
  have hYstrong : StronglyAdapted 𝓕 Y := fun t ↦ (hYad t).stronglyMeasurable
  have hpredY : IsStronglyPredictable 𝓕 (leftLimProcess Y) :=
    isStronglyPredictable_leftLimProcess hYstrong hYcad
  have hpredYg : IsStronglyPredictable 𝓕 (fun t ω ↦ g (leftLimProcess Y t ω)) :=
    isStronglyPredictable_comp hpredY hg
  have hXYlim : Indistinguishable P (leftLimProcess X) (leftLimProcess Y) :=
    indistinguishable_leftLimProcess hXY
  have hXYlim_g : Indistinguishable P (fun t ω ↦ g (leftLimProcess X t ω))
      (fun t ω ↦ g (leftLimProcess Y t ω)) := by
    filter_upwards [hXYlim] with ω hω
    intro t
    rw [hω t]
  have hpred : IsPredictableProcess 𝓕 P (fun t ω ↦ g (leftLimProcess X t ω)) :=
    ⟨fun t ω ↦ g (leftLimProcess Y t ω), hpredYg, hXYlim_g⟩
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖Y p.1 p.2‖} ω
  have hτ := isLocalizingSequence_firstExit h𝓕 hYad (ae_of_all P hYcad)
  have hτloc : IsLocalizingSequence 𝓕 τ P := hτ.1
  have hτbound := hτ.2
  refine ⟨hpred, τ, hτloc, ?_⟩
  intro n
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : E, ‖x‖ ≤ (n : ℝ) → |g x| ≤ C := by
    have hcompact : IsCompact (Metric.closedBall (0 : E) (n : ℝ)) := isCompact_closedBall _ _
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨C, fun x hx ↦ ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      simp [Metric.mem_closedBall, hx]
    have := hC x hx'
    simpa [Real.norm_eq_abs] using this
  refine ⟨C, ?_⟩
  filter_upwards [hXY, hτbound n] with ω hωXY hωbound
  intro t htpos htle
  have hlim_eq : leftLimProcess X t ω = leftLimProcess Y t ω := by
    have hfun : (fun s ↦ X s ω) = fun s ↦ Y s ω := funext hωXY
    simp only [leftLimProcess, hfun]
  rw [hlim_eq]
  have hnorm_le : ‖leftLimProcess Y t ω‖ ≤ (n : ℝ) := by
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend := (hYcad ω).tendsto_nhdsLT_leftLim t
    have hnorm_tend : Tendsto (fun s ↦ ‖Y s ω‖) (𝓝[<] t) (𝓝 ‖leftLimProcess Y t ω‖) :=
      tendsto_norm.comp htend
    refine le_of_tendsto hnorm_tend ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : (s : WithTop ℝ≥0) < τ n ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs) htle
    exact hωbound s hst
  exact hC (leftLimProcess Y t ω) hnorm_le

/-- [kallenberg2021], after Theorem 20.4: for an adapted process `X`, with almost surely
right-continuous paths with left limits, the process `X_-` is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_leftLimProcess [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsLocallyBoundedPredictable 𝓕 P (leftLimProcess X) := by
  simpa only [id_eq] using
    isLocallyBoundedPredictable_comp_leftLimProcess_of_continuous (E := ℝ) (g := id) h𝓕 hX hcad continuous_id

/-- Check of `IsLocallyBoundedPredictable`, for Theorem 20.7: for an adapted regular process `X` in
`ℝ^d` and a continuous function `g`, the process `g (X_-)` is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_comp_leftLimProcess [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : ∀ i, Adapted 𝓕 fun t ω ↦ X t ω i) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ g (leftLimProcess X t ω) := by
  have hXad : Adapted 𝓕 X := fun t ↦
    (@measurable_pi_iff Ω (Fin d) (fun _ => ℝ) (𝓕 t) _ (X t)).mpr fun i ↦ hX i t
  exact isLocallyBoundedPredictable_comp_leftLimProcess_of_continuous h𝓕 hXad hcad hg

end Kallenberg.Internal.Semimartingales
