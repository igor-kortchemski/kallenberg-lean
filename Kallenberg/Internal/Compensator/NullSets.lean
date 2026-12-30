/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results: null sets, class (D) and first compensators

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- A zero process is a local martingale. -/
private lemma isLocalMartingale_zero :
    IsLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) where
  stronglyAdapted := stronglyAdapted_zero ℝ 𝓕
  exists_localizing := by
    refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
    have h : (fun t ω => stoppedProcess (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) (fun _ => ⊤) t ω -
        (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) 0 ω) = 0 := by
      funext t ω
      simp
    rw [h]
    exact mod_cast martingale_zero ℝ 𝓕 P

omit [IsProbabilityMeasure P] in
/-- A predictable, locally integrable increasing process is its own compensator. -/
theorem isCompensator_self {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hint : HasLocallyIntegrableLimit 𝓕 P A) (hpred : IsStronglyPredictable 𝓕 A) :
    IsCompensator 𝓕 P A A where
  isIncreasingProcess := hA
  hasLocallyIntegrableLimit := hint
  isPredictable := hpred
  isLocalMartingale := by
    have hzero : (fun t ω => A t ω - A t ω) = fun t ω => (0 : ℝ) := by
      funext t ω
      simp
    rw [hzero]
    exact isLocalMartingale_zero
  isRightContinuous := by
    filter_upwards with ω
    exact hA.isRightContinuous ω

omit [IsProbabilityMeasure P] in
/-- Positive parts of a uniformly integrable family are uniformly integrable. -/
private lemma uniformIntegrable_posPart {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ (f i ω)⁺) 1 P := by
  have hle : ∀ i ω, ‖(f i ω)⁺‖ ≤ ‖f i ω‖ := by
    intro i ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : 0 ≤ f i ω
    · rw [posPart_eq_self.mpr hx, abs_of_nonneg hx]
    · rw [posPart_eq_zero.mpr (le_of_not_ge hx), abs_zero]
      positivity
  have hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ (f i ω)⁺) P := fun i =>
    continuous_posPart.comp_aestronglyMeasurable (hf.aestronglyMeasurable i)
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hf.1 ε hε
    refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
    exact (eLpNorm_mono_ae (hmeas i).restrict
      (Filter.Eventually.of_forall fun ω ↦ hle i ω)).trans (h i s hs)
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun i ↦ ?_⟩
    exact (eLpNorm_mono (hmeas i) (hle i)).trans (hC i)

omit [IsProbabilityMeasure P] in
/-- Negating a uniformly integrable family preserves uniform integrability. -/
private lemma uniformIntegrable_neg {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ -f i ω) 1 P := by
  refine ⟨hf.1.neg, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun i ↦ ?_⟩
  change eLpNorm (-(f i)) 1 P ≤ (C : ℝ≥0∞)
  rw [eLpNorm_neg]
  exact hC i

/-- A strongly adapted process with right-continuous paths is jointly measurable. -/
private lemma measurable_uncurry_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    Measurable (Function.uncurry X) := by
  let c : ℕ → ℕ → ℝ≥0 := fun k n ↦ ((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)
  let a : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊
  have h1 (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ X (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ ((hX (c k n)).mono (𝓕.le _)).measurable
    have h' : Measurable fun p : ℝ≥0 × Ω ↦ (a k p.1, p.2) :=
      ((Nat.measurable_floor.comp (measurable_id.const_mul _)).comp measurable_fst).prodMk
        measurable_snd
    simpa [Function.comp_def] using h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    simp only [c, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
    rw [mul_comm s]
    exact_mod_cast (Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * s)).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    simp only [c, a]
    rw [div_le_iff₀ (by positivity)]
    calc
      (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) + 1 ≤ ((k : ℝ≥0) + 1) * s + 1 := by
        have hfloor : (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * s :=
          Nat.floor_le (by positivity)
        exact add_le_add hfloor le_rfl
      _ = (s + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        field_simp [hk]
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- Check of `IsClassD`: a uniformly integrable right-continuous martingale is of class (D). -/
theorem isClassD_of_martingale [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (hui : UniformIntegrable M 1 P) : IsClassD 𝓕 P M := by
  refine ⟨measurable_uncurry_of_rightContinuous hM.stronglyAdapted hrc, ?_⟩
  let ι := {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)}
  have hUIpos : UniformIntegrable (fun t ω ↦ (M t ω)⁺) 1 P :=
    uniformIntegrable_posPart hui
  have hUInegPos : UniformIntegrable (fun t ω ↦ ((-M) t ω)⁺) 1 P :=
    uniformIntegrable_posPart (uniformIntegrable_neg hui)
  have hrc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω := Filter.Eventually.of_forall hrc
  have hrc_neg_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-M) t ω :=
    hrc_ae.mono fun ω hω ↦ by
      simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hT := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hM.submartingale hrc_ae
  have hTneg := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hM.neg.submartingale hrc_neg_ae
  obtain ⟨ξ, hξint, hξtend, hξsample⟩ := (hT.out 1 2).mp hUIpos
  obtain ⟨η, hηint, hηtend, hηsample⟩ := (hTneg.out 1 2).mp hUInegPos
  have hηeq : η =ᵐ[P] fun ω ↦ -ξ ω := by
    filter_upwards [hξtend, hηtend] with ω h1 h2
    have h2' : Tendsto (fun t : ℝ≥0 ↦ -M t ω) atTop (𝓝 (η ω)) := by
      simpa using h2
    exact tendsto_nhds_unique h2' h1.neg
  have htop : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t
    have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact WithTop.not_top_le_coe t
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 t)
  have hEq : ∀ τ : ι, P[ξ | (τ.2).ambientSpace] =ᵐ[P] fun ω ↦ M (τ.1 ω) ω := by
    intro τ
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ (τ.1 ω : WithTop ℝ≥0)
    have hσ : IsStoppingTime 𝓕 σ := τ.2
    have htop_val : stoppedValueWithTop M ξ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) = ξ := by
      funext ω
      simp [stoppedValueWithTop]
    have hmin_val : stoppedValueWithTop M ξ (fun ω ↦ min (σ ω) (⊤ : WithTop ℝ≥0)) =
        fun ω ↦ M (τ.1 ω) ω := by
      funext ω
      simp only [stoppedValueWithTop, min_top_right, σ, WithTop.map_coe, WithTop.untopD_coe]
    have hle : (fun ω ↦ M (τ.1 ω) ω) ≤ᵐ[P] P[ξ | hσ.ambientSpace] := by
      have h := (hξsample σ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) hσ htop).2
      rw [htop_val, hmin_val] at h
      exact h
    have htop_val_neg : stoppedValueWithTop (-M) η (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) = η := by
      funext ω
      simp [stoppedValueWithTop]
    have hmin_val_neg : stoppedValueWithTop (-M) η (fun ω ↦ min (σ ω) (⊤ : WithTop ℝ≥0)) =
        fun ω ↦ -M (τ.1 ω) ω := by
      funext ω
      simp only [stoppedValueWithTop, min_top_right, σ, WithTop.map_coe, WithTop.untopD_coe]
      rfl
    have hrev_le : (fun ω ↦ -M (τ.1 ω) ω) ≤ᵐ[P] P[η | hσ.ambientSpace] := by
      have h := (hηsample σ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) hσ htop).2
      rw [htop_val_neg, hmin_val_neg] at h
      exact h
    have hge : P[ξ | hσ.ambientSpace] ≤ᵐ[P] fun ω ↦ M (τ.1 ω) ω := by
      have h3' : P[fun ω ↦ -ξ ω | hσ.ambientSpace] =ᵐ[P]
          fun ω ↦ -P[ξ | hσ.ambientSpace] ω := by
        change P[-ξ | hσ.ambientSpace] =ᵐ[P] (-P[ξ | hσ.ambientSpace] : Ω → ℝ)
        exact condExp_neg (μ := P) ξ hσ.ambientSpace
      filter_upwards [hrev_le, condExp_congr_ae (μ := P) (m := hσ.ambientSpace) hηeq, h3']
        with ω h1 h2 h3
      rw [h2, h3] at h1
      linarith
    exact hge.antisymm hle
  have hle_ambient : ∀ τ : ι, (τ.2).ambientSpace ≤ m := by
    intro τ A hA
    exact hA.1
  have hUIcond : UniformIntegrable (fun τ : ι ↦ P[ξ | (τ.2).ambientSpace]) 1 P :=
    hξint.uniformIntegrable_condExp (μ := P) (ℱ := fun τ : ι ↦ (τ.2).ambientSpace) hle_ambient
  exact hUIcond.ae_eq hEq

open Classical in
/-- Replace a process by zero on a fixed set. -/
private noncomputable def zeroOn (N : Set Ω) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ if ω ∈ N then 0 else X t ω

omit [IsProbabilityMeasure P] in
/-- On a null set of the initial σ-field, replacing an adapted process by zero preserves
adaptedness, right-continuity and indistinguishability. -/
private lemma zeroOn_properties (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    {N : Set Ω} (hN : P N = 0) (hrc : ∀ ω ∉ N, IsRightContinuous fun t ↦ X t ω) :
    Adapted 𝓕 (zeroOn N X) ∧ (∀ ω, IsRightContinuous fun t ↦ zeroOn N X t ω) ∧
      Indistinguishable P X (zeroOn N X) := by
  have hNm : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  have hY : Adapted 𝓕 (zeroOn N X) := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hNm
    exact Measurable.ite hNt measurable_const (hX t)
  have hYrc : ∀ ω, IsRightContinuous fun t ↦ zeroOn N X t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ zeroOn N X t ω) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp [zeroOn, hω]
      rw [hfun]
      exact IsRightContinuous.const
    · have hfun : (fun t ↦ zeroOn N X t ω) = fun t ↦ X t ω := by
        funext t
        simp [zeroOn, hω]
      rw [hfun]
      exact hrc ω hω
  refine ⟨hY, hYrc, ?_⟩
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from by
    rw [ae_iff]
    simpa using hN] with ω hω
  intro t
  simp [zeroOn, hω]

omit [IsProbabilityMeasure P] in
/-- The null sets of the chapter, first half: for a complete filtration, an adapted process with
almost surely right-continuous paths is indistinguishable from an adapted process with
right-continuous paths for every `ω`. If the paths are almost surely nondecreasing and started at
`0`, the latter may be taken to be an increasing process. -/
theorem exists_isRightContinuous_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    (∃ Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y ∧ (∀ ω, IsRightContinuous fun t ↦ Y t ω) ∧
      Indistinguishable P X Y) ∧
      ((∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t ↦ X t ω) →
        ∃ A : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A ∧ Indistinguishable P X A) := by
  classical
  set N : Set Ω := {ω | ¬ IsRightContinuous fun t ↦ X t ω} with hNdef
  have hN : P N = 0 := by
    rw [ae_iff] at hrc
    simpa [N] using hrc
  have hNrc : ∀ ω ∉ N, IsRightContinuous fun t ↦ X t ω := by
    intro ω hω
    simpa [hNdef] using hω
  obtain ⟨hYad, hYrc, hYX⟩ := zeroOn_properties h𝓕 hX hN hNrc
  refine ⟨⟨zeroOn N X, hYad, hYrc, hYX⟩, ?_⟩
  intro hgood
  set M : Set Ω := N ∪ {ω | ¬ (X 0 ω = 0 ∧ Monotone fun t ↦ X t ω)} with hMdef
  have hMbad : P {ω | ¬ (X 0 ω = 0 ∧ Monotone fun t ↦ X t ω)} = 0 := by
    rw [ae_iff] at hgood
    simpa using hgood
  have hM : P M = 0 := by
    rw [hMdef]
    exact measure_union_null hN hMbad
  have hMrc : ∀ ω ∉ M, IsRightContinuous fun t ↦ X t ω := by
    intro ω hω
    exact hNrc ω (fun hNω ↦ hω (Or.inl hNω))
  obtain ⟨hAad, hArc, hAX⟩ := zeroOn_properties h𝓕 hX hM hMrc
  refine ⟨zeroOn M X, ?_, hAX⟩
  have hzero : ∀ ω, zeroOn M X 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ M
    · simp [zeroOn, hω]
    · have hgoodω : X 0 ω = 0 ∧ Monotone fun t ↦ X t ω := by
        by_contra hcon
        exact hω (Or.inr hcon)
      simp [zeroOn, hω, hgoodω.1]
  have hmono : ∀ ω, Monotone fun t ↦ zeroOn M X t ω := by
    intro ω
    by_cases hω : ω ∈ M
    · have hconst : (fun t ↦ zeroOn M X t ω) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp [zeroOn, hω]
      rw [hconst]
      exact monotone_const
    · have hgoodω : X 0 ω = 0 ∧ Monotone fun t ↦ X t ω := by
        by_contra hcon
        exact hω (Or.inr hcon)
      have hfun : (fun t ↦ zeroOn M X t ω) = fun t ↦ X t ω := by
        funext t
        simp [zeroOn, hω]
      rw [hfun]
      exact hgoodω.2
  exact ⟨hAad, hzero, hmono, hArc⟩

omit [IsProbabilityMeasure P] in
/-- A real-valued function supported on a null set is measurable for every stage of a complete
filtration. -/
private lemma measurable_of_null_indicator (h𝓕 : 𝓕.IsCompleteFor P) {N : Set Ω} (hN : P N = 0)
    (f : Ω → ℝ) : Measurable[𝓕 0] (N.indicator f) := by
  intro B hB
  by_cases h0 : (0 : ℝ) ∈ B
  · have hsub : (N.indicator f) ⁻¹' Bᶜ ⊆ N := by
      intro ω hω
      by_contra hωN
      simp only [Set.mem_preimage, Set.indicator_of_notMem hωN, Set.mem_compl_iff] at hω
      exact hω h0
    have hnull : P ((N.indicator f) ⁻¹' Bᶜ) = 0 := measure_mono_null hsub hN
    have hmeas : MeasurableSet[𝓕 0] ((N.indicator f) ⁻¹' Bᶜ) :=
      h𝓕.measurableSet_of_null 0 _ hnull
    have heq : (N.indicator f) ⁻¹' B = ((N.indicator f) ⁻¹' Bᶜ)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      tauto
    rw [heq]
    exact hmeas.compl
  · have hsub : (N.indicator f) ⁻¹' B ⊆ N := by
      intro ω hω
      by_contra hωN
      simp only [Set.mem_preimage, Set.indicator_of_notMem hωN] at hω
      exact h0 hω
    exact h𝓕.measurableSet_of_null 0 _ (measure_mono_null hsub hN)

open Classical in
/-- The process obtained by keeping a process on a fixed set and setting it to zero outside. -/
private noncomputable def keepOn (N : Set Ω) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ↦ N.indicator (X t)

omit [IsProbabilityMeasure P] in
/-- A right-continuous process supported on a null set of the initial σ-field is predictable. -/
private lemma isStronglyPredictable_of_null_support
    (h𝓕 : 𝓕.IsCompleteFor P) {N : Set Ω} (hN : P N = 0) {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsStronglyPredictable 𝓕 (keepOn N X) := by
  let Z : ℝ≥0 → Ω → ℝ := keepOn N X
  have hZ0 : ∀ q : ℝ≥0, Measurable[𝓕 0] (Z q) := by
    intro q
    exact measurable_of_null_indicator (𝓕 := 𝓕) h𝓕 hN (X q)
  have hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Z t ω) = fun t ↦ X t ω := by
        funext t
        simp [Z, keepOn, hω]
      rw [hfun]
      exact hrc ω
    · have hfun : (fun t ↦ Z t ω) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp [Z, keepOn, hω]
      rw [hfun]
      exact IsRightContinuous.const
  let grid : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦
    (Nat.ceil (((n : ℝ≥0) + 1) * t) : ℝ≥0) / ((n : ℝ≥0) + 1)
  let u : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ Z (grid n t) ω
  have hgrid_le (n : ℕ) (t : ℝ≥0) : t ≤ grid n t := by
    rw [show grid n t = (Nat.ceil (((n : ℝ≥0) + 1) * t) : ℝ≥0) / ((n : ℝ≥0) + 1) from rfl]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 1)]
    rw [mul_comm t]
    exact_mod_cast Nat.le_ceil (((n : ℝ≥0) + 1) * t)
  have hgrid_lt (n : ℕ) (t : ℝ≥0) : grid n t < t + 1 / ((n : ℝ≥0) + 1) := by
    have hm : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    rw [show grid n t = (Nat.ceil (((n : ℝ≥0) + 1) * t) : ℝ≥0) / ((n : ℝ≥0) + 1) from rfl]
    rw [div_lt_iff₀ hm]
    have hceil : (Nat.ceil (((n : ℝ≥0) + 1) * t) : ℝ≥0) < ((n : ℝ≥0) + 1) * t + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc
      (Nat.ceil (((n : ℝ≥0) + 1) * t) : ℝ≥0) < ((n : ℝ≥0) + 1) * t + 1 := hceil
      _ = (t + 1 / ((n : ℝ≥0) + 1)) * ((n : ℝ≥0) + 1) := by
        field_simp [hm.ne']
  have hgrid_tendsto (t : ℝ≥0) : Tendsto (fun n ↦ grid n t) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hgrid_le n t) fun n ↦ (hgrid_lt n t).le
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hulim : Tendsto (fun n ↦ Function.uncurry (u n)) atTop (𝓝 (Function.uncurry Z)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨t, ω⟩
    have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ Z s ω) (Set.Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.1 (hZrc ω t)
    exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hgrid_tendsto t,
      Filter.Eventually.of_forall (hgrid_le · t)⟩)
  have humeas (n : ℕ) : Measurable[𝓕.predictable] (Function.uncurry (u n)) := by
    let m : ℝ≥0 := (n : ℝ≥0) + 1
    have hm : 0 < m := by positivity
    intro B hB
    have hpre_eq : Function.uncurry (u n) ⁻¹' B =
        (({0} : Set ℝ≥0) ×ˢ (Z 0 ⁻¹' B)) ∪
          ⋃ k : ℕ, Set.Ioc (((k : ℕ) : ℝ≥0) / m) ((((k + 1 : ℕ) : ℝ≥0)) / m) ×ˢ
            (Z ((((k + 1 : ℕ) : ℝ≥0)) / m) ⁻¹' B) := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Function.uncurry_apply_pair, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hmem
        by_cases ht : t = 0
        · subst t
          left
          have hgr : grid n 0 = 0 := by
            simp [grid]
          simpa [u, Z, hgr] using hmem
        · right
          let k : ℕ := Nat.ceil (m * t) - 1
          have hpos : 0 < Nat.ceil (m * t) := by
            apply Nat.ceil_pos.mpr
            exact mul_pos hm (lt_of_le_of_ne zero_le (Ne.symm ht))
          have hk : Nat.ceil (m * t) = k + 1 := by
            dsimp [k]
            omega
          have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
          have hdiv1 : ((k : ℕ) : ℝ≥0) / m < t := by
            rw [div_lt_iff₀ hm]
            simpa [mul_comm] using hI.1
          have hdiv2 : t ≤ ((((k + 1 : ℕ) : ℝ≥0)) / m) := by
            rw [le_div_iff₀ hm]
            simpa [mul_comm] using hI.2
          refine ⟨k, ⟨hdiv1, hdiv2⟩, ?_⟩
          have hgr : grid n t = (((k + 1 : ℕ) : ℝ≥0) / m) := by
            simp [grid, m, hk]
          simpa [u, Z, hgr] using hmem
      · rintro (⟨rfl, hmem⟩ | ⟨k, ⟨h1, h2⟩, hmem⟩)
        · have hgr : grid n 0 = 0 := by simp [grid]
          simpa [u, Z, hgr] using hmem
        · have hI1 : ((k : ℕ) : ℝ≥0) < m * t := by
            have h1' := (div_lt_iff₀ hm).mp h1
            simpa [mul_comm] using h1'
          have hI2 : m * t ≤ (((k + 1 : ℕ) : ℝ≥0)) := by
            have h2' := (le_div_iff₀ hm).mp h2
            simpa [mul_comm] using h2'
          have hceil : Nat.ceil (m * t) = k + 1 :=
            (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨hI1, hI2⟩
          have hgr : grid n t = (((k + 1 : ℕ) : ℝ≥0) / m) := by
            simp [grid, m, hceil]
          simpa [u, Z, hgr] using hmem
    rw [hpre_eq]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k ↦ ?_)
    · simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕)
        (s := Z 0 ⁻¹' B) (hZ0 0 hB)
    · have hZi0 : MeasurableSet[𝓕 0] (Z ((((k + 1 : ℕ) : ℝ≥0)) / m) ⁻¹' B) :=
        hZ0 ((((k + 1 : ℕ) : ℝ≥0)) / m) hB
      have hZi : MeasurableSet[𝓕 ((((k : ℕ) : ℝ≥0) / m))] (Z ((((k + 1 : ℕ) : ℝ≥0)) / m) ⁻¹' B) :=
        𝓕.mono zero_le _ hZi0
      exact measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) (((k : ℕ) : ℝ≥0) / m)
        ((((k + 1 : ℕ) : ℝ≥0)) / m) hZi
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (humeas n).stronglyMeasurable) hulim

omit [IsProbabilityMeasure P] in
/-- A process supported on a null set and right-continuous every path is predictable. -/
private lemma isStronglyPredictable_of_null_indicator
    (h𝓕 : 𝓕.IsCompleteFor P) {N : Set Ω} (hN : P N = 0) {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ N.indicator (X t) ω) := by
  exact isStronglyPredictable_of_null_support (𝓕 := 𝓕) h𝓕 hN hrc

omit [IsProbabilityMeasure P] in
/-- The null sets of the chapter, second half: for a complete filtration, a process with
right-continuous paths for every `ω` which is indistinguishable from a predictable process is
predictable. -/
theorem isStronglyPredictable_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyPredictable 𝓕 Y) (hXY : Indistinguishable P X Y)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsStronglyPredictable 𝓕 X := by
  classical
  set N : Set Ω := {ω | ∃ t : ℝ≥0, X t ω ≠ Y t ω} with hNdef
  have hXY' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω := hXY
  have hN : P N = 0 := by
    have hN' : ∀ᵐ ω ∂P, ¬ ∃ t : ℝ≥0, X t ω ≠ Y t ω := by
      filter_upwards [hXY'] with ω hω h
      rcases h with ⟨t, ht⟩
      exact ht (hω t)
    rw [ae_iff] at hN'
    simpa [N] using hN'
  have hNm : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let W : ℝ≥0 → Ω → ℝ := zeroOn N Y
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => N.indicator (X t) ω
  have hW : IsStronglyPredictable 𝓕 W := by
    have hunivN : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ N) := by
      have h0 : MeasurableSet[𝓕.predictable] (({0} : Set ℝ≥0) ×ˢ N) := by
        simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := N) hNm
      have hpos : MeasurableSet[𝓕.predictable] (Set.Ioi (0 : ℝ≥0) ×ˢ N) :=
        measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) hNm
      have hset : Set.univ ×ˢ N = (({0} : Set ℝ≥0) ×ˢ N) ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ N) := by
        ext p
        rcases p with ⟨t, ω⟩
        constructor
        · intro h
          simp only [Set.mem_prod, Set.mem_univ, true_and] at h
          by_cases ht : t = 0
          · left
            simp only [Set.mem_prod, Set.mem_singleton_iff]
            exact ⟨ht, h⟩
          · right
            simp only [Set.mem_prod, Set.mem_Ioi]
            exact ⟨lt_of_le_of_ne zero_le (Ne.symm ht), h⟩
        · intro h
          simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at h
          simp only [Set.mem_prod, Set.mem_univ, true_and]
          exact h.elim (fun hh ↦ hh.2) (fun hh ↦ hh.2)
      rw [hset]
      exact h0.union hpos
    have hite : StronglyMeasurable[𝓕.predictable]
        (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ N then (0 : ℝ) else Function.uncurry Y p) :=
      StronglyMeasurable.ite hunivN stronglyMeasurable_const hY
    show StronglyMeasurable[𝓕.predictable] (Function.uncurry W)
    convert hite using 1
    ext p
    rcases p with ⟨t, ω⟩
    by_cases hω : ω ∈ N <;> simp [W, zeroOn, hω]
  have hZ : IsStronglyPredictable 𝓕 Z :=
    isStronglyPredictable_of_null_indicator (𝓕 := 𝓕) h𝓕 hN hrc
  have hsum : StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => Function.uncurry W p + Function.uncurry Z p) :=
    hW.add hZ
  show StronglyMeasurable[𝓕.predictable] (Function.uncurry X)
  convert hsum using 1
  ext p
  rcases p with ⟨t, ω⟩
  by_cases hω : ω ∈ N
  · simp [W, Z, zeroOn, hω]
  · have hXYω : X t ω = Y t ω := by
      by_contra hneq
      exact hω ⟨t, hneq⟩
    simp [W, Z, zeroOn, hω, hXYω]

private lemma pathJump_zero' (x : ℝ≥0 → ℝ) : pathJump x 0 = 0 := by
  have hleft : Function.leftLim x 0 = x 0 := by
    apply leftLim_eq_of_isBot
    intro b
    exact bot_le
  simp [pathJump, hleft]

private lemma exists_left_near_of_jump {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {t b : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (hbt : b < t)
    (hjump : ε ≤ |pathJump x t|) :
    ∃ s : ℝ≥0, b < s ∧ s < t ∧ ε / 2 ≤ |x s - x t| := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  let l := Function.leftLim x t
  have hlim : Tendsto x (𝓝[<] t) (𝓝 l) := hx.tendsto_nhdsLT_leftLim t
  have hball : ∀ᶠ s in 𝓝[<] t, dist (x s) l < ε / 2 :=
    hlim.eventually (Metric.ball_mem_nhds l (half_pos hε))
  have hgt : ∀ᶠ s in 𝓝[<] t, b < s :=
    (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  obtain ⟨s, hball, hbgt, hst⟩ := (hball.and (hgt.and hlt)).exists
  refine ⟨s, hbgt, hst, ?_⟩
  have hdist : |x s - l| < ε / 2 := by simpa [Real.dist_eq] using hball
  have harg : (x s - l) - (x s - x t) = x t - l := by ring
  have htri : |x t - l| ≤ |x s - l| + |x s - x t| := by
    calc
      |x t - l| = |(x s - l) - (x s - x t)| := by rw [harg]
      _ ≤ |x s - l| + |x s - x t| := abs_sub _ _
  have hpath : |x t - l| = |pathJump x t| := rfl
  have : ε / 2 < |x s - x t| := by linarith
  exact le_of_lt this

private lemma finite_jumps_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ ε ≤ |pathJump x t|}.Finite := by
  set S : Set ℝ≥0 := {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ ε ≤ |pathJump x t|} with hS
  by_contra hfin
  have hInf : S.Infinite := hfin
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hInf
  let u : ℕ → ℝ≥0 := fun n => (e n).1
  have hu_mem (n : ℕ) : u n ≤ (N : ℝ≥0) := (e n).2.1
  have hu_jump (n : ℕ) : ε ≤ |pathJump x (u n)| := (e n).2.2
  obtain ⟨a, haK, φ, hφ, hφtend⟩ := isCompact_Icc.tendsto_subseq
    (x := u) (fun n => ⟨bot_le, hu_mem n⟩)
  let v : ℕ → ℝ≥0 := fun n => u (φ n)
  have hv_tend : Tendsto v atTop (𝓝 a) := by
    simpa [v, Function.comp_def] using hφtend
  have hv_mem (n : ℕ) : v n ≤ (N : ℝ≥0) ∧ ε ≤ |pathJump x (v n)| := (e (φ n)).2
  have hv_inj : Function.Injective v := by
    intro m n hmn
    exact hφ.injective (e.injective (Subtype.ext hmn))
  have hnev : ∀ᶠ n in atTop, v n ≠ a := by
    have hsub : ({n : ℕ | v n = a}).Subsingleton := by
      intro m hm n hn
      exact hv_inj (hm.trans hn.symm)
    have hfin' : ({n : ℕ | v n = a}).Finite := hsub.finite
    obtain ⟨M, hM⟩ := hfin'.bddAbove
    filter_upwards [eventually_gt_atTop M] with n hn hvn
    have hle : n ≤ M := hM hvn
    exact not_lt_of_ge hle hn
  have ha0 : (0 : ℝ≥0) ≤ a := haK.1
  have hcontra_right (ψ : ℕ → ℕ) (hψmono : StrictMono ψ)
      (hψgt : ∀ n, a < v (ψ n)) : False := by
    let w : ℕ → ℝ≥0 := fun n => v (ψ n)
    have hw_tend : Tendsto w atTop (𝓝 a) := by
      simpa [w, Function.comp_def] using hv_tend.comp hψmono.tendsto_atTop
    have hw_gt (n : ℕ) : a < w n := hψgt n
    have hw_jump (n : ℕ) : ε ≤ |pathJump x (w n)| := (hv_mem (ψ n)).2
    choose s hs_bound hs_lt hs_abs using fun n => exists_left_near_of_jump hx hε
      (lt_of_le_of_lt ha0 (hw_gt n)) (hw_gt n) (hw_jump n)
    have hs_tend : Tendsto s atTop (𝓝 a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend
        (fun n => (hs_bound n).le) (fun n => (hs_lt n).le)
    have hw_mem : Tendsto w atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hw_tend, Filter.Eventually.of_forall hw_gt⟩
    have hs_mem : Tendsto s atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hs_tend, Filter.Eventually.of_forall hs_bound⟩
    have hxw : Tendsto (fun n => x (w n)) atTop (𝓝 (x a)) := by
      simpa [Function.comp_def] using (hx.isRightContinuous a).tendsto.comp hw_mem
    have hxs : Tendsto (fun n => x (s n)) atTop (𝓝 (x a)) := by
      simpa [Function.comp_def] using (hx.isRightContinuous a).tendsto.comp hs_mem
    have hdiff : Tendsto (fun n => x (s n) - x (w n)) atTop (𝓝 0) := by
      simpa using hxs.sub hxw
    have hdist : Tendsto (fun n => |x (s n) - x (w n)|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hdiff.norm
    obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (half_pos hε))).exists
    exact absurd hn (not_lt.mpr (hs_abs n))
  have hcontra_left (ψ : ℕ → ℕ) (hψmono : StrictMono ψ)
      (hψlt : ∀ n, v (ψ n) < a) : False := by
    let w : ℕ → ℝ≥0 := fun n => v (ψ n)
    have hw_tend : Tendsto w atTop (𝓝 a) := by
      simpa [w, Function.comp_def] using hv_tend.comp hψmono.tendsto_atTop
    have hw_lt (n : ℕ) : w n < a := hψlt n
    have hw_jump (n : ℕ) : ε ≤ |pathJump x (w n)| := (hv_mem (ψ n)).2
    have hw_pos (n : ℕ) : 0 < w n := by
      have hpe : 0 < |pathJump x (w n)| := lt_of_lt_of_le hε (hw_jump n)
      have hne : w n ≠ 0 := by
        intro h0
        rw [h0, pathJump_zero', abs_zero] at hpe
        exact lt_irrefl _ hpe
      exact pos_iff_ne_zero.mpr hne
    let b : ℕ → ℝ≥0 := fun n => w n * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have hb_lt (n : ℕ) : b n < w n := by
      have hfac : ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact lt_add_one (n : ℝ≥0)
      have := mul_lt_mul_of_pos_left hfac (hw_pos n)
      simpa [b] using this
    choose s hs_bound hs_lt hs_abs using fun n => exists_left_near_of_jump hx hε
      (hw_pos n) (hb_lt n) (hw_jump n)
    have hfac_tend : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) 1
    have hb_tend : Tendsto b atTop (𝓝 a) := by
      have := hw_tend.mul hfac_tend
      simpa [b] using this
    have hs_tend : Tendsto s atTop (𝓝 a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hb_tend hw_tend
        (fun n => (hs_bound n).le) (fun n => (hs_lt n).le)
    have hs_lt_a (n : ℕ) : s n < a := lt_trans (hs_lt n) (hw_lt n)
    have hw_mem : Tendsto w atTop (𝓝[<] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hw_tend, Filter.Eventually.of_forall hw_lt⟩
    have hs_mem : Tendsto s atTop (𝓝[<] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hs_tend, Filter.Eventually.of_forall hs_lt_a⟩
    have hxw : Tendsto (fun n => x (w n)) atTop (𝓝 (Function.leftLim x a)) := by
      simpa [Function.comp_def] using (hx.tendsto_nhdsLT_leftLim a).comp hw_mem
    have hxs : Tendsto (fun n => x (s n)) atTop (𝓝 (Function.leftLim x a)) := by
      simpa [Function.comp_def] using (hx.tendsto_nhdsLT_leftLim a).comp hs_mem
    have hdiff : Tendsto (fun n => x (s n) - x (w n)) atTop (𝓝 0) := by
      simpa using hxs.sub hxw
    have hdist : Tendsto (fun n => |x (s n) - x (w n)|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hdiff.norm
    obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (half_pos hε))).exists
    exact absurd hn (not_lt.mpr (hs_abs n))
  by_cases hfreq : ∃ᶠ n in atTop, a < v n
  · obtain ⟨ψ, hψmono, hψgt⟩ := extraction_of_frequently_atTop hfreq
    exact hcontra_right ψ hψmono hψgt
  · rw [not_frequently] at hfreq
    have hevlt : ∀ᶠ n in atTop, v n < a :=
      (hnev.and hfreq).mono fun n h => lt_of_le_of_ne (le_of_not_gt h.2) h.1
    obtain ⟨ψ, hψmono, hψlt⟩ := extraction_of_frequently_atTop hevlt.frequently
    exact hcontra_left ψ hψmono hψlt

private lemma countable_jump_set_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    Set.Countable {t : ℝ≥0 | pathJump x t ≠ 0} := by
  let F : ℕ → ℕ → Set ℝ≥0 := fun N n =>
    {t : ℝ≥0 | t ≤ (N : ℝ≥0) ∧ (1 / ((n : ℝ) + 1)) ≤ |pathJump x t|}
  have hFf (N n : ℕ) : (F N n).Finite := by
    apply finite_jumps_of_isCadlag hx N (ε := 1 / ((n : ℝ) + 1))
    positivity
  refine Set.Countable.mono ?_ (Set.countable_iUnion fun N => Set.countable_iUnion fun n => (hFf N n).countable)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (abs_pos.mpr ht)
  refine Set.mem_iUnion.2 ⟨Nat.ceil t, Set.mem_iUnion.2 ⟨n, ?_⟩⟩
  exact ⟨Nat.le_ceil t, le_of_lt hn⟩

private lemma pathMeasure_singleton_continuous {a : ℝ≥0 → ℝ} (hmono : Monotone a)
    (hrc : IsRightContinuous a) (hcont : Continuous a) (t : ℝ≥0) :
    pathMeasure a {t} = 0 := by
  have hsf : (hmono.stieltjesFunction : ℝ≥0 → ℝ) = a := by
    funext s
    rw [hmono.stieltjesFunction_eq s]
    exact (hmono.continuousWithinAt_Ioi_iff_rightLim_eq).mp (hrc s)
  have hleft : Function.leftLim a t = a t := by
    have hcontIic : ContinuousWithinAt a (Set.Iic t) t := hcont.continuousAt.continuousWithinAt
    exact hcontIic.leftLim_eq
  have hpath : pathMeasure a = hmono.stieltjesFunction.measure := by
    simp [pathMeasure, hmono]
  rw [hpath, StieltjesFunction.measure_singleton, hsf, hleft, sub_self, ENNReal.ofReal_zero]

private lemma integral_pathJump_pathMeasure_eq_zero {a x : ℝ≥0 → ℝ}
    (hmono : Monotone a) (hrc : IsRightContinuous a) (hcont : Continuous a) (hx : IsCadlag x) :
    ∫ t, pathJump x t ∂pathMeasure a = 0 := by
  let J : Set ℝ≥0 := {t | pathJump x t ≠ 0}
  have hcount : J.Countable := countable_jump_set_of_isCadlag hx
  have hsing : ∀ t : ℝ≥0, pathMeasure a {t} = 0 :=
    pathMeasure_singleton_continuous hmono hrc hcont
  have hJμ : pathMeasure a J = 0 := by
    rw [← Set.biUnion_of_singleton J, measure_biUnion_null_iff hcount]
    intro t ht
    exact hsing t
  have hae : ∀ᵐ t ∂pathMeasure a, t ∉ J := by
    rw [ae_iff]
    simpa [J] using hJμ
  have hzero : (fun t => pathJump x t) =ᵐ[pathMeasure a] 0 := by
    filter_upwards [hae] with t ht
    by_contra hne
    exact ht hne
  exact integral_eq_zero_of_ae hzero

omit [IsProbabilityMeasure P] in
/-- Check of `IsNatural`: an integrable increasing process with continuous paths is natural. -/
theorem isNatural_of_continuous {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hint : HasIntegrableLimit P A)
    (hcont : ∀ ω, Continuous fun t ↦ A t ω) : IsNatural 𝓕 P A := by
  refine ⟨hA, hint, ?_⟩
  intro M hM
  have hzero_ae : ∀ᵐ ω ∂P,
      stieltjesIntegral (fun t ω ↦ pathJump (fun s ↦ M s ω) t) A ω = 0 := by
    filter_upwards [hM.isCadlag] with ω hcad
    have hmono : Monotone fun t ↦ A t ω := hA.mono ω
    have hrc : IsRightContinuous fun t ↦ A t ω := hA.isRightContinuous ω
    have hcontr : Continuous fun t ↦ A t ω := hcont ω
    have hzero := integral_pathJump_pathMeasure_eq_zero hmono hrc hcontr hcad
    simpa [stieltjesIntegral] using hzero
  exact integral_eq_zero_of_ae hzero_ae

end Kallenberg.Internal.Compensator
