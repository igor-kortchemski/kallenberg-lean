/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.SequenceStopping
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks

/-! # Auxiliary results: Shifts, prediction sequence, predictable times

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.FiltrationSymmetries`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] {𝓕 : Filtration ℕ m}

/-- A `WithTop ℕ` value that is not `⊤` is the coercion of its `untopD` value. -/
private lemma coe_untopD_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) :
    ((x.untopD 0 : ℕ) : WithTop ℕ) = x := by
  cases x with
  | top => contradiction
  | coe n => exact congrArg (fun k : ℕ => (k : WithTop ℕ)) (WithTop.untopD_coe 0 n)

/-- Truncating a bounded `WithTop ℕ` value at `M` and reading it back gives the truncated value. -/
private lemma coe_untopD_min (a : WithTop ℕ) (M : ℕ) :
    (((min a ((M : ℕ) : WithTop ℕ)).untopD 0 : ℕ) : WithTop ℕ) = min a ((M : ℕ) : WithTop ℕ) := by
  apply coe_untopD_of_ne_top
  exact ne_top_of_le_ne_top (by simp) (min_le_right _ _)

/-- The events `{M < τ}` decrease to `{τ = ⊤}`, so under almost sure finiteness their probabilities
tend to `0`. -/
private lemma tendsto_measure_gt_stoppingTime {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Tendsto (fun M : ℕ => P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω}) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun M => {ω | ((M : ℕ) : WithTop ℕ) < τ ω}
  have hA_meas : ∀ M, NullMeasurableSet (A M) P := by
    intro M
    exact (hτ.measurable' measurableSet_Ioi).nullMeasurableSet
  have hA_anti : Antitone A := by
    intro i j hij ω hijω
    have hij' : ((i : ℕ) : WithTop ℕ) ≤ ((j : ℕ) : WithTop ℕ) := by exact_mod_cast hij
    exact lt_of_le_of_lt hij' hijω
  have hA_inter : (⋂ M : ℕ, A M) = {ω : Ω | τ ω = ⊤} := by
    ext ω
    simp only [Set.mem_iInter, A, Set.mem_ofPred_eq]
    constructor
    · intro h
      cases hval : τ ω with
      | top => rfl
      | coe n =>
          have h' := h (n + 1)
          rw [hval] at h'
          simp only [Nat.cast_withTop, WithTop.coe_lt_coe] at h'
          omega
    · intro h M
      rw [h]
      simp
  have hzero : P {ω : Ω | τ ω = ⊤} = 0 := by
    rw [ae_iff] at hfin
    simpa using hfin
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := A) hA_meas hA_anti ⟨0, measure_ne_top P _⟩
  rw [hA_inter, hzero] at hlim
  change Tendsto (fun M : ℕ => P (A M)) atTop (𝓝 0) at hlim
  simpa [A] using hlim

/-- Check of `IsStronglyStationary`: the property extends to the optional times that are finite
almost surely only. -/
theorem identDistrib_shift_of_isStronglyStationary {ξ : ℕ → Ω → S} (hξ : IsStronglyStationary 𝓕 ξ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IdentDistrib (fun ω i ↦ ξ (i + (τ ω).untopD 0) ω) (fun ω i ↦ ξ i ω) P P := by
  let f : Ω → (ℕ → S) := fun ω i => ξ (i + (τ ω).untopD 0) ω
  let g : Ω → (ℕ → S) := fun ω i => ξ i ω
  let τM : ℕ → Ω → ℕ := fun M ω => (min (τ ω) ((M : ℕ) : WithTop ℕ)).untopD 0
  let fM : ℕ → Ω → (ℕ → S) := fun M ω i => ξ (i + τM M ω) ω
  have hξ_meas : ∀ k, Measurable (ξ k) := fun k => (hξ.measurable k).mono (𝓕.le (k + 1)) le_rfl
  have hf_meas : Measurable f := measurable_shift_of_measurable hξ_meas ((WithTop.measurable_untopD 0).comp hτ.measurable')
  have hg_meas : Measurable g := measurable_pi_iff.mpr hξ_meas
  have hτM_stop : ∀ M, IsStoppingTime 𝓕 (fun ω => (τM M ω : WithTop ℕ)) := by
    intro M
    have h := hτ.min_const M
    convert h using 1
    ext ω
    exact coe_untopD_min (τ ω) M
  have hM_ident : ∀ M, IdentDistrib (fM M) g P P := by
    intro M
    exact hξ.identDistrib (τM M) (hτM_stop M)
  have hlim : Tendsto (fun M : ℕ => P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω}) atTop (𝓝 0) :=
    tendsto_measure_gt_stoppingTime hτ hfin
  have heq_on : ∀ (M : ℕ) (ω : Ω), τ ω ≤ ((M : ℕ) : WithTop ℕ) → f ω = fM M ω := by
    intro M ω hle
    funext i
    simp only [f, fM, τM]
    congr 2
    rw [min_eq_left hle]
  have hmapM : ∀ M, ∀ B : Set (ℕ → S), MeasurableSet B →
      P ((fM M) ⁻¹' B) = P (g ⁻¹' B) := by
    intro M B hB
    have hmap := (hM_ident M).map_eq
    have h := congrArg (fun μ : Measure (ℕ → S) => μ B) hmap
    simpa only [Measure.map_apply_of_aemeasurable (hM_ident M).aemeasurable_fst hB,
      Measure.map_apply_of_aemeasurable (hM_ident M).aemeasurable_snd hB] using h
  have hpert1 : ∀ M, ∀ B : Set (ℕ → S), MeasurableSet B →
      P (f ⁻¹' B) ≤ P (g ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := by
    intro M B hB
    have hsub : f ⁻¹' B ⊆ (fM M) ⁻¹' B ∪ {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := by
      intro ω hω
      by_cases hle : τ ω ≤ ((M : ℕ) : WithTop ℕ)
      · left
        change fM M ω ∈ B
        rw [← heq_on M ω hle]
        exact hω
      · right
        exact lt_of_not_ge hle
    calc P (f ⁻¹' B) ≤ P ((fM M) ⁻¹' B ∪ {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω}) := measure_mono hsub
      _ ≤ P ((fM M) ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := measure_union_le _ _
      _ = P (g ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := by rw [hmapM M B hB]
  have hpert2 : ∀ M, ∀ B : Set (ℕ → S), MeasurableSet B →
      P (g ⁻¹' B) ≤ P (f ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := by
    intro M B hB
    have hsub : (fM M) ⁻¹' B ⊆ f ⁻¹' B ∪ {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := by
      intro ω hω
      by_cases hle : τ ω ≤ ((M : ℕ) : WithTop ℕ)
      · left
        change f ω ∈ B
        rw [heq_on M ω hle]
        exact hω
      · right
        exact lt_of_not_ge hle
    calc P (g ⁻¹' B) = P ((fM M) ⁻¹' B) := (hmapM M B hB).symm
      _ ≤ P (f ⁻¹' B ∪ {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω}) := measure_mono hsub
      _ ≤ P (f ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω} := measure_union_le _ _
  have hBeq : ∀ B : Set (ℕ → S), MeasurableSet B → P (f ⁻¹' B) = P (g ⁻¹' B) := by
    intro B hB
    have hlim1 : Tendsto (fun M : ℕ => P (g ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω})
        atTop (𝓝 (P (g ⁻¹' B))) := by
      simpa using tendsto_const_nhds.add hlim
    have hupper : P (f ⁻¹' B) ≤ P (g ⁻¹' B) := by
      refine le_of_tendsto_of_tendsto (f := fun _ : ℕ => P (f ⁻¹' B))
        (g := fun M : ℕ => P (g ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω})
        tendsto_const_nhds hlim1 (Eventually.of_forall (hpert1 · B hB))
    have hlim2 : Tendsto (fun M : ℕ => P (f ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω})
        atTop (𝓝 (P (f ⁻¹' B))) := by
      simpa using tendsto_const_nhds.add hlim
    have hlower : P (g ⁻¹' B) ≤ P (f ⁻¹' B) := by
      refine le_of_tendsto_of_tendsto (f := fun _ : ℕ => P (g ⁻¹' B))
        (g := fun M : ℕ => P (f ⁻¹' B) + P {ω : Ω | ((M : ℕ) : WithTop ℕ) < τ ω})
        tendsto_const_nhds hlim2 (Eventually.of_forall (hpert2 · B hB))
    exact le_antisymm hupper hlower
  have hmap : Measure.map f P = Measure.map g P := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable hf_meas.aemeasurable hB,
      Measure.map_apply_of_aemeasurable hg_meas.aemeasurable hB]
    exact hBeq B hB
  exact ⟨hf_meas.aemeasurable, hg_meas.aemeasurable, hmap⟩

omit [MeasurableSpace S] in
/-- Check of `foldedShift`: `(x_1, x_2, x_3, x_4)` becomes `(x_3, x_4, x_2, x_1)` for `k = 2`. -/
theorem foldedShift_two_four (x : Fin 4 → S) : foldedShift 2 x = ![x 2, x 3, x 1, x 0] := by
  ext i
  fin_cases i <;> simp [foldedShift]

/-- A Markov kernel gives `HasCondDistrib` for its conditioning map. -/
private lemma condDistrib_hasCondDistrib_id {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {Y : Ω → T} (hY : @Measurable Ω T m _ Y) :
    let κ : @Kernel Ω T 𝓖 _ := @condDistrib Ω Ω T _ inferInstance inferInstance m 𝓖 Y id P _
    @HasCondDistrib Ω Ω T m 𝓖 _ Y id κ P := by
  intro κ
  have hId : @Measurable Ω Ω m 𝓖 id := measurable_id.mono le_rfl h𝓖
  have hIdAE : @AEMeasurable Ω Ω 𝓖 m id P :=
    @Measurable.aemeasurable Ω Ω m 𝓖 id P hId
  have hYAE : @AEMeasurable Ω T _ m Y P := @Measurable.aemeasurable Ω T m _ Y P hY
  have hpair : @AEMeasurable Ω (Ω × T) (@Prod.instMeasurableSpace Ω T 𝓖 _) m (fun ω => (id ω, Y ω)) P :=
    @AEMeasurable.prodMk Ω Ω T m 𝓖 _ P id Y hIdAE hYAE
  have hmap := @compProd_map_condDistrib Ω Ω T _ inferInstance inferInstance
    m P _ id Y 𝓖 hIdAE hYAE
  refine { aemeasurable := hpair, map_eq := hmap.symm }

/-- [kallenberg2021], formula (4) of Chapter 27: in a Borel space, every sequence has a prediction
sequence. -/
theorem exists_isPredictionSequence [StandardBorelSpace S] {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) :
    ∃ π : ℕ → Ω → Measure (ℕ → S), IsPredictionSequence 𝓕 ξ π P := by
  classical
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  have hNonempty : Nonempty (ℕ → S) := ⟨fun _ => ξ 0 ω₀⟩
  have hStd : StandardBorelSpace (ℕ → S) := inferInstance
  let κ : (n : ℕ) → @Kernel Ω (ℕ → S) (𝓕 n) _ := fun n =>
    @condDistrib Ω Ω (ℕ → S) _ hStd hNonempty m (𝓕 n)
      (fun (ω : Ω) (i : ℕ) => ξ (i + n) ω) id P _
  let π : ℕ → Ω → Measure (ℕ → S) := fun n ω => κ n ω
  refine ⟨π, ?_, ?_⟩
  · intro n
    exact (κ n).measurable
  · intro n
    have hY : Measurable (fun (ω : Ω) (i : ℕ) => ξ (i + n) ω) := measurable_pi_iff.mpr (fun i => hξ (i + n))
    have hMarkov : IsMarkovKernel (κ n) := by
      dsimp [κ]
      infer_instance
    rw [Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_iff_hasCondDistrib (h𝓖 := 𝓕.le n)]
    exact condDistrib_hasCondDistrib_id (m := m) (P := P) (𝓖 := 𝓕 n) (𝓕.le n) hY

/-- Check of the convention on predictable times, [kallenberg2021], before Theorem 27.7: for a time
`τ ≥ 1`, the time `τ - 1` is optional iff the process `1{τ ≤ n}` is predictable. -/
theorem isStoppingTime_sub_one_iff_isStronglyPredictable {τ : Ω → ℕ} (hτ : ∀ ω, 1 ≤ τ ω) :
    IsStoppingTime 𝓕 (fun ω ↦ ((τ ω - 1 : ℕ) : WithTop ℕ)) ↔
      IsStronglyPredictable 𝓕 fun (n : ℕ) (ω : Ω) ↦ if τ ω ≤ n then (1 : ℝ) else 0 := by
  rw [IsStronglyPredictable.iff_measurable_add_one]
  constructor
  · intro hstop
    constructor
    · have hzero : (fun ω : Ω ↦ if τ ω ≤ 0 then (1 : ℝ) else 0) = fun _ => (0 : ℝ) := by
        funext ω
        have hω := hτ ω
        have : ¬ τ ω ≤ 0 := by omega
        simp [this]
      rw [hzero]
      exact stronglyMeasurable_const
    · intro n
      have hsub : MeasurableSet[𝓕 n] {ω : Ω | ((τ ω - 1 : ℕ) : WithTop ℕ) ≤ (n : ℕ)} :=
        hstop n
      have htmp : {ω : Ω | ((τ ω - 1 : ℕ) : WithTop ℕ) ≤ (n : ℕ)} = {ω : Ω | τ ω ≤ n + 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Nat.cast_withTop, WithTop.coe_le_coe]
        have hω := hτ ω
        omega
      have hset : MeasurableSet[𝓕 n] {ω : Ω | τ ω ≤ n + 1} := by
        rw [htmp] at hsub
        exact hsub
      have hfun : (fun ω : Ω ↦ if τ ω ≤ n + 1 then (1 : ℝ) else 0) =
          {ω : Ω | τ ω ≤ n + 1}.indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases h : τ ω ≤ n + 1 <;> simp [Set.indicator, h]
      rw [hfun]
      exact stronglyMeasurable_const.indicator hset
  · rintro ⟨_h0, hn⟩
    intro n
    have hs := hn n
    have hmeas : Measurable[𝓕 n] (fun ω : Ω ↦ if τ ω ≤ n + 1 then (1 : ℝ) else 0) :=
      stronglyMeasurable_iff_measurable.mp hs
    have hset : MeasurableSet[𝓕 n] {ω : Ω | τ ω ≤ n + 1} := by
      have hfun : (fun ω : Ω ↦ if τ ω ≤ n + 1 then (1 : ℝ) else 0) =
          {ω : Ω | τ ω ≤ n + 1}.indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases h : τ ω ≤ n + 1 <;> simp [Set.indicator, h]
      rw [hfun] at hmeas
      exact (measurable_indicator_const_iff (1 : ℝ)).mp hmeas
    have htmp : {ω : Ω | ((τ ω - 1 : ℕ) : WithTop ℕ) ≤ (n : ℕ)} = {ω : Ω | τ ω ≤ n + 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Nat.cast_withTop, WithTop.coe_le_coe]
      have hω := hτ ω
      omega
    change MeasurableSet[𝓕 n] {ω : Ω | ((τ ω - 1 : ℕ) : WithTop ℕ) ≤ (n : ℕ)}
    rw [htmp]
    exact hset

end Kallenberg.Internal.Exchangeability
