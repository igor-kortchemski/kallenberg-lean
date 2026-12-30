/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.CanonicalWeakSolutions
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Order.Cadlag

/-! # Strong existence on every sample space, for complete filtrations

Used for the statements of `Kallenberg.StochasticEquations.StochasticEquations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticEquations

/-- If a continuous process is adapted to the right-continuous enlargement `𝓕.rightCont` of a
filtration `𝓕`, and its initial value agrees almost surely with an `𝓕 0`-measurable random variable,
then the process is adapted to `𝓕` when `𝓕` is complete. -/
theorem adapted_of_adapted_rightCont {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → C(ℝ≥0, E)}
    (hX : Adapted 𝓕.rightCont fun t ω ↦ X ω t)
    {ξ : Ω → E} (hξ : Measurable[𝓕 0] ξ) (h0 : ∀ᵐ ω ∂P, X ω 0 = ξ ω) :
    Adapted 𝓕 fun t ω ↦ X ω t := by
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · exact measurable_of_ae_eq_of_isCompleteFor h𝓕 hξ h0
  · have htpos : 0 < t := pos_of_ne_zero ht
    obtain ⟨v, -, hvpos, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
    let s : ℕ → ℝ≥0 := fun n => t - v n
    have hst_lt : ∀ n, s n < t := fun n => tsub_lt_self htpos (hvpos n)
    have hst_tendsto : Tendsto s atTop (𝓝 t) := by
      have h : Tendsto (fun n : ℕ => t - v n) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub hv0
      simpa [s] using h
    have hmeas : ∀ n, Measurable[𝓕 t] (fun ω ↦ X ω (s n)) := by
      intro n
      refine (hX (s n)).mono ?_ le_rfl
      rw [Filtration.rightCont_eq]
      exact iInf₂_le t (hst_lt n)
    have hlim : Tendsto (fun n : ℕ => fun ω => X ω (s n)) atTop (𝓝 (fun ω => X ω t)) := by
      rw [tendsto_pi_nhds]
      intro ω
      exact ((X ω).continuous.tendsto t).comp hst_tendsto
    exact @measurable_of_tendsto_metrizable Ω E (𝓕 t) _ _ _ _ (fun n ω ↦ X ω (s n)) (fun ω ↦ X ω t) hmeas hlim

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Check of `StrongExistence`: if strong existence holds on sample spaces in `Type`, then there is
a strong solution on every sample space, also when the filtration is complete but not
right-continuous. The solution is adapted to that filtration and solves the equation for its
right-continuous enlargement. -/
theorem exists_isSDESolution_of_strongExistence (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) {ξ : Ω → Fin d → ℝ} (hξ : Measurable[𝓕 0] ξ) (hex : StrongExistence σ b (P.map ξ)) :
    ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsSDESolution σ b 𝓕.rightCont P B X ∧ Adapted 𝓕 (fun t ω ↦ X ω t) ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  let T := (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))
  let π : Ω → T := fun ω ↦ (ξ ω, B ω)
  let W : ℝ≥0 → T → EuclideanSpace ℝ (Fin r) := fun t y ↦ y.2 t
  let Q : Measure T := P.map π
  -- Step 1: right-continuous complete filtration and Brownian motion
  have hRC : 𝓕.rightCont.IsRightContinuous := inferInstance
  have h𝓕rc : 𝓕.rightCont.IsCompleteFor P := by
    refine ⟨h𝓕.isComplete, fun t A hA ↦ ?_⟩
    exact (𝓕.le_rightCont t) A (h𝓕.measurableSet_of_null t A hA)
  have hBrc : IsFiltrationBrownianVec 𝓕.rightCont P fun t ω ↦ B ω t := by
    refine ⟨hB.isBrownianVec, ?_⟩
    exact Kallenberg.Internal.LevyProcesses.hasIndepFutureIncrements_rightCont
      (ae_of_all _ fun ω ↦ (B ω).continuous.isRightContinuous) hB.hasIndepFutureIncrements
  -- Step 2: the canonical space and the driver filtration
  have hπ : Measurable π := by
    have hξm : Measurable ξ := hξ.mono (𝓕.le 0) le_rfl
    have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
      (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
    exact hξm.prodMk hBm
  have hle : ∀ t : ℝ≥0, (driverFiltration d r t).comap π ≤ 𝓕 t := by
    intro t
    change (MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)).comap π ≤ 𝓕 t
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine sup_le ?_ ?_
    · have h1 : (Prod.fst ∘ π) = ξ := rfl
      rw [h1]
      exact (hξ.comap_le).trans (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))
    · have h2 : (Prod.snd ∘ π) = B := rfl
      rw [h2]
      change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin r)) ↦ x s) inferInstance).comap B ≤ 𝓕 t
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact iSup₂_le fun s hs ↦ (hB.hasIndepFutureIncrements.adapted s).comap_le.trans (𝓕.mono hs)
  have hW : Adapted (driverFiltration d r) W := by
    intro t
    have heval : Measurable[evalFiltration (EuclideanSpace ℝ (Fin r)) t]
        (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin r)) ↦ x t) := by
      apply Measurable.of_comap_le
      dsimp [evalFiltration, Filtration.induced]
      exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) =>
        MeasurableSpace.comap (fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) => x s) inferInstance) t le_rfl
    have h_snd : @Measurable T (C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (driverFiltration d r t)
        (evalFiltration (EuclideanSpace ℝ (Fin r)) t) Prod.snd := by
      apply Measurable.of_comap_le
      dsimp [driverFiltration]
      exact le_sup_right
    exact heval.comp h_snd
  have hBmap : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ W t (π ω) := by
    simpa [W, π] using hB
  obtain ⟨-, hWaug⟩ := isFiltrationBrownianVec_map hπ hle hW
    (ae_of_all _ fun y ↦ (y.2 : C(ℝ≥0, EuclideanSpace ℝ (Fin r))).continuous) hBmap
  -- Step 3: the basic triple on the canonical space
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hQc : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  let 𝓖 := (driverFiltration d r).augmentation Q
  obtain ⟨⟨hRC𝓖, h𝓖, hle𝓖⟩, -⟩ := Kallenberg.augmentation_isLeast (driverFiltration d r) Q
  have hξ' : Measurable[𝓖 0] (fun y : T ↦ y.1) := by
    have hfst : @Measurable T (Fin d → ℝ) (driverFiltration d r 0) _ Prod.fst := by
      apply Measurable.of_comap_le
      dsimp [driverFiltration]
      exact le_sup_left
    exact hfst.mono (hle𝓖 0) le_rfl
  have hBT : IsBasicTriple 𝓖 Q.completion (Prod.snd : T → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (fun y : T ↦ y.1) :=
    ⟨hRC𝓖, h𝓖, hWaug, hξ'⟩
  have hQfst : Q.map (fun y : T ↦ y.1) = P.map ξ := by
    dsimp [Q]
    rw [Measure.map_map measurable_fst hπ]
    rfl
  have hQfstc : Q.completion.map (fun y : NullMeasurableSpace T Q ↦ (y : T).1) = P.map ξ := by
    rw [Kallenberg.Internal.BrownianCalculus.map_completion_eq Q measurable_fst.aemeasurable]
    exact hQfst
  obtain ⟨X₀, hX₀sol, hX₀0⟩ :=
    hex (NullMeasurableSpace T Q) inferInstance Q.completion 𝓖
      (Prod.snd : NullMeasurableSpace T Q → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
      (fun y : NullMeasurableSpace T Q ↦ (y : T).1) hQc hBT hQfstc
  let X : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ X₀ (π ω)
  -- Step 4: adaptedness to the right-continuous filtration and equality of law
  have hle_rc : ∀ t : ℝ≥0, (driverFiltration d r t).comap π ≤ 𝓕.rightCont t :=
    fun t ↦ (hle t).trans (𝓕.le_rightCont t)
  have hXadapt_rc : Adapted 𝓕.rightCont fun t ω ↦ X ω t := by
    intro t
    let π' : Ω → NullMeasurableSpace T Q := fun ω ↦ π ω
    have hπaug : Measurable[𝓕.rightCont t, 𝓖 t] π' :=
      Measurable.of_comap_le (comap_augmentation_le hRC h𝓕rc hπ hle_rc t)
    have hcomp := (hX₀sol.adapted t).comp hπaug
    exact hcomp
  have hmp := measurePreserving_completion_map h𝓕.isComplete hπ
  have hX₀m : Measurable (α := NullMeasurableSpace T Q) X₀ :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX₀sol.adapted t).mono (𝓖.le t) le_rfl
  have hBm' : Measurable (α := NullMeasurableSpace T Q)
      (Prod.snd : NullMeasurableSpace T Q → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_
    exact (hWaug.hasIndepFutureIncrements.adapted t).mono (𝓖.le t) le_rfl
  let F : NullMeasurableSpace T Q → C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) :=
    fun y ↦ (X₀ y, (Prod.snd : NullMeasurableSpace T Q → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) y)
  have hF : Measurable (α := NullMeasurableSpace T Q) F := hX₀m.prodMk hBm'
  have hlaw : P.map (fun ω ↦ (X ω, B ω)) = Q.completion.map F := by
    symm
    rw [← hmp.map_eq, Measure.map_map hF hmp.measurable]
    rfl
  have hX0 : ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
    have h := hmp.quasiMeasurePreserving.ae hX₀0
    simpa [X, π] using h
  have hXadapt : Adapted 𝓕 fun t ω ↦ X ω t :=
    adapted_of_adapted_rightCont h𝓕 hXadapt_rc hξ hX0
  have hXsol : IsSDESolution σ b 𝓕.rightCont P B X :=
    IsSDESolution.of_map_eq hσ hb hX₀sol hRC h𝓕rc hBrc hXadapt_rc hlaw
  exact ⟨X, hXsol, hXadapt, hX0⟩

end Kallenberg.Internal.StochasticEquations
