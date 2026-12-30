/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Brownian.PathProperties

/-! # Measure completion helpers -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

theorem isProbabilityMeasure_completion (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion :=
  ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩

local instance probabilityMeasureCompletion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.completion :=
  isProbabilityMeasure_completion μ

/-- The restriction of the completion of a measure to the original σ-field is the measure itself. -/
theorem trim_completion_eq :
    (@Measure.trim Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) P.completion
      (le_eventuallyMeasurableSpace (m := m) (l := ae P))) = P := by
  refine Measure.ext fun s hs => ?_
  have h := @trim_measurableSet_eq Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
    P.completion s (le_eventuallyMeasurableSpace (m := m) (l := ae P)) hs
  exact h.trans (Measure.completion_apply P s)

/-- Integrals of a function measurable for the original σ-field do not change under completion. -/
theorem lintegral_completion_eq_of_measurable {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : NullMeasurableSpace Ω P, f x ∂P.completion) = ∫⁻ x : Ω, f x ∂P := by
  have hm : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    le_eventuallyMeasurableSpace (m := m) (l := ae P)
  calc
    (∫⁻ x : NullMeasurableSpace Ω P, f x ∂P.completion)
        = ∫⁻ x : Ω, f x ∂(@Measure.completion Ω m P) := rfl
    _ = ∫⁻ x : Ω, f x ∂(@Measure.trim Ω m
          (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) P.completion hm) := by
        exact (lintegral_trim hm hf).symm
    _ = ∫⁻ x : Ω, f x ∂P := by rw [trim_completion_eq]

/-- Bochner integrals of originally measurable functions are unchanged by completion. -/
theorem integral_completion_eq_of_measurable {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E]
    (μ : Measure Ω) {f : Ω → E} (hf : Measurable f) :
    ∫ x, f x ∂μ.completion = ∫ x, f x ∂μ := by
  calc
    ∫ x, f x ∂μ.completion = ∫ x, f x ∂(@Measure.completion Ω m μ) := rfl
    _ = ∫ x, f x ∂(@Measure.trim Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ))
        μ.completion (le_eventuallyMeasurableSpace (m := m) (l := ae μ))) :=
      integral_trim (le_eventuallyMeasurableSpace (m := m) (l := ae μ)) hf.stronglyMeasurable
    _ = ∫ x, f x ∂μ := by rw [trim_completion_eq]

/-- Bochner integrals of an almost surely measurable function do not change under completion. -/
theorem integral_completion_eq_of_aemeasurable {f : Ω → ℝ} (hf : AEMeasurable f P) :
    (∫ x : NullMeasurableSpace Ω P, f x ∂P.completion) = ∫ x : Ω, f x ∂P := by
  have hm : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    le_eventuallyMeasurableSpace (m := m) (l := ae P)
  have hf' : AEStronglyMeasurable[m] f
      (@Measure.trim Ω m (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) P.completion hm) := by
    rw [trim_completion_eq]
    exact hf.aestronglyMeasurable
  calc
    (∫ x : NullMeasurableSpace Ω P, f x ∂P.completion)
        = ∫ x : Ω, f x ∂(@Measure.completion Ω m P) := rfl
    _ = ∫ x : Ω, f x ∂(@Measure.trim Ω m
          (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) P.completion hm) :=
        integral_trim_ae hm hf'
    _ = ∫ x : Ω, f x ∂P := by rw [trim_completion_eq]

/-- An almost everywhere measurable function is almost everywhere measurable with respect to the
completed σ-field and the completed measure. -/
theorem aemeasurable_completion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) :
    @AEMeasurable (NullMeasurableSpace α μ) β _ NullMeasurableSpace.instMeasurableSpace
      f μ.completion := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg.nullMeasurable.measurable', hfg⟩

/-- The map of a function that is almost everywhere measurable is unchanged by completing the
measure. -/
theorem map_completion_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : AEMeasurable f μ) :
    @Measure.map (NullMeasurableSpace α μ) β NullMeasurableSpace.instMeasurableSpace _ f
      μ.completion = μ.map f := by
  have hf' := aemeasurable_completion hf
  refine Measure.ext fun s hs => ?_
  rw [@Measure.map_apply_of_aemeasurable (NullMeasurableSpace α μ) β
      NullMeasurableSpace.instMeasurableSpace _ μ.completion f hf' s hs,
    Measure.map_apply_of_aemeasurable hf hs]
  rfl

theorem ae_completion_iff {p : Ω → Prop} :
    (∀ᵐ ω ∂Q.completion, p ω) ↔ ∀ᵐ ω ∂Q, p ω :=
  Iff.rfl

/-- Independence of a family of functions is unchanged by completing the measure. -/
theorem iIndepFun_completion_iff {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i} :
    iIndepFun f Q.completion ↔ iIndepFun f Q := by
  rw [iIndepFun_iff (fun i => (inferInstance : MeasurableSpace (β i))) f Q.completion,
    iIndepFun_iff (fun i => (inferInstance : MeasurableSpace (β i))) f Q]
  constructor
  · intro h s f' hf
    exact h s (fun i hi => hf i hi)
  · intro h s f' hf
    exact h s (fun i hi => hf i hi)

/-- A function having a law under the completion of a finite measure also has that law under the
original measure. -/
theorem hasLaw_of_completion {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {μ : Measure E} {f : Ω → E}
    (h : HasLaw f μ Q.completion) : HasLaw f μ Q := by
  have hmeas : @Measurable (NullMeasurableSpace Ω Q) E _ _ f :=
    (aemeasurable_iff_measurable (μ := Q.completion)).mp h.aemeasurable
  have hnull : NullMeasurable f Q := hmeas
  have hae : AEMeasurable f Q := hnull.aemeasurable
  refine ⟨hae, ?_⟩
  have hcomp_map : @Measure.map (NullMeasurableSpace Ω Q) E _ _ f Q.completion = Q.map f := by
    refine Measure.ext fun s hs => ?_
    rw [@Measure.map_apply_of_aemeasurable (NullMeasurableSpace Ω Q) E _ _ Q.completion f
        h.aemeasurable s hs, Measure.map_apply_of_aemeasurable hae hs]
    rfl
  calc
    Q.map f = @Measure.map (NullMeasurableSpace Ω Q) E _ _ f Q.completion := hcomp_map.symm
    _ = μ := h.map_eq

/-- A real Brownian motion stays a Brownian motion for the completed measure. -/
theorem isBrownianReal_completion {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    @IsBrownianReal (NullMeasurableSpace Ω P) NullMeasurableSpace.instMeasurableSpace
      B P.completion := by
  refine
    { toIsPreBrownianReal := ⟨fun I => ?_⟩
      cont := ?_ }
  · let fI : Ω → (I → ℝ) := fun ω => I.restrict (fun t => B t ω)
    have hLaw := hB.toIsPreBrownianReal.hasLaw I
    have hf : AEMeasurable fI P := hLaw.aemeasurable
    have hf' : @AEMeasurable (NullMeasurableSpace Ω P) (I → ℝ) _
        NullMeasurableSpace.instMeasurableSpace fI P.completion :=
      aemeasurable_completion hf
    refine ⟨hf', ?_⟩
    calc
      @Measure.map (NullMeasurableSpace Ω P) (I → ℝ)
          NullMeasurableSpace.instMeasurableSpace _ fI P.completion
        = @Measure.map (NullMeasurableSpace Ω P) (I → ℝ)
          NullMeasurableSpace.instMeasurableSpace _ fI P.completion := rfl
      _ = P.map fI := map_completion_eq P hf
      _ = _ := hLaw.map_eq
  · rw [Measure.ae_completion]
    exact hB.cont

/-- A Brownian motion in `ℝᵈ` stays a Brownian motion for the completed measure. -/
theorem isBrownianVec_completion {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    @IsBrownianVec (NullMeasurableSpace Ω P) NullMeasurableSpace.instMeasurableSpace
      (Fin d) B P.completion := by
  refine ⟨fun i => isBrownianReal_completion (hB.isBrownianReal i), ?_⟩
  have hInd := (iIndepFun_iff (fun _ : Fin d => (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
    (fun i ω (t : ℝ≥0) => B t ω i) P).1 hB.iIndepFun
  refine (iIndepFun_iff (fun _ : Fin d => (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
    (fun i ω (t : ℝ≥0) => B t ω i) P.completion).2 ?_
  intro s f' hf'
  have h := hInd s hf'
  exact h

/-- A Brownian motion in a Euclidean space for the completed measure is one for the original
measure. -/
theorem isBrownianVec_of_completion [IsProbabilityMeasure Q] {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B Q.completion) : IsBrownianVec B Q := by
  have hBv := (Kallenberg.isBrownianVec_iff (P := Q.completion)).1 hB
  refine (Kallenberg.isBrownianVec_iff (P := Q)).2 ⟨?_, ?_, ?_⟩
  · intro n t ht
    exact (iIndepFun_completion_iff (Q := Q)).1 (hBv.1 n t ht)
  · intro t
    exact hasLaw_of_completion (Q := Q) (hBv.2.1 t)
  · exact (ae_completion_iff (Q := Q)).1 hBv.2.2

end Kallenberg.Internal.BrownianCalculus
