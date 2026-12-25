/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Kallenberg.Conditioning.Definitions

/-! # Auxiliary results: conditional independence of σ-fields

The characterization [kallenberg2021], Theorem 8.9, which the other modules use, and the symmetry of
`ProbabilityTheory.CondIndepField`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Conditioning

variable {Ω : Type*} {𝓕 𝓖 𝓗 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Conditional independence of two σ-fields is symmetric. -/
theorem condIndepField_comm : CondIndepField 𝓖 𝓕 𝓗 P ↔ CondIndepField 𝓖 𝓗 𝓕 P := by
  constructor <;> intro h A B hA hB <;>
  · have := h B A hB hA
    rwa [Set.inter_comm, mul_comm] at this

/-- Conditional independence passes to smaller σ-fields. -/
theorem condIndepField_mono {𝓕' 𝓗' : MeasurableSpace Ω} (h𝓕 : 𝓕' ≤ 𝓕) (h𝓗 : 𝓗' ≤ 𝓗)
    (h : CondIndepField 𝓖 𝓕 𝓗 P) : CondIndepField 𝓖 𝓕' 𝓗' P :=
  fun A B hA hB ↦ h A B (h𝓕 A hA) (h𝓗 B hB)

/-- The indicator of an intersection is the product of the indicators. -/
theorem indicator_inter_one (A B : Set Ω) : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
    A.indicator (fun _ ↦ (1 : ℝ)) * B.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

/-- An indicator of an ambient event is integrable for a finite measure. -/
theorem integrable_indicator_one [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ ↦ (1 : ℝ)) P :=
  (integrable_const 1).indicator hA

/-- Multiplying an integrable function by an indicator keeps it integrable. -/
theorem integrable_indicator_one_mul {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Integrable f P) : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) * f) P := by
  refine (hf.indicator hA).congr (.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ A <;> simp [h]

/-- Two integrable functions with the same integrals on the sets `F ∩ G`, with `F ∈ 𝓕` and
`G ∈ 𝓖`, have the same integrals on the sets of `𝓕 ⊔ 𝓖`. -/
theorem setIntegral_eq_of_forall_inter (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ F G, MeasurableSet[𝓕] F → MeasurableSet[𝓖] G →
      ∫ ω in F ∩ G, f ω ∂P = ∫ ω in F ∩ G, g ω ∂P) {A : Set Ω} (hA : MeasurableSet[𝓕 ⊔ 𝓖] A) :
    ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P := by
  have hle : 𝓕 ⊔ 𝓖 ≤ mΩ := sup_le h𝓕 h𝓖
  have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
    simpa using h Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hgen : 𝓕 ⊔ 𝓖 = MeasurableSpace.generateFrom
      (Set.image2 (· ∩ ·) {F | MeasurableSet[𝓕] F} {G | MeasurableSet[𝓖] G}) := by
    apply le_antisymm
    · refine sup_le (fun F hF ↦ ?_) (fun G hG ↦ ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨F, hF, Set.univ, MeasurableSet.univ, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, MeasurableSet.univ, G, hG, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨F, hF, G, hG, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓖) F hF) ((le_sup_right : 𝓖 ≤ 𝓕 ⊔ 𝓖) G hG)
  have hpi : IsPiSystem
      (Set.image2 (· ∩ ·) {F | MeasurableSet[𝓕] F} {G | MeasurableSet[𝓖] G}) := by
    rintro _ ⟨F, hF, G, hG, rfl⟩ _ ⟨F', hF', G', hG', rfl⟩ _
    exact ⟨F ∩ F', MeasurableSet.inter hF hF', G ∩ G', MeasurableSet.inter hG hG',
      Set.inter_inter_inter_comm _ _ _ _⟩
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic A hA =>
    obtain ⟨F, hF, G, hG, rfl⟩ := hA
    exact h F G hF hG
  | compl A hA ih =>
    rw [setIntegral_compl (hle A hA) hf, setIntegral_compl (hle A hA) hg, ih, huniv]
  | iUnion A hd hA ih =>
    rw [integral_iUnion (fun i ↦ hle _ (hA i)) hd hf.integrableOn,
      integral_iUnion (fun i ↦ hle _ (hA i)) hd hg.integrableOn]
    exact tsum_congr ih

/-- [kallenberg2021], Theorem 8.9: `𝓕` and `𝓗` are conditionally independent given `𝓖` iff
`P(H | 𝓕 ∨ 𝓖) = P(H | 𝓖)` a.s. for every `H ∈ 𝓗`. -/
theorem condIndepField_iff_condExp_sup_ae_eq [IsProbabilityMeasure P] (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ)
    (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔ ∀ H, MeasurableSet[𝓗] H → P⟦H | 𝓕 ⊔ 𝓖⟧ =ᵐ[P] P⟦H | 𝓖⟧ := by
  have hle : 𝓕 ⊔ 𝓖 ≤ mΩ := sup_le h𝓕 h𝓖
  -- the pull-out identity shared by both directions
  have hpull : ∀ F H, MeasurableSet[𝓕] F → MeasurableSet[𝓗] H →
      P[F.indicator (fun _ ↦ (1 : ℝ)) * P⟦H | 𝓖⟧ | 𝓖] =ᵐ[P] P⟦F | 𝓖⟧ * P⟦H | 𝓖⟧ := fun F H hF _ ↦
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
      (integrable_indicator_one_mul (h𝓕 F hF) integrable_condExp)
      (integrable_indicator_one (h𝓕 F hF))
  constructor
  · intro h H hH
    have hs : StronglyMeasurable[𝓕 ⊔ 𝓖] (P⟦H | 𝓖⟧) := stronglyMeasurable_condExp.mono le_sup_right
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle (integrable_indicator_one (h𝓗 H hH))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
      hs.aestronglyMeasurable).symm
    refine setIntegral_eq_of_forall_inter h𝓕 h𝓖 integrable_condExp
      (integrable_indicator_one (h𝓗 H hH)) (fun F G hF hG ↦ ?_) hA
    have key : ∀ f : Ω → ℝ, ∫ ω in F ∩ G, f ω ∂P =
        ∫ ω in G, (F.indicator (fun _ ↦ (1 : ℝ)) * f) ω ∂P := fun f ↦ by
      rw [Set.inter_comm, ← setIntegral_indicator (h𝓕 F hF)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ F <;> simp [hω]
    rw [key, key, ← setIntegral_condExp h𝓖
      (integrable_indicator_one_mul (h𝓕 F hF) integrable_condExp) hG,
      ← indicator_inter_one, ← setIntegral_condExp h𝓖
      (integrable_indicator_one ((h𝓕 F hF).inter (h𝓗 H hH))) hG]
    exact setIntegral_congr_ae (h𝓖 G hG)
      (((hpull F H hF hH).trans (h F H hF hH).symm).mono fun ω hω _ ↦ hω)
  · intro h F H hF hH
    have h1 : P⟦F ∩ H | 𝓕 ⊔ 𝓖⟧ =ᵐ[P] F.indicator (fun _ ↦ (1 : ℝ)) * P⟦H | 𝓖⟧ := by
      rw [indicator_inter_one]
      refine (condExp_mul_of_stronglyMeasurable_left
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator ((le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓖) F hF))
        (integrable_indicator_one_mul (h𝓕 F hF) (integrable_indicator_one (h𝓗 H hH)))
        (integrable_indicator_one (h𝓗 H hH))).trans ?_
      exact (h H hH).mono fun ω hω ↦ by simp only [Pi.mul_apply, hω]
    exact (condExp_condExp_of_le le_sup_right hle).symm.trans
      ((condExp_congr_ae h1).trans (hpull F H hF hH))

end Kallenberg.Internal.Conditioning
