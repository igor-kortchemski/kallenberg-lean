/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Conditional independence, conditional covariance and centered `L²` spaces

[kallenberg2021], Chapter 8.

`CondIndepField` states conditional independence by conditional probabilities of events, on any
sample space. It agrees with Mathlib's `CondIndep` on standard Borel sample spaces. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*}

/-- [kallenberg2021], before Lemma 8.2: the conditional covariance
`E^𝓕 ((ξ - E^𝓕 ξ) (η - E^𝓕 η))`. -/
noncomputable def condCov (𝓕 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (ξ η : Ω → ℝ)
    (P : Measure Ω) : Ω → ℝ :=
  P[(ξ - P[ξ | 𝓕]) * (η - P[η | 𝓕]) | 𝓕]

/-- [kallenberg2021], before Theorem 8.9: `𝓕` and `𝓗` are conditionally independent given `𝓖`, by
conditional probabilities of events. No assumption on the sample space, unlike `CondIndep`. Meant
for σ-fields contained in the ambient one, which the statements assume; `condExp` is `0` when `𝓖` is
not. -/
def CondIndepField (𝓖 𝓕 𝓗 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω) : Prop :=
  ∀ A B, MeasurableSet[𝓕] A → MeasurableSet[𝓗] B → P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧

/-- [kallenberg2021], before Theorem 8.9: conditional independence of a family of σ-fields given
`𝓖`, by finite subfamilies. -/
def iCondIndepField {ι : Type*} (𝓖 : MeasurableSpace Ω) (𝓕 : ι → MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) : Prop :=
  ∀ (s : Finset ι) (A : ι → Set Ω), (∀ i ∈ s, MeasurableSet[𝓕 i] (A i)) →
    P⟦⋂ i ∈ s, A i | 𝓖⟧ =ᵐ[P] ∏ i ∈ s, P⟦A i | 𝓖⟧

/-- [kallenberg2021], before Theorem 8.13: the space `L²₀(𝓕)` of centered square-integrable
`𝓕`-measurable random variables. -/
def centeredL2 (𝓕 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {f | AEStronglyMeasurable[𝓕] f P ∧ ∫ ω, f ω ∂P = 0 ∧ Integrable f P}
  zero_mem' := by
    refine ⟨(aestronglyMeasurable_const (b := (0 : ℝ))).congr (Lp.coeFn_zero ℝ 2 P).symm, ?_, ?_⟩
    · rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]; simp
    · exact (integrable_zero Ω ℝ P).congr (Lp.coeFn_zero ℝ 2 P).symm
  add_mem' := by
    rintro f g ⟨hf, hf0, hfi⟩ ⟨hg, hg0, hgi⟩
    refine ⟨(hf.add hg).congr (Lp.coeFn_add f g).symm, ?_, (hfi.add hgi).congr
      (Lp.coeFn_add f g).symm⟩
    rw [integral_congr_ae (Lp.coeFn_add f g)]
    simp [integral_add hfi hgi, hf0, hg0]
  smul_mem' := by
    rintro c f ⟨hf, hf0, hfi⟩
    refine ⟨(hf.const_smul c).congr (Lp.coeFn_smul c f).symm, ?_, (hfi.smul c).congr
      (Lp.coeFn_smul c f).symm⟩
    rw [integral_congr_ae (Lp.coeFn_smul c f)]
    simp [integral_const_mul, hf0]

end ProbabilityTheory

/-- [kallenberg2021], before Theorem 8.13: conditional orthogonality `F ⊥_G H`, that is
`π_{G^⊥} F ⊥ π_{G^⊥} H`, for subspaces of a Hilbert space. -/
def Submodule.CondOrthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G F H : Submodule ℝ E) : Prop :=
  ∀ f ∈ F, ∀ h ∈ H, ⟪Gᗮ.starProjection f, Gᗮ.starProjection h⟫ = 0
