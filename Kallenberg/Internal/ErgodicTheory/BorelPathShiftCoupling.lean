/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.TailFieldCouplings
public import Kallenberg.Internal.ErgodicTheory.InvariantShiftCoupling
public import Kallenberg.Internal.Conditioning.Extension

/-! # Auxiliary results: Almost sure couplings when the path space is Borel

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Couplings by shifts and the tail σ-field -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U]
  {θ : ℝ≥0 → U → U}

/-- [kallenberg2021], Theorem 25.25, last part, for (ii): when `U` is a Borel space, equality of the
laws of `X` and `Y` on the tail σ-field is equivalent to the existence, on an extension of the
probability space of `X`, of a copy of `Y` whose shift agrees almost surely with the shifted `X`
at a common random time. -/
theorem eq_on_jointTail_iff_exists_extension_shift_eq [StandardBorelSpace U] (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X)
    {Y : Ω' → U} (hY : Measurable Y) :
    (∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (τ : Ω₁ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable τ ∧
          IdentDistrib Y' Y P₁ P' ∧ ∀ᵐ ω ∂P₁, θ (τ ω) (X (π ω)) = θ (τ ω) (Y' ω) := by
  constructor
  · intro h
    obtain ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ,
      hP₁, hπ₁, hsurj₁, hσ, hP₂, hπ₂, hsurj₂, hτ, hId⟩ :=
      (List.TFAE.out (jointTail_coupling_tfae hθ hX hY) 1 2 rfl rfl).mp h
    let ζ : Ω₁ → ℝ≥0 × U := fun ω ↦ (σ ω, θ (σ ω) (X (π₁ ω)))
    let η : Ω₂ → ℝ≥0 × U := fun ω ↦ (τ ω, Y (π₂ ω))
    let f : ℝ≥0 × U → ℝ≥0 × U := fun q ↦ (q.1, θ q.1 q.2)
    have hζ : Measurable ζ := by
      refine hσ.prodMk ?_
      exact hθ.measurable_uncurry.comp ((hX.comp hπ₁.measurable).prodMk hσ)
    have hη : Measurable η := hτ.prodMk (hY.comp hπ₂.measurable)
    have hf : Measurable f := by
      refine measurable_fst.prodMk ?_
      exact hθ.measurable_uncurry.comp (measurable_snd.prodMk measurable_fst)
    have hId' : IdentDistrib ζ (f ∘ η) P₁ P₂ := by
      simpa [ζ, η, f, Function.comp_def] using hId
    obtain ⟨Ω₃, m₃, P₃, π₃, η', hP₃, hπ₃, hsurj₃, hη', hIdη', hae⟩ :=
      Kallenberg.Internal.Conditioning.exists_extension_eq_comp hζ hη hf hId'
    refine ⟨Ω₃, m₃, P₃, π₁ ∘ π₃, fun ω ↦ (η' ω).2, fun ω ↦ (η' ω).1,
      hP₃, hπ₁.comp hπ₃, hsurj₁.comp hsurj₃, measurable_snd.comp hη', measurable_fst.comp hη', ?_, ?_⟩
    · have hYπ₂ : IdentDistrib (fun ω : Ω₂ ↦ Y (π₂ ω)) Y P₂ P' := by
        refine ⟨(hY.comp hπ₂.measurable).aemeasurable, hY.aemeasurable, ?_⟩
        rw [← hπ₂.map_eq, Measure.map_map hY hπ₂.measurable]
        rfl
      exact (hIdη'.comp measurable_snd).trans hYπ₂
    · filter_upwards [hae] with ω hω
      have h1 : σ (π₃ ω) = (η' ω).1 := by
        simpa [ζ, f] using congrArg Prod.fst hω
      have h2 : θ (σ (π₃ ω)) (X (π₁ (π₃ ω))) = θ ((η' ω).1) ((η' ω).2) := by
        simpa [ζ, f] using congrArg Prod.snd hω
      rw [h1] at h2
      simpa [Function.comp_apply] using h2
  · rintro ⟨Ω₁, m₁, P₁, π, Y', τ, hP₁, hπ, hsurj, hY', hτ, hIdY, hae⟩
    intro A hA
    have hA_amb : MeasurableSet A := jointTail_le hθ A hA
    let X₁ : Ω₁ → U := fun ω ↦ X (π ω)
    have hX₁ : Measurable X₁ := hX.comp hπ.measurable
    have hpair_meas : Measurable fun ω : Ω₁ ↦ (τ ω, θ (τ ω) (X₁ ω)) :=
      hτ.prodMk (hθ.measurable_uncurry.comp (hX₁.prodMk hτ))
    have hae_pair : (fun ω : Ω₁ ↦ (τ ω, θ (τ ω) (X₁ ω))) =ᵐ[P₁]
        (fun ω : Ω₁ ↦ (τ ω, θ (τ ω) (Y' ω))) := by
      filter_upwards [hae] with ω hω
      rw [hω]
    have hIdent := IdentDistrib.of_ae_eq hpair_meas.aemeasurable hae_pair
    have hTFAE := jointTail_coupling_tfae (Ω := Ω₁) (P := P₁) (Ω' := Ω₁) (P' := P₁)
      (U := U) (θ := θ) hθ hX₁ hY'
    have hcond2 : ∃ (Ω₁' : Type u) (_ : MeasurableSpace Ω₁') (P₁' : Measure Ω₁') (π₁' : Ω₁' → Ω₁) (σ' : Ω₁' → ℝ≥0)
        (Ω₂' : Type u) (_ : MeasurableSpace Ω₂') (P₂' : Measure Ω₂') (π₂' : Ω₂' → Ω₁) (τ' : Ω₂' → ℝ≥0),
        IsProbabilityMeasure P₁' ∧ MeasurePreserving π₁' P₁' P₁ ∧ Function.Surjective π₁' ∧ Measurable σ' ∧
          IsProbabilityMeasure P₂' ∧ MeasurePreserving π₂' P₂' P₁ ∧ Function.Surjective π₂' ∧ Measurable τ' ∧
            IdentDistrib (fun ω ↦ (σ' ω, θ (σ' ω) (X₁ (π₁' ω))))
              (fun ω ↦ (τ' ω, θ (τ' ω) (Y' (π₂' ω)))) P₁' P₂' := by
      refine ⟨Ω₁, inferInstance, P₁, id, τ, Ω₁, inferInstance, P₁, id, τ, hP₁, MeasurePreserving.id P₁,
        Function.surjective_id, hτ, hP₁, MeasurePreserving.id P₁, Function.surjective_id, hτ, ?_⟩
      simpa [X₁] using hIdent
    have h1 : P₁ (X₁ ⁻¹' A) = P₁ (Y' ⁻¹' A) :=
      (List.TFAE.out hTFAE 1 2 rfl rfl).mpr hcond2 A hA
    have hleft : P₁ (X₁ ⁻¹' A) = P (X ⁻¹' A) := by
      change P₁ ((X ∘ π) ⁻¹' A) = P (X ⁻¹' A)
      rw [← Measure.map_apply (f := X ∘ π) (hX.comp hπ.measurable) hA_amb,
        ← Measure.map_apply (f := X) hX hA_amb,
        ← Measure.map_map hX hπ.measurable, hπ.map_eq]
    have hright : P₁ (Y' ⁻¹' A) = P' (Y ⁻¹' A) := by
      rw [← Measure.map_apply hY' hA_amb, ← Measure.map_apply hY hA_amb, hIdY.map_eq]
    calc P (X ⁻¹' A) = P₁ (X₁ ⁻¹' A) := hleft.symm
      _ = P₁ (Y' ⁻¹' A) := h1
      _ = P' (Y ⁻¹' A) := hright

/-- [kallenberg2021], Theorem 25.25, last part, for (ii'): when `U` is a Borel space, equality of
the laws of `X` and `Y` on the invariant σ-field is equivalent to the existence, on an extension of
the probability space of `X`, of a copy of `Y` whose shift agrees almost surely with a shift of `X`
at two random times. -/
theorem eq_on_jointInvariants_iff_exists_extension_shift_eq [StandardBorelSpace U] (hθ : IsMeasurableFlow θ) {X : Ω → U}
    (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y) :
    (∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (σ τ : Ω₁ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable σ ∧ Measurable τ ∧
          IdentDistrib Y' Y P₁ P' ∧ ∀ᵐ ω ∂P₁, θ (σ ω) (X (π ω)) = θ (τ ω) (Y' ω) := by
  constructor
  · intro h
    obtain ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ,
      hP₁, hπ₁, hsurj₁, hσ, hP₂, hπ₂, hsurj₂, hτ, hId⟩ :=
      (List.TFAE.out (jointInvariants_coupling_tfae hθ hX hY) 1 2 rfl rfl).mp h
    let ζ : Ω₁ → U := fun ω ↦ θ (σ ω) (X (π₁ ω))
    let η : Ω₂ → ℝ≥0 × U := fun ω ↦ (τ ω, Y (π₂ ω))
    let f : ℝ≥0 × U → U := fun q ↦ θ q.1 q.2
    have hζ : Measurable ζ :=
      hθ.measurable_uncurry.comp ((hX.comp hπ₁.measurable).prodMk hσ)
    have hη : Measurable η := hτ.prodMk (hY.comp hπ₂.measurable)
    have hf : Measurable f :=
      hθ.measurable_uncurry.comp (measurable_snd.prodMk measurable_fst)
    have hId' : IdentDistrib ζ (f ∘ η) P₁ P₂ := by
      simpa [ζ, η, f, Function.comp_def] using hId
    obtain ⟨Ω₃, m₃, P₃, π₃, η', hP₃, hπ₃, hsurj₃, hη', hIdη', hae⟩ :=
      Kallenberg.Internal.Conditioning.exists_extension_eq_comp hζ hη hf hId'
    refine ⟨Ω₃, m₃, P₃, π₁ ∘ π₃, fun ω ↦ (η' ω).2, fun ω ↦ σ (π₃ ω), fun ω ↦ (η' ω).1,
      hP₃, hπ₁.comp hπ₃, hsurj₁.comp hsurj₃, measurable_snd.comp hη', hσ.comp hπ₃.measurable,
      measurable_fst.comp hη', ?_, ?_⟩
    · have hYπ₂ : IdentDistrib (fun ω : Ω₂ ↦ Y (π₂ ω)) Y P₂ P' := by
        refine ⟨(hY.comp hπ₂.measurable).aemeasurable, hY.aemeasurable, ?_⟩
        rw [← hπ₂.map_eq, Measure.map_map hY hπ₂.measurable]
        rfl
      exact (hIdη'.comp measurable_snd).trans hYπ₂
    · filter_upwards [hae] with ω hω
      simpa [ζ, f, Function.comp_apply] using hω
  · rintro ⟨Ω₁, m₁, P₁, π, Y', σ, τ, hP₁, hπ, hsurj, hY', hσ, hτ, hIdY, hae⟩
    intro A hA
    have hA_amb : MeasurableSet A := by
      rw [MeasurableSpace.jointInvariants, MeasurableSpace.measurableSet_inf] at hA
      exact hA.1
    let X₁ : Ω₁ → U := fun ω ↦ X (π ω)
    have hX₁ : Measurable X₁ := hX.comp hπ.measurable
    have hpair_meas : Measurable fun ω : Ω₁ ↦ θ (σ ω) (X₁ ω) :=
      hθ.measurable_uncurry.comp (hX₁.prodMk hσ)
    have hae_pair : (fun ω : Ω₁ ↦ θ (σ ω) (X₁ ω)) =ᵐ[P₁]
        (fun ω : Ω₁ ↦ θ (τ ω) (Y' ω)) := by
      filter_upwards [hae] with ω hω
      simpa [X₁] using hω
    have hIdent := IdentDistrib.of_ae_eq hpair_meas.aemeasurable hae_pair
    have hTFAE := jointInvariants_coupling_tfae (Ω := Ω₁) (P := P₁) (Ω' := Ω₁) (P' := P₁)
      (U := U) (θ := θ) hθ hX₁ hY'
    have hcond2 : ∃ (Ω₁' : Type u) (_ : MeasurableSpace Ω₁') (P₁' : Measure Ω₁') (π₁' : Ω₁' → Ω₁) (σ' : Ω₁' → ℝ≥0)
        (Ω₂' : Type u) (_ : MeasurableSpace Ω₂') (P₂' : Measure Ω₂') (π₂' : Ω₂' → Ω₁) (τ' : Ω₂' → ℝ≥0),
        IsProbabilityMeasure P₁' ∧ MeasurePreserving π₁' P₁' P₁ ∧ Function.Surjective π₁' ∧ Measurable σ' ∧
          IsProbabilityMeasure P₂' ∧ MeasurePreserving π₂' P₂' P₁ ∧ Function.Surjective π₂' ∧ Measurable τ' ∧
            IdentDistrib (fun ω ↦ θ (σ' ω) (X₁ (π₁' ω)))
              (fun ω ↦ θ (τ' ω) (Y' (π₂' ω))) P₁' P₂' := by
      refine ⟨Ω₁, inferInstance, P₁, id, σ, Ω₁, inferInstance, P₁, id, τ, hP₁, MeasurePreserving.id P₁,
        Function.surjective_id, hσ, hP₁, MeasurePreserving.id P₁, Function.surjective_id, hτ, ?_⟩
      simpa [X₁] using hIdent
    have h1 : P₁ (X₁ ⁻¹' A) = P₁ (Y' ⁻¹' A) :=
      (List.TFAE.out hTFAE 1 2 rfl rfl).mpr hcond2 A hA
    have hleft : P₁ (X₁ ⁻¹' A) = P (X ⁻¹' A) := by
      change P₁ ((X ∘ π) ⁻¹' A) = P (X ⁻¹' A)
      rw [← Measure.map_apply (f := X ∘ π) (hX.comp hπ.measurable) hA_amb,
        ← Measure.map_apply (f := X) hX hA_amb,
        ← Measure.map_map hX hπ.measurable, hπ.map_eq]
    have hright : P₁ (Y' ⁻¹' A) = P' (Y ⁻¹' A) := by
      rw [← Measure.map_apply hY' hA_amb, ← Measure.map_apply hY hA_amb, hIdY.map_eq]
    calc P (X ⁻¹' A) = P₁ (X₁ ⁻¹' A) := hleft.symm
      _ = P₁ (Y' ⁻¹' A) := h1
      _ = P' (Y ⁻¹' A) := hright

end Coupling

end Kallenberg.Internal.ErgodicTheory
