/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.CircleLattice
public import Kallenberg.Internal.PalmMeasures.CircleOrbit
public import Kallenberg.Internal.PalmMeasures.ExtensionNecessary
public import Kallenberg.Internal.PalmMeasures.OrbitCoupling

/-! # Shift couplings with a modified Palm version

[kallenberg2021], 31.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Shift coupling, 31.7 -/

section ShiftCoupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {T : Type*}
  [MeasurableSpace T] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
  {η' : Ω' → T}

/-- In the setting of [kallenberg2021], Lemma 31.7 (Thorisson), let `(ξ, η)` be stationary, with
`0 < ξ̄ < ∞` almost surely, and let `(ξ', η')` be a modified Palm version. Then `θ_σ (ξ', η')` has
the law of `(ξ, η)` for some random vector `σ` on an extension of the space of `(ξ', η')`, and
`θ_τ (ξ, η)` has the law of `(ξ', η')` for some random vector `τ` on an extension of the space of
`(ξ, η)`. Each extension has a surjective measure-preserving projection. An extension can be
necessary for `σ`, see `exists_isModifiedPalmVersion_forall_not_identDistrib_vadd`. -/
theorem exists_extension_identDistrib_vaddPair_modifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) :
    (∃ (Ω₁ : Type v) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω') (σ : Ω₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P' ∧ Function.Surjective π ∧ Measurable σ ∧
        IdentDistrib (fun ω ↦ Measure.vaddPair (σ ω) (ξ' (π ω), η' (π ω))) (fun ω ↦ (ξ ω, η ω)) P₁ P) ∧
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π : Ω₂ → Ω) (τ : Ω₂ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₂ ∧ MeasurePreserving π P₂ P ∧ Function.Surjective π ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ Measure.vaddPair (τ ω) (ξ (π ω), η (π ω))) (fun ω ↦ (ξ' ω, η' ω)) P₂ P' := by
  exact Kallenberg.Internal.PalmMeasures.exists_extension_identDistrib_vaddPair_modifiedPalmVersion hξ hst hpos hver

/-- For the second coordinate in [kallenberg2021], Lemma 31.7 (Thorisson), `θ_σ η'` has the law of
`η` and `θ_τ η` has the law of `η'`, for some random vectors `σ` and `τ` on extensions of the spaces
of `η'` and `η`, respectively. This follows by taking the second coordinate in
`exists_extension_identDistrib_vaddPair_modifiedPalmVersion`. -/
theorem exists_extension_identDistrib_vadd_modifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) :
    (∃ (Ω₁ : Type v) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω') (σ : Ω₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P' ∧ Function.Surjective π ∧ Measurable σ ∧
        IdentDistrib (fun ω ↦ σ ω +ᵥ η' (π ω)) η P₁ P) ∧
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π : Ω₂ → Ω) (τ : Ω₂ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₂ ∧ MeasurePreserving π P₂ P ∧ Function.Surjective π ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ τ ω +ᵥ η (π ω)) η' P₂ P' := by
  exact Kallenberg.Internal.PalmMeasures.exists_extension_identDistrib_vadd_modifiedPalmVersion hξ hst hpos hver

/-- In Lemma 31.7 the extension of the space of the modified Palm version is needed. Let `T` be the
circle `ℝ/ℤ`, on which `ℝ` acts by translations, let `η` be uniform on `T`, and let `ξ` be the set
of the real numbers in the class `η`, with mass `1` at each point. The modified Palm version is
`(∑_k δ_k, 0)`. It is not random, so it can be defined on a space with one point; there `θ_σ η'` is
constant for every `σ`. -/
theorem exists_isModifiedPalmVersion_forall_not_identDistrib_vadd :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T) (ξ' : Unit → Measure (EuclideanSpace ℝ (Fin 1))) (η' : Unit → T),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧ IsVAddStationaryPair (EuclideanSpace ℝ (Fin 1)) ξ η P ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ IsModifiedPalmVersion ξ' η' (Measure.dirac ()) ξ η P ∧
          ∀ σ : Unit → EuclideanSpace ℝ (Fin 1), ¬ IdentDistrib (fun ω ↦ σ ω +ᵥ η' ω) η (Measure.dirac ()) P := by
  exact Kallenberg.Internal.PalmMeasures.exists_isModifiedPalmVersion_forall_not_identDistrib_vadd

end ShiftCoupling

end Kallenberg
