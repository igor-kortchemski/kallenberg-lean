/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.GaussianMatrixRecovery
public import Kallenberg.Internal.Exchangeability.GaussianSequenceMixtures
public import Kallenberg.Internal.Exchangeability.RotatableBrownianMixtures
public import Kallenberg.Internal.Exchangeability.BrownianMatrixMixtures

/-! # Rotatable sequences and processes

[kallenberg2021], 27.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.15: rotatable sequences and processes -/

section Rotatable

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- [kallenberg2021], Proposition 27.15 (i): an infinite sequence of random vectors in `ℝᵈ` is
rotatable iff on some extension of the probability space `ξ_n = σ ζ_n` almost surely, for a random
`d × d` matrix `σ` and a sequence `ζ` of vectors with independent `N(0, 1)` coordinates, independent
of `σ`. Without this independence the condition is not sufficient, see
`exists_not_isRotatable_toEuclideanLin_isStandardGaussianSequence`. -/
theorem isRotatable_iff_exists_isIndepMatrixTransform_isStandardGaussianSequence [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable (X n)) :
    IsRotatable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (ζ : ℕ → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsStandardGaussianSequence ζ P' ∧ IsIndepMatrixTransform (fun n ω ↦ X n (π ω)) σ ζ P' := by
  exact Kallenberg.Internal.Exchangeability.isRotatable_iff_exists_isIndepMatrixTransform_isStandardGaussianSequence hX

/-- [kallenberg2021], Proposition 27.15 (ii) on `ℝ≥0`: a process `X` in `ℝᵈ` is rotatable iff on
some extension of the probability space `X_t = σ B_t` almost surely, for every `t`, for a random
`d × d` matrix `σ` and a Brownian motion `B` in `ℝᵈ` independent of `σ`. -/
theorem isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVec [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (X t)) :
    IsRotatableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBrownianVec B P' ∧ IsIndepMatrixTransform (fun t ω ↦ X t (π ω)) σ B P' := by
  exact Kallenberg.Internal.Exchangeability.isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVec hX

/-- [kallenberg2021], Proposition 27.15 (ii) on `[0, 1]`: a process `X` in `ℝᵈ` is rotatable iff on
some extension of the probability space `X_t = σ B_t` almost surely, for every `t`, for a random
`d × d` matrix `σ` and a Brownian motion `B` in `ℝᵈ` on `[0, 1]` independent of `σ`. -/
theorem isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVecOnUnitInterval [IsProbabilityMeasure P]
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) :
    IsRotatableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBrownianVecOnUnitInterval B P' ∧ IsIndepMatrixTransform (fun t ω ↦ X t (π ω)) σ B P' := by
  exact Kallenberg.Internal.Exchangeability.isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVecOnUnitInterval hX

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (i): in the representation
`ξ_n = σ ζ_n`, the matrix `σ σ'` is almost surely a measurable function of the sequence. One
function `ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isStandardGaussianSequence (d : ℕ) :
    ∃ ρ : (ℕ → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → Matrix (Fin d) (Fin d) ℝ),
        IsStandardGaussianSequence ζ P → IsIndepMatrixTransform X σ ζ P → ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun n ↦ X n ω := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_mul_transpose_eq_of_isStandardGaussianSequence d

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `ℝ≥0`: in the representation
`X_t = σ B_t`, the matrix `σ σ'` is almost surely a measurable function of the process. One function
`ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isBrownianVec (d : ℕ) :
    ∃ ρ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
        (σ : Ω → Matrix (Fin d) (Fin d) ℝ), IsBrownianVec B P → IsIndepMatrixTransform X σ B P →
          ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun t ↦ X t ω := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_mul_transpose_eq_of_isBrownianVec d

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `[0, 1]`: in the representation
`X_t = σ B_t`, the matrix `σ σ'` is almost surely a measurable function of the process. One function
`ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isBrownianVecOnUnitInterval (d : ℕ) :
    ∃ ρ : (I → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : I → Ω → EuclideanSpace ℝ (Fin d))
        (σ : Ω → Matrix (Fin d) (Fin d) ℝ), IsBrownianVecOnUnitInterval B P → IsIndepMatrixTransform X σ B P →
          ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun t ↦ X t ω := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_mul_transpose_eq_of_isBrownianVecOnUnitInterval d

variable {Ω₁ : Type v} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {σ₁ : Ω₁ → Matrix (Fin d) (Fin d) ℝ}

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (i): the law of the sequence `σ ζ_n` is
determined by the law of `σ σ'`; and conversely. The two sequences may be on different spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isStandardGaussianSequence {X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ ζ₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin d)} (hζ : IsStandardGaussianSequence ζ P) (hX : IsIndepMatrixTransform X σ ζ P)
    (hζ₁ : IsStandardGaussianSequence ζ₁ P₁) (hX₁ : IsIndepMatrixTransform X₁ σ₁ ζ₁ P₁) :
    IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ X₁ n ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_iff_identDistrib_mul_transpose_of_isStandardGaussianSequence hζ hX hζ₁ hX₁

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `ℝ≥0`: the law of the process
`σ B_t` is determined by the law of `σ σ'`; and conversely. The two processes may be on different
spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVec {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ B₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hB : IsBrownianVec B P)
    (hX : IsIndepMatrixTransform X σ B P) (hXm₁ : ∀ t, Measurable (X₁ t)) (hB₁ : IsBrownianVec B₁ P₁)
    (hX₁ : IsIndepMatrixTransform X₁ σ₁ B₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVec hXm hB hX hXm₁ hB₁ hX₁

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `[0, 1]`: the law of the
process `σ B_t` is determined by the law of `σ σ'`; and conversely. The two processes may be on
different spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVecOnUnitInterval {X B : I → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ B₁ : I → Ω₁ → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hB : IsBrownianVecOnUnitInterval B P)
    (hX : IsIndepMatrixTransform X σ B P) (hXm₁ : ∀ t, Measurable (X₁ t)) (hB₁ : IsBrownianVecOnUnitInterval B₁ P₁)
    (hX₁ : IsIndepMatrixTransform X₁ σ₁ B₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVecOnUnitInterval hXm hB hX hXm₁ hB₁ hX₁

/-- [kallenberg2021], Proposition 27.15 (i) does not hold without the independence of `σ` and `ζ`,
in any dimension `d ≥ 1`: for the matrix `σ = 1 {ζ_0^0 > 0}`, a random multiple of the identity, the
sequence `σ ζ_n` is not rotatable. -/
theorem exists_not_isRotatable_toEuclideanLin_isStandardGaussianSequence [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ n, Measurable (ζ n)) ∧ IsStandardGaussianSequence ζ P ∧
        ¬ IsRotatable (fun n ω ↦ Matrix.toEuclideanLin (σ ω) (ζ n ω)) P := by
  exact Kallenberg.Internal.Exchangeability.exists_not_isRotatable_toEuclideanLin_isStandardGaussianSequence

/-- [kallenberg2021], Proposition 27.15 (ii) on `ℝ≥0` does not hold without the independence of `σ`
and `B`, in any dimension `d ≥ 1`: for the matrix `σ = 1 {B_1^0 > 0}`, a random multiple of the
identity, the increments of the process `σ B_t` are not rotatable. -/
theorem exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVec [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVec B P ∧
        ¬ HasRotatableIncrements (fun t ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P := by
  exact Kallenberg.Internal.Exchangeability.exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVec

/-- [kallenberg2021], Proposition 27.15 (ii) on `[0, 1]` does not hold without the independence of
`σ` and `B`, in any dimension `d ≥ 1`: for the matrix `σ = 1 {B_{1/2}^0 > 0}`, a random multiple of
the identity, the increments of the process `σ B_t` are not rotatable. -/
theorem exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVecOnUnitInterval [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVecOnUnitInterval B P ∧
        ¬ HasRotatableIncrements (fun t ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P := by
  exact Kallenberg.Internal.Exchangeability.exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVecOnUnitInterval

end Rotatable

end Kallenberg

