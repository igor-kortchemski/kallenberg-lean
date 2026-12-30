/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationExistence
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationCharacteristics
public import Kallenberg.Internal.LevyProcesses.LevyItoConstruction
public import Kallenberg.Internal.LevyProcesses.OrthantLevyRepresentations

/-! # Lévy–Itô representations

[kallenberg2021], 16.1, 16.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.1: infinitely divisible laws and processes with stationary, independent increments -/

section InfinitelyDivisible

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Lemma 16.1 (de Finetti), (i), (ii) and the sentence after them: for a random
vector `ξ` in `ℝᵈ`, there is equivalence between: `ξ` is infinitely divisible; `ξ` has the law of
`X_1` for a process `X` with stationary, independent increments and `X_0 = 0`; the same with `X`
continuous in probability, that is, for a Lévy process `X`. The process is on another probability
space. -/
theorem isInfinitelyDivisible_tfae {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    [(P.map ξ).IsInfinitelyDivisible,
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ (∀ᵐ ω ∂P', X 0 ω = 0) ∧ HasStationaryIncrements X P' ∧
          HasIndepIncrements X P' ∧ IdentDistrib ξ (X 1) P P',
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ IsLevyProcess X P' ∧ IdentDistrib ξ (X 1) P P'].TFAE := by
  exact Kallenberg.Internal.LevyProcesses.isInfinitelyDivisible_tfae hξ

/-- [kallenberg2021], Lemma 16.1 (iii): the law of a Lévy process, on the space of paths, is
determined by the law of its value at time `1`. -/
theorem identDistrib_of_isLevyProcess_of_identDistrib_one {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P) (hXm' : ∀ t, Measurable (X' t)) (hX' : IsLevyProcess X' P')
    (h : IdentDistrib (X 1) (X' 1) P P') : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  exact Kallenberg.Internal.LevyProcesses.identDistrib_of_isLevyProcess_of_identDistrib_one hXm hX hXm' hX' h

/-- [kallenberg2021], Lemma 16.1 (iv): for a Lévy process `X`, the vector `X_1` is almost surely in
`ℝ₊ᵈ` iff, for every `t`, the vector `X_t` is almost surely in `ℝ₊ᵈ`. -/
theorem ae_mem_nonnegOrthant_one_iff_of_isLevyProcess {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) :
    (∀ᵐ ω ∂P, X 1 ω ∈ nonnegOrthant d) ↔ ∀ t, ∀ᵐ ω ∂P, X t ω ∈ nonnegOrthant d := by
  exact Kallenberg.Internal.LevyProcesses.ae_mem_nonnegOrthant_one_iff_of_isLevyProcess hX

end InfinitelyDivisible

/-! ### 16.2: representation of Lévy processes and subordinators -/

section LevyIto

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 16.2 (Lévy, Itô): let `X` be a process in `ℝᵈ`, continuous in
probability, with `X_0 = 0`. Then `X` has stationary, independent increments iff it has a version
`Y` with almost surely right-continuous paths with left limits, that has the representation of
`IsLevyItoRepresentation`. The version is on the given space. The Brownian motion of the
representation is on an extension of it, since `X` may have no Gaussian part. -/
theorem hasStationaryIndepIncrements_iff_exists_isLevyItoRepresentation {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, AEMeasurable (X t) P) (hcont : IsContinuousInProbability X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    HasStationaryIncrements X P ∧ HasIndepIncrements X P ↔
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsVersion P X Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (b : EuclideanSpace ℝ (Fin d))
          (σ : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
          (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (η : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
            IsLevyItoRepresentation (fun t ω ↦ Y t (π ω)) b σ ν B η P' := by
  exact Kallenberg.Internal.LevyProcesses.hasStationaryIndepIncrements_iff_exists_isLevyItoRepresentation hXm hcont hzero

/-- [kallenberg2021], Theorem 16.2, the Poisson process of the representation: in any Lévy–Itô
representation of `X`, almost surely the paths of `X` are right-continuous with left limits, and `η`
is the jump point process of `X`. -/
theorem ae_eq_jumpMeasure_of_isLevyItoRepresentation {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    {σ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P) :
    ∀ᵐ ω ∂P, (IsCadlag fun t ↦ X t ω) ∧ η ω = jumpMeasure X ω := by
  exact Kallenberg.Internal.LevyProcesses.ae_eq_jumpMeasure_of_isLevyItoRepresentation h

/-- [kallenberg2021], Theorem 16.2, for processes in `ℝ₊ᵈ`: let `X` be a process in `ℝᵈ`, continuous
in probability, with `X_0 = 0`. Then `X` has stationary, independent increments and almost surely
`X_t ∈ ℝ₊ᵈ`, for every `t`, iff it has a version of the form `a t + ∫_0^t ∫ x η(ds dx)`, where
`(a, ν)` is a characteristic pair on the orthant and `η` is a Poisson process with intensity
`λ ⊗ ν`. No extension of the probability space is needed. -/
theorem hasStationaryIndepIncrements_nonneg_iff_exists_isOrthantLevyRepresentation
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P) (hcont : IsContinuousInProbability X P)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧ ∀ t, ∀ᵐ ω ∂P, X t ω ∈ nonnegOrthant d) ↔
      ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : OrthantPair d)
        (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
        IsVersion P X Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsOrthantLevyRepresentation Y T η P := by
  exact Kallenberg.Internal.LevyProcesses.hasStationaryIndepIncrements_nonneg_iff_exists_isOrthantLevyRepresentation hXm hcont hzero

/-- [kallenberg2021], Theorem 16.2, uniqueness: the triple `(b, a, ν)` with `a = σ σᵀ` is determined
by the law of `X_1`. The matrix `σᵀ σ` is not determined, see
`exists_isLevyItoRepresentation_transpose_mul_self_ne`. -/
theorem isLevyItoRepresentation_unique {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X' B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} {b b' : EuclideanSpace ℝ (Fin d)}
    {σ σ' : Matrix (Fin d) (Fin d) ℝ} {ν ν' : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P)
    (h' : IsLevyItoRepresentation X' b' σ' ν' B' η' P') (hlaw : IdentDistrib (X 1) (X' 1) P P') :
    b = b' ∧ σ * σ.transpose = σ' * σ'.transpose ∧ ν = ν' := by
  exact Kallenberg.Internal.LevyProcesses.isLevyItoRepresentation_unique h h' hlaw

/-- [kallenberg2021], Theorem 16.2, uniqueness, the reading with `σᵀ σ` does not hold: one process
can have two representations with different matrices `σᵀ σ`. For instance `σ_1 = diag(√2, 0)`, and
`σ_2` with rows `(1, 1)` and `(0, 0)`, satisfy `σ_1 σ_1ᵀ = σ_2 σ_2ᵀ`. -/
theorem exists_isLevyItoRepresentation_transpose_mul_self_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (σ σ' : Matrix (Fin 2) (Fin 2) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 2)))), IsProbabilityMeasure P ∧
        IsLevyItoRepresentation X b σ ν B η P ∧ IsLevyItoRepresentation X b σ' ν B' η P ∧
          σ.transpose * σ ≠ σ'.transpose * σ' := by
  exact Kallenberg.Internal.LevyProcesses.exists_isLevyItoRepresentation_transpose_mul_self_ne

/-- [kallenberg2021], Theorem 16.2, uniqueness for processes in `ℝ₊ᵈ`: the pair `(a, ν)` is
determined by the law of `X_1`. -/
theorem isOrthantLevyRepresentation_unique {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} {T T' : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsOrthantLevyRepresentation X T η P)
    (h' : IsOrthantLevyRepresentation X' T' η' P') (hlaw : IdentDistrib (X 1) (X' 1) P P') :
    T.drift = T'.drift ∧ T.levy = T'.levy := by
  exact Kallenberg.Internal.LevyProcesses.isOrthantLevyRepresentation_unique h h' hlaw

/-- [kallenberg2021], Theorem 16.2 and Theorem 7.5: the triple `(σ σᵀ, b, ν)` of a Lévy–Itô
representation of `X` is the characteristic triple of the law of `X_1`. -/
theorem hasCharacteristics_of_isLevyItoRepresentation {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {σ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P)
    {T : LevyTriple d} (hcov : T.cov = σ * σ.transpose) (hdrift : T.drift = b) (hlevy : T.levy = ν) :
    HasCharacteristics (P.map (X 1)) T := by
  exact Kallenberg.Internal.LevyProcesses.hasCharacteristics_of_isLevyItoRepresentation h hcov hdrift hlevy

/-- [kallenberg2021], Theorem 16.2, any choice may occur: every characteristic triple `(a, b, ν)` is
of the form `(σ σᵀ, b, ν)`, and for every such `σ` there is a process with a Lévy–Itô representation
with `b`, `σ` and `ν`. -/
theorem exists_isLevyItoRepresentation (T : LevyTriple d) :
    (∃ σ : Matrix (Fin d) (Fin d) ℝ, σ * σ.transpose = T.cov) ∧
      ∀ σ : Matrix (Fin d) (Fin d) ℝ, σ * σ.transpose = T.cov →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
          (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure P ∧
            (∀ t, Measurable (X t)) ∧ IsLevyItoRepresentation X T.drift σ T.levy B η P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isLevyItoRepresentation T

/-- [kallenberg2021], Theorem 16.2, any choice may occur, for processes in `ℝ₊ᵈ`: every
characteristic pair on the orthant is the pair of a process with the representation
`a t + ∫_0^t ∫ x η(ds dx)`. -/
theorem exists_isOrthantLevyRepresentation (T : OrthantPair d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
        IsOrthantLevyRepresentation X T η P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isOrthantLevyRepresentation T

end LevyIto

end Kallenberg

