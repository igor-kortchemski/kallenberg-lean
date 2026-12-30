/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.MaximalMeasureCoupling
public import Kallenberg.Internal.ErgodicTheory.TailFieldCouplings
public import Kallenberg.Internal.ErgodicTheory.InvariantShiftCoupling
public import Kallenberg.Internal.ErgodicTheory.BorelPathShiftCoupling
public import Kallenberg.Internal.ErgodicTheory.PathTailCouplingCounterexample
public import Kallenberg.Internal.ErgodicTheory.ShiftCouplingCounterexample
public import Kallenberg.Internal.ErgodicTheory.GroupActionCoupling

/-! # Couplings by shifts and groups

[kallenberg2021], 25.25, 25.26. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### 25.25 and 25.26: couplings by shifts and by groups -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U}

/-- [kallenberg2021], Theorem 25.25, (i) to (iii) (Goldstein, Berbee, Aldous and Thorisson): let `X`
and `Y` be random elements of a measurable space `U` with a jointly measurable semigroup of shifts
`θ_t`, `t ≥ 0`. Equivalent are: (i) `X` and `Y` have the same law on the tail σ-field; (ii)
`(σ, θ_σ X)` and `(τ, θ_τ Y)` have the same law for some random times `σ, τ ≥ 0`, on extensions of
the two probability spaces; (iii) the total variation distance between the laws of `θ_t X` and
`θ_t Y` tends to `0`. On the space of all paths the shift is not jointly measurable, and the
equivalence can fail, see `exists_identDistrib_shiftPath_not_tendsto_etvDist`. The theorem applies
to `X` and `Y` with paths in a set with `IsMeasurablePathSpace`. -/
theorem jointTail_coupling_tfae (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y) :
    [∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A),
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X (π₁ ω)))) (fun ω ↦ (τ ω, θ (τ ω) (Y (π₂ ω)))) P₁ P₂,
      Tendsto (fun t ↦ etvDist (P.map fun ω ↦ θ t (X ω)) (P'.map fun ω ↦ θ t (Y ω))) atTop (𝓝 0)].TFAE := by
  exact Kallenberg.Internal.ErgodicTheory.jointTail_coupling_tfae hθ hX hY

/-- [kallenberg2021], Theorem 25.25, (i') to (iii'), in the setting of `jointTail_coupling_tfae`.
Equivalent are: (i') `X` and `Y` have the same law on the invariant σ-field; (ii') `θ_σ X` and
`θ_τ Y` have the same law for some random times `σ, τ ≥ 0`, on extensions of the two probability
spaces; (iii') the total variation distance between `∫_0^1 L(θ_{st} X) ds` and
`∫_0^1 L(θ_{st} Y) ds` tends to `0` as `t → ∞`. -/
theorem jointInvariants_coupling_tfae (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y) :
    [∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A),
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ θ (σ ω) (X (π₁ ω))) (fun ω ↦ θ (τ ω) (Y (π₂ ω))) P₁ P₂,
      Tendsto (fun t ↦ etvDist ((P.map X).timeAveragedMap θ t) ((P'.map Y).timeAveragedMap θ t)) atTop (𝓝 0)].TFAE := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_coupling_tfae hθ hX hY

/-- [kallenberg2021], Theorem 25.25, last part, for (ii): when `U` is a Borel space, the conditions
(i) to (iii) hold iff, on an extension of the probability space of `X`, there are `Ỹ` with the law
of `Y` and a random time `τ ≥ 0` with `θ_τ X = θ_τ Ỹ` almost surely. -/
theorem eq_on_jointTail_iff_exists_extension_shift_eq [StandardBorelSpace U] (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X)
    {Y : Ω' → U} (hY : Measurable Y) :
    (∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (τ : Ω₁ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable τ ∧
          IdentDistrib Y' Y P₁ P' ∧ ∀ᵐ ω ∂P₁, θ (τ ω) (X (π ω)) = θ (τ ω) (Y' ω) := by
  exact Kallenberg.Internal.ErgodicTheory.eq_on_jointTail_iff_exists_extension_shift_eq hθ hX hY

/-- [kallenberg2021], Theorem 25.25, last part, for (ii'): when `U` is a Borel space, the conditions
(i') to (iii') hold iff, on an extension of the probability space of `X`, there are `Ỹ` with the law
of `Y` and random times `σ, τ ≥ 0` with `θ_σ X = θ_τ Ỹ` almost surely. -/
theorem eq_on_jointInvariants_iff_exists_extension_shift_eq [StandardBorelSpace U] (hθ : IsMeasurableFlow θ) {X : Ω → U}
    (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y) :
    (∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (σ τ : Ω₁ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable σ ∧ Measurable τ ∧
          IdentDistrib Y' Y P₁ P' ∧ ∀ᵐ ω ∂P₁, θ (σ ω) (X (π ω)) = θ (τ ω) (Y' ω) := by
  exact Kallenberg.Internal.ErgodicTheory.eq_on_jointInvariants_iff_exists_extension_shift_eq hθ hX hY

/-- [kallenberg2021], Theorem 25.25, read for all jointly measurable processes, does not hold: (ii)
implies neither (i) nor (iii) on the space of all paths. Let `X_t` be `1` if `t` is rational and `0`
otherwise, let `Y = 0`, and let `σ = τ` be uniform on `[0, 1]`. For given times `s_1, …, s_n`, no
`σ + s_i` is rational, almost surely, so that `(σ, θ_σ X)` and `(τ, θ_τ Y)` have the same law. But
the set of the paths with `x_n = 1` for infinitely many integers `n` is in the tail σ-field; it
contains `X` and not `Y`. -/
theorem exists_identDistrib_shiftPath_not_tendsto_etvDist :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (σ τ : Ω → ℝ≥0),
      IsProbabilityMeasure P ∧ (Measurable fun q : ℝ≥0 × Ω ↦ X q.1 q.2) ∧ (Measurable fun q : ℝ≥0 × Ω ↦ Y q.1 q.2) ∧
        Measurable σ ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ (σ ω, shiftPath (σ ω) fun t ↦ X t ω)) (fun ω ↦ (τ ω, shiftPath (τ ω) fun t ↦ Y t ω)) P P ∧
        (∃ A, MeasurableSet[MeasurableSpace.jointTail fun t : ℝ≥0 ↦ shiftPath (S := ℝ) t] A ∧
          P {ω | (fun t ↦ X t ω) ∈ A} ≠ P {ω | (fun t ↦ Y t ω) ∈ A}) ∧
        ¬ Tendsto (fun t : ℝ≥0 ↦ etvDist (P.map fun ω ↦ shiftPath t fun s ↦ X s ω) (P.map fun ω ↦ shiftPath t fun s ↦ Y s ω))
          atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_identDistrib_shiftPath_not_tendsto_etvDist

/-- [kallenberg2021], Theorem 25.25, read for all jointly measurable processes, does not hold for
the second group of conditions either: (i') implies neither (ii') nor (iii') on the space of all
paths. Let `X = 0` and `Y = 1`. They have the same law on the invariant σ-field, which is trivial,
but no shifts of `X` and `Y` have the same law, whatever the random times on whatever probability
spaces. -/
theorem exists_eq_on_jointInvariants_shiftPath_not_identDistrib :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (Measurable fun q : ℝ≥0 × Ω ↦ X q.1 q.2) ∧ (Measurable fun q : ℝ≥0 × Ω ↦ Y q.1 q.2) ∧
        (∀ A, MeasurableSet[MeasurableSpace.jointInvariants fun t : ℝ≥0 ↦ shiftPath (S := ℝ) t] A →
          P {ω | (fun t ↦ X t ω) ∈ A} = P {ω | (fun t ↦ Y t ω) ∈ A}) ∧
        (∀ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
          (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω) (τ : Ω₂ → ℝ≥0),
          MeasurePreserving π₁ P₁ P → MeasurePreserving π₂ P₂ P → Measurable σ → Measurable τ →
            ¬ IdentDistrib (fun ω ↦ shiftPath (σ ω) fun t ↦ X t (π₁ ω)) (fun ω ↦ shiftPath (τ ω) fun t ↦ Y t (π₂ ω)) P₁ P₂) ∧
        ¬ Tendsto (fun t : ℝ≥0 ↦ etvDist ((P.map fun ω s ↦ X s ω).timeAveragedMap (fun r ↦ shiftPath r) t)
          ((P.map fun ω s ↦ Y s ω).timeAveragedMap (fun r ↦ shiftPath r) t)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_eq_on_jointInvariants_shiftPath_not_identDistrib

/-- [kallenberg2021], Theorem 25.26 (Thorisson): let a locally compact, second countable Hausdorff
group `G` act measurably on a measurable space `S`, and let `ξ` and `η` be random elements of `S`.
They have the same law on the σ-field of the `G`-invariant sets iff, on an extension of the
probability space of `ξ`, there is a random element `γ` of `G` such that `γ ξ` has the law of `η`.
-/
theorem eq_on_invariantsSMul_iff_exists_extension_smul {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [MulAction G S]
    [MeasurableSMul₂ G S] {ξ : Ω → S} (hξ : Measurable ξ) {η : Ω' → S} (hη : Measurable η) :
    (∀ A, MeasurableSet[MeasurableSpace.invariantsSMul G S] A → P (ξ ⁻¹' A) = P' (η ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (γ : Ω₁ → G),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable γ ∧
          IdentDistrib (fun ω ↦ γ ω • ξ (π ω)) η P₁ P' := by
  exact Kallenberg.Internal.ErgodicTheory.eq_on_invariantsSMul_iff_exists_extension_smul hξ hη

/-- In Theorem 25.26 the extension of the probability space is needed: let the group `{1, -1}` act
on itself by multiplication, let `ξ = 1` on a space with one point, and let `η` be uniform on
`{1, -1}`. Only the empty set and the whole space are invariant, but `γ ξ` is constant for every `γ`
defined on the space of `ξ`. -/
theorem exists_eq_on_invariantsSMul_forall_not_identDistrib_smul :
    ∃ (ξ : Unit → ℤˣ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (η : Ω₀ → ℤˣ), IsProbabilityMeasure P₀ ∧
      Measurable η ∧ (∀ A, MeasurableSet[MeasurableSpace.invariantsSMul ℤˣ ℤˣ] A → Measure.dirac () (ξ ⁻¹' A) = P₀ (η ⁻¹' A)) ∧
        ∀ γ : Unit → ℤˣ, ¬ IdentDistrib (fun ω ↦ γ ω • ξ ω) η (Measure.dirac ()) P₀ := by
  exact Kallenberg.Internal.ErgodicTheory.exists_eq_on_invariantsSMul_forall_not_identDistrib_smul

end Coupling

end Kallenberg

