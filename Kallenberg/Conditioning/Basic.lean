/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Internal.Conditioning.ConditionalExpectation
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Orthogonality

/-! # Conditional expectation, conditional independence and orthogonality

[kallenberg2021], 8.1 to 8.3, 8.9, 8.11 to 8.14.

For Theorem 8.13, the theorem uses the centered space of `𝓕 ∨ 𝓖`. The reading with the centered
space of `𝓕` is written as a proposition: one implication holds, and there is a counterexample to
the other. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

section Fields

variable {Ω : Type*} {𝓕 𝓖 𝓗 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-! ### 8.1 to 8.3 -/

/-- [kallenberg2021], Theorem 8.1: the conditional expectation is the unique linear operator on `L¹`
with `𝓕`-measurable values and the averaging property (i). -/
theorem existsUnique_condExp_operator (h𝓕 : 𝓕 ≤ mΩ) :
    ∃! E : (Lp ℝ 1 P) →ₗ[ℝ] (Lp ℝ 1 P), ∀ ξ : Lp ℝ 1 P, AEStronglyMeasurable[𝓕] (E ξ) P ∧
      ∀ A, MeasurableSet[𝓕] A → ∫ ω in A, E ξ ω ∂P = ∫ ω in A, ξ ω ∂P := by
  exact Kallenberg.Internal.Conditioning.existsUnique_condExp_operator h𝓕

/-- [kallenberg2021], Theorem 8.1(iv), monotone convergence, for `[0, ∞]`-valued variables. -/
theorem condLExp_iSup_of_monotone (h𝓕 : 𝓕 ≤ mΩ) {ξ : ℕ → Ω → ℝ≥0∞}
    (hξ : ∀ n, AEMeasurable (ξ n) P) (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ ξ n ω) :
    (∀ᵐ ω ∂P, Monotone fun n ↦ (P⁻[ξ n | 𝓕]) ω) ∧
      P⁻[fun ω ↦ ⨆ n, ξ n ω | 𝓕] =ᵐ[P] fun ω ↦ ⨆ n, (P⁻[ξ n | 𝓕]) ω := by
  exact Kallenberg.Internal.Conditioning.condLExp_iSup_of_monotone h𝓕 hξ hmono

/-- [kallenberg2021], Theorem 8.1(vi), self-adjointness, when the three products are integrable. The
condition of the book, on the expressions for the absolute values, implies it: see
`integral_mul_condExp_comm`. -/
theorem integral_mul_condExp_comm_of_integrable (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : Integrable ξ P)
    (hη : Integrable η P) (hξη : Integrable (fun ω ↦ ξ ω * (P[η | 𝓕]) ω) P)
    (hηξ : Integrable (fun ω ↦ η ω * (P[ξ | 𝓕]) ω) P)
    (hprod : Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω) P) :
    ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P ∧
      ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
  exact Kallenberg.Internal.Conditioning.integral_mul_condExp_comm_of_integrable h𝓕 hξ hη hξη hηξ hprod

/-- [kallenberg2021], Theorem 8.1(vi), self-adjointness, when the expressions exist for the absolute
values. -/
theorem integral_mul_condExp_comm (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : Integrable ξ P)
    (hη : Integrable η P) (hint : Integrable (fun ω ↦ |ξ ω| * (P[fun ω ↦ |η ω| | 𝓕]) ω) P) :
    ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P ∧
      ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
  exact Kallenberg.Internal.Conditioning.integral_mul_condExp_comm h𝓕 hξ hη hint

/-- [kallenberg2021], Lemma 8.2(ii); (i) is Mathlib's `integral_condVar_add_variance_condExp`. -/
theorem covariance_eq_integral_condCov_add (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hη : MemLp η 2 P) :
    cov[ξ, η; P] = ∫ ω, condCov 𝓕 ξ η P ω ∂P + cov[P[ξ | 𝓕], P[η | 𝓕]; P] := by
  exact Kallenberg.Internal.Conditioning.covariance_eq_integral_condCov_add h𝓕 hξ hη

/-- [kallenberg2021], Lemma 8.3: conditional expectation is local in the variable and the σ-field.
-/
theorem condExp_ae_eq_restrict_of_eq_on (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) {ξ η : Ω → ℝ}
    (hξ : Integrable ξ P) (hη : Integrable η P) {A : Set Ω} (hA𝓕 : MeasurableSet[𝓕] A)
    (hA𝓖 : MeasurableSet[𝓖] A)
    (hfields : ∀ B, MeasurableSet[𝓕] (A ∩ B) ↔ MeasurableSet[𝓖] (A ∩ B))
    (hvars : ξ =ᵐ[P.restrict A] η) : P[ξ | 𝓕] =ᵐ[P.restrict A] P[η | 𝓖] := by
  exact Kallenberg.Internal.Conditioning.condExp_ae_eq_restrict_of_eq_on h𝓕 h𝓖 hξ hη hA𝓕 hA𝓖 hfields hvars

/-! ### 8.9, 8.11 to 8.14 -/

/-- [kallenberg2021], Theorem 8.9: `𝓕` and `𝓗` are conditionally independent given `𝓖` iff
`P(H | 𝓕 ∨ 𝓖) = P(H | 𝓖)` a.s. for every `H ∈ 𝓗`. -/
theorem condIndepField_iff_condExp_sup_ae_eq (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔ ∀ H, MeasurableSet[𝓗] H → P⟦H | 𝓕 ⊔ 𝓖⟧ =ᵐ[P] P⟦H | 𝓖⟧ := by
  exact Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗

/-- [kallenberg2021], Corollary 8.11(i). -/
theorem condIndepField_iff_sup_right (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔ CondIndepField 𝓖 𝓕 (𝓖 ⊔ 𝓗) P := by
  exact Kallenberg.Internal.Conditioning.condIndepField_iff_sup_right h𝓕 h𝓖 h𝓗

/-- [kallenberg2021], Corollary 8.11(ii), with the completion by all null sets of the sample space.
-/
theorem condIndepField_self_iff_le_completionWithin (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓕 P ↔ 𝓕 ≤ P.completionWithin 𝓖 h𝓖 := by
  exact Kallenberg.Internal.Conditioning.condIndepField_self_iff_le_completionWithin h𝓕 h𝓖

/-- [kallenberg2021], Theorem 8.12, the chain rule; the fields are indexed from `0`. -/
theorem condIndepField_iSup_iff {𝓐 : ℕ → MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (h𝓐 : ∀ n, 𝓐 n ≤ mΩ) :
    CondIndepField 𝓖 𝓗 (⨆ n, 𝓐 n) P ↔
      ∀ n, CondIndepField (𝓖 ⊔ ⨆ k < n, 𝓐 k) 𝓗 (𝓐 n) P := by
  exact Kallenberg.Internal.Conditioning.condIndepField_iSup_iff h𝓖 h𝓗 h𝓐

/-- [kallenberg2021], Theorem 8.12, the case of two fields. -/
theorem condIndepField_sup_iff {𝓕' : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ) (h𝓕' : 𝓕' ≤ mΩ)
    (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓗 (𝓕 ⊔ 𝓕') P ↔
      CondIndepField 𝓖 𝓗 𝓕 P ∧ CondIndepField (𝓖 ⊔ 𝓕) 𝓗 𝓕' P := by
  exact Kallenberg.Internal.Conditioning.condIndepField_sup_iff h𝓕 h𝓕' h𝓖 h𝓗

/-- [kallenberg2021], Theorem 8.13, modified statement: the centered space of `𝓕 ∨ 𝓖`, not that of
`𝓕`, is conditionally orthogonal to that of `𝓗`. -/
theorem condIndepField_iff_condOrthogonal (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔
      (centeredL2 𝓖 P).CondOrthogonal (centeredL2 (𝓕 ⊔ 𝓖) P) (centeredL2 𝓗 P) := by
  exact Kallenberg.Internal.Conditioning.condIndepField_iff_condOrthogonal h𝓕 h𝓖 h𝓗

/-- [kallenberg2021], Theorem 8.13, the implication of the literal reading that holds. -/
theorem _root_.ProbabilityTheory.CondIndepField.condOrthogonal (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (h : CondIndepField 𝓖 𝓕 𝓗 P) :
    (centeredL2 𝓖 P).CondOrthogonal (centeredL2 𝓕 P) (centeredL2 𝓗 P) := by
  exact Kallenberg.Internal.Conditioning.CondIndepField.condOrthogonal h𝓕 h𝓖 h𝓗 h

/-- [kallenberg2021], Corollary 8.14: both products of the conditional expectations are the
conditional expectation given `𝓕 ∩ 𝓖`, on all of `L¹`, iff `𝓕` and `𝓖` are conditionally independent
given `𝓕 ∩ 𝓖`. -/
theorem condExp_comm_iff_condIndepField_inf (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) :
    (∀ ξ : Ω → ℝ, Integrable ξ P →
      P[P[ξ | 𝓖] | 𝓕] =ᵐ[P] P[ξ | 𝓕 ⊓ 𝓖] ∧ P[P[ξ | 𝓕] | 𝓖] =ᵐ[P] P[ξ | 𝓕 ⊓ 𝓖]) ↔
      CondIndepField (𝓕 ⊓ 𝓖) 𝓕 𝓖 P := by
  exact Kallenberg.Internal.Conditioning.condExp_comm_iff_condIndepField_inf h𝓕 h𝓖

end Fields

/-- [kallenberg2021], Theorem 8.13, literal reading, as a proposition. It is not a theorem. -/
def CondIndepFieldIffCondOrthogonalWithoutSup : Prop :=
  ∀ (Ω : Type) (𝓕 𝓖 𝓗 mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ), IsProbabilityMeasure P →
    𝓕 ≤ mΩ → 𝓖 ≤ mΩ → 𝓗 ≤ mΩ →
      (CondIndepField 𝓖 𝓕 𝓗 P ↔
        (centeredL2 𝓖 P).CondOrthogonal (centeredL2 𝓕 P) (centeredL2 𝓗 P))

/-- [kallenberg2021], Theorem 8.13, counterexample to the literal reading: independent fair signs
`X`, `Y`, with `𝓕 = σ(X)`, `𝓖 = σ(X Y)`, `𝓗 = σ(Y)`. -/
theorem not_condIndepFieldIffCondOrthogonalWithoutSup :
    ¬ CondIndepFieldIffCondOrthogonalWithoutSup := by
  exact Kallenberg.Internal.Conditioning.not_condIndepFieldIffCondOrthogonalWithoutSup

end Kallenberg
