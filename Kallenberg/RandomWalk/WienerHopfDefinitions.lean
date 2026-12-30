/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Kallenberg.RandomWalk.LadderDefinitions

/-! # Laws of ladder times and heights: definitions

[kallenberg2021], 12.16 to 12.18.

Here `τ₁`, `σ₁` are the first strict and weak ascending ladder times, `τ₁⁻`, `σ₁⁻` the descending
ones, and `χ⁺`, `ψ⁺`, `χ⁻`, `ψ⁻` are the laws of the pairs (time, height) for `τ₁`, `σ₁`, `τ₁⁻`,
`σ₁⁻`, on the event that the time is finite. No statement depends on the height at an infinite time.
The hypothesis `IsRandomWalk X P` implies that `P` is a probability measure, so the instance is
written only where a signed measure needs it. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section LadderLaws

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 12.16: the law of the pair (time, height) at the first ladder
time `T` of `X` for the relation `r`, on the event `T < ⊤`. It is a measure on `ℕ × S` of mass
`P(T < ⊤)`, which can be less than `1`. Meant for variables `X n` that are measurable up to null
sets, and a measurable relation. -/
noncomputable def ladderLaw (r : S → S → Prop) (X : ℕ → Ω → S) (P : Measure Ω) : Measure (ℕ × S) :=
  (P.restrict {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤}).map fun ω ↦
    ((ladderTime r (fun k ↦ X k ω) 1).toNat, X (ladderTime r (fun k ↦ X k ω) 1).toNat ω)

instance isFiniteMeasure_ladderLaw {r : S → S → Prop} {X : ℕ → Ω → S} {P : Measure Ω} [IsFiniteMeasure P] :
    IsFiniteMeasure (ladderLaw r X P) := by
  unfold ladderLaw; infer_instance

/-- [kallenberg2021], before Theorem 12.16: the measure `χ⁺`, the law of `(τ₁, X_{τ₁})` on `τ₁ < ⊤`.
-/
noncomputable abbrev strictAscLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) : Measure (ℕ × ℝ) := ladderLaw (· < ·) X P

/-- [kallenberg2021], before Theorem 12.16: the measure `ψ⁺`, the law of `(σ₁, X_{σ₁})` on `σ₁ < ⊤`.
-/
noncomputable abbrev weakAscLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) : Measure (ℕ × ℝ) := ladderLaw (· ≤ ·) X P

/-- [kallenberg2021], before Theorem 12.16: the measure `χ⁻`, the law of `(τ₁⁻, X_{τ₁⁻})` on
`τ₁⁻ < ⊤`. -/
noncomputable abbrev strictDescLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) : Measure (ℕ × ℝ) := ladderLaw (· > ·) X P

/-- [kallenberg2021], before Theorem 12.16: the measure `ψ⁻`, the law of `(σ₁⁻, X_{σ₁⁻})` on
`σ₁⁻ < ⊤`. -/
noncomputable abbrev weakDescLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) : Measure (ℕ × ℝ) := ladderLaw (· ≥ ·) X P

/-- [kallenberg2021], before Theorem 12.16: the measure `χ⁰` on the times `n ≥ 1`, with mass
`P(X_1 > 0, …, X_{n-1} > 0, X_n = 0)` at `n`. For `n = 1` the only condition is `X_1 = 0`. There is
no mass at `n = 0`. On `ℕ × ℝ` the book sees it as a measure on `ℕ × {0}`, here
`(firstZeroAfterPosLaw X P).prod (Measure.dirac 0)`. -/
noncomputable def firstZeroAfterPosLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) : Measure ℕ :=
  Measure.sum fun n ↦ P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} • Measure.dirac n

end LadderLaws

/-- The convolution of two signed measures: the image under addition of their product. The product
always exists, since a signed measure has finite variation. Meant for a measurable addition;
otherwise the image is `0` by convention. -/
noncomputable def SignedMeasure.conv {M : Type*} [AddMonoid M] [MeasurableSpace M] (μ ν : SignedMeasure M) :
    SignedMeasure M :=
  (VectorMeasure.prod μ ν (ContinuousLinearMap.mul ℝ ℝ)).map fun p : M × M ↦ p.1 + p.2

end MeasureTheory

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/- The convolutions of 12.16 are on this additive monoid. -/
example : MeasurableAdd₂ (ℕ × ℝ) := inferInstance

end Checks

end Kallenberg

