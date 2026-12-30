/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Kallenberg.Internal.Exchangeability.BridgeJumpPaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
public import Kallenberg.Internal.Exchangeability.BridgeJumpLaw
public import Kallenberg.Internal.Exchangeability.MatrixDiffusionNecessity
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation
public import Kallenberg.Internal.Exchangeability.ContinuousBridgeRepresentation
public import Kallenberg.Internal.Exchangeability.ContinuousHalfLineGaussianity
public import Kallenberg.Internal.Exchangeability.VectorBridgeRepresentation

/-! # Jump representations of exchangeable processes

[kallenberg2021], 27.10, 27.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.11: uniform convergence of the jump series -/

section JumpSeries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 27.11: let the times `τ_j` be independent and uniform on `[0, 1]`, and
independent of the sequence `β` of random variables. For the partial sums
`Y^n_t = ∑_{j < n} β_j (1 {τ_j ≤ t} - t)`, the following are equivalent: `∑ β_j² < ∞` almost surely;
for every `t ∈ [0, 1]`, `Y^n_t` converges almost surely; there is a process `Y` with
right-continuous paths with left limits such that almost surely `Y^n → Y` uniformly on `[0, 1]`. The
jumps can be vectors in a finite-dimensional space `E`; the book has `E = ℝ`. -/
theorem summable_sq_tendstoUniformly_centeredJumpSum_tfae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {β : ℕ → Ω → E} {τ : ℕ → Ω → I} (hβ : ∀ j, Measurable (β j)) (hτ : IsUniformFamily τ P)
    (h : IndepFun (fun ω j ↦ β j ω) (fun ω j ↦ τ j ω) P) :
    List.TFAE [∀ᵐ ω ∂P, Summable fun j ↦ ‖β j ω‖ ^ 2,
      ∀ t : I, ∀ᵐ ω ∂P, ∃ y : E, Tendsto (fun n ↦ centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) atTop (𝓝 y),
      ∃ Y : I → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
        ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) (fun t ↦ Y t ω) atTop] := by
  exact Kallenberg.Internal.Exchangeability.summable_sq_tendstoUniformly_centeredJumpSum_tfae hβ hτ h

end JumpSeries

/-! ### 27.10: exchangeable processes on the unit interval -/

section UnitInterval

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 27.10, for `d = 1`: a process `X` on `[0, 1]` is exchangeable iff on
some extension of the probability space it has a version of the form
`α t + σ B_t + ∑_j β_j (1 {τ_j ≤ t} - t)`, for a Brownian bridge `B`, independent times `τ_j`
uniform on `[0, 1]`, and coefficients `(α, σ, β)` with `∑ β_j² < ∞`, where `B`, `τ` and `(α, σ, β)`
are independent. An extension is needed: on a space with one point the process `0` is exchangeable,
and there is no Brownian bridge. -/
theorem isExchangeableProcess_iff_exists_isBridgeJumpRepresentation [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → ℝ) (α σ : Ω' → ℝ) (β : ℕ → Ω' → ℝ)
        (B : I → Ω' → ℝ) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBridgeJumpRepresentation Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_iff_exists_isBridgeJumpRepresentation hX

/-- [kallenberg2021], Theorem 27.10, last assertion, for `d = 1`: for any variables as in formula
(11), the series converges almost surely, uniformly on `[0, 1]`, and the sum defines a process with
right-continuous paths with left limits. -/
theorem exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpSystem α σ β B τ P) :
    ∃ Z : I → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsBridgeJumpRepresentation Z α σ β B τ P := by
  exact Kallenberg.Internal.Exchangeability.exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem h

/-- [kallenberg2021], Theorem 27.10, vector form: a process `X` in `ℝᵈ` on `[0, 1]` is exchangeable
iff on some extension of the probability space it has a version of the form
`t α + σ B_t + ∑_j (1 {τ_j ≤ t} - t) β_j`, where `σ` is a random `d × d` matrix and `B` a Brownian
bridge in `ℝᵈ`. A random number `σ` is not enough, see
`exists_isExchangeableProcess_forall_not_eq_smul_one`. -/
theorem isExchangeableProcess_iff_exists_isBridgeJumpRepresentationVec [IsProbabilityMeasure P] {d : ℕ}
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → EuclideanSpace ℝ (Fin d))
        (α : Ω' → EuclideanSpace ℝ (Fin d)) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → Ω' → EuclideanSpace ℝ (Fin d))
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsBridgeJumpRepresentationVec Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_iff_exists_isBridgeJumpRepresentationVec hX

/-- [kallenberg2021], Theorem 27.10, last assertion, in `ℝᵈ`: for any variables as in formula (11),
the series converges almost surely, uniformly on `[0, 1]`, and the sum defines a process with
right-continuous paths with left limits. -/
theorem exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec {d : ℕ} {α : Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : I → Ω → EuclideanSpace ℝ (Fin d)} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpSystemVec α σ β B τ P) :
    ∃ Z : I → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsBridgeJumpRepresentationVec Z α σ β B τ P := by
  exact Kallenberg.Internal.Exchangeability.exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec h

/-- [kallenberg2021], Theorem 27.10: for `d = 2` the coefficient `σ` must be a matrix; with a random
number `σ` the representation can fail: there is an exchangeable process in `ℝ²`, for example
`(B, 0)` for a real Brownian bridge `B`, that has no representation, on any extension, where the
matrix `σ` is almost surely a multiple of the identity. -/
theorem exists_isExchangeableProcess_forall_not_eq_smul_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : I → Ω → EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure P ∧
      (∀ t, Measurable (X t)) ∧ IsExchangeableProcess X P ∧
        ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → EuclideanSpace ℝ (Fin 2))
          (α : Ω' → EuclideanSpace ℝ (Fin 2)) (σ : Ω' → Matrix (Fin 2) (Fin 2) ℝ) (β : ℕ → Ω' → EuclideanSpace ℝ (Fin 2))
          (B : I → Ω' → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → Ω' → I), MeasurePreserving π P' P →
            IsBridgeJumpRepresentationVec Z α σ β B τ P' → IsVersion P' (fun t ω ↦ X t (π ω)) Z →
              ¬ ∀ᵐ ω ∂P', ∃ c : ℝ, σ ω = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeableProcess_forall_not_eq_smul_one

/-- [kallenberg2021], after Theorem 27.10: the process `X` of formula (11) determines almost surely
the pair `(α, ν)`, where `ν = σ² δ_0 + ∑_j β_j² δ_{β_j}`. One measurable function `F` of the path
gives the pair for all the representations; in particular two representations of the same process
have almost surely the same `α` and the same `ν`. The coefficients `σ` and `β_j` themselves are not
unique: the sign of `σ`, and zeros among the `β_j`, change nothing. -/
theorem exists_measurable_prodMk_bridgeJumpMeasure_eq :
    ∃ F : (I → ℝ) → ℝ × Measure ℝ, Measurable F ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : I → Ω → ℝ) (α σ : Ω → ℝ) (β : ℕ → Ω → ℝ) (B : I → Ω → ℝ)
        (τ : ℕ → Ω → I), IsBridgeJumpRepresentation X α σ β B τ P →
          ∀ᵐ ω ∂P, (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω) = F fun t ↦ X t ω := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_prodMk_bridgeJumpMeasure_eq

/-- [kallenberg2021], after Theorem 27.10: the law of a process as in formula (11) is determined by
the law of the pair `(α, ν)`, where `ν = σ² δ_0 + ∑_j β_j² δ_{β_j}`; and conversely. The two
processes may be on different spaces. -/
theorem identDistrib_iff_identDistrib_prodMk_bridgeJumpMeasure {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    {X : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I} (hX : IsBridgeJumpRepresentation X α σ β B τ P)
    {X₁ : I → Ω₁ → ℝ} {α₁ σ₁ : Ω₁ → ℝ} {β₁ : ℕ → Ω₁ → ℝ} {B₁ : I → Ω₁ → ℝ} {τ₁ : ℕ → Ω₁ → I}
    (hX₁ : IsBridgeJumpRepresentation X₁ α₁ σ₁ β₁ B₁ τ₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω)) (fun ω ↦ (α₁ ω, bridgeJumpMeasure (σ₁ ω) fun j ↦ β₁ j ω))
        P P₁ := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_iff_identDistrib_prodMk_bridgeJumpMeasure hX hX₁

/-- [kallenberg2021], after Theorem 27.10: a real process on `ℝ≥0` with almost surely continuous
paths is exchangeable iff on some extension `X_t = α t + σ B_t` almost surely for all `t`, where `B`
is a Brownian motion independent of the pair `(α, σ)`. -/
theorem isExchangeableProcess_iff_exists_isBrownianReal_of_continuous [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α σ : Ω' → ℝ) (B : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable α ∧ Measurable σ ∧ IsBrownianReal B P' ∧
          IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' ∧ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = α ω * t + σ ω * B t ω := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_iff_exists_isBrownianReal_of_continuous hX hXc

/-- [kallenberg2021], after Theorem 27.10: a real process on `[0, 1]` with almost surely continuous
paths is exchangeable iff on some extension `X_t = α t + σ B_t` almost surely for all `t`, where `B`
is a Brownian bridge independent of the pair `(α, σ)`. -/
theorem isExchangeableProcess_iff_exists_isBrownianBridgeReal_of_continuous [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α σ : Ω' → ℝ) (B : I → Ω' → ℝ), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable α ∧ Measurable σ ∧ IsBrownianBridgeReal B P' ∧
          IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' ∧ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = α ω * t + σ ω * B t ω := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_iff_exists_isBrownianBridgeReal_of_continuous hX hXc

end UnitInterval

end Kallenberg

