/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.Internal.MalliavinCalculus.CommutationTimes
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # The commutation of derivative and divergence at every time

[kallenberg2021], 21.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 21.20: the commutation formula at a fixed time -/

section Commutation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A counterexample for the reading of [kallenberg2021], Theorem 21.20, in which
`D_t (D^* X) = X_t + D^* (D_t X)` is required at every time for the given derivative field `W`. For
any isonormal process `ζ` on `L²([0, 1])`, take a jointly square-integrable process version `X` of
the `L²([0, 1])`-valued random element `Y` represented by `X_s = ζ k(·, s)` for almost every `s`,
where `k (t, s) = (√(t + s))⁻¹`. The section `k (·, 0)` is not square integrable and the choice of
`X_0` plays no role in the hypotheses. The process belongs to the Malliavin Sobolev class with
deterministic derivative field `W t s = k (t, s)`. For almost every `t`, `W t` has an
`L²([0, 1])`-valued process version with divergence `G t`, and `G` is square integrable under
`μ ⊗ P`, with `μ` Lebesgue measure. At `t = 0`, the section `s ↦ s^(-1/2)` for `s > 0` has no such
process version. Thus for every divergence `γ` of `Y` and every process version `U` of its
derivative, the almost sure identity `U t = X t + δ` with `δ` the divergence of a process version of
`W t` cannot hold at every `t`. Existence of `γ` and `U` and the formula for almost every `t` follow
from `hasMalliavinDerivativeProcess_divergence`. -/
theorem exists_memMalliavinSobolevProcess_not_forall_ae_eq_add_divergence {ζ : Lp ℝ 2 (volume : Measure I) → Ω → ℝ}
    (hζ : IsIsonormal ζ P) :
    ∃ (X : I → Ω → ℝ) (Y : Ω → Lp ℝ 2 (volume : Measure I)) (W : I → I → Ω → ℝ) (G : I → Ω → ℝ),
      (∀ t s ω, W t s ω = (√((t : ℝ) + s))⁻¹) ∧ MemMalliavinSobolevProcess ζ P X Y W ∧
      (∀ᵐ t : I, ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I), IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t)) ∧
      MemLp (Function.uncurry G) 2 (volume.prod P) ∧
      (¬ ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I), IsLpProcessVersion ζ P (W 0) Y') ∧
      ∀ (γ : Ω → ℝ) (U : I → Ω → ℝ), HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ U →
        ¬ ∀ t : I, ∃ (Y' : Ω → Lp ℝ 2 (volume : Measure I)) (δ : Ω → ℝ),
          IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' δ ∧ U t =ᵐ[P] fun ω ↦ X t ω + δ ω := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_memMalliavinSobolevProcess_not_forall_ae_eq_add_divergence hζ

/-- [kallenberg2021], Theorem 21.20, at every time. Under the hypotheses of
`hasMalliavinDerivativeProcess_divergence`, the derivatives `W t s = D_t X_s` and the divergences
`G t` can be changed for a null set of times `t` only, so that the new `W'` still gives the
derivatives of `X`, and for every `t` the process `s ↦ W' t s` is in the domain of the divergence,
with divergence `G' t`. The process `X` can also be changed for a null set of times, into `X'`, so
that every `X' t` is square integrable. Then `X` has a divergence, and `X'_t + G'_t` is a process
version of the derivative of every divergence `γ` of `X`, whose value at every time is square
integrable. For this version, the formula `D_t (D^* X) = X_t + D^* (D_t X)` holds at every time. The
last assertion is about the given `X`: the process `X_t + G'_t` is also a version of the derivative
in the product space, but at an exceptional time `X t` need not be square integrable. By
`exists_memMalliavinSobolevProcess_not_forall_ae_eq_add_divergence`, one cannot take `W' = W` in
general. -/
theorem exists_forall_hasDivergence_hasMalliavinDerivativeProcess_add {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ} {G : T → Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod P)) :
    ∃ (W' : T → T → Ω → ℝ) (G' : T → Ω → ℝ),
      (∀ᵐ t ∂μ, W' t = W t ∧ G' t = G t) ∧ MemMalliavinSobolevProcess ζ P X Y W' ∧
      (∀ t, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W' t) Y' ∧ HasDivergence ζ P Y' (G' t)) ∧
      MemLp (Function.uncurry G') 2 (μ.prod P) ∧
      (∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ∧
      (∃ X' : T → Ω → ℝ, (∀ᵐ t ∂μ, X' t = X t) ∧ MemMalliavinSobolevProcess ζ P X' Y W' ∧ (∀ t, MemGaussianLp ζ (X' t) 2 P) ∧
        ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X' t ω + G' t ω) ∧
      ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X t ω + G' t ω := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_forall_hasDivergence_hasMalliavinDerivativeProcess_add hζ hX hW hG

end Commutation

end Kallenberg
