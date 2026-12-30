/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Internal.Feller.ZeroOneLaw
public import Kallenberg.Internal.Feller.OptionalProjection
public import Kallenberg.Internal.Feller.MartingaleJumps

/-! # Strong Markov property and optional projection

[kallenberg2021], 17.17 to 17.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.15: regularization, and the canonical process -/

section Regularization

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-! ### 17.17: the strong Markov property -/

/-- [kallenberg2021], Theorem 17.17 (Dynkin and Yushkevich, Blumenthal): let `X` be the canonical
Feller process with initial law `ν`, `τ` an optional time for the right-continuous, uncompleted
filtration `𝓕`, and `ξ` a random variable on the canonical space with values in `[0, ∞]`. Then
`E_ν(ξ ∘ θ_τ | 𝓕_τ) = E_{X_τ} ξ` almost surely on `{τ < ∞}`. Both sides may be infinite. The
function `σ` names the finite values of `τ`, and `ξ ∘ θ_τ` is replaced by `0` where `τ = ∞`. -/
theorem condLExp_comp_fellerShift_ae_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {σ : FellerPath S → ℝ≥0}
    (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∀ᵐ x ∂ν.bind Q, τ x ≠ ⊤ →
      ((ν.bind Q)⁻[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift (σ x)) | hτ.ambientSpace]) x = ∫⁻ y, ξ y ∂Q (x.1 (σ x)) := by
  exact Kallenberg.Internal.Feller.condLExp_comp_fellerShift_ae_eq hQ ν hτ hσ hξ

/-- [kallenberg2021], Theorem 17.17, for a bounded real random variable `ξ`, with the usual
conditional expectation. -/
theorem condExp_comp_fellerShift_ae_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {σ : FellerPath S → ℝ≥0}
    (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : FellerPath S → ℝ} (hξ : Measurable ξ) (hbdd : ∃ C, ∀ x, |ξ x| ≤ C) :
    ∀ᵐ x ∂ν.bind Q, τ x ≠ ⊤ →
      ((ν.bind Q)[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift (σ x)) | hτ.ambientSpace]) x = ∫ y, ξ y ∂Q (x.1 (σ x)) := by
  exact Kallenberg.Internal.Feller.condExp_comp_fellerShift_ae_eq hQ ν hτ hσ hξ hbdd

/-! ### 17.18: Blumenthal's zero-one law -/

/-- [kallenberg2021], Corollary 17.18 (Blumenthal): `P_x A` is `0` or `1` for every event `A` of the
right-continuous σ-field `𝓕_0 = 𝓕_{0+}`. The book takes `x ∈ S`; the case `x = ∞` is trivial and is
included. -/
theorem blumenthal_zero_one (hQ : IsFellerFamily T Q) (x : OnePoint S) {A : Set (FellerPath S)}
    (hA : MeasurableSet[fellerFiltration S 0] A) : Q x A = 0 ∨ Q x A = 1 := by
  exact Kallenberg.Internal.Feller.blumenthal_zero_one hQ x hA

/-- [kallenberg2021], after Corollary 17.18: `P_x {τ = 0}` is `0` or `1` for every optional time
`τ`, for the right-continuous filtration. -/
theorem measure_stoppingTime_eq_zero_or_one (hQ : IsFellerFamily T Q) (x : OnePoint S) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) : Q x {y | τ y = 0} = 0 ∨ Q x {y | τ y = 0} = 1 := by
  exact Kallenberg.Internal.Feller.measure_stoppingTime_eq_zero_or_one hQ x hτ

/-! ### 17.19: optional projection -/

/-- The integrands of 17.19 are measurable in the pair of the time and the path:
`(t, x) ↦ E_{X_t} ξ` and `(t, x) ↦ ξ ∘ θ_t`. In particular both are Borel functions of `t` along
each path. -/
theorem measurable_lintegral_eval_and_comp_shift (hQ : IsFellerFamily T Q) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    (Measurable fun p : ℝ≥0 × FellerPath S ↦ ∫⁻ y, ξ y ∂Q (p.2.1 p.1)) ∧
      Measurable fun p : ℝ≥0 × FellerPath S ↦ ξ (p.2.shift p.1) := by
  exact Kallenberg.Internal.Feller.measurable_lintegral_eval_and_comp_shift hQ hξ

/-- [kallenberg2021], Corollary 17.19: let `Y` be a nondecreasing process, adapted to the
right-continuous filtration of the canonical Feller process, and `ξ ≥ 0` a random variable. Then
`E ∫ (E_{X_t} ξ) dY_t = E ∫ (ξ ∘ θ_t) dY_t`, in `[0, ∞]`, under `P_ν` for every initial law `ν`; the
book takes `ν = δ_x`. `Y` need not be right-continuous: `pathMeasure` is the measure of the
right-continuous path `t ↦ Y_{t+}`, with mass `Y_{t+} - Y_{s+}` on `(s, t]`, and no mass at time
`0`. -/
theorem lintegral_optionalProjection (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {Y : ℝ≥0 → FellerPath S → ℝ} (hY : Adapted (fellerFiltration S) Y) (hmono : ∀ x, Monotone fun t ↦ Y t x)
    {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ t, ∫⁻ y, ξ y ∂Q (x.1 t) ∂pathMeasure (fun t ↦ Y t x) ∂ν.bind Q =
      ∫⁻ x, ∫⁻ t, ξ (x.shift t) ∂pathMeasure (fun t ↦ Y t x) ∂ν.bind Q := by
  exact Kallenberg.Internal.Feller.lintegral_optionalProjection hQ ν hY hmono hξ

/-- [kallenberg2021], Corollary 17.19, with a mass `η` at time `0`, for an `𝓕_0`-measurable `η ≥ 0`.
For example `η = Y_0`, if `Y ≥ 0` is seen as starting from `0` just before time `0`, or
`η = Y_{0+} - Y_0`. -/
theorem lintegral_optionalProjection_atom (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {Y : ℝ≥0 → FellerPath S → ℝ} (hY : Adapted (fellerFiltration S) Y) (hmono : ∀ x, Monotone fun t ↦ Y t x)
    {η : FellerPath S → ℝ≥0∞} (hη : Measurable[fellerFiltration S 0] η) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ t, ∫⁻ y, ξ y ∂Q (x.1 t) ∂(pathMeasure (fun t ↦ Y t x) + η x • Measure.dirac 0) ∂ν.bind Q =
      ∫⁻ x, ∫⁻ t, ξ (x.shift t) ∂(pathMeasure (fun t ↦ Y t x) + η x • Measure.dirac 0) ∂ν.bind Q := by
  exact Kallenberg.Internal.Feller.lintegral_optionalProjection_atom hQ ν hY hmono hη hξ

/-! ### 17.20: discontinuity sets -/

/-- [kallenberg2021], Theorem 17.20: let `M` be a local martingale under `P_ν`, for the filtration
of the canonical Feller process completed for `P_ν`, with almost surely right-continuous paths. Then
almost surely `M` has left limits, and at all times `t` together `ΔM_t ≠ 0` implies `X_{t-} ≠ X_t`.
At `t = 0` there is no jump. -/
theorem ae_leftLim_ne_of_pathJump_ne_zero (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {M : ℝ≥0 → FellerPath S → ℝ}
    (hM : IsLocalMartingale (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q))
      (ν.bind Q).completion M)
    (hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t ↦ M t x) :
    ∀ᵐ x ∂ν.bind Q, (IsCadlag fun t ↦ M t x) ∧
      ∀ t, pathJump (fun s ↦ M s x) t ≠ 0 → Function.leftLim x.1 t ≠ x.1 t := by
  exact Kallenberg.Internal.Feller.ae_leftLim_ne_of_pathJump_ne_zero hQ ν hM hrc

/-- [kallenberg2021], Theorem 17.20, for a local martingale with respect to the uncompleted,
right-continuous filtration. -/
theorem ae_leftLim_ne_of_pathJump_ne_zero_of_uncompleted (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S))
    [IsProbabilityMeasure ν] {M : ℝ≥0 → FellerPath S → ℝ} (hM : IsLocalMartingale (fellerFiltration S) (ν.bind Q) M)
    (hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t ↦ M t x) :
    ∀ᵐ x ∂ν.bind Q, (IsCadlag fun t ↦ M t x) ∧
      ∀ t, pathJump (fun s ↦ M s x) t ≠ 0 → Function.leftLim x.1 t ≠ x.1 t := by
  exact Kallenberg.Internal.Feller.ae_leftLim_ne_of_pathJump_ne_zero_of_uncompleted hQ ν hM hrc

end Regularization

end Kallenberg

