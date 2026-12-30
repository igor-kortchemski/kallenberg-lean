/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.EscapeTimes
public import Kallenberg.Internal.Feller.MeanEscapeTime
public import Kallenberg.Internal.Feller.CharacteristicOperatorFormula

/-! # Dynkin's formula and characteristic operators

[kallenberg2021], 17.21 to 17.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.15: regularization, and the canonical process -/

section Regularization

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-! ### 17.21: Dynkin's formula -/

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Check of `dynkinProcess`: along a right-continuous path, `A f(x_s)` is integrable on `[0, t]`,
so that the integral has its usual meaning. The process starts from `0`. -/
theorem integrableOn_generator_and_dynkinProcess_zero (f : (semigroupGenerator T).domain) {x : ℝ≥0 → OnePoint S}
    (hx : IsRightContinuous x) :
    (∀ t, IntegrableOn (fun s ↦ (semigroupGenerator T f).toOnePoint (x s)) (Set.Iic t) lebesgueNNReal) ∧
      dynkinProcess T f x 0 = 0 := by
  exact Kallenberg.Internal.Feller.integrableOn_generator_and_dynkinProcess_zero f hx

section Dynkin

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → OnePoint S}

/-- [kallenberg2021], Lemma 17.21 (i): let `X` be a Feller process with right-continuous paths, with
any initial law, and let `f` be in the domain of the generator `A`. Then
`M^f_t = f(X_t) - f(X_0) - ∫_0^t A f(X_s) ds` is a martingale for the filtration of `X`. The
canonical process under `P_ν` is a case, for every `ν`, by `isFellerProcess_canonical`. -/
theorem martingale_dynkinProcess (hX : IsFellerProcess T X 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (f : (semigroupGenerator T).domain) : Martingale (fun t ω ↦ dynkinProcess T f (fun s ↦ X s ω) t) 𝓕 P := by
  exact Kallenberg.Internal.Feller.martingale_dynkinProcess hX hrc f

/-- [kallenberg2021], Lemma 17.21 (ii) (Dynkin's formula), for a Feller process `X` with
right-continuous paths and any initial law: if `τ` is an optional time, almost surely bounded by a
constant, then `E f(X_τ) = E f(X_0) + E ∫_0^τ A f(X_s) ds`, for `f` in the domain of `A`. The value
`0` given to `f(X_τ)` where `τ = ⊤` concerns a null set. -/
theorem integral_stoppedValue_eq_add_integral_generator (hX : IsFellerProcess T X 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ)
    (f : (semigroupGenerator T).domain) :
    ∫ ω, stoppedValueWithTop (fun t ω ↦ (f : C₀(S, ℝ)).toOnePoint (X t ω)) (fun _ ↦ 0) τ ω ∂P =
      ∫ ω, (f : C₀(S, ℝ)).toOnePoint (X 0 ω) ∂P +
        ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}, (semigroupGenerator T f).toOnePoint (X s ω) ∂lebesgueNNReal ∂P := by
  exact Kallenberg.Internal.Feller.integral_stoppedValue_eq_add_integral_generator hX hrc hτ hbdd f

end Dynkin

/-- [kallenberg2021], Lemma 17.21 (ii) (Dynkin's formula): for the canonical process, `x ∈ S`, and
an optional time `τ` for the right-continuous filtration, bounded `P_x`-almost surely,
`E_x f(X_τ) = f(x) + E_x ∫_0^τ A f(X_s) ds`. -/
theorem dynkin_formula (hQ : IsFellerFamily T Q) (x : S) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) (hbdd : IsAEBoundedTime (Q x) τ) (f : (semigroupGenerator T).domain) :
    ∫ y, stoppedValueWithTop (fun t (y : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0) τ y ∂Q x =
      (f : C₀(S, ℝ)) x +
        ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ y}, (semigroupGenerator T f).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x := by
  exact Kallenberg.Internal.Feller.dynkin_formula hQ x hτ hbdd f

/-- [kallenberg2021], before Proposition 17.14 and before Lemma 17.22: for `x ∈ S`, equivalent are:
`x` is absorbing, that is `P_x (X ≡ x) = 1`; `P_x (X_t = x) = 1` for each `t`, which is the book's
definition by the transition kernels; `T_t f(x) = f(x)` for all `t` and `f ∈ C₀(S)`. -/
theorem isAbsorbingState_tfae (hQ : IsFellerFamily T Q) (x : S) :
    [IsAbsorbingState (Q x) x,
      ∀ t, ∀ᵐ y ∂Q x, y.1 t = (x : OnePoint S),
      ∀ t (f : C₀(S, ℝ)), T t f x = f x].TFAE := by
  exact Kallenberg.Internal.Feller.isAbsorbingState_tfae hQ x

end Regularization

/-! ### 17.22: escape times -/

section Characteristic

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Check of `escapeTime`: for a path started from `a ∈ S`, a time `t` counts iff `x t` is outside
the closed ball of radius `h` around `a`, and `∞` is outside. A path which stays at `a` and is
killed at time `r > 0` has `τ_h = r` for every `h ≥ 0`. -/
theorem escapeTime_spec (a : S) {h : ℝ} (hh : 0 ≤ h) :
    (∀ x : ℝ≥0 → OnePoint S, x 0 = a → escapeTime h x =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h})) ∧
      ∀ r : ℝ≥0, 0 < r → escapeTime h (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) = r := by
  exact Kallenberg.Internal.Feller.escapeTime_spec a hh

/-- [kallenberg2021], before Lemma 17.22: for `h > 0`, `τ_h` is an optional time for the
right-continuous filtration. -/
theorem isStoppingTime_escapeTime {h : ℝ} (hh : 0 < h) :
    IsStoppingTime (fellerFiltration S) fun x ↦ escapeTime h x.1 := by
  exact Kallenberg.Internal.Feller.isStoppingTime_escapeTime hh

/-- [kallenberg2021], before Lemma 17.22: a state `x ∈ S` is absorbing iff `τ_h = ∞` almost surely
under `P_x`, for every `h > 0`. -/
theorem isAbsorbingState_iff_escapeTime (hQ : IsFellerFamily T Q) (x : S) :
    IsAbsorbingState (Q x) x ↔ ∀ h : ℝ, 0 < h → ∀ᵐ y ∂Q x, escapeTime h y.1 = ⊤ := by
  exact Kallenberg.Internal.Feller.isAbsorbingState_iff_escapeTime hQ x

/-- [kallenberg2021], Lemma 17.22: if `x ∈ S` is not absorbing, then `E_x τ_h < ∞` for all small
enough `h > 0`. The metric is any metric compatible with the topology of `S`. -/
theorem eventually_lintegral_escapeTime_lt_top (hQ : IsFellerFamily T Q) {x : S} (hx : ¬ IsAbsorbingState (Q x) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x < ∞ := by
  exact Kallenberg.Internal.Feller.eventually_lintegral_escapeTime_lt_top hQ hx

/-- For the quotient in Theorem 17.23: `E_x τ_h > 0` for every `x ∈ S` and `h > 0`, since the paths
are right-continuous at time `0`. -/
theorem lintegral_escapeTime_pos (hQ : IsFellerFamily T Q) (x : S) {h : ℝ} (hh : 0 < h) :
    0 < ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x := by
  exact Kallenberg.Internal.Feller.lintegral_escapeTime_pos hQ x hh

/-- Check of `escapeTime` and `IsAbsorbingState`: for uniform killing at rate `c`, `E_x τ_h = 1 / c`
for every `h > 0`, which is `∞` if `c = 0`, and the states of `S` are absorbing iff `c = 0`. -/
theorem lintegral_escapeTime_uniformKilling {c : ℝ≥0} (hQ : IsFellerFamily (uniformKilling S c) Q) (x : S) :
    (∀ h : ℝ, 0 < h → ∫⁻ y, timeToENNReal (escapeTime h y.1) ∂Q x = (c : ℝ≥0∞)⁻¹) ∧
      (IsAbsorbingState (Q x) x ↔ c = 0) := by
  exact Kallenberg.Internal.Feller.lintegral_escapeTime_uniformKilling hQ x

/-! ### 17.23: the characteristic operator -/

/-- [kallenberg2021], Theorem 17.23 (i) (Dynkin): let `f` be in the domain of the generator `A` of a
Feller process, and `x ∈ S`. Then `A f(x) = 0` if `x` is absorbing, and otherwise
`A f(x) = lim_{h ↓ 0} (E_x f(X_{τ_h}) - f(x)) / E_x τ_h`. -/
theorem hasCharacteristicFormula_semigroupGenerator (hQ : IsFellerFamily T Q) :
    HasCharacteristicFormula Q (semigroupGenerator T) := by
  exact Kallenberg.Internal.Feller.hasCharacteristicFormula_semigroupGenerator hQ

/-- [kallenberg2021], Theorem 17.23 (ii): among all linear operators `B` on `C₀(S)`, with a domain,
which satisfy the description in (i) for every `f` in their domain and every `x ∈ S`, the generator
is the greatest: it belongs to this class and extends every member. -/
theorem isGreatest_semigroupGenerator (hQ : IsFellerFamily T Q) :
    IsGreatest {B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ) | HasCharacteristicFormula Q B} (semigroupGenerator T) := by
  exact Kallenberg.Internal.Feller.isGreatest_semigroupGenerator hQ

end Characteristic

end Kallenberg

