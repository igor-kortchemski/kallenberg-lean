/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.AnalyticRateStrictIncrease
public import Kallenberg.Internal.BrownianCalculus.AdaptedContinuousLift
public import Kallenberg.Internal.BrownianCalculus.HarmonicMartingales
public import Kallenberg.Internal.BrownianCalculus.AnalyticComposition
public import Kallenberg.Internal.BrownianCalculus.AnalyticBranches
public import Kallenberg.Internal.BrownianCalculus.MartingaleLogarithm
public import Kallenberg.Internal.BrownianCalculus.AnalyticBrownianRate
public import Kallenberg.Internal.BrownianCalculus.BrownianPointAvoidance
public import Kallenberg.Internal.BrownianCalculus.BrownianTransience
public import Kallenberg.Internal.BrownianCalculus.LogarithmBrownianRate
public import Kallenberg.Internal.BrownianCalculus.BrownianSkewProduct

/-! # Analytic maps, polarity and the Brownian skew product

[kallenberg2021], 19.5 to 19.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### 19.5: harmonic and analytic maps -/

section Maps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for a single-valued function: let `f` be
analytic on a connected open set `D` of `ℂ`, with `f' ≠ 0` at some point of `D`, and let `B` be a
complex Brownian motion started at `z`, which almost surely stays in `D`. Then almost surely
`[Re f (B)]_t = ∫_0^t |f' (B_s)|² ds` is finite, strictly increasing in `t`, and tends to infinity.
For a multivalued `f` it may be bounded. -/
theorem strictMono_and_tendsto_integral_sq_norm_deriv_brownian {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ)
    {D : Set ℂ} (hD : IsOpen D) (hconn : IsPreconnected D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hf' : ∃ w ∈ D, deriv f w ≠ 0)
    (hBD : ∀ᵐ ω ∂P, ∀ t, z + planeToComplex (B t ω) ∈ D) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) atTop atTop := by
  exact Kallenberg.Internal.BrownianCalculus.strictMono_and_tendsto_integral_sq_norm_deriv_brownian hB z hD hconn hf hf' hBD

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for the multivalued logarithm: let `B` be a
complex Brownian motion started at `z ≠ 0`. Then almost surely the rate `∫_0^t |B_s|⁻² ds` of
`log B` is finite, strictly increasing in `t`, and tends to infinity. -/
theorem strictMono_and_tendsto_integral_inv_sq_norm_brownian {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) {z : ℂ}
    (hz : z ≠ 0) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) atTop atTop := by
  exact Kallenberg.Internal.BrownianCalculus.strictMono_and_tendsto_integral_inv_sq_norm_brownian hB hz

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for a multivalued function `f` on a
connected Riemann surface `R` over `ℂ`, with projection `π`: let `Y` be an almost surely continuous
evolution in `R` above a complex Brownian motion started at `z`. If `f'` is not identically `0`,
then almost surely the rate `∫_0^t |f' (Y_s)|² ds` is finite and strictly increasing in `t`. It may
be bounded: for the inverse of the universal covering of `ℂ \ {1, 2}` by the unit disk, `f (Y)` is a
bounded martingale. -/
theorem strictMono_integral_sq_norm_of_hasAnalyticBranches {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ) {R : Type*}
    [TopologicalSpace R] [SecondCountableTopology R] [PreconnectedSpace R] {π f f' : R → ℂ} (hπ : IsLocalHomeomorph π)
    (hf : Complex.HasAnalyticBranches π f f') (hf' : ∃ x, f' x ≠ 0) {Y : ℝ≥0 → Ω → R} (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYB : ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = z + planeToComplex (B t ω)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖f' (Y s ω)‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal) := by
  exact Kallenberg.Internal.BrownianCalculus.strictMono_integral_sq_norm_of_hasAnalyticBranches hB z hπ hf hf' hYc hYB

/-- [kallenberg2021], before Theorem 19.5: the choice of a continuous evolution. Let `R` be a
Riemann surface over `ℂ`, that is, a separable metrizable space with a local homeomorphism
`π : R → ℂ`, and let `x₀` be an `𝓕 0`-measurable starting point. If almost surely the path of the
adapted process `Z` can be lifted to a continuous path in `R` from `x₀`, that is, if `Z` avoids the
singularities, then the lift can be chosen adapted. For a complete filtration no right-continuity is
needed. -/
theorem exists_adapted_lift (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} (hZ : Adapted 𝓕 Z) {R : Type*} [TopologicalSpace R]
    [TopologicalSpace.MetrizableSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) {x₀ : Ω → R} (hx₀ : Measurable[𝓕 0] x₀)
    (hlift : ∀ᵐ ω ∂P, ∃ y : ℝ≥0 → R, Continuous y ∧ y 0 = x₀ ω ∧ ∀ t, π (y t) = Z t ω) :
    ∃ Y : ℝ≥0 → Ω → R, Adapted 𝓕 Y ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) ∧ (∀ᵐ ω ∂P, Y 0 ω = x₀ ω) ∧
      ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = Z t ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_adapted_lift h𝓕 hZ hπ hx₀ hlift

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.5 (i): let `f` be harmonic on an open set `D` of `ℝ^d`, and `M` an
isotropic continuous local martingale with rate `C = [M^1]`, which almost surely stays in `D`, that
is, avoids the singularities of `f`. Then `f (M)` is a continuous local martingale with
`[f (M)] = |∇f (M)|² · [M^1]`. -/
theorem isCovariation_comp_of_harmonicOnNhd (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D) (hMD : ∀ᵐ ω ∂P, ∀ t, M t ω ∈ D) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
        (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) := by
  exact Kallenberg.Internal.BrownianCalculus.isCovariation_comp_of_harmonicOnNhd h𝓕 hM hD hf hMD

/-- [kallenberg2021], Theorem 19.5 (ii): let `f` be analytic on an open set `D` of `ℂ`, and `Z` an
isotropic complex continuous local martingale with rate `C = [Re Z]`, which almost surely stays in
`D`. Then `f (Z)` is an isotropic complex continuous local martingale, with rate
`[Re f (Z)] = |f' (Z)|² · [Re Z]`. The function is single-valued; see
`isComplexIsotropicWithRate_comp_of_hasAnalyticBranches` for a multivalued one, and
`isComplexIsotropicWithRate_log` for the logarithm. -/
theorem isComplexIsotropicWithRate_comp_of_analyticOnNhd (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ f (Z t ω))
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
  exact Kallenberg.Internal.BrownianCalculus.isComplexIsotropicWithRate_comp_of_analyticOnNhd h𝓕 hZ hD hf hZD

/-- [kallenberg2021], Theorem 19.5 (ii), for a multivalued analytic function `f`, given on a space
`R` over `ℂ` with projection `π`: let `Z` be an isotropic complex continuous local martingale with
rate `C`, and `Y` an adapted, almost surely continuous evolution in `R` above `Z`. Then `f (Y)`, a
continuous evolution of `f (Z)`, is an isotropic complex continuous local martingale, with rate
`|f' (Y)|² · C`. The derivative is multivalued too, so it is also taken along `Y`. Such a `Y` exists
by `exists_adapted_lift`. -/
theorem isComplexIsotropicWithRate_comp_of_hasAnalyticBranches (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {R : Type*} [TopologicalSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {π f f' : R → ℂ} (hπ : Continuous π)
    (hf : Complex.HasAnalyticBranches π f f') {Y : ℝ≥0 → Ω → R} (hY : Adapted 𝓕 Y) (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYZ : ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = Z t ω) :
    IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ f (Y t ω)) (finiteVariationIntegral (fun t ω ↦ ‖f' (Y t ω)‖ ^ 2) C) := by
  exact Kallenberg.Internal.BrownianCalculus.isComplexIsotropicWithRate_comp_of_hasAnalyticBranches h𝓕 hZ hπ hf hY hYc hYZ

/-- [kallenberg2021], Theorem 19.5 (ii), for the multivalued logarithm: let `Z` be an isotropic
complex continuous local martingale with rate `C`, which almost surely avoids `0`. There is an
adapted, almost surely continuous process `L` with `exp L = Z`; and every such process is an
isotropic complex continuous local martingale, with rate `|Z|⁻² · C`. -/
theorem isComplexIsotropicWithRate_log (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) (hZ0 : ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ 0) :
    (∃ L : ℝ≥0 → Ω → ℂ, Adapted 𝓕 L ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ L t ω) ∧ ∀ᵐ ω ∂P, ∀ t, Complex.exp (L t ω) = Z t ω) ∧
      ∀ L : ℝ≥0 → Ω → ℂ, Adapted 𝓕 L → (∀ᵐ ω ∂P, Continuous fun t ↦ L t ω) →
        (∀ᵐ ω ∂P, ∀ t, Complex.exp (L t ω) = Z t ω) →
          IsComplexIsotropicWithRate 𝓕 P L (finiteVariationIntegral (fun t ω ↦ (‖Z t ω‖ ^ 2)⁻¹) C) := by
  exact Kallenberg.Internal.BrownianCalculus.isComplexIsotropicWithRate_log h𝓕 hZ hZ0

end Maps

/-! ### 19.6 and 19.7: polarity, transience, skew product -/

section Planar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 19.6 (i) (Lévy, Kakutani): for a Brownian motion `B` in `ℝ^d`,
`d ≥ 2`, and each fixed `a`, the time `τ_a = inf {t > 0 ; B_t = a}` is almost surely infinite. The
null set depends on `a`. -/
theorem ae_hittingPos_singleton_eq_top {d : ℕ} (hd : 2 ≤ d) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (a : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, hittingPos B {a} ω = ⊤ := by
  exact Kallenberg.Internal.BrownianCalculus.ae_hittingPos_singleton_eq_top hd hB a

/-- [kallenberg2021], Theorem 19.6 (ii) (Lévy, Kakutani): for a Brownian motion `B` in `ℝ^d`,
`d ≥ 3`, `|B_t| → ∞` almost surely. -/
theorem ae_tendsto_norm_brownian_atTop {d : ℕ} (hd : 3 ≤ d) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖B t ω‖) atTop atTop := by
  exact Kallenberg.Internal.BrownianCalculus.ae_tendsto_norm_brownian_atTop hd hB

/-- [kallenberg2021], after Theorem 19.6: an isotropic continuous local martingale `M` in `ℝ^d`,
`d ≥ 2`, with `M 0 = 0`, almost surely avoids each fixed point `a ≠ 0`. The book says this of
complex martingales, the case `d = 2`. -/
theorem ae_forall_ne_of_isIsotropicWithRate {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    (hd : 2 ≤ d) {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) : ∀ᵐ ω ∂P, ∀ t, M t ω ≠ a := by
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_ne_of_isIsotropicWithRate h𝓕 hd hM hM0 ha

/-- [kallenberg2021], Corollary 19.7 (Galmarino): let `Z` be a complex Brownian motion started at
`1`. There is a continuous version `V` of `arg Z` with `V 0 = 0`. For every such `V`, there is a
real Brownian motion `Y`, independent of the process `|Z|`, with `V_t = Y (∫_0^t |Z_s|⁻² ds)` almost
surely, at all times together. No extension of the space is needed. -/
theorem exists_continuous_arg_and_exists_brownian_indepFun_norm {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t ω, Z t ω = 1 + planeToComplex (B t ω)) :
    (∃ V : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) ∧ (∀ᵐ ω ∂P, V 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = ‖Z t ω‖ * Complex.exp (V t ω * Complex.I)) ∧
      ∀ V : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) → (∀ᵐ ω ∂P, V 0 ω = 0) →
        (∀ᵐ ω ∂P, ∀ t, Z t ω = ‖Z t ω‖ * Complex.exp (V t ω * Complex.I)) →
          ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧ IndepFun (fun ω t ↦ Y t ω) (fun ω t ↦ ‖Z t ω‖) P ∧
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖Z s ω‖ ^ 2)⁻¹) (Set.Ioc 0 t) lebesgueNNReal ∧
              V t ω = Y (∫ s in Set.Ioc 0 t, (‖Z s ω‖ ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_continuous_arg_and_exists_brownian_indepFun_norm hB hZ

end Planar

end Kallenberg

