/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Topology.IsLocalHomeomorph
public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Definitions for Brownian calculus

[kallenberg2021], 19.1 to 19.5, 19.9, 19.14, 19.15.

Time is nonnegative, the filtration is right-continuous and complete, and covariations and integrals
are relations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions -/

/-- [kallenberg2021], before Theorem 19.5: a possibly multivalued analytic function, given as a
function `f` on a space `R` over `ℂ` with projection `π`, together with its derivative `f'`. Near
every `x`, `f = g ∘ π` and `f' = g' ∘ π` for a function `g` analytic at `π x`, a branch of `f`.
Typically `R` is the Riemann surface of the function. For the logarithm take `R = ℂ`, `π = exp` and
`f = id`; for a function on an open set `D` take `R = D`. Used for `π` continuous. -/
def Complex.HasAnalyticBranches {R : Type*} [TopologicalSpace R] (π f f' : R → ℂ) : Prop :=
  ∀ x, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (π x) ∧ ∀ᶠ y in 𝓝 x, f y = g (π y) ∧ f' y = deriv g (π y)

namespace ProbabilityTheory

section Brownian

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 19.3 (i): `B` is an `𝓕`-Brownian motion in a Euclidean space: a
Brownian motion, adapted to `𝓕`, whose increments after any time `s` are independent of `𝓕 s`. -/
structure IsFiltrationBrownianVec {ι : Type*} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    Prop where
  isBrownianVec : IsBrownianVec B P
  hasIndepFutureIncrements : HasIndepFutureIncrements B 𝓕 P

/-- [kallenberg2021], Theorem 19.3 (i), in dimension one: `B` is a real `𝓕`-Brownian motion. -/
structure IsFiltrationBrownianReal (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  isBrownianReal : IsBrownianReal B P
  hasIndepFutureIncrements : HasIndepFutureIncrements B 𝓕 P

/-- The complex number `x₀ + i x₁`. If `B` is a Brownian motion in `ℝ²`, then
`z + planeToComplex (B t)` is a complex Brownian motion started at `z`. -/
def planeToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

/-- [kallenberg2021], Lemma 19.2: `ζ` is an isonormal Gaussian process on the real Hilbert space
`H`: a centered Gaussian process with covariance `⟪h, k⟫`. Linearity in `h` holds almost surely for
each finite combination, see `ae_linear_and_integral_sq_eq_of_isIsonormal`. -/
structure IsIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ζ : H → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess ζ P
  integral_eval : ∀ h, ∫ ω, ζ h ω ∂P = 0
  covariance_eval : ∀ h k, cov[ζ h, ζ k; P] = inner ℝ h k

/-- [kallenberg2021], before Theorem 19.9: the future of a process on `[0, 1]` after the time
`t < 1`, centered and rescaled: `(X_{t + (1 - t) s} - (1 - s) X_t) / √(1 - t)`, for `s ∈ [0, 1]`. -/
noncomputable def bridgeFuture (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (s : I) (ω : Ω) : ℝ :=
  (X (t + (1 - t) * unitInterval.toNNReal s) ω - (1 - (s : ℝ)) * X t ω) / √(1 - (t : ℝ))

/-- [kallenberg2021], before Theorem 19.9: `X` is an `𝓕`-Brownian bridge. It is adapted, and for
every `t < 1`, given `𝓕 t`, it is on `[t, 1]` a Brownian bridge from `(t, X_t)` to `(1, 0)`: the
centered and rescaled future is a standard bridge independent of `𝓕 t`. It starts at `0`. The time
is `ℝ≥0`, and `X = 0` from the time `1` on. -/
structure IsFiltrationBrownianBridge (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 X
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isBrownianBridgeReal : ∀ t : ℝ≥0, t < 1 → IsBrownianBridgeReal (bridgeFuture X t) P
  indep : ∀ t : ℝ≥0, t < 1 → Indep (MeasurableSpace.comap (fun ω s ↦ bridgeFuture X t s ω) inferInstance) (𝓕 t) P
  eq_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0

end Brownian

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

/-- [kallenberg2021], Proposition 19.14 (ii): given `𝓖`, the random measure `η` is Poisson with
intensity `μ`, for a `𝓖`-measurable random measure `μ`. It is stated by the conditional Laplace
functional `E (e^{-ηf} | 𝓖) = exp (-μ (1 - e^{-f}))`, for all measurable `f ≥ 0`; the masses may be
infinite. -/
structure IsConditionallyPoisson [MeasurableSpace S] (𝓖 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (η μ : Ω → Measure S)
    (P : Measure Ω) : Prop where
  measurable : Measurable η
  condExp_expNeg : ∀ f : S → ℝ≥0∞, Measurable f → P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂η ω) | 𝓖] =ᵐ[P]
    fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ ω)

/-- [kallenberg2021], Proposition 19.14 (iii): given `𝓖`, the process `X` is centered Gaussian with
covariance function `ρ`, where the variables `ρ s t` are `𝓖`-measurable. It is stated by the
conditional characteristic functions of the finite subfamilies. -/
structure IsConditionallyCenteredGaussian (𝓖 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : T → Ω → ℝ) (ρ : T → T → Ω → ℝ)
    (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (X t) P
  condExp_exp : ∀ (J : Finset T) (c : T → ℝ), P[fun ω ↦ Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) | 𝓖] =ᵐ[P]
    fun ω ↦ Complex.exp (-(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, (c s * c t * ρ s t ω : ℝ))

/-- [kallenberg2021], Proposition 19.15 (ii): the conditional law of `Y` given `𝓖` is the random
probability measure `ν`. -/
structure HasConditionalLaw [MeasurableSpace S] (𝓖 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (Y : Ω → S) (ν : Ω → Measure S)
    (P : Measure Ω) : Prop where
  aemeasurable : AEMeasurable Y P
  condExp_eq : ∀ B, MeasurableSet B → P⟦Y ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (ν ω).real B

end Conditional

end ProbabilityTheory

namespace MeasureTheory

section Filtrations

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The pull-back `t ↦ π⁻¹ (𝓕 t)` of a filtration by a measurable map. -/
def Filtration.comap {ι Ω' : Type*} [Preorder ι] {m' : MeasurableSpace Ω'} (𝓕 : Filtration ι m) (π : Ω' → Ω) (hπ : Measurable π) :
    Filtration ι m' where
  seq t := MeasurableSpace.comap π (𝓕 t)
  mono' _ _ hst := MeasurableSpace.comap_mono (𝓕.mono hst)
  le' t := (MeasurableSpace.comap_mono (𝓕.le t)).trans hπ.comap_le

/-- [kallenberg2021], before Theorem 19.4: `𝓖` is a standard extension of `𝓕`, on the same space:
`𝓕 t ⊆ 𝓖 t`, and `𝓖 t` is conditionally independent of `𝓕_∞ = ⨆ s, 𝓕 s` given `𝓕 t`, for every `t`.
In `CondIndepField` the conditioning σ-field comes first. -/
structure IsStandardExtension (𝓕 𝓖 : Filtration ℝ≥0 m) (P : Measure Ω) : Prop where
  le : ∀ t, 𝓕 t ≤ 𝓖 t
  condIndepField : ∀ t, CondIndepField (𝓕 t) (𝓖 t) (⨆ s, 𝓕 s) P

/-- [kallenberg2021], Theorems 19.4 and 19.13: `(Ω', 𝓖, P')`, with the projection `π`, is a standard
extension of the filtered probability space `(Ω, 𝓕, P)`: `π` is surjective and measure preserving,
`𝓖` is right-continuous and complete for `P'`, and it is a standard extension of the filtration `𝓕`
pulled back to `Ω'`. -/
structure IsStandardExtensionBy {Ω' : Type*} {m' : MeasurableSpace Ω'} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (𝓖 : Filtration ℝ≥0 m')
    (P' : Measure Ω') (π : Ω' → Ω) : Prop where
  measurePreserving : MeasurePreserving π P' P
  surjective : Function.Surjective π
  isRightContinuous : 𝓖.IsRightContinuous
  isCompleteFor : 𝓖.IsCompleteFor P'
  isStandardExtension : IsStandardExtension (𝓕.comap π measurePreserving.measurable) 𝓖 P'

/-- [kallenberg2021], Theorem 19.11: `𝓕` is the complete filtration induced by the process `X`: the
ambient σ-field is complete, and `𝓕 t` is generated by the variables `X s`, `s ≤ t`, and all the
null sets of the ambient space. -/
structure IsCompleteInducedFiltration {E : Type*} [MeasurableSpace E] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → E) :
    Prop where
  isComplete : P.IsComplete
  eq_sup : ∀ t, 𝓕 t = (⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance) ⊔
    MeasurableSpace.generateFrom {A | P A = 0}

/-- [kallenberg2021], Theorem 19.4: the inverse clock `τ_s = inf {t ≥ 0 ; C_t > s}`, with value `⊤`
if `C` does not exceed `s`. The level `s` has the type of the values of `C`: later chapters use
clocks with values in `[0, ∞]`. -/
noncomputable def inverseRate {V : Type*} [LT V] (C : ℝ≥0 → Ω → V) (s : V) : Ω → WithTop ℝ≥0 :=
  debut {p | s < C p.1 p.2}

theorem monotone_inverseRate {V : Type*} [Preorder V] (C : ℝ≥0 → Ω → V) (ω : Ω) : Monotone fun s ↦ inverseRate C s ω :=
  fun _ _ h ↦ sInf_le_sInf (Set.image_mono fun _ ht ↦ lt_of_le_of_lt h ht)

/-- [kallenberg2021], Theorem 19.4: the filtration `𝓖 s = 𝓕_{τ_s}` of the inverse clock. The σ-field
at an optional time is that of the book. That the times are optional is
`isStoppingTime_inverseRate`. -/
noncomputable def inverseRateFiltration (𝓕 : Filtration ℝ≥0 m) (C : ℝ≥0 → Ω → ℝ)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) : Filtration ℝ≥0 m :=
  𝓕.timeChange (fun s : ℝ≥0 ↦ inverseRate C s) hτ fun ω _ _ h ↦ monotone_inverseRate C ω (NNReal.coe_le_coe.2 h)

end Filtrations

section Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Lemma 19.1: the process `exp (i M_t + Q_t / 2)`. It is used with `Q = [M]`. -/
noncomputable def complexExponential (M Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * M t ω + Q t ω / 2)

/-- [kallenberg2021], before Theorem 19.4: `M` is an isotropic continuous local martingale in `ℝ^d`,
with rate process `C`: `[M^i] = C` for every `i`, and `[M^i, M^j] = 0` for `i ≠ j`. For `d = 0`
nothing is said of `C`. -/
structure IsIsotropicWithRate {d : ℕ} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → ℝ) : Prop where
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P M
  isCovariation_self : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω i) C
  isCovariation_of_ne : ∀ i j, i ≠ j → IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) fun _ _ ↦ 0

/-- [kallenberg2021], before Theorem 19.4: `Z` is an isotropic complex continuous local martingale,
with rate process `C`: `[Re Z] = [Im Z] = C` and `[Re Z, Im Z] = 0`. -/
structure IsComplexIsotropicWithRate (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) (C : ℝ≥0 → Ω → ℝ) : Prop where
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P Z
  isCovariation_re : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).re) C
  isCovariation_im : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (Z t ω).im) C
  isCovariation_re_im : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).im) fun _ _ ↦ 0

/-- [kallenberg2021], before Proposition 19.8: the real processes `M i` are strongly orthogonal:
`[M i, M j] = 0` for `i ≠ j`. -/
def IsStronglyOrthogonal {ι : Type*} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  Pairwise fun i j ↦ IsCovariation 𝓕 P (M i) (M j) fun _ _ ↦ 0

/-- [kallenberg2021], Theorem 19.9 (i), Lemma 19.12 and Proposition 19.14: `ξ` is a version of
`∑_i ∫_0^∞ U^i dM^i`: every `U i` is in `L(M i)`, and almost surely `ξ = lim_t ∑_i (U^i · M^i)_t`.
-/
def IsTerminalIntegral {ι : Type*} [Fintype ι] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M U : ι → ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : Prop :=
  ∃ J : ι → ℝ≥0 → Ω → ℝ, (∀ i, IsStochasticIntegral 𝓕 P (M i) (U i) (J i)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ i, J i t ω) atTop (𝓝 (ξ ω))

/-- [kallenberg2021], Lemma 19.10 (i): `ξ` is a version of the improper integral `∫_0^T V dX`, the
limit in probability, as `t` increases to `T`, of the integrals `∫_0^t V dX`. Only the integrals on
`[0, T)` need to exist. Meant for `T > 0`. -/
def IsImproperIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0) (X V : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : Prop :=
  ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegralBefore 𝓕 P (fun _ ↦ (T : WithTop ℝ≥0)) X V J ∧ TendstoInMeasure P J (𝓝[<] T) ξ

/-- [kallenberg2021], before Lemma 19.10: the average `v̄_t = (1 - t)⁻¹ ∫_t^1 v_s ds`. It is `0` for
`t ≥ 1`, where the book leaves it undefined. -/
noncomputable def tailAverage (v : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (1 - (t : ℝ))⁻¹ * ∫ s in Set.Ioc t 1, v s ∂lebesgueNNReal

end Martingales

end MeasureTheory
