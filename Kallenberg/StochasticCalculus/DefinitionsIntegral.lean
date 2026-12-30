/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Integrals of continuous semimartingales

[kallenberg2021], Chapter 18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section Integrals

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 18.13: the class `L(A)` of integrands of a process `A` of
locally finite variation: the progressive processes `V` such that almost surely `∫_0^t |V| |dA| < ∞`
for every `t`. -/
structure IsVariationIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (A V : ℝ≥0 → Ω → ℝ) : Prop where
  isStronglyProgressive : IsStronglyProgressive 𝓕 V
  lt_top : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) < ∞

/-- [kallenberg2021], before Corollary 18.13: the class `L(X) = L(M) ∩ L(A)` of integrands of a
continuous semi-martingale `X` with canonical decomposition `M + A`. The decomposition is almost
surely unique, and the class does not depend on it. -/
def IsSemimartingaleIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X V : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧ IsMartingaleIntegrand 𝓕 P M V ∧
    IsVariationIntegrand 𝓕 P A V

/-- The random measure `d[M] + |dA|` on `ℝ≥0`, for a continuous semi-martingale with canonical
decomposition `M + A`. It has no mass at `0`. -/
noncomputable def integratorMeasure (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ≥0 :=
  pathMeasure (fun t ↦ covariation 𝓕 P M M t ω) + pathVariationMeasure (fun t ↦ A t ω)

/-- [kallenberg2021], Theorem 18.11: `I` is a version of the integral `V · M`, for a continuous
local martingale `M` and `V` in `L(M)`. It is a continuous local martingale, `0` at time `0`, with
`[I, N] = V · [M, N]` for every continuous local martingale `N`. The last integral is the Stieltjes
integral, for each `ω`. -/
structure IsStochasticIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V I : ℝ≥0 → Ω → ℝ) : Prop where
  integrator : IsContinuousLocalMartingale 𝓕 P M
  integrand : IsMartingaleIntegrand 𝓕 P M V
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P I
  zero : ∀ᵐ ω ∂P, I 0 ω = 0
  isCovariation : ∀ N C : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsCovariation 𝓕 P M N C →
    IsCovariation 𝓕 P I N (finiteVariationIntegral V C)

/-- [kallenberg2021], before Corollary 18.13, and before Theorem 18.24 for the extension: `Y` is a
version of the integral `V · X = V' · M + V' · A`, where `X = M + A` is the canonical decomposition
and `V'` is a process of `L(X)` with `V = V'` almost everywhere for `d[M] + |dA|`, almost surely.
For `V` in `L(X)`, take `V' = V`. -/
def IsSemimartingaleIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X V Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A V' I : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧ IsStochasticIntegral 𝓕 P M V' I ∧
    IsVariationIntegrand 𝓕 P A V' ∧ (∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω) ∧
      Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V' A t ω

/-- [kallenberg2021], before Theorem 18.24: the class `L̂(X)` of the processes `V`, measurable in
`(t, ω)`, that agree with some process `V'` of `L(X)`, almost surely, almost everywhere for
`d[M] + |dA|`. -/
structure IsExtendedSemimartingaleIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X V : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : Measurable (Function.uncurry V)
  exists_ae_eq : ∃ M A V' : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧
    IsMartingaleIntegrand 𝓕 P M V' ∧ IsVariationIntegrand 𝓕 P A V' ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω

/-- [kallenberg2021], before Theorem 18.16: `C` is a version of the covariation `[X, Y] = [M, N]` of
continuous semi-martingales with canonical decompositions `X = M + A` and `Y = N + B`. -/
def IsSemimartingaleCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Y C : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A N B : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧
    IsContinuousSemimartingaleDecomposition 𝓕 P Y N B ∧ IsCovariation 𝓕 P M N C

/-- [kallenberg2021], before Corollary 18.13: a continuous semi-martingale in `ℝ^d` is a process
whose components are continuous semi-martingales. -/
def IsVectorContinuousSemimartingale {d : ℕ} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i

/-- [kallenberg2021], formula (13) of Chapter 18: `Z` is a version of the Fisk–Stratonovich integral
`∫ X ∘ dY = X · Y + [X, Y] / 2`. The integrator `Y` comes first. -/
def IsStratonovichIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Y X Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ I C : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P Y X I ∧ IsSemimartingaleCovariation 𝓕 P X Y C ∧
    Indistinguishable P Z fun t ω ↦ I t ω + C t ω / 2

/-- [kallenberg2021], Theorem 18.22: a map `Φ` from processes to processes is a continuous linear
extension, to the class `L(M)`, of the elementary integral on the class `𝓔`. All equalities are up
to indistinguishability, and nothing is said of `Φ` outside `L(M)`. The values of `Φ` are not
assumed adapted, or continuous in time. -/
structure IsContinuousLinearIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  elementary : ∀ V : StepProcess 𝓕, V.IsElementary → Indistinguishable P (Φ V.toProcess) (V.integral M)
  linear : ∀ U V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M U → IsMartingaleIntegrand 𝓕 P M V → ∀ a b : ℝ,
    Indistinguishable P (Φ fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * Φ U t ω + b * Φ V t ω
  continuous : ∀ V : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsMartingaleIntegrand 𝓕 P M (V n)) → ∀ t : ℝ≥0, 0 < t →
    TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t) atTop
      (fun _ ↦ 0) →
      TendstoInMeasure P (fun n ↦ runningSup (Φ (V n)) t) atTop (fun _ ↦ 0)

end Integrals

section LocalCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The partial derivative `∂_i f` of a function on `ℝ^d`. The second derivative `∂²_{ij} f` is
`partialDeriv i (partialDeriv j f)`. -/
noncomputable def partialDeriv {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- [kallenberg2021], before Corollary 18.19: the first time `ζ_D = inf {t ≥ 0 ; X_t ∉ D}` when `X`
exits `D`. It is `⊤` if `X` stays in `D`, and `0` if `X_0 ∉ D`. -/
noncomputable def firstExitTime {E : Type*} (X : ℝ≥0 → Ω → E) (D : Set E) : Ω → WithTop ℝ≥0 :=
  debut {p | X p.1 p.2 ∉ D}

/-- [kallenberg2021], formula (12) of Chapter 18, in a form that is nondecreasing in `n`: the times
`n ∧ inf {t ≥ 0 ; ρ (X_t, Dᶜ) ≤ 1 / n}`, for `n = 1, 2, …`; the index `n` here stands for `n + 1`
there. The distance is that of `E`, and it is `∞` if `D` is the whole space. -/
noncomputable def approachTime {E : Type*} [PseudoEMetricSpace E] (X : ℝ≥0 → Ω → E) (D : Set E) (n : ℕ) (ω : Ω) :
    WithTop ℝ≥0 :=
  min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (debut {p | Metric.infEDist (X p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω)

/-- [kallenberg2021], before Corollary 18.19: `X` is a continuous semi-martingale on `[0, ζ)`: for
some optional times `σ n` announcing `ζ`, every `X^{σ n}` is a continuous semi-martingale. The
values of `X` from the time `ζ > 0` on do not matter. -/
def IsContinuousSemimartingaleBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n))

/-- [kallenberg2021], before Corollary 18.19: `C` is a version of `[X, Y]` on `[0, ζ)`: for some
optional times `σ n` announcing `ζ`, `C^{σ n} = [X^{σ n}, Y^{σ n}]` for every `n`. -/
def IsSemimartingaleCovariationBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X Y C : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧
    ∀ n, IsSemimartingaleCovariation 𝓕 P (stoppedProcess X (σ n)) (stoppedProcess Y (σ n)) (stoppedProcess C (σ n))

/-- [kallenberg2021], before Corollary 18.19: `Y` is a version of `V · X` on `[0, ζ)`: for some
optional times `σ n` announcing `ζ`, `Y^{σ n} = V · X^{σ n}` for every `n`. The values of `V` after
`σ n` do not matter in this integral, since `X^{σ n}` is then constant. -/
def IsSemimartingaleIntegralBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X V Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧
    ∀ n, IsSemimartingaleIntegral 𝓕 P (stoppedProcess X (σ n)) V (stoppedProcess Y (σ n))

end LocalCalculus

section Complex

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 18.20: a complex continuous semi-martingale `Z = X + i Y`,
with `X` and `Y` real continuous semi-martingales. -/
def IsComplexContinuousSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) : Prop :=
  IsContinuousSemimartingale 𝓕 P (fun t ω ↦ (Z t ω).re) ∧ IsContinuousSemimartingale 𝓕 P fun t ω ↦ (Z t ω).im

/-- [kallenberg2021], before Corollary 18.20: `C` is a version of the covariation `[Z, W]` of
complex continuous semi-martingales, extended to be bilinear over `ℂ`, with no conjugate:
`[X + i Y, X' + i Y'] = [X, X'] - [Y, Y'] + i ([X, Y'] + [Y, X'])`. So
`[Z] = [Z, Z] = [X] - [Y] + 2 i [X, Y]`. -/
def IsComplexCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z W C : ℝ≥0 → Ω → ℂ) : Prop :=
  ∃ C₁₁ C₂₂ C₁₂ C₂₁ : ℝ≥0 → Ω → ℝ,
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).re) C₁₁ ∧
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (W t ω).im) C₂₂ ∧
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).im) C₁₂ ∧
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (W t ω).re) C₂₁ ∧
    Indistinguishable P C fun t ω ↦
      ((C₁₁ t ω - C₂₂ t ω : ℝ) : ℂ) + ((C₁₂ t ω + C₂₁ t ω : ℝ) : ℂ) * Complex.I

/-- [kallenberg2021], before Corollary 18.20: the class `L(Z)`, for `Z = X + i Y`, of the processes
`W = U + i V` with `U` and `V` in `L(X) ∩ L(Y)`. -/
def IsComplexIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z W : ℝ≥0 → Ω → ℂ) : Prop :=
  IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).re) ∧
    IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (W t ω).re) ∧
    IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).im) ∧
    IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) fun t ω ↦ (W t ω).im

/-- [kallenberg2021], before Corollary 18.20: `I` is a version of the integral
`W · Z = U · X - V · Y + i (U · Y + V · X)`, for `Z = X + i Y` and `W = U + i V`. The integrator `Z`
comes first. -/
def IsComplexIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Z W I : ℝ≥0 → Ω → ℂ) : Prop :=
  ∃ I₁ I₂ I₃ I₄ : ℝ≥0 → Ω → ℝ,
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).re) I₁ ∧
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (W t ω).im) I₂ ∧
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (W t ω).re) I₃ ∧
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (W t ω).im) I₄ ∧
    Indistinguishable P I fun t ω ↦ ((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I

end Complex

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

/-- [kallenberg2021], before Theorem 18.24: a finite random time change: a family of finite optional
times `τ s`, nondecreasing and right-continuous in `s`, for every `ω`. -/
structure IsFiniteTimeChange (𝓕 : Filtration ℝ≥0 m) (τ : ℝ≥0 → Ω → ℝ≥0) : Prop where
  isStoppingTime : ∀ s, IsStoppingTime 𝓕 fun ω ↦ (τ s ω : WithTop ℝ≥0)
  mono : ∀ ω, Monotone fun s ↦ τ s ω
  isRightContinuous : ∀ ω, IsRightContinuous fun s ↦ τ s ω

/-- [kallenberg2021], before Theorem 18.24: the induced filtration `𝓖 s = 𝓕_{τ s}` of a finite
random time change. -/
def IsFiniteTimeChange.filtration (hτ : IsFiniteTimeChange 𝓕 τ) : Filtration ℝ≥0 m :=
  𝓕.timeChange (fun s ω ↦ (τ s ω : WithTop ℝ≥0)) hτ.isStoppingTime fun ω _ _ h ↦ WithTop.coe_le_coe.2 (hτ.mono ω h)

/-- [kallenberg2021], before Theorem 18.24: `X` is `τ`-continuous: almost surely it is continuous,
and constant on every interval `[τ_{s-}, τ_s]`, `s ≥ 0`, with `τ_{0-} = 0`. A time `u ≤ τ_s` is in
this interval iff `τ_r ≤ u` for every `r < s`; for `s = 0` this is `[0, τ_0]`. -/
def IsTimeChangeContinuous (P : Measure Ω) (τ : ℝ≥0 → Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (Continuous fun t ↦ X t ω) ∧ ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → X u ω = X (τ s ω) ω

end TimeChange

/-- [kallenberg2021], before Theorem 18.25: a process `V` on `S × ℝ₊` is progressive if, for every
`t`, its restriction to `S × [0, t]` is measurable for `𝓢 ⊗ 𝓑[0, t] ⊗ 𝓕 t`. -/
def IsParamProgressive {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] (𝓕 : Filtration ℝ≥0 m)
    (V : S → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (S × Set.Iic t)).prod (𝓕 t)]
    fun p : (S × Set.Iic t) × Ω ↦ V p.1.1 p.1.2 p.2

end MeasureTheory
