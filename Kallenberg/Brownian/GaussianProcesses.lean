/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Internal.Brownian.GaussianProcesses
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.Brownian.GaussianMarkovProcesses

/-! # Gaussian processes, spherical symmetry and Markov properties

[kallenberg2021], 14.1, 14.2, 14.4, 14.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], start of Chapter 14: Mathlib's `IsGaussianProcess`, for real processes, is the
book's notion: every finite linear combination of values of the process is Gaussian. -/
theorem isGaussianProcess_iff_linearCombination {T : Type*} {X : T → Ω → ℝ} :
    IsGaussianProcess X P ↔
      ∀ (n : ℕ) (t : Fin n → T) (c : Fin n → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i * X (t i) ω) P := by
  exact Kallenberg.Internal.Brownian.isGaussianProcess_iff_linearCombination

/-- Check of `IsSphericallySymmetric`: the standard Gaussian law is spherically symmetric, and a
point mass is so only at the origin. -/
theorem isSphericallySymmetric_stdGaussian_and_dirac_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsSphericallySymmetric ∧
      ∀ x : E, (Measure.dirac x).IsSphericallySymmetric ↔ x = 0 := by
  exact Kallenberg.Internal.Brownian.isSphericallySymmetric_stdGaussian_and_dirac_iff

/-- Check of `IsMarkovProcess`: for an adapted process, the Markov property says that
`P(X u ∈ A | 𝓕 t) = P(X u ∈ A | X t)` a.s. for `t ≤ u` and measurable `A`. -/
theorem isMarkovProcess_iff_condExp {ι S : Type*} [Preorder ι] [mS : MeasurableSpace S]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → S} :
    IsMarkovProcess X 𝓕 P ↔
      Adapted 𝓕 X ∧ ∀ t u, t ≤ u → ∀ A : Set S, MeasurableSet A →
        P⟦X u ⁻¹' A | 𝓕 t⟧ =ᵐ[P] P⟦X u ⁻¹' A | mS.comap (X t)⟧ := by
  exact Kallenberg.Internal.Brownian.isMarkovProcess_iff_condExp

/-- [kallenberg2021], after Proposition 14.10, as a check of `IsMarkovProcess`: a Brownian motion is
a Markov process for its induced filtration. -/
theorem isMarkovProcess_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianReal B P) :
    IsMarkovProcess B (Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable) P := by
  exact Kallenberg.Internal.Brownian.isMarkovProcess_of_isBrownianReal hBm hB

end Checks

/-! ### 14.1: covariance and independence -/

section Covariance

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- [kallenberg2021], Lemma 14.1 (i): two Gaussian processes on the same index set, possibly on
different probability spaces, with the same mean and covariance functions have the same law, on the
product σ-field. -/
theorem identDistrib_of_covariance_eq {T : Type*} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y P') (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P')
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' := by
  exact Kallenberg.Internal.Brownian.identDistrib_of_covariance_eq hXm hYm hX hY hmean hcov

/-- [kallenberg2021], Lemma 14.1 (ii): jointly Gaussian processes `X k` on index sets `T k` are
independent, as processes, iff any two values of two different processes are uncorrelated. -/
theorem iIndepFun_iff_covariance_eq_zero {κ : Type*} {T : κ → Type*} {X : (k : κ) → T k → Ω → ℝ}
    (hX : IsGaussianProcess (fun (p : (k : κ) × T k) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun k ω (t : T k) ↦ X k t ω) P ↔
      ∀ j k, j ≠ k → ∀ (s : T j) (t : T k), cov[X j s, X k t; P] = 0 := by
  exact Kallenberg.Internal.Brownian.iIndepFun_iff_covariance_eq_zero hX

end Covariance

/-! ### 14.2: spherical symmetry -/

/-- [kallenberg2021], Proposition 14.2 (Maxwell): for independent random variables `ξ 1, …, ξ d`
with `d ≥ 2`, the joint law is spherically symmetric iff the variables are centered Gaussian with a
common variance `v`. The degenerate case `v = 0` is included. -/
theorem isSphericallySymmetric_iff_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) {ξ : Fin d → Ω → ℝ}
    (hξ : ∀ k, AEMeasurable (ξ k) P) (hind : iIndepFun ξ P) :
    (P.map fun ω ↦ WithLp.toLp 2 fun k ↦ ξ k ω :
        Measure (EuclideanSpace ℝ (Fin d))).IsSphericallySymmetric ↔
      ∃ v : ℝ≥0, ∀ k, HasLaw (ξ k) (gaussianReal 0 v) P := by
  exact Kallenberg.Internal.Brownian.isSphericallySymmetric_iff_gaussianReal hd hξ hind

/-! ### 14.4: independent increments -/

section IndependentIncrements

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Theorem 14.4 (Lévy): a continuous process `X` in `ℝᵈ` with `X 0 = 0` has
independent increments iff it is Gaussian and there are continuous `b` and `a`, where `a` has
non-negative definite increments, such that `X t - X s` has law `N(b t - b s, a t - a s)` for
`s < t` and `Cov(X s, X t) = a s - a 0` for `s ≤ t`. -/
theorem hasIndepIncrements_iff_covariance (hXm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    HasIndepIncrements X P ↔
      IsGaussianProcess X P ∧
        ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ),
          Continuous b ∧ Continuous a ∧ (∀ s t, s ≤ t → (a t - a s).PosSemidef) ∧
            (∀ s t, s < t →
              HasLaw (fun ω ↦ X t ω - X s ω) (multivariateGaussian (b t - b s) (a t - a s)) P) ∧
            ∀ s t, s ≤ t → ∀ i j, cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] = (a s - a 0) i j := by
  exact Kallenberg.Internal.Brownian.hasIndepIncrements_iff_covariance hXm h0 hcont

/-- [kallenberg2021], Theorem 14.4 (Lévy), the implication (i) ⇒ (ii), which holds in every
dimension. -/
theorem isGaussianWithIncrementLaws_of_hasIndepIncrements (hXm : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hX : HasIndepIncrements X P) : IsGaussianWithIncrementLaws X P := by
  exact Kallenberg.Internal.Brownian.isGaussianWithIncrementLaws_of_hasIndepIncrements hXm h0 hcont hX

/-- [kallenberg2021], Theorem 14.4 (Lévy), in dimension at most `1`, where no condition on the
covariances is needed. -/
theorem hasIndepIncrements_iff_isGaussianWithIncrementLaws (hd : d ≤ 1) (hXm : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    HasIndepIncrements X P ↔ IsGaussianWithIncrementLaws X P := by
  exact Kallenberg.Internal.Brownian.hasIndepIncrements_iff_isGaussianWithIncrementLaws hd hXm h0 hcont

/-- [kallenberg2021], Theorem 14.4, counterexample: in every dimension `d ≥ 2` there is a continuous
Gaussian process that starts at `0`, whose increments `X t - X s` have law `N(0, (t - s) I)`, as for
a Brownian motion, and are not independent. -/
theorem exists_isGaussianProcess_not_hasIndepIncrements (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
        (∀ ω, Continuous fun t ↦ X t ω) ∧ IsGaussianProcess X P ∧
        (∀ s t : ℝ≥0, s < t → HasLaw (fun ω ↦ X t ω - X s ω)
          (multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        ¬ HasIndepIncrements X P := by
  exact Kallenberg.Internal.Brownian.exists_isGaussianProcess_not_hasIndepIncrements hd

/-- [kallenberg2021], Theorem 14.4: the reading without the condition on the covariances does not
hold. -/
theorem not_hasIndepIncrementsIffIncrementLawsWithoutCrossCovariance :
    ¬ HasIndepIncrementsIffIncrementLawsWithoutCrossCovariance := by
  exact Kallenberg.Internal.Brownian.not_hasIndepIncrementsIffIncrementLawsWithoutCrossCovariance

end IndependentIncrements

/-! ### 14.7: Gaussian Markov processes -/

section Markov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Proposition 14.7, first assertion: a Gaussian process with covariance function
`r` is Markov, for its induced filtration, iff `r s u = r s t * r t u / r t t` for `s ≤ t ≤ u`,
where `0 / 0 = 0`. The index set is any linear order. -/
theorem isMarkovProcess_iff_covariance {ι : Type*} [LinearOrder ι] {X : ι → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P) :
    IsMarkovProcess X (Filtration.natural X fun t ↦ (hXm t).stronglyMeasurable) P ↔
      ∀ s t u, s ≤ t → t ≤ u →
        cov[X s, X u; P] = cov[X s, X t; P] * cov[X t, X u; P] / cov[X t, X t; P] := by
  exact Kallenberg.Internal.Brownian.isMarkovProcess_iff_covariance hXm hX

/-- [kallenberg2021], Proposition 14.7, second assertion: the covariance function of a stationary
Gaussian Markov process on `ℝ` is `a e^{-b |s - t|}` with `a ≥ 0` and `b ∈ [0, ∞]`. The second
alternative is the case `b = ∞`, where `e^{-b |s - t|}` is `1` for `s = t` and `0` otherwise. -/
theorem exists_covariance_eq_exp_of_stationary {X : ℝ → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsGaussianProcess X P)
    (hMarkov : IsMarkovProcess X (Filtration.natural X fun t ↦ (hXm t).stronglyMeasurable) P)
    (hstat : ∀ h : ℝ, IdentDistrib (fun ω t ↦ X (t + h) ω) (fun ω t ↦ X t ω) P P) :
    ∃ a : ℝ, 0 ≤ a ∧
      ((∃ b : ℝ, 0 ≤ b ∧ ∀ s t, cov[X s, X t; P] = a * Real.exp (-b * |s - t|)) ∨
        ∀ s t, cov[X s, X t; P] = if s = t then a else 0) := by
  exact Kallenberg.Internal.Brownian.exists_covariance_eq_exp_of_stationary hXm hX hMarkov hstat

end Markov

end Kallenberg

