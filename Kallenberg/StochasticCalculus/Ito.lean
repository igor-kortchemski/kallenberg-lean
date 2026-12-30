/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.ExitTimeAnnouncement
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.ComplexCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
public import Kallenberg.Internal.StochasticCalculus.StratonovichIntegral
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Kallenberg.Internal.StochasticCalculus.BrownianStratonovichIntegral
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.LocalItoFormula
public import Kallenberg.Internal.StochasticCalculus.StratonovichFormula
public import Kallenberg.Internal.StochasticCalculus.AnalyticItoFormula

/-! # Itô and Fisk–Stratonovich formulas

[kallenberg2021], 18.18 to 18.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 18.18: Itô's formula -/

section Ito

/-- [kallenberg2021], after Theorem 18.18: the substitution rule for ordinary Stieltjes integrals,
to which formula (9) reduces when there is no martingale part:
`f (x_t) = f (x_0) + ∑_i ∫_0^t ∂_i f (x) dx^i` for a continuous path of locally finite variation.
Here `f` of class `C¹` is enough. -/
theorem comp_eq_add_sum_pathIntegral {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hcont : Continuous x)
    (hx : ∀ i, LocallyBoundedVariationOn (fun t ↦ x t i) Set.univ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ≥0) :
    f (x t) = f (x 0) + ∑ i, pathIntegral (fun s ↦ partialDeriv i f (x s)) (fun s ↦ x s i) t := by
  exact Kallenberg.Internal.StochasticCalculus.comp_eq_add_sum_pathIntegral hcont hx hf t

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.18 (Itô): for a continuous semi-martingale `X` in `ℝ^d` and `f` of
class `C²`, `f (X) = f (X_0) + ∑_i ∂_i f (X) · X^i + (1/2) ∑_{i, j} ∂²_{ij} f (X) · [X^i, X^j]`,
almost surely at all times together. Here `I i = ∂_i f (X) · X^i` and `C i j = [X^i, X^j]`. The
integrals exist by `exists_isSemimartingaleIntegral_of_continuous`, and those of the last sum are
Stieltjes integrals, for each `ω`. -/
theorem ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (X t ω)) (I i))
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  exact Kallenberg.Internal.StochasticCalculus.ito_formula h𝓕 hX hf hI hC

/-- [kallenberg2021], formula (11) of Chapter 18, the case `d = 1` of Theorem 18.18:
`f (X) = f (X_0) + f' (X) · X + (1/2) f'' (X) · [X]`. -/
theorem ito_formula_real (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ deriv f (X t ω)) I) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦
      f (X 0 ω) + I t ω + 1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (X s ω)) Q t ω := by
  exact Kallenberg.Internal.StochasticCalculus.ito_formula_real h𝓕 hf hI hQ

/-- [kallenberg2021], before and after Theorem 18.18: `f (X)` is again a continuous semi-martingale,
with canonical decomposition obtained by substituting `M^i + A^i` for `X^i` in formula (9): the
martingale part is `f (X_0) + ∑_i ∂_i f (X) · M^i`, and the part of locally finite variation is
`∑_i ∂_i f (X) · A^i + (1/2) ∑_{i, j} ∂²_{ij} f (X) · [M^i, M^j]`. -/
theorem isContinuousSemimartingaleDecomposition_comp (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    {M A : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (M i) (A i)) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {J : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsSemimartingaleIntegral 𝓕 P (M i) (fun t ω ↦ partialDeriv i f (X t ω)) (J i))
    (hC : ∀ i j, IsCovariation 𝓕 P (M i) (M j) (C i j)) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω) fun t ω ↦
      ∑ i, finiteVariationIntegral (fun s ω ↦ partialDeriv i f (X s ω)) (A i) t ω +
        1 / 2 * ∑ i, ∑ j,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleDecomposition_comp h𝓕 hX hf hJ hC

end Ito

/-! ### 18.19: the local Itô formula -/

section LocalIto

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Corollary 18.19, with the times of formula (12): for a continuous
adapted process `X` and an open set `D`, the exit time `ζ_D` is predictable, announced by the times
`n ∧ inf {t ≥ 0 ; ρ (X_t, Dᶜ) ≤ 1 / n}`. The times `inf {t ∈ [0, n] ; ρ (X_t, Dᶜ) ≤ 1 / n}` need not
be nondecreasing in `n`. -/
theorem isAnnouncedBy_firstExitTime (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : Adapted 𝓕 X)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {D : Set (Fin d → ℝ)} (hD : IsOpen D) :
    IsAnnouncedBy 𝓕 P (firstExitTime X D) (approachTime X D) := by
  exact Kallenberg.Internal.StochasticCalculus.isAnnouncedBy_firstExitTime h𝓕 hX hcont hD

/-- Check of `IsContinuousSemimartingaleBefore`: the notion does not depend on the announcing
sequence. With `isAnnouncedBy_firstExitTime`, for a continuous adapted process `X` it is the
definition of the book, with the times of formula (12). -/
theorem isContinuousSemimartingaleBefore_iff (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) (X : ℝ≥0 → Ω → ℝ) :
    IsContinuousSemimartingaleBefore 𝓕 P ζ X ↔ ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n)) := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleBefore_iff h𝓕 hσ X

/-- Check of the notions on `[0, ζ)`: for `ζ = ∞` they are the usual ones. -/
theorem before_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (X Y V C : ℝ≥0 → Ω → ℝ) :
    (IsContinuousSemimartingaleBefore 𝓕 P (fun _ ↦ ⊤) X ↔ IsContinuousSemimartingale 𝓕 P X) ∧
      (IsSemimartingaleCovariationBefore 𝓕 P (fun _ ↦ ⊤) X Y C ↔ IsSemimartingaleCovariation 𝓕 P X Y C) ∧
      (IsSemimartingaleIntegralBefore 𝓕 P (fun _ ↦ ⊤) X V Y ↔ IsSemimartingaleIntegral 𝓕 P X V Y) := by
  exact Kallenberg.Internal.StochasticCalculus.before_top_iff h𝓕 X Y V C

/-- Check of the notions on `[0, ζ)`: covariations and integrals on `[0, ζ)` are almost surely
unique before `ζ`. -/
theorem before_unique (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {X Y V C C' I I' : ℝ≥0 → Ω → ℝ} :
    (IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C → IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C' →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → C t ω = C' t ω) ∧
      (IsSemimartingaleIntegralBefore 𝓕 P ζ X V I → IsSemimartingaleIntegralBefore 𝓕 P ζ X V I' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → I t ω = I' t ω) := by
  exact Kallenberg.Internal.StochasticCalculus.before_unique h𝓕

/-- [kallenberg2021], Corollary 18.19: let `D` be an open set of `ℝ^d`, `X` a continuous
semi-martingale on `[0, ζ_D)` and `f` of class `C²` on `D`. Then the integrals
`I i = ∂_i f (X) · X^i` and the covariations `C i j = [X^i, X^j]` exist on `[0, ζ_D)`, and Itô's
formula (9) holds almost surely, at all times `t < ζ_D` together. In the last sum the path of
`C i j` is stopped at `t`, since its variation may be infinite on `[0, ζ_D)`. The set `D` need not
be connected, and `X_0` need not be in `D`. -/
theorem local_ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hX : ∀ i, IsContinuousSemimartingaleBefore 𝓕 P (firstExitTime X D) fun t ω ↦ X t ω i)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f D) :
    (∀ i, ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (X t ω)) J) ∧
      (∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
        (fun t ω ↦ X t ω j) Q) ∧
      ∀ (I : Fin d → ℝ≥0 → Ω → ℝ) (C : Fin d → Fin d → ℝ≥0 → Ω → ℝ),
        (∀ i, IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
          (fun t ω ↦ partialDeriv i f (X t ω)) (I i)) →
        (∀ i j, IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < firstExitTime X D ω → f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
            1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω))
              (fun s ω ↦ C i j (min s t) ω) t ω := by
  exact Kallenberg.Internal.StochasticCalculus.local_ito_formula h𝓕 hD hX hf

end LocalIto

/-! ### 18.20: complex semi-martingales -/

section ComplexIto

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsComplexCovariation`: for `Z = X + i Y`, `[Z] = [X] + 2 i [X, Y] - [Y]`. It is a
complex continuous semi-martingale. -/
theorem isComplexCovariation_self_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Y Q R K : ℝ≥0 → Ω → ℝ}
    (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) (hR : IsSemimartingaleCovariation 𝓕 P Y Y R)
    (hK : IsSemimartingaleCovariation 𝓕 P X Y K) (C : ℝ≥0 → Ω → ℂ) :
    (IsComplexCovariation 𝓕 P (fun t ω ↦ (X t ω : ℂ) + Y t ω * Complex.I) (fun t ω ↦ (X t ω : ℂ) + Y t ω * Complex.I) C ↔
      Indistinguishable P C fun t ω ↦ (Q t ω : ℂ) + 2 * Complex.I * K t ω - R t ω) ∧
      IsComplexContinuousSemimartingale 𝓕 P fun t ω ↦ (Q t ω : ℂ) + 2 * Complex.I * K t ω - R t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isComplexCovariation_self_iff h𝓕 hQ hR hK C

/-- Check of `IsComplexIntegral`: for `W` in `L(Z)` the integral `W · Z` exists; it is almost surely
unique, and it is a complex continuous semi-martingale. -/
theorem exists_isComplexIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {Z W : ℝ≥0 → Ω → ℂ} :
    (IsComplexIntegrand 𝓕 P Z W → ∃ I : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z W I) ∧
      ∀ I I' : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z W I → IsComplexIntegral 𝓕 P Z W I' →
        Indistinguishable P I I' ∧ IsComplexContinuousSemimartingale 𝓕 P I := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isComplexIntegral_and_unique h𝓕

/-- [kallenberg2021], Corollary 18.20: let `f` be analytic on an open set `D` of `ℂ`, and `Z` a
complex continuous semi-martingale which almost surely stays in `D`. Then
`f (Z) = f (Z_0) + f' (Z) · Z + (1/2) f'' (Z) · [Z]`, with the complex derivatives of `f` and the
bilinear `[Z]`. Here `I = f' (Z) · Z`, `C = [Z]` and `J = f'' (Z) · [Z]`; these processes exist. The
set `D` need not be connected. -/
theorem complex_ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {Z : ℝ≥0 → Ω → ℂ} (hZ : IsComplexContinuousSemimartingale 𝓕 P Z)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    (∃ I C J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z (fun t ω ↦ deriv f (Z t ω)) I ∧ IsComplexCovariation 𝓕 P Z Z C ∧
      IsComplexIntegral 𝓕 P C (fun t ω ↦ deriv (deriv f) (Z t ω)) J) ∧
      ∀ I C J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z (fun t ω ↦ deriv f (Z t ω)) I → IsComplexCovariation 𝓕 P Z Z C →
        IsComplexIntegral 𝓕 P C (fun t ω ↦ deriv (deriv f) (Z t ω)) J →
          Indistinguishable P (fun t ω ↦ f (Z t ω)) fun t ω ↦ f (Z 0 ω) + I t ω + 1 / 2 * J t ω := by
  exact Kallenberg.Internal.StochasticCalculus.complex_ito_formula h𝓕 hD hf hZ hZD

end ComplexIto

/-! ### 18.21: the Fisk–Stratonovich integral -/

section Stratonovich

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (13) of Chapter 18: for continuous semi-martingales `X` and `Y`, the
integral `∫ X ∘ dY` exists; it is almost surely unique, and it is a continuous semi-martingale. -/
theorem exists_isStratonovichIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsStratonovichIntegral 𝓕 P Y X Z) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsStratonovichIntegral 𝓕 P Y X Z → IsStratonovichIntegral 𝓕 P Y X Z' →
        Indistinguishable P Z Z' ∧ IsContinuousSemimartingale 𝓕 P Z := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isStratonovichIntegral_and_unique h𝓕 hX hY

/-- Check of `IsStratonovichIntegral`: for an `𝓕`-Brownian motion `B`, `∫_0^t B ∘ dB = B_t² / 2`. It
is not a local martingale, although `B` is one. -/
theorem isStratonovichIntegral_brownian (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsStratonovichIntegral 𝓕 P B B (fun t ω ↦ B t ω ^ 2 / 2) ∧ ¬ IsLocalMartingale 𝓕 P fun t ω ↦ B t ω ^ 2 / 2 := by
  exact Kallenberg.Internal.StochasticCalculus.isStratonovichIntegral_brownian h𝓕 hB hB𝓕

/-- [kallenberg2021], Theorem 18.21 (i) (Fisk, Stratonovich): for a continuous semi-martingale `X`
in `ℝ^d` and `f` of class `C³`, the processes `∂_i f (X)` are continuous semi-martingales, and
`f (X_t) = f (X_0) + ∑_i ∫_0^t ∂_i f (X) ∘ dX^i`, almost surely at all times together. -/
theorem stratonovich_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) :
    (∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ partialDeriv i f (X t ω)) ∧
      ∀ J : Fin d → ℝ≥0 → Ω → ℝ,
        (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (X t ω)) (J i)) →
          Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω := by
  exact Kallenberg.Internal.StochasticCalculus.stratonovich_formula h𝓕 hX hf

/-- [kallenberg2021], Theorem 18.21 (ii): `X ∘ (Y ∘ Z) = (X Y) ∘ Z` for continuous semi-martingales.
Here `R = Y ∘ Z`, that is `∫ Y ∘ dZ`, and the two integrals `X ∘ R` and `(X Y) ∘ Z` have the same
versions. -/
theorem isStratonovichIntegral_assoc (h𝓕 : 𝓕.IsCompleteFor P) {X Y Z R : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hZ : IsContinuousSemimartingale 𝓕 P Z) (hR : IsStratonovichIntegral 𝓕 P Z Y R) (S : ℝ≥0 → Ω → ℝ) :
    IsStratonovichIntegral 𝓕 P R X S ↔ IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ X t ω * Y t ω) S := by
  exact Kallenberg.Internal.StochasticCalculus.isStratonovichIntegral_assoc h𝓕 hX hY hZ hR S

end Stratonovich

end Kallenberg

