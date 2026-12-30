/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ItoFormulaJumps
public import Kallenberg.Internal.Semimartingales.ScalarItoFormula
public import Kallenberg.Internal.Semimartingales.DoleansProductConvergence
public import Kallenberg.Internal.Semimartingales.DoleansExponential
public import Kallenberg.Internal.Semimartingales.VariationIntegrationByParts

/-! # Substitution, exponentials, and integration by parts

[kallenberg2021], 20.7, 20.8, 20.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 20.7: the substitution rule -/

section SubstitutionRule

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.7 and its proof: for a semi-martingale `X` in `ℝ^d` and `f` of
class `C²`, the process `f (X)` is a semi-martingale. The integrands `∂_i f (X_-)` are locally
bounded and predictable, and almost surely the sum over the jumps converges absolutely for all `t`.
-/
theorem isSemimartingale_comp (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsSemimartingale 𝓕 P (fun t ω ↦ f (X t ω)) ∧
      (∀ i, IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
        ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) (s : ℝ≥0)| := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_comp h𝓕 hX hf

/-- [kallenberg2021], Theorem 20.7 (Kunita, Watanabe): for a semi-martingale `X` in `ℝ^d` and `f` of
class `C²`, almost surely, for all `t`,
`f (X_t) = f (X_0) + ∑_i ∫_0^t ∂_i f (X_-) dX^i + (1/2) ∑_{i, j} ∫_0^t ∂²_{ij} f (X_-) d[X^i, X^j]^c + J_t`,
where `J_t = ∑_{s ≤ t} (Δf (X_s) - ∑_i ∂_i f (X_{s-}) ΔX^i_s)`. Here `I i = ∂_i f (X_-) · X^i` and
`C i j = [X^i, X^j]`. The integrals exist and the last sum converges absolutely, by
`isSemimartingale_comp`. -/
theorem ito_formula_of_isSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) (I i))
    (hC : ∀ i j, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω +
      ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
        ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) (s : ℝ≥0)) := by
  exact Kallenberg.Internal.Semimartingales.ito_formula_of_isSemimartingale h𝓕 hX hf hI hC

/-- [kallenberg2021], Theorem 20.7, the case `d = 1`:
`f (X_t) = f (X_0) + ∫_0^t f' (X_-) dX + (1/2) ∫_0^t f'' (X_-) d[X]^c + ∑_{s ≤ t} (Δf (X_s) - f' (X_{s-}) ΔX_s)`.
-/
theorem ito_formula_real_of_isSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : IsPredictableIntegral 𝓕 P X (fun t ω ↦ deriv f (leftLimProcess X t ω)) I) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
      deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)|) ∧
      Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (leftLimProcess X s ω)) (finiteVariationContinuousPart Q) t ω +
        ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
          deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  exact Kallenberg.Internal.Semimartingales.ito_formula_real_of_isSemimartingale h𝓕 hf hI hQ

end SubstitutionRule

/-! ### 20.8: the Doléans exponential -/

section DoleansExponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.8: for a semi-martingale `X` with `X_0 = 0`, the Doléans
exponential is a solution of `Z = 1 + Z_- · X`, and every solution is almost surely equal to it at
all times. Here `Q = [X]`. -/
theorem isDoleansSolution_doleansExponential_and_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsDoleansSolution 𝓕 P X (doleansExponential X Q) ∧
      ∀ Z : ℝ≥0 → Ω → ℝ, IsDoleansSolution 𝓕 P X Z ↔ Indistinguishable P Z (doleansExponential X Q) := by
  exact Kallenberg.Internal.Semimartingales.isDoleansSolution_doleansExponential_and_iff_indistinguishable h𝓕 hX hX₀ hQ

/-- [kallenberg2021], after Theorem 20.8: almost surely, for all `t`, the product in the Doléans
exponential is absolutely convergent: the sum of the distances of the factors to `1` is finite, and
the product converges unconditionally. -/
theorem ae_multipliable_doleansExponential (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦
        |(1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) - 1|) ∧
        Multipliable fun s : Set.Iic t ↦
          (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  exact Kallenberg.Internal.Semimartingales.ae_multipliable_doleansExponential h𝓕 hX

/-- [kallenberg2021], after Theorem 20.8: if `ΔX_s = -1`, then the Doléans exponential is `0` at all
times `t ≥ s`. This holds for each `ω`. -/
theorem doleansExponential_eq_zero {Ω : Type*} {X Q : ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : pathJump (fun r ↦ X r ω) s = -1) : doleansExponential X Q t ω = 0 := by
  exact Kallenberg.Internal.Semimartingales.doleansExponential_eq_zero hst hs

/-- [kallenberg2021], after Theorem 20.8: for a continuous semi-martingale,
`𝓔(X) = exp (X - [X] / 2)`. The process `Q = [X]` is also the one of Chapter 18, by
`isOptionalCovariation_iff_isSemimartingaleCovariation`. -/
theorem indistinguishable_doleansExponential_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    Indistinguishable P (doleansExponential X Q) fun t ω ↦ Real.exp (X t ω - Q t ω / 2) := by
  exact Kallenberg.Internal.Semimartingales.indistinguishable_doleansExponential_of_continuous h𝓕 hX hQ

/-- [kallenberg2021], after Theorem 20.8: for a semi-martingale `A` of locally finite variation,
`𝓔(A)_t = exp (A^c_t) ∏_{s ≤ t} (1 + ΔA_s)`, and the product is absolutely convergent. -/
theorem indistinguishable_doleansExponential_of_hasLocallyFiniteVariation (h𝓕 : 𝓕.IsCompleteFor P) {A Q : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyFiniteVariation P A) (hQ : IsOptionalCovariation 𝓕 P A A Q) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
      Multipliable fun s : Set.Iic t ↦ 1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) ∧
      Indistinguishable P (doleansExponential A Q) fun t ω ↦
        Real.exp (finiteVariationContinuousPart A t ω) * ∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) := by
  exact Kallenberg.Internal.Semimartingales.indistinguishable_doleansExponential_of_hasLocallyFiniteVariation h𝓕 hA hQ

end DoleansExponential

/-! ### 20.10: integration by parts with a predictable process -/

section PredictableIntegrationByParts

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 20.10, for any initial value: let `X` be a semi-martingale, and `A` a
predictable process of locally finite variation with regular paths. Then `A` is locally bounded, and
`A X = A_0 X_0 + A · X + X_- · A`, where the last term is a Stieltjes integral. The integrand of the
first integral is `A`, not `A_-`. -/
theorem indistinguishable_mul_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hfv : HasLocallyFiniteVariation P A) :
    IsLocallyBoundedPredictable 𝓕 P A ∧ ∀ I : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X A I →
      Indistinguishable P (fun t ω ↦ A t ω * X t ω) fun t ω ↦
        A 0 ω * X 0 ω + I t ω + finiteVariationIntegral (leftLimProcess X) A t ω := by
  exact Kallenberg.Internal.Semimartingales.indistinguishable_mul_of_isPredictableProcess h𝓕 hX hA hcad hfv

/-- [kallenberg2021], Lemma 20.10: if `X_0 = 0`, then `A X = A · X + X_- · A`. -/
theorem indistinguishable_mul_of_isPredictableProcess_of_zero (h𝓕 : 𝓕.IsCompleteFor P) {X A I : ℝ≥0 → Ω → ℝ}
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hfv : HasLocallyFiniteVariation P A) (hI : IsPredictableIntegral 𝓕 P X A I) :
    Indistinguishable P (fun t ω ↦ A t ω * X t ω) fun t ω ↦ I t ω + finiteVariationIntegral (leftLimProcess X) A t ω := by
  exact Kallenberg.Internal.Semimartingales.indistinguishable_mul_of_isPredictableProcess_of_zero h𝓕 hX₀ hA hcad hfv hI

/-- [kallenberg2021], proof of Lemma 20.10: for `A` predictable, of locally finite variation, with
regular paths, `ΔA · X = [A, X]`: almost surely, for all `t`, `∫_0^t ΔA dX = ∑_{s ≤ t} ΔA_s ΔX_s`.
-/
theorem isPredictableIntegral_pathJump (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hfv : HasLocallyFiniteVariation P A)
    (J : ℝ≥0 → Ω → ℝ) :
    (IsPredictableIntegral 𝓕 P X (fun t ω ↦ pathJump (fun s ↦ A s ω) t) J ↔ IsOptionalCovariation 𝓕 P A X J) ∧
      (IsPredictableIntegral 𝓕 P X (fun t ω ↦ pathJump (fun s ↦ A s ω) t) J ↔ Indistinguishable P J fun t ω ↦
        ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_pathJump h𝓕 hX hA hcad hfv J

end PredictableIntegrationByParts

end Kallenberg

