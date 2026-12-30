/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableBracketCauchySchwarz
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence

/-! # Cauchy-Schwarz inequality for the variation of [X, Y]

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For nonnegative reals `q` and `r`, `ofReal (sqrt (q * r))` is `(ofReal q * ofReal r) ^ (1 / 2)`.
-/
private lemma ofReal_sqrt_mul_eq_rpow_mul (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.sqrt (q * r)) = (ENNReal.ofReal q * ENNReal.ofReal r) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hq hr) (by norm_num),
    ENNReal.ofReal_mul hq]

/-- Almost surely, all the path regularity properties and the positive-semidefiniteness inequalities
for rational coefficients of two optional covariations hold simultaneously. -/
private theorem ae_optionalCovariation_good (h𝓕 : 𝓕.IsCompleteFor P) {X Y C Q R : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hQ : IsOptionalCovariation 𝓕 P X X Q)
    (hR : IsOptionalCovariation 𝓕 P Y Y R) :
    ∀ᵐ ω ∂P,
      C 0 ω = 0 ∧ Q 0 ω = 0 ∧ R 0 ω = 0 ∧
      IsRightContinuous (fun t ↦ C t ω) ∧ IsRightContinuous (fun t ↦ Q t ω) ∧
      IsRightContinuous (fun t ↦ R t ω) ∧
      Monotone (fun t ↦ Q t ω) ∧ Monotone (fun t ↦ R t ω) ∧
      (∀ a b : ℚ, Monotone fun t ↦
        (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω + (b : ℝ) ^ 2 * R t ω) := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hX hY).2.2 C hC).2.2.1
  have hQ0 : ∀ᵐ ω ∂P, Q 0 ω = 0 :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ).2.2.1
  have hR0 : ∀ᵐ ω ∂P, R 0 ω = 0 :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hY hY).2.2 R hR).2.2.1
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hR
  have hquad : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P,
      Monotone fun t ↦ (q.1 : ℝ) ^ 2 * Q t ω + 2 * (q.1 : ℝ) * (q.2 : ℝ) * C t ω +
        (q.2 : ℝ) ^ 2 * R t ω := by
    rintro ⟨a, b⟩
    let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (a : ℝ) * X t ω + (b : ℝ) * Y t ω
    have hYX : IsOptionalCovariation 𝓕 P Y X C := isOptionalCovariation_comm.mpr hC
    have hLX : IsOptionalCovariation 𝓕 P L X
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isOptionalCovariation_linear h𝓕 hQ hYX (a : ℝ) (b : ℝ)
    have hLY : IsOptionalCovariation 𝓕 P L Y
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isOptionalCovariation_linear h𝓕 hC hR (a : ℝ) (b : ℝ)
    have hXL : IsOptionalCovariation 𝓕 P X L
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isOptionalCovariation_comm.mpr hLX
    have hYL : IsOptionalCovariation 𝓕 P Y L
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isOptionalCovariation_comm.mpr hLY
    have hVlin : IsOptionalCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) * ((a : ℝ) * Q t ω + (b : ℝ) * C t ω) +
          (b : ℝ) * ((a : ℝ) * C t ω + (b : ℝ) * R t ω)) :=
      isOptionalCovariation_linear h𝓕 hXL hYL (a : ℝ) (b : ℝ)
    have hV : IsOptionalCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω +
          (b : ℝ) ^ 2 * R t ω) := by
      refine IsOptionalCovariation.congr h𝓕 hVlin (Indistinguishable.refl P L)
        (Indistinguishable.refl P L) ?_
      exact .of_forall fun t ω ↦ by ring
    exact ae_monotone_of_isOptionalCovariation_self h𝓕 hV
  have hPSD : ∀ᵐ ω ∂P, ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω + (b : ℝ) ^ 2 * R t ω := by
    filter_upwards [ae_all_iff.2 hquad] with ω hω a b
    exact hω (a, b)
  filter_upwards [hC0, hQ0, hR0, ae_isCadlag_of_isOptionalCovariation h𝓕 hC,
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ, ae_isCadlag_of_isOptionalCovariation h𝓕 hR,
    hQmono, hRmono, hPSD]
    with ω hC0 hQ0 hR0 hCc hQc hRc hQm hRm hPSDω
  exact ⟨hC0, hQ0, hR0, hCc.isRightContinuous, hQc.isRightContinuous, hRc.isRightContinuous,
    hQm, hRm, hPSDω⟩

/-- Step for [kallenberg2021], Theorem 20.6 (iii): almost surely, for all measurable `f` and `g` of
time together and all `t`, the weighted Cauchy–Schwarz inequality holds for the variation of
`[X, Y]`. -/
theorem ae_forall_lintegral_enorm_mul_optionalCovariation_le (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C Q R : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hQ : IsOptionalCovariation 𝓕 P X X Q)
    (hR : IsOptionalCovariation 𝓕 P Y Y R) :
    ∀ᵐ ω ∂P, ∀ f g : ℝ≥0 → ℝ, Measurable f → Measurable g → ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖f s * g s‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) ≤
        ((∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂pathMeasure fun s ↦ Q s ω) *
          ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂pathMeasure fun s ↦ R s ω) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_optionalCovariation_good h𝓕 hC hQ hR] with ω hgood
  obtain ⟨-, -, -, hCrc, hQrc, hRrc, -, -, hPSD⟩ := hgood
  intro f g hf hg t
  exact lintegral_enorm_mul_le_of_forall_monotone hCrc hQrc hRrc hPSD hf hg t

/-- [kallenberg2021], Theorem 20.6 (iii): almost surely, for all `t`,
`|[X, Y]_t| ≤ ∫_0^t |d[X, Y]| ≤ ([X]_t [Y]_t)^{1/2}`. Here `C = [X, Y]`, `Q = [X]`,
`R = [Y]`, and the middle term is the total variation of `C` on `[0, t]`. -/
theorem ae_enorm_optionalCovariation_le (h𝓕 : 𝓕.IsCompleteFor P) {X Y C Q R : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hQ : IsOptionalCovariation 𝓕 P X X Q)
    (hR : IsOptionalCovariation 𝓕 P Y Y R) :
    ∀ᵐ ω ∂P, ∀ t, ‖C t ω‖ₑ ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ∧
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
        (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_optionalCovariation_good h𝓕 hC hQ hR] with ω hgood
  obtain ⟨hC0, hQ0, hR0, -, -, -, hQm, hRm, hPSDω⟩ := hgood
  intro t
  constructor
  · have hed := eVariationOn.edist_le (fun s ↦ C s ω) (x := 0) (y := t)
      (Set.mem_Icc.2 ⟨le_rfl, zero_le⟩) (Set.mem_Icc.2 ⟨zero_le, le_rfl⟩)
    have hed' : edist (C t ω) (C 0 ω) ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) := by
      rwa [edist_comm] at hed
    rwa [edist_eq_enorm_sub, hC0, sub_zero] at hed'
  · have hQt : 0 ≤ Q t ω := by
      simpa only [hQ0] using hQm (zero_le : (0 : ℝ≥0) ≤ t)
    have hRt : 0 ≤ R t ω := by
      simpa only [hR0] using hRm (zero_le : (0 : ℝ≥0) ≤ t)
    have hbound := eVariationOn_Icc_le_of_forall_monotone (c := fun s ↦ C s ω)
      (q := fun s ↦ Q s ω) (r := fun s ↦ R s ω) hPSDω 0 t
    calc
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t)
          ≤ ENNReal.ofReal (Real.sqrt ((Q t ω - Q 0 ω) * (R t ω - R 0 ω))) := hbound
      _ = ENNReal.ofReal (Real.sqrt (Q t ω * R t ω)) := by rw [hQ0, hR0, sub_zero, sub_zero]
      _ = (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) :=
            ofReal_sqrt_mul_eq_rpow_mul (Q t ω) (R t ω) hQt hRt

end Kallenberg.Internal.Semimartingales
