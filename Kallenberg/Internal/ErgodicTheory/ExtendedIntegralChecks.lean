/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Auxiliary results

Checks of the extended integral, of x (log₊ x)^r, of products of maps and of conditional
expectations.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.StationarySequences`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- Check of `ENNReal.mulLogPow`: on real numbers it is `|x| (log₊ |x|)^r`, and for `r = 0` it is
the identity. -/
theorem mulLogPow_ofReal_abs_and_mulLogPow_zero :
    (∀ (r x : ℝ), 0 ≤ r → ENNReal.mulLogPow r (ENNReal.ofReal |x|) = ENNReal.ofReal (|x| * Real.posLog |x| ^ r)) ∧
      ∀ x : ℝ≥0∞, ENNReal.mulLogPow 0 x = x := by
  constructor
  · intro r x hr
    rw [ENNReal.mulLogPow]
    by_cases hx0 : x = 0
    · subst x
      simp [Real.posLog_zero]
    · have hpos : 0 < |x| := abs_pos.mpr hx0
      rcases lt_trichotomy |x| 1 with hlt | hone | hgt
      · have hlog : Real.log |x| < 0 := Real.log_neg hpos hlt
        have hposlog : Real.posLog |x| = 0 := by rw [Real.posLog, max_eq_left hlog.le]
        rw [hposlog, ENNReal.log_ofReal_of_pos hpos, EReal.real_coe_toENNReal,
          ENNReal.ofReal_of_nonpos hlog.le]
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · simp [Real.rpow_zero]
        · simp [ENNReal.zero_rpow_of_pos hrpos, Real.zero_rpow hrpos.ne']
      · rw [hone]
        rw [Real.posLog_one, ENNReal.log_ofReal_of_pos (by norm_num), Real.log_one,
          EReal.real_coe_toENNReal, ENNReal.ofReal_zero]
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · simp
        · simp [ENNReal.zero_rpow_of_pos hrpos, Real.zero_rpow hrpos.ne']
      · have hlog : 0 < Real.log |x| := Real.log_pos hgt
        have hposlog : Real.posLog |x| = Real.log |x| := by
          rw [Real.posLog, max_eq_right hlog.le]
        rw [hposlog, ENNReal.log_ofReal_of_pos hpos, EReal.real_coe_toENNReal,
          ENNReal.ofReal_rpow_of_nonneg hlog.le hr,
          ← ENNReal.ofReal_mul (abs_nonneg x)]
  · intro x
    rw [ENNReal.mulLogPow, ENNReal.rpow_zero, mul_one]

/-- Check of `extIntegral`: for an integrable real function, it is the Bochner integral. For a real
random variable, it is the extended mean of its law. -/
theorem extIntegral_coe_eq_integral_and_eq_extMean {f : Ω → ℝ} :
    (Integrable f P → extIntegral (fun ω ↦ (f ω : EReal)) P = ((∫ ω, f ω ∂P : ℝ) : EReal)) ∧
      (AEMeasurable f P → extIntegral (fun ω ↦ (f ω : EReal)) P = (P.map f).extMean) := by
  constructor
  · intro hf
    have hA : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≠ ∞ := (Integrable.lintegral_lt_top hf).ne
    have hB : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂P) ≠ ∞ := (Integrable.lintegral_lt_top hf.neg).ne
    have hE : extIntegral (fun ω ↦ (f ω : EReal)) P =
        ((∫⁻ ω, ENNReal.ofReal (f ω) ∂P : ℝ≥0∞) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-f ω) ∂P : ℝ≥0∞) : EReal) := by
      simp [extIntegral]
    rw [hE, ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB, ← EReal.coe_sub]
    congr 1
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm
  · intro hf
    have h1 : ∫⁻ x, ENNReal.ofReal x ∂(P.map f) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P :=
      lintegral_map' (f := fun x : ℝ ↦ ENNReal.ofReal x) ENNReal.measurable_ofReal.aemeasurable hf
    have h2 : ∫⁻ x, ENNReal.ofReal (-x) ∂(P.map f) = ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P :=
      lintegral_map' (f := fun x : ℝ ↦ ENNReal.ofReal (-x))
        (ENNReal.measurable_ofReal.comp measurable_neg).aemeasurable hf
    rw [Measure.extMean, h1, h2]
    simp [extIntegral]

/-- A difference of extended nonnegative reals is `⊥` exactly when the second is `∞`. -/
private lemma ereal_sub_eq_bot_iff (a b : ℝ≥0∞) :
    ((a : EReal) - (b : EReal)) = ⊥ ↔ b = ∞ := by
  constructor
  · intro hbot
    by_contra hb
    by_cases ha : a = ∞
    · rw [ha, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hb, EReal.top_sub_coe] at hbot
      exact (by simp : (⊤ : EReal) ≠ ⊥) hbot
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub] at hbot
      exact EReal.coe_ne_bot _ hbot
  · intro hb
    rw [hb, EReal.coe_ennreal_top, EReal.sub_top]

/-- If the positive-part integral of `f` is finite, then its extended integral is not `-∞` exactly
when the negative-part integral is finite. -/
theorem extIntegral_ne_bot_iff {f : Ω → EReal}
    (hf : ∫⁻ ω, (f ω).toENNReal ∂P < ∞) :
    extIntegral f P ≠ ⊥ ↔ ∫⁻ ω, (-f ω).toENNReal ∂P < ∞ := by
  have _ := hf.ne
  have h := ereal_sub_eq_bot_iff (∫⁻ ω, (f ω).toENNReal ∂P) (∫⁻ ω, (-f ω).toENNReal ∂P)
  rw [Ne, extIntegral, h, lt_top_iff_ne_top]

/-- A real a.e. measurable function with finite positive-part integral whose extended integral is
not `-∞` is integrable. -/
theorem integrable_of_bot_lt_extIntegral {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hA : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ∞)
    (hbot : extIntegral (fun ω ↦ (f ω : EReal)) P ≠ ⊥) :
    Integrable f P := by
  have hB : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P < ∞ := by
    have h := (extIntegral_ne_bot_iff (f := fun ω ↦ (f ω : EReal)) (by simpa using hA)).mp hbot
    simpa using h
  have hpos_nonneg : 0 ≤ᵐ[P] fun ω ↦ max (f ω) 0 :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hneg_nonneg : 0 ≤ᵐ[P] fun ω ↦ max (-f ω) 0 :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hpos_meas : AEStronglyMeasurable (fun ω ↦ max (f ω) 0) P :=
    ((by fun_prop : Measurable fun x : ℝ ↦ max x 0).comp_aemeasurable hf).aestronglyMeasurable
  have hneg_meas : AEStronglyMeasurable (fun ω ↦ max (-f ω) 0) P :=
    ((by fun_prop : Measurable fun x : ℝ ↦ max x 0).comp_aemeasurable hf.neg).aestronglyMeasurable
  have hpos_ne : ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P ≠ ∞ := by
    have heq : ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_max]
      simp
    rw [heq]
    exact hA.ne
  have hneg_ne : ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P ≠ ∞ := by
    have heq : ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P = ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_max]
      simp
    rw [heq]
    exact hB.ne
  have hpos_int : Integrable (fun ω ↦ max (f ω) 0) P :=
    (lintegral_ofReal_ne_top_iff_integrable hpos_meas hpos_nonneg).mp hpos_ne
  have hneg_int : Integrable (fun ω ↦ max (-f ω) 0) P :=
    (lintegral_ofReal_ne_top_iff_integrable hneg_meas hneg_nonneg).mp hneg_ne
  have hdiff : (fun ω ↦ max (f ω) 0) - (fun ω ↦ max (-f ω) 0) = f := by
    funext ω
    exact max_zero_sub_max_neg_zero_eq_self (f ω)
  rw [← hdiff]
  exact hpos_int.sub hneg_int

/-- If `f ≤ g` almost surely for an integrable real function `g`, then the extended integral of `f`
is at most the integral of `g`. -/
theorem extIntegral_mono_ae {f : Ω → EReal} {g : Ω → ℝ}
    (hfg : f ≤ᵐ[P] fun ω ↦ (g ω : EReal)) (hg : Integrable g P) :
    extIntegral f P ≤ ((∫ ω, g ω ∂P : ℝ) : EReal) := by
  have hA : ((∫⁻ ω, (f ω).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      ((∫⁻ ω, (g ω : EReal).toENNReal ∂P : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr <| lintegral_mono_ae <|
      hfg.mono fun _ h => EReal.toENNReal_le_toENNReal h
  have hB : ((∫⁻ ω, (-(g ω : EReal)).toENNReal ∂P : ℝ≥0∞) : EReal) ≤
      ((∫⁻ ω, (-f ω).toENNReal ∂P : ℝ≥0∞) : EReal) := by
    refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr <| lintegral_mono_ae ?_
    filter_upwards [hfg] with ω hω
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hω)
  have hle : extIntegral f P ≤ extIntegral (fun ω ↦ (g ω : EReal)) P := by
    simpa only [extIntegral] using EReal.sub_le_sub hA hB
  have hg' : extIntegral (fun ω ↦ (g ω : EReal)) P = ((∫ ω, g ω ∂P : ℝ) : EReal) :=
    extIntegral_coe_eq_integral_and_eq_extMean.1 hg
  rwa [hg'] at hle

omit [MeasurableSpace S] in
/-- Check of `Function.orderedIterate`: for two maps, it is `T_1^a T_2^b`. -/
theorem orderedIterate_two (T₁ T₂ : S → S) (a b : ℕ) (x : S) :
    Function.orderedIterate ![T₁, T₂] ![a, b] x = T₁^[a] (T₂^[b] x) := by
  simp [Function.orderedIterate]

/-- Check of `iteratedCondExp`: for two σ-fields, it is `E^{𝓖_1} (E^{𝓖_2} g)`. -/
theorem iteratedCondExp_two (𝓖₁ 𝓖₂ : MeasurableSpace Ω) (g : Ω → ℝ) :
    iteratedCondExp P [𝓖₁, 𝓖₂] g = P[P[g | 𝓖₂] | 𝓖₁] := by
  rfl

end Kallenberg.Internal.ErgodicTheory
