/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Internal.Compensator.DefinitionChecks

/-! # Auxiliary results: check of the Stieltjes measure and integral of a path

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.PathsAndSteps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] pathVariation_zero

/-- The Lebesgue–Stieltjes measure of a sum of two nondecreasing right-continuous paths is the sum
of their measures. -/
lemma pathMeasure_add {x y : ℝ≥0 → ℝ} (hmono : Monotone x) (hrc : IsRightContinuous x)
    (hmono' : Monotone y) (hrc' : IsRightContinuous y) :
    pathMeasure (fun t ↦ x t + y t) = pathMeasure x + pathMeasure y := by
  have hsum_mono : Monotone (fun t ↦ x t + y t) := hmono.add hmono'
  have hsf : hsum_mono.stieltjesFunction = hmono.stieltjesFunction + hmono'.stieltjesFunction := by
    refine StieltjesFunction.ext fun t ↦ ?_
    rw [StieltjesFunction.add_apply, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq,
      Monotone.stieltjesFunction_eq]
    change Function.rightLim (x + y) t = Function.rightLim x t + Function.rightLim y t
    rw [rightLim_eq_of_tendsto (hrc t), rightLim_eq_of_tendsto (hrc' t),
      rightLim_eq_of_tendsto ((hrc t).add (hrc' t))]
    rfl
  simp only [pathMeasure, dite_eq_left hsum_mono, dite_eq_left hmono, dite_eq_left hmono']
  rw [hsf, StieltjesFunction.measure_add]

/-- The positive part `(|x|_t + (x_t - x_0))/2` of a path of locally bounded variation is
nondecreasing. -/
private lemma monotone_posPart {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) := by
  intro s t hst
  have h := abs_sub_le_pathVariation_sub hx hst
  have h' : -(x t - x s) ≤ pathVariation x t - pathVariation x s := (neg_le_abs _).trans h
  dsimp
  linarith

/-- The negative part `(|x|_t - (x_t - x_0))/2` of a path of locally bounded variation is
nondecreasing. -/
private lemma monotone_negPart {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  intro s t hst
  have h := abs_sub_le_pathVariation_sub hx hst
  have h' : x t - x s ≤ pathVariation x t - pathVariation x s := (le_abs_self _).trans h
  dsimp
  linarith

/-- The positive part `(|x|_t + (x_t - x_0))/2` of a right-continuous path of locally bounded
variation is right-continuous. -/
private lemma isRightContinuous_posPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsRightContinuous (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) := by
  have hv := isRightContinuous_pathVariation hx hrc
  exact ((hv.add (hrc.sub IsRightContinuous.const)).div IsRightContinuous.const
    (fun _ ↦ by norm_num))

/-- The negative part `(|x|_t - (x_t - x_0))/2` of a right-continuous path of locally bounded
variation is right-continuous. -/
private lemma isRightContinuous_negPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsRightContinuous (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  have hv := isRightContinuous_pathVariation hx hrc
  exact ((hv.sub (hrc.sub IsRightContinuous.const)).div IsRightContinuous.const
    (fun _ ↦ by norm_num))

/-- The positive part of any path vanishes at time `0`. -/
private lemma posPart_zero (x : ℝ≥0 → ℝ) :
    (pathVariation x 0 + (x 0 - x 0)) / 2 = 0 := by
  simp [pathVariation_zero]

/-- The negative part of any path vanishes at time `0`. -/
private lemma negPart_zero (x : ℝ≥0 → ℝ) :
    (pathVariation x 0 - (x 0 - x 0)) / 2 = 0 := by
  simp [pathVariation_zero]

/-- The measure `|dx|` is the sum of the measures of the two nondecreasing paths
`(|x|_t ± (x_t - x_0))/2`. -/
lemma pathMeasure_posPart_add_negPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) +
        pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) =
      pathVariationMeasure x := by
  have hp_mono := monotone_posPart hx
  have hq_mono := monotone_negPart hx
  have hp_rc := isRightContinuous_posPart hx hrc
  have hq_rc := isRightContinuous_negPart hx hrc
  rw [← pathMeasure_add hp_mono hp_rc hq_mono hq_rc]
  unfold pathVariationMeasure
  congr 1
  funext r
  ring

/-- The Lebesgue–Stieltjes measure of a nondecreasing right-continuous path gives finite mass to
`(0, t]`. -/
lemma pathMeasure_lt_top {a : ℝ≥0 → ℝ} (hmono : Monotone a) (hrc : IsRightContinuous a)
    (t : ℝ≥0) : pathMeasure a (Set.Ioc 0 t) < ∞ := by
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 t]
  exact ENNReal.ofReal_lt_top

/-- Subtracting a constant from a nondecreasing right-continuous path does not change its
Lebesgue–Stieltjes measure. -/
private lemma pathMeasure_sub_const {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (c : ℝ) :
    pathMeasure (fun r ↦ x r - c) = pathMeasure x := by
  have hsub_mono : Monotone (fun r : ℝ≥0 ↦ x r - c) := fun a b hab ↦
    sub_le_sub_right (hmono hab) c
  have hsub_rc : IsRightContinuous (fun r : ℝ≥0 ↦ x r - c) :=
    hrc.sub IsRightContinuous.const
  have hsf : hsub_mono.stieltjesFunction =
      hmono.stieltjesFunction + StieltjesFunction.const ℝ≥0 (-c) := by
    refine StieltjesFunction.ext fun t ↦ ?_
    rw [StieltjesFunction.add_apply, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq]
    rw [rightLim_eq_of_tendsto (hsub_rc t), rightLim_eq_of_tendsto (hrc t)]
    simp only [StieltjesFunction.const_apply]
    ring
  simp only [pathMeasure, dite_eq_left hmono, dite_eq_left hsub_mono]
  rw [hsf, StieltjesFunction.measure_add, StieltjesFunction.measure_const, add_zero]

/-- Check of `pathVariationMeasure` and `pathIntegral`, for a right-continuous path of locally
finite variation: the mass of `(s, t]` is the variation on `[s, t]`; the integral of `1` is the
increment of the path; the integral is bounded by that of `|v|` for `|dx|`; for a nondecreasing
path, `|dx|` is `dx` and the integral is the usual one. -/
theorem pathIntegral_spec {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    (∀ s t, pathVariationMeasure x (Set.Ioc s t) = eVariationOn x (Set.Icc s t)) ∧
      (∀ t, pathIntegral (fun _ ↦ 1) x t = x t - x 0) ∧
      (∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) →
        ‖pathIntegral v x t‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x) ∧
      (Monotone x → pathVariationMeasure x = pathMeasure x ∧
        ∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), pathIntegral v x t = ∫ s in Set.Ioc 0 t, v s ∂pathMeasure x) := by
  have hv_mono : Monotone (pathVariation x) := monotone_pathVariation hx
  have hv_rc : IsRightContinuous (pathVariation x) := isRightContinuous_pathVariation hx hrc
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hv_mono hv_rc
  have hpos_mono := monotone_posPart hx
  have hneg_mono := monotone_negPart hx
  have hpos_rc := isRightContinuous_posPart hx hrc
  have hneg_rc := isRightContinuous_negPart hx hrc
  have hpos_spec := Kallenberg.Internal.Compensator.pathMeasure_spec hpos_mono hpos_rc
  have hneg_spec := Kallenberg.Internal.Compensator.pathMeasure_spec hneg_mono hneg_rc
  have hsum_measure := pathMeasure_posPart_add_negPart hx hrc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t
    unfold pathVariationMeasure
    rw [hspec.1 s t]
    rcases lt_or_ge t s with hts | hst
    · have hempty : Set.Icc s t = ∅ := Set.Icc_eq_empty_of_lt hts
      rw [hempty]
      simp [ENNReal.ofReal_eq_zero, sub_nonpos.mpr (hv_mono hts.le)]
    · rw [pathVariation_sub_eq hx hst]
      exact ENNReal.ofReal_toReal (eVariationOn_Icc_ne_top hx s t)
  · intro t
    have h0p : (pathVariation x 0 + (x 0 - x 0)) / 2 = 0 := posPart_zero x
    have h0q : (pathVariation x 0 - (x 0 - x 0)) / 2 = 0 := negPart_zero x
    have hp_le : (pathVariation x 0 + (x 0 - x 0)) / 2 ≤
        (pathVariation x t + (x t - x 0)) / 2 := hpos_mono zero_le
    have hq_le : (pathVariation x 0 - (x 0 - x 0)) / 2 ≤
        (pathVariation x t - (x t - x 0)) / 2 := hneg_mono zero_le
    rw [h0p] at hp_le
    rw [h0q] at hq_le
    have hint_one : ∀ (μ : Measure ℝ≥0),
        ∫ s in Set.Ioc 0 t, (1 : ℝ) ∂μ = (μ (Set.Ioc 0 t)).toReal := by
      intro μ
      rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
    unfold pathIntegral
    rw [hint_one, hint_one, hpos_spec.1 0 t, hneg_spec.1 0 t, h0p, h0q, sub_zero, sub_zero]
    rw [ENNReal.toReal_ofReal hp_le, ENNReal.toReal_ofReal hq_le]
    ring
  · intro v t _
    unfold pathIntegral
    calc
      ‖(∫ s in Set.Ioc 0 t, v s ∂
            pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2)) -
          ∫ s in Set.Ioc 0 t, v s ∂
            pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2)‖ₑ
          ≤ ‖∫ s in Set.Ioc 0 t, v s ∂
              pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2)‖ₑ +
            ‖∫ s in Set.Ioc 0 t, v s ∂
              pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2)‖ₑ :=
        enorm_sub_le
      _ ≤ (∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂
              pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2)) +
            (∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂
              pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2)) :=
        add_le_add (enorm_integral_le_lintegral_enorm v) (enorm_integral_le_lintegral_enorm v)
      _ = ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x := by
        rw [← lintegral_add_measure, ← Measure.restrict_add, hsum_measure]
  · intro hmono
    have hvar_eq : ∀ r : ℝ≥0, pathVariation x r = x r - x 0 := by
      intro r
      have h := (hmono.monotoneOn Set.univ).eVariationOn_eq (Set.mem_univ (0 : ℝ≥0))
        (Set.mem_univ r)
      simp only [Set.univ_inter] at h
      unfold pathVariation
      rw [h, ENNReal.toReal_ofReal (sub_nonneg_of_le (hmono zero_le))]
    have hmeasure_v : pathVariationMeasure x = pathMeasure x := by
      unfold pathVariationMeasure
      have hfun : pathVariation x = fun r : ℝ≥0 ↦ x r - x 0 := funext hvar_eq
      rw [hfun]
      exact pathMeasure_sub_const hmono hrc (x 0)
    have hmeasure_pos : pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) =
        pathMeasure x := by
      have hfun : (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) =
          fun r : ℝ≥0 ↦ x r - x 0 := by
        funext r
        rw [hvar_eq r]
        ring
      rw [hfun]
      exact pathMeasure_sub_const hmono hrc (x 0)
    have hmeasure_neg : pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) = 0 := by
      have hfun : (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) =
          fun _ : ℝ≥0 ↦ (0 : ℝ) := by
        funext r
        rw [hvar_eq r]
        ring
      rw [hfun, pathMeasure_const 0]
    refine ⟨hmeasure_v, ?_⟩
    intro v t
    unfold pathIntegral
    rw [hmeasure_pos, hmeasure_neg]
    simp
