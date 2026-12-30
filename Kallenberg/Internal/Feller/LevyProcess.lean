/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Feller.DefinitionsGenerator
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # Feller processes: Lévy processes and Lévy triples

First consequences of the definition of a Lévy process, and the multiples of a Lévy triple. These
lemmas are shared by the proofs of the statements of `Kallenberg.Feller.Characteristics` and
`Kallenberg.Feller.Levy`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.Feller

/-! ### Lévy processes -/

/-- A Lévy process has a probability law and its values are almost everywhere measurable; these
consequences are not part of the definition. -/
theorem IsLevyProcess_isProbabilityMeasure_and_aemeasurable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : IsLevyProcess X P) :
    IsProbabilityMeasure P ∧ ∀ t, AEMeasurable (X t) P := by
  refine ⟨?_, fun t ↦ ?_⟩
  · exact (hX.hasIndepIncrements 0 (fun _ ↦ (0 : ℝ≥0)) (fun _ _ _ ↦ le_rfl)).isProbabilityMeasure
  · have hstat : IdentDistrib (fun ω ↦ X (0 + t) ω - X 0 ω)
        (fun ω ↦ X (0 + t) ω - X 0 ω) P P :=
      hX.hasStationaryIncrements 0 0 t
    have h0 : (fun ω ↦ X (0 + t) ω - X 0 ω) =ᵐ[P] X t := by
      filter_upwards [hX.zero] with ω hω
      simp [hω]
    exact hstat.aemeasurable_fst.congr h0

/-- The law of `X (s + t)` is the convolution of the laws of `X s` and `X t`, by independence and
stationarity of the increments. -/
theorem IsLevyProcess.map_add_eq_conv {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (s t : ℝ≥0) :
    P.map (X (s + t)) = (P.map (X s)).conv (P.map (X t)) := by
  have hP := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hmeas := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  have hstat : IdentDistrib (fun ω ↦ X (s + t) ω - X s ω) (fun ω ↦ X (0 + t) ω - X 0 ω) P P :=
    hX.hasStationaryIncrements s 0 t
  have h0 : (fun ω ↦ X (0 + t) ω - X 0 ω) =ᵐ[P] X t := by
    filter_upwards [hX.zero] with ω hω
    simp [hω]
  have hinc : P.map (fun ω ↦ X (s + t) ω - X s ω) = P.map (X t) := by
    rw [hstat.map_eq, Measure.map_congr h0]
  have hindep : (X s) ⟂ᵢ[P] (fun ω ↦ X (s + t) ω - X s ω) :=
    hX.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := s) (t := s + t)
      zero_le (le_add_of_nonneg_right zero_le) hX.zero
  have hmap := hindep.map_add_eq_map_conv_map₀ (hmeas s) hstat.aemeasurable_fst
  rw [hinc] at hmap
  have hpt : (X s + fun ω ↦ X (s + t) ω - X s ω) = X (s + t) := by
    funext ω
    exact add_sub_cancel _ _
  rwa [hpt] at hmap

/-! ### Multiples of a Lévy triple -/

section Scale

variable {d : ℕ}

/-- The multiple `t T` of a Lévy triple `T` by a nonnegative real number `t`. -/
noncomputable def scaleLevyTriple (T : LevyTriple d) (t : ℝ≥0) : LevyTriple d where
  cov := (t : ℝ) • T.cov
  drift := (t : ℝ) • T.drift
  levy := ENNReal.ofReal (t : ℝ) • T.levy
  posSemidef := T.posSemidef.smul t.coe_nonneg
  isLevyMeasure := by
    constructor
    · rw [Measure.smul_apply, smul_eq_mul, T.isLevyMeasure.zero, mul_zero]
    · rw [lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.isLevyMeasure.lintegral_lt_top

/-- The Lévy–Khinchin exponent of the multiple `t T` of a Lévy triple is `t` times the exponent of
`T`. -/
theorem levyExponent_scaleLevyTriple (T : LevyTriple d) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    Kallenberg.Internal.InfinitelyDivisible.levyExponent (scaleLevyTriple T t) u =
      ((t : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u := by
  have hc : (ENNReal.ofReal (t : ℝ)).toReal = (t : ℝ) :=
    ENNReal.toReal_ofReal t.coe_nonneg
  have hdrift : (((inner ℝ u (((t : ℝ) • T.drift)) : ℝ) : ℂ)) =
      ((t : ℝ) : ℂ) * ((⟪u, T.drift⟫ : ℝ) : ℂ) := by
    rw [inner_smul_right]
    push_cast
    ring
  have hcovR : (∑ i, ∑ j, u i * (((t : ℝ) • T.cov) i j) * u j) =
      (t : ℝ) * (∑ i, ∑ j, u i * T.cov i j * u j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcov : ((∑ i, ∑ j, u i * (((t : ℝ) • T.cov) i j) * u j : ℝ) : ℂ) =
      ((t : ℝ) : ℂ) * ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) := by
    rw [hcovR]
    push_cast
    ring
  unfold Kallenberg.Internal.InfinitelyDivisible.levyExponent
  simp only [scaleLevyTriple]
  rw [integral_smul_measure, hc, Complex.real_smul, hdrift, hcov]
  ring

end Scale

end Kallenberg.Internal.Feller
