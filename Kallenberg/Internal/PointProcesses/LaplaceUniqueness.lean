/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Laplace transforms of random variables in `[0, ∞]`

The law of an almost surely finite random variable with values in `[0, ∞]` is determined by its
Laplace transform. This is the uniqueness theorem for random measures on a one-point space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.PointProcesses

/-- Two almost surely finite random variables with values in `[0, ∞]` and with the same Laplace
transform have the same law. -/
lemma identDistrib_of_integral_expNeg_mul_eq {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (hXfin : ∀ᵐ ω ∂P, X ω ≠ ∞) (hYfin : ∀ᵐ ω ∂P', Y ω ≠ ∞)
    (h : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * X ω) ∂P =
      ∫ ω', ENNReal.expNeg ((t : ℝ≥0∞) * Y ω') ∂P') :
    IdentDistrib X Y P P' := by
  have := localizedSpace_unit
  have hsmul : Measurable fun x : ℝ≥0∞ => x • (Measure.dirac () : Measure Unit) :=
    Measure.measurable_of_measurable_coe _ fun B _ => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact measurable_id.mul_const _
  have hfin (x : ℝ≥0∞) (hx : x ≠ ∞) : (x • (Measure.dirac () : Measure Unit)).IsBoundedlyFinite :=
    ⟨fun B _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hx.lt_top (measure_lt_top _ B)⟩
  have hint (f : Unit → ℝ≥0) (x : ℝ≥0∞) :
      ∫⁻ s, (f s : ℝ≥0∞) ∂(x • (Measure.dirac () : Measure Unit)) = (f () : ℝ≥0∞) * x := by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
  have hId := identDistrib_of_integral_expNeg_eq
    (ξ := fun ω => X ω • (Measure.dirac () : Measure Unit)) (η := fun ω => Y ω • (Measure.dirac () : Measure Unit))
    ⟨hsmul.comp hX, hXfin.mono fun ω hω => hfin _ hω⟩ ⟨hsmul.comp hY, hYfin.mono fun ω hω => hfin _ hω⟩
    fun f _ _ => by
      simp only [hint]
      exact h (f ())
  simpa [Function.comp_def] using hId.comp (Measure.measurable_coe MeasurableSet.univ)

end Kallenberg.Internal.PointProcesses
