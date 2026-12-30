/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.Integral

/-! # Integrals of a finite kernel evaluated at a random state

* `integrable_kernel_real_comp`: for a random element `Y`, the variable `ω ↦ (Q (Y ω)).real J` is
  integrable.
* `setLIntegral_kernel_eq_of_setIntegral_real_eq`: an identity `∫_F Q_Y(J) dP = P(A)` between real
  numbers holds in `ℝ≥0∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.MarkovProcesses

variable {Ω S E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]
  {Q : Kernel S E} [IsFiniteKernel Q] {Y : Ω → S} {J : Set E}

/-- For a finite kernel `Q` and a random element `Y`, the real variable `ω ↦ (Q (Y ω)).real J` is
integrable. -/
theorem integrable_kernel_real_comp (hY : Measurable Y) (hJ : MeasurableSet J) :
    Integrable (fun ω ↦ (Q (Y ω)).real J) P :=
  (Kernel.IsFiniteKernel.integrable (P.map Y) Q hJ).comp_measurable hY

/-- If the Bochner integral over `F` of the real variable `(Q (Y ω)).real J` is the real number
`P.real A`, then the integral over `F` of `Q (Y ω) J`, with values in `ℝ≥0∞`, is `P A`. -/
theorem setLIntegral_kernel_eq_of_setIntegral_real_eq (hY : Measurable Y) (hJ : MeasurableSet J) {F A : Set Ω}
    (h : ∫ ω in F, (Q (Y ω)).real J ∂P = P.real A) : ∫⁻ ω in F, Q (Y ω) J ∂P = P A := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := P.restrict F)
    ((integrable_kernel_real_comp (P := P) (Q := Q) hY hJ).mono_measure Measure.restrict_le_self)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  rw [h, ofReal_measureReal] at h1
  exact (lintegral_congr fun ω ↦ (ofReal_measureReal (measure_ne_top (Q (Y ω)) J)).symm).trans h1.symm

end Kallenberg.Internal.MarkovProcesses
