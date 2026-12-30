/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PerfectAdditiveVersions
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.LocalTime.WeightedAdditiveFunctional
public import Kallenberg.Internal.LocalTime.IntegralRevuzMeasure
public import Kallenberg.Internal.LocalTime.RevuzMeasureSigmaFiniteness
public import Kallenberg.Internal.LocalTime.PotentialRevuzDuality
public import Kallenberg.Internal.LocalTime.RevuzPotentialIdentity
public import Kallenberg.Internal.LocalTime.RevuzMeasureUniqueness

/-! # Revuz measures of Brownian additive functionals

[kallenberg2021], 29.20 to 29.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- [kallenberg2021], before Lemma 29.20: `ν_A g = ∫ dx E_x ∫_0^1 g(X_t) dA_t` for every measurable
`g ≥ 0`, for a continuous additive functional `A` of Brownian motion. -/
theorem lintegral_revuzMeasure (hQ : IsBrownianFamily Q) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ A t ω) ∂Q x := by
  exact Kallenberg.Internal.LocalTime.lintegral_revuzMeasure hQ hA hg

/-- [kallenberg2021], before Lemma 29.20: the functional `A_t = ∫_0^t f(X_s) ds` of Brownian motion,
for a bounded, measurable `f ≥ 0`, is a continuous additive functional, and its Revuz measure has
the density `f`. -/
theorem revuzMeasure_integral_eq_withDensity (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f)
    (hb : ∃ C, ∀ x, f x ≤ C) :
    IsContinuousPathAdditiveFunctional Q (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) =
        volume.withDensity fun x ↦ (f x : ℝ≥0∞) := by
  exact Kallenberg.Internal.LocalTime.revuzMeasure_integral_eq_withDensity hQ hf hb

/-- [kallenberg2021], Lemma 29.20: the Revuz measure of a continuous additive functional of Brownian
motion in `ℝ^d` is σ-finite. It need not be finite on bounded sets. -/
theorem sigmaFinite_revuzMeasure (hQ : IsBrownianFamily Q) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) : SigmaFinite (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) := by
  exact Kallenberg.Internal.LocalTime.sigmaFinite_revuzMeasure hQ hA

/-- [kallenberg2021], Theorem 29.21 (Hunt, Revuz): for a continuous additive functional `A` of
Brownian motion in `ℝ^d` with Revuz measure `ν_A`, `U_A^α = U^α ν_A` for every `α ≥ 0`, at every
point `x`. Both sides may be infinite. -/
theorem additivePotential_eq_brownianPotential_revuzMeasure (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) (α : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    additivePotential Q A α x = brownianPotential α (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x := by
  exact Kallenberg.Internal.LocalTime.additivePotential_eq_brownianPotential_revuzMeasure hQ hA α x

/-- [kallenberg2021], Corollary 29.22: two continuous additive functionals of Brownian motion in
`ℝ^d` are almost surely equal, under `P_x` for every `x`, iff they have the same Revuz measure. -/
theorem forall_indistinguishable_iff_revuzMeasure_eq (hQ : IsBrownianFamily Q)
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A)
    (hB : IsContinuousPathAdditiveFunctional Q B) :
    (∀ x, Indistinguishable (Q x) A B) ↔
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A = revuzMeasure volume Q (fun t ω ↦ ω.1 t) B := by
  exact Kallenberg.Internal.LocalTime.forall_indistinguishable_iff_revuzMeasure_eq hQ hA hB

end Kallenberg
