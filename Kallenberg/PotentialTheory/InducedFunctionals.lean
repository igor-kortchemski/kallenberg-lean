/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ClockPatching
public import Kallenberg.Internal.PotentialTheory.DensityClock
public import Kallenberg.Internal.PotentialTheory.ExitDensitySplit
public import Kallenberg.Internal.PotentialTheory.FreeComparison
public import Kallenberg.Internal.PotentialTheory.GreenExhaustion
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
public import Kallenberg.Internal.PotentialTheory.GreenInjective
public import Kallenberg.Internal.PotentialTheory.GreenLoss
public import Kallenberg.Internal.PotentialTheory.GreenRestart
public import Kallenberg.Internal.PotentialTheory.InducedUniqueness
public import Kallenberg.Internal.PotentialTheory.InnerMoments
public import Kallenberg.Internal.PotentialTheory.LineTransport
public import Kallenberg.Internal.PotentialTheory.PointOccupation
public import Kallenberg.Internal.PotentialTheory.RevuzRecovery
public import Kallenberg.Internal.PotentialTheory.TotalRevuz
public import Kallenberg.Internal.PotentialTheory.VisitSupport

/-! # Additive functionals induced by measures

[kallenberg2021], 34.32. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace Kallenberg

/-! ### 34.32: the additive functional induced by a measure -/

section Induced

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- In [kallenberg2021], Proposition 34.32 (i), let `ν` be a measure on `ℝ^d` such that `G^D ν` is
bounded on `D` for every bounded open set `D`. Then there is a continuous path additive functional
`A` of Brownian motion such that, for every open set `D` and every `x ∈ D`, the expectation under
`P_x` of the terminal value of `A` stopped at the exit from `D` is `G^D ν(x)`. For an unbounded `D`
both sides may be infinite. For a sufficient condition in terms of whole-space potentials, see
`hasBoundedGreenPotentials_of_brownianPotential_le`. -/
theorem exists_isContinuousPathAdditiveFunctional_lintegral_eq_greenPotential (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν) :
    ∃ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, IsContinuousPathAdditiveFunctional Q A ∧
      ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → ∀ x ∈ D,
        ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime D)) ω ∂Q x = greenPotential Q D ν x := by
  exact Kallenberg.Internal.PotentialTheory.exists_isContinuousPathAdditiveFunctional_lintegral_eq_greenPotential hQ hν

/-- [kallenberg2021], Proposition 34.32 (ii): `ν` and `A` determine each other. If `ν` induces `A`
and `ν'` induces `B`, then `A = B` almost surely, under `P_x` for every `x`, iff `ν = ν'`. It is
enough that one of the two measures have bounded Green potentials: on each side of the equivalence,
the other one then has them too. -/
theorem forall_indistinguishable_iff_eq_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q) {ν' : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A) (hB : IsInducedAdditiveFunctional Q ν' B) :
    (∀ x, Indistinguishable (Q x) A B) ↔ ν = ν' := by
  exact Kallenberg.Internal.PotentialTheory.forall_indistinguishable_iff_eq_of_isInducedAdditiveFunctional hQ hν hA hB

/-- [kallenberg2021], Proposition 34.32 (iii): almost surely, the support of the measure `dA` is
contained in the set of the times `t` with `X_t` in the support of `ν`, under `P_x` for every `x`.
-/
theorem ae_support_pathMeasure_subset_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsInducedAdditiveFunctional Q ν A) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, (pathMeasure fun t ↦ A t ω).support ⊆ {t | ω.1 t ∈ ν.support} := by
  exact Kallenberg.Internal.PotentialTheory.ae_support_pathMeasure_subset_of_isInducedAdditiveFunctional hQ hA x

/-- For the whole-space potential condition in [kallenberg2021], Proposition 34.32, suppose
`U(1_D ν)` is bounded on the whole space for every bounded domain `D`. Then `G^D ν` is bounded on
`D` for every bounded open set `D`. -/
theorem hasBoundedGreenPotentials_of_brownianPotential_le (hQ : IsBrownianFamily Q)
    (h : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → IsConnected D → Bornology.IsBounded D →
      ∃ C : ℝ≥0, ∀ x, brownianPotential 0 (ν.restrict D) x ≤ C) : HasBoundedGreenPotentials Q ν := by
  exact Kallenberg.Internal.PotentialTheory.hasBoundedGreenPotentials_of_brownianPotential_le hQ h

/-- In dimension `d ≤ 2`, if the whole-space potential `U(1_D ν)` is bounded on the whole space for
every bounded domain `D`, then `ν = 0`. This is the whole-space potential condition of
[kallenberg2021], Proposition 34.32. The whole-space potential density is infinite everywhere in
these dimensions. -/
theorem eq_zero_of_brownianPotential_le (hd : d ≤ 2)
    (h : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → IsConnected D → Bornology.IsBounded D →
      ∃ C : ℝ≥0, ∀ x, brownianPotential 0 (ν.restrict D) x ≤ C) : ν = 0 := by
  exact Kallenberg.Internal.PotentialTheory.eq_zero_of_brownianPotential_le hd h

/-- Check of `IsInducedAdditiveFunctional`: for a bounded, measurable `f ≥ 0`, the functional
`A_t = ∫_0^t f(X_s) ds` is induced by the measure with density `f`. -/
theorem isInducedAdditiveFunctional_integral (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f)
    (hb : ∃ C, ∀ x, f x ≤ C) :
    IsInducedAdditiveFunctional Q (volume.withDensity fun x ↦ (f x : ℝ≥0∞))
      fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.PotentialTheory.isInducedAdditiveFunctional_integral hQ hf hb

/-- When `G^D ν` is bounded on `D` for every bounded open set `D`, the measure `ν` is the Revuz
measure of the functional `A` it induces, as in Theorem 29.21. This makes explicit how `A`
determines `ν`. It is not part of the item. -/
theorem revuzMeasure_eq_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsInducedAdditiveFunctional Q ν A) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A = ν := by
  exact Kallenberg.Internal.PotentialTheory.revuzMeasure_eq_of_isInducedAdditiveFunctional hQ hν hA

end Induced

section LocalTime

variable {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}

/-- In the setting of the remark before [kallenberg2021], Proposition 34.32, the unit mass at `a` in
dimension `1` has bounded Green potentials. Every additive functional `A` it induces agrees under
each law `P_x`, almost surely for all `t` together, with the local time at `a` normalized as an
occupation density. The limit as `ε ↓ 0` of `(2 ε)⁻¹` times the time spent up to `t` at a distance
less than `ε` from `a` is `A_t`, with the equality expressed in `[0, ∞]`. -/
theorem hasBoundedGreenPotentials_dirac_and_ae_tendsto_occupation (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    HasBoundedGreenPotentials Q (Measure.dirac a) ∧
      ∀ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ℝ, IsInducedAdditiveFunctional Q (Measure.dirac a) A →
        ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, Tendsto (fun ε : ℝ ↦ lebesgueNNReal {s | s ≤ t ∧ ‖ω.1 s - a‖ < ε} / ENNReal.ofReal (2 * ε)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (A t ω))) := by
  exact Kallenberg.Internal.PotentialTheory.hasBoundedGreenPotentials_dirac_and_ae_tendsto_occupation hQ a

end LocalTime

end Kallenberg
