/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ClockIncrements
public import Kallenberg.Internal.PotentialTheory.CommonClock
public import Kallenberg.Internal.PotentialTheory.ExteriorDensity
public import Kallenberg.Internal.PotentialTheory.InitialSlices
public import Kallenberg.Internal.PotentialTheory.KilledRestart
public import Kallenberg.Internal.PotentialTheory.LawDrift
public import Kallenberg.Internal.PotentialTheory.LiveDifference
public import Kallenberg.Internal.PotentialTheory.RestartDrift
public import Kallenberg.Internal.PotentialTheory.SameKilledClock
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Kallenberg.Internal.PotentialTheory.ShiftTests

/-! # The additive functional of an excessive function

[kallenberg2021], 34.29, 34.30. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace Kallenberg

/-! ### Checks of the definitions: the killed motion -/

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.29, 34.30: excessive functions and additive functionals -/

/-- [kallenberg2021], Theorem 34.29 (Meyer), existence: let `f` be excessive and finite on an open
set `D`. Then there is a continuous additive functional `A` of Brownian motion killed at the exit
from `D`, the same for all starting points, such that `M = f(X) + A` is a continuous local
martingale on `[0, ζ_D)` under `P_x`, for every `x ∈ D`. Moreover, as the proof says, `A` is a
compensator of `-f(X)` on `[0, ζ_D)` for every initial law on `D`. The function `f` must be finite:
if `f(x) = ∞` at one point, the functional can be infinite at once under `P_x`. -/
theorem exists_isKilledAdditiveFunctional_isContinuousLocalMartingaleBefore (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞) :
    ∃ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, IsKilledAdditiveFunctional Q D A ∧
      (∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
        fun t ω ↦ valueInDomain D f t ω + A t ω) ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], μ Dᶜ = 0 →
        IsCompensatorBefore (Filtration.pathRightCont Continuous) (μ.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A := by
  exact Kallenberg.Internal.PotentialTheory.exists_isKilledAdditiveFunctional_isContinuousLocalMartingaleBefore hQ hD hf hfin

/-- [kallenberg2021], Theorem 34.29 (Meyer), uniqueness: the processes `A` and `M` are almost surely
unique, under `P_x` for every `x ∈ D`: `A` at all times, since it is constant from `ζ_D` on, and `M`
on `[0, ζ_D)`. The function `f` need not be excessive, nor `D` open. -/
theorem indistinguishable_of_isContinuousLocalMartingaleBefore (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {A B M N : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q D A) (hB : IsKilledAdditiveFunctional Q D B)
    (hM : ∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) M)
    (hN : ∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) N)
    (hMA : ∀ x ∈ D, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω = valueInDomain D f t ω + A t ω)
    (hNB : ∀ x ∈ D, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → N t ω = valueInDomain D f t ω + B t ω) :
    ∀ x ∈ D, Indistinguishable (Q x) A B ∧
      ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω = N t ω := by
  exact Kallenberg.Internal.PotentialTheory.indistinguishable_of_isContinuousLocalMartingaleBefore hQ hA hB hM hN hMA hNB

/-- [kallenberg2021], Lemma 34.30: let `f` be excessive and finite on an open set `D`, `m` a
probability measure equivalent to Lebesgue measure on `D`, and `A` a compensator of `-f(X)` on
`[0, ζ_D)` under `P_m`. Then for every initial law `μ` and every `h > 0`, the process `A ∘ θ_h` is a
compensator of `-f(X ∘ θ_h)` on `[0, ζ_D ∘ θ_h)` under `P_μ`, for the filtration `t ↦ 𝓕_{t + h}`.
Here `ζ_D ∘ θ_h` is the exit time of the shifted path, not killed: on `{ζ_D ≤ h}` it need not be
`0`. The law `μ` need not live on `D`. For the killed motion, see
`isContinuousLocalMartingaleBefore_shift`. -/
theorem isCompensatorBefore_shift (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m] (hm : m ≪ volume.restrict D)
    (hm' : volume.restrict D ≪ m) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsCompensatorBefore (Filtration.pathRightCont Continuous) (m.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h) :
    IsCompensatorBefore ((Filtration.pathRightCont Continuous).reindex (fun t ↦ t + h) (monotone_id.add_const h)) (μ.bind Q)
      (fun ω ↦ domainExitTime D (ContinuousPath.shift h ω)) (fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
        fun t ω ↦ A t (ContinuousPath.shift h ω) := by
  exact Kallenberg.Internal.PotentialTheory.isCompensatorBefore_shift hQ hD hf hfin hm hm' hA μ hh

/-- [kallenberg2021], after Lemma 34.30: under the same hypotheses, `M_t = f(X_t) + A_{t - h} ∘ θ_h`
is a continuous local martingale on `[h, ζ_D)` under `P_μ`. The time is counted from `h`: the
process is `t ↦ M_{t + h}`, the filtration `t ↦ 𝓕_{t + h}`, and the lifetime `ζ_D - h`, which is `0`
where `ζ_D ≤ h`. This is the statement for the killed motion. -/
theorem isContinuousLocalMartingaleBefore_shift (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m]
    (hm : m ≪ volume.restrict D) (hm' : volume.restrict D ≪ m) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsCompensatorBefore (Filtration.pathRightCont Continuous) (m.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h) :
    IsContinuousLocalMartingaleBefore ((Filtration.pathRightCont Continuous).reindex (fun t ↦ t + h) (monotone_id.add_const h)) (μ.bind Q)
      (fun ω ↦ domainExitTime D ω - (h : WithTop ℝ≥0)) fun t ω ↦ valueInDomain D f (t + h) ω + A t (ContinuousPath.shift h ω) := by
  exact Kallenberg.Internal.PotentialTheory.isContinuousLocalMartingaleBefore_shift hQ hD hf hfin hm hm' hA μ hh

end Killed

end Kallenberg
