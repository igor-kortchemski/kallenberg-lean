/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.ExcessiveLowerSemicontinuity
public import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
public import Kallenberg.Internal.PotentialTheory.SuperharmonicLaplacian
public import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity

/-! # Excessive and super-harmonic functions

[kallenberg2021], 34.24 to 34.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 34.24 to 34.28: super-harmonic and excessive functions, time reversal -/

section Excessive

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], before Theorem 34.24, the basic example of an excessive function: the Green
potential of a measure on `D`. The book asks that the potential be finite, because its functions are
finite. This is also a check of `IsExcessiveOn`. -/
theorem isExcessiveOn_greenPotential (hQ : IsBrownianFamily Q) (hD : IsOpen D) (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    IsExcessiveOn Q (greenPotential Q D μ) D := by
  exact Kallenberg.Internal.PotentialTheory.isExcessiveOn_greenPotential hQ hD μ

/-- [kallenberg2021], Theorem 34.24 (Doob): on an open set `D`, a measurable function `f ≥ 0` is
excessive iff it is super-harmonic and lower semi-continuous. The values may be infinite. The
measurability of `f` on `D` is part of both notions. -/
theorem isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : IsExcessiveOn Q f D ↔ IsSuperharmonicOn f D ∧ LowerSemicontinuousOn f D := by
  exact Kallenberg.Internal.PotentialTheory.isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD f

/-- [kallenberg2021], Lemma 34.25: let `f ≥ 0` be measurable on an open set `D`, with `T_t^D f ≤ f`
on `D` for all `t > 0`. Then `f` is excessive iff it is lower semi-continuous on `D`. -/
theorem isExcessiveOn_iff_lowerSemicontinuousOn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable (D.domRestrict f))
    (hle : ∀ t, 0 < t → ∀ x ∈ D, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ≤ f x) :
    IsExcessiveOn Q f D ↔ LowerSemicontinuousOn f D := by
  exact Kallenberg.Internal.PotentialTheory.isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hf hle

open scoped Laplacian in
/-- [kallenberg2021], Lemma 34.26: let `f ≥ 0` be of class `C²` on an open set `D`. Then `f` is
super-harmonic on `D` iff `Δf ≤ 0` on `D`, and it is then excessive. -/
theorem isSuperharmonicOn_iff_laplacian_nonpos_and_isExcessiveOn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hf0 : ∀ x ∈ D, 0 ≤ f x) :
    (IsSuperharmonicOn (fun x ↦ ENNReal.ofReal (f x)) D ↔ ∀ x ∈ D, (Δ f) x ≤ 0) ∧
      ((∀ x ∈ D, (Δ f) x ≤ 0) → IsExcessiveOn Q (fun x ↦ ENNReal.ofReal (f x)) D) := by
  exact Kallenberg.Internal.PotentialTheory.isSuperharmonicOn_iff_laplacian_nonpos_and_isExcessiveOn hQ hD hf hf0

/-- [kallenberg2021], Theorem 34.27 (Doob): let `f` be excessive on an open set `D`, and `X` a
Brownian motion killed at the exit from `D`. Then `t ↦ f(X_t)` is almost surely continuous on
`[0, ζ_D)`, for the law `P_x` of every `x ∈ D`, and for every initial law `μ` on `D`. The continuity
is that of `[0, ∞]`; for a finite `f` it is the usual one. -/
theorem ae_continuousOn_comp_of_isExcessiveOn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : IsExcessiveOn Q f D) :
    (∀ x ∈ D, ∀ᵐ ω ∂Q x, ContinuousOn (fun t ↦ f (ω.1 t)) {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}) ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], μ Dᶜ = 0 →
        ∀ᵐ ω ∂μ.bind Q, ContinuousOn (fun t ↦ f (ω.1 t)) {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
  exact Kallenberg.Internal.PotentialTheory.ae_continuousOn_comp_of_isExcessiveOn hQ hD hf

end Excessive

end Kallenberg

