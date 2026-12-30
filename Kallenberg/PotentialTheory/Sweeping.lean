/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.DensitySplit
public import Kallenberg.Internal.PotentialTheory.GreenSplit
public import Kallenberg.Internal.PotentialTheory.HitDensity
public import Kallenberg.Internal.PotentialTheory.PotentialIdentity
public import Kallenberg.Internal.PotentialTheory.PotentialMass
public import Kallenberg.Internal.PotentialTheory.PotentialTests
public import Kallenberg.Internal.PotentialTheory.ResidualDensity
public import Kallenberg.Internal.PotentialTheory.ShortOccupation
public import Kallenberg.Internal.PotentialTheory.Sweep
public import Kallenberg.Internal.PotentialTheory.TraceHit

/-! # Green potentials and sweeping of measures

[kallenberg2021], 34.11 to 34.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### The setting: Brownian motion and an open set `D` -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.11: a measure is determined by its Green potential -/

/-- In [kallenberg2021], Theorem 34.11, let `μ` and `ν` be measures carried by an open set `D` whose
Green potentials agree and are finite Lebesgue-almost everywhere on `D`. Then `μ = ν`. In dimension
`d ≥ 2` a potential may be infinite at an atom of the measure. It is not needed that the measures be
finite or that `D` be Greenian. -/
theorem eq_of_greenPotential_ae_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0)
    (hν : ν Dᶜ = 0) (heq : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x = greenPotential Q D ν x)
    (hfin : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤) : μ = ν := by
  exact Kallenberg.Internal.PotentialTheory.eq_of_greenPotential_ae_eq hQ hD hμ hν heq hfin

/-! ### 34.12, 34.13: sweeping -/

/-- In [kallenberg2021], Lemma 34.13, let `D` be open and `B` closed in `D` with regular boundary.
For `x ∈ D` and every `y`, `g^D(x, y) = g^{D \ B}(x, y) + ∫_B H_B^D(x, dz) g^D(z, y)` in `[0, ∞]`.
If `x` or `y` is in `B`, then `g^{D \ B}(x, y) = 0` by definition. It is not needed that `D` be
Greenian or that `y ∈ D`. -/
theorem greenFunction_eq_add_lintegral_hittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsRegularClosedIn Q D B) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    greenFunction Q D x y =
      greenFunction Q (D \ B) x y + ∫⁻ z in B, greenFunction Q D z y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
  exact Kallenberg.Internal.PotentialTheory.greenFunction_eq_add_lintegral_hittingKernel hQ hD hB hx y

/-- In [kallenberg2021], Theorem 34.12, let `B` be closed in the open set `D`, with regular
boundary, and let `μ` be carried by `D` with Green potential finite at every point of `B`. Then
`μ H_B^D` is the unique measure carried by `B` with the same Green potential as `μ` on `B`. It is
not needed that `D` be Greenian or that `μ` be finite. -/
theorem greenPotential_bind_hittingKernel_and_unique (hQ : IsBrownianFamily Q) (hD : IsOpen D) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsRegularClosedIn Q D B) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0) (hfin : ∀ x ∈ B, greenPotential Q D μ x < ⊤) :
    (μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) Bᶜ = 0 ∧
      (∀ x ∈ B, greenPotential Q D μ x =
        greenPotential Q D (μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) x) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), ν Bᶜ = 0 → (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D ν x) →
        ν = μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) := by
  exact Kallenberg.Internal.PotentialTheory.greenPotential_bind_hittingKernel_and_unique hQ hD hB hμ hfin

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
