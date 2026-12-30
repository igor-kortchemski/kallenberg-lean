/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.AnchorMeasure
public import Kallenberg.Internal.PotentialTheory.ChargeIdentity
public import Kallenberg.Internal.PotentialTheory.DiffuseCharge
public import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
public import Kallenberg.Internal.PotentialTheory.IntervalCharge
public import Kallenberg.Internal.PotentialTheory.IntervalHit
public import Kallenberg.Internal.PotentialTheory.SmoothCharge
public import Kallenberg.Internal.PotentialTheory.UnitPotential
public import Kallenberg.Internal.PotentialTheory.WindowCharge
public import Kallenberg.Internal.PotentialTheory.WindowLimit

/-! # Existence and uniqueness of the equilibrium measure

[kallenberg2021], 34.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### The setting: Brownian motion and an open set `D` -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.14: equilibrium measure and last exit -/

/-- [kallenberg2021], Theorem 34.14 (i) (Chung): for a Greenian open set `D` and a compact set
`K ⊆ D`, the measure `μ_K^D = equilibriumMeasure Q D K` is finite, it is carried by the boundary of
`K`, and `L_K^D(x, dy) = g^D(x, y) μ_K^D(dy)` for every `x ∈ D`. The boundary of `K` need not be
regular. For `x ∈ ∂K` and `d ≥ 2` the density is infinite at `y = x`, but `{x}` has mass `0` for
both measures. -/
theorem isEquilibriumMeasure_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) : IsEquilibriumMeasure Q D K (equilibriumMeasure Q D K) := by
  exact Kallenberg.Internal.PotentialTheory.isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK hKD

/-- [kallenberg2021], Theorem 34.14 (i), and check of `equilibriumMeasure`: `μ_K^D` is the only
measure `μ` on `D` with `L_K^D(x, dy) = g^D(x, y) μ(dy)` for every `x ∈ D`. Here `μ` is not assumed
finite, nor carried by `K`. -/
theorem eq_equilibriumMeasure_of_quittingKernel_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0)
    (h : ∀ x ∈ D, quittingKernel Q D K x = μ.withDensity (greenFunction Q D x)) : μ = equilibriumMeasure Q D K := by
  exact Kallenberg.Internal.PotentialTheory.eq_equilibriumMeasure_of_quittingKernel_eq hQ hD hG hK hKD hμ h

/-- [kallenberg2021], the display in the proof of Theorem 34.14: `P_x {τ_K < ζ_D} = G^D μ_K^D(x)`
for `x ∈ D`: the Green potential of the equilibrium measure is the probability of hitting `K` before
leaving `D`. The boundary of `K` need not be regular. -/
theorem greenPotential_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D (equilibriumMeasure Q D K) x = Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} := by
  exact Kallenberg.Internal.PotentialTheory.greenPotential_equilibriumMeasure hQ hD hG hK hKD hx

/-- [kallenberg2021], Theorem 34.14 (ii): in dimension `d ≥ 2` the equilibrium measure is diffuse.
In dimension `1` it need not be, see `equilibriumMeasure_singleton_zero`. -/
theorem nullSingletonClass_equilibriumMeasure (hd : 2 ≤ d) (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) : NullSingletonClass (equilibriumMeasure Q D K) := by
  exact Kallenberg.Internal.PotentialTheory.nullSingletonClass_equilibriumMeasure hd hQ hD hG hK hKD

/-- [kallenberg2021], Theorem 34.14 (iii): if moreover `K` has a regular boundary, then `μ_K^D` is
the only measure `μ` on `K` with `G^D μ = 1` on `K`, among all the measures on `K`. -/
theorem greenPotential_equilibriumMeasure_eq_one_and_unique (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    equilibriumMeasure Q D K Kᶜ = 0 ∧ (∀ x ∈ K, greenPotential Q D (equilibriumMeasure Q D K) x = 1) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), μ Kᶜ = 0 → (∀ x ∈ K, greenPotential Q D μ x = 1) → μ = equilibriumMeasure Q D K := by
  exact Kallenberg.Internal.PotentialTheory.greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hK

/-- Check of `equilibriumMeasure` and of the normalization of `greenFunction`: in dimension `1`, for
`D = (-1, 1)` and `K = {0}`, where `g^D(x, 0) = 1 - |x|`, the equilibrium measure is the unit mass
at `0`, and the capacity is `1`. So the equilibrium measure can have an atom, and `d ≥ 2` is needed
in `nullSingletonClass_equilibriumMeasure`. -/
theorem equilibriumMeasure_singleton_zero {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) :
    equilibriumMeasure Q (Metric.ball 0 1) {0} = Measure.dirac 0 ∧ greenCapacity Q (Metric.ball 0 1) {0} = 1 := by
  exact Kallenberg.Internal.PotentialTheory.equilibriumMeasure_singleton_zero hQ

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
