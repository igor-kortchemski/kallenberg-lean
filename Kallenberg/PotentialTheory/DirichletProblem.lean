/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.ConeBoundaryRegularity
public import Kallenberg.Internal.PotentialTheory.HalfLineBoundaryRegularity
public import Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits
public import Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation
public import Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness
public import Kallenberg.Internal.PotentialTheory.DirichletAtInfinity
public import Kallenberg.Internal.PotentialTheory.HalfSpaceDirichlet
public import Kallenberg.Internal.PotentialTheory.GreenianDomains

/-! # Regular boundary points and the Dirichlet problem

[kallenberg2021], 34.4 to 34.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: killed Brownian motion -/

section Brownian

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], before Theorem 34.8: a connected open set `D` is Greenian as soon as Brownian
motion leaves it almost surely from one of its points. -/
theorem isGreenian_of_exists_ae_domainExitTime_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hconn : IsPreconnected D)
    (h : ∃ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤) : IsGreenian Q D := by
  exact Kallenberg.Internal.PotentialTheory.isGreenian_of_exists_ae_domainExitTime_lt_top hQ hD hconn h

/-! ### 34.3 to 34.6: harmonic functions, regular boundary points, the Dirichlet problem -/

/-- [kallenberg2021], Lemma 34.4 (Zaremba): let `x` be a boundary point of `D`. If the complement of
`D` contains, near `x`, a spherical cone with vertex `x` and with interior points, then `x` is
regular. For `c = |a|` the cone is a half-line, and for `d ≥ 3` the point `x` need not be regular,
see `exists_not_isRegularBoundaryPoint_of_ray`. -/
theorem isRegularBoundaryPoint_of_sphericalCone (hQ : IsBrownianFamily Q) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D)
    {a : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) (hca : c < ‖a‖) (hcone : ∀ᶠ y in 𝓝 x, y ∈ sphericalCone x a c → y ∉ D) :
    IsRegularBoundaryPoint Q D x := by
  exact Kallenberg.Internal.PotentialTheory.isRegularBoundaryPoint_of_sphericalCone hQ hx hc hca hcone

/-- [kallenberg2021], Lemma 34.4 (Zaremba), the remaining case that is true: in dimension `d ≤ 2`
the cone may be a half-line. In dimension `1` this is contained in
`isRegularBoundaryPoint_of_sphericalCone`; in dimension `2` it says that planar Brownian motion hits
a half-line immediately from its end point. -/
theorem isRegularBoundaryPoint_of_ray_of_le_two (hd : d ≤ 2) (hQ : IsBrownianFamily Q) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hcone : ∀ᶠ y in 𝓝 x, y ∈ sphericalCone x a ‖a‖ → y ∉ D) :
    IsRegularBoundaryPoint Q D x := by
  exact Kallenberg.Internal.PotentialTheory.isRegularBoundaryPoint_of_ray_of_le_two hd hQ hx ha hcone

/-- [kallenberg2021], Lemma 34.4, does not hold for `c = |a|` in dimension `3`: the complement `D`
of a half-line is a domain, and the end point of the half-line is not regular. The projection of the
path on the plane orthogonal to the half-line is a planar Brownian motion, which never returns to
its starting point. -/
theorem exists_not_isRegularBoundaryPoint_of_ray {Q : Kernel (EuclideanSpace ℝ (Fin 3)) (ContinuousPath (EuclideanSpace ℝ (Fin 3)))}
    (hQ : IsBrownianFamily Q) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3)), IsOpen D ∧ IsConnected D ∧ a ≠ 0 ∧ 0 ∈ frontier D ∧
      (∀ y ∈ sphericalCone 0 a ‖a‖, y ∉ D) ∧ ¬ IsRegularBoundaryPoint Q D 0 := by
  exact Kallenberg.Internal.PotentialTheory.exists_not_isRegularBoundaryPoint_of_ray hQ

/-- [kallenberg2021], Theorem 34.5 (i) (Kakutani, Doob): let `D` be an open set with regular
boundary, and `f` bounded and continuous on the boundary. Then `u(x) = E_x (f(X_{ζ_D}) ; ζ_D < ∞)`
solves the Dirichlet problem `(D, f)`, and `u = H_{Dᶜ} f` on the closure of `D`. -/
theorem isDirichletSolution_exitExpectation (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hreg : HasRegularBoundary Q D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D)) (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C) :
    IsDirichletSolution D f (exitExpectation Q D f) ∧
      ∀ x ∈ closure D, exitExpectation Q D f x = ∫ y, f y ∂hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) Dᶜ x := by
  exact Kallenberg.Internal.PotentialTheory.isDirichletSolution_exitExpectation hQ hD hreg hf hfb

/-- [kallenberg2021], Theorem 34.5 (ii): if moreover Brownian motion leaves `D` almost surely, from
every point of `D`, then this solution is bounded, and it is the only bounded solution of the
Dirichlet problem `(D, f)`. -/
theorem eq_exitExpectation_of_isDirichletSolution_of_bounded (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hreg : HasRegularBoundary Q D)
    (hζ : ∀ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C) :
    (∃ C, ∀ x ∈ closure D, |exitExpectation Q D f x| ≤ C) ∧
      ∀ u, IsDirichletSolution D f u → (∃ C, ∀ x ∈ closure D, |u x| ≤ C) → ∀ x ∈ closure D, u x = exitExpectation Q D f x := by
  exact Kallenberg.Internal.PotentialTheory.eq_exitExpectation_of_isDirichletSolution_of_bounded hQ hD hreg hζ hf hfb

/-- [kallenberg2021], Theorem 34.5 (iii): in dimension `d ≥ 3`, let `D` be an open set with regular
boundary, and `f` continuous on the boundary, with limit `0` at infinity there. Then
`u(x) = E_x (f(X_{ζ_D}) ; ζ_D < ∞)` is continuous on the closure of `D` with limit `0` at infinity,
and it is the only such solution of the Dirichlet problem `(D, f)`. If the boundary is bounded, the
condition at infinity on `f` is empty. -/
theorem tendsto_exitExpectation_cocompact_and_eq_of_isDirichletSolution (hd : 3 ≤ d) (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hreg : HasRegularBoundary Q D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    (hf0 : Tendsto f (cocompact _ ⊓ 𝓟 (frontier D)) (𝓝 0)) :
    IsDirichletSolution D f (exitExpectation Q D f) ∧ Tendsto (exitExpectation Q D f) (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) ∧
      ∀ u, IsDirichletSolution D f u → Tendsto u (cocompact _ ⊓ 𝓟 (closure D)) (𝓝 0) → ∀ x ∈ closure D, u x = exitExpectation Q D f x := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_exitExpectation_cocompact_and_eq_of_isDirichletSolution hd hQ hD hreg hf hf0

/-- Check of `IsDirichletSolution`, and of the word "bounded" in Theorem 34.5 (ii): the half-space
`D = {x₀ > 0}` has a regular boundary and Brownian motion leaves it almost surely, but `0` and `x₀`
are both solutions of the Dirichlet problem `(D, 0)`. -/
theorem isDirichletSolution_zero_and_coordinate_half_space [NeZero d] (hQ : IsBrownianFamily Q) :
    HasRegularBoundary Q {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, domainExitTime {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} ω < ⊤) ∧
      IsDirichletSolution {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsDirichletSolution {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} (fun _ ↦ 0) (fun x ↦ x 0) := by
  exact Kallenberg.Internal.PotentialTheory.isDirichletSolution_zero_and_coordinate_half_space hQ

/-- [kallenberg2021], Lemma 34.6 (Doob): a boundary point `a` of an open set `D` is regular iff, for
every `f` which is bounded and continuous on the boundary, `E_x (f(X_{ζ_D}) ; ζ_D < ∞) → f(a)` as
`x → a` in `D`. -/
theorem isRegularBoundaryPoint_iff_tendsto_exitExpectation (hQ : IsBrownianFamily Q) (hD : IsOpen D) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ frontier D) :
    IsRegularBoundaryPoint Q D a ↔ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn f (frontier D) → (∃ C, ∀ x ∈ frontier D, |f x| ≤ C) →
      Tendsto (exitExpectation Q D f) (𝓝[D] a) (𝓝 (f a)) := by
  exact Kallenberg.Internal.PotentialTheory.isRegularBoundaryPoint_iff_tendsto_exitExpectation hQ hD ha

end Brownian

end Kallenberg

