/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UniformSphereLaw
public import Kallenberg.Internal.PotentialTheory.UniformSphereExit
public import Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
public import Kallenberg.Internal.PotentialTheory.MeasurableSphereMeans
public import Kallenberg.Internal.PotentialTheory.SmallBallApproximation

/-! # Spherical means and harmonic functions

[kallenberg2021], 34.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: spheres and cones -/

section Geometry

/-- Check of `sphereUniform`: in dimension `d ≥ 1` and for `r > 0`, it is a probability measure
carried by the sphere, invariant under the linear isometries that fix the center. -/
theorem isProbabilityMeasure_sphereUniform_and_map_eq {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (sphereUniform x r) ∧ sphereUniform x r (Metric.sphere x r)ᶜ = 0 ∧
      ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (sphereUniform x r).map (fun y ↦ x + e (y - x)) = sphereUniform x r := by
  exact Kallenberg.Internal.PotentialTheory.isProbabilityMeasure_sphereUniform_and_map_eq x hr

/-- Check of `sphericalCone`: for `0 < c < |a|` the cone is closed and its interior is not empty;
for `c = |a| > 0` it is a half-line. -/
theorem interior_sphericalCone_nonempty_and_sphericalCone_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E)
    {a : E} (ha : a ≠ 0) :
    (∀ c, 0 < c → c < ‖a‖ → IsClosed (sphericalCone v a c) ∧ (interior (sphericalCone v a c)).Nonempty) ∧
      sphericalCone v a ‖a‖ = {x | ∃ s : ℝ, 0 ≤ s ∧ x = v + s • a} := by
  exact Kallenberg.Internal.PotentialTheory.interior_sphericalCone_nonempty_and_sphericalCone_norm_eq v ha

end Geometry

/-! ### Checks of the definitions: killed Brownian motion -/

section Brownian

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `hittingKernel` and of `sphereUniform`: Brownian motion started at the center of a
sphere hits it at a uniform point. -/
theorem hittingKernel_sphere_eq_sphereUniform (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    hittingKernel Q (fun t ω ↦ ω.1 t) (fun _ ↦ ⊤) (Metric.sphere x r) x = sphereUniform x r := by
  exact Kallenberg.Internal.PotentialTheory.hittingKernel_sphere_eq_sphereUniform hQ x hr

/-! ### 34.3 to 34.6: harmonic functions, regular boundary points, the Dirichlet problem -/

/-- [kallenberg2021], Lemma 34.3 (Gauss, Koebe): on an open set `D` of `ℝ^d`, `d ≥ 1`, a function
`u` is harmonic iff it has the mean-value property, and it is then infinitely differentiable on `D`.
-/
theorem harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn [NeZero d] (hD : IsOpen D) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (InnerProductSpace.HarmonicOnNhd u D ↔ HasMeanValueProperty u D) ∧
      (InnerProductSpace.HarmonicOnNhd u D → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u D) := by
  exact Kallenberg.Internal.PotentialTheory.harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hD u

end Brownian

/-! ### 34.24 to 34.28: super-harmonic and excessive functions, time reversal -/

section Excessive

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], before Theorem 34.24: for a lower semi-continuous function, the super-harmonic
property need only be tested on the balls of radius less than some `ε > 0`. -/
theorem isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : LowerSemicontinuousOn f D) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D → ∫⁻ y, f y ∂sphereUniform x r ≤ f x) : IsSuperharmonicOn f D := by
  exact Kallenberg.Internal.PotentialTheory.isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt hD hf hε h

/-- [kallenberg2021], before Theorem 34.24: the reduction to small balls does not hold for functions
which are only measurable. In the plane, let `f = 2` on the unit circle and `f = 1` elsewhere, which
is finite and bounded. A circle of radius `r < 1` meets the unit circle in at most two points, so
its average is `1`, but the average over the unit circle is `2 > f(0)`. -/
theorem exists_not_isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ 2) ∧ (∀ x r, 0 < r → r < 1 → ∫⁻ y, f y ∂sphereUniform x r ≤ f x) ∧
      ¬ IsSuperharmonicOn f Set.univ := by
  exact Kallenberg.Internal.PotentialTheory.exists_not_isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt

end Excessive

end Kallenberg

