/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.Semicontinuity.Defs
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Definitions for Brownian potential theory

[kallenberg2021], Chapter 34.

Here ℝᵈ is `EuclideanSpace ℝ (Fin d)`, and domains are open sets. The exit time tests times `t > 0`;
Green functions and potentials take values in `[0, ∞]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: uniform law on a sphere, cones, exit time -/

namespace MeasureTheory

/-- [kallenberg2021], before Lemma 34.3: the uniform probability measure on the sphere with center
`x` and radius `r`: the normalized surface measure of the unit sphere, moved by `y ↦ x + r y`. Meant
for `r > 0` and a space of dimension at least `1`; in dimension `1` it gives mass `1/2` to `x - r`
and to `x + r`. In dimension `0` it is `0`. -/
noncomputable def sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) (r : ℝ) : Measure E :=
  (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere).map fun y : Metric.sphere (0 : E) 1 ↦ x + r • (y : E)

/-- [kallenberg2021], before Lemma 34.3: `u` has the mean-value property on `D`: it is measurable
and locally bounded on `D`, and for every closed ball `B ⊆ D`, its average over the sphere `∂B` is
its value at the center. Meant for an open set `D`. -/
structure HasMeanValueProperty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E → ℝ) (D : Set E) : Prop where
  measurable : Measurable (D.domRestrict u)
  exists_bound : ∀ x ∈ D, ∃ C, ∀ᶠ y in 𝓝 x, |u y| ≤ C
  integral_eq : ∀ x r, 0 < r → Metric.closedBall x r ⊆ D → ∫ y, u y ∂sphereUniform x r = u x

/-- [kallenberg2021], before Theorem 34.24: `f ≥ 0` is super-harmonic on `D`: it is measurable on
`D`, and for every closed ball `B ⊆ D`, its average over the sphere `∂B` is at most its value at the
center. The values are in `[0, ∞]`. Meant for an open set `D`. -/
structure IsSuperharmonicOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E → ℝ≥0∞) (D : Set E) : Prop where
  measurable : Measurable (D.domRestrict f)
  lintegral_le : ∀ x r, 0 < r → Metric.closedBall x r ⊆ D → ∫⁻ y, f y ∂sphereUniform x r ≤ f x

/-- [kallenberg2021], before Lemma 34.4: the spherical cone `{x ; ⟨x - v, a⟩ ≥ c |x - v|}` with
vertex `v` and axis `a`. Meant for `0 < c ≤ |a|`. It has interior points if `c < |a|`; for `c = |a|`
it is the half-line from `v` in the direction `a`. -/
def sphericalCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v a : E) (c : ℝ) : Set E :=
  {x | c * ‖x - v‖ ≤ inner ℝ (x - v) a}

/-- [kallenberg2021], before Lemma 34.4: the exit time `ζ_D = inf {t > 0 ; ω_t ∉ D}` of a continuous
path `ω`, equal to `⊤` if `ω` stays in `D`. The time `0` is not tested, unlike in `firstExitTime`:
for a path started in an open set `D` the two agree, and for a path started on the boundary
`ζ_D = 0` means that the path leaves `D` immediately. -/
noncomputable def domainExitTime {E : Type*} [TopologicalSpace E] (D : Set E) (ω : ContinuousPath E) : WithTop ℝ≥0 :=
  hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) Dᶜ ω

/-! ### Definitions: alternating set functions -/

/-- [kallenberg2021], before Corollary 34.16: the iterated differences `Δ_{U₁, …, U_n} h (U)` of a
set function `h`, where `Δ_{U₁} h (U) = h(U ∪ U₁) - h(U)`. They do not depend on the order of
`U₁, …, U_n`; for the empty list the value is `h(U)`. -/
def unionDifference {S : Type*} (h : Set S → ℝ) : List (Set S) → Set S → ℝ
  | [], U => h U
  | V :: l, U => unionDifference h l (U ∪ V) - unionDifference h l U

/-- [kallenberg2021], before Corollary 34.16: `h` is alternating, or completely monotone, on the
class `𝒰`: `(-1)^{n+1} Δ_{U₁, …, U_n} h (U) ≥ 0` for all `n ≥ 1` and all `U, U₁, …, U_n` in `𝒰`.
Meant for a class closed under unions; the values of `h` outside `𝒰` then play no role. -/
def IsAlternatingOn {S : Type*} (h : Set S → ℝ) (𝒰 : Set (Set S)) : Prop :=
  ∀ l : List (Set S), l ≠ [] → (∀ V ∈ l, V ∈ 𝒰) → ∀ U ∈ 𝒰, 0 ≤ (-1) ^ (l.length + 1) * unionDifference h l U

end MeasureTheory

/-! ### Definitions: the Cauchy problem -/

section Cauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- [kallenberg2021], before Theorem 34.1: the class `C^{1,2}` on `I × E`, for a set `I` of times:
`u` is differentiable in the time, twice continuously differentiable in the space, and `∂u/∂t`, `Du`
and `D²u` are continuous in `(t, x)` together. Derivatives in time are taken within `I`; the values
of `u` outside `I` do not matter. The book has `I = ℝ₊`, which is `Set.Ici 0` here. -/
structure ContDiffOneTwoOn (u : ℝ → E → ℝ) (I : Set ℝ) : Prop where
  differentiableOn : ∀ x, DifferentiableOn ℝ (fun t ↦ u t x) I
  contDiff : ∀ t ∈ I, ContDiff ℝ 2 (u t)
  continuousOn_derivWithin : ContinuousOn (fun p : ℝ × E ↦ derivWithin (fun t ↦ u t p.2) I p.1) (I ×ˢ Set.univ)
  continuousOn_fderiv : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) (I ×ˢ Set.univ)
  continuousOn_iteratedFDeriv : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (u p.1) p.2) (I ×ˢ Set.univ)

/-- [kallenberg2021], formulas (1) and (2) of Chapter 34: `u`, of class `C^{1,2}` on `I × E`, solves
the Cauchy problem `∂u/∂t = A u - v u`, `u(0, x) = f(x)`, for an operator `A` acting on the space
variable. For `v = 0` it is problem (1). Meant for an interval `I` with left end `0 ∈ I`; at the
time `0` the derivative is one-sided. -/
structure IsCauchySolutionOn (A : (E → ℝ) → E → ℝ) (v f : E → ℝ) (u : ℝ → E → ℝ) (I : Set ℝ) : Prop where
  contDiffOneTwoOn : ContDiffOneTwoOn u I
  hasDerivWithinAt : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ u s x) (A (u t) x - v x * u t x) I t
  initial : ∀ x, u 0 x = f x

end Cauchy

/-! ### Definitions: the Dirichlet problem -/

/-- [kallenberg2021], before Theorem 34.5: `u` solves the Dirichlet problem `(D, f)`: it is harmonic
on `D`, continuous on the closure of `D`, and equal to `f` on the boundary. The values of `f` off
the boundary do not matter. -/
structure IsDirichletSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (D : Set E) (f u : E → ℝ) :
    Prop where
  harmonicOnNhd : InnerProductSpace.HarmonicOnNhd u D
  continuousOn : ContinuousOn u (closure D)
  eq_of_mem_frontier : ∀ x ∈ frontier D, u x = f x

/-! ### Definitions: killed transitions, hitting kernels -/

namespace ProbabilityTheory

section Families

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 34.24: the transition operator
`T_t f(x) = E_x (f(X_t) ; t < ζ)` of the family `P` with lifetime `ζ`, on functions with values in
`[0, ∞]`. The real version `killedTransition` is meant for bounded functions: for an unbounded `f`
it can take the default value `0`. -/
noncomputable def killedTransitionENNReal (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (ζ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < ζ ω}, f (X t ω) ∂P x

/-- [kallenberg2021], Theorem 34.1: the operator `E_x (e^{-V_t} f(X_t) ; t < ζ)` with
`V_t = ∫_0^t v(X_s) ds`, for the family `P` with lifetime `ζ` and the potential `v ≥ 0`. For `v = 0`
it is `killedTransition`. Meant for bounded, measurable `f` and `v`. -/
noncomputable def feynmanKacTransition (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (ζ : Ω → WithTop ℝ≥0) (v : E → ℝ) (t : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  ∫ ω in {ω | (t : WithTop ℝ≥0) < ζ ω}, Real.exp (-∫ s in Set.Iic t, v (X s ω) ∂lebesgueNNReal) * f (X t ω) ∂P x

open Classical in
/-- [kallenberg2021], before Lemma 34.3 and before Theorem 34.12: the hitting kernel
`H_B(x, dy) = P_x {τ_B < ζ, X_{τ_B} ∈ dy}`, where `τ_B = inf {t > 0 ; X_t ∈ B}`. For the lifetime
`ζ = ⊤` the condition is `τ_B < ∞`; for the exit time of `D` it is the kernel `H_B^D`. Meant for a
closed set `B` and a process with continuous paths, for which `{τ_B < ζ}` and `X_{τ_B}` are
measurable; otherwise it is `0`, see `hittingKernel_apply_of_measurable`. The measure `μ H_B` is
`μ.bind (hittingKernel P X ζ B)`. -/
noncomputable def hittingKernel (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (ζ : Ω → WithTop ℝ≥0) (B : Set E) : Kernel E E :=
  if h : MeasurableSet {ω | hittingPos X B ω < ζ ω} then (P.restrict h).map fun ω ↦ X ((hittingPos X B ω).untopD 0) ω else 0

end Families

section Paths

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- [kallenberg2021], formula (4) of Chapter 34: the function `u(x) = E_x (f(X_{ζ_D}) ; ζ_D < ∞)`,
for laws `Q` on the space of continuous paths. Meant for a function `f` which is bounded and
continuous on the boundary of `D`. -/
noncomputable def exitExpectation (Q : Kernel E (ContinuousPath E)) (D : Set E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ ω in {ω | domainExitTime D ω < ⊤}, f (ω.1 ((domainExitTime D ω).untopD 0)) ∂Q x

/-- [kallenberg2021], before Lemma 34.4: the boundary point `a` of `D` is regular for the complement
of `D`: under `P_a` the path leaves `D` immediately, `P_a {ζ_D = 0} = 1`. This has nothing to do
with the regular states of a process, nor with regular diffusions. -/
def IsRegularBoundaryPoint (Q : Kernel E (ContinuousPath E)) (D : Set E) (a : E) : Prop :=
  a ∈ frontier D ∧ ∀ᵐ ω ∂Q a, domainExitTime D ω = 0

/-- [kallenberg2021], before Lemma 34.4: the boundary of `D` is regular: all its points are. The
book then says that the domain `D` is regular. For a closed set `K`, "`K` has a regular boundary" is
`HasRegularBoundary Q Kᶜ`. -/
def HasRegularBoundary (Q : Kernel E (ContinuousPath E)) (D : Set E) : Prop := ∀ a ∈ frontier D, IsRegularBoundaryPoint Q D a

/-- [kallenberg2021], before Theorem 34.24: `f ≥ 0` is excessive on `D`, for the laws `Q` killed at
the exit from `D`: it is measurable on `D`, and on `D`, `T_t^D f ≤ f` for all `t` and `T_t^D f → f`
as `t → 0`. The values are in `[0, ∞]`; the book means finite functions. Meant for an open set `D`.
-/
structure IsExcessiveOn (Q : Kernel E (ContinuousPath E)) (f : E → ℝ≥0∞) (D : Set E) : Prop where
  measurable : Measurable (D.domRestrict f)
  le : ∀ t, ∀ x ∈ D, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ≤ f x
  tendsto : ∀ x ∈ D, Tendsto (fun t ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x) (𝓝[>] 0) (𝓝 (f x))

end Paths

/-! ### Definitions: killed density, Green function, Green potential -/

section Green

variable {d : ℕ}

/-- [kallenberg2021], formula (7) of Chapter 34: the transition density of Brownian motion killed at
the exit from `D`, `p_t^D(x, y) = p_t(x, y) - E_x (p_{t - ζ}(X_ζ, y) ; t > ζ)` with `ζ = ζ_D`, for
`x` and `y` in `D`; outside `D × D` it is `0`. Meant for an open set `D` and `t > 0`. -/
noncomputable def killedDensity (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (D ×ˢ D).indicator (fun p ↦ (brownianDensity d t (p.1 - p.2)).toReal -
    ∫ ω in {ω | domainExitTime D ω < t}, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
      (ω.1 ((domainExitTime D ω).untopD 0) - p.2)).toReal ∂Q p.1) (x, y)

/-- [kallenberg2021], before Theorem 34.8: the Green function `g^D(x, y) = ∫_0^∞ p_t^D(x, y) dt`, in
`[0, ∞]`. It is `0` if `x` or `y` is not in `D`. The book defines it for Greenian domains only; on
other open sets it can be infinite everywhere. -/
noncomputable def greenFunction (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal

/-- [kallenberg2021], before Theorem 34.8: the Green potential `G^D μ(x) = ∫ g^D(x, y) μ(dy)` of a
measure `μ`, in `[0, ∞]`. Only the restriction of `μ` to `D` matters. The potential `G^D f` of a
function `f ≥ 0` is that of the measure `volume.withDensity f`. -/
noncomputable def greenPotential (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y, greenFunction Q D x y ∂μ

/-- [kallenberg2021], before Theorem 34.8: `D` is Greenian: `d ≥ 3`, or Brownian motion started in
`D` leaves `D` almost surely. The book says it of domains. For an open set which is not connected,
the condition is asked at every point of `D`. -/
def IsGreenian (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))) (D : Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  3 ≤ d ∨ ∀ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤

end Green

end ProbabilityTheory
