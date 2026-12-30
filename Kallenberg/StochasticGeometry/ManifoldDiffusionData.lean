/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticGeometry.CharacteristicChecks
public import Kallenberg.StochasticGeometry.LocalCharacteristics
public import Kallenberg.StochasticGeometry.ProjectionChecks
public import Kallenberg.StochasticGeometry.RiemannianConnections
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Definitions: traces, rates, diffusions in a manifold and Lévy processes in a Lie group

[kallenberg2021], 35.18 to 35.25. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: trace, Laplacian, harmonic maps -/

namespace Manifold

section Metrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], formula (11) of Chapter 35: the trace `tr b = ρ^{ij} b_{ij}` of a bilinear
form `b` on the tangent space at `x`, for the metric `ρ`. It is the trace of the linear map `ρ⁻¹ b`
of the tangent space, which is meant to have finite dimension. -/
noncomputable def metricTrace (ρ : SmoothRiemannianMetric I S) (x : S) (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) ((ρ.inner x).inverse.comp b).toLinearMap

/-- [kallenberg2021], formula (12) of Chapter 35: the Laplacian `Δf = tr ∇f`, for a metric `ρ` and a
connection `D`. It is the Laplace–Beltrami operator if `D` is the Riemannian connection of `ρ`, as
always in the book. -/
noncomputable def metricLaplacian (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) (x : S) : ℝ :=
  metricTrace ρ x (D.hessian f x)

/-- [kallenberg2021], formula (13) of Chapter 35: the smooth map `φ` from `(S, ρ)` to `(S', D')` is
harmonic: `Δ(f ∘ φ) = tr (φ^{*2} ∇' f)` for every smooth function `f` on `S'`. The connection `D` of
`S` is meant to be the Riemannian connection of `ρ`. -/
def IsHarmonicMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S)
    (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) : Prop :=
  ∀ (f : C^∞⟮I', S'; ℝ⟯) (x : S),
    metricLaplacian ρ D (f.comp φ) x = metricTrace ρ x (pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x)

end Metrics

/-! ### Definitions: vector fields and tensor fields, rate operators -/

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- [kallenberg2021], Corollary 35.18: the field `c` of contravariant tensors of order two on `S` is
smooth: the function `⟨c, b⟩` is smooth for every smooth bilinear form `b`. As in
`MeasureTheory.IsLocalDiffusionRate`, a tensor at `x` is a linear form on the bilinear forms on the
tangent space. In local coordinates it means that the components `c^{ij}` are smooth. The field need
not be symmetric or nonnegative. The smooth vector fields are Mathlib's
`Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯`. -/
def IsSmoothTensorField [IsManifold I ∞ S] (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ b : SmoothBilinearForm I S, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ c x (b x)

/-- [kallenberg2021], before Corollary 35.18: the vector field `a` on `S` is measurable: the
function `df(a)` is measurable for every smooth function `f`. The tangent bundle has no σ-field in
Mathlib. In local coordinates it means that the components of `a` are measurable. -/
def IsMeasurableVectorField [MeasurableSpace S] (a : ∀ x : S, TangentSpace I x) : Prop :=
  ∀ f : C^∞⟮I, S; ℝ⟯, Measurable fun x ↦ mvfderiv I f x (a x)

/-- [kallenberg2021], before Corollary 35.18: the field `c` of contravariant tensors of order two on
`S` is measurable: the function `⟨c, b⟩` is measurable for every smooth bilinear form `b`. -/
def IsMeasurableTensorField [IsManifold I ∞ S] [MeasurableSpace S] (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ b : SmoothBilinearForm I S, Measurable fun x ↦ c x (b x)

variable {I} in
/-- In [kallenberg2021], Theorem 35.19, the map `L` from smooth bilinear forms to smooth functions
is linear over the smooth functions, as in the footnote there, symmetric and nonnegative. It
satisfies `L(f b) = f L(b)`, has the same value at `b` and at `(u, v) ↦ b(v, u)`, and satisfies
`L(b) ≥ 0` if `b(u, u) ≥ 0` for every `u`. Symmetry follows from nonnegativity because both an
antisymmetric form and its negative vanish on the diagonal. Such maps are the smooth fields of
symmetric, nonnegative tensors. See `Kallenberg.isRateOperator_iff_existsUnique`. -/
structure IsRateOperator [IsManifold I ∞ S] (L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯) : Prop where
  smul : ∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) → ∀ x, L b' x = f x * L b x
  symm : ∀ b b' : SmoothBilinearForm I S, (∀ (x : S) (u v : TangentSpace I x), b' x u v = b x v u) → L b' = L b
  nonneg : ∀ b : SmoothBilinearForm I S, (∀ (x : S) (u : TangentSpace I x), 0 ≤ b x u u) → ∀ x, 0 ≤ L b x

end Fields

/-! ### Definitions: invariant metrics and fields on a Lie group -/

section LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable {I} in
/-- [kallenberg2021], before Theorem 35.25: the metric `ρ` on a Lie group is left-invariant: every
left translation `x ↦ g x` preserves it. -/
def IsLeftInvariantMetric [IsManifold I ∞ G] (ρ : SmoothRiemannianMetric I G) : Prop :=
  ∀ (g x : G) (u v : TangentSpace I x), ρ.inner (g * x) (mfderiv I I (g * ·) x u) (mfderiv I I (g * ·) x v) = ρ.inner x u v

/-- [kallenberg2021], Theorem 35.25 (ii): the vector field `a` on a Lie group is left-invariant: the
derivative of `x ↦ g x` maps `a(x)` to `a(g x)`. -/
def IsLeftInvariantVectorField (a : ∀ x : G, TangentSpace I x) : Prop :=
  ∀ g x : G, mfderiv I I (g * ·) x (a x) = a (g * x)

/-- [kallenberg2021], Theorem 35.25 (ii): the field `c` of contravariant tensors of order two on a
Lie group is left-invariant: the derivative of `x ↦ g x` maps `c(x)` to `c(g x)`. The tensors are
linear forms on the bilinear forms, as in `MeasureTheory.IsLocalDiffusionRate`. -/
def IsLeftInvariantTensorField (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ (g x : G) (b : TangentSpace I (g * x) →L[ℝ] TangentSpace I (g * x) →L[ℝ] ℝ),
    c (g * x) b = c x (((mfderiv I I (g * ·) x).precomp ℝ).comp (b.comp (mfderiv I I (g * ·) x)))

end LieGroups

end Manifold

/-! ### Definitions: the clock of an isotropic martingale -/

namespace MeasureTheory

section Clocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- In the setting before Theorem 35.22 of [kallenberg2021], `T` is a rate process for `M` if it is
indistinguishable from `n⁻¹ ρ[M]`, where `n` is the dimension of `S` and `ρ[M]` is a manifold
covariation for the metric. In dimension `0`, `T` is almost surely zero at all times. -/
def IsRateProcess (ρ : SmoothRiemannianMetric I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → S) (T : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P M ρ.inner V ∧ Indistinguishable P T fun t ω ↦ V t ω / Module.finrank ℝ E

/-- In [kallenberg2021], Theorem 35.22 (ii), `T` is an increasing process with
`b[M] = (tr b)(M) · T` for every smooth bilinear form `b`, where the right-hand side is a
finite-variation integral against `T`. An increasing process is adapted and, almost surely, starts
at `0`, is nondecreasing and is right-continuous. In positive dimension the formula forces
continuity almost surely. In dimension `0`, if `M` is a semimartingale in `S`, every increasing
process `T` satisfies the formula. -/
structure IsTraceClock (ρ : SmoothRiemannianMetric I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → S) (T : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 T
  zero : ∀ᵐ ω ∂P, T 0 ω = 0
  monotone : ∀ᵐ ω ∂P, Monotone fun t ↦ T t ω
  isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ T t ω
  isManifoldCovariation : ∀ b : SmoothBilinearForm I S,
    IsManifoldCovariation I 𝓕 P M (fun x ↦ b x) (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T)

end Clocks

/-! ### Definitions: diffusions, with explosion at infinity -/

section Diffusions

variable {S : Type*} {Ω : Type*} {m : MeasurableSpace Ω}

/-- The process `X` in `S`, sent to the point `∞` of `OnePoint S` from the time `ζ` on. The values
of `X` from `ζ` on play no role. -/
noncomputable def killedProcess (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) (t : ℝ≥0) (ω : Ω) : OnePoint S :=
  if (t : WithTop ℝ≥0) < ζ ω then (X t ω : OnePoint S) else OnePoint.infty

variable [TopologicalSpace S] [MeasurableSpace (OnePoint S)]

/-- In the setting before Corollary 35.18 of [kallenberg2021], `Y` is a diffusion in `S ∪ {∞}` with
laws `P_x = κ x` for the filtration `𝓕` if it is adapted, almost surely continuous, and has the
strong Markov property at every optional time `τ` of `𝓕`. Given `𝓕_τ`, on `{τ < ∞}`, the shifted
process `θ_τ Y` has law `P_{Y_τ}`. Almost surely, if a path reaches `∞`, it stays there. This is a
property relative to the kernel `κ`. That the `P_x` are probability laws for every starting point
`x` is part of `IsDiffusionFamily`. For a process `X` in `S`, view it in `OnePoint S`. For a process
with a lifetime, use `killedProcess`. The initial law is arbitrary. For a probability measure `P`
and a Markov kernel `κ`, taking `τ = 0` shows that the law of `Y` is `∫ P_x μ(dx)`, where `μ` is the
law of `Y_0`. -/
structure IsDiffusion (κ : Kernel (OnePoint S) (FellerPath S)) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Y : ℝ≥0 → Ω → OnePoint S) : Prop where
  adapted : Adapted 𝓕 Y
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω
  isFellerPath : ∀ᵐ ω ∂P, IsFellerPath fun t ↦ Y t ω
  hasStrongMarkovAt : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ), HasStrongMarkovAt Y (κ.map Subtype.val) τ hτ.ambientSpace P

/-- [kallenberg2021], before Corollary 35.18: the laws `P_x = κ x`, for `x ∈ S ∪ {∞}`, define a
diffusion: `P_x` is a law on the space of paths absorbed at `∞`, under which the canonical process
starts from `x`, and for every initial law `ν` the canonical process is a diffusion under
`P_ν = ∫ P_x ν(dx)`, for its right-continuous filtration. The path can reach `∞` in finite time, by
continuity and not by a jump. The transition kernels are the images of `κ` by the evaluations, see
`Kallenberg.IsDiffusionFamily.isTransitionSemigroup`. The operators need not preserve the functions
that vanish at infinity: this is the Feller property, see
`Kallenberg.IsDiffusionFamily.exists_isFellerFamily_iff`. -/
structure IsDiffusionFamily (κ : Kernel (OnePoint S) (FellerPath S)) : Prop where
  isMarkovKernel : IsMarkovKernel κ
  eval_zero : ∀ x, ∀ᵐ y ∂κ x, y.1 0 = x
  isDiffusion : ∀ ν : Measure (OnePoint S), IsProbabilityMeasure ν → IsDiffusion κ (fellerFiltration S) (ν.bind κ) fun t y ↦ y.1 t

/-- [kallenberg2021], Theorem 35.19 (iii): the operator `G`, on the smooth functions with compact
support, is the generator of the diffusion with the laws `P_x = κ x`:
`t⁻¹ (E_x f(X_t) - f(x)) → G f(x)` as `t → 0`, uniformly in `x ∈ S`, where `f(∞) = 0`. This is the
convergence in norm of Theorem 17.6, without the condition that the transition operators preserve
`C₀(S)`. The generator in the sense of Chapter 17 can have a larger domain. Nothing is said of the
smooth functions whose support is not compact: for them `E_x f(X_t)` need not exist. It is a
condition on `κ` and `G`, meant for a diffusion family `κ`: it does not say that `κ` is one. -/
def HasSmoothGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H S]
    (κ : Kernel (OnePoint S) (FellerPath S)) (G : C^∞⟮I, S; ℝ⟯ → S → ℝ) : Prop :=
  ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f →
    TendstoUniformly (fun (t : ℝ≥0) (x : S) ↦ (∫ y, (y.1 t).elim 0 f ∂κ x - f x) / t) (G f) (𝓝[>] 0)

end Diffusions

/-! ### Definitions: the local martingale problem with autonomous rates -/

section Problems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], Corollary 35.18: the law `Q` on the space of functions `ℝ₊ → S` solves the
local martingale problem (10) with the autonomous rates `A_t = a(X_t)` and `C_t = c(X_t)`: it is the
law of a solution on some filtered probability space that satisfies the usual conditions. The
solution is defined for all times. The paths form a measurable map to the space of functions. This
is automatic for the Borel σ-field on a finite-dimensional Hausdorff second-countable manifold. For
measurable rates on the manifolds of the book, the restriction to sample spaces in `Type` is
harmless, see `Kallenberg.IsRateMartingaleProblemSolution.isRateProblemLaw_map`. -/
def IsRateProblemLaw [MeasurableSpace S] (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (Q : Measure (ℝ≥0 → S)) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
    IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) ∧ Measurable (fun ω t ↦ X t ω) ∧
      P.map (fun ω t ↦ X t ω) = Q

/-- [kallenberg2021], Corollary 35.18 (i): for the initial law `μ`, the local martingale problem
(10) with the autonomous rates `a` and `c` has a solution, and all solutions have the same law. -/
def IsRateProblemWellPosed [MeasurableSpace S] (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (μ : Measure S) : Prop :=
  ∃! Q : Measure (ℝ≥0 → S), IsRateProblemLaw D a c Q ∧ Q.map (fun x ↦ x 0) = μ

/-- For [kallenberg2021], Corollary 35.18 (ii), `X` is a maximal solution of the local martingale
problem (10) with autonomous rates `a` and `c` and lifetime `ζ`. On `[0, ζ)` it has local drift
`a(X)` and local diffusion rates `c(X)`, which give the problem (10) by Theorem 35.15 (iii). Almost
surely, `ζ > 0`, and if `ζ < ∞`, no compact set contains the whole path before `ζ`. For `ζ = ∞`, see
`Kallenberg.isMaximalRateSolution_top_iff`. -/
structure IsMaximalRateSolution {Ω : Type*} {m : MeasurableSpace Ω} (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) :
    Prop where
  isLocalDriftBefore : IsLocalDriftBefore D 𝓕 P ζ X fun t ω ↦ a (X t ω)
  isLocalDiffusionRateBefore : IsLocalDiffusionRateBefore I 𝓕 P ζ X fun t ω ↦ c (X t ω)
  pos : ∀ᵐ ω ∂P, 0 < ζ ω
  isManifoldExplosionTime : IsManifoldExplosionTime P ζ X

end Problems

end MeasureTheory

/-! ### Definitions: Lévy processes in a group -/

namespace ProbabilityTheory

section Groups

variable {Ω G : Type*} {m : MeasurableSpace Ω} [Group G] [MeasurableSpace G]

/-- [kallenberg2021], before Theorem 35.25: the process `X` in a group has stationary left
increments: the law of `X_s⁻¹ X_{s + h}` does not depend on `s`. For a commutative group written
additively this is `HasStationaryIncrements`. -/
def HasStationaryLeftIncrements (X : ℝ≥0 → Ω → G) (P : Measure Ω) : Prop :=
  ∀ s t h, IdentDistrib (fun ω ↦ (X s ω)⁻¹ * X (s + h) ω) (fun ω ↦ (X t ω)⁻¹ * X (t + h) ω) P P

/-- In the setting before Theorem 35.25 of [kallenberg2021], `X` is a continuous Lévy process in the
topological group `G` for the filtration `𝓕` if it is adapted and almost surely continuous and has
stationary left increments `X_s⁻¹ X_t` independent of `𝓕 s` for `s ≤ t`. For the filtration induced
by `X`, the property depends only on the law of `X`. Theorem 35.25 uses the filtration for the local
rates. The initial value may be any random element. -/
structure IsContinuousLeftLevyProcess [TopologicalSpace G] (X : ℝ≥0 → Ω → G) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) : Prop where
  hasFilteredIndepIncrements : HasFilteredIndepIncrements X 𝓕 P
  hasStationaryLeftIncrements : HasStationaryLeftIncrements X P
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω

end Groups

end ProbabilityTheory
