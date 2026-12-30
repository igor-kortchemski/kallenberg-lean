/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.ConstantRates
public import Kallenberg.Internal.StochasticGeometry.DenseJets
public import Kallenberg.Internal.StochasticGeometry.InfiniteLifetime
public import Kallenberg.Internal.StochasticGeometry.LawReduction
public import Kallenberg.Internal.StochasticGeometry.LawSelection
public import Kallenberg.Internal.StochasticGeometry.MarkovTransfer
public import Kallenberg.Internal.StochasticGeometry.MeasurableDiffusion
public import Kallenberg.Internal.StochasticGeometry.MeasurableProblem
public import Kallenberg.Internal.StochasticGeometry.OptionalShift
public import Kallenberg.Internal.StochasticGeometry.RationalPast
public import Kallenberg.Internal.StochasticGeometry.SmallRealization
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
public import Kallenberg.Internal.StochasticGeometry.TestClosure
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData

/-! # Diffusions from a well-posed local martingale problem

[kallenberg2021], 35.18. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Checks: the local martingale problem with autonomous rates -/

section ChecksProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- Check of `IsRateProblemLaw`: the restriction to sample spaces in `Type` is harmless: for
measurable rates, the law of every solution on any filtered probability space is such a law. -/
theorem IsRateMartingaleProblemSolution.isRateProblemLaw_map [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S}
    {a : ∀ x : S, TangentSpace I x} (ha : IsMeasurableVectorField I a) {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsMeasurableTensorField I c) {X : ℝ≥0 → Ω → S}
    (hX : IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω))) : IsRateProblemLaw D a c (P.map fun ω t ↦ X t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.IsRateMartingaleProblemSolution_isRateProblemLaw_map h𝓕 ha hc hX

/-- Check of `IsRateProblemWellPosed`: with the rates `0` the solutions are the constant processes,
so the problem is well-posed for every initial law. -/
theorem isRateProblemWellPosed_zero [MeasurableSpace S] [BorelSpace S] (D : HessianConnection I S) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsRateProblemWellPosed D (fun _ ↦ 0) (fun _ ↦ 0) μ ∧ IsRateProblemLaw D (fun _ ↦ 0) (fun _ ↦ 0) (μ.map fun x (_ : ℝ≥0) ↦ x) := by
  exact Kallenberg.Internal.StochasticGeometry.isRateProblemWellPosed_zero D μ

/-- Check of `IsMaximalRateSolution`: with the lifetime `∞` it is a solution of the local martingale
problem (10) for all times, for progressive rates. -/
theorem isMaximalRateSolution_top_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} {X : ℝ≥0 → Ω → S}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (a (X t ω)))
    (hC : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ c (X t ω) (b (X t ω))) :
    IsMaximalRateSolution D a c 𝓕 P (fun _ ↦ ⊤) X ↔ IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) := by
  exact Kallenberg.Internal.StochasticGeometry.isMaximalRateSolution_top_iff h𝓕 hA hC

end ChecksProblem

/-! ### Diffusions with autonomous rates -/

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In [kallenberg2021], Corollary 35.18 (i), let `a` and `c` be measurable fields, and suppose the
local martingale problem (10) with autonomous rates `A_t = a(X_t)` and `C_t = c(X_t)` has a solution
for all times that is unique in law from every starting point. Then the laws `P_x` form a diffusion
family and are carried by paths that stay in `S` when `x ∈ S`. Every solution on a filtered
probability space satisfying the usual conditions is a diffusion with these laws. In particular, the
problem is well-posed for every initial law. The proof uses uniqueness in law from **every**
starting point through Theorem 32.11 (i). -/
theorem exists_isDiffusionFamily_of_isRateProblemWellPosed [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x} (ha : IsMeasurableVectorField I a)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsMeasurableTensorField I c)
    (h : ∀ x, IsRateProblemWellPosed D a c (Measure.dirac x)) :
    ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧ (∀ x : S, ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty) ∧
      (∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ) ∧
        ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
          ∀ X : ℝ≥0 → Ω → S, IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) →
            IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isDiffusionFamily_of_isRateProblemWellPosed D ha hc h

end Autonomous

end Kallenberg
