/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.DeterministicMarkov
public import Kallenberg.Internal.StochasticGeometry.FellerCriterion
public import Kallenberg.Internal.StochasticGeometry.UniformGenerator
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData

/-! # Transition kernels and generators of diffusions in a manifold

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

/-! ### Checks: diffusions -/

section ChecksDiffusion

/-- Check of `killedProcess`: with the lifetime `∞` it is the process itself, seen in `OnePoint S`.
-/
theorem killedProcess_top {S Ω : Type*} (X : ℝ≥0 → Ω → S) : killedProcess (fun _ ↦ ⊤) X = fun t ω ↦ (X t ω : OnePoint S) := by
  exact Kallenberg.Internal.StochasticGeometry.killedProcess_top X

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {κ : Kernel (OnePoint S) (FellerPath S)}

omit [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- Check of `IsDiffusion`: the law of a diffusion is determined by its laws `P_x` and its initial
law `μ`: it is `∫ P_x μ(dx)`. -/
theorem IsDiffusion.map_eq_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → OnePoint S} [IsMarkovKernel κ] (h : IsDiffusion κ 𝓕 P Y) : P.map (fun ω t ↦ Y t ω) = (P.map (Y 0)).bind (κ.map Subtype.val) := by
  exact Kallenberg.Internal.StochasticGeometry.IsDiffusion_map_eq_bind h

omit [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- Check of `IsDiffusionFamily`: the laws at time `t` form a transition semigroup, on `S ∪ {∞}`. -/
theorem IsDiffusionFamily.isTransitionSemigroup (h : IsDiffusionFamily κ) : Kernel.IsTransitionSemigroup fun t : ℝ≥0 ↦ κ.map fun y ↦ y.1 t := by
  exact Kallenberg.Internal.StochasticGeometry.IsDiffusionFamily_isTransitionSemigroup h

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Check of `IsDiffusionFamily`: the diffusion is a Feller diffusion, in the sense of Chapter 17,
if and only if its transition operators preserve the continuous functions that vanish at infinity.
-/
theorem IsDiffusionFamily.exists_isFellerFamily_iff (h : IsDiffusionFamily κ) :
    (∃ T, IsFellerFamily T κ) ↔ ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x := by
  exact Kallenberg.Internal.StochasticGeometry.IsDiffusionFamily_exists_isFellerFamily_iff h

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Check of `HasSmoothGenerator`: for a Feller diffusion it says that the generator of Chapter 17
is defined on the smooth functions with compact support, where it is `G`. -/
theorem IsFellerFamily.hasSmoothGenerator_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (h : IsFellerFamily T κ) (G : C^∞⟮I, S; ℝ⟯ → S → ℝ) :
    HasSmoothGenerator I κ G ↔ ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f →
      ∃ g g' : C₀(S, ℝ), (∀ x, g x = f x) ∧ (∀ x, g' x = G f x) ∧ (g, g') ∈ (semigroupGenerator T).graph := by
  exact Kallenberg.Internal.StochasticGeometry.IsFellerFamily_hasSmoothGenerator_iff h G

end ChecksDiffusion

end Kallenberg
