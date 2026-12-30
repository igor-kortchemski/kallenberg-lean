/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters

/-! # Definitions: random finite initial populations and their branching forests

[kallenberg2021], 13.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions -/

namespace ProbabilityTheory

section Forest

/-- [kallenberg2021], Corollary 13.17: the possible initial populations in `ℝ^d`: a finite set `s`
of labels, which can be empty, with a position for each label of `s`. The σ-field is that of a
disjoint union: a set is measurable if, for every `s`, its part in `s → ℝ^d` is measurable. -/
abbrev RootConfiguration (ι : Type*) (d : ℕ) : Type _ := Σ s : Finset ι, (s → EuclideanSpace ℝ (Fin d))

variable {Ω ι : Type*} {d : ℕ}

/-- [kallenberg2021], before Corollary 13.17: the process `ξ_t` for the initial population `X₀`: the
sum of the branching trees of the members of `X₀`, each started from its position. It is `0` if the
population is empty. -/
noncomputable def branchingForest (X₀ : Ω → RootConfiguration ι d) (L : ι → List Bool → Ω → ℝ) (D : ι → List Bool → Ω → Bool)
    (W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : (X₀ ω).1, branchingTree ((X₀ ω).2 i) (L i) (D i) (W i) t ω

/-- [kallenberg2021], before Corollary 13.17: the process `ζ_s^t` for the initial population `X₀`:
the positions at time `s` of the particles alive at time `s` which have a descendant alive at time
`t`, in all the trees. The argument `t` comes first, as in `ancestralTree`. -/
noncomputable def ancestralForest (X₀ : Ω → RootConfiguration ι d) (L : ι → List Bool → Ω → ℝ) (D : ι → List Bool → Ω → Bool)
    (W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : (X₀ ω).1, ancestralTree ((X₀ ω).2 i) (L i) (D i) (W i) t s ω

/-- [kallenberg2021], Corollary 13.17: the variables of a critical, unit rate Brownian branching
tree with a random finite initial population `X₀`. Every label carries the variables of a tree with
one root, as in `IsBrownianBranching`; these variables are independent for distinct labels, and
their family is independent of `X₀`. In other words, given `X₀`, the trees are independent with the
law of the case of one root. The law of `X₀` is arbitrary. -/
structure IsBrownianForest {m : MeasurableSpace Ω} (X₀ : Ω → RootConfiguration ι d) (L : ι → List Bool → Ω → ℝ) (D : ι → List Bool → Ω → Bool)
    (W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  measurable_roots : Measurable X₀
  isBrownianBranching : ∀ i, IsBrownianBranching (L i) (D i) (W i) P
  iIndepFun_trees : iIndepFun (fun i ω ↦ (((fun u ↦ L i u ω), fun u ↦ D i u ω), fun u (t : ℝ≥0) ↦ W i u t ω)) P
  indepFun_roots : IndepFun X₀ (fun ω i ↦ (((fun u ↦ L i u ω), fun u ↦ D i u ω), fun u (t : ℝ≥0) ↦ W i u t ω)) P

/-- [kallenberg2021], Corollary 13.17 (iii), without conditioning: the law on the paths indexed by
`[0, t]` which is the mixture, with weights `1 - p_t` and `p_t`, of the path that is always `0` and
of the law of the Brownian Yule tree with rate function `s ↦ (1 + t - s)⁻¹`, started from one
particle at `x₀`. Here `p_t = (1 + t)⁻¹`, and `e`, `W`, `P` are the clocks, the motions and the
probability measure of a Brownian Yule tree. The law does not depend on their choice, see
`isProbabilityMeasure_thinnedYuleLaw`. -/
noncomputable def thinnedYuleLaw {m : MeasurableSpace Ω} (t : ℝ≥0) (e : List Bool → Ω → ℝ) (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Measure (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) :=
  ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) • Measure.dirac 0 +
    ENNReal.ofReal (splittingSurvivalProb t : ℝ) •
      P.map fun ω (s : Set.Iic t) ↦ branchingTree x₀ (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W s ω

end Forest

end ProbabilityTheory
