/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsPopulations
public import Kallenberg.Internal.ParticleSystems.PopulationAncestry
public import Kallenberg.Internal.ParticleSystems.PopulationChecks
public import Kallenberg.Internal.ParticleSystems.PopulationMarks
public import Kallenberg.Internal.ParticleSystems.ThinnedYuleLaws

/-! # Brownian branching trees from a random finite population

[kallenberg2021], 13.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- Check of `IsBrownianForest`: for every law `ν` on the initial populations there are variables as
in `IsBrownianForest` such that the initial population has law `ν`. -/
theorem exists_isBrownianForest {ι : Type u} {d : ℕ} (ν : Measure (RootConfiguration ι d)) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₀ : Ω → RootConfiguration ι d) (L : ι → List Bool → Ω → ℝ) (D : ι → List Bool → Ω → Bool)
      (W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P ∧ IsBrownianForest X₀ L D W P ∧ HasLaw X₀ ν P := by
  exact Kallenberg.Internal.ParticleSystems.exists_isBrownianForest ν

/-- Check of `IsBrownianForest`, `branchingForest` and `ancestralForest`: the case of one root. The
variables of a Brownian branching tree, with one label and a fixed position `x₀`, satisfy
`IsBrownianForest`, on the same probability space, and the two processes are those of the library.
-/
theorem isBrownianForest_of_isBrownianBranching {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBrownianForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) P ∧
      (∀ t, branchingForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) t = branchingTree x₀ L D W t) ∧
      ∀ t s, ancestralForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) t s = ancestralTree x₀ L D W t s := by
  exact Kallenberg.Internal.ParticleSystems.isBrownianForest_of_isBrownianBranching hT x₀

/-- Check of `branchingForest` and `ancestralForest`: these are point processes; at time `0` the
forest is almost surely the initial population; and for `s = t` the ancestors are the population. -/
theorem isPointProcess_branchingForest {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool} {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hF : IsBrownianForest X₀ L D W P) (s t : ℝ≥0) :
    IsPointProcess (branchingForest X₀ L D W t) P ∧ IsPointProcess (ancestralForest X₀ L D W t s) P ∧
      (∀ᵐ ω ∂P, branchingForest X₀ L D W 0 ω = ∑ i : (X₀ ω).1, Measure.dirac ((X₀ ω).2 i)) ∧ ancestralForest X₀ L D W t t = branchingForest X₀ L D W t := by
  exact Kallenberg.Internal.ParticleSystems.isPointProcess_branchingForest hF s t

/-- Check of `thinnedYuleLaw`: for the variables of a Brownian Yule tree it is a probability
measure, and it does not depend on the choice of these variables. -/
theorem isProbabilityMeasure_thinnedYuleLaw {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {d : ℕ}
    {e : List Bool → Ω → ℝ} {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {e' : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W P) (hY' : IsBrownianYule e' W' P') (t : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (thinnedYuleLaw t e W P x₀) ∧ thinnedYuleLaw t e W P x₀ = thinnedYuleLaw t e' W' P' x₀ := by
  exact Kallenberg.Internal.ParticleSystems.isProbabilityMeasure_thinnedYuleLaw hY hY' t x₀

end Checks

/-! ### 13.17 (iii) for one root, without conditioning -/

section OneRoot

/-- [kallenberg2021], Corollary 13.17 (iii), for one root and without conditioning: for fixed `t`,
the ancestral process `ζ_s^t`, `s ∈ [0, t]`, of the tree started from one particle at `x₀` is with
probability `1 - p_t` the process without particles, and with probability `p_t = (1 + t)⁻¹` a
Brownian Yule tree with rate function `s ↦ (1 + t - s)⁻¹`, started from one particle at `x₀`. The
law is that of the whole process, on the product space. The law given survival is
`identDistrib_ancestralTree_yule`. -/
theorem hasLaw_ancestralTree_thinnedYuleLaw {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {d : ℕ}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool} {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {e : List Bool → Ω' → ℝ}
    {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hT : IsBrownianBranching L D W P) (hY : IsBrownianYule e W' P') (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    HasLaw (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω) (thinnedYuleLaw t e W' P' x₀) P := by
  exact Kallenberg.Internal.ParticleSystems.hasLaw_ancestralTree_thinnedYuleLaw hT hY x₀ t

end OneRoot

/-! ### 13.17 for a random finite initial population -/

section Population

variable {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → RootConfiguration ι d}
  {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool} {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 13.17 (i), for a random finite initial population: in a critical,
unit rate Brownian branching tree in `ℝ^d`, for `t = s + h`, the ancestors at time `s` of `ξ_t` form
a `p_h`-thinning `ζ_s^t` of `ξ_s`, where `p_h = (1 + h)⁻¹`. The case of one root at a fixed point is
`isThinning_ancestralTree`. -/
theorem isThinning_ancestralForest (hF : IsBrownianForest X₀ L D W P) (s h : ℝ≥0) :
    IsThinning (ancestralForest X₀ L D W (s + h) s) (branchingForest X₀ L D W s) (fun _ ↦ splittingSurvivalProb h) P := by
  exact Kallenberg.Internal.ParticleSystems.isThinning_ancestralForest hF s h

/-- [kallenberg2021], Corollary 13.17 (ii), for a random finite initial population, with the
conditioning made explicit: for `t = s + h`, the process `ξ_t` is almost surely the sum, over the
ancestors `v` at time `s` in all the trees, of the clusters of the descendants of `v`. The point
process of the pairs (position of `v`, cluster of `v`) is, given the ancestral process `ζ_s^t`, an
independent marking of `ζ_s^t`: its points, counted with multiplicity, receive independent marks,
and the mark of a point at `x` has the law `κ x` of a critical, unit rate Brownian branching tree of
age `h` started from one particle at `x`, conditioned to survive up to time `h`. The marking is that
of the point process, without the labels: nothing is said about the clusters indexed by the labels
of the ancestors, given only `ζ_s^t`. The law `κ x` is written with the variables of any label `i`,
and it is the same for all of them; if there is no label, all the processes are `0`. The last
assertion is the consequence for the sum. The case of one root at a fixed point is
`hasCondDistrib_descendantClusters`. -/
theorem hasCondDistrib_descendantClusters_branchingForest (hF : IsBrownianForest X₀ L D W P) (s h : ℝ≥0) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))), IsClusterKernel κ ∧
      (∀ i x, κ x = (P[|{ω | 0 < population (L i) (D i) h ω}]).map (branchingTree x (L i) (D i) (W i) h)) ∧
      (∀ᵐ ω ∂P, branchingForest X₀ L D W (s + h) ω = ∑ i : (X₀ ω).1,
        Measure.sum fun v : ancestorsAt (fun u ↦ L i u ω) (fun u ↦ D i u ω) s (s + h) ↦ descendantCluster ((X₀ ω).2 i) (L i) (D i) (W i) (s + h) v ω) ∧
      HasCondDistrib (fun ω ↦ ∑ i : (X₀ ω).1, Measure.sum fun v : ancestorsAt (fun u ↦ L i u ω) (fun u ↦ D i u ω) s (s + h) ↦
          Measure.dirac (branchPosition ((X₀ ω).2 i) (fun u ↦ L i u ω) (fun u r ↦ W i u r ω) v s, descendantCluster ((X₀ ω).2 i) (L i) (D i) (W i) (s + h) v ω))
        (ancestralForest X₀ L D W (s + h) s) (transformKernel (randomizationKernel κ)) P ∧
      HasCondDistrib (branchingForest X₀ L D W (s + h)) (ancestralForest X₀ L D W (s + h) s) (clusterStepKernel κ) P := by
  exact Kallenberg.Internal.ParticleSystems.hasCondDistrib_descendantClusters_branchingForest hF s h

/-- [kallenberg2021], Corollary 13.17 (iii), for a random finite initial population and without
conditioning on survival: for fixed `t`, let `κ` be the kernel which sends an initial population
with positions `x_i` to the law of `∑_i η_i`, where the processes `η_i`, indexed by `[0, t]`, are
independent, and `η_i` is with probability `1 - p_t` the process without particles, and with
probability `p_t = (1 + t)⁻¹` a Brownian Yule tree with rate function `s ↦ (1 + t - s)⁻¹`, started
from one particle at `x_i`. Then `κ` is the conditional law of the ancestral process `ζ_s^t`,
`s ∈ [0, t]`, given the initial population `X₀`, and the law of this process is the mixture of `κ`
for the law of `X₀`. For an empty population the sum is `0`. The laws are those of the whole
processes, on the product space. The case of one root is `hasLaw_ancestralTree_thinnedYuleLaw`. -/
theorem hasCondDistrib_ancestralForest_thinnedYuleLaw (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hY : IsBrownianYule e W' P') :
    ∃ κ : Kernel (RootConfiguration ι d) (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ c, κ c = (Measure.pi fun i : c.1 ↦ thinnedYuleLaw t e W' P' (c.2 i)).map fun η ↦ ∑ i, η i) ∧
      HasCondDistrib (fun ω (s : Set.Iic t) ↦ ancestralForest X₀ L D W t s ω) X₀ κ P ∧
      HasLaw (fun ω (s : Set.Iic t) ↦ ancestralForest X₀ L D W t s ω) ((P.map X₀).bind κ) P := by
  exact Kallenberg.Internal.ParticleSystems.hasCondDistrib_ancestralForest_thinnedYuleLaw hF t hY

end Population

end Kallenberg
