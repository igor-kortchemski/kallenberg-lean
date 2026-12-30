/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.AncestralPaths
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
public import Kallenberg.Internal.ParticleSystems.ClockChange
public import Kallenberg.Internal.ParticleSystems.DescendantLaw
public import Kallenberg.Internal.ParticleSystems.LabelPositions
public import Kallenberg.Internal.ParticleSystems.LivingForest
public import Kallenberg.Internal.ParticleSystems.MotionAtCut
public import Kallenberg.Internal.ParticleSystems.MotionInputs
public import Kallenberg.Internal.ParticleSystems.RenewalWeights
public import Kallenberg.Internal.ParticleSystems.RootSegments
public import Kallenberg.Internal.ParticleSystems.SurvivalEquation
public import Kallenberg.Internal.ParticleSystems.SurvivorMarks
public import Kallenberg.Internal.ParticleSystems.TimedBirths

/-! # Branching Brownian motion and its ancestral trees

[kallenberg2021], 13.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace Kallenberg

/-! ### 13.17: the Brownian branching tree -/

section BrownianTree

/-- The variables of a critical, unit rate Brownian branching tree exist, and those of a Brownian
Yule tree also. -/
theorem exists_isBrownianBranching_and_isBrownianYule (d : ℕ) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
      (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P ∧ IsBrownianBranching L D W P) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : List Bool → Ω → ℝ) (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P ∧ IsBrownianYule e W P := by
  exact Kallenberg.Internal.ParticleSystems.exists_isBrownianBranching_and_isBrownianYule d

/-- Check of `timeChangedLife`: let `r` be a continuous, positive rate function with an infinite
integral on `[0, ∞)`, and let the clocks `e` be positive. The birth times `b` in the tree with life
lengths `timeChangedLife r e` are nonnegative, and `∫_0^b r` is the birth time in the tree with life
lengths `e`. The life lengths are positive, and for `r = 1` they are the clocks. -/
theorem birthTime_timeChangedLife {r : ℝ → ℝ} (hr : Continuous r) (hpos : ∀ s, 0 < r s) (hint : Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {e : List Bool → ℝ} (he : ∀ u, 0 < e u) (u : List Bool) :
    0 ≤ birthTime (timeChangedLife r e) u ∧ ∫ v in (0 : ℝ)..birthTime (timeChangedLife r e) u, r v = birthTime e u ∧ 0 < timeChangedLife r e u ∧
      timeChangedLife (fun _ ↦ 1) e u = e u := by
  exact Kallenberg.Internal.ParticleSystems.birthTime_timeChangedLife hr hpos hint he u

/-- For `t ≥ 0`, `ancestralRate t` is continuous and strictly positive on `ℝ`, and its integral from
`0` to `s` tends to infinity as `s → ∞`. These are the conditions of `birthTime_timeChangedLife`.
For every real `s ≤ t`, it equals `(1 + t - s)⁻¹`, the ancestral rate on `[0, t]` in
[kallenberg2021]. -/
theorem ancestralRate_spec (t : ℝ≥0) :
    Continuous (ancestralRate t) ∧ (∀ s, 0 < ancestralRate t s) ∧ Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, ancestralRate t v) atTop atTop ∧
      ∀ s : ℝ, s ≤ t → ancestralRate t s = (1 + (t : ℝ) - s)⁻¹ := by
  exact Kallenberg.Internal.ParticleSystems.ancestralRate_spec t

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Check of `branchingTree` and `ancestralTree`: these are point processes; almost surely their
sizes are the population `X_t` and the number `Z_s^t` of ancestors of Theorem 13.16; the tree starts
from one particle at `x₀`; and for `s = t` the ancestors are the population. -/
theorem isPointProcess_branchingTree (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) :
    IsPointProcess (branchingTree x₀ L D W t) P ∧ IsPointProcess (ancestralTree x₀ L D W t s) P ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W t ω Set.univ = population L D t ω) ∧ (∀ᵐ ω ∂P, ancestralTree x₀ L D W t s ω Set.univ = ancestorCount L D t s ω) ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W 0 ω = Measure.dirac x₀) ∧ ancestralTree x₀ L D W t t = branchingTree x₀ L D W t := by
  exact Kallenberg.Internal.ParticleSystems.isPointProcess_branchingTree hT x₀ s t

/-- [kallenberg2021], Corollary 13.17 (i): in a critical, unit rate Brownian branching tree in
`ℝ^d`, for `t = s + h`, the ancestors at time `s` of `ξ_t` form a `p_h`-thinning `ζ_s^t` of `ξ_s`,
where `p_h = (1 + h)⁻¹`. -/
theorem isThinning_ancestralTree (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0) :
    IsThinning (ancestralTree x₀ L D W (s + h) s) (branchingTree x₀ L D W s) (fun _ ↦ splittingSurvivalProb h) P := by
  exact Kallenberg.Internal.ParticleSystems.isThinning_ancestralTree hT x₀ s h

/-- [kallenberg2021], Corollary 13.17 (ii), with the conditioning made explicit: for `t = s + h`,
the process `ξ_t` is almost surely the sum, over the ancestors `v` at time `s`, of the clusters of
the descendants of `v`. Given the ancestral process `ζ_s^t`, these clusters are independent, and the
cluster of an ancestor at `x` has the law `κ x` of a critical, unit rate Brownian branching tree of
age `h` started from `x`, conditioned to survive up to time `h`. The conditioning is necessary,
since every ancestor has a descendant at time `t`. The last assertion is the consequence for the
sum. -/
theorem hasCondDistrib_descendantClusters (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))), IsClusterKernel κ ∧
      (∀ x, κ x = (P[|{ω | 0 < population L D h ω}]).map (branchingTree x L D W h)) ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W (s + h) ω =
        Measure.sum fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s (s + h) ↦ descendantCluster x₀ L D W (s + h) v ω) ∧
      HasCondDistrib (fun ω ↦ Measure.sum fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s (s + h) ↦
          Measure.dirac (branchPosition x₀ (fun u ↦ L u ω) (fun u r ↦ W u r ω) v s, descendantCluster x₀ L D W (s + h) v ω))
        (ancestralTree x₀ L D W (s + h) s) (transformKernel (randomizationKernel κ)) P ∧
      HasCondDistrib (branchingTree x₀ L D W (s + h)) (ancestralTree x₀ L D W (s + h) s) (clusterStepKernel κ) P := by
  exact Kallenberg.Internal.ParticleSystems.hasCondDistrib_descendantClusters hT x₀ s h

/-- [kallenberg2021], Corollary 13.17 (iii), with the initial state made explicit: for fixed `t`,
given that the population survives up to time `t`, the ancestral process `ζ_s^t`, `s ∈ [0, t]`, is
distributed as a Brownian Yule tree with rate function `s ↦ (1 + t - s)⁻¹`, started from one
particle at `x₀`. The laws are those of the whole processes, on the product space. If the population
is extinct at time `t`, there are no ancestors. So without conditioning the initial state is not one
particle, but one particle with probability `p_t`, and none otherwise. -/
theorem identDistrib_ancestralTree_yule (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hY : IsBrownianYule e W' P') :
    IdentDistrib (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω)
        (fun ω (s : Set.Iic t) ↦ branchingTree x₀ (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W' s ω)
        P[|{ω | 0 < population L D t ω}] P' ∧
      ∀ᵐ ω ∂P, population L D t ω = 0 → ∀ s ≤ t, ancestralTree x₀ L D W t s ω = 0 := by
  exact Kallenberg.Internal.ParticleSystems.identDistrib_ancestralTree_yule hT x₀ t hY

end BrownianTree

end Kallenberg
