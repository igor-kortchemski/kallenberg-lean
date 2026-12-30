/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.HasLaw

/-! # Definitions: clusters, Palm trees and branching trees

[kallenberg2021], 13.17, 30.20 to 30.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: cluster kernels and their iteration -/

namespace ProbabilityTheory

section Cluster

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 30.20: a cluster kernel on `S`: a probability kernel `ν` from
`S` to the space of the point measures on `S`, finite on bounded sets. The measure `ν s` is the law
of the offspring of a particle at `s`, with the positions of the children. -/
structure IsClusterKernel [Bornology S] (ν : Kernel S (Measure S)) : Prop where
  isMarkovKernel : IsMarkovKernel ν
  ae_isBoundedlyFinite : ∀ s, ∀ᵐ μ ∂ν s, μ.IsBoundedlyFinite
  ae_isPointMeasure : ∀ s, ∀ᵐ μ ∂ν s, μ.IsPointMeasure

/-- [kallenberg2021], before Theorem 30.20: the cluster kernel `ν` is critical: every particle has
one child in the mean. -/
def IsCriticalCluster (ν : Kernel S (Measure S)) : Prop := ∀ s, ∫⁻ μ, μ Set.univ ∂ν s = 1

/-- [kallenberg2021], before Theorem 30.20: the cluster kernel `ν` is shift invariant: the cluster
of a particle at `s + x` is distributed as the cluster of a particle at `s`, shifted by `x`. -/
def IsShiftInvariantCluster [Add S] [MeasurableAdd S] (ν : Kernel S (Measure S)) : Prop :=
  ∀ s x, ν (s + x) = (ν s).map (Measure.translate x)

/-- [kallenberg2021], before Theorem 30.20: one generation of the branching process with cluster
kernel `ν`: the points of a point measure are replaced by independent clusters, with law `ν s` for a
point at `s`, and the clusters are added. See `clusterStepKernel_sum_dirac`. If the measure is not a
point measure finite on bounded sets, the value is `δ₀`. Meant for a probability kernel `ν` on a
localized Borel space. -/
noncomputable def clusterStepKernel [Bornology S] (ν : Kernel S (Measure S)) : Kernel (Measure S) (Measure S) :=
  (transformKernel ν).map Measure.join

/-- [kallenberg2021], before Lemma 30.21: the iterate `ν^{*n}`: the law `clusterIterate ν n s` of
the generation `n` of the branching process started from one particle at `s`. The cluster `χ_n` of
the book, of age `n` and rooted at the origin, has law `clusterIterate ν n 0`. -/
noncomputable def clusterIterate [Bornology S] (ν : Kernel S (Measure S)) (n : ℕ) : Kernel S (Measure S) :=
  (clusterStepKernel ν ^ n).comap Measure.dirac Measure.measurable_dirac

/-- [kallenberg2021], before Theorem 30.20: the law of the generation `n` of the branching process
with cluster kernel `ν`, when the initial population has law `Q`. -/
noncomputable def clusterLaw [Bornology S] (ν : Kernel S (Measure S)) (Q : Measure (Measure S)) (n : ℕ) : Measure (Measure S) :=
  Q.bind ⇑(clusterStepKernel ν ^ n)

/-- In the setting before Theorem 30.20 of [kallenberg2021], a branching process `ξ = (ξ_n)` with
cluster kernel `ν` starts from a point process and has transition kernels
`clusterStepKernel ν ^ (j - i)` from time `i` to time `j` for the filtration `𝓕`. On a localized
standard Borel space under a probability measure, `IsClusterKernel ν` is a separate hypothesis. The
transition from a population that is not finite on bounded sets is to `0`. -/
structure IsClusterProcess [Bornology S] {Ω : Type*} {m : MeasurableSpace Ω} (ν : Kernel S (Measure S)) (ξ : ℕ → Ω → Measure S) (𝓕 : Filtration ℕ m)
    (P : Measure Ω) : Prop where
  isPointProcess_zero : IsPointProcess (ξ 0) P
  hasTransitionKernels : HasTransitionKernels ξ 𝓕 (fun i j ↦ clusterStepKernel ν ^ (j - i)) P

end Cluster

/-! ### Definitions: stability -/

section Stability

variable {d : ℕ}

/-- [kallenberg2021], Theorem 30.20: `Q` is the law of a stationary point process on `ℝ^d`. -/
structure IsStationaryPointLaw (Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  isPointProcess : IsPointProcess (fun μ ↦ μ) Q
  isStationaryRandomMeasure : IsStationaryRandomMeasure (fun μ ↦ μ) Q

/-- [kallenberg2021], Theorem 30.20 (i), and the definition after this theorem: the cluster kernel
`ν` is stable: for every stationary point process `ξ` with finite intensity, every limit in law `η`
of the generated process `(ξ_n)` along a subsequence, for the vague topology, has the intensity of
`ξ`: `E η = E ξ`. Here `Q` is the law of `ξ` and `Q'` the law of `η`. A kernel is unstable if it is
not stable. -/
def IsStableCluster (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))), IsStationaryPointLaw Q → Q.join (Kallenberg.euclideanCube 1) < ∞ →
    ∀ (φ : ℕ → ℕ) (Q' : Measure (Measure (EuclideanSpace ℝ (Fin d)))), StrictMono φ → IsProbabilityMeasure Q' → IsRandomMeasure (fun μ ↦ μ) Q' →
      TendstoInLawVague (fun _ μ ↦ μ) atTop (fun μ ↦ μ) (fun j ↦ clusterLaw ν Q (φ j)) Q' → Q'.join = Q.join

/-- [kallenberg2021], Theorem 30.20 (ii): for every stationary point process `ξ` with finite
intensity, the generated process `(ξ_n)` tends to `0` in law, for the vague topology. -/
def IsVanishingCluster (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))), IsStationaryPointLaw Q → Q.join (Kallenberg.euclideanCube 1) < ∞ →
    TendstoInLawVague (fun _ μ ↦ μ) atTop (fun _ : Unit ↦ 0) (clusterLaw ν Q) (Measure.dirac ())

/-- [kallenberg2021], formulas (7) and (8) of Chapter 30: the integral `∫ P{χ_n B_x^r > 0} dx`,
where `χ_n` is a cluster of age `n` rooted at the origin. -/
noncomputable def clusterHitIntegral (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, clusterIterate ν n 0 {μ | 0 < μ (Metric.ball x r)}

/-- [kallenberg2021], formula (8) of Chapter 30: the number `L_r`, the limit of
`∫ P{χ_n B_x^r > 0} dx` as `n → ∞`. It is written as an infimum, and it is the limit by
`tendsto_clusterHitIntegral`. -/
noncomputable def clusterHitLimit (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) (r : ℝ) : ℝ≥0∞ :=
  ⨅ n, clusterHitIntegral ν n r

end Stability

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- [kallenberg2021], Lemma 30.23 and proof of Theorem 30.25: the truncation `χ^{r,k}` of a point
measure `χ`: only the points `x` such that `χ B_x^r ≤ k` are kept, where the point `x` itself is
counted. A ball of radius `r` whose center is not a point of `χ^{r,k}` can contain more than `k`
points of `χ^{r,k}`; the bound is `exists_sparsePart_ball_le`. -/
noncomputable def sparsePart {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (r : ℝ) (k : ℕ) (χ : Measure E) : Measure E :=
  χ.restrict {x | χ (Metric.ball x r) ≤ k}

end MeasureTheory.Measure

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace ProbabilityTheory

section PalmLaws

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- [kallenberg2021], before Lemma 30.24: for a point process `χ` of law `Q`, the joint Palm law of
the position `x` of a point of `χ` and of `χ` seen from this point:
`E ∫ 1{(x, θ_{-x} χ) ∈ ·} χ(dx)`. If `χ` is a cluster rooted at `0`, its root is seen at `-x` from
the point `x`. The mass is `E ‖χ‖`. Meant for a law `Q` on the measures on `ℝ^d` that are finite on
bounded sets, where the maps involved are measurable, see `lintegral_centeredPalmPair`; the same
holds for the three definitions below. -/
noncomputable def centeredPalmPair (Q : Measure (Measure E)) : Measure (E × Measure E) :=
  Q.bind fun μ ↦ μ.map fun x ↦ (x, μ.translate (-x))

/-- [kallenberg2021], before Lemma 30.24: the centered Palm law `E ∫ 1{θ_{-x} χ ∈ ·} χ(dx)` of a
point process `χ` of law `Q`. For `Q = 𝓛(χ_n)` it is the law of `η_n`. Meant for measures on `ℝ^d`
that are finite on bounded sets. -/
noncomputable def centeredPalmLaw (Q : Measure (Measure E)) : Measure (Measure E) := (centeredPalmPair Q).snd

/-- For the joint Palm measure in [kallenberg2021], Lemma 30.24, take a point process `χ` of law `Q`
and record the selected point `x` and the cluster viewed from `x` after removing that point. The
joint measure is `E ∫ 1{(x, θ_{-x} χ - δ_0) ∈ ·} χ(dx)`. This is meant for point measures on `ℝ^d`
that are finite on bounded sets. -/
noncomputable def reducedPalmPair (Q : Measure (Measure E)) : Measure (E × Measure E) :=
  (centeredPalmPair Q).map fun p ↦ (p.1, p.2 - Measure.dirac 0)

/-- [kallenberg2021], before Lemma 30.24: the reduced, centered Palm law
`E ∫ 1{θ_{-x} χ - δ_0 ∈ ·} χ(dx)` of a point process `χ` of law `Q`. For `Q = ν_n` the book writes
`ν_n^0`. Meant for point measures on `ℝ^d` that are finite on bounded sets. -/
noncomputable def reducedPalmLaw (Q : Measure (Measure E)) : Measure (Measure E) := (reducedPalmPair Q).snd

end PalmLaws

/-- [kallenberg2021], before Theorem 30.25: `(η_n)` is a Palm tree of the cluster kernel `ν`: an
almost surely increasing sequence, where `η_n` has the centered Palm law of the cluster `χ_n`. The
point at the origin is counted. Existence, with the random walk of the roots, is
`exists_isPalmTree_randomWalk`. -/
structure IsPalmTree {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))))
    (η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) : Prop where
  measurable : ∀ n, Measurable (η n)
  ae_monotone : ∀ᵐ ω ∂P, Monotone fun n ↦ η n ω
  hasLaw : ∀ n, HasLaw (η n) (centeredPalmLaw (clusterIterate ν n 0)) P

/-! ### Definitions: the Brownian branching tree -/

section BrownianTree

variable {Ω : Type*} {d : ℕ}

/-- [kallenberg2021], before Corollary 13.17: the position at time `t` of the individual `u`, in a
binary tree with life lengths `l`, started from one individual at `x₀`, when `u` moves along the
path `w u` during its life: the displacements of the strict ancestors of `u` during their lives are
added, then the displacement of `u` since its birth. Meant for `u` alive at time `t`. -/
noncomputable def branchPosition (x₀ : EuclideanSpace ℝ (Fin d)) (l : List Bool → ℝ) (w : List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)) (u : List Bool) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + ∑ k ∈ Finset.range u.length, w (u.take k) (l (u.take k)).toNNReal + w u ((t : ℝ) - birthTime l u).toNNReal

/-- [kallenberg2021], before Corollary 13.17: the random branching tree `ξ_t`: the point process of
the positions of the individuals alive at time `t`, for the tree with life lengths `L` and splitting
variables `D`, started from one individual at `x₀`, with the motions `W`. -/
noncomputable def branchingTree (x₀ : EuclideanSpace ℝ (Fin d)) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
    (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun v : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ↦ Measure.dirac (branchPosition x₀ (fun u ↦ L u ω) (fun u r ↦ W u r ω) v t)

/-- [kallenberg2021], before Corollary 13.17: the process `ζ_s^t` of the ancestors: the point
process of the positions at time `s` of the individuals alive at time `s` which have a descendant
alive at time `t`. The argument `t` comes first. -/
noncomputable def ancestralTree (x₀ : EuclideanSpace ℝ (Fin d)) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
    (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s t ↦ Measure.dirac (branchPosition x₀ (fun u ↦ L u ω) (fun u r ↦ W u r ω) v s)

/-- [kallenberg2021], Corollary 13.17 (ii): the part of `ξ_t` that descends from the individual `v`:
the positions of the descendants of `v` alive at time `t`. -/
noncomputable def descendantCluster (x₀ : EuclideanSpace ℝ (Fin d)) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
    (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (v : List Bool) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun v' : {v' | v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v'} ↦
    Measure.dirac (branchPosition x₀ (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)

variable {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 13.17: the motions of the individuals: independent Brownian
motions in `ℝ^d`, one for each label. All the paths are continuous, so that the positions at random
times are measurable. -/
structure IsBrownianMotionFamily (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  measurable : ∀ u t, Measurable (W u t)
  continuous : ∀ u ω, Continuous fun t ↦ W u t ω
  isBrownianVec : ∀ u, IsBrownianVec (W u) P
  iIndepFun : iIndepFun (fun u ω t ↦ W u t ω) P

/-- [kallenberg2021], before Corollary 13.17: the variables of a critical, unit rate Brownian
branching tree: those of a critical, unit rate binary splitting process, and independent Brownian
motions, independent of the splitting process. The tree is `branchingTree x₀ L D W`. -/
structure IsBrownianBranching (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool) (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    Prop where
  isCriticalSplitting : IsCriticalSplitting L D P
  isBrownianMotionFamily : IsBrownianMotionFamily W P
  indepFun : IndepFun (fun ω ↦ ((fun u ↦ L u ω), fun u ↦ D u ω)) (fun ω u t ↦ W u t ω) P

/-- [kallenberg2021], Theorem 13.16 (iii) and Corollary 13.17 (iii): the inverse
`a ↦ inf {s ≥ 0 ; ∫_0^s r ≥ a}` of the integral of a rate function `r` on `[0, ∞)`. Meant for
`r > 0` continuous with an infinite integral. -/
noncomputable def rateInverse (r : ℝ → ℝ) (a : ℝ) : ℝ := sInf {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v}

/-- [kallenberg2021], Theorem 13.16 (iii) and Corollary 13.17 (iii): the life lengths in a tree
without deaths where, at time `s`, every individual splits at rate `r s`. Here `e u` is the
exponential clock of `u`: an individual born at time `b` splits at the time `b'` with
`∫_b^{b'} r = e u`. The birth times are the images under `rateInverse r` of the birth times for the
life lengths `e`, see `birthTime_timeChangedLife`. -/
noncomputable def timeChangedLife (r : ℝ → ℝ) (e : List Bool → ℝ) (u : List Bool) : ℝ :=
  rateInverse r (birthTime e u + e u) - rateInverse r (birthTime e u)

/-- [kallenberg2021], Corollary 13.17 (iii): the variables of a Brownian Yule tree: independent
exponential clocks with rate `1`, and independent Brownian motions, independent of the clocks. The
Brownian Yule tree with rate function `r`, started from one individual at `x₀`, is
`branchingTree x₀ (fun u ω ↦ timeChangedLife r (fun v ↦ e v ω) u) (fun _ _ ↦ true) W`: every
individual splits into two, and none dies without children. -/
structure IsBrownianYule (e : List Bool → Ω → ℝ) (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  measurable_clock : ∀ u, Measurable (e u)
  hasLaw_clock : ∀ u, HasLaw (e u) (expMeasure 1) P
  iIndepFun_clock : iIndepFun e P
  isBrownianMotionFamily : IsBrownianMotionFamily W P
  indepFun : IndepFun (fun ω u ↦ e u ω) (fun ω u t ↦ W u t ω) P

/-- [kallenberg2021], Corollary 13.17: the number `p_h = (1 + h)⁻¹`, in `[0, 1]`: the probability
that a critical, unit rate binary splitting process survives up to time `h`. -/
noncomputable def splittingSurvivalProb (h : ℝ≥0) : I :=
  ⟨(1 + (h : ℝ))⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith [h.coe_nonneg])⟩

/-- [kallenberg2021], Corollary 13.17 (iii): the rate function `s ↦ (1 + t - s)⁻¹` on `[0, t]`,
continued by the constant `1` after `t`. -/
noncomputable def ancestralRate (t : ℝ≥0) (s : ℝ) : ℝ := (1 + (t : ℝ) - min s t)⁻¹

end BrownianTree

end ProbabilityTheory
