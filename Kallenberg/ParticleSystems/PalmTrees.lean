/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PairIteration
public import Kallenberg.Internal.ParticleSystems.PairRecursion
public import Kallenberg.Internal.ParticleSystems.PalmCenter
public import Kallenberg.Internal.ParticleSystems.PalmCriteria
public import Kallenberg.Internal.ParticleSystems.PalmLimits
public import Kallenberg.Internal.ParticleSystems.SelectedFamily
public import Kallenberg.Internal.ParticleSystems.ShiftWitness
public import Kallenberg.Internal.ParticleSystems.SpineBlocks
public import Kallenberg.Internal.ParticleSystems.SpinePermutations
public import Kallenberg.Internal.ParticleSystems.SpineWalk

/-! # Palm trees of cluster processes

[kallenberg2021], 30.24, 30.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace Kallenberg

/-! ### 30.24: the recursion for the reduced Palm laws -/

section Palm

variable {d : ℕ}

/-- Check of `centeredPalmPair` and `centeredPalmLaw`, [kallenberg2021], before Lemma 30.24:
`E f(η) = E ∫ f(θ_{-x} χ) χ(dx)`, and the same with the position `x`. -/
theorem lintegral_centeredPalmPair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f)
    {g : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, f p ∂centeredPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x)) ∂μ ∂Q ∧
      ∫⁻ μ, g μ ∂centeredPalmLaw Q = ∫⁻ μ, ∫⁻ x, g (μ.translate (-x)) ∂μ ∂Q := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_centeredPalmPair hQ hf hg

/-- Check of `reducedPalmPair`: the selected point is removed, `E ∫ f(x, θ_{-x} χ - δ_0) χ(dx)`; the
position of the selected point has the law `E χ`; and the reduced cluster with the point at the
origin added has the law of the centered cluster. -/
theorem lintegral_reducedPalmPair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂reducedPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x) - Measure.dirac 0) ∂μ ∂Q ∧ (reducedPalmPair Q).fst = Q.join ∧
      (reducedPalmLaw Q).map (fun μ ↦ μ + Measure.dirac 0) = centeredPalmLaw Q := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_reducedPalmPair hQ hf

/-- In the setting of the proof of Lemma 30.24 of [kallenberg2021], the total mass of a reduced Palm
cluster has the size-biased law of the original total mass with one point removed. If `Q` is carried
by boundedly finite point measures, then the reduced Palm measure of configurations of total mass
`k` is `(k + 1)` times the `Q`-measure of configurations of total mass `k + 1`. In particular, if
`χ` is almost surely finite with `E ‖χ‖ = 1` and `η` is its centered Palm cluster, then
`P{‖η - δ_0‖ = k} = (k + 1) P{‖χ‖ = k + 1}`. For `0 < s < 1`, the generating function of `‖η - δ_0‖`
is `E ‖χ‖ s^{‖χ‖ - 1} = f'(s)`, where `f` is the generating function of `‖χ‖`. -/
theorem reducedPalmLaw_size_eq {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) (k : ℕ) :
    reducedPalmLaw Q {μ | μ Set.univ = k} = (k + 1 : ℝ≥0∞) * Q {μ | μ Set.univ = (k + 1 : ℝ≥0∞)} := by
  exact Kallenberg.Internal.ParticleSystems.reducedPalmLaw_size_eq hQ k

/-- In the setting of formula (9) in Chapter 30 of [kallenberg2021], let `Q` be an s-finite measure
carried by finite point measures, and replace the points independently using a shift-invariant
cluster kernel `κ` with almost surely finite clusters. Start with the product of `reducedPalmPair Q`
and `reducedPalmPair (κ 0)`. Write their pairs as `(x, α)` and `(w, β)`, where `α` is the reduced
original process seen from `x`, `w` is the selected cluster point relative to its root, and `β` is
the reduced cluster seen from that point. Replace the points of `α` independently using `κ` to
obtain `ζ`, then take the pair `(x + w, θ_{-w} ζ + β)`. The resulting measure is the reduced Palm
pair measure of the combined process. If the two input pair measures are normalized, they give
independent pairs. -/
theorem reducedPalmPair_bind_clusterStepKernel {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, IsFiniteMeasure μ ∧ μ.IsPointMeasure) {κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hκ : IsClusterKernel κ)
    (hfin : ∀ s, ∀ᵐ μ ∂κ s, IsFiniteMeasure μ) (hinv : IsShiftInvariantCluster κ) :
    reducedPalmPair (Q.bind (clusterStepKernel κ)) =
      ((reducedPalmPair Q).prod (reducedPalmPair (κ 0))).bind fun p ↦
        (clusterStepKernel κ p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2) := by
  exact Kallenberg.Internal.ParticleSystems.reducedPalmPair_bind_clusterStepKernel hQ hκ hfin hinv

/-- [kallenberg2021], Lemma 30.24. Let `ν_n = 𝓛(χ_n)` be the cluster laws at the origin of a
critical, shift-invariant cluster kernel. Let `Y` have law `ν_m^0 ∘ ν_n`, obtained by replacing the
points of the reduced Palm cluster of age `m` by independent clusters of age `n`. Independently of
`Y`, let `(V, Z)` have the reduced Palm pair law of the cluster of age `n`, with `V` the position of
the selected point and `Z` the reduced cluster seen from it. Then `θ_{-V} Y + Z` has law
`ν_{m+n}^0`. For an example where the shift changes the law, see `exists_reducedPalmLaw_ne_conv`. -/
theorem reducedPalmLaw_clusterIterate_add {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (m n : ℕ) :
    reducedPalmLaw (clusterIterate ν (m + n) 0) =
      (((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))).prod (reducedPalmPair (clusterIterate ν n 0))).map
        fun p ↦ p.1.translate (-p.2.1) + p.2.2 := by
  exact Kallenberg.Internal.ParticleSystems.reducedPalmLaw_clusterIterate_add hν hcrit hinv m n

/-- The reduced Palm pair laws `Q_n` for [kallenberg2021], Lemma 30.24, satisfy the following
recursion for a critical, shift-invariant cluster kernel. Take independent pairs `(x, α)` and
`(w, β)` with laws `Q_m` and `Q_n`, each consisting of the position of a selected point and the
reduced cluster seen from it. Given the pairs, replace the points of `α` by independent clusters of
age `n` to obtain `ζ`. Then `(x + w, θ_{-w} ζ + β)` has law `Q_{m+n}`. This recursion can be
iterated to construct the Palm tree. -/
theorem reducedPalmPair_clusterIterate_add {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (m n : ℕ) :
    reducedPalmPair (clusterIterate ν (m + n) 0) =
      ((reducedPalmPair (clusterIterate ν m 0)).prod (reducedPalmPair (clusterIterate ν n 0))).bind fun p ↦
        (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2) := by
  exact Kallenberg.Internal.ParticleSystems.reducedPalmPair_clusterIterate_add hν hcrit hinv m n

/-- A counterexample for the reading of [kallenberg2021], Lemma 30.24, in which the convolution uses
no shift by the selected point. On the line, let a particle at `s` have no child, or two children at
`s` and `s + 1`, with probability `1/2` each. This cluster kernel is critical and shift invariant.
For `m = n = 1`, the mean mass at `-2` is `1/8` for `ν_2^0` and `0` for `(ν_1^0 ∘ ν_1) ∗ ν_1^0`,
where `∗` is convolution under addition of measures. Thus the two laws differ. -/
theorem exists_reducedPalmLaw_ne_conv :
    ∃ ν : Kernel (EuclideanSpace ℝ (Fin 1)) (Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ s, ν s = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (Measure.dirac s + Measure.dirac (s + EuclideanSpace.single 0 1))) ∧
      IsClusterKernel ν ∧ IsCriticalCluster ν ∧ IsShiftInvariantCluster ν ∧
      ∫⁻ μ, μ {EuclideanSpace.single 0 (-2)} ∂reducedPalmLaw (clusterIterate ν (1 + 1) 0) = 8⁻¹ ∧
      ∫⁻ μ, μ {EuclideanSpace.single 0 (-2)} ∂((reducedPalmLaw (clusterIterate ν 1 0)).bind (clusterStepKernel (clusterIterate ν 1)) ∗
        reducedPalmLaw (clusterIterate ν 1 0)) = 0 ∧
      reducedPalmLaw (clusterIterate ν (1 + 1) 0) ≠
        (reducedPalmLaw (clusterIterate ν 1 0)).bind (clusterStepKernel (clusterIterate ν 1)) ∗ reducedPalmLaw (clusterIterate ν 1 0) := by
  exact Kallenberg.Internal.ParticleSystems.exists_reducedPalmLaw_ne_conv

/-! ### 30.25: the Palm tree -/

/-- In the setting before Theorem 30.25 of [kallenberg2021], a critical, shift-invariant cluster
kernel `ν` has a Palm tree `(η_n)` constructed along a random walk `S` starting at `0` with step law
`ρ = E χ`, the mean cluster measure at `0`. The pair `(S_n, η_n)` has the joint Palm law of the
cluster `χ_n` seen from the selected point. Here `S_n` is the displacement of that point from the
root, so the root is at `-S_n`. There are measurable measure-valued increments `D_n` such that
`η_{n+1} = η_n + D_n` for every outcome. The pair `(S_{n+1}, D_n)` is conditionally independent of
the history `(S_j, η_j)`, `j ≤ n`, given `S_n`. -/
theorem exists_isPalmTree_randomWalk {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η D : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (S n)) ∧ (∀ n, Measurable (D n)) ∧ IsPalmTree ν η P ∧
      IsRandomWalkFrom S (ν 0).join (Measure.dirac 0) P ∧ (∀ n, HasLaw (fun ω ↦ (S n ω, η n ω)) (centeredPalmPair (clusterIterate ν n 0)) P) ∧
      (∀ n ω, η (n + 1) ω = η n ω + D n ω) ∧
      ∀ n, CondIndepField (MeasurableSpace.comap (S n) inferInstance)
        (⨆ j ≤ n, MeasurableSpace.comap (fun ω ↦ (S j ω, η j ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ (S (n + 1) ω, D n ω)) inferInstance) P := by
  exact Kallenberg.Internal.ParticleSystems.exists_isPalmTree_randomWalk hν hcrit hinv

/-- [kallenberg2021], proof of Theorem 30.25: the mean size of the truncated cluster, read on the
Palm tree: `E ‖χ_n^{r,k}‖ = P{η_n B_0^r ≤ k}`. This is a check of `sparsePart` and of
`centeredPalmLaw`: in both the selected point is counted. -/
theorem lintegral_sparsePart_eq_measure_ball_le {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) (r : ℝ) (k : ℕ) :
    ∫⁻ χ, χ.sparsePart r k Set.univ ∂Q = centeredPalmLaw Q {μ | μ (Metric.ball 0 r) ≤ k} := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_sparsePart_eq_measure_ball_le hQ r k

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 30.25 (i): let `ν` be a critical, invariant cluster kernel on `ℝ^d`
with a Palm tree `(η_n)`, and `r > 0`. Then `ν` is stable iff `sup_n η_n B_0^r < ∞` almost surely.
The sequence `(η_n)` is any increasing sequence with the Palm laws of the clusters, on any
probability space; that `P` is a probability measure follows from the laws. -/
theorem isStableCluster_iff_ae_iSup_lt_top {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (hη : IsPalmTree ν η P) {r : ℝ}
    (hr : 0 < r) : IsStableCluster ν ↔ ∀ᵐ ω ∂P, ⨆ n, η n ω (Metric.ball 0 r) < ∞ := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_ae_iSup_lt_top hν hcrit hinv hη hr

/-- [kallenberg2021], Theorem 30.25 (ii): in the situation of `isStableCluster_iff_ae_iSup_lt_top`,
`ν` is unstable iff `η_n B_0^r → ∞` almost surely. -/
theorem not_isStableCluster_iff_ae_tendsto_top {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (hη : IsPalmTree ν η P) {r : ℝ}
    (hr : 0 < r) : ¬ IsStableCluster ν ↔ ∀ᵐ ω ∂P, Tendsto (fun n ↦ η n ω (Metric.ball 0 r)) atTop (𝓝 ∞) := by
  exact Kallenberg.Internal.ParticleSystems.not_isStableCluster_iff_ae_tendsto_top hν hcrit hinv hη hr

end Palm

end Kallenberg
