/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.Dichotomy
public import Kallenberg.Internal.ParticleSystems.GenerationTails
public import Kallenberg.Internal.ParticleSystems.HitCounts
public import Kallenberg.Internal.ParticleSystems.HitDecay
public import Kallenberg.Internal.ParticleSystems.InvariantField
public import Kallenberg.Internal.ParticleSystems.PoissonOrbit
public import Kallenberg.Internal.ParticleSystems.SparseBounds
public import Kallenberg.Internal.ParticleSystems.SparseCover
public import Kallenberg.Internal.ParticleSystems.StableMeans
public import Kallenberg.Internal.ParticleSystems.StepContinuity
public import Kallenberg.Internal.ParticleSystems.SumTail
public import Kallenberg.Internal.ParticleSystems.VanishingFields

/-! # Stable clusters: hitting integrals and sparse clusters

[kallenberg2021], 30.20 to 30.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace Kallenberg

/-! ### Checks: one generation, iterates, branching processes -/

section StationaryClusters

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-! ### 30.20: persistence or extinction -/

/-- [kallenberg2021], Theorem 30.20 (Matthes et al.), the dichotomy: a critical, invariant cluster
kernel `ν` on `ℝ^d` has one and only one of two properties. Either (i), for every stationary point
process `ξ` with finite intensity, every limit in law `η` of the generated process along a
subsequence satisfies `E η = E ξ`; or (ii), for every such `ξ`, the generated process tends to `0`
in law. The alternative is between two properties of `ν`, and not for each `ξ`: for `ξ = 0` both
conclusions hold. -/
theorem xor_isStableCluster_isVanishingCluster (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    Xor (IsStableCluster ν) (IsVanishingCluster ν) := by
  exact Kallenberg.Internal.ParticleSystems.xor_isStableCluster_isVanishingCluster hν hcrit hinv

/-- For [kallenberg2021], Theorem 30.20, (i) ⇔ (iii), a critical, invariant cluster kernel `ν` on
`ℝ^d` is stable if and only if, for every `c > 0`, there is a stationary point process of intensity
`c` whose first generation has the same law as the initial process. -/
theorem isStableCluster_iff_exists_clusterLaw_one_eq (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ c : ℝ≥0, 0 < c → ∃ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))),
      IsStationaryPointLaw Q ∧ Q.join (euclideanCube 1) = c ∧ clusterLaw ν Q 1 = Q := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_exists_clusterLaw_one_eq hν hcrit hinv

/-- [kallenberg2021], after Theorem 30.20: a critical, invariant cluster kernel is stable iff, for
every stationary point process with finite intensity and every bounded Borel set `B`, the variables
`ξ_n B` of the generated process are uniformly integrable. The uniform integrability is written by
the tails, since the generations are given by their laws. -/
theorem isStableCluster_iff_tendsto_iSup_lintegral (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))), IsStationaryPointLaw Q → Q.join (euclideanCube 1) < ∞ →
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun a : ℝ≥0 ↦ ⨆ n, ∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_tendsto_iSup_lintegral hν hcrit hinv

/-! ### 30.21 and 30.22: the hitting integrals -/

/-- [kallenberg2021], formula (7) of Chapter 30: let `ξ` be a stationary point process with finite
intensity `c`, and let `Z` be the counting measure, on the space of the measures, of the clusters of
age `n` rooted at the points of `ξ`: given `ξ`, they are independent, with laws
`clusterIterate ν n x`. The empty cluster can have an infinite multiplicity in `Z`. The sum of the
clusters is the generation `n`, see `clusterLaw_eq_bind_clusterStepKernel_clusterIterate`. The
number `κ_n^r` of these clusters that charge the ball `B_0^r` has the finite mean
`c ∫ P{χ_n B_x^r > 0} dx`. -/
theorem lintegral_hittingClusters_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsPointProcess ξ P)
    (hst : IsStationaryRandomMeasure ξ P) (hfin : P.bind ξ (euclideanCube 1) < ∞) {n : ℕ} {Z : Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hZ : HasCondDistrib Z ξ (transformKernel (clusterIterate ν n)) P) (r : ℝ) :
    ∫⁻ ω, Z ω {μ | 0 < μ (Metric.ball 0 r)} ∂P = P.bind ξ (euclideanCube 1) * clusterHitIntegral ν n r ∧ clusterHitIntegral ν n r < ∞ := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_hittingClusters_eq hν hcrit hinv hξ hst hfin hZ r

/-- [kallenberg2021], Lemma 30.21 (i): for a critical, invariant cluster kernel the integral
`∫ P{χ_n B_x^r > 0} dx` is non-increasing in `n`. It is the mean of `κ_n^r` for the intensity `1`,
see `lintegral_hittingClusters_eq`. -/
theorem antitone_clusterHitIntegral (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (r : ℝ) :
    Antitone fun n ↦ clusterHitIntegral ν n r := by
  exact Kallenberg.Internal.ParticleSystems.antitone_clusterHitIntegral hν hcrit hinv r

/-- Check of `clusterHitLimit`: it is the limit `L_r` of formula (8) of Chapter 30. -/
theorem tendsto_clusterHitIntegral (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (r : ℝ) :
    Tendsto (fun n ↦ clusterHitIntegral ν n r) atTop (𝓝 (clusterHitLimit ν r)) := by
  exact Kallenberg.Internal.ParticleSystems.tendsto_clusterHitIntegral hν hcrit hinv r

/-- [kallenberg2021], Lemma 30.21 (ii): the limit `L_r` is `0` for all `r > 0`, or positive for all
`r > 0`. -/
theorem clusterHitLimit_eq_zero_or_pos (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    (∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0) ∨ ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r := by
  exact Kallenberg.Internal.ParticleSystems.clusterHitLimit_eq_zero_or_pos hν hcrit hinv

/-- [kallenberg2021], Lemma 30.21, for the numbers `κ_n^r` themselves: let `ξ` be a stationary point
process with finite intensity, and let `κ_n^r` be the number of the clusters of age `n`, rooted at
the points of `ξ`, that charge the ball `B_0^r`. Then (i) `E κ_n^r` is non-increasing in `n`, and
(ii) its limit is `0` for all `r > 0`, or positive for all `r > 0`. -/
theorem antitone_lintegral_hittingClusters {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsPointProcess ξ P)
    (hst : IsStationaryRandomMeasure ξ P) (hfin : P.bind ξ (euclideanCube 1) < ∞) {Z : ℕ → Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hZ : ∀ n, HasCondDistrib (Z n) ξ (transformKernel (clusterIterate ν n)) P) :
    (∀ r : ℝ, Antitone fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) ∧
      ((∀ r : ℝ, 0 < r → Tendsto (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) atTop (𝓝 0)) ∨
        ∀ r : ℝ, 0 < r → ∃ l : ℝ≥0∞, 0 < l ∧ Tendsto (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) atTop (𝓝 l)) := by
  exact Kallenberg.Internal.ParticleSystems.antitone_lintegral_hittingClusters hν hcrit hinv hξ hst hfin hZ

/-- [kallenberg2021], Lemma 30.22 (Matthes et al.): a critical, invariant cluster kernel on `ℝ^d` is
stable iff `L_r > 0` for every `r > 0`. The book first proves this with property (iii) of Theorem
30.20 in the place of stability; the two agree by `isStableCluster_iff_exists_clusterLaw_one_eq`. -/
theorem isStableCluster_iff_clusterHitLimit_pos (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv

/-- [kallenberg2021], proof of Theorem 30.20: property (ii) of this theorem holds iff `L_r = 0` for
every `r > 0`. -/
theorem isVanishingCluster_iff_clusterHitLimit_eq_zero (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsVanishingCluster ν ↔ ∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0 := by
  exact Kallenberg.Internal.ParticleSystems.isVanishingCluster_iff_clusterHitLimit_eq_zero hν hcrit hinv

/-! ### 30.23: truncated clusters -/

/-- Check of `sparsePart`: there is a constant `C`, which depends only on `d`, such that every ball
of radius `r` contains at most `C k` points of `χ^{r,k}`. -/
theorem exists_sparsePart_ball_le (d : ℕ) :
    ∃ C : ℕ, ∀ (χ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      χ.sparsePart r k (Metric.ball x r) ≤ C * k := by
  exact Kallenberg.Internal.ParticleSystems.exists_sparsePart_ball_le d

/-- A counterexample for the reading of the sparse-part bound in [kallenberg2021], proof of Theorem
30.20, with constant `1` in `exists_sparsePart_ball_le`. For the finite point measure on the two
points `-3/4` and `3/4` on the line, `r = 1` and `k = 1` keep both points, and the ball `B_0^1`
contains both. -/
theorem exists_one_lt_sparsePart_ball :
    ∃ χ : Measure (EuclideanSpace ℝ (Fin 1)), IsFiniteMeasure χ ∧ χ.IsPointMeasure ∧ (1 : ℝ≥0∞) < χ.sparsePart 1 1 (Metric.ball 0 1) := by
  exact Kallenberg.Internal.ParticleSystems.exists_one_lt_sparsePart_ball

/-- [kallenberg2021], Lemma 30.23 (i) (Matthes et al.): for a critical and invariant cluster kernel
`ν` on `ℝ^d` and any radius `r > 0`, stability of `ν` is equivalent to
`inf_{n ≥ 1} E ‖χ_n^{r,k}‖ → 1` as `k → ∞`. -/
theorem isStableCluster_iff_tendsto_iInf_sparsePart (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {r : ℝ} (hr : 0 < r) :
    IsStableCluster ν ↔
      Tendsto (fun k : ℕ ↦ ⨅ n : ℕ, ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) atTop (𝓝 1) := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_tendsto_iInf_sparsePart hν hcrit hinv hr

/-- [kallenberg2021], Lemma 30.23 (ii) (Matthes et al.): for a critical and invariant cluster kernel
`ν` on `ℝ^d` and any radius `r > 0`, instability of `ν` is equivalent to `E ‖χ_n^{r,k}‖ → 0` as
`n → ∞`, for every `k`. -/
theorem not_isStableCluster_iff_tendsto_sparsePart (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {r : ℝ} (hr : 0 < r) :
    ¬ IsStableCluster ν ↔ ∀ k : ℕ, Tendsto (fun n ↦ ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ParticleSystems.not_isStableCluster_iff_tendsto_sparsePart hν hcrit hinv hr

end StationaryClusters

end Kallenberg
