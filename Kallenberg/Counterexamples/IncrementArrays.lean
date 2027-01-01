/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Counterexamples.IncrementArray
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.LimitTheorems.Attraction
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Compensator.Definitions
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Counterexamples on triangular arrays, characteristics, independent increments and convolution powers

[kallenberg2021], 6.13, 7.7, 16.8, 16.17 and 30.14.

* Each statement gives the example, the hypotheses that it satisfies, and the conclusion that fails
  for the reading described before it.
* In 6.13 variances and truncated second moments are in `[0, ∞]`; the variables are
  square-integrable, so that all of them are finite.
* In 16.17 the copies may live on any extension `π : Ω' → Ω` of the probability space of `X`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

universe u

namespace Kallenberg

/-! ### 6.13: the Lindeberg condition -/

/-- [kallenberg2021], Theorem 6.13, (i) does not imply (ii) if the variables in a row need not be
independent: let `Z` be standard normal and let `B_n` take the values `1` and `-1` with probability
`1 / (4 n)` each, and `0` otherwise; the `n`-th row has `n` entries `Z / n`, `n` entries `B_n` and
`n` entries `-B_n`. Its sum is `Z`, its variances have the sum `1 + 1 / n` and a maximum that tends
to `0`, but the sum in (ii) is at least `1` for every `ε < 1`. If the variables in each row are
independent, the two conditions are equivalent, see `Kallenberg.lindeberg_feller`. -/
theorem exists_tendstoInDistribution_gaussianReal_not_lindeberg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : Ω → ℝ) (m : ℕ → ℕ)
      (ξ : (n : ℕ) → Fin (m n) → Ω → ℝ), (∀ n j, Measurable (ξ n j)) ∧ (∀ n j, MemLp (ξ n j) 2 P) ∧ (∀ n j, ∫ ω, ξ n j ω ∂P = 0) ∧
        Tendsto (fun n ↦ ∑ j, evariance (ξ n j) P) atTop (𝓝 1) ∧ HasLaw Z (gaussianReal 0 1) P ∧ (∀ n ω, ∑ j, ξ n j ω = Z ω) ∧
          TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P ∧
            Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0) ∧
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ¬ Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P) atTop (𝓝 0) := by
  exact Internal.Counterexamples.IncrementArray.exists_tendstoInDistribution_gaussianReal_not_lindeberg

/-! ### 7.7: convergence of characteristics on the orthant -/

/-- [kallenberg2021], Theorem 7.7 (iii), with the cutoff `x ≤ h` read componentwise: the convergence
of the characteristics does not imply that of the laws. In dimension `2`, for `h = 1`, let `ξ_n`
have the characteristics `((1, 1), δ_(1 + 1 / n, 1))` and `ξ` the characteristics `(0, δ_(1, 1))`.
All the truncated drifts are `(1, 1)`, but the `ξ_n` converge in distribution to `(1, 1) + ξ`. The
other implication fails as well, see
`Kallenberg.not_tendstoIffOrthantCharacteristicsComponentwiseCutoff`. With the cutoff `|x| ≤ h` the
equivalence holds, see `Kallenberg.tendsto_iff_orthantCharacteristics`. -/
theorem exists_tendsto_componentwiseTruncDrift_not_tendsto :
    ∃ (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
      (T : ℕ → OrthantPair 2) (T₀ : OrthantPair 2),
      (∀ n, (T n).drift = !₂[1, 1] ∧ (T n).levy = Measure.dirac !₂[1 + 1 / ((n : ℝ) + 1), 1]) ∧
        (T₀.drift = 0 ∧ T₀.levy = Measure.dirac !₂[1, 1]) ∧
          (∀ n, HasOrthantCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin 2))) (T n)) ∧
            HasOrthantCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) T₀ ∧ T₀.levy {x | ‖x‖ = 1} = 0 ∧
              Tendsto (fun n ↦ (T n).componentwiseTruncDrift 1) atTop (𝓝 (T₀.componentwiseTruncDrift 1)) ∧
                TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy ∧ ¬ Tendsto μ atTop (𝓝 μ₀) := by
  exact Internal.Counterexamples.IncrementArray.exists_tendsto_componentwiseTruncDrift_not_tendsto

/-! ### 16.8: orthogonal jumps -/

/-- [kallenberg2021], Lemma 16.8, with the product `(ΔX) (ΔY)` of two vectors read as their inner
product, or coordinate by coordinate: the processes can be dependent even if neither has a fixed
jump. In dimension `2`, let `X = (N, 0)` and `Y = (0, N)` for a Poisson process `N` of rate `1`. If
instead almost surely `X` and `Y` never jump together, and at each fixed time one of them almost
surely does not jump, then they are independent, see
`Kallenberg.indepFun_iff_of_pathJump_eq_zero_or`. -/
theorem exists_inner_pathJump_eq_zero_and_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ IsPoissonCounting N 1 P ∧ (∀ t ω, X t ω = !₂[(N t ω : ℝ), 0]) ∧ (∀ t ω, Y t ω = !₂[0, (N t ω : ℝ)]) ∧
        (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧ HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω) ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
            (∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∧ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0) ∧
              (∀ᵐ ω ∂P, ∀ t, (∀ i, pathJump (fun s ↦ X s ω) t i * pathJump (fun s ↦ Y s ω) t i = 0) ∧
                ⟪pathJump (fun s ↦ X s ω) t, pathJump (fun s ↦ Y s ω) t⟫ = 0) ∧
                ¬ IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  exact Internal.Counterexamples.IncrementArray.exists_inner_pathJump_eq_zero_and_not_indepFun

/-! ### 16.17: approximation of random walks -/

/-- [kallenberg2021], Corollary 16.17, if a Lévy process is only required to have stationary,
independent increments, and to start at `0`: let `a` be an additive function with `a 1 = 0` and
`a √2 = 1`, let `X_t = a t`, let all the walks be `0`, and let `k_n = n`. Every copy is almost
surely `0` at time `√2`, where `X = 1`. Here `X` is not continuous in probability. If `X` is
continuous in probability with almost surely càdlàg paths, and both `X` and the random walks start
at `0`, the result holds, see
`Kallenberg.exists_tendstoInMeasure_runningSup_of_isRandomWalk_comp_poissonCounting`. -/
theorem exists_hasStationaryIncrements_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (a : ℝ≥0 → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ),
      (∀ s t, a (s + t) = a s + a t) ∧ a 1 = 0 ∧ a (NNReal.sqrt 2) = 1 ∧ (∀ t ω, X t ω = EuclideanSpace.single 0 (a t)) ∧
        (∀ n j ω, S n j ω = 0) ∧ (∀ ω, X 0 ω = 0) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
          ¬ IsContinuousInProbability X P ∧ (∀ n, IsRandomWalk (S n) P) ∧ TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
            IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
              ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
                (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                  (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                    ∃ t, ¬ TendstoInMeasure P' (fun n ↦ W n t) atTop (fun ω ↦ X t (π ω)) ∧
                      ¬ TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Internal.Counterexamples.IncrementArray.exists_hasStationaryIncrements_not_tendstoInMeasure_runningSup_comp_poissonCounting

/-- [kallenberg2021], Corollary 16.17, if a Lévy process may start anywhere, while the random walks
start at `0`: let `X = 1`, `k_n = n`, and let `S^n` have the constant steps `1 / n`, and `S^0 = 0`.
Then `S^n_n = 1` for `n ≥ 1`, but every copy is almost surely `0` at time `0`. Here `X` is
continuous in probability and has regular paths. If `X` starts at `0` as well, the result holds, see
`Kallenberg.exists_tendstoInMeasure_runningSup_of_isRandomWalk_comp_poissonCounting`. -/
theorem exists_isContinuousInProbability_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ), (∀ t ω, X t ω = EuclideanSpace.single 0 1) ∧
        (∀ n j ω, S n j ω = EuclideanSpace.single 0 ((j : ℝ) / n)) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
          IsContinuousInProbability X P ∧ (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ n, IsRandomWalk (S n) P) ∧
            TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
              IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
                ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
                  (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                    (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                      ∃ t, ¬ TendstoInMeasure P' (fun n ↦ W n t) atTop (fun ω ↦ X t (π ω)) ∧
                        ¬ TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Internal.Counterexamples.IncrementArray.exists_isContinuousInProbability_not_tendstoInMeasure_runningSup_comp_poissonCounting

/-! ### 30.14: convolution powers -/

/-- [kallenberg2021], Theorem 30.14 (i), if the proper subgroup need not be closed: the uniform law
on `{0, 1, √2}` is then of lattice type, whether "supported by" means that the set has full measure
or that it contains the topological support, since the subgroup generated by `1` and `√2` has both
properties, but its convolution powers are weakly asymptotically invariant. With proper closed
subgroups the equivalence holds, see
`Kallenberg.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice`. -/
theorem exists_support_subset_addSubgroup_and_isWeaklyAsymptoticallyInvariant_convPower :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (H : AddSubgroup (EuclideanSpace ℝ (Fin 1))),
      μ = (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (EuclideanSpace.single 0 √2)) ∧
        H = AddSubgroup.closure {EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} ∧ IsProbabilityMeasure μ ∧ H ≠ ⊤ ∧
          μ H = 1 ∧ μ.support ⊆ H ∧ Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop := by
  exact Internal.Counterexamples.IncrementArray.exists_support_subset_addSubgroup_and_isWeaklyAsymptoticallyInvariant_convPower

end Kallenberg
