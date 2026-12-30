/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.LevyProcesses.ClockedSteps
public import Kallenberg.Internal.LevyProcesses.InitialOffset
public import Kallenberg.Internal.LevyProcesses.WalkLimit
public import Kallenberg.LevyProcesses.ProcessCoupling

/-! # Approximation of random walks in Poisson time by Lévy processes

[kallenberg2021], 16.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.17: approximation of random walks -/

section RandomWalks

/-- For [kallenberg2021], Corollary 16.17, let `X` be a Lévy process in `ℝᵈ` with almost surely
right-continuous paths with left limits. Let `S^0, S^1, …` be random walks in `ℝᵈ` started at `0`,
such that `S^n_{k_n} → X_1` in distribution for natural numbers `k_n → ∞`. For each `n`, let `N^n`
be a rate-one Poisson counting process independent of `S^n`. On an extension of the probability
space of `X`, there are processes `W^n` with the respective laws of `t ↦ S^n (N^n (k_n t))`, and
`sup_{0 ≤ s ≤ t} |W^n_s - X_s| → 0` in probability for every `t`. Each `W^n` has almost surely
right-continuous paths with left limits. The same Poisson process may be used for all `n` when the
walks are on a common space and each is independent of it. For a counterexample without the
condition that the walks start at `0`, see
`exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting`. -/
theorem exists_tendstoInMeasure_runningSup_of_isRandomWalk_comp_poissonCounting {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {S : ∀ n, ℕ → Ωn n → EuclideanSpace ℝ (Fin d)} {N : ∀ n, ℝ≥0 → Ωn n → ℕ} {k : ℕ → ℕ} (hX : IsLevyProcess X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hS : ∀ n, IsRandomWalk (S n) (Pn n)) (hk : Tendsto k atTop atTop)
    (hlim : TendstoInDistribution (fun n ↦ S n (k n)) atTop (X 1) Pn P) (hN : ∀ n, IsPoissonCounting (N n) 1 (Pn n))
    (hSN : ∀ n, IndepFun (fun ω j ↦ S n j ω) (fun ω t ↦ N n t ω) (Pn n)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N n (k n * t) ω) ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.LevyProcesses.exists_tendstoInMeasure_runningSup_of_isRandomWalk_comp_poissonCounting hX hcadlag hS hk hlim hN hSN

/-- A counterexample for [kallenberg2021], Corollary 16.17, without the condition that the random
walks start at `0`. In dimension `1`, let `X = 0` and `k_n = n`, and for `n ≥ 1` let `S^n` start at
`1` and have the constant steps `-1 / n`. Let `N` be a rate-one Poisson counting process independent
of the family of walks. Then `S^n_n = 0` for `n ≥ 1`, but every copy of `t ↦ S^n (N (n t))` is
almost surely `1` at time `0`. On any extension, the running suprema of the distances from `X`
therefore cannot converge to `0` in probability for every `t`. -/
theorem exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ), IsLevyProcess X P ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧
        (∀ n, ∃ μ ν, IsRandomWalkFrom (S n) μ ν P) ∧ TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
          IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
            ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
              (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                  ¬ ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.LevyProcesses.exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting

end RandomWalks

end Kallenberg
