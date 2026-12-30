/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.DvoretzkyInequality
public import Kallenberg.Internal.FunctionalConvergence.VectorWalkBrownianApproximation

/-! # Brownian approximation for vector random walks

[kallenberg2021], 22.19, 22.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 22.19: Dvoretzky's inequality -/

/-- [kallenberg2021], Lemma 22.19 (Dvoretzky): for a filtration `𝓕` on `ℕ` and events `A n ∈ 𝓕 n`,
`n ≥ 1`, `P (⋃_n A n) ≤ P {∑_n P(A n | 𝓕 (n - 1)) > ε} + ε`. The sum is in `[0, ∞]`. The book takes
`ε > 0`; the inequality also holds for `ε = 0`. -/
theorem measure_iUnion_le_measure_tsum_condLExp_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℕ m} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[𝓕 (n + 1)] (A (n + 1))) (ε : ℝ≥0∞) :
    P (⋃ n, A (n + 1)) ≤ P {ω | ε < ∑' n, P⁻[(A (n + 1)).indicator 1 | 𝓕 n] ω} + ε := by
  exact Kallenberg.Internal.FunctionalConvergence.measure_iUnion_le_measure_tsum_condLExp_add hA ε

/-! ### 22.20: approximation of random walks in `ℝ^d` -/

/-- [kallenberg2021], Theorem 22.20: let `X 0, X 1, …` be random walks in `ℝ^d` started at `0`, and
`m n → ∞` integers such that `X n (m n)` converges in distribution to `N(0, σ σᵀ)`, for a `d × d`
matrix `σ`. Let `Y^n_t = X n [m_n t]`. On one extension of the probability space there are Brownian
motions `B n` in `ℝ^d` such that `sup_{s ≤ t} |Y^n_s - σ B^n_s| → 0` in probability, for every `t`.
The matrix may be singular, and the walks need not be independent of each other. The start at `0`,
not written in the book, is needed: see `exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup`.
-/
theorem exists_isBrownianVec_tendstoInMeasure_runningSup_of_isRandomWalk {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, IsRandomWalk (X n) P) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (σ : Matrix (Fin d) (Fin d) ℝ)
    (hlim : TendstoInDistribution (fun n ↦ X n (m n)) atTop (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P)
      (multivariateGaussian 0 (σ * σ.transpose))) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianVec (B n) P') ∧
        ∀ t, TendstoInMeasure P' (fun n ω ↦
          runningSup (fun s ω ↦ X n ⌊m n * s⌋₊ (π ω) - Matrix.toEuclideanLin σ (B n s ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isBrownianVec_tendstoInMeasure_runningSup_of_isRandomWalk hX hm σ hlim

/-- Theorem 22.20 does not hold for random walks with an arbitrary start, which Chapter 12 allows.
In dimension `1`, let `X n` start at `1` and have the constant steps `-1 / n`, with `m n = n` and
`σ = 0`. Then `X n n` converges in distribution to `N(0, 0)`, but on no extension are there
processes `B n`, Brownian or not, with the asserted convergence. -/
theorem exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (σ : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ n, ∃ μ ν, IsRandomWalkFrom (X n) μ ν P) ∧
        TendstoInDistribution (fun n ↦ X n n) atTop (id : EuclideanSpace ℝ (Fin 1) → _) (fun _ ↦ P)
          (multivariateGaussian 0 (σ * σ.transpose)) ∧
          ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
            (B : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
              ¬ ∀ t, TendstoInMeasure P' (fun n ω ↦
                runningSup (fun s ω ↦ X n ⌊n * s⌋₊ (π ω) - Matrix.toEuclideanLin σ (B n s ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup

end Kallenberg

