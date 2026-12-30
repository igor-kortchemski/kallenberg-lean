/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Kallenberg.LimitTheorems.Attraction
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions

/-! # Bienaymé processes: definitions

[kallenberg2021], 13.14 to 13.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 13.14: the one-step kernel of a Bienaymé process with offspring
law `ν`. It sends `m` to the law of the sum of `m` independent variables of law `ν`, that is to the
convolution power `ν^{*m}`, which is the Dirac mass at `0` for `m = 0`. Meant for a probability
measure `ν`. -/
noncomputable def bienaymeKernel (ν : Measure ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun m ↦ ν.convPower m

/-- Check of `bienaymeKernel`: it is a probability kernel. -/
instance isMarkovKernel_bienaymeKernel (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (bienaymeKernel ν) := by
  refine ⟨fun j ↦ ?_⟩
  change IsProbabilityMeasure (ν.convPower j)
  induction j with
  | zero => rw [Measure.convPower]; infer_instance
  | succ j ih => rw [Measure.convPower]; infer_instance

/-- [kallenberg2021], before Theorem 13.14: under `P`, the process `X` is a Bienaymé process with
offspring law `ν`, started at `1`. It is a time-homogeneous Markov chain on `ℕ` for the filtration
`𝓕`, with one-step kernel `bienaymeKernel ν`, and `X 0 = 1` almost surely. The measure `P` is the
book's `P_1`. -/
structure IsBienaymeProcess {Ω : Type*} {m : MeasurableSpace Ω} (X : ℕ → Ω → ℕ) (ν : Measure ℕ)
    (𝓕 : Filtration ℕ m) (P : Measure Ω) : Prop where
  hasTransitionKernels : HasTransitionKernels X 𝓕 (fun s t ↦ bienaymeKernel ν ^ (t - s)) P
  zero_ae : ∀ᵐ ω ∂P, X 0 ω = 1

/-- [kallenberg2021], before Theorem 13.14, in concrete form: the sizes of the generations when the
`k`-th individual of generation `n` has `ξ n k` children, `k = 0, 1, …`. So `X 0 = 1` and
`X (n + 1) = ∑_{k < X n} ξ n k`. -/
def bienaymeOfArray {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0, _ => 1
  | n + 1, ω => ∑ k ∈ Finset.range (bienaymeOfArray ξ n ω), ξ n k ω

/-- [kallenberg2021], Theorem 13.14 and Lemma 13.15: the generating function `s ↦ E s^X` of a
variable `X` with values in `ℕ`, with `0 ^ 0 = 1`. Meant for `s` in `[0, 1]`, where the integrand is
bounded. -/
noncomputable def pgf {Ω : Type*} {m : MeasurableSpace Ω} (X : Ω → ℕ) (P : Measure Ω) (s : ℝ) : ℝ :=
  ∫ ω, s ^ X ω ∂P

end ProbabilityTheory
