/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Instances.ENat
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions

/-! # Markov chains, visits and excursions: definitions

[kallenberg2021], 11.16 to 11.26.

A Markov chain is given by its one-step kernel `κ`, and `κ.pathKernel` gives its law on the
sequences for each initial state. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u

/-! ### Definitions: visits of a sequence to a state -/

namespace MeasureTheory

section Visits

variable {S : Type*}

/-- [kallenberg2021], before Lemma 11.16: the hitting time `τ_y`, the first `n ≥ 1` with `x n = y`,
equal to `∞` if there is none. The value at time `0` plays no role. -/
noncomputable def hitTime (y : S) : (ℕ → S) → ℕ∞ :=
  hittingAfter (fun (n : ℕ) (x : ℕ → S) ↦ x n) {y} 1

/-- [kallenberg2021], before Lemma 11.16: the time `τ_y^k` of the `k`-th visit to `y` after time
`0`, given by `τ_y^0 = 0` and `τ_y^{k+1} = τ_y^k + τ_y ∘ θ_{τ_y^k}`, equal to `∞` where `τ_y^k = ∞`.
-/
noncomputable def hitTimeIter (y : S) : ℕ → (ℕ → S) → ℕ∞
  | 0, _ => 0
  | k + 1, x => ENat.recTopCoe (C := fun _ ↦ ℕ∞) ⊤ (fun t : ℕ ↦ (t : ℕ∞) + hitTime y (shiftPath t x))
      (hitTimeIter y k x)

/-- [kallenberg2021], before Lemma 11.16: the occupation time `κ_y`, the number of `n ≥ 1` with
`x n = y`, finite or infinite. -/
noncomputable def occupation (y : S) (x : ℕ → S) : ℕ∞ := {n : ℕ | 1 ≤ n ∧ x n = y}.encard

/-- [kallenberg2021], before Lemma 11.19: the path `X^{τ_y}`, that is `x` stopped at its hitting
time of `y`. For a path started from `y` this is its first excursion from `y`, with the return to
`y` included. If `x` never visits `y` after time `0`, it is the whole path. -/
noncomputable def firstExcursion (y : S) (x : ℕ → S) : ℕ → S :=
  fun n ↦ stoppedProcess (fun (n : ℕ) (x : ℕ → S) ↦ x n) (hitTime y) n x

/-- [kallenberg2021], formula (16): for a sequence of paths `Y 0, Y 1, …`, the time
`τ_n = ∑_{k < n} inf {t > 0 ; Y k t = y}`, finite or infinite. -/
noncomputable def excursionStart (y : S) (Y : ℕ → ℕ → S) (n : ℕ) : ℕ∞ :=
  ∑ k ∈ Finset.range n, hitTime y (Y k)

end Visits

end MeasureTheory

/-! ### Definitions: path laws, recurrence, period, irreducibility, invariant distributions -/

namespace ProbabilityTheory.Kernel

section Chain

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 11.7, for discrete time: the kernel `x ↦ P_x` from `S` to the
path space `ℕ → S`, where `P_x` is the law of the chain with one-step kernel `κ` started from `x`.
It is Mathlib's Ionescu-Tulcea kernel, where the law of the next state is `κ` of the last one. Here
`S` is any measurable space. -/
noncomputable def pathKernel (κ : Kernel S S) [IsMarkovKernel κ] : Kernel S (ℕ → S) :=
  (traj (X := fun _ : ℕ ↦ S) (fun n ↦ κ.comap
      (fun x : (Finset.Iic n) → S ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) 0).comap
    (fun x _ ↦ x) (Measurable.of_eval fun _ ↦ measurable_id)

instance (κ : Kernel S S) [IsMarkovKernel κ] : IsMarkovKernel κ.pathKernel := by
  unfold pathKernel
  infer_instance

variable (κ : Kernel S S) [IsMarkovKernel κ]

/-- [kallenberg2021], before Lemma 11.16: the hitting probability `r_{xy} = P_x(τ_y < ∞)`, with
`τ_y ≥ 1`. -/
noncomputable def hitProb (x y : S) : ℝ≥0∞ := κ.pathKernel x {w | hitTime y w < ⊤}

/-- [kallenberg2021], after Lemma 11.16: a state `x` is recurrent if `r_{xx} = 1`. -/
def IsRecurrentState (x : S) : Prop := κ.hitProb x x = 1

/-- [kallenberg2021], after Lemma 11.16: a state `x` is transient if `r_{xx} < 1`. -/
def IsTransientState (x : S) : Prop := κ.hitProb x x < 1

omit [IsMarkovKernel κ] in
open scoped Classical in
/-- [kallenberg2021], before Lemma 11.18: the period `d_x` of a state `x`, the greatest common
divisor of the `n ≥ 1` with `p^n_{xx} > 0`. If there is no such `n`, the period is `∞`: this
convention, left open by the book, gives a meaning to the hypothesis `d < ∞` of 11.18. -/
noncomputable def period (x : S) : ℕ∞ :=
  if ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x} then (Nat.setGcd {n | 1 ≤ n ∧ 0 < (κ ^ n) x {x}} : ℕ∞) else ⊤

/-- [kallenberg2021], before Lemma 11.18: a state is aperiodic if its period is `1`. Such a state
can be revisited. -/
def IsAperiodicState (κ : Kernel S S) (x : S) : Prop := κ.period x = 1

/-- [kallenberg2021], before Proposition 11.20: the chain is irreducible if `r_{ij} > 0` for all
states `i`, `j`, the case `i = j` included. The times are at least `1`. Mathlib's
`Kernel.IsIrreducible` is relative to a measure and allows time `0`; see
`isIrreducibleChain_iff_isIrreducible_count`. -/
def IsIrreducibleChain : Prop := ∀ i j, 0 < κ.hitProb i j

/-- [kallenberg2021], Lemma 11.17 and Theorem 11.22: an invariant distribution of the chain is a
probability measure `ν` with `νκ = ν`. -/
structure IsInvariantDistribution (κ : Kernel S S) (ν : Measure S) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  invariant : κ.Invariant ν

/-- [kallenberg2021], before Theorem 11.26: the mean recurrence time `E_j τ_j`, finite or infinite.
-/
noncomputable def meanReturnTime (j : S) : ℝ≥0∞ := ∫⁻ w, (hitTime j w : ℝ≥0∞) ∂κ.pathKernel j

/-- [kallenberg2021], before Lemma 11.19: the excursion law `ν_x`, the law under `P_x` of the path
stopped at its first return to `x`. Meant for a measurable `{x}`. -/
noncomputable def excursionLaw (x : S) : Measure (ℕ → S) := (κ.pathKernel x).map (firstExcursion x)

end Chain

end ProbabilityTheory.Kernel
