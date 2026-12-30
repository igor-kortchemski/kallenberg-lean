/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Stopping
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.RandomWalk.Definitions

/-! # Simple walks, reflection and ladder times: definitions

[kallenberg2021], 12.9 to 12.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace ProbabilityTheory

/-- [kallenberg2021], after Theorem 12.9: a simple, symmetric random walk. The first step is `1` or
`-1` almost surely, and it has the same law as its opposite. The walk is real-valued; an
integer-valued walk is covered through its image in `ℝ`, see
`Kallenberg.isSimpleSymmetricWalk_intCast_iff`. -/
structure IsSimpleSymmetricWalk {Ω : Type*} {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    Prop where
  isRandomWalk : IsRandomWalk X P
  abs_eq_one : ∀ᵐ ω ∂P, |X 1 ω| = 1
  symmetric : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P

/-- [kallenberg2021], formula (3): the number `u_n = 2^{-2n} (2n choose n)`. That it is the
probability of a return to `0` at time `2n` is `Kallenberg.measureReal_eq_zero_eq_returnProb`. -/
noncomputable def returnProb (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (2 * n) * ((2 * n).choose n : ℝ)

end ProbabilityTheory

namespace MeasureTheory

/-- [kallenberg2021], Theorem 12.10: for a sequence `x`, the largest `k ≤ n` with `x (2k) = 0`. If
there is no such `k`, which is impossible when `x 0 = 0`, the value is `0`. -/
noncomputable def halfLastReturn {E : Type*} [Zero E] (x : ℕ → E) (n : ℕ) : ℕ :=
  sSup {k | k ≤ n ∧ x (2 * k) = 0}

/-- [kallenberg2021], Lemma 12.11: the process `X_{n ∧ τ} - (X n - X_{n ∧ τ})`, reflected at the
time `τ`. Where `τ = ⊤`, it is `X`. This is `ProbabilityTheory.reflectedProcess` for any linearly
ordered index set and any group. -/
noncomputable def reflectedAt {Ω ι E : Type*} [LinearOrder ι] [Nonempty ι] [AddCommGroup E] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) (n : ι) (ω : Ω) : E :=
  stoppedProcess X τ n ω - (X n ω - stoppedProcess X τ n ω)

/-- [kallenberg2021], Theorem 12.12: the maximum `M_n = max_{k ≤ n} x k` of the first terms of a
sequence. -/
noncomputable def runningMax (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one x

/-- [kallenberg2021], Theorem 12.12: the first index `k ≥ 0` with `x k = M_n`. The set of these
indices is never empty. -/
noncomputable def firstMaxTime (x : ℕ → ℝ) (n : ℕ) : ℕ := sInf {k | x k = runningMax x n}

section Ladder

variable {S : Type*}

/-- [kallenberg2021], formula (7) and the text after it: the ladder times of a sequence `x` for a
relation `r`. They are given by `T 0 = 0` and `T (n + 1) = inf {k > T n ; r (x (T n)) (x k)}`, an
infimum in `ℕ∞`, equal to `⊤` when the set is empty. Once `T n = ⊤`, all later times are `⊤`, since
no `k` is larger than `⊤`. The relations `<`, `≤`, `>`, `≥` give the strict ascending, weak
ascending, strict descending and weak descending ladder times. -/
noncomputable def ladderTime (r : S → S → Prop) (x : ℕ → S) : ℕ → ℕ∞
  | 0 => 0
  | n + 1 => ⨅ (k : ℕ) (_ : ladderTime r x n < k ∧ r (x (ladderTime r x n).toNat) (x k)), (k : ℕ∞)

variable {Ω : Type*}

/-- [kallenberg2021], formula (7): the (strict) ascending ladder times, written `τ_n` in the book.
-/
noncomputable abbrev strictAscTime (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ∞ :=
  ladderTime (· < ·) (fun k ↦ X k ω) n

/-- [kallenberg2021], after formula (7): the weak ascending ladder times, written `σ_n` in the book.
-/
noncomputable abbrev weakAscTime (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ∞ :=
  ladderTime (· ≤ ·) (fun k ↦ X k ω) n

/-- [kallenberg2021], after formula (7): the (strict) descending ladder times, written `τ_n⁻` in the
book. -/
noncomputable abbrev strictDescTime (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ∞ :=
  ladderTime (· > ·) (fun k ↦ X k ω) n

/-- [kallenberg2021], after formula (7): the weak descending ladder times, written `σ_n⁻` in the
book. -/
noncomputable abbrev weakDescTime (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ∞ :=
  ladderTime (· ≥ ·) (fun k ↦ X k ω) n

variable [MeasurableSpace S]

/-- [kallenberg2021], Lemma 12.13: the occupation measure of the ladder heights, the sum of the
Dirac masses at `x (T n)` over the `n ≥ 0` with `T n < ⊤`, where `T` is the sequence of ladder
times. The index `n = 0`, that is the mass at `x 0`, is included. -/
noncomputable def ladderOccupation (r : S → S → Prop) (x : ℕ → S) : Measure S :=
  Measure.sum fun n : {n : ℕ // ladderTime r x n < ⊤} ↦ Measure.dirac (x (ladderTime r x n).toNat)

/-- [kallenberg2021], Lemma 12.13: the occupation measure of the terms `x n`, `n < T`, the sum of
the Dirac masses at these terms. The index `n = 0` is included if `T > 0`. For `T = ⊤` it is the
occupation measure of the whole sequence. -/
noncomputable def occupationBefore (x : ℕ → S) (T : ℕ∞) : Measure S :=
  Measure.sum fun n : {n : ℕ // (n : ℕ∞) < T} ↦ Measure.dirac (x n)

end Ladder

end MeasureTheory

namespace Kallenberg

/-! ### 12.11: the reflection principle -/

section Reflection

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]

/- The hypotheses on the space of values hold for `ℝᵈ` (every `d`), `ℝ` and `ℤ`. -/
example (d : ℕ) : MeasurableAdd₂ (EuclideanSpace ℝ (Fin d)) ∧ MeasurableNeg (EuclideanSpace ℝ (Fin d)) :=
  ⟨inferInstance, inferInstance⟩

example : (MeasurableAdd₂ ℝ ∧ MeasurableNeg ℝ) ∧ MeasurableAdd₂ ℤ ∧ MeasurableNeg ℤ :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

end Reflection

end Kallenberg

