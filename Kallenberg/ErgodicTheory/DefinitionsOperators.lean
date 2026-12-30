/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Data.EReal.Inv
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Invariance
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Definitions for operator ergodic theorems

[kallenberg2021], 26.1 to 26.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section Contractions

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- [kallenberg2021], before Lemma 26.1: a linear operator `T` on `L^p` is a positive
`L^p`-contraction if `f ≥ 0` implies `T f ≥ 0`, and `‖T f‖_p ≤ ‖f‖_p` for all `f` in `L^p`. -/
structure IsPositiveLpContraction (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Prop where
  nonneg : ∀ f, 0 ≤ f → 0 ≤ T f
  norm_le : ∀ f, ‖T f‖ ≤ ‖f‖

/-- [kallenberg2021], before Theorem 26.2: the maximal function `M f = sup_{n ≥ 1} A_n f`, where
`A_n f = (f + T f + ⋯ + T^{n-1} f) / n`. The supremum is taken in `EReal`, since it can be `∞`. The
index `n` of the definition is the book's `n - 1`. -/
noncomputable def maximalAverage (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (f : Lp ℝ p μ) (s : S) : EReal :=
  ⨆ n : ℕ, (((birkhoffAverage ℝ T id (n + 1) f : Lp ℝ p μ) s : ℝ) : EReal)

end Contractions

section Ratio

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-- [kallenberg2021], before Theorem 26.4: the infinite sum `S_∞ g = ∑_k T^k g`, for `g ≥ 0` in
`L¹`, with values in `[0, ∞]`. Meant for a positive operator `T` and `g ≥ 0`. -/
noncomputable def orbitSum (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (g : Lp ℝ 1 μ) (s : S) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((T^[k] g : Lp ℝ 1 μ) s)

/-- [kallenberg2021], before Lemma 26.6: the maximum `M_n h = S_1 h ∨ ⋯ ∨ S_n h`. It is written as a
supremum in `EReal`, equal to `-∞` for `n = 0`. -/
noncomputable def maximalPartialSum (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (n : ℕ) (h : Lp ℝ 1 μ) (s : S) : EReal :=
  ⨆ k ∈ Set.Icc 1 n, (((birkhoffSum T id k h : Lp ℝ 1 μ) s : ℝ) : EReal)

/-- [kallenberg2021], before Lemma 26.6: the filling operator `F h = T h⁺ - h⁻` on `L¹`. It is not
linear. -/
noncomputable def fillingOperator (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (h : Lp ℝ 1 μ) : Lp ℝ 1 μ := T h⁺ - h⁻

/-- [kallenberg2021], before Lemma 26.7: the relation `g ∈ 𝒯_1(f)`. There is a decomposition
`f = f₁ + f₂` with `f₁, f₂ ≥ 0` in `L¹`, such that `g = T f₁ + f₂`: the part `f₁` of `f` is moved by
`T`, and the part `f₂` stays. -/
def IsPartialTransfer (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f g : Lp ℝ 1 μ) : Prop :=
  ∃ f₁ f₂ : Lp ℝ 1 μ, 0 ≤ f₁ ∧ 0 ≤ f₂ ∧ f = f₁ + f₂ ∧ g = T f₁ + f₂

/-- [kallenberg2021], before Lemma 26.7: the class `𝒯_n(f)` of the functions obtained from `f` by
`n` partial transfers. The book starts at `n = 1`; here `𝒯_0(f) = {f}`. -/
def partialTransfers (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : ℕ → Lp ℝ 1 μ → Set (Lp ℝ 1 μ)
  | 0, f => {f}
  | n + 1, f => {g | ∃ h ∈ partialTransfers T n f, IsPartialTransfer T h g}

/-- [kallenberg2021], before Lemma 26.7: the filling functional `ψ_B f = sup {μ(g ; B) ; g ∈ 𝒯(f)}`,
for `f ≥ 0` in `L¹`, where `𝒯(f)` is the union of the classes `𝒯_n(f)`. The union includes `n = 0`,
which changes nothing since `f ∈ 𝒯_1(f)`. The value is in `[0, ∞]`; it is finite if `T` is a
positive contraction, see `fillingFunctional_le`. -/
noncomputable def fillingFunctional (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (B : Set S) (f : Lp ℝ 1 μ) : ℝ≥0∞ :=
  ⨆ g ∈ ⋃ n, partialTransfers T n f, ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ

end Ratio

end MeasureTheory
