/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.IdentDistrib
public import Kallenberg.Measure.Definitions
public import Kallenberg.Invariance.Groups
public import Kallenberg.Markov.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions

/-! # Definitions for ergodic theory

[kallenberg2021], 25.3, 25.5, 25.9, 25.10, 25.12, 25.13, 25.20.

The definitions use sequences indexed from `0`; the book's `ξ₁, ξ₂, …` are `ξ 0, ξ 1, …`. The flow
convention does not require `T 0` to be the identity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions: invariant σ-fields, flows, ergodic families -/

namespace MeasurableSpace

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Corollary 25.9: the invariant σ-field of a family of maps `T t`,
`t ∈ A`. It consists of the measurable sets `I` with `(T t)⁻¹ I = I` for every `t`. The first term
of the definition only matters if `A` is empty, see `measurableSet_jointInvariants_iff`. -/
@[instance_reducible]
def jointInvariants {A : Type*} (T : A → S → S) : MeasurableSpace S :=
  ‹MeasurableSpace S› ⊓ ⨅ t, invariants (T t)

/-- [kallenberg2021], before Lemma 25.3: the almost invariant σ-field `𝓘'` of a map `T`. It consists
of the sets `I` in the `μ`-completion of the σ-field of `S` for which the symmetric difference of
`T⁻¹ I` and `I` is `μ`-null. -/
@[instance_reducible]
def aeInvariants (T : S → S) (μ : Measure S) : MeasurableSpace S where
  MeasurableSet' s := NullMeasurableSet s μ ∧ T ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨nullMeasurableSet_empty, .rfl⟩
  measurableSet_compl _ hs := ⟨hs.1.compl, hs.2.compl⟩
  measurableSet_iUnion s hs := by
    refine ⟨.iUnion fun i ↦ (hs i).1, ?_⟩
    rw [Set.preimage_iUnion]
    exact .countable_iUnion fun i ↦ (hs i).2

/-- The almost invariant σ-field of a family of maps `T t`, `t ∈ A`: the sets `I` in the
`μ`-completion of the σ-field of `S` such that, for every `t`, the symmetric difference of
`(T t)⁻¹ I` and `I` is `μ`-null. The null set may depend on `t`. -/
@[instance_reducible]
def jointAEInvariants {A : Type*} (T : A → S → S) (μ : Measure S) : MeasurableSpace S where
  MeasurableSet' s := NullMeasurableSet s μ ∧ ∀ t, T t ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨nullMeasurableSet_empty, fun _ ↦ .rfl⟩
  measurableSet_compl _ hs := ⟨hs.1.compl, fun t ↦ (hs.2 t).compl⟩
  measurableSet_iUnion s hs := by
    refine ⟨.iUnion fun i ↦ (hs i).1, fun t ↦ ?_⟩
    rw [Set.preimage_iUnion]
    exact .countable_iUnion fun i ↦ (hs i).2 t

end MeasurableSpace

namespace MeasureTheory

/-- [kallenberg2021], before Corollary 25.9: a flow of maps `T t` of `S`, for `t` in a set `A` with
an addition, such as `ℝ₊`, `ℝ^d` or `ℕ`. It has the semigroup property `T (s + t) = T s ∘ T t`, and
`(x, t) ↦ T t x` is measurable on `S × A`. The book does not ask that `T 0` is the identity, and
this is not assumed. -/
structure IsMeasurableFlow {A S : Type*} [Add A] [MeasurableSpace A] [MeasurableSpace S] (T : A → S → S) : Prop where
  add : ∀ s t, T (s + t) = T s ∘ T t
  measurable_uncurry : Measurable fun p : S × A ↦ T p.2 p.1

/-- [kallenberg2021], before Lemma 25.5, for a family of maps `T t`, `t ∈ A`, such as a flow: every
`T t` preserves `μ`, and every measurable set `I` with `(T t)⁻¹ I = I` for all `t` is `μ`-null or
has a `μ`-null complement. For one map this is Mathlib's `Ergodic`, see `ergodicFamily_unit_iff`. -/
structure ErgodicFamily {A S : Type*} [MeasurableSpace S] (T : A → S → S) (μ : Measure S) : Prop where
  measurePreserving : ∀ t, MeasurePreserving (T t) μ μ
  measure_eq_zero_or : ∀ ⦃I : Set S⦄, MeasurableSet I → (∀ t, T t ⁻¹' I = I) → μ I = 0 ∨ μ Iᶜ = 0

/-- The integral in `[-∞, ∞]` of a function `f` with values in `[-∞, ∞]`, as the difference of the
integrals of its positive and negative parts. Meant for functions where one of the two is finite; if
both are infinite, the value is `-∞` and has no meaning. For the law of a real variable,
`Measure.extMean` is the same number. -/
noncomputable def extIntegral {Ω : Type*} {m : MeasurableSpace Ω} (f : Ω → EReal) (P : Measure Ω) : EReal :=
  ((∫⁻ ω, (f ω).toENNReal ∂P : ℝ≥0∞) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂P : ℝ≥0∞) : EReal)

end MeasureTheory

/-! ### Definitions: products of maps and of conditional expectations, maximal averages, sub-additive arrays
-/

/-- [kallenberg2021], Proposition 25.10 (ii) and before Theorem 25.12: the function
`x ↦ x (log₊ x)^m` on `[0, ∞]`, with `log₊ x = log (x ∨ 1)`. For `m = 0` it is `x ↦ x`. Meant for
`m ≥ 0`. The class `L log^m L` of `μ` consists of the measurable `f` for which the integral of
`mulLogPow m ‖f‖ₑ` is finite. -/
noncomputable def ENNReal.mulLogPow (m : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ := x * (ENNReal.log x).toENNReal ^ m

/-- [kallenberg2021], formula (3) of Chapter 25: the map `T_1^{k_1} ⋯ T_d^{k_d}`. The power of the
last map is applied first. The maps need not commute. -/
def Function.orderedIterate {S : Type*} {d : ℕ} (T : Fin d → S → S) (k : Fin d → ℕ) : S → S :=
  (List.ofFn fun i ↦ (T i)^[k i]).foldr (· ∘ ·) id

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], formula (3) of Chapter 25 and Corollary 25.13: the iterated conditional
expectation `E^{𝓖_1} ⋯ E^{𝓖_n} g` of a real variable `g`, for a list `[𝓖_1, …, 𝓖_n]` of σ-fields.
The last σ-field of the list is used first. -/
noncomputable def iteratedCondExp (P : Measure Ω) (L : List (MeasurableSpace Ω)) (g : Ω → ℝ) : Ω → ℝ :=
  L.foldr (fun 𝓖 h ↦ P[h | 𝓖]) g

/-- [kallenberg2021], before Proposition 25.10: `M = sup_{n ≥ 1} S_n / n` in `(-∞, ∞]`, where `S_n`
is the sum of the first `n` terms of the sequence. The term of index `n` is the book's term of index
`n + 1`. -/
noncomputable def supAverage (ξ : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  ⨆ n : ℕ, (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)

/-- [kallenberg2021], formulas (5) to (7) of Chapter 25: the hypotheses on the array `ξ j k`,
`0 ≤ j < k`, in Theorem 25.20. The values `ξ j k` with `k ≤ j` play no role. The inequality (7) is
only asked almost surely. -/
structure IsStationarySubadditiveArray (ξ : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Formula (5): `(ξ_{k,2k}, ξ_{2k,3k}, …)` has the law of `(ξ_{0,k}, ξ_{k,2k}, …)`. -/
  identDistrib_diagonal : ∀ k, 1 ≤ k →
    IdentDistrib (fun ω (j : ℕ) ↦ ξ ((j + 1) * k) ((j + 2) * k) ω) (fun ω (j : ℕ) ↦ ξ (j * k) ((j + 1) * k) ω) P P
  /-- Formula (6): `(ξ_{k,k+1}, ξ_{k,k+2}, …)` has the law of `(ξ_{0,1}, ξ_{0,2}, …)`. -/
  identDistrib_row : ∀ k, 1 ≤ k →
    IdentDistrib (fun ω (n : ℕ) ↦ ξ k (k + (n + 1)) ω) (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) P P
  /-- Formula (7): `ξ_{0,n} ≤ ξ_{0,m} + ξ_{m,n}`. -/
  ae_le_add : ∀ m n, 0 < m → m < n → ∀ᵐ ω ∂P, ξ 0 n ω ≤ ξ 0 m ω + ξ m n ω

end ProbabilityTheory
