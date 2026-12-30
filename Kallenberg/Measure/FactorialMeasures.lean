/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsFactorialMeasure
public import Kallenberg.Internal.MeasuresAndKernels.FactorialRecursion
public import Kallenberg.Internal.MeasuresAndKernels.PointEnumerations
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Sub

/-! # The recursion for factorial measures and its converse

[kallenberg2021], 2.20. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Kallenberg

variable {S : Type*} [MeasurableSpace S]

/-! ### Checks of the definitions -/

/-- Check of `Measure.IsFinitePointMeasure`: in a Borel space, the finite sums of Dirac masses are
the measures whose values are nonnegative integers, that is, the bounded measures of the class `𝓝_S`
of [kallenberg2021], before Theorem 2.19. -/
theorem isFinitePointMeasure_iff_isFiniteIntegerValued [StandardBorelSpace S] (μ : Measure S) :
    μ.IsFinitePointMeasure ↔ μ.IsFiniteIntegerValued := by
  exact Kallenberg.Internal.MeasuresAndKernels.isFinitePointMeasure_iff_isFiniteIntegerValued μ

/-- For [kallenberg2021], Lemma 2.20 (i), let `σ` be any countable enumeration of atoms, with
repetitions allowed, and set `μ = ∑ i, δ_{σ i}`. The factorial measure `μ^(n)` is the sum of Dirac
masses at `(σ (i 1), …, σ (i n))` over the `n`-tuples of distinct indices. In particular the sum
depends only on `μ` and `n`. It is not needed that the index set be finite. -/
theorem factorialMeasure_sum_dirac {ι : Type*} [Countable ι] (σ : ι → S) (n : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure n = Measure.factorialOfAtoms σ n := by
  exact Kallenberg.Internal.MeasuresAndKernels.factorialMeasure_sum_dirac σ n

/-- [kallenberg2021], before Lemma 2.20, and check of `Measure.factorialMeasure`: if the points
`σ i` are distinct and the one-point sets of `S` are measurable, then the factorial measure `μ^(n)`
of `μ = ∑ i, δ_{σ i}` is the restriction of the product measure `μ^n` to the set of the `n`-tuples
with distinct components. There can be countably many points, and `μ` need not be finite on the
bounded sets of a given localization. The restricting set need not be measurable, but it agrees
almost everywhere, for the product measure, with a measurable subset of the countable product of the
ranges. -/
theorem factorialMeasure_sum_dirac_eq_restrict_pi [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) (n : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure n =
      (Measure.pi fun _ : Fin n ↦ Measure.sum fun i ↦ Measure.dirac (σ i)).restrict {x | Function.Injective x} := by
  exact Kallenberg.Internal.MeasuresAndKernels.factorialMeasure_sum_dirac_eq_restrict_pi hσ n

/-! ### 2.20 (ii): the recursion and its converse -/

/-- For the recursion in [kallenberg2021], Lemma 2.20, suppose `μ = ∑ i, δ_{σ i}` for a countable
index set. For `m, n ≥ 0` and a nonnegative measurable `f` on `S^(m+n)`,
`μ^(m+n) f = ∫ μ^(m)(ds) ∫ (μ - ∑ k, δ_{s k})^(n)(dt) f(s, t)`. The tuple in `f(s, t)` is the
concatenation of `s` and `t`. The inner measure is the factorial measure of `μ` after subtracting
the sum of the Dirac masses at the first `m` points, counted with multiplicity. Both integrals are
lower Lebesgue integrals. When singletons of `S` are measurable, the outer integrand is measurable.
On a general measurable space, it need not even be almost everywhere measurable. -/
theorem lintegral_factorialMeasure_add {ι : Type*} [Countable ι] {σ : ι → S} {μ : Measure S}
    (hμ : μ = Measure.sum fun i ↦ Measure.dirac (σ i)) (m n : ℕ) {f : (Fin (m + n) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ.factorialMeasure (m + n)) =
      ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂((μ - ∑ k, Measure.dirac (s k)).factorialMeasure n) ∂(μ.factorialMeasure m) := by
  exact Kallenberg.Internal.MeasuresAndKernels.lintegral_factorialMeasure_add hμ m n hf

/-- For the equivalence in [kallenberg2021], Lemma 2.20 (i) and (ii), let `G μ n` be a measure on
`S^n` for every measure `μ` on `S` and every `n ≥ 0`. The following conditions are equivalent. 1.
For every finite point measure `μ` and every `n`, `G μ n = μ^(n)`. 2. For every finite point measure
`μ`, `G μ 0` is unit mass at the empty tuple, `G μ 1` is the pushforward of `μ` under the one-tuple
map, and for all `m, n ≥ 0` and all nonnegative measurable `f` on `S^(m+n)`,
`∫ f d(G μ (m+n)) = ∫ (G μ m)(ds) ∫ (G (μ - ∑ k, δ_{s k}) n)(dt) f(s, t)`, where `f(s, t)` uses
tuple concatenation. 3. The same normalizations and the recursion for `n = 1` hold for every finite
point measure `μ`. All integrals are lower Lebesgue integrals. It is not needed that `G` be
measurable in `μ`. The equivalence concerns all finite point measures together, and each residual
measure `μ - ∑ k, δ_{s k}` is again a finite point measure. -/
theorem eq_factorialMeasure_tfae (G : Measure S → (n : ℕ) → Measure (Fin n → S)) :
    [∀ μ : Measure S, μ.IsFinitePointMeasure → ∀ n, G μ n = μ.factorialMeasure n,
      ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m n : ℕ) (f : (Fin (m + n) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + n)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) n) ∂(G μ m),
      ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m : ℕ) (f : (Fin (m + 1) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + 1)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) 1) ∂(G μ m)].TFAE := by
  exact Kallenberg.Internal.MeasuresAndKernels.eq_factorialMeasure_tfae G

end Kallenberg
