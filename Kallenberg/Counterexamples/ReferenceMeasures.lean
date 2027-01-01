/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Counterexamples.ReferenceMeasure
public import Kallenberg.Measure.Definitions
public import Kallenberg.Process.LawsAndPaths
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Internal.Exchangeability.CountableCocountable

/-! # Counterexamples on reference measures, factorial measures, kernels, distribution functions and limits in probability

[kallenberg2021], 1.30, 2.20, 3.2, 4.25, 5.32 and 5.33.

* Each statement gives the example, the hypotheses that it satisfies, and the conclusion that fails
  for the reading described before it. The comments name the results that hold.
* `Cocountable ℝ` is the real line with the σ-field of the countable sets and their complements.
* `𝔠` is the cardinality of the continuum. Products of measurable spaces have the product σ-field.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Kallenberg.Internal.Exchangeability.CountableCocountable
open scoped Cardinal ENNReal Pointwise Topology

namespace Kallenberg

/-! ### 1.30: the two integrals for the density of a convolution -/

/-- [kallenberg2021], Lemma 1.30 (ii): the two integrals need not be equal at a given `s`, if the
invariant measure `λ` is not s-finite. In the plane let `C` be the arc `{(x, x²) : 0 ≤ x ≤ 1}` and
`λ` the sum of all the translates of the law of `(U, U²)`, for `U` uniform on `[0, 1]`, and let
`f = 1_{-C}` and `g = 1_C`. At `s = 0` the integrals are `λ C = 1` and `λ (-C) = 0`. They are equal
at every `s` if `λ` is s-finite, see `MeasureTheory.lintegral_sub_mul_eq_lintegral_mul_sub`. -/
theorem exists_isAddLeftInvariant_lintegral_sub_mul_ne_lintegral_mul_sub :
    ∃ (C : Set (ℝ × ℝ)) (lam : Measure (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ≥0∞), C = (fun x : ℝ ↦ (x, x ^ 2)) '' Icc 0 1 ∧
      lam = Measure.sum (fun v : ℝ × ℝ ↦ (volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ v + (x, x ^ 2)) ∧
      f = (-C).indicator 1 ∧ g = C.indicator 1 ∧ lam.IsAddLeftInvariant ∧ Measurable f ∧ Measurable g ∧
      lam.withDensity f = 0 ∧ IsProbabilityMeasure (lam.withDensity g) ∧
      ∫⁻ t, f (0 - t) * g t ∂lam = 1 ∧ ∫⁻ t, f t * g (0 - t) ∂lam = 0 := by
  exact Internal.Counterexamples.ReferenceMeasure.exists_isAddLeftInvariant_lintegral_sub_mul_ne_lintegral_mul_sub

/-! ### 2.20: factorial measures -/

/-- [kallenberg2021], Lemma 2.20: (iii), with the submeasures counted with their multiplicity, does
not imply (i). For `μ = 2 δ_a + δ_b` with `a ≠ b`, replace
`μ^(2) = 2 δ_(a,a) + 2 δ_(a,b) + 2 δ_(b,a)` by `2 δ_(a,a) + 4 δ_(a,b)`, and keep the other orders.
The identity (iii) determines the measures `μ^(n)` if they are symmetric, see
`MeasureTheory.Measure.eq_factorialOfAtoms_of_generating_identity`. -/
theorem exists_generating_identity_not_eq_factorialOfAtoms {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {a b : S} (hab : a ≠ b) :
    ∃ (σ : Fin 3 → S) (ν : ∀ n : ℕ, Measure (Fin n → S)), σ = ![a, a, b] ∧
      (∀ n, n ≠ 2 → ν n = Measure.factorialOfAtoms σ n) ∧
      ν 2 = (2 : ℝ≥0∞) • Measure.dirac ![a, a] + (4 : ℝ≥0∞) • Measure.dirac ![a, b] ∧
      (∀ f : Measure S → ℝ≥0∞, Measurable f →
        ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(ν n) =
          ∑' J : Finset (Fin 3), f (∑ i ∈ J, Measure.dirac (σ i))) ∧
      ν 2 ≠ Measure.factorialOfAtoms σ 2 := by
  exact Internal.Counterexamples.ReferenceMeasure.exists_generating_identity_not_eq_factorialOfAtoms hab

/-! ### 3.2: σ-finite kernels -/

/-- [kallenberg2021], Lemma 3.2 (iv): a sum of finite kernels `μ_n` need not be σ-finite, if
"mutually singular" means that the measures `μ_n(s, ·)` are mutually singular for each `s`. On the
real line with the σ-field of the countable sets and their complements, let `μ_n(s, ·)` be the unit
mass at `s + n`. The sum is σ-finite if the `μ_n` are supported by disjoint measurable subsets of
`S × T`, and every s-finite kernel that is σ-finite is such a sum, see
`ProbabilityTheory.Kernel.isJointlySigmaFinite_iff_exists_sum_disjoint_carriers`. -/
theorem exists_sum_mutuallySingular_not_isJointlySigmaFinite :
    ∃ κs : ℕ → Kernel (Cocountable ℝ) (Cocountable ℝ),
      (∀ n (x : ℝ), κs n (Cocountable.of ℝ x) = Measure.dirac (Cocountable.of ℝ (x + n))) ∧
      (∀ n, (κs n).IsPointwiseFinite) ∧ (∀ s m n, m ≠ n → κs m s ⟂ₘ κs n s) ∧
      IsSFiniteKernel (Kernel.sum κs) ∧ ¬ (Kernel.sum κs).IsJointlySigmaFinite := by
  exact Internal.Counterexamples.ReferenceMeasure.exists_sum_mutuallySingular_not_isJointlySigmaFinite

/-! ### 4.25: distribution functions -/

/-- [kallenberg2021], Theorem 4.25: if the sign of a vertex counts the coordinates at the upper
corner, then in odd dimension no function satisfies (ii), since the increments over large boxes tend
to `-1`. So (i) does not imply (ii), for the distribution function of any probability measure, while
(ii) implies (i) trivially. This sign is `(-1) ^ d` times the one of `MeasureTheory.boxIncrement`,
which counts the coordinates at the lower corner; with the latter, (i) and (ii) are equivalent in
every dimension, see `Kallenberg.distribution_function_iff`. -/
theorem not_exists_tendsto_neg_one_pow_mul_boxIncrement_nonneg {d : ℕ} (hd : Odd d) :
    ¬ ∃ F : (Fin d → ℝ) → ℝ, (∀ x, F x ∈ Icc 0 1) ∧
      (∀ x, ContinuousWithinAt F (Ici x) x) ∧
      (Tendsto F atTop (𝓝 1) ∧ ∀ k, Tendsto F (comap (fun x : Fin d → ℝ ↦ x k) atBot) (𝓝 0)) ∧
      ∀ x y : Fin d → ℝ, (∀ k, x k < y k) → 0 ≤ (-1) ^ d * boxIncrement F x y := by
  exact Internal.Counterexamples.ReferenceMeasure.not_exists_tendsto_neg_one_pow_mul_boxIncrement_nonneg hd

/-! ### 5.32 and 5.33: limits in probability -/

/-- For every σ-field on a set `S` with more points than the continuum, the diagonal of `S × S` is
not measurable for the product σ-field. This is used for [kallenberg2021], Proposition 5.32 and
Corollary 5.33. -/
theorem not_measurableSet_diagonal_of_continuum_lt {S : Type*} [MeasurableSpace S] (hS : 𝔠 < #S) : ¬ MeasurableSet (diagonal S) := by
  exact Internal.Counterexamples.ReferenceMeasure.not_measurableSet_diagonal_of_continuum_lt hS

universe w

/-- A counterexample for [kallenberg2021], Proposition 5.32, for a complete metric space `S` that is
not separable, with convergence in probability defined as in the separable case. Let `S` be discrete
with more points than the continuum, `U = S × S`, and let `f_n((x, y), μ)` be `x` for even `n` and
`y` for odd `n`. For constant `ξ` there is convergence exactly on the diagonal, which is not
measurable. The result holds for nonempty separable `S`, see `Kallenberg.representationOfLimits`. -/
theorem exists_completeSpace_not_representationOfLimits :
    ∃ (S : Type) (_ : MetricSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : CompleteSpace S)
      (f : ℕ → (S × S) × ProbabilityMeasure (S × S) → S) (hf : ∀ n, Measurable (f n)),
      (∀ x y : S, x ≠ y → dist x y = 1) ∧ 𝔠 < #S ∧
      (∀ n x y μ, f n ((x, y), μ) = if Even n then x else y) ∧
      ¬ RepresentationOfLimitsForArbitraryTarget.{0, 0, w} f hf := by
  exact Internal.Counterexamples.ReferenceMeasure.exists_completeSpace_not_representationOfLimits

/-- A counterexample for [kallenberg2021], Corollary 5.33, for a complete metric space `S` that is
not separable, on every probability space, with convergence in probability defined as in the
separable case. Let `S` be discrete with more points than the continuum, `T = S × S`, and let
`X^n_(x, y)` be the constant `x` for even `n` and `y` for odd `n`. There is convergence exactly on
the diagonal, which is not measurable. The result holds for nonempty separable `S`, see
`Kallenberg.strickerYor`. -/
theorem exists_completeSpace_not_strickerYor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (S : Type) (_ : MetricSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : CompleteSpace S)
      (X : ℕ → (S × S) × Ω → S) (hX : ∀ n, Measurable (X n)),
      (∀ x y : S, x ≠ y → dist x y = 1) ∧ 𝔠 < #S ∧
      (∀ n x y ω, X n ((x, y), ω) = if Even n then x else y) ∧
      ¬ StrickerYorForArbitraryTarget (P := P) X hX := by
  exact Internal.Counterexamples.ReferenceMeasure.exists_completeSpace_not_strickerYor P

end Kallenberg
