/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Counterexamples.AverageRotation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Kallenberg.Exchangeability.DefinitionsProcess

/-! # Counterexamples on averages of varying functions and on rotatable processes

[kallenberg2021], 25.8 (ii) and 27.15.

* In 25.8 the map and the random element are the identity, and the limit is `f = 0`. The averages do
  not converge to any function. The limits in `m, k` and in `m, n` are joint limits.
* In 27.15 the representations may live on any extension `π : Ω' → Ω` of the probability space of
  `X`. In the examples for the last assertion the family `σ ζ` or `σ B` is not rotatable, since one
  of its coordinates is nonnegative and not `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 25.8: averages of varying functions -/

/-- A counterexample for [kallenberg2021], Corollary 25.8 (ii), for `p = 1` and for every other `p`,
without the integrable envelope of part (i): on a space with one point let `f_{m,0} = m`, and
`f_{m,k} = 0` for `k ≥ 1`. The functions tend to `0` as `m, k → ∞`, but the averages are `m / n`.
For `p = 1` the result holds with this envelope, and for finite `p` it holds if
`sup_m ‖f_{m,k}‖_p < ∞` for every `k`, see
`Kallenberg.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants`. -/
theorem exists_tendsto_eLpNorm_dirac_forall_not_tendsto_eLpNorm_average_sub :
    ∃ F : ℕ → ℕ → Unit → ℝ, (∀ m, F m 0 = fun _ ↦ (m : ℝ)) ∧ (∀ m k, k ≠ 0 → F m k = 0) ∧
      (∀ x, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → (∀ m k, MemLp (F m k) p (Measure.dirac ())) ∧
        Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) p (Measure.dirac ())) (atTop ×ˢ atTop) (𝓝 0) ∧
        ∀ g : Unit → ℝ, ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x) - g x) p
          (Measure.dirac ())) (atTop ×ˢ atTop) (𝓝 0) := by
  exact Internal.Counterexamples.AverageRotation.exists_tendsto_eLpNorm_dirac_forall_not_tendsto_eLpNorm_average_sub

/-- A counterexample for [kallenberg2021], Corollary 25.8 (ii), for every `p > 1`, also with the
integrable envelope of part (i), and one example serves all `p`: on `(0, 1)` with Lebesgue measure
let `f_{m,0} = 2^m (m + 1)⁻² 1_{(0, 2⁻ᵐ)}`, and `f_{m,k} = 0` for `k ≥ 1`. The norms in `L¹` of the
`f_{m,0}` are `(m + 1)⁻²`, with a finite sum, but the norms in `L^p` tend to `∞`, and so do those of
the averages as `m → ∞`, for every fixed `n ≥ 1`. For finite `p` the result holds if
`sup_m ‖f_{m,k}‖_p < ∞` for every `k`, see
`Kallenberg.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants`. -/
theorem exists_lintegral_iSup_lt_top_forall_not_tendsto_eLpNorm_average_sub :
    ∃ F : ℕ → ℕ → ℝ → ℝ, (∀ m, F m 0 = (Set.Ioo (0 : ℝ) (2⁻¹ ^ m)).indicator fun _ ↦ 2 ^ m / ((m : ℝ) + 1) ^ 2) ∧
      (∀ m k, k ≠ 0 → F m k = 0) ∧ (∀ m k, Measurable (F m k)) ∧
      (∀ x, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ)) < ∞ ∧
      ∀ p : ℝ≥0∞, 1 < p → (∀ m k, MemLp (F m k) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
        Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) ∧
        ∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
          ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x) - g x) p
            (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) := by
  exact Internal.Counterexamples.AverageRotation.exists_lintegral_iSup_lt_top_forall_not_tendsto_eLpNorm_average_sub

/-! ### 27.15: rotatable processes -/

section Rotatable

variable {d : ℕ} [NeZero d]

/-- A counterexample for [kallenberg2021], Proposition 27.15 (ii) on `ℝ≥0`, when the equality must
hold almost surely for all times at once, in every dimension `d ≥ 1`: let `U` be uniform on
`[0, 1]`, and let `X` have the value `(1, …, 1)` at the time `U`, if `U ≠ 0`, and `0` at the other
times. At each fixed time `X_t = 0` almost surely, so that `X` is rotatable, but almost no path is
continuous, while `σ B` has continuous paths almost surely. The representation holds almost surely
at each fixed time, see
`Kallenberg.isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVec`. -/
theorem exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVec :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → I) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ HasLaw U volume P ∧
      (∀ t ω, X t ω = if t ≠ 0 ∧ (t : ℝ) = U ω then WithLp.toLp 2 fun _ ↦ 1 else 0) ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω = 0) ∧ IsRotatableProcess X P ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), MeasurePreserving π P' P → IsBrownianVec B P' →
          ¬ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = Matrix.toEuclideanLin (σ ω) (B t ω) := by
  exact Internal.Counterexamples.AverageRotation.exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVec

/-- A counterexample for [kallenberg2021], Proposition 27.15 (ii) on `[0, 1]`, when the equality
must hold almost surely for all times at once, in every dimension `d ≥ 1`: let `U` be uniform on
`[0, 1]`, and let `X` have the value `(1, …, 1)` at the time `U`, if `U ≠ 0`, and `0` at the other
times. At each fixed time `X_t = 0` almost surely, so that `X` is rotatable, but almost no path is
continuous, while `σ B` has continuous paths almost surely. The representation holds almost surely
at each fixed time, see
`Kallenberg.isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVecOnUnitInterval`. -/
theorem exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVecOnUnitInterval :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → I) (X : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ HasLaw U volume P ∧
      (∀ t ω, X t ω = if t ≠ 0 ∧ t = U ω then WithLp.toLp 2 fun _ ↦ 1 else 0) ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω = 0) ∧ IsRotatableProcess X P ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)), MeasurePreserving π P' P → IsBrownianVecOnUnitInterval B P' →
          ¬ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = Matrix.toEuclideanLin (σ ω) (B t ω) := by
  exact Internal.Counterexamples.AverageRotation.exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVecOnUnitInterval

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (i): without the independence of `σ`
and `ζ`, the law of the sequence `σ ζ_n` is not determined by that of `σ σ'`, in every dimension
`d ≥ 1`: let `σ = 1` if `ζ_0^0 ≥ 0` and `σ = -1` otherwise, and let `σ₁ = 1`. Then
`σ σ' = σ₁ σ₁' = 1`, but the first coordinate of `σ ζ_0` is `|ζ_0^0|`, and that of `σ₁ ζ_0` is
`ζ_0^0`. The law is determined if the matrices are independent of the Gaussian sequences, see
`Kallenberg.identDistrib_iff_identDistrib_mul_transpose_of_isStandardGaussianSequence`. -/
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isStandardGaussianSequence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (ζ n)) ∧ IsStandardGaussianSequence ζ P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ ζ 0 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω n ↦ Matrix.toEuclideanLin (σ ω) (ζ n ω)) (fun ω n ↦ Matrix.toEuclideanLin (σ₁ ω) (ζ n ω)) P P := by
  exact Internal.Counterexamples.AverageRotation.exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isStandardGaussianSequence

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `ℝ≥0`: without the independence
of `σ` and `B`, the law of the process `σ B_t` is not determined by that of `σ σ'`, in every
dimension `d ≥ 1`: let `σ = 1` if `B_1^0 ≥ 0` and `σ = -1` otherwise, and let `σ₁ = 1`. Then
`σ σ' = σ₁ σ₁' = 1`, but the first coordinate of `σ B_1` is `|B_1^0|`, and that of `σ₁ B_1` is
`B_1^0`. The law is determined if the matrices are independent of the Brownian motions, see
`Kallenberg.identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVec`. -/
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVec :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVec B P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ B 1 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) (fun ω t ↦ Matrix.toEuclideanLin (σ₁ ω) (B t ω)) P P := by
  exact Internal.Counterexamples.AverageRotation.exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVec

open scoped Matrix in
/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `[0, 1]`: without the
independence of `σ` and `B`, the law of the process `σ B_t` is not determined by that of `σ σ'`, in
every dimension `d ≥ 1`: let `σ = 1` if `B_1^0 ≥ 0` and `σ = -1` otherwise, and let `σ₁ = 1`. Then
`σ σ' = σ₁ σ₁' = 1`, but the first coordinate of `σ B_1` is `|B_1^0|`, and that of `σ₁ B_1` is
`B_1^0`. The law is determined if the matrices are independent of the Brownian motions, see
`Kallenberg.identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVecOnUnitInterval`. -/
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVecOnUnitInterval :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVecOnUnitInterval B P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ B 1 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) (fun ω t ↦ Matrix.toEuclideanLin (σ₁ ω) (B t ω)) P P := by
  exact Internal.Counterexamples.AverageRotation.exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVecOnUnitInterval

end Rotatable

end Kallenberg
