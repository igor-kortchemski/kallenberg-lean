/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.BallotMaximalInequality
public import Kallenberg.Internal.ErgodicTheory.IntegerCrossingProbability
public import Kallenberg.Internal.ErgodicTheory.CyclicBallotTheorem
public import Kallenberg.Internal.ErgodicTheory.CircleBallotTheorem
public import Kallenberg.Internal.ErgodicTheory.HalfLineBallotTheorem

/-! # Ballot bounds for stationary measures and sequences

[kallenberg2021], 25.27, 25.28.

For the cyclic case, `[0, 1)` is represented by the circle `ℝ/ℤ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### 25.27 and 25.28: ballot theorems -/

section Ballot

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 25.27 (ballot theorem), on `[0, ∞)`: let `ξ` be a stationary random
measure on `[0, ∞)`, almost surely singular with respect to Lebesgue measure, with sample intensity
`ξ̄ = E(ξ [0, 1] | 𝓘_ξ)`. On an extension of the probability space there is a uniform variable `σ`,
independent of `𝓘_ξ`, with `σ sup_{t > 0} t⁻¹ ξ [0, t] = ξ̄` almost surely. Both sides may be `0` or
`∞`. The variable `σ` is not asserted to be independent of `ξ`. -/
theorem exists_extension_uniform_mul_iSup_eq_halfLineSampleIntensity {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants Measure.halfLineShift).comap fun ω ↦ ξ (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞)⁻¹ * ξ (π ω) (Set.Icc 0 t) =
          halfLineSampleIntensity ξ P (π ω) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_extension_uniform_mul_iSup_eq_halfLineSampleIntensity hξ hst hsing

/-- [kallenberg2021], Theorem 25.27 (ballot theorem), in the cyclic case: let `ξ` be a random
measure on `[0, 1)`, stationary for the addition modulo `1`, and almost surely singular. On an
extension of the probability space there is a uniform variable `σ`, independent of `𝓘_ξ`, with
`σ sup_{t > 0} t⁻¹ ξ [0, t] = ξ [0, 1)` almost surely. The interval `[0, 1)` is represented by the
circle `ℝ/ℤ`, and `[0, t]` by its image, which is the whole circle for `t ≥ 1`. -/
theorem exists_extension_uniform_mul_iSup_eq_apply_univ_of_unitAddCircle {ξ : Ω → Measure UnitAddCircle} (hξ : IsStationaryRandomMeasure ξ P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ volume) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants (Measure.translate (E := UnitAddCircle))).comap fun ω ↦ ξ (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) *
            ⨆ (t : ℝ) (_ : 0 < t), (ENNReal.ofReal t)⁻¹ * ξ (π ω) ((fun s : ℝ ↦ (s : UnitAddCircle)) '' Set.Icc 0 t) =
          ξ (π ω) Set.univ := by
  exact Kallenberg.Internal.ErgodicTheory.exists_extension_uniform_mul_iSup_eq_apply_univ_of_unitAddCircle hξ hsing

/-- [kallenberg2021], Corollary 25.28 (i), for infinite sequences: let `ξ` be a stationary sequence
in `[0, ∞)`, with partial sums `S_n`, and `ξ̄ = E(ξ_1 | 𝓘_ξ)`, which may be infinite. On an
extension of the probability space there is a uniform variable `σ`, independent of `𝓘_ξ`, with
`σ sup_{n > 0} S_n / n ≤ ξ̄` almost surely. The book's `ξ_k` is `ξ (k - 1)`. -/
theorem exists_extension_uniform_mul_iSup_average_le {ξ : ℕ → Ω → ℝ≥0} (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℝ≥0) → ℕ → ℝ≥0)).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ξ k (π ω) : ℝ≥0∞) ≤
          P⁻[fun ω ↦ (ξ 0 ω : ℝ≥0∞) | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℝ≥0) → ℕ → ℝ≥0)).comap fun ω k ↦ ξ k ω]
            (π ω) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_extension_uniform_mul_iSup_average_le hξ hst

/-- [kallenberg2021], Corollary 25.28 (i), for finite sequences: let `ξ_1, …, ξ_N` be random
variables in `[0, ∞)` whose joint law is invariant under the addition modulo `N` of the indices, and
let `ξ̄ = N⁻¹ ∑_k ξ_k`. On an extension of the probability space there is a uniform variable `σ`,
independent of `𝓘_ξ`, with `σ sup_{0 < n ≤ N} S_n / n ≤ ξ̄` almost surely. The indices are in
`Fin N`, where the addition is modulo `N`; the book's `ξ_k` is `ξ (k - 1)`, and its `S_n` is the sum
over the indices at most `n - 1`. -/
theorem exists_extension_uniform_mul_iSup_average_le_of_fin {N : ℕ} {ξ : Fin N → Ω → ℝ≥0} (hξ : ∀ k, Measurable (ξ k))
    (hst : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants fun j : Fin N ↦ shiftPath (S := ℝ≥0) j).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ n : Fin N, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k (π ω) : ℝ≥0∞) ≤
          (N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k (π ω) : ℝ≥0∞) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_extension_uniform_mul_iSup_average_le_of_fin hξ hst

/-- [kallenberg2021], Corollary 25.28 (ii), for infinite sequences: let `ξ` be a stationary sequence
in `ℤ₊`, with `ξ̄ = E(ξ_1 | 𝓘_ξ)` in `[0, ∞]`. Then `P(sup_{n > 0} (S_n - n) ≥ 0 | 𝓘_ξ) = ξ̄ ∧ 1`
almost surely. Since the `S_n - n` are integers, the event says that `S_n ≥ n` for some `n > 0`. -/
theorem condLExp_exists_le_sum_ae_eq_min_one {ξ : ℕ → Ω → ℕ} (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    P⁻[{ω | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), ξ k ω}.indicator 1 |
        (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℕ) → ℕ → ℕ)).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min (P⁻[fun ω ↦ (ξ 0 ω : ℝ≥0∞) | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℕ) → ℕ → ℕ)).comap fun ω k ↦ ξ k ω] ω)
        1 := by
  exact Kallenberg.Internal.ErgodicTheory.condLExp_exists_le_sum_ae_eq_min_one hξ hst

/-- [kallenberg2021], Corollary 25.28 (ii), for finite sequences: let `ξ_1, …, ξ_N` be random
variables in `ℤ₊` whose joint law is invariant under the addition modulo `N` of the indices, and let
`ξ̄ = N⁻¹ ∑_k ξ_k`. Then `P(max_{0 < n ≤ N} (S_n - n) ≥ 0 | 𝓘_ξ) = ξ̄ ∧ 1` almost surely. -/
theorem condLExp_exists_le_sum_ae_eq_min_one_of_fin {N : ℕ} {ξ : Fin N → Ω → ℕ} (hξ : ∀ k, Measurable (ξ k))
    (hst : IsStationaryProcess ξ P) :
    P⁻[{ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator 1 |
        (MeasurableSpace.jointInvariants fun j : Fin N ↦ shiftPath (S := ℕ) j).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min ((N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)) 1 := by
  exact Kallenberg.Internal.ErgodicTheory.condLExp_exists_le_sum_ae_eq_min_one_of_fin hξ hst

end Ballot

end Kallenberg

