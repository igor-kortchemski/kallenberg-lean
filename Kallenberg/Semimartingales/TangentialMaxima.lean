/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.ConstantOffsets
public import Kallenberg.Internal.Semimartingales.CutoffPair
public import Kallenberg.Internal.Semimartingales.IncreasingTail
public import Kallenberg.Internal.Semimartingales.JumpTail
public import Kallenberg.Internal.Semimartingales.MaximalMoments
public import Kallenberg.Internal.Semimartingales.RestartPair
public import Kallenberg.Internal.Semimartingales.SymmetricTail
public import Kallenberg.Internal.Semimartingales.TailAbsorption
public import Kallenberg.Internal.Semimartingales.TraceMax
public import Kallenberg.Semimartingales.LocalCharacteristics

/-! # Comparison of the maxima of tangential processes

[kallenberg2021], 16.22, 16.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### 16.23: tail comparison -/

section TailComparison

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- In [kallenberg2021], Lemma 16.23 (i), if `X` and `Y` are tangential, then
`P {(ΔX)* > x} ≤ 2 P {(ΔY)* > x}` for `x ≥ 0`, where `(ΔX)* = sup_t ‖ΔX_t‖` and similarly for `Y`.
It is not needed that the processes be increasing or locally symmetric. -/
theorem measure_lt_totalSup_pathJump_le_of_isTangential (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (x : ℝ≥0) :
    P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ X s ω) t) ω} ≤ 2 * P {ω | x < totalSup (fun t ω ↦ pathJump (fun s ↦ Y s ω) t) ω} := by
  exact Kallenberg.Internal.Semimartingales.measure_lt_totalSup_pathJump_le_of_isTangential h𝓕 hXY x

/-- In the increasing-process case of [kallenberg2021], Lemma 16.23 (ii), let `X` and `Y` be
tangential real processes with almost surely non-decreasing paths and `X_0 = Y_0 = 0` almost surely.
Then `P {X* > x} ≤ 3 P {Y* > c x} + 4 c` for `c, x ≥ 0`. For a counterexample without the
initial-value condition, see `isTangential_const_one_zero`. -/
theorem measure_lt_totalSup_le_of_isTangential_of_monotone (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) fun t ω ↦ !₂[Y t ω]) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  exact Kallenberg.Internal.Semimartingales.measure_lt_totalSup_le_of_isTangential_of_monotone h𝓕 hXY hX0 hY0 hX hY c x

/-- [kallenberg2021], Lemma 16.23 (ii), for locally symmetric processes, here in `ℝᵈ`, with the same
constants: if `X` and `Y` are tangential, locally symmetric and `0` at time `0`, then
`P {X* > x} ≤ 3 P {Y* > c x} + 4 c`. It is enough to assume that `X` is locally symmetric, since
this is a property of the local characteristics. -/
theorem measure_lt_totalSup_le_of_isTangential_of_isLocallySymmetric (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : IsLocallySymmetric 𝓕 P X) (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  exact Kallenberg.Internal.Semimartingales.measure_lt_totalSup_le_of_isTangential_of_isLocallySymmetric h𝓕 hXY hX0 hY0 hX c x

end TailComparison

/-! ### 16.22: tangential comparison -/

/-- In the increasing-process case of [kallenberg2021], Theorem 16.22, let `X` and `Y` be tangential
real processes with almost surely non-decreasing paths and `X_0 = Y_0` almost surely. For every
nonnegative function `φ` of moderate growth with growth constant `c`, each of `E φ (X*)` and
`E φ (Y*)` is at most `K` times the other, using the monotone extension of `φ` to `[0, ∞]`. The
finite constant `K` depends only on `c`. For a counterexample without equality of the initial
values, see `isTangential_const_one_zero`. -/
theorem exists_lintegral_totalSup_le_of_isTangential_of_monotone (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X Y : ℝ≥0 → Ω → ℝ, IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) (fun t ω ↦ !₂[Y t ω]) → X 0 =ᵐ[P] Y 0 →
          (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) → (∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) →
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ∧
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  exact Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isTangential_of_monotone c

/-- [kallenberg2021], Theorem 16.22, for locally symmetric processes, here in `ℝᵈ`: if `X` and `Y`
are tangential and locally symmetric, with `X_0 = Y_0`, then `E φ (X*)` and `E φ (Y*)` are
comparable, in `[0, ∞]`, for every function `φ` of moderate growth. The constant `K` depends only on
the growth constant `c` of `φ`, and not on the dimension. -/
theorem exists_lintegral_totalSup_le_of_isTangential_of_isLocallySymmetric (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ (d : ℕ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsTangential 𝓕 P X Y → X 0 =ᵐ[P] Y 0 → IsLocallySymmetric 𝓕 P X →
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ∧
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  exact Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isTangential_of_isLocallySymmetric c

/-- A counterexample for the comparisons in [kallenberg2021], Theorem 16.22 and Lemma 16.23 (ii),
without a condition on the initial values. The constant processes `X = 1` and `Y = 0` are
tangential, non-decreasing and locally symmetric. For every nonnegative non-decreasing `φ` with
`φ 0 = 0`, the expectations using its monotone extension satisfy `E φ (X*) = φ 1` and
`E φ (Y*) = 0`. For `φ x = x ∧ 1` they are `1` and `0`. Also, `P {X* > 1/2} = 1` and
`P {Y* > x} = 0` for every `x ≥ 0`, so the tail comparison at `1/2` would require `1 ≤ 4 c`. -/
theorem isTangential_const_one_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} :
    IsTangential 𝓕 P (fun _ _ ↦ !₂[(1 : ℝ)]) (fun _ _ ↦ !₂[(0 : ℝ)]) ∧ IsLocallySymmetric 𝓕 P (fun _ _ ↦ !₂[(1 : ℝ)]) ∧
      IsLocallySymmetric 𝓕 P (fun _ _ ↦ !₂[(0 : ℝ)]) ∧
        (∀ φ : ℝ≥0 → ℝ≥0, Monotone φ → φ 0 = 0 →
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) ω) ∂P = φ 1 ∧
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) ω) ∂P = 0) ∧
          P {ω | (1 / 2 : ℝ≥0∞) < totalSup (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) ω} = 1 ∧
            ∀ x : ℝ≥0∞, P {ω | x < totalSup (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) ω} = 0 := by
  exact Kallenberg.Internal.Semimartingales.isTangential_const_one_zero

end Kallenberg
