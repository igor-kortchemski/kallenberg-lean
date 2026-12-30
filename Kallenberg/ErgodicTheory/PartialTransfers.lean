/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.PartialTransferChecks

/-! # Partial transfers and the filling operator

[kallenberg2021], 26.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksRatio

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- Check of `orbitSum`: for a positive operator and `g ≥ 0`, almost everywhere `S_∞ g` is the limit
of the sums `S_n g`, and `S_∞ g > 0` if and only if `S_n g > 0` for some `n`. -/
theorem ae_tendsto_birkhoffSum_orbitSum (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, Tendsto (fun n ↦ ENNReal.ofReal ((birkhoffSum T id n g : Lp ℝ 1 μ) s)) atTop (𝓝 (orbitSum T g s)) ∧
      (0 < orbitSum T g s ↔ ∃ n : ℕ, 0 < (birkhoffSum T id n g : Lp ℝ 1 μ) s) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_birkhoffSum_orbitSum hT hg

/-- Check of `partialTransfers`: `𝒯_1(f)` is the class of the book, and for `f ≥ 0` in `L¹` the
classes `𝒯_n(f)` increase with `n`, from `𝒯_0(f) = {f}`. So the union over `n ≥ 0` is the union over
`n ≥ 1`. -/
theorem partialTransfers_one_and_monotone (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    partialTransfers T 1 f = {g | IsPartialTransfer T f g} ∧ Monotone fun n ↦ partialTransfers T n f := by
  exact Kallenberg.Internal.ErgodicTheory.partialTransfers_one_and_monotone hT hf

/-- [kallenberg2021], before Lemma 26.7: for `f, g ≥ 0` in `L¹`, one has `F (f - g) = f' - g` for
some `f' ∈ 𝒯_1(f)`, where `F` is the filling operator. The book prints `U` in place of `F`. Here `T`
is any continuous linear map of `L¹`. -/
theorem exists_isPartialTransfer_fillingOperator_sub (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ f' : Lp ℝ 1 μ, IsPartialTransfer T f f' ∧ fillingOperator T (f - g) = f' - g := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isPartialTransfer_fillingOperator_sub T hf hg

/-- Check of `fillingFunctional`: `μ(f ; B) ≤ ψ_B f ≤ μ f` for `f ≥ 0` in `L¹`. In particular
`ψ_B f` is finite. -/
theorem fillingFunctional_le (hT : IsPositiveLpContraction T) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) (B : Set S) :
    ∫⁻ s in B, ENNReal.ofReal (f s) ∂μ ≤ fillingFunctional T B f ∧
      fillingFunctional T B f ≤ ENNReal.ofReal (∫ s, f s ∂μ) := by
  exact Kallenberg.Internal.ErgodicTheory.fillingFunctional_le hT hf B

end ChecksRatio

end Kallenberg

