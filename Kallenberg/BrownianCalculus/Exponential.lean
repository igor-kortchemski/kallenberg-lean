/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.BrownianExponential
public import Kallenberg.Internal.BrownianCalculus.RealExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.ExponentialDensity

/-! # Real exponential martingales

[kallenberg2021], 19.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

/-! ### 19.22: real exponential martingales -/

section Exponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- Check of `realExponential`: for a real `𝓕`-Brownian motion `B`, the process
`𝓔(B)_t = exp (B_t - t / 2)` is a martingale, but it is not uniformly integrable. No condition on
the filtration is needed. -/
theorem martingale_and_not_uniformIntegrable_realExponential_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    Martingale (realExponential B fun t _ ↦ (t : ℝ)) 𝓕 P ∧ ¬ UniformIntegrable (realExponential B fun t _ ↦ (t : ℝ)) 1 P := by
  exact Kallenberg.Internal.BrownianCalculus.martingale_and_not_uniformIntegrable_realExponential_brownian hB

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 19.22, first assertion: a process `Z`, almost surely continuous and
positive at all times, is a local martingale iff `Z_t = exp (M_t - [M]_t / 2)` almost surely, for
all `t` together, for some continuous local martingale `M`. The values `Z_0` and `M_0` are
arbitrary, and need not be integrable. -/
theorem isLocalMartingale_iff_exists_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω) :
    IsLocalMartingale 𝓕 P Z ↔ ∃ M R : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M ∧ IsCovariation 𝓕 P M M R ∧
      Indistinguishable P Z (realExponential M R) := by
  exact Kallenberg.Internal.BrownianCalculus.isLocalMartingale_iff_exists_realExponential h𝓕 hcont hpos

/-- [kallenberg2021], Lemma 19.22, uniqueness: the continuous local martingale `M` with `Z = 𝓔(M)`
is almost surely unique, `M_0` included. -/
theorem indistinguishable_of_indistinguishable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {M M' R R' : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM' : IsContinuousLocalMartingale 𝓕 P M')
    (hR : IsCovariation 𝓕 P M M R) (hR' : IsCovariation 𝓕 P M' M' R')
    (h : Indistinguishable P (realExponential M R) (realExponential M' R')) : Indistinguishable P M M' := by
  exact Kallenberg.Internal.BrownianCalculus.indistinguishable_of_indistinguishable_realExponential h𝓕 hM hM' hR hR' h

/-- [kallenberg2021], Lemma 19.22, last assertion: if `Z = 𝓔(M)`, then `[M, N] = Z⁻¹ · [Z, N]` for
every continuous local martingale `N`. Here `R = [M]`, `C = [Z, N]`, and the integral is a Stieltjes
integral, for each `ω`. -/
theorem isCovariation_of_indistinguishable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {Z M R N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R)
    (hZ : Indistinguishable P Z (realExponential M R)) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P Z N C) : IsCovariation 𝓕 P M N (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
  exact Kallenberg.Internal.BrownianCalculus.isCovariation_of_indistinguishable_realExponential h𝓕 hM hR hZ hN hC

/-- [kallenberg2021], before Lemma 19.22: if `Q = Z_t · P` on `𝓕 t`, and also `P ≪ Q` on `𝓕 t`, for
every `t`, and if `Z` is continuous almost surely for `P`, then almost surely for `P` it is positive
at all times, and it is an exponential martingale `𝓔(M)`. -/
theorem exists_realExponential_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (hPQ : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = 0 → P A = 0)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) :
    (∀ᵐ ω ∂P, ∀ t, 0 < Z t ω) ∧ ∃ M R : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M ∧ IsCovariation 𝓕 P M M R ∧
      Indistinguishable P Z (realExponential M R) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_realExponential_of_isLocalDensity h𝓕 hZ hPQ hZc

end Exponential

end Kallenberg

