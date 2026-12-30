/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StoppingCounterexample
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales

/-! # Continuous local martingales

[kallenberg2021], 18.1, 18.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 18.1 and 18.2: local martingales -/

section LocalMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Lemma 18.1, first half: a continuous local martingale `M` is reduced by
some localizing sequence to bounded martingales. The stopped processes are centered, since `M 0` may
be unbounded. -/
theorem exists_isLocalizingSequence_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) 𝓕 P ∧
        ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess M (τ n) t ω - M 0 ω| ≤ C := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isLocalizingSequence_bounded h𝓕 hM

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Lemma 18.1, second half: a bounded local martingale is a martingale. -/
theorem martingale_of_isLocalMartingale_of_bounded {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C) : Martingale M 𝓕 P := by
  exact Kallenberg.Internal.StochasticCalculus.martingale_of_isLocalMartingale_of_bounded hM hC

/-- [kallenberg2021], Lemma 18.1, the proof of (i) ⇒ (ii): a local martingale with almost surely
right-continuous paths, stopped at any optional time, is a local martingale. -/
theorem isLocalMartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingale 𝓕 P (stoppedProcess M τ) := by
  exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess h𝓕 hM hrc hτ

/-- [kallenberg2021], Lemma 18.1: for a process `M` with almost surely right-continuous paths and
optional times `τ n ↑ ∞`, `M` is a local martingale iff every `M^{τ n}` is one. Without regularity
of the paths the lemma can fail, see `exists_isLocalMartingale_not_stoppedProcess`. The process `M`
is not assumed adapted. -/
theorem isLocalMartingale_iff_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) :
    IsLocalMartingale 𝓕 P M ↔ ∀ n, IsLocalMartingale 𝓕 P (stoppedProcess M (τ n)) := by
  exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_iff_forall_stoppedProcess h𝓕 hrc hτ

/-- Lemma 18.1 does not hold without regularity of the paths: there are a local martingale `M` and
optional times `τ n ↑ ∞`, for a right-continuous and complete filtration, such that some `M^{τ n}`
is not a local martingale. For example `M_t = 1 {t = U}` with `U` uniform on `[0, 1]` and known at
time `0`, stopped at `U`. -/
theorem exists_isLocalMartingale_not_stoppedProcess :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ)
      (τ : ℕ → Ω → WithTop ℝ≥0), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsLocalizingSequence 𝓕 τ P ∧ IsLocalMartingale 𝓕 P M ∧
          ∃ n, ¬ IsLocalMartingale 𝓕 P (stoppedProcess M (τ n)) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isLocalMartingale_not_stoppedProcess

/-- [kallenberg2021], Proposition 18.2: a continuous local martingale has locally finite variation
iff it is almost surely constant in time. -/
theorem hasLocallyFiniteVariation_iff_ae_const (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    HasLocallyFiniteVariation P M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  exact Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_iff_ae_const h𝓕 hM

end LocalMartingales

end Kallenberg

