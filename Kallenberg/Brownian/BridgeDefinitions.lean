/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Order.LocalExtr
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions

/-! # Brownian bridges: definitions

[kallenberg2021], after 14.5.

The results on Brownian bridges are not in this version. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- [kallenberg2021], after Theorem 14.5: `X` is a pre-Brownian bridge if it is a Gaussian process
on `[0, 1]` with mean `0` at every time and covariance `min s t - s t`. This fixes the
finite-dimensional laws, those of `W t - t W 1` for a Brownian motion `W`, and says nothing about
the paths. -/
structure IsPreBrownianBridgeReal (X : I → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  isGaussianProcess : IsGaussianProcess X P
  integral_eval : ∀ t, ∫ ω, X t ω ∂P = 0
  covariance_eval : ∀ s t : I, cov[X s, X t; P] = min (s : ℝ) t - s * t

/-- [kallenberg2021], after Theorem 14.5: `X` is a Brownian bridge if it is a pre-Brownian bridge
and almost every path is continuous on `[0, 1]`. The book defines the bridge by its law, that of
`W t - t W 1`, which determines the finite-dimensional laws. -/
structure IsBrownianBridgeReal (X : I → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop
    extends IsPreBrownianBridgeReal X P where
  cont : ∀ᵐ ω ∂P, Continuous (X · ω)

end ProbabilityTheory

namespace unitInterval

/-- The point `t / (1 + t)` of `[0, 1]`, for `t ≥ 0`. It is never `1`. -/
noncomputable def divOneAdd (t : ℝ≥0) : I :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.2 (add_nonneg zero_le_one t.2),
    div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (add_nonneg zero_le_one t.2)⟩

/-- The point `1 / (1 + t)` of `[0, 1]`, for `t ≥ 0`. It is never `0`. -/
noncomputable def oneDivOneAdd (t : ℝ≥0) : I :=
  ⟨1 / (1 + (t : ℝ)), div_nonneg zero_le_one (add_nonneg zero_le_one t.2),
    div_le_one_of_le₀ (le_add_of_nonneg_right t.2) (add_nonneg zero_le_one t.2)⟩

end unitInterval
