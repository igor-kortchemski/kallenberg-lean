/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base

/-! # Covariance congruence -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Covariance is invariant under almost sure equality of both arguments. -/
theorem covariance_congr_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {f g f' g' : Ω → ℝ}
    (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') : cov[f, g; P] = cov[f', g'; P] := by
  simp only [covariance]
  have hfint : ∫ ω, f ω ∂P = ∫ ω, f' ω ∂P := integral_congr_ae hf
  have hgint : ∫ ω, g ω ∂P = ∫ ω, g' ω ∂P := integral_congr_ae hg
  rw [hfint, hgint]
  exact integral_congr_ae <| by
    filter_upwards [hf, hg] with ω h1 h2
    rw [h1, h2]

end Kallenberg.Internal.BrownianCalculus
