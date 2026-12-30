/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Continuous strongly progressive versions -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An adapted real process with almost surely continuous paths has an everywhere continuous,
strongly progressive version. -/
theorem exists_continuous_version_of_adapted_continuous
    (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ} (hVad : Adapted 𝓕 V)
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    ∃ V' : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V' ∧ (∀ ω, Continuous fun t ↦ V' t ω) ∧
      Indistinguishable P V V' := by
  obtain ⟨V', hV'strong, hV'c, hVV'⟩ := exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  exact ⟨V', hV'strong.isStronglyProgressive_of_continuous hV'c, hV'c, hVV'⟩

end Kallenberg.Internal.BrownianCalculus
