/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.StrongStationarityCriteria
public import Kallenberg.Internal.Exchangeability.FiniteStrongStationarity

/-! # Strong stationarity of sequences

[kallenberg2021], 27.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 27.6: strong stationarity -/

section StrongStationarity

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] {𝓕 : Filtration ℕ m}

/-- [kallenberg2021], Corollary 27.6, the part that holds in any measurable space: an infinite
sequence is `𝓕`-contractable iff it is `𝓕`-stationary. -/
theorem isFiltrationContractable_iff_isStronglyStationary {ξ : ℕ → Ω → S} :
    IsFiltrationContractable 𝓕 ξ P ↔ IsStronglyStationary 𝓕 ξ P := by
  exact Kallenberg.Internal.Exchangeability.isFiltrationContractable_iff_isStronglyStationary

/-- [kallenberg2021], footnote to Corollary 27.6: a finite sequence, in any measurable space, is
`𝓕`-exchangeable iff it is strongly stationary, for the shifts
`θ_k ξ = (ξ_{k+1}, …, ξ_N, ξ_k, …, ξ_1)`. -/
theorem isFiltrationExchangeableFin_iff_isStronglyStationaryFin {N : ℕ} {ξ : Fin N → Ω → S} :
    IsFiltrationExchangeableFin 𝓕 ξ P ↔ IsStronglyStationaryFin 𝓕 ξ P := by
  exact Kallenberg.Internal.Exchangeability.isFiltrationExchangeableFin_iff_isStronglyStationaryFin

end StrongStationarity

end Kallenberg

