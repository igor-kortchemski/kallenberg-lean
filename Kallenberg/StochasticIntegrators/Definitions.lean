/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.VagueConvergence.Definitions

/-! # Integrals, predictable images and exchangeability

[kallenberg2021], 15.19, 20.22, 27.16.

On `[0, 1]`, processes and filtrations extend constantly after time `1`. Point processes on `(0, ∞)`
are treated as random measures on `ℝ≥0` with no mass at `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace unitInterval

/-- The point `t ∧ 1` of `[0, 1]`, for `t ≥ 0`. For a process `X` on `[0, 1]`, the process
`t ↦ X (capOne t)` is its extension to `ℝ≥0`, constant from the time `1` on. -/
noncomputable def capOne (t : ℝ≥0) : unitInterval := ⟨min (t : ℝ) 1, le_min t.2 zero_le_one, min_le_right _ _⟩

theorem monotone_capOne : Monotone capOne := fun _ _ h ↦ Subtype.mk_le_mk.2 (min_le_min_right _ (NNReal.coe_le_coe.2 h))

theorem monotone_toNNReal : Monotone toNNReal := fun _ _ h ↦ h

end unitInterval

namespace MeasureTheory

section Reindexing

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω}

/-- The filtration `t ↦ 𝓕 (f t)`, for a non-decreasing map `f` of the index sets. -/
def Filtration.reindex [Preorder ι] [Preorder κ] (𝓕 : Filtration ι m) (f : κ → ι) (hf : Monotone f) : Filtration κ m where
  seq t := 𝓕 (f t)
  mono' _ _ h := 𝓕.mono (hf h)
  le' t := 𝓕.le (f t)

/-- A filtration on `[0, 1]`, extended to `ℝ≥0`: it is constant from the time `1` on. -/
noncomputable def Filtration.extendUnitInterval (𝓕 : Filtration I m) : Filtration ℝ≥0 m :=
  𝓕.reindex unitInterval.capOne unitInterval.monotone_capOne

end Reindexing

section PredictableImages

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}

/-- [kallenberg2021], before Theorem 27.16: `ξ` is a version of the terminal integral `∫_0^∞ V dX`,
for a semi-martingale `X` and a locally bounded, predictable process `V`: almost surely
`ξ = lim_t (V · X)_t`, with the integral of Theorem 20.4. The existence of the limit is part of the
condition. Compare `IsTerminalIntegral`, which is for continuous local martingales. -/
def IsTerminalPredictableIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X V : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : Prop :=
  ∃ J : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V J ∧ ∀ᵐ ω ∂P, Tendsto (fun t ↦ J t ω) atTop (𝓝 (ξ ω))

/-- [kallenberg2021], before Theorem 27.16: `Y` is a version of the process `X ∘ V⁻¹`, given by
`(X ∘ V⁻¹)_t = ∫_0^∞ 1 {V_s ≤ t} dX_s` for every `t`, where `X` is a semi-martingale in `ℝᵈ` and `V`
a predictable map. The integrals are taken in each coordinate. Each variable `Y_t` is determined up
to a null set, which may depend on `t`. The values of `V` are in any ordered set `T`: in `ℝ≥0` for
the time set `ℝ≥0`, and in `[0, 1]` in `IsPredictableImageOnUnitInterval`. The value `V_0` plays no
role; the book has `X_0 = 0`. -/
def IsPredictableImage {T : Type*} [Preorder T] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (V : ℝ≥0 → Ω → T) (Y : T → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (t : T) (i : Fin d), IsTerminalPredictableIntegral 𝓕 P (fun s ω ↦ X s ω i) (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V s ω))
    fun ω ↦ Y t ω i

/-- [kallenberg2021], before Theorem 27.16: `Y` is a version of the process `X ∘ V⁻¹` on the time
set `[0, 1]`, given by `(X ∘ V⁻¹)_t = ∫_0^1 1 {V_s ≤ t} dX_s`. The filtration, `X` and `V` are
extended to `ℝ≥0`, constant from the time `1` on; since the extended process `X` does not move after
the time `1`, the terminal integral is the ordinary integral up to the time `1`, see
`isPredictableImageOnUnitInterval_iff`. -/
def IsPredictableImageOnUnitInterval (𝓕 : Filtration I m) (P : Measure Ω) (X : I → Ω → EuclideanSpace ℝ (Fin d)) (V : I → Ω → I)
    (Y : I → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsPredictableImage 𝓕.extendUnitInterval P (fun t ↦ X (unitInterval.capOne t)) (fun t ↦ V (unitInterval.capOne t)) Y

end PredictableImages

end MeasureTheory

namespace ProbabilityTheory

section FiltrationExchangeable

variable {Ω T E : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace T] [Preorder T] [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- [kallenberg2021], Theorem 27.16: an `𝓕`-exchangeable process on `ℝ≥0` or `[0, 1]`. The book
defines the notion only for sequences, before Corollary 27.6; this is its analogue: `X` is adapted,
continuous in probability, with `X_0 = 0` almost surely, and for every time `r`, given `𝓕 r`, the
increments of `X` over disjoint intervals of equal length after `r` are conditionally exchangeable.
Nothing is assumed on the paths. -/
structure IsFiltrationExchangeableProcess (𝓕 : Filtration T m) (X : T → Ω → E) (P : Measure Ω) : Prop where
  adapted : Adapted 𝓕 X
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isContinuousInProbability : IsContinuousInProbability X P
  isExchangeableGiven : ∀ (r : T) (n : ℕ) (s t : Fin n → T) (h : ℝ), IsDisjointEqualLength s t h → (∀ i, r ≤ s i) →
    IsExchangeableGiven (𝓕 r) (fun i ω ↦ X (t i) ω - X (s i) ω) P

end FiltrationExchangeable

end ProbabilityTheory
