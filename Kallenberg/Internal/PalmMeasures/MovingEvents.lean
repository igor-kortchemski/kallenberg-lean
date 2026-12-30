/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages

/-! # Auxiliary results: One-sided variation criterion with mass loss

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- One-sided variation criterion with mass loss: if finite measures `α n` and `β` on a measurable
space satisfy `β Set.univ ≤ α n Set.univ + δ n` with `δ n → 0`, and `α n (A n) - β (A n) → 0`
for every sequence of measurable sets `A n`, then `etvDist (α n) β → 0`. -/
theorem MovingEvents.criterion {S : Type*} [MeasurableSpace S] {α : ℕ → Measure S} {β : Measure S}
    [∀ n, IsFiniteMeasure (α n)] [IsFiniteMeasure β] {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0)) (hm : ∀ n, β Set.univ ≤ α n Set.univ + δ n)
    (h : ∀ A : ℕ → Set S, (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n ↦ α n (A n) - β (A n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ etvDist (α n) β) atTop (𝓝 0) := by
  choose S hS using fun n ↦ exists_isHahnDecomposition (α n) β
  have hSm : ∀ n, MeasurableSet (S n) := fun n ↦ (hS n).measurableSet
  have hd : Tendsto (fun n ↦ α n (S n)ᶜ - β (S n)ᶜ) atTop (𝓝 0) :=
    h (fun n ↦ (S n)ᶜ) (fun n ↦ (hSm n).compl)
  have htv : ∀ n, etvDist (α n) β = (β (S n) - α n (S n)) + (α n (S n)ᶜ - β (S n)ᶜ) := by
    intro n
    rw [← etvDist_restrict_add_compl (μ := α n) (ν := β) (hSm n)]
    have h1 : etvDist ((α n).restrict (S n)) (β.restrict (S n)) =
        β (S n) - α n (S n) := by
      rw [etvDist_of_le (hS n).le_on, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]
    have h2 : etvDist ((α n).restrict (S n)ᶜ) (β.restrict (S n)ᶜ) =
        α n (S n)ᶜ - β (S n)ᶜ := by
      rw [etvDist_of_ge (hS n).ge_on_compl, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]
    rw [h1, h2]
  have hfirst : ∀ n, β (S n) - α n (S n) ≤ (α n (S n)ᶜ - β (S n)ᶜ) + δ n := by
    intro n
    rw [tsub_le_iff_left]
    have h1 : β (S n) + β (S n)ᶜ ≤
        (α n (S n) + ((α n (S n)ᶜ - β (S n)ᶜ) + δ n)) + β (S n)ᶜ := by
      calc
        β (S n) + β (S n)ᶜ = β Set.univ := measure_add_measure_compl (hSm n)
        _ ≤ α n Set.univ + δ n := hm n
        _ = α n (S n) + α n (S n)ᶜ + δ n := by
          rw [measure_add_measure_compl (hSm n)]
        _ ≤ α n (S n) + (β (S n)ᶜ + (α n (S n)ᶜ - β (S n)ᶜ)) + δ n := by
          gcongr
          exact le_add_tsub
        _ = (α n (S n) + ((α n (S n)ᶜ - β (S n)ᶜ) + δ n)) + β (S n)ᶜ := by
          ac_rfl
    exact (ENNReal.add_le_add_iff_right (measure_ne_top β (S n)ᶜ)).mp h1
  have hupper : ∀ n, etvDist (α n) β ≤
      ((α n (S n)ᶜ - β (S n)ᶜ) + δ n) + (α n (S n)ᶜ - β (S n)ᶜ) := by
    intro n
    rw [htv n]
    exact add_le_add_left (hfirst n) _
  have hlim : Tendsto (fun n ↦
      ((α n (S n)ᶜ - β (S n)ᶜ) + δ n) + (α n (S n)ᶜ - β (S n)ᶜ)) atTop (𝓝 0) := by
    have h := (hd.add hδ).add hd
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds hlim (fun _ ↦ zero_le) hupper
