/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.StrongHomogeneityDefinitions
public import Kallenberg.Internal.Markov.Shift

/-! # Shifted càdlàg paths

* `measurable_shift_of_isCadlag`: the path of a càdlàg process shifted at a measurable random time
  is a random element of the space of càdlàg paths.
* `shift_mem_constantPaths_iff`, `shift_mem_constantPaths_iff_forall_ge`: the path shifted by `t₀`
  is constant iff the path is constant from time `t₀` on. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kallenberg.Internal.MarkovProcesses

/-- The path of a càdlàg process shifted at a measurable random time is measurable, as a map into
the space of càdlàg paths. -/
theorem measurable_shift_of_isCadlag {Ω S : Type*} {m : MeasurableSpace Ω} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : ℝ≥0 → Ω → S} (hX : ∀ ω, IsCadlag fun t ↦ X t ω) (hXmeas : ∀ t, Measurable (X t)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω ↦ CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hX ω⟩ :=
  (Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hXmeas (fun ω ↦ (hX ω).isRightContinuous) hτ).subtype_mk

variable {S : Type*} [TopologicalSpace S] {x : CadlagPath S} {t₀ : ℝ≥0}

/-- The path shifted by `t₀` is constant iff all the values at the times `t₀ + t` are equal to the
value at `t₀`. -/
theorem shift_mem_constantPaths_iff : x.shift t₀ ∈ CadlagPath.constantPaths S ↔ ∀ t, x.1 (t₀ + t) = x.1 t₀ := by
  change (∀ t, x.1 (t + t₀) = x.1 (0 + t₀)) ↔ _
  rw [zero_add]
  exact forall_congr' fun t ↦ by rw [add_comm]

/-- The path shifted by `t₀` is constant iff all the values at the times `t ≥ t₀` are equal to the
value at `t₀`. -/
theorem shift_mem_constantPaths_iff_forall_ge :
    x.shift t₀ ∈ CadlagPath.constantPaths S ↔ ∀ t, t₀ ≤ t → x.1 t = x.1 t₀ := by
  rw [shift_mem_constantPaths_iff]
  exact ⟨fun h t ht ↦ by simpa only [add_tsub_cancel_of_le ht] using h (t - t₀), fun h t ↦ h _ le_self_add⟩

end Kallenberg.Internal.MarkovProcesses
