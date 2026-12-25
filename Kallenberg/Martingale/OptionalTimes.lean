/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.Internal.Martingale.OptionalTimes

/-! # Optional times and their σ-fields

[kallenberg2021], 9.1 to 9.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 9.1: optional times -/

section OptionalTimes

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] {𝓕 : Filtration ι m}
  {σ τ : Ω → WithTop ι}

/-- [kallenberg2021], Lemma 9.1 (i): the maximum and the minimum of two optional times are optional.
-/
theorem isStoppingTime_max_and_min (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (fun ω ↦ max (σ ω) (τ ω)) ∧ IsStoppingTime 𝓕 (fun ω ↦ min (σ ω) (τ ω)) := by
  exact Kallenberg.Internal.Martingale.isStoppingTime_max_and_min hσ hτ

/-- [kallenberg2021], Lemma 9.1 (ii), the inclusion: `A ∩ {σ ≤ τ} ∈ 𝓕_{σ ∧ τ}` for `A ∈ 𝓕_σ`. -/
theorem measurableSet_ambientSpace_min_inter_le [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hσ.ambientSpace] A) :
    MeasurableSet[(hσ.min hτ).ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := by
  exact Kallenberg.Internal.Martingale.measurableSet_ambientSpace_min_inter_le hσ hτ hA

/-- [kallenberg2021], Lemma 9.1 (ii), the equality: `𝓕_{σ ∧ τ} = 𝓕_σ ∩ 𝓕_τ`. -/
theorem ambientSpace_min (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    (hσ.min hτ).ambientSpace = hσ.ambientSpace ⊓ hτ.ambientSpace := by
  exact Kallenberg.Internal.Martingale.ambientSpace_min hσ hτ

/-- [kallenberg2021], Lemma 9.1 (iii): `𝓕_σ ⊆ 𝓕_τ` on `{σ ≤ τ}`. The event belongs to both σ-fields,
and the trace on it of an event of `𝓕_σ` belongs to `𝓕_τ`. -/
theorem measurableSet_ambientSpace_inter_le [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hσ.ambientSpace] {ω | σ ω ≤ τ ω} ∧
      MeasurableSet[hτ.ambientSpace] {ω | σ ω ≤ τ ω} ∧
      ∀ A, MeasurableSet[hσ.ambientSpace] A →
        MeasurableSet[hτ.ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := by
  exact Kallenberg.Internal.Martingale.measurableSet_ambientSpace_inter_le hσ hτ

/-- [kallenberg2021], Lemma 9.1 (iv): an optional time `τ` is `𝓕_τ`-measurable. -/
theorem measurable_ambientSpace [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.ambientSpace] τ := by
  exact Kallenberg.Internal.Martingale.measurable_ambientSpace hτ

/-- [kallenberg2021], Lemma 9.1 (v), for `t` in the index set: the constant time `t` is optional,
with σ-field `𝓕 t`. -/
theorem ambientSpace_const (𝓕 : Filtration ι m) (t : ι) :
    ∃ h : IsStoppingTime 𝓕 (fun _ ↦ (t : WithTop ι)), h.ambientSpace = 𝓕 t := by
  exact Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 t

/-- [kallenberg2021], Lemma 9.1 (v), at the endpoint added to the index set: the constant time `⊤`
is optional, and its σ-field is the ambient one, which can be larger than `⨆ t, 𝓕 t`. -/
theorem ambientSpace_top (𝓕 : Filtration ι m) :
    ∃ h : IsStoppingTime 𝓕 (fun _ ↦ (⊤ : WithTop ι)), h.ambientSpace = m := by
  exact Kallenberg.Internal.Martingale.ambientSpace_top 𝓕

/-- Mathlib's σ-field at an optional time is made of the events of the book's σ-field that belong to
the generated terminal σ-field `⨆ t, 𝓕 t`. -/
theorem measurableSpace_eq_ambientSpace_inf (hτ : IsStoppingTime 𝓕 τ) :
    hτ.measurableSpace = hτ.ambientSpace ⊓ ⨆ t, 𝓕 t := by
  exact Kallenberg.Internal.Martingale.measurableSpace_eq_ambientSpace_inf hτ

/-- The book's and Mathlib's σ-fields at an optional time have the same trace on `{τ < ⊤}`, and the
trace of the book's on `{τ = ⊤}` is that of the ambient σ-field. -/
theorem measurableSet_ambientSpace_iff [(atTop : Filter ι).IsCountablyGenerated]
    (hτ : IsStoppingTime 𝓕 τ) (A : Set Ω) :
    MeasurableSet[hτ.ambientSpace] A ↔
      MeasurableSet[hτ.measurableSpace] (A ∩ {ω | τ ω < ⊤}) ∧
        MeasurableSet[m] (A ∩ {ω | τ ω = ⊤}) := by
  exact Kallenberg.Internal.Martingale.measurableSet_ambientSpace_iff hτ A

/-- The book's and Mathlib's σ-fields agree at an optional time with values in the index set. -/
theorem ambientSpace_eq_measurableSpace_of_lt_top [(atTop : Filter ι).IsCountablyGenerated]
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ ω, τ ω < ⊤) :
    hτ.ambientSpace = hτ.measurableSpace := by
  exact Kallenberg.Internal.Martingale.ambientSpace_eq_measurableSpace_of_lt_top hτ hfin

end OptionalTimes

/-! ### 9.2 to 9.4: weakly optional times -/

section WeaklyOptional

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Lemma 9.2, first assertion: weak `𝓕`-optionality is `𝓕⁺`-optionality. -/
theorem isWeaklyOptional_iff {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} :
    IsWeaklyOptional 𝓕 τ ↔ IsStoppingTime 𝓕.rightCont τ := by
  exact Kallenberg.Internal.Martingale.isWeaklyOptional_iff

/-- [kallenberg2021], Lemma 9.2, formula (1): `𝓕_{τ+}`, the σ-field of `𝓕⁺` at `τ`, and the events
`A` with `A ∩ {τ < t} ∈ 𝓕 t` for all `t > 0` are the same σ-field. -/
theorem rightSpace_eq {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    hτ.rightSpace = (isWeaklyOptional_iff.1 hτ).ambientSpace ∧
      ∀ A, MeasurableSet[(isWeaklyOptional_iff.1 hτ).ambientSpace] A ↔
        MeasurableSet[m] A ∧ ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  exact Kallenberg.Internal.Martingale.rightSpace_eq hτ

/-- [kallenberg2021], Lemma 9.3 (i): the supremum of countably many optional times is optional. The
index sets `ℝ≥0` and `ℕ` are covered. -/
theorem isStoppingTime_iSup {ι κ : Type*} [ConditionallyCompleteLinearOrderBot ι] [Countable κ]
    {𝓕 : Filtration ι m} {τ : κ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) :
    IsStoppingTime 𝓕 fun ω ↦ ⨆ n, τ n ω := by
  exact Kallenberg.Internal.Martingale.isStoppingTime_iSup hτ

/-- [kallenberg2021], Lemma 9.3 (ii), on `ℝ≥0`: the infimum `σ` of countably many weakly optional
times is weakly optional, and its σ-field for `𝓕⁺` is the intersection of theirs. -/
theorem isWeaklyOptional_iInf {κ : Type*} [Countable κ] [Nonempty κ] {𝓕 : Filtration ℝ≥0 m}
    {τ : κ → Ω → WithTop ℝ≥0} (hτ : ∀ n, IsWeaklyOptional 𝓕 (τ n)) :
    ∃ hσ : IsWeaklyOptional 𝓕 (fun ω ↦ ⨅ n, τ n ω),
      (isWeaklyOptional_iff.1 hσ).ambientSpace =
        ⨅ n, (isWeaklyOptional_iff.1 (hτ n)).ambientSpace := by
  exact Kallenberg.Internal.Martingale.isWeaklyOptional_iInf hτ

/-- [kallenberg2021], Lemma 9.3 (ii), on `ℕ`, where the book takes `𝓕⁺ = 𝓕` and does not distinguish
weakly optional from optional times. -/
theorem isStoppingTime_iInf_nat {κ : Type*} [Countable κ] [Nonempty κ] {𝓕 : Filtration ℕ m}
    {τ : κ → Ω → WithTop ℕ} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) :
    ∃ hσ : IsStoppingTime 𝓕 (fun ω ↦ ⨅ n, τ n ω),
      hσ.ambientSpace = ⨅ n, (hτ n).ambientSpace := by
  exact Kallenberg.Internal.Martingale.isStoppingTime_iInf_nat hτ

/-- [kallenberg2021], Lemma 9.4: a weakly optional time is the limit, for every `ω`, of a
non-increasing sequence of optional times with countably many values. -/
theorem exists_isStoppingTime_antitone {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (σ n)) ∧ (∀ n, (Set.range (σ n)).Countable) ∧
      ∀ ω, Antitone (fun n ↦ σ n ω) ∧ Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω)) := by
  exact Kallenberg.Internal.Martingale.exists_isStoppingTime_antitone hτ

end WeaklyOptional

/-! ### 9.5 to 9.7: optional evaluation, hitting times and first entry -/

section Evaluation

variable {Ω S : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Lemma 9.5 (i): if `X` is adapted, the index set is countable and `τ` is an
optional time in the index set, then `X_τ` is `𝓕_τ`-measurable. -/
theorem measurable_eval_of_countable {ι : Type*} [LinearOrder ι] [Countable ι] [MeasurableSpace S]
    {𝓕 : Filtration ι m} {X : ι → Ω → S} (hX : Adapted 𝓕 X) {τ : Ω → ι}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ι)) :
    Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω := by
  exact Kallenberg.Internal.Martingale.measurable_eval_of_countable hX hτ

/-- [kallenberg2021], Lemma 9.5 (ii): if `X` is progressive on `ℝ≥0` and `τ` is a finite optional
time, then `X_τ` is `𝓕_τ`-measurable. -/
theorem measurable_eval_of_isProgressive [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → S} (hX : IsProgressive 𝓕 X) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω := by
  exact Kallenberg.Internal.Martingale.measurable_eval_of_isProgressive hX hτ

end Evaluation

end Kallenberg

