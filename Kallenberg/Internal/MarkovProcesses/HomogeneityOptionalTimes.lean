/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.HittingTimes
public import Kallenberg.Internal.Markov.Shift

/-! # Finite optional times, and right-continuous processes evaluated at them

* `measurable_of_isStoppingTime_nnreal`: an optional time with values in `ℝ≥0` is measurable.
* `measurableSet_inter_lt`: for a right-continuous filtration, `A ∩ {τ < t} ∈ 𝓕 t` when `A ∈ 𝓕_τ`.
* `measurable_uncurry_Iic_of_isRightContinuous`: a right-continuous process is jointly measurable on
  `[0, t] × Ω`, for any σ-field for which its values up to time `t` are measurable.
* `measurable_eval_ambientSpace`: the value of an adapted right-continuous process at a finite
  optional time `τ` is `𝓕_τ`-measurable. -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An optional time with values in `ℝ≥0` is measurable. -/
theorem measurable_of_isStoppingTime_nnreal {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable τ :=
  (WithTop.measurable_untopD 0).comp hτ.measurable'

/-- For a right-continuous filtration, `A ∩ {τ < t} ∈ 𝓕 t` for all `t` when `A ∈ 𝓕_τ`. -/
theorem measurableSet_inter_lt [𝓕.IsRightContinuous] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : A ∩ {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp
    rw [h]
    exact @MeasurableSet.empty _ (𝓕 0)
  · exact ((Kallenberg.Internal.Martingale.measurableSet_ambientSpace_iff_lt hτ A).1 hA).2 t
      (pos_iff_ne_zero.2 ht)

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}

/-- A right-continuous process whose values up to time `t` are measurable is jointly measurable on
`[0, t] × Ω`. -/
theorem measurable_uncurry_Iic_of_isRightContinuous {t : ℝ≥0} (hX : ∀ s ≤ t, Measurable (X s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ X s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ X p.1 p.2 := by
  have hr (ω : Ω) : IsRightContinuous fun s ↦ X (min s t) ω := fun s ↦ by
    have h₁ : ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici (min s t)) (min s t) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ X s ω) (f := fun s ↦ min s t) h₁
      (continuous_id.min continuous_const).continuousWithinAt
      fun r hr ↦ min_le_min_right t (Set.mem_Ioi.1 hr).le
  have h := Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun s (p : Set.Iic t × Ω) ↦ X (min s t) p.2)
    (fun s ↦ (hX _ (min_le_right s t)).comp measurable_snd) (fun p ↦ hr p.2)
    (ρ := fun p ↦ (p.1 : ℝ≥0)) (measurable_subtype_coe.comp measurable_fst)
  convert h using 2 with p
  exact congrArg (X · p.2) (min_eq_left (show (p.1 : ℝ≥0) ≤ t from p.1.2)).symm

/-- The value at a finite optional time `τ` of an adapted right-continuous process is measurable for
the σ-field `𝓕_τ`. -/
theorem measurable_eval_ambientSpace (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
  Kallenberg.Internal.Martingale.measurable_eval_of_isProgressive
    (fun t ↦ measurable_uncurry_Iic_of_isRightContinuous (m := 𝓕 t)
      (fun s hs ↦ (hX s).mono (𝓕.mono hs) le_rfl) hrc) hτ

end Kallenberg.Internal.MarkovProcesses
