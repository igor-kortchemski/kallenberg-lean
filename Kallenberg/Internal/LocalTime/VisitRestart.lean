/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Internal.Markov.Shift
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Kallenberg.Internal.LocalTime.RegenerativeVisitSets
import all Kallenberg.Internal.LocalTime.RegenerativeVisitSets

/-! # Auxiliary results: Regeneration on a stopping event and clock hypotheses

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LongExcursionRows`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

universe u v

/-- Helper for [kallenberg2021], Lemma 29.9: an auxiliary clock `L` for a regenerative path `X` at
the state `a`. It is adapted, almost surely starts at `0`, is nondecreasing and continuous, and its
measure is carried by the closure of the visit set of `a`. Its increments after any optional time at
which the path is at `a` are a measurable function of the shifted path, independent of the optional
time. -/
def ShiftClock {Ω : Type u} [m : MeasurableSpace Ω] {S : Type v} [TopologicalSpace S] [MeasurableSpace S]
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (a : S) (X : Ω → CadlagPath S) (L : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted 𝓕 L ∧
    (∀ᵐ ω ∂P, L 0 ω = 0 ∧ Monotone (L · ω) ∧ Continuous (L · ω) ∧
      (pathMeasure (L · ω)).support ⊆ closure ((X ω).timesAt a)) ∧
    ∃ f : ℝ≥0 → CadlagPath S → ℝ, (∀ t, AEMeasurable (f t) (P.map X)) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = s →
        (X ω).1 s = a → ∀ t, L (s + t) ω - L s ω = f t ((X ω).shift s)

section VisitRestart

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}
  (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
  (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [PolishSpace S] [BorelSpace S] in
/-- A random path whose coordinates are adapted is measurable into the space of càdlàg paths. -/
theorem measurable_path (h : Adapted 𝓕 fun t ω ↦ (X ω).1 t) : Measurable X := by
  have hp : Measurable fun ω ↦ (X ω).1 :=
    measurable_pi_iff.mpr fun t ↦ (h t).mono (𝓕.le t) le_rfl
  exact Measurable.subtype_mk (p := IsCadlag) hp (h := fun ω ↦ (X ω).2)

include h𝓕 hX h0 in
/-- Used for [kallenberg2021], Lemma 29.9: the law of the path shifted at an optional time `τ` on an
event `E` of `𝓕_τ`, on which `τ` is finite and the path is at `a`, is `P E` times the law of `X`. -/
theorem map_shift_restrict
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {E : Set Ω}
    (hE : MeasurableSet[hτ.ambientSpace] E)
    (hv : ∀ᵐ ω ∂P, ω ∈ E → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a) :
    (P.restrict E).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0)) = P E • P.map X := by
  have _ := h𝓕
  have _ : 𝓕.IsRightContinuous := inferInstance
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hXm : Measurable X := measurable_path hX.adapted
  have hτm : Measurable τ :=
    (Kallenberg.measurable_ambientSpace hτ).mono (fun _ hA ↦ hA.1) le_rfl
  let σ : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  have hσ : Measurable σ := hτm.untopD 0
  have hXcoord : ∀ t : ℝ≥0, Measurable fun ω ↦ (X ω).1 t := fun t ↦
    (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXrc : ∀ ω, IsRightContinuous fun t : ℝ≥0 ↦ (X ω).1 t := fun ω ↦
    (hX.isCadlag ω).isRightContinuous
  have hshiftVal : Measurable fun ω ↦ shiftPath (σ ω) (fun t ↦ (X ω).1 t) :=
    Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hXcoord hXrc hσ
  have hshift : Measurable fun ω ↦ (X ω).shift (σ ω) :=
    Measurable.subtype_mk (p := IsCadlag) hshiftVal
      (h := fun ω ↦ (CadlagPath.shift (σ ω) (X ω)).2)
  have hle : hτ.ambientSpace ≤ m := fun _ hA ↦ hA.1
  have hEm : MeasurableSet E := hE.1
  ext C hC
  obtain ⟨B, hB, rfl⟩ : ∃ B : Set (ℝ≥0 → S), MeasurableSet B ∧ Subtype.val ⁻¹' B = C := hC
  have hCmeas : MeasurableSet (Subtype.val ⁻¹' B : Set (CadlagPath S)) :=
    hB.preimage measurable_subtype_coe
  have hlaw : R.real B = (P.map X).real (Subtype.val ⁻¹' B) := by
    rw [real_measure_eq_map_path_of_isRegenerativeAt hX h0 hB, measureReal_def, measureReal_def,
      Measure.map_apply hXm hCmeas]
    exact congrArg ENNReal.toReal (Measure.map_apply (measurable_subtype_coe.comp hXm) hB)
  let T : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ (X ω).1 t) ∈ B}
  have hT : MeasurableSet T := hshift hCmeas
  let A : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ (X ω).1 t) ∈ B ∧ τ ω ≠ ⊤}
  have hA : MeasurableSet A := hT.inter hτ.measurableSet_eq_top.compl
  have hτσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω := by
    intro ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
    dsimp only [σ]
    rw [← hr, WithTop.untopD_coe]
  have hc := hX.condProb_shift τ hτ σ (B := B) hB hτσ
  have h1 : ∫ ω in E, (P⟦A | hτ.ambientSpace⟧) ω ∂P = P.real E * R.real B := by
    have he : ∀ᵐ ω ∂P.restrict E, (P⟦A | hτ.ambientSpace⟧) ω = R.real B := by
      filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hv, ae_restrict_mem hEm] with
        ω hcω hvω hωE
      exact hcω (hvω hωE).1 (hvω hωE).2
    rw [integral_congr_ae he, setIntegral_const, smul_eq_mul]
  have h2 : ∫ ω in E, (P⟦A | hτ.ambientSpace⟧) ω ∂P = P.real (A ∩ E) := by
    rw [setIntegral_condExp hle ((integrable_const (1 : ℝ)).indicator hA) hE,
      integral_indicator_const _ hA, measureReal_restrict_apply hA, smul_eq_mul, mul_one]
  have hAE : A ∩ E =ᵐ[P] T ∩ E := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hv] with ω hvω
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (hvω h.2).1⟩, h.2⟩⟩
  rw [Measure.map_apply hshift hCmeas, Measure.restrict_apply (hshift hCmeas),
    Measure.smul_apply, smul_eq_mul]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  change P.real (T ∩ E) = P.real E * (P.map X).real (Subtype.val ⁻¹' B)
  rw [← measureReal_congr hAE, ← h2, h1, ← hlaw]

end VisitRestart

end Kallenberg.Internal.LocalTime
