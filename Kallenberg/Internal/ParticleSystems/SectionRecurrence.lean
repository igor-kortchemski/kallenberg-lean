/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Auxiliary results: Recurrence of measurable sections

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology symmDiff

namespace Kallenberg.Internal.ParticleSystems.SectionRecurrence

private lemma exists_countable_sections {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {A : Set (I × Ω)} (hA : MeasurableSet A) :
    ∃ C : Set (Set Ω), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ t : I, MeasurableSet[MeasurableSpace.generateFrom C] (Prod.mk t ⁻¹' A) := by
  let C₀ : Set (Set (I × Ω)) :=
    Set.image2 (· ×ˢ ·) {s : Set I | MeasurableSet s} {t : Set Ω | MeasurableSet t}
  have hA' : MeasurableSet[MeasurableSpace.generateFrom C₀] A := by
    rw [show MeasurableSpace.generateFrom C₀ = Prod.instMeasurableSpace from generateFrom_prod]
    exact hA
  have hprop : ∀ B : Set (I × Ω), MeasurableSet[MeasurableSpace.generateFrom C₀] B →
      ∃ C : Set (Set Ω), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
        ∀ t : I, MeasurableSet[MeasurableSpace.generateFrom C] (Prod.mk t ⁻¹' B) := by
    intro B hB
    induction B, hB using MeasurableSpace.generateFrom_induction with
    | hC B hB =>
      rcases hB with ⟨s, -, t, ht, rfl⟩
      refine ⟨{t}, Set.countable_singleton t, by simpa using ht, fun x => ?_⟩
      by_cases hx : x ∈ s
      · rw [Set.mk_preimage_prod_right hx]
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton t)
      · rw [Set.mk_preimage_prod_right_eq_empty hx]
        exact MeasurableSpace.measurableSet_empty _
    | empty =>
      refine ⟨∅, Set.countable_empty, by simp, fun x => ?_⟩
      change MeasurableSet[MeasurableSpace.generateFrom (∅ : Set (Set Ω))] (∅ : Set Ω)
      exact MeasurableSpace.measurableSet_empty _
    | compl B _ ih =>
      rcases ih with ⟨C, hC, hCmeas, hsec⟩
      refine ⟨C, hC, hCmeas, fun x => ?_⟩
      rw [Set.preimage_compl]
      exact (hsec x).compl
    | iUnion f hf ih =>
      choose C hC hCmeas hsec using ih
      refine ⟨⋃ n, C n, Set.countable_iUnion hC, ?_, ?_⟩
      · intro s hs
        rcases Set.mem_iUnion.mp hs with ⟨n, hn⟩
        exact hCmeas n s hn
      · intro x
        rw [Set.preimage_iUnion]
        refine MeasurableSet.iUnion fun n => ?_
        have hle : MeasurableSpace.generateFrom (C n) ≤ MeasurableSpace.generateFrom (⋃ n, C n) :=
          MeasurableSpace.generateFrom_mono (Set.subset_iUnion C n)
        exact hle _ (hsec n x)
  exact hprop A hA'

/-- A measurable family of sets, viewed as a probability-valued function of the parameter, is
recurrent along almost every direction: for almost every `t` and every `ε > 0`, the set of `s`
whose section is within `ε` of the section at `t` has positive `lam₀`-measure. -/
theorem recurrent {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {P : Measure Ω} [IsProbabilityMeasure P] (lam₀ : Measure I)
    {A : Set (I × Ω)} (hA : MeasurableSet A) :
    ∀ᵐ t ∂lam₀, ∀ ε : ℝ, 0 < ε →
      0 < lam₀ {s | P ((Prod.mk t ⁻¹' A) ∆ (Prod.mk s ⁻¹' A)) < ENNReal.ofReal ε} := by
  let m₀ : MeasurableSpace Ω := ‹MeasurableSpace Ω›
  obtain ⟨C, hCcount, hCmeas, hCsec⟩ := exists_countable_sections hA
  let m' : MeasurableSpace Ω := MeasurableSpace.generateFrom C
  have hle : m' ≤ m₀ := MeasurableSpace.generateFrom_le hCmeas
  have hCG : @MeasurableSpace.CountablyGenerated Ω m' := ⟨⟨C, hCcount, rfl⟩⟩
  have htrim_fin : IsFiniteMeasure (P.trim hle) := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq hle MeasurableSet.univ]
    simp
  have hSF : SigmaFinite (P.trim hle) := IsFiniteMeasure.toSigmaFinite (P.trim hle)
  have hsep : IsSeparable (P.trim hle) := isSeparable_of_sigmaFinite (P.trim hle)
  obtain ⟨𝒜, h𝒜count, h𝒜⟩ := exists_countable_measureDense (P.trim hle)
  let cell : Set Ω → ℚ → Set I := fun B r =>
    {s | P ((Prod.mk s ⁻¹' A) ∆ B) < ENNReal.ofReal (r : ℝ)}
  have hcount_A : Countable 𝒜 := h𝒜count.to_subtype
  let cellOf : (B : 𝒜) → {r : ℚ // 0 < r} → Set I := fun B r => cell B.1 r.1
  let bad : Set I := ⋃ p : 𝒜 × {r : ℚ // 0 < r},
    if lam₀ (cellOf p.1 p.2) = 0 then cellOf p.1 p.2 else ∅
  have hbad_null : lam₀ bad = 0 := by
    apply measure_iUnion_null
    intro p
    by_cases hp : lam₀ (cellOf p.1 p.2) = 0
    · simp [hp]
    · simp [hp]
  rw [ae_iff]
  refine measure_mono_null ?_ hbad_null
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  push Not at ht
  rcases ht with ⟨ε, hε, hnotpos⟩
  have hS_zero :
      lam₀ {s | P ((Prod.mk t ⁻¹' A) ∆ (Prod.mk s ⁻¹' A)) < ENNReal.ofReal ε} = 0 :=
    nonpos_iff_eq_zero.mp hnotpos
  obtain ⟨rq, hrq0, hrqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  have hrq0' : 0 < rq := by exact_mod_cast hrq0
  have h2rq : 2 * (rq : ℝ) < ε := by linarith
  let At : Set Ω := Prod.mk t ⁻¹' A
  have hAtm : MeasurableSet At := hCsec t
  have hAt_ne_top : (P.trim hle) At ≠ ∞ := measure_ne_top (P.trim hle) At
  obtain ⟨B, hBmem, hBapprox⟩ := h𝒜.approx At hAtm hAt_ne_top (rq : ℝ) hrq0
  have hBm : MeasurableSet B := h𝒜.measurable B hBmem
  have hABm : MeasurableSet (At ∆ B) := hAtm.symmDiff hBm
  have hAB_eq : (P.trim hle) (At ∆ B) = P (At ∆ B) :=
    trim_measurableSet_eq hle hABm
  have hAtB : P (At ∆ B) < ENNReal.ofReal (rq : ℝ) := by
    rwa [hAB_eq] at hBapprox
  have htcell : t ∈ cell B rq := hAtB
  have hcell_sub : cell B rq ⊆
      {s | P ((Prod.mk t ⁻¹' A) ∆ (Prod.mk s ⁻¹' A)) < ENNReal.ofReal ε} := by
    intro s hs
    have h1 : P (At ∆ (Prod.mk s ⁻¹' A)) ≤
        P (At ∆ B) + P (B ∆ (Prod.mk s ⁻¹' A)) :=
      measure_symmDiff_le At B (Prod.mk s ⁻¹' A)
    have h2 : P (B ∆ (Prod.mk s ⁻¹' A)) = P ((Prod.mk s ⁻¹' A) ∆ B) := by
      rw [symmDiff_comm]
    rw [h2] at h1
    have hlt : P (At ∆ (Prod.mk s ⁻¹' A)) <
        ENNReal.ofReal (rq : ℝ) + ENNReal.ofReal (rq : ℝ) :=
      lt_of_le_of_lt h1 (ENNReal.add_lt_add hAtB hs)
    have hsum : ENNReal.ofReal (rq : ℝ) + ENNReal.ofReal (rq : ℝ) =
        ENNReal.ofReal (2 * (rq : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsum] at hlt
    exact lt_trans hlt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr h2rq)
  have hcell_zero : lam₀ (cell B rq) = 0 :=
    nonpos_iff_eq_zero.mp (le_trans (measure_mono hcell_sub) (le_of_eq hS_zero))
  let p0 : 𝒜 × {r : ℚ // 0 < r} := (⟨B, hBmem⟩, ⟨rq, hrq0'⟩)
  refine Set.mem_iUnion.mpr ⟨p0, ?_⟩
  have hcellOf : cellOf p0.1 p0.2 = cell B rq := rfl
  simp [hcellOf, hcell_zero, htcell]

end Kallenberg.Internal.ParticleSystems.SectionRecurrence
