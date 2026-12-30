/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ShiftTailFields
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.Measure.TotalVariation
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: The shift coupling fails on the space of all paths

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

/-- For a constant path, the time-averaged law obtained by shifting with `shiftPath` is the Dirac
mass at that constant path. -/
private theorem timeAveragedMap_shiftPath_dirac_const (c : ℝ) (t : ℝ≥0) :
    (Measure.dirac (fun _ : ℝ≥0 ↦ c)).timeAveragedMap
        (fun r : ℝ≥0 ↦ shiftPath (S := ℝ) r) t =
      Measure.dirac (fun _ : ℝ≥0 ↦ c) := by
  unfold Measure.timeAveragedMap
  have hconst :
      (fun s : ℝ≥0 ↦ (Measure.dirac (fun _ : ℝ≥0 ↦ c)).map
          (shiftPath (S := ℝ) (s * t))) =
        fun _ : ℝ≥0 ↦ Measure.dirac (fun _ : ℝ≥0 ↦ c) := by
    funext s
    rw [Measure.map_dirac' (measurable_shiftPath (S := ℝ) (s * t))]
    rfl
  rw [hconst, Measure.bind_const, Measure.restrict_apply_univ]
  have hmass : lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1) = 1 := by
    have hset : Set.Icc (0 : ℝ≥0) 1 = Set.Iic 1 := by
      ext x
      simp
    rw [hset, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    simp
  rw [hmass]
  simp

/-- Counterexample to [kallenberg2021], Theorem 25.25, read for all jointly measurable processes,
for the second group of conditions: (i') implies neither (ii') nor (iii') on the space of all paths.
Let `X = 0` and `Y = 1`. They have the same law on the invariant σ-field, which is trivial, but no
shifts of `X` and `Y` have the same law, whatever the random times on whatever probability spaces.
-/
theorem exists_eq_on_jointInvariants_shiftPath_not_identDistrib :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (Measurable fun q : ℝ≥0 × Ω ↦ X q.1 q.2) ∧
        (Measurable fun q : ℝ≥0 × Ω ↦ Y q.1 q.2) ∧
        (∀ A, MeasurableSet[MeasurableSpace.jointInvariants fun t : ℝ≥0 ↦ shiftPath (S := ℝ) t] A →
          P {ω | (fun t ↦ X t ω) ∈ A} = P {ω | (fun t ↦ Y t ω) ∈ A}) ∧
        (∀ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
          (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω) (τ : Ω₂ → ℝ≥0),
          MeasurePreserving π₁ P₁ P → MeasurePreserving π₂ P₂ P → Measurable σ → Measurable τ →
            ¬ IdentDistrib (fun ω ↦ shiftPath (σ ω) fun t ↦ X t (π₁ ω))
              (fun ω ↦ shiftPath (τ ω) fun t ↦ Y t (π₂ ω)) P₁ P₂) ∧
        ¬ Tendsto (fun t : ℝ≥0 ↦ etvDist
            ((P.map fun ω s ↦ X s ω).timeAveragedMap (fun r ↦ shiftPath r) t)
            ((P.map fun ω s ↦ Y s ω).timeAveragedMap (fun r ↦ shiftPath r) t)) atTop (𝓝 0) := by
  refine ⟨Unit, ⊤, Measure.dirac (), fun _ _ ↦ 0, fun _ _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact measurable_const
  · exact measurable_const
  · intro A hA
    rw [jointInvariants_shiftPath_nnreal_eq_bot (S := ℝ)] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp
  · intro Ω₁ _ P₁ π₁ σ Ω₂ _ P₂ π₂ τ hπ₁ _ _ _ hident
    let A : Set (ℝ≥0 → ℝ) := {x | x 0 = 0}
    have hA : MeasurableSet A := by
      dsimp [A]
      exact measurableSet_eq_fun (measurable_pi_apply (0 : ℝ≥0)) measurable_const
    have hmeas := hident.measure_mem_eq hA
    have hleft :
        (fun ω : Ω₁ ↦ shiftPath (σ ω) fun t : ℝ≥0 ↦ (0 : ℝ)) ⁻¹' A = Set.univ := by
      ext ω
      simp [A, shiftPath]
    have hright :
        (fun ω : Ω₂ ↦ shiftPath (τ ω) fun t : ℝ≥0 ↦ (1 : ℝ)) ⁻¹' A = ∅ := by
      ext ω
      simp [A, shiftPath]
    rw [hleft, hright, measure_empty] at hmeas
    have hP₁ : P₁ Set.univ = 1 := by
      simpa using hπ₁.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [hP₁] at hmeas
    exact one_ne_zero hmeas
  · let ν₀ : Measure (ℝ≥0 → ℝ) := Measure.dirac (fun _ : ℝ≥0 ↦ (0 : ℝ))
    let ν₁ : Measure (ℝ≥0 → ℝ) := Measure.dirac (fun _ : ℝ≥0 ↦ (1 : ℝ))
    have hlaw0 : (Measure.dirac () : Measure Unit).map (fun ω s ↦ (0 : ℝ)) = ν₀ := by
      simp [ν₀]
    have hlaw1 : (Measure.dirac () : Measure Unit).map (fun ω s ↦ (1 : ℝ)) = ν₁ := by
      simp [ν₁]
    intro hlim
    have hlim' : Tendsto (fun _ : ℝ≥0 ↦ etvDist ν₀ ν₁) atTop (𝓝 0) := by
      refine hlim.congr fun t ↦ ?_
      rw [hlaw0, hlaw1, timeAveragedMap_shiftPath_dirac_const 0 t,
        timeAveragedMap_shiftPath_dirac_const 1 t]
    have hzero : etvDist ν₀ ν₁ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := etvDist ν₀ ν₁)) hlim'
    have hA : MeasurableSet {x : ℝ≥0 → ℝ | x 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply (0 : ℝ≥0)) measurable_const
    have hge : (1 : ℝ≥0∞) ≤ etvDist ν₀ ν₁ := by
      have h := Kallenberg.Internal.Measure.apply_le_add_etvDist (μ := ν₀) (ν := ν₁) hA
      have h0 : ν₀ {x : ℝ≥0 → ℝ | x 0 = 0} = 1 :=
        Measure.dirac_apply_of_mem (a := fun _ : ℝ≥0 ↦ (0 : ℝ)) (s := {x | x 0 = 0}) (by simp)
      have h1 : ν₁ {x : ℝ≥0 → ℝ | x 0 = 0} = 0 := by
        rw [Measure.dirac_apply' (fun _ : ℝ≥0 ↦ (1 : ℝ)) hA,
          Set.indicator_of_notMem (by simp)]
      rw [h0, h1, zero_add] at h
      exact h
    rw [hzero] at hge
    exact one_ne_zero (le_antisymm hge zero_le)

end Kallenberg.Internal.ErgodicTheory
