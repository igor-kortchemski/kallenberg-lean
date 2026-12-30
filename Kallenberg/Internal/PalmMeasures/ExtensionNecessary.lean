/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.CircleLattice

/-! # Auxiliary results: A one-point source cannot produce a diffuse shift

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmShiftCouplings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- In Lemma 31.7 the extension of the space of the modified Palm version is needed. Let `T` be the
circle `ℝ/ℤ`, on which `ℝ` acts by translations, let `η` be uniform on `T`, and let `ξ` be the set
of the real numbers in the class `η`, with mass `1` at each point. The modified Palm version is
`(∑_k δ_k, 0)`. It is not random, so it can be defined on a space with one point; there `θ_σ η'` is
constant for every `σ`. -/
theorem exists_isModifiedPalmVersion_forall_not_identDistrib_vadd :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T) (ξ' : Unit → Measure (EuclideanSpace ℝ (Fin 1))) (η' : Unit → T),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧ IsVAddStationaryPair (EuclideanSpace ℝ (Fin 1)) ξ η P ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ IsModifiedPalmVersion ξ' η' (Measure.dirac ()) ξ η P ∧
          ∀ σ : Unit → EuclideanSpace ℝ (Fin 1), ¬ IdentDistrib (fun ω ↦ σ ω +ᵥ η' ω) η (Measure.dirac ()) P := by
  obtain ⟨T, mT, hSB, hAct, hMV, ξ, η, hprob, hrand, hηm, hstat, _, hsample, _, hver, hatom, _⟩ :=
    CircleLattice.exampleLaw
  have hpos : ∀ᵐ ω ∂((volume : Measure ℝ).restrict (Set.Ico 0 1)),
      0 < sampleIntensity ξ ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ω ∧
        sampleIntensity ξ ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ω < ∞ := by
    filter_upwards [hsample] with ω hω
    rw [hω]
    simp
  refine ⟨T, mT, hSB, hAct, hMV, ℝ, inferInstance, (volume : Measure ℝ).restrict (Set.Ico 0 1),
    ξ, η, fun _ : Unit ↦ ξ 0, fun _ : Unit ↦ η 0, hprob, hrand, hηm, hstat, hpos, hver, ?_⟩
  intro σ h
  let c : T := σ () +ᵥ η 0
  have hmeas : MeasurableSet ({c} : Set T) := measurableSet_singleton c
  have hEq := h.measure_mem_eq hmeas
  have hlhs : (Measure.dirac () : Measure Unit)
      ((fun ω : Unit ↦ σ ω +ᵥ (fun _ : Unit ↦ η 0) ω) ⁻¹' {c}) = 1 := by
    have hpre : (fun ω : Unit ↦ σ ω +ᵥ (fun _ : Unit ↦ η 0) ω) ⁻¹' {c} = Set.univ := by
      ext ω
      simp [c]
    rw [hpre]
    simp
  have hrhs : ((volume : Measure ℝ).restrict (Set.Ico 0 1)) (η ⁻¹' {c}) = 0 := by
    simpa [Set.preimage, Set.mem_singleton_iff] using hatom c
  rw [hlhs, hrhs] at hEq
  exact one_ne_zero hEq

end Kallenberg.Internal.PalmMeasures
