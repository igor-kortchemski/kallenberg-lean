/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.KernelTransformComposition
public import Kallenberg.ParticleSystems.DefinitionsNullArrays
-- `import all` for the private `tendsto_integral_expNeg_mul_indicator`
import all Kallenberg.Internal.PointProcesses.KernelTransformComposition

/-! # Auxiliary results: Finiteness and equality from Laplace comparisons

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.LaplaceOrder

variable {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X : Ω → Measure S} {Y : Ω' → Measure S}

/-- Finiteness from Laplace dominance: if a measurable random measure `Y` dominates a random measure
`X` in Laplace order at every nonnegative measurable function with bounded support, then `Y` is
almost surely finite on bounded sets. -/
theorem finite (hX : IsRandomMeasure X P) (hY : Measurable Y)
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X ω) ∂P) ≤ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂Y ω) ∂Q) :
    IsRandomMeasure Y Q := by
  refine ⟨hY, ?_⟩
  have hstep : ∀ k : ℕ, ∀ᵐ ω' ∂Q, Y ω' (LocalizedSpace.seq S k) ≠ ∞ := by
    intro k
    set B : Set S := LocalizedSpace.seq S k with hBdef
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq k
    have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq k
    let t : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have hle : ∀ n : ℕ, ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂P ≤
        ∫ ω', ENNReal.expNeg ((t n : ℝ≥0∞) * Y ω' B) ∂Q := by
      intro n
      let f : S → ℝ≥0 := B.indicator (fun _ => t n)
      have hf : Measurable f := measurable_const.indicator hB
      have hsupp : Bornology.IsBounded (Function.support f) :=
        hBb.subset Set.support_indicator_subset
      have hfn := h f hf hsupp
      have hfeq : ∀ s : S, (f s : ℝ≥0∞) = B.indicator (fun _ => (t n : ℝ≥0∞)) s := by
        intro s
        by_cases hs : s ∈ B <;> simp [f, hs]
      have hint : ∀ μ : Measure S, ∫⁻ s, (f s : ℝ≥0∞) ∂μ = (t n : ℝ≥0∞) * μ B := by
        intro μ
        rw [lintegral_congr fun s => hfeq s, lintegral_indicator_const hB (t n : ℝ≥0∞)]
      calc ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂P
          = ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂X ω) ∂P := by
              refine integral_congr_ae ?_
              filter_upwards with ω
              rw [hint (X ω)]
        _ ≤ ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂Y ω') ∂Q := hfn
        _ = ∫ ω', ENNReal.expNeg ((t n : ℝ≥0∞) * Y ω' B) ∂Q := by
              refine integral_congr_ae ?_
              filter_upwards with ω'
              rw [hint (Y ω')]
    have hPX : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂P)
        atTop (𝓝 (P.real {ω | X ω B ≠ ∞})) := by
      simpa [t] using
        (Kallenberg.Internal.PointProcesses.tendsto_integral_expNeg_mul_indicator (Q := P) hX.measurable hB)
    have hQY : Tendsto (fun n : ℕ => ∫ ω', ENNReal.expNeg ((t n : ℝ≥0∞) * Y ω' B) ∂Q)
        atTop (𝓝 (Q.real {ω' | Y ω' B ≠ ∞})) := by
      simpa [t] using
        (Kallenberg.Internal.PointProcesses.tendsto_integral_expNeg_mul_indicator (Q := Q) hY hB)
    have hPae : ∀ᵐ ω ∂P, X ω B ≠ ∞ := by
      filter_upwards [hX.ae_isBoundedlyFinite] with ω hω
      exact (hω.measure_lt_top_of_isBounded hBb).ne
    have hPset : MeasurableSet {ω | X ω B ≠ ∞} := by
      have hm : Measurable (fun ω : Ω => X ω B) := (Measure.measurable_coe hB).comp hX.measurable
      have hpre : (fun ω : Ω => X ω B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω | X ω B ≠ ∞} := by
        ext ω
        simp
      rw [← hpre]
      exact hm (MeasurableSet.compl (measurableSet_singleton ∞))
    have hPreal : P.real {ω | X ω B ≠ ∞} = 1 := by
      have hPone : P {ω | X ω B ≠ ∞} = 1 := (mem_ae_iff_prob_eq_one hPset).mp hPae
      rw [Measure.real_def, hPone, ENNReal.toReal_one]
    have hQge : 1 ≤ Q.real {ω' | Y ω' B ≠ ∞} := by
      have hlim := le_of_tendsto_of_tendsto' hPX hQY hle
      rwa [hPreal] at hlim
    have hQle : Q.real {ω' | Y ω' B ≠ ∞} ≤ 1 := by
      rw [Measure.real_def]
      calc (Q {ω' | Y ω' B ≠ ∞}).toReal ≤ (1 : ℝ≥0∞).toReal := by
            refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
            calc Q {ω' | Y ω' B ≠ ∞} ≤ Q Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
        _ = 1 := ENNReal.toReal_one
    have hQreal : Q.real {ω' | Y ω' B ≠ ∞} = 1 := le_antisymm hQle hQge
    have hQset : MeasurableSet {ω' | Y ω' B ≠ ∞} := by
      have hm : Measurable (fun ω' : Ω' => Y ω' B) := (Measure.measurable_coe hB).comp hY
      have hpre : (fun ω' : Ω' => Y ω' B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω' | Y ω' B ≠ ∞} := by
        ext ω'
        simp
      rw [← hpre]
      exact hm (MeasurableSet.compl (measurableSet_singleton ∞))
    have hQone : Q {ω' | Y ω' B ≠ ∞} = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp (by simpa [Measure.real_def] using hQreal)
    exact (mem_ae_iff_prob_eq_one (μ := Q) hQset).mpr hQone
  have hall : ∀ᵐ ω' ∂Q, ∀ k : ℕ, Y ω' (LocalizedSpace.seq S k) ≠ ∞ := ae_all_iff.2 hstep
  filter_upwards [hall] with ω' hω'
  exact Measure.isBoundedlyFinite_iff_seq.2 (fun k => lt_top_iff_ne_top.mpr (hω' k))

end Kallenberg.Internal.ParticleSystems.LaplaceOrder
