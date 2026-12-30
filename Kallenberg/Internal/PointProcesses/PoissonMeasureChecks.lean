/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: the function 1 - exp(-x) and Poisson processes

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- Check of `ENNReal.oneSubExpNeg`: it is `1 - e^{-x}` at the finite points `x`, and `1` at `∞`. -/
theorem oneSubExpNeg_spec :
    (∀ x : ℝ≥0, ENNReal.oneSubExpNeg x = ENNReal.ofReal (1 - Real.exp (-x))) ∧
      ENNReal.oneSubExpNeg ∞ = 1 := by
  constructor
  · intro x
    rw [ENNReal.oneSubExpNeg, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.exp_coe,
      ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  · simp [ENNReal.oneSubExpNeg]

/-- A Poisson process is almost surely finite on each measurable set of finite intensity. -/
lemma ae_apply_lt_top_of_isPoissonProcess {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} {B : Set S}
    (hξ : IsPoissonProcess ξ μ P) (hB : MeasurableSet B) (hμB : μ B ≠ ∞) :
    ∀ᵐ ω ∂P, ξ ω B < ∞ := by
  have h := hξ.hasLaw_apply B hB hμB
  apply ae_of_ae_map (p := fun x : ℝ≥0∞ ↦ x < ∞) h.aemeasurable
  rw [h.map_eq]
  refine (ae_map_iff (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop)
    (measurableSet_lt measurable_id measurable_const)).2 ?_
  exact Filter.Eventually.of_forall fun n ↦ ENNReal.natCast_lt_top n

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}

/-- Every Poisson process is defined on a probability space. -/
theorem isProbabilityMeasure_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P) :
    IsProbabilityMeasure P := by
  exact (hξ.hasLaw_apply ∅ MeasurableSet.empty (by simp)).isProbabilityMeasure

/-- The values of a Poisson process are almost surely σ-finite. -/
theorem ae_sigmaFinite_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P) :
    ∀ᵐ ω ∂P, SigmaFinite (ξ ω) := by
  let _ := hξ.sigmaFinite
  filter_upwards [ae_all_iff.2 fun n ↦ ae_apply_lt_top_of_isPoissonProcess hξ (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne] with ω hω
  exact ⟨⟨⟨spanningSets μ, fun _ ↦ Set.mem_univ _, hω, iUnion_spanningSets μ⟩⟩⟩

/-- The integral of a measurable nonnegative function against the product of two Poisson
processes is almost-everywhere measurable. -/
theorem aemeasurable_lintegral_prod_of_isPoissonProcess (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η ν P) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω ↦ ∫⁻ z, f z ∂(ξ ω).prod (η ω)) P := by
  classical
  let _ := hξ.sigmaFinite
  let _ := hη.sigmaFinite
  let Aξ : Set Ω := {ω | ∀ n, ξ ω (spanningSets μ n) < ∞}
  let Aη : Set Ω := {ω | ∀ n, η ω (spanningSets ν n) < ∞}
  have hAξ : MeasurableSet Aξ := by
    simp only [Aξ, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact ((Measure.measurable_coe (measurableSet_spanningSets μ n)).comp hξ.measurable)
      measurableSet_Iio
  have hAη : MeasurableSet Aη := by
    simp only [Aη, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact ((Measure.measurable_coe (measurableSet_spanningSets ν n)).comp hη.measurable)
      measurableSet_Iio
  let κξ : Kernel Ω S := ⟨ξ, hξ.measurable⟩
  let κη : Kernel Ω T := ⟨η, hη.measurable⟩
  let ξ' : Kernel Ω S := Kernel.piecewise hAξ κξ 0
  let η' : Kernel Ω T := Kernel.piecewise hAη κη 0
  have hξ'fin (n : ℕ) (ω : Ω) : ξ' ω (disjointed (spanningSets μ) n) < ∞ := by
    by_cases hω : ω ∈ Aξ
    · simpa [ξ', Kernel.piecewise_apply', hω, κξ] using
        (measure_mono (disjointed_subset _ _)).trans_lt (hω n)
    · simp [ξ', Kernel.piecewise_apply', hω]
  have hη'fin (n : ℕ) (ω : Ω) : η' ω (disjointed (spanningSets ν) n) < ∞ := by
    by_cases hω : ω ∈ Aη
    · simpa [η', Kernel.piecewise_apply', hω, κη] using
        (measure_mono (disjointed_subset _ _)).trans_lt (hω n)
    · simp [η', Kernel.piecewise_apply', hω]
  have hξ'sf : IsSFiniteKernel ξ' := by
    apply ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover ξ'
      (disjointed (spanningSets μ))
      (MeasurableSet.disjointed (measurableSet_spanningSets μ)) (disjoint_disjointed _)
    · rw [iUnion_disjointed, iUnion_spanningSets]
    · exact hξ'fin
  have hη'sf : IsSFiniteKernel η' := by
    apply ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover η'
      (disjointed (spanningSets ν))
      (MeasurableSet.disjointed (measurableSet_spanningSets ν)) (disjoint_disjointed _)
    · rw [iUnion_disjointed, iUnion_spanningSets]
    · exact hη'fin
  let _ := hξ'sf
  let _ := hη'sf
  have hmeas : Measurable (fun ω ↦ ∫⁻ z, f z ∂(ξ' ×ₖ η') ω) :=
    Measurable.lintegral_kernel_prod_right' (κ := ξ' ×ₖ η') (hf.comp measurable_snd)
  apply hmeas.aemeasurable.congr
  have hgoodξ : ∀ᵐ ω ∂P, ω ∈ Aξ := by
    simpa only [Aξ, Set.mem_ofPred_eq] using ae_all_iff.2 fun n ↦
      ae_apply_lt_top_of_isPoissonProcess hξ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne
  have hgoodη : ∀ᵐ ω ∂P, ω ∈ Aη := by
    simpa only [Aη, Set.mem_ofPred_eq] using ae_all_iff.2 fun n ↦
      ae_apply_lt_top_of_isPoissonProcess hη (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n).ne
  filter_upwards [hgoodξ, hgoodη] with ω hωξ hωη
  have hξ'eq : ξ' ω = ξ ω := by simp [ξ', Kernel.piecewise_apply, hωξ, κξ]
  have hη'eq : η' ω = η ω := by simp [η', Kernel.piecewise_apply, hωη, κη]
  rw [Kernel.prod_apply, hξ'eq, hη'eq]

/-- A Poisson process with boundedly finite intensity on a localized space is almost surely
boundedly finite. -/
theorem ae_isBoundedlyFinite_of_isPoissonProcess {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) :
    ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := by
  let _ := hξ.sigmaFinite
  filter_upwards [ae_all_iff.2 fun n ↦ ae_apply_lt_top_of_isPoissonProcess hξ (LocalizedSpace.measurableSet_seq n)
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
      (LocalizedSpace.isBounded_seq n)).ne] with ω hω
  exact Measure.isBoundedlyFinite_iff_seq.2 hω

end Kallenberg.Internal.PointProcesses
