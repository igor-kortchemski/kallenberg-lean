/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.Kernel.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Sub
public import Kallenberg.Internal.Measure.LebesgueStieltjes

/-! # Lebesgue measure, regularity and variation

[kallenberg2021], 2.3, 2.9, 2.16, 2.24, 3.2. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-- Classical decidability, local to this file. -/
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- [kallenberg2021], Lemma 2.3. Lebesgue outer measure has the interval length on every
bounded interval shape and infinite mass on every unbounded interval shape. -/
theorem Kallenberg.volume_toOuterMeasure_interval_lengths :
    (∀ a b : ℝ, volume.toOuterMeasure (Icc a b) = ENNReal.ofReal (b - a)) ∧
    (∀ a b : ℝ, volume.toOuterMeasure (Ico a b) = ENNReal.ofReal (b - a)) ∧
    (∀ a b : ℝ, volume.toOuterMeasure (Ioc a b) = ENNReal.ofReal (b - a)) ∧
    (∀ a b : ℝ, volume.toOuterMeasure (Ioo a b) = ENNReal.ofReal (b - a)) ∧
    volume.toOuterMeasure (univ : Set ℝ) = ∞ ∧
    (∀ a : ℝ, volume.toOuterMeasure (Ioi a) = ∞) ∧
    (∀ a : ℝ, volume.toOuterMeasure (Ici a) = ∞) ∧
    (∀ a : ℝ, volume.toOuterMeasure (Iio a) = ∞) ∧
    (∀ a : ℝ, volume.toOuterMeasure (Iic a) = ∞) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Real.volume_Icc, Real.volume_Ico, Real.volume_Ioc, Real.volume_Ioo,
      Real.volume_Ioi, Real.volume_Ici, Real.volume_Iio, Real.volume_Iic]

/-- [kallenberg2021], Corollary 2.9(ii). The two residuals after removing the lattice infimum
are singular, and infimum and supremum add to the sum of the two measures. -/
theorem Kallenberg.measure_inf_sup_relations {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    (μ - (μ ⊓ ν)) ⟂ₘ (ν - (μ ⊓ ν)) ∧ (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := by
  obtain ⟨s, hs, h1, h2⟩ :=
    Kallenberg.Internal.Measure.exists_measurableSet_restrict_le_restrict μ ν
  obtain ⟨hinf, hsup⟩ := Kallenberg.Internal.Measure.inf_eq_and_sup_eq_of_restrict_le hs h1 h2
  refine ⟨?_, ?_⟩
  · have hle1 : μ - μ ⊓ ν ≤ μ.restrict sᶜ := Measure.sub_le_of_le_add (by
      rw [hinf]
      calc μ = μ.restrict sᶜ + μ.restrict s := by
            rw [add_comm, Measure.restrict_add_restrict_compl hs]
        _ ≤ μ.restrict sᶜ + (μ.restrict s + ν.restrict sᶜ) :=
            add_le_add le_rfl (Measure.le_add_right le_rfl))
    have hle2 : ν - μ ⊓ ν ≤ ν.restrict s := Measure.sub_le_of_le_add (by
      rw [hinf]
      calc ν = ν.restrict s + ν.restrict sᶜ := (Measure.restrict_add_restrict_compl hs).symm
        _ ≤ ν.restrict s + (μ.restrict s + ν.restrict sᶜ) :=
            add_le_add le_rfl (Measure.le_add_left le_rfl))
    refine ⟨s, hs, ?_, ?_⟩
    · refine nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 hle1 s).trans ?_)
      rw [Measure.restrict_apply hs, inter_compl_self, measure_empty]
    · refine nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 hle2 sᶜ).trans ?_)
      rw [Measure.restrict_apply hs.compl, compl_inter_self, measure_empty]
  · rw [hinf, hsup]
    calc μ.restrict s + ν.restrict sᶜ + (ν.restrict s + μ.restrict sᶜ)
        = (μ.restrict s + μ.restrict sᶜ) + (ν.restrict s + ν.restrict sᶜ) := by abel
      _ = μ + ν := by
        rw [Measure.restrict_add_restrict_compl hs, Measure.restrict_add_restrict_compl hs]

/-- [kallenberg2021], Lemma 2.16. A finite-measure union of open real intervals admits a
finite disjoint selection whose total length is at least one quarter of the measure of the union. -/
theorem Kallenberg.exists_finite_disjoint_openIntervals_oneQuarter {ι : Type*}
    (I : ι → Set ℝ) (hI : ∀ i, ∃ a b : ℝ, I i = Ioo a b)
    (hG : volume (⋃ i, I i) < ∞) :
    ∃ (n : ℕ) (f : Fin n → ι),
      (∀ i j : Fin n, i ≠ j → Disjoint (I (f i)) (I (f j))) ∧
        volume (⋃ i, I i) / 4 ≤ ∑ k, volume (I (f k)) := by
  exact Kallenberg.Internal.Measure.exists_finite_disjoint_Ioo_quarter I hI hG

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 2.24(i), for a right-continuous function `F` of locally bounded
variation and its signed Stieltjes measure, finite on bounded sets: `F` is locally absolutely
continuous iff both Jordan components of the measure are absolutely continuous with respect to
Lebesgue measure. -/
theorem Kallenberg.locallyAbsolutelyContinuousFunction_iff_posPart_negPart_absolutelyContinuous {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F)
    (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    LocallyAbsolutelyContinuousFunction F ↔
      ν.posPart.1 ≪ (volume : Measure ℝ) ∧ ν.negPart.1 ≪ (volume : Measure ℝ) := by
  exact Kallenberg.Internal.Measure.locallyAbsolutelyContinuousFunction_iff_posPart_negPart ν hν

/-- [kallenberg2021], Theorem 2.24(ii), for a right-continuous function `F` of locally bounded
variation and its signed Stieltjes measure, finite on bounded sets: `F` is singular iff both Jordan
components of the measure are singular with respect to Lebesgue measure. -/
theorem Kallenberg.singularFunction_iff_posPart_negPart_mutuallySingular_volume {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F)
    (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    SingularFunction F ↔
      ν.posPart.1 ⟂ₘ (volume : Measure ℝ) ∧ ν.negPart.1 ⟂ₘ (volume : Measure ℝ) := by
  exact Kallenberg.Internal.Measure.singularFunction_iff_posPart_negPart hF hrc ν hν

/-- [kallenberg2021], Lemma 3.2(iii). An s-finite kernel is a countable sum of kernels whose
mass at every source point is at most one. -/
theorem ProbabilityTheory.Kernel.exists_forall_apply_univ_le_one_and_eq_sum {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (κ : ProbabilityTheory.Kernel S T) [ProbabilityTheory.IsSFiniteKernel κ] :
    ∃ κs : ℕ → ProbabilityTheory.Kernel S T,
      (∀ n s, κs n s univ ≤ 1) ∧ κ = ProbabilityTheory.Kernel.sum κs := by
  exact Kallenberg.Internal.Measure.exists_sum_le_one_of_isSFiniteKernel κ

/-- [kallenberg2021], Lemma 3.2(vii), without a separate nonemptiness assumption on the target. If
the source is empty the function is empty; otherwise a probability row supplies a target point. -/
theorem ProbabilityTheory.Kernel.exists_measurable_volume_map_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] (κ : ProbabilityTheory.Kernel S T)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ∃ f : S → unitInterval → T, Measurable (uncurry f) ∧
      ∀ s, volume.map (f s) = κ s := by
  cases isEmpty_or_nonempty S with
  | inl hS =>
      exact ⟨fun s _ ↦ hS.elim s, measurable_of_empty _, fun s ↦ hS.elim s⟩
  | inr hS =>
      let _ := hS
      let s₀ : S := Classical.ofNonempty
      let _ : Nonempty T := nonempty_of_isProbabilityMeasure (κ s₀)
      exact κ.exists_measurable_map_eq_unitInterval
