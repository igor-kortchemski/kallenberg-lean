/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! # Auxiliary results on laws, Jensen's inequality and trivial σ-fields

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4: finite-dimensional laws on
two spaces (4.2), Jensen's inequality without integrability (4.5), trivial σ-fields (4.9). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

/-- An integrable lower bound controls the negative part of a measurable real function. -/
lemma integrable_neg_part_of_integrable_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (hgf : g ≤ᵐ[μ] f) :
    Integrable (fun ω ↦ max (-f ω) 0) μ := by
  refine hg.neg_part.mono_nonneg (hf.neg.sup aestronglyMeasurable_const)
    (Eventually.of_forall fun _ ↦ le_max_right _ _) ?_
  filter_upwards [hgf] with ω hω using max_le_max (neg_le_neg hω) le_rfl

/-- If the negative part is integrable, failure of integrability forces an infinite
integral of the positive part. -/
lemma lintegral_ofReal_eq_top_of_not_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hn : Integrable (fun ω ↦ max (-f ω) 0) μ) (hi : ¬ Integrable f μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∞ := by
  by_contra h
  have hp : Integrable (fun ω ↦ max (f ω) 0) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hf.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ le_max_right _ _)).1
    have he (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]
      · rw [max_eq_left hx]
    change ∫⁻ a, ENNReal.ofReal (max (f a) 0) ∂μ ≠ ∞
    simpa only [he] using h
  apply hi
  convert hp.sub hn using 1
  ext ω
  dsimp
  rcases le_total (f ω) 0 with hω | hω
  · rw [max_eq_right hω, max_eq_left (neg_nonneg.mpr hω)]
    ring
  · rw [max_eq_left hω, max_eq_right (neg_nonpos.mpr hω)]
    ring

end MeasureTheory

/-- A continuous convex function of an integrable random vector has integrable negative part. -/
lemma ConvexOn.integrable_neg_part_comp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} (hX : Integrable X μ)
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hfc : Continuous f) :
    Integrable (fun ω ↦ max (-f (X ω)) 0) μ := by
  obtain ⟨l, c, hl, _⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ)
    (x := (0 : E)) (a := f 0 - 1) (mem_univ _) (by linarith) isClosed_univ
    hfc.continuousOn.lowerSemicontinuousOn hf
  apply integrable_neg_part_of_integrable_lower_bound
    (hfc.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    ((l.integrable_comp hX).add (integrable_const c))
  exact Eventually.of_forall fun ω ↦ hl ⟨X ω, mem_univ _⟩
