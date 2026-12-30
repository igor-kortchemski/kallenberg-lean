/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.GaussianModels
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Auxiliary results: Coordinate kernels and scalar multiples

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Check of `HasMalliavinDerivativeProcess`: a Gaussian coordinate has its kernel as process
derivative. -/
theorem hasMalliavinDerivativeProcess_coordinate [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (h : Lp ℝ 2 μ) :
    HasMalliavinDerivativeProcess ζ P (ζ h) (fun t _ ↦ h t) := by
  refine ⟨fun _ : Ω ↦ h, ?_, ?_⟩
  · exact hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by simp)
      (isSmoothCylinderDerivative_coordinate ζ h)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp (fun z : T × Ω ↦ h z.1) 2 (μ.prod P)
      exact (Lp.memLp h).comp_fst P
    · change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun z : T × Ω ↦ h z.1) (μ.prod P)
      have hstrong : @StronglyMeasurable (T × Ω) ℝ _
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (fun z : T × Ω ↦ h z.1) := by
        exact @StronglyMeasurable.comp_measurable T ℝ (T × Ω) _ (inferInstance : MeasurableSpace T)
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (⇑h) Prod.fst (Lp.stronglyMeasurable h)
          (@measurable_fst T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
      exact hstrong.aestronglyMeasurable
    · exact ⟨memLp_const h, aestronglyMeasurable_const⟩
    · intro k
      apply Filter.Eventually.of_forall
      intro ω
      change (∫ t : T, k t * h t ∂μ) = inner ℝ h k
      rw [L2.inner_def]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change k t * h t = inner ℝ (h t) (k t)
      rw [Real.inner_apply]
      ring

/-- A scalar multiple of a fixed `L²` direction by a Gaussian measurable variable is represented by
the product process `(t, ω) ↦ h t * a ω`. -/
theorem CoordinateGraph.rank [SigmaFinite μ] [IsProbabilityMeasure P]
    (h : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : MemGaussianLp ζ a 2 P) :
    IsLpProcessVersion ζ P (fun t w ↦ h t * a w) (fun w ↦ a w • h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change MemLp (fun z : T × Ω ↦ h z.1 * a z.2) 2 (μ.prod P)
    have h_ae : AEStronglyMeasurable (fun z : T × Ω ↦ h z.1 * a z.2) (μ.prod P) := by
      exact (Lp.aestronglyMeasurable h).comp_fst (ν := P).mul
        (ha.1.aestronglyMeasurable.comp_snd (μ := μ))
    have h_int_hsq : Integrable (fun t : T ↦ h t ^ 2) μ := (Lp.memLp h).integrable_sq
    have h_int_asq : Integrable (fun w : Ω ↦ a w ^ 2) P := ha.1.integrable_sq
    have h_int : Integrable (fun z : T × Ω ↦ h z.1 ^ 2 * a z.2 ^ 2) (μ.prod P) :=
      h_int_hsq.mul_prod h_int_asq
    rw [memLp_two_iff_integrable_sq h_ae]
    simpa [mul_pow] using h_int
  · change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      (fun z : T × Ω ↦ h z.1 * a z.2) (μ.prod P)
    obtain ⟨g, hg, hag⟩ := ha.2
    have hstrong : @StronglyMeasurable (T × Ω) ℝ _
        ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
        (fun z : T × Ω ↦ h z.1 * g z.2) := by
      have hfst : @StronglyMeasurable (T × Ω) ℝ _
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (fun z : T × Ω ↦ h z.1) := by
        exact @StronglyMeasurable.comp_measurable T ℝ (T × Ω) _ (inferInstance : MeasurableSpace T)
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (⇑h) Prod.fst (Lp.stronglyMeasurable h)
          (@measurable_fst T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
      have hsnd : @StronglyMeasurable (T × Ω) ℝ _
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (fun z : T × Ω ↦ g z.2) := by
        exact @StronglyMeasurable.comp_measurable Ω ℝ (T × Ω) _ (processMeasurableSpace ζ)
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          g Prod.snd hg
          (@measurable_snd T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
      exact hfst.mul hsnd
    refine ⟨fun z : T × Ω ↦ h z.1 * g z.2, hstrong, ?_⟩
    have hqmp : QuasiMeasurePreserving Prod.snd (μ.prod P) P := by
      exact @Measure.quasiMeasurePreserving_snd T Ω (inferInstance : MeasurableSpace T) m μ P
    filter_upwards [hqmp.ae_eq_comp hag] with z hz
    have hz' : a z.2 = g z.2 := hz
    rw [hz']
  · have hmem : MemLp (fun w : Ω ↦ a w • h) 2 P := by
      have hbound : MemLp (fun w : Ω ↦ ‖a w‖ * ‖h‖) 2 P :=
        (ha.1.norm).mul_const ‖h‖
      refine hbound.of_le (ha.1.aestronglyMeasurable.smul_const h) ?_
      filter_upwards with w
      rw [norm_smul]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ⟨hmem, ha.2.smul_const h⟩
  · intro k
    apply Filter.Eventually.of_forall
    intro ω
    change (∫ t : T, k t * (h t * a ω) ∂μ) = inner ℝ (a ω • h) k
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (a ω) h] with t ht
    have ht' : (a ω • h) t = a ω * h t := by
      simpa [Pi.smul_apply, smul_eq_mul] using ht
    rw [Real.inner_apply, ht']
    ring

end
end Kallenberg.Internal.MalliavinCalculus
