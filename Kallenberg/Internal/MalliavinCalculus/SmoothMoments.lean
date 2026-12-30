/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Auxiliary results: Moments and inclusion of smooth graph pairs

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A smooth-cylinder derivative has a deterministic pointwise norm bound. -/
theorem SmoothMoments.gradBound {ζ : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative ζ ξ U) : ∃ C : ℝ, ∀ w, ‖U w‖ ≤ C := by
  classical
  obtain ⟨n, a, f, _hf, ⟨C, hC⟩, _hξ, rfl⟩ := h
  refine ⟨|C| * ∑ i, ‖a i‖, fun w ↦ ?_⟩
  calc
    ‖∑ i, partialDeriv i f (fun j ↦ ζ (a j) w) • a i‖ ≤
        ∑ i, ‖partialDeriv i f (fun j ↦ ζ (a j) w) • a i‖ := norm_sum_le _ _
    _ = ∑ i, ‖partialDeriv i f (fun j ↦ ζ (a j) w)‖ * ‖a i‖ := by
      simp only [norm_smul]
    _ ≤ ∑ i, |C| * ‖a i‖ := by
      gcongr with i
      exact (hC i _).trans (le_abs_self C)
    _ = |C| * ∑ i, ‖a i‖ := by rw [Finset.mul_sum]

/-- The smooth-cylinder graph is contained in its closure: a smooth cylinder variable is
differentiable in every `L^p`, with the derivative given by any of its representations. -/
theorem hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {p : ℝ≥0∞} (hp_top : p ≠ ∞) {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative ζ ξ U) : HasMalliavinDerivative ζ P p ξ U := by
  classical
  obtain ⟨C, hC⟩ := SmoothMoments.gradBound h
  have hrepr := h
  obtain ⟨n, a, f, hf, hb, hξ, hU⟩ := h
  subst ξ
  subst U
  obtain ⟨L, hLip, -⟩ := CylinderComposition.bound hf.differentiable_one hb
  let Z : Ω → (Fin n → ℝ) := fun w i ↦ ζ (a i) w
  let q : ℝ≥0∞ := max 1 p
  have hq_top : q ≠ ∞ := max_ne_top (by simp) hp_top
  have hpq : p ≤ q := le_max_right _ _
  have hcoord (i : Fin n) : MemLp (ζ (a i)) q P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval (a i)).memLp hq_top
  have hZ_ae : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact (hζ.isGaussianProcess.hasGaussianLaw_eval (a i)).aemeasurable
  have hξ_aes : AEStronglyMeasurable (fun w ↦ f (Z w)) P := by
    exact (hf.continuous.measurable.comp_aemeasurable hZ_ae).aestronglyMeasurable
  have hnorm (w : Ω) : ‖f (Z w)‖ ≤ |f 0| + (L : ℝ) * ∑ i, ‖ζ (a i) w‖ := by
    have hnormZ : ‖Z w‖ ≤ ∑ i, ‖Z w i‖ := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (Z w i))).2
      intro i
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (Z w j)) (Finset.mem_univ i)
    calc
      ‖f (Z w)‖ = |f (Z w) - f 0 + f 0| := by congr 1; ring
      _ ≤ |f (Z w) - f 0| + |f 0| := abs_add_le _ _
      _ = dist (f (Z w)) (f 0) + |f 0| := by rw [Real.dist_eq]
      _ ≤ (L : ℝ) * dist (Z w) 0 + |f 0| := add_le_add_left (hLip.dist_le_mul _ _) _
      _ = |f 0| + (L : ℝ) * ‖Z w‖ := by rw [dist_zero_right]; ring
      _ ≤ |f 0| + (L : ℝ) * ∑ i, ‖ζ (a i) w‖ := by gcongr
  have hsum : MemLp (fun w ↦ ∑ i, ‖ζ (a i) w‖) q P := by
    apply memLp_finsetSum Finset.univ
    intro i _hi
    exact (hcoord i).norm
  have hmajorant : MemLp (fun w ↦ |f 0| + (L : ℝ) * ∑ i, ‖ζ (a i) w‖) q P := by
    exact (memLp_const _).add (hsum.const_mul _)
  have hξq : MemLp (fun w ↦ f (Z w)) q P := by
    apply hmajorant.of_le hξ_aes
    filter_upwards with w
    have hnonneg : 0 ≤ |f 0| + (L : ℝ) * ∑ i, ‖ζ (a i) w‖ :=
      add_nonneg (abs_nonneg _) (mul_nonneg L.coe_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))
    conv_rhs => rw [Real.norm_of_nonneg hnonneg]
    exact hnorm w
  have hξp : MemLp (fun w ↦ f (Z w)) p P := hξq.mono_exponent hpq
  have hζ_process (b : H) : Measurable[processMeasurableSpace ζ] (ζ b) := by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : H ↦ MeasurableSpace.comap (ζ k) inferInstance) b
  have hZ_process : Measurable[processMeasurableSpace ζ] Z := by
    exact @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) (processMeasurableSpace ζ)
      (fun _ ↦ inferInstance) Z (fun i ↦ hζ_process (a i))
  have hξ_process : AEStronglyMeasurable[processMeasurableSpace ζ] (fun w ↦ f (Z w)) P := by
    exact (hf.continuous.measurable.comp hZ_process).stronglyMeasurable.aestronglyMeasurable
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hgrad_aes : AEStronglyMeasurable
      (fun w ↦ ∑ i, partialDeriv i f (Z w) • a i) P := by
    apply Finset.aestronglyMeasurable_fun_sum
      (f := fun i w ↦ partialDeriv i f (Z w) • a i) Finset.univ
    intro i _hi
    exact ((hpartial_cont i).comp_aestronglyMeasurable hZ_ae.aestronglyMeasurable).smul_const (a i)
  have hgrad_process : AEStronglyMeasurable[processMeasurableSpace ζ]
      (fun w ↦ ∑ i, partialDeriv i f (Z w) • a i) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
      (f := fun i w ↦ partialDeriv i f (Z w) • a i) Finset.univ
    intro i _hi
    exact ((hpartial_cont i).measurable.comp hZ_process).stronglyMeasurable.smul_const (a i)
  have hgrad_mem : MemLp (fun w ↦ ∑ i, partialDeriv i f (Z w) • a i) p P := by
    apply MemLp.of_bound hgrad_aes C
    exact Filter.Eventually.of_forall hC
  exact hasMalliavinDerivative_of_isSmoothCylinderDerivative hrepr
    ⟨hξp, hξ_process⟩ ⟨hgrad_mem, hgrad_process⟩

end
end Kallenberg.Internal.MalliavinCalculus
