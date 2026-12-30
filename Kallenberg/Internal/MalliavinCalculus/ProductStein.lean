/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.DirectionalStein
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Two-factor Gaussian identity

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma cutoff_eventually {c : ℕ → ℝ → ℝ}
    (hc : ∀ n : ℕ, ∀ x, |x| ≤ (n : ℝ) + 1 → c n x = x ∧ deriv (c n) x = 1) (x : ℝ) :
    ∀ᶠ n in atTop, c n x = x ∧ deriv (c n) x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply hc n x
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma smoothCylinderDerivative_cutoffProduct {ζ : H → Ω → ℝ}
    {ξ η : Ω → ℝ} {U V : Ω → H} (hU : IsSmoothCylinderDerivative ζ ξ U)
    (hV : IsSmoothCylinderDerivative ζ η V) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (hcs : HasCompactSupport c) :
    IsSmoothCylinderDerivative ζ (fun w ↦ c (ξ w) * c (η w))
      (fun w ↦ (deriv c (ξ w) * c (η w)) • U w +
        (c (ξ w) * deriv c (η w)) • V w) := by
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦ c (z 0) * c (z 1)
  have hp := GaussianStein.product hc hc hcs hcs
  have hcomp := CylinderComposition.compose (X := ![ξ, η]) (U := ![U, V]) (f := f)
    hp.1 hp.2.1 (fun i ↦ by fin_cases i <;> assumption)
  have hp0 := hp.2.2
  convert hcomp using 1
  · ext w
    rfl
  · ext w
    simp only [Fin.sum_univ_two]
    rw [(hp0 (fun i ↦ ![ξ, η] i w)).1, (hp0 (fun i ↦ ![ξ, η] i w)).2]
    rfl

/-- The product of two smooth-cylinder variables and a Gaussian coordinate is integrable. -/
theorem ProductStein.triple {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V) (h : H) :
    Integrable (fun w ↦ ξ w * η w * ζ h w) P := by
  let holderTripleFourFourTwo : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := {
    inv_add_inv_eq_inv := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by norm_num) (by norm_num)]
      exact ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num) }
  have hξ4 : MemLp ξ 4 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 4) (by norm_num) hU).1.1
  have hη4 : MemLp η 4 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 4) (by norm_num) hV).1.1
  have hξη2 : MemLp (fun w ↦ ξ w * η w) 2 P := hξ4.fun_mul hη4
  have hζ2 : MemLp (ζ h) 2 P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  change Integrable ((fun w ↦ ξ w * η w) * ζ h) P
  exact hξη2.integrable_mul hζ2

/-- [kallenberg2021], Lemma 21.3 (ii): the product form of Gaussian integration by parts. -/
theorem integral_mul_smoothCylinderDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V) (h : H) :
    ∫ ω, ξ ω * η ω * ζ h ω ∂P =
      (∫ ω, ξ ω * inner ℝ (V ω) h ∂P) + ∫ ω, η ω * inner ℝ (U ω) h ∂P := by
  classical
  obtain ⟨c, B, hB, hc⟩ := GaussianStein.cutoff
  obtain ⟨CU, hCU⟩ := SmoothMoments.gradBound hU
  obtain ⟨CV, hCV⟩ := SmoothMoments.gradBound hV
  let F : ℕ → Ω → ℝ := fun n w ↦
    (deriv (c n) (ξ w) * c n (η w)) * inner ℝ (U w) h
  let G : ℕ → Ω → ℝ := fun n w ↦
    (c n (ξ w) * deriv (c n) (η w)) * inner ℝ (V w) h
  let Q : ℕ → Ω → ℝ := fun n w ↦ c n (ξ w) * c n (η w) * ζ h w
  let f : Ω → ℝ := fun w ↦ B * |η w| * (|CU| * ‖h‖)
  let g : Ω → ℝ := fun w ↦ |ξ w| * B * (|CV| * ‖h‖)
  have hξ2 : MemLp ξ 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hU).1.1
  have hη2 : MemLp η 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hV).1.1
  have hU2 : MemLp U 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hU).2.1.1
  have hV2 : MemLp V 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hV).2.1.1
  have hζ2 : MemLp (ζ h) 2 P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hB0 : 0 ≤ B := by linarith
  have hf_int : Integrable f P := by
    have hi : Integrable (fun w ↦ |η w|) P := by
      simpa only [Real.norm_eq_abs] using (hη2.integrable (by norm_num)).norm
    exact (hi.const_mul B).mul_const (|CU| * ‖h‖)
  have hg_int : Integrable g P := by
    have hi : Integrable (fun w ↦ |ξ w|) P := by
      simpa only [Real.norm_eq_abs] using (hξ2.integrable (by norm_num)).norm
    exact (hi.mul_const B).mul_const (|CV| * ‖h‖)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P := by
    exact (((hc n).1.continuous_deriv_one.comp_aestronglyMeasurable
      hξ2.aestronglyMeasurable).mul ((hc n).1.continuous.comp_aestronglyMeasurable
        hη2.aestronglyMeasurable)).mul
      (hU2.aestronglyMeasurable.inner aestronglyMeasurable_const)
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) P := by
    exact (((hc n).1.continuous.comp_aestronglyMeasurable hξ2.aestronglyMeasurable).mul
      ((hc n).1.continuous_deriv_one.comp_aestronglyMeasurable
        hη2.aestronglyMeasurable)).mul
      (hV2.aestronglyMeasurable.inner aestronglyMeasurable_const)
  have hQ_meas (n : ℕ) : AEStronglyMeasurable (Q n) P := by
    exact (((hc n).1.continuous.comp_aestronglyMeasurable hξ2.aestronglyMeasurable).mul
      ((hc n).1.continuous.comp_aestronglyMeasurable hη2.aestronglyMeasurable)).mul
      hζ2.aestronglyMeasurable
  have hF_bound (n : ℕ) (w : Ω) : ‖F n w‖ ≤ f w := by
    have hi : |inner ℝ (U w) h| ≤ |CU| * ‖h‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hCU w).trans (le_abs_self CU)) (norm_nonneg h))
    simp only [F, f, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (mul_le_mul ((hc n).2.2.1 (ξ w)).2 ((hc n).2.2.1 (η w)).1
        (abs_nonneg _) hB0) hi (abs_nonneg _) (mul_nonneg hB0 (abs_nonneg _))
  have hG_bound (n : ℕ) (w : Ω) : ‖G n w‖ ≤ g w := by
    have hi : |inner ℝ (V w) h| ≤ |CV| * ‖h‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hCV w).trans (le_abs_self CV)) (norm_nonneg h))
    simp only [G, g, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (mul_le_mul ((hc n).2.2.1 (ξ w)).1 ((hc n).2.2.1 (η w)).2
        (abs_nonneg _) (abs_nonneg _)) hi (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) hB0)
  have hQ_bound (n : ℕ) (w : Ω) : ‖Q n w‖ ≤ |ξ w * η w * ζ h w| := by
    simp only [Q, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (mul_le_mul ((hc n).2.2.1 (ξ w)).1 ((hc n).2.2.1 (η w)).1
        (abs_nonneg _) (abs_nonneg _)) (le_refl _) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hF_int (n : ℕ) : Integrable (F n) P :=
    hf_int.mono' (hF_meas n) (Filter.Eventually.of_forall (hF_bound n))
  have hG_int (n : ℕ) : Integrable (G n) P :=
    hg_int.mono' (hG_meas n) (Filter.Eventually.of_forall (hG_bound n))
  have hQ_major : Integrable (fun w ↦ |ξ w * η w * ζ h w|) P := by
    simpa only [Real.norm_eq_abs] using (ProductStein.triple hζ hU hV h).norm
  have hF_lim (w : Ω) : Tendsto (fun n ↦ F n w) atTop
      (𝓝 (η w * inner ℝ (U w) h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually (fun n ↦ (hc n).2.2.2) (ξ w),
      cutoff_eventually (fun n ↦ (hc n).2.2.2) (η w)] with n hξn hηn
    simp only [F]
    rw [hξn.2, hηn.1, one_mul]
  have hG_lim (w : Ω) : Tendsto (fun n ↦ G n w) atTop
      (𝓝 (ξ w * inner ℝ (V w) h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually (fun n ↦ (hc n).2.2.2) (ξ w),
      cutoff_eventually (fun n ↦ (hc n).2.2.2) (η w)] with n hξn hηn
    simp only [G]
    rw [hξn.1, hηn.2, mul_one]
  have hQ_lim (w : Ω) : Tendsto (fun n ↦ Q n w) atTop
      (𝓝 (ξ w * η w * ζ h w)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually (fun n ↦ (hc n).2.2.2) (ξ w),
      cutoff_eventually (fun n ↦ (hc n).2.2.2) (η w)] with n hξn hηn
    simp only [Q]
    rw [hξn.1, hηn.1]
  have hF_tendsto : Tendsto (fun n ↦ ∫ w, F n w ∂P) atTop
      (𝓝 (∫ w, η w * inner ℝ (U w) h ∂P)) :=
    tendsto_integral_of_dominated_convergence f hF_meas hf_int
      (fun n ↦ Filter.Eventually.of_forall (hF_bound n))
      (Filter.Eventually.of_forall hF_lim)
  have hG_tendsto : Tendsto (fun n ↦ ∫ w, G n w ∂P) atTop
      (𝓝 (∫ w, ξ w * inner ℝ (V w) h ∂P)) :=
    tendsto_integral_of_dominated_convergence g hG_meas hg_int
      (fun n ↦ Filter.Eventually.of_forall (hG_bound n))
      (Filter.Eventually.of_forall hG_lim)
  have hQ_tendsto : Tendsto (fun n ↦ ∫ w, Q n w ∂P) atTop
      (𝓝 (∫ w, ξ w * η w * ζ h w ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun w ↦ |ξ w * η w * ζ h w|)
      hQ_meas hQ_major (fun n ↦ Filter.Eventually.of_forall (hQ_bound n))
      (Filter.Eventually.of_forall hQ_lim)
  have hcut (n : ℕ) : (∫ w, Q n w ∂P) = (∫ w, F n w ∂P) + ∫ w, G n w ∂P := by
    have hstein := integral_inner_smoothCylinderDerivative hζ
      (smoothCylinderDerivative_cutoffProduct hU hV (hc n).1 (hc n).2.1) h
    calc
      (∫ w, Q n w ∂P) = ∫ w, inner ℝ
          ((deriv (c n) (ξ w) * c n (η w)) • U w +
            (c n (ξ w) * deriv (c n) (η w)) • V w) h ∂P := hstein.symm
      _ = ∫ w, F n w + G n w ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        simp only [F, G, inner_add_left, real_inner_smul_left]
      _ = (∫ w, F n w ∂P) + ∫ w, G n w ∂P := integral_add (hF_int n) (hG_int n)
  have hsum_tendsto : Tendsto (fun n ↦ ∫ w, Q n w ∂P) atTop
      (𝓝 ((∫ w, η w * inner ℝ (U w) h ∂P) +
        ∫ w, ξ w * inner ℝ (V w) h ∂P)) := by
    apply (hF_tendsto.add hG_tendsto).congr
    intro n
    exact (hcut n).symm
  have hfinal := tendsto_nhds_unique hQ_tendsto hsum_tendsto
  rw [add_comm (∫ w, η w * inner ℝ (U w) h ∂P)
    (∫ w, ξ w * inner ℝ (V w) h ∂P)] at hfinal
  exact hfinal

end
end Kallenberg.Internal.MalliavinCalculus
