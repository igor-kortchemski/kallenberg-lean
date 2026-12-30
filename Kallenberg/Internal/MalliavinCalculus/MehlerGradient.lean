/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.DirectionalStein
public import Kallenberg.Internal.MalliavinCalculus.GaussianRotation
import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Auxiliary results: Smoothing a bounded scalar cylinder

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

private lemma contDiff_affine_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (a : ℝ) (t : Fin n → ℝ) (b : ℝ) :
    ContDiff ℝ 1 (fun z : Fin n → ℝ ↦ f (a • t + b • z)) :=
  hf.fun_comp (contDiff_const.add (contDiff_const_smul b))

private lemma hasFDerivAt_affine_comp_left {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c d : ℝ) (y w : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ f (d • v + c • y))
      (d • fderiv ℝ f (d • w + c • y)) w := by
  have hd : HasFDerivAt (fun v : Fin n → ℝ ↦ d • v)
      (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Fin n → ℝ) w).const_smul d
  have haff : HasFDerivAt (fun v : Fin n → ℝ ↦ d • v + c • y)
      (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w := hd.add_const (c • y)
  have hcomp : HasFDerivAt (fun v : Fin n → ℝ ↦ f (d • v + c • y))
      ((fderiv ℝ f (d • w + c • y)).comp (d • ContinuousLinearMap.id ℝ (Fin n → ℝ))) w :=
    (hf.differentiable_one.differentiableAt.hasFDerivAt).comp w haff
  have heq : (fderiv ℝ f (d • w + c • y)).comp (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) =
      d • fderiv ℝ f (d • w + c • y) := by
    ext v
    simp
  simpa only [Function.comp_def, heq] using hcomp

private lemma hasFDerivAt_affine_comp_right {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c d : ℝ) (y w : Fin n → ℝ) :
    HasFDerivAt (fun v : Fin n → ℝ ↦ f (c • y + d • v))
      (d • fderiv ℝ f (c • y + d • w)) w := by
  have hc : HasFDerivAt (fun _ : Fin n → ℝ ↦ c • y)
      (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w :=
    hasFDerivAt_const (c • y) w
  have hd : HasFDerivAt (fun v : Fin n → ℝ ↦ d • v)
      (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Fin n → ℝ) w).const_smul d
  have haff : HasFDerivAt (fun v : Fin n → ℝ ↦ c • y + d • v)
      (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w := by
    have h0 := hc.add hd
    have h1 : HasFDerivAt (fun v : Fin n → ℝ ↦ c • y + d • v)
        (0 + d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) w := by
      convert h0 using 1
    simpa only [zero_add] using h1
  have hcomp : HasFDerivAt (fun v : Fin n → ℝ ↦ f (c • y + d • v))
      ((fderiv ℝ f (c • y + d • w)).comp (d • ContinuousLinearMap.id ℝ (Fin n → ℝ))) w :=
    (hf.differentiable_one.differentiableAt.hasFDerivAt).comp w haff
  have heq : (fderiv ℝ f (c • y + d • w)).comp (d • ContinuousLinearMap.id ℝ (Fin n → ℝ)) =
      d • fderiv ℝ f (c • y + d • w) := by
    ext v
    simp
  simpa only [Function.comp_def, heq] using hcomp

private lemma partialDeriv_affine_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (a : ℝ) (t : Fin n → ℝ) (b : ℝ) (z : Fin n → ℝ) (i : Fin n) :
    partialDeriv i (fun w : Fin n → ℝ ↦ f (a • t + b • w)) z =
      b * partialDeriv i f (a • t + b • z) := by
  have hcomp := hasFDerivAt_affine_comp_right hf a b t z
  rw [partialDeriv, hcomp.fderiv, smul_apply, smul_eq_mul]
  rfl

private lemma norm_partialDeriv_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : ∀ x : Fin n → ℝ, ‖fderiv ℝ f x‖ ≤ (L : ℝ)) (i : Fin n) (x : Fin n → ℝ) :
    ‖partialDeriv i f x‖ ≤ (L : ℝ) := by
  rw [partialDeriv]
  calc
    ‖fderiv ℝ f x (Pi.single i (1 : ℝ))‖ ≤
        ‖fderiv ℝ f x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
      (fderiv ℝ f x).le_opNorm _
    _ = ‖fderiv ℝ f x‖ := by simp [Pi.norm_single]
    _ ≤ (L : ℝ) := hL x

/-- The Gaussian average of a bounded scalar cylinder with bounded first partial derivatives is a
smooth cylinder. Its derivative is `a` times the Gaussian average of the gradient, bounded pointwise
by `a * C / b`, and the averaged cylinder itself keeps the bound `C`. -/
theorem MehlerGradient.average {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) {n : ℕ} (h : Fin n → H) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hd : ∃ L : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ L)
    (hc : ∀ x, |f x| ≤ C) :
    let X := GaussianRotation.avg ζ P a b (fun z ↦ f (fun i ↦ z (h i)))
    let U := GaussianRotation.avg ζ P a b
      (fun z ↦ ∑ i, partialDeriv i f (fun j ↦ z (h j)) • h i)
    IsSmoothCylinderDerivative ζ X (fun x ↦ a • U x) ∧ ∀ x, |X x| ≤ C ∧ ‖a • U x‖ ≤ a*C/b := by
  classical
  let Z : Ω → (Fin n → ℝ) := fun y i ↦ ζ (h i) y
  let g : (Fin n → ℝ) → ℝ := fun t ↦ ∫ y, f (a • t + b • Z y) ∂P
  let X : Ω → ℝ := GaussianRotation.avg ζ P a b (fun z ↦ f (fun i ↦ z (h i)))
  let U : Ω → H := GaussianRotation.avg ζ P a b
    (fun z ↦ ∑ i, partialDeriv i f (fun j ↦ z (h j)) • h i)
  change IsSmoothCylinderDerivative ζ X (fun x ↦ a • U x) ∧ ∀ x, |X x| ≤ C ∧ ‖a • U x‖ ≤ a*C/b
  obtain ⟨L, _hL_lip, hL_fderiv⟩ := CylinderComposition.bound hf.differentiable_one hd
  have hZ : Measurable Z := Measurable.of_eval fun i ↦ hm (h i)
  have hmeas_aff (t : Fin n → ℝ) : Measurable (fun y : Ω ↦ a • t + b • Z y) := by
    exact measurable_const.add (hZ.const_smul b)
  have hfd_cont : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hf).2
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i (1 : ℝ))
    exact hfd_cont.clm_apply continuous_const
  have hΦ_meas (t : Fin n → ℝ) :
      AEStronglyMeasurable (fun y : Ω ↦ f (a • t + b • Z y)) P :=
    (hf.continuous.measurable.comp (hmeas_aff t)).aestronglyMeasurable
  have hΦ_int (t : Fin n → ℝ) :
      Integrable (fun y : Ω ↦ f (a • t + b • Z y)) P := by
    refine Integrable.of_bound (hΦ_meas t) |C| (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hc _).trans (le_abs_self C)
  let F' : (Fin n → ℝ) → Ω → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun t y ↦ a • fderiv ℝ f (a • t + b • Z y)
  let bound : Ω → ℝ := fun _ ↦ |a| * (L : ℝ)
  have hbound_int : Integrable bound P := by
    change Integrable (fun _ : Ω ↦ |a| * (L : ℝ)) P
    exact integrable_const _
  have hF'_meas (t : Fin n → ℝ) : AEStronglyMeasurable (F' t) P := by
    have hmeas : Measurable (fun y : Ω ↦ a • fderiv ℝ f (a • t + b • Z y)) :=
      (hfd_cont.measurable.comp (hmeas_aff t)).const_smul a
    exact hmeas.aestronglyMeasurable
  have hF'_bound (t : Fin n → ℝ) (y : Ω) : ‖F' t y‖ ≤ bound y := by
    change ‖a • fderiv ℝ f (a • t + b • Z y)‖ ≤ |a| * (L : ℝ)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL_fderiv _) (abs_nonneg a)
  have hderiv (t : Fin n → ℝ) : HasFDerivAt g (∫ y, F' t y ∂P) t := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Set.univ) (x₀ := t) (F := fun t y ↦ f (a • t + b • Z y))
      (F' := F') (bound := bound) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.univ_mem
    · exact Eventually.of_forall fun s ↦ hΦ_meas s
    · exact hΦ_int t
    · exact hF'_meas t
    · exact Eventually.of_forall fun y s _ ↦ hF'_bound s y
    · exact hbound_int
    · exact Eventually.of_forall fun y s _ ↦ hasFDerivAt_affine_comp_left hf b a (Z y) s
  have hg_diff : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hg_fderiv (t : Fin n → ℝ) : fderiv ℝ g t = ∫ y, F' t y ∂P := (hderiv t).fderiv
  have hg_cont_fderiv : Continuous (fderiv ℝ g) := by
    have hcont : Continuous (fun t : Fin n → ℝ ↦ ∫ y, F' t y ∂P) := by
      refine continuous_of_dominated (fun t ↦ hF'_meas t)
        (fun t ↦ Eventually.of_forall fun y ↦ hF'_bound t y)
        hbound_int ?_
      exact Eventually.of_forall fun y ↦ by
        have hlin_cont : Continuous (fun t : Fin n → ℝ ↦ a • t + b • Z y) := by fun_prop
        exact (hfd_cont.comp hlin_cont).const_smul a
    have hfderiv_eq : (fderiv ℝ g) = fun t : Fin n → ℝ ↦ ∫ y, F' t y ∂P := funext hg_fderiv
    rw [hfderiv_eq]
    exact hcont
  have hg_contdiff : ContDiff ℝ 1 g :=
    contDiff_one_iff_fderiv.mpr ⟨hg_diff, hg_cont_fderiv⟩
  have hF'_int (t : Fin n → ℝ) : Integrable (F' t) P := by
    refine Integrable.of_bound (hF'_meas t) (|a| * (L : ℝ))
      (Eventually.of_forall fun y ↦ hF'_bound t y)
  have hg_partial (i : Fin n) (t : Fin n → ℝ) :
      partialDeriv i g t = ∫ y, a * partialDeriv i f (a • t + b • Z y) ∂P := by
    rw [partialDeriv, hg_fderiv t,
      ContinuousLinearMap.integral_apply (hF'_int t) (Pi.single i (1 : ℝ))]
    apply integral_congr_ae
    filter_upwards with y
    change (a • fderiv ℝ f (a • t + b • Z y)) (Pi.single i (1 : ℝ)) = _
    rw [smul_apply, smul_eq_mul]
    rfl
  have hg_bound : ∃ L' : ℝ, ∀ i t, ‖partialDeriv i g t‖ ≤ L' := by
    refine ⟨|a| * (L : ℝ), fun i t ↦ ?_⟩
    rw [hg_partial i t]
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun y : Ω ↦ a * partialDeriv i f (a • t + b • Z y))
      (C := |a| * (L : ℝ)) (Eventually.of_forall fun y ↦ ?_)
    · rwa [probReal_univ, mul_one] at h
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_partialDeriv_le hL_fderiv i _) (abs_nonneg a)
  have hX_eq : X = fun ω ↦ g (Z ω) := by
    funext ω
    simp only [X, g, Z, GaussianRotation.avg]
    rfl
  have havg_eq (ω : Ω) :
      ∑ i, partialDeriv i g (Z ω) • h i = a • U ω := by
    let c : Fin n → Ω → ℝ := fun i y ↦ partialDeriv i f (a • Z ω + b • Z y)
    have hc_int (i : Fin n) : Integrable (c i) P := by
      refine Integrable.of_bound ?_ (L : ℝ) (Eventually.of_forall fun y ↦ ?_)
      · exact ((hpartial_cont i).measurable.comp (hmeas_aff (Z ω))).aestronglyMeasurable
      · exact norm_partialDeriv_le hL_fderiv i _
    have hc_smul_int (i : Fin n) : Integrable (fun y : Ω ↦ c i y • h i) P := by
      refine Integrable.of_bound ?_ ((L : ℝ) * ‖h i‖) (Eventually.of_forall fun y ↦ ?_)
      · exact ((hpartial_cont i).measurable.comp (hmeas_aff (Z ω))).aestronglyMeasurable.smul_const (h i)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_partialDeriv_le hL_fderiv i _) (norm_nonneg _)
    calc
      ∑ i, partialDeriv i g (Z ω) • h i
          = ∑ i, (∫ y, a * c i y ∂P) • h i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hg_partial i (Z ω)]
      _ = ∑ i, (a * ∫ y, c i y ∂P) • h i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [integral_const_mul]
      _ = ∑ i, a • ((∫ y, c i y ∂P) • h i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_smul]
      _ = a • ∑ i, (∫ y, c i y ∂P) • h i := by
              rw [Finset.smul_sum]
      _ = a • ∑ i, ∫ y, c i y • h i ∂P := by
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [integral_smul_const]
      _ = a • ∫ y, ∑ i, c i y • h i ∂P := by
              congr 1
              rw [integral_finsetSum _ (fun i _ ↦ hc_smul_int i)]
      _ = a • U ω := by
              congr 1
  have hsmooth : IsSmoothCylinderDerivative ζ X (fun x ↦ a • U x) := by
    refine ⟨n, h, g, hg_contdiff, hg_bound, hX_eq, ?_⟩
    funext ω
    exact (havg_eq ω).symm
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hc 0)
  refine ⟨hsmooth, fun x ↦ ?_⟩
  have hX_bound : |X x| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun y : Ω ↦ f (fun i ↦ a * ζ (h i) x + b * ζ (h i) y))
      (C := C) (Eventually.of_forall fun y ↦ ?_)
    · simpa only [X, GaussianRotation.avg, probReal_univ, mul_one, Real.norm_eq_abs] using h
    · rw [Real.norm_eq_abs]
      exact hc _
  refine ⟨hX_bound, ?_⟩
  let t : Fin n → ℝ := Z x
  let u : H := U x
  let G : Ω → H := fun y ↦ ∑ i, partialDeriv i f (a • t + b • Z y) • h i
  have hG_int (i : Fin n) : Integrable (fun y : Ω ↦ partialDeriv i f (a • t + b • Z y) • h i) P := by
    refine Integrable.of_bound ?_ ((L : ℝ) * ‖h i‖) (Eventually.of_forall fun y ↦ ?_)
    · exact ((hpartial_cont i).measurable.comp (hmeas_aff t)).aestronglyMeasurable.smul_const (h i)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_partialDeriv_le hL_fderiv i _) (norm_nonneg _)
  have hG_mem : Integrable G P := by
    apply integrable_finsetSum Finset.univ
    intro i _
    exact hG_int i
  let Ft : (Fin n → ℝ) → ℝ := fun z ↦ f (a • t + b • z)
  have hFt_contdiff : ContDiff ℝ 1 Ft := contDiff_affine_comp hf a t b
  have hFt_bound : ∃ L' : ℝ, ∀ i z, ‖partialDeriv i Ft z‖ ≤ L' := by
    refine ⟨|b| * (L : ℝ), fun i z ↦ ?_⟩
    change ‖partialDeriv i (fun w : Fin n → ℝ ↦ f (a • t + b • w)) z‖ ≤ |b| * (L : ℝ)
    rw [partialDeriv_affine_comp hf a t b z i, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_partialDeriv_le hL_fderiv i _) (abs_nonneg b)
  have hFt_smooth : IsSmoothCylinderDerivative ζ
      (fun y : Ω ↦ Ft (Z y))
      (fun y : Ω ↦ ∑ i, partialDeriv i Ft (Z y) • h i) :=
    ⟨n, h, Ft, hFt_contdiff, hFt_bound, rfl, rfl⟩
  have hstein := integral_inner_smoothCylinderDerivative hz hFt_smooth u
  have hV_eq (y : Ω) :
      (∑ i, partialDeriv i Ft (Z y) • h i) =
        b • (∑ i, partialDeriv i f (a • t + b • Z y) • h i) := by
    calc
      ∑ i, partialDeriv i Ft (Z y) • h i
          = ∑ i, (b * partialDeriv i f (a • t + b • Z y)) • h i := by
              apply Finset.sum_congr rfl
              intro i _
              change partialDeriv i (fun w : Fin n → ℝ ↦ f (a • t + b • w)) (Z y) • h i = _
              rw [partialDeriv_affine_comp hf a t b (Z y) i]
      _ = ∑ i, b • (partialDeriv i f (a • t + b • Z y) • h i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_smul]
      _ = b • ∑ i, partialDeriv i f (a • t + b • Z y) • h i := by
              rw [Finset.smul_sum]
  have hUu : (∫ y, G y ∂P) = u := by
    simp only [U, u, G, t, Z, GaussianRotation.avg]
    rfl
  have hLHS : (∫ y, inner ℝ (∑ i, partialDeriv i Ft (Z y) • h i) u ∂P) = b * ‖u‖ ^ 2 := by
    have hfun : (fun y : Ω ↦ inner ℝ (∑ i, partialDeriv i Ft (Z y) • h i) u) =
        fun y : Ω ↦ b * inner ℝ (G y) u := by
      funext y
      rw [hV_eq y]
      simp only [G, t, real_inner_smul_left]
    rw [hfun, integral_const_mul]
    have hinner : (∫ y, inner ℝ (G y) u ∂P) = inner ℝ u (∫ y, G y ∂P) := by
      rw [← integral_inner hG_mem u]
      apply integral_congr_ae
      filter_upwards with y
      exact real_inner_comm u (G y)
    rw [hinner, hUu, real_inner_self_eq_norm_sq]
  have hEq : b * ‖u‖ ^ 2 = ∫ y, Ft (Z y) * ζ u y ∂P := by
    rw [← hLHS, hstein]
  have hζu_mem : MemLp (ζ u) 2 P :=
    (hz.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hζu_abs_int : Integrable (fun y : Ω ↦ |ζ u y|) P := by
    simpa only [Real.norm_eq_abs] using (hζu_mem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hCD_int : Integrable (fun y : Ω ↦ C * |ζ u y|) P := hζu_abs_int.const_mul C
  have hζu_abs_le : (∫ y, |ζ u y| ∂P) ≤ ‖u‖ := by
    have hpq : (2 : ℝ).HolderConjugate 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf_mem : MemLp (ζ u) (ENNReal.ofReal (2 : ℝ)) P := by simpa using hζu_mem
    have hg_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) P := by
      simpa using (memLp_const (μ := P) (p := (2 : ℝ≥0∞)) (1 : ℝ))
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := P) hpq hf_mem hg_mem
    have hζu_sq : (∫ y, ζ u y ^ 2 ∂P) = ‖u‖ ^ 2 :=
      (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hz 0 0 u (0 : H)).2
    have h_left : (∫ y, ‖ζ u y‖ * ‖(1 : ℝ)‖ ∂P) = ∫ y, |ζ u y| ∂P := by
      apply integral_congr_ae
      filter_upwards with y
      simp [Real.norm_eq_abs]
    have h_first : (∫ y, ‖ζ u y‖ ^ (2 : ℝ) ∂P) = ‖u‖ ^ 2 := by
      rw [← hζu_sq]
      apply integral_congr_ae
      filter_upwards with y
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have h_second : ((∫ y, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2)) = 1 := by
      simp [probReal_univ]
    rw [h_left, h_first, h_second] at hcs
    calc
      (∫ y, |ζ u y| ∂P) ≤ (‖u‖ ^ 2) ^ ((1 : ℝ) / 2) * 1 := hcs
      _ = ‖u‖ := by
            rw [mul_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
  have hsq : b * ‖u‖ ^ 2 ≤ C * ‖u‖ := by
    have hnonneg : 0 ≤ b * ‖u‖ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    calc
      b * ‖u‖ ^ 2 = ‖b * ‖u‖ ^ 2‖ := (Real.norm_of_nonneg hnonneg).symm
      _ = ‖∫ y, Ft (Z y) * ζ u y ∂P‖ := by rw [hEq]
      _ ≤ ∫ y, C * |ζ u y| ∂P := by
        refine norm_integral_le_of_norm_le hCD_int (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)
      _ = C * ∫ y, |ζ u y| ∂P := integral_const_mul C _
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left hζu_abs_le hC0
  have hu_le : ‖u‖ ≤ C / b := by
    have hmul : b * ‖u‖ ≤ C := by
      by_cases hu0 : ‖u‖ = 0
      · simp [hu0, hC0]
      · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have h' : (b * ‖u‖) * ‖u‖ ≤ C * ‖u‖ := by
          calc
            (b * ‖u‖) * ‖u‖ = b * ‖u‖ ^ 2 := by ring
            _ ≤ C * ‖u‖ := hsq
        exact le_of_mul_le_mul_right h' hpos
    rw [le_div_iff₀ hb, mul_comm]
    exact hmul
  show ‖a • U x‖ ≤ a * C / b
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    a * ‖U x‖ ≤ a * (C / b) := mul_le_mul_of_nonneg_left (by simpa only [u] using hu_le) ha
    _ = a * C / b := by ring

end

end Kallenberg.Internal.MalliavinCalculus
