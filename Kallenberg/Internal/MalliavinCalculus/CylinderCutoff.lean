/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Auxiliary results: Integrable cylinder partials and constant gradients

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

private lemma partialDeriv_mul_eq {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    partialDeriv i (fun z => f z * g z) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  rw [partialDeriv, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
  ring

private lemma hasDerivAt_comp_div_bump (b : ContDiffBump (0 : ℝ)) (R : ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => b (t / R)) (deriv b (y / R) * R⁻¹) y := by
  have hb : DifferentiableAt ℝ b (y / R) := (b.contDiff (n := 1)).differentiable_one.differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => t / R) R⁻¹ y := by
    simpa [one_div] using (hasDerivAt_id y).div_const R
  simpa [Function.comp_def] using (hb.hasDerivAt).comp y h1

private lemma deriv_bump_scale (b : ContDiffBump (0 : ℝ)) (R : ℝ) (y : ℝ) :
    deriv (fun t : ℝ => b (t / R)) y = deriv b (y / R) * R⁻¹ :=
  (hasDerivAt_comp_div_bump b R y).deriv

private lemma partialDeriv_prod_comp {n : ℕ} {h : Fin n → ℝ → ℝ}
    (hh : ∀ i, Differentiable ℝ (h i)) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun z : Fin n → ℝ => ∏ j, h j (z j)) x =
      (∏ j ∈ Finset.univ.erase i, h j (x j)) * deriv (h i) (x i) := by
  classical
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : Fin n → ℝ => h j (z j))
        ((deriv (h j) (x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
    intro j _
    have hlin : HasFDerivAt (fun z : Fin n → ℝ => z j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
      hasFDerivAt_apply (𝕜 := ℝ) j x
    have hcomp := ((hh j).differentiableAt.hasDerivAt).comp_hasFDerivAt x hlin
    simpa [Function.comp_def] using hcomp
  have hF := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun j z => h j (z j))
    (g' := fun j => (deriv (h j) (x j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) hg
  rw [partialDeriv, hF.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma contDiff_cutoffProd (b : ContDiffBump (0 : ℝ)) {n : ℕ} (R : ℝ) :
    ContDiff ℝ 1 (fun z : Fin n → ℝ => ∏ j, b (z j / R)) := by
  apply contDiff_prod (t := Finset.univ)
  intro j _
  have hcoord : ContDiff ℝ 1 (fun z : Fin n → ℝ => z j) :=
    contDiff_apply ℝ (fun _ : Fin n => ℝ) j
  exact (b.contDiff (n := 1)).comp (hcoord.div_const R)

private lemma abs_prod_bump_le_one (b : ContDiffBump (0 : ℝ)) {n : ℕ} (R : ℝ) (x : Fin n → ℝ) :
    ‖∏ j, b (x j / R)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => b.nonneg)]
  exact Finset.prod_le_one₀ (fun j _ => b.nonneg) (fun j _ => b.le_one)

private lemma hasCompactSupport_cutoffProd (b : ContDiffBump (0 : ℝ)) {n : ℕ}
    {R : ℝ} (hR : 1 ≤ R) :
    HasCompactSupport (fun z : Fin n → ℝ => ∏ j, b (z j / R)) := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRpos' : 0 < b.rOut * R := mul_pos b.rOut_pos hRpos
  refine HasCompactSupport.intro
    (K := Set.univ.pi fun _ : Fin n => Set.Icc (-(b.rOut * R)) (b.rOut * R)) ?_ ?_
  · exact isCompact_univ_pi fun _ => isCompact_Icc
  · intro z hz
    have hz' : ∃ j : Fin n, z j ∉ Set.Icc (-(b.rOut * R)) (b.rOut * R) := by
      by_contra hnot
      apply hz
      rw [Set.mem_pi]
      intro j _
      by_contra hj
      exact hnot ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hz'
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
    have hzj_abs : b.rOut * R < |z j| := by
      rcases hj with hneg | hpos
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    have hdist : b.rOut ≤ dist (z j / R) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hRpos]
      rw [le_div_iff₀ hRpos]
      exact hzj_abs.le
    have hb0 : b (z j / R) = 0 := b.zero_of_le_dist hdist
    exact Finset.prod_eq_zero (Finset.mem_univ j) hb0

private lemma partialDeriv_prod_bump_bound (b : ContDiffBump (0 : ℝ)) {B : ℝ}
    (hB : ∀ y, |deriv b y| ≤ B) (hB0 : 0 ≤ B)
    {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (i : Fin n) (x : Fin n → ℝ) :
    ‖partialDeriv i (fun z : Fin n → ℝ => ∏ j, b (z j / R)) x‖ ≤ B := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdiff : ∀ j : Fin n, Differentiable ℝ (fun t : ℝ => b (t / R)) := fun _ y =>
    (hasDerivAt_comp_div_bump b R y).differentiableAt
  have hpd : partialDeriv i (fun z : Fin n → ℝ => ∏ j, b (z j / R)) x =
      (∏ j ∈ Finset.univ.erase i, b (x j / R)) * deriv (fun t : ℝ => b (t / R)) (x i) :=
    partialDeriv_prod_comp hdiff i x
  rw [hpd, deriv_bump_scale]
  have hprod_le : ‖∏ j ∈ Finset.univ.erase i, b (x j / R)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => b.nonneg)]
    exact Finset.prod_le_one₀ (fun j _ => b.nonneg) (fun j _ => b.le_one)
  have hinv_le : |R⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hRpos)]
    exact inv_le_one_of_one_le₀ hR
  have hderiv_le : ‖deriv b (x i / R) * R⁻¹‖ ≤ B := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |deriv b (x i / R)| * |R⁻¹| ≤ B * 1 :=
        mul_le_mul (hB (x i / R)) hinv_le (abs_nonneg _) hB0
      _ = B := mul_one B
  calc
    ‖(∏ j ∈ Finset.univ.erase i, b (x j / R)) * (deriv b (x i / R) * R⁻¹)‖
        = ‖∏ j ∈ Finset.univ.erase i, b (x j / R)‖ * ‖deriv b (x i / R) * R⁻¹‖ :=
      norm_mul _ _
    _ ≤ 1 * B := mul_le_mul hprod_le hderiv_le (norm_nonneg _) zero_le_one
    _ = B := one_mul B

private lemma norm_partialDeriv_mul_cutoff_le (b : ContDiffBump (0 : ℝ)) {B : ℝ}
    (hB : ∀ y, |deriv b y| ≤ B) (hB0 : 0 ≤ B)
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {R : ℝ} (hR : 1 ≤ R) (i : Fin n) (x : Fin n → ℝ) :
    ‖partialDeriv i (fun z : Fin n → ℝ => f z * ∏ j, b (z j / R)) x‖ ≤
      ‖partialDeriv i f x‖ + B * ‖f x‖ := by
  classical
  let g : (Fin n → ℝ) → ℝ := fun z => ∏ j, b (z j / R)
  have hg_diff : DifferentiableAt ℝ g x := (contDiff_cutoffProd b R).differentiable_one.differentiableAt
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiable_one.differentiableAt
  have hmul : partialDeriv i (fun z : Fin n → ℝ => f z * g z) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x :=
    partialDeriv_mul_eq hf_diff hg_diff i
  have hg_abs : ‖g x‖ ≤ 1 := abs_prod_bump_le_one b R x
  have hg_bound : ‖partialDeriv i g x‖ ≤ B :=
    partialDeriv_prod_bump_bound b hB hB0 hR i x
  calc
    ‖partialDeriv i (fun z : Fin n → ℝ => f z * ∏ j, b (z j / R)) x‖
        = ‖partialDeriv i f x * g x + f x * partialDeriv i g x‖ := by rw [hmul]
    _ ≤ ‖partialDeriv i f x * g x‖ + ‖f x * partialDeriv i g x‖ := norm_add_le _ _
    _ = ‖partialDeriv i f x‖ * ‖g x‖ + ‖f x‖ * ‖partialDeriv i g x‖ := by
      simp only [norm_mul]
    _ ≤ ‖partialDeriv i f x‖ * 1 + ‖f x‖ * B := by
      gcongr
    _ = ‖partialDeriv i f x‖ + B * ‖f x‖ := by ring

private lemma eventually_bump_ball (b : ContDiffBump (0 : ℝ)) {n : ℕ} (z : Fin n → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : Fin n, z j / ((k : ℝ) + 1) ∈ Metric.ball (0 : ℝ) b.rIn := by
  let S : ℝ := ∑ j : Fin n, |z j|
  have hle : ∀ j : Fin n, |z j| ≤ S := fun j =>
    Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ j)
  let M : ℝ := S / b.rIn
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N] with k hk j
  have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hRpos : 0 < (k : ℝ) + 1 := by positivity
  have hlt : S < b.rIn * ((k : ℝ) + 1) := by
    have hMlt : M < (k : ℝ) + 1 := by linarith
    have h1 := mul_lt_mul_of_pos_right hMlt b.rIn_pos
    rw [mul_comm b.rIn]
    simpa [M, div_mul_cancel₀ S b.rIn_pos.ne'] using h1
  have hdist : dist (z j / ((k : ℝ) + 1)) (0 : ℝ) < b.rIn := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hRpos]
    rw [div_lt_iff₀ hRpos]
    exact (hle j).trans_lt hlt
  exact Metric.mem_ball.mpr hdist

private lemma eventually_cutoff_eq_one (b : ContDiffBump (0 : ℝ)) {n : ℕ} (z : Fin n → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : Fin n, b (z j / ((k : ℝ) + 1)) = 1 := by
  filter_upwards [eventually_bump_ball b z] with k hk j
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hk j))

private lemma eventually_partialDeriv_cutoff_eq (b : ContDiffBump (0 : ℝ)) {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) (i : Fin n) (z : Fin n → ℝ) :
    ∀ᶠ k : ℕ in atTop,
      partialDeriv i (fun x : Fin n → ℝ => f x * ∏ j, b (x j / ((k : ℝ) + 1))) z =
        partialDeriv i f z := by
  classical
  filter_upwards [eventually_bump_ball b z] with k hk
  let R : ℝ := (k : ℝ) + 1
  let g : (Fin n → ℝ) → ℝ := fun x => ∏ j, b (x j / R)
  have hg_eq : g z = 1 := by
    simp only [g]
    apply Finset.prod_eq_one
    intro j _
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hk j))
  have hdiff_b : ∀ j : Fin n, Differentiable ℝ (fun t : ℝ => b (t / R)) := fun _ y =>
    (hasDerivAt_comp_div_bump b R y).differentiableAt
  have hpartial_g : partialDeriv i g z = 0 := by
    have hpd : partialDeriv i g z =
        (∏ j ∈ Finset.univ.erase i, b (z j / R)) * deriv (fun t : ℝ => b (t / R)) (z i) :=
      partialDeriv_prod_comp hdiff_b i z
    have hb_deriv : deriv b (z i / R) = 0 := by
      have heq := b.eventuallyEq_one_of_mem_ball (hk i)
      rw [heq.deriv_eq]
      simp
    rw [hpd, deriv_bump_scale, hb_deriv, zero_mul, mul_zero]
  have hg_diff : DifferentiableAt ℝ g z := (contDiff_cutoffProd b R).differentiable_one.differentiableAt
  have hmul : partialDeriv i (fun x : Fin n → ℝ => f x * g x) z =
      partialDeriv i f z * g z + f z * partialDeriv i g z :=
    partialDeriv_mul_eq hf.differentiableAt hg_diff i
  have hfg : partialDeriv i (fun x : Fin n → ℝ => f x * g x) z = partialDeriv i f z := by
    rw [hmul, hg_eq, hpartial_g, mul_one, mul_zero, add_zero]
  simpa [g, R] using hfg

namespace CylinderCutoff

/-- The chain-rule graph for a smooth function of finitely many Gaussian coordinates: if the
composed function and all its partial derivatives have a version in `L^p`, the usual gradient is a
Malliavin derivative in `L^p`. -/
theorem graph (hζ : IsIsonormal ζ P) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) {n : ℕ}
    (a : Fin n → H) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (hv : MemLp (fun ω ↦ f (fun i ↦ ζ (a i) ω)) p P)
    (hd : ∀ i, MemLp (fun ω ↦ partialDeriv i f (fun j ↦ ζ (a j) ω)) p P) :
    HasMalliavinDerivative ζ P p (fun ω ↦ f (fun i ↦ ζ (a i) ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) := by
  classical
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let Z : Ω → (Fin n → ℝ) := fun ω i => ζ (a i) ω
  let X : Ω → ℝ := fun ω => f (Z ω)
  let XV : Ω → H := fun ω => ∑ i, partialDeriv i f (Z ω) • a i
  have hZa : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact hζ.isGaussianProcess.aemeasurable (a i)
  have hζ_process (b : H) : Measurable[processMeasurableSpace ζ] (ζ b) := by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : H => MeasurableSpace.comap (ζ k) inferInstance) b
  have hZ_process : Measurable[processMeasurableSpace ζ] Z :=
    @Measurable.of_eval Ω (Fin n) (fun _ => ℝ) (processMeasurableSpace ζ)
      (fun _ => inferInstance) Z (fun i => hζ_process (a i))
  have hX_process : AEStronglyMeasurable[processMeasurableSpace ζ] X P :=
    (hf.continuous.measurable.comp hZ_process).stronglyMeasurable.aestronglyMeasurable
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z => fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hgrad_process : AEStronglyMeasurable[processMeasurableSpace ζ] XV P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
      (f := fun i ω => partialDeriv i f (Z ω) • a i) Finset.univ
    intro i _
    exact ((hpartial_cont i).measurable.comp hZ_process).stronglyMeasurable.smul_const (a i)
  have hgrad_mem : MemLp XV p P := by
    have hsum : MemLp (fun ω => ∑ i, partialDeriv i f (Z ω) • a i) p P := by
      apply memLp_finsetSum Finset.univ
      intro i _
      exact (hd i).smul (memLp_const (p := ∞) (a i))
    simpa [XV] using hsum
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let R : ℕ → ℝ := fun k => (k : ℝ) + 1
  let g : ℕ → (Fin n → ℝ) → ℝ := fun k x => ∏ j, b (x j / R k)
  let fk : ℕ → (Fin n → ℝ) → ℝ := fun k x => f x * g k x
  let ξs : ℕ → Ω → ℝ := fun k ω => fk k (Z ω)
  let Us : ℕ → Ω → H := fun k ω => ∑ i, partialDeriv i (fk k) (Z ω) • a i
  have hR : ∀ k : ℕ, 1 ≤ R k := fun k => by
    simp only [R]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hderiv_cont : Continuous (deriv b) := (b.contDiff (n := 1)).continuous_deriv_one
  have hderiv_compact : HasCompactSupport (deriv b) := b.hasCompactSupport.deriv
  obtain ⟨Braw, hBraw⟩ := hderiv_compact.exists_bound_of_continuous hderiv_cont
  let B : ℝ := max Braw 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y, |deriv b y| ≤ B := fun y => by
    calc
      |deriv b y| = ‖deriv b y‖ := (Real.norm_eq_abs _).symm
      _ ≤ Braw := hBraw y
      _ ≤ B := le_max_left Braw 0
  have hfk_contdiff (k : ℕ) : ContDiff ℝ 1 (fk k) := by
    apply hf.mul
    exact contDiff_cutoffProd b (R k)
  have hfk_compact (k : ℕ) : HasCompactSupport (fk k) := by
    have hg_compact : HasCompactSupport (g k) := hasCompactSupport_cutoffProd b (hR k)
    refine HasCompactSupport.mono (f := g k) hg_compact ?_
    intro x hx
    simp only [Function.mem_support, fk] at hx ⊢
    intro hg0
    exact hx (by simp [hg0])
  have hS (k : ℕ) : IsSmoothCylinderDerivative ζ (ξs k) (Us k) := by
    refine ⟨n, a, fk k, hfk_contdiff k, ?_, rfl, rfl⟩
    exact CylinderComposition.compactBound (hfk_compact k) (hfk_contdiff k)
  have hliv : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ξs k ω) atTop (𝓝 (X ω)) := by
    filter_upwards with ω
    have hev : (fun k : ℕ => ξs k ω) =ᶠ[atTop] (fun _ : ℕ => X ω) := by
      filter_upwards [eventually_cutoff_eq_one b (Z ω)] with k hk
      simp only [ξs, fk, g, X]
      rw [Finset.prod_eq_one (fun j _ => hk j), mul_one]
    exact tendsto_const_nhds.congr' hev.symm
  have hliu : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Us k ω) atTop (𝓝 (XV ω)) := by
    filter_upwards with ω
    have hev_all : ∀ᶠ k : ℕ in atTop, ∀ i : Fin n,
        partialDeriv i (fk k) (Z ω) = partialDeriv i f (Z ω) :=
      Filter.eventually_all.mpr fun i =>
        eventually_partialDeriv_cutoff_eq b hf.differentiable_one i (Z ω)
    have hev : (fun k : ℕ => Us k ω) =ᶠ[atTop] (fun _ : ℕ => XV ω) := by
      filter_upwards [hev_all] with k hk
      simp only [Us, XV]
      apply Finset.sum_congr rfl
      intro i _
      rw [hk i]
    exact tendsto_const_nhds.congr' hev.symm
  have hle_v : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖ξs k ω‖ ≤ ‖X ω‖ := fun k =>
    Filter.Eventually.of_forall fun ω => by
      simp only [ξs, fk, g, X, Real.norm_eq_abs, abs_mul]
      have hprod : ‖∏ j, b (Z ω j / R k)‖ ≤ 1 := abs_prod_bump_le_one b (R k) (Z ω)
      calc
        |f (Z ω)| * |∏ j, b (Z ω j / R k)| = |f (Z ω)| * ‖∏ j, b (Z ω j / R k)‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ |f (Z ω)| * 1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = |f (Z ω)| := mul_one _
  let Bd : Ω → ℝ := fun ω =>
    ∑ i, (‖partialDeriv i f (Z ω)‖ + B * ‖f (Z ω)‖) * ‖a i‖
  have hBd_mem : MemLp Bd p P := by
    apply memLp_finsetSum Finset.univ
    intro i _
    have h1 : MemLp (fun ω => ‖partialDeriv i f (Z ω)‖) p P := (hd i).norm
    have h2 : MemLp (fun ω => B * ‖f (Z ω)‖) p P := hv.norm.const_mul B
    exact (h1.add h2).mul_const (‖a i‖)
  have hle_u : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖Us k ω‖ ≤ Bd ω := fun k =>
    Filter.Eventually.of_forall fun ω => by
      simp only [Us, Bd]
      calc
        ‖∑ i, partialDeriv i (fk k) (Z ω) • a i‖
            ≤ ∑ i, ‖partialDeriv i (fk k) (Z ω) • a i‖ := norm_sum_le _ _
        _ = ∑ i, ‖partialDeriv i (fk k) (Z ω)‖ * ‖a i‖ := by
          simp only [norm_smul]
        _ ≤ ∑ i, (‖partialDeriv i f (Z ω)‖ + B * ‖f (Z ω)‖) * ‖a i‖ := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right
            (norm_partialDeriv_mul_cutoff_le b hB hB0 hf (hR k) i (Z ω))
            (norm_nonneg (a i))
  have hm_v : ∀ k : ℕ, AEStronglyMeasurable (ξs k) P := fun k =>
    (hfk_contdiff k).continuous.comp_aestronglyMeasurable hZa.aestronglyMeasurable
  have hm_u : ∀ k : ℕ, AEStronglyMeasurable (Us k) P := fun k => by
    apply Finset.aestronglyMeasurable_fun_sum
      (f := fun i ω => partialDeriv i (fk k) (Z ω) • a i) Finset.univ
    intro i _
    have hc : Continuous (partialDeriv i (fk k)) := by
      change Continuous fun z => fderiv ℝ (fk k) z (Pi.single i 1)
      exact (contDiff_one_iff_fderiv.mp (hfk_contdiff k)).2.clm_apply continuous_const
    exact (hc.comp_aestronglyMeasurable hZa.aestronglyMeasurable).smul_const (a i)
  have hVlim : Tendsto (fun k : ℕ => eLpNorm (ξs k - X) p P) atTop (𝓝 0) :=
    GraphLimits.dominated hp ht hm_v hv.norm hle_v hliv
  have hUlim : Tendsto (fun k : ℕ => eLpNorm (Us k - XV) p P) atTop (𝓝 0) :=
    GraphLimits.dominated hp ht hm_u hBd_mem hle_u hliu
  exact ⟨⟨hv, hX_process⟩, ⟨hgrad_mem, hgrad_process⟩, ξs, Us, hS, hVlim, hUlim⟩

end CylinderCutoff

/-- At order zero in the Wiener--Itô setting of [kallenberg2021], Theorem 21.7, the integral is
constant and its `L²` Malliavin derivative is zero. -/
theorem hasMalliavinDerivative_multipleWienerItoIntegral_zero {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (f : HilbertTensorPower H 0) :
    HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral 0 f) (0 : Ω → H) := by
  classical
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let e := hilbertTensorPowerZeroLinearIsometryEquiv (H := H)
  let c : ℝ := e f
  have hf_eq : f = c • pureTensor (Fin.elim0 : Fin 0 → H) := by
    apply e.injective
    rw [hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor]
  have hconst : IsSmoothCylinderDerivative ζ (fun _ : Ω => c) (0 : Ω → H) := by
    refine ⟨0, Fin.elim0, fun _ => c, contDiff_const, ⟨0, fun i => Fin.elim0 i⟩, rfl, ?_⟩
    funext ω
    simp
  have hderiv_const : HasMalliavinDerivative ζ P 2 (fun _ : Ω => c) (0 : Ω → H) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2)
      (by norm_num) hconst
  have hξ : hζ.multipleWienerItoIntegral 0 f =ᵐ[P] (fun _ : Ω => c) := by
    rw [hf_eq]
    exact multipleWienerItoIntegral_zero hζ c
  exact hasMalliavinDerivative_congr hderiv_const hξ.symm EventuallyEq.rfl

end

end Kallenberg.Internal.MalliavinCalculus
