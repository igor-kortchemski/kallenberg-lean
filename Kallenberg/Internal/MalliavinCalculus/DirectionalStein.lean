/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results: Directional integration by parts

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace DirectionalStein

private lemma indepFun_residual {ζ : H → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) {e : H} (he : ‖e‖ = 1)
    {n : ℕ} (a : Fin n → H) :
    IndepFun (fun ω i ↦ ζ (a i - inner ℝ (a i) e • e) ω) (ζ e) P := by
  let c : Fin n → ℝ := fun i ↦ inner ℝ (a i) e
  let r : Fin n → H := fun i ↦ a i - c i • e
  let q : Fin n ⊕ Unit → H := Sum.elim r (fun _ ↦ e)
  have hjoint : IsGaussianProcess
      (Sum.elim (fun i ω ↦ ζ (r i) ω) (fun (_ : Unit) ω ↦ ζ e ω)) P := by
    have h := hζ.isGaussianProcess.comp_right q
    convert h using 1
    ext s ω
    cases s <;> rfl
  have hproc : IndepFun (fun ω i ↦ ζ (r i) ω)
      (fun ω (_ : Unit) ↦ ζ e ω) P := by
    apply hjoint.indepFun_of_covariance_eq_zero
    · intro i
      exact hζ.isGaussianProcess.aemeasurable (r i)
    · intro i
      exact hζ.isGaussianProcess.aemeasurable e
    · intro i j
      rw [hζ.covariance_eval]
      simp [r, c, inner_sub_left, real_inner_smul_left, he]
  have hi := hproc.comp measurable_id (measurable_pi_apply ())
  simpa only [Function.comp_def, id_eq, r, c] using hi

private lemma ae_eq_residual_add {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (e : H)
    {n : ℕ} (a : Fin n → H) :
    (fun ω i ↦ ζ (a i) ω) =ᵐ[P]
      fun ω i ↦ ζ (a i - inner ℝ (a i) e • e) ω + inner ℝ (a i) e * ζ e ω := by
  have hlin (i : Fin n) := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal
    hζ 1 (inner ℝ (a i) e) (a i - inner ℝ (a i) e • e) e).1
  filter_upwards [ae_all_iff.2 hlin] with ω hω
  funext i
  simpa only [one_smul, one_mul, sub_add_cancel] using hω i

private lemma integral_directionalDeriv_mul_id {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c y : Fin n → ℝ)
    (hg : Integrable (fun t : ℝ ↦ f (fun j ↦ y j + t * c j)) (gaussianReal 0 1))
    (hd : Integrable (fun t : ℝ ↦ ∑ i, c i * partialDeriv i f (fun j ↦ y j + t * c j))
      (gaussianReal 0 1))
    (hm : Integrable (fun t : ℝ ↦ f (fun j ↦ y j + t * c j) * t) (gaussianReal 0 1)) :
    (∫ t, (∑ i, c i * partialDeriv i f (fun j ↦ y j + t * c j)) ∂gaussianReal 0 1) =
      ∫ t, f (fun j ↦ y j + t * c j) * t ∂gaussianReal 0 1 := by
  apply GaussianStein.stein (f := fun t : ℝ ↦ f (fun j ↦ y j + t * c j))
    (d := fun t : ℝ ↦ ∑ i, c i * partialDeriv i f (fun j ↦ y j + t * c j)) ?_ hg hd hm
  intro t
  have hpath : HasDerivAt (fun s : ℝ ↦ fun j ↦ y j + s * c j) c t := by
    rw [hasDerivAt_pi]
    intro j
    simpa using (hasDerivAt_id' t).mul_const (c j) |>.const_add (y j)
  have hcomp := (hf.differentiable_one.differentiableAt.hasFDerivAt).comp_hasDerivAt t hpath
  convert hcomp using 1
  · rfl
  · rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv]

set_option linter.style.haveILetI false in
private lemma integral_inner_unit {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {e : H} (he : ‖e‖ = 1)
    {n : ℕ} {a : Fin n → H} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) :
    (∫ ω, inner ℝ (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) e ∂P) =
      ∫ ω, f (fun j ↦ ζ (a j) ω) * ζ e ω ∂P := by
  classical
  obtain ⟨C, hC⟩ := hb
  let c : Fin n → ℝ := fun i ↦ inner ℝ (a i) e
  let r : Fin n → H := fun i ↦ a i - c i • e
  let R : Ω → (Fin n → ℝ) := fun ω i ↦ ζ (r i) ω
  let Z : Ω → ℝ := ζ e
  let J : Ω → (Fin n → ℝ) × ℝ := fun ω ↦ (R ω, Z ω)
  let X : Ω → (Fin n → ℝ) := fun ω i ↦ ζ (a i) ω
  let A : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) := fun z j ↦ z.1 j + z.2 * c j
  let F : ((Fin n → ℝ) × ℝ) → ℝ := fun z ↦ f (A z)
  let D : ((Fin n → ℝ) × ℝ) → ℝ := fun z ↦ ∑ i, c i * partialDeriv i f (A z)
  let M : ((Fin n → ℝ) × ℝ) → ℝ := fun z ↦ F z * z.2
  have hRae : AEMeasurable R P := by
    apply AEMeasurable.of_eval
    intro i
    exact hζ.isGaussianProcess.aemeasurable (r i)
  have hZae : AEMeasurable Z P := hζ.isGaussianProcess.aemeasurable e
  have hJae : AEMeasurable J P := hRae.prodMk hZae
  letI hRP : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hRae).2 inferInstance
  have hX : X =ᵐ[P] fun ω i ↦ R ω i + c i * Z ω := by
    simpa only [X, R, Z, r, c] using ae_eq_residual_add hζ e a
  have hAJ : (fun ω ↦ A (J ω)) =ᵐ[P] X := by
    filter_upwards [hX] with ω hω
    funext j
    change R ω j + Z ω * c j = X ω j
    rw [mul_comm]
    exact congrFun hω.symm j
  have hIndep : IndepFun R Z P := by
    simpa only [R, Z, r, c] using indepFun_residual hζ he a
  have hvar : Var[Z; P] = 1 := by
    rw [← covariance_self hZae]
    change cov[ζ e, ζ e; P] = 1
    rw [hζ.covariance_eval, real_inner_self_eq_norm_sq, he]
    norm_num
  have hZlaw : P.map Z = gaussianReal 0 1 := by
    change P.map (ζ e) = gaussianReal 0 1
    rw [(hζ.isGaussianProcess.hasGaussianLaw_eval e).map_eq_gaussianReal]
    simp [hζ.integral_eval, hvar, Z]
  have hJointLaw : P.map J = (P.map R).prod (gaussianReal 0 1) := by
    rw [show P.map J = (P.map R).prod (P.map Z) from
      hIndep.map_prod_eq_prod_map_map hRae hZae, hZlaw]
  have hAcont : Continuous A := by
    fun_prop
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hFcont : Continuous F := hf.continuous.comp hAcont
  have hDcont : Continuous D := by
    apply continuous_finsetSum
    intro i _hi
    exact continuous_const.mul ((hpartial_cont i).comp hAcont)
  have hMcont : Continuous M := hFcont.mul continuous_snd
  have hsmooth : IsSmoothCylinderDerivative ζ (fun ω ↦ f (X ω))
      (fun ω ↦ ∑ i, partialDeriv i f (X ω) • a i) :=
    ⟨n, a, f, hf, ⟨C, hC⟩, rfl, rfl⟩
  have hFmem : MemLp (fun ω ↦ f (X ω)) 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hsmooth).1.1
  have hFint : Integrable (fun ω ↦ f (X ω)) P := hFmem.integrable (by norm_num)
  have hMint : Integrable (fun ω ↦ f (X ω) * ζ e ω) P := by
    change Integrable ((fun ω ↦ f (X ω)) * ζ e) P
    exact hFmem.integrable_mul (hζ.isGaussianProcess.hasGaussianLaw_eval e).memLp_two
  have hFJ : (F ∘ J) =ᵐ[P] fun ω ↦ f (X ω) := by
    filter_upwards [hAJ] with ω hω
    simp only [F, Function.comp_apply]
    rw [hω]
  have hMJ : (M ∘ J) =ᵐ[P] fun ω ↦ f (X ω) * ζ e ω := by
    filter_upwards [hFJ] with ω hω
    change F (J ω) = f (X ω) at hω
    change F (J ω) * Z ω = f (X ω) * ζ e ω
    rw [hω]
  have hFcompint : Integrable (F ∘ J) P := hFint.congr hFJ.symm
  have hMcompint : Integrable (M ∘ J) P := hMint.congr hMJ.symm
  have hDcompint : Integrable (D ∘ J) P := by
    apply Integrable.of_bound (hDcont.aestronglyMeasurable.comp_aemeasurable hJae)
      (∑ i, |c i| * |C|)
    filter_upwards with ω
    change ‖∑ i, c i * partialDeriv i f (A (J ω))‖ ≤ ∑ i, |c i| * |C|
    calc
      ‖∑ i, c i * partialDeriv i f (A (J ω))‖ ≤
          ∑ i, ‖c i * partialDeriv i f (A (J ω))‖ := norm_sum_le _ _
      _ ≤ ∑ i, |c i| * |C| := by
        gcongr with i
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hC i (A (J ω))).trans (le_abs_self C)) (abs_nonneg (c i))
  have hFmap : Integrable F (P.map J) :=
    (integrable_map_measure hFcont.aestronglyMeasurable hJae).2 hFcompint
  have hDmap : Integrable D (P.map J) :=
    (integrable_map_measure hDcont.aestronglyMeasurable hJae).2 hDcompint
  have hMmap : Integrable M (P.map J) :=
    (integrable_map_measure hMcont.aestronglyMeasurable hJae).2 hMcompint
  rw [hJointLaw] at hFmap hDmap hMmap
  have hleft : (fun ω ↦ inner ℝ (∑ i, partialDeriv i f (X ω) • a i) e) =ᵐ[P] D ∘ J := by
    filter_upwards [hAJ] with ω hω
    change inner ℝ (∑ i, partialDeriv i f (X ω) • a i) e = D (J ω)
    rw [← hω]
    simp only [D, sum_inner, real_inner_smul_left, c]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  calc
    (∫ ω, inner ℝ (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) e ∂P) =
        ∫ ω, D (J ω) ∂P := integral_congr_ae hleft
    _ = ∫ z, D z ∂P.map J := (integral_map hJae hDcont.aestronglyMeasurable).symm
    _ = ∫ z, D z ∂(P.map R).prod (gaussianReal 0 1) := by rw [hJointLaw]
    _ = ∫ y, ∫ t, D (y, t) ∂gaussianReal 0 1 ∂P.map R := integral_prod D hDmap
    _ = ∫ y, ∫ t, M (y, t) ∂gaussianReal 0 1 ∂P.map R := by
      apply integral_congr_ae
      filter_upwards [hFmap.prod_right_ae, hDmap.prod_right_ae, hMmap.prod_right_ae]
        with y hyF hyD hyM
      simpa only [D, M, F, A] using integral_directionalDeriv_mul_id hf c y
        (by simpa only [F, A] using hyF) (by simpa only [D, A] using hyD)
        (by simpa only [M, F, A] using hyM)
    _ = ∫ z, M z ∂(P.map R).prod (gaussianReal 0 1) := (integral_prod M hMmap).symm
    _ = ∫ z, M z ∂P.map J := by rw [hJointLaw]
    _ = ∫ ω, M (J ω) ∂P := integral_map hJae hMcont.aestronglyMeasurable
    _ = ∫ ω, f (fun j ↦ ζ (a j) ω) * ζ e ω ∂P := integral_congr_ae hMJ

end DirectionalStein

/-- [kallenberg2021], Lemma 21.3 (i): Gaussian integration by parts for a smooth cylinder variable.
-/
theorem integral_inner_smoothCylinderDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (h : H) :
    ∫ ω, inner ℝ (U ω) h ∂P = ∫ ω, ξ ω * ζ h ω ∂P := by
  classical
  by_cases hh : h = 0
  · subst h
    have hzero : ∀ᵐ ω ∂P, ζ (0 : H) ω = 0 := by
      have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal
        hζ 0 0 (0 : H) (0 : H)).1
      simpa using hlin
    calc
      (∫ ω, inner ℝ (U ω) (0 : H) ∂P) = 0 := by simp
      _ = ∫ ω, ξ ω * ζ (0 : H) ω ∂P := by
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [hzero] with ω hω
        simp [hω]
  · obtain ⟨n, a, f, hf, hb, hξ, hU'⟩ := hU
    subst ξ
    subst U
    let e : H := ‖h‖⁻¹ • h
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, norm_ne_zero_iff.mpr hh]
    have hhe : ‖h‖ • e = h := by
      simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh)]
    have hu := DirectionalStein.integral_inner_unit (a := a) hζ he hf hb
    have hζh : ζ h =ᵐ[P] fun ω ↦ ‖h‖ * ζ e ω := by
      have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal
        hζ ‖h‖ 0 e 0).1
      filter_upwards [hlin] with ω hω
      simpa [hhe] using hω
    calc
      (∫ ω, inner ℝ (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) h ∂P) =
          ∫ ω, ‖h‖ * inner ℝ (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) e ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        conv_lhs => rw [← hhe]
        rw [real_inner_smul_right]
      _ = ‖h‖ * ∫ ω, inner ℝ (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) e ∂P := by
        rw [integral_const_mul]
      _ = ‖h‖ * ∫ ω, f (fun j ↦ ζ (a j) ω) * ζ e ω ∂P := by rw [hu]
      _ = ∫ ω, ‖h‖ * (f (fun j ↦ ζ (a j) ω) * ζ e ω) ∂P := by
        rw [integral_const_mul]
      _ = ∫ ω, f (fun j ↦ ζ (a j) ω) * ζ h ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hζh] with ω hω
        rw [hω]
        ring

end
end Kallenberg.Internal.MalliavinCalculus
