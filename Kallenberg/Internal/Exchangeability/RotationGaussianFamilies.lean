/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.Exchangeability.RotationMatrixAction
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Centered Gaussian families of vectors and their matrix mixtures

A family `G` of random vectors of `ℝᵈ` is considered whose coordinates are independent centered
Gaussian families with one covariance `c`: standard Gaussian sequences, and Brownian motions on
`ℝ≥0` and on `[0, 1]`. For a random matrix `σ` independent of `G`, the law of the family `σ G` is
expressed by the law of `σ σᵀ`, and the normalized increments of `G` over orthogonal intervals form
a standard Gaussian sequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {G : T → Ω → EuclideanSpace ℝ (Fin d)} {c : T → T → ℝ}

/-- The coordinates of the random vectors `G t` in `ℝᵈ` form one centered Gaussian family, where
different coordinates are uncorrelated and every coordinate has the covariance `c`. -/
structure IsCenteredGaussianFamily (G : T → Ω → EuclideanSpace ℝ (Fin d)) (c : T → T → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess (fun (p : (_ : Fin d) × T) ω ↦ G p.2 ω p.1) P
  integral_eq_zero : ∀ t i, ∫ ω, G t ω i ∂P = 0
  covariance_eq : ∀ s t i j, cov[fun ω ↦ G s ω i, fun ω ↦ G t ω j; P] = if i = j then c s t else 0

namespace IsCenteredGaussianFamily

/-- The coordinates of a centered Gaussian family are square integrable. -/
theorem memLp_two (hG : IsCenteredGaussianFamily G c P) (t : T) (i : Fin d) : MemLp (fun ω ↦ G t ω i) 2 P :=
  (hG.isGaussianProcess.hasGaussianLaw_eval ⟨i, t⟩).memLp_two

/-- The vectors of a centered Gaussian family are almost everywhere measurable. -/
theorem aemeasurable (hG : IsCenteredGaussianFamily G c P) (t : T) : AEMeasurable (G t) P :=
  (WithLp.measurable_toLp (p := 2) (X := Fin d → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ hG.isGaussianProcess.aemeasurable ⟨i, t⟩)

end IsCenteredGaussianFamily

/-! ### Examples -/

/-- A standard Gaussian sequence is a centered Gaussian family. -/
theorem isCenteredGaussianFamily_of_isStandardGaussianSequence {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : IsStandardGaussianSequence ζ P) :
    IsCenteredGaussianFamily ζ (fun n k ↦ if n = k then 1 else 0) P := by
  have hP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
  have hL (n : ℕ) (k : Fin d) : HasGaussianLaw (fun ω ↦ ζ n ω k) P := (hζ.hasLaw n k).hasGaussianLaw
  refine ⟨⟨fun S ↦ ?_⟩, fun n k ↦ ?_, fun n l i j ↦ ?_⟩
  · refine iIndepFun.hasGaussianLaw (fun p : S ↦ hL p.1.2 p.1.1) (hζ.iIndepFun.precomp (g := fun p : S ↦ (p.1.2, p.1.1)) fun p q h ↦ ?_)
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Sigma.ext h.2 (heq_of_eq h.1))
  · rw [(hζ.hasLaw n k).integral_eq, integral_id_gaussianReal]
  · by_cases h : (n, i) = (l, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      rw [covariance_self (hL n i).aemeasurable, (hζ.hasLaw n i).variance_eq, variance_id_gaussianReal]
      simp
    · rw [(hζ.iIndepFun.indepFun h).covariance_eq_zero (hL n i).memLp_two (hL l j).memLp_two]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_right fun hnl ↦ h (Prod.ext hnl hij)]
      · rw [ite_eq_right hij]

/-- A Brownian motion in `ℝᵈ` is a centered Gaussian family with the covariance `s ∧ t`. -/
theorem isCenteredGaussianFamily_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsCenteredGaussianFamily B (fun s t ↦ min (s : ℝ) t) P := by
  have hP : IsProbabilityMeasure P := hB.iIndepFun.isProbabilityMeasure
  exact ⟨Kallenberg.Internal.Brownian.isGaussianProcess_coord_of_isBrownianVec hB,
    fun t i ↦ (hB.isBrownianReal i).toIsPreBrownianReal.integral_eval t, Kallenberg.Internal.Brownian.covariance_coord_of_isBrownianVec hB⟩

/-- A Brownian motion in `ℝᵈ` on `[0, 1]` is a centered Gaussian family with the covariance `s ∧ t`.
-/
theorem isCenteredGaussianFamily_of_isBrownianVecOnUnitInterval {B : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVecOnUnitInterval B P) : IsCenteredGaussianFamily B (fun s t ↦ min (s : ℝ) t) P := by
  classical
  have hP : IsProbabilityMeasure P := hB.iIndepFun.isProbabilityMeasure
  refine ⟨⟨fun S ↦ ?_⟩, fun t i ↦ (hB.isBrownianReal i).integral_eval t, fun s t i j ↦ ?_⟩
  · let J : Finset I := S.image Sigma.snd
    have h1 : HasGaussianLaw (fun ω (i : Fin d) ↦ J.restrict (fun t ↦ B t ω i)) P := by
      refine iIndepFun.hasGaussianLaw (fun i ↦ (hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw J) ?_
      exact hB.iIndepFun.comp (fun _ ↦ J.restrict) fun _ ↦ Finset.measurable_restrict J
    let L : (Fin d → J → ℝ) →L[ℝ] (S → ℝ) :=
      { toFun x p := x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp }
    exact h1.map L
  · split_ifs with hij
    · subst hij
      exact (hB.isBrownianReal i).covariance_eval s t
    · have hL (i : Fin d) (t : I) : MemLp (fun ω ↦ B t ω i) 2 P :=
        ((hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      exact ((hB.iIndepFun.indepFun hij).comp (φ := fun f : I → ℝ ↦ f s)
        (ψ := fun f : I → ℝ ↦ f t) (by fun_prop) (by fun_prop)).covariance_eq_zero (hL i s) (hL j t)

/-! ### Normalized increments -/

/-- The increments of a centered Gaussian family over the pairs `(l n, r n)` of indices, times the
constants `a n`, form a standard Gaussian sequence, if they have variance `1` and are uncorrelated.
-/
theorem IsCenteredGaussianFamily.isStandardGaussianSequence_smul_sub (hG : IsCenteredGaussianFamily G c P) (l r : ℕ → T) (a : ℕ → ℝ)
    (hvar : ∀ n, a n ^ 2 * (c (r n) (r n) - c (r n) (l n) - c (l n) (r n) + c (l n) (l n)) = 1)
    (hcov : ∀ n k, n ≠ k → c (r n) (r k) - c (r n) (l k) - c (l n) (r k) + c (l n) (l k) = 0) :
    IsStandardGaussianSequence (fun n ω ↦ a n • (G (r n) ω - G (l n) ω)) P := by
  classical
  have hP : IsProbabilityMeasure P := hG.isGaussianProcess.isProbabilityMeasure
  let Z : ℕ × Fin d → Ω → ℝ := fun p ω ↦ a p.1 * (G (r p.1) ω p.2 - G (l p.1) ω p.2)
  have hZ : IsGaussianProcess Z P := by
    refine hG.isGaussianProcess.of_isGaussianProcess fun p ↦ ⟨{⟨p.2, r p.1⟩, ⟨p.2, l p.1⟩},
      a p.1 • (ContinuousLinearMap.proj (R := ℝ) ⟨⟨p.2, r p.1⟩, by simp⟩ - ContinuousLinearMap.proj (R := ℝ) ⟨⟨p.2, l p.1⟩, by simp⟩),
      fun ω ↦ by simp [Z]⟩
  have hZcov (p q : ℕ × Fin d) : cov[Z p, Z q; P] = if p.2 = q.2 then
      a p.1 * a q.1 * (c (r p.1) (r q.1) - c (r p.1) (l q.1) - c (l p.1) (r q.1) + c (l p.1) (l q.1)) else 0 := by
    simp only [Z]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sub_fun_sub (hG.memLp_two _ _) (hG.memLp_two _ _)
      (hG.memLp_two _ _) (hG.memLp_two _ _)]
    simp only [hG.covariance_eq]
    split_ifs <;> ring
  refine ⟨fun n k ↦ ?_, ?_⟩
  · have hg : HasGaussianLaw (Z (n, k)) P := hZ.hasGaussianLaw_eval (n, k)
    have h1 : P[Z (n, k)] = 0 := by
      simp only [Z]
      rw [integral_const_mul, integral_sub ((hG.memLp_two _ _).integrable one_le_two) ((hG.memLp_two _ _).integrable one_le_two),
        hG.integral_eq_zero, hG.integral_eq_zero, sub_zero, mul_zero]
    have h2 : Var[Z (n, k); P] = 1 := by
      rw [← covariance_self hg.aemeasurable, hZcov, ite_eq_left rfl, ← sq]
      exact hvar n
    refine ⟨hg.aemeasurable, ?_⟩
    change P.map (Z (n, k)) = _
    rw [hg.map_eq_gaussianReal, h1, h2, Real.toNNReal_one]
  · have h1 : iIndepFun (fun (p : ℕ × Fin d) ω (_ : Unit) ↦ Z p ω) P := by
      refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ ↦ Unit) (X := fun p _ ω ↦ Z p ω)
        (hZ.comp_right fun p : (_ : ℕ × Fin d) × Unit ↦ p.1) (fun p _ ↦ hZ.aemeasurable p) fun p q hpq _ _ ↦ ?_
      refine (hZcov p q).trans ?_
      split_ifs with h
      · rw [hcov _ _ fun h' ↦ hpq (Prod.ext h' h), mul_zero]
      · rfl
    exact h1.comp (fun _ (f : Unit → ℝ) ↦ f ()) fun _ ↦ measurable_pi_apply ()

/-! ### Mixtures by an independent random matrix -/

/-- The joint characteristic function of finitely many vectors of a centered Gaussian family. -/
theorem IsCenteredGaussianFamily.integral_cexp_sum_inner (hG : IsCenteredGaussianFamily G c P) (S : Finset T)
    (v : S → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (((∑ i : S, ⟪G i ω, v i⟫ : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp ((-(1 / 2 : ℝ) * ∑ i : S, ∑ j : S, c i j * ⟪v i, v j⟫ : ℝ) : ℂ) := by
  classical
  have hP : IsProbabilityMeasure P := hG.isGaussianProcess.isProbabilityMeasure
  let W : S × Fin d → Ω → ℝ := fun p ω ↦ v p.1 p.2 * G p.1 ω p.2
  let Z : Ω → ℝ := fun ω ↦ ∑ p, W p ω
  have hZeq (ω : Ω) : ∑ i : S, ⟪G i ω, v i⟫ = Z ω := by
    simp only [Z, W, Fintype.sum_prod_type, real_inner_eq_sum_coord, mul_comm]
  have hW (p : S × Fin d) : MemLp (W p) 2 P := (hG.memLp_two _ _).const_mul _
  have hZg : HasGaussianLaw Z P := by
    let J : Finset ((_ : Fin d) × T) := Finset.univ.image fun p : S × Fin d ↦ ⟨p.2, p.1⟩
    let L : (J → ℝ) →L[ℝ] ℝ := ∑ p : S × Fin d, v p.1 p.2 • ContinuousLinearMap.proj (R := ℝ) ⟨⟨p.2, p.1⟩, by simp [J]⟩
    refine ((hG.isGaussianProcess.hasGaussianLaw J).map_fun L).congr (.of_forall fun ω ↦ ?_)
    simp [Z, W, L]
  have hmean : P[Z] = 0 := by
    simp only [Z]
    rw [integral_finsetSum _ fun p _ ↦ (hW p).integrable one_le_two]
    simp only [W, integral_const_mul, hG.integral_eq_zero, mul_zero, Finset.sum_const_zero]
  have hvar : Var[Z; P] = ∑ i : S, ∑ j : S, c i j * ⟪v i, v j⟫ := by
    rw [← covariance_self hZg.aemeasurable]
    simp only [Z]
    rw [covariance_fun_sum_fun_sum hW hW]
    simp only [W, covariance_const_mul_left, covariance_const_mul_right, hG.covariance_eq, Fintype.sum_prod_type, mul_ite, mul_zero,
      real_inner_eq_sum_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]
    ring
  have h1 : ∫ ω, Complex.exp (((Z ω : ℝ) : ℂ) * Complex.I) ∂P = charFun (P.map Z) 1 := by
    rw [charFun_apply_real, integral_map hZg.aemeasurable (by fun_prop)]
    simp
  simp only [hZeq]
  rw [h1, hZg.map_eq_gaussianReal, charFun_gaussianReal, hmean, hvar, Real.coe_toNNReal _ (hvar ▸ variance_nonneg _ _)]
  congr 1
  push_cast
  ring

/-- The vectors of a mixture `σ G` of a centered Gaussian family are almost everywhere measurable.
-/
theorem IsCenteredGaussianFamily.aemeasurable_of_isIndepMatrixTransform (hG : IsCenteredGaussianFamily G c P)
    {X : T → Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsIndepMatrixTransform X σ G P) (t : T) :
    AEMeasurable (X t) P :=
  (aemeasurable_toEuclideanLin_comp hX.measurable.aemeasurable (hG.aemeasurable t)).congr
    (Filter.EventuallyEq.symm (hX.ae_eq t))

/-- The characteristic function of a mixture `σ G` is a measurable function of the matrix `σ σᵀ`. -/
private lemma measurable_cexp_quadratic (c : T → T → ℝ) (S : Finset T) (t : S → EuclideanSpace ℝ (Fin d)) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦
      Complex.exp ((-(1 / 2 : ℝ) * ∑ i : S, ∑ j : S, c i j * ⟪t i, Matrix.toEuclideanLin A (t j)⟫ : ℝ) : ℂ) := by
  have h (i j : S) : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ c i j * ⟪t i, Matrix.toEuclideanLin A (t j)⟫ :=
    measurable_const.mul (Measurable.inner measurable_const (measurable_toEuclideanLin_comp measurable_id measurable_const))
  exact Complex.measurable_exp.comp (Complex.measurable_ofReal.comp
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ h i j)))

/-- The integral of a bounded function of two independent random elements, computed first in the
second one. -/
private lemma integral_comp_pair_of_indepFun [IsProbabilityMeasure P] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α}
    {Y : Ω → β} (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (h : IndepFun U Y P) {g : α × β → ℂ} (hg : Measurable g)
    (hb : ∀ p, ‖g p‖ ≤ 1) : ∫ ω, g (U ω, Y ω) ∂P = ∫ a, ∫ ω, g (a, Y ω) ∂P ∂P.map U := by
  have h1 : ∫ ω, g (U ω, Y ω) ∂P = ∫ p, g p ∂P.map fun ω ↦ (U ω, Y ω) := (integral_map (hU.prodMk hY) hg.aestronglyMeasurable).symm
  rw [h1, h.map_prod_eq_prod_map_map hU hY, integral_prod _ (.of_bound hg.aestronglyMeasurable 1 (.of_forall hb))]
  exact integral_congr_ae (.of_forall fun a ↦ integral_map hY (hg.comp measurable_prodMk_left).aestronglyMeasurable)

/-- The characteristic function of a mixture `σ G`, as an integral on the probability space. -/
private lemma IsCenteredGaussianFamily.integral_cexp_sum_inner_toEuclideanLin (hG : IsCenteredGaussianFamily G c P)
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hσ : Measurable σ) (hind : IndepFun σ (fun ω t ↦ G t ω) P) (S : Finset T)
    (t : S → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (((∑ i : S, ⟪Matrix.toEuclideanLin (σ ω) (G i ω), t i⟫ : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ A, Complex.exp ((-(1 / 2 : ℝ) * ∑ i : S, ∑ j : S, c i j * ⟪t i, Matrix.toEuclideanLin A (t j)⟫ : ℝ) : ℂ)
        ∂P.map fun ω ↦ σ ω * (σ ω)ᵀ := by
  have hP : IsProbabilityMeasure P := hG.isGaussianProcess.isProbabilityMeasure
  have hH := measurable_cexp_quadratic c S t
  let g : Matrix (Fin d) (Fin d) ℝ × (S → EuclideanSpace ℝ (Fin d)) → ℂ := fun p ↦
    Complex.exp (((∑ i : S, ⟪Matrix.toEuclideanLin p.1 (p.2 i), t i⟫ : ℝ) : ℂ) * Complex.I)
  have hg : Measurable g := by
    have h (i : S) : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × (S → EuclideanSpace ℝ (Fin d)) ↦
        ⟪Matrix.toEuclideanLin p.1 (p.2 i), t i⟫ :=
      Measurable.inner ((measurable_pi_apply i).comp (measurable_toEuclideanLin_pi S)) measurable_const
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ h i)).mul_const _)
  have h1 := integral_comp_pair_of_indepFun (Y := fun ω (i : S) ↦ G i ω) hσ.aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ hG.aemeasurable i)
    (hind.comp measurable_id (measurable_pi_iff.2 fun i : S ↦ measurable_pi_apply (i : T))) hg
    fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have h2 (a : Matrix (Fin d) (Fin d) ℝ) : ∫ ω, g (a, fun i ↦ G i ω) ∂P =
      Complex.exp ((-(1 / 2 : ℝ) * ∑ i : S, ∑ j : S, c i j * ⟪t i, Matrix.toEuclideanLin (a * aᵀ) (t j)⟫ : ℝ) : ℂ) := by
    have h := hG.integral_cexp_sum_inner S fun i ↦ Matrix.toEuclideanLin aᵀ (t i)
    simp only [inner_toEuclideanLin_transpose_transpose] at h
    simpa only [g, inner_toEuclideanLin_left] using h
  refine h1.trans ((integral_congr_ae (.of_forall h2)).trans ?_)
  have h3 : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ A * Aᵀ := measurable_mul_transpose measurable_id
  have h4 : P.map (fun ω ↦ σ ω * (σ ω)ᵀ) = (P.map σ).map fun A ↦ A * Aᵀ := (Measure.map_map h3 hσ).symm
  rw [h4]
  exact (integral_map h3.aemeasurable hH.aestronglyMeasurable).symm

/-- For a centered Gaussian family `G` and an independent random matrix `σ`, the characteristic
function of finitely many vectors of `σ G` is an integral for the law of `σ σᵀ`. -/
theorem IsCenteredGaussianFamily.charFun_map_toLp_eq (hG : IsCenteredGaussianFamily G c P) {X : T → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsIndepMatrixTransform X σ G P) (S : Finset T)
    (t : PiLp 2 fun _ : S ↦ EuclideanSpace ℝ (Fin d)) :
    charFun ((P.map fun ω (i : S) ↦ X i ω).map (WithLp.toLp 2)) t =
      ∫ A, Complex.exp ((-(1 / 2 : ℝ) * ∑ i : S, ∑ j : S, c i j * ⟪t i, Matrix.toEuclideanLin A (t j)⟫ : ℝ) : ℂ)
        ∂P.map fun ω ↦ σ ω * (σ ω)ᵀ := by
  have hXY : (fun ω (i : S) ↦ X i ω) =ᵐ[P] fun ω i ↦ Matrix.toEuclideanLin (σ ω) (G i ω) := by
    filter_upwards [ae_all_iff.2 fun i : S ↦ hX.ae_eq i] with ω hω
    exact funext hω
  have hXm : AEMeasurable (fun ω (i : S) ↦ Matrix.toEuclideanLin (σ ω) (G i ω)) P :=
    aemeasurable_pi_iff.2 fun i ↦ aemeasurable_toEuclideanLin_comp hX.measurable.aemeasurable (hG.aemeasurable i)
  have he : Continuous fun y : S → EuclideanSpace ℝ (Fin d) ↦ Complex.exp (((∑ i, ⟪y i, t i⟫ : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply, Measure.map_congr hXY, integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop),
    ← hG.integral_cexp_sum_inner_toEuclideanLin hX.measurable hX.indepFun S t]
  simp only [PiLp.inner_apply]
  exact integral_map hXm he.aestronglyMeasurable

section IdentDistrib

variable {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} {G₁ : T → Ω₁ → EuclideanSpace ℝ (Fin d)}
  {X : T → Ω → EuclideanSpace ℝ (Fin d)} {X₁ : T → Ω₁ → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
  {σ₁ : Ω₁ → Matrix (Fin d) (Fin d) ℝ}

/-- Let `G` and `G₁` be centered Gaussian families with the same covariance, and `σ` and `σ₁`
independent random matrices. If `σ σᵀ` and `σ₁ σ₁ᵀ` have the same law, then so have the families
`σ G` and `σ₁ G₁`. -/
theorem IsCenteredGaussianFamily.identDistrib_of_mul_transpose (hG : IsCenteredGaussianFamily G c P)
    (hG₁ : IsCenteredGaussianFamily G₁ c P₁) (hX : IsIndepMatrixTransform X σ G P) (hX₁ : IsIndepMatrixTransform X₁ σ₁ G₁ P₁)
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hXm₁ : AEMeasurable (fun ω t ↦ X₁ t ω) P₁)
    (h : IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ := by
  have hP : IsProbabilityMeasure P := hG.isGaussianProcess.isProbabilityMeasure
  have hP₁ : IsProbabilityMeasure P₁ := hG₁.isGaussianProcess.isProbabilityMeasure
  have hfin (S : Finset T) : P.map (fun ω ↦ S.restrict fun t ↦ X t ω) = P₁.map fun ω ↦ S.restrict fun t ↦ X₁ t ω := by
    refine (MeasurableEquiv.toLp 2 (S → EuclideanSpace ℝ (Fin d))).map_measurableEquiv_injective (Measure.ext_of_charFun (funext fun t ↦ ?_))
    exact (hG.charFun_map_toLp_eq hX S t).trans (by rw [h.map_eq]; exact (hG₁.charFun_map_toLp_eq hX₁ S t).symm)
  have h1 := isProjectiveLimit_map hXm
  simp_rw [hfin] at h1
  exact ⟨hXm, hXm₁, h1.unique (isProjectiveLimit_map hXm₁)⟩

/-- Let `G` and `G₁` be centered Gaussian families with the same covariance, and `σ` and `σ₁`
independent random matrices, such that `σ σᵀ` and `σ₁ σ₁ᵀ` are the same measurable function of the
families `σ G` and `σ₁ G₁`. Then these families have the same law iff `σ σᵀ` and `σ₁ σ₁ᵀ` have the
same law. -/
theorem IsCenteredGaussianFamily.identDistrib_iff_mul_transpose (hG : IsCenteredGaussianFamily G c P)
    (hG₁ : IsCenteredGaussianFamily G₁ c P₁) (hX : IsIndepMatrixTransform X σ G P) (hX₁ : IsIndepMatrixTransform X₁ σ₁ G₁ P₁)
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hXm₁ : AEMeasurable (fun ω t ↦ X₁ t ω) P₁)
    {ρ : (T → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ} (hρ : Measurable ρ)
    (hρX : ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun t ↦ X t ω) (hρX₁ : ∀ᵐ ω ∂P₁, σ₁ ω * (σ₁ ω)ᵀ = ρ fun t ↦ X₁ t ω) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  refine ⟨fun h ↦ ?_, hG.identDistrib_of_mul_transpose hG₁ hX hX₁ hXm hXm₁⟩
  exact ((IdentDistrib.of_ae_eq (measurable_mul_transpose hX.measurable).aemeasurable hρX).trans (h.comp hρ)).trans
    (IdentDistrib.of_ae_eq (measurable_mul_transpose hX₁.measurable).aemeasurable hρX₁).symm

end IdentDistrib

end Kallenberg.Internal.Exchangeability
