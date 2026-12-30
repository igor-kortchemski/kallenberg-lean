/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.GaussianModels
import all Kallenberg.Internal.MalliavinCalculus.ProductStein -- for the private helpers `cutoff_eventually` and `smoothCylinderDerivative_cutoffProduct`
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Commutation on smooth scalar coefficients

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`.

The covariance of two elementary divergences is computed in two steps: an integration by parts
against the product of a smooth cylinder and a Gaussian coordinate, and the symmetry of the second
derivative of a translated pairing. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace RankCovariance

variable {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_smooth {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hz : IsIsonormal ζ P)
    {f : Ω → ℝ} {U : Ω → H} (hf : IsSmoothCylinderDerivative ζ f U) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp f p P :=
  (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz hp hf).1.1

private lemma memLp_inner {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hz : IsIsonormal ζ P)
    {f : Ω → ℝ} {U : Ω → H} (hf : IsSmoothCylinderDerivative ζ f U) (h : H) :
    MemLp (fun w ↦ inner ℝ (U w) h) 2 P :=
  (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (by norm_num) hf).2.1.1.inner_const h

private lemma memLp_mul_coordinate {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) {f : Ω → ℝ} {U : Ω → H} (hf : IsSmoothCylinderDerivative ζ f U) (h : H) :
    MemLp (fun w ↦ f w * ζ h w) 2 P := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := {
    inv_add_inv_eq_inv := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num)]
      exact ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num) }
  exact (memLp_smooth hz hf (p := 4) (by norm_num)).fun_mul
    (memLp_smooth hz (isSmoothCylinderDerivative_coordinate ζ h) (p := 4) (by norm_num))

private lemma memLp_divergence {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) {f : Ω → ℝ} {U : Ω → H} (hf : IsSmoothCylinderDerivative ζ f U) (h : H) :
    MemLp (fun w ↦ f w * ζ h w - inner ℝ (U w) h) 2 P :=
  (memLp_mul_coordinate hz hf h).sub (memLp_inner hz hf h)

/-- Duality between the elementary divergence and the derivative of a smooth cylinder. -/
private lemma duality [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) {f g : Ω → ℝ} {U V : Ω → H}
    (hf : IsSmoothCylinderDerivative ζ f U) (hg : IsSmoothCylinderDerivative ζ g V) (h : H) :
    ∫ w, f w * inner ℝ (V w) h ∂P = ∫ w, (f w * ζ h w - inner ℝ (U w) h) * g w ∂P := by
  have := (SmoothDivergence.single hz hm hf h).2.2 g V
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (by norm_num) hg)
  simp only [real_inner_smul_right] at this
  rw [this]
  exact integral_congr_ae (.of_forall fun w ↦ mul_comm _ _)

/-- Duality tested on the product of a smooth cylinder and a Gaussian coordinate. -/
private lemma duality_mul_coordinate [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) {f g : Ω → ℝ} {U V : Ω → H}
    (hf : IsSmoothCylinderDerivative ζ f U) (hg : IsSmoothCylinderDerivative ζ g V) (h k : H) :
    ∫ w, (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w) ∂P =
      inner ℝ h k * (∫ w, f w * g w ∂P) + ∫ w, f w * ζ k w * inner ℝ (V w) h ∂P := by
  obtain ⟨c, B, hB, hc⟩ := GaussianStein.cutoff
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hf2 := memLp_smooth hz hf (p := 2) (by norm_num)
  have hg2 := memLp_smooth hz hg (p := 2) (by norm_num)
  have hk2 := memLp_smooth hz (isSmoothCylinderDerivative_coordinate ζ k) (p := 2) (by norm_num)
  have hV2 := memLp_inner hz hg h
  have hd2 := memLp_divergence hz hf h
  have hi1 : Integrable (fun w ↦ f w * ζ k w * inner ℝ (V w) h) P :=
    (memLp_mul_coordinate hz hf k).integrable_mul hV2
  have hi2 : Integrable (fun w ↦ f w * g w) P := hf2.integrable_mul hg2
  have hi3 : Integrable (fun w ↦ (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w)) P :=
    hd2.integrable_mul (memLp_mul_coordinate hz hg k)
  have hcm (n : ℕ) {q : Ω → ℝ} (hq : AEStronglyMeasurable q P) :
      AEStronglyMeasurable (fun w ↦ c n (q w)) P := (hc n).1.continuous.comp_aestronglyMeasurable hq
  have hdm (n : ℕ) {q : Ω → ℝ} (hq : AEStronglyMeasurable q P) :
      AEStronglyMeasurable (fun w ↦ deriv (c n) (q w)) P :=
    (hc n).1.continuous_deriv_one.comp_aestronglyMeasurable hq
  have hleft : Tendsto (fun n ↦ ∫ w, (f w * ζ h w - inner ℝ (U w) h) * (c n (g w) * c n (ζ k w)) ∂P) atTop
      (𝓝 (∫ w, (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ hd2.aestronglyMeasurable.mul ((hcm n hg2.aestronglyMeasurable).mul (hcm n hk2.aestronglyMeasurable)))
      hi3.norm (fun n ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ ?_)
    · simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hc n).2.2.1 _).1 ((hc n).2.2.1 _).1
        (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun n ↦ (hc n).2.2.2) (g w),
        cutoff_eventually (fun n ↦ (hc n).2.2.2) (ζ k w)] with n h1 h2
      rw [h1.1, h2.1]
  have hright : Tendsto (fun n ↦ ∫ w, f w * inner ℝ ((deriv (c n) (g w) * c n (ζ k w)) • V w +
      (c n (g w) * deriv (c n) (ζ k w)) • k) h ∂P) atTop
      (𝓝 (∫ w, (inner ℝ h k * (f w * g w) + f w * ζ k w * inner ℝ (V w) h) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w ↦ B * ‖f w * ζ k w * inner ℝ (V w) h‖ + B * |inner ℝ k h| * ‖f w * g w‖) (fun n ↦ ?_)
      ((hi1.norm.const_mul B).add (hi2.norm.const_mul _)) (fun n ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ ?_)
    · simp only [inner_add_left, real_inner_smul_left]
      exact hf2.aestronglyMeasurable.mul
        ((((hdm n hg2.aestronglyMeasurable).mul (hcm n hk2.aestronglyMeasurable)).mul hV2.aestronglyMeasurable).add
          (((hcm n hg2.aestronglyMeasurable).mul (hdm n hk2.aestronglyMeasurable)).mul_const _))
    · have h1 := ((hc n).2.2.1 (g w)).1
      have h2 := ((hc n).2.2.1 (g w)).2
      have h3 := ((hc n).2.2.1 (ζ k w)).1
      have h4 := ((hc n).2.2.1 (ζ k w)).2
      simp only [inner_add_left, real_inner_smul_left, norm_mul, Real.norm_eq_abs]
      calc
        _ ≤ |f w| * (|deriv (c n) (g w)| * |c n (ζ k w)| * |inner ℝ (V w) h| +
            |c n (g w)| * |deriv (c n) (ζ k w)| * |inner ℝ k h|) := by
          gcongr
          refine (abs_add_le _ _).trans_eq ?_
          simp only [abs_mul]
        _ ≤ |f w| * (B * |ζ k w| * |inner ℝ (V w) h| + |g w| * B * |inner ℝ k h|) := by gcongr
        _ = _ := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun n ↦ (hc n).2.2.2) (g w),
        cutoff_eventually (fun n ↦ (hc n).2.2.2) (ζ k w)] with n h1 h2
      rw [h1.1, h1.2, h2.1, h2.2, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm k h]
      ring
  rw [← integral_const_mul, ← integral_add (hi2.const_mul _) hi1]
  refine tendsto_nhds_unique hleft (hright.congr fun n ↦ ?_)
  exact duality hz hm hf (smoothCylinderDerivative_cutoffProduct hg
    (isSmoothCylinderDerivative_coordinate ζ k) (hc n).1 (hc n).2.1) h

/-- Differentiation under the integral sign of a pairing with a translated `C¹` function. -/
private lemma hasFDerivAt_translate {n : ℕ} {P : Measure Ω} {X : Ω → ℝ} {Z : Ω → Fin n → ℝ}
    {G : (Fin n → ℝ) → ℝ} {L : ℝ≥0} (T : ℝ × ℝ →L[ℝ] (Fin n → ℝ)) (hX : Integrable X P)
    (hZ : AEStronglyMeasurable Z P) (hG : ContDiff ℝ 1 G) (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L)
    (z : ℝ × ℝ) (hi : Integrable (fun w ↦ X w * G (Z w + T z)) P) :
    ∃ A : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y ↦ ∫ w, X w * G (Z w + T y) ∂P) A z ∧
      ∀ u, A u = ∫ w, X w * fderiv ℝ G (Z w + T z) (T u) ∂P := by
  have hdc : Continuous (fderiv ℝ G) := (contDiff_one_iff_fderiv.mp hG).2
  let F' : ℝ × ℝ → Ω → ℝ × ℝ →L[ℝ] ℝ := fun y w ↦ X w • (fderiv ℝ G (Z w + T y)).comp T
  have hmeas (y : ℝ × ℝ) : AEStronglyMeasurable (F' y) P := by
    have hcont : Continuous fun x : Fin n → ℝ ↦ (fderiv ℝ G (x + T y)).comp T :=
      (hdc.comp (continuous_id.add continuous_const)).clm_comp continuous_const
    exact hX.aestronglyMeasurable.smul (hcont.comp_aestronglyMeasurable hZ)
  have hbound (y : ℝ × ℝ) (w : Ω) : ‖F' y w‖ ≤ ‖X w‖ * (L * ‖T‖) := by
    rw [norm_smul]
    gcongr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hL _)
  have hbi : Integrable (fun w ↦ ‖X w‖ * (L * ‖T‖)) P := hX.norm.mul_const _
  refine ⟨∫ w, F' z w ∂P, ?_, fun u ↦ ?_⟩
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (F' := F') univ_mem
      (.of_forall fun y ↦ ?_) hi (hmeas z) (.of_forall fun w y _ ↦ hbound y w) hbi
      (.of_forall fun w y _ ↦ ?_)
    · exact hX.aestronglyMeasurable.mul
        ((hG.continuous.comp (continuous_id.add continuous_const)).comp_aestronglyMeasurable hZ)
    · have h1 : HasFDerivAt (fun y ↦ Z w + T y) T y := T.hasFDerivAt.const_add _
      exact ((hG.differentiable_one _).hasFDerivAt.comp y h1).const_mul (X w)
  · rw [ContinuousLinearMap.integral_apply (hbi.mono' (hmeas z) (.of_forall (hbound z)))]
    rfl

/-- The pairing of an elementary divergence with a directional derivative is symmetric in the two
directions. -/
private lemma divergence_inner_comm [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) {f g : Ω → ℝ} {U V : Ω → H}
    (hf : IsSmoothCylinderDerivative ζ f U) (hg : IsSmoothCylinderDerivative ζ g V) (h k : H) :
    ∫ w, (f w * ζ h w - inner ℝ (U w) h) * inner ℝ (V w) k ∂P =
      ∫ w, (f w * ζ k w - inner ℝ (U w) k) * inner ℝ (V w) h ∂P := by
  obtain ⟨n, v, G, hG, hb, rfl, rfl⟩ := hg
  obtain ⟨L, -, hL⟩ := CylinderComposition.bound hG.differentiable_one hb
  obtain ⟨C, hC⟩ := hb
  let Z : Ω → Fin n → ℝ := fun w i ↦ ζ (v i) w
  have hZ : AEStronglyMeasurable Z P := (Measurable.of_eval fun i ↦ hm (v i)).aestronglyMeasurable
  let T : ℝ × ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦
    (inner ℝ (v i) h : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (inner ℝ (v i) k : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hT (u : ℝ × ℝ) (i : Fin n) : T u i = inner ℝ (v i) h * u.1 + inner ℝ (v i) k * u.2 := rfl
  let g : ℝ × ℝ → Ω → ℝ := fun z w ↦ G (Z w + T z)
  let V : ℝ × ℝ → Ω → H := fun z w ↦ ∑ i, partialDeriv i G (Z w + T z) • v i
  have hgV (z : ℝ × ℝ) : IsSmoothCylinderDerivative ζ (g z) (V z) := by
    have hp (i : Fin n) (x : Fin n → ℝ) :
        partialDeriv i (fun x ↦ G (x + T z)) x = partialDeriv i G (x + T z) := by
      simp only [partialDeriv, fderiv_comp_add_right]
    refine ⟨n, v, fun x ↦ G (x + T z), hG.comp (contDiff_id.add contDiff_const),
      ⟨C, fun i x ↦ by rw [hp]; exact hC i _⟩, rfl, ?_⟩
    simp only [hp]
    rfl
  have hVin (z u : ℝ × ℝ) (w : Ω) : fderiv ℝ G (Z w + T z) (T u) =
      u.1 * inner ℝ (V z w) h + u.2 * inner ℝ (V z w) k := by
    rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv]
    simp only [V, sum_inner, real_inner_smul_left, hT, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hf2 := memLp_smooth hz hf (p := 2) (by norm_num)
  have hg2 (z : ℝ × ℝ) := memLp_smooth hz (hgV z) (p := 2) (by norm_num)
  let δ : H → Ω → ℝ := fun a w ↦ f w * ζ a w - inner ℝ (U w) a
  have hδ (a : H) : MemLp (δ a) 2 P := memLp_divergence hz hf a
  let φ : H → ℝ × ℝ → ℝ := fun a z ↦ ∫ w, δ a w * G (Z w + T z) ∂P
  have hF (z : ℝ × ℝ) : HasFDerivAt (fun y ↦ ∫ w, f w * G (Z w + T y) ∂P)
      (φ h z • ContinuousLinearMap.fst ℝ ℝ ℝ + φ k z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    obtain ⟨A, hA, hAu⟩ := hasFDerivAt_translate T (hf2.integrable one_le_two) hZ hG hL z
      (hf2.integrable_mul (hg2 z))
    convert hA using 1
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hih : Integrable (fun w ↦ f w * inner ℝ (V z w) h) P := hf2.integrable_mul (memLp_inner hz (hgV z) h)
    have hik : Integrable (fun w ↦ f w * inner ℝ (V z w) k) P := hf2.integrable_mul (memLp_inner hz (hgV z) k)
    calc
      _ = u.1 * φ h z + u.2 * φ k z := by
        change φ h z * u.1 + φ k z * u.2 = _
        ring
      _ = u.1 * (∫ w, f w * inner ℝ (V z w) h ∂P) + u.2 * ∫ w, f w * inner ℝ (V z w) k ∂P := by
        rw [duality hz hm hf (hgV z) h, duality hz hm hf (hgV z) k]
      _ = ∫ w, (u.1 * (f w * inner ℝ (V z w) h) + u.2 * (f w * inner ℝ (V z w) k)) ∂P := by
        rw [integral_add (hih.const_mul _) (hik.const_mul _), integral_const_mul, integral_const_mul]
      _ = A u := by
        rw [hAu]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        simp only [hVin]
        ring
  obtain ⟨A, hA, hAu⟩ := hasFDerivAt_translate T ((hδ h).integrable one_le_two) hZ hG hL 0
    ((hδ h).integrable_mul (hg2 0))
  obtain ⟨B, hB, hBu⟩ := hasFDerivAt_translate T ((hδ k).integrable one_le_two) hZ hG hL 0
    ((hδ k).integrable_mul (hg2 0))
  have hF' := (hA.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add (hB.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hsymm := second_derivative_symmetric hF hF' (0, 1) (1, 0)
  have hAB : A (0, 1) = B (1, 0) := by
    simpa using hsymm
  rw [hAu, hBu] at hAB
  simp only [hVin] at hAB
  simpa [V, Z, δ] using hAB

/-- The covariance of the divergences of two smooth scalar cylinders times fixed vectors: the trace
term pairs each derivative with the direction of the other factor. -/
theorem mixed {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hz : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) {f g : Ω → ℝ} {U V : Ω → H} (hf : IsSmoothCylinderDerivative ζ f U)
    (hg : IsSmoothCylinderDerivative ζ g V) (h k : H) :
    (∫ w, (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w - inner ℝ (V w) k) ∂P) =
    inner ℝ h k * (∫ w, f w * g w ∂P) + ∫ w, inner ℝ (U w) k * inner ℝ (V w) h ∂P := by
  have hd := memLp_divergence hz hf h
  have hV := memLp_inner hz hg h
  have hi1 : Integrable (fun w ↦ (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w)) P :=
    hd.integrable_mul (memLp_mul_coordinate hz hg k)
  have hi2 : Integrable (fun w ↦ (f w * ζ h w - inner ℝ (U w) h) * inner ℝ (V w) k) P :=
    hd.integrable_mul (memLp_inner hz hg k)
  have hi3 : Integrable (fun w ↦ f w * ζ k w * inner ℝ (V w) h) P := (memLp_mul_coordinate hz hf k).integrable_mul hV
  have hi4 : Integrable (fun w ↦ inner ℝ (U w) k * inner ℝ (V w) h) P := (memLp_inner hz hf k).integrable_mul hV
  simp only [mul_sub]
  rw [integral_sub hi1 hi2, duality_mul_coordinate hz hm hf hg h k, divergence_inner_comm hz hm hf hg h k]
  simp only [sub_mul]
  rw [integral_sub hi3 hi4]
  ring

end RankCovariance

end

end Kallenberg.Internal.MalliavinCalculus
