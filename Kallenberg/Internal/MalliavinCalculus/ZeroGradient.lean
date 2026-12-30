/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
import Kallenberg.Internal.MalliavinCalculus.ProductStein
import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Kallenberg.Internal.MalliavinCalculus.AdjointTests
import Kallenberg.Internal.WienerChaos.FourierTotal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! # Auxiliary results: Fourier tests for constants and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isIsonormal_congr_ae {ζ Z : H → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (hZ : ∀ h, ζ h =ᵐ[P] Z h) : IsIsonormal Z P where
  isGaussianProcess := hζ.isGaussianProcess.congr hZ
  integral_eval h := by
    rw [← integral_congr_ae (hZ h)]
    exact hζ.integral_eval h
  covariance_eval h k := by
    rw [← Kallenberg.Internal.BrownianCalculus.covariance_congr_ae (hZ h) (hZ k)]
    exact hζ.covariance_eval h k

private lemma exists_smoothCylinderDerivative_modification {ζ Z : H → Ω → ℝ} {P : Measure Ω}
    {ξ : Ω → ℝ} {U : Ω → H} (h : IsSmoothCylinderDerivative ζ ξ U)
    (hZ : ∀ h, ζ h =ᵐ[P] Z h) :
    ∃ ξ' U', IsSmoothCylinderDerivative Z ξ' U' ∧ ξ' =ᵐ[P] ξ ∧ U' =ᵐ[P] U := by
  classical
  obtain ⟨n, a, f, hf, hb, hξ, hU⟩ := h
  let ξ' : Ω → ℝ := fun ω ↦ f (fun i ↦ Z (a i) ω)
  let U' : Ω → H := fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ Z (a j) ω) • a i
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin n, Z (a i) ω = ζ (a i) ω := by
    exact ae_all_iff.2 fun i ↦ (hZ (a i)).symm
  refine ⟨ξ', U', ⟨n, a, f, hf, hb, rfl, rfl⟩, ?_, ?_⟩
  · filter_upwards [hcoord] with ω hω
    simp only [ξ']
    rw [hξ]
    exact congrArg f (funext fun i ↦ hω i)
  · filter_upwards [hcoord] with ω hω
    simp only [U']
    rw [hU]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x ↦ partialDeriv i f x • a i) (funext fun j ↦ hω j)

private lemma smoothCylinderDerivative_stronglyMeasurable_process
    {Z : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative Z ξ U) :
    StronglyMeasurable[processMeasurableSpace Z] ξ := by
  obtain ⟨n, a, f, hf, -, hξ, -⟩ := h
  have hZ_process : ∀ b : H, Measurable[processMeasurableSpace Z] (Z b) := fun b ↦ by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : H ↦ MeasurableSpace.comap (Z k) inferInstance) b
  have hZ : Measurable[processMeasurableSpace Z] (fun ω (i : Fin n) ↦ Z (a i) ω) :=
    @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) (processMeasurableSpace Z) (fun _ ↦ inferInstance)
      (fun ω i ↦ Z (a i) ω) (fun i ↦ hZ_process (a i))
  have hξ_meas : Measurable[processMeasurableSpace Z] ξ := by
    rw [hξ]
    exact Measurable.comp (mα := processMeasurableSpace Z) hf.continuous.measurable hZ
  exact @Measurable.stronglyMeasurable Ω ℝ ξ (processMeasurableSpace Z) inferInstance inferInstance
    inferInstance inferInstance inferInstance hξ_meas

private lemma smoothCylinderDerivative_grad_stronglyMeasurable_process
    {Z : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative Z ξ U) :
    StronglyMeasurable[processMeasurableSpace Z] U := by
  classical
  obtain ⟨n, a, f, hf, -, -, hU⟩ := h
  have hZ_process : ∀ b : H, Measurable[processMeasurableSpace Z] (Z b) := fun b ↦ by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : H ↦ MeasurableSpace.comap (Z k) inferInstance) b
  have hZ : Measurable[processMeasurableSpace Z] (fun ω (i : Fin n) ↦ Z (a i) ω) :=
    @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) (processMeasurableSpace Z) (fun _ ↦ inferInstance)
      (fun ω i ↦ Z (a i) ω) (fun i ↦ hZ_process (a i))
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  rw [hU]
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  have hmeas : Measurable[processMeasurableSpace Z]
      (fun ω ↦ partialDeriv i f (fun j ↦ Z (a j) ω)) :=
    Measurable.comp (mα := processMeasurableSpace Z) (hpartial_cont i).measurable hZ
  exact ((hmeas.stronglyMeasurable : StronglyMeasurable[processMeasurableSpace Z] _).smul_const (a i))

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma aestronglyMeasurable_of_tendsto_ae_process
    {Z : H → Ω → ℝ} {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, StronglyMeasurable[processMeasurableSpace Z] (f n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[processMeasurableSpace Z] g P := by
  let h : Ω → ℝ := fun ω ↦ limUnder atTop (fun n ↦ f n ω)
  have hh : StronglyMeasurable[processMeasurableSpace Z] h :=
    @StronglyMeasurable.limUnder ℕ Ω ℝ (processMeasurableSpace Z) inferInstance inferInstance
      atTop inferInstance (fun n ↦ f n) inferInstance inferInstance (fun n ↦ hf n)
  have heq : h =ᵐ[P] g := by
    filter_upwards [hlim] with ω hω
    exact hω.limUnder_eq
  exact (@StronglyMeasurable.aestronglyMeasurable Ω ℝ _ (processMeasurableSpace Z) m P h hh).congr heq

private lemma ae_sum_finset_eq_of_isIsonormal {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (I : Finset H) (c : H → ℝ) :
    (fun ω ↦ ∑ i ∈ I, c i * ζ i ω) =ᵐ[P] ζ (∑ i ∈ I, c i • i) := by
  classical
  have hzero : ζ (0 : H) =ᵐ[P] 0 := by
    have h := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 0 0 (0 : H) (0 : H)).1
    filter_upwards [h] with ω hω
    simpa using hω
  induction I using Finset.induction_on with
  | empty =>
    filter_upwards [hzero] with ω hω
    simpa using hω.symm
  | insert x s hx ih =>
    have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ (c x) 1 x
      (∑ i ∈ s, c i • i)).1
    have hsum_lin : ∑ i ∈ insert x s, c i • i = c x • x + (1 : ℝ) • ∑ i ∈ s, c i • i := by
      rw [Finset.sum_insert hx]
      simp
    filter_upwards [hlin, ih] with ω hlinω ihω
    rw [Finset.sum_insert hx]
    trans c x * ζ x ω + ζ (∑ i ∈ s, c i • i) ω
    · rw [ihω]
    · rw [hsum_lin, hlinω]
      simp

private lemma ae_sum_eq_of_isIsonormal {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (I : Finset H) (c : I → ℝ) :
    (fun ω ↦ ∑ i : I, c i * ζ i.val ω) =ᵐ[P] ζ (∑ i : I, c i • i.val) := by
  classical
  let cₑ : H → ℝ := fun x ↦ if hx : x ∈ I then c ⟨x, hx⟩ else 0
  have hcoe (ω : Ω) : ∑ i : I, c i * ζ i.val ω = ∑ i ∈ I, cₑ i * ζ i ω := by
    rw [← Finset.sum_coe_sort I (fun i : H ↦ cₑ i * ζ i ω)]
    apply Finset.sum_congr rfl
    intro i _
    simp [cₑ, i.property]
  have hcoe' : ∑ i : I, c i • i.val = ∑ i ∈ I, cₑ i • i := by
    rw [← Finset.sum_coe_sort I (fun i : H ↦ cₑ i • i)]
    apply Finset.sum_congr rfl
    intro i _
    simp [cₑ, i.property]
  filter_upwards [ae_sum_finset_eq_of_isIsonormal hζ I cₑ] with ω hω
  simpa only [hcoe ω, hcoe'] using hω

private lemma partialDeriv_cos_fin_one (t : ℝ) (i : Fin 1) (x : Fin 1 → ℝ) :
    partialDeriv i (fun x : Fin 1 → ℝ ↦ Real.cos (t * x 0)) x =
      -t * Real.sin (t * x 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [partialDeriv]
  have hlin : HasFDerivAt (fun x : Fin 1 → ℝ ↦ t * x 0)
      (t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul t
  have hcomp := (Real.hasDerivAt_cos (t * x 0)).comp_hasFDerivAt x hlin
  have hF : HasFDerivAt (fun x : Fin 1 → ℝ ↦ Real.cos (t * x 0))
      ((-Real.sin (t * x 0)) •
        (t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) x := by
    simpa only [Function.comp_def] using hcomp
  rw [hF.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    ite_true, mul_one, smul_eq_mul]
  ring

private lemma partialDeriv_sin_fin_one (t : ℝ) (i : Fin 1) (x : Fin 1 → ℝ) :
    partialDeriv i (fun x : Fin 1 → ℝ ↦ Real.sin (t * x 0)) x =
      t * Real.cos (t * x 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [partialDeriv]
  have hlin : HasFDerivAt (fun x : Fin 1 → ℝ ↦ t * x 0)
      (t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul t
  have hcomp := (Real.hasDerivAt_sin (t * x 0)).comp_hasFDerivAt x hlin
  have hF : HasFDerivAt (fun x : Fin 1 → ℝ ↦ Real.sin (t * x 0))
      ((Real.cos (t * x 0)) •
        (t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) x := by
    simpa only [Function.comp_def] using hcomp
  rw [hF.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    ite_true, mul_one, smul_eq_mul]
  ring

private lemma isSmoothCylinderDerivative_cos (Z : H → Ω → ℝ) (h : H) (t : ℝ) :
    IsSmoothCylinderDerivative Z (fun ω ↦ Real.cos (t * Z h ω))
      (fun ω ↦ (-t * Real.sin (t * Z h ω)) • h) := by
  refine ⟨1, fun _ ↦ h, fun x : Fin 1 → ℝ ↦ Real.cos (t * x 0),
    by fun_prop, ⟨|t|, fun i x ↦ ?_⟩, rfl, ?_⟩
  · rw [partialDeriv_cos_fin_one, Real.norm_eq_abs, abs_mul, abs_neg]
    have hsin : |Real.sin (t * x 0)| ≤ 1 := Real.abs_sin_le_one _
    calc |t| * |Real.sin (t * x 0)| ≤ |t| * 1 := by
          exact mul_le_mul_of_nonneg_left hsin (abs_nonneg t)
      _ = |t| := mul_one _
  · funext ω
    simp only [Fin.sum_univ_one, partialDeriv_cos_fin_one]

private lemma isSmoothCylinderDerivative_sin (Z : H → Ω → ℝ) (h : H) (t : ℝ) :
    IsSmoothCylinderDerivative Z (fun ω ↦ Real.sin (t * Z h ω))
      (fun ω ↦ (t * Real.cos (t * Z h ω)) • h) := by
  refine ⟨1, fun _ ↦ h, fun x : Fin 1 → ℝ ↦ Real.sin (t * x 0),
    by fun_prop, ⟨|t|, fun i x ↦ ?_⟩, rfl, ?_⟩
  · rw [partialDeriv_sin_fin_one, Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos (t * x 0)| ≤ 1 := Real.abs_cos_le_one _
    calc |t| * |Real.cos (t * x 0)| ≤ |t| * 1 := by
          exact mul_le_mul_of_nonneg_left hcos (abs_nonneg t)
      _ = |t| := mul_one _
  · funext ω
    simp only [Fin.sum_univ_one, partialDeriv_sin_fin_one]

private lemma centered_trig_identity {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U)
    {β β' : Ω → ℝ} {h : H}
    (hβ : IsSmoothCylinderDerivative ζ β (fun ω ↦ β' ω • h))
    (hβ_ae : AEStronglyMeasurable β P) (hβ'_ae : AEStronglyMeasurable β' P)
    (hβ_bound : ∃ C : ℝ, ∀ ω, ‖β ω‖ ≤ C)
    (hβ'_bound : ∃ C : ℝ, ∀ ω, ‖β' ω‖ ≤ C)
    (k : H) :
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * (β ω * ζ k ω - β' ω * inner ℝ h k) ∂P =
      ∫ ω, β ω * inner ℝ (U ω) k ∂P := by
  classical
  obtain ⟨Cβ, hCβ⟩ := hβ_bound
  obtain ⟨Cβ', hCβ'⟩ := hβ'_bound
  obtain ⟨hξmem, hUmem, ξs, Us, hS, hξlim, hUlim⟩ := hξ
  let c : ℝ := ∫ ω, ξ ω ∂P
  let g1 : Ω → ℝ := fun ω ↦ β ω * ζ k ω
  let g2 : Ω → ℝ := fun ω ↦ β' ω * inner ℝ h k
  let g : Ω → ℝ := fun ω ↦ g1 ω - g2 ω
  have hζk : MemLp (ζ k) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval k).memLp_two
  have hβL : MemLp β ∞ P := memLp_top_of_bound hβ_ae Cβ (Eventually.of_forall hCβ)
  have hβ'L : MemLp β' ∞ P := memLp_top_of_bound hβ'_ae Cβ' (Eventually.of_forall hCβ')
  have hβζk : MemLp g1 2 P := hβL.fun_mul hζk
  have hβ'c : MemLp g2 2 P := hβ'L.fun_mul (memLp_const (p := 2) (inner ℝ h k))
  have hgL : MemLp g 2 P := hβζk.sub hβ'c
  have hg_int : Integrable g P := hgL.integrable (by norm_num)
  have hSD (n : ℕ) : HasMalliavinDerivative ζ P 2 (ξs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) (hS n)
  have hstep (n : ℕ) :
      ∫ ω, ξs n ω * g ω ∂P = ∫ ω, β ω * inner ℝ (Us n ω) k ∂P := by
    have hstein := integral_mul_smoothCylinderDerivative hζ (hS n) hβ k
    have hA : ∫ ω, ξs n ω * g1 ω ∂P =
        ∫ ω, ξs n ω * inner ℝ (β' ω • h) k ∂P + ∫ ω, β ω * inner ℝ (Us n ω) k ∂P := by
      calc
        ∫ ω, ξs n ω * g1 ω ∂P = ∫ ω, ξs n ω * β ω * ζ k ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          simp only [g1]
          ring
        _ = _ := hstein
    have hB : ∫ ω, ξs n ω * inner ℝ (β' ω • h) k ∂P = ∫ ω, ξs n ω * g2 ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [g2]
      rw [real_inner_smul_left]
    have hξs2 : MemLp (ξs n) 2 P := (hSD n).1.1
    have hsub : ∫ ω, ξs n ω * g ω ∂P =
        (∫ ω, ξs n ω * g1 ω ∂P) - ∫ ω, ξs n ω * g2 ω ∂P := by
      calc
        ∫ ω, ξs n ω * g ω ∂P = ∫ ω, (ξs n ω * g1 ω - ξs n ω * g2 ω) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          simp only [g]
          ring
        _ = _ := integral_sub (hξs2.integrable_mul hβζk) (hξs2.integrable_mul hβ'c)
    rw [hsub, hA, hB]
    ring
  have hleft : Tendsto (fun n ↦ ∫ ω, ξs n ω * g ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * g ω ∂P)) := by
    have hpair := AdjointTests.pairLimit (E := ℝ) (X := ξs) (x := ξ) (Y := g)
      (fun n ↦ (hSD n).1.1) hξmem.1 hgL hξlim
    simpa only [Real.inner_apply] using hpair
  have hYmem : MemLp (fun ω ↦ β ω • k) 2 P := by
    refine MemLp.of_le_mul (c := |Cβ|) (memLp_const (p := 2) (k : H)) (hβ_ae.smul_const k) ?_
    filter_upwards with ω
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hCβ ω).trans (le_abs_self Cβ)) (norm_nonneg k)
  have hright : Tendsto (fun n ↦ ∫ ω, β ω * inner ℝ (Us n ω) k ∂P) atTop
      (𝓝 (∫ ω, β ω * inner ℝ (U ω) k ∂P)) := by
    have hpair := AdjointTests.pairLimit (E := H) (X := Us) (x := U)
      (Y := fun ω ↦ β ω • k)
      (fun n ↦ (hSD n).2.1.1) hUmem.1 hYmem hUlim
    simpa only [real_inner_smul_right] using hpair
  have hseq : (fun n ↦ ∫ ω, ξs n ω * g ω ∂P) =
      (fun n ↦ ∫ ω, β ω * inner ℝ (Us n ω) k ∂P) := funext hstep
  rw [hseq] at hleft
  have hξg : ∫ ω, ξ ω * g ω ∂P = ∫ ω, β ω * inner ℝ (U ω) k ∂P :=
    tendsto_nhds_unique hleft hright
  have hconst : IsSmoothCylinderDerivative ζ (fun _ ↦ c) (0 : Ω → H) := by
    refine ⟨0, Fin.elim0, fun _ ↦ c, contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl, ?_⟩
    funext ω
    simp
  have hconst_int : ∫ ω, c * g ω ∂P = 0 := by
    have hstein := integral_mul_smoothCylinderDerivative hζ hconst hβ k
    have hzero_rhs : ∫ ω, β ω * inner ℝ ((0 : Ω → H) ω) k ∂P = 0 := by
      simp
    have hg1_int : Integrable g1 P := hβζk.integrable (by norm_num)
    have hg2_int : Integrable g2 P := hβ'c.integrable (by norm_num)
    have hcg1 : ∫ ω, c * g1 ω ∂P = ∫ ω, c * g2 ω ∂P := by
      calc
        ∫ ω, c * g1 ω ∂P = ∫ ω, c * β ω * ζ k ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          simp only [g1]
          ring
        _ = ∫ ω, c * inner ℝ (β' ω • h) k ∂P +
              ∫ ω, β ω * inner ℝ ((0 : Ω → H) ω) k ∂P := hstein
        _ = ∫ ω, c * g2 ω ∂P := by
          rw [hzero_rhs, add_zero]
          apply integral_congr_ae
          filter_upwards with ω
          simp only [g2]
          rw [real_inner_smul_left]
    have hsub : ∫ ω, c * g ω ∂P = (∫ ω, c * g1 ω ∂P) - ∫ ω, c * g2 ω ∂P := by
      rw [← integral_sub (hg1_int.const_mul c) (hg2_int.const_mul c)]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [g]
      ring
    rw [hsub, hcg1, sub_self]
  have hξg_int : Integrable (fun ω ↦ ξ ω * g ω) P := hξmem.1.integrable_mul hgL
  have hcg_int : Integrable (fun ω ↦ c * g ω) P := hg_int.const_mul c
  calc
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * (β ω * ζ k ω - β' ω * inner ℝ h k) ∂P =
        ∫ ω, (ξ ω * g ω - c * g ω) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [c, g]
      ring
    _ = (∫ ω, ξ ω * g ω ∂P) - ∫ ω, c * g ω ∂P := integral_sub hξg_int hcg_int
    _ = ∫ ω, β ω * inner ℝ (U ω) k ∂P := by rw [hξg, hconst_int, sub_zero]

private lemma centered_cos_identity {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (h k : H) (t : ℝ) :
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) *
      (Real.cos (t * ζ h ω) * ζ k ω + t * Real.sin (t * ζ h ω) * inner ℝ h k) ∂P =
      ∫ ω, Real.cos (t * ζ h ω) * inner ℝ (U ω) k ∂P := by
  have hβ : IsSmoothCylinderDerivative ζ (fun ω ↦ Real.cos (t * ζ h ω))
      (fun ω ↦ (-t * Real.sin (t * ζ h ω)) • h) := isSmoothCylinderDerivative_cos ζ h t
  have hζh : AEStronglyMeasurable (ζ h) P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two.aestronglyMeasurable
  have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (t * x)) := by fun_prop
  have hsin_cont : Continuous (fun x : ℝ ↦ Real.sin (t * x)) := by fun_prop
  have hβ_ae : AEStronglyMeasurable (fun ω ↦ Real.cos (t * ζ h ω)) P :=
    hcos_cont.comp_aestronglyMeasurable hζh
  have hβ'_ae : AEStronglyMeasurable (fun ω ↦ -t * Real.sin (t * ζ h ω)) P :=
    (continuous_const.mul hsin_cont).comp_aestronglyMeasurable hζh
  have hβ_bound : ∃ C : ℝ, ∀ ω, ‖Real.cos (t * ζ h ω)‖ ≤ C :=
    ⟨1, fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩
  have hβ'_bound : ∃ C : ℝ, ∀ ω, ‖-t * Real.sin (t * ζ h ω)‖ ≤ C :=
    ⟨|t|, fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc |t| * |Real.sin (t * ζ h ω)| ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg t)
        _ = |t| := mul_one _⟩
  have hmain := centered_trig_identity hζ hξ hβ hβ_ae hβ'_ae hβ_bound hβ'_bound k
  calc
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) *
        (Real.cos (t * ζ h ω) * ζ k ω + t * Real.sin (t * ζ h ω) * inner ℝ h k) ∂P =
        ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) *
          (Real.cos (t * ζ h ω) * ζ k ω -
            (-t * Real.sin (t * ζ h ω)) * inner ℝ h k) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = _ := hmain

private lemma centered_sin_identity {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (h k : H) (t : ℝ) :
    ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) *
      (Real.sin (t * ζ h ω) * ζ k ω - t * Real.cos (t * ζ h ω) * inner ℝ h k) ∂P =
      ∫ ω, Real.sin (t * ζ h ω) * inner ℝ (U ω) k ∂P := by
  have hβ : IsSmoothCylinderDerivative ζ (fun ω ↦ Real.sin (t * ζ h ω))
      (fun ω ↦ (t * Real.cos (t * ζ h ω)) • h) := isSmoothCylinderDerivative_sin ζ h t
  have hζh : AEStronglyMeasurable (ζ h) P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two.aestronglyMeasurable
  have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (t * x)) := by fun_prop
  have hsin_cont : Continuous (fun x : ℝ ↦ Real.sin (t * x)) := by fun_prop
  have hβ_ae : AEStronglyMeasurable (fun ω ↦ Real.sin (t * ζ h ω)) P :=
    hsin_cont.comp_aestronglyMeasurable hζh
  have hβ'_ae : AEStronglyMeasurable (fun ω ↦ t * Real.cos (t * ζ h ω)) P :=
    (continuous_const.mul hcos_cont).comp_aestronglyMeasurable hζh
  have hβ_bound : ∃ C : ℝ, ∀ ω, ‖Real.sin (t * ζ h ω)‖ ≤ C :=
    ⟨1, fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
  have hβ'_bound : ∃ C : ℝ, ∀ ω, ‖t * Real.cos (t * ζ h ω)‖ ≤ C :=
    ⟨|t|, fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |t| * |Real.cos (t * ζ h ω)| ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg t)
        _ = |t| := mul_one _⟩
  exact centered_trig_identity hζ hξ hβ hβ_ae hβ'_ae hβ_bound hβ'_bound k

private lemma integrable_mul_bounded_of_memLp {ξ : Ω → ℝ} {P : Measure Ω} {c : ℝ}
    [IsProbabilityMeasure P] (hξ : MemLp ξ 2 P) {g : Ω → ℝ} (hg : AEStronglyMeasurable g P)
    (hg_bound : ∃ C, ∀ ω, ‖g ω‖ ≤ C) :
    Integrable (fun ω ↦ (ξ ω - c) * g ω) P := by
  obtain ⟨C, hC⟩ := hg_bound
  have hξc : MemLp (fun ω ↦ ξ ω - c) 2 P := hξ.sub (memLp_const (p := 2) c)
  have hfg : AEStronglyMeasurable (fun ω ↦ (ξ ω - c) * g ω) P :=
    (hξ.aestronglyMeasurable.sub aestronglyMeasurable_const).mul hg
  have hmem : MemLp (fun ω ↦ (ξ ω - c) * g ω) 2 P := by
    refine MemLp.of_le_mul (c := |C|) hξc hfg ?_
    filter_upwards with ω
    rw [norm_mul]
    calc ‖ξ ω - c‖ * ‖g ω‖ ≤ ‖ξ ω - c‖ * |C| :=
          mul_le_mul_of_nonneg_left ((hC ω).trans (le_abs_self C)) (norm_nonneg _)
      _ = |C| * ‖ξ ω - c‖ := mul_comm _ _
  exact hmem.integrable (by norm_num)

private lemma memLp_trig_mul_coordinate {ζ : H → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (h : H) (t : ℝ) :
    MemLp (fun ω ↦ Real.sin (t * ζ h ω) * ζ h ω) 2 P ∧
      MemLp (fun ω ↦ Real.cos (t * ζ h ω) * ζ h ω) 2 P := by
  have hζh2 : MemLp (ζ h) 2 P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hζh_ae : AEStronglyMeasurable (ζ h) P := hζh2.aestronglyMeasurable
  have hsin_cont : Continuous (fun x : ℝ ↦ Real.sin (t * x)) := by fun_prop
  have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (t * x)) := by fun_prop
  have hsin_ae : AEStronglyMeasurable (fun ω ↦ Real.sin (t * ζ h ω)) P :=
    hsin_cont.comp_aestronglyMeasurable hζh_ae
  have hcos_ae : AEStronglyMeasurable (fun ω ↦ Real.cos (t * ζ h ω)) P :=
    hcos_cont.comp_aestronglyMeasurable hζh_ae
  have hsinL : MemLp (fun ω ↦ Real.sin (t * ζ h ω)) ∞ P :=
    memLp_top_of_bound hsin_ae 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcosL : MemLp (fun ω ↦ Real.cos (t * ζ h ω)) ∞ P :=
    memLp_top_of_bound hcos_ae 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  exact ⟨hsinL.fun_mul hζh2, hcosL.fun_mul hζh2⟩

private lemma hasDerivAt_integral_centered_comp {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ}
    (hξ2 : MemLp ξ 2 P) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f')
    (hf_bd : ∀ x, |f x| ≤ 1) (hf'_bd : ∀ x, |f' x| ≤ 1)
    (h : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * f (s * ζ h ω) ∂P)
      (∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * (f' (t * ζ h ω) * ζ h ω) ∂P) t := by
  classical
  let c : ℝ := ∫ ω, ξ ω ∂P
  let F : ℝ → Ω → ℝ := fun s ω ↦ (ξ ω - c) * f (s * ζ h ω)
  let F' : ℝ → Ω → ℝ := fun s ω ↦ (ξ ω - c) * (f' (s * ζ h ω) * ζ h ω)
  let bound : Ω → ℝ := fun ω ↦ |ξ ω - c| * |ζ h ω|
  have hξm : AEStronglyMeasurable ξ P := hξ2.aestronglyMeasurable
  have hζh2 : MemLp (ζ h) 2 P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hζh : AEStronglyMeasurable (ζ h) P := hζh2.aestronglyMeasurable
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hξc : MemLp (fun ω ↦ ξ ω - c) 2 P := hξ2.sub (memLp_const (p := 2) c)
  have hF_ae (s : ℝ) : AEStronglyMeasurable (F s) P :=
    (hξm.sub aestronglyMeasurable_const).mul
      ((hf_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ s * x)).comp_aestronglyMeasurable hζh)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) P :=
    Eventually.of_forall hF_ae
  have hF_int : Integrable (F t) P := by
    have hmem : MemLp (F t) 2 P := by
      refine MemLp.of_le_mul (c := 1) hξc (hF_ae t) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      calc |ξ ω - c| * |f (t * ζ h ω)| ≤ |ξ ω - c| * 1 :=
            mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
        _ = 1 * |ξ ω - c| := by ring
    exact hmem.integrable (by norm_num)
  have hF'_ae (s : ℝ) : AEStronglyMeasurable (F' s) P :=
    (hξm.sub aestronglyMeasurable_const).mul
      (((hf'_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ s * x)).comp_aestronglyMeasurable hζh).mul hζh)
  have hF'_meas : AEStronglyMeasurable (F' t) P := hF'_ae t
  have h_bound : ∀ᵐ ω ∂P, ∀ s ∈ (Set.univ : Set ℝ), ‖F' s ω‖ ≤ bound ω := by
    filter_upwards with ω s _
    simp only [F', bound, Real.norm_eq_abs, abs_mul]
    calc |ξ ω - c| * (|f' (s * ζ h ω)| * |ζ h ω|)
        ≤ |ξ ω - c| * (1 * |ζ h ω|) := by
          gcongr
          exact hf'_bd _
      _ = |ξ ω - c| * |ζ h ω| := by ring
  have hbound_int : Integrable bound P := by
    have h := hξc.integrable_mul hζh2
    simpa only [bound, Real.norm_eq_abs, Pi.mul_apply, abs_mul] using h.norm
  have hderiv (ω : Ω) (s : ℝ) : HasDerivAt (fun s : ℝ ↦ F s ω) (F' s ω) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ζ h ω) (ζ h ω) s := by
      simpa using (hasDerivAt_id s).mul_const (ζ h ω)
    have h2 := (hf (s * ζ h ω)).comp s h1
    have h3 := h2.const_mul (ξ ω - c)
    simpa only [F, F', Function.comp_def, mul_assoc] using h3
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := F) (x₀ := t)
    (s := Set.univ) (bound := bound) (F' := F')
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int
    (Eventually.of_forall fun ω ↦ fun s _ ↦ hderiv ω s)
  simpa only [F, F', c] using hres.2

private lemma centered_cos_deriv_eq_neg_of_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hU0 : U =ᵐ[P] 0) (h : H) :
    ∀ t : ℝ, ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * (-Real.sin (t * ζ h ω) * ζ h ω) ∂P =
      -(t * ‖h‖ ^ 2) * ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.cos (t * ζ h ω) ∂P := by
  intro t
  let c : ℝ := ∫ ω, ξ ω ∂P
  have hsin := centered_sin_identity hζ hξ h h t
  have hR : ∫ ω, Real.sin (t * ζ h ω) * inner ℝ (U ω) h ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hU0] with ω hω
    rw [hω]
    simp
  rw [hR] at hsin
  have h1 : Integrable (fun ω ↦ (ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω)) P := by
    have hm := (memLp_trig_mul_coordinate hζ h t).1
    have hξc : MemLp (fun ω ↦ ξ ω - c) 2 P := hξ.1.1.sub (memLp_const (p := 2) c)
    exact hξc.integrable_mul hm
  have h2 : Integrable (fun ω ↦ (ξ ω - c) * Real.cos (t * ζ h ω)) P := by
    apply integrable_mul_bounded_of_memLp hξ.1.1
    · have hζh : AEStronglyMeasurable (ζ h) P :=
        (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two.aestronglyMeasurable
      exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (t * x))).comp_aestronglyMeasurable hζh
    · exact ⟨1, fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩
  have hsplit : ∫ ω, (ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω - t * Real.cos (t * ζ h ω) * inner ℝ h h) ∂P =
      (∫ ω, (ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω) ∂P) -
        (t * ‖h‖ ^ 2) * ∫ ω, (ξ ω - c) * Real.cos (t * ζ h ω) ∂P := by
    have hinner : inner ℝ h h = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
    rw [hinner]
    have hfun : (fun ω ↦ (ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω - t * Real.cos (t * ζ h ω) * ‖h‖ ^ 2)) =
        fun ω ↦ ((ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω) -
          (t * ‖h‖ ^ 2) * ((ξ ω - c) * Real.cos (t * ζ h ω))) := by
      funext ω; ring
    rw [hfun, integral_sub h1 (h2.const_mul (t * ‖h‖ ^ 2)), integral_const_mul]
  rw [hsplit] at hsin
  have hA : ∫ ω, (ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω) ∂P =
      (t * ‖h‖ ^ 2) * ∫ ω, (ξ ω - c) * Real.cos (t * ζ h ω) ∂P := by
    linarith
  have hneg : (fun ω ↦ (ξ ω - c) * (-Real.sin (t * ζ h ω) * ζ h ω)) =
      fun ω ↦ -((ξ ω - c) * (Real.sin (t * ζ h ω) * ζ h ω)) := by
    funext ω; ring
  rw [hneg, integral_neg, hA]
  ring

private lemma centered_sin_deriv_eq_neg_of_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hU0 : U =ᵐ[P] 0) (h : H) :
    ∀ t : ℝ, ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * (Real.cos (t * ζ h ω) * ζ h ω) ∂P =
      -(t * ‖h‖ ^ 2) * ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.sin (t * ζ h ω) ∂P := by
  intro t
  let c : ℝ := ∫ ω, ξ ω ∂P
  have hcos := centered_cos_identity hζ hξ h h t
  have hR : ∫ ω, Real.cos (t * ζ h ω) * inner ℝ (U ω) h ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hU0] with ω hω
    rw [hω]
    simp
  rw [hR] at hcos
  have h1 : Integrable (fun ω ↦ (ξ ω - c) * (Real.cos (t * ζ h ω) * ζ h ω)) P := by
    have hm := (memLp_trig_mul_coordinate hζ h t).2
    have hξc : MemLp (fun ω ↦ ξ ω - c) 2 P := hξ.1.1.sub (memLp_const (p := 2) c)
    exact hξc.integrable_mul hm
  have h2 : Integrable (fun ω ↦ (ξ ω - c) * Real.sin (t * ζ h ω)) P := by
    apply integrable_mul_bounded_of_memLp hξ.1.1
    · have hζh : AEStronglyMeasurable (ζ h) P :=
        (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two.aestronglyMeasurable
      exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (t * x))).comp_aestronglyMeasurable hζh
    · exact ⟨1, fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
  have hsplit : ∫ ω, (ξ ω - c) * (Real.cos (t * ζ h ω) * ζ h ω + t * Real.sin (t * ζ h ω) * inner ℝ h h) ∂P =
      (∫ ω, (ξ ω - c) * (Real.cos (t * ζ h ω) * ζ h ω) ∂P) +
        (t * ‖h‖ ^ 2) * ∫ ω, (ξ ω - c) * Real.sin (t * ζ h ω) ∂P := by
    have hinner : inner ℝ h h = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
    rw [hinner]
    have hfun : (fun ω ↦ (ξ ω - c) * (Real.cos (t * ζ h ω) * ζ h ω + t * Real.sin (t * ζ h ω) * ‖h‖ ^ 2)) =
        fun ω ↦ ((ξ ω - c) * (Real.cos (t * ζ h ω) * ζ h ω) +
          (t * ‖h‖ ^ 2) * ((ξ ω - c) * Real.sin (t * ζ h ω))) := by
      funext ω; ring
    rw [hfun, integral_add h1 (h2.const_mul (t * ‖h‖ ^ 2)), integral_const_mul]
  rw [hsplit] at hcos
  linarith

private lemma eq_zero_of_hasDerivAt_eq_neg_mul {F : ℝ → ℝ} {v : ℝ} (hF0 : F 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt F (-(t * v) * F t) t) : ∀ t : ℝ, F t = 0 := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 * v / 2) * F t
  have hGderiv (t : ℝ) : HasDerivAt G 0 t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 * v / 2))
        (Real.exp (t ^ 2 * v / 2) * (t * v)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * v / 2) (t * v) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          have h := hasDerivAt_pow (𝕜 := ℝ) 2 t
          convert h using 1
          norm_num
        have h3 := (h2.mul_const v).div_const 2
        convert h3 using 1
        ring
      exact (Real.hasDerivAt_exp (t ^ 2 * v / 2)).comp t h1
    have h := hexp.mul (hderiv t)
    convert h using 1
    ring
  have hG_diff : Differentiable ℝ G := fun t ↦ (hGderiv t).differentiableAt
  have hG_deriv : ∀ t, deriv G t = 0 := fun t ↦ (hGderiv t).deriv
  intro t
  have hGconst : G t = G 0 := is_const_of_deriv_eq_zero hG_diff hG_deriv t 0
  have hG0 : G 0 = 0 := by simp [G, hF0]
  have hGt : Real.exp (t ^ 2 * v / 2) * F t = 0 := by
    simpa [G] using hGconst.trans hG0
  rcases mul_eq_zero.1 hGt with h | h
  · exact absurd h (Real.exp_ne_zero _)
  · exact h

private lemma complex_fourier_integral_eq_zero_of_trig_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : H → Ω → ℝ} (hZm : ∀ k, Measurable (Z k))
    (hZ : IsIsonormal Z P)
    {f : Ω → ℝ} {Y : IsonormalL2 Z P}
    (hY_ae : ((Y : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] f)
    (htrig : ∀ k : H, ∫ ω, f ω * Real.cos (Z k ω) ∂P = 0 ∧
      ∫ ω, f ω * Real.sin (Z k ω) ∂P = 0)
    (I : Finset H) (d : I → ℝ) :
    ∫ ω, (((Y : Lp ℝ 2 P) ω : ℝ) : ℂ) * Complex.exp (Complex.I *
      (↑(∑ i : I, d i * Z i.val ω) : ℂ)) ∂P = 0 := by
  classical
  let k : H := ∑ i : I, d i • i.val
  let s : Ω → ℝ := fun ω ↦ ∑ i : I, d i * Z i.val ω
  have hs_ae : s =ᵐ[P] Z k := ae_sum_eq_of_isIsonormal hZ I d
  have hf_mem : MemLp f 2 P :=
    MemLp.ae_eq hY_ae (Lp.memLp (Y : Lp ℝ 2 P))
  have hcos_ae : AEStronglyMeasurable (fun ω ↦ f ω * Real.cos (Z k ω)) P := by
    refine hf_mem.aestronglyMeasurable.mul ?_
    exact Real.continuous_cos.comp_aestronglyMeasurable ((hZm k).aemeasurable).aestronglyMeasurable
  have hsin_ae : AEStronglyMeasurable (fun ω ↦ f ω * Real.sin (Z k ω)) P := by
    refine hf_mem.aestronglyMeasurable.mul ?_
    exact Real.continuous_sin.comp_aestronglyMeasurable ((hZm k).aemeasurable).aestronglyMeasurable
  have hcos_mem : MemLp (fun ω ↦ f ω * Real.cos (Z k ω)) 2 P := by
    refine MemLp.of_le_mul (c := 1) hf_mem hcos_ae ?_
    filter_upwards with ω
    rw [norm_mul]
    calc ‖f ω‖ * ‖Real.cos (Z k ω)‖ ≤ ‖f ω‖ * 1 :=
          mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _) (norm_nonneg _)
      _ = 1 * ‖f ω‖ := by ring
  have hsin_mem : MemLp (fun ω ↦ f ω * Real.sin (Z k ω)) 2 P := by
    refine MemLp.of_le_mul (c := 1) hf_mem hsin_ae ?_
    filter_upwards with ω
    rw [norm_mul]
    calc ‖f ω‖ * ‖Real.sin (Z k ω)‖ ≤ ‖f ω‖ * 1 :=
          mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _) (norm_nonneg _)
      _ = 1 * ‖f ω‖ := by ring
  have hcos_int : Integrable (fun ω ↦ f ω * Real.cos (Z k ω)) P :=
    hcos_mem.integrable (by norm_num)
  have hsin_int : Integrable (fun ω ↦ f ω * Real.sin (Z k ω)) P :=
    hsin_mem.integrable (by norm_num)
  have hi1 : Integrable (fun ω ↦ ((f ω * Real.cos (Z k ω) : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp hcos_int
  have hi2 : Integrable (fun ω ↦ ((f ω * Real.sin (Z k ω) : ℝ) : ℂ) * Complex.I) P :=
    (Complex.ofRealCLM.integrable_comp hsin_int).mul_const Complex.I
  have h1 : ∫ ω, (((Y : Lp ℝ 2 P) ω : ℝ) : ℂ) * Complex.exp (Complex.I * (↑(s ω) : ℂ)) ∂P =
      ∫ ω, (f ω : ℂ) * Complex.exp ((Z k ω : ℂ) * Complex.I) ∂P := by
    apply integral_congr_ae
    filter_upwards [hY_ae, hs_ae] with ω hYω hsω
    rw [hYω, hsω, mul_comm Complex.I]
  have h2 : ∫ ω, (f ω : ℂ) * Complex.exp ((Z k ω : ℂ) * Complex.I) ∂P =
      ∫ ω, ((f ω * Real.cos (Z k ω) : ℝ) : ℂ) +
        ((f ω * Real.sin (Z k ω) : ℝ) : ℂ) * Complex.I ∂P := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [Complex.exp_ofReal_mul_I]
    push_cast
    ring
  have h3 : ∫ ω, ((f ω * Real.cos (Z k ω) : ℝ) : ℂ) +
        ((f ω * Real.sin (Z k ω) : ℝ) : ℂ) * Complex.I ∂P =
      (∫ ω, ((f ω * Real.cos (Z k ω) : ℝ) : ℂ) ∂P) +
        ∫ ω, ((f ω * Real.sin (Z k ω) : ℝ) : ℂ) * Complex.I ∂P :=
    integral_add hi1 hi2
  have h4 : (∫ ω, ((f ω * Real.cos (Z k ω) : ℝ) : ℂ) ∂P) =
      ((∫ ω, f ω * Real.cos (Z k ω) ∂P : ℝ) : ℂ) := integral_complex_ofReal
  have h5 : ∫ ω, ((f ω * Real.sin (Z k ω) : ℝ) : ℂ) * Complex.I ∂P =
      ((∫ ω, f ω * Real.sin (Z k ω) ∂P : ℝ) : ℂ) * Complex.I := by
    rw [integral_mul_const, integral_complex_ofReal]
  rw [h1, h2, h3, h4, h5, (htrig k).1, (htrig k).2]
  simp

private lemma centered_trig_integral_eq_zero_of_deriv_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hU0 : U =ᵐ[P] 0) (h : H) :
    (∀ t : ℝ, ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.cos (t * ζ h ω) ∂P = 0) ∧
      (∀ t : ℝ, ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.sin (t * ζ h ω) ∂P = 0) := by
  let c : ℝ := ∫ ω, ξ ω ∂P
  let F : ℝ → ℝ := fun t ↦ ∫ ω, (ξ ω - c) * Real.cos (t * ζ h ω) ∂P
  let G : ℝ → ℝ := fun t ↦ ∫ ω, (ξ ω - c) * Real.sin (t * ζ h ω) ∂P
  have hF0 : F 0 = 0 := by
    simp only [F, zero_mul, Real.cos_zero, mul_one]
    have h1 : Integrable ξ P := hξ.1.1.integrable (by norm_num)
    have h2 : Integrable (fun _ : Ω ↦ c) P := integrable_const c
    rw [integral_sub h1 h2, integral_const, probReal_univ, one_smul]
    simp [c]
  have hG0 : G 0 = 0 := by
    simp only [G, zero_mul, Real.sin_zero, mul_zero, integral_zero]
  have hFderiv (t : ℝ) : HasDerivAt F (-(t * ‖h‖ ^ 2) * F t) t := by
    have hd := hasDerivAt_integral_centered_comp (ζ := ζ) (P := P) hζ hξ.1.1
      (f := Real.cos) (f' := fun x ↦ -Real.sin x)
      (fun x ↦ Real.hasDerivAt_cos x) Real.continuous_sin.neg
      (fun x ↦ Real.abs_cos_le_one x) (fun x ↦ by rw [abs_neg]; exact Real.abs_sin_le_one x) h t
    have heq := centered_cos_deriv_eq_neg_of_zero hζ hξ hU0 h t
    simpa only [F, c, heq] using hd
  have hGderiv (t : ℝ) : HasDerivAt G (-(t * ‖h‖ ^ 2) * G t) t := by
    have hd := hasDerivAt_integral_centered_comp (ζ := ζ) (P := P) hζ hξ.1.1
      (f := Real.sin) (f' := fun x ↦ Real.cos x)
      (fun x ↦ Real.hasDerivAt_sin x) Real.continuous_cos
      (fun x ↦ Real.abs_sin_le_one x) (fun x ↦ Real.abs_cos_le_one x) h t
    have heq := centered_sin_deriv_eq_neg_of_zero hζ hξ hU0 h t
    simpa only [G, c, heq] using hd
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact eq_zero_of_hasDerivAt_eq_neg_mul (v := ‖h‖ ^ 2) hF0 hFderiv t
  · exact eq_zero_of_hasDerivAt_eq_neg_mul (v := ‖h‖ ^ 2) hG0 hGderiv t

private lemma centered_trig_mul_inner_eq_zero_of_const {ζ Z : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hZae : ∀ h, ζ h =ᵐ[P] Z h)
    (hconst : ξ =ᵐ[P] fun _ ↦ ∫ ω, ξ ω ∂P) (h k : H) (t : ℝ) :
    ∫ ω, Real.cos (t * Z h ω) * inner ℝ (U ω) k ∂P = 0 ∧
      ∫ ω, Real.sin (t * Z h ω) * inner ℝ (U ω) k ∂P = 0 := by
  constructor
  · have hcos := centered_cos_identity hζ hξ h k t
    have hRζ : ∫ ω, Real.cos (t * ζ h ω) * inner ℝ (U ω) k ∂P = 0 := by
      rw [← hcos]
      apply integral_eq_zero_of_ae
      filter_upwards [hconst] with ω hω
      rw [hω]
      simp
    rw [← hRζ]
    apply integral_congr_ae
    filter_upwards [hZae h] with ω hω
    rw [hω]
  · have hsin := centered_sin_identity hζ hξ h k t
    have hRζ : ∫ ω, Real.sin (t * ζ h ω) * inner ℝ (U ω) k ∂P = 0 := by
      rw [← hsin]
      apply integral_eq_zero_of_ae
      filter_upwards [hconst] with ω hω
      rw [hω]
      simp
    rw [← hRζ]
    apply integral_congr_ae
    filter_upwards [hZae h] with ω hω
    rw [hω]

private lemma hasMalliavinDerivative_measurable_modification {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) :
    ∃ Z : H → Ω → ℝ, (∀ h, Measurable (Z h)) ∧ IsIsonormal Z P ∧
      (∀ h, ζ h =ᵐ[P] Z h) ∧
      AEStronglyMeasurable[processMeasurableSpace Z] ξ P ∧
      ∃ W : ℕ → Ω → H, (∀ n, StronglyMeasurable[processMeasurableSpace Z] (W n)) ∧
        Tendsto (fun n ↦ eLpNorm (W n - U) 2 P) atTop (𝓝 0) := by
  classical
  let Z : H → Ω → ℝ := fun h ↦ (hζ.isGaussianProcess.aemeasurable h).mk (ζ h)
  have hZm : ∀ h, Measurable (Z h) := fun h ↦ (hζ.isGaussianProcess.aemeasurable h).measurable_mk
  have hZae : ∀ h, ζ h =ᵐ[P] Z h := fun h ↦ (hζ.isGaussianProcess.aemeasurable h).ae_eq_mk
  have hζZ : IsIsonormal Z P := isIsonormal_congr_ae hζ hZae
  obtain ⟨hξmem, hUmem, ξs, Us, hS, hξlim, hUlim⟩ := hξ
  choose T W hTW hT_ae hW_ae using fun n ↦
    exists_smoothCylinderDerivative_modification (P := P) (hS n) hZae
  have hTlim : Tendsto (fun n ↦ eLpNorm (T n - ξ) 2 P) atTop (𝓝 0) := by
    refine hξlim.congr' (Eventually.of_forall fun n ↦ ?_)
    exact eLpNorm_congr_ae (((hT_ae n).symm).sub (ae_eq_refl ξ))
  have hWlim : Tendsto (fun n ↦ eLpNorm (W n - U) 2 P) atTop (𝓝 0) := by
    refine hUlim.congr' (Eventually.of_forall fun n ↦ ?_)
    exact eLpNorm_congr_ae (((hW_ae n).symm).sub (ae_eq_refl U))
  have hTmem : ∀ n, StronglyMeasurable[processMeasurableSpace Z] (T n) :=
    fun n ↦ smoothCylinderDerivative_stronglyMeasurable_process (hTW n)
  have hWmem : ∀ n, StronglyMeasurable[processMeasurableSpace Z] (W n) :=
    fun n ↦ smoothCylinderDerivative_grad_stronglyMeasurable_process (hTW n)
  have hTendsto : TendstoInMeasure P T atTop ξ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hTlim
  obtain ⟨nsT, -, hnsT⟩ := hTendsto.exists_seq_tendsto_ae
  have hξZmeas : AEStronglyMeasurable[processMeasurableSpace Z] ξ P :=
    aestronglyMeasurable_of_tendsto_ae_process (Z := Z) (fun i ↦ hTmem (nsT i)) hnsT
  refine ⟨Z, hZm, hζZ, hZae, hξZmeas, W, hWmem, hWlim⟩

private lemma ae_eq_const_of_hasMalliavinDerivative_ae_eq_zero
    {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hU0 : U =ᵐ[P] 0) :
    ξ =ᵐ[P] fun _ ↦ ∫ ω, ξ ω ∂P := by
  classical
  obtain ⟨Z, hZm, hζZ, hZae, hξZmeas, W, hWsm, hWlim⟩ :=
    hasMalliavinDerivative_measurable_modification hζ hξ
  let c : ℝ := ∫ ω, ξ ω ∂P
  let f : Ω → ℝ := fun ω ↦ ξ ω - c
  have hf_mem : MemLp f 2 P := hξ.1.1.sub (memLp_const (p := 2) c)
  have hf_meas : AEStronglyMeasurable[processMeasurableSpace Z] f P :=
    hξZmeas.sub aestronglyMeasurable_const
  let Y : IsonormalL2 Z P :=
    ⟨hf_mem.toLp f, by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      exact hf_meas.congr (MemLp.coeFn_toLp hf_mem).symm⟩
  have hY_ae : ((Y : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] f := MemLp.coeFn_toLp hf_mem
  have htrig : ∀ k : H, ∫ ω, f ω * Real.cos (Z k ω) ∂P = 0 ∧
      ∫ ω, f ω * Real.sin (Z k ω) ∂P = 0 := by
    intro k
    obtain ⟨hc, hs⟩ := centered_trig_integral_eq_zero_of_deriv_zero hζ hξ hU0 k
    constructor
    · have h1 : ∫ ω, f ω * Real.cos (Z k ω) ∂P =
          ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.cos (1 * ζ k ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hZae k] with ω hω
        simp only [f, c, one_mul]
        rw [hω]
      rw [h1, hc 1]
    · have h1 : ∫ ω, f ω * Real.sin (Z k ω) ∂P =
          ∫ ω, (ξ ω - ∫ ω', ξ ω' ∂P) * Real.sin (1 * ζ k ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hZae k] with ω hω
        simp only [f, c, one_mul]
        rw [hω]
      rw [h1, hs 1]
  have hFourier := fun (I : Finset H) (d : I → ℝ) ↦
    complex_fourier_integral_eq_zero_of_trig_zero hZm hζZ hY_ae htrig I d
  have hYzero : (Y : Lp ℝ 2 P) = 0 :=
    Kallenberg.Internal.WienerChaos.FourierTotal.zero hZm Y hFourier
  have hf0 : f =ᵐ[P] 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero] at hYzero
    exact (MemLp.coeFn_toLp hf_mem).symm.trans hYzero
  filter_upwards [hf0] with ω hω
  have : ξ ω - c = 0 := hω
  exact sub_eq_zero.1 this

private lemma inner_coordinate_aestronglyMeasurable_of_limit {Z : H → Ω → ℝ} {P : Measure Ω}
    (hZm : ∀ k, Measurable (Z k)) {U : Ω → H} (hU_mem : MemLp U 2 P)
    {W : ℕ → Ω → H}
    (hWsm : ∀ n, StronglyMeasurable[processMeasurableSpace Z] (W n))
    (hWlim : Tendsto (fun n ↦ eLpNorm (W n - U) 2 P) atTop (𝓝 0))
    (k : H) :
    AEStronglyMeasurable[processMeasurableSpace Z] (fun ω ↦ inner ℝ (U ω) k) P := by
  have hZle : processMeasurableSpace Z ≤ m := processMeasurableSpace_le hZm
  have hinner_cont : Continuous (fun x : H ↦ inner ℝ x k) := continuous_id.inner continuous_const
  have hWsm' : ∀ n, StronglyMeasurable[processMeasurableSpace Z] (fun ω ↦ inner ℝ (W n ω) k) :=
    fun n ↦ hinner_cont.comp_stronglyMeasurable (hWsm n)
  have hdiff_bound (n : ℕ) :
      eLpNorm (fun ω ↦ inner ℝ (W n ω) k - inner ℝ (U ω) k) 2 P ≤
        ENNReal.ofReal ‖k‖ * eLpNorm (W n - U) 2 P := by
    have hW_ae : AEStronglyMeasurable (fun ω ↦ inner ℝ (W n ω) k) P :=
      hinner_cont.comp_aestronglyMeasurable (((hWsm n).mono hZle).aestronglyMeasurable)
    have hU_ae : AEStronglyMeasurable (fun ω ↦ inner ℝ (U ω) k) P :=
      hinner_cont.comp_aestronglyMeasurable hU_mem.aestronglyMeasurable
    have hf_ae : AEStronglyMeasurable (fun ω ↦ inner ℝ (W n ω) k - inner ℝ (U ω) k) P :=
      hW_ae.sub hU_ae
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf_ae ?_ 2
    filter_upwards with ω
    have h1 : inner ℝ (W n ω) k - inner ℝ (U ω) k = inner ℝ (W n ω - U ω) k := by
      rw [inner_sub_left]
    rw [h1]
    calc ‖inner ℝ (W n ω - U ω) k‖ ≤ ‖W n ω - U ω‖ * ‖k‖ := norm_inner_le_norm _ _
      _ = ‖k‖ * ‖W n ω - U ω‖ := mul_comm _ _
      _ = ‖k‖ * ‖(W n - U) ω‖ := rfl
  have hRlim : Tendsto (fun n ↦ ENNReal.ofReal ‖k‖ * eLpNorm (W n - U) 2 P) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖k‖) hWlim (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  have hlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ inner ℝ (W n ω) k - inner ℝ (U ω) k) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRlim ?_ ?_
    · exact Eventually.of_forall fun n ↦ zero_le
    · exact Eventually.of_forall fun n ↦ hdiff_bound n
  have hTM : TendstoInMeasure P (fun n ω ↦ inner ℝ (W n ω) k) atTop
      (fun ω ↦ inner ℝ (U ω) k) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (f := fun n ω ↦ inner ℝ (W n ω) k) (g := fun ω ↦ inner ℝ (U ω) k) hlim
  obtain ⟨ns, -, hns⟩ := hTM.exists_seq_tendsto_ae
  exact aestronglyMeasurable_of_tendsto_ae_process (Z := Z) (fun i ↦ hWsm' (ns i)) hns

private lemma ae_eq_zero_of_eq_const {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U)
    (hconst : ξ =ᵐ[P] fun _ ↦ ∫ ω, ξ ω ∂P) :
    U =ᵐ[P] 0 := by
  classical
  obtain ⟨Z, hZm, hζZ, hZae, hξZmeas, W, hWsm, hWlim⟩ :=
    hasMalliavinDerivative_measurable_modification hζ hξ
  have hinner_eq_zero : ∀ k : H, (fun ω ↦ inner ℝ (U ω) k) =ᵐ[P] 0 := by
    intro k
    let f : Ω → ℝ := fun ω ↦ inner ℝ (U ω) k
    have hinner_cont : Continuous (fun x : H ↦ inner ℝ x k) := continuous_id.inner continuous_const
    have hf_mem : MemLp f 2 P := by
      refine MemLp.of_le_mul (c := ‖k‖) hξ.2.1.1 ?_ ?_
      · exact hinner_cont.comp_aestronglyMeasurable hξ.2.1.1.aestronglyMeasurable
      · filter_upwards with ω
        calc ‖f ω‖ = ‖inner ℝ (U ω) k‖ := rfl
          _ ≤ ‖U ω‖ * ‖k‖ := norm_inner_le_norm _ _
          _ = ‖k‖ * ‖U ω‖ := mul_comm _ _
    have hf_meas : AEStronglyMeasurable[processMeasurableSpace Z] f P :=
      inner_coordinate_aestronglyMeasurable_of_limit hZm hξ.2.1.1 hWsm hWlim k
    let Y : IsonormalL2 Z P :=
      ⟨hf_mem.toLp f, by
        rw [mem_lpMeas_iff_aestronglyMeasurable]
        exact hf_meas.congr (MemLp.coeFn_toLp hf_mem).symm⟩
    have hY_ae : ((Y : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] f := MemLp.coeFn_toLp hf_mem
    have htrig : ∀ k' : H, ∫ ω, f ω * Real.cos (Z k' ω) ∂P = 0 ∧
        ∫ ω, f ω * Real.sin (Z k' ω) ∂P = 0 := by
      intro k'
      obtain ⟨hc, hs⟩ := centered_trig_mul_inner_eq_zero_of_const hζ hξ hZae hconst k' k 1
      constructor
      · have h : (fun ω ↦ f ω * Real.cos (Z k' ω)) =
            fun ω ↦ Real.cos (1 * Z k' ω) * inner ℝ (U ω) k := by
          funext ω
          simp only [f, one_mul]
          ring
        rw [h]
        exact hc
      · have h : (fun ω ↦ f ω * Real.sin (Z k' ω)) =
            fun ω ↦ Real.sin (1 * Z k' ω) * inner ℝ (U ω) k := by
          funext ω
          simp only [f, one_mul]
          ring
        rw [h]
        exact hs
    have hFourier := fun (I : Finset H) (d : I → ℝ) ↦
      complex_fourier_integral_eq_zero_of_trig_zero hZm hζZ hY_ae htrig I d
    have hYzero : (Y : Lp ℝ 2 P) = 0 :=
      Kallenberg.Internal.WienerChaos.FourierTotal.zero hZm Y hFourier
    rw [Lp.eq_zero_iff_ae_eq_zero] at hYzero
    exact (MemLp.coeFn_toLp hf_mem).symm.trans hYzero
  let hU_meas : AEStronglyMeasurable[processMeasurableSpace ζ] U P := hξ.2.1.2
  let t : Set H := Set.range (hU_meas.mk U)
  have ht_sep : IsSeparable t := hU_meas.stronglyMeasurable_mk.isSeparable_range
  have ht_ae : ∀ᵐ ω ∂P, U ω ∈ t := by
    filter_upwards [hU_meas.ae_eq_mk] with ω hω
    rw [hω]
    exact Set.mem_range_self _
  obtain ⟨D, hDcount, htD⟩ := ht_sep
  have : Countable D := hDcount.to_subtype
  have hD_ae : ∀ᵐ ω ∂P, ∀ d : D, inner ℝ (U ω) (d : H) = 0 :=
    ae_all_iff.2 fun d ↦ hinner_eq_zero d
  filter_upwards [ht_ae, hD_ae] with ω htω hDω
  have hcont : Continuous (fun x : H ↦ inner ℝ (U ω) x) := continuous_const.inner continuous_id
  have hmem : U ω ∈ closure (D : Set H) := htD htω
  have hsub : (fun x : H ↦ inner ℝ (U ω) x) '' (D : Set H) ⊆ {0} := by
    rintro y ⟨d, hd, rfl⟩
    exact hDω ⟨d, hd⟩
  have hcl : inner ℝ (U ω) (U ω) ∈
      closure ((fun x : H ↦ inner ℝ (U ω) x) '' (D : Set H)) :=
    mem_closure_image hcont.continuousAt hmem
  have hzero : inner ℝ (U ω) (U ω) = 0 := by
    have h0 := closure_mono hsub hcl
    simpa using h0
  exact inner_self_eq_zero.1 hzero

/-- [kallenberg2021], Corollary 21.9: on the `L²` derivative graph, zero derivative is equivalent to
almost sure constancy, with the constant equal to the expectation. -/
theorem hasMalliavinDerivative_ae_eq_zero_iff_ae_eq_const {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) :
    U =ᵐ[P] 0 ↔ ξ =ᵐ[P] (fun _ ↦ ∫ ω, ξ ω ∂P) := by
  constructor
  · exact ae_eq_const_of_hasMalliavinDerivative_ae_eq_zero hζ hξ
  · exact ae_eq_zero_of_eq_const hζ hξ

end
end Kallenberg.Internal.MalliavinCalculus
