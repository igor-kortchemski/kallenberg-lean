/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.ProcessExpansions
public import Kallenberg.MalliavinCalculus.DivergenceDomain
public import Kallenberg.Internal.MalliavinCalculus.ChaosTests
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
import Kallenberg.Internal.MalliavinCalculus.CreationPairing
import all Kallenberg.Internal.MalliavinCalculus.CreationPairing -- private `integral_tensorRight_pure`
import all Kallenberg.Internal.MalliavinCalculus.SectionIntegrals -- private `memLp_separatedProduct`
import Kallenberg.Internal.MalliavinCalculus.WickGradient
import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.GraphSampling
import all Kallenberg.Internal.MalliavinCalculus.GraphSampling -- private `reorderEquiv`, `reorderEquiv_measurePreserving`, `reorderEquiv_symm_apply`
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Differentiate divergence by testing

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ChaosDuality`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- The derivative of the constant function one is zero. -/
private theorem hasMalliavinDerivative_one {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω} (hζ : IsIsonormal ζ P) :
    HasMalliavinDerivative ζ P 2 (fun _ : Ω ↦ (1 : ℝ)) (0 : Ω → H) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  refine hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) ?_
  refine ⟨0, Fin.elim0, fun _ ↦ (1 : ℝ), contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl, ?_⟩
  funext ω
  simp

/-- The Wick product of a finite tuple is in the Gaussian `L²` space. -/
private theorem memGaussianLp_wickProduct {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω} (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin n → H) :
    MemGaussianLp ζ (wickProduct ζ a) 2 P := by
  refine ⟨Kallenberg.Internal.WienerChaos.WickMean.moments hζ a (p := 2) (by norm_num), ?_⟩
  have hmeas : AEStronglyMeasurable[processMeasurableSpace ζ]
      (hζ.multipleWienerItoIntegral n (pureTensor a)) P :=
    mem_lpMeas_iff_aestronglyMeasurable.1 (hζ.multipleWienerItoIntegral_mem_lpMeas n (pureTensor a))
  exact hmeas.congr (hζ.multipleWienerItoIntegral_pureTensor_wickProduct n a)

/-- The sum of two process versions is a process version of their sum. -/
private theorem isLpProcessVersion_add_aux {X₁ X₂ : T → Ω → ℝ} {Y₁ Y₂ : Ω → Lp ℝ 2 μ}
    [IsProbabilityMeasure P] (h₁ : IsLpProcessVersion ζ P X₁ Y₁) (h₂ : IsLpProcessVersion ζ P X₂ Y₂) :
    IsLpProcessVersion ζ P (fun t ω ↦ X₁ t ω + X₂ t ω) (fun ω ↦ Y₁ ω + Y₂ ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : (Function.uncurry fun t ω ↦ X₁ t ω + X₂ t ω) =
        (Function.uncurry X₁ + Function.uncurry X₂) := by
      funext p
      rfl
    rw [hfun]
    exact h₁.1.add h₂.1
  · have hfun : (Function.uncurry fun t ω ↦ X₁ t ω + X₂ t ω) =
        (Function.uncurry X₁ + Function.uncurry X₂) := by
      funext p
      rfl
    rw [hfun]
    exact h₁.2.1.add h₂.2.1
  · refine ⟨h₁.2.2.1.1.add h₂.2.2.1.1, h₁.2.2.1.2.add h₂.2.2.1.2⟩
  · intro h
    filter_upwards [h₁.2.2.2 h, h₂.2.2.2 h, ProcessRealization.section h₁,
      ProcessRealization.section h₂] with ω h1 h2 hs1ω hs2ω
    have hint₁ : Integrable (fun t ↦ h t * X₁ t ω) μ := by
      have hbase : Integrable (fun t ↦ h t * (Y₁ ω : T → ℝ) t) μ :=
        MemLp.integrable_mul (Lp.memLp h) (Lp.memLp (Y₁ ω))
      refine hbase.congr ?_
      filter_upwards [hs1ω] with t ht
      rw [ht]
    have hint₂ : Integrable (fun t ↦ h t * X₂ t ω) μ := by
      have hbase : Integrable (fun t ↦ h t * (Y₂ ω : T → ℝ) t) μ :=
        MemLp.integrable_mul (Lp.memLp h) (Lp.memLp (Y₂ ω))
      refine hbase.congr ?_
      filter_upwards [hs2ω] with t ht
      rw [ht]
    have hsplit : (fun t ↦ h t * (X₁ t ω + X₂ t ω)) =
        fun t ↦ h t * X₁ t ω + h t * X₂ t ω := by funext t; ring
    rw [hsplit, integral_add hint₁ hint₂, h1, h2]
    exact (inner_add_left (Y₁ ω) (Y₂ ω) h).symm

/-- The product of a square integrable time function, a square integrable random variable and a
process version is integrable on the product measure. -/
private lemma integrable_mul_wick_mul_process [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (hX : IsLpProcessVersion ζ P X Y)
    (f : Lp ℝ 2 μ) {q : Ω → ℝ} (hq : MemLp q 2 P) :
    Integrable (fun p : T × Ω ↦ f p.1 * q p.2 * X p.1 p.2) (μ.prod P) := by
  have hmeas : AEStronglyMeasurable (fun p : T × Ω ↦ f p.1 * q p.2 * X p.1 p.2) (μ.prod P) :=
    (((Lp.aestronglyMeasurable f).comp_fst).mul hq.aestronglyMeasurable.comp_snd).mul
      hX.1.aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ProcessRealization.section hX] with ω hsec
    have hbase : Integrable (fun s ↦ f s * (Y ω : T → ℝ) s) μ :=
      MemLp.integrable_mul (Lp.memLp f) (Lp.memLp (Y ω))
    have hbase' : Integrable (fun s ↦ q ω * (f s * (Y ω : T → ℝ) s)) μ := hbase.const_mul (q ω)
    refine hbase'.congr ?_
    filter_upwards [hsec] with s hs
    rw [hs]
    ring
  · have hbound_ae : ∀ᵐ ω ∂P, ∫ s, ‖f s * q ω * X s ω‖ ∂μ ≤
        ‖q ω‖ * (‖f‖ * ‖Y ω‖) := by
      filter_upwards [ProcessRealization.section hX] with ω hsec
      have hXmem : MemLp (fun s ↦ X s ω) 2 μ := (Lp.memLp (Y ω)).ae_eq hsec.symm
      have hf_norm : (eLpNorm (f : T → ℝ) 2 μ).toReal = ‖f‖ := by
        rw [Lp.norm_def]
      have hX_norm : (eLpNorm (fun s ↦ X s ω) 2 μ).toReal = ‖Y ω‖ := by
        rw [Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae hsec
      have hle : ∫ s, ‖f s‖ * ‖X s ω‖ ∂μ ≤ ‖f‖ * ‖Y ω‖ := by
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2)
          (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
          (by simpa using Lp.memLp f) (by simpa using hXmem)
        have hf_sqrt : (∫ s, ‖f s‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ := by
          rw [← hf_norm, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
            (Lp.memLp f), ENNReal.toReal_ofReal (by positivity)]
          norm_num
        have hX_sqrt : (∫ s, ‖X s ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖Y ω‖ := by
          rw [← hX_norm, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hXmem,
            ENNReal.toReal_ofReal (by positivity)]
          norm_num
        rwa [hf_sqrt, hX_sqrt] at h
      rw [show (fun s ↦ ‖f s * q ω * X s ω‖) = fun s ↦ ‖q ω‖ * (‖f s‖ * ‖X s ω‖) by
        funext s
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        ring]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg (q ω))
    have hYnorm : MemLp (fun ω ↦ ‖Y ω‖) 2 P := hX.2.2.1.1.norm
    have hbd_int : Integrable (fun ω ↦ ‖q ω‖ * (‖f‖ * ‖Y ω‖)) P := by
      have hprod : Integrable (fun ω ↦ ‖q ω‖ * ‖Y ω‖) P :=
        MemLp.integrable_mul hq.norm hYnorm
      have hconst : (fun ω ↦ ‖q ω‖ * (‖f‖ * ‖Y ω‖)) = fun ω ↦ ‖f‖ * (‖q ω‖ * ‖Y ω‖) := by
        funext ω; ring
      rw [hconst]
      exact hprod.const_mul ‖f‖
    have hasm : AEStronglyMeasurable (fun ω ↦ ∫ s, ‖f s * q ω * X s ω‖ ∂μ) P := by
      have hnormfun : AEStronglyMeasurable (fun p : T × Ω ↦ ‖f p.1 * q p.2 * X p.1 p.2‖) (μ.prod P) :=
        hmeas.norm
      exact hnormfun.prod_swap.integral_prod_right'
    refine Integrable.mono' hbd_int hasm ?_
    filter_upwards [hbound_ae] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg (fun s ↦ norm_nonneg _))]
    exact hω

/-- A separated product of three square integrable functions is square integrable on the triple
product. -/
private lemma memLp_separated_three [IsProbabilityMeasure P] {f g : T → ℝ} {k : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 P) :
    MemLp (fun p : (T × T) × Ω ↦ f p.1.1 * g p.1.2 * k p.2) 2 ((μ.prod μ).prod P) := by
  have hmeas : AEStronglyMeasurable (fun p : (T × T) × Ω ↦ f p.1.1 * g p.1.2 * k p.2)
      ((μ.prod μ).prod P) := by
    have hf1 : AEStronglyMeasurable (fun p : (T × T) × Ω ↦ f p.1.1) ((μ.prod μ).prod P) :=
      (hf.aestronglyMeasurable.comp_fst (ν := μ)).comp_fst (ν := P)
    have hg1 : AEStronglyMeasurable (fun p : (T × T) × Ω ↦ g p.1.2) ((μ.prod μ).prod P) :=
      (hg.aestronglyMeasurable.comp_snd (μ := μ)).comp_fst (ν := P)
    have hk1 : AEStronglyMeasurable (fun p : (T × T) × Ω ↦ k p.2) ((μ.prod μ).prod P) :=
      hk.aestronglyMeasurable.comp_snd (μ := μ.prod μ)
    exact (hf1.mul hg1).mul hk1
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hmeas]
  have hf_int : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm f 2 μ ^ (2 : ℝ) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := (2 : ℝ≥0))
      (by norm_num) hf.aestronglyMeasurable).symm
  have hg_int : ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm g 2 μ ^ (2 : ℝ) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := (2 : ℝ≥0))
      (by norm_num) hg.aestronglyMeasurable).symm
  have hk_int : ∫⁻ ω, ‖k ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm k 2 P ^ (2 : ℝ) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := k) (p := (2 : ℝ≥0))
      (by norm_num) hk.aestronglyMeasurable).symm
  have hfg_meas : AEMeasurable (fun q : T × T ↦ ‖f q.1 * g q.2‖ₑ ^ (2 : ℝ)) (μ.prod μ) := by
    have hcomm : AEStronglyMeasurable (fun q : T × T ↦ f q.1 * g q.2) (μ.prod μ) :=
      (hf.aestronglyMeasurable.comp_fst (ν := μ)).mul (hg.aestronglyMeasurable.comp_snd (μ := μ))
    exact hcomm.enorm.pow_const 2
  have hk_meas : AEMeasurable (fun ω : Ω ↦ ‖k ω‖ₑ ^ (2 : ℝ)) P :=
    hk.aestronglyMeasurable.enorm.pow_const 2
  have hprod1 : ∫⁻ p : (T × T) × Ω, ‖f p.1.1 * g p.1.2 * k p.2‖ₑ ^ (2 : ℝ)
        ∂((μ.prod μ).prod P)
      = (∫⁻ q : T × T, ‖f q.1 * g q.2‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) *
        (∫⁻ ω, ‖k ω‖ₑ ^ (2 : ℝ) ∂P) := by
    have heq : (fun p : (T × T) × Ω ↦ ‖f p.1.1 * g p.1.2 * k p.2‖ₑ ^ (2 : ℝ))
        = fun p ↦ ‖f p.1.1 * g p.1.2‖ₑ ^ (2 : ℝ) * ‖k p.2‖ₑ ^ (2 : ℝ) := by
      funext p
      rw [enorm_mul, ENNReal.mul_rpow_of_ne_top (enorm_ne_top) (enorm_ne_top)]
    rw [heq]
    exact lintegral_prod_mul hfg_meas hk_meas
  have hfg_meas1 : AEMeasurable (fun t : T ↦ ‖f t‖ₑ ^ (2 : ℝ)) μ :=
    hf.aestronglyMeasurable.enorm.pow_const 2
  have hfg_meas2 : AEMeasurable (fun s : T ↦ ‖g s‖ₑ ^ (2 : ℝ)) μ :=
    hg.aestronglyMeasurable.enorm.pow_const 2
  have hprod2 : ∫⁻ q : T × T, ‖f q.1 * g q.2‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)
      = (∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ) * (∫⁻ s, ‖g s‖ₑ ^ (2 : ℝ) ∂μ) := by
    have heq : (fun q : T × T ↦ ‖f q.1 * g q.2‖ₑ ^ (2 : ℝ))
        = fun q ↦ ‖f q.1‖ₑ ^ (2 : ℝ) * ‖g q.2‖ₑ ^ (2 : ℝ) := by
      funext q
      rw [enorm_mul, ENNReal.mul_rpow_of_ne_top (enorm_ne_top) (enorm_ne_top)]
    rw [heq]
    exact lintegral_prod_mul hfg_meas1 hfg_meas2
  have hto : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [hto, hprod1, hprod2, hf_int, hg_int, hk_int]
  have he1 : eLpNorm f 2 μ ^ (2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  have he2 : eLpNorm g 2 μ ^ (2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg.eLpNorm_ne_top
  have he3 : eLpNorm k 2 P ^ (2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk.eLpNorm_ne_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top he1 he2) he3

/-- The product of a separated square integrable weight and a square integrable two-time process is
integrable on the triple product. -/
private lemma integrable_separated_wick_W [IsProbabilityMeasure P]
    {a h : Lp ℝ 2 μ} {k : Ω → ℝ} (hk : MemLp k 2 P) {W : T → T → Ω → ℝ}
    (hWmem : MemLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P)) :
    Integrable (fun p : (T × T) × Ω ↦ h p.1.1 * a p.1.2 * k p.2 * W p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod P) := by
  have hsep : MemLp (fun p : (T × T) × Ω ↦ h p.1.1 * a p.1.2 * k p.2)
      2 ((μ.prod μ).prod P) := memLp_separated_three (Lp.memLp h) (Lp.memLp a) hk
  have hint := MemLp.integrable_mul hsep hWmem
  refine hint.congr (ae_of_all _ fun p ↦ ?_)
  simp only [Pi.mul_apply]

/-- Reordering the three iterated integrals of an integrable function. -/
private lemma integral_triple_reorder [IsProbabilityMeasure P]
    {F : (T × T) × Ω → ℝ}
    (hF : Integrable F ((μ.prod μ).prod P)) :
    ∫ s, (∫ ω, (∫ t, F ((t, s), ω) ∂μ) ∂P) ∂μ =
      ∫ ω, (∫ t, (∫ s, F ((t, s), ω) ∂μ) ∂μ) ∂P := by
  classical
  let R : (T × T) × Ω ≃ᵐ T × (T × Ω) := GraphSampling.reorderEquiv
  have hmp : MeasurePreserving R ((μ.prod μ).prod P) (μ.prod (μ.prod P)) :=
    GraphSampling.reorderEquiv_measurePreserving
  have hR_symm_apply : ∀ q : T × (T × Ω), R.symm q = ((q.2.1, q.1), q.2.2) :=
    GraphSampling.reorderEquiv_symm_apply
  let G : T × (T × Ω) → ℝ := F ∘ R.symm
  have hG : Integrable G (μ.prod (μ.prod P)) := by
    have h := (hmp.symm.integrable_comp hF.aestronglyMeasurable)
    exact h.2 hF
  have hL : ∫ s, (∫ ω, (∫ t, F ((t, s), ω) ∂μ) ∂P) ∂μ = ∫ z, G z ∂(μ.prod (μ.prod P)) := by
    rw [integral_prod G hG]
    refine integral_congr_ae ?_
    filter_upwards [hG.prod_right_ae] with s hs
    rw [integral_prod_symm (fun q : T × Ω ↦ G (s, q)) hs]
    refine integral_congr_ae ?_
    filter_upwards with ω
    refine integral_congr_ae ?_
    filter_upwards with t
    simp only [G, Function.comp_apply, hR_symm_apply]
  have hH : Integrable (fun q : T × Ω ↦ ∫ s, G (s, q) ∂μ) (μ.prod P) := hG.integral_prod_right
  have hR : ∫ ω, (∫ t, (∫ s, F ((t, s), ω) ∂μ) ∂μ) ∂P =
      ∫ z, G z ∂(μ.prod (μ.prod P)) := by
    rw [integral_prod_symm G hG]
    rw [integral_prod_symm (fun q : T × Ω ↦ ∫ s, G (s, q) ∂μ) hH]
    refine integral_congr_ae ?_
    filter_upwards with ω
    refine integral_congr_ae ?_
    filter_upwards with t
    refine integral_congr_ae ?_
    filter_upwards with s
    simp only [G, Function.comp_apply, hR_symm_apply]
  rw [hL, ← hR]

/-- Rewriting an integral involving a Wick product and a process version using the divergence of its
product. -/
private lemma integral_inner_smul_eq [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (hX : IsLpProcessVersion ζ P X Y)
    (a : Lp ℝ 2 μ) {Qj ηj : Ω → ℝ} (hQj : MemLp Qj 2 P)
    {W : T → T → Ω → ℝ} {h : Lp ℝ 2 μ}
    (hXsQj : ∀ᵐ s ∂μ, ∫ ω, Qj ω * X s ω ∂P =
      ∫ ω, ηj ω * (∫ t, h t * W t s ω ∂μ) ∂P) :
    ∫ ω, inner ℝ (Qj ω • a) (Y ω) ∂P =
      ∫ s, a s * (∫ ω, ηj ω * (∫ t, h t * W t s ω ∂μ) ∂P) ∂μ := by
  have h1 : ∫ ω, inner ℝ (Qj ω • a) (Y ω) ∂P = ∫ ω, Qj ω * inner ℝ a (Y ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change inner ℝ (Qj ω • a) (Y ω) = Qj ω * inner ℝ a (Y ω)
    rw [real_inner_smul_left]
  have h2 : ∫ ω, Qj ω * inner ℝ a (Y ω) ∂P =
      ∫ ω, Qj ω * (∫ s, a s * X s ω ∂μ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX.2.2.2 a] with ω hω
    rw [hω, real_inner_comm a (Y ω)]
  let F : T × Ω → ℝ := fun p ↦ a p.1 * Qj p.2 * X p.1 p.2
  have hF : Integrable F (μ.prod P) := integrable_mul_wick_mul_process hX a hQj
  have h3 : ∫ ω, Qj ω * (∫ s, a s * X s ω ∂μ) ∂P =
      ∫ s, a s * (∫ ω, Qj ω * X s ω ∂P) ∂μ := by
    have heq : (fun ω ↦ Qj ω * (∫ s, a s * X s ω ∂μ)) =
        fun ω ↦ ∫ s, F (s, ω) ∂μ := by
      funext ω
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [F]
      ring
    rw [heq]
    rw [← integral_prod_symm F hF, integral_prod F hF]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change (∫ ω, F (s, ω) ∂P) = a s * (∫ ω, Qj ω * X s ω ∂P)
    have heq2 : (fun ω ↦ F (s, ω)) = fun ω ↦ a s * (Qj ω * X s ω) := by
      funext ω; simp only [F]; ring
    rw [heq2, integral_const_mul]
  have h4 : ∫ s, a s * (∫ ω, Qj ω * X s ω ∂P) ∂μ =
      ∫ s, a s * (∫ ω, ηj ω * (∫ t, h t * W t s ω ∂μ) ∂P) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hXsQj] with s hs
    rw [hs]
  rw [h1, h2, h3, h4]

omit [SigmaFinite μ] in
/-- Computing a pairing with a process version from its divergence. -/
private lemma integral_wick_mul_eq
    {X : T → Ω → ℝ} {V : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ}
    {h : Lp ℝ 2 μ} {ηj Qj : Ω → ℝ} {s : T}
    (hV : HasMalliavinDerivative ζ P 2 (X s) V)
    (hVproc : IsLpProcessVersion ζ P (fun t ↦ W t s) V)
    (hdiv : HasDivergence ζ P (fun ω ↦ ηj ω • h) Qj) :
    ∫ ω, Qj ω * X s ω ∂P = ∫ ω, ηj ω * (∫ t, h t * W t s ω ∂μ) ∂P := by
  have hd := hdiv.2.2 (X s) V hV
  have hL : ∫ ω, inner ℝ (V ω) (ηj ω • h) ∂P =
      ∫ ω, ηj ω * inner ℝ (V ω) h ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change inner ℝ (V ω) (ηj ω • h) = ηj ω * inner ℝ (V ω) h
    rw [real_inner_smul_right]
  have hM : ∫ ω, ηj ω * inner ℝ (V ω) h ∂P =
      ∫ ω, ηj ω * (∫ t, h t * W t s ω ∂μ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hVproc.2.2.2 h] with ω hω
    rw [hω]
  have hR : ∫ ω, X s ω * Qj ω ∂P = ∫ ω, Qj ω * X s ω ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change X s ω * Qj ω = Qj ω * X s ω
    ring
  rw [← hR, ← hd, hL, hM]

/-- Decomposing the gradient of the Wick product obtained by prepending a fixed vector. -/
private lemma sum_cons_gradient {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {m : ℕ} (a : Fin (m + 1) → H) (h : H) (ω : Ω) :
    (∑ i : Fin (m + 1 + 1), wickProduct ζ (Fin.cons (α := fun _ ↦ H) h a ∘ i.succAbove) ω •
        (Fin.cons (α := fun _ ↦ H) h a i)) =
      wickProduct ζ a ω • h +
        ∑ j : Fin (m + 1), wickProduct ζ (Fin.cons (α := fun _ ↦ H) h (a ∘ j.succAbove)) ω • a j := by
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons (α := fun _ ↦ H) h a ∘ (0 : Fin (m + 1 + 1)).succAbove) = a := by
    funext k
    simp
  have h0' : (Fin.cons (α := fun _ ↦ H) h a (0 : Fin (m + 1 + 1))) = h := by simp
  rw [h0, h0']
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc : (Fin.cons (α := fun _ ↦ H) h a ∘ j.succ.succAbove) =
      Fin.cons (α := fun _ ↦ H) h (a ∘ j.succAbove) := by
    rw [Fin.cons_comp_succ_succAbove]
    rfl
  have hval : (Fin.cons (α := fun _ ↦ H) h a j.succ) = a j := by simp
  rw [hsucc, hval]

/-- Integrating out the middle time variable of an integrable triple-product function yields an
integrable function of the outer time and the sample point. -/
private lemma integrable_integral_middle [IsProbabilityMeasure P]
    {F : (T × T) × Ω → ℝ} (hF : Integrable F ((μ.prod μ).prod P)) :
    Integrable (fun p : T × Ω ↦ ∫ s, F ((p.1, s), p.2) ∂μ) (μ.prod P) := by
  classical
  let R : (T × T) × Ω ≃ᵐ T × (T × Ω) := GraphSampling.reorderEquiv
  have hR : MeasurePreserving R ((μ.prod μ).prod P) (μ.prod (μ.prod P)) :=
    GraphSampling.reorderEquiv_measurePreserving
  let S : T × (T × Ω) ≃ᵐ (T × Ω) × T := MeasurableEquiv.prodComm
  have hS : MeasurePreserving S (μ.prod (μ.prod P)) ((μ.prod P).prod μ) :=
    Measure.measurePreserving_swap (μ := μ) (ν := μ.prod P)
  let E : (T × T) × Ω ≃ᵐ (T × Ω) × T := R.trans S
  have hE : MeasurePreserving E ((μ.prod μ).prod P) ((μ.prod P).prod μ) := hS.comp hR
  let F' : (T × Ω) × T → ℝ := F ∘ E.symm
  have hF' : Integrable F' ((μ.prod P).prod μ) := by
    have h := hE.symm.integrable_comp hF.aestronglyMeasurable
    exact h.2 hF
  have hint := hF'.integral_prod_left
  refine hint.congr (ae_of_all _ fun p ↦ ?_)
  change (∫ s, F' (p, s) ∂μ) = ∫ s, F ((p.1, s), p.2) ∂μ
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hEp : E.symm (p, s) = ((p.1, s), p.2) := by
    have h1 : E.symm (p, s) = R.symm (S.symm (p, s)) := rfl
    have h2 : S.symm (p, s) = (s, (p.1, p.2)) := rfl
    rw [h1, h2, GraphSampling.reorderEquiv_symm_apply]
  simp only [F', Function.comp_apply]
  rw [hEp]

/-- A finite sum can be moved through three iterated integrals. -/
private lemma integral_nested_sum [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {F : ι → (T × T) × Ω → ℝ}
    (hF : ∀ j, Integrable (F j) ((μ.prod μ).prod P)) :
    ∑ j, ∫ ω, (∫ t, (∫ s, F j ((t, s), ω) ∂μ) ∂μ) ∂P =
      ∫ ω, (∫ t, (∫ s, ∑ j, F j ((t, s), ω) ∂μ) ∂μ) ∂P := by
  have hiter : ∀ {F : (T × T) × Ω → ℝ}, Integrable F ((μ.prod μ).prod P) →
      ∫ ω, (∫ t, (∫ s, F ((t, s), ω) ∂μ) ∂μ) ∂P = ∫ z, F z ∂((μ.prod μ).prod P) := by
    intro F hF
    rw [integral_prod_symm F hF]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_left_ae] with ω hω
    rw [integral_prod (fun q : T × T ↦ F (q, ω)) hω]
  have hsum : Integrable (fun z ↦ ∑ j, F j z) ((μ.prod μ).prod P) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hF j
  calc ∑ j, ∫ ω, (∫ t, (∫ s, F j ((t, s), ω) ∂μ) ∂μ) ∂P
      = ∑ j, ∫ z, F j z ∂((μ.prod μ).prod P) := by
        refine Finset.sum_congr rfl fun j _ ↦ hiter (hF j)
    _ = ∫ z, ∑ j, F j z ∂((μ.prod μ).prod P) :=
        (integral_finsetSum Finset.univ (fun j _ ↦ hF j)).symm
    _ = ∫ ω, (∫ t, (∫ s, ∑ j, F j ((t, s), ω) ∂μ) ∂μ) ∂P := (hiter hsum).symm

/-- [kallenberg2021], Theorem 21.20: the divergence of a Sobolev process commutes with its
Malliavin derivative. -/
theorem Commutator.formula (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} {G : T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod P)) :
    (∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ∧
      ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X t ω + G t ω := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hXZ : MemMalliavinSobolevProcess Z P X Y W := (CoordinateVersions.sobolev e).1 hX
  obtain ⟨γ₀, hγ₀⟩ := hasDivergence_of_memMalliavinSobolevProcess hZ hZm hXZ
  have hγ₀ζ : HasDivergence ζ P Y γ₀ := (CoordinateVersions.divergence e).2 hγ₀
  refine ⟨⟨γ₀, hγ₀ζ⟩, fun γ hγ ↦ ?_⟩
  have hGmeas : ∀ᵐ t ∂μ, AEStronglyMeasurable[processMeasurableSpace ζ] (G t) P := by
    filter_upwards [hW] with t ht
    obtain ⟨Y', -, hdiv⟩ := ht
    exact hdiv.2.1.2
  obtain ⟨B, hB⟩ := ProductFields.bundle hζ hG hGmeas
  have hsumver : IsLpProcessVersion ζ P (fun t ω ↦ X t ω + G t ω) (fun ω ↦ Y ω + B ω) :=
    isLpProcessVersion_add_aux hX.1 hB
  refine ⟨fun ω ↦ Y ω + B ω, ?_, hsumver⟩
  classical
  let Yw : T → Ω → Lp ℝ 2 μ := fun t ↦ if h : ∃ Y' : Ω → Lp ℝ 2 μ,
      IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t) then Classical.choose h else 0
  have hYw : ∀ᵐ t ∂μ, IsLpProcessVersion ζ P (W t) (Yw t) ∧ HasDivergence ζ P (Yw t) (G t) := by
    filter_upwards [hW] with t ht
    simp only [Yw, dite_eq_left ht]
    exact Classical.choose_spec ht
  let Vs : T → Ω → Lp ℝ 2 μ := fun s ↦ if h : ∃ V : Ω → Lp ℝ 2 μ,
      HasMalliavinDerivative ζ P 2 (X s) V ∧ IsLpProcessVersion ζ P (fun t ↦ W t s) V
      then Classical.choose h else 0
  have hVs : ∀ᵐ s ∂μ, HasMalliavinDerivative ζ P 2 (X s) (Vs s) ∧
      IsLpProcessVersion ζ P (fun t ↦ W t s) (Vs s) := by
    filter_upwards [hX.2.2.2] with s hs
    have hex : ∃ V : Ω → Lp ℝ 2 μ, HasMalliavinDerivative ζ P 2 (X s) V ∧
        IsLpProcessVersion ζ P (fun t ↦ W t s) V := hs
    simp only [Vs, dite_eq_left hex]
    exact Classical.choose_spec hex
  have hγmem : MemGaussianLp ζ γ 2 P := hγ.2.1
  have hYBmem : MemGaussianLp ζ (fun ω ↦ Y ω + B ω) 2 P :=
    ⟨hγ.1.1.add hB.2.2.1.1, hγ.1.2.add hB.2.2.1.2⟩
  rw [ChaosTests.derivative hζ hγmem hYBmem]
  intro n a h
  have hYinner_mem : MemLp (fun ω ↦ inner ℝ (Y ω) h) 2 P := hγ.1.1.inner_const h
  have hBinner_mem : MemLp (fun ω ↦ inner ℝ (B ω) h) 2 P := hB.2.2.1.1.inner_const h
  have hη_mem : MemLp (wickProduct ζ a) 2 P := (memGaussianLp_wickProduct hζ a).1
  cases n with
  | zero =>
    obtain rfl : a = (Fin.elim0 : Fin 0 → Lp ℝ 2 μ) := Subsingleton.elim _ _
    have hIζ : hζ.multipleWienerItoIntegral 1 (tensorRight 0 h (pureTensor (Fin.elim0 : Fin 0 → Lp ℝ 2 μ)))
        =ᵐ[P] ζ h := by
      rw [CreationPairing.integral_tensorRight_pure hζ (Fin.elim0 : Fin 0 → Lp ℝ 2 μ) h]
      have h1 := hζ.multipleWienerItoIntegral_pureTensor_wickProduct 1
        (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h (Fin.elim0 : Fin 0 → Lp ℝ 2 μ))
      have h2 : (fun ω ↦ wickProduct ζ
          (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h (Fin.elim0 : Fin 0 → Lp ℝ 2 μ)) ω) = fun ω ↦ ζ h ω := by
        funext ω
        simp
      exact h1.trans (ae_of_all _ fun ω ↦ congrFun h2 ω)
    have hcoord : HasMalliavinDerivative ζ P 2 (ζ h) (fun _ : Ω ↦ h) :=
      hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num)
        (isSmoothCylinderDerivative_coordinate ζ h)
    have hYterm : ∫ ω, inner ℝ (Y ω) h ∂P = ∫ ω, γ ω * ζ h ω ∂P := by
      have hd := hγ.2.2 (ζ h) (fun _ : Ω ↦ h) hcoord
      calc ∫ ω, inner ℝ (Y ω) h ∂P
          = ∫ ω, inner ℝ h (Y ω) ∂P := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              exact (real_inner_comm (Y ω) h).symm
        _ = ∫ ω, ζ h ω * γ ω ∂P := hd
        _ = ∫ ω, γ ω * ζ h ω ∂P := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              ring
    have hGzero : ∀ᵐ t ∂μ, ∫ ω, G t ω ∂P = 0 := by
      filter_upwards [hYw] with t ht
      have hd := ht.2.2.2 (fun _ : Ω ↦ (1 : ℝ)) (0 : Ω → Lp ℝ 2 μ) (hasMalliavinDerivative_one hζ)
      simpa using hd.symm
    have hhG_int : Integrable (fun p : T × Ω ↦ h p.1 * G p.1 p.2) (μ.prod P) := by
      have hh : MemLp (fun p : T × Ω ↦ (h : T → ℝ) p.1) 2 (μ.prod P) :=
        (Lp.memLp h).comp_fst P
      have hint := MemLp.integrable_mul hh hG
      have hfun : ((fun p : T × Ω ↦ (h : T → ℝ) p.1) * Function.uncurry G) =
          fun p : T × Ω ↦ h p.1 * G p.1 p.2 := by
        funext p
        simp only [Pi.mul_apply, Function.uncurry]
      rwa [hfun] at hint
    have hBzero : ∫ ω, inner ℝ (B ω) h ∂P = 0 := by
      calc ∫ ω, inner ℝ (B ω) h ∂P
          = ∫ ω, ∫ t, h t * G t ω ∂μ ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hB.2.2.2 h] with ω hω
              exact hω.symm
        _ = ∫ t, ∫ ω, h t * G t ω ∂P ∂μ := by
              rw [← integral_prod_symm (fun p : T × Ω ↦ h p.1 * G p.1 p.2) hhG_int,
                integral_prod (fun p : T × Ω ↦ h p.1 * G p.1 p.2) hhG_int]
        _ = ∫ t, h t * (∫ ω, G t ω ∂P) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
              change (∫ ω, h t * G t ω ∂P) = h t * (∫ ω, G t ω ∂P)
              exact integral_const_mul (h t) (fun ω ↦ G t ω)
        _ = 0 := by
              refine integral_eq_zero_of_ae ?_
              filter_upwards [hGzero] with t ht
              simp [ht]
    have hL : ∫ ω, inner ℝ (Y ω + B ω) h * wickProduct ζ (Fin.elim0 : Fin 0 → Lp ℝ 2 μ) ω ∂P
        = ∫ ω, inner ℝ (Y ω) h ∂P + ∫ ω, inner ℝ (B ω) h ∂P := by
      have h1 : ∫ ω, inner ℝ (Y ω + B ω) h * wickProduct ζ Fin.elim0 ω ∂P
          = ∫ ω, inner ℝ (Y ω + B ω) h ∂P := by
        refine integral_congr_ae ?_
        filter_upwards with ω
        simp [wickProduct_empty]
      rw [h1]
      have heq : (fun ω ↦ inner ℝ (Y ω + B ω) h) =
          fun ω ↦ inner ℝ (Y ω) h + inner ℝ (B ω) h := by
        funext ω
        exact inner_add_left (Y ω) (B ω) h
      rw [heq, integral_add (hYinner_mem.integrable (by norm_num))
        (hBinner_mem.integrable (by norm_num))]
    rw [hL, hYterm, hBzero, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [hIζ] with ω hω
    rw [hω]
  | succ m =>
    let η : Ω → ℝ := wickProduct ζ a
    let ηj : Fin (m + 1) → Ω → ℝ := fun j ↦ wickProduct ζ (a ∘ j.succAbove)
    let Qj : Fin (m + 1) → Ω → ℝ := fun j ↦
      wickProduct ζ (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h (a ∘ j.succAbove))
    let Dη : Ω → Lp ℝ 2 μ := fun ω ↦ ∑ j : Fin (m + 1), ηj j ω • a j
    let I : Lp ℝ 2 P := hζ.multipleWienerItoIntegral (m + 1 + 1) (tensorRight (m + 1) h (pureTensor a))
    let Q : Ω → ℝ := wickProduct ζ (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h a)
    let DQ : Ω → Lp ℝ 2 μ := fun ω ↦ ∑ i : Fin (m + 1 + 1),
      wickProduct ζ (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h a ∘ i.succAbove) ω •
        (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h a i)
    have hDη : HasMalliavinDerivative ζ P 2 η Dη := by
      dsimp only [η, Dη, ηj]
      exact WickGradient.gradient hζ a
    have hI_Q : I =ᵐ[P] Q := by
      dsimp only [I, Q]
      rw [CreationPairing.integral_tensorRight_pure hζ a h]
      exact hζ.multipleWienerItoIntegral_pureTensor_wickProduct (m + 1 + 1)
        (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h a)
    have hDQ_deriv : HasMalliavinDerivative ζ P 2 Q DQ := by
      dsimp only [Q, DQ]
      exact WickGradient.gradient hζ (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h a)
    have hDI : HasMalliavinDerivative ζ P 2 I DQ := hDQ_deriv.congr hI_Q.symm (ae_eq_refl _)
    have hγI : ∫ ω, inner ℝ (DQ ω) (Y ω) ∂P = ∫ ω, I ω * γ ω ∂P := hγ.2.2 I DQ hDI
    have hDQ_decomp : DQ =ᵐ[P] fun ω ↦ η ω • h + ∑ j : Fin (m + 1), Qj j ω • a j := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [DQ, η, Qj]
      exact sum_cons_gradient a h ω
    have hdivQj (j : Fin (m + 1)) : HasDivergence ζ P (fun ω ↦ ηj j ω • h) (Qj j) := by
      have h0 := CreationPairing.create hζ (pureTensor (a ∘ j.succAbove)) h
      have hY : (fun ω ↦ hζ.multipleWienerItoIntegral m (pureTensor (a ∘ j.succAbove)) ω • h) =ᵐ[P]
          fun ω ↦ ηj j ω • h := by
        filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct m (a ∘ j.succAbove)] with ω hω
        rw [hω]
      have hγ' : hζ.multipleWienerItoIntegral (m + 1)
          (tensorRight m h (pureTensor (a ∘ j.succAbove))) =ᵐ[P] Qj j := by
        rw [CreationPairing.integral_tensorRight_pure hζ (a ∘ j.succAbove) h]
        exact hζ.multipleWienerItoIntegral_pureTensor_wickProduct (m + 1)
          (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h (a ∘ j.succAbove))
      exact h0.congr hY hγ'
    let FY : Ω → ℝ := fun ω ↦ η ω * inner ℝ (Y ω) h
    let Fj : Fin (m + 1) → Ω → ℝ := fun j ω ↦ Qj j ω * inner ℝ (a j) (Y ω)
    have hη_mem' : MemLp η 2 P := hη_mem
    have hFY_int : Integrable FY P := MemLp.integrable_mul hη_mem' hYinner_mem
    have hYaj_mem (j : Fin (m + 1)) : MemLp (fun ω ↦ inner ℝ (a j) (Y ω)) 2 P := by
      have h : MemLp (fun ω ↦ inner ℝ (Y ω) (a j)) 2 P := hγ.1.1.inner_const (a j)
      exact MemLp.ae_eq (ae_of_all _ fun ω ↦ (real_inner_comm (Y ω) (a j)).symm) h
    have hQj_mem (j : Fin (m + 1)) : MemLp (Qj j) 2 P :=
      (memGaussianLp_wickProduct hζ (Fin.cons (α := fun _ ↦ Lp ℝ 2 μ) h (a ∘ j.succAbove))).1
    have hFj_int (j : Fin (m + 1)) : Integrable (Fj j) P :=
      MemLp.integrable_mul (hQj_mem j) (hYaj_mem j)
    have hFY_eq : ∀ ω, inner ℝ (η ω • h) (Y ω) = FY ω := by
      intro ω
      simp only [FY]
      rw [real_inner_smul_left, real_inner_comm h (Y ω)]
    have hFj_eq' (j : Fin (m + 1)) : ∀ ω, inner ℝ (Qj j ω • a j) (Y ω) = Fj j ω := by
      intro ω
      simp only [Fj]
      rw [real_inner_smul_left]
    have hsplit_DQ : ∫ ω, inner ℝ (DQ ω) (Y ω) ∂P =
        ∫ ω, FY ω ∂P + ∑ j : Fin (m + 1), ∫ ω, Fj j ω ∂P := by
      have hcongr : (fun ω ↦ inner ℝ (DQ ω) (Y ω)) =ᵐ[P]
          fun ω ↦ FY ω + ∑ j : Fin (m + 1), Fj j ω := by
        filter_upwards [hDQ_decomp] with ω hω
        rw [hω]
        have hpoint : inner ℝ (η ω • h + ∑ j : Fin (m + 1), Qj j ω • a j) (Y ω) =
            FY ω + ∑ j : Fin (m + 1), Fj j ω := by
          rw [inner_add_left, sum_inner]
          congr 1
          · exact hFY_eq ω
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact hFj_eq' j ω
        exact hpoint
      rw [integral_congr_ae hcongr,
        integral_add hFY_int (integrable_finsetSum Finset.univ fun j _ ↦ hFj_int j),
        integral_finsetSum Finset.univ (fun j _ ↦ hFj_int j)]
    have hXsQj (j : Fin (m + 1)) : ∀ᵐ s ∂μ, ∫ ω, Qj j ω * X s ω ∂P =
        ∫ ω, ηj j ω * (∫ t, h t * W t s ω ∂μ) ∂P := by
      filter_upwards [hVs] with s hs
      exact integral_wick_mul_eq hs.1 hs.2 (hdivQj j)
    have hFj_eq (j : Fin (m + 1)) : ∫ ω, Fj j ω ∂P =
        ∫ s, a j s * (∫ ω, ηj j ω * (∫ t, h t * W t s ω ∂μ) ∂P) ∂μ := by
      have h := integral_inner_smul_eq hX.1 (a j) (hQj_mem j) (hXsQj j)
      have hcongr : (fun ω ↦ inner ℝ (Qj j ω • a j) (Y ω)) =ᵐ[P] Fj j := by
        filter_upwards with ω
        exact hFj_eq' j ω
      rwa [integral_congr_ae hcongr] at h
    let Ftriple : Fin (m + 1) → (T × T) × Ω → ℝ := fun j p ↦
      h p.1.1 * a j p.1.2 * ηj j p.2 * W p.1.1 p.1.2 p.2
    have hFtriple_int (j : Fin (m + 1)) : Integrable (Ftriple j) ((μ.prod μ).prod P) := by
      have hηj_mem : MemLp (ηj j) 2 P :=
        (memGaussianLp_wickProduct hζ (a ∘ j.succAbove)).1
      exact integrable_separated_wick_W (a := a j) (h := h) hηj_mem hX.2.1
    have hFj_triple (j : Fin (m + 1)) :
        ∫ s, a j s * (∫ ω, ηj j ω * (∫ t, h t * W t s ω ∂μ) ∂P) ∂μ =
          ∫ ω, (∫ t, (∫ s, Ftriple j ((t, s), ω) ∂μ) ∂μ) ∂P := by
      rw [← integral_triple_reorder (hFtriple_int j)]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      have hinner : ∀ ω, (∫ t, Ftriple j ((t, s), ω) ∂μ) =
          a j s * (ηj j ω * (∫ t, h t * W t s ω ∂μ)) := by
        intro ω
        have h1 : (fun t : T ↦ Ftriple j ((t, s), ω)) =
            fun t ↦ (a j s * ηj j ω) * (h t * W t s ω) := by
          funext t
          simp only [Ftriple]
          ring
        rw [h1, integral_const_mul]
        ring
      calc a j s * (∫ ω, ηj j ω * (∫ t, h t * W t s ω ∂μ) ∂P)
          = ∫ ω, a j s * (ηj j ω * (∫ t, h t * W t s ω ∂μ)) ∂P := by
              rw [← integral_const_mul]
        _ = ∫ ω, (∫ t, Ftriple j ((t, s), ω) ∂μ) ∂P := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              change a j s * (ηj j ω * (∫ t, h t * W t s ω ∂μ)) =
                ∫ t, Ftriple j ((t, s), ω) ∂μ
              exact (hinner ω).symm
    let Fsum : (T × T) × Ω → ℝ := fun p ↦ ∑ j : Fin (m + 1), Ftriple j p
    have hFsum_int : Integrable Fsum ((μ.prod μ).prod P) :=
      integrable_finsetSum Finset.univ fun j _ ↦ hFtriple_int j
    have hsum_to_int : ∑ j : Fin (m + 1), ∫ ω, Fj j ω ∂P =
        ∫ ω, (∫ t, (∫ s, Fsum ((t, s), ω) ∂μ) ∂μ) ∂P := by
      calc ∑ j : Fin (m + 1), ∫ ω, Fj j ω ∂P
          = ∑ j : Fin (m + 1), ∫ s, a j s * (∫ ω, ηj j ω * (∫ t, h t * W t s ω ∂μ) ∂P) ∂μ := by
              refine Finset.sum_congr rfl fun j _ ↦ hFj_eq j
        _ = ∑ j : Fin (m + 1), ∫ ω, (∫ t, (∫ s, Ftriple j ((t, s), ω) ∂μ) ∂μ) ∂P := by
              refine Finset.sum_congr rfl fun j _ ↦ hFj_triple j
        _ = ∫ ω, (∫ t, (∫ s, ∑ j : Fin (m + 1), Ftriple j ((t, s), ω) ∂μ) ∂μ) ∂P :=
              integral_nested_sum hFtriple_int
        _ = ∫ ω, (∫ t, (∫ s, Fsum ((t, s), ω) ∂μ) ∂μ) ∂P := rfl
    let Qmid : T × Ω → ℝ := fun p ↦ ∫ s, Fsum ((p.1, s), p.2) ∂μ
    have hQmid_int : Integrable Qmid (μ.prod P) := integrable_integral_middle hFsum_int
    have hswap_Qmid : ∫ ω, (∫ t, Qmid (t, ω) ∂μ) ∂P =
        ∫ t, (∫ ω, Qmid (t, ω) ∂P) ∂μ := by
      rw [← integral_prod_symm Qmid hQmid_int, integral_prod Qmid hQmid_int]
    have hDη_coe (ω : Ω) : (Dη ω : T → ℝ) =ᵐ[μ]
        fun s ↦ ∑ j : Fin (m + 1), ηj j ω * (a j : T → ℝ) s := by
      have hsum := Lp.coeFn_fun_finsetSum (μ := μ) (p := 2) Finset.univ
        (fun j : Fin (m + 1) ↦ ηj j ω • a j)
      have hsmul : ∀ᵐ s ∂μ, ∀ j : Fin (m + 1),
          ((ηj j ω • a j : Lp ℝ 2 μ) : T → ℝ) s = ηj j ω * (a j : T → ℝ) s := by
        refine ae_all_iff.2 fun j ↦ ?_
        filter_upwards [Lp.coeFn_smul (ηj j ω) (a j)] with s hs
        simpa [Pi.smul_apply] using hs
      filter_upwards [hsum, hsmul] with s hs hsm
      rw [show (Dη ω : T → ℝ) s = (∑ j : Fin (m + 1), ηj j ω • a j : Lp ℝ 2 μ) s by rfl]
      rw [hs]
      exact Finset.sum_congr rfl fun j _ ↦ hsm j
    have hFsum_pair (t : T) (ω : Ω) :
        (∫ s, ∑ j : Fin (m + 1), Ftriple j ((t, s), ω) ∂μ) =
          h t * ∫ s, (Dη ω) s * W t s ω ∂μ := by
      have hcongr : (fun s : T ↦ ∑ j : Fin (m + 1), Ftriple j ((t, s), ω)) =ᵐ[μ]
          fun s ↦ h t * W t s ω * (Dη ω) s := by
        filter_upwards [hDη_coe ω] with s hs
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Ftriple]
        ring
      rw [integral_congr_ae hcongr]
      have hcomm : (fun s : T ↦ h t * W t s ω * (Dη ω) s) =
          fun s ↦ h t * ((Dη ω) s * W t s ω) := by
        funext s; ring
      rw [hcomm, integral_const_mul]
    have hpair_Dη : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P,
        ∫ s, (Dη ω) s * W t s ω ∂μ = inner ℝ (Yw t ω) (Dη ω) := by
      filter_upwards [hYw] with t ht
      have hpair_j : ∀ᵐ ω ∂P, ∀ j : Fin (m + 1),
          ∫ s, (a j : T → ℝ) s * W t s ω ∂μ = inner ℝ (Yw t ω) (a j) := by
        refine ae_all_iff.2 fun j ↦ ?_
        exact ht.1.2.2.2 (a j)
      filter_upwards [hpair_j, ProcessRealization.section ht.1] with ω hω hsec
      have hint_eq : ∫ s, (Dη ω) s * W t s ω ∂μ =
          ∫ s, (∑ j : Fin (m + 1), ηj j ω * (a j : T → ℝ) s) * W t s ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hDη_coe ω] with s hs
        rw [hs]
      have hint_j (j : Fin (m + 1)) :
          Integrable (fun s ↦ ηj j ω * ((a j : T → ℝ) s * W t s ω)) μ := by
        have hbase : Integrable (fun s ↦ ηj j ω * ((a j : T → ℝ) s * (Yw t ω : T → ℝ) s)) μ :=
          (MemLp.integrable_mul (Lp.memLp (a j)) (Lp.memLp (Yw t ω))).const_mul (ηj j ω)
        refine hbase.congr ?_
        filter_upwards [hsec] with s hs
        rw [hs]
      have hint_sum : ∫ s, (∑ j : Fin (m + 1), ηj j ω * (a j : T → ℝ) s) * W t s ω ∂μ =
          ∑ j : Fin (m + 1), ηj j ω * ∫ s, (a j : T → ℝ) s * W t s ω ∂μ := by
        have hsplit : (fun s ↦ (∑ j : Fin (m + 1), ηj j ω * (a j : T → ℝ) s) * W t s ω) =
            fun s ↦ ∑ j : Fin (m + 1), ηj j ω * ((a j : T → ℝ) s * W t s ω) := by
          funext s
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
      rw [hint_eq, hint_sum]
      have hfin : ∑ j : Fin (m + 1), ηj j ω * ∫ s, (a j : T → ℝ) s * W t s ω ∂μ =
          ∑ j : Fin (m + 1), ηj j ω * inner ℝ (Yw t ω) (a j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hω j]
      rw [hfin]
      have hinner_sum : ∑ j : Fin (m + 1), ηj j ω * inner ℝ (Yw t ω) (a j) =
          inner ℝ (Yw t ω) (Dη ω) := by
        have hDη_eq : Dη ω = ∑ j : Fin (m + 1), ηj j ω • a j := rfl
        rw [hDη_eq, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]
      exact hinner_sum
    have hdivYw : ∀ᵐ t ∂μ, ∫ ω, inner ℝ (Dη ω) (Yw t ω) ∂P =
        ∫ ω, η ω * G t ω ∂P := by
      filter_upwards [hYw] with t ht
      exact ht.2.2.2 η Dη hDη
    have hQmid_to_inner : ∫ t, (∫ ω, Qmid (t, ω) ∂P) ∂μ =
        ∫ t, (∫ ω, h t * inner ℝ (Yw t ω) (Dη ω) ∂P) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpair_Dη] with t ht
      refine integral_congr_ae ?_
      filter_upwards [ht] with ω hω
      have hQ : Qmid (t, ω) = h t * ∫ s, (Dη ω) s * W t s ω ∂μ := by
        show (∫ s, ∑ j : Fin (m + 1), Ftriple j ((t, s), ω) ∂μ) = _
        exact hFsum_pair t ω
      rw [hQ, hω]
    have hQmid_to_G : ∫ t, (∫ ω, h t * inner ℝ (Yw t ω) (Dη ω) ∂P) ∂μ =
        ∫ t, h t * (∫ ω, η ω * G t ω ∂P) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hdivYw] with t ht
      rw [integral_const_mul]
      congr 1
      rw [← ht]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact (real_inner_comm (Yw t ω) (Dη ω)).symm
    have hG_to_B : ∫ t, h t * (∫ ω, η ω * G t ω ∂P) ∂μ =
        ∫ ω, η ω * inner ℝ (B ω) h ∂P := by
      have hsep_hη : MemLp (fun p : T × Ω ↦ (h : T → ℝ) p.1 * η p.2) 2 (μ.prod P) := by
        refine (memLp_separatedProduct (μ := μ) h (hη_mem'.toLp η)).ae_eq ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hη_mem'.coeFn_toLp] with p hp
        rw [hp]
      have hhηG_int : Integrable (fun p : T × Ω ↦ h p.1 * (η p.2 * G p.1 p.2)) (μ.prod P) := by
        have h := MemLp.integrable_mul hsep_hη hG
        refine h.congr (ae_of_all _ fun p ↦ ?_)
        simp only [Pi.mul_apply, Function.uncurry]
        ring
      have h1 : (fun t : T ↦ h t * (∫ ω, η ω * G t ω ∂P)) =
          fun t ↦ ∫ ω, h t * (η ω * G t ω) ∂P := by
        funext t
        rw [integral_const_mul]
      rw [h1, ← integral_prod (fun p : T × Ω ↦ h p.1 * (η p.2 * G p.1 p.2)) hhηG_int,
        integral_prod_symm (fun p : T × Ω ↦ h p.1 * (η p.2 * G p.1 p.2)) hhηG_int]
      refine integral_congr_ae ?_
      filter_upwards [hB.2.2.2 h] with ω hω
      have h2 : (fun t : T ↦ h t * (η ω * G t ω)) = fun t ↦ η ω * (h t * G t ω) := by
        funext t; ring
      rw [h2, integral_const_mul, hω]
    have hFsum_eq_B : ∑ j : Fin (m + 1), ∫ ω, Fj j ω ∂P =
        ∫ ω, η ω * inner ℝ (B ω) h ∂P := by
      rw [hsum_to_int]
      change (∫ ω, ∫ t, Qmid (t, ω) ∂μ ∂P) = _
      rw [hswap_Qmid, hQmid_to_inner, hQmid_to_G, hG_to_B]
    have hYη_int : Integrable (fun ω ↦ inner ℝ (Y ω) h * η ω) P :=
      MemLp.integrable_mul hYinner_mem hη_mem'
    have hBη_int : Integrable (fun ω ↦ inner ℝ (B ω) h * η ω) P :=
      MemLp.integrable_mul hBinner_mem hη_mem'
    have hFY_comm : ∫ ω, FY ω ∂P = ∫ ω, inner ℝ (Y ω) h * η ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [FY]
      ring
    have hB_comm : ∫ ω, η ω * inner ℝ (B ω) h ∂P =
        ∫ ω, inner ℝ (B ω) h * η ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      ring
    have hL_split : ∫ ω, inner ℝ (Y ω + B ω) h * wickProduct ζ a ω ∂P =
        ∫ ω, inner ℝ (Y ω) h * η ω ∂P + ∫ ω, inner ℝ (B ω) h * η ω ∂P := by
      have heq : (fun ω ↦ inner ℝ (Y ω + B ω) h * wickProduct ζ a ω) =
          fun ω ↦ inner ℝ (Y ω) h * η ω + inner ℝ (B ω) h * η ω := by
        funext ω
        simp only [η]
        rw [inner_add_left]
        ring
      rw [heq, integral_add hYη_int hBη_int]
    rw [hL_split, ← hFY_comm, ← hB_comm, ← hFsum_eq_B, ← hsplit_DQ, hγI]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring

/-- [kallenberg2021], Theorem 21.20. Let `X` be a process of the Sobolev class, with derivatives
`W t s = D_t X_s`. Assume that for almost every `t` the process `s ↦ D_t X_s` is in the domain of
the divergence (hypothesis (i)), with divergence `G t`, and that `G` is square integrable for
`μ ⊗ P` (hypothesis (ii)). Then `X` has a divergence, and every divergence `γ` of `X` has a
Malliavin derivative, with process version `X_t + G_t`. So for almost every `t`, almost surely,
`D_t (D^* X) = X_t + D^* (D_t X)`. -/
theorem hasMalliavinDerivativeProcess_divergence (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} {G : T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod P)) :
    (∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ∧
      ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X t ω + G t ω := by
  exact Commutator.formula hζ hX hW hG

end

end Kallenberg.Internal.MalliavinCalculus
