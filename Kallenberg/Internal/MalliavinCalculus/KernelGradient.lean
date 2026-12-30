/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
public import Kallenberg.Internal.MalliavinCalculus.SectionIntegrals
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Auxiliary results: Derivative sections and joint norm

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A function that is orthogonal to every vector almost surely vanishes almost surely. -/
private theorem ae_eq_zero_of_inner_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Ω → E} (hF : AEStronglyMeasurable F P)
    (horth : ∀ h : E, ∀ᵐ ω ∂P, inner ℝ (F ω) h = 0) : F =ᵐ[P] 0 := by
  obtain ⟨t, htsep, htae⟩ := AEStronglyMeasurable.isSeparable_ae_range hF
  obtain ⟨c, hccount, hct⟩ := htsep
  have hcount : ∀ᵐ ω ∂P, ∀ h ∈ c, inner ℝ (F ω) h = 0 := by
    rw [ae_ball_iff hccount]
    intro h _
    exact horth h
  filter_upwards [hcount, htae] with ω hω hmemω
  have hclosed : IsClosed {h : E | inner ℝ (F ω) h = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hcsub : c ⊆ {h : E | inner ℝ (F ω) h = 0} := fun h hh ↦ hω h hh
  have hself : inner ℝ (F ω) (F ω) = 0 :=
    closure_minimal hcsub hclosed (hct hmemω)
  exact inner_self_eq_zero.mp hself

/-- For a process version, the product integral of the squared process equals the squared norm of
the representing `L²`-valued random element. -/
private theorem integral_sq_prod_version {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (h : IsLpProcessVersion ζ P X Y) :
    ∫ q : T × Ω, X q.1 q.2 ^ 2 ∂(μ.prod P) = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hX : MemLp (Function.uncurry X) 2 (μ.prod P) := h.1
  have hY : MemLp Y 2 P := h.2.2.1.1
  let Xlp : Lp ℝ 2 (μ.prod P) := hX.toLp (Function.uncurry X)
  let Ylp : Lp (Lp ℝ 2 μ) 2 P := hY.toLp Y
  have hXenorm : eLpNorm (Function.uncurry X) 2 (μ.prod P) = ‖Xlp‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae hX.coeFn_toLp).symm
  have hYenorm : eLpNorm Y 2 P = ‖Ylp‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae hY.coeFn_toLp).symm
  have hnorm_eq : ‖Xlp‖ = ‖Ylp‖ := by
    have hE : ‖Xlp‖ₑ = ‖Ylp‖ₑ := hXenorm.symm.trans ((ProcessRealization.norm h).trans hYenorm)
    have hE' : ENNReal.ofReal ‖Xlp‖ = ENNReal.ofReal ‖Ylp‖ := by
      simpa only [ofReal_norm] using hE
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 hE'
  have hXnorm : ‖Xlp‖ ^ 2 = ∫ q : T × Ω, X q.1 q.2 ^ 2 ∂(μ.prod P) := by
    simpa only [Xlp, Function.uncurry] using KernelNorm.lp_norm_sq hX
  have hYnorm : ‖Ylp‖ ^ 2 = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
    calc
      ‖Ylp‖ ^ 2 = inner ℝ Ylp Ylp := (real_inner_self_eq_norm_sq Ylp).symm
      _ = ∫ ω, inner ℝ (Ylp ω) (Ylp ω) ∂P := L2.inner_def Ylp Ylp
      _ = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
            apply integral_congr_ae
            filter_upwards [hY.coeFn_toLp] with ω hω
            rw [hω, real_inner_self_eq_norm_sq (Y ω)]
  calc
    ∫ q : T × Ω, X q.1 q.2 ^ 2 ∂(μ.prod P) = ‖Xlp‖ ^ 2 := hXnorm.symm
    _ = ‖Ylp‖ ^ 2 := by rw [hnorm_eq]
    _ = ∫ ω, ‖Y ω‖ ^ 2 ∂P := hYnorm

/-- Multiplying both components of a process version by a real scalar gives a process version. -/
private theorem isLpProcessVersion_const_mul {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ}
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (c : ℝ) (h : IsLpProcessVersion ζ P X Y) :
    IsLpProcessVersion ζ P (fun t ω ↦ c * X t ω) (fun ω ↦ c • Y ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change MemLp (fun q : T × Ω ↦ c * X q.1 q.2) 2 (μ.prod P)
    exact h.1.const_mul c
  · change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun q : T × Ω ↦ c * X q.1 q.2) (μ.prod P)
    exact h.2.1.const_mul c
  · exact ⟨h.2.2.1.1.const_smul c, h.2.2.1.2.const_smul c⟩
  · intro φ
    filter_upwards [h.2.2.2 φ] with ω hω
    rw [show (fun t ↦ φ t * (c * X t ω)) = (fun t ↦ c * (φ t * X t ω)) from by
      funext t
      ring]
    rw [integral_const_mul c, hω, real_inner_smul_left]

/-- [kallenberg2021], Theorem 21.7, with `n + 1` for the order `n ≥ 1` of the book. Let `f` be a
symmetric kernel in `L²(μⁿ⁺¹)`. Its integral is differentiable. For every process version `U` of the
derivative and almost every `t`, `U t` is almost surely `n + 1` times the integral of order `n` of
the section `f(·, t)`. The mean squared norm of the derivative is `n + 1` times that of the
integral, that is, `(n + 1) (n + 1)!` times the squared norm of `f`. -/
theorem KernelGradient.sections {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) (hfs : IsSymmetricKernel μ f) :
    (∃ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U) ∧
      ∀ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U →
        (∀ᵐ t ∂μ, U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) ω) ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) = ((n : ℝ) + 1) * ‖hζ.kernelIntegral f‖ ^ 2 ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) =
          ((n : ℝ) + 1) * ((n + 1).factorial * ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let F : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) := tensorOfKernel μ f
  have hFsymm : IsSymmetricTensor F := (isSymmetricTensor_tensorOfKernel_iff hf).2 hfs
  have hFsymm_eq : symmetrization F = F := symmetrization_idempotent hFsymm
  obtain ⟨Z, hZ, ⟨Y, hY⟩, -⟩ :=
    exists_isKernelIntegralProcess (μ := μ) (ζ := ζ) (P := P) hζ hf
  obtain ⟨_, _, _, hAdir⟩ := SectionIntegrals.operator (μ := μ) (ζ := ζ) (P := P) hζ n
  have hYdir (h : Lp ℝ 2 μ) :
      (fun ω ↦ inner ℝ (Y ω) h) =ᵐ[P]
        fun ω ↦ hζ.multipleWienerItoIntegral n (tensorContract n h F) ω := by
    simpa only [F] using hAdir hf hZ hY h
  obtain ⟨V, hVder, hVdir, hVnorm, hVnorm2, -⟩ :=
    TensorGradient.exists_hasMalliavinDerivative_and_hasDivergence_multipleWienerItoIntegral (H := Lp ℝ 2 μ) hζ n F
  have hVder' : HasMalliavinDerivative ζ P 2 (hζ.kernelIntegral f) V := hVder
  have hDorth : ∀ h : Lp ℝ 2 μ,
      ∀ᵐ ω ∂P, inner ℝ ((fun ω ↦ V ω - ((n : ℝ) + 1) • Y ω) ω) h = 0 := by
    intro h
    filter_upwards [hVdir h, hYdir h] with ω hV hYh
    have hV' : inner ℝ (V ω) h =
        ((n : ℝ) + 1) * hζ.multipleWienerItoIntegral n (tensorContract n h F) ω := by
      simpa only [hFsymm_eq] using hV
    rw [inner_sub_left, real_inner_smul_left, hV', hYh]
    ring
  have hDasm : AEStronglyMeasurable (fun ω ↦ V ω - ((n : ℝ) + 1) • Y ω) P :=
    hVder.2.1.1.aestronglyMeasurable.sub (hY.2.2.1.1.aestronglyMeasurable.const_smul ((n : ℝ) + 1))
  have hDzero : (fun ω ↦ V ω - ((n : ℝ) + 1) • Y ω) =ᵐ[P] 0 :=
    ae_eq_zero_of_inner_eq_zero hDasm hDorth
  have hVeqY : V =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) • Y ω := by
    filter_upwards [hDzero] with ω hω
    exact sub_eq_zero.mp hω
  obtain ⟨Zcoord, hZcoord, hZm, hZae⟩ := CoordinateVersions.exists_measurable_version hζ
  have hVmZ : MemGaussianLp Zcoord V 2 P :=
    ⟨hVder.2.1.1, (CoordinateVersions.small (ζ := ζ) (Z := Zcoord) hZae).1 hVder.2.1.2⟩
  obtain ⟨Vproc, hVprocZ⟩ :=
    ProcessRealization.realize (ζ := Zcoord) (P := P) hZm hVmZ
  have hVproc : IsLpProcessVersion ζ P Vproc V := by
    obtain ⟨hmem, hasm, -, hpair⟩ := hVprocZ
    exact ⟨hmem, (CoordinateVersions.prod (ζ := ζ) (Z := Zcoord) hZae).2 hasm, hVder.2.1, hpair⟩
  have hEx : ∃ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U :=
    ⟨Vproc, V, hVder', hVproc⟩
  refine ⟨hEx, fun U hU ↦ ?_⟩
  obtain ⟨VU, hVUder, hVUproc⟩ := hU
  have hVU_eq_V : VU =ᵐ[P] V :=
    SupportTest.unique hZcoord hZm
      ((CoordinateVersions.derivative (H := Lp ℝ 2 μ) (ζ := ζ) (Z := Zcoord) hZae).1 hVUder)
      ((CoordinateVersions.derivative (H := Lp ℝ 2 μ) (ζ := ζ) (Z := Zcoord) hZae).1 hVder') (ae_eq_refl _)
  let Zscaled : T → Ω → ℝ := fun t ω ↦ ((n : ℝ) + 1) * Z t ω
  have hZscaled : IsLpProcessVersion ζ P Zscaled (fun ω ↦ ((n : ℝ) + 1) • Y ω) :=
    isLpProcessVersion_const_mul ((n : ℝ) + 1) hY
  have hVproc_eq_Zscaled : Function.uncurry Vproc =ᵐ[μ.prod P] Function.uncurry Zscaled := by
    have hnorm := ProcessRealization.norm_sub hVproc hZscaled
    have hzero : eLpNorm (V - (fun ω ↦ ((n : ℝ) + 1) • Y ω)) 2 P = 0 := by
      refine (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).2 ?_
      filter_upwards [hVeqY] with ω hω
      change V ω - ((n : ℝ) + 1) • Y ω = 0
      rw [hω, sub_self]
    have hnorm_zero : eLpNorm (Function.uncurry Vproc - Function.uncurry Zscaled) 2 (μ.prod P) = 0 := by
      rw [hnorm, hzero]
    have hsub := (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).1 hnorm_zero
    filter_upwards [hsub] with q hq
    exact sub_eq_zero.mp hq
  have hU_eq_Zscaled : Function.uncurry U =ᵐ[μ.prod P] Function.uncurry Zscaled := by
    have hUproc_eq_Vproc : Function.uncurry U =ᵐ[μ.prod P] Function.uncurry Vproc := by
      have hnorm := ProcessRealization.norm_sub hVUproc hVproc
      have hzero : eLpNorm (VU - V) 2 P = 0 := by
        refine (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).2 ?_
        filter_upwards [hVU_eq_V] with ω hω
        change VU ω - V ω = 0
        rw [hω, sub_self]
      have hnorm_zero : eLpNorm (Function.uncurry U - Function.uncurry Vproc) 2 (μ.prod P) = 0 := by
        rw [hnorm, hzero]
      have hsub := (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).1 hnorm_zero
      filter_upwards [hsub] with q hq
      exact sub_eq_zero.mp hq
    filter_upwards [hUproc_eq_Vproc, hVproc_eq_Zscaled] with q h1 h2
    exact h1.trans h2
  have hUsec : ∀ᵐ t ∂μ,
      U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hU_eq_Zscaled, hZ.2.2.2] with t ht hZt
    filter_upwards [ht, hZt] with ω h1 h2
    have h1' : U t ω = ((n : ℝ) + 1) * Z t ω := h1
    rw [h1', h2]
  have hnormU : ∫ q : T × Ω, U q.1 q.2 ^ 2 ∂(μ.prod P) = ∫ ω, ‖V ω‖ ^ 2 ∂P := by
    calc
      ∫ q : T × Ω, U q.1 q.2 ^ 2 ∂(μ.prod P) = ∫ ω, ‖VU ω‖ ^ 2 ∂P :=
        integral_sq_prod_version hVUproc
      _ = ∫ ω, ‖V ω‖ ^ 2 ∂P := by
            apply integral_congr_ae
            filter_upwards [hVU_eq_V] with ω hω
            rw [hω]
  have hnorm1 : ∫ q : T × Ω, U q.1 q.2 ^ 2 ∂(μ.prod P) = ((n : ℝ) + 1) * ‖hζ.kernelIntegral f‖ ^ 2 := by
    rw [hnormU]
    exact hVnorm
  have hnormF : ‖symmetrization F‖ ^ 2 = ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
    rw [hFsymm_eq]
    have hmap : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1) F = hf.toLp f :=
      KernelPermutation.equiv_tensorOfKernel hf
    rw [← (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1)).norm_map F, hmap]
    exact KernelNorm.lp_norm_sq hf
  have hnorm2 : ∫ q : T × Ω, U q.1 q.2 ^ 2 ∂(μ.prod P) =
      ((n : ℝ) + 1) * ((n + 1).factorial * ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
    rw [hnormU, hVnorm2, hnormF]
  exact ⟨hUsec, hnorm1, hnorm2⟩

/-- [kallenberg2021], Theorem 21.7, with `n + 1` for the order `n ≥ 1` of the book. Let `f` be a
symmetric kernel in `L²(μⁿ⁺¹)`. Its integral is differentiable. For every process version `U` of the
derivative and almost every `t`, `U t` is almost surely `n + 1` times the integral of order `n` of
the section `f(·, t)`. The mean squared norm of the derivative is `n + 1` times that of the
integral, that is, `(n + 1) (n + 1)!` times the squared norm of `f`. -/
theorem hasMalliavinDerivativeProcess_kernelIntegral {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) (hfs : IsSymmetricKernel μ f) :
    (∃ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U) ∧
      ∀ U : T → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U →
        (∀ᵐ t ∂μ, U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) ω) ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) = ((n : ℝ) + 1) * ‖hζ.kernelIntegral f‖ ^ 2 ∧
        ∫ q, U q.1 q.2 ^ 2 ∂(μ.prod P) =
          ((n : ℝ) + 1) * ((n + 1).factorial * ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  KernelGradient.sections hζ hf hfs

end

end Kallenberg.Internal.MalliavinCalculus
