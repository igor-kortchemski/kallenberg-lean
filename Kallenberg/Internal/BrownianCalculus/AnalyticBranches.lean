/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.ContinuousVersions
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.AnalyticComposition
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.Martingale.Debut
public import Mathlib.Topology.Bases
public import Mathlib.Topology.LocallyConstant.Basic
public import Kallenberg.Internal.BrownianCalculus.ComplexMartingales
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation

/-! # Auxiliary results: multivalued analytic functions of an isotropic complex local martingale

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.BrownianCalculus

section ComplexLocalMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

end ComplexLocalMartingales

section RestrictedIncrements

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The restriction of a continuous local martingale to the increment after an optional time,
multiplied by an initial variable, is again a continuous local martingale. -/
private lemma isContinuousLocalMartingale_mul_sub_stoppedProcess
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω) := by
  refine ⟨isLocalMartingale_mul_sub_stoppedProcess h𝓕 hM.toIsLocalMartingale
    (hM.continuous.mono fun ω hω ↦ hω.isRightContinuous) hτ hξ, ?_⟩
  filter_upwards [hM.continuous] with ω hω
  exact continuous_const.mul (hω.sub (continuous_stoppedProcess hω τ))

/-- Covariation of two identically restricted increments. -/
private lemma isCovariation_restricted_pair (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hC : IsCovariation 𝓕 P M N C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {ξ : Ω → ℝ}
    (hξ : Measurable[hτ.ambientSpace] ξ) :
    IsCovariation 𝓕 P (fun t ω ↦ ξ ω * (M t ω - stoppedProcess M τ t ω))
      (fun t ω ↦ ξ ω * (N t ω - stoppedProcess N τ t ω))
      (fun t ω ↦ ξ ω * ((fun s ω ↦ ξ ω * (C s ω - stoppedProcess C τ s ω)) t ω -
        stoppedProcess (fun s ω ↦ ξ ω * (C s ω - stoppedProcess C τ s ω)) τ t ω)) := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω * (N t ω - stoppedProcess N τ t ω)
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω * (C t ω - stoppedProcess C τ t ω)
  have hL : IsContinuousLocalMartingale 𝓕 P L :=
    isContinuousLocalMartingale_mul_sub_stoppedProcess h𝓕 hN hτ hξ
  have hNL : IsCovariation 𝓕 P M L D := by
    have h := isCovariation_mul_sub_stoppedProcess h𝓕 hN hM (isCovariation_comm.mp hC) hτ hξ
    exact isCovariation_comm.mp h
  exact isCovariation_mul_sub_stoppedProcess h𝓕 hM hL hNL hτ hξ

end RestrictedIncrements

section SemimartingaleConversions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

end SemimartingaleConversions

section PathIntegralAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

end PathIntegralAlgebra

section IntegralIsotropy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

/-- If `F - F₀` is the complex integral of `W` against an isotropic complex local martingale,
then `F` is isotropic with rate `|W|²` times the original rate. -/
private lemma isComplexIsotropicWithRate_of_isComplexIntegral [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Z W F J : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C)
    (hWre : Adapted 𝓕 fun t ω ↦ (W t ω).re) (hWim : Adapted 𝓕 fun t ω ↦ (W t ω).im)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hFad : Adapted 𝓕 F)
    (hJ : IsComplexIntegral 𝓕 P Z W J)
    (hF : Indistinguishable P F (fun t ω ↦ F 0 ω + J t ω)) :
    IsComplexIsotropicWithRate 𝓕 P F (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) := by
  have hZre_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hZim_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  let a : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).re
  let b : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).im
  have ha_c : ∀ᵐ ω ∂P, Continuous fun t ↦ a t ω := hWc.mono fun _ hω ↦ Complex.continuous_re.comp hω
  have hb_c : ∀ᵐ ω ∂P, Continuous fun t ↦ b t ω := hWc.mono fun _ hω ↦ Complex.continuous_im.comp hω
  obtain ⟨a', ha'prog, ha'c, haa'⟩ := exists_continuous_version_of_adapted_continuous h𝓕 hWre ha_c
  obtain ⟨b', hb'prog, hb'c, hbb'⟩ := exists_continuous_version_of_adapted_continuous h𝓕 hWim hb_c
  have hMa' : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) a' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZre_clm ha'prog ha'c
  have hMb' : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) b' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZim_clm hb'prog hb'c
  have hMa'_im : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) a' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZim_clm ha'prog ha'c
  have hMb'_re : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) b' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZre_clm hb'prog hb'c
  obtain ⟨I₁, hI₁, -⟩ := exists_isStochasticIntegral h𝓕 hZre_clm hMa'
  obtain ⟨I₂, hI₂, -⟩ := exists_isStochasticIntegral h𝓕 hZim_clm hMb'
  obtain ⟨I₃, hI₃, -⟩ := exists_isStochasticIntegral h𝓕 hZim_clm hMa'_im
  obtain ⟨I₄, hI₄, -⟩ := exists_isStochasticIntegral h𝓕 hZre_clm hMb'_re
  have hI₁_sm : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) a I₁ :=
    isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZre_clm hI₁ haa' ha'prog
  have hI₂_sm : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) b I₂ :=
    isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZim_clm hI₂ hbb' hb'prog
  have hI₃_sm : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) a I₃ :=
    isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZim_clm hI₃ haa' ha'prog
  have hI₄_sm : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) b I₄ :=
    isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZre_clm hI₄ hbb' hb'prog
  let K : ℝ≥0 → Ω → ℂ := fun t ω ↦ ((I₁ t ω - I₂ t ω : ℝ) : ℂ) +
    ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I
  have hK : IsComplexIntegral 𝓕 P Z W K :=
    ⟨I₁, I₂, I₃, I₄, hI₁_sm, hI₂_sm, hI₃_sm, hI₄_sm, Indistinguishable.refl P K⟩
  have hJK : Indistinguishable P J K := (exists_isComplexIntegral_and_unique h𝓕).2 J K hJ hK |>.1
  have hmain : Indistinguishable P F (fun t ω ↦ F 0 ω + K t ω) := by
    filter_upwards [hF, hJK] with ω hFω hJKω t
    rw [hFω t, hJKω t]
  let FZ : ℝ≥0 → Ω → ℂ := fun t ω ↦ F t ω
  let J₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ I₁ t ω - I₂ t ω
  let J₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ I₃ t ω + I₄ t ω
  have hZre_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hZim_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  have hFZ_re_ind : Indistinguishable P (fun t ω ↦ (FZ t ω).re)
      (fun t ω ↦ (F 0 ω).re + J₁ t ω) := by
    filter_upwards [hmain] with ω hω t
    change (F t ω).re = (F 0 ω).re + J₁ t ω
    rw [hω t]
    simp [K, J₁, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
  have hFZ_im_ind : Indistinguishable P (fun t ω ↦ (FZ t ω).im)
      (fun t ω ↦ (F 0 ω).im + J₂ t ω) := by
    filter_upwards [hmain] with ω hω t
    change (F t ω).im = (F 0 ω).im + J₂ t ω
    rw [hω t]
    simp [K, J₂, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
  have hJ₁_clm : IsContinuousLocalMartingale 𝓕 P J₁ := by
    have h := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕
      hI₁.isContinuousLocalMartingale
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul hI₂.isContinuousLocalMartingale (-1))
    refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h ?_
    filter_upwards with ω t
    simp [J₁]
    ring
  have hJ₂_clm : IsContinuousLocalMartingale 𝓕 P J₂ :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕
      hI₃.isContinuousLocalMartingale hI₄.isContinuousLocalMartingale
  have hFZ_ad : Adapted 𝓕 FZ := by simpa [FZ] using hFad
  have hc_re_meas : Measurable[𝓕 0] (fun ω ↦ (F 0 ω).re) :=
    Complex.measurable_re.comp (hFZ_ad 0)
  have hc_im_meas : Measurable[𝓕 0] (fun ω ↦ (F 0 ω).im) :=
    Complex.measurable_im.comp (hFZ_ad 0)
  have hc_re_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (F 0 ω).re) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) hc_re_meas).1
  have hc_im_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (F 0 ω).im) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) hc_im_meas).1
  have hFZ_re_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (FZ t ω).re) := by
    have hsum := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hc_re_clm hJ₁_clm
    exact Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hsum hFZ_re_ind.symm
  have hFZ_im_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (FZ t ω).im) := by
    have hsum := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hc_im_clm hJ₂_clm
    exact Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hsum hFZ_im_ind.symm
  have hsub_re : Indistinguishable P (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re) J₁ := by
    filter_upwards [hFZ_re_ind] with ω hω t
    rw [hω t]
    ring
  have hsub_im : Indistinguishable P (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im) J₂ := by
    filter_upwards [hFZ_im_ind] with ω hω t
    rw [hω t]
    ring
  have hI₁_clm := hI₁.isContinuousLocalMartingale
  have hI₂_clm := hI₂.isContinuousLocalMartingale
  have hI₃_clm := hI₃.isContinuousLocalMartingale
  have hI₄_clm := hI₄.isContinuousLocalMartingale
  have h11 : IsCovariation 𝓕 P I₁ I₁ (finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₁ hI₁ hZ.isCovariation_re
  have h22 : IsCovariation 𝓕 P I₂ I₂ (finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₂ hI₂ hZ.isCovariation_im
  have h12_fv : IsCovariation 𝓕 P I₁ I₂
      (finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) (fun _ _ ↦ (0 : ℝ))) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₁ hI₂ hZ.isCovariation_re_im
  have h12 : IsCovariation 𝓕 P I₁ I₂ (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_congr_finiteVariationIntegral_zero h𝓕 h12_fv
  have h21 : IsCovariation 𝓕 P I₂ I₁ (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_comm.mpr h12
  have h33 : IsCovariation 𝓕 P I₃ I₃ (finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₃ hI₃ hZ.isCovariation_im
  have h44 : IsCovariation 𝓕 P I₄ I₄ (finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₄ hI₄ hZ.isCovariation_re
  have h34_fv : IsCovariation 𝓕 P I₃ I₄
      (finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) (fun _ _ ↦ (0 : ℝ))) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₃ hI₄
      (Kallenberg.Internal.StochasticCalculus.isCovariation_comm.mpr hZ.isCovariation_re_im)
  have h34 : IsCovariation 𝓕 P I₃ I₄ (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_congr_finiteVariationIntegral_zero h𝓕 h34_fv
  have h43 : IsCovariation 𝓕 P I₄ I₃ (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_comm.mpr h34
  have h13_fv : IsCovariation 𝓕 P I₁ I₃
      (finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) (fun _ _ ↦ (0 : ℝ))) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₁ hI₃ hZ.isCovariation_re_im
  have h13 : IsCovariation 𝓕 P I₁ I₃ (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_congr_finiteVariationIntegral_zero h𝓕 h13_fv
  have h14 : IsCovariation 𝓕 P I₁ I₄ (finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₁ hI₄ hZ.isCovariation_re
  have h23 : IsCovariation 𝓕 P I₂ I₃ (finiteVariationIntegral (fun t ω ↦ b' t ω * a' t ω) C) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₂ hI₃ hZ.isCovariation_im
  have h24_fv : IsCovariation 𝓕 P I₂ I₄
      (finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) (fun _ _ ↦ (0 : ℝ))) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI₂ hI₄
      (Kallenberg.Internal.StochasticCalculus.isCovariation_comm.mpr hZ.isCovariation_re_im)
  have h24 : IsCovariation 𝓕 P I₂ I₄ (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_congr_finiteVariationIntegral_zero h𝓕 h24_fv
  have hnorm_ind : Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω + b' t ω * b' t ω) C)
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) := by
    filter_upwards [haa', hbb'] with ω haω hbω t
    simp only [finiteVariationIntegral]
    apply Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (fun s ↦ C s ω)
    intro s _ _
    rw [← haω s, ← hbω s, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hcomb_ab : Indistinguishable P
      (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C t ω +
        finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C t ω)
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) := by
    have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ a' t ω * a' t ω :=
      .of_forall fun ω ↦ (ha'c ω).mul (ha'c ω)
    have hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ b' t ω * b' t ω :=
      .of_forall fun ω ↦ (hb'c ω).mul (hb'c ω)
    have hadd := finiteVariationIntegral_add_of_isCovariation
      (X := fun t ω ↦ (Z t ω).re) (Y := fun t ω ↦ (Z t ω).re) (C := C)
      (V := fun t ω ↦ a' t ω * a' t ω) (W := fun t ω ↦ b' t ω * b' t ω)
      hZ.isCovariation_re hVc hWc
    exact hadd.trans hnorm_ind
  have hJ₁₁raw := isCovariation_bilinear h𝓕 hI₁_clm hI₂_clm hI₁_clm hI₂_clm
    h11 h12 h21 h22 (1 : ℝ) (-1) (1 : ℝ) (-1)
  have hJ₁₁ : IsCovariation 𝓕 P J₁ J₁
      (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C t ω +
        finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C t ω) := by
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁₁raw ?_ ?_ ?_
    · filter_upwards with ω t; simp [J₁]; ring
    · filter_upwards with ω t; simp [J₁]; ring
    · filter_upwards with ω t; ring
  have hJ₁_cov : IsCovariation 𝓕 P J₁ J₁
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁₁ (Indistinguishable.refl P J₁)
      (Indistinguishable.refl P J₁) hcomb_ab
  have hJ₂₂raw := isCovariation_bilinear h𝓕 hI₃_clm hI₄_clm hI₃_clm hI₄_clm
    h33 h34 h43 h44 (1 : ℝ) 1 (1 : ℝ) 1
  have hJ₂₂ : IsCovariation 𝓕 P J₂ J₂
      (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C t ω +
        finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C t ω) := by
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₂₂raw ?_ ?_ ?_
    · filter_upwards with ω t; simp [J₂]
    · filter_upwards with ω t; simp [J₂]
    · filter_upwards with ω t; ring
  have hJ₂_cov : IsCovariation 𝓕 P J₂ J₂
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₂₂ (Indistinguishable.refl P J₂)
      (Indistinguishable.refl P J₂) hcomb_ab
  have hJ₁₂raw := isCovariation_bilinear h𝓕 hI₁_clm hI₂_clm hI₃_clm hI₄_clm
    h13 h14 h23 h24 (1 : ℝ) (-1) (1 : ℝ) 1
  have hJ₁₂_zero : Indistinguishable P
      (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) C t ω -
        finiteVariationIntegral (fun t ω ↦ b' t ω * a' t ω) C t ω) (fun _ _ ↦ (0 : ℝ)) := by
    have hsymm : Indistinguishable P
        (finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) C)
        (finiteVariationIntegral (fun t ω ↦ b' t ω * a' t ω) C) :=
      finiteVariationIntegral_congr_fun fun t ω ↦ mul_comm (a' t ω) (b' t ω)
    filter_upwards [hsymm] with ω hω t
    rw [hω t, sub_self]
  have hJ₁₂ : IsCovariation 𝓕 P J₁ J₂ (fun _ _ ↦ (0 : ℝ)) := by
    have hJ₁₂' : IsCovariation 𝓕 P J₁ J₂
        (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * b' t ω) C t ω -
          finiteVariationIntegral (fun t ω ↦ b' t ω * a' t ω) C t ω) := by
      refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁₂raw ?_ ?_ ?_
      · filter_upwards with ω t; simp [J₁]; ring
      · filter_upwards with ω t; simp [J₂]
      · filter_upwards with ω t; ring
    exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁₂' (Indistinguishable.refl P J₁)
      (Indistinguishable.refl P J₂) hJ₁₂_zero
  have hFZ_re_cov : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).re) (fun t ω ↦ (FZ t ω).re)
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) := by
    have h2 : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re)
        (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re)
        (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁_cov hsub_re.symm hsub_re.symm
        (Indistinguishable.refl P _)
    exact (Kallenberg.Internal.StochasticCalculus.isCovariation_sub_initial_iff h𝓕 hFZ_re_clm hFZ_re_clm).2.mpr h2
  have hFZ_im_cov : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).im) (fun t ω ↦ (FZ t ω).im)
      (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) := by
    have h2 : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im)
        (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im)
        (finiteVariationIntegral (fun t ω ↦ ‖W t ω‖ ^ 2) C) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₂_cov hsub_im.symm hsub_im.symm
        (Indistinguishable.refl P _)
    exact (Kallenberg.Internal.StochasticCalculus.isCovariation_sub_initial_iff h𝓕 hFZ_im_clm hFZ_im_clm).2.mpr h2
  have hFZ_re_im_cov : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).re) (fun t ω ↦ (FZ t ω).im)
      (fun _ _ ↦ (0 : ℝ)) := by
    have h2 : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re)
        (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im) (fun _ _ ↦ (0 : ℝ)) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁₂ hsub_re.symm hsub_im.symm
        (Indistinguishable.refl P _)
    exact (Kallenberg.Internal.StochasticCalculus.isCovariation_sub_initial_iff h𝓕 hFZ_re_clm hFZ_im_clm).2.mpr h2
  have hFZ_strong : StronglyAdapted 𝓕 FZ := by
    intro t
    have hre : Measurable[𝓕 t] (fun ω ↦ (FZ t ω).re) := (hFZ_re_clm.stronglyAdapted t).measurable
    have him : Measurable[𝓕 t] (fun ω ↦ (FZ t ω).im) := (hFZ_im_clm.stronglyAdapted t).measurable
    have hpair : Measurable[𝓕 t] (fun ω ↦ ((FZ t ω).re, (FZ t ω).im)) := hre.prodMk him
    have hcont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    have hmeas : Measurable[𝓕 t] (fun ω ↦ (FZ t ω).re + (FZ t ω).im * Complex.I) :=
      hcont.measurable.comp hpair
    have hEq : (fun ω ↦ (FZ t ω).re + (FZ t ω).im * Complex.I) = FZ t := by
      funext ω
      exact Complex.re_add_im (FZ t ω)
    rw [hEq] at hmeas
    exact hmeas.stronglyMeasurable
  have hFZ_clm : IsContinuousLocalMartingale 𝓕 P FZ :=
    isContinuousLocalMartingale_of_re_im h𝓕 hFZ_strong hFZ_re_clm hFZ_im_clm
  exact ⟨hFZ_clm, hFZ_re_cov, hFZ_im_cov, hFZ_re_im_cov⟩

end IntegralIsotropy

section AnalyticBranches

variable {R : Type*} [TopologicalSpace R] {π f f' : R → ℂ}

/-- A function with analytic branches is continuous when its projection is continuous. -/
private lemma continuous_of_hasAnalyticBranches (hπ : Continuous π)
    (hf : Complex.HasAnalyticBranches π f f') : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, hlocal⟩ := hf x
  exact (hg.continuousAt.comp hπ.continuousAt).congr_of_eventuallyEq
    (hlocal.mono fun y hy ↦ hy.1)

/-- The derivative of a function with analytic branches is continuous when its projection is
continuous. -/
private lemma continuous_deriv_of_hasAnalyticBranches (hπ : Continuous π)
    (hf : Complex.HasAnalyticBranches π f f') : Continuous f' := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, hlocal⟩ := hf x
  have hg' : AnalyticAt ℂ (deriv g) (π x) := hg.deriv
  exact (hg'.continuousAt.comp hπ.continuousAt).congr_of_eventuallyEq
    (hlocal.mono fun y hy ↦ hy.2)

end AnalyticBranches

section FlatIntegrals

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A path integral does not change on an interval where the integrand vanishes. -/
private lemma pathIntegral_eq_of_eq_zero {v x : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hv : ∀ u, s < u → u ≤ t → v u = 0) : pathIntegral v x t = pathIntegral v x s := by
  have key (μ : Measure ℝ≥0) : ∫ u in Set.Ioc 0 t, v u ∂μ = ∫ u in Set.Ioc 0 s, v u ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Set.Ioc_subset_Ioc_right hst)
      fun u hu ↦ hv u (not_le.1 fun h ↦ hu.2 ⟨hu.1.1, h⟩) hu.1.2
  simp only [pathIntegral, key]

/-- For a fixed time `c`, almost surely, a stochastic integral keeps its value at `c` as long as its
continuous integrand vanishes. -/
private lemma ae_integral_eq_of_integrand_eq_zero_from (h𝓕 : 𝓕.IsCompleteFor P) {M V K : ℝ≥0 → Ω → ℝ}
    (hK : IsStochasticIntegral 𝓕 P M V K) (hVc : ∀ ω, Continuous fun t ↦ V t ω) (c : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, c ≤ t → (∀ u, c ≤ u → u ≤ t → V u ω = 0) → K t ω = K c ω := by
  let A : Set (ℝ≥0 × Ω) := {p | c ≤ p.1 ∧ V p.1 p.2 ≠ 0}
  let T : Ω → WithTop ℝ≥0 := debut A
  let σ : Ω → WithTop ℝ≥0 := fun _ ↦ (c : WithTop ℝ≥0)
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 c
  have hprog : IsProgressive 𝓕 fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
    intro t0
    have hV : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)] (fun p : Set.Iic t0 × Ω ↦ V p.1 p.2) :=
      hK.integrand.isStronglyProgressive.isProgressive t0
    have hA1 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)] {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hA2 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)] {p : Set.Iic t0 × Ω | V p.1 p.2 ≠ 0} :=
      (hV (measurableSet_singleton 0)).compl
    have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        (fun p : Set.Iic t0 × Ω ↦ if c ≤ (p.1 : ℝ≥0) ∧ V p.1 p.2 ≠ 0 then (1 : ℝ) else 0) :=
      Measurable.ite (hA1.inter hA2) measurable_const measurable_const
    convert hmeas using 1
    ext p
    by_cases hp : c ≤ (p.1 : ℝ≥0) ∧ V p.1 p.2 ≠ 0 <;> simp [A, Set.indicator, hp]
  have hT : IsStoppingTime 𝓕 T := Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 hprog
  have hcT (ω : Ω) : (c : WithTop ℝ≥0) ≤ T ω :=
    le_sInf (by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.2 ht.1)
  have hvan (ω : Ω) (u : ℝ≥0) (hcu : c < u) (huT : (u : WithTop ℝ≥0) ≤ T ω) : V u ω = 0 := by
    have hclosed : IsClosed {r | V r ω = 0} := isClosed_eq (hVc ω) continuous_const
    have hsub : Set.Ico c u ⊆ {r | V r ω = 0} := by
      intro r hr
      by_contra hne
      have hle : T ω ≤ (r : WithTop ℝ≥0) := sInf_le ⟨r, ⟨hr.1, hne⟩, rfl⟩
      exact absurd (huT.trans hle) (not_le.2 (WithTop.coe_lt_coe.2 hr.2))
    have h := closure_minimal hsub hclosed
    rw [closure_Ico hcu.ne] at h
    exact h ⟨hcu.le, le_rfl⟩
  have hKm := hK.isContinuousLocalMartingale
  have hKK := isCovariation_isStochasticIntegral h𝓕 hK hK (isCovariation_covariation h𝓕 hK.integrator hK.integrator).1
  have hKT : IsContinuousLocalMartingale 𝓕 P (stoppedProcess K T) := isContinuousLocalMartingale_stoppedProcess h𝓕 hKm hT
  have hKKT := (isCovariation_stoppedProcess h𝓕 hKm hKm hKK hT).2
  let R := stoppedProcess (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M)) T
  have hone : Measurable[hσ.ambientSpace] fun _ : Ω ↦ (1 : ℝ) := measurable_const
  have hstop (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (hct : c ≤ t) : stoppedProcess X σ t ω = X c ω := by
    rw [stoppedProcess_eq_of_ge (τ := σ) (WithTop.coe_le_coe.2 hct),
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hR : (fun t ω ↦ (fun _ : Ω ↦ (1 : ℝ)) ω * (R t ω - stoppedProcess R σ t ω)) = fun _ _ ↦ 0 := by
    funext t ω
    rcases le_total t c with htc | hct
    · rw [stoppedProcess_eq_of_le (τ := σ) (WithTop.coe_le_coe.2 htc)]
      simp
    · rw [hstop R t ω hct]
      have hb : (((min (t : WithTop ℝ≥0) (T ω)).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (T ω) :=
        coe_untopA_min t (T ω)
      have hcb : c ≤ (min (t : WithTop ℝ≥0) (T ω)).untopA := by
        rw [← WithTop.coe_le_coe, hb]
        exact le_min (WithTop.coe_le_coe.2 hct) (hcT ω)
      have h1 : R c ω = finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M) c ω :=
        stoppedProcess_eq_of_le (hcT ω)
      have h2 : R t ω = finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (covariation 𝓕 P M M) c ω := by
        change pathIntegral _ _ (min (t : WithTop ℝ≥0) (T ω)).untopA = pathIntegral _ _ c
        refine pathIntegral_eq_of_eq_zero hcb fun u hcu hub ↦ ?_
        have huT : (u : WithTop ℝ≥0) ≤ T ω := (WithTop.coe_le_coe.2 hub).trans (hb.le.trans (min_le_right _ _))
        simp [hvan ω u hcu huT]
      rw [h1, h2]
      simp
  have hLL := isCovariation_restricted_pair h𝓕 hKT hKT hKKT hσ hone
  have hLL0 : IsCovariation 𝓕 P
      (fun t ω ↦ (fun _ : Ω ↦ (1 : ℝ)) ω * (stoppedProcess K T t ω - stoppedProcess (stoppedProcess K T) σ t ω))
      (fun t ω ↦ (fun _ : Ω ↦ (1 : ℝ)) ω * (stoppedProcess K T t ω - stoppedProcess (stoppedProcess K T) σ t ω))
      fun _ _ ↦ 0 := by
    refine IsCovariation.congr h𝓕 hLL (Indistinguishable.refl P _) (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_)
    change (1 : ℝ) * ((fun t ω ↦ (fun _ : Ω ↦ (1 : ℝ)) ω * (R t ω - stoppedProcess R σ t ω)) t ω -
      stoppedProcess (fun t ω ↦ (fun _ : Ω ↦ (1 : ℝ)) ω * (R t ω - stoppedProcess R σ t ω)) σ t ω) = 0
    rw [hR]
    simp [stoppedProcess]
  have hL := isContinuousLocalMartingale_mul_sub_stoppedProcess h𝓕 hKT hσ hone
  have hzero := indistinguishable_zero_of_isCovariation_zero h𝓕 hL
    (.of_forall fun ω ↦ by simp [stoppedProcess_zero_time]) hLL0
  filter_upwards [hzero] with ω hω t hct hV
  have htT : (t : WithTop ℝ≥0) ≤ T ω := by
    refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    refine WithTop.coe_le_coe.2 (le_of_not_gt fun hrt ↦ hr.2 (hV r hr.1 hrt.le))
  have h := hω t
  simp only [one_mul] at h
  rw [hstop _ t ω hct, stoppedProcess_eq_of_le htT, stoppedProcess_eq_of_le (hcT ω)] at h
  exact sub_eq_zero.1 h

/-- Almost surely, a stochastic integral is constant on every interval where its continuous
integrand vanishes. -/
private lemma ae_integral_eq_of_integrand_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {M V K : ℝ≥0 → Ω → ℝ}
    (hK : IsStochasticIntegral 𝓕 P M V K) (hVc : ∀ ω, Continuous fun t ↦ V t ω) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (∀ u, s ≤ u → u ≤ t → V u ω = 0) → K t ω = K s ω := by
  have hrat := ae_all_iff.2 fun q : ℚ ↦ ae_integral_eq_of_integrand_eq_zero_from h𝓕 hK hVc (Real.toNNReal q)
  filter_upwards [hrat, hK.isContinuousLocalMartingale.continuous] with ω hω hKc s t hst hV
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  have hsub : Set.Ioo s t ⊆ {r | K r ω = K t ω} := by
    intro r hr
    obtain ⟨q, -, hsq, hqr⟩ := (NNReal.lt_iff_exists_rat_btwn s r).1 hr.1
    have h1 := hω q r hqr.le fun u hqu hur ↦ hV u (hsq.le.trans hqu) (hur.trans hr.2.le)
    have h2 := hω q t (hqr.le.trans hr.2.le) fun u hqu hut ↦ hV u (hsq.le.trans hqu) hut
    exact h1.trans h2.symm
  have h := closure_minimal hsub (isClosed_eq hKc continuous_const)
  rw [closure_Ioo hlt.ne] at h
  exact (h ⟨le_rfl, hst⟩).symm

end FlatIntegrals

section PlanarExtension

/-- The planar coordinates of a complex number. -/
private def planarCoord (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- The planar coordinates are continuous. -/
private lemma continuous_planarCoord : Continuous planarCoord := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- The planar coordinates of `z` determine `z`. -/
private lemma complexOfFin2_planarCoord (z : ℂ) : complexOfFin2ContinuousLinearMap (planarCoord z) = z := by
  rw [complexOfFin2ContinuousLinearMap_apply]
  exact Complex.re_add_im z

/-- Near `z`, the real part of a function analytic at `z` is the restriction of a function of class
`C²` on the whole plane. Its partial derivatives are given by the complex derivative, and its
Laplacian vanishes near `z`. -/
private lemma exists_contDiff_planar_extension {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    ∃ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 u ∧ ∀ᶠ w in 𝓝 z, u (planarCoord w) = (g w).re ∧
      partialDeriv 0 u (planarCoord w) = (deriv g w).re ∧ partialDeriv 1 u (planarCoord w) = -(deriv g w).im ∧
      partialDeriv 0 (partialDeriv 0 u) (planarCoord w) + partialDeriv 1 (partialDeriv 1 u) (planarCoord w) = 0 := by
  obtain ⟨r, hr, hgr⟩ := hg.exists_ball_analyticOnNhd
  have hD : IsOpen (complexOfFin2ContinuousLinearMap ⁻¹' Metric.ball z r) :=
    Metric.isOpen_ball.preimage complexOfFin2ContinuousLinearMap.continuous
  have hz : planarCoord z ∈ complexOfFin2ContinuousLinearMap ⁻¹' Metric.ball z r := by
    rw [Set.mem_preimage, complexOfFin2_planarCoord]
    exact Metric.mem_ball_self hr
  obtain ⟨u, hu, -, hev⟩ := exists_contDiff_eqOn_nhds_compact hD (contDiffOn_two_re_comp Metric.isOpen_ball hgr)
    isCompact_singleton (Set.singleton_subset_iff.2 hz)
  rw [nhdsSet_singleton] at hev
  refine ⟨u, hu, ?_⟩
  have hev' := continuous_planarCoord.continuousAt.eventually hev.eventually_nhds
  filter_upwards [hev', Metric.ball_mem_nhds z hr] with w hw hwr
  have hwD : planarCoord w ∈ complexOfFin2ContinuousLinearMap ⁻¹' Metric.ball z r := by
    rwa [Set.mem_preimage, complexOfFin2_planarCoord]
  have hdiff : DifferentiableAt ℂ g (complexOfFin2ContinuousLinearMap (planarCoord w)) := (hgr _ hwD).differentiableAt
  have hw' : u =ᶠ[𝓝ˢ {planarCoord w}] fun p ↦ (g (complexOfFin2ContinuousLinearMap p)).re := by
    rw [nhdsSet_singleton]
    exact hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hw.self_of_nhds
    rwa [complexOfFin2_planarCoord] at h
  · rw [partialDeriv_eq_of_eventuallyEq 0 hw, partialDeriv_zero_re_comp hdiff, complexOfFin2_planarCoord]
  · rw [partialDeriv_eq_of_eventuallyEq 1 hw, partialDeriv_one_re_comp hdiff, complexOfFin2_planarCoord]
  · rw [partialDeriv_partialDeriv_eq_of_eventuallyEq 0 0 hw' rfl, partialDeriv_partialDeriv_eq_of_eventuallyEq 1 1 hw' rfl,
      partialDeriv_zero_partialDeriv_zero_re_comp hD hgr hwD, partialDeriv_one_partialDeriv_one_re_comp hD hgr hwD]
    ring

/-- A partial derivative of a function of class `C²` is of class `C¹`. -/
private lemma contDiff_partialDeriv {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 2) :
    ContDiff ℝ 1 (partialDeriv i u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The second partial derivatives of a function of class `C²` are continuous. -/
private lemma continuous_partialDeriv_partialDeriv {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (i j : Fin 2) :
    Continuous (partialDeriv i (partialDeriv j u)) :=
  ((contDiff_partialDeriv hu j).continuous_fderiv (by norm_num)).clm_apply continuous_const

end PlanarExtension

section BranchIdentity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Let `u` be of class `C²` on the plane. Almost surely, on every interval where `∂₀ u (Z) = a`,
`∂₁ u (Z) = -b` and `Δ u (Z) = 0`, the increments of `u (Z)` are those of
`∫ a d(Re Z) - ∫ b d(Im Z)`. -/
private lemma ae_increment_eq_of_partialDeriv_eq (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {a b I J : ℝ≥0 → Ω → ℝ}
    (hac : ∀ ω, Continuous fun t ↦ a t ω) (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (hI : IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) a I)
    (hJ : IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) b J) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      (∀ r, s ≤ r → r ≤ t → partialDeriv 0 u (planarCoord (Z r ω)) = a r ω ∧
        partialDeriv 1 u (planarCoord (Z r ω)) = -b r ω ∧
        partialDeriv 0 (partialDeriv 0 u) (planarCoord (Z r ω)) +
          partialDeriv 1 (partialDeriv 1 u) (planarCoord (Z r ω)) = 0) →
      u (planarCoord (Z t ω)) - u (planarCoord (Z s ω)) = (I t ω - I s ω) - (J t ω - J s ω) := by
  have hZad (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ planarCoord (Z t ω) :=
    continuous_planarCoord.measurable.comp (hZ.isContinuousLocalMartingale.stronglyAdapted t).measurable
  have hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ planarCoord (Z t ω) :=
    hZ.isContinuousLocalMartingale.continuous.mono fun _ h ↦ continuous_planarCoord.comp h
  have hpd (i : Fin 2) : ∃ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧ (∀ ω, Continuous fun t ↦ V t ω) ∧
      Indistinguishable P (fun t ω ↦ partialDeriv i u (planarCoord (Z t ω))) V :=
    exists_continuous_version_of_adapted_continuous h𝓕
      (fun t ↦ (contDiff_partialDeriv hu i).continuous.measurable.comp (hZad t))
      (hZc.mono fun _ h ↦ (contDiff_partialDeriv hu i).continuous.comp h)
  obtain ⟨V₀, hV₀p, hV₀c, hV₀⟩ := hpd 0
  obtain ⟨V₁, hV₁p, hV₁c, hV₁⟩ := hpd 1
  obtain ⟨N₀, hN₀, -⟩ := exists_isStochasticIntegral h𝓕 hI.integrator
    (isMartingaleIntegrand_of_continuous_paths h𝓕 hI.integrator hV₀p hV₀c)
  obtain ⟨N₁, hN₁, -⟩ := exists_isStochasticIntegral h𝓕 hJ.integrator
    (isMartingaleIntegrand_of_continuous_paths h𝓕 hJ.integrator hV₁p hV₁c)
  have hX : IsVectorContinuousSemimartingale 𝓕 P fun t ω ↦ planarCoord (Z t ω) := by
    intro i
    fin_cases i
    · exact ⟨_, _, isContinuousSemimartingaleDecomposition_self hI.integrator⟩
    · exact ⟨_, _, isContinuousSemimartingaleDecomposition_self hJ.integrator⟩
  have hito := ito_formula h𝓕 hX hu (I := ![N₀, N₁]) (C := ![![C, fun _ _ ↦ 0], ![fun _ _ ↦ 0, C]])
    (by
      intro i
      fin_cases i
      · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hI.integrator hN₀ hV₀ hV₀p
      · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hJ.integrator hN₁ hV₁ hV₁p)
    (by
      intro i j
      fin_cases i <;> fin_cases j
      · exact isSemimartingaleCovariation_of_isCovariation hI.integrator hI.integrator hZ.isCovariation_re
      · exact isSemimartingaleCovariation_of_isCovariation hI.integrator hJ.integrator hZ.isCovariation_re_im
      · exact isSemimartingaleCovariation_of_isCovariation hJ.integrator hI.integrator
          (isCovariation_comm.1 hZ.isCovariation_re_im)
      · exact isSemimartingaleCovariation_of_isCovariation hJ.integrator hJ.integrator hZ.isCovariation_im)
  have hflat₀ := ae_integral_eq_of_integrand_eq_zero h𝓕 (isStochasticIntegral_linear_integrand h𝓕 hN₀ hI 1 (-1))
    fun ω ↦ (continuous_const.mul (hV₀c ω)).add (continuous_const.mul (hac ω))
  have hflat₁ := ae_integral_eq_of_integrand_eq_zero h𝓕 (isStochasticIntegral_linear_integrand h𝓕 hN₁ hJ 1 1)
    fun ω ↦ (continuous_const.mul (hV₁c ω)).add (continuous_const.mul (hbc ω))
  filter_upwards [hito, hflat₀, hflat₁, hV₀, hV₁, hZc, hZ.isCovariation_re.continuous,
    hZ.isCovariation_re.hasLocallyFiniteVariation] with ω hito h₀ h₁ hV₀ hV₁ hZc hCc hCvar s t hst hr
  have e₀ := h₀ s t hst fun r hsr hrt ↦ by
    have h1 := (hr r hsr hrt).1
    rw [hV₀ r] at h1
    rw [h1]
    ring
  have e₁ := h₁ s t hst fun r hsr hrt ↦ by
    have h1 := (hr r hsr hrt).2.1
    rw [hV₁ r] at h1
    rw [h1]
    ring
  have hsum (r : ℝ≥0) : u (planarCoord (Z r ω)) = u (planarCoord (Z 0 ω)) + (N₀ r ω + N₁ r ω) + 1 / 2 *
      pathIntegral (fun v ↦ partialDeriv 0 (partialDeriv 0 u) (planarCoord (Z v ω)) +
        partialDeriv 1 (partialDeriv 1 u) (planarCoord (Z v ω))) (fun v ↦ C v ω) r := by
    rw [pathIntegral_add (v := fun v ↦ partialDeriv 0 (partialDeriv 0 u) (planarCoord (Z v ω)))
      (w := fun v ↦ partialDeriv 1 (partialDeriv 1 u) (planarCoord (Z v ω))) hCvar hCc.isRightContinuous
      (integrableOn_pathVariationMeasure_of_continuous_of_locallyBoundedVariation hCvar hCc
        ((continuous_partialDeriv_partialDeriv hu 0 0).comp hZc))
      (integrableOn_pathVariationMeasure_of_continuous_of_locallyBoundedVariation hCvar hCc
        ((continuous_partialDeriv_partialDeriv hu 1 1).comp hZc))]
    have h := hito r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, finiteVariationIntegral_zero_right,
      add_zero, zero_add] at h
    exact h
  have e₂ := pathIntegral_eq_of_eq_zero (x := fun v ↦ C v ω) hst fun r hsr hrt ↦ (hr r hsr.le hrt).2.2
  rw [hsum t, hsum s, e₂]
  linarith

variable {R : Type*} [TopologicalSpace R] {π f f' : R → ℂ}

/-- Along a continuous evolution `Y` above `Z`, almost surely
`Re f (Y) = Re f (Y_0) + ∫ Re f' (Y) d(Re Z) - ∫ Im f' (Y) d(Im Z)`, for a multivalued analytic
function `f`. -/
private lemma ae_re_eq_of_hasAnalyticBranches [SecondCountableTopology R] (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ} (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) (hπ : Continuous π)
    (hf : Complex.HasAnalyticBranches π f f') {Y : ℝ≥0 → Ω → R} (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYZ : ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = Z t ω) {a b I J : ℝ≥0 → Ω → ℝ}
    (hac : ∀ ω, Continuous fun t ↦ a t ω) (hbc : ∀ ω, Continuous fun t ↦ b t ω)
    (ha : Indistinguishable P (fun t ω ↦ (f' (Y t ω)).re) a) (hb : Indistinguishable P (fun t ω ↦ (f' (Y t ω)).im) b)
    (hI : IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) a I)
    (hJ : IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) b J) :
    ∀ᵐ ω ∂P, ∀ t, (f (Y t ω)).re = (f (Y 0 ω)).re + (I t ω - J t ω) := by
  choose g hg hfg using hf
  choose u hu hug using fun x ↦ exists_contDiff_planar_extension (hg x)
  let U : R → Set R := fun x ↦ interior {y | (f y = g x (π y) ∧ f' y = deriv (g x) (π y)) ∧
    u x (planarCoord (π y)) = (g x (π y)).re ∧ partialDeriv 0 (u x) (planarCoord (π y)) = (deriv (g x) (π y)).re ∧
      partialDeriv 1 (u x) (planarCoord (π y)) = -(deriv (g x) (π y)).im ∧
      partialDeriv 0 (partialDeriv 0 (u x)) (planarCoord (π y)) +
        partialDeriv 1 (partialDeriv 1 (u x)) (planarCoord (π y)) = 0}
  have hU (x : R) : U x ∈ 𝓝 x :=
    interior_mem_nhds.2 ((hfg x).and (hπ.continuousAt.eventually (hug x)))
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.countable_cover_nhds hU
  have hloc := (ae_ball_iff hS).2 fun x _ ↦ ae_increment_eq_of_partialDeriv_eq h𝓕 hZ (hu x) hac hbc hI hJ
  filter_upwards [hloc, hYc, hYZ, ha, hb, hI.zero, hJ.zero] with ω hloc hYc hYZ ha hb hI0 hJ0 t
  have hconst : IsLocallyConstant fun t ↦ (f (Y t ω)).re - (I t ω - J t ω) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦ ?_
    have ht : Y t ω ∈ ⋃ x ∈ S, U x := hcover ▸ Set.mem_univ _
    simp only [Set.mem_iUnion] at ht
    obtain ⟨x, hxS, htx⟩ := ht
    obtain ⟨p, q, htpq, hpq, hsub⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hYc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds htx))
    have key (r v : ℝ≥0) (hr : r ∈ Set.Icc p q) (hv : v ∈ Set.Icc p q) (hrv : r ≤ v) :
        (f (Y v ω)).re - (I v ω - J v ω) = (f (Y r ω)).re - (I r ω - J r ω) := by
      have hval (w : ℝ≥0) (hw : w ∈ Set.Icc p q) := interior_subset (hsub hw)
      have h := hloc x hxS r v hrv fun w hrw hwv ↦ by
        obtain ⟨⟨-, h2⟩, -, h4, h5, h6⟩ := hval w ⟨hr.1.trans hrw, hwv.trans hv.2⟩
        rw [← hYZ w]
        exact ⟨by rw [h4, ← h2, ha w], by rw [h5, ← h2, hb w], h6⟩
      obtain ⟨⟨r1, -⟩, r2, -⟩ := hval r hr
      obtain ⟨⟨v1, -⟩, v2, -⟩ := hval v hv
      rw [← hYZ r, ← hYZ v, r2, v2, ← r1, ← v1] at h
      linarith
    filter_upwards [hpq] with r hr
    rcases le_total r t with hrt | htr
    · exact (key r t hr htpq hrt).symm
    · exact key t r htpq hr htr
  have h := hconst.apply_eq_of_preconnectedSpace t 0
  simp only [hI0, hJ0] at h
  linarith

/-- Multiplication by `-i` preserves multivalued analytic functions. -/
private lemma hasAnalyticBranches_neg_I_mul (hπ : Continuous π) (hf : Complex.HasAnalyticBranches π f f') :
    Complex.HasAnalyticBranches π (fun x ↦ -Complex.I * f x) fun x ↦ -Complex.I * f' x := by
  intro x
  obtain ⟨g, hg, hfg⟩ := hf x
  refine ⟨fun z ↦ -Complex.I * g z, analyticAt_const.mul hg, ?_⟩
  filter_upwards [hfg, hπ.continuousAt.eventually hg.eventually_analyticAt] with y hy hgy
  rw [deriv_const_mul _ hgy.differentiableAt]
  exact ⟨by rw [hy.1], by rw [hy.2]⟩

/-- [kallenberg2021], Theorem 19.5 (ii), for a multivalued analytic function `f`, given on a space
`R` over `ℂ` with projection `π`: let `Z` be an isotropic complex continuous local martingale with
rate `C`, and `Y` an adapted, almost surely continuous evolution in `R` above `Z`. Then `f (Y)`, a
continuous evolution of `f (Z)`, is an isotropic complex continuous local martingale, with rate
`|f' (Y)|² · C`. -/
theorem isComplexIsotropicWithRate_comp_of_hasAnalyticBranches (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {R : Type*} [TopologicalSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {π f f' : R → ℂ} (hπ : Continuous π)
    (hf : Complex.HasAnalyticBranches π f f') {Y : ℝ≥0 → Ω → R} (hY : Adapted 𝓕 Y) (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYZ : ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = Z t ω) :
    IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ f (Y t ω)) (finiteVariationIntegral (fun t ω ↦ ‖f' (Y t ω)‖ ^ 2) C) := by
  have hfc := continuous_of_hasAnalyticBranches hπ hf
  have hf'c := continuous_deriv_of_hasAnalyticBranches hπ hf
  have hre := isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have him := isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  have hWre : Adapted 𝓕 fun t ω ↦ (f' (Y t ω)).re := fun t ↦ (Complex.continuous_re.comp hf'c).measurable.comp (hY t)
  have hWim : Adapted 𝓕 fun t ω ↦ (f' (Y t ω)).im := fun t ↦ (Complex.continuous_im.comp hf'c).measurable.comp (hY t)
  have hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ f' (Y t ω) := hYc.mono fun _ h ↦ hf'c.comp h
  obtain ⟨a, hap, hac, ha⟩ := exists_continuous_version_of_adapted_continuous h𝓕 hWre
    (hWc.mono fun _ h ↦ Complex.continuous_re.comp h)
  obtain ⟨b, hbp, hbc, hb⟩ := exists_continuous_version_of_adapted_continuous h𝓕 hWim
    (hWc.mono fun _ h ↦ Complex.continuous_im.comp h)
  obtain ⟨I₁, hI₁, -⟩ := exists_isStochasticIntegral h𝓕 hre (isMartingaleIntegrand_of_continuous_paths h𝓕 hre hap hac)
  obtain ⟨I₂, hI₂, -⟩ := exists_isStochasticIntegral h𝓕 him (isMartingaleIntegrand_of_continuous_paths h𝓕 him hbp hbc)
  obtain ⟨I₃, hI₃, -⟩ := exists_isStochasticIntegral h𝓕 him (isMartingaleIntegrand_of_continuous_paths h𝓕 him hap hac)
  obtain ⟨I₄, hI₄, -⟩ := exists_isStochasticIntegral h𝓕 hre (isMartingaleIntegrand_of_continuous_paths h𝓕 hre hbp hbc)
  have hint : IsComplexIntegral 𝓕 P Z (fun t ω ↦ f' (Y t ω)) fun t ω ↦
      ((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I :=
    ⟨I₁, I₂, I₃, I₄, isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hre hI₁ ha hap,
      isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 him hI₂ hb hbp,
      isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 him hI₃ ha hap,
      isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hre hI₄ hb hbp, Indistinguishable.refl P _⟩
  refine isComplexIsotropicWithRate_of_isComplexIntegral h𝓕 hZ hWre hWim hWc (fun t ↦ hfc.measurable.comp (hY t)) hint ?_
  have hreal := ae_re_eq_of_hasAnalyticBranches h𝓕 hZ hπ hf hYc hYZ hac hbc ha hb hI₁ hI₂
  have himag := ae_re_eq_of_hasAnalyticBranches h𝓕 hZ hπ (hasAnalyticBranches_neg_I_mul hπ hf) hYc hYZ hbc
    (fun ω ↦ (continuous_const.mul (hac ω)).add (continuous_const.mul (hac ω)))
    (hb.mono fun ω h t ↦ by simpa using h t) (ha.mono fun ω h t ↦ by simpa using h t) hI₄
    (isStochasticIntegral_linear_integrand h𝓕 hI₃ hI₃ (-1) 0)
  filter_upwards [hreal, himag] with ω h1 h2 t
  have h2' := h2 t
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg,
    add_zero] at h2'
  apply Complex.ext
  · simpa using h1 t
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith

end BranchIdentity

end Kallenberg.Internal.BrownianCalculus
