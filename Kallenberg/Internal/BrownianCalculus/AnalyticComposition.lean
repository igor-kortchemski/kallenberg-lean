/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.ContinuousVersions
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.ComplexSemimartingaleCalculus
public import Kallenberg.Internal.BrownianCalculus.ComplexMartingales
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation

/-! # Auxiliary results: analytic functions of an isotropic complex local martingale

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

section ComplexLocalMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

end ComplexLocalMartingales

section AnalyticProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The derivative of a function composed with an adapted complex process is adapted. -/
private lemma adapted_deriv_comp {Z : ℝ≥0 → Ω → ℂ} (hZad : Adapted 𝓕 Z) (g : ℂ → ℂ) :
    Adapted 𝓕 fun t ω ↦ deriv g (Z t ω) := by
  intro t
  exact (measurable_deriv g).comp (hZad t)

/-- For an analytic function `g` on `D`, `g (Z)` has almost surely continuous paths if `Z` does and
stays in `D`. -/
private lemma continuous_comp_of_analyticOnNhd {D : Set ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g D)
    {Z : ℝ≥0 → Ω → ℂ} (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω)
    (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ g (Z t ω) := by
  filter_upwards [hZc, hZD] with ω hZcω hZDω
  exact continuous_iff_continuousAt.2 fun t ↦
    ContinuousAt.comp (f := fun s : ℝ≥0 ↦ Z s ω) (x := t)
      (hg (Z t ω) (hZDω t)).continuousAt hZcω.continuousAt

/-- For an analytic function `g` on `D`, `deriv g (Z)` has almost surely continuous paths if `Z`
does and stays in `D`. -/
private lemma continuous_deriv_comp_of_analyticOnNhd {D : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g D) {Z : ℝ≥0 → Ω → ℂ}
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ deriv g (Z t ω) := by
  filter_upwards [hZc, hZD] with ω hZcω hZDω
  exact continuous_iff_continuousAt.2 fun t ↦
    ContinuousAt.comp (f := fun s : ℝ≥0 ↦ Z s ω) (x := t)
      (hg.deriv (Z t ω) (hZDω t)).continuousAt hZcω.continuousAt

/-- Given a complete filtration, a function continuous on an open set `D` and a process `Z` almost
surely valued in `D`, the composition `g (Z ·)` is measurable at every time. -/
private lemma measurable_comp_of_continuousOn_ae_mem [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {D : Set ℂ} (hD : IsOpen D) {g : ℂ → ℂ} (hg : ContinuousOn g D) {Z : ℝ≥0 → Ω → ℂ} {t : ℝ≥0}
    (hZt : Measurable[𝓕 t] (Z t)) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    Measurable[𝓕 t] (fun ω ↦ g (Z t ω)) := by
  classical
  let F : ℂ → ℂ := D.piecewise g fun _ ↦ 0
  have hF : Measurable F :=
    ContinuousOn.measurable_piecewise hg continuousOn_const hD.measurableSet
  have h1 : StronglyMeasurable[𝓕 t] (fun ω ↦ F (Z t ω)) :=
    (hF.comp hZt).stronglyMeasurable
  have h2 : (fun ω ↦ F (Z t ω)) =ᵐ[P] (fun ω ↦ g (Z t ω)) := by
    filter_upwards [hZD] with ω hω
    simp [F, hω t]
  exact (Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq h𝓕 h1 h2).measurable

/-- Version of `measurable_comp_of_continuousOn_ae_mem` for adaptedness. -/
private lemma adapted_comp_of_continuousOn_ae_mem [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {D : Set ℂ} (hD : IsOpen D) {g : ℂ → ℂ} (hg : ContinuousOn g D) {Z : ℝ≥0 → Ω → ℂ}
    (hZad : Adapted 𝓕 Z) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    Adapted 𝓕 (fun t ω ↦ g (Z t ω)) :=
  fun t ↦ measurable_comp_of_continuousOn_ae_mem h𝓕 hD hg (hZad t) hZD

end AnalyticProcesses

section ZeroIntegrator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The zero process is a continuous semi-martingale. -/
private lemma isContinuousSemimartingale_zero [IsProbabilityMeasure P] :
    IsContinuousSemimartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
  Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples.1 _ isContinuousLocalMartingale_zero

/-- The zero complex process is a complex continuous semi-martingale. -/
private lemma isComplexContinuousSemimartingale_zero [IsProbabilityMeasure P] :
    IsComplexContinuousSemimartingale 𝓕 P (fun _ _ ↦ (0 : ℂ)) := by
  have hre : (fun t : ℝ≥0 ↦ fun ω : Ω ↦ (((fun _ _ ↦ (0 : ℂ)) t ω).re)) = fun _ _ ↦ (0 : ℝ) := by
    funext t ω; simp
  have him : (fun t : ℝ≥0 ↦ fun ω : Ω ↦ (((fun _ _ ↦ (0 : ℂ)) t ω).im)) = fun _ _ ↦ (0 : ℝ) := by
    funext t ω; simp
  rw [IsComplexContinuousSemimartingale, hre, him]
  exact ⟨isContinuousSemimartingale_zero (𝓕 := 𝓕) (P := P),
    isContinuousSemimartingale_zero (𝓕 := 𝓕) (P := P)⟩

/-- For an isotropic complex continuous local martingale, the complex covariation `[Z]` is `0`. -/
private lemma isComplexCovariation_self_zero_of_isotropic [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ} (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) :
    IsComplexCovariation 𝓕 P Z Z (fun _ _ ↦ (0 : ℂ)) := by
  have hX : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hY : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  refine ⟨C, C, fun _ _ ↦ (0 : ℝ), fun _ _ ↦ (0 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · exact isSemimartingaleCovariation_of_isCovariation hX hX hZ.isCovariation_re
  · exact isSemimartingaleCovariation_of_isCovariation hY hY hZ.isCovariation_im
  · exact isSemimartingaleCovariation_of_isCovariation hX hY hZ.isCovariation_re_im
  · exact isSemimartingaleCovariation_of_isCovariation hY hX
      (Kallenberg.Internal.StochasticCalculus.isCovariation_comm.mpr hZ.isCovariation_re_im)
  · filter_upwards with ω t
    simp

/-- A stochastic integral against the zero integrator is indistinguishable from `0`. -/
private lemma isStochasticIntegral_zero_integrator_eq_zero [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {V K : ℝ≥0 → Ω → ℝ}
    (hK : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V K) :
    Indistinguishable P K (fun _ _ ↦ (0 : ℝ)) := by
  have hK0 : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_zero_integrator h𝓕 hK.integrand.isStronglyProgressive
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_unique h𝓕 hK hK0

/-- A finite-variation integral depends only on the values of the integrator path. -/
private lemma finiteVariationIntegral_congr_right {V A B : ℝ≥0 → Ω → ℝ}
    (hAB : ∀ t ω, A t ω = B t ω) :
    Indistinguishable P (finiteVariationIntegral V A) (finiteVariationIntegral V B) := by
  filter_upwards with ω t
  simp only [finiteVariationIntegral]
  rw [show (fun s ↦ A s ω) = fun s ↦ B s ω from funext fun s ↦ hAB s ω]

/-- A semi-martingale integral against the zero integrator is indistinguishable from `0`. -/
private lemma isSemimartingaleIntegral_zero_integrator_eq_zero [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V Y) :
    Indistinguishable P Y (fun _ _ ↦ (0 : ℝ)) := by
  obtain ⟨M, A, V', K, hdec, hK, _, _, hYind⟩ := hY
  have h0dec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ _ ↦ (0 : ℝ))
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self isContinuousLocalMartingale_zero
  obtain ⟨hM0, hA0⟩ :=
    Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleDecomposition_unique h𝓕 hdec h0dec
  have hK' : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' K :=
    Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr h𝓕 hK hM0 (Indistinguishable.refl P K)
  have hK0 : Indistinguishable P K (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_zero_integrator_eq_zero h𝓕 hK'
  have hFV : Indistinguishable P (finiteVariationIntegral V' A) (fun _ _ ↦ (0 : ℝ)) := by
    have h1 : Indistinguishable P (finiteVariationIntegral V' A)
        (finiteVariationIntegral V' (fun _ _ ↦ (0 : ℝ))) := by
      filter_upwards [hA0] with ω hω t
      simp only [finiteVariationIntegral]
      rw [show (fun s ↦ A s ω) = fun s ↦ (0 : ℝ) from funext hω]
    filter_upwards [h1] with ω hω t
    rw [hω t, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right]
  have hzero : Indistinguishable P (fun t ω ↦ K t ω + finiteVariationIntegral V' A t ω)
      (fun _ _ ↦ (0 : ℝ)) := by
    filter_upwards [hK0, hFV] with ω h1 h2 t
    rw [h1 t, h2 t]
    simp
  exact hYind.trans hzero

/-- A complex integral against the zero integrator is indistinguishable from `0`. -/
private lemma isComplexIntegral_zero_integrator_eq_zero [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {W J : ℝ≥0 → Ω → ℂ}
    (hJ : IsComplexIntegral 𝓕 P (fun _ _ ↦ (0 : ℂ)) W J) :
    Indistinguishable P J (fun _ _ ↦ (0 : ℂ)) := by
  obtain ⟨J₁, J₂, J₃, J₄, hJ₁, hJ₂, hJ₃, hJ₄, hJind⟩ := hJ
  have e1 := isSemimartingaleIntegral_zero_integrator_eq_zero h𝓕 hJ₁
  have e2 := isSemimartingaleIntegral_zero_integrator_eq_zero h𝓕 hJ₂
  have e3 := isSemimartingaleIntegral_zero_integrator_eq_zero h𝓕 hJ₃
  have e4 := isSemimartingaleIntegral_zero_integrator_eq_zero h𝓕 hJ₄
  filter_upwards [hJind, e1, e2, e3, e4] with ω hω h1 h2 h3 h4 t
  rw [hω t, h1 t, h2 t, h3 t, h4 t]
  simp

end ZeroIntegrator

section PathIntegralAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The finite-variation integral commutes with constant multiples of the integrand. -/
private lemma finiteVariationIntegral_const_mul_ind (c : ℝ) (V C : ℝ≥0 → Ω → ℝ) :
    Indistinguishable P (fun t ω ↦ c * finiteVariationIntegral V C t ω)
      (finiteVariationIntegral (fun t ω ↦ c * V t ω) C) := by
  filter_upwards with ω t
  simp only [finiteVariationIntegral]
  exact (Kallenberg.Internal.StochasticCalculus.pathIntegral_const_mul c (fun s ↦ V s ω) (fun s ↦ C s ω) t).symm

end PathIntegralAlgebra

section ComponentIdentity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Core identity for analytic functions of an isotropic complex local martingale: there are four
stochastic integrals with everywhere continuous versions of the real and imaginary parts of `f' (Z)`
such that `f (Z) = f (Z_0) + (I₁ - I₂) + i (I₃ + I₄)` almost surely at all times. -/
private lemma exists_stochastic_representatives_and_indistinguishable_comp
    (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∃ (a' b' I₁ I₂ I₃ I₄ : ℝ≥0 → Ω → ℝ),
      IsStronglyProgressive 𝓕 a' ∧ (∀ ω, Continuous fun t ↦ a' t ω) ∧
      IsStronglyProgressive 𝓕 b' ∧ (∀ ω, Continuous fun t ↦ b' t ω) ∧
      Indistinguishable P (fun t ω ↦ (deriv f (Z t ω)).re) a' ∧
      Indistinguishable P (fun t ω ↦ (deriv f (Z t ω)).im) b' ∧
      IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) a' I₁ ∧
      IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) b' I₂ ∧
      IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) a' I₃ ∧
      IsStochasticIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) b' I₄ ∧
      Indistinguishable P (fun t ω ↦ f (Z t ω))
        (fun t ω ↦ f (Z 0 ω) + (((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I)) := by
  have hZre_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hZim_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  have hZre_sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples.1 _ hZre_clm
  have hZim_sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples.1 _ hZim_clm
  have hZsm : IsComplexContinuousSemimartingale 𝓕 P Z := ⟨hZre_sm, hZim_sm⟩
  have hZad : Adapted 𝓕 Z := Kallenberg.Internal.StochasticCalculus.adapted_of_isComplexContinuousSemimartingale hZsm
  have hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω := hZ.isContinuousLocalMartingale.continuous
  let W : ℝ≥0 → Ω → ℂ := fun t ω ↦ deriv f (Z t ω)
  have hW_ad : Adapted 𝓕 W := adapted_deriv_comp hZad f
  have hW_c : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω :=
    continuous_deriv_comp_of_analyticOnNhd hf hZc hZD
  let a : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).re
  let b : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).im
  have ha_ad : Adapted 𝓕 a := fun t ↦ Complex.measurable_re.comp (hW_ad t)
  have hb_ad : Adapted 𝓕 b := fun t ↦ Complex.measurable_im.comp (hW_ad t)
  have ha_c : ∀ᵐ ω ∂P, Continuous fun t ↦ a t ω :=
    hW_c.mono fun _ hω ↦ Complex.continuous_re.comp hω
  have hb_c : ∀ᵐ ω ∂P, Continuous fun t ↦ b t ω :=
    hW_c.mono fun _ hω ↦ Complex.continuous_im.comp hω
  obtain ⟨a', ha'prog, ha'c, haa'⟩ := exists_continuous_version_of_adapted_continuous h𝓕 ha_ad ha_c
  obtain ⟨b', hb'prog, hb'c, hbb'⟩ := exists_continuous_version_of_adapted_continuous h𝓕 hb_ad hb_c
  have hMa' : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) a' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZre_clm ha'prog ha'c
  have hMb' : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) b' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZim_clm hb'prog hb'c
  have hMa'_im : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).im) a' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZim_clm ha'prog ha'c
  have hMb'_re : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ (Z t ω).re) b' :=
    isMartingaleIntegrand_of_continuous_paths h𝓕 hZre_clm hb'prog hb'c
  obtain ⟨I₁, hI₁, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hZre_clm hMa'
  obtain ⟨I₂, hI₂, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hZim_clm hMb'
  obtain ⟨I₃, hI₃, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hZim_clm hMa'_im
  obtain ⟨I₄, hI₄, -⟩ := Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hZre_clm hMb'_re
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
  have hC0 : IsComplexCovariation 𝓕 P Z Z (fun _ _ ↦ (0 : ℂ)) :=
    isComplexCovariation_self_zero_of_isotropic hZ
  let W₂ : ℝ≥0 → Ω → ℂ := fun t ω ↦ deriv (deriv f) (Z t ω)
  have hW₂_ad : Adapted 𝓕 W₂ := adapted_deriv_comp hZad (deriv f)
  have hW₂re_ad : Adapted 𝓕 (fun t ω ↦ (W₂ t ω).re) :=
    fun t ↦ Complex.measurable_re.comp (hW₂_ad t)
  have hW₂im_ad : Adapted 𝓕 (fun t ω ↦ (W₂ t ω).im) :=
    fun t ↦ Complex.measurable_im.comp (hW₂_ad t)
  have hW₂_c : ∀ᵐ ω ∂P, Continuous fun t ↦ W₂ t ω :=
    continuous_deriv_comp_of_analyticOnNhd (hf.deriv_of_isOpen hD) hZc hZD
  obtain ⟨J, hJ⟩ := Kallenberg.Internal.StochasticCalculus.isComplexIntegral_of_continuous h𝓕
    (isComplexContinuousSemimartingale_zero (𝓕 := 𝓕) (P := P)) hW₂re_ad hW₂im_ad hW₂_c
  have hJ0 : Indistinguishable P J (fun _ _ ↦ (0 : ℂ)) :=
    isComplexIntegral_zero_integrator_eq_zero h𝓕 hJ
  obtain ⟨-, hito⟩ := Kallenberg.Internal.StochasticCalculus.complex_ito_formula h𝓕 hD hf hZsm hZD
  have hcomp := hito K (fun _ _ ↦ (0 : ℂ)) J hK hC0 hJ
  have hmain : Indistinguishable P (fun t ω ↦ f (Z t ω)) (fun t ω ↦ f (Z 0 ω) + K t ω) := by
    filter_upwards [hcomp, hJ0] with ω h1 h2 t
    rw [h1 t, h2 t]
    ring
  exact ⟨a', b', I₁, I₂, I₃, I₄, ha'prog, ha'c, hb'prog, hb'c, haa', hbb', hI₁, hI₂, hI₃, hI₄, hmain⟩

/-- Project helper for the proof of [kallenberg2021], Theorem 19.5 (ii): for an analytic function
`f` on an open set `D` and an isotropic complex continuous local martingale `Z` that almost surely
stays in `D`, there are four real integrals `I₁, I₂, I₃, I₄` for `f' (Z)` such that almost surely,
at all times, `f (Z) = f (Z_0) + (I₁ - I₂) + i (I₃ + I₄)`. -/
theorem exists_isSemimartingaleIntegral_and_indistinguishable_comp
    (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    ∃ I₁ I₂ I₃ I₄ : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (deriv f (Z t ω)).re) I₁ ∧
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (deriv f (Z t ω)).im) I₂ ∧
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (deriv f (Z t ω)).re) I₃ ∧
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (deriv f (Z t ω)).im) I₄ ∧
      Indistinguishable P (fun t ω ↦ f (Z t ω))
        (fun t ω ↦ f (Z 0 ω) + (((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨a', b', I₁, I₂, I₃, I₄, ha'prog, _, hb'prog, _, haa', hbb', hI₁, hI₂, hI₃, hI₄, hmain⟩ :=
    exists_stochastic_representatives_and_indistinguishable_comp h𝓕 hZ hD hf hZD
  have hZre_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hZim_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  refine ⟨I₁, I₂, I₃, I₄, ?_, ?_, ?_, ?_, hmain⟩
  · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZre_clm hI₁ haa' ha'prog
  · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZim_clm hI₂ hbb' hb'prog
  · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZim_clm hI₃ haa' ha'prog
  · exact isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable h𝓕 hZre_clm hI₄ hbb' hb'prog

end ComponentIdentity

section MainTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.5 (ii): let `f` be analytic on an open set `D` of `ℂ`, and `Z` an
isotropic complex continuous local martingale with rate `C = [Re Z]`, which almost surely stays in
`D`. Then `f (Z)` is an isotropic complex continuous local martingale, with rate
`[Re f (Z)] = |f' (Z)|² · [Re Z]`. -/
theorem isComplexIsotropicWithRate_comp_of_analyticOnNhd
    (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} {C : ℝ≥0 → Ω → ℝ}
    (hZ : IsComplexIsotropicWithRate 𝓕 P Z C) {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (hZD : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ D) :
    IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ f (Z t ω))
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
  obtain ⟨a', b', I₁, I₂, I₃, I₄, ha'prog, ha'c, hb'prog, hb'c, haa', hbb', hI₁, hI₂, hI₃, hI₄, hmain⟩ :=
    exists_stochastic_representatives_and_indistinguishable_comp h𝓕 hZ hD hf hZD
  let FZ : ℝ≥0 → Ω → ℂ := fun t ω ↦ f (Z t ω)
  let J₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ I₁ t ω - I₂ t ω
  let J₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ I₃ t ω + I₄ t ω
  have hZre_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hZ.isContinuousLocalMartingale
  have hZim_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
    isContinuousLocalMartingale_im_of_complex hZ.isContinuousLocalMartingale
  have hZad : Adapted 𝓕 Z := by
    have hre_sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ (Z t ω).re) :=
      Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples.1 _ hZre_clm
    have him_sm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ (Z t ω).im) :=
      Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples.1 _ hZim_clm
    exact Kallenberg.Internal.StochasticCalculus.adapted_of_isComplexContinuousSemimartingale ⟨hre_sm, him_sm⟩
  have hFZ_re_ind : Indistinguishable P (fun t ω ↦ (FZ t ω).re)
      (fun t ω ↦ (f (Z 0 ω)).re + J₁ t ω) := by
    filter_upwards [hmain] with ω hω t
    change (f (Z t ω)).re = (f (Z 0 ω)).re + J₁ t ω
    rw [hω t]
    simp [J₁, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
  have hFZ_im_ind : Indistinguishable P (fun t ω ↦ (FZ t ω).im)
      (fun t ω ↦ (f (Z 0 ω)).im + J₂ t ω) := by
    filter_upwards [hmain] with ω hω t
    change (f (Z t ω)).im = (f (Z 0 ω)).im + J₂ t ω
    rw [hω t]
    simp [J₂, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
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
  have hFZ_ad : Adapted 𝓕 FZ :=
    adapted_comp_of_continuousOn_ae_mem h𝓕 hD hf.continuousOn hZad hZD
  have hc_re_meas : Measurable[𝓕 0] (fun ω ↦ (f (Z 0 ω)).re) :=
    Complex.measurable_re.comp (hFZ_ad 0)
  have hc_im_meas : Measurable[𝓕 0] (fun ω ↦ (f (Z 0 ω)).im) :=
    Complex.measurable_im.comp (hFZ_ad 0)
  have hc_re_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (f (Z 0 ω)).re) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) hc_re_meas).1
  have hc_im_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (f (Z 0 ω)).im) :=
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
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
    filter_upwards [haa', hbb'] with ω haω hbω t
    simp only [finiteVariationIntegral]
    apply Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (fun s ↦ C s ω)
    intro s _ _
    rw [← haω s, ← hbω s, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hcomb_ab : Indistinguishable P
      (fun t ω ↦ finiteVariationIntegral (fun t ω ↦ a' t ω * a' t ω) C t ω +
        finiteVariationIntegral (fun t ω ↦ b' t ω * b' t ω) C t ω)
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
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
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) :=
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
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) :=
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
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
    have h2 : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re)
        (fun t ω ↦ (FZ t ω).re - (FZ 0 ω).re)
        (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hJ₁_cov hsub_re.symm hsub_re.symm
        (Indistinguishable.refl P _)
    exact (Kallenberg.Internal.StochasticCalculus.isCovariation_sub_initial_iff h𝓕 hFZ_re_clm hFZ_re_clm).2.mpr h2
  have hFZ_im_cov : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).im) (fun t ω ↦ (FZ t ω).im)
      (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) := by
    have h2 : IsCovariation 𝓕 P (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im)
        (fun t ω ↦ (FZ t ω).im - (FZ 0 ω).im)
        (finiteVariationIntegral (fun t ω ↦ ‖deriv f (Z t ω)‖ ^ 2) C) :=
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

end MainTheorem

end Kallenberg.Internal.BrownianCalculus
