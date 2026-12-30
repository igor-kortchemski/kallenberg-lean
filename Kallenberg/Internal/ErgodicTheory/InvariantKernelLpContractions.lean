/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsOperators

/-! # Auxiliary results

[kallenberg2021], 26.1 (i): the transition operator of a kernel with an invariant measure.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.TransitionOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section KernelInvariance

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 26.1: a measure `ν` is invariant for the kernel `κ` if and only
if `ν(T f) = ν f` for every measurable `f ≥ 0`, where `T` is the transition operator. The measure
and the kernel are arbitrary. -/
theorem invariant_iff_lintegral_transitionOpENNReal {κ : Kernel S S} {ν : Measure S} :
    κ.Invariant ν ↔ ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ x, κ.transitionOpENNReal f x ∂ν = ∫⁻ x, f x ∂ν := by
  constructor
  · intro hν f hf
    calc
      ∫⁻ x, κ.transitionOpENNReal f x ∂ν = ∫⁻ x, (∫⁻ y, f y ∂κ x) ∂ν := rfl
      _ = ∫⁻ x, f x ∂ν.bind κ :=
        (Measure.lintegral_bind (m := ν) (μ := κ) (f := f) (Kernel.aemeasurable κ) hf.aemeasurable).symm
      _ = ∫⁻ x, f x ∂ν := congrArg (fun m : Measure S => ∫⁻ x, f x ∂m) hν
  · intro H
    rw [Kernel.Invariant, Measure.ext_iff_lintegral]
    intro f hf
    rw [Measure.lintegral_bind (Kernel.aemeasurable κ) hf.aemeasurable]
    exact H f hf

/-- For an invariant measure `ν`, a property that holds `ν`-almost everywhere holds
`κ x`-almost everywhere for `ν`-almost every `x`. -/
theorem ae_ae_of_invariant {κ : Kernel S S} {ν : Measure S} (hν : κ.Invariant ν) {p : S → Prop}
    (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, p y := by
  have hp' : ∀ᵐ y ∂ν.bind κ, p y := by rwa [hν]
  exact Measure.ae_ae_of_ae_bind (Kernel.aemeasurable κ) hp'

/-- For an invariant measure `ν`, the transition operator respects almost everywhere
equality of real functions. -/
theorem transitionOp_congr_ae {κ : Kernel S S} {ν : Measure S} (hν : κ.Invariant ν) {f f' : S → ℝ}
    (hf : f =ᵐ[ν] f') : κ.transitionOp f =ᵐ[ν] κ.transitionOp f' := by
  filter_upwards [ae_ae_of_invariant hν hf] with x hx
  exact integral_congr_ae hx

/-- For an invariant measure `ν`, the transition operator preserves almost everywhere
strong measurability. -/
theorem aestronglyMeasurable_transitionOp {κ : Kernel S S} {ν : Measure S} (hν : κ.Invariant ν) {f : S → ℝ}
    (hf : AEStronglyMeasurable f ν) : AEStronglyMeasurable (κ.transitionOp f) ν := by
  have h_eq : κ.transitionOp f =ᵐ[ν] κ.transitionOp (hf.mk f) :=
    transitionOp_congr_ae hν hf.ae_eq_mk
  have h_sm : StronglyMeasurable (κ.transitionOp (hf.mk f)) := by
    change StronglyMeasurable (fun x => ∫ y, (hf.mk f) y ∂κ x)
    exact hf.stronglyMeasurable_mk.integral_kernel
  exact (h_sm.aestronglyMeasurable).congr h_eq.symm

/-- [kallenberg2021], Lemma 26.1 (i), for functions: if `ν` is invariant for the probability kernel
`κ`, the transition operator satisfies `‖T f‖_p ≤ ‖f‖_p` in `L^p(ν)`, for every `p` in `[1, ∞]`. -/
theorem eLpNorm_transitionOp_le {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} (hν : κ.Invariant ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : S → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (κ.transitionOp f) p ν ≤ eLpNorm f p ν := by
  have hT_asm : AEStronglyMeasurable (κ.transitionOp f) ν := aestronglyMeasurable_transitionOp hν hf
  by_cases hp_top : p = ∞
  · subst p
    by_cases hC : eLpNorm f ∞ ν = ∞
    · simp [hC]
    let C : ℝ := (eLpNorm f ∞ ν).toReal
    have hae_f : ∀ᵐ y ∂ν, ‖f y‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
      rw [← eLpNorm_exponent_top hf] at hy
      have hy' : ‖f y‖ₑ ≤ ENNReal.ofReal C := by
        simpa [C, ENNReal.ofReal_toReal hC] using hy
      have hy2 : (‖f y‖ₑ).toReal ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hy'
      rwa [toReal_enorm, ENNReal.toReal_ofReal (ENNReal.toReal_nonneg (a := eLpNorm f ∞ ν))] at hy2
    have hk_ae : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, ‖f y‖ ≤ C := ae_ae_of_invariant hν hae_f
    have hbound : ∀ᵐ x ∂ν, ‖κ.transitionOp f x‖ ≤ C := by
      filter_upwards [hk_ae] with x hx
      have hx' : ‖∫ y, f y ∂κ x‖ ≤ C * (κ x).real Set.univ :=
        norm_integral_le_of_norm_le_const hx
      simpa [Kernel.transitionOp, C] using hx'
    rw [eLpNorm_exponent_top hT_asm, eLpNorm_exponent_top hf]
    have hC_eq : ENNReal.ofReal C = eLpNorm f ∞ ν := ENNReal.ofReal_toReal hC
    exact (eLpNormEssSup_le_of_ae_bound hbound).trans_eq (by
      rw [← eLpNorm_exponent_top hf]
      exact hC_eq)
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hq_ne : p.toReal ≠ 0 := hq_pos.ne'
    have hmeas_ae : ∀ᵐ x ∂ν, AEStronglyMeasurable f (κ x) := by
      have h_ae : ∀ᵐ x ∂ν, f =ᵐ[κ x] hf.mk f := ae_ae_of_invariant hν hf.ae_eq_mk
      filter_upwards [h_ae] with x hx
      have hx' : hf.mk f =ᵐ[κ x] f := hx.symm
      exact hf.stronglyMeasurable_mk.aestronglyMeasurable.congr hx' 
    have hpt : ∀ᵐ x ∂ν,
        ‖κ.transitionOp f x‖ₑ ^ p.toReal ≤ ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x := by
      filter_upwards [hmeas_ae] with x hfx
      have h1 : ‖κ.transitionOp f x‖ₑ ≤ eLpNorm f 1 (κ x) := by
        calc
          ‖κ.transitionOp f x‖ₑ = ‖∫ y, f y ∂κ x‖ₑ := rfl
          _ ≤ ∫⁻ y, ‖f y‖ₑ ∂κ x := enorm_integral_le_lintegral_enorm _
          _ ≤ eLpNorm f 1 (κ x) := lintegral_enorm_le_eLpNorm_one
      have h2 : eLpNorm f 1 (κ x) ≤ eLpNorm f p (κ x) :=
        eLpNorm_le_eLpNorm_of_exponent_le hp
      have h3 : (eLpNorm f p (κ x)) ^ p.toReal = ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hfx]
        simpa [one_div] using ENNReal.rpow_inv_rpow hq_ne (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x)
      have hpow := ENNReal.rpow_le_rpow (h1.trans h2) hq_pos.le
      simpa [h3] using hpow
    have hint_le : ∫⁻ x, ‖κ.transitionOp f x‖ₑ ^ p.toReal ∂ν
        ≤ ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x) ∂ν :=
      lintegral_mono_ae hpt
    have hg_meas : AEMeasurable (fun y => ‖f y‖ₑ ^ p.toReal) (ν.bind κ) := by
      rw [hν]
      exact hf.enorm.pow_const p.toReal
    have hbind : ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x) ∂ν
        = ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂ν := by
      calc
        ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂κ x) ∂ν
            = ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂ν.bind κ :=
              (Measure.lintegral_bind (m := ν) (μ := κ) (f := fun y => ‖f y‖ₑ ^ p.toReal)
                (Kernel.aemeasurable κ) hg_meas).symm
        _ = ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂ν :=
          congrArg (fun m : Measure S => ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂m) hν
    have hlin : ∫⁻ x, ‖κ.transitionOp f x‖ₑ ^ p.toReal ∂ν
        ≤ ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := hint_le.trans hbind.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hT_asm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf]
    exact ENNReal.rpow_le_rpow hlin (one_div_nonneg.mpr ENNReal.toReal_nonneg)

/-- For an invariant `ν` and a function in `L¹(ν)`, the function is integrable
for `κ x` for `ν`-almost every `x`. -/
private theorem ae_integrable_of_eLpNorm_one_lt_top {κ : Kernel S S} {ν : Measure S}
    (hν : κ.Invariant ν) {f : S → ℝ} (hf : AEStronglyMeasurable f ν) (hfin : eLpNorm f 1 ν < ∞) :
    ∀ᵐ x ∂ν, Integrable f (κ x) := by
  have hf_ae : ∀ᵐ x ∂ν, AEStronglyMeasurable f (κ x) := by
    have h_ae : ∀ᵐ x ∂ν, f =ᵐ[κ x] hf.mk f := ae_ae_of_invariant hν hf.ae_eq_mk
    filter_upwards [h_ae] with x hx
    have hx' : hf.mk f =ᵐ[κ x] f := hx.symm
    exact hf.stronglyMeasurable_mk.aestronglyMeasurable.congr hx'
  let F : S → ℝ≥0∞ := fun x => ∫⁻ y, ‖f y‖ₑ ∂κ x
  let Fmk : S → ℝ≥0∞ := fun x => ∫⁻ y, ‖(hf.mk f) y‖ₑ ∂κ x
  have hFmk_meas : Measurable Fmk := hf.stronglyMeasurable_mk.enorm.lintegral_kernel
  have hF_eq : F =ᵐ[ν] Fmk := by
    filter_upwards [ae_ae_of_invariant hν hf.ae_eq_mk] with x hx
    exact lintegral_congr_ae (hx.mono fun y hy => congrArg (fun z => ‖z‖ₑ) hy)
  have hF_meas : AEMeasurable F ν := hFmk_meas.aemeasurable.congr hF_eq.symm
  have hg_meas : AEMeasurable (fun y => ‖f y‖ₑ) (ν.bind κ) := by
    rw [hν]
    exact hf.enorm
  have hbind : ∫⁻ x, F x ∂ν = ∫⁻ y, ‖f y‖ₑ ∂ν := by
    calc
      ∫⁻ x, F x ∂ν = ∫⁻ y, ‖f y‖ₑ ∂ν.bind κ :=
        (Measure.lintegral_bind (m := ν) (μ := κ) (f := fun y => ‖f y‖ₑ)
          (Kernel.aemeasurable κ) hg_meas).symm
      _ = ∫⁻ y, ‖f y‖ₑ ∂ν := congrArg (fun m : Measure S => ∫⁻ y, ‖f y‖ₑ ∂m) hν
  have hF_lt : ∀ᵐ x ∂ν, F x < ∞ := by
    refine ae_lt_top' hF_meas ?_
    rw [hbind, ← eLpNorm_one_eq_lintegral_enorm hf]
    exact hfin.ne
  filter_upwards [hf_ae, hF_lt] with x hx hx_fin
  exact ⟨hx, hx_fin⟩

/-- The transition operator maps `L¹(ν)` into `L¹(ν)` when `ν` is
invariant. -/
private theorem memLp_transitionOp_one {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (f : Lp ℝ 1 ν) :
    MemLp (κ.transitionOp (f : S → ℝ)) 1 ν := by
  rw [memLp_iff]
  have hle := eLpNorm_transitionOp_le hν (le_rfl : (1 : ℝ≥0∞) ≤ 1) (Lp.aestronglyMeasurable f)
  exact hle.trans_lt (Lp.eLpNorm_lt_top f)

/-- The transition operator as a map on `L¹(ν)`. -/
private noncomputable def transitionOpToLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (f : Lp ℝ 1 ν) : Lp ℝ 1 ν :=
  (memLp_transitionOp_one hν f).toLp (κ.transitionOp (f : S → ℝ))

/-- The transition operator as a linear map on `L¹(ν)`. -/
private noncomputable def transitionOpLpₗ {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 ν where
  toFun := transitionOpToLp hν
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_transitionOp_one hν (f + g)),
      MemLp.coeFn_toLp (memLp_transitionOp_one hν f),
      MemLp.coeFn_toLp (memLp_transitionOp_one hν g),
      Lp.coeFn_add (transitionOpToLp hν f) (transitionOpToLp hν g),
      ae_integrable_of_eLpNorm_one_lt_top hν (Lp.aestronglyMeasurable f) (Lp.eLpNorm_lt_top f),
      ae_integrable_of_eLpNorm_one_lt_top hν (Lp.aestronglyMeasurable g) (Lp.eLpNorm_lt_top g),
      ae_ae_of_invariant hν (Lp.coeFn_add f g)] with x hfgT hfT hgT hsumT hfint hgint hx_add
    calc
      (transitionOpToLp hν (f + g) : S → ℝ) x
          = κ.transitionOp ((f + g : Lp ℝ 1 ν) : S → ℝ) x := hfgT
      _ = ∫ y, ((f + g : Lp ℝ 1 ν) : S → ℝ) y ∂κ x := rfl
      _ = ∫ y, (f y + g y) ∂κ x := integral_congr_ae hx_add
      _ = ∫ y, f y ∂κ x + ∫ y, g y ∂κ x := integral_add hfint hgint
      _ = κ.transitionOp (f : S → ℝ) x + κ.transitionOp (g : S → ℝ) x := rfl
      _ = (transitionOpToLp hν f : S → ℝ) x + (transitionOpToLp hν g : S → ℝ) x := by
          dsimp only [transitionOpToLp]
          rw [hfT, hgT]
      _ = ((transitionOpToLp hν f + transitionOpToLp hν g : Lp ℝ 1 ν) : S → ℝ) x := hsumT.symm
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_transitionOp_one hν (c • f)),
      MemLp.coeFn_toLp (memLp_transitionOp_one hν f),
      Lp.coeFn_smul c (transitionOpToLp hν f),
      ae_ae_of_invariant hν (Lp.coeFn_smul c f)] with x hcfT hfT hsmulT hx_smul
    calc
      (transitionOpToLp hν (c • f) : S → ℝ) x
          = κ.transitionOp ((c • f : Lp ℝ 1 ν) : S → ℝ) x := hcfT
      _ = ∫ y, ((c • f : Lp ℝ 1 ν) : S → ℝ) y ∂κ x := rfl
      _ = ∫ y, c * f y ∂κ x := by
          refine integral_congr_ae ?_
          filter_upwards [hx_smul] with y hy
          simpa using hy
      _ = c * ∫ y, f y ∂κ x := integral_const_mul c f
      _ = c * κ.transitionOp (f : S → ℝ) x := rfl
      _ = c * (transitionOpToLp hν f : S → ℝ) x := by
          dsimp only [transitionOpToLp]
          rw [hfT]
      _ = ((c • transitionOpToLp hν f : Lp ℝ 1 ν) : S → ℝ) x := by
          simpa using hsmulT.symm

/-- The transition operator on `L¹(ν)` is a contraction. -/
private theorem norm_transitionOpToLp_le {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (f : Lp ℝ 1 ν) :
    ‖transitionOpToLp hν f‖ ≤ ‖f‖ := by
  have h_enorm : ‖transitionOpToLp hν f‖ₑ ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def, Lp.enorm_def]
    calc
      eLpNorm (transitionOpToLp hν f : S → ℝ) 1 ν
          = eLpNorm (κ.transitionOp (f : S → ℝ)) 1 ν := by
            apply eLpNorm_congr_ae
            simpa [transitionOpToLp] using MemLp.coeFn_toLp (memLp_transitionOp_one hν f)
      _ ≤ eLpNorm (f : S → ℝ) 1 ν :=
            eLpNorm_transitionOp_le hν le_rfl (Lp.aestronglyMeasurable f)
  have hf_fin : ‖f‖ₑ ≠ ∞ := by simpa [Lp.enorm_def] using Lp.eLpNorm_ne_top f
  have h := ENNReal.toReal_mono hf_fin h_enorm
  simpa [toReal_enorm] using h

/-- The transition operator on `L¹(ν)` is positive. -/
private theorem nonneg_transitionOpToLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) {f : Lp ℝ 1 ν} (hf : 0 ≤ f) :
    0 ≤ transitionOpToLp hν f := by
  rw [← Lp.coeFn_nonneg (transitionOpToLp hν f)]
  have hf_ae : 0 ≤ᵐ[ν] (f : S → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  have h_ae : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, 0 ≤ f y := ae_ae_of_invariant hν hf_ae
  have h_eq : (transitionOpToLp hν f : S → ℝ) =ᵐ[ν] κ.transitionOp (f : S → ℝ) := by
    simpa [transitionOpToLp] using MemLp.coeFn_toLp (memLp_transitionOp_one hν f)
  filter_upwards [h_eq, h_ae] with x hx hx_ae
  rw [hx]
  exact integral_nonneg_of_ae hx_ae

/-- Used for [kallenberg2021], Corollary 26.8 (ii), a form of Lemma 26.1 (i) for `p = 1`: for an
invariant measure `ν`, the transition operator induces a positive `L¹`-contraction on `L¹(ν)`,
agreeing almost everywhere with `κ.transitionOp`. -/
theorem exists_isPositiveLpContraction_transitionOp_one {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) :
    ∃ T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν, IsPositiveLpContraction T ∧
      ∀ f : Lp ℝ 1 ν, (T f : S → ℝ) =ᵐ[ν] κ.transitionOp (f : S → ℝ) := by
  let L : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 ν := transitionOpLpₗ hν
  have hbound : ∀ f : Lp ℝ 1 ν, ‖L f‖ ≤ 1 * ‖f‖ := fun f => by
    change ‖transitionOpToLp hν f‖ ≤ 1 * ‖f‖
    simpa using norm_transitionOpToLp_le hν f
  let T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν := L.mkContinuous 1 hbound
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    change 0 ≤ transitionOpToLp hν f
    exact nonneg_transitionOpToLp hν hf
  · intro f
    change ‖transitionOpToLp hν f‖ ≤ ‖f‖
    exact norm_transitionOpToLp_le hν f
  · intro f
    change (transitionOpToLp hν f : S → ℝ) =ᵐ[ν] κ.transitionOp (f : S → ℝ)
    simpa [transitionOpToLp] using MemLp.coeFn_toLp (memLp_transitionOp_one hν f)

end KernelInvariance

end Kallenberg.Internal.ErgodicTheory
