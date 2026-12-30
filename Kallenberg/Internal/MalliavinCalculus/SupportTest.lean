/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.ConditionalGraph
public import Kallenberg.Internal.MalliavinCalculus.ZeroGradient
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.GaussianSplit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Trim

/-! # Auxiliary results: Support and past measurability of derivatives

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {m : MeasurableSpace Ω}

/-- Two pairs in the `L²` Malliavin derivative graph with almost surely equal first components have
almost surely equal second components. -/
theorem SupportTest.unique {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hη : HasMalliavinDerivative ζ P 2 η V)
    (hξη : ξ =ᵐ[P] η) : U =ᵐ[P] V := by
  have hlin := (ClosedChain.linear hζ hζm (p := 2) (by norm_num) (by norm_num)).2
    (1 : ℝ) (-1 : ℝ) ξ η U V hξ hη
  have hzero : (fun ω ↦ (1 : ℝ) * ξ ω + (-1 : ℝ) * η ω) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hξη] with ω hω
    simp [hω]
  have hmean : ∫ ω, ((1 : ℝ) * ξ ω + (-1 : ℝ) * η ω) ∂P = 0 := by
    rw [integral_congr_ae hzero]
    simp
  have hconst : (fun ω ↦ (1 : ℝ) * ξ ω + (-1 : ℝ) * η ω) =ᵐ[P]
      (fun _ ↦ ∫ ω, ((1 : ℝ) * ξ ω + (-1 : ℝ) * η ω) ∂P) := by
    rw [hmean]
    exact hzero
  have hgrad : (fun ω ↦ (1 : ℝ) • U ω + (-1 : ℝ) • V ω) =ᵐ[P] (0 : Ω → H) :=
    (hasMalliavinDerivative_ae_eq_zero_iff_ae_eq_const hζ hlin).2 hconst
  filter_upwards [hgrad] with ω hω
  have hsub : U ω - V ω = 0 := by
    simpa [sub_eq_add_neg] using hω
  exact sub_eq_zero.mp hsub

/-- Almost every time section of a process version of an `L²` Malliavin derivative of a variable
measurable for the coordinates supported in `A` is measurable for those coordinates and vanishes off
`A`. -/
theorem SupportTest.fixed {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : T → Ω → ℝ}
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) {A : Set T} (hA : MeasurableSet A)
    (hξA : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] ξ P) :
    ∀ᵐ t ∂μ, AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] (U t) P ∧
      (t ∉ A → U t =ᵐ[P] 0) := by
  classical
  obtain ⟨V, hVder, hUproc⟩ := hξ
  have hG_le : supportedGaussianMeasurableSpace μ ζ A ≤ m :=
    supportedGaussianMeasurableSpace_le.trans (processMeasurableSpace_le hζm)
  have hξ_cond : ξ =ᵐ[P] P[ξ | supportedGaussianMeasurableSpace μ ζ A] := by
    have : IsFiniteMeasure (P.trim hG_le) := isFiniteMeasure_trim hG_le
    exact (condExp_of_aestronglyMeasurable' hG_le hξA (hVder.1.1.integrable (by norm_num))).symm
  obtain ⟨Vpos, hVpos, hVeq⟩ :=
    hasMalliavinDerivativeProcess_condExp hζ hζm ⟨V, hVder, hUproc⟩ hA
  obtain ⟨V₀, hV₀der, hV₀proc⟩ := hVpos
  have hV₀_eq_V : V₀ =ᵐ[P] V :=
    SupportTest.unique hζ hζm hV₀der hVder hξ_cond.symm
  have hU_eq_Vpos : Function.uncurry U =ᵐ[μ.prod P] Function.uncurry Vpos := by
    have hdiff_zero : V - V₀ =ᵐ[P] (0 : Ω → Lp ℝ 2 μ) := by
      filter_upwards [hV₀_eq_V] with ω hω
      simp [hω]
    have hLp_zero : eLpNorm (V - V₀) 2 P = 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).2 hdiff_zero
    have hnorm := ProcessRealization.norm_sub hUproc hV₀proc
    have hnorm_zero : eLpNorm (Function.uncurry U - Function.uncurry Vpos) 2 (μ.prod P) = 0 := by
      rw [hnorm, hLp_zero]
    have hdiff := (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).1 hnorm_zero
    filter_upwards [hdiff] with p hp
    exact sub_eq_zero.mp hp
  have hsec_V : ∀ᵐ t ∂μ, U t =ᵐ[P] Vpos t :=
    Measure.ae_ae_of_ae_prod hU_eq_Vpos
  filter_upwards [hsec_V, hVeq] with t hUV hVt
  by_cases htA : t ∈ A
  · have hVcond : Vpos t =ᵐ[P] P[U t | supportedGaussianMeasurableSpace μ ζ A] := by
      filter_upwards [hVt] with ω hω
      simpa [Set.indicator_of_mem htA] using hω
    have hUcond : U t =ᵐ[P] P[U t | supportedGaussianMeasurableSpace μ ζ A] := hUV.trans hVcond
    have hmeas : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] (U t) P :=
      (stronglyMeasurable_condExp (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
        (f := U t)).aestronglyMeasurable.congr hUcond.symm
    exact ⟨hmeas, fun hnot => absurd htA hnot⟩
  · have hVzero : Vpos t =ᵐ[P] (0 : Ω → ℝ) := by
      filter_upwards [hVt] with ω hω
      simpa [Set.indicator_of_notMem htA] using hω
    have hUzero : U t =ᵐ[P] (0 : Ω → ℝ) := hUV.trans hVzero
    have hmeas : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] (U t) P :=
      (aestronglyMeasurable_const (m := supportedGaussianMeasurableSpace μ ζ A) (μ := P)
        (b := (0 : ℝ))).congr hUzero.symm
    exact ⟨hmeas, fun _ => hUzero⟩

/-- [kallenberg2021], Corollary 21.12: for a variable measurable for the coordinates supported in
`A`, its process derivative vanishes on `Aᶜ × Ω`, for `μ ⊗ P`-almost every pair. -/
theorem hasMalliavinDerivativeProcess_eq_zero_on_compl {T : Type w} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : T → Ω → ℝ}
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) {A : Set T} (hA : MeasurableSet A)
    (hξA : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] ξ P) :
    ∀ᵐ p ∂((μ.restrict Aᶜ).prod P), U p.1 p.2 = 0 := by
  classical
  have hfixed := SupportTest.fixed hζ hζm hξ hA hξA
  obtain ⟨V, -, hUproc⟩ := hξ
  let U₀ : T × Ω → ℝ := hUproc.2.1.mk (Function.uncurry U)
  have hU₀_sm : StronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)] U₀ :=
    hUproc.2.1.stronglyMeasurable_mk
  have hU₀_ae : Function.uncurry U =ᵐ[μ.prod P] U₀ := hUproc.2.1.ae_eq_mk
  have hprod_le : (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ) ≤
      (inferInstance : MeasurableSpace T).prod m :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono (processMeasurableSpace_le hζm))
  have hU₀_meas : Measurable[(inferInstance : MeasurableSpace T).prod m] U₀ :=
    (stronglyMeasurable_iff_measurable.mp hU₀_sm).mono hprod_le le_rfl
  have hZ : MeasurableSet {p : T × Ω | U₀ p = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage hU₀_meas
  have hprod_mono : (μ.restrict Aᶜ).prod P ≤ μ.prod P :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hU₀_ae' : Function.uncurry U =ᵐ[(μ.restrict Aᶜ).prod P] U₀ :=
    ae_mono hprod_mono hU₀_ae
  have hU₀_zero : ∀ᵐ p ∂((μ.restrict Aᶜ).prod P), U₀ p = 0 := by
    rw [Measure.ae_prod_iff_ae_ae hZ]
    have hsec_eq := Measure.ae_ae_of_ae_prod hU₀_ae'
    have hfixed' := ae_restrict_of_ae (s := Aᶜ) hfixed
    have hnotA : ∀ᵐ t ∂μ.restrict Aᶜ, t ∉ A := ae_restrict_mem (μ := μ) hA.compl
    filter_upwards [hsec_eq, hfixed', hnotA] with t hseq hfix htA
    filter_upwards [hseq, hfix.2 htA] with ω hω hzero
    exact hω.symm.trans hzero
  filter_upwards [hU₀_zero, hU₀_ae'] with p hp hpeq
  exact hpeq.trans hp

end
end Kallenberg.Internal.MalliavinCalculus
