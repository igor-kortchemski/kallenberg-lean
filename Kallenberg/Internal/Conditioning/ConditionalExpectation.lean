/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! # Auxiliary results ([kallenberg2021], 8.1–8.3)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Conditioning

variable {Ω : Type*} {𝓕 𝓖 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem integrable_of_monotone_integral_tendsto {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (C : ℝ)
    (hF : AEStronglyMeasurable F P) (hf : ∀ n, Integrable (f n) P)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] f n) (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω)
    (htendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (F ω)))
    (hint : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 C)) : Integrable F P := by
  have hFnonneg : 0 ≤ᵐ[P] F := by
    filter_upwards [ae_all_iff.2 hnonneg, htendsto] with ω hn ht
    exact ge_of_tendsto' ht hn
  rw [← lintegral_ofReal_ne_top_iff_integrable hF hFnonneg]
  have ht : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hf n).aemeasurable.ennreal_ofReal)
      (hmono.mono fun _ h _ _ hmn ↦ ENNReal.ofReal_le_ofReal (h hmn))
      (htendsto.mono fun _ h ↦ (ENNReal.continuous_ofReal.tendsto _).comp h)
  have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) =
      (fun n ↦ ENNReal.ofReal (∫ ω, f n ω ∂P)) := by
    funext n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hnonneg n)]
  rw [heq] at ht
  have htC : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, f n ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal C)) := (ENNReal.continuous_ofReal.tendsto C).comp hint
  rw [tendsto_nhds_unique ht htC]
  exact ENNReal.ofReal_ne_top

private theorem condExp_min_tendsto (h𝓕 : 𝓕 ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f P)
    (hfnonneg : 0 ≤ f) :
    (∀ᵐ ω ∂P, Monotone fun n : ℕ ↦ (P[fun ω ↦ min (f ω) (n : ℝ) | 𝓕]) ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (P[fun ω ↦ min (f ω) (n : ℝ) | 𝓕]) ω) atTop
        (𝓝 ((P[f | 𝓕]) ω)) := by
  let f' : ℕ → Ω → ℝ := fun n ω ↦ min (f ω) (n : ℝ)
  have hf' : ∀ n, Integrable (f' n) P := fun n ↦ hf.mono_nonneg
    (hf.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    (.of_forall fun ω ↦ le_min (hfnonneg ω) (Nat.cast_nonneg n))
    (.of_forall fun _ ↦ min_le_left _ _)
  have hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ f' n ω := .of_forall fun _ _ _ hmn ↦
    min_le_min_left _ (Nat.cast_le.2 hmn)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f' n ω) atTop (𝓝 (f ω)) := by
    refine .of_forall fun ω ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (f ω)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (min_eq_left (hN.trans (Nat.cast_le.2 hn))).symm
  have htint : Tendsto (fun n ↦ ∫ ω, f' n ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hf' hf hmono htend
  have hcondmono : ∀ᵐ ω ∂P, Monotone fun n ↦ (P[f' n | 𝓕]) ω := by
    have hstep : ∀ n, P[f' n | 𝓕] ≤ᵐ[P] P[f' n.succ | 𝓕] := fun n ↦
      condExp_mono (hf' n) (hf' n.succ)
        (.of_forall fun ω ↦ min_le_min_left _ (Nat.cast_le.2 n.le_succ))
    exact (ae_all_iff.2 hstep).mono fun _ h ↦ monotone_nat_of_le_succ h
  have hbound : ∀ᵐ ω ∂P, ∀ n, (P[f' n | 𝓕]) ω ≤ (P[f | 𝓕]) ω :=
    ae_all_iff.2 fun n ↦ condExp_mono (hf' n) hf (.of_forall fun _ ↦ min_le_left _ _)
  have htcondint : Tendsto (fun n ↦ ∫ ω, (P[f' n | 𝓕]) ω ∂P) atTop
      (𝓝 (∫ ω, (P[f | 𝓕]) ω ∂P)) := by
    simpa only [integral_condExp h𝓕] using htint
  exact ⟨hcondmono, tendsto_of_integral_tendsto_of_monotone
    (fun _ ↦ integrable_condExp) integrable_condExp htcondint hcondmono hbound⟩

/-- [kallenberg2021], Theorem 8.1: existence and uniqueness of the conditional-expectation
operator on `L¹`. -/
theorem existsUnique_condExp_operator (h𝓕 : 𝓕 ≤ mΩ) :
    ∃! E : (Lp ℝ 1 P) →ₗ[ℝ] (Lp ℝ 1 P), ∀ ξ : Lp ℝ 1 P, AEStronglyMeasurable[𝓕] (E ξ) P ∧
      ∀ A, MeasurableSet[𝓕] A → ∫ ω in A, E ξ ω ∂P = ∫ ω in A, ξ ω ∂P := by
  refine ⟨(condExpL1CLM ℝ h𝓕 P).toLinearMap, fun ξ ↦
    ⟨aestronglyMeasurable_condExpL1CLM ξ, fun _ hA ↦ setIntegral_condExpL1CLM ξ hA⟩, ?_⟩
  intro E hE
  apply LinearMap.ext
  intro ξ
  apply Lp.ext
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' h𝓕
    (fun _ _ _ ↦ L1.integrable_coeFn (E ξ) |>.integrableOn)
    (fun _ _ _ ↦ L1.integrable_coeFn ((condExpL1CLM ℝ h𝓕 P) ξ) |>.integrableOn)
    (fun A hA _ ↦ ((hE ξ).2 A hA).trans (setIntegral_condExpL1CLM ξ hA).symm)
    (hE ξ).1 (aestronglyMeasurable_condExpL1CLM (F' := ℝ) (hm := h𝓕) (μ := P) ξ)

/-- [kallenberg2021], Theorem 8.1(iv): monotone convergence for conditional Lebesgue
expectations. -/
theorem condLExp_iSup_of_monotone (h𝓕 : 𝓕 ≤ mΩ) {ξ : ℕ → Ω → ℝ≥0∞}
    (hξ : ∀ n, AEMeasurable (ξ n) P) (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ ξ n ω) :
    (∀ᵐ ω ∂P, Monotone fun n ↦ (P⁻[ξ n | 𝓕]) ω) ∧
      P⁻[fun ω ↦ ⨆ n, ξ n ω | 𝓕] =ᵐ[P] fun ω ↦ ⨆ n, (P⁻[ξ n | 𝓕]) ω := by
  have hstep : ∀ n, P⁻[ξ n | 𝓕] ≤ᵐ[P] P⁻[ξ n.succ | 𝓕] := fun n ↦
    condLExp_mono (hmono.mono fun _ h ↦ h n.le_succ)
  have hmono' : ∀ᵐ ω ∂P, Monotone fun n ↦ (P⁻[ξ n | 𝓕]) ω :=
    (ae_all_iff.2 hstep).mono fun _ h ↦ monotone_nat_of_le_succ h
  refine ⟨hmono', ?_⟩
  symm
  refine ae_eq_condLExp h𝓕 P _ (by fun_prop) fun A hA ↦ ?_
  calc
    ∫⁻ ω in A, ⨆ n, (P⁻[ξ n | 𝓕]) ω ∂P = ⨆ n, ∫⁻ ω in A, (P⁻[ξ n | 𝓕]) ω ∂P :=
      lintegral_iSup' (fun n ↦ (measurable_condLExp' 𝓕 P (ξ n)).aemeasurable.restrict)
        (ae_restrict_of_ae hmono')
    _ = ⨆ n, ∫⁻ ω in A, ξ n ω ∂P :=
      iSup_congr fun n ↦ setLIntegral_condLExp h𝓕 P (ξ n) hA
    _ = ∫⁻ ω in A, ⨆ n, ξ n ω ∂P :=
      (lintegral_iSup' (fun n ↦ (hξ n).restrict) (ae_restrict_of_ae hmono)).symm

/-- [kallenberg2021], Theorem 8.1(vi): self-adjointness when all three products are
integrable. -/
theorem integral_mul_condExp_comm_of_integrable (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : Integrable ξ P)
    (hη : Integrable η P) (hξη : Integrable (fun ω ↦ ξ ω * (P[η | 𝓕]) ω) P)
    (hηξ : Integrable (fun ω ↦ η ω * (P[ξ | 𝓕]) ω) P)
    (hprod : Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω) P) :
    ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P ∧
      ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
  have _hprod := hprod
  have h₁ : P[fun ω ↦ ξ ω * (P[η | 𝓕]) ω | 𝓕] =ᵐ[P]
      fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hξη hξ
  have h₂ : P[fun ω ↦ η ω * (P[ξ | 𝓕]) ω | 𝓕] =ᵐ[P]
      fun ω ↦ (P[η | 𝓕]) ω * (P[ξ | 𝓕]) ω :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hηξ hη
  have heq : ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P =
      ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
    rw [← integral_condExp h𝓕, integral_congr_ae h₁]
  refine ⟨heq.trans ?_, heq⟩
  calc
    ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P =
        ∫ ω, P[fun ω' ↦ η ω' * (P[ξ | 𝓕]) ω' | 𝓕] ω ∂P := by
      rw [integral_congr_ae h₂]
      exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    _ = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P := integral_condExp h𝓕

private theorem integrable_condExp_products_of_nonneg (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ}
    (hξ : Integrable ξ P) (hη : Integrable η P) (hξnonneg : 0 ≤ ξ) (hηnonneg : 0 ≤ η)
    (hint : Integrable (fun ω ↦ ξ ω * (P[η | 𝓕]) ω) P) :
    Integrable (fun ω ↦ η ω * (P[ξ | 𝓕]) ω) P ∧
      Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω) P := by
  let ξ' : ℕ → Ω → ℝ := fun n ω ↦ min (ξ ω) (n : ℝ)
  let η' : ℕ → Ω → ℝ := fun n ω ↦ min (η ω) (n : ℝ)
  have hξ'nonneg : ∀ n, 0 ≤ ξ' n := fun n ω ↦
    le_min (hξnonneg ω) (Nat.cast_nonneg n)
  have hη'nonneg : ∀ n, 0 ≤ η' n := fun n ω ↦
    le_min (hηnonneg ω) (Nat.cast_nonneg n)
  have hξ' : ∀ n, Integrable (ξ' n) P := fun n ↦ hξ.mono_nonneg
    (hξ.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    (.of_forall (hξ'nonneg n)) (.of_forall fun _ ↦ min_le_left _ _)
  have hη' : ∀ n, Integrable (η' n) P := fun n ↦ hη.mono_nonneg
    (hη.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    (.of_forall (hη'nonneg n)) (.of_forall fun _ ↦ min_le_left _ _)
  have hξ'mono : ∀ᵐ ω ∂P, Monotone fun n ↦ ξ' n ω := .of_forall fun _ _ _ hmn ↦
    min_le_min_left _ (Nat.cast_le.2 hmn)
  have hη'mono : ∀ᵐ ω ∂P, Monotone fun n ↦ η' n ω := .of_forall fun _ _ _ hmn ↦
    min_le_min_left _ (Nat.cast_le.2 hmn)
  have hmin_tend (x : ℝ) : Tendsto (fun n : ℕ ↦ min x (n : ℝ)) atTop (𝓝 x) := by
    obtain ⟨N, hN⟩ := exists_nat_ge x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (min_eq_left (hN.trans (Nat.cast_le.2 hn))).symm
  have hξ'tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ' n ω) atTop (𝓝 (ξ ω)) :=
    .of_forall fun ω ↦ hmin_tend (ξ ω)
  have hη'tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ η' n ω) atTop (𝓝 (η ω)) :=
    .of_forall fun ω ↦ hmin_tend (η ω)
  obtain ⟨hξcmono, hξctend⟩ := condExp_min_tendsto h𝓕 hξ hξnonneg
  obtain ⟨hηcmono, hηctend⟩ := condExp_min_tendsto h𝓕 hη hηnonneg
  have hξcnonneg : ∀ n, 0 ≤ᵐ[P] P[ξ' n | 𝓕] := fun n ↦
    condExp_nonneg (.of_forall (hξ'nonneg n))
  have hηcnonneg : ∀ n, 0 ≤ᵐ[P] P[η' n | 𝓕] := fun n ↦
    condExp_nonneg (.of_forall (hη'nonneg n))
  have hξ'bound : ∀ n, ∀ᵐ ω ∂P, ‖ξ' n ω‖ ≤ (n : ℝ) := fun n ↦ .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hξ'nonneg n ω)]
    exact min_le_right _ _
  have hη'bound : ∀ n, ∀ᵐ ω ∂P, ‖η' n ω‖ ≤ (n : ℝ) := fun n ↦ .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hη'nonneg n ω)]
    exact min_le_right _ _
  have hI : ∀ n, Integrable (fun ω ↦ ξ' n ω * (P[η' n | 𝓕]) ω) P := fun n ↦
    integrable_condExp.bdd_mul (hξ' n).aestronglyMeasurable (hξ'bound n)
  have hJ : ∀ n, Integrable (fun ω ↦ η' n ω * (P[ξ' n | 𝓕]) ω) P := fun n ↦
    integrable_condExp.bdd_mul (hη' n).aestronglyMeasurable (hη'bound n)
  have hK : ∀ n, Integrable (fun ω ↦ (P[ξ' n | 𝓕]) ω * (P[η' n | 𝓕]) ω) P := fun n ↦
    integrable_condExp.bdd_mul
      (AEStronglyMeasurable.mono h𝓕
        (stronglyMeasurable_condExp (f := ξ' n) (m := 𝓕) (μ := P)).aestronglyMeasurable)
      (ae_bdd_abs_condExp_of_ae_bdd_abs (by simpa only [Real.norm_eq_abs] using hξ'bound n))
  have hself (n : ℕ) := integral_mul_condExp_comm_of_integrable h𝓕 (hξ' n) (hη' n)
    (hI n) (hJ n) (hK n)
  have hImono : ∀ᵐ ω ∂P, Monotone fun n ↦ ξ' n ω * (P[η' n | 𝓕]) ω := by
    filter_upwards [hξ'mono, hηcmono, ae_all_iff.2 hηcnonneg] with ω hξm hηcm hηcn m n hmn
    exact mul_le_mul (hξm hmn) (hηcm hmn) (hηcn m) (hξ'nonneg n ω)
  have hJmono : ∀ᵐ ω ∂P, Monotone fun n ↦ η' n ω * (P[ξ' n | 𝓕]) ω := by
    filter_upwards [hη'mono, hξcmono, ae_all_iff.2 hξcnonneg] with ω hηm hξcm hξcn m n hmn
    exact mul_le_mul (hηm hmn) (hξcm hmn) (hξcn m) (hη'nonneg n ω)
  have hKmono : ∀ᵐ ω ∂P, Monotone fun n ↦ (P[ξ' n | 𝓕]) ω * (P[η' n | 𝓕]) ω := by
    filter_upwards [hξcmono, hηcmono, ae_all_iff.2 hξcnonneg, ae_all_iff.2 hηcnonneg]
      with ω hξcm hηcm hξcn hηcn m n hmn
    exact mul_le_mul (hξcm hmn) (hηcm hmn) (hηcn m) (hξcn n)
  have hItend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ' n ω * (P[η' n | 𝓕]) ω) atTop
      (𝓝 (ξ ω * (P[η | 𝓕]) ω)) := by
    filter_upwards [hξ'tend, hηctend] with ω hξt hηct
    exact hξt.mul hηct
  have hJtend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ η' n ω * (P[ξ' n | 𝓕]) ω) atTop
      (𝓝 (η ω * (P[ξ | 𝓕]) ω)) := by
    filter_upwards [hη'tend, hξctend] with ω hηt hξct
    exact hηt.mul hξct
  have hKtend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[ξ' n | 𝓕]) ω * (P[η' n | 𝓕]) ω) atTop
      (𝓝 ((P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω)) := by
    filter_upwards [hξctend, hηctend] with ω hξct hηct
    exact hξct.mul hηct
  have hIint : Tendsto (fun n ↦ ∫ ω, ξ' n ω * (P[η' n | 𝓕]) ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hI hint hImono hItend
  have hJint : Tendsto (fun n ↦ ∫ ω, η' n ω * (P[ξ' n | 𝓕]) ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P)) :=
    hIint.congr' (.of_forall fun n ↦ (hself n).1)
  have hKint : Tendsto (fun n ↦ ∫ ω, (P[ξ' n | 𝓕]) ω * (P[η' n | 𝓕]) ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P)) :=
    hIint.congr' (.of_forall fun n ↦ (hself n).2)
  have hJnonneg : ∀ n, 0 ≤ᵐ[P] fun ω ↦ η' n ω * (P[ξ' n | 𝓕]) ω := by
    intro n
    filter_upwards [hξcnonneg n] with ω h
    exact mul_nonneg (hη'nonneg n ω) h
  have hKnonneg : ∀ n, 0 ≤ᵐ[P] fun ω ↦ (P[ξ' n | 𝓕]) ω * (P[η' n | 𝓕]) ω := by
    intro n
    filter_upwards [hξcnonneg n, hηcnonneg n] with ω hξn hηn
    exact mul_nonneg hξn hηn
  exact ⟨integrable_of_monotone_integral_tendsto _
      (hη.aestronglyMeasurable.mul (AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable))
      hJ hJnonneg hJmono hJtend hJint,
    integrable_of_monotone_integral_tendsto _
      ((AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable).mul
        (AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable))
      hK hKnonneg hKmono hKtend hKint⟩

/-- [kallenberg2021], Theorem 8.1(vi): self-adjointness under the absolute-product
integrability hypothesis. -/
theorem integral_mul_condExp_comm (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : Integrable ξ P)
    (hη : Integrable η P) (hint : Integrable (fun ω ↦ |ξ ω| * (P[fun ω ↦ |η ω| | 𝓕]) ω) P) :
    ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P ∧
      ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P = ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
  obtain ⟨hηξabs, hprodabs⟩ := integrable_condExp_products_of_nonneg h𝓕 hξ.abs hη.abs
    (fun ω ↦ abs_nonneg (ξ ω)) (fun ω ↦ abs_nonneg (η ω)) hint
  have hξη : Integrable (fun ω ↦ ξ ω * (P[η | 𝓕]) ω) P := hint.mono'
    (hξ.aestronglyMeasurable.mul
      (AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable)) (by
      filter_upwards [abs_condExp_ae_le_condExp_abs η] with ω h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have hηξ : Integrable (fun ω ↦ η ω * (P[ξ | 𝓕]) ω) P := hηξabs.mono'
    (hη.aestronglyMeasurable.mul
      (AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable)) (by
      filter_upwards [abs_condExp_ae_le_condExp_abs ξ] with ω h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have hprod : Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω) P := hprodabs.mono'
    ((AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable).mul
      (AEStronglyMeasurable.mono h𝓕 stronglyMeasurable_condExp.aestronglyMeasurable)) (by
      filter_upwards [abs_condExp_ae_le_condExp_abs ξ, abs_condExp_ae_le_condExp_abs η]
        with ω hξc hηc
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hξc hηc (abs_nonneg _) ((abs_nonneg _).trans hξc))
  exact integral_mul_condExp_comm_of_integrable h𝓕 hξ hη hξη hηξ hprod

/-- [kallenberg2021], Lemma 8.2(ii): the law of total covariance. -/
theorem covariance_eq_integral_condCov_add (h𝓕 : 𝓕 ≤ mΩ) {ξ η : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hη : MemLp η 2 P) :
    cov[ξ, η; P] = ∫ ω, condCov 𝓕 ξ η P ω ∂P + cov[P[ξ | 𝓕], P[η | 𝓕]; P] := by
  have hξc : MemLp (P[ξ | 𝓕]) 2 P := hξ.condExp one_le_two
  have hηc : MemLp (P[η | 𝓕]) 2 P := hη.condExp one_le_two
  have hξ' : Integrable ξ P := hξ.integrable one_le_two
  have hη' : Integrable η P := hη.integrable one_le_two
  have hξη₀ : Integrable (fun ω ↦ ξ ω * η ω) P := memLp_one_iff_integrable.1 (hξ.mul hη)
  have hξη : Integrable (fun ω ↦ ξ ω * (P[η | 𝓕]) ω) P :=
    memLp_one_iff_integrable.1 (hξ.mul hηc)
  have hηξ : Integrable (fun ω ↦ η ω * (P[ξ | 𝓕]) ω) P :=
    memLp_one_iff_integrable.1 (hη.mul hξc)
  have hξcη : Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * η ω) P :=
    memLp_one_iff_integrable.1 (hξc.mul hη)
  have hprod : Integrable (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω) P :=
    memLp_one_iff_integrable.1 (hξc.mul hηc)
  have hself := integral_mul_condExp_comm_of_integrable h𝓕 hξ' hη' hξη hηξ hprod
  have hcondCov : ∫ ω, condCov 𝓕 ξ η P ω ∂P =
      ∫ ω, ((ξ - P[ξ | 𝓕]) * (η - P[η | 𝓕])) ω ∂P := integral_condExp h𝓕
  have hmeanξ : ∫ ω, (P[ξ | 𝓕]) ω ∂P = ∫ ω, ξ ω ∂P := integral_condExp h𝓕
  have hmeanη : ∫ ω, (P[η | 𝓕]) ω ∂P = ∫ ω, η ω ∂P := integral_condExp h𝓕
  have hexpand : ∫ ω, ((ξ - P[ξ | 𝓕]) * (η - P[η | 𝓕])) ω ∂P =
      (∫ ω, ξ ω * η ω ∂P - ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P) -
        (∫ ω, (P[ξ | 𝓕]) ω * η ω ∂P - ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P) := by
    simp_rw [sub_mul, mul_sub]
    change (∫ ω, (((fun ω ↦ ξ ω * η ω) - (fun ω ↦ ξ ω * (P[η | 𝓕]) ω)) -
      ((fun ω ↦ (P[ξ | 𝓕]) ω * η ω) -
        (fun ω ↦ (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω))) ω ∂P) = _
    rw [integral_sub' (hξη₀.sub hξη) (hξcη.sub hprod),
      integral_sub' hξη₀ hξη, integral_sub' hξcη hprod]
  rw [covariance_eq_sub hξ hη, covariance_eq_sub hξc hηc, hcondCov, hexpand, hmeanξ, hmeanη]
  have hξcη' : ∫ ω, (P[ξ | 𝓕]) ω * η ω ∂P =
      ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := by
    calc
      ∫ ω, (P[ξ | 𝓕]) ω * η ω ∂P = ∫ ω, η ω * (P[ξ | 𝓕]) ω ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = ∫ ω, ξ ω * (P[η | 𝓕]) ω ∂P := hself.1.symm
      _ = ∫ ω, (P[ξ | 𝓕]) ω * (P[η | 𝓕]) ω ∂P := hself.2
  simp only [Pi.mul_apply]
  rw [hself.2, hξcη']
  ring

/-- [kallenberg2021], Lemma 8.3: conditional expectation is local in the variable and the
σ-field. -/
theorem condExp_ae_eq_restrict_of_eq_on (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) {ξ η : Ω → ℝ}
    (hξ : Integrable ξ P) (hη : Integrable η P) {A : Set Ω} (hA𝓕 : MeasurableSet[𝓕] A)
    (hA𝓖 : MeasurableSet[𝓖] A)
    (hfields : ∀ B, MeasurableSet[𝓕] (A ∩ B) ↔ MeasurableSet[𝓖] (A ∩ B))
    (hvars : ξ =ᵐ[P.restrict A] η) : P[ξ | 𝓕] =ᵐ[P.restrict A] P[η | 𝓖] := by
  have _hA𝓖 := hA𝓖
  exact (condExp_restrict_ae_eq_restrict h𝓕 hA𝓕 hξ).symm.trans
    ((condExp_congr_ae hvars).trans
      ((condExp_restrict_ae_eq_restrict h𝓕 hA𝓕 hη).trans
        (condExp_ae_eq_restrict_of_measurableSpace_eq_on h𝓕 h𝓖 hA𝓕 hfields)))

end Kallenberg.Internal.Conditioning
