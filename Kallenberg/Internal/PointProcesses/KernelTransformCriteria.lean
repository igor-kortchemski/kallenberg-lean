/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.Conditioning.ConditionalIndependence

/-! Exponential-integral criteria for Cox and Poisson processes obtained through kernel transforms.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

private lemma lintegral_ofReal_oneSubExpNeg_negLog {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Kernel S T} [IsMarkovKernel μ] (a : Measure S) {f : T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂a
      = ∫⁻ t, ENNReal.ofReal (1 - ENNReal.expNeg (f t)) ∂(a.bind μ) := by
  have hu_meas : Measurable fun t : T => ENNReal.ofReal (1 - ENNReal.expNeg (f t)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp hf))
  have hbind : a.bind μ = μ ∘ₘ a := rfl
  rw [hbind, Measure.lintegral_bind (Kernel.measurable μ).aemeasurable hu_meas.aemeasurable]
  refine lintegral_congr fun s => ?_
  set e : T → ℝ := fun t => ENNReal.expNeg (f t) with he_def
  set y : ℝ := ∫ t, e t ∂(μ s) with hy_def
  have he_meas : Measurable e := measurable_expNeg.comp hf
  have he_int : Integrable e (μ s) :=
    Integrable.of_bound he_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _)
  have h1e_int : Integrable (fun t => (1 : ℝ) - e t) (μ s) :=
    (integrable_const (1 : ℝ)).sub he_int
  have h1e_nn : 0 ≤ᵐ[μ s] fun t => (1 : ℝ) - e t :=
    Filter.Eventually.of_forall fun t => by
      simp only [Pi.zero_apply, e]
      linarith [expNeg_le_one (f t)]
  have hlin := ofReal_integral_eq_lintegral_ofReal h1e_int h1e_nn
  have hint_const : ∫ _t : T, (1 : ℝ) ∂(μ s) = 1 := by simp
  have hint_sub : ∫ t, ((1 : ℝ) - e t) ∂(μ s) = 1 - y := by
    rw [integral_sub (integrable_const (1 : ℝ)) he_int, hint_const, hy_def]
  have hy_nn : 0 ≤ y := integral_nonneg fun t => expNeg_nonneg _
  have hy_le : y ≤ 1 := by
    calc y ≤ ∫ _t : T, (1 : ℝ) ∂(μ s) :=
          integral_mono he_int (integrable_const 1) (fun t => expNeg_le_one _)
      _ = 1 := hint_const
  have hneglog : ENNReal.expNeg (ENNReal.negLog y) = y :=
    (negLog_expNeg_and_expNeg_negLog).2 y ⟨hy_nn, hy_le⟩
  calc ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.negLog y))
      = ENNReal.ofReal (1 - y) := by rw [hneglog]
    _ = ENNReal.ofReal (∫ t, ((1 : ℝ) - e t) ∂(μ s)) := by rw [hint_sub]
    _ = ∫⁻ t, ENNReal.ofReal ((1 : ℝ) - e t) ∂(μ s) := hlin
    _ = ∫⁻ t, ENNReal.ofReal (1 - ENNReal.expNeg (f t)) ∂(μ s) := rfl

/-- Conditional independence of `𝓖` and `𝓕` given `𝓗` gives the tower identity
`E[E[F | 𝓖] | 𝓗] = E[F | 𝓗]` for an integrable `𝓕`-strongly-measurable function `F`. -/
lemma condIndepField_condExp_tower {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 𝓕 𝓗 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hind : CondIndepField 𝓖 𝓕 𝓗 P)
    {F : Ω → ℝ} (hF : StronglyMeasurable[𝓕] F) (hFint : Integrable F P) :
    P[P[F | 𝓖] | 𝓗] =ᵐ[P] P[F | 𝓗] := by
  have hle_sup : 𝓕 ⊔ 𝓖 ≤ m := sup_le h𝓕 h𝓖
  have hsup : ∀ A : Set Ω, MeasurableSet[𝓗] A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 ⊔ 𝓖] =ᵐ[P]
        P[A.indicator (fun _ ↦ (1 : ℝ)) | 𝓖] :=
    (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗).1 hind
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝓗 hFint
    (fun s _ _ ↦ integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro A hA hAfin
  rw [setIntegral_condExp h𝓗 integrable_condExp hA]
  have hA_meas : MeasurableSet[m] A := h𝓗 A hA
  set φ : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ)) with hφdef
  have hφ_int : Integrable φ P := (integrable_const (1 : ℝ)).indicator hA_meas
  have hφ_le : ∀ x, φ x ≤ 1 := fun x => by
    by_cases h : x ∈ A <;> simp [φ, h]
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by
    by_cases h : x ∈ A <;> simp [φ, h]
  have hF_strong_sup : StronglyMeasurable[𝓕 ⊔ 𝓖] F := hF.mono le_sup_left
  have hF_meas : Measurable[m] F := (hF.mono h𝓕).measurable
  have hInt_φF : Integrable (fun x => φ x * F x) P := by
    have h := hFint.indicator hA_meas
    refine h.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [φ, hx]
  have hsm_condφ : StronglyMeasurable[𝓖] (P[φ | 𝓖]) := stronglyMeasurable_condExp
  have hsm_condF : StronglyMeasurable[𝓖] (P[F | 𝓖]) := stronglyMeasurable_condExp
  have hcondφ_le : P[φ | 𝓖] ≤ᵐ[P] fun _ => (1 : ℝ) := by
    have h := condExp_mono (m := 𝓖) hφ_int (integrable_const 1) (Filter.Eventually.of_forall hφ_le)
    filter_upwards [h] with x hx
    rw [condExp_const h𝓖 (1 : ℝ)] at hx
    exact hx
  have hcondφ_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[φ | 𝓖] :=
    condExp_nonneg (Filter.Eventually.of_forall hφ_nn)
  have hcondφ_abs : ∀ᵐ x ∂P, ‖P[φ | 𝓖] x‖ ≤ 1 := by
    filter_upwards [hcondφ_le, hcondφ_nn] with x h1 h0
    have h0' : (0 : ℝ) ≤ P[φ | 𝓖] x := h0
    have h1' : P[φ | 𝓖] x ≤ 1 := h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1'⟩
  have hInt_condφF : Integrable (fun x => P[φ | 𝓖] x * F x) P := by
    refine Integrable.mono' hFint.norm ?_ ?_
    · exact (hsm_condφ.mono h𝓖).measurable.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable
    · filter_upwards [hcondφ_abs] with x hx
      have hx' : |P[φ | 𝓖] x| ≤ 1 := by simpa [Real.norm_eq_abs] using hx
      calc ‖P[φ | 𝓖] x * F x‖ = |P[φ | 𝓖] x * F x| := Real.norm_eq_abs _
        _ = |P[φ | 𝓖] x| * |F x| := abs_mul _ _
        _ ≤ 1 * |F x| := by gcongr
        _ = |F x| := one_mul _
        _ = ‖F x‖ := (Real.norm_eq_abs _).symm
  have hInt_φcondF : Integrable (fun x => φ x * P[F | 𝓖] x) P := by
    have h0 : Integrable (fun x => P[F | 𝓖] x) P := integrable_condExp
    have h := h0.indicator hA_meas
    refine h.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [φ, hx]
  have e1 : ∫ x, P[φ * F | 𝓕 ⊔ 𝓖] x ∂P = ∫ x, φ x * F x ∂P :=
    integral_condExp hle_sup
  have e2 : P[φ * F | 𝓕 ⊔ 𝓖] =ᵐ[P] P[φ | 𝓕 ⊔ 𝓖] * F :=
    condExp_mul_of_stronglyMeasurable_right hF_strong_sup hInt_φF hφ_int
  have e3 : P[φ | 𝓕 ⊔ 𝓖] =ᵐ[P] P[φ | 𝓖] := hsup A hA
  have e4 : ∫ x, P[P[φ | 𝓖] * F | 𝓖] x ∂P = ∫ x, P[φ | 𝓖] x * F x ∂P :=
    integral_condExp h𝓖
  have e5 : P[P[φ | 𝓖] * F | 𝓖] =ᵐ[P] P[φ | 𝓖] * P[F | 𝓖] :=
    condExp_mul_of_stronglyMeasurable_left hsm_condφ hInt_condφF hFint
  have e6 : P[φ * P[F | 𝓖] | 𝓖] =ᵐ[P] P[φ | 𝓖] * P[F | 𝓖] :=
    condExp_mul_of_stronglyMeasurable_right hsm_condF hInt_φcondF hφ_int
  have e7 : ∫ x, P[φ * P[F | 𝓖] | 𝓖] x ∂P = ∫ x, φ x * P[F | 𝓖] x ∂P :=
    integral_condExp h𝓖
  calc ∫ x in A, P[F | 𝓖] x ∂P
      = ∫ x, φ x * P[F | 𝓖] x ∂P := by
        rw [← integral_indicator hA_meas]
        congr 1
        funext x
        by_cases hx : x ∈ A <;> simp [φ, hx]
    _ = ∫ x, P[φ * P[F | 𝓖] | 𝓖] x ∂P := e7.symm
    _ = ∫ x, P[φ | 𝓖] x * P[F | 𝓖] x ∂P := integral_congr_ae e6
    _ = ∫ x, P[P[φ | 𝓖] * F | 𝓖] x ∂P := integral_congr_ae e5.symm
    _ = ∫ x, P[φ | 𝓖] x * F x ∂P := e4
    _ = ∫ x, P[φ | 𝓕 ⊔ 𝓖] x * F x ∂P := by
        apply integral_congr_ae
        filter_upwards [e3] with x hx using by rw [hx]
    _ = ∫ x, P[φ * F | 𝓕 ⊔ 𝓖] x ∂P := integral_congr_ae e2.symm
    _ = ∫ x, φ x * F x ∂P := e1
    _ = ∫ x in A, F x ∂P := by
        rw [← integral_indicator hA_meas]
        congr 1
        funext x
        by_cases hx : x ∈ A <;> simp [φ, hx]

private lemma condExp_expNeg_eta {Ω S T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {μ : Kernel S T} [IsMarkovKernel μ]
    {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ μ P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {f : T → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω) := by
  classical
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω)
  let g : S → ℝ≥0∞ := fun s => ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, g s ∂ξ ω)
  let Hη : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (g s)) ∂η ω)
  let b : Ω → Measure T := fun ω => (η ω).bind μ
  let Hb : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, ENNReal.ofReal (1 - ENNReal.expNeg (f t)) ∂b ω)
  -- measurabilities
  have hy_meas : Measurable fun s : S => ∫ t, ENNReal.expNeg (f t) ∂μ s :=
    measurable_integral_expNeg_kernel hf
  have hg_meas : Measurable g := measurable_negLog.comp hy_meas
  have hF_meas : Measurable F :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hf).comp hζ.target.measurable)
  have hF_comap : Measurable[MeasurableSpace.comap ζ inferInstance] F :=
    (measurable_expNeg.comp (Measure.measurable_lintegral hf)).comp (comap_measurable ζ)
  have hF_strong : StronglyMeasurable[MeasurableSpace.comap ζ inferInstance] F :=
    hF_comap.stronglyMeasurable
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hb_meas : Measurable b :=
    (Measure.measurable_bind' (Kernel.measurable μ)).comp hξ.directing.measurable
  have hb_comapη : Measurable[MeasurableSpace.comap η inferInstance] b :=
    (Measure.measurable_bind' (Kernel.measurable μ)).comp (comap_measurable η)
  have hb_le : MeasurableSpace.comap b inferInstance ≤ MeasurableSpace.comap η inferInstance :=
    hb_comapη.comap_le
  have hη_le : MeasurableSpace.comap η inferInstance ≤ m := hξ.directing.measurable.comap_le
  have hHb_meas : Measurable Hb :=
    measurable_expNeg.comp ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp hf)))).comp hb_meas)
  have hHb_comap : Measurable[MeasurableSpace.comap b inferInstance] Hb :=
    (measurable_expNeg.comp (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp hf))))).comp
      (comap_measurable b)
  have hHb_strong : StronglyMeasurable[MeasurableSpace.comap b inferInstance] Hb :=
    hHb_comap.stronglyMeasurable
  have hHb_int : Integrable Hb P := by
    refine Integrable.of_bound hHb_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  -- step 1: 15.2 (iii)
  have hFξ : P[F | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] G := by
    have h := condExp_expNeg_of_isKernelTransform hζ (hf := hf)
    simpa [F, G, g] using h
  -- step 2: 15.2 (ii)
  have hGη : P[G | MeasurableSpace.comap η inferInstance] =ᵐ[P] Hη := by
    have h := condExp_expNeg_of_isCoxProcess hξ (f := g) hg_meas
    simpa [G, Hη] using h
  -- step 3: conditional independence + tower to condition on η
  have hFη : P[F | MeasurableSpace.comap η inferInstance] =ᵐ[P] Hη := by
    have htower := condIndepField_condExp_tower hξ.measurable.comap_le
      hζ.target.measurable.comap_le hη_le hind hF_strong hF_int
    have h1 : P[P[F | MeasurableSpace.comap ξ inferInstance] |
        MeasurableSpace.comap η inferInstance] =ᵐ[P]
        P[G | MeasurableSpace.comap η inferInstance] := condExp_congr_ae hFξ
    exact htower.symm.trans (h1.trans hGη)
  exact hFη

private lemma condExp_expNeg_isCoxProcess_isKernelTransform {Ω S T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {μ : Kernel S T} [IsMarkovKernel μ]
    {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ μ P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {f : T → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω) |
        MeasurableSpace.comap (fun ω => (η ω).bind μ) inferInstance] =ᵐ[P]
      fun ω => ENNReal.expNeg (∫⁻ t, ENNReal.ofReal (1 - ENNReal.expNeg (f t)) ∂((η ω).bind μ)) := by
  classical
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω)
  let b : Ω → Measure T := fun ω => (η ω).bind μ
  let Hb : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, ENNReal.ofReal (1 - ENNReal.expNeg (f t)) ∂b ω)
  have hFη := condExp_expNeg_eta hξ hζ hind hf
  have hb_meas : Measurable b :=
    (Measure.measurable_bind' (Kernel.measurable μ)).comp hξ.directing.measurable
  have hb_comapη : Measurable[MeasurableSpace.comap η inferInstance] b :=
    (Measure.measurable_bind' (Kernel.measurable μ)).comp (comap_measurable η)
  have hb_le : MeasurableSpace.comap b inferInstance ≤ MeasurableSpace.comap η inferInstance :=
    hb_comapη.comap_le
  have hη_le : MeasurableSpace.comap η inferInstance ≤ m := hξ.directing.measurable.comap_le
  have hHb_meas : Measurable Hb :=
    measurable_expNeg.comp ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp hf)))).comp hb_meas)
  have hHb_comap : Measurable[MeasurableSpace.comap b inferInstance] Hb :=
    (measurable_expNeg.comp (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp hf))))).comp
      (comap_measurable b)
  have hHb_strong : StronglyMeasurable[MeasurableSpace.comap b inferInstance] Hb :=
    hHb_comap.stronglyMeasurable
  have hHb_int : Integrable Hb P := by
    refine Integrable.of_bound hHb_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hHη_eq : (fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
      (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω)) = Hb := by
    funext ω
    simp only [Hb, b]
    congr 1
    exact lintegral_ofReal_oneSubExpNeg_negLog (μ := μ) (η ω) hf
  have htower_b : P[P[F | MeasurableSpace.comap η inferInstance] |
      MeasurableSpace.comap b inferInstance] =ᵐ[P]
      P[F | MeasurableSpace.comap b inferInstance] :=
    condExp_condExp_of_le hb_le hη_le
  have h1b : P[P[F | MeasurableSpace.comap η inferInstance] |
      MeasurableSpace.comap b inferInstance] =ᵐ[P] P[Hb | MeasurableSpace.comap b inferInstance] := by
    have h := condExp_congr_ae (m := MeasurableSpace.comap b inferInstance) hFη
    rwa [hHη_eq] at h
  have h2b : P[Hb | MeasurableSpace.comap b inferInstance] =ᵐ[P] Hb :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (μ := P) (hb_le.trans hη_le) hHb_strong hHb_int)
  exact htower_b.symm.trans (h1b.trans h2b)

private lemma integral_expNeg_indicator {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Kernel S T} [IsMarkovKernel μ] {B : Set T} (hB : MeasurableSet B) (s : S) :
    ∫ t, ENNReal.expNeg (B.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂μ s
      = 1 - (1 - Real.exp (-1)) * (μ s B).toReal := by
  classical
  let α : ℝ := 1 - Real.exp (-1)
  have hpt : ∀ t : T, ENNReal.expNeg (B.indicator (fun _ => (1 : ℝ≥0∞)) t) =
      (1 : ℝ) - α * (if t ∈ B then (1 : ℝ) else 0) := by
    intro t
    by_cases ht : t ∈ B
    · have hft : B.indicator (fun _ => (1 : ℝ≥0∞)) t = 1 := by simp [ht]
      rw [hft]
      have h1 : ENNReal.expNeg (1 : ℝ≥0∞) = Real.exp (-1) := by
        unfold ENNReal.expNeg
        simp
      rw [h1]
      simp [ht, α]
    · have hft : B.indicator (fun _ => (1 : ℝ≥0∞)) t = 0 := by simp [ht]
      rw [hft]
      have h0 : ENNReal.expNeg (0 : ℝ≥0∞) = 1 := by
        unfold ENNReal.expNeg
        simp
      rw [h0]
      simp [ht]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hInt1 : Integrable (fun _ : T => (1 : ℝ)) (μ s) := integrable_const 1
  have hInt2 : Integrable (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) (μ s) := by
    have h : (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) =
        fun t => α * B.indicator (fun _ => (1 : ℝ)) t := rfl
    rw [h]
    exact (integrable_const (1 : ℝ)).indicator hB |>.const_mul α
  rw [integral_sub hInt1 hInt2]
  have h1 : ∫ _t : T, (1 : ℝ) ∂(μ s) = 1 := by simp
  have h2 : ∫ t : T, α * (if t ∈ B then (1 : ℝ) else 0) ∂(μ s) = α * (μ s B).toReal := by
    have h : (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) =
        fun t => α * B.indicator (fun _ => (1 : ℝ)) t := rfl
    rw [h, integral_const_mul, integral_indicator_const (1 : ℝ) hB]
    simp [Measure.real]
  rw [h1, h2]

private lemma ofReal_oneSubExpNeg_negLog_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Kernel S T} [IsMarkovKernel μ] {B : Set T} (hB : MeasurableSet B) (s : S) :
    ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.negLog
        (∫ t, ENNReal.expNeg (B.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂μ s)))
      = ENNReal.ofReal (1 - Real.exp (-1)) * μ s B := by
  set y := ∫ t, ENNReal.expNeg (B.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂μ s
  set α : ℝ := 1 - Real.exp (-1)
  set p : ℝ := (μ s B).toReal
  have hy_eq : y = 1 - α * p := integral_expNeg_indicator hB s
  have hBle1 : μ s B ≤ 1 := by
    calc μ s B ≤ (μ s) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    have h : p ≤ (1 : ℝ) := by
      have := ENNReal.toReal_mono (by simp) hBle1
      simpa using this
    exact h
  have hB_eq : μ s B = ENNReal.ofReal p :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hBle1)).symm
  have hy_nn : 0 ≤ y := integral_nonneg fun t => expNeg_nonneg _
  have hy_le : y ≤ 1 := by
    calc y ≤ ∫ _t : T, (1 : ℝ) ∂(μ s) :=
          integral_mono
            (Integrable.of_bound (measurable_expNeg.comp (measurable_const.indicator hB)).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun t => by
                rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
                exact expNeg_le_one _))
            (integrable_const 1) (fun t => expNeg_le_one _)
      _ = 1 := by simp
  have hneglog : ENNReal.expNeg (ENNReal.negLog y) = y :=
    (negLog_expNeg_and_expNeg_negLog).2 y ⟨hy_nn, hy_le⟩
  have hα_nn : 0 ≤ α := by
    dsimp [α]
    have hlt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_pos (-1)]
  have hval : 1 - ENNReal.expNeg (ENNReal.negLog y) = α * p := by
    rw [hneglog, hy_eq]
    ring
  rw [hval, ENNReal.ofReal_mul hα_nn, ← hB_eq]

private lemma ae_bind_isBoundedlyFinite {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T] [Bornology S] [Bornology T]
    [LocalizedSpace T]
    {η : Ω → Measure S} (hη : IsRandomMeasure η P) {μ : Kernel S T} [IsMarkovKernel μ]
    {ζ : Ω → Measure T} (hζ : IsPointProcess ζ P)
    (hcond : ∀ f : T → ℝ≥0∞, Measurable f →
      P[fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
          (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω)) :
    ∀ᵐ ω ∂P, ((η ω).bind μ).IsBoundedlyFinite := by
  classical
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, (η ω).bind μ (LocalizedSpace.seq T n) < ∞ := by
    intro n
    set B : Set T := LocalizedSpace.seq T n with hBdef
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
    let f : T → ℝ≥0∞ := B.indicator (fun _ => (1 : ℝ≥0∞))
    have hf : Measurable f := measurable_const.indicator hB
    have hcond_f := hcond f hf
    let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, f t ∂ζ ω)
    have hF_eq : ∀ ω, F ω = ENNReal.expNeg (ζ ω B) := by
      intro ω
      simp only [F, f]
      congr 1
      rw [lintegral_indicator_const hB]
      simp
    have hF_meas : Measurable F :=
      measurable_expNeg.comp ((Measure.measurable_lintegral hf).comp hζ.measurable)
    have hF_int : Integrable F P := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    have hF_pos : ∀ᵐ ω ∂P, 0 < F ω := by
      filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
      rw [hF_eq ω]
      exact (expNeg_pos_iff _).2 (hω.measure_lt_top_of_isBounded hBb).ne
    have hcond_pos : ∀ᵐ ω ∂P, 0 < P[F | MeasurableSpace.comap η inferInstance] ω :=
      condExp_pos_of_ae_pos hη.measurable.comap_le hF_int hF_pos
    have hG_pos : ∀ᵐ ω ∂P, 0 < ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω) := by
      filter_upwards [hcond_pos, hcond_f] with ω h1 h2
      rw [← h2]
      exact h1
    have hG_fin : ∀ᵐ ω ∂P, ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω < ∞ := by
      filter_upwards [hG_pos] with ω hω
      exact lt_top_iff_ne_top.mpr ((expNeg_pos_iff _).1 hω)
    have hlin_eq : ∀ ω, ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂μ s))) ∂η ω
          = ENNReal.ofReal (1 - Real.exp (-1)) * ((η ω).bind μ B) := by
      intro ω
      rw [Measure.bind_apply hB (Kernel.measurable μ).aemeasurable]
      rw [← lintegral_const_mul _ (Kernel.measurable_coe μ hB)]
      refine lintegral_congr fun s => ?_
      exact ofReal_oneSubExpNeg_negLog_eq (μ := μ) hB s
    have hα_pos : 0 < 1 - Real.exp (-1) := by
      have hlt : Real.exp (-1) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hα0 : ENNReal.ofReal (1 - Real.exp (-1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
    have hαtop : ENNReal.ofReal (1 - Real.exp (-1)) ≠ ∞ := ENNReal.ofReal_ne_top
    filter_upwards [hG_fin] with ω hω
    have hle : ENNReal.ofReal (1 - Real.exp (-1)) * ((η ω).bind μ B) < ∞ := by
      rw [← hlin_eq ω]
      exact hω
    have hx : ((η ω).bind μ B) = (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹ *
        (ENNReal.ofReal (1 - Real.exp (-1)) * ((η ω).bind μ B)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hα0 hαtop, one_mul]
    rw [hx]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hα0)) hle
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, (η ω).bind μ (LocalizedSpace.seq T n) < ∞ := ae_all_iff.2 hstep
  filter_upwards [hall] with ω hω
  exact (Measure.isBoundedlyFinite_iff_seq).2 hω

section Mapping

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
  [MeasurableSpace U] [Bornology U] [LocalizedSpace U]

/-- [kallenberg2021], Theorem 15.3 (i): let `ξ` be a Cox process on `S` directed by `η`, and `ζ` a
`μ`-transform of `ξ`, conditionally independent of `η` given `ξ`. Then `ζ` is a Cox process on `T`
directed by `η μ`. -/
theorem isCoxProcess_of_isKernelTransform {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {μ : Kernel S T}
    [IsMarkovKernel μ] {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ μ P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P) :
    IsCoxProcess ζ (fun ω ↦ (η ω).bind μ) P := by
  have hb_rm : IsRandomMeasure (fun ω ↦ (η ω).bind μ) P := by
    refine ⟨?_, ?_⟩
    · exact (Measure.measurable_bind' (Kernel.measurable μ)).comp hξ.directing.measurable
    · exact ae_bind_isBoundedlyFinite hξ.directing hζ.target
        (fun f hf => condExp_expNeg_eta hξ hζ hind hf)
  refine (isCoxProcess_iff_condExp_expNeg (ξ := ζ) (η := fun ω ↦ (η ω).bind μ)
    hζ.target.measurable hb_rm).2 ?_
  intro f hf hfsupp
  simpa using condExp_expNeg_isCoxProcess_isKernelTransform hξ hζ hind (f := fun t => (f t : ℝ≥0∞))
    hf.coe_nnreal_ennreal

end Mapping

private lemma condIndepField_bot {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓖 𝓕 : MeasurableSpace Ω) (h𝓖 : 𝓖 ≤ m) :
    CondIndepField 𝓖 𝓕 ⊥ P := by
  intro A B hA hB
  rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl
  · have hB0 : (∅ : Set Ω).indicator (fun _ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
      ext x; simp
    have hAB : A ∩ ∅ = (∅ : Set Ω) := by simp
    have hcz : P[fun _ : Ω => (0 : ℝ) | 𝓖] = fun _ => (0 : ℝ) := condExp_zero
    rw [hAB, hB0, hcz]
    filter_upwards with x
    simp
  · have hB1 : (Set.univ : Set Ω).indicator (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
      ext x; simp
    have hAB : A ∩ Set.univ = A := by simp
    rw [hAB, hB1, condExp_const h𝓖 (1 : ℝ)]
    filter_upwards with x
    simp

section Mapping2

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
  [MeasurableSpace U] [Bornology U] [LocalizedSpace U]

/-- [kallenberg2021], Theorem 15.3 (i), for a Poisson process. -/
theorem isPoissonProcess_of_isKernelTransform {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {ν : Kernel S T} [IsMarkovKernel ν] {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ ν P) :
    (μ.bind ν).IsBoundedlyFinite ∧ IsPoissonProcess ζ (μ.bind ν) P := by
  have hξcox : IsCoxProcess ξ (fun _ : Ω => μ) P :=
    (isCoxProcess_const_iff (ξ := ξ) (μ := μ)).2 hξ
  have hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap (fun _ : Ω => μ) inferInstance) P := by
    have hbot : MeasurableSpace.comap (fun _ : Ω => μ) inferInstance = ⊥ := by
      simp [MeasurableSpace.comap_const]
    rw [hbot]
    exact condIndepField_bot (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      hξcox.measurable.comap_le
  have hcox : IsCoxProcess ζ (fun ω => ((fun _ : Ω => μ) ω).bind ν) P :=
    isCoxProcess_of_isKernelTransform hξcox hζ hind
  have hbf : (μ.bind ν).IsBoundedlyFinite := by
    by_contra h
    have h' := hcox.directing.ae_isBoundedlyFinite
    rw [ae_iff] at h'
    have hset : {ω : Ω | ¬ (μ.bind ν).IsBoundedlyFinite} = Set.univ := by
      ext ω; simp [h]
    rw [hset, measure_univ] at h'
    exact one_ne_zero h'
  have : (μ.bind ν).IsBoundedlyFinite := hbf
  exact ⟨hbf, (isCoxProcess_const_iff (ξ := ζ) (μ := μ.bind ν)).1 hcox⟩

/-- [kallenberg2021], before Theorem 15.3: randomizations preserve the Poisson property. -/
theorem isPoissonProcess_of_isRandomization {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {ρ : Kernel S T} [IsMarkovKernel ρ] {ζ : Ω → Measure (S × T)}
    (hζ : IsRandomization ζ ξ ρ P) :
    (μ ⊗ₘ ρ).IsBoundedlyFinite ∧ IsPoissonProcess ζ (μ ⊗ₘ ρ) P := by
  have hmarkov : IsMarkovKernel (randomizationKernel ρ) := by
    unfold randomizationKernel
    infer_instance
  have : IsMarkovKernel (randomizationKernel ρ) := hmarkov
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have h := isPoissonProcess_of_isKernelTransform (T := S × T) (ν := randomizationKernel ρ) hξ hζ
  have hbind : μ.bind (randomizationKernel ρ) = μ ⊗ₘ ρ := by
    rw [Measure.compProd_eq_comp_prod]
    rfl
  rw [hbind] at h
  exact h

end Mapping2

end Kallenberg.Internal.PointProcesses
