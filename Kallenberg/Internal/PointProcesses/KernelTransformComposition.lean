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
public import Kallenberg.Internal.PointProcesses.KernelTransformCriteria

/-! # Auxiliary results ([kallenberg2021], 15.3)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.LaplaceTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

private lemma expNeg_integral_kernel_comp {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U] {μ : Kernel S T} [IsMarkovKernel μ] {ν : Kernel T U} [IsMarkovKernel ν]
    {f : U → ℝ≥0∞} (hf : Measurable f) (s : S) :
    (∫ t, ENNReal.expNeg (ENNReal.negLog (∫ u, ENNReal.expNeg (f u) ∂ν t)) ∂μ s)
      = ∫ u, ENNReal.expNeg (f u) ∂(ν ∘ₖ μ) s := by
  set y : T → ℝ := fun t => ∫ u, ENNReal.expNeg (f u) ∂ν t
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf
  have hy_mem : ∀ t : T, y t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    have he_meas : Measurable fun u : U => ENNReal.expNeg (f u) := measurable_expNeg.comp hf
    have he_int : Integrable (fun u : U => ENNReal.expNeg (f u)) (ν t) :=
      Integrable.of_bound he_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
    refine ⟨integral_nonneg fun u => expNeg_nonneg _, ?_⟩
    calc y t ≤ ∫ _u : U, (1 : ℝ) ∂ν t :=
          integral_mono he_int (integrable_const 1) (fun u => expNeg_le_one _)
      _ = 1 := by simp
  have hpt : ∀ t : T, ENNReal.expNeg (ENNReal.negLog (y t)) = y t :=
    fun t => (negLog_expNeg_and_expNeg_negLog).2 (y t) (hy_mem t)
  -- convert Bochner integrals to lintegrals
  have he_meas : Measurable fun u : U => ENNReal.expNeg (f u) := measurable_expNeg.comp hf
  have hg_meas : Measurable fun u : U => ENNReal.ofReal (ENNReal.expNeg (f u)) :=
    ENNReal.measurable_ofReal.comp he_meas
  have hint_left : Integrable (fun t : T => y t) (μ s) := by
    refine Integrable.of_bound hy_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hy_mem t).1]
    exact (hy_mem t).2
  have hleft_nn : 0 ≤ᵐ[μ s] fun t : T => y t :=
    Filter.Eventually.of_forall fun t => (hy_mem t).1
  have hstep1 : ENNReal.ofReal (∫ t, y t ∂μ s) = ∫⁻ t, ∫⁻ u, ENNReal.ofReal (ENNReal.expNeg (f u)) ∂ν t ∂μ s := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_left hleft_nn]
    refine lintegral_congr fun t => ?_
    have hint_t : Integrable (fun u : U => ENNReal.expNeg (f u)) (ν t) :=
      Integrable.of_bound he_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
    have h0 : 0 ≤ᵐ[ν t] fun u : U => ENNReal.expNeg (f u) :=
      Filter.Eventually.of_forall fun u => expNeg_nonneg _
    change ENNReal.ofReal (∫ u, ENNReal.expNeg (f u) ∂ν t) = _
    exact (ofReal_integral_eq_lintegral_ofReal hint_t h0)
  have hint_right : Integrable (fun u : U => ENNReal.expNeg (f u)) ((ν ∘ₖ μ) s) := by
    have hmarkov : IsProbabilityMeasure ((ν ∘ₖ μ) s) := by
      rw [Kernel.comp_apply]
      infer_instance
    refine Integrable.of_bound he_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hright_nn : 0 ≤ᵐ[(ν ∘ₖ μ) s] fun u : U => ENNReal.expNeg (f u) :=
    Filter.Eventually.of_forall fun u => expNeg_nonneg _
  have hstep2 : ENNReal.ofReal (∫ u, ENNReal.expNeg (f u) ∂(ν ∘ₖ μ) s)
      = ∫⁻ t, ∫⁻ u, ENNReal.ofReal (ENNReal.expNeg (f u)) ∂ν t ∂μ s := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_right hright_nn]
    rw [Kernel.comp_apply]
    have hbind : (μ s).bind ν = ν ∘ₘ (μ s) := rfl
    rw [hbind, Measure.lintegral_bind (Kernel.measurable ν).aemeasurable hg_meas.aemeasurable]
  change ∫ t, ENNReal.expNeg (ENNReal.negLog (y t)) ∂μ s = ∫ u, ENNReal.expNeg (f u) ∂(ν ∘ₖ μ) s
  have hpt_int : (∫ t, ENNReal.expNeg (ENNReal.negLog (y t)) ∂μ s) = ∫ t, y t ∂μ s := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact hpt t
  rw [hpt_int]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (hy_mem t).1)
    (integral_nonneg fun u => expNeg_nonneg _)).1 (hstep1.trans hstep2.symm)

private lemma condExp_expNeg_comp {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    [MeasurableSpace U] [Bornology U] [LocalizedSpace U]
    {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P)
    {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U} (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {f : U → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω => ENNReal.expNeg (∫⁻ u, f u ∂ζ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog
        (∫ u, ENNReal.expNeg (f u) ∂(ν ∘ₖ μ) s) ∂η ω) := by
  classical
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ u, f u ∂ζ ω)
  let y : T → ℝ := fun t => ∫ u, ENNReal.expNeg (f u) ∂ν t
  let h : T → ℝ≥0∞ := fun t => ENNReal.negLog (y t)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, h t ∂ξ ω)
  let H : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (h t) ∂μ s) ∂η ω)
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf
  have hh_meas : Measurable h := measurable_negLog.comp hy_meas
  have hFG : P[F | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] G := by
    have hh := condExp_expNeg_of_isKernelTransform hζ (f := f) hf
    simpa [F, G, h, y] using hh
  have hGH : P[G | MeasurableSpace.comap η inferInstance] =ᵐ[P] H := by
    have hh := condExp_expNeg_of_isKernelTransform hξ (f := h) hh_meas
    simpa [G, H] using hh
  have hF_comap : Measurable[MeasurableSpace.comap ζ inferInstance] F :=
    (measurable_expNeg.comp (Measure.measurable_lintegral hf)).comp (comap_measurable ζ)
  have hF_strong : StronglyMeasurable[MeasurableSpace.comap ζ inferInstance] F :=
    hF_comap.stronglyMeasurable
  have hF_meas : Measurable F :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hf).comp hζ.target.measurable)
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have htower := condIndepField_condExp_tower hξ.target.measurable.comap_le
    hζ.target.measurable.comap_le hξ.source.measurable.comap_le hind hF_strong hF_int
  have h1 : P[P[F | MeasurableSpace.comap ξ inferInstance] |
      MeasurableSpace.comap η inferInstance] =ᵐ[P] P[G | MeasurableSpace.comap η inferInstance] :=
    condExp_congr_ae hFG
  have hFH : P[F | MeasurableSpace.comap η inferInstance] =ᵐ[P] H :=
    htower.symm.trans (h1.trans hGH)
  have hH_eq : H =ᵐ[P] fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog
      (∫ u, ENNReal.expNeg (f u) ∂(ν ∘ₖ μ) s) ∂η ω) := by
    filter_upwards with ω
    simp only [H]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [expNeg_integral_kernel_comp (μ := μ) (ν := ν) hf s]
  exact hFH.trans hH_eq

private lemma setIntegral_expNeg_comp_eq_transformKernel {Ω S T U : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    [MeasurableSpace U] [Bornology U] [LocalizedSpace U]
    {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P)
    {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U} (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {A : Set (Measure S)} (hA : MeasurableSet A) {f : U → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω in η ⁻¹' A, ENNReal.expNeg (∫⁻ u, f u ∂ζ ω) ∂P =
      ∫ ω in η ⁻¹' A,
        (∫ m : Measure U, ENNReal.expNeg (∫⁻ u, f u ∂m) ∂transformKernel (ν ∘ₖ μ) (η ω)) ∂P := by
  classical
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ u, f u ∂ζ ω)
  let K : Ω → ℝ := fun ω =>
    ∫ m : Measure U, ENNReal.expNeg (∫⁻ u, f u ∂m) ∂transformKernel (ν ∘ₖ μ) (η ω)
  have hF_meas : Measurable F :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hf).comp hζ.target.measurable)
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hAη : MeasurableSet (η ⁻¹' A) := hA.preimage hξ.source.measurable
  have hAcomap : MeasurableSet[MeasurableSpace.comap η inferInstance] (η ⁻¹' A) := ⟨A, hA, rfl⟩
  have hset : ∫ ω in η ⁻¹' A, F ω ∂P =
      ∫ ω in η ⁻¹' A, P[F | MeasurableSpace.comap η inferInstance] ω ∂P :=
    (setIntegral_condExp hξ.source.measurable.comap_le hF_int hAcomap).symm
  have hcond := condExp_expNeg_comp hξ hζ hind hf
  have hcondK : P[F | MeasurableSpace.comap η inferInstance] =ᵐ[P] K := by
    filter_upwards [hcond, hξ.source.ae_isBoundedlyFinite, hξ.source.ae_isPointMeasure]
      with ω hω hbf hpt
    rw [hω]
    dsimp only [K]
    exact (integral_expNeg_transformKernel (ν := ν ∘ₖ μ) hf hbf hpt).symm
  calc
    ∫ ω in η ⁻¹' A, F ω ∂P
        = ∫ ω in η ⁻¹' A, P[F | MeasurableSpace.comap η inferInstance] ω ∂P := hset
    _ = ∫ ω in η ⁻¹' A, K ω ∂P := by
        apply setIntegral_congr_ae hAη
        filter_upwards [hcondK] with ω hω _
        exact hω

private lemma integral_expNeg_cond_eq_bind {Ω S T U : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    [MeasurableSpace U] [Bornology U] [LocalizedSpace U]
    {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P)
    {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U} (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {A : Set (Measure S)} (hA : MeasurableSet A)
    {f : U → ℝ≥0} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂(ProbabilityTheory.cond P (η ⁻¹' A))
      = ∫ m : Measure U, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂m)
          ∂(((ProbabilityTheory.cond P (η ⁻¹' A)).map η).bind (transformKernel (ν ∘ₖ μ))) := by
  classical
  let P_A : Measure Ω := ProbabilityTheory.cond P (η ⁻¹' A)
  let κ : Kernel (Measure S) (Measure U) := transformKernel (ν ∘ₖ μ)
  let Q_A : Measure (Measure U) := (P_A.map η).bind κ
  have hκmarkov : IsMarkovKernel κ :=
    (isTransformKernel_transformKernel (ν ∘ₖ μ)).1.isMarkovKernel
  let F : Measure U → ℝ := fun m => ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂m)
  have hf_enn : Measurable (fun u : U => (f u : ℝ≥0∞)) := hf.coe_nnreal_ennreal
  have hF_meas : Measurable F :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf_enn)
  have hF0 : ∀ m, 0 ≤ F m := fun m => expNeg_nonneg _
  have hF1 : ∀ m, F m ≤ 1 := fun m => expNeg_le_one _
  have hstep := setIntegral_expNeg_comp_eq_transformKernel hξ hζ hind hA hf_enn
  have hL : ∫ ω, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P_A =
      (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
        ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P :=
    integral_cond_eq (fun ω => ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω))
  have hK_meas : Measurable (fun a : Measure S => ∫ m : Measure U, F m ∂κ a) :=
    hF_meas.stronglyMeasurable.integral_kernel.measurable
  have hR : ∫ m : Measure U, F m ∂Q_A =
      (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
        (∫ m : Measure U, F m ∂κ (η ω)) ∂P := by
    dsimp only [Q_A]
    rw [integral_bind_of_mem_Icc hF_meas hF0 hF1]
    rw [integral_map hξ.source.measurable.aemeasurable hK_meas.aestronglyMeasurable]
    rw [integral_cond_eq (fun ω => ∫ m : Measure U, F m ∂κ (η ω))]
  calc
    ∫ ω, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P_A
        = (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
            ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P := hL
    _ = (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
          (∫ m : Measure U, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂m) ∂κ (η ω)) ∂P := by
        rw [hstep]
    _ = ∫ m : Measure U, F m ∂Q_A := hR.symm

private lemma tendsto_integral_expNeg_mul_indicator {Ω U : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] [MeasurableSpace U]
    {X : Ω → Measure U} (hX : Measurable X) {B : Set U} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞) * X ω B) ∂Q)
      atTop (𝓝 (Q.real {ω | X ω B ≠ ∞})) := by
  classical
  let t : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  let G : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B)
  let L : Ω → ℝ := ({ω | X ω B ≠ ∞} : Set Ω).indicator (fun _ => (1 : ℝ))
  have hset_meas : MeasurableSet {ω | X ω B ≠ ∞} := by
    have hm : Measurable (fun ω : Ω => X ω B) := (Measure.measurable_coe hB).comp hX
    have hpre : (fun ω : Ω => X ω B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω | X ω B ≠ ∞} := by
      ext ω
      simp
    rw [← hpre]
    exact hm (MeasurableSet.compl (measurableSet_singleton ∞))
  have ht_real : Tendsto (fun n : ℕ => (t n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [t, Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using h
  have ht_tendsto : Tendsto (fun n : ℕ => (t n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ht_real
    simpa [ENNReal.ofReal_coe_nnreal] using h
  have hGmeas : ∀ n, AEStronglyMeasurable (G n) Q := by
    intro n
    have hm : Measurable (fun ω : Ω => (t n : ℝ≥0∞) * X ω B) :=
      measurable_const.mul ((Measure.measurable_coe hB).comp hX)
    exact (measurable_expNeg.comp hm).aestronglyMeasurable
  have hGbound : ∀ n, ∀ᵐ ω ∂Q, ‖G n ω‖ ≤ 1 := by
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hGlim : ∀ᵐ ω ∂Q, Tendsto (fun n => G n ω) atTop (𝓝 (L ω)) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : X ω B = ∞
    · have ht_ne : ∀ n : ℕ, (t n : ℝ≥0∞) ≠ 0 := by
        intro n
        simp [t]
      have hzero : ∀ n, G n ω = 0 := by
        intro n
        simp only [G]
        rw [hω, ENNReal.mul_top (ht_ne n), ENNReal.expNeg_top]
      have hlim0 : Tendsto (fun n => G n ω) atTop (𝓝 0) := by
        simp [hzero]
      have hind : L ω = 0 := by simp [L, hω]
      rw [hind]
      exact hlim0
    · have hmul : Tendsto (fun n : ℕ => (t n : ℝ≥0∞) * X ω B) atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.mul_const ht_tendsto (Or.inr hω)
        simpa using h
      have hlim1 := (Kallenberg.Internal.LimitTheorems.Lind.continuous_expNeg.tendsto 0).comp hmul
      have h0 : ENNReal.expNeg 0 = 1 := by
        rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
        simp
      have hind : L ω = 1 := by simp [L, hω]
      rw [hind]
      simpa [G, h0, Function.comp_def] using hlim1
  have hInt := tendsto_integral_of_dominated_convergence (μ := Q) (F := G)
    (f := L) (fun _ => (1 : ℝ)) hGmeas (integrable_const 1) hGbound hGlim
  have hLint : ∫ ω, L ω ∂Q = Q.real {ω | X ω B ≠ ∞} := by
    rw [show L = ({ω | X ω B ≠ ∞} : Set Ω).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator_const (1 : ℝ) hset_meas, smul_eq_mul, mul_one]
  rw [hLint] at hInt
  simpa [G, t] using hInt

private lemma ae_apply_ne_top_of_integral_expNeg_eq {Ω Ω' U : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {Q : Measure Ω} {R : Measure Ω'}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [MeasurableSpace U]
    {X : Ω → Measure U} {Y : Ω' → Measure U} {B : Set U} (hB : MeasurableSet B)
    (hX : Measurable X) (hY : Measurable Y)
    (hXfin : ∀ᵐ ω ∂Q, X ω B ≠ ∞)
    (h : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * X ω B) ∂Q =
      ∫ ω', ENNReal.expNeg ((t : ℝ≥0∞) * Y ω' B) ∂R) :
    ∀ᵐ ω' ∂R, Y ω' B ≠ ∞ := by
  classical
  let t : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hQlim := tendsto_integral_expNeg_mul_indicator (Q := Q) hX hB
  have hRlim := tendsto_integral_expNeg_mul_indicator (Q := R) hY hB
  have hsetX : MeasurableSet {ω | X ω B ≠ ∞} := by
    have hm : Measurable (fun ω : Ω => X ω B) := (Measure.measurable_coe hB).comp hX
    have hpre : (fun ω : Ω => X ω B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω | X ω B ≠ ∞} := by
      ext ω
      simp
    rw [← hpre]
    exact hm (MeasurableSet.compl (measurableSet_singleton ∞))
  have hQone : Q {ω | X ω B ≠ ∞} = 1 := by
    have hcomp : {ω | X ω B = ∞} = {ω | X ω B ≠ ∞}ᶜ := by
      ext ω
      simp
    have hzero : Q {ω | X ω B ≠ ∞}ᶜ = 0 := by
      rw [← hcomp]
      simpa using ae_iff.mp hXfin
    have hcompl := measure_compl hsetX (measure_ne_top Q {ω | X ω B ≠ ∞})
    rw [hzero, measure_univ] at hcompl
    have hle1 : 1 ≤ Q {ω | X ω B ≠ ∞} := tsub_eq_zero_iff_le.mp hcompl.symm
    have hle0 : Q {ω | X ω B ≠ ∞} ≤ 1 := by
      calc Q {ω | X ω B ≠ ∞} ≤ Q Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact le_antisymm hle0 hle1
  have hQreal : Q.real {ω | X ω B ≠ ∞} = 1 := by
    rw [Measure.real_def, hQone, ENNReal.toReal_one]
  have hRlim' : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂Q)
      atTop (𝓝 (R.real {ω' | Y ω' B ≠ ∞})) := by
    have hRlim_t : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * Y ω B) ∂R)
        atTop (𝓝 (R.real {ω' | Y ω' B ≠ ∞})) := by
      simpa [t] using hRlim
    have hfun : (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂Q) =
        fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * Y ω B) ∂R := by
      funext n
      exact h (t n)
    rw [hfun]
    exact hRlim_t
  have hQlim' : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * X ω B) ∂Q)
      atTop (𝓝 (Q.real {ω | X ω B ≠ ∞})) := by
    simpa [t] using hQlim
  have hRreal : R.real {ω' | Y ω' B ≠ ∞} = 1 := by
    rw [tendsto_nhds_unique hRlim' hQlim', hQreal]
  have hsetY : MeasurableSet {ω' | Y ω' B ≠ ∞} := by
    have hm : Measurable (fun ω' : Ω' => Y ω' B) := (Measure.measurable_coe hB).comp hY
    have hpre : (fun ω' : Ω' => Y ω' B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω' | Y ω' B ≠ ∞} := by
      ext ω'
      simp
    rw [← hpre]
    exact hm (MeasurableSet.compl (measurableSet_singleton ∞))
  have hRone : R {ω' | Y ω' B ≠ ∞} = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp (by simpa [Measure.real_def] using hRreal)
  have hRcomp : R {ω' | Y ω' B = ∞} = 0 := by
    have hc : {ω' | Y ω' B = ∞} = {ω' | Y ω' B ≠ ∞}ᶜ := by
      ext ω'
      simp
    rw [hc, measure_compl hsetY (measure_ne_top R _), measure_univ, hRone, tsub_self]
  rw [ae_iff]
  simpa using hRcomp

private lemma ae_isBoundedlyFinite_bind_of_condExp {Ω S T U : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    [MeasurableSpace U] [Bornology U] [LocalizedSpace U]
    {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P)
    {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U} (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P)
    {A : Set (Measure S)} (hA : MeasurableSet A) (hA0 : P (η ⁻¹' A) ≠ 0) :
    ∀ᵐ m ∂(((ProbabilityTheory.cond P (η ⁻¹' A)).map η).bind (transformKernel (ν ∘ₖ μ))),
      m.IsBoundedlyFinite := by
  classical
  let P_A : Measure Ω := ProbabilityTheory.cond P (η ⁻¹' A)
  let κ : Kernel (Measure S) (Measure U) := transformKernel (ν ∘ₖ μ)
  let Q_A : Measure (Measure U) := (P_A.map η).bind κ
  have hκmarkov : IsMarkovKernel κ :=
    (isTransformKernel_transformKernel (ν ∘ₖ μ)).1.isMarkovKernel
  have hPA : IsProbabilityMeasure P_A := by
    dsimp only [P_A]
    exact cond_isProbabilityMeasure hA0
  have hstep : ∀ n : ℕ, ∀ᵐ m ∂Q_A, m (LocalizedSpace.seq U n) ≠ ∞ := by
    intro n
    set B : Set U := LocalizedSpace.seq U n with hBdef
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
    have hζfin : ∀ᵐ ω ∂P_A, ζ ω B ≠ ∞ := by
      have h0 : ∀ᵐ ω ∂P, ζ ω B ≠ ∞ := by
        filter_upwards [hζ.target.ae_isBoundedlyFinite] with ω hω
        exact (hω.measure_lt_top_of_isBounded hBb).ne
      have h := ae_cond_of_ae (P := P) (s := η ⁻¹' A) (p := fun ω => ζ ω B ≠ ∞) h0
      simpa [P_A] using h
    have hseq : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * ζ ω B) ∂P_A =
        ∫ m : Measure U, ENNReal.expNeg ((t : ℝ≥0∞) * m B) ∂Q_A := by
      intro t
      let f : U → ℝ≥0 := B.indicator (fun _ => t)
      have hf : Measurable f := measurable_const.indicator hB
      have hmain := integral_expNeg_cond_eq_bind hξ hζ hind hA hf
      have hf_eq : ∀ u : U, (f u : ℝ≥0∞) = B.indicator (fun _ => (t : ℝ≥0∞)) u := by
        intro u
        by_cases hu : u ∈ B <;> simp [f, hu]
      have hint : ∀ ν' : Measure U, ∫⁻ u, (f u : ℝ≥0∞) ∂ν' = (t : ℝ≥0∞) * ν' B := by
        intro ν'
        rw [lintegral_congr fun u => hf_eq u, lintegral_indicator_const hB (t : ℝ≥0∞)]
      calc
        ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * ζ ω B) ∂P_A
            = ∫ ω, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P_A := by
                refine integral_congr_ae ?_
                filter_upwards with ω
                rw [hint (ζ ω)]
        _ = ∫ m : Measure U, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂m) ∂Q_A := hmain
        _ = ∫ m : Measure U, ENNReal.expNeg ((t : ℝ≥0∞) * m B) ∂Q_A := by
                refine integral_congr_ae ?_
                filter_upwards with m
                rw [hint m]
    exact ae_apply_ne_top_of_integral_expNeg_eq (Q := P_A) (R := Q_A) (X := ζ) (Y := id)
      hB hζ.target.measurable measurable_id hζfin hseq
  have hall : ∀ᵐ m ∂Q_A, ∀ n : ℕ, m (LocalizedSpace.seq U n) ≠ ∞ := ae_all_iff.2 hstep
  filter_upwards [hall] with m hm
  exact (Measure.isBoundedlyFinite_iff_seq).2 (fun n => lt_top_iff_ne_top.mpr (hm n))

section Mapping3

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
  [MeasurableSpace U] [Bornology U] [LocalizedSpace U]

/-- [kallenberg2021], Theorem 15.3 (ii): let `ξ` be a `μ`-transform of the point process `η` on `S`,
and `ζ` a `ν`-transform of `ξ`, conditionally independent of `η` given `ξ`. Then `ζ` is a
`μ ν`-transform of `η`. The kernel `μ ν` of the book is `ν ∘ₖ μ`. -/
theorem isKernelTransform_comp [StandardBorelSpace T] {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P) {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U}
    (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P) :
    IsKernelTransform ζ η (ν ∘ₖ μ) P := by
  classical
  let κ : Kernel (Measure S) (Measure U) := transformKernel (ν ∘ₖ μ)
  have hκmarkov : IsMarkovKernel κ :=
    (isTransformKernel_transformKernel (ν ∘ₖ μ)).1.isMarkovKernel
  have hcondDistrib : HasCondDistrib ζ η κ P := by
    refine ⟨hξ.source.measurable.aemeasurable.prodMk hζ.target.measurable.aemeasurable, ?_⟩
    apply Measure.ext_prod
    intro A B hA hB
    have hpair_meas : Measurable (fun ω : Ω => (η ω, ζ ω)) :=
      hξ.source.measurable.prodMk hζ.target.measurable
    have hL : (P.map (fun ω : Ω => (η ω, ζ ω))) (A ×ˢ B) =
        P (η ⁻¹' A ∩ ζ ⁻¹' B) := by
      rw [Measure.map_apply hpair_meas (hA.prod hB)]
      rfl
    have hR : ((P.map η) ⊗ₘ κ) (A ×ˢ B) =
        ∫⁻ μ in A, κ μ B ∂(P.map η) :=
      Measure.compProd_apply_prod hA hB
    rw [hL, hR, setLIntegral_map hA (Kernel.measurable_coe κ hB) hξ.source.measurable]
    by_cases hA0 : P (η ⁻¹' A) = 0
    · rw [measure_mono_null Set.inter_subset_left hA0,
        setLIntegral_measure_zero (η ⁻¹' A) _ hA0]
    · let P_A : Measure Ω := ProbabilityTheory.cond P (η ⁻¹' A)
      have hPA : IsProbabilityMeasure P_A := by
        dsimp only [P_A]
        exact cond_isProbabilityMeasure hA0
      let Q_A : Measure (Measure U) := (P_A.map η).bind κ
      have hζ_A : IsRandomMeasure ζ P_A :=
        ⟨hζ.target.measurable, ae_cond_of_ae hζ.target.ae_isBoundedlyFinite⟩
      have hid_A : IsRandomMeasure (fun m : Measure U => m) Q_A := by
        refine ⟨measurable_id, ?_⟩
        have h := ae_isBoundedlyFinite_bind_of_condExp hξ hζ hind hA hA0
        simpa [Q_A, P_A, κ] using h
      let C : Set (Set U) := {B : Set U | MeasurableSet B ∧ Bornology.IsBounded B}
      have hC : IsDissectingSemiring C := isDissectingSemiring_boundedMeasurable
      have hLap_A : ∀ f : U → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
          ∫ ω, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂ζ ω) ∂P_A =
            ∫ m : Measure U, ENNReal.expNeg (∫⁻ u, (f u : ℝ≥0∞) ∂m) ∂Q_A := by
        intro f hf _
        have hf_meas : Measurable f := ((isSimpleOver_spec hC).1 f hf).1
        exact integral_expNeg_cond_eq_bind hξ hζ hind hA hf_meas
      have hident : IdentDistrib ζ id P_A Q_A :=
        identDistrib_of_integral_expNeg_eq_simple_le_one hζ_A hid_A hC hLap_A
      have hmap : P_A.map ζ = Q_A := by
        simpa using hident.map_eq
      have hLHS : P_A (ζ ⁻¹' B) =
          (P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ζ ⁻¹' B) := by
        dsimp only [P_A]
        rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
        congr 1
        rw [Measure.restrict_apply (hB.preimage hζ.target.measurable), Set.inter_comm]
      have hRHS : Q_A B =
          (P (η ⁻¹' A))⁻¹ * ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P := by
        rw [show Q_A = (P_A.map η).bind κ from rfl]
        rw [Measure.bind_apply hB (Kernel.measurable κ).aemeasurable]
        have hfun_meas : Measurable (fun a : Measure S => κ a B) :=
          Kernel.measurable_coe κ hB
        rw [lintegral_map hfun_meas hξ.source.measurable]
        dsimp only [P_A]
        rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      have h1 : P_A (ζ ⁻¹' B) = Q_A B := by
        rw [← Measure.map_apply hζ.target.measurable hB, hmap]
      have h2 : (P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ζ ⁻¹' B) =
          (P (η ⁻¹' A))⁻¹ * ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P := by
        rw [← hLHS, ← hRHS, h1]
      have hcancel : P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ζ ⁻¹' B)) =
          P (η ⁻¹' A ∩ ζ ⁻¹' B) :=
        ENNReal.mul_inv_cancel_left hA0 (measure_ne_top P (η ⁻¹' A))
      have hcancel' : P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ *
          ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P) =
          ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P :=
        ENNReal.mul_inv_cancel_left hA0 (measure_ne_top P (η ⁻¹' A))
      calc
        P (η ⁻¹' A ∩ ζ ⁻¹' B)
            = P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ζ ⁻¹' B)) := hcancel.symm
        _ = P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ *
              ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P) := by rw [h2]
        _ = ∫⁻ ω in η ⁻¹' A, κ (η ω) B ∂P := hcancel'
  exact ⟨inferInstance, hξ.source, hζ.target, hcondDistrib⟩

end Mapping3

end Kallenberg.Internal.PointProcesses
