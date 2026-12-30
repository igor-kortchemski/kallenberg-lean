/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.GaussianSplit
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.BrownianCalculus.BrownianDriftRemoval
public import Kallenberg.Internal.JumpProcess.Points
import all Kallenberg.Internal.BrownianCalculus.BrownianDriftRemoval -- private continuity helper for time integrals
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Auxiliary results: Projected sine and cosine energies

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace HarmonicEnergy

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ζ : H → Ω → ℝ}

private lemma integral_cos_sin_eval (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h))
    (k : H) :
    (∫ w, Real.cos (ζ k w) ∂P) = Real.exp (-(‖k‖ ^ 2) / 2) ∧
      (∫ w, Real.sin (ζ k w) ∂P) = 0 := by
  have hG := hz.isGaussianProcess.hasGaussianLaw_eval k
  have hmap : P.map (ζ k) = gaussianReal 0 (‖k‖ ^ 2).toNNReal := by
    rw [hG.map_eq_gaussianReal, hz.integral_eval, ← covariance_self hG.aemeasurable,
      hz.covariance_eval, real_inner_self_eq_norm_sq]
  let f : Ω → ℂ := fun w ↦ Complex.exp (ζ k w * Complex.I)
  have hf : Integrable f P := by
    apply Integrable.of_bound
      (((hm k).complex_ofReal.mul_const Complex.I).cexp.aestronglyMeasurable) 1
    apply Eventually.of_forall
    intro w
    simp [Complex.norm_exp]
  have hc : (∫ w, f w ∂P) = (Real.exp (-(‖k‖ ^ 2) / 2) : ℂ) := by
    calc
      (∫ w, f w ∂P) = charFun (P.map (ζ k)) 1 := by
        rw [charFun_apply_real, integral_map hG.aemeasurable]
        · apply integral_congr_ae
          filter_upwards with w
          simp [f, mul_comm]
        · fun_prop
      _ = (Real.exp (-(‖k‖ ^ 2) / 2) : ℂ) := by
        rw [hmap, charFun_gaussianReal]
        simp [Real.coe_toNNReal _ (sq_nonneg ‖k‖)]
        congr 1
        ring
  have hre : (∫ w, (f w).re ∂P) = Real.exp (-(‖k‖ ^ 2) / 2) := by
    calc
      (∫ w, (f w).re ∂P) = Complex.reCLM (∫ w, f w ∂P) :=
        Complex.reCLM.integral_comp_comm hf
      _ = Real.exp (-(‖k‖ ^ 2) / 2) := by rw [hc]; rfl
  have him : (∫ w, (f w).im ∂P) = 0 := by
    calc
      (∫ w, (f w).im ∂P) = Complex.imCLM (∫ w, f w ∂P) :=
        Complex.imCLM.integral_comp_comm hf
      _ = 0 := by rw [hc]; rfl
  constructor
  · simpa only [f, Complex.exp_ofReal_mul_I_re] using hre
  · simpa only [f, Complex.exp_ofReal_mul_I_im, Complex.ofReal_zero] using him

private lemma condExp_cos_sin_add {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} (hz : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) {A : Set T} (hA : MeasurableSet A)
    (a b : Lp ℝ 2 μ) (ha : a =ᵐ[μ.restrict Aᶜ] 0) (hb : b =ᵐ[μ.restrict A] 0) :
    (P[fun z ↦ Real.cos (ζ (a + b) z) | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
      fun z ↦ Real.cos (ζ a z) * Real.exp (-(‖b‖ ^ 2) / 2)) ∧
    (P[fun z ↦ Real.sin (ζ (a + b) z) | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
      fun z ↦ Real.sin (ζ a z) * Real.exp (-(‖b‖ ^ 2) / 2)) := by
  let G := supportedGaussianMeasurableSpace μ ζ A
  let Y : Ω → (Fin 1 → ℝ) := fun w _ ↦ ζ b w
  have hGle : G ≤ m := supportedGaussianMeasurableSpace_le.trans (processMeasurableSpace_le hm)
  have hY : Measurable[m] Y := @Measurable.of_eval Ω (Fin 1) (fun _ ↦ ℝ) m
    (fun _ ↦ inferInstance) Y (fun _ ↦ hm b)
  have hind : Indep G (MeasurableSpace.comap Y inferInstance) P :=
    GaussianSplit.independent hz hm hA (fun _ : Fin 1 ↦ b) (fun _ ↦ hb)
  have ham : Measurable[G] (ζ a) :=
    Measurable.of_comap_le (le_iSup₂_of_le a ha le_rfl)
  have hcosInt (k : Lp ℝ 2 μ) : Integrable (fun w ↦ Real.cos (ζ k w)) P :=
    Integrable.of_bound (hm k).cos.aestronglyMeasurable 1
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ζ k w))
  have hsinInt (k : Lp ℝ 2 μ) : Integrable (fun w ↦ Real.sin (ζ k w)) P :=
    Integrable.of_bound (hm k).sin.aestronglyMeasurable 1
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (ζ k w))
  have hccInt : Integrable (fun w ↦ Real.cos (ζ a w) * Real.cos (ζ b w)) P :=
    (hcosInt b).bdd_mul (hm a).cos.aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ζ a w))
  have hssInt : Integrable (fun w ↦ Real.sin (ζ a w) * Real.sin (ζ b w)) P :=
    (hsinInt b).bdd_mul (hm a).sin.aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (ζ a w))
  have hscInt : Integrable (fun w ↦ Real.sin (ζ a w) * Real.cos (ζ b w)) P :=
    (hcosInt b).bdd_mul (hm a).sin.aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (ζ a w))
  have hcsInt : Integrable (fun w ↦ Real.cos (ζ a w) * Real.sin (ζ b w)) P :=
    (hsinInt b).bdd_mul (hm a).cos.aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ζ a w))
  have hcondCos : P[fun w ↦ Real.cos (ζ b w) | G] =ᵐ[P]
      fun _ ↦ Real.exp (-(‖b‖ ^ 2) / 2) := by
    have hc := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap Y inferInstance)
      (m₂ := G) (f := fun w ↦ Real.cos (Y w 0)) hY.comap_le hGle
      ((Real.continuous_cos.measurable.comp
        ((measurable_pi_apply 0).comp (comap_measurable Y))).stronglyMeasurable) hind.symm
    refine hc.trans (.of_forall fun _ ↦ ?_)
    exact (integral_cos_sin_eval hz hm b).1
  have hcondSin : P[fun w ↦ Real.sin (ζ b w) | G] =ᵐ[P] fun _ ↦ 0 := by
    have hc := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap Y inferInstance)
      (m₂ := G) (f := fun w ↦ Real.sin (Y w 0)) hY.comap_le hGle
      ((Real.continuous_sin.measurable.comp
        ((measurable_pi_apply 0).comp (comap_measurable Y))).stronglyMeasurable) hind.symm
    refine hc.trans (.of_forall fun _ ↦ ?_)
    exact (integral_cos_sin_eval hz hm b).2
  have hcc := condExp_mul_of_aestronglyMeasurable_left
    ham.cos.aestronglyMeasurable hccInt (hcosInt b)
  have hss := condExp_mul_of_aestronglyMeasurable_left
    ham.sin.aestronglyMeasurable hssInt (hsinInt b)
  have hsc := condExp_mul_of_aestronglyMeasurable_left
    ham.sin.aestronglyMeasurable hscInt (hcosInt b)
  have hcs := condExp_mul_of_aestronglyMeasurable_left
    ham.cos.aestronglyMeasurable hcsInt (hsinInt b)
  have hccMatch : P[fun w ↦ Real.cos (ζ a w) * Real.cos (ζ b w) | G] =ᵐ[P]
      P[(fun w ↦ Real.cos (ζ a w)) * (fun w ↦ Real.cos (ζ b w)) | G] :=
    condExp_congr_ae (.of_forall fun _ ↦ rfl)
  have hssMatch : P[fun w ↦ Real.sin (ζ a w) * Real.sin (ζ b w) | G] =ᵐ[P]
      P[(fun w ↦ Real.sin (ζ a w)) * (fun w ↦ Real.sin (ζ b w)) | G] :=
    condExp_congr_ae (.of_forall fun _ ↦ rfl)
  have hscMatch : P[fun w ↦ Real.sin (ζ a w) * Real.cos (ζ b w) | G] =ᵐ[P]
      P[(fun w ↦ Real.sin (ζ a w)) * (fun w ↦ Real.cos (ζ b w)) | G] :=
    condExp_congr_ae (.of_forall fun _ ↦ rfl)
  have hcsMatch : P[fun w ↦ Real.cos (ζ a w) * Real.sin (ζ b w) | G] =ᵐ[P]
      P[(fun w ↦ Real.cos (ζ a w)) * (fun w ↦ Real.sin (ζ b w)) | G] :=
    condExp_congr_ae (.of_forall fun _ ↦ rfl)
  have hlin : ∀ᵐ w ∂P, ζ (a + b) w = ζ a w + ζ b w := by
    simpa using (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hz 1 1 a b).1
  have hangleCos : (fun z ↦ Real.cos (ζ (a + b) z)) =ᵐ[P]
      (fun z ↦ Real.cos (ζ a z) * Real.cos (ζ b z)) -
        (fun z ↦ Real.sin (ζ a z) * Real.sin (ζ b z)) := by
    filter_upwards [hlin] with z hz
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    rw [hz, Real.cos_add]
  have hangleSin : (fun z ↦ Real.sin (ζ (a + b) z)) =ᵐ[P]
      (fun z ↦ Real.sin (ζ a z) * Real.cos (ζ b z)) +
        (fun z ↦ Real.cos (ζ a z) * Real.sin (ζ b z)) := by
    filter_upwards [hlin] with z hz
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [hz, Real.sin_add]
  constructor
  · refine (condExp_congr_ae hangleCos).trans ((condExp_sub hccInt hssInt G).trans ?_)
    filter_upwards [hccMatch, hcc, hssMatch, hss, hcondCos, hcondSin] with w hccmw hccw hssmw hssw hcosw hsinw
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    rw [hccmw, hccw, hssmw, hssw]
    dsimp only [Pi.mul_apply]
    rw [hcosw, hsinw]
    ring
  · refine (condExp_congr_ae hangleSin).trans ((condExp_add hscInt hcsInt G).trans ?_)
    filter_upwards [hscMatch, hsc, hcsMatch, hcs, hcondCos, hcondSin] with w hscmw hscw hcsmw hcsw hcosw hsinw
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [hscmw, hscw, hcsmw, hcsw]
    dsimp only [Pi.mul_apply]
    rw [hcosw, hsinw]
    ring

private lemma integral_condExp_sq_add {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} (hz : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) {A : Set T} (hA : MeasurableSet A)
    (a b : Lp ℝ 2 μ) (ha : a =ᵐ[μ.restrict Aᶜ] 0) (hb : b =ᵐ[μ.restrict A] 0) :
    (∫ w, (P[fun z ↦ Real.cos (ζ (a + b) z) |
        supportedGaussianMeasurableSpace μ ζ A] w) ^ 2 ∂P) +
      (∫ w, (P[fun z ↦ Real.sin (ζ (a + b) z) |
        supportedGaussianMeasurableSpace μ ζ A] w) ^ 2 ∂P) = Real.exp (-(‖b‖ ^ 2)) := by
  obtain ⟨hc, hs⟩ := condExp_cos_sin_add hz hm hA a b ha hb
  let E₀ := Real.exp (-(‖b‖ ^ 2) / 2)
  let E := Real.exp (-(‖b‖ ^ 2))
  have hE : E₀ ^ 2 = E := by
    dsimp only [E₀, E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcInt : (∫ w, (P[fun z ↦ Real.cos (ζ (a + b) z) |
      supportedGaussianMeasurableSpace μ ζ A] w) ^ 2 ∂P) =
      E * ∫ w, Real.cos (ζ a w) ^ 2 ∂P := by
    calc
      _ = ∫ w, (Real.cos (ζ a w) * E₀) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hc] with w hw
        rw [hw]
      _ = ∫ w, E * Real.cos (ζ a w) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        rw [mul_pow, hE]
        ring
      _ = E * ∫ w, Real.cos (ζ a w) ^ 2 ∂P := by rw [integral_const_mul]
  have hsInt : (∫ w, (P[fun z ↦ Real.sin (ζ (a + b) z) |
      supportedGaussianMeasurableSpace μ ζ A] w) ^ 2 ∂P) =
      E * ∫ w, Real.sin (ζ a w) ^ 2 ∂P := by
    calc
      _ = ∫ w, (Real.sin (ζ a w) * E₀) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hs] with w hw
        rw [hw]
      _ = ∫ w, E * Real.sin (ζ a w) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        rw [mul_pow, hE]
        ring
      _ = E * ∫ w, Real.sin (ζ a w) ^ 2 ∂P := by rw [integral_const_mul]
  have hc₂ : Integrable (fun w ↦ Real.cos (ζ a w) ^ 2) P :=
    Integrable.of_bound ((hm a).cos.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have hs₂ : Integrable (fun w ↦ Real.sin (ζ a w) ^ 2) P :=
    Integrable.of_bound ((hm a).sin.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  have htrig : (∫ w, Real.cos (ζ a w) ^ 2 ∂P) + (∫ w, Real.sin (ζ a w) ^ 2 ∂P) = 1 := by
    rw [← integral_add hc₂ hs₂]
    calc
      _ = ∫ _w : Ω, (1 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        exact Real.cos_sq_add_sin_sq (ζ a w)
      _ = 1 := by simp
  rw [hcInt, hsInt, ← mul_add, htrig, mul_one]

private lemma sq_norm_eq_integral {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (k : Lp ℝ 2 μ) : ‖k‖ ^ 2 = ∫ s, k s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [sq])

private lemma sq_norm_indicator {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {A : Set T} (hA : MeasurableSet A) (h : Lp ℝ 2 μ) :
    ‖((Lp.memLp h).indicator hA.nullMeasurableSet).toLp _‖ ^ 2 =
      ∫ s in A, h s ^ 2 ∂μ := by
  rw [sq_norm_eq_integral, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp h).indicator hA.nullMeasurableSet).coeFn_toLp] with s hs
  rw [hs]
  by_cases hsA : s ∈ A <;> simp [Set.indicator, hsA]

end HarmonicEnergy

open HarmonicEnergy

local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-- Used in the proof of [kallenberg2021], Theorem 21.30: the projected squared sine and cosine
energies of a Gaussian characteristic function integrate to one minus its squared terminal
characteristic function. -/
theorem HarmonicEnergy.energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ≥0} [SigmaFinite μ] (hu : μ.restrict (Set.Iic 1) = ν₁)
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h))
    (h : Lp ℝ 2 μ) (hs : h =ᵐ[μ.restrict (Set.Iic 1)ᶜ] 0) :
    let G := fun t ↦ supportedGaussianMeasurableSpace μ ζ (Set.Iic t)
    (∫ t, h t ^ 2 * ((∫ w, (P[fun z ↦ Real.cos (ζ h z) | G t] w) ^ 2 ∂P) +
      (∫ w, (P[fun z ↦ Real.sin (ζ h z) | G t] w) ^ 2 ∂P)) ∂ν₁) =
      1 - ((∫ w, Real.cos (ζ h w) ∂P) ^ 2 + (∫ w, Real.sin (ζ h w) ∂P) ^ 2) := by
  let G := fun t ↦ supportedGaussianMeasurableSpace μ ζ (Set.Iic t)
  change (∫ t, h t ^ 2 * ((∫ w, (P[fun z ↦ Real.cos (ζ h z) | G t] w) ^ 2 ∂P) +
    (∫ w, (P[fun z ↦ Real.sin (ζ h z) | G t] w) ^ 2 ∂P)) ∂ν₁) = _
  let a : ℝ≥0 → Lp ℝ 2 μ := fun t ↦
    ((Lp.memLp h).indicator (s := Set.Iic t) measurableSet_Iic.nullMeasurableSet).toLp _
  let b : ℝ≥0 → Lp ℝ 2 μ := fun t ↦ h - a t
  let A : ℝ≥0 → ℝ := fun t ↦ ∫ s in Set.Ioc 0 t, h s ^ 2 ∂ν₁
  let ρ : Measure ℝ≥0 := (ν₁).withDensity (fun s ↦ ENNReal.ofReal (h s ^ 2))
  have ha_repr (t : ℝ≥0) : a t =ᵐ[μ] (Set.Iic t).indicator h := by
    exact ((Lp.memLp h).indicator (s := Set.Iic t) measurableSet_Iic.nullMeasurableSet).coeFn_toLp
  have ha (t : ℝ≥0) : a t =ᵐ[μ.restrict (Set.Iic t)ᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (ha_repr t), ae_restrict_mem measurableSet_Iic.compl]
      with s has hsc
    rw [has]
    simp [Set.indicator_of_notMem hsc]
  have hb (t : ℝ≥0) : b t =ᵐ[μ.restrict (Set.Iic t)] 0 := by
    filter_upwards [ae_restrict_of_ae (ha_repr t), ae_restrict_of_ae (Lp.coeFn_sub h (a t)),
      ae_restrict_mem measurableSet_Iic] with s has hsub hst
    simp only [Pi.sub_apply] at hsub
    change (h - a t) s = 0
    rw [hsub, has]
    simp [hst]
  have hb_repr (t : ℝ≥0) : b t =ᵐ[μ] (Set.Iic t)ᶜ.indicator h := by
    filter_upwards [ha_repr t, Lp.coeFn_sub h (a t)] with s has hsub
    simp only [Pi.sub_apply] at hsub
    change (h - a t) s = (Set.Iic t)ᶜ.indicator h s
    rw [hsub, has]
    by_cases hst : s ≤ t <;> simp [Set.indicator, hst]
  have hab (t : ℝ≥0) : a t + b t = h := by
    dsimp only [b]
    abel
  have hsecond (t : ℝ≥0) :
      (∫ w, (P[fun z ↦ Real.cos (ζ h z) | G t] w) ^ 2 ∂P) +
        (∫ w, (P[fun z ↦ Real.sin (ζ h z) | G t] w) ^ 2 ∂P) =
        Real.exp (-(‖b t‖ ^ 2)) := by
    have H := integral_condExp_sq_add hz hm measurableSet_Iic (a t) (b t) (ha t) (hb t)
    rw [hab t] at H
    exact H
  have hν₀ : ν₁ {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    have hset : ({0} : Set ℝ≥0) ∩ Set.Iic 1 = {0} := by ext s; simp
    rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  have hμ₀ : μ {0} = 0 := by
    have hz : μ.restrict (Set.Iic 1) {0} = 0 := by rw [hu]; exact hν₀
    rw [Measure.restrict_apply (measurableSet_singleton 0)] at hz
    simpa using hz
  have hne : ∀ᵐ s ∂μ, s ≠ 0 := by
    rw [ae_iff]
    simpa using hμ₀
  have hs' : ∀ᵐ s ∂μ, s ∉ Set.Iic (1 : ℝ≥0) → h s = 0 :=
    (ae_restrict_iff' measurableSet_Iic.compl).1 hs
  have hpast (t : ℝ≥0) : A t = ∫ s in Set.Iic t, h s ^ 2 ∂μ := by
    let f : ℝ≥0 → ℝ := fun s ↦ (Set.Ioc 0 t).indicator (fun r ↦ h r ^ 2) s
    have hfun : (Set.Iic (1 : ℝ≥0)).indicator f =ᵐ[μ]
        (Set.Iic t).indicator (fun s ↦ h s ^ 2) := by
      filter_upwards [hs', hne] with s hs0 hsne
      have hspos : 0 < s := pos_iff_ne_zero.2 hsne
      by_cases h1 : s ≤ 1
      · by_cases ht : s ≤ t <;> simp [Set.indicator, f, h1, ht, hspos]
      · have hz := hs0 h1
        by_cases ht : s ≤ t <;> simp [Set.indicator, f, h1, ht, hz]
    calc
      A t = ∫ s, f s ∂ν₁ := by
        dsimp only [A, f]
        rw [integral_indicator measurableSet_Ioc]
      _ = ∫ s, (Set.Iic (1 : ℝ≥0)).indicator f s ∂μ := by
        rw [← hu, integral_indicator measurableSet_Iic]
      _ = ∫ s, (Set.Iic t).indicator (fun r ↦ h r ^ 2) s ∂μ := integral_congr_ae hfun
      _ = ∫ s in Set.Iic t, h s ^ 2 ∂μ := by rw [integral_indicator measurableSet_Iic]
  have ha_norm (t : ℝ≥0) : ‖a t‖ ^ 2 = A t := by
    rw [hpast]
    exact sq_norm_indicator measurableSet_Iic h
  have hb_norm (t : ℝ≥0) : ‖b t‖ ^ 2 = ‖h‖ ^ 2 - A t := by
    have hb_sq : ‖b t‖ ^ 2 = ∫ s in (Set.Iic t)ᶜ, h s ^ 2 ∂μ := by
      rw [sq_norm_eq_integral, ← integral_indicator measurableSet_Iic.compl]
      apply integral_congr_ae
      filter_upwards [hb_repr t] with s hs
      rw [hs]
      by_cases hst : s ≤ t <;> simp [Set.indicator]
    have hsplit := integral_add_compl (s := Set.Iic t) measurableSet_Iic
      (Lp.memLp h).integrable_sq
    rw [← hpast t] at hsplit
    calc
      ‖b t‖ ^ 2 = ∫ s in (Set.Iic t)ᶜ, h s ^ 2 ∂μ := hb_sq
      _ = (∫ s, h s ^ 2 ∂μ) - A t := by linarith
      _ = ‖h‖ ^ 2 - A t := by rw [sq_norm_eq_integral]
  have hsecondExp (t : ℝ≥0) :
      (∫ w, (P[fun z ↦ Real.cos (ζ h z) | G t] w) ^ 2 ∂P) +
        (∫ w, (P[fun z ↦ Real.sin (ζ h z) | G t] w) ^ 2 ∂P) =
        Real.exp (A t - ‖h‖ ^ 2) := by
    rw [hsecond t, hb_norm t]
    congr 1
    ring
  have ha_one : a 1 = h := by
    apply Lp.ext
    filter_upwards [ha_repr 1, hs'] with s has hs0
    rw [has]
    by_cases h1 : s ≤ 1
    · simp [Set.indicator, h1]
    · simp [Set.indicator, h1, hs0 h1]
  have hA_one : A 1 = ‖h‖ ^ 2 := by rw [← ha_norm 1, ha_one]
  have hA_zero : A 0 = 0 := by simp [A]
  have hsqμ : Integrable (fun s ↦ h s ^ 2) μ := (Lp.memLp h).integrable_sq
  have hsqν : Integrable (fun s ↦ h s ^ 2) ν₁ := by
    rw [← hu]
    exact hsqμ.restrict
  have hρfin (t : ℝ≥0) : ρ (Set.Ioc 0 t) ≠ ∞ := by
    dsimp only [ρ]
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hsqν.restrict
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hAρ (t : ℝ≥0) : A t = (ρ (Set.Ioc 0 t)).toReal := by
    dsimp only [A, ρ]
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hsqν.restrict
        (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hρ₀ : ρ {0} = 0 := by
    dsimp only [ρ]
    exact (withDensity_absolutelyContinuous ν₁ _) hν₀
  obtain ⟨hmono, _hrc, hpath⟩ :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc hρ₀ hρfin
  have hmonoA : Monotone A := by
    intro s t hst
    rw [hAρ, hAρ]
    exact hmono hst
  have hpathA : MeasureTheory.pathMeasure A = ρ := by
    rw [show A = (fun t ↦ (ρ (Set.Ioc 0 t)).toReal) from funext hAρ]
    exact hpath
  let f : ℝ≥0 → ℝ := (Set.Iic (1 : ℝ≥0)).indicator (fun s ↦ h s ^ 2)
  have hfint : Integrable f lebesgueNNReal := by
    dsimp only [f]
    exact (integrable_indicator_iff measurableSet_Iic).2 hsqν
  have hAf (t : ℝ≥0) : A t = ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
    calc
      A t = ∫ s, (Set.Ioc 0 t).indicator (fun r ↦ h r ^ 2) s ∂ν₁ := by
        dsimp only [A]
        rw [integral_indicator measurableSet_Ioc]
      _ = ∫ s, (Set.Iic (1 : ℝ≥0)).indicator
          ((Set.Ioc 0 t).indicator (fun r ↦ h r ^ 2)) s ∂lebesgueNNReal := by
        rw [integral_indicator measurableSet_Iic]
      _ = ∫ s, (Set.Ioc 0 t).indicator f s ∂lebesgueNNReal := by
        apply integral_congr_ae
        filter_upwards with s
        by_cases h0 : s ∈ Set.Ioc 0 t <;> by_cases h1 : s ∈ Set.Iic (1 : ℝ≥0) <;>
          simp [Set.indicator, f, h0, h1]
      _ = ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
        rw [integral_indicator measurableSet_Ioc]
  have hAcont : Continuous A := by
    rw [show A = (fun t ↦ ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) from funext hAf]
    exact Kallenberg.Internal.BrownianCalculus.continuous_setIntegral_Ioc_of_integrable hfint
  have hsub := Kallenberg.Internal.StochasticCalculus.integral_exp_mul_pathMeasure
    hAcont hmonoA (1 : ℝ) zero_lt_one (show (0 : ℝ≥0) ≤ 1 by exact zero_le_one)
  have hsub' : ∫ s in Set.Ioc 0 1, Real.exp (A s) ∂ρ = Real.exp (‖h‖ ^ 2) - 1 := by
    rw [← hpathA]
    simpa [hA_one, hA_zero] using hsub
  have hmem₁ : ∀ᵐ t ∂ρ, t ∈ Set.Iic (1 : ℝ≥0) := by
    dsimp only [ρ]
    exact (withDensity_absolutelyContinuous ν₁ _).ae_le (ae_restrict_mem measurableSet_Iic)
  have hneρ : ∀ᵐ t ∂ρ, t ≠ 0 := by
    rw [ae_iff]
    simpa using hρ₀
  have hmem : ∀ᵐ t ∂ρ, t ∈ Set.Ioc 0 1 := by
    filter_upwards [hmem₁, hneρ] with t ht ht0
    exact ⟨pos_iff_ne_zero.2 ht0, ht⟩
  have hrestrict : ρ.restrict (Set.Ioc 0 1) = ρ := Measure.restrict_eq_self_of_ae_mem hmem
  have hwhole : ∫ t, Real.exp (A t) ∂ρ = Real.exp (‖h‖ ^ 2) - 1 := by
    calc
      _ = ∫ t in Set.Ioc 0 1, Real.exp (A t) ∂ρ := by rw [hrestrict]
      _ = _ := hsub'
  have hdμ : AEMeasurable (fun s ↦ ENNReal.ofReal (h s ^ 2)) μ :=
    (Lp.aestronglyMeasurable h).aemeasurable.pow_const 2 |>.ennreal_ofReal
  have hd : AEMeasurable (fun s ↦ ENNReal.ofReal (h s ^ 2)) ν₁ := by
    rw [← hu]
    exact hdμ.restrict
  have hweighted : (∫ t, h t ^ 2 * Real.exp (A t - ‖h‖ ^ 2) ∂ν₁) =
      ∫ t, Real.exp (A t - ‖h‖ ^ 2) ∂ρ := by
    dsimp only [ρ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hmainExp : (∫ t, h t ^ 2 * Real.exp (A t - ‖h‖ ^ 2) ∂ν₁) =
      1 - Real.exp (-(‖h‖ ^ 2)) := by
    rw [hweighted]
    calc
      _ = ∫ t, Real.exp (-(‖h‖ ^ 2)) * Real.exp (A t) ∂ρ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [show A t - ‖h‖ ^ 2 = -(‖h‖ ^ 2) + A t by ring, Real.exp_add]
      _ = Real.exp (-(‖h‖ ^ 2)) * ∫ t, Real.exp (A t) ∂ρ := by rw [integral_const_mul]
      _ = Real.exp (-(‖h‖ ^ 2)) * (Real.exp (‖h‖ ^ 2) - 1) := by rw [hwhole]
      _ = 1 - Real.exp (-(‖h‖ ^ 2)) := by
        rw [mul_sub, ← Real.exp_add]
        simp
  have hmain : (∫ t, h t ^ 2 * ((∫ w, (P[fun z ↦ Real.cos (ζ h z) | G t] w) ^ 2 ∂P) +
      (∫ w, (P[fun z ↦ Real.sin (ζ h z) | G t] w) ^ 2 ∂P)) ∂ν₁) =
      1 - Real.exp (-(‖h‖ ^ 2)) := by
    calc
      _ = ∫ t, h t ^ 2 * Real.exp (A t - ‖h‖ ^ 2) ∂ν₁ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hsecondExp t]
      _ = _ := hmainExp
  have hterminal :
      1 - ((∫ w, Real.cos (ζ h w) ∂P) ^ 2 + (∫ w, Real.sin (ζ h w) ∂P) ^ 2) =
        1 - Real.exp (-(‖h‖ ^ 2)) := by
    rw [(integral_cos_sin_eval hz hm h).1, (integral_cos_sin_eval hz hm h).2]
    have hE : Real.exp (-(‖h‖ ^ 2) / 2) ^ 2 = Real.exp (-(‖h‖ ^ 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp [hE]
  exact hmain.trans hterminal.symm

end
end Kallenberg.Internal.MalliavinCalculus
