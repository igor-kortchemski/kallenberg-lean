/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Auxiliary results ([kallenberg2021], 13.9 and 13.10)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.ContinuousTimeChains`. -/

@[expose] public section

set_option linter.style.longFile 1900

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Path laws and the semigroup -/

private noncomputable def pathFiltrBackward (S : Type*) [MeasurableSpace S] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
  Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) measurable_pureJumpPath_apply

private theorem hasTransitionKernels_pureJumpPath_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t) (pathFiltrBackward S)
      (fun s t => μ (t - s)) (Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) => y.1 t)
    (μ := fun s t => μ (t - s))
    (fun t => measurable_pureJumpPath_apply (S := S) t) ?_
  have h := (hQ.isPathLaw x).hasTransitionKernels
  simpa [pathFiltrBackward] using h

private theorem map_eval_eq_mu_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) :
    (Q x).map (fun y : PureJumpPath S => y.1 t) = μ t x := by
  have : IsProbabilityMeasure ((Q x).map Subtype.val) := (hQ.isPathLaw x).isProbabilityMeasure
  have hmap := Kallenberg.Internal.Markov.map_eq_bind_initial (hQ.isPathLaw x).hasTransitionKernels t
  have hzero : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z 0) = Measure.dirac x := by
    simpa using (hQ.isPathLaw x).map_bot
  have hzero' : (Q x).map (fun y : PureJumpPath S => y.1 0) = Measure.dirac x := by
    calc
      (Q x).map (fun y : PureJumpPath S => y.1 0)
          = (Q x).map ((fun z : ℝ≥0 → S => z 0) ∘ Subtype.val) := rfl
      _ = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z 0) :=
        (Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe).symm
      _ = Measure.dirac x := hzero
  have hzeroRaw : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z 0) =
      (Q x).map (fun y : PureJumpPath S => y.1 0) :=
    Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe
  have hmap' : (Q x).map (fun y : PureJumpPath S => y.1 t) =
      ((Q x).map (fun y : PureJumpPath S => y.1 0)).bind (μ t) := by
    calc
      (Q x).map (fun y : PureJumpPath S => y.1 t)
          = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z t) :=
        (Measure.map_map (measurable_pi_apply t) measurable_subtype_coe).symm
      _ = (μ t) ∘ₘ ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z 0) := hmap
      _ = (μ t) ∘ₘ (Q x).map (fun y : PureJumpPath S => y.1 0) := by rw [hzeroRaw]
  rw [hmap', hzero', Measure.dirac_bind (Kernel.measurable (μ t)) x]

private theorem integral_mu_eq_integral_Q_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} (hf : Measurable f) (x : S) (t : ℝ≥0) :
    ∫ z, f z ∂μ t x = ∫ y : PureJumpPath S, f (y.1 t) ∂Q x := by
  rw [← map_eval_eq_mu_backward hQ x t]
  rw [integral_map (measurable_pureJumpPath_apply t).aemeasurable hf.aestronglyMeasurable]

/-! ### First jump and shifted path -/

private noncomputable def rawKernelBackward {S : Type*} [MeasurableSpace S]
    (Q : Kernel S (PureJumpPath S)) : Kernel S (ℝ≥0 → S) :=
  Q.map Subtype.val

private theorem measurable_theta_backward
    {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable fun y : PureJumpPath S =>
      shiftPath ((jumpTime y.1 1).untopD 0) y.1 := by
  refine measurable_pi_iff.2 fun u => ?_
  have hτ : Measurable fun y : PureJumpPath S => (jumpTime y.1 1).untopD 0 :=
    (measurable_jumpTime (S := S) 1).untopD 0
  have hpair : Measurable fun y : PureJumpPath S =>
      (u + (jumpTime y.1 1).untopD 0, y) :=
    (measurable_const.add hτ).prodMk measurable_id
  simpa [shiftPath, Function.comp_def] using
    measurable_pureJumpPath_uncurry.comp hpair

private theorem map_Xτ_eq_inv_smul_alpha_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (fun y : PureJumpPath S => y.1 ((jumpTime y.1 1).untopD 0)) =
      (holdingRate (Q x))⁻¹ • α x := by
  obtain ⟨hc0, hctop, hτfin, -⟩ := hasLaw_jumpTime_one hQ hx
  have hXτmeas : Measurable fun y : PureJumpPath S =>
      y.1 ((jumpTime y.1 1).untopD 0) := measurable_apply_jumpTime 1 0
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hXτmeas hB, Measure.smul_apply, smul_eq_mul, hαeq x B hB]
  have hset : {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} =
      {y | jumpTime y.1 1 ≠ ⊤} ∩
        (fun y : PureJumpPath S => y.1 ((jumpTime y.1 1).untopD 0)) ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨t, ht, hyB⟩
      refine ⟨?_, ?_⟩
      · change jumpTime y.1 1 ≠ ⊤
        rw [ht]
        exact WithTop.coe_ne_top
      · change y.1 ((jumpTime y.1 1).untopD 0) ∈ B
        rw [ht, WithTop.untopD_coe]
        exact hyB
    · rintro ⟨hne, hyB⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
      refine ⟨t, ht.symm, ?_⟩
      change y.1 ((jumpTime y.1 1).untopD 0) ∈ B at hyB
      rw [← ht, WithTop.untopD_coe] at hyB
      exact hyB
  rw [hset, Measure.measure_inter_eq_of_ae (by simpa using hτfin)]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0.ne' hctop.ne, one_mul]

private theorem map_theta_eq_bind_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (fun y : PureJumpPath S => shiftPath ((jumpTime y.1 1).untopD 0) y.1) =
      ((Q x).map (fun y : PureJumpPath S => y.1 ((jumpTime y.1 1).untopD 0))).bind
        (fun z => (Q z).map Subtype.val) := by
  let Qraw : Kernel S (ℝ≥0 → S) := rawKernelBackward Q
  have hQraw (z : S) : Qraw z = (Q z).map Subtype.val :=
    Kernel.map_apply Q measurable_subtype_coe z
  have hQfunc : (fun z : S => (Q z).map Subtype.val) = Qraw := by
    funext z
    exact (hQraw z).symm
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hQlaw : ∀ z : S, IsPathLaw (fun a b => μ (b - a)) (Measure.dirac z) (Qraw z) := by
    intro z
    rw [hQraw]
    exact hQ.isPathLaw z
  have hX := hasTransitionKernels_pureJumpPath_backward hQ x
  have hτst : IsStoppingTime (pathFiltrBackward S) (fun y : PureJumpPath S => jumpTime y.1 1) :=
    isStoppingTime_jumpTime hX.adapted (fun y => y.2) 1
  have hτweak : IsWeaklyOptional (pathFiltrBackward S)
      (fun y : PureJumpPath S => jumpTime y.1 1) :=
    fun t _ => hτst.measurableSet_lt t
  have hFmeas : MeasurableSet[hτweak.rightSpace]
      {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
    rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτweak).1]
    exact Kallenberg.Internal.Martingale.measurable_ambientSpace _
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hτfin : ∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
  have hτfin_mem : ∀ᵐ y ∂Q x, y ∈ {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
    filter_upwards [hτfin] with y hy
    exact hy
  have hrestrict : (Q x).restrict {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = Q x :=
    Measure.restrict_eq_self_of_ae_mem hτfin_mem
  have : IsProbabilityMeasure (Q x) := inferInstance
  have hθmeas : Measurable fun y : PureJumpPath S =>
      shiftPath ((jumpTime y.1 1).untopD 0) y.1 := measurable_theta_backward
  have hXτmeas : Measurable fun y : PureJumpPath S =>
      y.1 ((jumpTime y.1 1).untopD 0) := measurable_apply_jumpTime 1 0
  refine Measure.ext fun A hA => ?_
  have hSM := measure_shiftPath_inter_eq_lintegral hX (ae_of_all _ fun y => y.2) hQlaw hτweak
    hFmeas (fun _ hy => hy) hA
  have hSM' : (Q x) ((fun y : PureJumpPath S =>
      shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' A) =
      ∫⁻ y, Qraw (y.1 ((jumpTime y.1 1).untopD 0)) A ∂(Q x) := by
    have h1 : (Q x) ((fun y : PureJumpPath S =>
        shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' A) =
        (Q x) ((fun y : PureJumpPath S =>
          shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' A ∩
            {y | jumpTime y.1 1 ≠ ⊤}) := by
      rw [Set.inter_comm]
      exact (Measure.measure_inter_eq_of_ae hτfin_mem).symm
    rw [h1, hSM, hrestrict]
  rw [Measure.map_apply hθmeas hA, hQfunc, Measure.bind_apply hA Qraw.aemeasurable,
    lintegral_map (Qraw.measurable_coe hA) hXτmeas]
  exact hSM'

/-! ### Measurability and boundedness of the semigroup integral -/

private theorem measurable_T_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ≥0 × S => ∫ z, f z ∂μ p.1 p.2 := by
  have hQmarkov : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  let κ : Kernel (ℝ≥0 × S) (PureJumpPath S) :=
    ⟨fun p => Q p.2, Q.measurable.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun p => by dsimp [κ]; infer_instance⟩
  have hfun : Measurable fun p : (ℝ≥0 × S) × PureJumpPath S => f (p.2.1 p.1.1) := by
    have hp : Measurable fun p : (ℝ≥0 × S) × PureJumpPath S => (p.1.1, p.2) :=
      measurable_fst.fst.prodMk measurable_snd
    exact hf.comp (measurable_pureJumpPath_uncurry.comp hp)
  have hsm : StronglyMeasurable fun p : ℝ≥0 × S =>
      ∫ path, f (path.1 p.1) ∂κ p :=
    hfun.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hsm' : StronglyMeasurable fun p : ℝ≥0 × S =>
      ∫ path : PureJumpPath S, f (path.1 p.1) ∂Q p.2 := by
    simpa [κ] using hsm
  have heq : (fun p : ℝ≥0 × S => ∫ path : PureJumpPath S, f (path.1 p.1) ∂Q p.2) =
      fun p : ℝ≥0 × S => ∫ z, f z ∂μ p.1 p.2 := by
    funext p
    exact (integral_mu_eq_integral_Q_backward hQ hf p.2 p.1).symm
  rw [heq] at hsm'
  exact hsm'.measurable

private theorem abs_T_le_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} {C : ℝ} (hbdd : ∀ x, |f x| ≤ C)
    (s : ℝ≥0) (y : S) :
    |∫ z, f z ∂μ s y| ≤ C := by
  have : IsProbabilityMeasure (μ s y) := (hQ.isTransitionSemigroup.isMarkovKernel s).isProbabilityMeasure y
  have h := norm_integral_le_of_norm_le_const (μ := μ s y) (f := f) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbdd z)
  simpa [Real.norm_eq_abs, measureReal_def, probReal_univ] using h

private theorem integral_shift_apply_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    {x : S} (hx : ¬ IsAbsorbing (Q x) x) (u : ℝ≥0) :
    ∫ y : PureJumpPath S, f ((shiftPath ((jumpTime y.1 1).untopD 0) y.1) u) ∂Q x =
      ((holdingRate (Q x))⁻¹).toReal * ∫ y : S, (∫ z, f z ∂μ u y) ∂α x := by
  obtain ⟨C, hC⟩ := hbdd
  let Qraw : Kernel S (ℝ≥0 → S) := rawKernelBackward Q
  have hQraw (z : S) : Qraw z = (Q z).map Subtype.val :=
    Kernel.map_apply Q measurable_subtype_coe z
  have hQmarkov : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hQrawmarkov : IsMarkovKernel Qraw :=
    ⟨fun z => by rw [hQraw]; infer_instance⟩
  have hθmeas : Measurable fun y : PureJumpPath S =>
      shiftPath ((jumpTime y.1 1).untopD 0) y.1 := measurable_theta_backward
  have hXτmeas : Measurable fun y : PureJumpPath S =>
      y.1 ((jumpTime y.1 1).untopD 0) := measurable_apply_jumpTime 1 0
  let g : (ℝ≥0 → S) → ℝ := fun z => f (z u)
  have hg : Measurable g := hf.comp (measurable_pi_apply u)
  let ν : Measure S := (Q x).map (fun y : PureJumpPath S =>
    y.1 ((jumpTime y.1 1).untopD 0))
  have hνprob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.map_apply hXτmeas MeasurableSet.univ]
    simp⟩
  have hνcomp : Qraw ∘ₘ ν = (Qraw ∘ₖ Kernel.const Unit ν) () :=
    Measure.comp_eq_comp_const_apply (μ := ν) (κ := Qraw)
  have hInt : Integrable g (Qraw ∘ₘ ν) := by
    have : IsProbabilityMeasure (Qraw ∘ₘ ν) := inferInstance
    exact Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa [g, Real.norm_eq_abs] using hC (z u))
  calc
    ∫ y : PureJumpPath S, f ((shiftPath ((jumpTime y.1 1).untopD 0) y.1) u) ∂Q x
        = ∫ z : ℝ≥0 → S, g z ∂((Q x).map fun y : PureJumpPath S =>
            shiftPath ((jumpTime y.1 1).untopD 0) y.1) := by
          rw [integral_map hθmeas.aemeasurable]
          exact hg.aestronglyMeasurable
    _ = ∫ z : ℝ≥0 → S, g z ∂(((Q x).map fun y : PureJumpPath S =>
            y.1 ((jumpTime y.1 1).untopD 0)).bind Qraw) := by
          rw [map_theta_eq_bind_backward hQ hx]
          congr 1
          change ν.bind (fun z => (Q z).map Subtype.val) = ν.bind Qraw
          refine Measure.bind_congr_right ?_
          filter_upwards with z
          exact (hQraw z).symm
    _ = ∫ z : ℝ≥0 → S, g z ∂(Qraw ∘ₘ ν) := by
          rfl
    _ = ∫ s, (∫ z : ℝ≥0 → S, g z ∂Qraw s) ∂ν := by
          rw [hνcomp]
          have hInt' : Integrable g ((Qraw ∘ₖ Kernel.const Unit ν) ()) := by
            rwa [← hνcomp]
          rw [ProbabilityTheory.Kernel.integral_comp hInt']
          simp [Kernel.const_apply]
    _ = ∫ s, (∫ z, f z ∂μ u s) ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards with s
          rw [hQraw, integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
          simpa [g] using (integral_mu_eq_integral_Q_backward hQ hf s u).symm
    _ = ((holdingRate (Q x))⁻¹).toReal * ∫ y : S, (∫ z, f z ∂μ u y) ∂α x := by
          dsimp [ν]
          rw [map_Xτ_eq_inv_smul_alpha_backward hQ hαeq hx]
          rw [integral_smul_measure]
          simp

private theorem expMeasure_real_Ioi {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (expMeasure c).real (Set.Ioi t) = Real.exp (-(c * t)) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hc t, ite_eq_left ht]
  ring

private theorem integral_expMeasure_indicator_Icc {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    {h : ℝ → ℝ} :
    ∫ r, (if r ∈ Set.Icc (0 : ℝ) t then h r else 0) ∂(expMeasure c) =
      ∫ r in (0 : ℝ)..t, (c * Real.exp (-(c * r))) * h r := by
  have hpdf : Measurable (exponentialPDF c) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal c)
  let F : ℝ → ℝ := fun r =>
    if r ∈ Set.Icc (0 : ℝ) t then (c * Real.exp (-(c * r))) * h r else 0
  have htoReal (r : ℝ) : (exponentialPDF c r).toReal =
      if 0 ≤ r then c * Real.exp (-(c * r)) else 0 := by
    rw [exponentialPDF_eq]
    by_cases hr : 0 ≤ r
    · rw [ite_eq_left hr, ENNReal.toReal_ofReal]
      exact mul_nonneg hc.le (Real.exp_pos _).le
    · rw [ite_eq_right hr, ENNReal.toReal_ofReal le_rfl]
  have hcongr : (fun r => (exponentialPDF c r).toReal •
      (if r ∈ Set.Icc (0 : ℝ) t then h r else 0)) = F := by
    funext r
    rw [htoReal, smul_eq_mul]
    dsimp [F]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) t
    · simp only [hr.1, hr, ↓reduceIte]
    · simp only [hr, ↓reduceIte, mul_zero]
  have hF_zero : ∀ r, r ∉ Set.Icc (0 : ℝ) t → F r = 0 := by
    intro r hr
    dsimp [F]
    rw [ite_eq_right hr]
  have hF_Icc : ∀ r ∈ Set.Icc (0 : ℝ) t, F r = (c * Real.exp (-(c * r))) * h r := by
    intro r hr
    dsimp [F]
    rw [ite_eq_left hr]
  rw [expMeasure, gammaMeasure]
  change ∫ r, (if r ∈ Set.Icc (0 : ℝ) t then h r else 0)
      ∂(volume.withDensity (exponentialPDF c)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hcongr]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (0 : ℝ) t) hF_zero]
  rw [setIntegral_congr_fun measurableSet_Icc hF_Icc]
  rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem integral_of_indep_pair_backward
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → β}
    (hXY : IndepFun X Y P) (hXm : Measurable X) (hYm : Measurable Y)
    {F : ℝ × β → ℝ} (hFm : Measurable F) {C : ℝ} (hFb : ∀ p, |F p| ≤ C) :
    ∫ ω, F (X ω, Y ω) ∂P = ∫ r, ∫ z, F (r, z) ∂(P.map Y) ∂(P.map X) := by
  have hpair : Measurable fun ω => (X ω, Y ω) := hXm.prodMk hYm
  have hXprob : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply hXm MeasurableSet.univ]; simp⟩
  have hYprob : IsProbabilityMeasure (P.map Y) := ⟨by
    rw [Measure.map_apply hYm MeasurableSet.univ]; simp⟩
  have hInt : Integrable F ((P.map X).prod (P.map Y)) :=
    Integrable.of_bound hFm.aestronglyMeasurable C (Eventually.of_forall hFb)
  rw [← integral_map hpair.aemeasurable hFm.aestronglyMeasurable,
    hXY.map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable,
    integral_prod F hInt]

private theorem isPureJumpPath_shiftPath_backward {S : Type*} {x : ℝ≥0 → S}
    (hx : IsPureJumpPath x) (t : ℝ≥0) :
    IsPureJumpPath (shiftPath t x) := by
  constructor
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[>] r) (𝓝[>] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    exact hcont.eventually (hx.eventually_right (r + t))
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[<] r) (𝓝[<] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    obtain ⟨a, ha⟩ := hx.eventually_left (r + t)
    exact ⟨a, hcont.eventually ha⟩

private noncomputable def thetaPBackward {S : Type*} [MeasurableSpace S]
    (y : PureJumpPath S) : PureJumpPath S :=
  ⟨shiftPath ((jumpTime y.1 1).untopD 0) y.1,
    isPureJumpPath_shiftPath_backward y.2 _⟩

private theorem measurable_thetaP_backward {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable (thetaPBackward (S := S)) :=
  Measurable.subtype_mk (p := IsPureJumpPath)
    (f := fun y : PureJumpPath S => shiftPath ((jumpTime y.1 1).untopD 0) y.1)
    measurable_theta_backward (h := fun y => isPureJumpPath_shiftPath_backward y.2 _)

private theorem indepFun_thetaP_jumpTime_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (thetaPBackward (S := S)) (fun y : PureJumpPath S => jumpTime y.1 1) (Q x) := by
  have hraw := indepFun_shiftPath_jumpTime_one hQ hx
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hraw ⊢
  intro A B hA hB
  obtain ⟨Araw, hAraw, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  have hpre : thetaPBackward ⁻¹' (Subtype.val ⁻¹' Araw) =
      (fun y : PureJumpPath S => shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' Araw := by
    ext y
    simp [thetaPBackward]
  rw [hpre]
  exact hraw Araw B hAraw hB

private theorem map_thetaP_eq_bind_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {x : S} (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (thetaPBackward (S := S)) =
      ((Q x).map (fun y : PureJumpPath S => y.1 ((jumpTime y.1 1).untopD 0))).bind Q := by
  let Qraw : Kernel S (ℝ≥0 → S) := rawKernelBackward Q
  have hQraw (z : S) : Qraw z = (Q z).map Subtype.val :=
    Kernel.map_apply Q measurable_subtype_coe z
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hQlaw : ∀ z : S, IsPathLaw (fun a b => μ (b - a)) (Measure.dirac z) (Qraw z) := by
    intro z
    rw [hQraw]
    exact hQ.isPathLaw z
  have hX := hasTransitionKernels_pureJumpPath_backward hQ x
  have hτst : IsStoppingTime (pathFiltrBackward S) (fun y : PureJumpPath S => jumpTime y.1 1) :=
    isStoppingTime_jumpTime hX.adapted (fun y => y.2) 1
  have hτweak : IsWeaklyOptional (pathFiltrBackward S)
      (fun y : PureJumpPath S => jumpTime y.1 1) :=
    fun t _ => hτst.measurableSet_lt t
  have hFmeas : MeasurableSet[hτweak.rightSpace]
      {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
    rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτweak).1]
    exact Kallenberg.Internal.Martingale.measurable_ambientSpace _
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have hτfin : ∀ᵐ y ∂Q x, jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
  have hτfin_mem : ∀ᵐ y ∂Q x, y ∈ {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
    filter_upwards [hτfin] with y hy
    exact hy
  have hrestrict : (Q x).restrict {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = Q x :=
    Measure.restrict_eq_self_of_ae_mem hτfin_mem
  have : IsProbabilityMeasure (Q x) := inferInstance
  have hθPmeas : Measurable (thetaPBackward (S := S)) := measurable_thetaP_backward
  have hXτmeas : Measurable fun y : PureJumpPath S =>
      y.1 ((jumpTime y.1 1).untopD 0) := measurable_apply_jumpTime 1 0
  refine Measure.ext fun A hA => ?_
  obtain ⟨Araw, hAraw, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  have hSM := measure_shiftPath_inter_eq_lintegral hX (ae_of_all _ fun y => y.2) hQlaw hτweak
    hFmeas (fun _ hy => hy) hAraw
  have hLHS : (Q x) (thetaPBackward ⁻¹' (Subtype.val ⁻¹' Araw)) =
      (Q x) ((fun y : PureJumpPath S =>
        shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' Araw ∩
          {y | jumpTime y.1 1 ≠ ⊤}) := by
    have hpre : thetaPBackward ⁻¹' (Subtype.val ⁻¹' Araw) =
        (fun y : PureJumpPath S => shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' Araw := by
      ext y
      simp [thetaPBackward]
    rw [hpre, Set.inter_comm]
    exact (Measure.measure_inter_eq_of_ae hτfin_mem).symm
  have hQrawA (z : S) : Qraw z Araw = Q z (Subtype.val ⁻¹' Araw) := by
    rw [hQraw z, Measure.map_apply measurable_subtype_coe hAraw]
  calc
    (Q x).map (thetaPBackward (S := S)) (Subtype.val ⁻¹' Araw) =
        (Q x) (thetaPBackward ⁻¹' (Subtype.val ⁻¹' Araw)) := by
      rw [Measure.map_apply hθPmeas (measurable_subtype_coe hAraw)]
    _ = (Q x) ((fun y : PureJumpPath S =>
          shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' Araw ∩
            {y | jumpTime y.1 1 ≠ ⊤}) := hLHS
    _ = ∫⁻ y in {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤},
          Qraw (y.1 ((jumpTime y.1 1).untopD 0)) Araw ∂(Q x) := hSM
    _ = ∫⁻ y, Qraw (y.1 ((jumpTime y.1 1).untopD 0)) Araw ∂(Q x) := by
          rw [hrestrict]
    _ = ∫⁻ y, Q (y.1 ((jumpTime y.1 1).untopD 0)) (Subtype.val ⁻¹' Araw) ∂(Q x) := by
          simp_rw [hQrawA]
    _ = ((Q x).map (fun y : PureJumpPath S =>
          y.1 ((jumpTime y.1 1).untopD 0))).bind Q (Subtype.val ⁻¹' Araw) := by
          rw [Measure.bind_apply (measurable_subtype_coe hAraw) Q.aemeasurable,
            lintegral_map (Q.measurable_coe (measurable_subtype_coe hAraw)) hXτmeas]

private theorem integral_map_thetaP_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    {x : S} (hx : ¬ IsAbsorbing (Q x) x) (u : ℝ≥0) :
    ∫ z : PureJumpPath S, f (z.1 u) ∂((Q x).map (thetaPBackward (S := S))) =
      ((holdingRate (Q x))⁻¹).toReal * ∫ y : S, (∫ z, f z ∂μ u y) ∂α x := by
  have hθPmeas : Measurable (thetaPBackward (S := S)) := measurable_thetaP_backward
  have hfcomp : Measurable fun z : PureJumpPath S => f (z.1 u) :=
    hf.comp (measurable_pureJumpPath_apply u)
  calc
    ∫ z : PureJumpPath S, f (z.1 u) ∂((Q x).map (thetaPBackward (S := S)))
        = ∫ y : PureJumpPath S, f ((thetaPBackward y).1 u) ∂Q x := by
          rw [integral_map hθPmeas.aemeasurable hfcomp.aestronglyMeasurable]
    _ = ∫ y : PureJumpPath S,
          f ((shiftPath ((jumpTime y.1 1).untopD 0) y.1) u) ∂Q x := rfl
    _ = ((holdingRate (Q x))⁻¹).toReal *
          ∫ y : S, (∫ z, f z ∂μ u y) ∂α x :=
        integral_shift_apply_backward hQ hαeq hf hbdd hx u

private theorem ae_apply_zero_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) : ∀ᵐ y ∂Q x, y.1 0 = x := by
  have hcomp : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
    have h1 : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} =
        ((Q x).map fun y => y.1 0) {x}ᶜ := by
      rw [Measure.map_apply (measurable_pureJumpPath_apply (S := S) 0)
        (measurableSet_singleton x).compl]
      rfl
    rw [h1, map_apply_zero_of_isPureJumpFamily hQ x]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcomp] with y hy
  exact not_not.1 hy

private theorem sub_toNNReal_coe {t r : ℝ≥0} (htr : r ≤ t) :
    ((t : ℝ) - (r : ℝ)).toNNReal = t - r := by
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast htr))]
  exact (NNReal.coe_sub htr).symm

private theorem integral_f_eq_tail_add_shift_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    {x : S} (hx : ¬ IsAbsorbing (Q x) x) (t : ℝ≥0) :
    ∫ y : PureJumpPath S, f (y.1 t) ∂Q x =
      f x * Real.exp (-(((holdingRate (Q x)).toReal) * (t : ℝ))) +
      ∫ r in (0 : ℝ)..(t : ℝ),
        Real.exp (-(((holdingRate (Q x)).toReal) * r)) *
          (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
  obtain ⟨hc0, hctop, hτfin, hτlaw⟩ := hasLaw_jumpTime_one hQ hx
  set c : ℝ := (holdingRate (Q x)).toReal with hc_def
  have hcpos : 0 < c := by
    rw [hc_def]
    exact ENNReal.toReal_pos hc0.ne' hctop.ne
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have : IsProbabilityMeasure (Q x) := inferInstance
  let τT : PureJumpPath S → WithTop ℝ≥0 := fun y => jumpTime y.1 1
  let τR : PureJumpPath S → ℝ := fun y => (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)
  let θP : PureJumpPath S → PureJumpPath S := thetaPBackward (S := S)
  have hτlaw' : HasLaw τR (expMeasure c) (Q x) := by
    simpa [τR, c, hc_def] using hτlaw
  let H : ℝ × PureJumpPath S → ℝ := fun p =>
    if p.1 ∈ Set.Icc (0 : ℝ) (t : ℝ) then f (p.2.1 ((t : ℝ) - p.1).toNNReal) else 0
  have hHm : Measurable H := by
    have hcond : MeasurableSet {p : ℝ × PureJumpPath S | p.1 ∈ Set.Icc (0 : ℝ) (t : ℝ)} :=
      measurable_fst measurableSet_Icc
    refine Measurable.ite hcond ?_ measurable_const
    have harg : Measurable fun p : ℝ × PureJumpPath S => ((t : ℝ) - p.1).toNNReal :=
      measurable_real_toNNReal.comp (measurable_const.sub measurable_fst)
    have hpair : Measurable fun p : ℝ × PureJumpPath S =>
        (((t : ℝ) - p.1).toNNReal, p.2) := harg.prodMk measurable_snd
    exact hf.comp (measurable_pureJumpPath_uncurry.comp hpair)
  have hHb : ∀ p : ℝ × PureJumpPath S, |H p| ≤ C := by
    intro p
    dsimp [H]
    by_cases hp : p.1 ∈ Set.Icc (0 : ℝ) (t : ℝ)
    · simp only [hp, ↓reduceIte]
      exact hC _
    · simp only [hp, ↓reduceIte, abs_zero]
      exact hC0
  have hτRmeas : Measurable τR :=
    measurable_coe_nnreal_real.comp ((measurable_jumpTime (S := S) 1).untopD 0)
  have hae_split : (fun y : PureJumpPath S => f (y.1 t)) =ᵐ[Q x]
      fun y => (if (t : WithTop ℝ≥0) < τT y then f x else 0) + H (τR y, θP y) := by
    filter_upwards [ae_apply_zero_backward hQ x, hτfin] with y hy0 hyτ
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hyτ
    have hr' : τT y = (r : WithTop ℝ≥0) := hr.symm
    have hun : (jumpTime y.1 1).untopD (0 : ℝ≥0) = r := by
      have h1 : jumpTime y.1 1 = ((r : ℝ≥0) : WithTop ℝ≥0) := hr'
      rw [h1]
      exact WithTop.untopD_coe (0 : ℝ≥0) r
    have hτR : τR y = (r : ℝ) := by
      dsimp [τR]
      rw [hun]
    by_cases hlt : (t : WithTop ℝ≥0) < τT y
    · have htr0 : t < r := by
        rw [hr'] at hlt
        exact WithTop.coe_lt_coe.1 hlt
      have htr : (t : ℝ) < (r : ℝ) := by exact_mod_cast htr0
      have hyt : y.1 t = x := by
        have h := eq_of_jumpTime_eq_coe (x := y.1) (n := 0) (s := 0) (r := t) rfl zero_le hlt
        rw [h, hy0]
      have hnotmem : τR y ∉ Set.Icc (0 : ℝ) (t : ℝ) := by
        rw [hτR]
        intro hmem
        exact (not_le_of_gt htr) hmem.2
      have hH0 : H (τR y, θP y) = 0 := by
        dsimp [H]
        simp only [hnotmem, ↓reduceIte]
      simp only [hyt, hlt, ↓reduceIte, hH0, add_zero]
    · have htr : r ≤ t := by
        rw [hr'] at hlt
        exact WithTop.coe_le_coe.1 (le_of_not_gt hlt)
      have hτmem : τR y ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
        rw [hτR]
        exact ⟨by positivity, by exact_mod_cast htr⟩
      have hto : ((t : ℝ) - τR y).toNNReal = t - r := by
        rw [hτR]
        exact sub_toNNReal_coe htr
      have hyt : y.1 t = (θP y).1 ((t : ℝ) - τR y).toNNReal := by
        rw [hto]
        dsimp [θP, thetaPBackward, shiftPath]
        rw [hun, tsub_add_cancel_of_le htr]
      have hHval : H (τR y, θP y) =
          f ((θP y).1 ((t : ℝ) - τR y).toNNReal) := by
        dsimp [H]
        simp only [hτmem, ↓reduceIte]
      simp only [hlt, ↓reduceIte, hHval, zero_add, hyt]
  have htail_meas : MeasurableSet {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} :=
    measurableSet_lt measurable_const (measurable_jumpTime (S := S) 1)
  have hInt_tail : Integrable (fun y : PureJumpPath S =>
      if (t : WithTop ℝ≥0) < τT y then f x else 0) (Q x) := by
    refine Integrable.of_bound ?_ |f x| ?_
    · exact (Measurable.ite htail_meas measurable_const measurable_const).aestronglyMeasurable
    · filter_upwards with y
      split_ifs with h
      · simp
      · simp
  have hHmeas_comp : Measurable fun y : PureJumpPath S => H (τR y, θP y) := by
    have hθPmeas : Measurable θP := measurable_thetaP_backward
    exact hHm.comp (hτRmeas.prodMk hθPmeas)
  have hInt_H : Integrable (fun y : PureJumpPath S => H (τR y, θP y)) (Q x) :=
    Integrable.of_bound hHmeas_comp.aestronglyMeasurable C (Eventually.of_forall fun y => hHb _)
  have htail_int : ∫ y : PureJumpPath S,
        (if (t : WithTop ℝ≥0) < τT y then f x else 0) ∂Q x =
      f x * (Q x).real {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} := by
    have hfun : (fun y : PureJumpPath S =>
        if (t : WithTop ℝ≥0) < τT y then f x else 0) =
        {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y}.indicator (fun _ => f x) := by
      funext y
      by_cases h : (t : WithTop ℝ≥0) < τT y
      · simp only [h, ↓reduceIte,
          Set.indicator_of_mem (show y ∈ {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} from h)]
      · simp only [h, ↓reduceIte,
          Set.indicator_of_notMem (show y ∉ {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} from h)]
    rw [hfun, integral_indicator htail_meas]
    simp [Measure.real, mul_comm]
  have htail_meas_eq : (Q x).real {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} =
      Real.exp (-(c * (t : ℝ))) := by
    have hset_ae : {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} =ᵐ[Q x]
        {y : PureJumpPath S | (t : ℝ) < τR y} := by
      filter_upwards [hτfin] with y hy
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hy
      have hr' : τT y = (r : WithTop ℝ≥0) := hr.symm
      have hun : (jumpTime y.1 1).untopD (0 : ℝ≥0) = r := by
        have h1 : jumpTime y.1 1 = ((r : ℝ≥0) : WithTop ℝ≥0) := hr'
        rw [h1]
        exact WithTop.untopD_coe (0 : ℝ≥0) r
      have hτR : τR y = (r : ℝ) := by
        dsimp [τR]
        rw [hun]
      change ((t : WithTop ℝ≥0) < τT y) = ((t : ℝ) < τR y)
      rw [hr', hτR]
      exact propext (by constructor <;> intro h <;> exact_mod_cast h)
    rw [measureReal_congr hset_ae]
    have h1 := hτlaw'.measureReal_eq (p := fun r : ℝ => (t : ℝ) < r) measurableSet_Ioi
    have h1' : (Q x).real {y : PureJumpPath S | (t : ℝ) < τR y} =
        (expMeasure c).real (Set.Ioi (t : ℝ)) := by
      rw [h1]
      congr 1
    rw [h1', expMeasure_real_Ioi hcpos (by positivity)]
  have hHprod : ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x =
      ∫ r, ∫ z : PureJumpPath S, H (r, z) ∂((Q x).map θP) ∂((Q x).map τR) := by
    have hψ : Measurable fun z : WithTop ℝ≥0 => (((z.untopD 0 : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_id.untopD 0)
    have hθPindep := indepFun_thetaP_jumpTime_backward hQ hx
    have hτθP : IndepFun τR θP (Q x) := by
      have h1 := (hθPindep.comp measurable_id hψ).symm
      simpa [Function.comp_def, τR, θP] using h1
    have hθPmeas : Measurable θP := measurable_thetaP_backward
    exact integral_of_indep_pair_backward hτθP hτRmeas hθPmeas hHm hHb
  have hinner : ∀ r : ℝ,
      (∫ z : PureJumpPath S, H (r, z) ∂((Q x).map θP)) =
        if r ∈ Set.Icc (0 : ℝ) (t : ℝ) then
          ((holdingRate (Q x))⁻¹).toReal *
            (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) else 0 := by
    intro r
    by_cases hr : r ∈ Set.Icc (0 : ℝ) (t : ℝ)
    · have hH_eq : ∀ z : PureJumpPath S, H (r, z) =
          f (z.1 ((t : ℝ) - r).toNNReal) := by
        intro z
        dsimp [H]
        simp only [hr, ↓reduceIte]
      simp only [hr, ↓reduceIte]
      rw [integral_congr_ae (Eventually.of_forall fun z => hH_eq z)]
      exact integral_map_thetaP_backward hQ hαeq hf ⟨C, hC⟩ hx ((t : ℝ) - r).toNNReal
    · have hH0 : ∀ z : PureJumpPath S, H (r, z) = 0 := by
        intro z
        dsimp [H]
        simp only [hr, ↓reduceIte]
      simp only [hr, ↓reduceIte]
      rw [integral_congr_ae (Eventually.of_forall fun z => hH0 z)]
      simp
  have hH_int_eq : ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x =
      ∫ r, (if r ∈ Set.Icc (0 : ℝ) (t : ℝ) then
          ((holdingRate (Q x))⁻¹).toReal *
            (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) else 0) ∂((Q x).map τR) := by
    rw [hHprod]
    exact integral_congr_ae (Eventually.of_forall fun r => hinner r)
  have hH_final : ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x =
      ∫ r in (0 : ℝ)..(t : ℝ),
        Real.exp (-(c * r)) *
          (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) := by
    rw [hH_int_eq, hτlaw'.map_eq]
    have hdensity := integral_expMeasure_indicator_Icc hcpos (by positivity : (0 : ℝ) ≤ t)
      (h := fun r => ((holdingRate (Q x))⁻¹).toReal *
        (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x))
    rw [hdensity]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hcinv : c * ((holdingRate (Q x))⁻¹).toReal = 1 := by
      rw [hc_def, ENNReal.toReal_inv]
      exact mul_inv_cancel₀ hcpos.ne'
    calc
      c * Real.exp (-(c * r)) * (((holdingRate (Q x))⁻¹).toReal *
          (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x))
          = (c * ((holdingRate (Q x))⁻¹).toReal) *
              (Real.exp (-(c * r)) *
                (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x)) := by ring
      _ = Real.exp (-(c * r)) *
            (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) := by
            rw [hcinv, one_mul]
  calc
    ∫ y : PureJumpPath S, f (y.1 t) ∂Q x
        = ∫ y : PureJumpPath S,
            ((if (t : WithTop ℝ≥0) < τT y then f x else 0) + H (τR y, θP y)) ∂Q x :=
          integral_congr_ae hae_split
    _ = ∫ y : PureJumpPath S, (if (t : WithTop ℝ≥0) < τT y then f x else 0) ∂Q x +
          ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x :=
          integral_add hInt_tail hInt_H
    _ = f x * (Q x).real {y : PureJumpPath S | (t : WithTop ℝ≥0) < τT y} +
          ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x := by rw [htail_int]
    _ = f x * Real.exp (-(c * (t : ℝ))) +
          ∫ y : PureJumpPath S, H (τR y, θP y) ∂Q x := by rw [htail_meas_eq]
    _ = f x * Real.exp (-(c * (t : ℝ))) +
          ∫ r in (0 : ℝ)..(t : ℝ),
            Real.exp (-(c * r)) *
              (∫ y : S, (∫ z, f z ∂μ ((t : ℝ) - r).toNNReal y) ∂α x) := by
          rw [hH_final]

private theorem interval_integral_shift_exp_backward {c t : ℝ} (G : ℝ≥0 → ℝ) :
    ∫ r in (0 : ℝ)..t, Real.exp (-(c * r)) * G ((t - r).toNNReal) =
      Real.exp (-(c * t)) * ∫ s in (0 : ℝ)..t, Real.exp (c * s) * G s.toNNReal := by
  have hpoint : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      Real.exp (-(c * r)) * G ((t - r).toNNReal) =
        Real.exp (-(c * t)) * (Real.exp (c * (t - r)) * G ((t - r).toNNReal)) := by
    intro r _
    have h1 : -(c * t) + c * (t - r) = -(c * r) := by ring
    rw [← h1, Real.exp_add]
    ring
  calc
    ∫ r in (0 : ℝ)..t, Real.exp (-(c * r)) * G ((t - r).toNNReal)
        = ∫ r in (0 : ℝ)..t,
            Real.exp (-(c * t)) * (Real.exp (c * (t - r)) * G ((t - r).toNNReal)) :=
          intervalIntegral.integral_congr hpoint
    _ = Real.exp (-(c * t)) *
          ∫ r in (0 : ℝ)..t, Real.exp (c * (t - r)) * G ((t - r).toNNReal) := by
          rw [intervalIntegral.integral_const_mul]
    _ = Real.exp (-(c * t)) *
          ∫ r in (0 : ℝ)..t, (fun s : ℝ => Real.exp (c * s) * G s.toNNReal) (t - r) := rfl
    _ = Real.exp (-(c * t)) *
          ∫ s in (t - t)..(t - 0), Real.exp (c * s) * G s.toNNReal := by
          rw [intervalIntegral.integral_comp_sub_left
            (f := fun s : ℝ => Real.exp (c * s) * G s.toNNReal) (d := t)]
    _ = Real.exp (-(c * t)) *
          ∫ s in (0 : ℝ)..t, Real.exp (c * s) * G s.toNNReal := by simp

private theorem semigroup_integral_eq_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    {x : S} (hx : ¬ IsAbsorbing (Q x) x) (t : ℝ≥0) :
    ∫ z, f z ∂μ t x =
      Real.exp (-(((holdingRate (Q x)).toReal) * (t : ℝ))) *
        (f x + ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (((holdingRate (Q x)).toReal) * s) *
            (∫ y : S, (∫ z, f z ∂μ s.toNNReal y) ∂α x)) := by
  rw [integral_mu_eq_integral_Q_backward hQ hf x t,
    integral_f_eq_tail_add_shift_backward hQ hαeq hf hbdd hx t]
  set c : ℝ := (holdingRate (Q x)).toReal with hc_def
  rw [interval_integral_shift_exp_backward (c := c) (t := (t : ℝ))
    (G := fun u : ℝ≥0 => ∫ y : S, (∫ z, f z ∂μ u y) ∂α x)]
  ring

private theorem absorbing_integral_eq_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} (hf : Measurable f) {x : S}
    (habs : IsAbsorbing (Q x) x) (t : ℝ≥0) :
    ∫ z, f z ∂μ t x = f x := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have : IsProbabilityMeasure (Q x) := inferInstance
  have hae : (fun y : PureJumpPath S => y.1 t) =ᵐ[Q x] fun _ => x := by
    filter_upwards [habs] with y hy
    exact hy t
  have hmap : μ t x = Measure.dirac x := by
    rw [← map_eval_eq_mu_backward hQ x t, Measure.map_congr hae]
    simp
  rw [hmap]
  exact integral_dirac' f x hf.stronglyMeasurable

private theorem measurable_integral_T_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} (hf : Measurable f) (x : S) :
    Measurable fun s : ℝ≥0 => ∫ y, (∫ z, f z ∂μ s y) ∂α x := by
  have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
  have hsm := (measurable_T_backward hQ hf).stronglyMeasurable.integral_prod_right'
    (ν := α x)
  exact hsm.measurable

private theorem abs_integral_T_alpha_le_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) (s : ℝ≥0) (x : S) :
    |∫ y, (∫ z, f z ∂μ s y) ∂α x| ≤ C * (α x Set.univ).toReal := by
  have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
  have h := norm_integral_le_of_norm_le_const (μ := α x)
    (f := fun y => ∫ z, f z ∂μ s y) (C := C)
    (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hbdd s y)
  simpa [Real.norm_eq_abs, Measure.real] using h

private theorem abs_le_max_abs_of_mem_uIcc {a b s : ℝ} (hs : s ∈ Set.uIcc a b) :
    |s| ≤ max |a| |b| := by
  let M : ℝ := max |a| |b|
  have haM : |a| ≤ M := le_max_left _ _
  have hbM : |b| ≤ M := le_max_right _ _
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hs
    have hs' := Set.mem_Icc.mp hs
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, haM, hs'.1],
      by linarith [le_abs_self b, hbM, hs'.2]⟩
  · rw [Set.uIcc_of_ge hba] at hs
    have hs' := Set.mem_Icc.mp hs
    exact abs_le.mpr ⟨by linarith [neg_abs_le b, hbM, hs'.1],
      by linarith [le_abs_self a, haM, hs'.2]⟩

private theorem intervalIntegrable_exp_mul_integral_T_backward
    {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (y : S) :
    ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ => Real.exp (((holdingRate (Q y)).toReal) * s) *
        (∫ z, (∫ w, f w ∂μ s.toNNReal z) ∂α y)) volume a b := by
  obtain ⟨C, hC⟩ := hbdd
  have hfin : IsFiniteMeasure (α y) := ⟨by simpa using hαfin y⟩
  let G : ℝ≥0 → ℝ := fun u => ∫ z, (∫ w, f w ∂μ u z) ∂α y
  have hGbound (u : ℝ≥0) : |G u| ≤ C * (α y Set.univ).toReal :=
    abs_integral_T_alpha_le_backward hQ hαfin hC u y
  have hGmeas : Measurable G := measurable_integral_T_backward hQ hαfin hf y
  let c : ℝ := (holdingRate (Q y)).toReal
  let φ : ℝ → ℝ := fun s => Real.exp (c * s) * G s.toNNReal
  have hφmeas : Measurable φ := by
    have hto : Measurable fun s : ℝ => s.toNNReal := measurable_real_toNNReal
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (hGmeas.comp hto)
  intro a b
  let M : ℝ := max |a| |b|
  let K : ℝ := Real.exp (|c| * M) * (C * (α y Set.univ).toReal)
  have hbound : ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)), ‖φ s‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hsM : |s| ≤ M := abs_le_max_abs_of_mem_uIcc (Set.uIoc_subset_uIcc hs)
    have hexp : Real.exp (c * s) ≤ Real.exp (|c| * M) := by
      apply Real.exp_le_exp.mpr
      calc
        c * s ≤ |c * s| := le_abs_self _
        _ = |c| * |s| := abs_mul c s
        _ ≤ |c| * M := mul_le_mul_of_nonneg_left hsM (abs_nonneg c)
    have hGb := hGbound s.toNNReal
    dsimp [φ, K]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hGb (abs_nonneg _) (Real.exp_pos _).le
  have hIntOn : IntegrableOn φ (Set.uIoc a b) volume := by
    refine IntegrableOn.of_bound (by simp) ?_ K hbound
    exact AEStronglyMeasurable.mono_measure hφmeas.aestronglyMeasurable Measure.restrict_le_self
  rw [intervalIntegrable_iff]
  exact hIntOn

private theorem continuous_interval_integral_T_backward
    {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (y : S) :
    Continuous fun t : ℝ≥0 =>
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (((holdingRate (Q y)).toReal) * s) *
        (∫ z, (∫ w, f w ∂μ s.toNNReal z) ∂α y) := by
  have h_int := intervalIntegrable_exp_mul_integral_T_backward hQ hαfin hf hbdd y
  exact (intervalIntegral.continuous_primitive h_int 0).comp continuous_subtype_val

private theorem continuous_integral_mu_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (y : S) :
    Continuous fun t : ℝ≥0 => ∫ z, f z ∂μ t y := by
  by_cases hx : IsAbsorbing (Q y) y
  · have hconst : (fun t : ℝ≥0 => ∫ z, f z ∂μ t y) = fun _ => f y := by
      funext t
      exact absorbing_integral_eq_backward hQ hf hx t
    rw [hconst]
    exact continuous_const
  · let c : ℝ := (holdingRate (Q y)).toReal
    let G : ℝ≥0 → ℝ := fun u => ∫ z, (∫ w, f w ∂μ u z) ∂α y
    let Φ : ℝ≥0 → ℝ := fun t =>
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s) * G s.toNNReal
    have hΦ : Continuous Φ := continuous_interval_integral_T_backward hQ hαfin hf hbdd y
    have hF : Continuous fun t : ℝ≥0 => Real.exp (-(c * (t : ℝ))) * (f y + Φ t) :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).mul
        (continuous_const.add hΦ)
    refine hF.congr fun t => ?_
    simpa [c, G, Φ] using (semigroup_integral_eq_backward hQ hαeq hf hbdd hx t).symm

private theorem continuous_integral_alpha_T_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    Continuous fun t : ℝ≥0 => ∫ y, (∫ z, f z ∂μ t y) ∂α x := by
  obtain ⟨C, hC⟩ := hbdd
  have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
  refine continuous_of_dominated (μ := α x)
    (F := fun (t : ℝ≥0) (y : S) => ∫ z, f z ∂μ t y) (bound := fun _ => C) ?_ ?_ ?_ ?_
  · intro t
    have hm : Measurable fun y : S => ∫ z, f z ∂μ t y :=
      (measurable_T_backward hQ hf).comp (measurable_const.prodMk measurable_id)
    exact hm.aestronglyMeasurable
  · intro t
    filter_upwards with y
    simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hC t y
  · exact integrable_const C
  · exact Eventually.of_forall fun y =>
      continuous_integral_mu_backward hQ hαeq hαfin hf ⟨C, hC⟩ y

private theorem generator_eq_integral_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) (t : ℝ≥0) :
    (∫ y, (∫ z, f z ∂μ t y) ∂α x) - (holdingRate (Q x)).toReal * (∫ z, f z ∂μ t x) =
      ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  obtain ⟨C, hC⟩ := hbdd
  have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
  have hA_meas : Measurable fun y : S => ∫ z, f z ∂μ t y :=
    (measurable_T_backward hQ hf).comp (measurable_const.prodMk measurable_id)
  have hA_int : Integrable (fun y : S => ∫ z, f z ∂μ t y) (α x) := by
    refine Integrable.of_bound hA_meas.aestronglyMeasurable C (Eventually.of_forall fun y => ?_)
    simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hC t y
  have hconst_int : Integrable (fun _ : S => ∫ z, f z ∂μ t x) (α x) := integrable_const _
  rw [integral_sub hA_int hconst_int]
  have hconst_eval : ∫ _ : S, (∫ z, f z ∂μ t x) ∂α x =
      (α x Set.univ).toReal * (∫ z, f z ∂μ t x) := by
    rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  rw [hconst_eval, hαuniv x]

private theorem hasDerivWithinAt_integral_mu_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (x : S) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x)
      (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) (t : ℝ) := by
  by_cases hx : IsAbsorbing (Q x) x
  · have hspec := HasRateKernel_jumpKernel_spec ⟨Q, hQ, hαeq⟩ hQ x
    have hzeroα : α x = 0 := by
      rw [hspec.2.1, (hspec.2.2.1).1 hx, zero_smul]
    have hconst : (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x) = fun _ => f x := by
      funext s
      exact absorbing_integral_eq_backward hQ hf hx s.toNNReal
    rw [hconst]
    have htarget0 : (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) = 0 := by
      rw [hzeroα]
      simp
    rw [htarget0]
    exact (hasDerivAt_const (t : ℝ) (f x)).hasDerivWithinAt
  · let c : ℝ := (holdingRate (Q x)).toReal
    let G : ℝ≥0 → ℝ := fun u => ∫ y, (∫ z, f z ∂μ u y) ∂α x
    let φ : ℝ → ℝ := fun s => Real.exp (c * s) * G s.toNNReal
    let Φ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, φ r
    let F : ℝ → ℝ := fun s => Real.exp (-(c * s)) * (f x + Φ s)
    have hGcont : Continuous G :=
      continuous_integral_alpha_T_backward hQ hαeq hαfin hf hbdd x
    have hφcont : Continuous φ := by
      have h1 : Continuous fun s : ℝ => Real.exp (c * s) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have h2 : Continuous fun s : ℝ => G s.toNNReal :=
        hGcont.comp (continuous_real_toNNReal.comp continuous_id)
      exact h1.mul h2
    have hΦderiv (s : ℝ) : HasDerivAt Φ (φ s) s := by
      exact intervalIntegral.integral_hasDerivAt_right
        (hφcont.intervalIntegrable 0 s)
        (hφcont.stronglyMeasurableAtFilter volume (𝓝 s))
        hφcont.continuousAt
    have h_exp_deriv : HasDerivAt (fun s : ℝ => Real.exp (-(c * s)))
        (-c * Real.exp (-(c * (t : ℝ)))) (t : ℝ) := by
      have hlin : HasDerivAt (fun s : ℝ => -(c * s)) (-c) (t : ℝ) := by
        have h := ((hasDerivAt_id (t : ℝ)).const_mul c).neg
        convert h using 1
        · ext s
          simp
        · ring
      have hexp := hlin.exp
      convert hexp using 1
      ring
    have h_inner_deriv : HasDerivAt (fun s : ℝ => f x + Φ s) (φ (t : ℝ)) (t : ℝ) :=
      (hΦderiv (t : ℝ)).const_add (f x)
    have hprod := h_exp_deriv.mul h_inner_deriv
    have hFt : Real.exp (-(c * (t : ℝ))) * (f x + Φ (t : ℝ)) = ∫ z, f z ∂μ t x := by
      simpa [F, Φ, φ, G, c, Real.toNNReal_coe] using
        (semigroup_integral_eq_backward hQ hαeq hf hbdd hx t).symm
    have hφeval : Real.exp (-(c * (t : ℝ))) * φ (t : ℝ) =
        ∫ y, (∫ z, f z ∂μ t y) ∂α x := by
      have hexp : Real.exp (-(c * (t : ℝ))) * Real.exp (c * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        simp
      dsimp [φ, G]
      rw [Real.toNNReal_coe]
      calc
        Real.exp (-(c * (t : ℝ))) * (Real.exp (c * (t : ℝ)) *
            ∫ y, (∫ z, f z ∂μ t y) ∂α x)
            = (Real.exp (-(c * (t : ℝ))) * Real.exp (c * (t : ℝ))) *
                ∫ y, (∫ z, f z ∂μ t y) ∂α x := by ring
        _ = ∫ y, (∫ z, f z ∂μ t y) ∂α x := by rw [hexp, one_mul]
    have hder_eq : (-c * Real.exp (-(c * (t : ℝ)))) * (f x + Φ (t : ℝ)) +
        Real.exp (-(c * (t : ℝ))) * φ (t : ℝ) =
        ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
      calc
        (-c * Real.exp (-(c * (t : ℝ)))) * (f x + Φ (t : ℝ)) +
            Real.exp (-(c * (t : ℝ))) * φ (t : ℝ)
            = (-c) * (Real.exp (-(c * (t : ℝ))) * (f x + Φ (t : ℝ))) +
              Real.exp (-(c * (t : ℝ))) * φ (t : ℝ) := by ring
        _ = (-c) * (∫ z, f z ∂μ t x) + ∫ y, (∫ z, f z ∂μ t y) ∂α x := by rw [hFt, hφeval]
        _ = ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
            rw [← generator_eq_integral_backward hQ hαfin hαuniv hf hbdd x t]
            ring
    have hF_deriv : HasDerivAt F
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (t : ℝ) :=
      hprod.congr_deriv hder_eq
    have hF_within : HasDerivWithinAt F
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) (t : ℝ) :=
      hF_deriv.hasDerivWithinAt (s := Set.Ici 0)
    have hcongr : ∀ s ∈ Set.Ici (0 : ℝ),
        (∫ z, f z ∂μ s.toNNReal x) = F s := by
      intro s hs
      have hs0 : 0 ≤ s := hs
      have hsc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
      have h := semigroup_integral_eq_backward hQ hαeq hf hbdd hx s.toNNReal
      simpa [F, Φ, φ, G, c, hsc] using h
    exact hF_within.congr hcongr (hcongr (t : ℝ) (by exact_mod_cast t.2))

private theorem continuous_generator_integral_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    Continuous fun t : ℝ≥0 =>
      ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  have heq : (fun t : ℝ≥0 =>
        ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) =
      fun t : ℝ≥0 =>
        (∫ y, (∫ z, f z ∂μ t y) ∂α x) -
          (holdingRate (Q x)).toReal * (∫ z, f z ∂μ t x) := by
    funext t
    exact (generator_eq_integral_backward hQ hαfin hαuniv hf hbdd x t).symm
  rw [heq]
  exact (continuous_integral_alpha_T_backward hQ hαeq hαfin hf hbdd x).sub
    (continuous_const.mul (continuous_integral_mu_backward hQ hαeq hαfin hf hbdd x))

/-- [kallenberg2021], Theorem 13.9 (Kolmogorov), formula (6): let `α` be the rate kernel of a pure
jump-type Markov process with transition kernels `μ_t`, let `f` be bounded and measurable, and
`T_t f(x) = ∫ f dμ_t(x, ·)`. For fixed `x`, the function `t ↦ T_t f(x)` has at every `t ≥ 0` the
derivative `∫ (T_t f(y) - T_t f(x)) α(x, dy)`, one-sided at `t = 0`, and this derivative is
continuous in `t`. -/
theorem hasDerivWithinAt_semigroup
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) {f : S → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) t) ∧
      Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hα' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hαfin : α.IsPointwiseFinite := (HasRateKernel_properties hα').1
  have hαuniv : ∀ y, α y Set.univ = holdingRate (Q y) :=
    fun y => (HasRateKernel_jumpKernel_spec hα' hQ y).1
  refine ⟨fun t => hasDerivWithinAt_integral_mu_backward hQ hαeq hαfin hαuniv hf hbdd x t, ?_⟩
  exact continuous_generator_integral_backward hQ hαeq hαfin hαuniv hf hbdd x

private theorem integral_mu_zero_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} (hf : Measurable f) (x : S) :
    ∫ z, f z ∂μ 0 x = f x := by
  have h0 : μ 0 = Kernel.id := hQ.isTransitionSemigroup.zero
  rw [h0]
  change ∫ z, f z ∂Measure.dirac x = f x
  exact integral_dirac' f x hf.stronglyMeasurable

private theorem generator_zero_eq_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    ∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x =
      (∫ y, f y ∂α x) - f x * (α x Set.univ).toReal := by
  have h := generator_eq_integral_backward hQ hαfin hαuniv hf hbdd x 0
  have h0 : ∀ z, ∫ w, f w ∂μ 0 z = f z := fun z => integral_mu_zero_backward hQ hf z
  rw [← h]
  simp only [h0, hαuniv x]
  ring

/-- The generator applied to a function bounded by `C` is bounded by `2 C` times the total rate, at
each time. -/
theorem abs_generator_le_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    {f : S → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (s : ℝ≥0) (x : S) :
    |∫ y, ((∫ z, f z ∂μ s y) - ∫ z, f z ∂μ s x) ∂α x| ≤
      2 * C * (α x Set.univ).toReal := by
  have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
  have h := norm_integral_le_of_norm_le_const (μ := α x)
    (f := fun y : S => (∫ z, f z ∂μ s y) - (∫ z, f z ∂μ s x)) (C := 2 * C)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      calc
        |(∫ z, f z ∂μ s y) - (∫ z, f z ∂μ s x)|
            ≤ |∫ z, f z ∂μ s y| + |∫ z, f z ∂μ s x| := abs_sub _ _
        _ ≤ C + C := add_le_add (abs_T_le_backward hQ hC s y) (abs_T_le_backward hQ hC s x)
        _ = 2 * C := by ring)
  simpa [Real.norm_eq_abs, Measure.real] using h

private theorem abs_quotient_T_sub_zero_le_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (x : S) {h : ℝ} (hh : 0 < h) :
    |((∫ z, f z ∂μ h.toNNReal x) - (∫ z, f z ∂μ 0 x)) / h| ≤
      2 * C * (α x Set.univ).toReal := by
  let T : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
  let T' : ℝ → ℝ := fun s =>
    ∫ y, ((∫ z, f z ∂μ s.toNNReal y) - ∫ z, f z ∂μ s.toNNReal x) ∂α x
  have hTcont : Continuous T := by
    have hcont := continuous_integral_mu_backward hQ hαeq hαfin hf ⟨C, hC⟩ x
    exact hcont.comp (continuous_real_toNNReal.comp continuous_id)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) h,
      ‖T' s‖ ≤ 2 * C * (α x Set.univ).toReal := by
    intro s _
    rw [Real.norm_eq_abs]
    exact abs_generator_le_backward hQ hαfin hC s.toNNReal x
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) h, HasDerivWithinAt T (T' s) (Set.Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have htco : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
    have hder := hasDerivWithinAt_integral_mu_backward hQ hαeq hαfin hαuniv hf ⟨C, hC⟩ x
      s.toNNReal
    have hder' : HasDerivWithinAt T (T' s) (Set.Ici 0) ((s.toNNReal : ℝ)) := by
      simpa [T, T'] using hder
    rw [htco] at hder'
    by_cases hs_eq : s = 0
    · subst hs_eq
      exact hder'
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
      have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 s := by
        refine Filter.mem_of_superset (Ioi_mem_nhds hs_pos) ?_
        intro z hz
        exact le_of_lt hz
      have hderAt := hder'.hasDerivAt hmem
      exact hderAt.hasDerivWithinAt
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
    (a := (0 : ℝ)) (b := h) (f := T) (f' := T')
    hTcont.continuousOn hderiv hbound h (Set.mem_Icc.mpr ⟨le_of_lt hh, le_rfl⟩)
  have hT0 : T 0 = ∫ z, f z ∂μ 0 x := by
    simp [T]
  have hseg' : |T h - T 0| ≤ (2 * C * (α x Set.univ).toReal) * h := by
    simpa [Real.norm_eq_abs, sub_zero] using hseg
  have hTh : T h = ∫ z, f z ∂μ h.toNNReal x := rfl
  rw [← hTh, ← hT0, abs_div, abs_of_pos hh]
  exact (div_le_iff₀ hh).2 (by simpa [sub_zero] using hseg')

private theorem bind_alpha_eq_withDensity_iff_backward
    {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hαsmul : ∀ x, α x = α x Set.univ • α.jumpKernel x) (ν : Measure S) :
    ν.bind α = ν.withDensity (fun x => α x Set.univ) ↔
      α.jumpKernel.Invariant (ν.withDensity fun x => α x Set.univ) := by
  let c : S → ℝ≥0∞ := fun x => α x Set.univ
  have hcmeas : Measurable c := α.measurable_coe MeasurableSet.univ
  have hcomp : (ν.withDensity c).bind α.jumpKernel = ν.bind α := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB α.jumpKernel.aemeasurable,
      Measure.bind_apply hB α.aemeasurable]
    calc
      ∫⁻ x, α.jumpKernel x B ∂(ν.withDensity c)
          = ∫⁻ x, c x * α.jumpKernel x B ∂ν := by
            rw [lintegral_withDensity_eq_lintegral_mul ν hcmeas
              (α.jumpKernel.measurable_coe hB)]
            simp only [Pi.mul_apply]
      _ = ∫⁻ x, α x B ∂ν := by
            refine lintegral_congr fun x => ?_
            rw [hαsmul x, Measure.smul_apply, smul_eq_mul]
  constructor
  · intro h
    change (ν.withDensity c).bind α.jumpKernel = ν.withDensity c
    rw [hcomp]
    exact h
  · intro h
    change ν.bind α = ν.withDensity c
    rw [← hcomp]
    exact h

private noncomputable def invSuccReal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private noncomputable def invSuccNNReal (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private theorem invSuccNNReal_coe (n : ℕ) :
    ((invSuccNNReal n : ℝ≥0) : ℝ) = invSuccReal n := by
  dsimp [invSuccNNReal, invSuccReal]
  push_cast
  ring

private theorem invSuccReal_pos (n : ℕ) : 0 < invSuccReal n := by
  dsimp [invSuccReal]
  positivity

private theorem invSuccReal_toNNReal (n : ℕ) :
    (invSuccReal n).toNNReal = invSuccNNReal n := by
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (le_of_lt (invSuccReal_pos n)), invSuccNNReal_coe]

private theorem tendsto_invSuccReal :
    Tendsto invSuccReal atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h' : invSuccReal = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
    funext n
    simp [invSuccReal]
  rw [h']
  exact h

private theorem tendsto_quotient_integral_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    Tendsto (fun n : ℕ => ∫ x,
        (((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) /
          invSuccReal n) ∂ν)
      atTop (𝓝 (∫ x, (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x) ∂ν)) := by
  obtain ⟨C, hC⟩ := hbdd
  let C' : ℝ := max C 0
  have hC' : ∀ z, |f z| ≤ C' := fun z => le_trans (hC z) (le_max_left C 0)
  have hC'0 : 0 ≤ C' := le_max_right C 0
  let bound : S → ℝ := fun x => 2 * C' * (α x Set.univ).toReal
  have hcmeas : Measurable fun x => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_int : Integrable (fun x => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hbound_int : Integrable bound ν := by
    dsimp [bound]
    simpa [mul_assoc] using hc_int.const_mul (2 * C')
  let F : ℕ → S → ℝ := fun n x =>
    ((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) / invSuccReal n
  have hTmeas (s : ℝ≥0) : Measurable fun x : S => ∫ z, f z ∂μ s x :=
    (measurable_T_backward hQ hf).comp (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) ν := by
    intro n
    dsimp [F]
    have h1 : Measurable fun x : S =>
        ((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) / invSuccReal n :=
      ((hTmeas (invSuccNNReal n)).sub (hTmeas 0)).div_const _
    exact h1.aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ bound x := by
    intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have h := abs_quotient_T_sub_zero_le_backward hQ hαeq hαfin hαuniv hf hC' x
      (invSuccReal_pos n)
    simpa [F, bound, invSuccReal_toNNReal] using h
  have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun n : ℕ => F n x) atTop
      (𝓝 (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x)) := by
    filter_upwards with x
    let Tfun : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
    have hder0 := hasDerivWithinAt_integral_mu_backward hQ hαeq hαfin hαuniv hf ⟨C', hC'⟩ x 0
    have hslope : Tendsto (slope Tfun 0) (𝓝[Set.Ici (0 : ℝ) \ {0}] 0)
        (𝓝 (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x)) := by
      exact (hasDerivWithinAt_iff_tendsto_slope).1 (by simpa [Tfun] using hder0)
    have hseq : Tendsto (fun n : ℕ => invSuccReal n) atTop
        (𝓝[Set.Ici (0 : ℝ) \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_invSuccReal, ?_⟩
      exact Eventually.of_forall fun n =>
        ⟨le_of_lt (invSuccReal_pos n), ne_of_gt (invSuccReal_pos n)⟩
    have hcomp := hslope.comp hseq
    have hF_eq : (fun n : ℕ => F n x) =
        fun n : ℕ => slope Tfun 0 (invSuccReal n) := by
      funext n
      simp [F, Tfun, slope_def_field, invSuccReal_toNNReal, sub_zero]
    rw [hF_eq]
    exact hcomp
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

private theorem integral_alpha_indicator_eq_bind_backward
    {S : Type*} [MeasurableSpace S] {α : Kernel S S} {ν : Measure S}
    (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (α x B).toReal ∂ν = ((ν.bind α) B).toReal := by
  have hαB_meas : Measurable fun x : S => α x B := α.measurable_coe hB
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hae : ∀ᵐ x ∂ν, α x B < ∞ := by
    filter_upwards [ae_lt_top hcmeas (ne_of_lt hc)] with x hx
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ B)) hx
  rw [integral_toReal hαB_meas.aemeasurable hae,
    Measure.bind_apply hB α.aemeasurable]

private theorem integral_withDensity_indicator_backward
    {S : Type*} [MeasurableSpace S] {α : Kernel S S} {ν : Measure S}
    (hαfin : α.IsPointwiseFinite) {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) x) * (α x Set.univ).toReal ∂ν =
      ((ν.withDensity fun x => α x Set.univ) B).toReal := by
  let c : S → ℝ≥0∞ := fun x => α x Set.univ
  have hcmeas : Measurable c := α.measurable_coe MeasurableSet.univ
  have hae_top : ∀ᵐ x ∂ν, c x < ∞ := Eventually.of_forall fun x => hαfin x
  have h1 : ∫ x, (Set.indicator B (fun _ => (1 : ℝ)) x) ∂(ν.withDensity c) =
      ((ν.withDensity c) B).toReal := by
    rw [integral_indicator hB]
    simp [Measure.real]
  rw [← h1, integral_withDensity_eq_integral_toReal_smul hcmeas hae_top]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [c, smul_eq_mul, mul_comm]

private theorem integral_generator_zero_indicator_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    {B : Set S} (hB : MeasurableSet B) :
    ∫ x, (∫ y, ((∫ z, (Set.indicator B (fun _ => (1 : ℝ)) z) ∂μ 0 y) -
        (∫ z, (Set.indicator B (fun _ => (1 : ℝ)) z) ∂μ 0 x)) ∂α x) ∂ν =
      ((ν.bind α) B).toReal -
        ((ν.withDensity fun x => α x Set.univ) B).toReal := by
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hbdd : ∃ C, ∀ z, |f z| ≤ C := by
    refine ⟨1, fun z => ?_⟩
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_int : Integrable (fun x : S => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hpt : ∀ x : S,
      (∫ y, ((∫ z, f z ∂μ 0 y) - (∫ z, f z ∂μ 0 x)) ∂α x) =
        (α x B).toReal - f x * (α x Set.univ).toReal := by
    intro x
    rw [generator_zero_eq_backward hQ hαfin hαuniv hf hbdd x]
    congr 1
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have h_eq1 : (fun x : S => (∫ y, ((∫ z, f z ∂μ 0 y) -
      (∫ z, f z ∂μ 0 x)) ∂α x)) =
      fun x => (α x B).toReal - f x * (α x Set.univ).toReal := by
    funext x
    exact hpt x
  rw [integral_congr_ae (Eventually.of_forall fun x => hpt x)]
  have hαB_meas : Measurable fun x : S => α x B := α.measurable_coe hB
  have hf_meas : Measurable f := hf
  have hA_int : Integrable (fun x : S => (α x B).toReal) ν := by
    refine Integrable.mono' hc_int hαB_meas.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_of_lt (hαfin x)) (measure_mono (Set.subset_univ B))
  have hB_int : Integrable (fun x : S => f x * (α x Set.univ).toReal) ν := by
    refine Integrable.mono' hc_int (hf_meas.mul hcmeas.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hfx : |f x| ≤ 1 := by
      by_cases hx : x ∈ B <;> simp [f, hx]
    calc
      |f x| * (α x Set.univ).toReal ≤ 1 * (α x Set.univ).toReal :=
        mul_le_mul_of_nonneg_right hfx ENNReal.toReal_nonneg
      _ = (α x Set.univ).toReal := one_mul _
  rw [integral_sub hA_int hB_int]
  rw [integral_alpha_indicator_eq_bind_backward hc hB,
    integral_withDensity_indicator_backward hαfin hB]

private theorem invariant_all_imp_bind_alpha_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hinv : ∀ t, (μ t).Invariant ν) :
    ν.bind α = ν.withDensity (fun x => α x Set.univ) := by
  refine Measure.ext fun B hB => ?_
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hbdd : ∃ C, ∀ z, |f z| ≤ C := by
    refine ⟨1, fun z => ?_⟩
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hlim := tendsto_quotient_integral_backward hQ hαeq hαfin hαuniv hf hbdd ν hc
  have hTmeas (s : ℝ≥0) : Measurable fun x : S => ∫ z, f z ∂μ s x :=
    (measurable_T_backward hQ hf).comp (measurable_const.prodMk measurable_id)
  have hT_int (s : ℝ≥0) : Integrable (fun x : S => ∫ z, f z ∂μ s x) ν := by
    refine Integrable.of_bound (hTmeas s).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using abs_T_le_backward hQ (fun z => by
      by_cases hz : z ∈ B <;> simp [f, hz]) s x
  have hf_ν_int : Integrable f ν := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using (show |f x| ≤ 1 by
      by_cases hx : x ∈ B <;> simp [f, hx])
  have hT0_eq : ∀ x : S, ∫ z, f z ∂μ 0 x = f x :=
    fun x => integral_mu_zero_backward hQ hf x
  have hTs_eq_ν : ∀ s : ℝ≥0, ∫ x, (∫ z, f z ∂μ s x) ∂ν = ∫ x, f x ∂ν := by
    intro s
    have hInt : Integrable f (((μ s) ∘ₖ Kernel.const Unit ν) ()) := by
      rw [← Measure.comp_eq_comp_const_apply (μ := ν) (κ := μ s)]
      rw [hinv s]
      exact hf_ν_int
    calc
      ∫ x, (∫ z, f z ∂μ s x) ∂ν
          = ∫ y, f y ∂(((μ s) ∘ₖ Kernel.const Unit ν) ()) := by
            rw [ProbabilityTheory.Kernel.integral_comp hInt]
            simp [Kernel.const_apply]
      _ = ∫ y, f y ∂(ν.bind (μ s)) := by
            rw [Measure.comp_eq_comp_const_apply (μ := ν) (κ := μ s)]
      _ = ∫ y, f y ∂ν := by rw [hinv s]
  have hquot_zero : ∀ n : ℕ,
      ∫ x, (((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) /
        invSuccReal n) ∂ν = 0 := by
    intro n
    have h1 : (fun x : S => ((∫ z, f z ∂μ (invSuccNNReal n) x) -
        (∫ z, f z ∂μ 0 x)) / invSuccReal n) =
        fun x : S => (invSuccReal n)⁻¹ *
          ((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) := by
      funext x
      rw [div_eq_mul_inv, mul_comm]
    have hT0_int : Integrable (fun x : S => ∫ z, f z ∂μ 0 x) ν := hT_int 0
    have hTs_int : Integrable (fun x : S => ∫ z, f z ∂μ (invSuccNNReal n) x) ν :=
      hT_int (invSuccNNReal n)
    rw [h1, integral_const_mul, integral_sub hTs_int hT0_int,
      hTs_eq_ν (invSuccNNReal n)]
    have h0_eq : ∫ x, (∫ z, f z ∂μ 0 x) ∂ν = ∫ x, f x ∂ν := by
      exact integral_congr_ae (Eventually.of_forall fun x => hT0_eq x)
    rw [h0_eq, sub_self, mul_zero]
  have hconst_lim : Tendsto (fun n : ℕ => ∫ x,
      (((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) /
        invSuccReal n) ∂ν) atTop (𝓝 0) := by
    have : (fun n : ℕ => ∫ x,
        (((∫ z, f z ∂μ (invSuccNNReal n) x) - (∫ z, f z ∂μ 0 x)) /
          invSuccReal n) ∂ν) = fun _ => 0 := by
      funext n
      exact hquot_zero n
    rw [this]
    exact tendsto_const_nhds
  have hgen_zero : ∫ x, (∫ y, ((∫ z, f z ∂μ 0 y) - ∫ z, f z ∂μ 0 x) ∂α x) ∂ν = 0 :=
    tendsto_nhds_unique hlim hconst_lim
  have hident := integral_generator_zero_indicator_backward hQ hαfin hαuniv ν hc hB
  have hreal_toReal : ((ν.bind α) B).toReal =
      ((ν.withDensity fun x => α x Set.univ) B).toReal := by
    have hdiff : ((ν.bind α) B).toReal -
        ((ν.withDensity fun x => α x Set.univ) B).toReal = 0 := by
      rw [← hident]
      exact hgen_zero
    exact sub_eq_zero.1 hdiff
  have hνα_fin : IsFiniteMeasure (ν.bind α) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ α.aemeasurable]
    simpa using hc⟩
  have hw_fin : IsFiniteMeasure (ν.withDensity fun x => α x Set.univ) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using hc⟩
  have hreal : (ν.bind α).real B = (ν.withDensity fun x => α x Set.univ).real B := by
    simpa [Measure.real] using hreal_toReal
  have h1 : ENNReal.ofReal ((ν.bind α).real B) = (ν.bind α) B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ν.bind α) B)]
  have h2 : ENNReal.ofReal ((ν.withDensity fun x => α x Set.univ).real B) =
      (ν.withDensity fun x => α x Set.univ) B := by
    rw [Measure.real, ENNReal.ofReal_toReal
      (measure_ne_top (ν.withDensity fun x => α x Set.univ) B)]
  rw [← h1, ← h2, hreal]

private theorem integral_G_alpha_indicator_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    (ν : Measure S) {B : Set S} (hB : MeasurableSet B) (u : ℝ≥0) :
    ∫ x, (∫ y, (∫ z, Set.indicator B (fun _ => (1 : ℝ)) z ∂μ u y) ∂α x) ∂ν =
      ∫ y, (∫ z, Set.indicator B (fun _ => (1 : ℝ)) z ∂μ u y) ∂(ν.bind α) := by
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hTval (y : S) : ∫ z, f z ∂μ u y = (μ u y B).toReal := by
    have : IsMarkovKernel (μ u) := hQ.isTransitionSemigroup.isMarkovKernel u
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have : IsMarkovKernel (μ u) := hQ.isTransitionSemigroup.isMarkovKernel u
  change ∫ x, (∫ y, (∫ z, f z ∂μ u y) ∂α x) ∂ν =
    ∫ y, (∫ z, f z ∂μ u y) ∂(ν.bind α)
  have hmeasB : Measurable fun y : S => μ u y B := (μ u).measurable_coe hB
  have hG_eq (x : S) : (∫ y, (μ u y B).toReal ∂α x) = ((μ u ∘ₖ α) x B).toReal := by
    rw [integral_toReal hmeasB.aemeasurable
      (Eventually.of_forall fun y => measure_lt_top (μ u y) B)]
    congr 1
    rw [← Kernel.comp_apply' (μ u) α x hB]
  have hcomp_fin (x : S) : (μ u ∘ₖ α) x B < ∞ := by
    rw [Kernel.comp_apply' (μ u) α x hB]
    calc
      ∫⁻ y, μ u y B ∂α x ≤ ∫⁻ _ : S, 1 ∂α x := by
        refine lintegral_mono fun y => ?_
        have : IsProbabilityMeasure (μ u y) := inferInstance
        simpa using measure_mono (Set.subset_univ B) (μ := μ u y)
      _ = α x Set.univ := by simp
      _ < ∞ := hαfin x
  simp_rw [hTval]
  simp_rw [hG_eq]
  have hL : ∫ x, ((μ u ∘ₖ α) x B).toReal ∂ν =
      ((ν.bind (μ u ∘ₖ α)) B).toReal := by
    rw [integral_toReal ((μ u ∘ₖ α).measurable_coe hB).aemeasurable
      (Eventually.of_forall fun x => hcomp_fin x),
      ← Measure.bind_apply hB (μ u ∘ₖ α).aemeasurable]
  have hR : ∫ y, (μ u y B).toReal ∂(ν.bind α) =
      (((ν.bind α).bind (μ u)) B).toReal := by
    rw [integral_toReal hmeasB.aemeasurable
      (Eventually.of_forall fun y => measure_lt_top (μ u y) B),
      ← Measure.bind_apply hB (μ u).aemeasurable]
  rw [hL, hR]
  congr 1
  rw [Measure.bind_bind α.aemeasurable (μ u).aemeasurable]
  rfl

private theorem integral_generator_alpha_indicator_zero_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hνα : ν.bind α = ν.withDensity fun x => α x Set.univ)
    {B : Set S} (hB : MeasurableSet B) (u : ℝ≥0) :
    ∫ x, (∫ y, ((∫ z, Set.indicator B (fun _ => (1 : ℝ)) z ∂μ u y) -
      (∫ z, Set.indicator B (fun _ => (1 : ℝ)) z ∂μ u x)) ∂α x) ∂ν = 0 := by
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hC : ∀ z, |f z| ≤ (1 : ℝ) := by
    intro z
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_real_int : Integrable (fun x : S => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  have hpt : ∀ x : S,
      (∫ y, ((∫ z, f z ∂μ u y) - (∫ z, f z ∂μ u x)) ∂α x) =
        (∫ y, (∫ z, f z ∂μ u y) ∂α x) -
          (α x Set.univ).toReal * (∫ z, f z ∂μ u x) := by
    intro x
    rw [← generator_eq_integral_backward hQ hαfin hαuniv hf ⟨1, hC⟩ x u]
    rw [hαuniv x]
  have hTmeas_x : Measurable fun x : S => ∫ z, f z ∂μ u x :=
    (measurable_T_backward hQ hf).comp (measurable_const.prodMk measurable_id)
  have hGmeas : Measurable fun x : S => ∫ y, (∫ z, f z ∂μ u y) ∂α x :=
    (StronglyMeasurable.integral_kernel (κ := α) hTmeas_x.stronglyMeasurable).measurable
  change ∫ x, (∫ y, ((∫ z, f z ∂μ u y) - (∫ z, f z ∂μ u x)) ∂α x) ∂ν = 0
  rw [integral_congr_ae (Eventually.of_forall fun x => hpt x)]
  have hG_int : Integrable (fun x : S => ∫ y, (∫ z, f z ∂μ u y) ∂α x) ν := by
    refine Integrable.mono' hc_real_int hGmeas.aestronglyMeasurable ?_
    filter_upwards with x
    have hfin : IsFiniteMeasure (α x) := ⟨by simpa using hαfin x⟩
    have hnorm : |∫ y, (∫ z, f z ∂μ u y) ∂α x| ≤ (α x Set.univ).toReal := by
      have h := norm_integral_le_of_norm_le_const (μ := α x)
        (f := fun y => ∫ z, f z ∂μ u y) (C := 1)
        (Eventually.of_forall fun y => by
          simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hC u y)
      simpa [Real.norm_eq_abs, Measure.real] using h
    simpa [Real.norm_eq_abs] using hnorm
  have hB_int : Integrable (fun x : S => (α x Set.univ).toReal * (∫ z, f z ∂μ u x)) ν := by
    refine Integrable.mono' hc_real_int
      (hcmeas.ennreal_toReal.mul hTmeas_x).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hTx : |∫ z, f z ∂μ u x| ≤ 1 := by
      simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hC u x
    calc
      (α x Set.univ).toReal * |∫ z, f z ∂μ u x|
          ≤ (α x Set.univ).toReal * 1 := mul_le_mul_of_nonneg_left hTx ENNReal.toReal_nonneg
      _ = (α x Set.univ).toReal := mul_one _
  rw [integral_sub hG_int hB_int, integral_G_alpha_indicator_backward hQ hαfin ν hB u]
  have hwith : ∫ x, (α x Set.univ).toReal * (∫ z, f z ∂μ u x) ∂ν =
      ∫ x, (∫ z, f z ∂μ u x) ∂(ν.withDensity fun x => α x Set.univ) := by
    let c : S → ℝ≥0∞ := fun x => α x Set.univ
    have hcmeas' : Measurable c := hcmeas
    have hae_top : ∀ᵐ x ∂ν, c x < ∞ := Eventually.of_forall fun x => hαfin x
    rw [integral_withDensity_eq_integral_toReal_smul hcmeas' hae_top]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [c, smul_eq_mul, mul_comm]
  rw [hwith, hνα, sub_self]

private theorem integral_T_eq_bind_backward
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {f : S → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (ν : Measure S) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    ∫ x, (∫ z, f z ∂μ t x) ∂ν = ∫ z, f z ∂(ν.bind (μ t)) := by
  have : IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel t
  have : IsProbabilityMeasure (ν.bind (μ t)) := inferInstance
  have hInt : Integrable f (((μ t) ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply (μ := ν) (κ := μ t)]
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  calc
    ∫ x, (∫ z, f z ∂μ t x) ∂ν
        = ∫ y, f y ∂(((μ t) ∘ₖ Kernel.const Unit ν) ()) := by
          rw [ProbabilityTheory.Kernel.integral_comp hInt]
          simp [Kernel.const_apply]
    _ = ∫ y, f y ∂(ν.bind (μ t)) := by
          rw [Measure.comp_eq_comp_const_apply (μ := ν) (κ := μ t)]

private theorem bind_alpha_imp_invariant_all_backward
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hαeq : ∀ x B, MeasurableSet B → α x B = holdingRate (Q x) *
      Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B})
    (hαfin : α.IsPointwiseFinite)
    (hαuniv : ∀ x, α x Set.univ = holdingRate (Q x))
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞)
    (hνα : ν.bind α = ν.withDensity fun x => α x Set.univ) :
    ∀ t, (μ t).Invariant ν := by
  intro t
  have : IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel t
  have : IsProbabilityMeasure (ν.bind (μ t)) := inferInstance
  refine Measure.ext fun B hB => ?_
  let f : S → ℝ := Set.indicator B (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hC : ∀ z, |f z| ≤ (1 : ℝ) := by
    intro z
    by_cases hz : z ∈ B <;> simp [f, hz]
  have hbdd : ∃ C, ∀ z, |f z| ≤ C := ⟨1, hC⟩
  have hcmeas : Measurable fun x : S => α x Set.univ := α.measurable_coe MeasurableSet.univ
  have hc_real_int : Integrable (fun x : S => (α x Set.univ).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hcmeas.aemeasurable (ne_of_lt hc)
  let g : ℝ → ℝ := fun s => ∫ x, (∫ z, f z ∂μ s.toNNReal x) ∂ν
  have hT_meas (s : ℝ) : Measurable fun x : S => ∫ z, f z ∂μ s.toNNReal x :=
    (measurable_T_backward hQ hf).comp
      ((measurable_const (a := s.toNNReal) : Measurable fun _ : S => s.toNNReal).prodMk measurable_id)
  have hTx_cont (x : S) : Continuous fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x :=
    (continuous_integral_mu_backward hQ hαeq hαfin hf hbdd x).comp
      (continuous_real_toNNReal.comp continuous_id)
  have hg_cont : Continuous g := by
    refine continuous_of_dominated (μ := ν)
      (F := fun (s : ℝ) (x : S) => ∫ z, f z ∂μ s.toNNReal x)
      (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro s
      exact (hT_meas s).aestronglyMeasurable
    · intro s
      filter_upwards with x
      simpa [Real.norm_eq_abs] using abs_T_le_backward hQ hC s.toNNReal x
    · exact integrable_const 1
    · exact Eventually.of_forall fun x => hTx_cont x
  have hg_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g 0 s := by
    intro s0 hs0
    let F : ℝ → S → ℝ := fun s x => ∫ z, f z ∂μ s.toNNReal x
    let F' : ℝ → S → ℝ := fun s x =>
      ∫ y, ((∫ z, f z ∂μ s.toNNReal y) - (∫ z, f z ∂μ s.toNNReal x)) ∂α x
    let bound : S → ℝ := fun x => 2 * (α x Set.univ).toReal
    have hF'_meas : AEStronglyMeasurable (F' s0) ν := by
      have hTxmeas : Measurable fun x : S => ∫ z, f z ∂μ s0.toNNReal x := hT_meas s0
      have hGmeas : Measurable fun x : S =>
          ∫ y, (∫ z, f z ∂μ s0.toNNReal y) ∂α x :=
        (StronglyMeasurable.integral_kernel (κ := α) hTxmeas.stronglyMeasurable).measurable
      have hpt : ∀ x : S, F' s0 x = (∫ y, (∫ z, f z ∂μ s0.toNNReal y) ∂α x) -
          (α x Set.univ).toReal * (∫ z, f z ∂μ s0.toNNReal x) := by
        intro x
        dsimp [F']
        rw [← generator_eq_integral_backward hQ hαfin hαuniv hf ⟨1, hC⟩ x s0.toNNReal]
        rw [hαuniv x]
      rw [show F' s0 = fun x : S => (∫ y, (∫ z, f z ∂μ s0.toNNReal y) ∂α x) -
          (α x Set.univ).toReal * (∫ z, f z ∂μ s0.toNNReal x) from funext hpt]
      exact (hGmeas.sub (hcmeas.ennreal_toReal.mul hTxmeas)).aestronglyMeasurable
    have hInt_s0 : Integrable (F s0) ν := by
      refine Integrable.of_bound (hT_meas s0).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      simpa [F, Real.norm_eq_abs] using abs_T_le_backward hQ hC s0.toNNReal x
    have hF_meas : ∀ᶠ s in 𝓝 s0, AEStronglyMeasurable (F s) ν :=
      Eventually.of_forall fun s => (hT_meas s).aestronglyMeasurable
    have hbound_int : Integrable bound ν := by
      dsimp [bound]
      simpa [mul_assoc] using hc_real_int.const_mul 2
    have hbound : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioi (0 : ℝ), ‖F' s x‖ ≤ bound x := by
      filter_upwards with x
      intro s _
      rw [Real.norm_eq_abs]
      simpa [F', bound] using abs_generator_le_backward hQ hαfin hC s.toNNReal x
    have hdiff : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun r : ℝ => F r x) (F' s x) s := by
      filter_upwards with x
      intro s hs
      have hsco : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s (le_of_lt hs)
      have hder := hasDerivWithinAt_integral_mu_backward hQ hαeq hαfin hαuniv hf hbdd
        x s.toNNReal
      have hder' : HasDerivWithinAt (fun r : ℝ => F r x) (F' s x) (Set.Ici 0) s := by
        simpa [F, F', hsco] using hder
      have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioi_mem_nhds hs) fun z hz => le_of_lt hz
      exact hder'.hasDerivAt hmem
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := ν) (x₀ := s0) (s := Set.Ioi (0 : ℝ)) (F := F) (bound := bound)
      (Ioi_mem_nhds hs0) hF_meas hInt_s0 hF'_meas hbound hbound_int hdiff
    have hzero_der : ∫ x, F' s0 x ∂ν = 0 := by
      have hz := integral_generator_alpha_indicator_zero_backward hQ hαfin hαuniv ν hc hνα hB
        s0.toNNReal
      simpa [F', f] using hz
    have hderiv0 : HasDerivAt (fun s : ℝ => ∫ x, F s x ∂ν) 0 s0 :=
      hres.2.congr_deriv hzero_der
    simpa [F, g] using hderiv0
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hg_deriv s hs).deriv)
  have hseq : Tendsto invSuccReal atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_invSuccReal,
      Eventually.of_forall fun n => invSuccReal_pos n⟩
  have h0lim : Tendsto (fun n => g (invSuccReal n)) atTop (𝓝 (g 0)) :=
    (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hseq
  have haclim : Tendsto (fun n => g (invSuccReal n)) atTop (𝓝 a) := by
    have : (fun n => g (invSuccReal n)) = fun _ => a := by
      funext n
      exact ha _ (invSuccReal_pos n)
    rw [this]
    exact tendsto_const_nhds
  have ha0 : a = g 0 := tendsto_nhds_unique haclim h0lim
  have hg_const (s : ℝ) (hs : 0 ≤ s) : g s = g 0 := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · rw [ha s hlt, ha0]
  have hT_eq : ∫ x, (∫ z, f z ∂μ t x) ∂ν = ∫ x, f x ∂ν := by
    have h1 : ∫ x, (∫ z, f z ∂μ t x) ∂ν = g (t : ℝ) := by
      dsimp [g]
      rw [Real.toNNReal_coe]
    rw [h1, hg_const (t : ℝ) (by positivity)]
    dsimp [g]
    rw [Real.toNNReal_zero]
    exact integral_congr_ae (Eventually.of_forall fun x => integral_mu_zero_backward hQ hf x)
  have hbind : ∫ x, (∫ z, f z ∂μ t x) ∂ν = ∫ z, f z ∂(ν.bind (μ t)) :=
    integral_T_eq_bind_backward hQ hf hC ν t
  have hL : ∫ z, f z ∂(ν.bind (μ t)) = (ν.bind (μ t)).real B := by
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have hR : ∫ z, f z ∂ν = ν.real B := by
    dsimp [f]
    rw [integral_indicator hB]
    simp [Measure.real]
  have hreal : (ν.bind (μ t)).real B = ν.real B := by
    rw [← hL, ← hbind, hT_eq, hR]
  have h1 : ENNReal.ofReal ((ν.bind (μ t)).real B) = (ν.bind (μ t)) B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ν.bind (μ t)) B)]
  have h2 : ENNReal.ofReal (ν.real B) = ν B := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν B)]
  rw [← h1, ← h2, hreal]

/-- [kallenberg2021], Proposition 13.10: let `X` be a pure jump-type Markov process with rate kernel
`α = c μ`, and `Y` its embedded chain, with transition kernel `μ`. A probability measure `ν` with
`∫ c dν < ∞` is invariant for `X` iff the measure `c · ν`, with density `c` with respect to `ν`, is
invariant for `Y`. The measure `c · ν` is finite; its total mass need not be `1`, and it may be `0`.
-/
theorem invariant_iff_invariant_jumpKernel
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) (ν : Measure S)
    [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    (∀ t, (μ t).Invariant ν) ↔ α.jumpKernel.Invariant (ν.withDensity fun x ↦ α x Set.univ) := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hα' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hαfin : α.IsPointwiseFinite := (HasRateKernel_properties hα').1
  have hαuniv : ∀ x, α x Set.univ = holdingRate (Q x) :=
    fun x => (HasRateKernel_jumpKernel_spec hα' hQ x).1
  have hαsmul : ∀ x, α x = α x Set.univ • α.jumpKernel x :=
    fun x => (HasRateKernel_jumpKernel_spec hα' hQ x).2.1
  have hiff := bind_alpha_eq_withDensity_iff_backward hαsmul ν
  constructor
  · intro hinv
    rw [← hiff]
    exact invariant_all_imp_bind_alpha_backward hQ hαeq hαfin hαuniv ν hc hinv
  · intro hjump
    have hνα : ν.bind α = ν.withDensity (fun x => α x Set.univ) := hiff.2 hjump
    exact bind_alpha_imp_invariant_all_backward hQ hαeq hαfin hαuniv ν hc hνα

end Kallenberg.Internal.JumpProcess
