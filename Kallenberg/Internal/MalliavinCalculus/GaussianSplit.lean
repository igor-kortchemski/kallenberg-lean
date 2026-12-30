/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Auxiliary results: Conditioning a cylinder on a support

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ}

/-- Supported coordinates are coordinates of the full process. -/
theorem supportedGaussianMeasurableSpace_le {A : Set T} :
    supportedGaussianMeasurableSpace μ ζ A ≤ processMeasurableSpace ζ := by
  refine iSup_le fun h ↦ iSup_le fun _ ↦ ?_
  exact le_iSup (fun k : Lp ℝ 2 μ ↦ MeasurableSpace.comap (ζ k) inferInstance) h

namespace GaussianSplit

private lemma inner_eq_zero_of_ae_restrict_eq_zero {A : Set T} (h k : Lp ℝ 2 μ)
    (hh : h =ᵐ[μ.restrict Aᶜ] 0) (hk : k =ᵐ[μ.restrict A] 0) :
    inner ℝ h k = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  apply ae_of_ae_restrict_of_ae_restrict_compl A
  · filter_upwards [hk] with x hx
    simp [hx]
  · filter_upwards [hh] with x hx
    simp [hx]

private lemma smooth_integral_add {n : ℕ} {ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ν] (hν : Integrable (fun y ↦ ‖y‖) ν)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) :
    ContDiff ℝ 1 (fun x ↦ ∫ y, f (x + y) ∂ν) ∧
      (∀ i x, partialDeriv i (fun x ↦ ∫ y, f (x + y) ∂ν) x =
        ∫ y, partialDeriv i f (x + y) ∂ν) ∧
      ∃ C : ℝ, ∀ i x, ‖partialDeriv i (fun x ↦ ∫ y, f (x + y) ∂ν) x‖ ≤ C := by
  obtain ⟨L, hLip, hderivBound⟩ := CylinderComposition.bound hf.differentiable_one hb
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ∫ y, f (x + y) ∂ν
  have hInt (x : Fin n → ℝ) : Integrable (fun y ↦ f (x + y)) ν := by
    have hmajor : Integrable (fun y ↦ |f 0| + (L : ℝ) * (‖x‖ + ‖y‖)) ν :=
      (integrable_const _).add (((integrable_const _).add hν).const_mul _)
    apply hmajor.mono' (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    filter_upwards with y
    calc
      ‖f (x + y)‖ = |f (x + y) - f 0 + f 0| := by congr 1; ring
      _ ≤ |f (x + y) - f 0| + |f 0| := abs_add_le _ _
      _ = dist (f (x + y)) (f 0) + |f 0| := by rw [Real.dist_eq]
      _ ≤ (L : ℝ) * dist (x + y) 0 + |f 0| := add_le_add_left (hLip.dist_le_mul _ _) _
      _ = |f 0| + (L : ℝ) * ‖x + y‖ := by rw [dist_zero_right]; ring
      _ ≤ |f 0| + (L : ℝ) * (‖x‖ + ‖y‖) := by gcongr; exact norm_add_le _ _
  have hderivInt (x : Fin n → ℝ) : Integrable (fun y ↦ fderiv ℝ f (x + y)) ν :=
    Integrable.of_bound
      ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id)).aestronglyMeasurable L
      (.of_forall fun y ↦ hderivBound (x + y))
  have hGderiv (x : Fin n → ℝ) :
      HasFDerivAt g (∫ y, fderiv ℝ f (x + y) ∂ν) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y ↦ f (x + y)) (F' := fun x y ↦ fderiv ℝ f (x + y))
      (bound := fun _ ↦ (L : ℝ)) Filter.univ_mem
    · exact .of_forall fun z ↦
        (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact hInt x
    · exact (hderivInt x).aestronglyMeasurable
    · exact .of_forall fun y z _ ↦ hderivBound (z + y)
    · exact integrable_const _
    · refine .of_forall fun y z _ ↦ ?_
      have h1 : HasFDerivAt (fun w : Fin n → ℝ ↦ w + y) (ContinuousLinearMap.id ℝ _) z :=
        (hasFDerivAt_id z).add_const y
      have h2 : HasFDerivAt f (fderiv ℝ f (z + y)) (z + y) :=
        (hf.differentiable_one (z + y)).hasFDerivAt
      simpa [Function.comp_def] using h2.comp z h1
  have hGcont : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hGderiv x).differentiableAt, ?_⟩
    have heq (z : Fin n → ℝ) : fderiv ℝ g z = ∫ y, fderiv ℝ f (z + y) ∂ν :=
      (hGderiv z).fderiv
    change Continuous (fderiv ℝ g)
    rw [show fderiv ℝ g = (fun z ↦ ∫ y, fderiv ℝ f (z + y) ∂ν) from funext heq]
    rw [continuous_iff_seqContinuous]
    intro xs x hx
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (L : ℝ))
    · intro k
      exact ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact .of_forall fun y ↦ hderivBound (xs k + y)
    · filter_upwards with y
      exact (hf.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp (hx.add_const y)
  have hpartial (i : Fin n) (x : Fin n → ℝ) :
      partialDeriv i g x = ∫ y, partialDeriv i f (x + y) ∂ν := by
    change fderiv ℝ g x (Pi.single i 1) = _
    rw [(hGderiv x).fderiv, ContinuousLinearMap.integral_apply (hderivInt x)]
    rfl
  refine ⟨hGcont, hpartial, ?_⟩
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun i x ↦ ?_⟩
  rw [hpartial]
  calc
    ‖∫ y, partialDeriv i f (x + y) ∂ν‖ ≤ ∫ _y : Fin n → ℝ, C ∂ν :=
      norm_integral_le_of_norm_le (integrable_const C)
        (.of_forall fun y ↦ hC i (x + y))
    _ = C := by simp

variable {P : Measure Ω}

private lemma condExp_add_ae_eq_integral_map {S : Type*} [MeasurableSpace S]
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → S} {Y : Ω → (Fin n → ℝ)}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (e : S → (Fin n → ℝ)) (he : Measurable e)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (hint : Integrable (fun w ↦ f (e (X w) + Y w)) P) :
    P[fun w ↦ f (e (X w) + Y w) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun w ↦ ∫ y, f (e (X w) + y) ∂P.map Y := by
  let F : S × (Fin n → ℝ) → ℝ := fun p ↦ f (e p.1 + p.2)
  have hF : Measurable F := hf.measurable.comp ((he.comp measurable_fst).add measurable_snd)
  have hintMap : Integrable F (P.map fun w ↦ (X w, Y w)) := by
    apply (integrable_map_measure hF.aestronglyMeasurable (hX.prodMk hY).aemeasurable).2
    simpa only [F, Function.comp_def] using hint
  refine (condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hintMap).trans ?_
  filter_upwards [(Kallenberg.indepFun_iff_condDistrib_ae_eq_const hY hX).1 hind.symm] with w hw
  rw [hw]

/-- Coordinates supported in `A` are independent of finitely many coordinates vanishing on `A`. -/
theorem independent
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {A : Set T}
    (_hA : MeasurableSet A) {n : ℕ} (b : Fin n → Lp ℝ 2 μ)
    (hb : ∀ i, b i =ᵐ[μ.restrict A] 0) :
    Indep (supportedGaussianMeasurableSpace μ ζ A)
      (MeasurableSpace.comap (fun w i ↦ ζ (b i) w) inferInstance) P := by
  let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict Aᶜ] 0}
  let X : I → Ω → ℝ := fun h ↦ ζ h.1
  let Y : Fin n → Ω → ℝ := fun i ↦ ζ (b i)
  have hGauss : IsGaussianProcess (Sum.elim X Y) P := by
    have heq : Sum.elim X Y = ζ ∘ Sum.elim (fun h : I ↦ h.1) b := by
      funext q
      cases q <;> rfl
    rw [heq]
    exact hζ.isGaussianProcess.comp_right (Sum.elim (fun h : I ↦ h.1) b)
  have hcov (h : I) (i : Fin n) : cov[X h, Y i; P] = 0 := by
    change cov[ζ h.1, ζ (b i); P] = 0
    rw [hζ.covariance_eval]
    exact inner_eq_zero_of_ae_restrict_eq_zero h.1 (b i) h.2 (hb i)
  have hind : IndepFun (fun w h ↦ X h w) (fun w i ↦ Y i w) P :=
    hGauss.indepFun_of_covariance_eq_zero
      (fun h ↦ (hζm h.1).aemeasurable) (fun i ↦ (hζm (b i)).aemeasurable) hcov
  have hG : MeasurableSpace.comap (fun w h ↦ X h w) inferInstance =
      supportedGaussianMeasurableSpace μ ζ A := by
    rw [MeasurableSpace.comap_process_pi]
    apply le_antisymm
    · exact iSup_le fun h ↦ le_iSup₂_of_le h.1 h.2 le_rfl
    · exact iSup_le fun h ↦ iSup_le fun hh ↦
        le_iSup (fun k : I ↦ MeasurableSpace.comap (X k) inferInstance) ⟨h, hh⟩
  rw [← hG]
  exact (IndepFun_iff_Indep _ _ _).1 hind

/-- Conditioning a smooth cylinder on the supported coordinates integrates out its complementary
coordinates and yields another smooth cylinder derivative. -/
theorem split [SigmaFinite μ] [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {A : Set T}
    (hA : MeasurableSet A) {n : ℕ} (v : Fin n → Lp ℝ 2 μ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) :
    ∃ x D, IsSmoothCylinderDerivative ζ x D ∧
      x =ᵐ[P] P[fun w ↦ f (fun i ↦ ζ (v i) w) |
        supportedGaussianMeasurableSpace μ ζ A] ∧
      D =ᵐ[P] fun w ↦ ∑ i, P[fun z ↦ partialDeriv i f (fun j ↦ ζ (v j) z) |
        supportedGaussianMeasurableSpace μ ζ A] w •
        ((Lp.memLp (v i)).indicator hA.nullMeasurableSet).toLp _ := by
  classical
  let a : Fin n → Lp ℝ 2 μ := fun i ↦
    ((Lp.memLp (v i)).indicator hA.nullMeasurableSet).toLp _
  let b : Fin n → Lp ℝ 2 μ := fun i ↦ v i - a i
  let Z : Ω → (Fin n → ℝ) := fun w i ↦ ζ (v i) w
  let Za : Ω → (Fin n → ℝ) := fun w i ↦ ζ (a i) w
  let Zb : Ω → (Fin n → ℝ) := fun w i ↦ ζ (b i) w
  have ha_repr (i : Fin n) : a i =ᵐ[μ] A.indicator (v i) := by
    exact ((Lp.memLp (v i)).indicator hA.nullMeasurableSet).coeFn_toLp
  have ha (i : Fin n) : a i =ᵐ[μ.restrict Aᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (ha_repr i), ae_restrict_mem hA.compl] with t ht htc
    have htA : t ∉ A := htc
    rw [ht]
    simp [Set.indicator_of_notMem htA]
  have hbA (i : Fin n) : b i =ᵐ[μ.restrict A] 0 := by
    filter_upwards [ae_restrict_of_ae (ha_repr i), ae_restrict_of_ae (Lp.coeFn_sub (v i) (a i)),
      ae_restrict_mem hA] with t ht hsub htA
    simp only [Pi.sub_apply] at hsub
    change (v i - a i : Lp ℝ 2 μ) t = 0
    rw [hsub, ht]
    simp [htA]
  let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict Aᶜ] 0}
  let X : Ω → (I → ℝ) := fun w h ↦ ζ h.1 w
  let Y : Ω → (Fin n → ℝ) := Zb
  let e : (I → ℝ) → (Fin n → ℝ) := fun x i ↦ x ⟨a i, ha i⟩
  have hXm : Measurable X := @Measurable.of_eval Ω I (fun _ ↦ ℝ) m
    (fun _ ↦ inferInstance) X (fun h ↦ hζm h.1)
  have hYm : Measurable Y := @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) m
    (fun _ ↦ inferInstance) Y (fun i ↦ hζm (b i))
  have he : Measurable e := @Measurable.of_eval (I → ℝ) (Fin n) (fun _ ↦ ℝ) inferInstance
    (fun _ ↦ inferInstance) e (fun i ↦ measurable_pi_apply (⟨a i, ha i⟩ : I))
  have hG : MeasurableSpace.comap X inferInstance = supportedGaussianMeasurableSpace μ ζ A := by
    rw [MeasurableSpace.comap_process_pi]
    apply le_antisymm
    · exact iSup_le fun h ↦ le_iSup₂_of_le h.1 h.2 le_rfl
    · exact iSup_le fun h ↦ iSup_le fun hh ↦
        le_iSup (fun k : I ↦ MeasurableSpace.comap (fun w ↦ ζ k.1 w) inferInstance) ⟨h, hh⟩
  have hindXY : IndepFun X Y P := by
    apply (IndepFun_iff_Indep _ _ _).2
    rw [hG]
    exact independent hζ hζm hA b hbA
  have hZtuple : ∀ᵐ w ∂P, ∀ i, Z w i = Za w i + Zb w i := by
    apply ae_all_iff.2
    intro i
    have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal
      hζ 1 1 (a i) (b i)).1
    have hab : a i + b i = v i := by
      dsimp only [b]
      abel
    simp only [one_smul, one_mul] at hlin
    rw [hab] at hlin
    filter_upwards [hlin] with w hw
    simpa only [Z, Za, Zb, one_smul, one_mul] using hw
  have hZpair {q : (Fin n → ℝ) → ℝ} :
      (fun w ↦ q (Z w)) =ᵐ[P] (fun w ↦ q (e (X w) + Y w)) := by
    filter_upwards [hZtuple] with w hw
    congr 1
    funext i
    exact hw i
  have hYint : Integrable Y P := by
    apply Integrable.of_eval
    intro i
    exact hζ.isGaussianProcess.hasGaussianLaw_eval (b i) |>.integrable
  have hYprob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : Integrable (fun y : Fin n → ℝ ↦ ‖y‖) (P.map Y) := by
    apply (integrable_map_measure continuous_norm.aestronglyMeasurable hYm.aemeasurable).2
    exact hYint.norm
  obtain ⟨hg, hgpartial, hgbound⟩ := @smooth_integral_add n (P.map Y) hYprob hν f hf hb
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ∫ y, f (x + y) ∂P.map Y
  have hsmooth : IsSmoothCylinderDerivative ζ (fun w ↦ f (Z w))
      (fun w ↦ ∑ i, partialDeriv i f (Z w) • v i) := ⟨n, v, f, hf, hb, rfl, rfl⟩
  have hfInt : Integrable (fun w ↦ f (e (X w) + Y w)) P := by
    have hmem := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 1) (by simp) hsmooth
    exact (memLp_one_iff_integrable.1 hmem.1.1).congr hZpair
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hpInt (i : Fin n) : Integrable (fun w ↦ partialDeriv i f (e (X w) + Y w)) P := by
    obtain ⟨C, hC⟩ := hb
    exact Integrable.of_bound
      ((hpartial_cont i).measurable.comp ((he.comp hXm).add hYm)).aestronglyMeasurable C
      (.of_forall fun w ↦ hC i _)
  have hcondf : (fun w ↦ g (Za w)) =ᵐ[P] P[fun w ↦ f (Z w) | supportedGaussianMeasurableSpace μ ζ A] := by
    have hc := condExp_add_ae_eq_integral_map hXm hYm hindXY e he hf.continuous hfInt
    rw [hG] at hc
    have hc' : P[fun w ↦ f (Z w) | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P] fun w ↦ g (Za w) := by
      refine (condExp_congr_ae hZpair).trans ?_
      simpa only [g, Za, e, X] using hc
    exact hc'.symm
  have hcondp (i : Fin n) : P[fun w ↦ partialDeriv i f (Z w) | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
      fun w ↦ partialDeriv i g (Za w) := by
    have hc := condExp_add_ae_eq_integral_map hXm hYm hindXY e he (hpartial_cont i) (hpInt i)
    rw [hG] at hc
    refine (condExp_congr_ae hZpair).trans ?_
    filter_upwards [hc] with w hw
    rw [hgpartial]
    simpa only [g, Za, e, X] using hw
  refine ⟨fun w ↦ g (Za w), fun w ↦ ∑ i, partialDeriv i g (Za w) • a i,
    ⟨n, a, g, hg, hgbound, rfl, rfl⟩, hcondf, ?_⟩
  have hall : ∀ᵐ w ∂P, ∀ i, P[fun z ↦ partialDeriv i f (Z z) | supportedGaussianMeasurableSpace μ ζ A] w =
      partialDeriv i g (Za w) := ae_all_iff.2 hcondp
  filter_upwards [hall] with w hw
  apply Finset.sum_congr rfl
  intro i _hi
  rw [hw i]

end GaussianSplit
end
end Kallenberg.Internal.MalliavinCalculus
