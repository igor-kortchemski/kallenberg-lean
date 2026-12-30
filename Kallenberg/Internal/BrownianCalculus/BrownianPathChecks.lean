/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results

Checks of the exponential function, of the path filtration, of translations, and of the densities of
Cameron and Martin.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DensityChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Checks of `halfExp` -/

private lemma halfExp_top_aux : halfExp ∞ = ∞ := by
  unfold halfExp
  rw [ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  rw [EReal.coe_ennreal_top]
  exact EReal.exp_top

private lemma halfExp_coe_aux (x : ℝ≥0) : halfExp x = ENNReal.ofReal (Real.exp (x / 2)) := by
  unfold halfExp
  have hdiv : ((x : ℝ≥0∞) / 2) = ((x / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_ofNat (n := 2), ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
  rw [hdiv]
  have hcoe : (((x / 2 : ℝ≥0) : ℝ≥0∞) : EReal) = (((x / 2 : ℝ≥0) : ℝ) : EReal) := by
    norm_cast
  rw [hcoe, EReal.exp_coe]
  norm_cast

/-- The function `halfExp` is monotone on `[0, ∞]`. -/
theorem monotone_halfExp : Monotone halfExp := by
  intro x y hxy
  unfold halfExp
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  have h1 : 2⁻¹ * x ≤ 2⁻¹ * y := mul_le_mul_right hxy (2 : ℝ≥0∞)⁻¹
  exact EReal.exp_monotone (by exact_mod_cast h1)

/-- The function `halfExp` is measurable. -/
theorem measurable_halfExp : Measurable halfExp := monotone_halfExp.measurable

/-- `halfExp x ≥ 1` for every `x : ℝ≥0∞`. -/
theorem one_le_halfExp (x : ℝ≥0∞) : 1 ≤ halfExp x := by
  have h := monotone_halfExp (show (0 : ℝ≥0∞) ≤ x from bot_le)
  have h0 : halfExp 0 = 1 := by
    simpa using halfExp_coe_aux 0
  simpa [h0] using h

/-- For any real `r` with `ofReal r ≤ x`, `halfExp x` dominates
`ofReal (exp (r / 2))`. -/
theorem ofReal_exp_le_halfExp {r : ℝ} {x : ℝ≥0∞} (hx : ENNReal.ofReal r ≤ x) :
    ENNReal.ofReal (Real.exp (r / 2)) ≤ halfExp x := by
  by_cases hr : 0 ≤ r
  · cases x with
    | top =>
      rw [halfExp_top_aux]
      exact le_top
    | coe s =>
      rw [halfExp_coe_aux s]
      have hrs : r ≤ (s : ℝ) := (ENNReal.ofReal_le_coe).1 hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · have hr0 : r ≤ 0 := le_of_not_ge hr
    have hexp : Real.exp (r / 2) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show r / 2 ≤ 0 by linarith)
    have hof : ENNReal.ofReal (Real.exp (r / 2)) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hexp
    exact hof.trans (one_le_halfExp x)

/-- Nonnegative version of `ofReal_exp_le_halfExp`: for `r : ℝ≥0` and `r ≤ x`, `halfExp x` dominates
`ofReal (exp (r / 2))`. -/
theorem ofNNReal_exp_le_halfExp {r : ℝ≥0} {x : ℝ≥0∞} (hx : (r : ℝ≥0∞) ≤ x) :
    ENNReal.ofReal (Real.exp ((r : ℝ) / 2)) ≤ halfExp x := by
  have hx' : ENNReal.ofReal (r : ℝ) ≤ x := by simpa using hx
  have h := ofReal_exp_le_halfExp (r := (r : ℝ)) hx'
  simpa using h

/-- Check of `halfExp`: it is `exp (x / 2)` for `x < ∞`, and `∞` for `x = ∞`. -/
theorem halfExp_top_and_halfExp_coe :
    halfExp ∞ = ∞ ∧ ∀ x : ℝ≥0, halfExp x = ENNReal.ofReal (Real.exp (x / 2)) :=
  ⟨halfExp_top_aux, halfExp_coe_aux⟩

/-! ### Checks of `Filtration.pathInduced` -/

/-- Check of `Filtration.pathInduced`: its right-continuous version is the filtration of Chapter 11.
-/
theorem rightCont_pathInduced {S : Type*} [MeasurableSpace S] (C : (ℝ≥0 → S) → Prop) :
    (Filtration.pathInduced C).rightCont = Filtration.pathRightCont C := rfl

/-! ### Checks of `ContinuousPath.translate` -/

private lemma iIndepFun_map_of_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {T : Ω → Ω'} (hT : Measurable T) {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    {μ : Measure Ω} (h : iIndepFun (fun i => f i ∘ T) μ) :
    iIndepFun f (μ.map T) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmeas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi => hf i (hsets i hi)
  rw [Measure.map_apply hT hmeas]
  have hpre : T ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ S, (f i ∘ T) ⁻¹' sets i := by
    ext x
    simp [Function.comp_def]
  rw [hpre, h S (sets := sets) hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply hT (hf i (hsets i hi))]
  rfl

private lemma hasLaw_map_of_comp {Ω Ω' 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓧]
    {T : Ω → Ω'} (hT : Measurable T) {F : Ω' → 𝓧} (hF : Measurable F) {μ : Measure 𝓧} {P : Measure Ω}
    (h : HasLaw (F ∘ T) μ P) : HasLaw F μ (P.map T) := by
  refine ⟨hF.aemeasurable, ?_⟩
  rw [Measure.map_map hF hT, h.map_eq]

/-- Check of `ContinuousPath.translate`: the translation is measurable; and if the canonical process
`B` is a Brownian motion for `P₀`, then `B - h` is a Brownian motion for the measure `P_h`. -/
theorem measurable_translate_and_isBrownianVec {d : ℕ} (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    Measurable (ContinuousPath.translate h) ∧ ∀ P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))),
      IsBrownianVec ContinuousPath.eval P₀ →
        IsBrownianVec (fun t x ↦ ContinuousPath.eval t x - h.1 t) (P₀.map (ContinuousPath.translate h)) := by
  have hT : Measurable (ContinuousPath.translate h) := by
    unfold ContinuousPath.translate
    apply Measurable.subtype_mk
    rw [measurable_pi_iff]
    intro t
    have hx : Measurable (fun x : ContinuousPath (EuclideanSpace ℝ (Fin d)) => x.1 t) :=
      (measurable_pi_apply t).comp measurable_subtype_coe
    exact hx.add measurable_const
  refine ⟨hT, fun P₀ hP₀ => ?_⟩
  set T : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    ContinuousPath.translate h with hTdef
  have hTm : Measurable T := hT
  set Y : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t x => ContinuousPath.eval t x - h.1 t with hYdef
  have hYm : ∀ t, Measurable (Y t) := by
    intro t
    have hx : Measurable (fun x : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ContinuousPath.eval t x) := by
      unfold ContinuousPath.eval
      exact (measurable_pi_apply t).comp measurable_subtype_coe
    exact hx.sub measurable_const
  have hYcoeff : ∀ (i : Fin d) (x : ContinuousPath (EuclideanSpace ℝ (Fin d))),
      Continuous fun t : ℝ≥0 => (Y t x) i := by
    intro i x
    have hx : Continuous fun t : ℝ≥0 => ContinuousPath.eval t x := by
      unfold ContinuousPath.eval
      exact x.2
    have hh : Continuous fun t : ℝ≥0 => h.1 t := h.2
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (hx.sub hh)
  have hcompval : ∀ (t : ℝ≥0) (x : ContinuousPath (EuclideanSpace ℝ (Fin d))),
      Y t (T x) = ContinuousPath.eval t x := by
    intro t x
    simp only [hYdef, hTdef]
    unfold ContinuousPath.translate ContinuousPath.eval
    simp
  have hcomp : IsBrownianVec (fun t ω => Y t (T ω)) P₀ := by
    have hfun : (fun t ω => Y t (T ω)) = ContinuousPath.eval := by
      funext t x
      exact hcompval t x
    rw [hfun]
    exact hP₀
  have hYproj : ∀ (i : Fin d) (t : ℝ≥0),
      Measurable (fun x : ContinuousPath (EuclideanSpace ℝ (Fin d)) => (Y t x) i) := by
    intro i t
    exact (ContinuousLinearMap.measurable (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)).comp (hYm t)
  refine ⟨?_, ?_⟩
  · intro i
    refine IsBrownianReal.mk ?_ ?_
    · refine ⟨fun I => ?_⟩
      let F : ContinuousPath (EuclideanSpace ℝ (Fin d)) → (I → ℝ) :=
        fun x => I.restrict (fun t => (Y t x) i)
      have hF : Measurable F := by
        rw [measurable_pi_iff]
        intro t
        exact hYproj i t
      have hLawP : HasLaw (F ∘ T) (BrownianReal.projectiveFamily I) P₀ := by
        have h1 := (hcomp.isBrownianReal i).hasLaw I
        convert h1 using 1
        ext ω t
        rfl
      exact hasLaw_map_of_comp hTm hF hLawP
    · exact Filter.Eventually.of_forall fun x => hYcoeff i x
  · have hmeasF : ∀ i : Fin d, Measurable (fun x : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        fun t : ℝ≥0 => (Y t x) i) := by
      intro i
      rw [measurable_pi_iff]
      intro t
      exact hYproj i t
    have hsource : iIndepFun (fun i (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) =>
        fun t : ℝ≥0 => (Y t (T ω)) i) P₀ := hcomp.iIndepFun
    exact iIndepFun_map_of_comp (T := T) hTm (f := fun i x (t : ℝ≥0) => (Y t x) i) hmeasF hsource

/-! ### Checks of `IsCameronMartinDensity` -/

private lemma enorm_le_one_add_enorm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sq_nonneg ‖x‖)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1 / 2)]

private lemma integrableOn_Ioc_of_lintegral_sq_lt_top {d : ℕ} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f)
    (hfin : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (t : ℝ≥0) : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal := by
  refine ⟨hf.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hmono : ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ∂lebesgueNNReal ≤
      ∫⁻ s in Set.Ioc 0 t, (1 + ‖f s‖ₑ ^ 2) ∂lebesgueNNReal :=
    lintegral_mono fun s => enorm_le_one_add_enorm_sq (f s)
  refine lt_of_le_of_lt hmono ?_
  have hmeas : AEMeasurable (fun s => ‖f s‖ₑ ^ 2) (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
    exact (hf.enorm.pow_const 2).aemeasurable
  rw [lintegral_add_right' (fun _ => (1 : ℝ≥0∞)) hmeas]
  rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0]
  simp only [one_mul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, hfin t⟩

private lemma integrableOn_Ioc_extendNNReal_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} {t : ℝ≥0} (hf : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) :
    IntegrableOn (extendNNReal f) (Set.Ioc (0:ℝ) (t:ℝ)) volume := by
  have hmeasEmb : MeasurableEmbedding NNReal.toReal :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [hmeasEmb.integrableOn_iff_comap (s := Set.Ioc (0:ℝ) (t:ℝ)) (by
    rintro x ⟨hx0, _⟩
    exact ⟨⟨x, le_of_lt hx0⟩, rfl⟩)]
  rw [show ((extendNNReal f) ∘ NNReal.toReal) = f by funext x; exact extendNNReal_coe f x]
  rw [show (NNReal.toReal ⁻¹' Set.Ioc (0:ℝ) (t:ℝ)) = Set.Ioc 0 t by
    ext x; constructor
    · intro hx; exact ⟨NNReal.coe_lt_coe.1 hx.1, NNReal.coe_le_coe.1 hx.2⟩
    · intro hx; exact ⟨NNReal.coe_lt_coe.2 hx.1, NNReal.coe_le_coe.2 hx.2⟩]
  exact hf

private lemma locallyIntegrable_extendNNReal_of_integrableOn_Ioc {d : ℕ}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ t : ℝ≥0, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) :
    LocallyIntegrable (extendNNReal f) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hkR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 hk.isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hkIcc : k ⊆ Set.Icc (-(n:ℝ)) (n:ℝ) := by
    intro x hx
    have hxR : |x| ≤ R := by
      have h := hkR hx
      simpa [Metric.mem_closedBall, Real.dist_eq] using h
    have hxn : |x| < (n : ℝ) := lt_of_le_of_lt hxR hn
    exact abs_le.mp hxn.le
  have hIoc : IntegrableOn (extendNNReal f) (Set.Ioc (0:ℝ) (n:ℝ)) volume :=
    integrableOn_Ioc_extendNNReal_of_integrableOn (hf n)
  have hIio : IntegrableOn (extendNNReal f) (Set.Iio (0:ℝ)) volume := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin d))) (Set.Iio (0:ℝ)) volume :=
      integrableOn_zero
    refine hzero.congr_fun ?_ measurableSet_Iio
    intro x hx
    simp [extendNNReal, not_le.mpr (Set.mem_Iio.mp hx)]
  have hsing : IntegrableOn (extendNNReal f) ({0} : Set ℝ) volume := by
    exact integrableOn_singleton (by finiteness) (by simp)
  have hIcc : IntegrableOn (extendNNReal f) (Set.Icc (-(n:ℝ)) (n:ℝ)) volume := by
    have hU : IntegrableOn (extendNNReal f) ((Set.Iio (0:ℝ) ∪ {0}) ∪ Set.Ioc (0:ℝ) (n:ℝ)) volume :=
      (hIio.union hsing).union hIoc
    refine hU.mono_set ?_
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr ⟨hgt, hx.2⟩
  exact hIcc.mono_set hkIcc

/-- Check of `IsCameronMartinDensity`: such a path `h` is continuous and starts at `0`, its density
is integrable on every `(0, t]`, so that the integral has no arbitrary value, and this density is
unique almost everywhere. -/
theorem continuous_and_ae_eq_of_isCameronMartinDensity {d : ℕ} {f h : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f h) :
    Continuous h ∧ h 0 = 0 ∧ (∀ t : ℝ≥0, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) ∧
      ∀ g : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity g h → f =ᵐ[lebesgueNNReal] g := by
  have hint_f : ∀ t : ℝ≥0, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal :=
    fun t => integrableOn_Ioc_of_lintegral_sq_lt_top hf.measurable hf.lintegral_lt_top t
  have hF_loc : LocallyIntegrable (extendNNReal f) volume :=
    locallyIntegrable_extendNNReal_of_integrableOn_Ioc hint_f
  have hInt : ∀ a b : ℝ, IntervalIntegrable (extendNNReal f) volume a b := by
    intro a b
    exact intervalIntegrable_iff.mpr
      ((hF_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have hcont_prim : Continuous (fun r : ℝ => ∫ x in (0:ℝ)..r, extendNNReal f x ∂volume) :=
    intervalIntegral.continuous_primitive hInt 0
  have hh_eq : h = (fun r : ℝ => ∫ x in (0:ℝ)..r, extendNNReal f x ∂volume) ∘ NNReal.toReal := by
    funext t
    rw [Function.comp_apply, hf.eq_integral t, setIntegral_Ioc_eq_integral_extendNNReal f t]
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)]
  have hcont_h : Continuous h := by
    rw [hh_eq]
    exact hcont_prim.comp continuous_subtype_val
  have h0 : h 0 = 0 := by
    rw [hf.eq_integral 0]
    simp
  refine ⟨hcont_h, h0, hint_f, fun g hg => ?_⟩
  have hint_g : ∀ t : ℝ≥0, IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal :=
    fun t => integrableOn_Ioc_of_lintegral_sq_lt_top hg.measurable hg.lintegral_lt_top t
  have hG_loc : LocallyIntegrable (extendNNReal g) volume :=
    locallyIntegrable_extendNNReal_of_integrableOn_Ioc hint_g
  have hF_deriv := LocallyIntegrable.ae_hasDerivAt_integral hF_loc
  have hG_deriv := LocallyIntegrable.ae_hasDerivAt_integral hG_loc
  have hPFG_Ioi : ∀ y ∈ Set.Ioi (0:ℝ),
      (∫ t in (0:ℝ)..y, extendNNReal f t ∂volume) =
        (∫ t in (0:ℝ)..y, extendNNReal g t ∂volume) := by
    intro y hy
    let ty : ℝ≥0 := ⟨y, le_of_lt hy⟩
    rw [intervalIntegral.integral_of_le (le_of_lt hy),
      intervalIntegral.integral_of_le (le_of_lt hy)]
    have hty : (ty : ℝ) = y := rfl
    rw [← hty, ← setIntegral_Ioc_eq_integral_extendNNReal f ty,
      ← setIntegral_Ioc_eq_integral_extendNNReal g ty]
    rw [← hf.eq_integral ty, ← hg.eq_integral ty]
  have hderiv_ae : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
      extendNNReal f x = extendNNReal g x := by
    filter_upwards [hF_deriv, hG_deriv] with x hxF hxG hxpos
    have hPF := hxF 0
    have hPG := hxG 0
    have hev : (fun y => ∫ t in (0:ℝ)..y, extendNNReal g t ∂volume) =ᶠ[𝓝 x]
        (fun y => ∫ t in (0:ℝ)..y, extendNNReal f t ∂volume) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hxpos) (fun y hy => (hPFG_Ioi y hy).symm)
    have hPF' : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, extendNNReal g t ∂volume)
        (extendNNReal f x) x := hPF.congr_of_eventuallyEq hev
    exact hPF'.unique hPG
  have hae_ne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hrestrict : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Ici (0:ℝ)),
      extendNNReal f x = extendNNReal g x := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hderiv_ae, hae_ne0] with x hx hne0 hxi
    exact hx (lt_of_le_of_ne hxi (Ne.symm hne0))
  have hsub : ∀ᵐ x : Set.Ici (0:ℝ) ∂Measure.comap Subtype.val (volume : Measure ℝ),
      extendNNReal f (x : ℝ) = extendNNReal g (x : ℝ) :=
    (ae_restrict_iff_subtype measurableSet_Ici).mp hrestrict
  change ∀ᵐ x : ℝ≥0 ∂lebesgueNNReal,
    extendNNReal f (x : ℝ) = extendNNReal g (x : ℝ) at hsub
  filter_upwards [hsub] with x hx
  simpa [extendNNReal_coe] using hx

end Kallenberg.Internal.BrownianCalculus
