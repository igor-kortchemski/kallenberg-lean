/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.CanonicalFellerMarkovLaws
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.Martingale.ContinuousTime
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results: A finite potential determines the functional

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### The Markov property for nonnegative variables -/

/-- The Markov property of a Markov family at a fixed time `t`, for a measurable variable `ξ ≥ 0`,
on an event `F` of `𝓕 t`: `E_x[ξ ∘ θ_t; F] = E_x[E_{X_t} ξ; F]`. -/
theorem IsMarkovFamily.setLIntegral_shift {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {P : Kernel E Ω} (hP : IsMarkovFamily X 𝓕 θ P) (x : E) (t : ℝ≥0) {F : Set Ω}
    (hF : MeasurableSet[𝓕 t] F) {ξ : Ω → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ ω in F, ξ (θ t ω) ∂P x = ∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂P (X t ω) ∂P x := by
  have := hP.isMarkovKernel
  have hX : Measurable (X t) := (hP.adapted t).mono (𝓕.le t) le_rfl
  have hθ := hP.measurable_shift t
  refine Measurable.ennreal_induction
    (motive := fun ξ ↦ ∫⁻ ω in F, ξ (θ t ω) ∂P x = ∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂P (X t ω) ∂P x) ?_ ?_ ?_ hξ
  · intro c B hB
    have hB' : MeasurableSet (θ t ⁻¹' B) := hθ hB
    have h1 : ∫⁻ ω in F, B.indicator (fun _ ↦ c) (θ t ω) ∂P x = c * P x (θ t ⁻¹' B ∩ F) := by
      have h : (fun ω ↦ B.indicator (fun _ ↦ c) (θ t ω)) = (θ t ⁻¹' B).indicator fun _ ↦ c := rfl
      rw [h, lintegral_indicator_const hB', Measure.restrict_apply hB']
    have h2 : ∫⁻ ω in F, P (X t ω) B ∂P x = P x (θ t ⁻¹' B ∩ F) := by
      have h3 : ∫ ω in F, (P (X t ω)).real B ∂P x = (P x).real (θ t ⁻¹' B ∩ F) := by
        rw [← setIntegral_congr_ae (𝓕.le t _ hF) ((hP.condProb_shift x t hB).mono fun ω hω _ ↦ hω),
          setIntegral_condExp (𝓕.le t) ((integrable_const (1 : ℝ)).indicator hB') hF, integral_indicator hB',
          setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hB']
      have hm : Measurable fun ω ↦ P (X t ω) B := (P.measurable_coe hB).comp hX
      have h4 := integral_toReal (μ := (P x).restrict F) hm.aemeasurable (.of_forall fun ω ↦ measure_lt_top _ _)
      have h5 : (∫⁻ ω in F, P (X t ω) B ∂P x).toReal = (P x (θ t ⁻¹' B ∩ F)).toReal := h4.symm.trans h3
      refine (ENNReal.toReal_eq_toReal_iff' (ne_of_lt ?_) (measure_ne_top _ _)).1 h5
      refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ prob_le_one).trans_lt ?_
      simp
    have h6 (ω : Ω) : ∫⁻ ω', B.indicator (fun _ ↦ c) ω' ∂P (X t ω) = c * P (X t ω) B := lintegral_indicator_const hB c
    simp only [h6]
    rw [h1, lintegral_const_mul c (f := fun ω ↦ P (X t ω) B) ((P.measurable_coe hB).comp hX), h2]
  · intro f g _ hf hg h1 h2
    have h3 (ω : Ω) : ∫⁻ ω', (f + g) ω' ∂P (X t ω) = ∫⁻ ω', f ω' ∂P (X t ω) + ∫⁻ ω', g ω' ∂P (X t ω) :=
      lintegral_add_left hf g
    simp only [h3]
    rw [lintegral_add_left (f := fun ω ↦ ∫⁻ ω', f ω' ∂P (X t ω)) ((hf.lintegral_kernel (κ := P)).comp hX), ← h1, ← h2]
    exact lintegral_add_left (hf.comp hθ) _
  · intro f hf hmono h
    have h3 (ω : Ω) : ∫⁻ ω', (⨆ n, f n ω') ∂P (X t ω) = ⨆ n, ∫⁻ ω', f n ω' ∂P (X t ω) := lintegral_iSup hf hmono
    simp only [h3]
    rw [lintegral_iSup (f := fun n ω ↦ ∫⁻ ω', f n ω' ∂P (X t ω)) (fun n ↦ ((hf n).lintegral_kernel (κ := P)).comp hX)
      (fun i j hij ω ↦ lintegral_mono (hmono hij)),
      lintegral_iSup (f := fun n ω ↦ f n (θ t ω)) (fun n ↦ (hf n).comp hθ) (fun i j hij ω ↦ hmono hij _)]
    exact iSup_congr h

/-! ### Martingales of finite variation, for a filtration without the usual conditions -/

/-- A martingale with almost surely continuous paths of locally finite variation and value `0` at
time `0` is almost surely `0`. The filtration need not be right-continuous nor complete. -/
theorem ae_eq_zero_of_martingale_of_finiteVariation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω := hc.mono fun ω hω ↦ hω.isRightContinuous
  have h1 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.submartingale hrc
  have h2 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.neg.submartingale (hrc.mono fun _ hω ↦ hω.neg)
  obtain ⟨⟨h3, h4, -⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓕 P
  have h5 : Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))) M (𝓕.augmentation P) P.completion :=
    martingale_iff.2 ⟨h2.neg.congr h1.1 fun t ↦ .of_forall fun ω ↦ neg_neg (M t ω), h1⟩
  have h6 : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  exact Kallenberg.Internal.StochasticCalculus.ae_eq_zero_of_isLocalMartingale_of_finiteVariation (P := P.completion) h4
    (Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale h5) hc h0 hv

/-! ### The discounted path -/

/-- The discount factor `e^{-α t}`, in `[0, ∞]`. -/
private noncomputable def discount (α : ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * t)))

private lemma measurable_discount (α : ℝ≥0) : Measurable (discount α) := by
  unfold discount
  fun_prop

private lemma discount_add (α s t : ℝ≥0) : discount α (s + t) = discount α s * discount α t := by
  rw [discount, discount, discount, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  push_cast
  ring

private lemma discount_ne_zero (α t : ℝ≥0) : discount α t ≠ 0 := by
  simp [discount, Real.exp_pos]

private lemma discount_ne_top (α t : ℝ≥0) : discount α t ≠ ∞ := ENNReal.ofReal_ne_top

private lemma discount_le_one (α t : ℝ≥0) : discount α t ≤ 1 := by
  rw [discount, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
  have : (0 : ℝ) ≤ α * t := by positivity
  linarith

/-- A path which is `0` at time `0`, nondecreasing and continuous. -/
private def IsRegularPath (a : ℝ≥0 → ℝ) : Prop := a 0 = 0 ∧ Monotone a ∧ Continuous a

private lemma setLIntegral_discount_lt_top {a : ℝ≥0 → ℝ} (ha : IsRegularPath a) (α t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, discount α s ∂pathMeasure a < ∞ := by
  refine (lintegral_mono fun s ↦ discount_le_one α s).trans_lt ?_
  rw [lintegral_one, Measure.restrict_apply_univ,
    (Kallenberg.Internal.Compensator.pathMeasure_spec ha.2.1 ha.2.2.isRightContinuous).1]
  exact ENNReal.ofReal_lt_top

/-- The measure of a path stopped at the time `t`. -/
private lemma pathMeasure_comp_min {a : ℝ≥0 → ℝ} (ha : IsRegularPath a) (t : ℝ≥0) :
    pathMeasure (fun s ↦ a (min s t)) = (pathMeasure a).restrict (Set.Ioc 0 t) := by
  have hmin : Monotone fun s : ℝ≥0 ↦ min s t := fun _ _ h ↦ min_le_min_right _ h
  refine pathMeasure_eq_of_Ioc (ha.2.1.comp hmin) (ha.2.2.comp (continuous_id.min continuous_const)) ?_ fun s ↦ ?_
  · rw [Measure.restrict_apply (measurableSet_singleton _)]
    convert measure_empty (μ := pathMeasure a)
    ext s
    simp +contextual
  · rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
      (Kallenberg.Internal.Compensator.pathMeasure_spec ha.2.1 ha.2.2.isRightContinuous).1]
    simp

/-- The integral after `t` of the discount is the discounted integral of the discount for the path
after `t`. -/
private lemma setLIntegral_Ioi_discount {a : ℝ≥0 → ℝ} (ha : IsRegularPath a) (α t : ℝ≥0) :
    ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure a =
      discount α t * ∫⁻ s, discount α s ∂pathMeasure (fun s ↦ a (t + s) - a t) := by
  rw [← lintegral_pathMeasure_shift ha.2.1 ha.2.2 t (measurable_discount α), ← lintegral_const_mul _ (measurable_discount α)]
  simp only [discount_add]

/-- If the discounted measures of two regular paths have the same finite mass on every interval
`(0, t]`, then the paths are equal. -/
private lemma eq_of_setLIntegral_discount_eq {a b : ℝ≥0 → ℝ} (ha : IsRegularPath a) (hb : IsRegularPath b) (α : ℝ≥0)
    (h : ∀ t, (∫⁻ s in Set.Ioc 0 t, discount α s ∂pathMeasure a).toReal =
      (∫⁻ s in Set.Ioc 0 t, discount α s ∂pathMeasure b).toReal) : a = b := by
  have h1 := (pathMeasure_setLIntegral ha.2.1 ha.2.2 (measurable_discount α) (setLIntegral_discount_lt_top ha α)).2.2.2
  have h2 := (pathMeasure_setLIntegral hb.2.1 hb.2.2 (measurable_discount α) (setLIntegral_discount_lt_top hb α)).2.2.2
  have h3 : (pathMeasure a).withDensity (discount α) = (pathMeasure b).withDensity (discount α) := by
    rw [← h1, ← h2]
    exact congrArg pathMeasure (funext h)
  have h4 (μ : Measure ℝ≥0) : (μ.withDensity (discount α)).withDensity (discount α)⁻¹ = μ :=
    withDensity_inv_same (measurable_discount α) (.of_forall (discount_ne_zero α)) (.of_forall (discount_ne_top α))
  refine eq_of_pathMeasure_eq ha.2.1 ha.2.2 hb.2.1 hb.2.2 (ha.1.trans hb.1.symm) ?_
  rw [← h4 (pathMeasure a), h3, h4]

/-! ### The discounted functional -/

section Functional

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {P : Kernel E Ω} {ζ : Ω → WithTop ℝ≥0} {A : ℝ≥0 → Ω → ℝ}

private lemma ae_isRegularPath (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (x : E) :
    ∀ᵐ ω ∂P x, IsRegularPath fun t ↦ A t ω := by
  filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The discounted integral on `(0, t]` has a version which is measurable for `𝓕 t`. -/
private lemma exists_measurable_setLIntegral_discount (hA : Adapted 𝓕 A) (α t : ℝ≥0) :
    ∃ g : Ω → ℝ≥0∞, Measurable[𝓕 t] g ∧ ∀ ω, IsRegularPath (fun s ↦ A s ω) →
      g ω = ∫⁻ s in Set.Ioc 0 t, discount α s ∂pathMeasure fun s ↦ A s ω := by
  obtain ⟨R, hR1, hR2, hR3⟩ := @exists_measurable_regular_version Ω (𝓕 t) (fun s ω ↦ A (min s t) ω)
    fun s ↦ (hA (min s t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
  refine ⟨fun ω ↦ ∫⁻ s, discount α s ∂pathMeasure fun s ↦ R s ω, ?_, fun ω hω ↦ ?_⟩
  · exact @measurable_lintegral_pathMeasure Ω (𝓕 t) R (fun ω ↦ (hR2 ω).2.1) hR1 (fun p ↦ discount α p.1)
      ((measurable_discount α).comp (@measurable_fst _ _ _ (𝓕 t)))
  · have hmin : Monotone fun s : ℝ≥0 ↦ min s t := fun _ _ h ↦ min_le_min_right _ h
    have h : (fun s ↦ R s ω) = fun s ↦ A (min s t) ω :=
      funext (hR3 ω (by simpa using hω.1) (hω.2.1.comp hmin) (hω.2.2.comp (continuous_id.min continuous_const)))
    simp only [h]
    rw [pathMeasure_comp_min hω t]

/-- The discounted integral on `[0, ∞)` has a measurable version, whose mean under `P_y` is the
potential at `y`. -/
private lemma exists_measurable_lintegral_discount (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (α : ℝ≥0) :
    ∃ J : Ω → ℝ≥0∞, Measurable J ∧
      (∀ ω, IsRegularPath (fun s ↦ A s ω) → J ω = ∫⁻ s, discount α s ∂pathMeasure fun s ↦ A s ω) ∧
      ∀ y, ∫⁻ ω, J ω ∂P y = additivePotential P A α y := by
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_measurable_regular_version fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl
  have h (ω : Ω) (hω : IsRegularPath fun s ↦ A s ω) : ∫⁻ s, discount α s ∂pathMeasure (fun s ↦ R s ω) =
      ∫⁻ s, discount α s ∂pathMeasure fun s ↦ A s ω := by
    rw [show (fun s ↦ R s ω) = fun s ↦ A s ω from funext (hR3 ω hω.1 hω.2.1 hω.2.2)]
  exact ⟨fun ω ↦ ∫⁻ s, discount α s ∂pathMeasure fun s ↦ R s ω,
    measurable_lintegral_pathMeasure (fun ω ↦ (hR2 ω).2.1) hR1 ((measurable_discount α).comp measurable_fst), h,
    fun y ↦ lintegral_congr_ae ((ae_isRegularPath hA y).mono h)⟩

/-- The mean of the discounted integral after the time `t`, on an event of `𝓕 t`, is given by the
potential at the state `X_t`:
`E_x[∫_{(t, ∞)} e^{-α s} dA_s; F] = E_x[e^{-α t} U_A^α(X_t); F, t < ζ]`. -/
theorem setLIntegral_tail_eq_setLIntegral_additivePotential (hP : IsMarkovFamily X 𝓕 θ P) (hζ : IsTerminalTime 𝓕 θ ζ)
    (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (α : ℝ≥0) (x : E) (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 t] F) :
    ∫⁻ ω in F, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure (fun s ↦ A s ω) ∂P x =
      ∫⁻ ω in F ∩ {ω | (t : WithTop ℝ≥0) < ζ ω}, ENNReal.ofReal (Real.exp (-(α * t))) * additivePotential P A α (X t ω) ∂P x := by
  obtain ⟨J, hJ, hJA, hJU⟩ := exists_measurable_lintegral_discount hA α
  have hX : Measurable (X t) := (hP.adapted t).mono (𝓕.le t) le_rfl
  have hG : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) < ζ ω} := by
    have h := (hζ.isStoppingTime t).compl
    convert h using 1
    ext ω
    exact (not_le (a := ζ ω) (b := (t : WithTop ℝ≥0))).symm
  have h1 : ∀ᵐ ω ∂P x, ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure (fun s ↦ A s ω) =
      {ω | (t : WithTop ℝ≥0) < ζ ω}.indicator (fun ω ↦ discount α t * J (θ t ω)) ω := by
    filter_upwards [ae_isRegularPath hA x, regular_shift hA x t, hA.ae_eq_of_lifetime_le x] with ω h2 h3 h4
    rw [setLIntegral_Ioi_discount h2 α t]
    by_cases h5 : (t : WithTop ℝ≥0) < ζ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < ζ ω} from h5)]
      obtain ⟨h6, h7⟩ := h3 h5
      rw [hJA _ h6]
      simp only [h7]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < ζ ω} from h5)]
      have h6 : (fun s ↦ A (t + s) ω - A t ω) = fun _ ↦ 0 :=
        funext fun s ↦ sub_eq_zero.2 (h4 t (t + s) (not_lt.1 h5) (le_add_of_nonneg_right zero_le))
      rw [h6, Kallenberg.Internal.StochasticCalculus.pathMeasure_const, lintegral_zero_measure, mul_zero]
  change ∫⁻ ω in F, ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure (fun s ↦ A s ω) ∂P x =
    ∫⁻ ω in F ∩ {ω | (t : WithTop ℝ≥0) < ζ ω}, discount α t * additivePotential P A α (X t ω) ∂P x
  rw [lintegral_congr_ae (ae_restrict_of_ae h1), setLIntegral_indicator (𝓕.le t _ hG), Set.inter_comm,
    lintegral_const_mul (discount α t) (f := fun ω ↦ J (θ t ω)) (hJ.comp (hP.measurable_shift t)),
    IsMarkovFamily.setLIntegral_shift hP x t (hF.inter hG) hJ,
    lintegral_const_mul (discount α t) (f := fun ω ↦ additivePotential P A α (X t ω))
      ((measurable_additivePotential hA α).comp hX)]
  simp only [hJU]

/-- The discounted integral on `[0, ∞)` is the sum of those on `(0, t]` and on `(t, ∞)`. -/
private lemma lintegral_discount_eq_add {a : ℝ≥0 → ℝ} (ha : IsRegularPath a) (α t : ℝ≥0) :
    ∫⁻ s, discount α s ∂pathMeasure a =
      ∫⁻ s in Set.Ioc 0 t, discount α s ∂pathMeasure a + ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure a := by
  have h0 : pathMeasure a {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha.2.1 ha.2.2.isRightContinuous
  rw [← lintegral_add_compl _ (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t))]
  congr 1
  refine setLIntegral_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [compl_mem_ae_iff.2 h0] with s hs
  have hs' : 0 < s := pos_iff_ne_zero.2 hs
  simp [hs']

/-- If `J = a + T` almost surely, and `J` has a finite mean, the integrals of the real variables are
those of the extended ones. -/
private lemma setIntegral_toReal_eq_add {μ : Measure Ω} {J a T : Ω → ℝ≥0∞} (hJ : Measurable J) (ha : Measurable a)
    (h : ∀ᵐ ω ∂μ, J ω = a ω + T ω) (hfin : ∫⁻ ω, J ω ∂μ ≠ ∞) :
    Integrable (fun ω ↦ (J ω).toReal) μ ∧ Integrable (fun ω ↦ (a ω).toReal) μ ∧ ∀ F : Set Ω,
      ∫ ω in F, (J ω).toReal ∂μ = ∫ ω in F, (a ω).toReal ∂μ + (∫⁻ ω in F, T ω ∂μ).toReal := by
  have hle : ∀ᵐ ω ∂μ, a ω ≤ J ω := h.mono fun ω hω ↦ hω ▸ le_self_add
  have hafin : ∫⁻ ω, a ω ∂μ ≠ ∞ := ne_top_of_le_ne_top hfin (lintegral_mono_ae hle)
  refine ⟨integrable_toReal_of_lintegral_ne_top hJ.aemeasurable hfin,
    integrable_toReal_of_lintegral_ne_top ha.aemeasurable hafin, fun F ↦ ?_⟩
  have h1 : ∫⁻ ω in F, J ω ∂μ = ∫⁻ ω in F, a ω ∂μ + ∫⁻ ω in F, T ω ∂μ := by
    rw [← lintegral_add_left ha]
    exact lintegral_congr_ae (ae_restrict_of_ae h)
  have h2 : ∫⁻ ω in F, J ω ∂μ ≠ ∞ := ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
  rw [integral_toReal hJ.aemeasurable (ae_restrict_of_ae (ae_lt_top hJ hfin)),
    integral_toReal ha.aemeasurable (ae_restrict_of_ae (ae_lt_top ha hafin)), h1, ENNReal.toReal_add]
  · exact ne_top_of_le_ne_top h2 (h1 ▸ le_self_add)
  · exact ne_top_of_le_ne_top h2 (h1 ▸ le_add_self)

/-- [kallenberg2021], Lemma 29.19, for one starting state: if two continuous additive functionals of
a Markov family with lifetime `ζ` have the same `α`-potential at every state, with values in
`[0, ∞]`, and if this potential is finite at the state `x`, then the functionals are equal almost
surely under `P_x`, at all times together. -/
theorem indistinguishable_of_additivePotential_eq_of_lt_top (hP : IsMarkovFamily X 𝓕 θ P) (hζ : IsTerminalTime 𝓕 θ ζ)
    {A B : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) (hB : IsContinuousAdditiveFunctional P 𝓕 θ ζ B) (α : ℝ≥0)
    (hAB : ∀ y, additivePotential P A α y = additivePotential P B α y) {x : E} (hfin : additivePotential P A α x < ∞) :
    Indistinguishable (P x) A B := by
  have : IsProbabilityMeasure (P x) := hP.isMarkovKernel.isProbabilityMeasure x
  obtain ⟨J, hJ, hJA, hJU⟩ := exists_measurable_lintegral_discount hA α
  obtain ⟨K, hK, hKB, hKU⟩ := exists_measurable_lintegral_discount hB α
  choose a ha haA using fun t ↦ exists_measurable_setLIntegral_discount hA.adapted α t
  choose b hb hbB using fun t ↦ exists_measurable_setLIntegral_discount hB.adapted α t
  have hrA := ae_isRegularPath hA x
  have hrB := ae_isRegularPath hB x
  have hJt (t : ℝ≥0) := setIntegral_toReal_eq_add (μ := P x) hJ ((ha t).mono (𝓕.le t) le_rfl)
    (hrA.mono fun ω hω ↦ by rw [hJA ω hω, haA t ω hω, lintegral_discount_eq_add hω α t]) (by rw [hJU]; exact hfin.ne)
  have hKt (t : ℝ≥0) := setIntegral_toReal_eq_add (μ := P x) hK ((hb t).mono (𝓕.le t) le_rfl)
    (hrB.mono fun ω hω ↦ by rw [hKB ω hω, hbB t ω hω, lintegral_discount_eq_add hω α t])
    (by rw [hKU, ← hAB]; exact hfin.ne)
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ (a t ω).toReal - (b t ω).toReal
  have hDm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (D t) := ((ha t).ennreal_toReal.sub (hb t).ennreal_toReal).stronglyMeasurable
  have hDi (t : ℝ≥0) : Integrable (D t) (P x) := (hJt t).2.1.sub (hKt t).2.1
  have hcond (t : ℝ≥0) : D t =ᵐ[P x] (P x)[fun ω ↦ (J ω).toReal - (K ω).toReal | 𝓕 t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) ((hJt t).1.sub (hKt t).1) (fun F _ _ ↦ (hDi t).integrableOn)
      (fun F hF _ ↦ ?_) (hDm t).aestronglyMeasurable
    have h1 := setLIntegral_tail_eq_setLIntegral_additivePotential hP hζ hA α x t hF
    have h2 := setLIntegral_tail_eq_setLIntegral_additivePotential hP hζ hB α x t hF
    simp only [hAB] at h1
    have h3 := (hJt t).2.2 F
    have h4 := (hKt t).2.2 F
    have h5 : ∫⁻ ω in F, ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure (fun s ↦ A s ω) ∂P x =
        ∫⁻ ω in F, ∫⁻ s in Set.Ioi t, discount α s ∂pathMeasure (fun s ↦ B s ω) ∂P x := h1.trans h2.symm
    rw [h5] at h3
    simp only [D]
    rw [integral_sub (hJt t).2.1.integrableOn (hKt t).2.1.integrableOn,
      integral_sub (hJt t).1.integrableOn (hKt t).1.integrableOn, h3, h4]
    ring
  have hM : Martingale D 𝓕 (P x) := ⟨hDm, fun s t hst ↦ (condExp_congr_ae (hcond t)).trans
    ((condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t)).trans (hcond s).symm)⟩
  have hpath : ∀ᵐ ω ∂P x, (Continuous fun t ↦ D t ω) ∧ D 0 ω = 0 ∧ LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ := by
    filter_upwards [hrA, hrB] with ω hωA hωB
    obtain ⟨h1, h2, h3, -⟩ :=
      pathMeasure_setLIntegral hωA.2.1 hωA.2.2 (measurable_discount α) (setLIntegral_discount_lt_top hωA α)
    obtain ⟨h4, h5, h6, -⟩ :=
      pathMeasure_setLIntegral hωB.2.1 hωB.2.2 (measurable_discount α) (setLIntegral_discount_lt_top hωB α)
    simp only [D, haA _ ω hωA, hbB _ ω hωB]
    exact ⟨h2.sub h5, by simp, Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_sub
      (h1.monotoneOn _).locallyBoundedVariationOn (h4.monotoneOn _).locallyBoundedVariationOn⟩
  have hzero := ae_eq_zero_of_martingale_of_finiteVariation hM (hpath.mono fun _ h ↦ h.1) (hpath.mono fun _ h ↦ h.2.1)
    (hpath.mono fun _ h ↦ h.2.2)
  filter_upwards [hrA, hrB, hzero] with ω hωA hωB hω t
  refine congrFun (eq_of_setLIntegral_discount_eq hωA hωB α fun s ↦ ?_) t
  have h := hω s
  simp only [D, haA _ ω hωA, hbB _ ω hωB] at h
  exact sub_eq_zero.1 h

end Functional

/-- [kallenberg2021], Lemma 29.19, for a Markov family with any lifetime `ζ`: if two continuous
additive functionals have the same `α`-potential, for some `α ≥ 0`, and if it is finite at every
state, then they are almost surely equal, at all times together. -/
theorem indistinguishable_of_additivePotential_eq {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {P : Kernel E Ω} {ζ : Ω → WithTop ℝ≥0} (hP : IsMarkovFamily X 𝓕 θ P)
    (hζ : IsTerminalTime 𝓕 θ ζ) {A B : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A)
    (hB : IsContinuousAdditiveFunctional P 𝓕 θ ζ B) (α : ℝ≥0) (hAB : ∀ x, additivePotential P A α x = additivePotential P B α x)
    (hfin : ∀ x, additivePotential P A α x < ∞) (x : E) : Indistinguishable (P x) A B :=
  indistinguishable_of_additivePotential_eq_of_lt_top hP hζ hA hB α hAB (hfin x)

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The `α`-potential of a continuous additive functional of a Feller process is `0` at the state
`∞`. -/
theorem additivePotential_infty_eq_zero (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ}
    (hA : IsFellerAdditiveFunctional Q A) (α : ℝ≥0) : additivePotential Q A α OnePoint.infty = 0 := by
  have hP := (isMarkovFamily_and_isTerminalTime_of_isFellerFamily hQ).1
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hP.ae_eval_zero OnePoint.infty, hA.ae_zero OnePoint.infty,
    hA.ae_eq_of_lifetime_le OnePoint.infty] with ω h1 h2 h3
  have h4 : terminalTime ω.1 ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le ω 0).1.1 h1
  have h5 : (fun t ↦ A t ω) = fun _ ↦ 0 := funext fun t ↦ (h3 0 t h4 zero_le).trans h2
  rw [h5, Kallenberg.Internal.StochasticCalculus.pathMeasure_const, lintegral_zero_measure]

/-- [kallenberg2021], Lemma 29.19: let `A` and `B` be continuous additive functionals of a Feller
process, and `α ≥ 0`. If `U_A^α = U_B^α < ∞` on `S`, then `A = B` almost surely, under `P_x` for
every `x`. -/
theorem indistinguishable_of_additivePotential_eq_of_isFellerFamily (hQ : IsFellerFamily T Q) {A B : ℝ≥0 → FellerPath S → ℝ}
    (hA : IsFellerAdditiveFunctional Q A) (hB : IsFellerAdditiveFunctional Q B) (α : ℝ≥0)
    (hAB : ∀ x : S, additivePotential Q A α x = additivePotential Q B α x) (hfin : ∀ x : S, additivePotential Q A α x < ∞)
    (x : OnePoint S) : Indistinguishable (Q x) A B := by
  obtain ⟨hP, hζ⟩ := isMarkovFamily_and_isTerminalTime_of_isFellerFamily hQ
  have hA0 := additivePotential_infty_eq_zero hQ hA α
  refine indistinguishable_of_additivePotential_eq hP hζ hA hB α (fun y ↦ ?_) (fun y ↦ ?_) x
  · induction y using OnePoint.rec with
    | infty => rw [hA0, additivePotential_infty_eq_zero hQ hB α]
    | coe y => exact hAB y
  · induction y using OnePoint.rec with
    | infty => rw [hA0]; exact ENNReal.zero_lt_top
    | coe y => exact hfin y

end Feller

end Kallenberg.Internal.LocalTime
