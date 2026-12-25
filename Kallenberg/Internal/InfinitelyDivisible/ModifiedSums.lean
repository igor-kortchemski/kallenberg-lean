/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Kallenberg.Internal.LimitTheorems.WeakConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Auxiliary results ([kallenberg2021], 7.8)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open Classical
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace Kallenberg.Internal.InfinitelyDivisible

private lemma continuous_toEuclideanOne : Continuous toEuclideanOne := by
  change Continuous fun x : ℝ ↦ WithLp.toLp 2 (Pi.single (0 : Fin 1) x : Fin 1 → ℝ)
  apply continuous_induced_rng.2
  change Continuous fun x : ℝ ↦ (Pi.single (0 : Fin 1) x : Fin 1 → ℝ)
  exact continuous_single (A := fun _ : Fin 1 ↦ ℝ) 0

private lemma toEuclideanOne_zero : toEuclideanOne (0 : ℝ) = 0 := by
  ext i
  fin_cases i
  rfl

private lemma toEuclideanOne_apply (x : ℝ) : toEuclideanOne x 0 = x := by
  simp [toEuclideanOne]

private lemma toEuclideanOne_coordinate (u : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanOne (u 0) = u := by
  ext i
  fin_cases i
  exact toEuclideanOne_apply _

private lemma inner_toEuclideanOne (r x : ℝ) :
    (inner ℝ (toEuclideanOne r) (toEuclideanOne x) : ℝ) = r * x := by
  simp [toEuclideanOne, EuclideanSpace.inner_single_left]

private lemma allOnes_one : allOnes 1 = toEuclideanOne 1 := by
  ext i
  fin_cases i
  simp [allOnes, toEuclideanOne]

private lemma toEuclideanOne_mem_nonnegOrthant {r : ℝ} :
    toEuclideanOne r ∈ nonnegOrthant 1 ↔ 0 ≤ r := by
  constructor
  · intro h
    have h0 := h 0
    change 0 ≤ r at h0
    exact h0
  · intro hr i
    fin_cases i
    change 0 ≤ r
    exact hr

private lemma isEmbedding_toEuclideanOne : Topology.IsEmbedding toEuclideanOne := by
  refine Topology.IsEmbedding.of_leftInverse (f := fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    (g := toEuclideanOne) (fun x ↦ ?_) (by fun_prop) continuous_toEuclideanOne
  exact toEuclideanOne_apply x

private lemma tendsto_map_toEuclideanOne_iff {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} :
    Tendsto (fun n ↦ (μ n).map toEuclideanOne) atTop
      (𝓝 (μ₀.map toEuclideanOne)) ↔ Tendsto μ atTop (𝓝 μ₀) := by
  constructor
  · exact Kallenberg.Internal.LimitTheorems.tendsto_of_isInducing_map μ μ₀ toEuclideanOne
      isEmbedding_toEuclideanOne.isInducing
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_toEuclideanOne

private lemma map_toEuclideanOne_modifiedNonnegMeasure (a : ℝ≥0) (ν : Measure ℝ)
    (T : OrthantPair 1) (hdrift : T.drift = toEuclideanOne a)
    (hlevy : T.levy = ν.map toEuclideanOne) :
    (modifiedNonnegMeasure a ν).map toEuclideanOne = orthantMeasure T := by
  rw [modifiedNonnegMeasure, Measure.map_add _ _ continuous_toEuclideanOne.measurable,
    Measure.map_smul _ continuous_toEuclideanOne.measurable.aemeasurable, Measure.map_dirac'
      continuous_toEuclideanOne.measurable, orthantMeasure, hdrift, hlevy, allOnes_one,
    inner_toEuclideanOne]
  congr 1
  · simp [toEuclideanOne_zero]
  · ext s hs
    rw [Measure.map_apply continuous_toEuclideanOne.measurable hs,
      withDensity_apply _ hs, withDensity_apply _ (hs.preimage continuous_toEuclideanOne.measurable),
      setLIntegral_map hs measurable_orthantDensity continuous_toEuclideanOne.measurable]
    simp only [orthantDensity, allOnes_one, inner_toEuclideanOne, one_mul]

private lemma hasDerivAt_one_sub_exp_neg_mul (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-r * x)) r 0 := by
  convert ((Real.hasDerivAt_exp (-r * (0 : ℝ))).comp 0
    ((hasDerivAt_id 0).const_mul (-r))).const_sub 1 using 1 <;> simp

private noncomputable def expSlope (r x : ℝ) : ℝ :=
  Function.update (fun y : ℝ ↦ (1 - Real.exp (-r * y)) / y) 0 r x

private lemma continuous_expSlope (r : ℝ) : Continuous (expSlope r) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    unfold expSlope
    apply continuousAt_update_same.mpr
    simpa [slope_fun_def_field] using (hasDerivAt_one_sub_exp_neg_mul r).tendsto_slope
  · unfold expSlope
    rw [continuousAt_update_of_ne hx]
    fun_prop

private lemma expSlope_one_ne_zero (x : ℝ) : expSlope 1 x ≠ 0 := by
  by_cases hx : x = 0
  · simp [expSlope, hx]
  · rw [expSlope, Function.update_of_ne hx]
    apply div_ne_zero _ hx
    intro h
    simp only [neg_one_mul] at h
    have he : Real.exp (-x) = 1 := by linarith
    have hl := congrArg Real.log he
    rw [Real.log_exp, Real.log_one] at hl
    exact hx (neg_eq_zero.mp hl)

private noncomputable def expRatio (r x : ℝ) : ℝ := expSlope r x / expSlope 1 x

private lemma continuous_expRatio (r : ℝ) : Continuous (expRatio r) :=
  (continuous_expSlope r).div (continuous_expSlope 1) (fun x ↦ expSlope_one_ne_zero x)

private lemma expRatio_zero (r : ℝ) : expRatio r 0 = r := by
  simp [expRatio, expSlope]

private lemma expRatio_of_ne_zero {r x : ℝ} (hx : x ≠ 0) :
    expRatio r x = (1 - Real.exp (-r * x)) / (1 - Real.exp (-x)) := by
  rw [expRatio, expSlope, expSlope, Function.update_of_ne hx, Function.update_of_ne hx]
  have hden : 1 - Real.exp (-x) ≠ 0 := by
    intro h
    have he : Real.exp (-x) = 1 := by linarith
    have hl := congrArg Real.log he
    rw [Real.log_exp, Real.log_one] at hl
    exact hx (neg_eq_zero.mp hl)
  field_simp

private noncomputable def orthantKernel (r x : ℝ) : ℝ := if x ≤ 0 then r else expRatio r x

private lemma continuous_orthantKernel (r : ℝ) : Continuous (orthantKernel r) := by
  unfold orthantKernel
  exact continuous_const.if_le (continuous_expRatio r) continuous_id continuous_const
    (fun x hx ↦ by rw [hx, expRatio_zero])

private lemma orthantKernel_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ orthantKernel r x := by
  by_cases hx : x ≤ 0
  · simpa [orthantKernel, hx] using hr
  · have hxpos : 0 < x := lt_of_not_ge hx
    simp only [orthantKernel, hx, ↓reduceIte]
    rw [expRatio_of_ne_zero hxpos.ne']
    apply div_nonneg
    · rw [sub_nonneg]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hxpos.le)
    · rw [sub_nonneg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hxpos.le)

private lemma one_sub_exp_neg_mul_le {r x : ℝ} (hr : 1 ≤ r) (_hx : 0 ≤ x) :
    1 - Real.exp (-r * x) ≤ r * (1 - Real.exp (-x)) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hsum : 1 / r + (r - 1) / r = 1 := by field_simp; ring
  have hc := convexOn_exp.2 (Set.mem_univ (-r * x)) (Set.mem_univ 0)
    (by positivity : 0 ≤ 1 / r) (by positivity : 0 ≤ (r - 1) / r) hsum
  have hcombo : (1 / r) • (-r * x) + ((r - 1) / r) • (0 : ℝ) = -x := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  rw [hcombo] at hc
  have hc' : r * Real.exp (-x) ≤ Real.exp (-r * x) + (r - 1) := by
    calc
      r * Real.exp (-x) ≤ r * ((1 / r) • Real.exp (-r * x) + ((r - 1) / r) • Real.exp 0) :=
        mul_le_mul_of_nonneg_left hc hrpos.le
      _ = Real.exp (-r * x) + (r - 1) := by
        simp only [smul_eq_mul, Real.exp_zero, mul_one]
        field_simp
  linarith

private lemma orthantKernel_le_max {r : ℝ} (_hr : 0 ≤ r) (x : ℝ) :
    orthantKernel r x ≤ max r 1 := by
  by_cases hx : x ≤ 0
  · simp [orthantKernel, hx]
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hden : 0 < 1 - Real.exp (-x) := by
      rw [sub_pos]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos)
    simp only [orthantKernel, hx, ↓reduceIte]
    rw [expRatio_of_ne_zero hxpos.ne']
    rcases le_total r 1 with hr1 | hr1
    · refine (div_le_one hden).mpr ?_ |>.trans (le_max_right r 1)
      rw [sub_le_sub_iff_left]
      simpa only [neg_mul] using Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_of_le_one_left (a := r) (b := x) hxpos.le hr1))
    · refine (div_le_iff₀ hden).mpr ?_ |>.trans (le_max_left r 1)
      exact one_sub_exp_neg_mul_le hr1 hxpos.le

private noncomputable def orthantKernelBCF (r : ℝ) (hr : 0 ≤ r) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (orthantKernel r) (continuous_orthantKernel r)
    (max r 1) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (orthantKernel_nonneg hr x)]
      exact orthantKernel_le_max hr x

private lemma orthantExponent_toEuclideanOne_eq_integral (T : OrthantPair 1)
    (a : ℝ≥0) (ν : Measure ℝ) (ρ : FiniteMeasure ℝ)
    (hdrift : T.drift = toEuclideanOne a) (hlevy : T.levy = ν.map toEuclideanOne)
    (hρ : (ρ : Measure ℝ) = modifiedNonnegMeasure a ν) {r : ℝ} (hr : 0 ≤ r) :
    orthantExponent T (toEuclideanOne r) = ∫ x, orthantKernel r x ∂ρ := by
  have hmap := map_toEuclideanOne_modifiedNonnegMeasure a ν T hdrift hlevy
  let _ : IsFiniteMeasure (modifiedNonnegMeasure a ν) := by
    constructor
    have hfin := (isFiniteMeasure_orthantMeasure T).measure_univ_lt_top
    rw [← hmap, Measure.map_apply continuous_toEuclideanOne.measurable MeasurableSet.univ,
      Set.preimage_univ] at hfin
    exact hfin
  let _ : IsFiniteMeasure ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    isFiniteMeasure_of_le (modifiedNonnegMeasure a ν) (by
      rw [modifiedNonnegMeasure]
      exact Measure.le_add_right (le_refl _))
  let _ : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (1 - Real.exp (-x))) :=
    isFiniteMeasure_of_le (modifiedNonnegMeasure a ν) (by
      rw [modifiedNonnegMeasure]
      exact Measure.le_add_left (le_refl _))
  have hInt (σ : Measure ℝ) [IsFiniteMeasure σ] : Integrable (orthantKernel r) σ :=
    Integrable.of_bound (continuous_orthantKernel r).aestronglyMeasurable (max r 1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (orthantKernel_nonneg hr x)]
        exact orthantKernel_le_max hr x)
  have hsupp : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]
    have h := T.levy_compl
    rw [hlevy, Measure.map_apply continuous_toEuclideanOne.measurable
      isClosed_nonnegOrthant.measurableSet.compl] at h
    have heq : toEuclideanOne ⁻¹' (nonnegOrthant 1)ᶜ = {x : ℝ | ¬0 ≤ x} := by
      ext x
      simp [toEuclideanOne_mem_nonnegOrthant]
    rwa [heq] at h
  rw [hρ, orthantExponent, hdrift, inner_toEuclideanOne, hlevy,
    integral_map continuous_toEuclideanOne.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-inner ℝ (toEuclideanOne r) x))
        (ν.map toEuclideanOne))]
  simp only [inner_toEuclideanOne]
  rw [modifiedNonnegMeasure, integral_add_measure (hInt _) (hInt _),
    integral_smul_measure, integral_dirac]
  simp only [ENNReal.coe_toReal, orthantKernel, le_refl, ↓reduceIte, smul_eq_mul]
  rw [mul_comm r (a : ℝ)]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-x)))
    (ENNReal.measurable_ofReal.comp (by fun_prop))
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hsupp] with x hx
  have hnonneg : 0 ≤ 1 - Real.exp (-x) := by
    rw [sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
  by_cases hx0 : x = 0
  · subst x
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hden : 1 - Real.exp (-x) ≠ 0 := ne_of_gt (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos)))
    simp only [not_le.mpr hxpos, ↓reduceIte]
    rw [expRatio_of_ne_zero hx0]
    field_simp

private lemma laplaceTransform_zero_finiteMeasure (σ : FiniteMeasure (EuclideanSpace ℝ (Fin 1))) :
    laplaceTransform (σ : Measure (EuclideanSpace ℝ (Fin 1))) 0 = (σ.mass : ℝ) := by
  rw [laplaceTransform]
  simp only [inner_zero_left, neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
    Measure.real]
  rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

private noncomputable def orthantNormalize (σ : FiniteMeasure (EuclideanSpace ℝ (Fin 1))) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  if _ : σ = 0 then ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ else σ.normalize

private lemma orthantNormalize_of_nonzero {σ : FiniteMeasure (EuclideanSpace ℝ (Fin 1))}
    (hσ : σ ≠ 0) : orthantNormalize σ = σ.normalize := by simp [orthantNormalize, hσ]

private lemma orthantNormalize_compl (σ : FiniteMeasure (EuclideanSpace ℝ (Fin 1)))
    (h : (σ : Measure (EuclideanSpace ℝ (Fin 1))) (nonnegOrthant 1)ᶜ = 0) :
    ((orthantNormalize σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1))) (nonnegOrthant 1)ᶜ = 0 := by
  by_cases hσ : σ = 0
  · simp only [orthantNormalize, hσ, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem (by simp [nonnegOrthant]) 1
  · rw [orthantNormalize_of_nonzero hσ, FiniteMeasure.toMeasure_normalize_eq_of_nonzero σ hσ,
      Measure.smul_apply, h, smul_zero]

private lemma laplaceTransform_normalize (σ : FiniteMeasure (EuclideanSpace ℝ (Fin 1)))
    (hσ : σ ≠ 0) (u : EuclideanSpace ℝ (Fin 1)) :
    laplaceTransform (σ.normalize : Measure (EuclideanSpace ℝ (Fin 1))) u =
      (σ.mass : ℝ)⁻¹ * laplaceTransform (σ : Measure (EuclideanSpace ℝ (Fin 1))) u := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero σ hσ, laplaceTransform, laplaceTransform,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]

private lemma tendsto_finiteMeasure_of_laplace
    {σ : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin 1))}
    {σ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin 1))}
    (hsupp : ∀ n, (σ n : Measure (EuclideanSpace ℝ (Fin 1))) (nonnegOrthant 1)ᶜ = 0)
    (hsupp₀ : (σ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (nonnegOrthant 1)ᶜ = 0)
    (h : ∀ u ∈ nonnegOrthant 1,
      Tendsto (fun n ↦ laplaceTransform (σ n : Measure (EuclideanSpace ℝ (Fin 1))) u) atTop
        (𝓝 (laplaceTransform (σ₀ : Measure (EuclideanSpace ℝ (Fin 1))) u))) :
    Tendsto σ atTop (𝓝 σ₀) := by
  have hmassR : Tendsto (fun n ↦ ((σ n).mass : ℝ)) atTop (𝓝 ((σ₀.mass : ℝ))) := by
    have h0 := h 0 (fun i ↦ by simp)
    simpa only [laplaceTransform_zero_finiteMeasure] using h0
  have hmass : Tendsto (fun n ↦ (σ n).mass) atTop (𝓝 σ₀.mass) :=
    NNReal.tendsto_coe.mp hmassR
  by_cases hzero : σ₀ = 0
  · subst σ₀
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa using hmass
  · rw [← FiniteMeasure.tendsto_normalize_iff_tendsto hzero]
    refine ⟨?_, hmass⟩
    have hnz : ∀ᶠ n in atTop, (σ n).mass ≠ 0 := by
      have hmem : {(0 : ℝ≥0)}ᶜ ∈ 𝓝 σ₀.mass :=
        isOpen_compl_singleton.mem_nhds ((σ₀.mass_nonzero_iff).mpr hzero)
      exact hmass hmem
    have hcustom : Tendsto (fun n ↦ orthantNormalize (σ n)) atTop
        (𝓝 (orthantNormalize σ₀)) := by
      apply (Kallenberg.weak_convergence_iff_laplace
        (fun n ↦ orthantNormalize (σ n)) (orthantNormalize σ₀)
        (fun n ↦ by rw [ae_iff]; exact orthantNormalize_compl (σ n) (hsupp n))
        (by rw [ae_iff]; exact orthantNormalize_compl σ₀ hsupp₀)).mpr
      intro u hu
      rw [orthantNormalize_of_nonzero hzero, laplaceTransform_normalize σ₀ hzero u]
      have hinv : Tendsto (fun n ↦ ((σ n).mass : ℝ)⁻¹) atTop (𝓝 ((σ₀.mass : ℝ)⁻¹)) := by
        have hmass0 : (σ₀.mass : ℝ) ≠ 0 := by
          exact_mod_cast (σ₀.mass_nonzero_iff).mpr hzero
        exact (continuousAt_inv₀ hmass0).tendsto.comp hmassR
      have hprod := hinv.mul (h u hu)
      apply hprod.congr'
      filter_upwards [hnz] with n hn
      have hn : σ n ≠ 0 := ((σ n).mass_nonzero_iff).mp hn
      rw [← laplaceTransform_normalize (σ n) hn u, ← orthantNormalize_of_nonzero hn]
    rw [← orthantNormalize_of_nonzero hzero]
    apply hcustom.congr'
    filter_upwards [hnz] with n hn
    exact orthantNormalize_of_nonzero (((σ n).mass_nonzero_iff).mp hn)

private lemma integral_map_toEuclideanOne (ρ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂ρ.map toEuclideanOne) = ∫ x, f (toEuclideanOne x) ∂ρ :=
  integral_map continuous_toEuclideanOne.measurable.aemeasurable hf.aestronglyMeasurable

private lemma tendsto_finiteMeasure_map_toEuclideanOne_iff {ρ : ℕ → FiniteMeasure ℝ}
    {ρ₀ : FiniteMeasure ℝ} :
    Tendsto (fun n ↦ (ρ n).map toEuclideanOne) atTop (𝓝 (ρ₀.map toEuclideanOne)) ↔
      Tendsto ρ atTop (𝓝 ρ₀) := by
  constructor
  · intro h
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
    intro f
    have hf := h (f.compContinuous ⟨fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0, by fun_prop⟩)
    simpa only [FiniteMeasure.toMeasure_map, integral_map_toEuclideanOne _ (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0))
        (f.continuous.comp (by fun_prop)),
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      toEuclideanOne_apply] using hf
  · intro h
    exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_toEuclideanOne

private lemma add_allOnes_mem_nonnegOrthant_one {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ nonnegOrthant 1) : u + allOnes 1 ∈ nonnegOrthant 1 := by
  rw [← toEuclideanOne_coordinate u, allOnes_one]
  have he : toEuclideanOne (u 0) + toEuclideanOne 1 = toEuclideanOne (u 0 + 1) := by
    ext i
    fin_cases i
    rfl
  rw [he, toEuclideanOne_mem_nonnegOrthant]
  have hui := hu 0
  change 0 ≤ u 0 at hui
  linarith

/-- [kallenberg2021], Lemma 7.8(ii): weak convergence on the nonnegative line is equivalent to
weak convergence of the modified finite measures, starting from the Laplace exponential formulas. -/
theorem tendsto_iff_modifiedNonnegMeasure_of {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    {T : ℕ → OrthantPair 1} {T₀ : OrthantPair 1}
    (hdrift : ∀ n, (T n).drift = toEuclideanOne (a n))
    (hlevy : ∀ n, (T n).levy = (ν n).map toEuclideanOne)
    (hsupp : ∀ n, ((μ n : Measure ℝ).map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0)
    (hT : ∀ n, ∀ u ∈ nonnegOrthant 1,
      laplaceTransform ((μ n : Measure ℝ).map toEuclideanOne) u = Real.exp (-orthantExponent (T n) u))
    (hdrift₀ : T₀.drift = toEuclideanOne a₀) (hlevy₀ : T₀.levy = ν₀.map toEuclideanOne)
    (hsupp₀ : ((μ₀ : Measure ℝ).map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0)
    (hT₀ : ∀ u ∈ nonnegOrthant 1,
      laplaceTransform ((μ₀ : Measure ℝ).map toEuclideanOne) u = Real.exp (-orthantExponent T₀ u))
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedNonnegMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedNonnegMeasure a₀ ν₀) :
    Tendsto μ atTop (𝓝 μ₀) ↔ Tendsto ρ atTop (𝓝 ρ₀) := by
  have hmap (n : ℕ) : (((ρ n).map toEuclideanOne : FiniteMeasure _) : Measure _) =
      orthantMeasure (T n) := by
    change (ρ n : Measure ℝ).map toEuclideanOne = orthantMeasure (T n)
    rw [hρ n, map_toEuclideanOne_modifiedNonnegMeasure (a n) (ν n) (T n) (hdrift n) (hlevy n)]
  have hmap₀ : ((ρ₀.map toEuclideanOne : FiniteMeasure _) : Measure _) = orthantMeasure T₀ := by
    change (ρ₀ : Measure ℝ).map toEuclideanOne = orthantMeasure T₀
    rw [hρ₀, map_toEuclideanOne_modifiedNonnegMeasure a₀ ν₀ T₀ hdrift₀ hlevy₀]
  have hμsupp : ∀ n, ∀ᵐ x ∂((μ n).map toEuclideanOne : Measure _), x ∈ nonnegOrthant 1 := by
    intro n
    rw [ProbabilityMeasure.toMeasure_map, ae_iff]
    exact hsupp n
  have hμsupp₀ : ∀ᵐ x ∂(μ₀.map toEuclideanOne : Measure _), x ∈ nonnegOrthant 1 := by
    rw [ProbabilityMeasure.toMeasure_map, ae_iff]
    exact hsupp₀
  constructor
  · intro hμ
    rw [← tendsto_finiteMeasure_map_toEuclideanOne_iff]
    apply tendsto_finiteMeasure_of_laplace
      (fun n ↦ by rw [hmap n]; exact orthantMeasure_compl (T n))
      (by rw [hmap₀]; exact orthantMeasure_compl T₀)
    intro u hu
    have hμmap : Tendsto (fun n ↦ (μ n).map toEuclideanOne) atTop (𝓝 (μ₀.map toEuclideanOne)) :=
      tendsto_map_toEuclideanOne_iff.mpr hμ
    have hμlap := (Kallenberg.weak_convergence_iff_laplace _ _ hμsupp hμsupp₀).mp hμmap u hu
    have hexp : Tendsto (fun n ↦ Real.exp (-orthantExponent (T n) u)) atTop
        (𝓝 (Real.exp (-orthantExponent T₀ u))) := by
      simpa only [ProbabilityMeasure.toMeasure_map, hT _ u hu, hT₀ u hu] using hμlap
    have hφ (v : EuclideanSpace ℝ (Fin 1)) (hv : v ∈ nonnegOrthant 1) :
        Tendsto (fun n ↦ orthantExponent (T n) v) atTop (𝓝 (orthantExponent T₀ v)) := by
      have hvlim := (Kallenberg.weak_convergence_iff_laplace _ _ hμsupp hμsupp₀).mp hμmap v hv
      have he : Tendsto (fun n ↦ Real.exp (-orthantExponent (T n) v)) atTop
          (𝓝 (Real.exp (-orthantExponent T₀ v))) := by
        simpa only [ProbabilityMeasure.toMeasure_map, hT _ v hv, hT₀ v hv] using hvlim
      have hl := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp he
      have hn : Tendsto (fun n ↦ -orthantExponent (T n) v) atTop
          (𝓝 (-orthantExponent T₀ v)) := by simpa [Function.comp_def] using hl
      simpa only [neg_neg] using hn.neg
    simp only [hmap, hmap₀]
    change Tendsto (fun n ↦ ∫ x, Real.exp (-inner ℝ u x) ∂orthantMeasure (T n)) atTop
      (𝓝 (∫ x, Real.exp (-inner ℝ u x) ∂orthantMeasure T₀))
    simp only [integral_exp_neg_inner_orthantMeasure _ hu]
    exact (hφ (u + allOnes 1) (add_allOnes_mem_nonnegOrthant_one hu)).sub (hφ u hu)
  · intro hρlim
    rw [← tendsto_map_toEuclideanOne_iff]
    apply (Kallenberg.weak_convergence_iff_laplace _ _ hμsupp hμsupp₀).mpr
    intro u hu
    have hr : 0 ≤ u 0 := hu 0
    have hφ : Tendsto (fun n ↦ orthantExponent (T n) u) atTop (𝓝 (orthantExponent T₀ u)) := by
      rw [← toEuclideanOne_coordinate u]
      have hInt := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρlim)
        (orthantKernelBCF (u 0) hr)
      have heq (n : ℕ) := orthantExponent_toEuclideanOne_eq_integral (T n) (a n) (ν n) (ρ n)
        (hdrift n) (hlevy n) (hρ n) hr
      have heq₀ := orthantExponent_toEuclideanOne_eq_integral T₀ a₀ ν₀ ρ₀ hdrift₀ hlevy₀ hρ₀ hr
      simpa only [heq, heq₀, orthantKernelBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        using hInt
    have he : Tendsto (fun n ↦ Real.exp (-orthantExponent (T n) u)) atTop
        (𝓝 (Real.exp (-orthantExponent T₀ u))) := (Real.continuous_exp.tendsto _).comp hφ.neg
    simpa only [ProbabilityMeasure.toMeasure_map, hT _ u hu, hT₀ u hu] using he

private lemma hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm' (f := slope Real.sinc 0) (a := fun x : ℝ ↦ |x| / 6) ?_ (by
    simpa using (((continuous_abs : Continuous fun x : ℝ ↦ |x|).tendsto 0).div_const 6).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h := Real.abs_sub_sin_le x
  have hx0 : x ≠ 0 := hx
  have hid : slope Real.sinc 0 x = (Real.sin x - x) / x ^ 2 := by
    rw [slope_def_field, Real.sinc_of_ne_zero hx, Real.sinc_zero]
    field_simp [hx0]
    ring
  rw [Real.norm_eq_abs, hid, abs_div, abs_pow]
  calc
    |Real.sin x - x| / |x| ^ 2 ≤ (|x| ^ 3 / 6) / |x| ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [abs_sub_comm]
      exact h
    _ = |x| / 6 := by
      field_simp [abs_pos.mpr hx]

private lemma differentiable_sinc : Differentiable ℝ Real.sinc := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_sinc_zero.differentiableAt
  · rw [Real.sinc_eq_dslope, differentiableAt_dslope_of_ne hx]
    fun_prop

private lemma continuous_dslope_sinc : Continuous (dslope Real.sinc 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr (differentiable_sinc 0)
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_sinc.continuousAt

private noncomputable def modifiedKernelRe (r x : ℝ) : ℝ :=
  -(r ^ 2 / 2) * Real.sinc (r * x / 2) ^ 2 * (1 + x ^ 2)

private noncomputable def modifiedKernelIm (r x : ℝ) : ℝ :=
  r ^ 2 * dslope Real.sinc 0 (r * x) + r * Real.sinc (r * x) * x

private noncomputable def modifiedKernel (r x : ℝ) : ℂ :=
  (modifiedKernelRe r x : ℂ) + (modifiedKernelIm r x : ℂ) * I

private lemma continuous_modifiedKernelRe (r : ℝ) : Continuous (modifiedKernelRe r) := by
  unfold modifiedKernelRe
  fun_prop

private lemma continuous_modifiedKernelIm (r : ℝ) : Continuous (modifiedKernelIm r) := by
  unfold modifiedKernelIm
  exact (continuous_const.mul (continuous_dslope_sinc.comp (by fun_prop))).add
    ((continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).mul continuous_id)

private lemma continuous_modifiedKernel (r : ℝ) : Continuous (modifiedKernel r) := by
  unfold modifiedKernel
  exact (Complex.continuous_ofReal.comp (continuous_modifiedKernelRe r)).add
    ((Complex.continuous_ofReal.comp (continuous_modifiedKernelIm r)).mul continuous_const)

private lemma modifiedKernelRe_zero (r : ℝ) : modifiedKernelRe r 0 = -(r ^ 2 / 2) := by
  simp [modifiedKernelRe]

private lemma modifiedKernelIm_zero (r : ℝ) : modifiedKernelIm r 0 = 0 := by
  simp [modifiedKernelIm, hasDerivAt_sinc_zero.deriv]

private lemma modifiedKernel_zero (r : ℝ) :
    modifiedKernel r 0 = -((r ^ 2 / 2 : ℝ) : ℂ) := by
  simp [modifiedKernel, modifiedKernelRe_zero, modifiedKernelIm_zero]

private lemma toReal_ofReal_sq_div (x : ℝ) :
    (ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))).toReal = x ^ 2 / (1 + x ^ 2) :=
  ENNReal.toReal_ofReal (by positivity)

private lemma modifiedKernelRe_of_ne_zero {r x : ℝ} (hx : x ≠ 0) :
    modifiedKernelRe r x = (Real.cos (r * x) - 1) * (1 + x ^ 2) / x ^ 2 := by
  by_cases hr : r = 0
  · subst r
    simp [modifiedKernelRe]
  · have hz : r * x / 2 ≠ 0 := div_ne_zero (mul_ne_zero hr hx) (by norm_num)
    rw [modifiedKernelRe, Real.sinc_of_ne_zero hz]
    have hcos : Real.cos (r * x) - 1 = -2 * Real.sin (r * x / 2) ^ 2 := by
      have htwo := Real.cos_two_mul (r * x / 2)
      have hsq := Real.sin_sq_add_cos_sq (r * x / 2)
      calc
        Real.cos (r * x) - 1 = Real.cos (2 * (r * x / 2)) - 1 := by congr 2; ring
        _ = -2 * Real.sin (r * x / 2) ^ 2 := by nlinarith
    rw [hcos]
    field_simp

private lemma modifiedKernelIm_of_ne_zero {r x : ℝ} (hx : x ≠ 0) :
    modifiedKernelIm r x =
      (Real.sin (r * x) - r * x / (1 + x ^ 2)) * (1 + x ^ 2) / x ^ 2 := by
  by_cases hr : r = 0
  · subst r
    simp [modifiedKernelIm]
  · have hz : r * x ≠ 0 := mul_ne_zero hr hx
    rw [modifiedKernelIm, dslope_of_ne _ hz, slope_def_field, Real.sinc_zero]
    have hs : Real.sin (r * x) = r * x * Real.sinc (r * x) := by
      rw [Real.sinc_of_ne_zero hz]
      field_simp
    rw [hs]
    field_simp [hx, hz]
    ring

private lemma abs_dslope_sinc_le_two (z : ℝ) : |dslope Real.sinc 0 z| ≤ 2 := by
  by_cases hz : z = 0
  · subst z
    simp [hasDerivAt_sinc_zero.deriv]
  · rw [dslope_of_ne _ hz, slope_def_field, Real.sinc_zero, Real.sinc_of_ne_zero hz]
    have hid : (Real.sin z / z - 1) / (z - 0) = (Real.sin z - z) / z ^ 2 := by
      field_simp [hz]
      ring
    rw [hid, abs_div, abs_pow]
    by_cases hz1 : |z| ≤ 1
    · have h := Real.abs_sub_sin_le z
      calc
        |Real.sin z - z| / |z| ^ 2 ≤ (|z| ^ 3 / 6) / |z| ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          rw [abs_sub_comm]
          exact h
        _ = |z| / 6 := by field_simp [abs_pos.mpr hz]
        _ ≤ 2 := by linarith
    · have hz1' : 1 < |z| := lt_of_not_ge hz1
      have hnum : |Real.sin z - z| ≤ 2 * |z| := by
        calc
          |Real.sin z - z| ≤ |Real.sin z| + |z| := abs_sub _ _
          _ ≤ 1 + |z| := add_le_add (Real.abs_sin_le_one z) (le_refl |z|)
          _ ≤ 2 * |z| := by linarith
      calc
        |Real.sin z - z| / |z| ^ 2 ≤ (2 * |z|) / |z| ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 2 / |z| := by
          field_simp [abs_pos.mpr hz]
        _ ≤ 2 := by
          rw [div_le_iff₀ (abs_pos.mpr hz)]
          nlinarith

private lemma abs_modifiedKernelRe_le (r x : ℝ) : |modifiedKernelRe r x| ≤ r ^ 2 + 4 := by
  by_cases hx0 : x = 0
  · subst x
    rw [modifiedKernelRe_zero]
    simp only [abs_neg, abs_div, abs_of_nonneg (sq_nonneg r)]
    nlinarith [sq_nonneg r]
  · by_cases hx : |x| ≤ 1
    · have hs := Real.abs_sinc_le_one (r * x / 2)
      have hs2 : Real.sinc (r * x / 2) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hs
      have hx2 : 1 + x ^ 2 ≤ 2 := by
        have hx' := abs_le.mp hx
        nlinarith
      rw [modifiedKernelRe]
      simp only [abs_mul, abs_neg, abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),
        abs_of_nonneg (sq_nonneg r),
        abs_of_nonneg (sq_nonneg (Real.sinc (r * x / 2))),
        abs_of_nonneg (show 0 ≤ 1 + x ^ 2 by positivity)]
      calc
        r ^ 2 / 2 * Real.sinc (r * x / 2) ^ 2 * (1 + x ^ 2) ≤ r ^ 2 / 2 * 1 * 2 := by
          gcongr
        _ = r ^ 2 := by ring
        _ ≤ r ^ 2 + 4 := by nlinarith [sq_nonneg r]
    · have hx1 : 1 < |x| := lt_of_not_ge hx
      have hx2 : 1 ≤ x ^ 2 := by
        have hx' : 1 < |x| ^ 2 := by nlinarith [abs_nonneg x]
        simpa only [one_pow, sq_abs] using hx'.le
      have hcos : |Real.cos (r * x) - 1| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (r * x), Real.cos_le_one (r * x)]
      have hratio : (1 + x ^ 2) / x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < x ^ 2)]
        nlinarith
      rw [modifiedKernelRe_of_ne_zero hx0, abs_div, abs_mul,
        abs_of_nonneg (show 0 ≤ 1 + x ^ 2 by positivity), abs_of_nonneg (sq_nonneg x)]
      calc
        |Real.cos (r * x) - 1| * (1 + x ^ 2) / x ^ 2 =
            |Real.cos (r * x) - 1| * ((1 + x ^ 2) / x ^ 2) := by ring
        _ ≤ 2 * 2 := mul_le_mul hcos hratio (by positivity) (by norm_num)
        _ ≤ r ^ 2 + 4 := by nlinarith [sq_nonneg r]

private lemma abs_mul_sinc_mul_le_one (r x : ℝ) : |r * Real.sinc (r * x) * x| ≤ 1 := by
  by_cases hx : r * x = 0
  · rcases mul_eq_zero.mp hx with hr | hx'
    · subst r
      simp
    · subst x
      simp
  · have heq : r * Real.sinc (r * x) * x = Real.sin (r * x) := by
      rw [Real.sinc_of_ne_zero hx]
      have hr : r ≠ 0 := fun hr ↦ hx (by rw [hr, zero_mul])
      have hx0 : x ≠ 0 := fun hx0 ↦ hx (by rw [hx0, mul_zero])
      field_simp [hr, hx0]
    rw [heq]
    exact Real.abs_sin_le_one _

private lemma abs_modifiedKernelIm_le (r x : ℝ) : |modifiedKernelIm r x| ≤ 2 * r ^ 2 + 1 := by
  rw [modifiedKernelIm]
  calc
    |r ^ 2 * dslope Real.sinc 0 (r * x) + r * Real.sinc (r * x) * x| ≤
        |r ^ 2 * dslope Real.sinc 0 (r * x)| + |r * Real.sinc (r * x) * x| := abs_add_le _ _
    _ = r ^ 2 * |dslope Real.sinc 0 (r * x)| + |r * Real.sinc (r * x) * x| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    _ ≤ r ^ 2 * 2 + 1 := add_le_add
      (mul_le_mul_of_nonneg_left (abs_dslope_sinc_le_two _) (sq_nonneg r))
      (abs_mul_sinc_mul_le_one r x)
    _ = 2 * r ^ 2 + 1 := by ring

private lemma norm_modifiedKernel_le (r x : ℝ) : ‖modifiedKernel r x‖ ≤ 3 * r ^ 2 + 5 := by
  calc
    ‖modifiedKernel r x‖ ≤ |(modifiedKernel r x).re| + |(modifiedKernel r x).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |modifiedKernelRe r x| + |modifiedKernelIm r x| := by simp [modifiedKernel]
    _ ≤ (r ^ 2 + 4) + (2 * r ^ 2 + 1) :=
      add_le_add (abs_modifiedKernelRe_le r x) (abs_modifiedKernelIm_le r x)
    _ = 3 * r ^ 2 + 5 := by ring

private noncomputable def modifiedKernelBCF (r : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (modifiedKernel r) (continuous_modifiedKernel r)
    (3 * r ^ 2 + 5) fun x ↦ norm_modifiedKernel_le r x

private lemma norm_toEuclideanOne (x : ℝ) : ‖toEuclideanOne x‖ = |x| := by
  simp [toEuclideanOne, PiLp.norm_single, Real.norm_eq_abs]

private lemma toEuclideanOne_eq_zero_iff {x : ℝ} : toEuclideanOne x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
    simpa only [toEuclideanOne_apply, PiLp.zero_apply] using hc
  · rintro rfl
    exact toEuclideanOne_zero

private lemma levyExponent_toEuclideanOne_eq_modified (T : LevyTriple 1)
    (a : ℝ≥0) (b : ℝ) (ν : Measure ℝ) (ρ : FiniteMeasure ℝ)
    (hcov : T.cov = fun _ _ ↦ (a : ℝ)) (hdrift : T.drift = toEuclideanOne b)
    (hlevy : T.levy = ν.map toEuclideanOne)
    (hρ : (ρ : Measure ℝ) = modifiedMeasure a ν) (r : ℝ) :
    levyExponent T (toEuclideanOne r) =
      ((r * modifiedDrift b ν : ℝ) : ℂ) * I + ∫ x, modifiedKernel r x ∂ρ := by
  let g : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2) - Set.indicator {x : ℝ | |x| ≤ 1} id x
  let dens : ℝ → ℂ := fun x ↦ (x ^ 2 / (1 + x ^ 2) : ℝ) • modifiedKernel r x
  let corr : ℝ → ℂ := fun x ↦ ((r : ℂ) * I) * (g x : ℂ)
  have hrel (x : ℝ) (hx : x ≠ 0) : levyKernel (toEuclideanOne r) (toEuclideanOne x) =
      corr x + dens x := by
    unfold levyKernel
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, inner_toEuclideanOne,
      norm_toEuclideanOne]
    rw [Complex.exp_ofReal_mul_I]
    apply Complex.ext <;>
      simp only [corr, dens, g, modifiedKernel, modifiedKernelRe_of_ne_zero hx,
        modifiedKernelIm_of_ne_zero hx, Complex.real_smul, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] <;>
      split_ifs <;>
      push_cast <;> field_simp [hx] <;>
      simp_all <;> ring
  have hzero : ν {0} = 0 := by
    have hz := T.isLevyMeasure.zero
    rw [hlevy, Measure.map_apply continuous_toEuclideanOne.measurable
      (measurableSet_singleton 0)] at hz
    have heq : toEuclideanOne ⁻¹' {0} = {0} := by
      ext x
      simp [toEuclideanOne_eq_zero_iff]
    rwa [heq] at hz
  have hne : ∀ᵐ x ∂ν, x ≠ 0 := by
    rw [ae_iff]
    have heq : {x : ℝ | ¬x ≠ 0} = {0} := by
      ext x
      simp
    rw [heq]
    exact hzero
  have horigE := integrable_levyKernel T (toEuclideanOne r)
  rw [hlevy] at horigE
  have horig : Integrable (fun x ↦ levyKernel (toEuclideanOne r) (toEuclideanOne x)) ν := by
    have hi := (integrable_map_measure horigE.aestronglyMeasurable
      continuous_toEuclideanOne.measurable.aemeasurable).mp horigE
    simpa only [Function.comp_def] using hi
  let _ : IsFiniteMeasure (modifiedMeasure a ν) := by
    rw [← hρ]
    exact ρ.prop
  let _ : IsFiniteMeasure ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    isFiniteMeasure_of_le (modifiedMeasure a ν) (by
      rw [modifiedMeasure]
      exact Measure.le_add_right (le_refl _))
  let _ : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) :=
    isFiniteMeasure_of_le (modifiedMeasure a ν) (by
      rw [modifiedMeasure]
      exact Measure.le_add_left (le_refl _))
  have hK : Integrable (modifiedKernel r)
      (ν.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) :=
    Integrable.of_bound (continuous_modifiedKernel r).aestronglyMeasurable (3 * r ^ 2 + 5)
      (ae_of_all _ fun x ↦ norm_modifiedKernel_le r x)
  have hdens : Integrable dens ν := by
    let f : ℝ → ℝ≥0 := fun x ↦ ⟨x ^ 2 / (1 + x ^ 2), by positivity⟩
    have hK' : Integrable (modifiedKernel r) (ν.withDensity fun x ↦ (f x : ℝ≥0∞)) := by
      have hf : (fun x ↦ (f x : ℝ≥0∞)) =
          (fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) := by
        funext x
        exact (ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ x ^ 2 / (1 + x ^ 2))).symm
      rw [hf]
      exact hK
    have hd := (integrable_withDensity_iff_integrable_smul
      (f := f) (by fun_prop : Measurable f)).mp hK'
    apply hd.congr
    filter_upwards with x
    rw [NNReal.smul_def]
    rfl
  have hcorr : Integrable corr ν := by
    have hs := horig.sub hdens
    apply hs.congr
    filter_upwards [hne] with x hx
    change levyKernel (toEuclideanOne r) (toEuclideanOne x) - dens x = corr x
    rw [hrel x hx]
    simp only [add_sub_cancel_right]
  have hInt : (∫ x, levyKernel (toEuclideanOne r) (toEuclideanOne x) ∂ν) =
      ((r : ℂ) * I) * (∫ x, (g x : ℂ) ∂ν) + ∫ x, dens x ∂ν := by
    calc
      _ = ∫ x, (corr x + dens x) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hne] with x hx
        exact hrel x hx
      _ = (∫ x, corr x ∂ν) + ∫ x, dens x ∂ν := integral_add hcorr hdens
      _ = ((r : ℂ) * I) * (∫ x, (g x : ℂ) ∂ν) + ∫ x, dens x ∂ν := by
        rw [integral_const_mul]
  have hL : levyExponent T (toEuclideanOne r) =
      ((r * b : ℝ) : ℂ) * I - (((a : ℝ) * r ^ 2 / 2 : ℝ) : ℂ) +
        ∫ x, levyKernel (toEuclideanOne r) (toEuclideanOne x) ∂ν := by
    rw [levyExponent, hdrift, hcov, hlevy]
    change _ + (∫ x, levyKernel (toEuclideanOne r) x ∂ν.map toEuclideanOne) = _
    rw [integral_map continuous_toEuclideanOne.measurable.aemeasurable
      (measurable_levyKernel_left (toEuclideanOne r)).aestronglyMeasurable]
    simp [inner_toEuclideanOne]
    change (r : ℂ) * (a : ℂ) * (r : ℂ) = (a : ℂ) * (r : ℂ) ^ 2
    ring
  have hR : ((r * modifiedDrift b ν : ℝ) : ℂ) * I + ∫ x, modifiedKernel r x ∂ρ =
      ((r * b : ℝ) : ℂ) * I + ((r : ℂ) * I) * (∫ x, (g x : ℂ) ∂ν) -
        (((a : ℝ) * r ^ 2 / 2 : ℝ) : ℂ) + ∫ x, dens x ∂ν := by
    rw [hρ, modifiedMeasure, integral_add_measure
      (Integrable.of_bound (continuous_modifiedKernel r).aestronglyMeasurable (3 * r ^ 2 + 5)
        (ae_of_all _ fun x ↦ norm_modifiedKernel_le r x))
      (Integrable.of_bound (continuous_modifiedKernel r).aestronglyMeasurable (3 * r ^ 2 + 5)
        (ae_of_all _ fun x ↦ norm_modifiedKernel_le r x)),
      integral_smul_measure, integral_dirac,
      integral_withDensity_eq_integral_toReal_smul
        (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2)))
        (ENNReal.measurable_ofReal.comp (by fun_prop))
        (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.coe_toReal, modifiedKernel_zero, toReal_ofReal_sq_div]
    dsimp [dens, g, modifiedDrift]
    rw [integral_complex_ofReal]
    push_cast
    ring
  rw [hL, hR, hInt]
  ring

private lemma tendsto_of_modifiedCharacteristics_of {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {b : ℕ → ℝ} {b₀ : ℝ}
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} {T : ℕ → LevyTriple 1} {T₀ : LevyTriple 1}
    (hcov : ∀ n, (T n).cov = fun _ _ ↦ (a n : ℝ)) (hdrift : ∀ n, (T n).drift = toEuclideanOne (b n))
    (hlevy : ∀ n, (T n).levy = (ν n).map toEuclideanOne)
    (hT : ∀ n u, charFun ((μ n : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent (T n) u))
    (hcov₀ : T₀.cov = fun _ _ ↦ (a₀ : ℝ)) (hdrift₀ : T₀.drift = toEuclideanOne b₀)
    (hlevy₀ : T₀.levy = ν₀.map toEuclideanOne)
    (hT₀ : ∀ u, charFun ((μ₀ : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent T₀ u))
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedMeasure a₀ ν₀)
    (hc : Tendsto (fun n ↦ modifiedDrift (b n) (ν n)) atTop (𝓝 (modifiedDrift b₀ ν₀)))
    (hρlim : Tendsto ρ atTop (𝓝 ρ₀)) : Tendsto μ atTop (𝓝 μ₀) := by
  rw [← tendsto_map_toEuclideanOne_iff]
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  have hφ : Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u)) := by
    rw [← toEuclideanOne_coordinate u]
    have hInt := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto (𝕜 := ℂ)).mp hρlim
      (modifiedKernelBCF (u 0))
    have hcC : Tendsto (fun n ↦ ((u 0 * modifiedDrift (b n) (ν n) : ℝ) : ℂ) * I) atTop
        (𝓝 (((u 0 * modifiedDrift b₀ ν₀ : ℝ) : ℂ) * I)) := by
      exact ((Complex.continuous_ofReal.tendsto _).comp (hc.const_mul (u 0))).mul_const I
    have heq (n : ℕ) := levyExponent_toEuclideanOne_eq_modified (T n) (a n) (b n) (ν n) (ρ n)
      (hcov n) (hdrift n) (hlevy n) (hρ n) (u 0)
    have heq₀ := levyExponent_toEuclideanOne_eq_modified T₀ a₀ b₀ ν₀ ρ₀ hcov₀ hdrift₀ hlevy₀ hρ₀
      (u 0)
    simpa only [heq, heq₀, modifiedKernelBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      using hcC.add hInt
  have he := (Complex.continuous_exp.tendsto _).comp hφ
  simpa only [ProbabilityMeasure.toMeasure_map, Function.comp_def, hT _ u, hT₀ u] using he

/-! ### Auxiliary lemmas on the real line for the modified characteristics -/

private lemma norm_euclideanOne_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have h := norm_toEuclideanOne (u 0)
  rw [toEuclideanOne_coordinate u] at h
  exact h

private lemma map_toEuclideanOne_norm_eq {ν : Measure ℝ} {R : ℝ} :
    (ν.map toEuclideanOne) {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ = R} = ν {x : ℝ | |x| = R} := by
  rw [Measure.map_apply continuous_toEuclideanOne.measurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  congr 1
  ext x
  simp [norm_toEuclideanOne]

private lemma map_toEuclideanOne_norm_gt {ν : Measure ℝ} {R : ℝ} :
    (ν.map toEuclideanOne) {u : EuclideanSpace ℝ (Fin 1) | R < ‖u‖} = ν {x : ℝ | R < |x|} := by
  rw [Measure.map_apply continuous_toEuclideanOne.measurable
    (isOpen_lt continuous_const continuous_norm).measurableSet]
  congr 1
  ext x
  simp [norm_toEuclideanOne]

private lemma map_toEuclideanOne_norm_le {ν : Measure ℝ} {R : ℝ} :
    (ν.map toEuclideanOne) {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ R} = ν {x : ℝ | |x| ≤ R} := by
  rw [Measure.map_apply continuous_toEuclideanOne.measurable
    (isClosed_le continuous_norm continuous_const).measurableSet]
  congr 1
  ext x
  simp [norm_toEuclideanOne]

private lemma map_sphere_eq_zero {ν : Measure ℝ} {h : ℝ}
    (hsphere : (ν.map toEuclideanOne) {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ = h} = 0) :
    ν {x : ℝ | |x| = h} = 0 := by
  rwa [map_toEuclideanOne_norm_eq] at hsphere

private lemma isLevyMeasure_of_map_toEuclideanOne {ν : Measure ℝ}
    (hν : (ν.map toEuclideanOne).IsLevyMeasure) : ν.IsLevyMeasure := by
  refine ⟨?_, ?_⟩
  · have hz : (ν.map toEuclideanOne) {0} = 0 := hν.zero
    rw [Measure.map_apply continuous_toEuclideanOne.measurable (measurableSet_singleton 0)] at hz
    have heq : toEuclideanOne ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
      ext x
      simp [toEuclideanOne_eq_zero_iff]
    rwa [heq] at hz
  · have h := hν.lintegral_lt_top
    have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ min (‖u‖ₑ ^ 2) 1) := by
      have h1 : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ₑ) := by
        have h0 : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal ‖u‖) :=
          ENNReal.measurable_ofReal.comp
            (continuous_norm (E := EuclideanSpace ℝ (Fin 1))).measurable
        simpa only [ofReal_norm] using h0
      exact (h1.pow_const 2).min measurable_const
    rw [lintegral_map hmeas continuous_toEuclideanOne.measurable] at h
    have heq : (fun x : ℝ ↦ min (‖toEuclideanOne x‖ₑ ^ 2) 1) =
        (fun x : ℝ ↦ min (‖x‖ₑ ^ 2) 1) := by
      funext x
      have hnorm : ‖toEuclideanOne x‖ = ‖x‖ := by rw [norm_toEuclideanOne, Real.norm_eq_abs]
      rw [← ofReal_norm, ← ofReal_norm, hnorm]
    rwa [heq] at h

private lemma exists_radius_not_mem_sphere {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ν {x | ‖x‖ = h} = 0 := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite hν
  have hcount : Set.Countable {r : ℝ | 0 < ν {x | ‖x‖ = r}} :=
    Measure.countable_meas_level_set_pos
      (μ := ν) (g := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) continuous_norm.measurable
  have hnotcount : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    norm_num
  by_contra hno
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {r : ℝ | 0 < ν {x | ‖x‖ = r}} := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hne : ν {x | ‖x‖ = r} ≠ 0 := fun h0 => hno ⟨r, hr0, hr1, h0⟩
    exact lt_of_le_of_ne zero_le (Ne.symm hne)
  exact hnotcount (hcount.mono hsub)

private lemma measure_abs_ge_lt_top {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {r : ℝ} (hr : 0 < r) : ν {x : ℝ | r ≤ |x|} < ∞ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (r ^ 2) 1)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (lt_min (pow_pos hr 2) zero_lt_one)
  have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem_meas : MeasurableSet {x : ℝ | r ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hle : ∀ x ∈ {x : ℝ | r ≤ |x|}, c ≤ min (‖x‖ₑ ^ 2) 1 := by
    intro x hx
    have h1 : min (‖x‖ₑ ^ 2) 1 = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_min]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx' : r ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using hx
    exact min_le_min (pow_le_pow_left₀ hr.le hx' 2) le_rfl
  have h1 : c * ν {x : ℝ | r ≤ |x|} = ∫⁻ x in {x : ℝ | r ≤ |x|}, c ∂ν := by
    rw [setLIntegral_const, mul_comm]
  have h2 : c * ν {x : ℝ | r ≤ |x|} < ∞ := by
    calc c * ν {x : ℝ | r ≤ |x|} = ∫⁻ x in {x : ℝ | r ≤ |x|}, c ∂ν := h1
      _ ≤ ∫⁻ x in {x : ℝ | r ≤ |x|}, min (‖x‖ₑ ^ 2) 1 ∂ν :=
            setLIntegral_mono' hmem_meas hle
      _ ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hν.lintegral_lt_top
  rcases ENNReal.mul_lt_top_iff.mp h2 with ⟨_, hfin⟩ | hc0 | hν0
  · exact hfin
  · exact (hc_pos.ne' hc0).elim
  · simp [hν0]

private lemma integrable_of_bound_and_zero_near_zero {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {g : ℝ → ℝ} (hmeas : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hzero : ∀ᶠ x in 𝓝 0, g x = 0) : Integrable g ν := by
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.mp hzero
  have hmeas_set : MeasurableSet {x : ℝ | r ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hfin : ν {x : ℝ | r ≤ |x|} < ∞ := measure_abs_ge_lt_top hν hr
  have hg_eq : g = {x : ℝ | r ≤ |x|}.indicator g := by
    funext x
    by_cases hx : r ≤ |x|
    · rw [Set.indicator_of_mem (a := x) hx]
    · rw [Set.indicator_of_notMem (a := x) hx]
      have hx' : |x| < r := lt_of_not_ge hx
      have hmem : x ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact hx'
      exact hrg hmem
  rw [hg_eq]
  let _ : IsFiniteMeasure (ν.restrict {x : ℝ | r ≤ |x|}) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  refine (integrable_indicator_iff hmeas_set).mpr ?_
  exact Integrable.of_bound hmeas.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

private lemma integrable_min_abs_sq_one {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    Integrable (fun x : ℝ => min (|x| ^ 2) 1) ν := by
  refine ⟨?_, ?_⟩
  · exact (by fun_prop : Continuous fun x : ℝ => min (|x| ^ 2) 1).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    have h_eq : (fun x : ℝ => ‖min (|x| ^ 2) 1‖ₑ) = fun x : ℝ => min (‖x‖ₑ ^ 2) 1 := by
      ext x
      rw [Real.enorm_eq_ofReal (le_min (sq_nonneg _) zero_le_one)]
      rw [ENNReal.ofReal_min, ENNReal.ofReal_pow (abs_nonneg x) 2, ← ofReal_norm]
      simp [Real.norm_eq_abs]
    rw [h_eq]
    exact hν.lintegral_lt_top

private lemma integrable_of_abs_le_mul_min {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {g : ℝ → ℝ} (hmeas : Measurable g) {C : ℝ}
    (hbound : ∀ x, |g x| ≤ C * min (|x| ^ 2) 1) : Integrable g ν := by
  refine (integrable_min_abs_sq_one hν).const_mul C |>.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hbound x

private lemma integrable_sq_indicator_abs_le {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {h : ℝ} (hh : h ≤ 1) :
    Integrable (fun x : ℝ => x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ν := by
  have hmeas : Measurable (fun x : ℝ =>
      x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
    refine (measurable_id.pow_const 2).mul ?_
    exact measurable_const.indicator (measurableSet_le continuous_abs.measurable measurable_const)
  refine (integrable_min_abs_sq_one hν).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : |x| ≤ h
  · rw [Set.indicator_of_mem (a := x) hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
      ← sq_abs, min_eq_left (pow_le_one₀ (abs_nonneg x) (hx.trans hh))]
  · rw [Set.indicator_of_notMem (a := x) hx, mul_zero, Real.norm_eq_abs, abs_zero]
    exact le_min (sq_nonneg _) zero_le_one

private lemma isLevyMeasure_sigmaFinite_real {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    SigmaFinite ν := by
  let S : Set (Set ℝ) := insert {0} (Set.range fun n : ℕ => {x : ℝ | 1 / ((n : ℝ) + 1) < |x|})
  refine Measure.sigmaFinite_of_countable (S := S) ?_ ?_ ?_
  · exact (Set.countable_range _).insert _
  · intro s hs
    rw [Set.mem_insert_iff] at hs
    rcases hs with rfl | ⟨n, rfl⟩
    · rw [hν.zero]
      exact ENNReal.zero_lt_top
    · have hfin : ν {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x|} < ∞ :=
        measure_abs_ge_lt_top hν (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      refine lt_of_le_of_lt (measure_mono ?_) hfin
      intro x hx
      simp only [Set.mem_ofPred_eq]
      exact le_of_lt (by simpa using hx)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · refine ⟨{0}, ?_, ?_⟩
      · exact Set.mem_insert _ _
      · simpa using hx
    · have hxpos : 0 < |x| := abs_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
      refine ⟨{x : ℝ | 1 / ((N : ℝ) + 1) < |x|}, ?_, ?_⟩
      · rw [Set.mem_insert_iff]
        exact Or.inr ⟨N, rfl⟩
      · have h1 : (1 : ℝ) < (N : ℝ) * |x| := by
          have := (div_lt_iff₀ hxpos).mp hN
          linarith
        have h2 : (1 : ℝ) < |x| * ((N : ℝ) + 1) := by nlinarith [h1, hxpos]
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr h2

private lemma exists_abs_gt_lt_of_isLevyMeasure {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {b : ℝ≥0∞} (hb : 0 < b) : ∃ R : ℝ, 0 < R ∧ ν {x : ℝ | R < |x|} < b := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite_real hν
  let s : ℕ → Set ℝ := fun n => {x : ℝ | (1 + n : ℝ) < |x|}
  have hs_meas : ∀ n, NullMeasurableSet (s n) ν := fun n =>
    (isOpen_lt continuous_const continuous_abs).measurableSet.nullMeasurableSet
  have hs_anti : Antitone s := by
    intro m n hmn x hx
    simp only [s, Set.mem_ofPred_eq] at hx ⊢
    have h1 : (1 + m : ℝ) ≤ 1 + n := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    exact lt_of_le_of_lt h1 hx
  have hs_inter : (⋂ n, s n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by linarith⟩
  have hs_fin : ∃ n, ν (s n) ≠ ∞ := by
    refine ⟨0, ?_⟩
    have hfin : ν {x : ℝ | (1 : ℝ) ≤ |x|} < ∞ :=
      measure_abs_ge_lt_top hν (by norm_num : (0 : ℝ) < 1)
    have hsub : ν (s 0) ≤ ν {x : ℝ | (1 : ℝ) ≤ |x|} := by
      apply measure_mono
      intro x hx
      simp only [s, Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt (by simpa using hx)
    exact (lt_of_le_of_lt hsub hfin).ne
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := s) hs_meas hs_anti hs_fin
  have h0 : ν (⋂ n, s n) = 0 := by rw [hs_inter]; exact measure_empty
  rw [h0] at htend
  have hev : ∀ᶠ n : ℕ in atTop, ν (s n) < b := by
    have hmem : Set.Iio b ∈ 𝓝 (0 : ℝ≥0∞) := isOpen_Iio.mem_nhds hb
    exact htend.eventually hmem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 + N, by positivity, ?_⟩
  refine lt_of_le_of_lt ?_ (hN N le_rfl)
  apply measure_mono
  intro x hx
  simp only [s, Set.mem_ofPred_eq] at hx ⊢
  have hx' : (1 + (N : ℝ)) < |x| := by simpa using hx
  exact hx'

private lemma exists_abs_eq_zero_below {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {r : ℝ} (hr : 0 < r) : ∃ a : ℝ, 0 < a ∧ a < r ∧ ν {x : ℝ | |x| = a} = 0 := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite_real hν
  have hcount : Set.Countable {a : ℝ | 0 < ν {x : ℝ | |x| = a}} :=
    Measure.countable_meas_level_set_pos (μ := ν) (g := fun x : ℝ => |x|) continuous_abs.measurable
  have hnotcount : ¬ (Set.Ioo (0 : ℝ) r).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  by_contra hno
  have hsub : Set.Ioo (0 : ℝ) r ⊆ {a : ℝ | 0 < ν {x : ℝ | |x| = a}} := by
    intro a ha
    obtain ⟨ha0, har⟩ := ha
    have hne : ν {x : ℝ | |x| = a} ≠ 0 := fun h0 => hno ⟨a, ha0, har, h0⟩
    exact lt_of_le_of_ne zero_le (Ne.symm hne)
  exact hnotcount (hcount.mono hsub)

private lemma exists_abs_eq_zero_between {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {l u : ℝ} (hlu : l < u) : ∃ a : ℝ, l < a ∧ a < u ∧ ν {x : ℝ | |x| = a} = 0 := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite_real hν
  have hcount : Set.Countable {a : ℝ | 0 < ν {x : ℝ | |x| = a}} :=
    Measure.countable_meas_level_set_pos (μ := ν) (g := fun x : ℝ => |x|) continuous_abs.measurable
  have hnotcount : ¬ (Set.Ioo l u).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  by_contra hno
  have hsub : Set.Ioo l u ⊆ {a : ℝ | 0 < ν {x : ℝ | |x| = a}} := by
    intro a ha
    obtain ⟨ha0, har⟩ := ha
    have hne : ν {x : ℝ | |x| = a} ≠ 0 := fun h0 => hno ⟨a, ha0, har, h0⟩
    exact lt_of_le_of_ne zero_le (Ne.symm hne)
  exact hnotcount (hcount.mono hsub)

private lemma exists_one_div_succ_lt {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ k ≥ N, 1 / (k + 1 : ℝ) < c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine ⟨N, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  rw [div_lt_iff₀ hkpos]
  have hN' : (1 : ℝ) < c * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN
    linarith
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-! ### Continuous cutoffs on the real line -/

private noncomputable def realCutoff (r δ : ℝ) (x : ℝ) : ℝ :=
  min (max ((|x| - r) / δ) 0) 1

private lemma continuous_realCutoff (r δ : ℝ) : Continuous (realCutoff r δ) := by
  unfold realCutoff
  fun_prop

private lemma realCutoff_nonneg (r δ : ℝ) (x : ℝ) : 0 ≤ realCutoff r δ x := by
  unfold realCutoff
  exact le_min (le_max_right _ _) (by norm_num)

private lemma realCutoff_le_one (r δ : ℝ) (x : ℝ) : realCutoff r δ x ≤ 1 := by
  unfold realCutoff
  exact min_le_right _ _

private lemma realCutoff_eq_zero_of_abs_le {r δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ r) :
    realCutoff r δ x = 0 := by
  unfold realCutoff
  have h1 : (|x| - r) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  rw [max_eq_right h1, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]

private lemma realCutoff_eq_one_of_le_abs {r δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : r + δ ≤ |x|) :
    realCutoff r δ x = 1 := by
  unfold realCutoff
  have h1 : 1 ≤ (|x| - r) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  exact min_eq_right (le_trans h1 (le_max_left _ _))

private noncomputable def realAnnulusLower (a b δ : ℝ) (x : ℝ) : ℝ :=
  min (max ((|x| - a) / δ) 0) 1 * min (max ((b - |x|) / δ) 0) 1

private noncomputable def realAnnulusUpper (a b δ : ℝ) (x : ℝ) : ℝ :=
  min (max ((|x| - a + δ) / δ) 0) 1 * min (max ((b + δ - |x|) / δ) 0) 1

private lemma continuous_realAnnulusLower (a b δ : ℝ) : Continuous (realAnnulusLower a b δ) := by
  unfold realAnnulusLower
  fun_prop

private lemma continuous_realAnnulusUpper (a b δ : ℝ) : Continuous (realAnnulusUpper a b δ) := by
  unfold realAnnulusUpper
  fun_prop

private lemma realAnnulusLower_nonneg (a b δ : ℝ) (x : ℝ) : 0 ≤ realAnnulusLower a b δ x := by
  unfold realAnnulusLower
  exact mul_nonneg (le_min (le_max_right _ _) (by norm_num))
    (le_min (le_max_right _ _) (by norm_num))

private lemma realAnnulusLower_le_one (a b δ : ℝ) (x : ℝ) : realAnnulusLower a b δ x ≤ 1 := by
  unfold realAnnulusLower
  calc min (max ((|x| - a) / δ) 0) 1 * min (max ((b - |x|) / δ) 0) 1
      ≤ 1 * 1 := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (le_max_right _ _) (by norm_num)) (by norm_num)
    _ = 1 := by norm_num

private lemma realAnnulusUpper_nonneg (a b δ : ℝ) (x : ℝ) : 0 ≤ realAnnulusUpper a b δ x := by
  unfold realAnnulusUpper
  exact mul_nonneg (le_min (le_max_right _ _) (by norm_num))
    (le_min (le_max_right _ _) (by norm_num))

private lemma realAnnulusUpper_le_one (a b δ : ℝ) (x : ℝ) : realAnnulusUpper a b δ x ≤ 1 := by
  unfold realAnnulusUpper
  calc min (max ((|x| - a + δ) / δ) 0) 1 * min (max ((b + δ - |x|) / δ) 0) 1
      ≤ 1 * 1 := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (le_max_right _ _) (by norm_num)) (by norm_num)
    _ = 1 := by norm_num

private lemma realAnnulusLower_eq_zero_of_abs_le {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : |x| ≤ a) : realAnnulusLower a b δ x = 0 := by
  unfold realAnnulusLower
  have h1 : (|x| - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  rw [max_eq_right h1, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_mul]

private lemma realAnnulusLower_eq_zero_of_abs_ge {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : b ≤ |x|) : realAnnulusLower a b δ x = 0 := by
  unfold realAnnulusLower
  have h1 : (b - |x|) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  rw [max_eq_right h1, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_zero]

private lemma realAnnulusLower_eq_one {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hxa : a + δ ≤ |x|) (hxb : |x| ≤ b - δ) : realAnnulusLower a b δ x = 1 := by
  unfold realAnnulusLower
  have h1 : 1 ≤ (|x| - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ (b - |x|) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_right (le_trans h1 (le_max_left _ _)),
    min_eq_right (le_trans h2 (le_max_left _ _)), mul_one]

private lemma realAnnulusLower_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    realAnnulusLower a b δ x ≤ ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x := by
  by_cases hx : a < |x| ∧ |x| ≤ b
  · rw [Set.indicator_of_mem (a := x) hx]
    exact realAnnulusLower_le_one a b δ x
  · rw [Set.indicator_of_notMem (a := x) hx]
    have hx' : |x| ≤ a ∨ b < |x| := by
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_of_not_gt h)
      · exact Or.inr (lt_of_not_ge h)
    rcases hx' with hxa | hxb
    · exact (realAnnulusLower_eq_zero_of_abs_le hδ hxa).le
    · exact (realAnnulusLower_eq_zero_of_abs_ge hδ (le_of_lt hxb)).le

private lemma realAnnulusUpper_eq_one {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hxa : a ≤ |x|) (hxb : |x| ≤ b) : realAnnulusUpper a b δ x = 1 := by
  unfold realAnnulusUpper
  have h1 : 1 ≤ (|x| - a + δ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ (b + δ - |x|) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_right (le_trans h1 (le_max_left _ _)),
    min_eq_right (le_trans h2 (le_max_left _ _)), mul_one]

private lemma realAnnulusUpper_eq_zero_of_abs_le_sub {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : |x| ≤ a - δ) : realAnnulusUpper a b δ x = 0 := by
  unfold realAnnulusUpper
  have h1 : (|x| - a + δ) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_right h1, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_mul]

private lemma realAnnulusUpper_eq_zero_of_abs_ge {a b δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : b + δ ≤ |x|) : realAnnulusUpper a b δ x = 0 := by
  unfold realAnnulusUpper
  have h1 : (b + δ - |x|) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_right h1, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_zero]

private lemma indicator_le_realAnnulusUpper {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x ≤
      realAnnulusUpper a b δ x := by
  by_cases hx : a < |x| ∧ |x| ≤ b
  · rw [Set.indicator_of_mem (a := x) hx, realAnnulusUpper_eq_one hδ (le_of_lt hx.1) hx.2]
  · rw [Set.indicator_of_notMem (a := x) hx]
    exact realAnnulusUpper_nonneg a b δ x

private lemma isPuncturedTest_of_continuous_of_radius
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hcont : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) (hzero : ∀ᶠ x in 𝓝 0, f x = 0) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) : IsPuncturedTest f := by
  refine ⟨hcont, hnonneg, hzero, 0, ?_⟩
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  have hcompl : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max R 0))ᶜ ∈
      cocompact (EuclideanSpace ℝ (Fin 1)) :=
    mem_cocompact.mpr ⟨_, ProperSpace.isCompact_closedBall 0 _, subset_rfl⟩
  filter_upwards [hcompl] with x hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
  have hx' : max R 0 < ‖x‖ := not_le.mp hx
  exact (hR x (lt_of_le_of_lt (le_max_left R 0) hx')).symm

private lemma tendsto_integral_compactSupport_real
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    {h : ℝ → ℝ} (hh : Continuous h) (hh_zero : ∀ᶠ x in 𝓝 0, h x = 0)
    {R : ℝ} (_hR0 : 0 ≤ R) (hR : ∀ x, R < |x| → h x = 0) :
    Tendsto (fun n ↦ ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂ν₀)) := by
  let hp : ℝ → ℝ := fun x => max (h x) 0
  let hm : ℝ → ℝ := fun x => max (-h x) 0
  have hhp_cont : Continuous hp := hh.max continuous_const
  have hhm_cont : Continuous hm := hh.neg.max continuous_const
  have hhp_nonneg : ∀ x, 0 ≤ hp x := fun x => le_max_right _ _
  have hhm_nonneg : ∀ x, 0 ≤ hm x := fun x => le_max_right _ _
  have hhp_zero : ∀ᶠ x in 𝓝 0, hp x = 0 := hh_zero.mono fun x hx => by simp [hp, hx]
  have hhm_zero : ∀ᶠ x in 𝓝 0, hm x = 0 := hh_zero.mono fun x hx => by simp [hm, hx]
  have hhp_R : ∀ x, R < |x| → hp x = 0 := fun x hx => by
    simp [hp, hR x hx]
  have hhm_R : ∀ x, R < |x| → hm x = 0 := fun x hx => by
    simp [hm, hR x hx]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh.continuousOn
  let M : ℝ := max C 0
  have hM : ∀ x, |h x| ≤ M := by
    intro x
    by_cases hx : |x| ≤ R
    · have hx' : x ∈ Set.Icc (-R) R := by
        rw [Set.mem_Icc]
        exact abs_le.mp hx
      have h1 := hC x hx'
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C 0)
    · have hx' : R < |x| := lt_of_not_ge hx
      rw [hR x hx', abs_zero]
      exact le_max_right C 0
  have hhp_bound : ∀ x, |hp x| ≤ M := by
    intro x
    rw [abs_of_nonneg (hhp_nonneg x)]
    exact max_le ((le_abs_self (h x)).trans (hM x)) (le_max_right C 0)
  have hhm_bound : ∀ x, |hm x| ≤ M := by
    intro x
    rw [abs_of_nonneg (hhm_nonneg x)]
    exact max_le ((neg_le_abs (h x)).trans (hM x)) (le_max_right C 0)
  let Hp : EuclideanSpace ℝ (Fin 1) → ℝ := fun u => hp (u 0)
  let Hm : EuclideanSpace ℝ (Fin 1) → ℝ := fun u => hm (u 0)
  have hcoord_cont : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0 := by fun_prop
  have hHp_cont : Continuous Hp := hhp_cont.comp hcoord_cont
  have hHm_cont : Continuous Hm := hhm_cont.comp hcoord_cont
  have hHp_nonneg : ∀ u, 0 ≤ Hp u := fun u => hhp_nonneg (u 0)
  have hHm_nonneg : ∀ u, 0 ≤ Hm u := fun u => hhm_nonneg (u 0)
  have hHp_zero : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), Hp u = 0 := by
    obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.mp hhp_zero
    rw [Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun u hu => ?_⟩
    have hnorm : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have habs : |u 0| < r := by rwa [← norm_euclideanOne_eq_abs]
    exact hrg (by simpa [dist_zero_right, Real.norm_eq_abs] using habs)
  have hHm_zero : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), Hm u = 0 := by
    obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.mp hhm_zero
    rw [Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun u hu => ?_⟩
    have hnorm : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have habs : |u 0| < r := by rwa [← norm_euclideanOne_eq_abs]
    exact hrg (by simpa [dist_zero_right, Real.norm_eq_abs] using habs)
  have hHp_R : ∀ u, R < ‖u‖ → Hp u = 0 := by
    intro u hu
    have h1 : R < |u 0| := by rwa [norm_euclideanOne_eq_abs] at hu
    exact hhp_R (u 0) h1
  have hHm_R : ∀ u, R < ‖u‖ → Hm u = 0 := by
    intro u hu
    have h1 : R < |u 0| := by rwa [norm_euclideanOne_eq_abs] at hu
    exact hhm_R (u 0) h1
  have hmap_lin (μ : Measure ℝ) :
      ∫⁻ u, ENNReal.ofReal (Hp u) ∂(μ.map toEuclideanOne) =
        ∫⁻ x, ENNReal.ofReal (hp x) ∂μ := by
    calc
      ∫⁻ u, ENNReal.ofReal (Hp u) ∂(μ.map toEuclideanOne)
          = ∫⁻ x, ENNReal.ofReal (Hp (toEuclideanOne x)) ∂μ :=
            lintegral_map (ENNReal.measurable_ofReal.comp hHp_cont.measurable)
              continuous_toEuclideanOne.measurable
      _ = ∫⁻ x, ENNReal.ofReal (hp x) ∂μ := by
            apply lintegral_congr
            intro x
            simp [Hp, toEuclideanOne_apply]
  have hmap_lin_m (μ : Measure ℝ) :
      ∫⁻ u, ENNReal.ofReal (Hm u) ∂(μ.map toEuclideanOne) =
        ∫⁻ x, ENNReal.ofReal (hm x) ∂μ := by
    calc
      ∫⁻ u, ENNReal.ofReal (Hm u) ∂(μ.map toEuclideanOne)
          = ∫⁻ x, ENNReal.ofReal (Hm (toEuclideanOne x)) ∂μ :=
            lintegral_map (ENNReal.measurable_ofReal.comp hHm_cont.measurable)
              continuous_toEuclideanOne.measurable
      _ = ∫⁻ x, ENNReal.ofReal (hm x) ∂μ := by
            apply lintegral_congr
            intro x
            simp [Hm, toEuclideanOne_apply]
  have hHp_test : IsPuncturedTest Hp :=
    isPuncturedTest_of_continuous_of_radius hHp_cont hHp_nonneg hHp_zero hHp_R
  have hHm_test : IsPuncturedTest Hm :=
    isPuncturedTest_of_continuous_of_radius hHm_cont hHm_nonneg hHm_zero hHm_R
  have hlint_p : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (hp x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (hp x) ∂ν₀)) := by
    have h := hv Hp hHp_test
    simpa only [hmap_lin] using h
  have hlint_m : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (hm x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (hm x) ∂ν₀)) := by
    have h := hv Hm hHm_test
    simpa only [hmap_lin_m] using h
  have hint_p₀ : Integrable hp ν₀ :=
    integrable_of_bound_and_zero_near_zero hν₀ hhp_cont.measurable hhp_bound hhp_zero
  have hint_m₀ : Integrable hm ν₀ :=
    integrable_of_bound_and_zero_near_zero hν₀ hhm_cont.measurable hhm_bound hhm_zero
  have hL₀p_lt : ∫⁻ x, ENNReal.ofReal (hp x) ∂ν₀ < ∞ := by
    have h := hint_p₀.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h
    have h_eq : (fun x : ℝ => ‖hp x‖ₑ) = fun x : ℝ => ENNReal.ofReal (hp x) := by
      funext x
      exact Real.enorm_eq_ofReal (hhp_nonneg x)
    rwa [h_eq] at h
  have hL₀m_lt : ∫⁻ x, ENNReal.ofReal (hm x) ∂ν₀ < ∞ := by
    have h := hint_m₀.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h
    have h_eq : (fun x : ℝ => ‖hm x‖ₑ) = fun x : ℝ => ENNReal.ofReal (hm x) := by
      funext x
      exact Real.enorm_eq_ofReal (hhm_nonneg x)
    rwa [h_eq] at h
  have hlim_p : Tendsto (fun n ↦ ∫ x, hp x ∂ν n) atTop (𝓝 (∫ x, hp x ∂ν₀)) := by
    have hto : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (hp x) ∂ν n).toReal) atTop
        (𝓝 ((∫⁻ x, ENNReal.ofReal (hp x) ∂ν₀).toReal)) :=
      (ENNReal.tendsto_toReal hL₀p_lt.ne).comp hlint_p
    have h_eq (μ : Measure ℝ) :
        ∫ x, hp x ∂μ = (∫⁻ x, ENNReal.ofReal (hp x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hhp_nonneg) hhp_cont.aestronglyMeasurable
    simpa only [h_eq] using hto
  have hlim_m : Tendsto (fun n ↦ ∫ x, hm x ∂ν n) atTop (𝓝 (∫ x, hm x ∂ν₀)) := by
    have hto : Tendsto (fun n ↦ (∫⁻ x, ENNReal.ofReal (hm x) ∂ν n).toReal) atTop
        (𝓝 ((∫⁻ x, ENNReal.ofReal (hm x) ∂ν₀).toReal)) :=
      (ENNReal.tendsto_toReal hL₀m_lt.ne).comp hlint_m
    have h_eq (μ : Measure ℝ) :
        ∫ x, hm x ∂μ = (∫⁻ x, ENNReal.ofReal (hm x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hhm_nonneg) hhm_cont.aestronglyMeasurable
    simpa only [h_eq] using hto
  have hsub_measure (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, h x ∂μ = ∫ x, hp x ∂μ - ∫ x, hm x ∂μ := by
    have hpoint : h = fun x => hp x - hm x := by
      funext x
      rcases le_total (h x) 0 with hx | hx
      · have h1 : hp x = 0 := max_eq_right hx
        have h2 : hm x = -h x := max_eq_left (neg_nonneg.mpr hx)
        rw [h1, h2, zero_sub, neg_neg]
      · have h1 : hp x = h x := max_eq_left hx
        have h2 : hm x = 0 := max_eq_right (neg_nonpos.mpr hx)
        rw [h1, h2, sub_zero]
    rw [hpoint]
    have hint_p : Integrable hp μ :=
      integrable_of_bound_and_zero_near_zero hμ hhp_cont.measurable hhp_bound hhp_zero
    have hint_m : Integrable hm μ :=
      integrable_of_bound_and_zero_near_zero hμ hhm_cont.measurable hhm_bound hhm_zero
    exact integral_sub hint_p hint_m
  have hlim_h' : Tendsto (fun n ↦ ∫ x, hp x ∂ν n - ∫ x, hm x ∂ν n) atTop
      (𝓝 (∫ x, h x ∂ν₀)) := by
    simpa only [hsub_measure ν₀ hν₀] using hlim_p.sub hlim_m
  exact hlim_h'.congr' (Eventually.of_forall fun n => (hsub_measure (ν n) (hν n)).symm)

private lemma exists_abs_close_measure_small {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {r : ℝ} (hr : 0 < r) (hνr : ν {x : ℝ | |x| = r} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ν {x : ℝ | |(|x| - r)| ≤ 1 / (k + 1 : ℝ)} < ENNReal.ofReal ε := by
  have : SigmaFinite ν := isLevyMeasure_sigmaFinite_real hν
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / r)
  have hδM : 1 / ((M : ℝ) + 1) < r / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have h2 : 2 < (M : ℝ) * r := by
      have := (div_lt_iff₀ hr).mp hM
      linarith
    nlinarith
  let t : ℕ → Set ℝ := fun n => {x : ℝ | |(|x| - r)| ≤ 1 / ((M + n + 1 : ℕ) : ℝ)}
  have ht_meas : ∀ n, NullMeasurableSet (t n) ν := fun n => by
    have hc : Continuous fun x : ℝ => |(|x| - r)| := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet.nullMeasurableSet
  have ht_anti : Antitone t := by
    intro m n hmn x hx
    simp only [t, Set.mem_ofPred_eq] at hx ⊢
    have h1 : ((M + m + 1 : ℕ) : ℝ) ≤ ((M + n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + m + 1 ≤ M + n + 1)
    have hpos1 : (0 : ℝ) < ((M + m + 1 : ℕ) : ℝ) := by positivity
    have h2 : 1 / ((M + n + 1 : ℕ) : ℝ) ≤ 1 / ((M + m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos1 h1
    exact hx.trans h2
  have ht_inter : (⋂ n, t n) = {x : ℝ | |x| = r} := by
    ext x
    simp only [Set.mem_iInter, t, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hne
      have hne0 : |x| - r ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < |(|x| - r)| := abs_pos.mpr hne0
      obtain ⟨N, hN⟩ := exists_one_div_succ_lt hpos
      have h1 : |(|x| - r)| ≤ 1 / (N + 1 : ℝ) := by
        have h2 := h N
        have hle : 1 / ((M + N + 1 : ℕ) : ℝ) ≤ 1 / (N + 1 : ℝ) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (by omega : N + 1 ≤ M + N + 1)
        exact h2.trans hle
      exact not_lt_of_ge h1 (hN N le_rfl)
    · intro h n
      rw [h, sub_self, abs_zero]
      exact div_nonneg zero_le_one (by positivity)
  have ht_fin : ∃ n, ν (t n) ≠ ∞ := by
    refine ⟨0, ?_⟩
    have hfin : ν {x : ℝ | r / 2 ≤ |x|} < ∞ := measure_abs_ge_lt_top hν (by positivity)
    have hsub : t 0 ⊆ {x : ℝ | r / 2 ≤ |x|} := by
      intro x hx
      simp only [t, Set.mem_ofPred_eq] at hx ⊢
      have hx' : |(|x| - r)| ≤ 1 / ((M + 0 + 1 : ℕ) : ℝ) := by simpa using hx
      have hδ' : 1 / ((M + 0 + 1 : ℕ) : ℝ) < r / 2 := by simpa using hδM
      have hlow : r - 1 / ((M + 0 + 1 : ℕ) : ℝ) ≤ |x| := by
        have := (abs_le.mp hx').1
        linarith
      linarith
    exact (lt_of_le_of_lt (measure_mono hsub) hfin).ne
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := t) ht_meas ht_anti ht_fin
  have h0 : ν (⋂ n, t n) = 0 := by rw [ht_inter]; exact hνr
  rw [h0] at htend
  have hev : ∀ᶠ n : ℕ in atTop, ν (t n) < ENNReal.ofReal ε :=
    htend.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M + N0, fun k hk => ?_⟩
  have hkM : M ≤ k := le_trans (Nat.le_add_right M N0) hk
  have hnN0 : N0 ≤ k - M := by omega
  have hk' : M + (k - M) + 1 = k + 1 := by omega
  have hEq : {x : ℝ | |(|x| - r)| ≤ 1 / (k + 1 : ℝ)} = t (k - M) := by
    ext x
    simp only [t, Set.mem_ofPred_eq]
    rw [hk']
    norm_num
  rw [hEq]
  exact hN0 (k - M) hnN0

private lemma exists_abs_ring_measure_small {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hνa : ν {x : ℝ | |x| = a} = 0) (hνb : ν {x : ℝ | |x| = b} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      ν {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ) ∨ |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} <
        ENNReal.ofReal ε := by
  obtain ⟨Na, hNa⟩ := exists_abs_close_measure_small hν ha hνa (show 0 < ε / 2 by positivity)
  obtain ⟨Nb, hNb⟩ := exists_abs_close_measure_small hν (lt_trans ha hab) hνb
    (show 0 < ε / 2 by positivity)
  refine ⟨max Na Nb, fun k hk => ?_⟩
  have hk_a : Na ≤ k := le_trans (le_max_left _ _) hk
  have hk_b : Nb ≤ k := le_trans (le_max_right _ _) hk
  have h1 : ν {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ)} < ENNReal.ofReal (ε / 2) := hNa k hk_a
  have h2 : ν {x : ℝ | |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} < ENNReal.ofReal (ε / 2) := hNb k hk_b
  have hunion : ν {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ) ∨ |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} ≤
      ν {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ)} +
        ν {x : ℝ | |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} := by
    have hset : {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ) ∨ |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} =
        {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ)} ∪
          {x : ℝ | |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} := rfl
    rw [hset]
    exact measure_union_le _ _
  refine lt_of_le_of_lt hunion ?_
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [← hsum]
  exact ENNReal.add_lt_add h1 h2

private lemma lower_gap_nonneg_le_ring {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x -
        realAnnulusLower a b δ x ∧
      ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x -
        realAnnulusLower a b δ x ≤
        ({x : ℝ | |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ}.indicator (fun _ => (1 : ℝ))) x := by
  have hle_ind := realAnnulusLower_le_indicator (a := a) (b := b) hδ x
  have hnonneg := realAnnulusLower_nonneg a b δ x
  by_cases hx : a < |x| ∧ |x| ≤ b
  · have hind : ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x = 1 := by
      rw [Set.indicator_of_mem (a := x) hx]
    rw [hind]
    refine ⟨by linarith, ?_⟩
    by_cases hr : |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ
    · rw [Set.indicator_of_mem (a := x) hr]
      have h1 := realAnnulusLower_le_one a b δ x
      linarith
    · rw [Set.indicator_of_notMem (a := x) hr]
      have h1 : 1 ≤ realAnnulusLower a b δ x := by
        have hxa : a + δ ≤ |x| := by
          have hgt : δ < |x| - a := by
            by_contra hle
            have hge : |x| - a ≤ δ := le_of_not_gt hle
            have habs : |(|x| - a)| ≤ δ := by
              rw [abs_of_nonneg (by linarith [hx.1])]
              exact hge
            exact hr (Or.inl habs)
          linarith
        have hxb : |x| ≤ b - δ := by
          have hgt : δ < b - |x| := by
            by_contra hle
            have hge : b - |x| ≤ δ := le_of_not_gt hle
            have habs : |(|x| - b)| ≤ δ := by
              rw [abs_of_nonpos (by linarith [hx.2])]
              linarith
            exact hr (Or.inr habs)
          linarith
        rw [realAnnulusLower_eq_one hδ hxa hxb]
      linarith
  · have hind0 : ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x = 0 := by
      rw [Set.indicator_of_notMem (a := x) hx]
    rw [hind0]
    have hlow0 : realAnnulusLower a b δ x = 0 := by
      apply le_antisymm _ hnonneg
      have hle := hle_ind
      rw [hind0] at hle
      exact hle
    rw [hlow0, sub_zero]
    refine ⟨le_rfl, ?_⟩
    by_cases hr : |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ
    · rw [Set.indicator_of_mem (a := x) hr]
      norm_num
    · rw [Set.indicator_of_notMem (a := x) hr]

private lemma upper_gap_nonneg_le_ring {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ realAnnulusUpper a b δ x -
        ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x ∧
      realAnnulusUpper a b δ x -
        ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x ≤
        ({x : ℝ | |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ}.indicator (fun _ => (1 : ℝ))) x := by
  have hind_le := indicator_le_realAnnulusUpper (a := a) (b := b) hδ x
  have hle_one := realAnnulusUpper_le_one a b δ x
  by_cases hx : a < |x| ∧ |x| ≤ b
  · have hind : ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x = 1 := by
      rw [Set.indicator_of_mem (a := x) hx]
    rw [hind]
    refine ⟨by linarith, ?_⟩
    have hzero : realAnnulusUpper a b δ x - 1 = 0 := by linarith
    rw [hzero]
    by_cases hr : |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ
    · rw [Set.indicator_of_mem (a := x) hr]
      norm_num
    · rw [Set.indicator_of_notMem (a := x) hr]
  · have hind0 : ({x : ℝ | a < |x| ∧ |x| ≤ b}.indicator (fun _ => (1 : ℝ))) x = 0 := by
      rw [Set.indicator_of_notMem (a := x) hx]
    rw [hind0, sub_zero]
    refine ⟨realAnnulusUpper_nonneg a b δ x, ?_⟩
    by_cases hr : |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ
    · rw [Set.indicator_of_mem (a := x) hr]
      exact hle_one
    · rw [Set.indicator_of_notMem (a := x) hr]
      have hzero : realAnnulusUpper a b δ x = 0 := by
        have h1 : δ < |(|x| - a)| := lt_of_not_ge (fun h => hr (Or.inl h))
        have h2 : δ < |(|x| - b)| := lt_of_not_ge (fun h => hr (Or.inr h))
        by_cases ha : |x| ≤ a - δ
        · exact realAnnulusUpper_eq_zero_of_abs_le_sub hδ ha
        · by_cases hb : b + δ ≤ |x|
          · exact realAnnulusUpper_eq_zero_of_abs_ge hδ hb
          · exfalso
            have ha' : a - δ < |x| := lt_of_not_ge ha
            have hb' : |x| < b + δ := lt_of_not_ge hb
            by_cases hxa : |x| < a
            · have : |(|x| - a)| < δ := by
                rw [abs_of_neg (by linarith)]
                linarith
              exact hr (Or.inl (le_of_lt this))
            · have hxa' : a ≤ |x| := le_of_not_gt hxa
              have hxa_strict : a < |x| := by
                rcases lt_or_eq_of_le hxa' with h | h
                · exact h
                · exfalso
                  rw [h, sub_self, abs_zero] at h1
                  linarith
              have hxb : b < |x| := by
                by_contra hle
                exact hx ⟨hxa_strict, le_of_not_gt hle⟩
              have : |(|x| - b)| < δ := by
                rw [abs_of_nonneg (by linarith)]
                linarith
              exact hr (Or.inr (le_of_lt this))
      rw [hzero]

private lemma tendsto_setIntegral_annulus_real_nonneg
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hνa : ν₀ {x : ℝ | |x| = a} = 0) (hνb : ν₀ {x : ℝ | |x| = b} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hgnonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂ν₀)) := by
  let A : Set ℝ := {x : ℝ | a < |x| ∧ |x| ≤ b}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hint_A : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → Integrable g (μ.restrict A) := by
    intro μ hμ
    have hfinA : μ A < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ (by positivity : 0 < a / 2))
      intro x hx
      simp only [A, Set.mem_ofPred_eq] at hx ⊢
      linarith [hx.1]
    let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfinA.ne
    exact Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (4 * (M + 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨N_ring, hN_ring⟩ := exists_abs_ring_measure_small hν₀ ha hab hνa hνb hε'
  obtain ⟨N_pos, hN_pos⟩ := exists_one_div_succ_lt (show 0 < a / 2 by positivity)
  obtain ⟨N_gap, hN_gap⟩ := exists_one_div_succ_lt (show 0 < (b - a) / 2 by linarith)
  let N₀ : ℕ := max N_ring (max N_pos N_gap)
  let k : ℕ := N₀
  let δ : ℝ := 1 / (k + 1 : ℝ)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hk_ring : N_ring ≤ k := le_max_left _ _
  have hk_pos : N_pos ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_gap : N_gap ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hδa : δ < a / 2 := hN_pos k hk_pos
  let Rg : Set ℝ := {x : ℝ | |(|x| - a)| ≤ δ ∨ |(|x| - b)| ≤ δ}
  have hδ_eq : δ = 1 / (k + 1 : ℝ) := rfl
  have hφg_lim : Tendsto (fun n ↦ ∫ x, realAnnulusLower a b δ x * g x ∂ν n) atTop
      (𝓝 (∫ x, realAnnulusLower a b δ x * g x ∂ν₀)) := by
    refine tendsto_integral_compactSupport_real (ν := ν) (ν₀ := ν₀) hν hν₀ hv
      (h := fun x => realAnnulusLower a b δ x * g x) ((continuous_realAnnulusLower a b δ).mul hg) ?_
      (R := b) (le_of_lt (lt_trans ha hab)) ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with x hx
      have hx' : |x| < a := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      rw [realAnnulusLower_eq_zero_of_abs_le hδpos (le_of_lt hx'), zero_mul]
    · intro x hx
      have hx' : b ≤ |x| := le_of_lt hx
      rw [realAnnulusLower_eq_zero_of_abs_ge hδpos hx', zero_mul]
  have hψg_lim : Tendsto (fun n ↦ ∫ x, realAnnulusUpper a b δ x * g x ∂ν n) atTop
      (𝓝 (∫ x, realAnnulusUpper a b δ x * g x ∂ν₀)) := by
    refine tendsto_integral_compactSupport_real (ν := ν) (ν₀ := ν₀) hν hν₀ hv
      (h := fun x => realAnnulusUpper a b δ x * g x) ((continuous_realAnnulusUpper a b δ).mul hg) ?_
      (R := b + δ) (le_of_lt (by linarith : (0 : ℝ) < b + δ)) ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < a - δ)] with x hx
      have hx' : |x| < a - δ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      rw [realAnnulusUpper_eq_zero_of_abs_le_sub hδpos (le_of_lt hx'), zero_mul]
    · intro x hx
      rw [realAnnulusUpper_eq_zero_of_abs_ge hδpos (le_of_lt hx), zero_mul]
  have hRg_meas : MeasurableSet Rg := by
    have hc : Continuous fun x : ℝ => |(|x| - a)| := by fun_prop
    have hc' : Continuous fun x : ℝ => |(|x| - b)| := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet.union
      (isClosed_le hc' continuous_const).measurableSet
  have hring_int (μ : Measure ℝ) :
      ∫ x, M * Rg.indicator (fun _ => (1 : ℝ)) x ∂μ = M * (μ Rg).toReal := by
    rw [integral_const_mul]
    congr 1
    rw [← measureReal_def]
    exact integral_indicator_one (μ := μ) (s := Rg) hRg_meas
  have hint_Ag₀ : Integrable (A.indicator g) ν₀ :=
    (integrable_indicator_iff hA_meas).mpr (hint_A ν₀ hν₀)
  have hint_φg₀ : Integrable (fun x => realAnnulusLower a b δ x * g x) ν₀ :=
    integrable_of_bound_and_zero_near_zero hν₀
      ((continuous_realAnnulusLower a b δ).mul hg).measurable
      (by
        intro x
        rw [abs_mul, abs_of_nonneg (realAnnulusLower_nonneg a b δ x)]
        exact (mul_le_of_le_one_left (abs_nonneg (g x)) (realAnnulusLower_le_one a b δ x)).trans (hM x))
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with x hx
        have hx' : |x| < a := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        rw [realAnnulusLower_eq_zero_of_abs_le hδpos (le_of_lt hx'), zero_mul])
  have hint_ψg₀ : Integrable (fun x => realAnnulusUpper a b δ x * g x) ν₀ :=
    integrable_of_bound_and_zero_near_zero hν₀
      ((continuous_realAnnulusUpper a b δ).mul hg).measurable
      (by
        intro x
        rw [abs_mul, abs_of_nonneg (realAnnulusUpper_nonneg a b δ x)]
        exact (mul_le_of_le_one_left (abs_nonneg (g x)) (realAnnulusUpper_le_one a b δ x)).trans (hM x))
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < a - δ)] with x hx
        have hx' : |x| < a - δ := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        rw [realAnnulusUpper_eq_zero_of_abs_le_sub hδpos (le_of_lt hx'), zero_mul])
  have hgap_lower : ∫ x, (A.indicator g x - realAnnulusLower a b δ x * g x) ∂ν₀ ≤ M * (ν₀ Rg).toReal := by
    have hint1 : Integrable (fun x => A.indicator g x) ν₀ := hint_Ag₀
    have hint_l : Integrable (fun x => A.indicator g x - realAnnulusLower a b δ x * g x) ν₀ := hint1.sub hint_φg₀
    have hint_r : Integrable (fun x => M * Rg.indicator (fun _ => (1 : ℝ)) x) ν₀ := by
      refine integrable_of_bound_and_zero_near_zero hν₀ (M := M) (by measurability) ?_ ?_
      · intro x
        by_cases hr : x ∈ Rg
        · rw [Set.indicator_of_mem hr, mul_one, abs_of_nonneg hM0]
        · rw [Set.indicator_of_notMem hr, mul_zero, abs_zero]
          exact hM0
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < a / 2)] with x hx
        have hx' : |x| < a / 2 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        have hnot : x ∉ Rg := by
          simp only [Rg, Set.mem_ofPred_eq, not_or]
          constructor
          · rw [not_le, abs_of_neg (by linarith)]
            linarith
          · have hb : |x| < b := by linarith [lt_trans ha hab]
            rw [not_le, abs_of_neg (by linarith)]
            linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
    calc
      ∫ x, (A.indicator g x - realAnnulusLower a b δ x * g x) ∂ν₀
        ≤ ∫ x, M * Rg.indicator (fun _ => (1 : ℝ)) x ∂ν₀ := by
          apply integral_mono hint_l hint_r
          intro x
          have h1 := lower_gap_nonneg_le_ring (a := a) (b := b) hδpos x
          have hg0 : 0 ≤ g x := hgnonneg x
          have hRg0 : 0 ≤ Rg.indicator (fun _ => (1 : ℝ)) x := by
            by_cases hr : x ∈ Rg
            · rw [Set.indicator_of_mem hr]; norm_num
            · rw [Set.indicator_of_notMem hr]
          have hAeq : A.indicator g x = (A.indicator (fun _ => (1 : ℝ))) x * g x := by
            by_cases hx : x ∈ A
            · rw [Set.indicator_of_mem (s := A) (a := x) hx,
                Set.indicator_of_mem (s := A) (a := x) hx, one_mul]
            · rw [Set.indicator_of_notMem (s := A) (a := x) hx,
                Set.indicator_of_notMem (s := A) (a := x) hx, zero_mul]
          have h2 : (A.indicator (fun _ => (1 : ℝ))) x - realAnnulusLower a b δ x ≤
              Rg.indicator (fun _ => (1 : ℝ)) x := by
            simpa only [Rg] using h1.2
          calc
            A.indicator g x - realAnnulusLower a b δ x * g x
                = ((A.indicator (fun _ => (1 : ℝ))) x - realAnnulusLower a b δ x) * g x := by
                    rw [hAeq]; ring
            _ ≤ Rg.indicator (fun _ => (1 : ℝ)) x * g x := by
                    exact mul_le_mul h2 le_rfl hg0 hRg0
            _ ≤ Rg.indicator (fun _ => (1 : ℝ)) x * M := by
                    exact mul_le_mul le_rfl ((le_abs_self (g x)).trans (hM x)) hg0 hRg0
            _ = M * Rg.indicator (fun _ => (1 : ℝ)) x := by ring
      _ = M * (ν₀ Rg).toReal := hring_int ν₀
  have hgap_upper : ∫ x, (realAnnulusUpper a b δ x * g x - A.indicator g x) ∂ν₀ ≤ M * (ν₀ Rg).toReal := by
    have hint1 : Integrable (fun x => A.indicator g x) ν₀ := hint_Ag₀
    have hint2 : Integrable (fun x => realAnnulusUpper a b δ x * g x) ν₀ := hint_ψg₀
    have hint_l : Integrable (fun x => realAnnulusUpper a b δ x * g x - A.indicator g x) ν₀ := hint2.sub hint1
    have hint_r : Integrable (fun x => M * Rg.indicator (fun _ => (1 : ℝ)) x) ν₀ := by
      refine integrable_of_bound_and_zero_near_zero hν₀ (M := M) (by measurability) ?_ ?_
      · intro x
        by_cases hr : x ∈ Rg
        · rw [Set.indicator_of_mem hr, mul_one, abs_of_nonneg hM0]
        · rw [Set.indicator_of_notMem hr, mul_zero, abs_zero]
          exact hM0
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < a / 2)] with x hx
        have hx' : |x| < a / 2 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        have hnot : x ∉ Rg := by
          simp only [Rg, Set.mem_ofPred_eq, not_or]
          constructor
          · rw [not_le, abs_of_neg (by linarith)]
            linarith
          · have hb : |x| < b := by linarith [lt_trans ha hab]
            rw [not_le, abs_of_neg (by linarith)]
            linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
    calc
      ∫ x, (realAnnulusUpper a b δ x * g x - A.indicator g x) ∂ν₀
        ≤ ∫ x, M * Rg.indicator (fun _ => (1 : ℝ)) x ∂ν₀ := by
          apply integral_mono hint_l hint_r
          intro x
          have h1 := upper_gap_nonneg_le_ring (a := a) (b := b) hδpos x
          have hg0 : 0 ≤ g x := hgnonneg x
          have hRg0 : 0 ≤ Rg.indicator (fun _ => (1 : ℝ)) x := by
            by_cases hr : x ∈ Rg
            · rw [Set.indicator_of_mem hr]; norm_num
            · rw [Set.indicator_of_notMem hr]
          have hAeq : A.indicator g x = (A.indicator (fun _ => (1 : ℝ))) x * g x := by
            by_cases hx : x ∈ A
            · rw [Set.indicator_of_mem (s := A) (a := x) hx,
                Set.indicator_of_mem (s := A) (a := x) hx, one_mul]
            · rw [Set.indicator_of_notMem (s := A) (a := x) hx,
                Set.indicator_of_notMem (s := A) (a := x) hx, zero_mul]
          have h2 : realAnnulusUpper a b δ x - (A.indicator (fun _ => (1 : ℝ))) x ≤
              Rg.indicator (fun _ => (1 : ℝ)) x := by
            simpa only [Rg] using h1.2
          calc
            realAnnulusUpper a b δ x * g x - A.indicator g x
                = (realAnnulusUpper a b δ x - (A.indicator (fun _ => (1 : ℝ))) x) * g x := by
                    rw [hAeq]; ring
            _ ≤ Rg.indicator (fun _ => (1 : ℝ)) x * g x := by
                    exact mul_le_mul h2 le_rfl hg0 hRg0
            _ ≤ Rg.indicator (fun _ => (1 : ℝ)) x * M := by
                    exact mul_le_mul le_rfl ((le_abs_self (g x)).trans (hM x)) hg0 hRg0
            _ = M * Rg.indicator (fun _ => (1 : ℝ)) x := by ring
      _ = M * (ν₀ Rg).toReal := hring_int ν₀
  have hRg_eq : Rg = {x : ℝ | |(|x| - a)| ≤ 1 / (k + 1 : ℝ) ∨
      |(|x| - b)| ≤ 1 / (k + 1 : ℝ)} := by
    simp only [Rg, hδ_eq]
  have hring_small : (ν₀ Rg).toReal ≤ ε' := by
    rw [hRg_eq]
    exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hε') (le_of_lt (hN_ring k hk_ring))
  have hMε' : M * (ν₀ Rg).toReal < ε / 4 := by
    have hMε'' : M * ε' < ε / 4 := by
      have hfrac : M / (4 * (M + 1)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
        nlinarith
      dsimp [ε']
      calc M * (ε / (4 * (M + 1))) = (M / (4 * (M + 1))) * ε := by ring
        _ < (1 / 4) * ε := mul_lt_mul_of_pos_right hfrac hε
        _ = ε / 4 := by ring
    calc M * (ν₀ Rg).toReal ≤ M * ε' := mul_le_mul_of_nonneg_left hring_small hM0
      _ < ε / 4 := hMε''
  have hφ_close := Metric.tendsto_atTop.mp hφg_lim (ε / 4) (by positivity)
  have hψ_close := Metric.tendsto_atTop.mp hψg_lim (ε / 4) (by positivity)
  obtain ⟨Nφ, hNφ⟩ := hφ_close
  obtain ⟨Nψ, hNψ⟩ := hψ_close
  refine ⟨max Nφ Nψ, fun n hn => ?_⟩
  have hnφ : Nφ ≤ n := le_trans (le_max_left _ _) hn
  have hnψ : Nψ ≤ n := le_trans (le_max_right _ _) hn
  have hdistφ : dist (∫ x, realAnnulusLower a b δ x * g x ∂ν n) (∫ x, realAnnulusLower a b δ x * g x ∂ν₀) < ε / 4 := hNφ n hnφ
  have hdistψ : dist (∫ x, realAnnulusUpper a b δ x * g x ∂ν n) (∫ x, realAnnulusUpper a b δ x * g x ∂ν₀) < ε / 4 := hNψ n hnψ
  have hφn_ge : ∫ x, realAnnulusLower a b δ x * g x ∂ν n ≥ ∫ x, realAnnulusLower a b δ x * g x ∂ν₀ - ε / 4 := by
    rw [Real.dist_eq, abs_lt] at hdistφ
    linarith
  have hψn_le : ∫ x, realAnnulusUpper a b δ x * g x ∂ν n ≤ ∫ x, realAnnulusUpper a b δ x * g x ∂ν₀ + ε / 4 := by
    rw [Real.dist_eq, abs_lt] at hdistψ
    linarith
  have hφ_le_A (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, realAnnulusLower a b δ x * g x ∂μ ≤ ∫ x in A, g x ∂μ := by
    rw [← integral_indicator hA_meas]
    have hint_φg : Integrable (fun x => realAnnulusLower a b δ x * g x) μ := by
      refine integrable_of_bound_and_zero_near_zero hμ (M := M)
        ((continuous_realAnnulusLower a b δ).mul hg).measurable ?_ ?_
      · intro x
        rw [abs_mul, abs_of_nonneg (realAnnulusLower_nonneg a b δ x)]
        exact (mul_le_of_le_one_left (abs_nonneg (g x)) (realAnnulusLower_le_one a b δ x)).trans (hM x)
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with x hx
        have hx' : |x| < a := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        rw [realAnnulusLower_eq_zero_of_abs_le hδpos (le_of_lt hx'), zero_mul]
    have hint_Ag : Integrable (A.indicator g) μ :=
      (integrable_indicator_iff hA_meas).mpr (hint_A μ hμ)
    apply integral_mono hint_φg hint_Ag
    intro x
    by_cases hx : x ∈ A
    · have hind : A.indicator g x = g x := by rw [Set.indicator_of_mem (a := x) hx]
      rw [hind]
      have h1 : realAnnulusLower a b δ x ≤ 1 := realAnnulusLower_le_one a b δ x
      have h2 : 0 ≤ g x := hgnonneg x
      nlinarith
    · have hind : A.indicator g x = 0 := by rw [Set.indicator_of_notMem (a := x) hx]
      rw [hind]
      have hφ0 : realAnnulusLower a b δ x = 0 := by
        apply le_antisymm _ (realAnnulusLower_nonneg a b δ x)
        have hle := realAnnulusLower_le_indicator (a := a) (b := b) hδpos x
        rw [Set.indicator_of_notMem (a := x) hx] at hle
        exact hle
      change realAnnulusLower a b δ x * g x ≤ 0
      rw [hφ0, zero_mul]
  have hA_le_ψ (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x in A, g x ∂μ ≤ ∫ x, realAnnulusUpper a b δ x * g x ∂μ := by
    rw [← integral_indicator hA_meas]
    have hint_ψg : Integrable (fun x => realAnnulusUpper a b δ x * g x) μ := by
      refine integrable_of_bound_and_zero_near_zero hμ (M := M)
        ((continuous_realAnnulusUpper a b δ).mul hg).measurable ?_ ?_
      · intro x
        rw [abs_mul, abs_of_nonneg (realAnnulusUpper_nonneg a b δ x)]
        exact (mul_le_of_le_one_left (abs_nonneg (g x)) (realAnnulusUpper_le_one a b δ x)).trans (hM x)
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < a - δ)] with x hx
        have hx' : |x| < a - δ := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
        rw [realAnnulusUpper_eq_zero_of_abs_le_sub hδpos (le_of_lt hx'), zero_mul]
    have hint_Ag : Integrable (A.indicator g) μ :=
      (integrable_indicator_iff hA_meas).mpr (hint_A μ hμ)
    apply integral_mono hint_Ag hint_ψg
    intro x
    by_cases hx : x ∈ A
    · have hind : A.indicator g x = g x := by rw [Set.indicator_of_mem (a := x) hx]
      rw [hind]
      have h1 : 1 ≤ realAnnulusUpper a b δ x := by
        have h := indicator_le_realAnnulusUpper (a := a) (b := b) hδpos x
        have hmem : x ∈ {x : ℝ | a < |x| ∧ |x| ≤ b} := hx
        rw [Set.indicator_of_mem (a := x) hmem] at h
        exact h
      have h2 : 0 ≤ g x := hgnonneg x
      nlinarith
    · have hind : A.indicator g x = 0 := by rw [Set.indicator_of_notMem (a := x) hx]
      rw [hind]
      exact mul_nonneg (realAnnulusUpper_nonneg a b δ x) (hgnonneg x)
  have hgap_lower' : (∫ x in A, g x ∂ν₀) - (∫ x, realAnnulusLower a b δ x * g x ∂ν₀) < ε / 4 := by
    have h := hgap_lower
    rw [integral_sub hint_Ag₀ hint_φg₀, integral_indicator hA_meas] at h
    exact lt_of_le_of_lt h hMε'
  have hgap_upper' : (∫ x, realAnnulusUpper a b δ x * g x ∂ν₀) - (∫ x in A, g x ∂ν₀) < ε / 4 := by
    have h := hgap_upper
    rw [integral_sub hint_ψg₀ hint_Ag₀, integral_indicator hA_meas] at h
    exact lt_of_le_of_lt h hMε'
  have hLn_gt : (∫ x in A, g x ∂ν n) > (∫ x in A, g x ∂ν₀) - ε / 2 := by
    have h1 : ∫ x in A, g x ∂ν n ≥ ∫ x, realAnnulusLower a b δ x * g x ∂ν n :=
      hφ_le_A (ν n) (hν n)
    have h2 : ∫ x, realAnnulusLower a b δ x * g x ∂ν n ≥ ∫ x, realAnnulusLower a b δ x * g x ∂ν₀ - ε / 4 := hφn_ge
    have h3 : ∫ x, realAnnulusLower a b δ x * g x ∂ν₀ > (∫ x in A, g x ∂ν₀) - ε / 4 := by linarith
    linarith
  have hLn_lt : (∫ x in A, g x ∂ν n) < (∫ x in A, g x ∂ν₀) + ε / 2 := by
    have h1 : ∫ x in A, g x ∂ν n ≤ ∫ x, realAnnulusUpper a b δ x * g x ∂ν n :=
      hA_le_ψ (ν n) (hν n)
    have h2 : ∫ x, realAnnulusUpper a b δ x * g x ∂ν n ≤ ∫ x, realAnnulusUpper a b δ x * g x ∂ν₀ + ε / 4 := hψn_le
    have h3 : ∫ x, realAnnulusUpper a b δ x * g x ∂ν₀ < (∫ x in A, g x ∂ν₀) + ε / 4 := by linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_setIntegral_annulus_real
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hνa : ν₀ {x : ℝ | |x| = a} = 0) (hνb : ν₀ {x : ℝ | |x| = b} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂ν₀)) := by
  let gp : ℝ → ℝ := fun x => max (g x) 0
  let gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgp_cont : Continuous gp := hg.max continuous_const
  have hgm_cont : Continuous gm := hg.neg.max continuous_const
  have hgp_nonneg : ∀ x, 0 ≤ gp x := fun x => le_max_right _ _
  have hgm_nonneg : ∀ x, 0 ≤ gm x := fun x => le_max_right _ _
  let M' : ℝ := max M 0
  have hgp_bound : ∀ x, |gp x| ≤ M' := by
    intro x
    rw [abs_of_nonneg (hgp_nonneg x)]
    exact max_le (((le_abs_self (g x)).trans (hM x)).trans (le_max_left M 0)) (le_max_right M 0)
  have hgm_bound : ∀ x, |gm x| ≤ M' := by
    intro x
    rw [abs_of_nonneg (hgm_nonneg x)]
    exact max_le (((neg_le_abs (g x)).trans (hM x)).trans (le_max_left M 0)) (le_max_right M 0)
  have hlim_gp := tendsto_setIntegral_annulus_real_nonneg hν hν₀ hv ha hab hνa hνb
    hgp_cont hgp_nonneg hgp_bound (le_max_right M 0)
  have hlim_gm := tendsto_setIntegral_annulus_real_nonneg hν hν₀ hv ha hab hνa hνb
    hgm_cont hgm_nonneg hgm_bound (le_max_right M 0)
  have hfinA : ∀ (μ : Measure ℝ), μ.IsLevyMeasure →
      μ {x : ℝ | a < |x| ∧ |x| ≤ b} < ∞ := by
    intro μ hμ
    refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ (by positivity : 0 < a / 2))
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith [hx.1]
  have hint_gp : ∀ (μ : Measure ℝ), μ.IsLevyMeasure →
      IntegrableOn gp {x : ℝ | a < |x| ∧ |x| ≤ b} μ := by
    intro μ hμ
    let _ : IsFiniteMeasure (μ.restrict {x : ℝ | a < |x| ∧ |x| ≤ b}) :=
      isFiniteMeasure_restrict.mpr (hfinA μ hμ).ne
    exact Integrable.of_bound hgp_cont.aestronglyMeasurable M'
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgp_bound x)
  have hint_gm : ∀ (μ : Measure ℝ), μ.IsLevyMeasure →
      IntegrableOn gm {x : ℝ | a < |x| ∧ |x| ≤ b} μ := by
    intro μ hμ
    let _ : IsFiniteMeasure (μ.restrict {x : ℝ | a < |x| ∧ |x| ≤ b}) :=
      isFiniteMeasure_restrict.mpr (hfinA μ hμ).ne
    exact Integrable.of_bound hgm_cont.aestronglyMeasurable M'
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgm_bound x)
  have hsub (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂μ =
        (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, gp x ∂μ) -
          (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, gm x ∂μ) := by
    have hpoint : g = fun x => gp x - gm x := by
      funext x
      rcases le_total (g x) 0 with hx | hx
      · have h1 : gp x = 0 := max_eq_right hx
        have h2 : gm x = -g x := max_eq_left (neg_nonneg.mpr hx)
        rw [h1, h2, zero_sub, neg_neg]
      · have h1 : gp x = g x := max_eq_left hx
        have h2 : gm x = 0 := max_eq_right (neg_nonpos.mpr hx)
        rw [h1, h2, sub_zero]
    rw [hpoint]
    exact integral_sub (hint_gp μ hμ) (hint_gm μ hμ)
  have hlim_sub' : Tendsto (fun n ↦ (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, gp x ∂ν n) -
      (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, gm x ∂ν n)) atTop
      (𝓝 (∫ x in {x : ℝ | a < |x| ∧ |x| ≤ b}, g x ∂ν₀)) := by
    simpa only [hsub ν₀ hν₀] using hlim_gp.sub hlim_gm
  exact hlim_sub'.congr' (Eventually.of_forall fun n => (hsub (ν n) (hν n)).symm)

private lemma exists_tail_small {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν₀ : ν₀.IsLevyMeasure)
    (htail : Tendsto (fun R : ℝ ↦ ⨆ n,
      (ν n).map toEuclideanOne {x : EuclideanSpace ℝ (Fin 1) | R < ‖x‖})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε := by
  have hev : ∀ᶠ R : ℝ in atTop,
      (⨆ n, (ν n).map toEuclideanOne {x : EuclideanSpace ℝ (Fin 1) | R < ‖x‖}) <
        ENNReal.ofReal ε :=
    htail.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨R1, hR1pos, hR1⟩ :=
    exists_abs_gt_lt_of_isLevyMeasure hν₀ (ENNReal.ofReal_pos.mpr hε)
  refine ⟨max R0 R1, lt_of_lt_of_le hR1pos (le_max_right _ _), ?_, ?_⟩
  · intro n
    have h1 : (⨆ n, (ν n).map toEuclideanOne
        {x : EuclideanSpace ℝ (Fin 1) | max R0 R1 < ‖x‖}) <
        ENNReal.ofReal ε := hR0 (max R0 R1) (le_max_left _ _)
    have h2 : (ν n).map toEuclideanOne
        {x : EuclideanSpace ℝ (Fin 1) | max R0 R1 < ‖x‖} ≤
        ⨆ n, (ν n).map toEuclideanOne
          {x : EuclideanSpace ℝ (Fin 1) | max R0 R1 < ‖x‖} :=
          le_iSup (fun m => (ν m).map toEuclideanOne
            {x : EuclideanSpace ℝ (Fin 1) | max R0 R1 < ‖x‖}) n
    have h3 : (ν n).map toEuclideanOne
        {x : EuclideanSpace ℝ (Fin 1) | max R0 R1 < ‖x‖} =
        ν n {x : ℝ | max R0 R1 < |x|} := map_toEuclideanOne_norm_gt
    rw [← h3]
    exact lt_of_le_of_lt h2 h1
  · refine lt_of_le_of_lt (measure_mono ?_) hR1
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt (le_max_right R0 R1) hx

private lemma integrableOn_abs_gt_of_bound {μ : Measure ℝ} (hμ : μ.IsLevyMeasure)
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    IntegrableOn g {x : ℝ | R < |x|} μ := by
  have hfin : μ {x : ℝ | R < |x|} < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ hR)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact le_of_lt hx
  let _ : IsFiniteMeasure (μ.restrict {x : ℝ | R < |x|}) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  exact Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

private lemma tendsto_setIntegral_abs_gt_of_bounded_vanishing
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh : 0 < h) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (_hg_zero : ∀ᶠ x in 𝓝 0, g x = 0)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x : ℝ | h < |x|}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | h < |x|}, g x ∂ν₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let εt : ℝ := ε / (4 * (M + 1))
  have hεt : 0 < εt := by dsimp [εt]; positivity
  obtain ⟨R0, hR0pos, htail_n, htail₀⟩ := htail εt hεt
  let L : ℝ := max R0 h
  obtain ⟨R, hLR, hRL, hνR⟩ :=
    exists_abs_eq_zero_between hν₀ (show L < L + 1 by linarith)
  have hRpos : 0 < R := lt_of_lt_of_le hh (le_trans (le_max_right R0 h) (le_of_lt hLR))
  have hR0R : R0 ≤ R := le_of_lt (lt_of_le_of_lt (le_max_left R0 h) hLR)
  have htail_n' : ∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal εt := by
    intro n
    refine lt_of_le_of_lt (measure_mono ?_) (htail_n n)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt hR0R hx
  have htail₀' : ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal εt := by
    refine lt_of_le_of_lt (measure_mono ?_) htail₀
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt hR0R hx
  have hMεt : M * (ν₀ {x : ℝ | R < |x|}).toReal < ε / 4 := by
    have h1 : (ν₀ {x : ℝ | R < |x|}).toReal ≤ εt :=
      ENNReal.toReal_le_of_le_ofReal (le_of_lt hεt) (le_of_lt htail₀')
    have h2 : M * εt < ε / 4 := by
      have hfrac : M / (4 * (M + 1)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
        nlinarith
      dsimp [εt]
      calc M * (ε / (4 * (M + 1))) = (M / (4 * (M + 1))) * ε := by ring
        _ < (1 / 4) * ε := mul_lt_mul_of_pos_right hfrac hε
        _ = ε / 4 := by ring
    calc M * (ν₀ {x : ℝ | R < |x|}).toReal ≤ M * εt :=
          mul_le_mul_of_nonneg_left h1 hM0
      _ < ε / 4 := h2
  have hMεt_n : ∀ n, M * (ν n {x : ℝ | R < |x|}).toReal < ε / 4 := by
    intro n
    have h1 : (ν n {x : ℝ | R < |x|}).toReal ≤ εt :=
      ENNReal.toReal_le_of_le_ofReal (le_of_lt hεt) (le_of_lt (htail_n' n))
    have h2 : M * εt < ε / 4 := by
      have hfrac : M / (4 * (M + 1)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
        nlinarith
      dsimp [εt]
      calc M * (ε / (4 * (M + 1))) = (M / (4 * (M + 1))) * ε := by ring
        _ < (1 / 4) * ε := mul_lt_mul_of_pos_right hfrac hε
        _ = ε / 4 := by ring
    calc M * (ν n {x : ℝ | R < |x|}).toReal ≤ M * εt :=
          mul_le_mul_of_nonneg_left h1 hM0
      _ < ε / 4 := h2
  let A : Set ℝ := {x : ℝ | h < |x| ∧ |x| ≤ R}
  let B : Set ℝ := {x : ℝ | R < |x|}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Set.mem_ofPred_eq] at hxA hxB
    linarith [hxA.2, hxB]
  have hhR : h < R := lt_of_le_of_lt (le_max_right R0 h) hLR
  have hUnion : A ∪ B = {x : ℝ | h < |x|} := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · linarith [hx, hh]
    · intro hx
      rcases le_or_gt |x| R with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
  have hmid_lim := tendsto_setIntegral_annulus_real hν hν₀ hv hh hhR hνh hνR hg hM
  have htail_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → IntegrableOn g B μ := by
    intro μ hμ
    exact integrableOn_abs_gt_of_bound hμ hRpos hg hM
  have hmid_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → IntegrableOn g A μ := by
    intro μ hμ
    have hfinA : μ A < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ hh)
      intro x hx
      simp only [A, Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx.1
    let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfinA.ne
    exact Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)
  have hsplit (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x in {x : ℝ | h < |x|}, g x ∂μ =
        (∫ x in A, g x ∂μ) + (∫ x in B, g x ∂μ) := by
    rw [← hUnion]
    exact setIntegral_union hdisj hB_meas (hmid_int μ hμ) (htail_int μ hμ)
  have htail_bound (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      |∫ x in B, g x ∂μ| ≤ M * (μ B).toReal := by
    have hfin : μ B < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ hRpos)
      intro x hx
      simp only [B, Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B) (f := g) (C := M)
      hfin (fun x _ => by simpa [Real.norm_eq_abs] using hM x)
    simpa [Real.norm_eq_abs, measureReal_def] using this
  have hmid_close := Metric.tendsto_atTop.mp hmid_lim (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := hmid_close
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  have hdist' : |(∫ x in A, g x ∂ν n) - (∫ x in A, g x ∂ν₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hdist
  have ht_n := htail_bound (ν n) (hν n)
  have ht_0 := htail_bound ν₀ hν₀
  have ht_n' : |∫ x in B, g x ∂ν n| < ε / 4 := lt_of_le_of_lt ht_n (hMεt_n n)
  have ht_0' : |∫ x in B, g x ∂ν₀| < ε / 4 := lt_of_le_of_lt ht_0 hMεt
  rw [hsplit (ν n) (hν n), hsplit ν₀ hν₀, Real.dist_eq, abs_lt]
  have h1 := abs_lt.mp hdist'
  have h2 := abs_lt.mp ht_n'
  have h3 := abs_lt.mp ht_0' 
  constructor <;> linarith [h1.left, h1.right, h2.left, h2.right, h3.left, h3.right]

private lemma integrableOn_finite_measure_of_bound {μ : Measure ℝ} {s : Set ℝ} (hs : μ s < ∞)
    {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    IntegrableOn g s μ := by
  let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  exact Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)

private lemma tendsto_integral_bounded_vanishing
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh : 0 < h) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν₀)) := by
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.mp hg_zero
  have hmin : 0 < min h r := lt_min hh hr
  obtain ⟨a, hapos, ha_lt, hνa⟩ := exists_abs_eq_zero_below hν₀ hmin
  have hah : a < h := lt_of_lt_of_le ha_lt (min_le_left h r)
  have har : a < r := lt_of_lt_of_le ha_lt (min_le_right h r)
  let A : Set ℝ := {x : ℝ | a < |x| ∧ |x| ≤ h}
  let B : Set ℝ := {x : ℝ | h < |x|}
  let C : Set ℝ := {x : ℝ | |x| ≤ a}
  let D : Set ℝ := {x : ℝ | a < |x|}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hB_meas : MeasurableSet B := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hC_meas : MeasurableSet C := measurableSet_le continuous_abs.measurable measurable_const
  have hD_meas : MeasurableSet D := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hAB : A ∪ B = D := by
    ext x
    simp only [A, B, D, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hx | hx)
      · linarith [hx.1]
      · linarith [hx, hh]
    · intro hx
      rcases le_or_gt |x| h with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
  have hCD : C ∪ D = Set.univ := by
    ext x
    simp only [C, D, Set.mem_union, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
    exact le_or_gt |x| a
  have hdisjCD : Disjoint C D := by
    rw [Set.disjoint_left]
    intro x hxC hxD
    simp only [C, D, Set.mem_ofPred_eq] at hxC hxD
    linarith
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Set.mem_ofPred_eq] at hxA hxB
    linarith [hxA.2, hxB]
  have hfinA : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → μ A < ∞ := by
    intro μ hμ
    refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ (by positivity : 0 < a / 2))
    intro x hx
    simp only [A, Set.mem_ofPred_eq] at hx ⊢
    linarith [hx.1]
  have hfinB : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → μ B < ∞ := by
    intro μ hμ
    refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ hh)
    intro x hx
    simp only [B, Set.mem_ofPred_eq] at hx ⊢
    exact le_of_lt hx
  have hD_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → IntegrableOn g D μ := by
    intro μ hμ
    have hAB_int := setIntegral_union hdisjAB hB_meas
      (integrableOn_finite_measure_of_bound (hfinA μ hμ) hg hM)
      (integrableOn_finite_measure_of_bound (hfinB μ hμ) hg hM)
    have hD_eq : D = A ∪ B := hAB.symm
    rw [← hD_eq] at hAB_int
    -- We need IntegrableOn; derive directly from finite measure of D
    have hfinD : μ D < ∞ := lt_of_le_of_lt (measure_mono (fun x hx => by
      simp only [D, Set.mem_ofPred_eq] at hx ⊢; linarith [hx]))
      (measure_abs_ge_lt_top hμ (by positivity : 0 < a / 2))
    exact integrableOn_finite_measure_of_bound hfinD hg hM
  have hsplit (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, g x ∂μ = (∫ x in A, g x ∂μ) + (∫ x in B, g x ∂μ) := by
    have hintC : IntegrableOn g C μ :=
      (integrable_of_bound_and_zero_near_zero hμ hg.measurable hM hg_zero).integrableOn
    have hintD : IntegrableOn g D μ := hD_int μ hμ
    have h1 : ∫ x in C ∪ D, g x ∂μ = ∫ x in C, g x ∂μ + ∫ x in D, g x ∂μ :=
      setIntegral_union hdisjCD hD_meas hintC hintD
    have h2 : ∫ x in D, g x ∂μ = ∫ x in A, g x ∂μ + ∫ x in B, g x ∂μ := by
      rw [← hAB]
      exact setIntegral_union hdisjAB hB_meas
        (integrableOn_finite_measure_of_bound (hfinA μ hμ) hg hM)
        (integrableOn_finite_measure_of_bound (hfinB μ hμ) hg hM)
    have hzeroC : ∫ x in C, g x ∂μ = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [C, Set.mem_ofPred_eq] at hx
      exact hrg (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    calc
      ∫ x, g x ∂μ = ∫ x in Set.univ, g x ∂μ := by rw [setIntegral_univ]
      _ = ∫ x in C ∪ D, g x ∂μ := by rw [hCD]
      _ = ∫ x in C, g x ∂μ + ∫ x in D, g x ∂μ := h1
      _ = ∫ x in A, g x ∂μ + ∫ x in B, g x ∂μ := by rw [hzeroC, h2, zero_add]
  have hA_lim := tendsto_setIntegral_annulus_real hν hν₀ hv hapos hah hνa hνh hg hM
  have hB_lim := tendsto_setIntegral_abs_gt_of_bounded_vanishing hν hν₀ hv htail hh hνh
    hg hg_zero hM hM0
  have hsum := hA_lim.add hB_lim
  have hlim : Tendsto (fun n ↦ (∫ x in A, g x ∂ν n) + (∫ x in B, g x ∂ν n)) atTop
      (𝓝 (∫ x, g x ∂ν₀)) := by
    simpa only [hsplit ν₀ hν₀] using hsum
  exact hlim.congr' (Eventually.of_forall fun n => (hsplit (ν n) (hν n)).symm)

private lemma tendsto_setIntegral_abs_le_of_bounded_vanishing
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh : 0 < h) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x : ℝ | |x| ≤ h}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | |x| ≤ h}, g x ∂ν₀)) := by
  let C : Set ℝ := {x : ℝ | |x| ≤ h}
  let D : Set ℝ := {x : ℝ | h < |x|}
  have hC_meas : MeasurableSet C := measurableSet_le continuous_abs.measurable measurable_const
  have hD_meas : MeasurableSet D := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hCD : C ∪ D = Set.univ := by
    ext x
    simp only [C, D, Set.mem_union, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
    exact le_or_gt |x| h
  have hdisj : Disjoint C D := by
    rw [Set.disjoint_left]
    intro x hxC hxD
    simp only [C, D, Set.mem_ofPred_eq] at hxC hxD
    linarith
  have hsplit (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, g x ∂μ = (∫ x in C, g x ∂μ) + (∫ x in D, g x ∂μ) := by
    have hintC : IntegrableOn g C μ :=
      (integrable_of_bound_and_zero_near_zero hμ hg.measurable hM hg_zero).integrableOn
    have hintD : IntegrableOn g D μ := by
      have hfinD : μ D < ∞ := by
        refine lt_of_le_of_lt (measure_mono ?_) (measure_abs_ge_lt_top hμ hh)
        intro x hx
        simp only [D, Set.mem_ofPred_eq] at hx ⊢
        exact le_of_lt hx
      exact integrableOn_finite_measure_of_bound hfinD hg hM
    calc
      ∫ x, g x ∂μ = ∫ x in Set.univ, g x ∂μ := by rw [setIntegral_univ]
      _ = ∫ x in C ∪ D, g x ∂μ := by rw [hCD]
      _ = ∫ x in C, g x ∂μ + ∫ x in D, g x ∂μ :=
            setIntegral_union hdisj hD_meas hintC hintD
  have hwhole := tendsto_integral_bounded_vanishing hν hν₀ hv htail hh hνh hg hg_zero hM hM0
  have hgt := tendsto_setIntegral_abs_gt_of_bounded_vanishing hν hν₀ hv htail hh hνh
    hg hg_zero hM hM0
  have hsub := hwhole.sub hgt
  have hlim : Tendsto (fun n ↦ (∫ x, g x ∂ν n) - (∫ x in D, g x ∂ν n)) atTop
      (𝓝 (∫ x in C, g x ∂ν₀)) := by
    simpa only [C, D, hsplit ν₀ hν₀, add_sub_cancel_right] using hsub
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [hsplit (ν n) (hν n), add_sub_cancel_right]

private lemma exists_forall_le_of_tendsto {u : ℕ → ℝ} {u₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) : ∃ K : ℝ, (∀ n, u n ≤ K) ∧ u₀ ≤ K := by
  obtain ⟨K, hK⟩ := hu.isBoundedUnder_le.eventually_le
  have huK : u₀ ≤ K := le_of_tendsto hu hK
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK
  refine ⟨max K ((Finset.range (N + 1)).sup' (by simp) u), ?_, ?_⟩
  · intro n
    by_cases hn : n ≤ N
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup' (s := Finset.range (N + 1)) (f := u) (by simp [Nat.lt_succ_of_le hn])
    · exact le_trans (hN n (le_of_not_ge hn)) (le_max_left _ _)
  · exact le_trans huK (le_max_left _ _)

private lemma tendsto_setIntegral_abs_le_local
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh : 0 < h) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0)
    {M : ℝ} (_hM : ∀ x, |x| ≤ h → |g x| ≤ M) (_hM0 : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x in {x : ℝ | |x| ≤ h}, g x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | |x| ≤ h}, g x ∂ν₀)) := by
  have hχ_cont : Continuous (fun x : ℝ => 1 - realCutoff h 1 x) :=
    continuous_const.sub (continuous_realCutoff h 1)
  have hχ_one : ∀ x, |x| ≤ h → 1 - realCutoff h 1 x = 1 := by
    intro x hx
    rw [realCutoff_eq_zero_of_abs_le one_pos hx, sub_zero]
  have hχ_zero : ∀ x, h + 1 ≤ |x| → 1 - realCutoff h 1 x = 0 := by
    intro x hx
    rw [realCutoff_eq_one_of_le_abs one_pos (by linarith [hx]), sub_self]
  let gc : ℝ → ℝ := fun x => (1 - realCutoff h 1 x) * g x
  have hgc_cont : Continuous gc := hχ_cont.mul hg
  have hgc_zero : ∀ᶠ x in 𝓝 0, gc x = 0 :=
    hg_zero.mono fun x hx => by dsimp only [gc]; rw [hx, mul_zero]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(h + 1)) (b := h + 1)).exists_bound_of_continuousOn
    hgc_cont.continuousOn
  have hgc_bound : ∀ x, |gc x| ≤ max C 0 := by
    intro x
    by_cases hx : |x| ≤ h + 1
    · have hx' : x ∈ Set.Icc (-(h + 1)) (h + 1) := by
        rw [Set.mem_Icc]
        exact abs_le.mp hx
      have h1 := hC x hx'
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C 0)
    · have hx' : h + 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
      have hgc0 : gc x = 0 := by
        dsimp only [gc]
        rw [hχ_zero x hx', zero_mul]
      rw [hgc0, abs_zero]
      exact le_max_right C 0
  have hgc_lim := tendsto_setIntegral_abs_le_of_bounded_vanishing hν hν₀ hv htail hh hνh
    hgc_cont hgc_zero hgc_bound (le_max_right C 0)
  have hcongr (μ : Measure ℝ) :
      ∫ x in {x : ℝ | |x| ≤ h}, g x ∂μ = ∫ x in {x : ℝ | |x| ≤ h}, gc x ∂μ := by
    apply setIntegral_congr_fun (measurableSet_le continuous_abs.measurable measurable_const)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hgc_eq : gc x = g x := by
      dsimp only [gc]
      rw [hχ_one x hx, one_mul]
    exact hgc_eq.symm
  have hgc_lim' : Tendsto (fun n ↦ ∫ x in {x : ℝ | |x| ≤ h}, gc x ∂ν n) atTop
      (𝓝 (∫ x in {x : ℝ | |x| ≤ h}, g x ∂ν₀)) := by
    simpa only [hcongr ν₀] using hgc_lim
  exact hgc_lim'.congr' (Eventually.of_forall fun n => (hcongr (ν n)).symm)

private lemma integrable_mul_sq_div_one_add_sq {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    (f : ℝ →ᵇ ℝ) :
    Integrable (fun x : ℝ => f x * (x ^ 2 / (1 + x ^ 2))) ν := by
  have hcont : Continuous (fun x : ℝ => f x * (x ^ 2 / (1 + x ^ 2))) :=
    f.continuous.mul ((continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
      (fun x => by positivity))
  refine integrable_of_abs_le_mul_min hν hcont.measurable (C := ‖f‖) (fun x => ?_)
  have hfrac : x ^ 2 / (1 + x ^ 2) ≤ min (|x| ^ 2) 1 := by
    rcases le_or_gt |x| 1 with hx | hx
    · have hx2 : |x| ^ 2 ≤ 1 := pow_le_one₀ (n := 2) (abs_nonneg x) hx
      rw [min_eq_left hx2, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
      nlinarith [sq_abs x, sq_nonneg x, abs_nonneg x]
    · have hx2 : (1 : ℝ) ≤ |x| ^ 2 := by nlinarith [abs_nonneg x, hx]
      rw [min_eq_right hx2, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
      nlinarith [sq_nonneg x]
  have hnonneg : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  rw [abs_mul, abs_of_nonneg hnonneg]
  have hfx : |f x| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  exact mul_le_mul hfx hfrac hnonneg (norm_nonneg f)

private lemma integrable_modifiedDrift_integrand {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    Integrable (fun x : ℝ => x / (1 + x ^ 2) -
      x * ({x : ℝ | |x| ≤ 1}.indicator (fun _ => (1 : ℝ)) x)) ν := by
  have hcont : Continuous (fun x : ℝ => x / (1 + x ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  have hmeas : Measurable (fun x : ℝ => x / (1 + x ^ 2) -
      x * ({x : ℝ | |x| ≤ 1}.indicator (fun _ => (1 : ℝ)) x)) := by
    refine hcont.measurable.sub ?_
    exact measurable_id.mul (measurable_const.indicator
      (measurableSet_le continuous_abs.measurable measurable_const))
  refine integrable_of_abs_le_mul_min hν hmeas (C := 1) (fun x => ?_)
  by_cases hx : |x| ≤ 1
  · rw [Set.indicator_of_mem (a := x) hx, mul_one]
    have heq : x / (1 + x ^ 2) - x = -(x ^ 3) / (1 + x ^ 2) := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    have hx2 : |x| ^ 2 ≤ 1 := pow_le_one₀ (n := 2) (abs_nonneg x) hx
    rw [show min (|x| ^ 2) 1 = |x| ^ 2 by rw [min_eq_left hx2], one_mul]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    nlinarith [sq_nonneg |x|, abs_nonneg x, hx2]
  · have hx' : (1 : ℝ) < |x| := lt_of_not_ge hx
    rw [Set.indicator_of_notMem (a := x) hx, mul_zero, sub_zero]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    have h1 : |x| / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
    have h2 : min (|x| ^ 2) 1 = 1 := by
      rw [min_eq_right]
      nlinarith [sq_nonneg |x|, hx']
    rw [h2]
    simpa using h1

private lemma integral_modifiedMeasure {a : ℝ≥0} {ν : Measure ℝ}
    (hfin : IsFiniteMeasure (modifiedMeasure a ν)) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(modifiedMeasure a ν) =
      (a : ℝ) * f 0 + ∫ x, f x * (x ^ 2 / (1 + x ^ 2)) ∂ν := by
  let _ : IsFiniteMeasure ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    isFiniteMeasure_of_le (modifiedMeasure a ν) (by
      rw [modifiedMeasure]; exact Measure.le_add_right le_rfl)
  let _ : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) :=
    isFiniteMeasure_of_le (modifiedMeasure a ν) (by
      rw [modifiedMeasure]; exact Measure.le_add_left le_rfl)
  have hint1 : Integrable f ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm x)
  have hint2 : Integrable f (ν.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm x)
  rw [modifiedMeasure, integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2)))
      (ENNReal.measurable_ofReal.comp (by fun_prop))
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.coe_toReal, toReal_ofReal_sq_div, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma integral_modifiedMeasure_eq_decompose {a : ℝ≥0} {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) (hfin : IsFiniteMeasure (modifiedMeasure a ν))
    (f : ℝ →ᵇ ℝ) {h : ℝ} (hh1 : h < 1) :
    ∫ x, f x ∂(modifiedMeasure a ν) =
      f 0 * ((a : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν) +
        ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
          f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν := by
  have h1 : ∫ x, f x ∂(modifiedMeasure a ν) =
      (a : ℝ) * f 0 + ∫ x, f x * (x ^ 2 / (1 + x ^ 2)) ∂ν :=
    integral_modifiedMeasure hfin f
  have hintA : Integrable (fun x : ℝ => f x * (x ^ 2 / (1 + x ^ 2))) ν :=
    integrable_mul_sq_div_one_add_sq hν f
  have hintB : Integrable (fun x : ℝ => f 0 * (x ^ 2 *
      ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ν :=
    (integrable_sq_indicator_abs_le hν (le_of_lt hh1)).const_mul (f 0)
  have hsplit : ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
      f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν =
      (∫ x, f x * (x ^ 2 / (1 + x ^ 2)) ∂ν) -
        ∫ x, f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν :=
    integral_sub hintA hintB
  have hind : ∫ x, f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν =
      f 0 * ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_indicator (measurableSet_le continuous_abs.measurable measurable_const)]
    congr 1 with x
    by_cases hx : |x| ≤ h
    · have hmem : x ∈ {x : ℝ | |x| ≤ h} := hx
      rw [Set.indicator_of_mem (a := x) hmem,
        Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hmem, mul_one]
    · have hnot : x ∉ {x : ℝ | |x| ≤ h} := hx
      rw [Set.indicator_of_notMem (a := x) hnot,
        Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hnot, mul_zero]
  rw [h1, hsplit, hind]
  ring

private lemma truncCov_zero_zero_eq (T : LevyTriple 1) (a : ℝ≥0) (ν : Measure ℝ)
    (hcov : T.cov = fun _ _ ↦ (a : ℝ)) (hlevy : T.levy = ν.map toEuclideanOne) (h : ℝ) :
    (T.truncCov h) 0 0 = (a : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν := by
  rw [LevyTriple.truncCov, hcov, hlevy]
  congr 1
  have haesm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 1) => u 0 * u 0)
      (ν.map toEuclideanOne) :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0 * u 0).aestronglyMeasurable
  rw [setIntegral_map (isClosed_le continuous_norm continuous_const).measurableSet
    haesm continuous_toEuclideanOne.measurable.aemeasurable]
  have hpre : toEuclideanOne ⁻¹' {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ h} = {x : ℝ | |x| ≤ h} := by
    ext x
    simp [norm_toEuclideanOne]
  rw [hpre]
  congr 1 with x
  rw [toEuclideanOne_apply]
  ring

private lemma measure_norm_ge_lt_top_euclidean {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {r : ℝ} (hr : 0 < r) : ν {u | r ≤ ‖u‖} < ∞ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (r ^ 2) 1)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (lt_min (pow_pos hr 2) zero_lt_one)
  have hmem_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | r ≤ ‖u‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hle : ∀ u ∈ {u : EuclideanSpace ℝ (Fin d) | r ≤ ‖u‖}, c ≤ min (‖u‖ₑ ^ 2) 1 := by
    intro u hu
    have h1 : min (‖u‖ₑ ^ 2) 1 = ENNReal.ofReal (min (‖u‖ ^ 2) 1) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg u), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_min]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu' : r ≤ ‖u‖ := by simpa using hu
    exact min_le_min (pow_le_pow_left₀ hr.le hu' 2) le_rfl
  have h1 : c * ν {u | r ≤ ‖u‖} = ∫⁻ u in {u | r ≤ ‖u‖}, c ∂ν := by
    rw [setLIntegral_const, mul_comm]
  have h2 : c * ν {u | r ≤ ‖u‖} < ∞ := by
    calc c * ν {u | r ≤ ‖u‖} = ∫⁻ u in {u | r ≤ ‖u‖}, c ∂ν := h1
      _ ≤ ∫⁻ u in {u | r ≤ ‖u‖}, min (‖u‖ₑ ^ 2) 1 ∂ν := setLIntegral_mono' hmem_meas hle
      _ ≤ ∫⁻ u, min (‖u‖ₑ ^ 2) 1 ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hν.lintegral_lt_top
  rcases ENNReal.mul_lt_top_iff.mp h2 with ⟨_, hfin⟩ | hc0 | hν0
  · exact hfin
  · exact (hc_pos.ne' hc0).elim
  · simp [hν0]

private lemma truncDrift_zero_eq (T : LevyTriple 1) (b : ℝ) (ν : Measure ℝ)
    (hdrift : T.drift = toEuclideanOne b) (hlevy : T.levy = ν.map toEuclideanOne)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    (T.truncDrift h) 0 = b - ∫ x in {x : ℝ | h < |x| ∧ |x| ≤ 1}, x ∂ν := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {u | h < ‖u‖ ∧ ‖u‖ ≤ 1}
  let S2 : Set (EuclideanSpace ℝ (Fin 1)) := {u | 1 < ‖u‖ ∧ ‖u‖ ≤ h}
  have hS2 : S2 = ∅ := by
    ext u
    simp only [S2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    linarith [hu.1, hu.2]
  have htrunc : T.truncDrift h =
      T.drift - (∫ u in S, u ∂T.levy) + (∫ u in S2, u ∂T.levy) := rfl
  rw [htrunc, hS2, Measure.restrict_empty, integral_zero_measure, add_zero]
  have hS_fin : T.levy S < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_norm_ge_lt_top_euclidean T.isLevyMeasure hh0)
    intro u hu
    simp only [S, Set.mem_ofPred_eq] at hu ⊢
    exact le_of_lt hu.1
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  let _ : IsFiniteMeasure (T.levy.restrict S) := isFiniteMeasure_restrict.mpr hS_fin.ne
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 1) => u) (T.levy.restrict S) := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hS_meas] with u hu
    simpa [Real.norm_eq_abs] using hu.2
  have hcoord : (∫ u in S, u ∂T.levy) 0 = ∫ u in S, u 0 ∂T.levy := by
    have hh := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm
      (φ := fun u : EuclideanSpace ℝ (Fin 1) => u) hint
    simpa [EuclideanSpace.coe_proj] using hh.symm
  have hmap : ∫ u in S, u 0 ∂T.levy = ∫ x in {x : ℝ | h < |x| ∧ |x| ≤ 1}, x ∂ν := by
    rw [hlevy]
    have haesm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 1) => u 0) (ν.map toEuclideanOne) :=
      (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0).aestronglyMeasurable
    rw [setIntegral_map hS_meas haesm continuous_toEuclideanOne.measurable.aemeasurable]
    have hpre : toEuclideanOne ⁻¹' S = {x : ℝ | h < |x| ∧ |x| ≤ 1} := by
      ext x
      simp [S, norm_toEuclideanOne]
    rw [hpre]
    simp only [toEuclideanOne_apply]
  have hsub_coord : (T.drift - (∫ u in S, u ∂T.levy)) 0 =
      T.drift 0 - (∫ u in S, u ∂T.levy) 0 := by simp
  rw [hsub_coord, hdrift, toEuclideanOne_apply, hcoord, hmap]

private lemma modifiedDrift_eq_truncDrift_add_integral (T : LevyTriple 1) (b : ℝ) (ν : Measure ℝ)
    (hdrift : T.drift = toEuclideanOne b) (hlevy : T.levy = ν.map toEuclideanOne)
    (hν : ν.IsLevyMeasure) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    modifiedDrift b ν = (T.truncDrift h) 0 +
      ∫ x, (x / (1 + x ^ 2) - x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν := by
  let g : ℝ → ℝ := fun x => x / (1 + x ^ 2) -
    x * ({x : ℝ | |x| ≤ 1}.indicator (fun _ => (1 : ℝ)) x)
  have hg_int : Integrable g ν := integrable_modifiedDrift_integrand hν
  have hmod : modifiedDrift b ν = b + ∫ x, g x ∂ν := by
    rw [modifiedDrift]
    congr 1
    congr 1 with x
    by_cases hx : |x| ≤ 1
    · have hmem : x ∈ {x : ℝ | |x| ≤ 1} := hx
      simp [g, Set.indicator_of_mem (s := {x : ℝ | |x| ≤ 1}) (a := x) hmem]
    · have hnot : x ∉ {x : ℝ | |x| ≤ 1} := hx
      simp [g, Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ 1}) (a := x) hnot]
  let S : Set ℝ := {x : ℝ | h < |x| ∧ |x| ≤ 1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  let t : ℝ → ℝ := fun x => x * (S.indicator (fun _ => (1 : ℝ)) x)
  have ht_int : Integrable t ν := by
    refine integrable_of_bound_and_zero_near_zero hν (M := 1) ?_ ?_ ?_
    · exact measurable_id.mul (measurable_const.indicator hS_meas)
    · intro x
      by_cases hx : x ∈ S
      · dsimp only [t]; rw [Set.indicator_of_mem (s := S) (a := x) hx, mul_one]
        have hx' : |x| ≤ 1 := hx.2
        simpa [Real.norm_eq_abs] using hx'
      · dsimp only [t]; rw [Set.indicator_of_notMem (s := S) (a := x) hx, mul_zero, abs_zero]
        norm_num
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh0] with x hx
      have hx' : |x| < h := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      have hnot : x ∉ S := by
        simp only [S, Set.mem_ofPred_eq, not_and]
        intro h1 h2
        linarith
      dsimp only [t]; rw [Set.indicator_of_notMem (s := S) (a := x) hnot, mul_zero]
  have ht_eq : ∫ x in S, x ∂ν = ∫ x, t x ∂ν := by
    rw [← integral_indicator hS_meas]
    congr 1 with x
    by_cases hx : x ∈ S
    · simp [t, Set.indicator_of_mem (s := S) (a := x) hx]
    · simp [t, Set.indicator_of_notMem (s := S) (a := x) hx]
  have hdt : (fun x : ℝ => x / (1 + x ^ 2) -
      x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) = fun x => g x + t x := by
    funext x
    by_cases hx : |x| ≤ h
    · have hx1 : |x| ≤ 1 := le_trans hx (le_of_lt hh1)
      have hSfalse : x ∉ S := by
        simp only [S, Set.mem_ofPred_eq, not_and]
        intro h1 h2
        linarith
      have hmem1 : x ∈ {x : ℝ | |x| ≤ 1} := hx1
      have hmemh : x ∈ {x : ℝ | |x| ≤ h} := hx
      simp [g, t, Set.indicator_of_mem (s := {x : ℝ | |x| ≤ 1}) (a := x) hmem1,
        Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hmemh,
        Set.indicator_of_notMem (s := S) (a := x) hSfalse]
    · have hnot : x ∉ {x : ℝ | |x| ≤ h} := hx
      by_cases hx1 : |x| ≤ 1
      · have hmemS : x ∈ S := ⟨lt_of_not_ge hx, hx1⟩
        have hmem1 : x ∈ {x : ℝ | |x| ≤ 1} := hx1
        simp [g, t, Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hnot,
          Set.indicator_of_mem (s := {x : ℝ | |x| ≤ 1}) (a := x) hmem1,
          Set.indicator_of_mem (s := S) (a := x) hmemS]
      · have hnotS : x ∉ S := fun hxS => hx1 hxS.2
        have hnot1 : x ∉ {x : ℝ | |x| ≤ 1} := hx1
        simp [g, t, Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hnot,
          Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ 1}) (a := x) hnot1,
          Set.indicator_of_notMem (s := S) (a := x) hnotS]
  have htr : (T.truncDrift h) 0 = b - ∫ x in S, x ∂ν :=
    truncDrift_zero_eq T b ν hdrift hlevy hh0 hh1
  rw [hmod, htr, hdt, integral_add hg_int ht_int, ht_eq]
  ring

private lemma tendsto_integral_k_f
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n, ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n ≤ K)
    (hK₀ : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ ≤ K)
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
      f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν n) atTop
      (𝓝 (∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
      f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν₀)) := by
  let kf : ℝ → ℝ := fun x => f x * (x ^ 2 / (1 + x ^ 2)) -
    f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))
  change Tendsto (fun n ↦ ∫ x, kf x ∂ν n) atTop (𝓝 (∫ x, kf x ∂ν₀))
  have hS_meas : MeasurableSet {x : ℝ | |x| ≤ h} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hkf_meas : Measurable kf := by
    dsimp only [kf]
    have hfrac : Measurable (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) :=
      (measurable_id.pow_const 2).div (measurable_const.add (measurable_id.pow_const 2))
    exact (f.continuous.measurable.mul hfrac).sub
      (measurable_const.mul (measurable_id.pow_const 2 |>.mul
        (measurable_const.indicator hS_meas)))
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := ε₀ / (2 * K + 3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcont0 : ContinuousAt f 0 := f.continuous.continuousAt
  obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (by positivity)
  let δ2 : ℝ := ε / (2 * (|f 0| + 1))
  let δ : ℝ := min (δ1 / 2) (min (h / 2) (min 1 δ2))
  have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (by dsimp [δ2]; positivity)))
  have hδ_lt_δ1 : δ < δ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ < h := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1le : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2le : δ ≤ δ2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf_close : ∀ x, |x| ≤ δ → |f x - f 0| ≤ ε / 2 := by
    intro x hx
    have hx' : dist x 0 < δ1 := by
      simpa only [Real.dist_eq, sub_zero] using (lt_of_le_of_lt hx hδ_lt_δ1)
    exact (hδ1 hx').le
  have hδ2_sq : |f 0| * δ ^ 2 ≤ ε / 2 := by
    have hδsq : δ ^ 2 ≤ δ := by nlinarith [hδpos, hδ1le]
    have h1 : |f 0| * δ ^ 2 ≤ |f 0| * δ := mul_le_mul_of_nonneg_left hδsq (abs_nonneg _)
    have h2 : |f 0| * δ ≤ |f 0| * δ2 := mul_le_mul_of_nonneg_left hδ2le (abs_nonneg _)
    have h3 : |f 0| * δ2 ≤ ε / 2 := by
      dsimp [δ2]
      rw [mul_div_assoc']
      have hden : (0 : ℝ) < 2 * (|f 0| + 1) := by positivity
      have hfrac : |f 0| / (2 * (|f 0| + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]; nlinarith [abs_nonneg (f 0)]
      calc |f 0| * ε / (2 * (|f 0| + 1)) = (|f 0| / (2 * (|f 0| + 1))) * ε := by ring
        _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hfrac hε.le
        _ = ε / 2 := by ring
    linarith
  have hk_small : ∀ x, |x| ≤ δ → |kf x| ≤ ε * x ^ 2 := by
    intro x hx
    have hxh : |x| ≤ h := le_trans hx (le_of_lt hδh)
    dsimp only [kf]
    rw [Set.indicator_of_mem (a := x) hxh, mul_one]
    have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have heq : f x * (x ^ 2 / (1 + x ^ 2)) - f 0 * x ^ 2 =
        (f x - f 0) * (x ^ 2 / (1 + x ^ 2)) - f 0 * (x ^ 4 / (1 + x ^ 2)) := by
      field_simp
      ring
    rw [heq]
    have h1 : |(f x - f 0) * (x ^ 2 / (1 + x ^ 2))| ≤ (ε / 2) * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / (1 + x ^ 2))]
      have hfn : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 := by
        rw [div_le_iff₀ hden]
        nlinarith [sq_nonneg x]
      have h1a : |f x - f 0| * (x ^ 2 / (1 + x ^ 2)) ≤
          (ε / 2) * (x ^ 2 / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_right (hf_close x hx) (by positivity)
      have h1b : (ε / 2) * (x ^ 2 / (1 + x ^ 2)) ≤ (ε / 2) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hfn (by positivity)
      linarith
    have h2 : |f 0 * (x ^ 4 / (1 + x ^ 2))| ≤ (ε / 2) * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4 / (1 + x ^ 2))]
      have hx2le : x ^ 2 ≤ δ ^ 2 := by
        have h1 : |x| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
        simpa [sq_abs] using h1
      have hfrac : x ^ 4 / (1 + x ^ 2) ≤ δ ^ 2 * x ^ 2 := by
        rw [div_le_iff₀ hden]
        have hle1 : x ^ 4 ≤ δ ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x, hx2le]
        have hle2 : δ ^ 2 * x ^ 2 ≤ δ ^ 2 * x ^ 2 * (1 + x ^ 2) := by
          have hsq : 0 ≤ δ ^ 2 * x ^ 2 * x ^ 2 :=
            mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg x)) (sq_nonneg x)
          nlinarith [hsq]
        linarith
      have h2a : |f 0| * (x ^ 4 / (1 + x ^ 2)) ≤ |f 0| * (δ ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      have h2b : |f 0| * (δ ^ 2 * x ^ 2) = (|f 0| * δ ^ 2) * x ^ 2 := by ring
      have h2c : (|f 0| * δ ^ 2) * x ^ 2 ≤ (ε / 2) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hδ2_sq (sq_nonneg x)
      linarith
    rw [abs_le]
    constructor
    · have hA := abs_le.mp h1
      have hB := abs_le.mp h2
      linarith [hA.1, hA.2, hB.1, hB.2]
    · have hA := abs_le.mp h1
      have hB := abs_le.mp h2
      linarith [hA.1, hA.2, hB.1, hB.2]
  let η : ℝ → ℝ := fun x => realCutoff (δ / 2) (δ / 2) x
  have hη_cont : Continuous η := continuous_realCutoff (δ / 2) (δ / 2)
  have hη_zero : ∀ x, |x| ≤ δ / 2 → η x = 0 := by
    intro x hx
    dsimp only [η]
    rw [realCutoff_eq_zero_of_abs_le (by positivity : 0 < δ / 2) hx]
  have hη_one : ∀ x, δ ≤ |x| → η x = 1 := by
    intro x hx
    dsimp only [η]
    exact realCutoff_eq_one_of_le_abs (by positivity : 0 < δ / 2) (by linarith [hx])
  have hη_bound : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x =>
    ⟨realCutoff_nonneg _ _ x, realCutoff_le_one _ _ x⟩
  have hn_bound : ∀ x, |(1 - η x) * kf x| ≤
      ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : |x| ≤ δ
    · have hxh : |x| ≤ h := le_trans hx (le_of_lt hδh)
      rw [Set.indicator_of_mem (a := x) hxh, mul_one]
      have hηx := hη_bound x
      have h1 : |1 - η x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hηx.2])]
        linarith [hηx.1]
      calc |(1 - η x) * kf x| = |1 - η x| * |kf x| := abs_mul _ _
        _ ≤ 1 * |kf x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |kf x| := one_mul _
        _ ≤ ε * x ^ 2 := hk_small x hx
    · have hx' : δ ≤ |x| := le_of_lt (lt_of_not_ge hx)
      rw [hη_one x hx', sub_self, zero_mul, abs_zero]
      refine mul_nonneg hε.le (mul_nonneg (sq_nonneg x) ?_)
      by_cases hxh : x ∈ {x : ℝ | |x| ≤ h}
      · rw [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hxh]; norm_num
      · rw [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hxh]
  have hn_int (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      Integrable (fun x => (1 - η x) * kf x) μ := by
    refine ((integrable_sq_indicator_abs_le hμ (le_of_lt hh1)).const_mul ε).mono'
      ((measurable_const.sub hη_cont.measurable).mul hkf_meas).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hn_bound x
  have hn_bound_int (μ : Measure ℝ) (hμ : μ.IsLevyMeasure)
      (hKμ : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ ≤ K) :
      |∫ x, (1 - η x) * kf x ∂μ| ≤ ε * K := by
    have h1 : |∫ x, (1 - η x) * kf x ∂μ| ≤ ∫ x, |(1 - η x) * kf x| ∂μ :=
      abs_integral_le_integral_abs
    have h2 : ∫ x, |(1 - η x) * kf x| ∂μ ≤
        ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ :=
      integral_mono (hn_int μ hμ).abs
        ((integrable_sq_indicator_abs_le hμ (le_of_lt hh1)).const_mul ε)
        (fun x => hn_bound x)
    have h3 : ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ =
        ε * ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ := by
      rw [integral_const_mul, ← integral_indicator hS_meas]
      congr 2 with x
      by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
      · simp [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
      · simp [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
    calc
      |∫ x, (1 - η x) * kf x ∂μ| ≤ ∫ x, |(1 - η x) * kf x| ∂μ := h1
      _ ≤ ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ := h2
      _ = ε * ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ := h3
      _ ≤ ε * K := mul_le_mul_of_nonneg_left hKμ hε.le
  let g1 : ℝ → ℝ := fun x => η x * (f x * (x ^ 2 / (1 + x ^ 2)))
  let g2 : ℝ → ℝ := fun x => η x * x ^ 2
  have hg1_cont : Continuous g1 :=
    hη_cont.mul (f.continuous.mul ((continuous_id.pow 2).div
      (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)))
  have hg2_cont : Continuous g2 := hη_cont.mul (continuous_id.pow 2)
  have hg1_zero : ∀ᶠ x in 𝓝 0, g1 x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
    have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
    dsimp only [g1]
    rw [hη_zero x hx', zero_mul]
  have hg2_zero : ∀ᶠ x in 𝓝 0, g2 x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
    have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
    dsimp only [g2]
    rw [hη_zero x hx', zero_mul]
  have hg1_bound : ∀ x, |g1 x| ≤ ‖f‖ := by
    intro x
    dsimp only [g1]
    rw [abs_mul, abs_of_nonneg (hη_bound x).1]
    have hf : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have hfrac : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    calc η x * |f x * (x ^ 2 / (1 + x ^ 2))|
        = η x * (|f x| * (x ^ 2 / (1 + x ^ 2))) := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / (1 + x ^ 2))]
      _ ≤ 1 * (‖f‖ * 1) := by
            apply mul_le_mul (hη_bound x).2 (mul_le_mul hf hfrac (by positivity) (norm_nonneg f))
              (mul_nonneg (abs_nonneg _) (by positivity)) (by norm_num)
      _ = ‖f‖ := by ring
  have hg2_bound : ∀ x, |x| ≤ h → |g2 x| ≤ h ^ 2 := by
    intro x hx
    dsimp only [g2]
    rw [abs_mul, abs_of_nonneg (hη_bound x).1]
    calc η x * |x ^ 2| ≤ 1 * h ^ 2 := by
          apply mul_le_mul (hη_bound x).2 ?_ (abs_nonneg _) (by norm_num)
          rw [abs_of_nonneg (sq_nonneg x)]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ = h ^ 2 := one_mul _
  have hg1_lim := tendsto_integral_bounded_vanishing hν hν₀ hv htail hh0 hνh
    hg1_cont hg1_zero hg1_bound (norm_nonneg f)
  have hg2_lim := tendsto_setIntegral_abs_le_local hν hν₀ hv htail hh0 hνh
    hg2_cont hg2_zero hg2_bound (sq_nonneg h)
  have hg1_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → Integrable g1 μ := fun μ hμ =>
    integrable_of_bound_and_zero_near_zero hμ hg1_cont.measurable hg1_bound hg1_zero
  have hg2ind_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure →
      Integrable (fun x => g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) μ := by
    intro μ hμ
    refine integrable_of_bound_and_zero_near_zero hμ (M := h ^ 2) ?_ ?_ ?_
    · exact hg2_cont.measurable.mul (measurable_const.indicator hS_meas)
    · intro x
      by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
      · rw [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx, mul_one]
        exact hg2_bound x hx
      · rw [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx, mul_zero, abs_zero]
        positivity
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
      have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
      dsimp only [g2]
      rw [hη_zero x hx', zero_mul, zero_mul]
  have hfar_eq (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, η x * kf x ∂μ = (∫ x, g1 x ∂μ) - f 0 * (∫ x in {x : ℝ | |x| ≤ h}, g2 x ∂μ) := by
    have hηkf : (fun x => η x * kf x) = fun x => g1 x -
        f 0 * (g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
      funext x
      dsimp only [g1, g2, kf]
      ring
    rw [hηkf, integral_sub (hg1_int μ hμ) ((hg2ind_int μ hμ).const_mul (f 0)),
      integral_const_mul]
    congr 2
    rw [← integral_indicator hS_meas]
    congr 1 with x
    by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
    · simp [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
    · simp [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
  have hfar_lim : Tendsto (fun n ↦ ∫ x, η x * kf x ∂ν n) atTop (𝓝 (∫ x, η x * kf x ∂ν₀)) := by
    have hsub := hg1_lim.sub (hg2_lim.const_mul (f 0))
    have hsub' : Tendsto (fun n ↦ (∫ x, g1 x ∂ν n) -
        f 0 * (∫ x in {x : ℝ | |x| ≤ h}, g2 x ∂ν n)) atTop
        (𝓝 (∫ x, η x * kf x ∂ν₀)) := by
      simpa only [hfar_eq ν₀ hν₀] using hsub
    exact hsub'.congr' (Eventually.of_forall fun n => (hfar_eq (ν n) (hν n)).symm)
  have hsplit (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, kf x ∂μ = (∫ x, (1 - η x) * kf x ∂μ) + (∫ x, η x * kf x ∂μ) := by
    have hfar_int : Integrable (fun x => η x * kf x) μ := by
      have hηkf : (fun x => η x * kf x) = fun x => g1 x -
          f 0 * (g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
        funext x; dsimp only [g1, g2, kf]; ring
      rw [hηkf]
      exact (hg1_int μ hμ).sub ((hg2ind_int μ hμ).const_mul (f 0))
    have hkf_int : Integrable kf μ := by
      have hkf_eq : kf = fun x => (1 - η x) * kf x + η x * kf x := by
        funext x; ring
      rw [hkf_eq]
      exact (hn_int μ hμ).add hfar_int
    have hpoint : kf = fun x => (1 - η x) * kf x + η x * kf x := by funext x; ring
    calc
      ∫ x, kf x ∂μ = ∫ x, ((1 - η x) * kf x + η x * kf x) ∂μ :=
        congrArg (fun g => ∫ x, g x ∂μ) hpoint
      _ = (∫ x, (1 - η x) * kf x ∂μ) + (∫ x, η x * kf x ∂μ) :=
            integral_add (hn_int μ hμ) hfar_int
  have hfar_close := Metric.tendsto_atTop.mp hfar_lim ε hε
  obtain ⟨N, hN⟩ := hfar_close
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  have hdist' : |(∫ x, η x * kf x ∂ν n) - (∫ x, η x * kf x ∂ν₀)| < ε := by
    simpa [Real.dist_eq] using hdist
  have hn_n := hn_bound_int (ν n) (hν n) (hK n)
  have hn_0 := hn_bound_int ν₀ hν₀ hK₀
  have hε_eq : ε₀ = ε * (2 * K + 3) := by
    dsimp [ε]
    have hden : (0 : ℝ) < 2 * K + 3 := by linarith
    field_simp
  rw [hsplit (ν n) (hν n), hsplit ν₀ hν₀, Real.dist_eq, abs_lt]
  have h1 := abs_le.mp hn_n
  have h2 := abs_le.mp hn_0
  have h3 := abs_lt.mp hdist'
  constructor <;> linarith [h1.left, h1.right, h2.left, h2.right, h3.left, h3.right, hK0, hε_eq]

private lemma tendsto_integral_d_h
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne))
    (htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hνh : ν₀ {x : ℝ | |x| = h} = 0)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n, ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n ≤ K)
    (hK₀ : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ ≤ K) :
    Tendsto (fun n ↦ ∫ x, (x / (1 + x ^ 2) -
      x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν n) atTop
      (𝓝 (∫ x, (x / (1 + x ^ 2) -
      x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν₀)) := by
  let dh : ℝ → ℝ := fun x => x / (1 + x ^ 2) -
    x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)
  change Tendsto (fun n ↦ ∫ x, dh x ∂ν n) atTop (𝓝 (∫ x, dh x ∂ν₀))
  have hS_meas : MeasurableSet {x : ℝ | |x| ≤ h} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hdh_meas : Measurable dh := by
    dsimp only [dh]
    have hcont : Continuous (fun x : ℝ => x / (1 + x ^ 2)) :=
      continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
    exact hcont.measurable.sub (measurable_id.mul (measurable_const.indicator hS_meas))
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := ε₀ / (2 * K + 3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ : ℝ := min (h / 2) (min 1 ε)
  have hδpos : 0 < δ := lt_min (by positivity) (lt_min one_pos hε)
  have hδh : δ < h := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ1le : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hdh_small : ∀ x, |x| ≤ δ → |dh x| ≤ ε * x ^ 2 := by
    intro x hx
    have hxh : |x| ≤ h := le_trans hx (le_of_lt hδh)
    dsimp only [dh]
    rw [Set.indicator_of_mem (a := x) hxh, mul_one]
    have heq : x / (1 + x ^ 2) - x = -(x ^ 3) / (1 + x ^ 2) := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    have hle1 : |x| ^ 3 / (1 + x ^ 2) ≤ |x| ^ 3 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
      have hnn : 0 ≤ |x| ^ 3 := by positivity
      nlinarith [hnn, sq_nonneg |x|]
    have hle2 : |x| ^ 3 ≤ ε * x ^ 2 := by
      rw [← sq_abs x]
      have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_trans hx hδε) (sq_nonneg |x|)
    linarith
  let η : ℝ → ℝ := fun x => realCutoff (δ / 2) (δ / 2) x
  have hη_cont : Continuous η := continuous_realCutoff (δ / 2) (δ / 2)
  have hη_zero : ∀ x, |x| ≤ δ / 2 → η x = 0 := by
    intro x hx; dsimp only [η]; rw [realCutoff_eq_zero_of_abs_le (by positivity) hx]
  have hη_one : ∀ x, δ ≤ |x| → η x = 1 := by
    intro x hx; dsimp only [η]
    exact realCutoff_eq_one_of_le_abs (by positivity) (by linarith [hx])
  have hη_bound : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x =>
    ⟨realCutoff_nonneg _ _ x, realCutoff_le_one _ _ x⟩
  have hn_bound : ∀ x, |(1 - η x) * dh x| ≤
      ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : |x| ≤ δ
    · have hxh : |x| ≤ h := le_trans hx (le_of_lt hδh)
      rw [Set.indicator_of_mem (a := x) hxh, mul_one]
      have hηx := hη_bound x
      have h1 : |1 - η x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hηx.2])]; linarith [hηx.1]
      calc |(1 - η x) * dh x| = |1 - η x| * |dh x| := abs_mul _ _
        _ ≤ 1 * |dh x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |dh x| := one_mul _
        _ ≤ ε * x ^ 2 := hdh_small x hx
    · have hx' : δ ≤ |x| := le_of_lt (lt_of_not_ge hx)
      rw [hη_one x hx', sub_self, zero_mul, abs_zero]
      refine mul_nonneg hε.le (mul_nonneg (sq_nonneg x) ?_)
      by_cases hxh : x ∈ {x : ℝ | |x| ≤ h}
      · rw [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hxh]; norm_num
      · rw [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hxh]
  have hn_int (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      Integrable (fun x => (1 - η x) * dh x) μ := by
    refine ((integrable_sq_indicator_abs_le hμ (le_of_lt hh1)).const_mul ε).mono'
      ((measurable_const.sub hη_cont.measurable).mul hdh_meas).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hn_bound x
  have hn_bound_int (μ : Measure ℝ) (hμ : μ.IsLevyMeasure)
      (hKμ : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ ≤ K) :
      |∫ x, (1 - η x) * dh x ∂μ| ≤ ε * K := by
    have h1 : |∫ x, (1 - η x) * dh x ∂μ| ≤ ∫ x, |(1 - η x) * dh x| ∂μ :=
      abs_integral_le_integral_abs
    have h2 : ∫ x, |(1 - η x) * dh x| ∂μ ≤
        ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ :=
      integral_mono (hn_int μ hμ).abs
        ((integrable_sq_indicator_abs_le hμ (le_of_lt hh1)).const_mul ε)
        (fun x => hn_bound x)
    have h3 : ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ =
        ε * ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ := by
      rw [integral_const_mul, ← integral_indicator hS_meas]
      congr 2 with x
      by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
      · simp [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
      · simp [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
    calc
      |∫ x, (1 - η x) * dh x ∂μ| ≤ ∫ x, |(1 - η x) * dh x| ∂μ := h1
      _ ≤ ∫ x, ε * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂μ := h2
      _ = ε * ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂μ := h3
      _ ≤ ε * K := mul_le_mul_of_nonneg_left hKμ hε.le
  let g1 : ℝ → ℝ := fun x => η x * (x / (1 + x ^ 2))
  let g2 : ℝ → ℝ := fun x => η x * x
  have hg1_cont : Continuous g1 :=
    hη_cont.mul (continuous_id.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by positivity))
  have hg2_cont : Continuous g2 := hη_cont.mul continuous_id
  have hg1_zero : ∀ᶠ x in 𝓝 0, g1 x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
    have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
    dsimp only [g1]; rw [hη_zero x hx', zero_mul]
  have hg2_zero : ∀ᶠ x in 𝓝 0, g2 x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
    have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
    dsimp only [g2]; rw [hη_zero x hx', zero_mul]
  have hg1_bound : ∀ x, |g1 x| ≤ 1 := by
    intro x
    dsimp only [g1]
    rw [abs_mul, abs_of_nonneg (hη_bound x).1]
    have h1 : |x| / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
    calc η x * |x / (1 + x ^ 2)| ≤ 1 * 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
          exact mul_le_mul (hη_bound x).2 h1 (by positivity) (by norm_num)
      _ = 1 := mul_one _
  have hg2_bound : ∀ x, |x| ≤ h → |g2 x| ≤ h := by
    intro x hx
    dsimp only [g2]
    rw [abs_mul, abs_of_nonneg (hη_bound x).1]
    calc η x * |x| ≤ 1 * h := by
          exact mul_le_mul (hη_bound x).2 hx (abs_nonneg _) (by norm_num)
      _ = h := one_mul _
  have hg1_lim := tendsto_integral_bounded_vanishing hν hν₀ hv htail hh0 hνh
    hg1_cont hg1_zero hg1_bound zero_le_one
  have hg2_lim := tendsto_setIntegral_abs_le_local hν hν₀ hv htail hh0 hνh
    hg2_cont hg2_zero hg2_bound hh0.le
  have hg1_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure → Integrable g1 μ := fun μ hμ =>
    integrable_of_bound_and_zero_near_zero hμ hg1_cont.measurable hg1_bound hg1_zero
  have hg2ind_int : ∀ (μ : Measure ℝ), μ.IsLevyMeasure →
      Integrable (fun x => g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) μ := by
    intro μ hμ
    refine integrable_of_bound_and_zero_near_zero hμ (M := h) ?_ ?_ ?_
    · exact hg2_cont.measurable.mul (measurable_const.indicator hS_meas)
    · intro x
      by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
      · rw [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx, mul_one]
        exact hg2_bound x hx
      · rw [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx, mul_zero, abs_zero]
        exact hh0.le
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)] with x hx
      have hx' : |x| ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
      dsimp only [g2]; rw [hη_zero x hx', zero_mul, zero_mul]
  have hfar_eq (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, η x * dh x ∂μ = (∫ x, g1 x ∂μ) - (∫ x in {x : ℝ | |x| ≤ h}, g2 x ∂μ) := by
    have hηdh : (fun x => η x * dh x) = fun x => g1 x -
        (g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
      funext x; dsimp only [g1, g2, dh]; ring
    have hEq : (∫ x, g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x) ∂μ) =
        ∫ x in {x : ℝ | |x| ≤ h}, g2 x ∂μ := by
      rw [← integral_indicator hS_meas]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ {x : ℝ | |x| ≤ h}
      · simp [Set.indicator_of_mem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
      · simp [Set.indicator_of_notMem (s := {x : ℝ | |x| ≤ h}) (a := x) hx]
    rw [hηdh, integral_sub (hg1_int μ hμ) (hg2ind_int μ hμ), hEq]
  have hfar_lim : Tendsto (fun n ↦ ∫ x, η x * dh x ∂ν n) atTop (𝓝 (∫ x, η x * dh x ∂ν₀)) := by
    have hsub := hg1_lim.sub hg2_lim
    have hsub' : Tendsto (fun n ↦ (∫ x, g1 x ∂ν n) -
        (∫ x in {x : ℝ | |x| ≤ h}, g2 x ∂ν n)) atTop (𝓝 (∫ x, η x * dh x ∂ν₀)) := by
      simpa only [hfar_eq ν₀ hν₀] using hsub
    exact hsub'.congr' (Eventually.of_forall fun n => (hfar_eq (ν n) (hν n)).symm)
  have hsplit (μ : Measure ℝ) (hμ : μ.IsLevyMeasure) :
      ∫ x, dh x ∂μ = (∫ x, (1 - η x) * dh x ∂μ) + (∫ x, η x * dh x ∂μ) := by
    have hfar_int : Integrable (fun x => η x * dh x) μ := by
      have hηdh : (fun x => η x * dh x) = fun x => g1 x -
          (g2 x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) := by
        funext x; dsimp only [g1, g2, dh]; ring
      rw [hηdh]
      exact (hg1_int μ hμ).sub (hg2ind_int μ hμ)
    have hpoint : dh = fun x => (1 - η x) * dh x + η x * dh x := by funext x; ring
    calc
      ∫ x, dh x ∂μ = ∫ x, ((1 - η x) * dh x + η x * dh x) ∂μ :=
        congrArg (fun g => ∫ x, g x ∂μ) hpoint
      _ = (∫ x, (1 - η x) * dh x ∂μ) + (∫ x, η x * dh x ∂μ) :=
            integral_add (hn_int μ hμ) hfar_int
  have hfar_close := Metric.tendsto_atTop.mp hfar_lim ε hε
  obtain ⟨N, hN⟩ := hfar_close
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  have hdist' : |(∫ x, η x * dh x ∂ν n) - (∫ x, η x * dh x ∂ν₀)| < ε := by
    simpa [Real.dist_eq] using hdist
  have hn_n := hn_bound_int (ν n) (hν n) (hK n)
  have hn_0 := hn_bound_int ν₀ hν₀ hK₀
  have hε_eq : ε₀ = ε * (2 * K + 3) := by
    dsimp [ε]
    have hden : (0 : ℝ) < 2 * K + 3 := by linarith
    field_simp
  rw [hsplit (ν n) (hν n), hsplit ν₀ hν₀, Real.dist_eq, abs_lt]
  have h1 := abs_le.mp hn_n
  have h2 := abs_le.mp hn_0
  have h3 := abs_lt.mp hdist'
  constructor <;> linarith [h1.left, h1.right, h2.left, h2.right, h3.left, h3.right, hK0, hε_eq]

private lemma tendsto_of_modifiedCharacteristics_onlyIf
    {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {b : ℕ → ℝ} {b₀ : ℝ}
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    {T : ℕ → LevyTriple 1} {T₀ : LevyTriple 1}
    (hcov : ∀ n, (T n).cov = fun _ _ ↦ (a n : ℝ))
    (hdrift : ∀ n, (T n).drift = toEuclideanOne (b n))
    (hlevy : ∀ n, (T n).levy = (ν n).map toEuclideanOne)
    (hT : ∀ n u, charFun ((μ n : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent (T n) u))
    (hcov₀ : T₀.cov = fun _ _ ↦ (a₀ : ℝ))
    (hdrift₀ : T₀.drift = toEuclideanOne b₀)
    (hlevy₀ : T₀.levy = ν₀.map toEuclideanOne)
    (hT₀ : ∀ u, charFun ((μ₀ : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent T₀ u))
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedMeasure a₀ ν₀)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    Tendsto (fun n ↦ modifiedDrift (b n) (ν n)) atTop (𝓝 (modifiedDrift b₀ ν₀)) ∧
      Tendsto ρ atTop (𝓝 ρ₀) := by
  have hμmap : Tendsto (fun n ↦ (μ n).map toEuclideanOne) atTop (𝓝 (μ₀.map toEuclideanOne)) :=
    tendsto_map_toEuclideanOne_iff.mpr hμ
  obtain ⟨h, hh0, hh1, hsphere⟩ := exists_radius_not_mem_sphere T₀.isLevyMeasure
  have htrunc := (tendsto_iff_of_levyExponent (μ := fun n ↦ (μ n).map toEuclideanOne)
    (μ₀ := μ₀.map toEuclideanOne) (T := T) (T₀ := T₀) (h := h) hT hT₀ hh0 hsphere).mp hμmap
  obtain ⟨hA, hB, hvE⟩ := htrunc
  have hν : ∀ n, (ν n).IsLevyMeasure := fun n =>
    isLevyMeasure_of_map_toEuclideanOne (by simpa only [hlevy n] using (T n).isLevyMeasure)
  have hν₀ : ν₀.IsLevyMeasure :=
    isLevyMeasure_of_map_toEuclideanOne (by simpa only [hlevy₀] using T₀.isLevyMeasure)
  have hνh : ν₀ {x : ℝ | |x| = h} = 0 :=
    map_sphere_eq_zero (by simpa only [← hlevy₀] using hsphere)
  have hv : TendstoPunctured (fun n ↦ (ν n).map toEuclideanOne) atTop (ν₀.map toEuclideanOne) := by
    simpa only [← hlevy, ← hlevy₀] using hvE
  have htail0 : Tendsto (fun R : ℝ ↦ ⨆ n, (T n).levy {x : EuclideanSpace ℝ (Fin 1) | R < ‖x‖})
      atTop (𝓝 0) :=
    tendsto_iSup_levy_tail (μ := fun n ↦ (μ n).map toEuclideanOne)
      (μ₀ := μ₀.map toEuclideanOne) (T := T) hT hμmap
  have htailE : Tendsto (fun R : ℝ ↦ ⨆ n,
      (ν n).map toEuclideanOne {x : EuclideanSpace ℝ (Fin 1) | R < ‖x‖}) atTop (𝓝 0) := by
    simpa only [hlevy] using htail0
  have htail : ∀ ε > 0, ∃ R > 0, (∀ n, ν n {x : ℝ | R < |x|} < ENNReal.ofReal ε) ∧
      ν₀ {x : ℝ | R < |x|} < ENNReal.ofReal ε :=
    fun ε hε => exists_tail_small hν₀ htailE hε
  have hA_real : Tendsto (fun n ↦ (a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n) atTop
      (𝓝 ((a₀ : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀)) := by
    have hA00 : Tendsto (fun n ↦ ((T n).truncCov h) 0 0) atTop (𝓝 ((T₀.truncCov h) 0 0)) :=
      ((continuous_apply_apply 0 0).tendsto _).comp hA
    have h1 : (fun n ↦ ((T n).truncCov h) 0 0) =
        fun n ↦ (a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n := by
      funext n
      exact truncCov_zero_zero_eq (T n) (a n) (ν n) (hcov n) (hlevy n) h
    have h2 : ((T₀.truncCov h) 0 0) =
        (a₀ : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ :=
      truncCov_zero_zero_eq T₀ a₀ ν₀ hcov₀ hlevy₀ h
    rwa [h1, h2] at hA00
  obtain ⟨K, hKle, hK0le⟩ := exists_forall_le_of_tendsto hA_real
  let K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hK_n : ∀ n, ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n ≤ K' := by
    intro n
    have ha : (0 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast (a n).2
    have h1 : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n ≤
        (a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n := by linarith
    exact h1.trans ((hKle n).trans (le_max_left K 0))
  have hK_0 : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ ≤ K' := by
    have ha : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (a₀).2
    have h1 : ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ ≤
        (a₀ : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀ := by linarith
    exact h1.trans (hK0le.trans (le_max_left K 0))
  have hd_lim := tendsto_integral_d_h hν hν₀ hv htail hh0 hh1 hνh hK'0 hK_n hK_0
  have hmodDrift : Tendsto (fun n ↦ modifiedDrift (b n) (ν n)) atTop (𝓝 (modifiedDrift b₀ ν₀)) := by
    have hcoord_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) => u 0) := by fun_prop
    have htrunc_lim : Tendsto (fun n ↦ (T n).truncDrift h 0) atTop
        (𝓝 ((T₀.truncDrift h) 0)) :=
      (hcoord_cont.tendsto _).comp hB
    have hmod_eq (n : ℕ) : modifiedDrift (b n) (ν n) =
        (T n).truncDrift h 0 + ∫ x, (x / (1 + x ^ 2) -
          x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν n :=
      modifiedDrift_eq_truncDrift_add_integral (T n) (b n) (ν n) (hdrift n) (hlevy n)
        (hν n) hh0 hh1
    have hmod_eq₀ : modifiedDrift b₀ ν₀ =
        (T₀.truncDrift h) 0 + ∫ x, (x / (1 + x ^ 2) -
          x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν₀ :=
      modifiedDrift_eq_truncDrift_add_integral T₀ b₀ ν₀ hdrift₀ hlevy₀ hν₀ hh0 hh1
    have hsum := htrunc_lim.add hd_lim
    have hsum' : Tendsto (fun n ↦ (T n).truncDrift h 0 + ∫ x, (x / (1 + x ^ 2) -
        x * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x)) ∂ν n) atTop
        (𝓝 (modifiedDrift b₀ ν₀)) := by
      simpa only [hmod_eq₀] using hsum
    exact hsum'.congr' (Eventually.of_forall fun n => (hmod_eq n).symm)
  have hρlim : Tendsto ρ atTop (𝓝 ρ₀) := by
    refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto).mpr ?_
    intro f
    have hfin_n (n : ℕ) : IsFiniteMeasure (modifiedMeasure (a n) (ν n)) := by
      rw [← hρ n]; exact (ρ n).prop
    have hfin₀ : IsFiniteMeasure (modifiedMeasure a₀ ν₀) := by
      rw [← hρ₀]; exact ρ₀.prop
    have hdec_n (n : ℕ) : ∫ x, f x ∂((ρ n : Measure ℝ)) =
        f 0 * ((a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n) +
          ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
            f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν n := by
      rw [hρ n]
      exact integral_modifiedMeasure_eq_decompose (hν n) (hfin_n n) f hh1
    have hdec₀ : ∫ x, f x ∂((ρ₀ : Measure ℝ)) =
        f 0 * ((a₀ : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀) +
          ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
            f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν₀ := by
      rw [hρ₀]
      exact integral_modifiedMeasure_eq_decompose hν₀ hfin₀ f hh1
    have hA_lim : Tendsto (fun n ↦ f 0 * ((a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n))
        atTop (𝓝 (f 0 * ((a₀ : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν₀))) :=
      ((continuous_const.mul continuous_id :
        Continuous fun y : ℝ => f 0 * y).tendsto _).comp hA_real
    have hk_lim := tendsto_integral_k_f hν hν₀ hv htail hh0 hh1 hνh hK'0 hK_n hK_0 f
    have hsum := hA_lim.add hk_lim
    have hsum' : Tendsto (fun n ↦ f 0 * ((a n : ℝ) + ∫ x in {x : ℝ | |x| ≤ h}, x ^ 2 ∂ν n) +
        ∫ x, (f x * (x ^ 2 / (1 + x ^ 2)) -
          f 0 * (x ^ 2 * ({x : ℝ | |x| ≤ h}.indicator (fun _ => (1 : ℝ)) x))) ∂ν n) atTop
        (𝓝 (∫ x, f x ∂((ρ₀ : Measure ℝ)))) := by
      rw [hdec₀]
      exact hsum
    exact hsum'.congr' (Eventually.of_forall fun n => (hdec_n n).symm)
  exact ⟨hmodDrift, hρlim⟩

/-- [kallenberg2021], Lemma 7.8: weak convergence of laws on `ℝ` with real characteristics
`(a, b, ν)` is equivalent to convergence of the modified drifts and of the modified finite measures.
-/
theorem tendsto_iff_modifiedCharacteristics_of {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {a : ℕ → ℝ≥0} {a₀ : ℝ≥0} {b : ℕ → ℝ} {b₀ : ℝ}
    {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} {T : ℕ → LevyTriple 1} {T₀ : LevyTriple 1}
    (hcov : ∀ n, (T n).cov = fun _ _ ↦ (a n : ℝ)) (hdrift : ∀ n, (T n).drift = toEuclideanOne (b n))
    (hlevy : ∀ n, (T n).levy = (ν n).map toEuclideanOne)
    (hT : ∀ n u, charFun ((μ n : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent (T n) u))
    (hcov₀ : T₀.cov = fun _ _ ↦ (a₀ : ℝ)) (hdrift₀ : T₀.drift = toEuclideanOne b₀)
    (hlevy₀ : T₀.levy = ν₀.map toEuclideanOne)
    (hT₀ : ∀ u, charFun ((μ₀ : Measure ℝ).map toEuclideanOne) u = cexp (levyExponent T₀ u))
    {ρ : ℕ → FiniteMeasure ℝ} {ρ₀ : FiniteMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ) = modifiedMeasure (a n) (ν n))
    (hρ₀ : (ρ₀ : Measure ℝ) = modifiedMeasure a₀ ν₀) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ modifiedDrift (b n) (ν n)) atTop (𝓝 (modifiedDrift b₀ ν₀)) ∧
        Tendsto ρ atTop (𝓝 ρ₀) := by
  constructor
  · intro hμ
    exact tendsto_of_modifiedCharacteristics_onlyIf hcov hdrift hlevy hT hcov₀ hdrift₀ hlevy₀ hT₀
      hρ hρ₀ hμ
  · rintro ⟨hc, hρlim⟩
    exact tendsto_of_modifiedCharacteristics_of hcov hdrift hlevy hT hcov₀ hdrift₀ hlevy₀ hT₀
      hρ hρ₀ hc hρlim

end Kallenberg.Internal.InfinitelyDivisible
