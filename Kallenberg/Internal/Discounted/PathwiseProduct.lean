/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Discounted.PointCompensator
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Products of functions of finite variation without common jumps

Integration by parts for finite products of càdlàg functions of finite variation on `ℝ≥0`, written
with vector measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Discounted

set_option linter.unusedSectionVars false
section PathwiseProduct

/-- The right limit of a right-continuous function equals its value. -/
lemma rightLim_eq_self_of_isRightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (t : ℝ≥0) :
    Function.rightLim f t = f t :=
  ContinuousWithinAt.rightLim_eq ((continuousWithinAt_Ioi_iff_Ici).mp (hf t))

/-- A càdlàg function with zero jump at a point is continuous there. -/
private lemma nodeContinuousAtOfPathJumpZero {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0}
    (h : pathJump f t = 0) : ContinuousAt f t := by
  have hleft : Function.leftLim f t = f t := by
    have : f t - Function.leftLim f t = 0 := by simpa [pathJump] using h
    exact (sub_eq_zero.mp this).symm
  have hleft_tend : Tendsto f (𝓝[<] t) (𝓝 (f t)) := by
    have := hf.tendsto_nhdsLT_leftLim t
    rwa [hleft] at this
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · exact hleft_tend
  · exact hf.isRightContinuous t

/-- For bounded variation càdlàg functions with no common jumps, the right and left limits of one
function agree almost everywhere for the variation measure of the other. -/
private lemma nodeRightLimEqLeftLimAe {f g : ℝ≥0 → ℝ}
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ)
    (hf_cad : IsCadlag f) (hg_cad : IsCadlag g)
    (hno : ∀ t, pathJump f t ≠ 0 → pathJump g t = 0) :
    Function.rightLim g =ᵐ[hf.vectorMeasure.variation] Function.leftLim g := by
  let Bad : Set ℝ≥0 := {t | ¬ ContinuousAt g t}
  have hBadCount : Bad.Countable := BoundedVariationOn.countable_not_continuousAt hg
  have hBadNull : hf.vectorMeasure.variation Bad = 0 := by
    have hBadEq : Bad = ⋃ t ∈ Bad, ({t} : Set ℝ≥0) := by
      ext x
      simp
    rw [hBadEq]
    refine (measure_biUnion_null_iff hBadCount).2 ?_
    intro t ht
    have hjgp : pathJump g t ≠ 0 := by
      intro hz
      exact ht (nodeContinuousAtOfPathJumpZero hg_cad hz)
    have hjf : pathJump f t = 0 := by
      by_contra hne
      exact hjgp (hno t hne)
    have hrt : Function.rightLim f t = f t := rightLim_eq_self_of_isRightContinuous hf_cad.isRightContinuous t
    have hlf : Function.leftLim f t = f t := by
      have : f t - Function.leftLim f t = 0 := by simpa [pathJump] using hjf
      exact (sub_eq_zero.mp this).symm
    rw [BoundedVariationOn.variation_vectorMeasure_singleton hf]
    rw [enorm_eq_zero, hrt, hlf, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBadNull] with t ht
  have hcont : ContinuousAt g t := by
    by_contra h
    exact ht (by simpa [Bad] using h)
  have hR : Function.rightLim g t = g t :=
    rightLim_eq_self_of_isRightContinuous hg_cad.isRightContinuous t
  have hL : Function.leftLim g t = g t :=
    ContinuousWithinAt.leftLim_eq
      ((continuousWithinAt_Iio_iff_Iic).mp ((continuousAt_iff_continuous_left'_right'.1 hcont).1))
  rw [hR, hL]

/-- Scalar multiplication pairing on `ℝ` equals its flip. -/
private lemma nodeLsmulFlip : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

/-- A càdlàg function with no jump at a point is continuous there. -/
private lemma nodePathJumpEqZeroOfContinuousAt {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : ContinuousAt f t) : pathJump f t = 0 := by
  have hIic : ContinuousWithinAt f (Set.Iic t) t :=
    hf.continuousWithinAt.mono (Set.subset_univ _)
  have hleft : Function.leftLim f t = f t := hIic.leftLim_eq
  simp [pathJump, hleft]

/-- A bounded variation real function on `ℝ≥0` is bounded. -/
lemma abs_le_of_boundedVariationOn {f : ℝ≥0 → ℝ} (hf : BoundedVariationOn f Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  let D : ℝ≥0∞ := eVariationOn f Set.univ
  have hD : D ≠ ∞ := hf
  refine ⟨|f 0| + D.toReal, by positivity, fun t => ?_⟩
  have h1 : edist (f t) (f 0) ≤ D :=
    eVariationOn.edist_le f (Set.mem_univ t) (Set.mem_univ 0)
  have hdist : dist (f t) (f 0) ≤ D.toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hD h1
  rw [Real.dist_eq] at hdist
  calc
    |f t| = |(f t - f 0) + f 0| := by rw [sub_add_cancel]
    _ ≤ |f t - f 0| + |f 0| := abs_add_le _ _
    _ ≤ D.toReal + |f 0| := add_le_add hdist le_rfl
    _ = |f 0| + D.toReal := add_comm _ _

/-- The left-limit process of a bounded variation real function on `ℝ≥0` is bounded. -/
lemma abs_leftLim_le_of_boundedVariationOn {f : ℝ≥0 → ℝ} (hf : BoundedVariationOn f Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |Function.leftLim f t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := abs_le_of_boundedVariationOn hf
  refine ⟨C, hC0, fun t => ?_⟩
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => bot_le)]
    exact hC 0
  · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := hf.tendsto_leftLim t
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun s => hC s)

/-- A finite product of continuous functions is continuous. -/
private lemma nodeContinuousAtFinsetProd {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} {t : ℝ≥0} (hF : ∀ j ∈ S, ContinuousAt (F j) t) :
    ContinuousAt (fun s => ∏ j ∈ S, F j s) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a S ha ih =>
    have hfa : ContinuousAt (F a) t := hF a (by simp)
    have hrest : ContinuousAt (fun s => ∏ j ∈ S, F j s) t :=
      ih (fun j hj => hF j (by simp [hj]))
    have hmul : ContinuousAt ((F a) * (fun s => ∏ j ∈ S, F j s)) t := hfa.mul hrest
    have hEq : (fun s => ∏ j ∈ insert a S, F j s) =
        (F a * (fun s => ∏ j ∈ S, F j s)) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hEq]
    exact hmul

/-- A finite product of càdlàg functions is càdlàg. -/
private lemma nodeIsCadlagFinsetProd {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} (hF : ∀ j ∈ S, IsCadlag (F j)) :
    IsCadlag (fun t => ∏ j ∈ S, F j t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hfa : IsCadlag (F a) := hF a (by simp)
    have hrest : IsCadlag (fun s => ∏ j ∈ S, F j s) :=
      ih (fun j hj => hF j (by simp [hj]))
    have hmul : IsCadlag ((F a) * (fun s => ∏ j ∈ S, F j s)) := hfa.mul hrest
    have hEq : (fun s => ∏ j ∈ insert a S, F j s) =
        (F a * (fun s => ∏ j ∈ S, F j s)) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hEq]
    exact hmul

/-- A finite product of bounded variation real functions on `ℝ≥0` has bounded variation. -/
private lemma nodeBoundedVariationFinsetProd {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} (hF : ∀ j ∈ S, BoundedVariationOn (F j) Set.univ) :
    BoundedVariationOn (fun t => ∏ j ∈ S, F j t) Set.univ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hconst : BoundedVariationOn (fun _ : ℝ≥0 => (1 : ℝ)) Set.univ := by
      have h0 : eVariationOn (fun _ : ℝ≥0 => (1 : ℝ)) Set.univ = 0 := by
        simp [eVariationOn]
      simp [BoundedVariationOn, h0]
    simpa [Finset.prod_empty] using hconst
  | insert a S ha ih =>
    have hfa : BoundedVariationOn (F a) Set.univ := hF a (by simp)
    have hrest : BoundedVariationOn (fun s => ∏ j ∈ S, F j s) Set.univ :=
      ih (fun j hj => hF j (by simp [hj]))
    have hmul : BoundedVariationOn ((F a) * (fun s => ∏ j ∈ S, F j s)) Set.univ :=
      hfa.mul hrest
    have hEq : (fun s => ∏ j ∈ insert a S, F j s) =
        (F a * (fun s => ∏ j ∈ S, F j s)) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hEq]
    exact hmul

/-- A constant real function on `ℝ≥0` has bounded variation. -/
private lemma nodeBoundedVariationConst (c : ℝ) :
    BoundedVariationOn (fun _ : ℝ≥0 => c) Set.univ := by
  have h0 : eVariationOn (fun _ : ℝ≥0 => c) Set.univ = 0 := by
    simp [eVariationOn]
  simp [BoundedVariationOn, h0]

/-- Two bounded variation functions that are equal have equal Stieltjes vector measures. -/
private lemma nodeVectorMeasureCongr {f g : ℝ≥0 → ℝ} (hfg : f = g)
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ) :
    hf.vectorMeasure = hg.vectorMeasure := by
  let C : Set (Set ℝ≥0) := {s | ∃ a b : ℝ≥0, a ≤ b ∧ Set.Ioc a b = s}
  apply VectorMeasure.ext_of_generateFrom (C := C)
  · rintro s ⟨a, b, hab, rfl⟩
    rw [BoundedVariationOn.vectorMeasure_Ioc hf hab, BoundedVariationOn.vectorMeasure_Ioc hg hab]
    have : Function.rightLim f = Function.rightLim g := by rw [hfg]
    rw [this]
  · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc_le ℝ≥0)
  · intro s hs t ht hne
    rcases hs with ⟨a, b, hab, rfl⟩
    rcases ht with ⟨c', d, hcd, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := hne
    have h : max a c' ≤ min b d :=
      le_trans (max_le hx1.1.le hx2.1.le) (le_min hx1.2 hx2.2)
    refine ⟨max a c', min b d, h, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  · rw [BoundedVariationOn.vectorMeasure_univ hf, BoundedVariationOn.vectorMeasure_univ hg, hfg]

/-- The Stieltjes vector measure of a constant real function on `ℝ≥0` is zero. -/
private lemma nodeVectorMeasureConst (c : ℝ) (hv : BoundedVariationOn (fun _ : ℝ≥0 => c) Set.univ) :
    hv.vectorMeasure = 0 := by
  let C : Set (Set ℝ≥0) := {s | ∃ a b : ℝ≥0, a ≤ b ∧ Set.Ioc a b = s}
  apply VectorMeasure.ext_of_generateFrom (C := C)
  · rintro s ⟨a, b, hab, rfl⟩
    rw [BoundedVariationOn.vectorMeasure_Ioc hv hab]
    have hR : ∀ t, Function.rightLim (fun _ : ℝ≥0 => c) t = c := by
      intro t
      exact rightLim_eq_self_of_isRightContinuous IsCadlag.const.isRightContinuous t
    rw [hR b, hR a, sub_self]
    rfl
  · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc_le ℝ≥0)
  · intro s hs t ht hne
    rcases hs with ⟨a, b, hab, rfl⟩
    rcases ht with ⟨c', d, hcd, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := hne
    have h : max a c' ≤ min b d :=
      le_trans (max_le hx1.1.le hx2.1.le) (le_min hx1.2 hx2.2)
    refine ⟨max a c', min b d, h, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  · rw [BoundedVariationOn.vectorMeasure_univ hv]
    have htop : limUnder atTop (fun _ : ℝ≥0 => c) = c :=
      (tendsto_const_nhds (x := c)).limUnder_eq
    have hbot : limUnder atBot (fun _ : ℝ≥0 => c) = c :=
      (tendsto_const_nhds (x := c)).limUnder_eq
    simp [htop, hbot]

/-- Vector-measure integration by parts for two càdlàg bounded variation paths with no common
jumps, written with left limits on both sides. -/
private lemma nodeVectorMeasureMulEq {f g : ℝ≥0 → ℝ}
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ)
    (hf_cad : IsCadlag f) (hg_cad : IsCadlag g)
    (hno : ∀ t, pathJump f t ≠ 0 → pathJump g t = 0)
    (hmul : BoundedVariationOn (fun t => f t * g t) Set.univ) :
    hmul.vectorMeasure =
      (hf.vectorMeasure.withDensity (Function.leftLim g) (ContinuousLinearMap.lsmul ℝ ℝ)) +
        (hg.vectorMeasure.withDensity (Function.leftLim f) (ContinuousLinearMap.lsmul ℝ ℝ)) := by
  have hbil : BoundedVariationOn (fun x : ℝ≥0 =>
      (ContinuousLinearMap.lsmul ℝ ℝ (f x)) (g x)) Set.univ :=
    hf.bilinear_comp hg (B := ContinuousLinearMap.lsmul ℝ ℝ)
  have hfun : (fun x : ℝ≥0 => (ContinuousLinearMap.lsmul ℝ ℝ (f x)) (g x)) =
      fun t => f t * g t := by
    funext t
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hvec : hbil.vectorMeasure = hmul.vectorMeasure :=
    nodeVectorMeasureCongr hfun hbil hmul
  rw [← hvec]
  rw [BoundedVariationOn.vectorMeasure_bilinear_comp_eq' (hf := hf) (hg := hg)
    (B := ContinuousLinearMap.lsmul ℝ ℝ)]
  rw [nodeLsmulFlip]
  have hno' : ∀ t, pathJump g t ≠ 0 → pathJump f t = 0 := by
    intro t hgne
    by_contra hfne
    exact hgne (hno t hfne)
  have hae := nodeRightLimEqLeftLimAe hg hf hg_cad hf_cad hno'
  rw [VectorMeasure.withDensity_congr (μ := hg.vectorMeasure) hae]

/-- A finite product of left-limit processes of bounded variation càdlàg paths is bounded. -/
lemma abs_finset_prod_leftLim_le {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} (hBV : ∀ j, BoundedVariationOn (F j) Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |∏ i ∈ S, Function.leftLim (F i) t| ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by norm_num, fun t => ?_⟩
    simp
  | insert a S ha ih =>
    obtain ⟨C1, hC1, hC1bound⟩ := abs_leftLim_le_of_boundedVariationOn (hBV a)
    obtain ⟨C2, hC2, hC2bound⟩ := ih
    refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun t => ?_⟩
    rw [Finset.prod_insert ha, abs_mul]
    exact mul_le_mul (hC1bound t) (hC2bound t) (abs_nonneg _) hC1

/-- A finite product of left-limit processes of càdlàg paths is measurable. -/
lemma measurable_finset_prod_leftLim {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} (hCad : ∀ j, IsCadlag (F j)) :
    Measurable fun t => ∏ i ∈ S, Function.leftLim (F i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hEq : (fun t => ∏ i ∈ insert a S, Function.leftLim (F i) t) =
        fun t => Function.leftLim (F a) t * (∏ i ∈ S, Function.leftLim (F i) t) := by
      funext t
      simp [Finset.prod_insert ha]
    rw [hEq]
    exact (measurable_leftLim_of_isCadlag (hCad a)).mul ih

/-- The adjunction formula for integration against a vector measure with density followed by a
bounded measurable function. -/
lemma integral_vectorMeasure_withDensity (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation]
    {K H : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C)
    (hHm : Measurable H) (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C) :
    ∫ᵛ t, H t ∂• (μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)) =
      ∫ᵛ t, H t * K t ∂• μ := by
  classical
  obtain ⟨CK, hCK0, hCK⟩ := hKb
  obtain ⟨CH, hCH0, hCH⟩ := hHb
  let μK : VectorMeasure ℝ≥0 ℝ := μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)
  have hKint_μ : μ.Integrable K := by
    refine Integrable.of_bound (μ := μ.variation) hKm.aestronglyMeasurable CK
      (Filter.Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hCK x
  have hμK_fin : IsFiniteMeasure μK.variation := by
    have nodeFin : IsFiniteMeasure (μ.variation.withDensity fun x => ‖K x‖ₑ) :=
      isFiniteMeasure_withDensity hKint_μ.2.ne
    exact isFiniteMeasure_of_le _ (by
      have hle := VectorMeasure.variation_WithDensity_le (μ := μ) (f := K)
        (B := ContinuousLinearMap.lsmul ℝ ℝ)
      simpa [μK, VectorMeasure.variation_transpose_lsmul] using hle)
  have hmain : ∀ g : SimpleFunc ℝ≥0 ℝ,
      (∫ᵛ t, g t ∂• μK) = ∫ᵛ t, g t * K t ∂• μ := by
    intro g
    induction g using SimpleFunc.induction with
    | @const c s hs =>
      have hL : (∫ᵛ t, (SimpleFunc.piecewise s hs (SimpleFunc.const _ c)
          (SimpleFunc.const _ 0) : ℝ≥0 → ℝ) t ∂• μK) = c * μK s := by
        have hEq : (SimpleFunc.piecewise s hs (SimpleFunc.const _ c)
            (SimpleFunc.const _ 0) : ℝ≥0 → ℝ) = s.indicator (fun _ : ℝ≥0 => c) := by
          funext t
          by_cases ht : t ∈ s <;> simp [SimpleFunc.piecewise_apply, Set.indicator_of_mem,
            Set.indicator_of_notMem, ht]
        rw [hEq, VectorMeasure.integral_indicator hs, VectorMeasure.setIntegral_const]
        simp [μK, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hR : (∫ᵛ t, (SimpleFunc.piecewise s hs (SimpleFunc.const _ c)
          (SimpleFunc.const _ 0) : ℝ≥0 → ℝ) t * K t ∂• μ) = c * μK s := by
        have hEq : (fun t : ℝ≥0 => (SimpleFunc.piecewise s hs (SimpleFunc.const _ c)
            (SimpleFunc.const _ 0) : ℝ≥0 → ℝ) t * K t) = s.indicator (fun t : ℝ≥0 => c * K t) := by
          funext t
          by_cases ht : t ∈ s <;> simp [SimpleFunc.piecewise_apply, Set.indicator_of_mem,
            Set.indicator_of_notMem, ht]
        rw [hEq, VectorMeasure.integral_indicator hs]
        have hsmul : (fun t : ℝ≥0 => c * K t) = fun t : ℝ≥0 => c • K t := by
          funext t
          rw [smul_eq_mul]
        rw [hsmul]
        have hsmul_ind : s.indicator (fun t : ℝ≥0 => c • K t) =
            (c • s.indicator K : ℝ≥0 → ℝ) := by
          funext t
          by_cases ht : t ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht]
        rw [← VectorMeasure.integral_indicator (μ := μ)
          (B := ContinuousLinearMap.lsmul ℝ ℝ) hs, hsmul_ind, VectorMeasure.integral_smul,
          VectorMeasure.integral_indicator (μ := μ)
            (B := ContinuousLinearMap.lsmul ℝ ℝ) hs]
        have hw : μK s = ∫ᵛ t in s, K t ∂• μ := by
          simpa [μK] using VectorMeasure.withDensity_apply (μ := μ) (f := K)
            (B := ContinuousLinearMap.lsmul ℝ ℝ) hKint_μ
        rw [hw]
        simp [smul_eq_mul]
      rw [hL, hR]
    | @add f g hdisj ihf ihg =>
      have hfB := f.exists_forall_norm_le
      have hgB := g.exists_forall_norm_le
      obtain ⟨Cf, hCf⟩ := hfB
      have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
      obtain ⟨Cg, hCg⟩ := hgB
      have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
      have hf_int_μK : μK.Integrable f := by
        refine Integrable.of_bound (μ := μK.variation) f.stronglyMeasurable.aestronglyMeasurable
          Cf (Filter.Eventually.of_forall fun x => ?_)
        simpa [Real.norm_eq_abs] using hCf x
      have hg_int_μK : μK.Integrable g := by
        refine Integrable.of_bound (μ := μK.variation) g.stronglyMeasurable.aestronglyMeasurable
          Cg (Filter.Eventually.of_forall fun x => ?_)
        simpa [Real.norm_eq_abs] using hCg x
      have hfK_int_μ : μ.Integrable (fun t : ℝ≥0 => f t * K t) := by
        refine Integrable.of_bound (μ := μ.variation)
          (f.stronglyMeasurable.aestronglyMeasurable.mul hKm.aestronglyMeasurable) (Cf * CK)
          (Filter.Eventually.of_forall fun x => ?_)
        have h1 : ‖f x‖ ≤ Cf := by simpa [Real.norm_eq_abs] using hCf x
        have h2 : ‖K x‖ ≤ CK := by simpa [Real.norm_eq_abs] using hCK x
        exact norm_mul_le _ _ |> fun h => h.trans (mul_le_mul h1 h2 (norm_nonneg _) hCf0)
      have hgK_int_μ : μ.Integrable (fun t : ℝ≥0 => g t * K t) := by
        refine Integrable.of_bound (μ := μ.variation)
          (g.stronglyMeasurable.aestronglyMeasurable.mul hKm.aestronglyMeasurable) (Cg * CK)
          (Filter.Eventually.of_forall fun x => ?_)
        have h1 : ‖g x‖ ≤ Cg := by simpa [Real.norm_eq_abs] using hCg x
        have h2 : ‖K x‖ ≤ CK := by simpa [Real.norm_eq_abs] using hCK x
        exact norm_mul_le _ _ |> fun h => h.trans (mul_le_mul h1 h2 (norm_nonneg _) hCg0)
      have hL : (∫ᵛ t, (f + g) t ∂• μK) =
          (∫ᵛ t, f t ∂• μK) + (∫ᵛ t, g t ∂• μK) := by
        simpa [Pi.add_apply] using
          VectorMeasure.integral_fun_add (μ := μK) (B := ContinuousLinearMap.lsmul ℝ ℝ)
            (f := fun t => f t) (g := fun t => g t) hf_int_μK hg_int_μK
      have hR : (∫ᵛ t, (f + g) t * K t ∂• μ) =
          (∫ᵛ t, f t * K t ∂• μ) + (∫ᵛ t, g t * K t ∂• μ) := by
        have hpoint : (fun t : ℝ≥0 => (f + g) t * K t) =
            fun t : ℝ≥0 => f t * K t + g t * K t := by
          funext t
          simp [Pi.add_apply, add_mul]
        rw [hpoint]
        exact VectorMeasure.integral_fun_add (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ)
          hfK_int_μ hgK_int_μ
      rw [hL, hR, ihf, ihg]
  have hH_strong : StronglyMeasurable H := hHm.stronglyMeasurable
  let Hn : ℕ → SimpleFunc ℝ≥0 ℝ := fun n => hH_strong.approxBounded CH n
  have hHn_bound (n : ℕ) (x : ℝ≥0) : ‖Hn n x‖ ≤ CH :=
    StronglyMeasurable.norm_approxBounded_le hH_strong hCH0 n x
  have hHn_lim (x : ℝ≥0) : Tendsto (fun n => Hn n x) atTop (𝓝 (H x)) :=
    StronglyMeasurable.tendsto_approxBounded_of_norm_le hH_strong (by
      simpa [Real.norm_eq_abs] using hCH x)
  have hLlim : Tendsto (fun n : ℕ => ∫ᵛ t, Hn n t ∂• μK) atTop
      (𝓝 (∫ᵛ t, H t ∂• μK)) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (μ := μK)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (bound := fun _ : ℝ≥0 => CH) ?_ ?_ ?_ ?_
    · intro n
      exact (Hn n).stronglyMeasurable.aestronglyMeasurable
    · exact integrable_const CH
    · intro n
      exact Filter.Eventually.of_forall fun x => hHn_bound n x
    · exact Filter.Eventually.of_forall fun x => hHn_lim x
  have hRlim : Tendsto (fun n : ℕ => ∫ᵛ t, Hn n t * K t ∂• μ) atTop
      (𝓝 (∫ᵛ t, H t * K t ∂• μ)) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (μ := μ)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (bound := fun _ : ℝ≥0 => CH * CK) ?_ ?_ ?_ ?_
    · intro n
      exact (Hn n).stronglyMeasurable.aestronglyMeasurable.mul hKm.aestronglyMeasurable
    · exact integrable_const (CH * CK)
    · intro n
      exact Filter.Eventually.of_forall fun x => by
        have h1 : ‖Hn n x‖ ≤ CH := hHn_bound n x
        have h2 : ‖K x‖ ≤ CK := by simpa [Real.norm_eq_abs] using hCK x
        exact norm_mul_le _ _ |> fun h => h.trans (mul_le_mul h1 h2 (norm_nonneg _) hCH0)
    · exact Filter.Eventually.of_forall fun x => (hHn_lim x).mul tendsto_const_nhds
  have hEq : ∀ n : ℕ, (∫ᵛ t, Hn n t ∂• μK) = ∫ᵛ t, Hn n t * K t ∂• μ :=
    fun n => hmain (Hn n)
  have hLlim' : Tendsto (fun n : ℕ => ∫ᵛ t, Hn n t * K t ∂• μ) atTop
      (𝓝 (∫ᵛ t, H t ∂• μK)) :=
    hLlim.congr' (Filter.Eventually.of_forall fun n => hEq n)
  exact tendsto_nhds_unique hLlim' hRlim

/-- An indicator of a bounded measurable function is integrable for a finite variation vector
measure. -/
private lemma nodeIntegrableIndicatorBounded (μ : VectorMeasure ℝ≥0 ℝ)
    [IsFiniteMeasure μ.variation] {K : ℝ≥0 → ℝ} (hKm : Measurable K)
    (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    μ.Integrable (s.indicator K) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hKb
  refine Integrable.of_bound (μ := μ.variation)
    (hKm.aestronglyMeasurable.indicator hs) C (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    simpa [Real.norm_eq_abs] using hC x
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact hC0

/-- A vector measure with bounded measurable density has finite variation. -/
private lemma nodeFiniteVariationWithDensity (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation]
    {K : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C) :
    IsFiniteMeasure (μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)).variation := by
  classical
  obtain ⟨C, hC0, hC⟩ := hKb
  have hKint : μ.Integrable K := by
    refine Integrable.of_bound (μ := μ.variation) hKm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hC x
  have nodeFin : IsFiniteMeasure (μ.variation.withDensity fun x => ‖K x‖ₑ) :=
    isFiniteMeasure_withDensity hKint.2.ne
  exact isFiniteMeasure_of_le _ (by
    have hle := VectorMeasure.variation_WithDensity_le (μ := μ) (f := K)
      (B := ContinuousLinearMap.lsmul ℝ ℝ)
    simpa [VectorMeasure.variation_transpose_lsmul] using hle)

/-- Density by a sum of vector measures. -/
private lemma nodeWithDensityAdd (μ ν : VectorMeasure ℝ≥0 ℝ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {K : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C) :
    (μ + ν).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) =
      μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) +
        ν.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) := by
  have nodeSumFin : IsFiniteMeasure (μ + ν).variation := by
    have nodeAddFin : IsFiniteMeasure (μ.variation + ν.variation) := inferInstance
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hKint_μ : μ.Integrable K := by
    obtain ⟨C, hC0, hC⟩ := hKb
    exact Integrable.of_bound (μ := μ.variation) hKm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hKint_ν : ν.Integrable K := by
    obtain ⟨C, hC0, hC⟩ := hKb
    exact Integrable.of_bound (μ := ν.variation) hKm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  apply VectorMeasure.ext
  intro s hs
  have hμ_ind : μ.Integrable (s.indicator K) :=
    nodeIntegrableIndicatorBounded μ hKm hKb hs
  have hν_ind : ν.Integrable (s.indicator K) :=
    nodeIntegrableIndicatorBounded ν hKm hKb hs
  rw [VectorMeasure.withDensity_apply (μ := μ + ν)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := K) (by
        obtain ⟨C, hC0, hC⟩ := hKb
        exact Integrable.of_bound (μ := (μ + ν).variation) hKm.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x))]
  rw [← VectorMeasure.integral_indicator (μ := μ + ν)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hs]
  rw [VectorMeasure.integral_add_vectorMeasure (μ := μ) (ν := ν)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := s.indicator K) hμ_ind hν_ind]
  rw [VectorMeasure.integral_indicator (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) hs,
    VectorMeasure.integral_indicator (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) hs]
  rw [_root_.add_apply]
  rw [VectorMeasure.withDensity_apply (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) hKint_μ,
    VectorMeasure.withDensity_apply (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) hKint_ν]

/-- Composition of vector-measure densities. -/
private lemma nodeWithDensityWithDensity (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation]
    {K H : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C)
    (hHm : Measurable H) (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C) :
    (μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)).withDensity H
        (ContinuousLinearMap.lsmul ℝ ℝ) =
      μ.withDensity (fun t => H t * K t) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  classical
  let μK := μ.withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)
  have nodeKfin : IsFiniteMeasure μK.variation :=
    nodeFiniteVariationWithDensity μ hKm hKb
  have hKint : μ.Integrable K := by
    obtain ⟨C, hC0, hC⟩ := hKb
    exact Integrable.of_bound (μ := μ.variation) hKm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hHKint : μ.Integrable (fun t => H t * K t) := by
    obtain ⟨CK, hCK0, hCK⟩ := hKb
    obtain ⟨CH, hCH0, hCH⟩ := hHb
    refine Integrable.of_bound (μ := μ.variation)
      (hHm.aestronglyMeasurable.mul hKm.aestronglyMeasurable) (CH * CK)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖H x‖ ≤ CH := by simpa [Real.norm_eq_abs] using hCH x
    have h2 : ‖K x‖ ≤ CK := by simpa [Real.norm_eq_abs] using hCK x
    exact norm_mul_le _ _ |> fun h => h.trans (mul_le_mul h1 h2 (norm_nonneg _) hCH0)
  have hH_int_μK : μK.Integrable H := by
    obtain ⟨C, hC0, hC⟩ := hHb
    exact Integrable.of_bound (μ := μK.variation) hHm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  apply VectorMeasure.ext
  intro s hs
  rw [VectorMeasure.withDensity_apply (μ := μK) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    hH_int_μK]
  rw [← VectorMeasure.integral_indicator (μ := μK) (B := ContinuousLinearMap.lsmul ℝ ℝ) hs]
  have hH_ind_m : Measurable (s.indicator H) := hHm.indicator hs
  have hH_ind_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |s.indicator H x| ≤ C := by
    obtain ⟨C, hC0, hC⟩ := hHb
    refine ⟨C, hC0, fun x => ?_⟩
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact hC x
    · rw [Set.indicator_of_notMem hx]
      simpa using hC0
  rw [integral_vectorMeasure_withDensity (μ := μ) (K := K) (H := s.indicator H) hKm hKb hH_ind_m hH_ind_b]
  have hpoint : (fun t : ℝ≥0 => (s.indicator H) t * K t) =
      s.indicator (fun t : ℝ≥0 => H t * K t) := by
    funext t
    by_cases ht : t ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht]
  rw [hpoint]
  rw [VectorMeasure.integral_indicator (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) hs]
  rw [VectorMeasure.withDensity_apply (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) hHKint]

/-- A finite sum of vector measures with finite variation has finite variation. -/
private lemma nodeIsFiniteMeasureVariationFinsetSum {ι : Type*} (S : Finset ι)
    (μ : ι → VectorMeasure ℝ≥0 ℝ) (hfin : ∀ i ∈ S, IsFiniteMeasure (μ i).variation) :
    IsFiniteMeasure (∑ i ∈ S, μ i).variation := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp⟩
  | insert a S ha ih =>
    have nodeHfa : IsFiniteMeasure (μ a).variation := hfin a (by simp)
    have nodeHrest : IsFiniteMeasure (∑ i ∈ S, μ i).variation :=
      ih (fun i hi => hfin i (by simp [hi]))
    have nodeHsum : IsFiniteMeasure (μ a + ∑ i ∈ S, μ i).variation := by
      have nodeHvar : IsFiniteMeasure ((μ a).variation + (∑ i ∈ S, μ i).variation) :=
        inferInstance
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
    simpa [Finset.sum_insert ha] using nodeHsum

/-- Density by a finite sum of vector measures. -/
private lemma nodeWithDensityFinsetSum {ι : Type*} (S : Finset ι)
    (μ : ι → VectorMeasure ℝ≥0 ℝ) (hfin : ∀ i ∈ S, IsFiniteMeasure (μ i).variation)
    {K : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C) :
    (∑ i ∈ S, μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) =
      ∑ i ∈ S, (μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have nodeHfa : IsFiniteMeasure (μ a).variation := hfin a (by simp)
    have nodeHrest : IsFiniteMeasure (∑ i ∈ S, μ i).variation :=
      nodeIsFiniteMeasureVariationFinsetSum S μ (fun i hi => hfin i (by simp [hi]))
    have ih' : (∑ i ∈ S, μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) =
        ∑ i ∈ S, (μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) :=
      ih (fun i hi => hfin i (by simp [hi]))
    have hstep := nodeWithDensityAdd (μ a) (∑ i ∈ S, μ i) hKm hKb
    simp only [Finset.sum_insert ha]
    change ((μ a) + ∑ i ∈ S, μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) =
      (μ a).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ) +
        ∑ i ∈ S, (μ i).withDensity K (ContinuousLinearMap.lsmul ℝ ℝ)
    rw [hstep, ih']

/-- The left limit of a finite product of càdlàg paths is the product of their left limits. -/
private lemma nodeLeftLimFinsetProdFun {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ} (hCad : ∀ j, IsCadlag (F j)) :
    Function.leftLim (fun s => ∏ i ∈ S, F i s) =
      fun t => ∏ i ∈ S, Function.leftLim (F i) t := by
  funext t
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := fun s => ∏ i ∈ S, F i s) (a := 0) (fun _ => bot_le)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (leftLim_eq_of_isBot (f := F i) (a := 0) (fun _ => bot_le)).symm
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend : Tendsto (fun s => ∏ i ∈ S, F i s) (𝓝[<] t)
        (𝓝 (∏ i ∈ S, Function.leftLim (F i) t)) :=
      tendsto_finsetProd S (fun i _ => (hCad i).tendsto_nhdsLT_leftLim t)
    exact leftLim_eq_of_tendsto htend

/-- The Stieltjes vector measure of a finite product of càdlàg bounded variation paths with no
common jumps decomposes as a sum of the individual vector measures weighted by the products of
the other left limits. -/
private lemma nodeFinsetProdVectorMeasure {J : Type*} [DecidableEq J] (S : Finset J)
    {F : J → ℝ≥0 → ℝ}
    (hBV : ∀ j, BoundedVariationOn (F j) Set.univ)
    (hCad : ∀ j, IsCadlag (F j))
    (hno : ∀ i j, i ≠ j → ∀ t, pathJump (F i) t ≠ 0 → pathJump (F j) t = 0)
    (hprodBV : BoundedVariationOn (fun t => ∏ j ∈ S, F j t) Set.univ) :
    hprodBV.vectorMeasure =
      ∑ j ∈ S, (hBV j).vectorMeasure.withDensity
        (fun t => ∏ i ∈ S.erase j, Function.leftLim (F i) t) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  classical
  revert hprodBV
  induction S using Finset.induction_on with
  | empty =>
    intro hprodBV
    have hEq : (fun t : ℝ≥0 => ∏ j ∈ (∅ : Finset J), F j t) = fun _ : ℝ≥0 => (1 : ℝ) := by
      funext t
      simp
    have hvec : hprodBV.vectorMeasure =
        (nodeBoundedVariationConst (1 : ℝ)).vectorMeasure :=
      nodeVectorMeasureCongr hEq hprodBV (nodeBoundedVariationConst (1 : ℝ))
    rw [hvec, nodeVectorMeasureConst (1 : ℝ) (nodeBoundedVariationConst (1 : ℝ))]
    simp
  | insert a S ha ih =>
    intro hprodBV
    let g : ℝ≥0 → ℝ := fun t => ∏ j ∈ S, F j t
    have hgBV : BoundedVariationOn g Set.univ :=
      nodeBoundedVariationFinsetProd S (fun j _ => hBV j)
    have hgCad : IsCadlag g := nodeIsCadlagFinsetProd S (fun j _ => hCad j)
    have hmulBV : BoundedVariationOn (fun t => F a t * g t) Set.univ :=
      (hBV a).mul hgBV
    have hEqProd : (fun t => ∏ j ∈ insert a S, F j t) = fun t => F a t * g t := by
      funext t
      simp [g, Finset.prod_insert ha]
    have hvecProd : hprodBV.vectorMeasure = hmulBV.vectorMeasure :=
      nodeVectorMeasureCongr hEqProd hprodBV hmulBV
    have hno_ag : ∀ t, pathJump (F a) t ≠ 0 → pathJump g t = 0 := by
      intro t hpa
      have hcont : ∀ i ∈ S, ContinuousAt (F i) t := by
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        exact nodeContinuousAtOfPathJumpZero (hCad i) (hno a i hia.symm t hpa)
      exact nodePathJumpEqZeroOfContinuousAt (nodeContinuousAtFinsetProd S hcont)
    have hmulVec : hmulBV.vectorMeasure =
        (hBV a).vectorMeasure.withDensity (Function.leftLim g) (ContinuousLinearMap.lsmul ℝ ℝ) +
          hgBV.vectorMeasure.withDensity (Function.leftLim (F a))
            (ContinuousLinearMap.lsmul ℝ ℝ) :=
      nodeVectorMeasureMulEq (hBV a) hgBV (hCad a) hgCad hno_ag hmulBV
    rw [hvecProd, hmulVec]
    have hleft_g : Function.leftLim g =
        fun t => ∏ i ∈ S, Function.leftLim (F i) t :=
      nodeLeftLimFinsetProdFun S hCad
    rw [hleft_g]
    have hgVec : hgBV.vectorMeasure =
        ∑ j ∈ S, (hBV j).vectorMeasure.withDensity
          (fun t => ∏ i ∈ S.erase j, Function.leftLim (F i) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) :=
      ih hgBV
    rw [hgVec]
    let H : ℝ≥0 → ℝ := Function.leftLim (F a)
    have hHm : Measurable H := measurable_leftLim_of_isCadlag (hCad a)
    obtain ⟨CH, hCH0, hCH⟩ := abs_leftLim_le_of_boundedVariationOn (hBV a)
    have hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |H t| ≤ C := ⟨CH, hCH0, hCH⟩
    let K : J → ℝ≥0 → ℝ := fun j t =>
      ∏ i ∈ S.erase j, Function.leftLim (F i) t
    have hKm : ∀ j, Measurable (K j) := fun j =>
      measurable_finset_prod_leftLim (S.erase j) hCad
    have hKb : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |K j t| ≤ C := fun j =>
      abs_finset_prod_leftLim_le (S.erase j) hBV
    have hKfin : ∀ j ∈ S,
        IsFiniteMeasure (((hBV j).vectorMeasure.withDensity (K j)
          (ContinuousLinearMap.lsmul ℝ ℝ)).variation) := fun j _ =>
      nodeFiniteVariationWithDensity (hBV j).vectorMeasure (hKm j) (hKb j)
    have hsumDensity := nodeWithDensityFinsetSum S
      (fun j => (hBV j).vectorMeasure.withDensity (K j) (ContinuousLinearMap.lsmul ℝ ℝ))
      hKfin hHm hHb
    rw [hsumDensity]
    -- Compare the resulting sum with the desired sum over `insert a S`.
    have hterm : ∀ j ∈ S,
        (((hBV j).vectorMeasure.withDensity (K j) (ContinuousLinearMap.lsmul ℝ ℝ)).withDensity H
          (ContinuousLinearMap.lsmul ℝ ℝ)) =
          (hBV j).vectorMeasure.withDensity
            (fun t => ∏ i ∈ (insert a S).erase j, Function.leftLim (F i) t)
            (ContinuousLinearMap.lsmul ℝ ℝ) := by
      intro j hj
      rw [nodeWithDensityWithDensity (hBV j).vectorMeasure (hKm j) (hKb j) hHm hHb]
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      have herase : (insert a S).erase j = insert a (S.erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hij, rfl | hi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hij, hi⟩
        · rintro (rfl | ⟨hij, hi⟩)
          · exact ⟨hja.symm, Or.inl rfl⟩
          · exact ⟨hij, Or.inr hi⟩
      have hfun : (fun t : ℝ≥0 => H t * K j t) =
          fun t => ∏ i ∈ (insert a S).erase j, Function.leftLim (F i) t := by
        funext t
        simp only [H, K, herase]
        rw [Finset.prod_insert]
        simp [ha]
      rw [hfun]
    have hterm_a :
        (hBV a).vectorMeasure.withDensity
          (fun t => ∏ i ∈ S, Function.leftLim (F i) t) (ContinuousLinearMap.lsmul ℝ ℝ) =
        (hBV a).vectorMeasure.withDensity
          (fun t => ∏ i ∈ (insert a S).erase a, Function.leftLim (F i) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) := by
      rw [Finset.erase_insert ha]
    rw [Finset.sum_congr rfl hterm, hterm_a, Finset.sum_insert ha]

/-- A bounded measurable real function is integrable for a finite variation vector measure. -/
lemma integrable_vectorMeasure_of_abs_le (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation]
    {K : ℝ≥0 → ℝ} (hKm : Measurable K) (hKb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |K x| ≤ C) :
    μ.Integrable K := by
  obtain ⟨C, hC0, hC⟩ := hKb
  exact Integrable.of_bound (μ := μ.variation) hKm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- Pathwise product integration by parts for a finite nonempty family of càdlàg bounded variation
paths with no common jumps, starting from `0`. -/
lemma finset_prod_eq_sum_setIntegral_leftLim {J : Type*} [DecidableEq J] (S : Finset J) (hS : S.Nonempty)
    {F : J → ℝ≥0 → ℝ}
    (hBV : ∀ j, BoundedVariationOn (F j) Set.univ)
    (hCad : ∀ j, IsCadlag (F j))
    (h0 : ∀ j, F j 0 = 0)
    (hno : ∀ i j, i ≠ j → ∀ t, pathJump (F i) t ≠ 0 → pathJump (F j) t = 0)
    (t : ℝ≥0) :
    (∏ j ∈ S, F j t) =
      ∑ j ∈ S, ∫ᵛ s in Set.Ioc 0 t,
        (∏ i ∈ S.erase j, Function.leftLim (F i) s) ∂• (hBV j).vectorMeasure := by
  classical
  let P : ℝ≥0 → ℝ := fun t => ∏ j ∈ S, F j t
  have hPBV : BoundedVariationOn P Set.univ :=
    nodeBoundedVariationFinsetProd S (fun j _ => hBV j)
  have hPCad : IsCadlag P := nodeIsCadlagFinsetProd S (fun j _ => hCad j)
  have hvec := nodeFinsetProdVectorMeasure S hBV hCad hno hPBV
  have hsum_apply : ∀ (S : Finset J) (ν : J → VectorMeasure ℝ≥0 ℝ) (s : Set ℝ≥0),
      (∑ j ∈ S, ν j) s = ∑ j ∈ S, ν j s := by
    intro T ν s
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]
  have hval := congrArg (fun ν : VectorMeasure ℝ≥0 ℝ => ν (Set.Ioc 0 t)) hvec
  rw [hsum_apply] at hval
  rw [BoundedVariationOn.vectorMeasure_Ioc (f := P) (a := (0 : ℝ≥0)) (b := t) hPBV bot_le] at hval
  have hRP : Function.rightLim P t = P t := rightLim_eq_self_of_isRightContinuous hPCad.isRightContinuous t
  have hR0 : Function.rightLim P 0 = P 0 := rightLim_eq_self_of_isRightContinuous hPCad.isRightContinuous 0
  have hP0 : P 0 = 0 := by
    obtain ⟨j, hj⟩ := hS
    exact Finset.prod_eq_zero hj (h0 j)
  rw [hRP, hR0, hP0, sub_zero] at hval
  change P t = ∑ j ∈ S, ∫ᵛ s in Set.Ioc 0 t,
    (∏ i ∈ S.erase j, Function.leftLim (F i) s) ∂• (hBV j).vectorMeasure
  rw [hval]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply VectorMeasure.withDensity_apply
  exact integrable_vectorMeasure_of_abs_le (hBV j).vectorMeasure
    (measurable_finset_prod_leftLim (S.erase j) hCad)
    (abs_finset_prod_leftLim_le (S.erase j) hBV)

/-- Integrability of the real density times a bounded measurable factor. -/
private lemma nodeIntegrableToRealOfRealMul {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {U H : α → ℝ}
    (hU : Integrable U ρ) (hUm : Measurable U)
    (hHm : Measurable H) (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C) :
    Integrable (fun x => (ENNReal.ofReal (U x)).toReal * H x) ρ := by
  classical
  obtain ⟨C, hC0, hC⟩ := hHb
  have hmeas : AEStronglyMeasurable (fun x => (ENNReal.ofReal (U x)).toReal * H x) ρ :=
    ((hUm.ennreal_ofReal.ennreal_toReal).mul hHm).aestronglyMeasurable
  refine Integrable.mono (μ := ρ) (g := fun x => C * ‖U x‖) (hU.norm.const_mul C) hmeas
    (Filter.Eventually.of_forall fun x => ?_)
  have hto : 0 ≤ (ENNReal.ofReal (U x)).toReal := ENNReal.toReal_nonneg
  have hle : (ENNReal.ofReal (U x)).toReal ≤ |U x| := by
    by_cases hx : 0 ≤ U x
    · rw [ENNReal.toReal_ofReal hx, abs_of_nonneg hx]
    · have hxneg : U x < 0 := lt_of_not_ge hx
      rw [ENNReal.ofReal_of_nonpos hxneg.le]
      simp only [ENNReal.toReal_zero]
      exact abs_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hto]
  calc
    (ENNReal.ofReal (U x)).toReal * |H x| ≤ |U x| * C :=
      mul_le_mul hle (hC x) (abs_nonneg _) (abs_nonneg _)
    _ = C * ‖U x‖ := by rw [Real.norm_eq_abs, mul_comm]
    _ = ‖C * ‖U x‖‖ := by
      rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]

/-- The case of a finite base measure in `integral_withDensityᵥ_eq_integral_mul`. -/
private lemma integral_withDensityᵥ_eq_integral_mul_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {U H : α → ℝ} (hU : Integrable U ρ)
    (hUm : Measurable U) (hHm : Measurable H)
    (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C) :
    ∫ᵛ x, H x ∂• (ρ.withDensityᵥ U) = ∫ x, H x * U x ∂ρ := by
  classical
  obtain ⟨C, hC0, hC⟩ := hHb
  have hHb' : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C := ⟨C, hC0, hC⟩
  let νp : Measure α := ρ.withDensity (fun x => ENNReal.ofReal (U x))
  let νm : Measure α := ρ.withDensity (fun x => ENNReal.ofReal (-U x))
  have nodeFinp : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hU.2
  have nodeFinm : IsFiniteMeasure νm := isFiniteMeasure_withDensity_ofReal hU.neg.2
  have hH_νp : Integrable H νp :=
    Integrable.of_bound hHm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hH_νm : Integrable H νm :=
    Integrable.of_bound hHm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hdecomp : ρ.withDensityᵥ U =
      (@Measure.toSignedMeasure α _ νp nodeFinp) -
        (@Measure.toSignedMeasure α _ νm nodeFinm) := by
    simpa [νp, νm] using withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hU
  rw [hdecomp]
  have hIntp : (@Measure.toSignedMeasure α _ νp nodeFinp).Integrable H := by
    simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hH_νp
  have hIntm : (@Measure.toSignedMeasure α _ νm nodeFinm).Integrable H := by
    simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hH_νm
  rw [VectorMeasure.integral_sub_vectorMeasure (μ := @Measure.toSignedMeasure α _ νp nodeFinp)
    (ν := @Measure.toSignedMeasure α _ νm nodeFinm)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hIntp hIntm]
  have hIp : ∫ᵛ x, H x ∂• (@Measure.toSignedMeasure α _ νp nodeFinp) = ∫ x, H x ∂νp := by
    rw [← nodeLsmulFlip]
    exact VectorMeasure.integral_toSignedMeasure (μ := νp) (G := ℝ) (f := H)
  have hIm : ∫ᵛ x, H x ∂• (@Measure.toSignedMeasure α _ νm nodeFinm) = ∫ x, H x ∂νm := by
    rw [← nodeLsmulFlip]
    exact VectorMeasure.integral_toSignedMeasure (μ := νm) (G := ℝ) (f := H)
  rw [hIp, hIm]
  have hU_lt_top : ∀ᵐ x ∂ρ, ENNReal.ofReal (U x) < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hNegU_lt_top : ∀ᵐ x ∂ρ, ENNReal.ofReal (-U x) < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hIp2 : ∫ x, H x ∂νp = ∫ x, (ENNReal.ofReal (U x)).toReal • H x ∂ρ :=
    integral_withDensity_eq_integral_toReal_smul (μ := ρ) hUm.ennreal_ofReal hU_lt_top H
  have hIm2 : ∫ x, H x ∂νm = ∫ x, (ENNReal.ofReal (-U x)).toReal • H x ∂ρ :=
    integral_withDensity_eq_integral_toReal_smul (μ := ρ) hUm.neg.ennreal_ofReal hNegU_lt_top H
  rw [hIp2, hIm2]
  have hI1 : Integrable (fun x => (ENNReal.ofReal (U x)).toReal • H x) ρ := by
    simpa only [smul_eq_mul] using nodeIntegrableToRealOfRealMul hU hUm hHm hHb'
  have hI2 : Integrable (fun x => (ENNReal.ofReal (-U x)).toReal • H x) ρ := by
    simpa only [Pi.neg_apply, smul_eq_mul] using
      nodeIntegrableToRealOfRealMul hU.neg hUm.neg hHm hHb' 
  rw [← integral_sub hI1 hI2]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  by_cases hx : 0 ≤ U x
  · rw [ENNReal.toReal_ofReal hx]
    have : ENNReal.ofReal (-U x) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    rw [this]
    simp [mul_comm]
  · have hxneg : U x < 0 := lt_of_not_ge hx
    have : ENNReal.ofReal (U x) = 0 := ENNReal.ofReal_of_nonpos hxneg.le
    rw [this]
    have hpos : 0 ≤ -U x := by linarith
    rw [ENNReal.toReal_ofReal hpos]
    simp
    ring

/-- The integral of a bounded measurable function against the measure with integrable real density
`U` is the integral of its product with `U`. -/
lemma integral_withDensityᵥ_eq_integral_mul {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {U H : α → ℝ} (hU : Integrable U ρ) (hUm : Measurable U) (hHm : Measurable H)
    (hHb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |H x| ≤ C) :
    ∫ᵛ x, H x ∂• (ρ.withDensityᵥ U) = ∫ x, H x * U x ∂ρ := by
  classical
  let w : α → ℝ≥0∞ := fun x => ENNReal.ofReal ‖U x‖
  let ρ' : Measure α := ρ.withDensity w
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hUm)
  have hρ' : IsFiniteMeasure ρ' := by
    refine isFiniteMeasure_withDensity ?_
    have hEq : ∫⁻ x, w x ∂ρ = ∫⁻ x, ‖U x‖ₑ ∂ρ := by
      apply lintegral_congr
      intro x
      dsimp only [w]
      rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [hEq]
    exact ne_of_lt hU.2
  let f : α → ℝ := fun x => if U x = 0 then 0 else U x / ‖U x‖
  have hf_meas : Measurable f := by
    have hdiv : Measurable fun x => U x / ‖U x‖ := hUm.div (continuous_norm.measurable.comp hUm)
    exact Measurable.ite (hUm (measurableSet_singleton 0)) measurable_const hdiv
  have hf_bound : ∀ x, |f x| ≤ 1 := by
    intro x
    rw [← Real.norm_eq_abs]
    by_cases hx : U x = 0
    · simp [f, hx]
    · have hnorm : ‖U x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp only [f, hx, ite_false]
      rw [norm_div, Real.norm_of_nonneg (norm_nonneg (U x))]
      exact div_self hnorm |> le_of_eq
  have hf_int : Integrable f ρ' :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hf_bound x)
  have hvec : ρ'.withDensityᵥ f = ρ.withDensityᵥ U := by
    apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply hf_int hs, withDensityᵥ_apply hU hs]
    rw [← integral_indicator hs (f := f), ← integral_indicator hs (f := U)]
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := ρ) (f := w) hw_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hwx : (w x).toReal = ‖U x‖ := ENNReal.toReal_ofReal (norm_nonneg _)
      rw [hwx]
      by_cases hU0 : U x = 0
      · simp [f, hU0]
      · have hnorm : ‖U x‖ ≠ 0 := norm_ne_zero_iff.mpr hU0
        simp only [f, hU0, ite_false]
        rw [mul_div_cancel₀ _ hnorm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have hH' : ∫ᵛ x, H x ∂• (ρ'.withDensityᵥ f) = ∫ x, H x * f x ∂ρ' :=
    integral_withDensityᵥ_eq_integral_mul_of_isFiniteMeasure hf_int hf_meas hHm hHb
  calc
    ∫ᵛ x, H x ∂• (ρ.withDensityᵥ U) = ∫ᵛ x, H x ∂• (ρ'.withDensityᵥ f) := by rw [hvec]
    _ = ∫ x, H x * f x ∂ρ' := hH'
    _ = ∫ x, (w x).toReal • (H x * f x) ∂ρ :=
      integral_withDensity_eq_integral_toReal_smul
        (μ := ρ) (f := w) hw_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = ∫ x, H x * U x ∂ρ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
      by_cases hU0 : U x = 0
      · simp [f, hU0]
      · have hnorm : ‖U x‖ ≠ 0 := norm_ne_zero_iff.mpr hU0
        simp only [f, hU0, ite_false]
        calc ‖U x‖ * (H x * (U x / ‖U x‖)) = H x * (‖U x‖ * (U x / ‖U x‖)) := by ring
          _ = H x * U x := by rw [mul_div_cancel₀ _ hnorm]

/-- A cumulative function `t ↦ ν((0, t])` of a finite variation vector measure on `ℝ≥0` has
bounded variation. -/
lemma boundedVariationOn_apply_Ioc_zero (ν : VectorMeasure ℝ≥0 ℝ)
    [IsFiniteMeasure ν.variation] :
    BoundedVariationOn (fun t : ℝ≥0 => ν (Set.Ioc 0 t)) Set.univ := by
  let F : ℝ≥0 → ℝ := fun t => ν (Set.Ioc 0 t)
  have hle : eVariationOn F Set.univ ≤ ν.variation Set.univ := by
    rw [eVariationOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu, -⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (F (u (i + 1))) (F (u i)) ≤ ν.variation (Set.Ioc (u i) (u (i + 1))) := by
      intro i _
      have hu_le : u i ≤ u (i + 1) := hu (Nat.le_succ i)
      have hsets : Set.Ioc 0 (u (i + 1)) =
          Set.Ioc 0 (u i) ∪ Set.Ioc (u i) (u (i + 1)) := by
        ext x
        simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h0, hle⟩
          rcases le_or_gt x (u i) with hx | hx
          · exact Or.inl ⟨h0, hx⟩
          · exact Or.inr ⟨hx, hle⟩
        · rintro (⟨h0, hx⟩ | ⟨hx, hle⟩)
          · exact ⟨h0, hx.trans hu_le⟩
          · exact ⟨lt_of_le_of_lt bot_le hx, hle⟩
      have hdisj : Disjoint (Set.Ioc 0 (u i)) (Set.Ioc (u i) (u (i + 1))) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx1 hx2
        exact (not_lt_of_ge hx1.2) hx2.1
      have hadd : F (u (i + 1)) - F (u i) = ν (Set.Ioc (u i) (u (i + 1))) := by
        change ν (Set.Ioc 0 (u (i + 1))) - ν (Set.Ioc 0 (u i)) =
          ν (Set.Ioc (u i) (u (i + 1)))
        rw [hsets, VectorMeasure.of_union hdisj measurableSet_Ioc measurableSet_Ioc]
        ring
      calc
        edist (F (u (i + 1))) (F (u i)) = ‖F (u (i + 1)) - F (u i)‖ₑ :=
          edist_eq_enorm_sub ..
        _ = ‖ν (Set.Ioc (u i) (u (i + 1)))‖ₑ := by rw [hadd]
        _ ≤ ν.variation (Set.Ioc (u i) (u (i + 1))) := VectorMeasure.enorm_measure_le_variation ν _
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range n))
        (fun i => Set.Ioc (u i) (u (i + 1))) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Set.disjoint_left.mpr ?_
        intro x hx1 hx2
        have hle : u (i + 1) ≤ u j := hu (Nat.succ_le_of_lt hlt)
        exact (not_lt_of_ge (hx1.2.trans hle)) hx2.1
      · refine (Set.disjoint_left.mpr ?_).symm
        intro x hx2 hx1
        have hle : u (j + 1) ≤ u i := hu (Nat.succ_le_of_lt hgt)
        exact (not_lt_of_ge (hx2.2.trans hle)) hx1.1
    calc
      ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
          ≤ ∑ i ∈ Finset.range n, ν.variation (Set.Ioc (u i) (u (i + 1))) :=
            Finset.sum_le_sum hterm
      _ = ν.variation (⋃ i ∈ Finset.range n, Set.Ioc (u i) (u (i + 1))) :=
            (measure_biUnion_finset hdisj (fun i _ => measurableSet_Ioc)).symm
      _ ≤ ν.variation Set.univ := measure_mono (Set.subset_univ _)
  exact ne_top_of_le_ne_top (by simp) hle

/-- If a càdlàg bounded variation path is the cumulative function `t ↦ ν((0, t])` of a finite
variation vector measure with no mass at `0`, then its Stieltjes vector measure is `ν`. -/
lemma vectorMeasure_eq_of_eq_apply_Ioc_zero (ν : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure ν.variation]
    {F : ℝ≥0 → ℝ} (hF : ∀ t, F t = ν (Set.Ioc 0 t))
    (hBV : BoundedVariationOn F Set.univ) (hCad : IsCadlag F) (hν0 : ν {0} = 0) :
    hBV.vectorMeasure = ν := by
  classical
  let C : Set (Set ℝ≥0) := {s | ∃ a b : ℝ≥0, a ≤ b ∧ Set.Ioc a b = s}
  apply VectorMeasure.ext_of_generateFrom (C := C)
  · rintro s ⟨a, b, hab, rfl⟩
    rw [BoundedVariationOn.vectorMeasure_Ioc (f := F) (a := a) (b := b) hBV hab]
    have hR : Function.rightLim F = F := funext fun t =>
      rightLim_eq_self_of_isRightContinuous hCad.isRightContinuous t
    rw [hR, hF b, hF a]
    have hsets : Set.Ioc 0 b = Set.Ioc 0 a ∪ Set.Ioc a b := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union]
      constructor
      · rintro ⟨h0, hle⟩
        rcases le_or_gt x a with hx | hx
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨hx, hle⟩
      · rintro (⟨h0, hx⟩ | ⟨hx, hle⟩)
        · exact ⟨h0, hx.trans hab⟩
        · exact ⟨lt_of_le_of_lt bot_le hx, hle⟩
    have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    rw [hsets, VectorMeasure.of_union hdisj measurableSet_Ioc measurableSet_Ioc]
    ring
  · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc_le ℝ≥0)
  · intro s hs t ht hne
    rcases hs with ⟨a, b, hab, rfl⟩
    rcases ht with ⟨c', d, hcd, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := hne
    have h : max a c' ≤ min b d :=
      le_trans (max_le hx1.1.le hx2.1.le) (le_min hx1.2 hx2.2)
    refine ⟨max a c', min b d, h, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  · -- equality on the whole space, using the exhaustion `Icc 0 n`
    let S : ℕ → Set ℝ≥0 := fun n => Set.Icc 0 (n : ℝ≥0)
    have hSmono : Monotone S := by
      intro m n hmn x hx
      exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
    have hSmeas : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Icc
    have hSunion : (⋃ n, S n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ≥0)
      exact ⟨n, bot_le, hn⟩
    have hval : ∀ n, hBV.vectorMeasure (S n) = ν (S n) := by
      intro n
      rw [show S n = Set.Icc 0 (n : ℝ≥0) from rfl]
      rw [BoundedVariationOn.vectorMeasure_Icc (f := F) (a := (0 : ℝ≥0)) (b := (n : ℝ≥0)) hBV bot_le]
      have hR : Function.rightLim F = F := funext fun t =>
        rightLim_eq_self_of_isRightContinuous hCad.isRightContinuous t
      have hL0 : Function.leftLim F 0 = F 0 :=
        leftLim_eq_of_isBot (f := F) (a := 0) (fun _ => bot_le)
      rw [hR, hL0, hF (n : ℝ≥0)]
      have hF0 : F 0 = 0 := by simp [hF]
      rw [hF0, sub_zero]
      have hsets : S n = {0} ∪ Set.Ioc 0 (n : ℝ≥0) := by
        ext x
        simp only [S, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨h0, hn⟩
          rcases eq_or_lt_of_le h0 with rfl | hpos
          · exact Or.inl rfl
          · exact Or.inr ⟨hpos, hn⟩
        · rintro (rfl | ⟨hpos, hn⟩)
          · exact ⟨le_rfl, bot_le⟩
          · exact ⟨hpos.le, hn⟩
      have hIccEq : Set.Icc 0 (n : ℝ≥0) = {0} ∪ Set.Ioc 0 (n : ℝ≥0) := hsets
      rw [hIccEq, VectorMeasure.of_union (by simp) (measurableSet_singleton 0) measurableSet_Ioc,
        hν0, zero_add]
    have hlim1 := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat
      (v := hBV.vectorMeasure) hSmono hSmeas
    have hlim2 := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat
      (v := ν) hSmono hSmeas
    rw [hSunion] at hlim1 hlim2
    have hlim1' : Tendsto (fun n => hBV.vectorMeasure (S n)) atTop
        (𝓝 (hBV.vectorMeasure Set.univ)) := hlim1
    have hlim2' : Tendsto (fun n => hBV.vectorMeasure (S n)) atTop
        (𝓝 (ν Set.univ)) := by
      simpa only [hval] using hlim2
    exact tendsto_nhds_unique hlim1' hlim2'

end PathwiseProduct

end Kallenberg.Internal.Discounted
