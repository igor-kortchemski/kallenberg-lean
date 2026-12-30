/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: the identity for tail averages in L² of the unit interval

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

namespace TailAverage

private lemma preimage_coe_Ioc (a b : ℝ≥0) :
    ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]

private lemma image_coe_Ioc_subset (a b : ℝ≥0) :
    Set.Ioc (a : ℝ) (b : ℝ) ⊆ Set.Ici 0 := by
  intro x hx
  exact a.coe_nonneg.trans hx.1.le

/-- The tail integral on a real interval. -/
private noncomputable def realTailIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Set.Ioc x 1, f s

/-- The tail average on a real interval, with value zero at the right endpoint. -/
private noncomputable def realTailAverage (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x)⁻¹ * realTailIntegral f x

private lemma integral_coe_Ioc (a b : ℝ≥0) (g : ℝ → ℝ) :
    ∫ x in Set.Ioc (a : ℝ) (b : ℝ), g x =
      ∫ t in Set.Ioc a b, g (t : ℝ) ∂lebesgueNNReal := by
  have h := (show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).setIntegral_map
    (μ := lebesgueNNReal) g (Set.Ioc (a : ℝ) (b : ℝ))
  rw [lebesgueNNReal_map_coe, Measure.restrict_restrict_of_subset (image_coe_Ioc_subset a b),
    preimage_coe_Ioc] at h
  exact h

private lemma realTailIntegral_coe (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    realTailIntegral (fun x ↦ u x.toNNReal) (t : ℝ) =
      ∫ s in Set.Ioc t 1, u s ∂lebesgueNNReal := by
  simpa only [realTailIntegral, Real.toNNReal_coe, NNReal.coe_one] using
    integral_coe_Ioc t 1 (fun x ↦ u x.toNNReal)

private lemma realTailAverage_coe (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    realTailAverage (fun x ↦ u x.toNNReal) (t : ℝ) = tailAverage u t := by
  rw [realTailAverage, realTailIntegral_coe]
  rfl

/-- A primitive of `-f`, equal to the tail integral on the unit interval. -/
private noncomputable def realTailPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, -f s

private lemma realTailPrimitive_eq (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    realTailPrimitive f x = realTailIntegral f x := by
  rw [realTailPrimitive, intervalIntegral.integral_neg, ← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hx]
  rfl

private lemma intervalIntegrable_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : IntervalIntegrable f volume 0 c := by
  have hfi : IntegrableOn f (Set.Ioc 0 1) := hf.integrable (by norm_num)
  have hsub : Set.Ioc (0 : ℝ) c ⊆ Set.Ioc 0 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hc₁⟩
  have hfi' : IntegrableOn f (Set.Icc 0 c) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := f) (μ := volume) (a := 0) (b := c)).mpr
      (hfi.mono_set hsub)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hc₀).mpr hfi'

private lemma realTailPrimitive_ac {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    AbsolutelyContinuousOnInterval (realTailPrimitive f) 0 c := by
  have h := (intervalIntegrable_of_memLp hf (by norm_num) le_rfl).neg
  have hbase : (1 : ℝ) ∈ Set.uIcc 0 1 := by simp
  have hac := h.absolutelyContinuousOnInterval_intervalIntegral hbase
  apply hac.mono
  rw [Set.uIcc_of_le hc₀, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Set.Icc_subset_Icc_right hc₁

private lemma realTailAverage_continuousOn_Icc {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) : ContinuousOn (realTailAverage f) (Set.Icc 0 c) := by
  have hU := (realTailPrimitive_ac hf hc₀ hc₁.le).continuousOn
  rw [Set.uIcc_of_le hc₀] at hU
  have hU' : ContinuousOn (realTailIntegral f) (Set.Icc 0 c) :=
    hU.congr fun x hx ↦ (realTailPrimitive_eq f (hx.2.trans hc₁.le)).symm
  have hden : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc 0 c) :=
    continuousOn_const.sub continuousOn_id
  have hne : ∀ x ∈ Set.Icc (0 : ℝ) c, 1 - x ≠ 0 := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hc₁
    exact sub_ne_zero.mpr (ne_of_gt hx1)
  exact (hden.inv₀ hne).mul hU'

private lemma realTailAverage_continuousOn {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ContinuousOn (realTailAverage f) (Set.Ioo 0 1) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  rcases hx with ⟨hx₀, hx₁⟩
  let c : ℝ := (x + 1) / 2
  have hc₀ : 0 ≤ c := by dsimp [c]; linarith
  have hc₁ : c < 1 := by dsimp [c]; linarith
  have hxc : x < c := by dsimp [c]; linarith
  refine ⟨Set.Iio c, isOpen_Iio, hxc, ?_⟩
  exact (realTailAverage_continuousOn_Icc hf hc₀ hc₁).mono fun y hy ↦
    ⟨hy.1.1.le, hy.2.le⟩

private lemma realTailAverage_integrableOn_Icc {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    IntegrableOn (fun x ↦ realTailAverage f x ^ 2) (Set.Ioc 0 c) := by
  exact ((realTailAverage_continuousOn_Icc hf hc₀ hc₁).pow 2).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

private lemma realTailAverage_sq_integral_by_parts {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    (∫ x in (0 : ℝ)..c, realTailAverage f x ^ 2) =
      realTailPrimitive f c ^ 2 / (1 - c) - realTailPrimitive f 0 ^ 2 +
        2 * ∫ x in (0 : ℝ)..c, realTailPrimitive f x * f x / (1 - x) := by
  let U : ℝ → ℝ := realTailPrimitive f
  let w : ℝ → ℝ := fun x ↦ (1 - x)⁻¹
  let F : ℝ → ℝ := fun x ↦ U x ^ 2
  have hU : AbsolutelyContinuousOnInterval U 0 c := realTailPrimitive_ac hf hc₀ hc₁.le
  have hwne : ∀ x ∈ Set.uIcc (0 : ℝ) c, 1 - x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hc₀] at hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hc₁
    exact sub_ne_zero.mpr (ne_of_gt hx1)
  have hw : AbsolutelyContinuousOnInterval w 0 c := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (contDiffOn_const.sub contDiffOn_id).inv hwne
  have hF : AbsolutelyContinuousOnInterval F 0 c := by
    simpa only [F, pow_two] using hU.fun_mul hU
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hw
  have hwderiv : ∀ x : ℝ, x < 1 → deriv w x = ((1 - x) ^ 2)⁻¹ := by
    intro x hx
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).fun_inv
      (sub_ne_zero.mpr (ne_of_gt hx))
    have heq : -(-1 : ℝ) / (1 - x) ^ 2 = ((1 - x) ^ 2)⁻¹ := by ring
    rw [← heq]
    simpa only [w, Pi.sub_apply, Pi.one_apply, id_eq, sub_zero, zero_sub, neg_neg] using hd.deriv
  have hderivU : ∀ᵐ x : ℝ, x ∈ Set.uIcc 0 1 → HasDerivAt U (-f x) x := by
    have hi := (intervalIntegrable_of_memLp hf (by norm_num) le_rfl).neg
    have h := hi.ae_hasDerivAt_integral
    filter_upwards [h] with x hx hx1
    exact hx hx1 1 (by simp)
  have hleft : (∫ x in (0 : ℝ)..c, F x * deriv w x) =
      ∫ x in (0 : ℝ)..c, realTailAverage f x ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [Set.uIoc_of_le hc₀] at hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hc₁
    rw [hwderiv x hx1]
    dsimp [F, U, w]
    rw [realTailAverage, ← realTailPrimitive_eq f hx1.le, ← inv_pow]
    ring
  have hright : (∫ x in (0 : ℝ)..c, deriv F x * w x) =
      -2 * ∫ x in (0 : ℝ)..c, U x * f x / (1 - x) := by
    have hcongr : (∫ x in (0 : ℝ)..c, deriv F x * w x) =
        ∫ x in (0 : ℝ)..c, -2 * (U x * f x / (1 - x)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderivU] with x hx hxI
      rw [Set.uIoc_of_le hc₀] at hxI
      have hxmem : x ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num)]
        exact ⟨hxI.1.le, hxI.2.trans hc₁.le⟩
      have hdx := (hx hxmem).pow 2
      change deriv (U ^ 2) x * w x = _
      rw [hdx.deriv]
      dsimp [w]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hleft, hright] at hparts
  dsimp [F, U, w] at hparts ⊢
  rw [show (1 - (0 : ℝ))⁻¹ = 1 by norm_num] at hparts
  rw [div_eq_mul_inv]
  linarith

private lemma realTailPrimitive_sq_div_le {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    realTailPrimitive f c ^ 2 / (1 - c) ≤ ∫ x in Set.Ioc c 1, f x ^ 2 := by
  have hsub : Set.Ioc c 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ ⟨hc₀.trans_lt hx.1, hx.2⟩
  have hfc : MemLp f 2 (volume.restrict (Set.Ioc c 1)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfc' : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Ioc c 1)) := by
    simpa using hfc
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal (2 : ℝ))
      (volume.restrict (Set.Ioc c 1)) := by
    simpa using (memLp_const (1 : ℝ) (p := ENNReal.ofReal (2 : ℝ))
      (μ := volume.restrict (Set.Ioc c 1)))
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Set.Ioc c 1)) hpq hfc' h1
  have hA : (∫ x in Set.Ioc c 1, ‖f x‖ ^ (2 : ℝ)) = ∫ x in Set.Ioc c 1, f x ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change ‖f x‖ ^ (2 : ℝ) = f x ^ 2
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hB : (∫ _x in Set.Ioc c 1, ‖(1 : ℝ)‖ ^ (2 : ℝ)) = 1 - c := by
    simp [measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hc₁.le)]
  rw [hA, hB] at hh
  simp only [norm_one, mul_one] at hh
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  have hU : ‖realTailPrimitive f c‖ ≤
      √(∫ x in Set.Ioc c 1, f x ^ 2) * √(1 - c) := by
    calc
      ‖realTailPrimitive f c‖ = ‖∫ x in Set.Ioc c 1, f x‖ := by
        rw [realTailPrimitive_eq f hc₁.le, realTailIntegral]
      _ ≤ ∫ x in Set.Ioc c 1, ‖f x‖ := norm_integral_le_integral_norm _
      _ ≤ √(∫ x in Set.Ioc c 1, f x ^ 2) * √(1 - c) := hh
  have hA0 : 0 ≤ ∫ x in Set.Ioc c 1, f x ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg (f x)
  have hsquare : realTailPrimitive f c ^ 2 ≤
      (∫ x in Set.Ioc c 1, f x ^ 2) * (1 - c) := by
    calc
      realTailPrimitive f c ^ 2 = ‖realTailPrimitive f c‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (√(∫ x in Set.Ioc c 1, f x ^ 2) * √(1 - c)) ^ 2 := by
        nlinarith [norm_nonneg (realTailPrimitive f c),
          Real.sqrt_nonneg (∫ x in Set.Ioc c 1, f x ^ 2), Real.sqrt_nonneg (1 - c)]
      _ = (∫ x in Set.Ioc c 1, f x ^ 2) * (1 - c) := by
        rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt (sub_nonneg.mpr hc₁.le)]
  exact (div_le_iff₀ (sub_pos.mpr hc₁)).mpr hsquare

private noncomputable def tailCutoff (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 1)

private lemma tailCutoff_nonneg (n : ℕ) : 0 ≤ tailCutoff n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by norm_cast; omega
  have h := (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hn
  dsimp [tailCutoff]
  linarith

private lemma tailCutoff_lt_one (n : ℕ) : tailCutoff n < 1 := by
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  dsimp [tailCutoff]
  linarith

private lemma tailCutoff_mono : Monotone tailCutoff := by
  intro n m hnm
  dsimp [tailCutoff]
  have h : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hi : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
  linarith

private lemma tendsto_tailCutoff : Tendsto tailCutoff atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa only [sub_zero] using h

private lemma tendsto_tailCutoff_integral {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    Tendsto (fun n ↦ ∫ x in Set.Ioc 0 (tailCutoff n), F x) atTop
      (𝓝 (∫ x in Set.Ioc 0 1, F x)) := by
  have h := (aecover_Ioc_of_Ioc (μ := volume) (l := atTop)
    (a := fun _ : ℕ ↦ (0 : ℝ)) (b := tailCutoff) tendsto_const_nhds tendsto_tailCutoff).integral_tendsto_of_countably_generated hF
  apply h.congr'
  filter_upwards with n
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
    (Set.Ioc_subset_Ioc_right (tailCutoff_lt_one n).le)]

private lemma tendsto_tail_sq_integral_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    Tendsto (fun n ↦ ∫ x in Set.Ioc (tailCutoff n) 1, f x ^ 2) atTop (𝓝 0) := by
  have hfull : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioc 0 1) := hf.integrable_sq
  have hfi : ∃ n, IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioc (tailCutoff n) 1) := by
    refine ⟨0, hfull.mono_set (Set.Ioc_subset_Ioc_left (tailCutoff_nonneg 0))⟩
  have hanti : Antitone (fun n ↦ Set.Ioc (tailCutoff n) 1) := by
    intro n m hnm
    exact Set.Ioc_subset_Ioc_left (tailCutoff_mono hnm)
  have h := tendsto_setIntegral_of_antitone
    (μ := volume) (f := fun x ↦ f x ^ 2) (s := fun n ↦ Set.Ioc (tailCutoff n) 1)
    (fun _ ↦ measurableSet_Ioc) hanti hfi
  have hinter : (⋂ n, Set.Ioc (tailCutoff n) 1) = {1} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hle : (1 : ℝ) ≤ x := by
        apply le_of_tendsto tendsto_tailCutoff
        exact Eventually.of_forall fun n ↦ (hx n).1.le
      exact le_antisymm (hx 0).2 hle
    · rintro rfl n
      exact ⟨tailCutoff_lt_one n, le_rfl⟩
  rw [hinter] at h
  simpa using h

private lemma tendsto_boundary_term {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    Tendsto (fun n ↦ realTailPrimitive f (tailCutoff n) ^ 2 / (1 - tailCutoff n)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall fun n ↦ div_nonneg (sq_nonneg _) (sub_nonneg.mpr (tailCutoff_lt_one n).le)
  · exact Eventually.of_forall fun n ↦ realTailPrimitive_sq_div_le hf (tailCutoff_nonneg n) (tailCutoff_lt_one n)
  · exact tendsto_tail_sq_integral_zero hf

private lemma realTailPrimitive_zero (f : ℝ → ℝ) :
    realTailPrimitive f 0 = ∫ x in Set.Ioc 0 1, f x := by
  rw [realTailPrimitive_eq f zero_le_one]
  rfl

private lemma realTailPrimitive_mul_div_eq (f : ℝ → ℝ) {x : ℝ} (hx₁ : x ≤ 1) :
    realTailPrimitive f x * f x / (1 - x) = realTailAverage f x * f x := by
  rw [realTailAverage, ← realTailPrimitive_eq f hx₁]
  ring

private lemma quadratic_identity_of_memLp_tail {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hA : MemLp (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) ^ 2) =
      (∫ x in Set.Ioc 0 1, f x ^ 2) - (∫ x in Set.Ioc 0 1, f x) ^ 2 := by
  have hprod : Integrable (fun x ↦ realTailAverage f x * f x)
      (volume.restrict (Set.Ioc 0 1)) := hA.integrable_mul hf
  have hcross : Integrable (fun x ↦ realTailPrimitive f x * f x / (1 - x))
      (volume.restrict (Set.Ioc 0 1)) := by
    apply hprod.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (realTailPrimitive_mul_div_eq f hx.2).symm
  have hlimB := (tendsto_boundary_term hf).sub_const (realTailPrimitive f 0 ^ 2)
  have hlimC := (tendsto_tailCutoff_integral hcross).const_mul 2
  have hlim := hlimB.add hlimC
  have hparts : ∀ n : ℕ, (∫ x in Set.Ioc 0 (tailCutoff n), realTailAverage f x ^ 2) =
      realTailPrimitive f (tailCutoff n) ^ 2 / (1 - tailCutoff n) - realTailPrimitive f 0 ^ 2 +
        2 * ∫ x in Set.Ioc 0 (tailCutoff n), realTailPrimitive f x * f x / (1 - x) := by
    intro n
    have h := realTailAverage_sq_integral_by_parts hf (tailCutoff_nonneg n) (tailCutoff_lt_one n)
    rwa [intervalIntegral.integral_of_le (tailCutoff_nonneg n),
      intervalIntegral.integral_of_le (tailCutoff_nonneg n)] at h
  have hlim' : Tendsto (fun n ↦ ∫ x in Set.Ioc 0 (tailCutoff n), realTailAverage f x ^ 2) atTop
      (𝓝 (-realTailPrimitive f 0 ^ 2 +
        2 * ∫ x in Set.Ioc 0 1, realTailPrimitive f x * f x / (1 - x))) := by
    have he := hlim.congr' (Eventually.of_forall fun n ↦ (hparts n).symm)
    simpa only [zero_sub] using he
  have hA2 : Integrable (fun x ↦ realTailAverage f x ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
    hA.integrable_sq
  have heq := tendsto_nhds_unique (tendsto_tailCutoff_integral hA2) hlim'
  have hcross_eq : (∫ x in Set.Ioc 0 1, realTailPrimitive f x * f x / (1 - x)) =
      ∫ x in Set.Ioc 0 1, realTailAverage f x * f x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact realTailPrimitive_mul_div_eq f hx.2
  rw [hcross_eq] at heq
  have hf2 : Integrable (fun x ↦ f x ^ 2) (volume.restrict (Set.Ioc 0 1)) := hf.integrable_sq
  calc
    (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) ^ 2) =
        ∫ x in Set.Ioc 0 1, f x ^ 2 - 2 * (realTailAverage f x * f x) + realTailAverage f x ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by ring
    _ = (∫ x in Set.Ioc 0 1, f x ^ 2) - 2 * (∫ x in Set.Ioc 0 1, realTailAverage f x * f x) +
        ∫ x in Set.Ioc 0 1, realTailAverage f x ^ 2 := by
      rw [integral_add (f := fun x ↦ f x ^ 2 - 2 * (realTailAverage f x * f x))
        (g := fun x ↦ realTailAverage f x ^ 2) (hf2.sub (hprod.const_mul 2)) hA2,
        integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * (realTailAverage f x * f x))
          hf2 (hprod.const_mul 2), integral_const_mul]
    _ = (∫ x in Set.Ioc 0 1, f x ^ 2) - (∫ x in Set.Ioc 0 1, f x) ^ 2 := by
      rw [heq, realTailPrimitive_zero]
      ring

private lemma realTailAverage_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    AEStronglyMeasurable (realTailAverage f) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have h := (realTailAverage_continuousOn hf).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  rwa [restrict_Ioo_eq_restrict_Ioc] at h

private lemma realTailAverage_norm_le_of_bound {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖f x‖ ≤ K) :
    ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖realTailAverage f x‖ ≤ K := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp [realTailAverage, realTailIntegral, hK]
  have hsub : Set.Ioc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
  have hfi : IntegrableOn f (Set.Ioc 0 1) := hf.integrable (by norm_num)
  have hfiTail : IntegrableOn f (Set.Ioc x 1) := hfi.mono_set hsub
  have hconst : IntegrableOn (fun _ : ℝ ↦ K) (Set.Ioc x 1) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htail : ∀ᵐ y ∂volume.restrict (Set.Ioc x 1), ‖f y‖ ≤ K :=
    ae_restrict_of_ae_restrict_of_subset hsub hbound
  have hint : (∫ y in Set.Ioc x 1, ‖f y‖) ≤ K * (1 - x) := by
    calc
      (∫ y in Set.Ioc x 1, ‖f y‖) ≤ ∫ _y in Set.Ioc x 1, K :=
        setIntegral_mono_ae_restrict hfiTail.norm hconst htail
      _ = K * (1 - x) := by
        simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx1.le),
          mul_comm]
  rw [realTailAverage, norm_mul, norm_inv, Real.norm_of_nonneg (sub_nonneg.mpr hx1.le)]
  calc
    (1 - x)⁻¹ * ‖realTailIntegral f x‖ ≤ (1 - x)⁻¹ * (K * (1 - x)) := by
      gcongr
      exact (norm_integral_le_integral_norm _).trans hint
    _ = K := by
      field_simp [sub_ne_zero.mpr (ne_of_gt hx1)]

private lemma memLp_realTailAverage_of_bound {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖f x‖ ≤ K) :
    MemLp (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  MemLp.of_bound (realTailAverage_aestronglyMeasurable hf) K
    (realTailAverage_norm_le_of_bound hf hK hbound)

private lemma quadratic_identity_of_bound {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖f x‖ ≤ K) :
    (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) ^ 2) =
      (∫ x in Set.Ioc 0 1, f x ^ 2) - (∫ x in Set.Ioc 0 1, f x) ^ 2 :=
  quadratic_identity_of_memLp_tail hf (memLp_realTailAverage_of_bound hf hK hbound)

private lemma eLpNorm_realTailAverage_le_two_of_bound {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ‖f x‖ ≤ K) :
    eLpNorm (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      2 * eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let c : ℝ → ℝ := fun x ↦ f x - realTailAverage f x
  have hA := memLp_realTailAverage_of_bound hf hK hbound
  have hc : MemLp c 2 μ := hf.sub hA
  have hQ := quadratic_identity_of_bound hf hK hbound
  have hQle : (∫ x in Set.Ioc 0 1, c x ^ 2) ≤ ∫ x in Set.Ioc 0 1, f x ^ 2 := by
    change (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) ^ 2) ≤ _
    rw [hQ]
    exact sub_le_self _ (sq_nonneg _)
  have hcNorm : lpNorm c 2 μ = (∫ x in Set.Ioc 0 1, c x ^ 2) ^ (2⁻¹ : ℝ) := by
    have h := lpNorm_eq_integral_norm_rpow_toReal (p := 2) (μ := μ) (f := c)
      (by norm_num) (by norm_num) hc.aestronglyMeasurable
    norm_num [Real.norm_eq_abs, sq_abs] at h
    simpa only [μ, one_div] using h
  have hfNorm : lpNorm f 2 μ = (∫ x in Set.Ioc 0 1, f x ^ 2) ^ (2⁻¹ : ℝ) := by
    have h := lpNorm_eq_integral_norm_rpow_toReal (p := 2) (μ := μ) (f := f)
      (by norm_num) (by norm_num) hf.aestronglyMeasurable
    norm_num [Real.norm_eq_abs, sq_abs] at h
    simpa only [μ, one_div] using h
  have hcle : lpNorm c 2 μ ≤ lpNorm f 2 μ := by
    rw [hcNorm, hfNorm]
    exact Real.rpow_le_rpow (integral_nonneg fun x ↦ sq_nonneg (c x)) hQle (by norm_num)
  have hcle' : eLpNorm c 2 μ ≤ eLpNorm f 2 μ := by
    rw [← ofReal_lpNorm hc, ← ofReal_lpNorm hf]
    exact ENNReal.ofReal_le_ofReal hcle
  calc
    eLpNorm (realTailAverage f) 2 μ = eLpNorm (f - c) 2 μ := by
      congr 1
      funext x
      dsimp [c]
      abel
    _ ≤ eLpNorm f 2 μ + eLpNorm c 2 μ := eLpNorm_sub_le (by norm_num)
    _ ≤ 2 * eLpNorm f 2 μ := by
      rw [two_mul]
      gcongr

private noncomputable def boundedTruncation (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (f x))

private lemma boundedTruncation_abs_le (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |boundedTruncation f n x| ≤ (n : ℝ) + 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩

private lemma boundedTruncation_abs_le_abs (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |boundedTruncation f n x| ≤ |f x| := by
  have hB : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hlo : -|f x| ≤ boundedTruncation f n x := by
    calc
      -|f x| = min (-|f x|) (f x) := (min_eq_left (neg_abs_le (f x))).symm
      _ ≤ min ((n : ℝ) + 1) (f x) := min_le_min (by linarith [abs_nonneg (f x)]) le_rfl
      _ ≤ boundedTruncation f n x := le_max_right _ _
  have hhi : boundedTruncation f n x ≤ |f x| := by
    calc
      boundedTruncation f n x ≤ max (-((n : ℝ) + 1)) (f x) :=
        max_le_max le_rfl (min_le_right _ _)
      _ ≤ |f x| := max_le (by linarith [abs_nonneg (f x)]) (le_abs_self (f x))
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma boundedTruncation_eq_self {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (h : |f x| ≤ (n : ℝ) + 1) : boundedTruncation f n x = f x := by
  have hlo := neg_le_of_abs_le h
  have hhi := le_of_abs_le h
  unfold boundedTruncation
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma tendsto_boundedTruncation (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun n ↦ boundedTruncation f n x) atTop (𝓝 (f x)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |f x|
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro m hm
  apply boundedTruncation_eq_self
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

private lemma boundedTruncation_aestronglyMeasurable {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    AEStronglyMeasurable (boundedTruncation f n) μ := by
  exact (aemeasurable_const.max (aemeasurable_const.min hf.aemeasurable)).aestronglyMeasurable

private lemma memLp_boundedTruncation {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) (n : ℕ) :
    MemLp (boundedTruncation f n) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  apply MemLp.of_bound (boundedTruncation_aestronglyMeasurable hf.aestronglyMeasurable n) ((n : ℝ) + 1)
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact boundedTruncation_abs_le f n x

private lemma eLpNorm_boundedTruncation_le {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) (n : ℕ) :
    eLpNorm (boundedTruncation f n) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  apply eLpNorm_mono_ae (boundedTruncation_aestronglyMeasurable hf.aestronglyMeasurable n)
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact boundedTruncation_abs_le_abs f n x

private lemma tendsto_integral_boundedTruncation {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) {x : ℝ} (hx₀ : 0 ≤ x) :
    Tendsto (fun n ↦ ∫ s in Set.Ioc x 1, boundedTruncation f n s) atTop
      (𝓝 (∫ s in Set.Ioc x 1, f s)) := by
  have hsub : Set.Ioc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨hx₀.trans_lt hy.1, hy.2⟩
  have hfi : IntegrableOn f (Set.Ioc 0 1) := hf.integrable (by norm_num)
  have hfiTail : IntegrableOn f (Set.Ioc x 1) := hfi.mono_set hsub
  apply tendsto_integral_of_dominated_convergence (fun s ↦ ‖f s‖)
  · intro n
    exact (boundedTruncation_aestronglyMeasurable hf.aestronglyMeasurable n).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  · exact hfiTail.norm
  · intro n
    exact Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]
      exact boundedTruncation_abs_le_abs f n s
  · exact Eventually.of_forall fun s ↦ tendsto_boundedTruncation f s

private lemma tendsto_realTailAverage_boundedTruncation {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Tendsto (fun n ↦ realTailAverage (boundedTruncation f n) x) atTop
        (𝓝 (realTailAverage f x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  apply Tendsto.const_mul
  exact tendsto_integral_boundedTruncation hf hx.1.le

private lemma memLp_realTailAverage {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MemLp (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hmeas := realTailAverage_aestronglyMeasurable hf
  have hbound : eLpNorm (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
      2 * eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply Lp.eLpNorm_le_of_ae_tendsto (ι := ℕ) (u := atTop) (C := 2 * eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    · exact Eventually.of_forall fun n ↦
        (eLpNorm_realTailAverage_le_two_of_bound (K := (n : ℝ) + 1) (memLp_boundedTruncation hf n)
          (by positivity) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact boundedTruncation_abs_le f n x)).trans (by
          gcongr
          exact eLpNorm_boundedTruncation_le hf n)
    · intro n
      exact memLp_realTailAverage_of_bound (K := (n : ℝ) + 1) (memLp_boundedTruncation hf n)
        (by positivity) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact boundedTruncation_abs_le f n x) |>.aestronglyMeasurable
    · exact hmeas
    · exact tendsto_realTailAverage_boundedTruncation hf
  exact hbound.trans_lt (ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top)

private lemma quadratic_identity {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) ^ 2) =
      (∫ x in Set.Ioc 0 1, f x ^ 2) - (∫ x in Set.Ioc 0 1, f x) ^ 2 :=
  quadratic_identity_of_memLp_tail hf (memLp_realTailAverage hf)

private lemma integral_sq_add {μ : Measure ℝ} {a b : ℝ → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, (a x + b x) ^ 2 ∂μ) =
      (∫ x, a x ^ 2 ∂μ) + 2 * (∫ x, a x * b x ∂μ) + ∫ x, b x ^ 2 ∂μ := by
  have hab : Integrable (fun x ↦ a x * b x) μ := ha.integrable_mul hb
  calc
    (∫ x, (a x + b x) ^ 2 ∂μ) = ∫ x, a x ^ 2 + 2 * (a x * b x) + b x ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by ring
    _ = (∫ x, a x ^ 2 ∂μ) + 2 * (∫ x, a x * b x ∂μ) + ∫ x, b x ^ 2 ∂μ := by
      rw [integral_add (f := fun x ↦ a x ^ 2 + 2 * (a x * b x)) (g := fun x ↦ b x ^ 2)
        (ha.integrable_sq.add (hab.const_mul 2)) hb.integrable_sq,
        integral_add (f := fun x ↦ a x ^ 2) (g := fun x ↦ 2 * (a x * b x))
          ha.integrable_sq (hab.const_mul 2), integral_const_mul]

private lemma realTailAverage_add {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    realTailAverage (f + g) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      fun x ↦ realTailAverage f x + realTailAverage g x := by
  have hfi : IntegrableOn f (Set.Ioc 0 1) := hf.integrable (by norm_num)
  have hgi : IntegrableOn g (Set.Ioc 0 1) := hg.integrable (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hsub : Set.Ioc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
  simp only [realTailAverage, Pi.add_apply, realTailIntegral]
  rw [integral_add (hfi.mono_set hsub) (hgi.mono_set hsub)]
  ring

private lemma integral_sub_realTailAverage_mul {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MemLp (realTailAverage f) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      MemLp (realTailAverage g) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
        (∫ x in Set.Ioc 0 1, (f x - realTailAverage f x) * (g x - realTailAverage g x)) =
          (∫ x in Set.Ioc 0 1, f x * g x) -
            (∫ x in Set.Ioc 0 1, f x) * ∫ x in Set.Ioc 0 1, g x := by
  have hAf := memLp_realTailAverage hf
  have hAg := memLp_realTailAverage hg
  refine ⟨hAf, hAg, ?_⟩
  have hsum := quadratic_identity (hf.add hg)
  have hsum' : (∫ x in Set.Ioc 0 1,
      ((f x - realTailAverage f x) + (g x - realTailAverage g x)) ^ 2) =
        (∫ x in Set.Ioc 0 1, (f x + g x) ^ 2) - (∫ x in Set.Ioc 0 1, f x + g x) ^ 2 := by
    calc
      _ = ∫ x in Set.Ioc 0 1, ((f + g) x - realTailAverage (f + g) x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [realTailAverage_add hf hg] with x hx
        simp only [Pi.add_apply]
        rw [hx]
        ring
      _ = _ := hsum
  rw [integral_sq_add (a := fun x ↦ f x - realTailAverage f x)
    (b := fun x ↦ g x - realTailAverage g x) (hf.sub hAf) (hg.sub hAg),
    integral_sq_add (a := f) (b := g) hf hg] at hsum'
  have hfi : Integrable f (volume.restrict (Set.Ioc 0 1)) := hf.integrable (by norm_num)
  have hgi : Integrable g (volume.restrict (Set.Ioc 0 1)) := hg.integrable (by norm_num)
  rw [integral_add hfi hgi] at hsum'
  have hQf := quadratic_identity hf
  have hQg := quadratic_identity hg
  nlinarith

private lemma memLp_real_of_memLp {u : ℝ≥0 → ℝ}
    (hu : MemLp u 2 (lebesgueNNReal.restrict (Set.Ioc 0 1))) :
    MemLp (fun x ↦ u x.toNNReal) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have h : MemLp ((fun x ↦ u x.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ)) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
    change MemLp (fun t : ℝ≥0 ↦ u ((t : ℝ).toNNReal)) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1))
    simpa only [Real.toNNReal_coe] using hu
  have hmap := ((show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).memLp_map_measure_iff
    (μ := lebesgueNNReal.restrict (Set.Ioc 0 1))
    (g := fun x ↦ u x.toNNReal) (p := 2)).2 h
  rwa [map_lebesgueNNReal_restrict_Ioc] at hmap

private lemma memLp_tailAverage_of_real {u : ℝ≥0 → ℝ}
    (h : MemLp (realTailAverage (fun x ↦ u x.toNNReal)) 2
      (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MemLp (tailAverage u) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
  have hmap : MemLp (realTailAverage (fun x ↦ u x.toNNReal)) 2
      ((lebesgueNNReal.restrict (Set.Ioc 0 1)).map ((↑) : ℝ≥0 → ℝ)) := by
    rwa [map_lebesgueNNReal_restrict_Ioc]
  have hcomp := ((show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).memLp_map_measure_iff
    (μ := lebesgueNNReal.restrict (Set.Ioc 0 1))
    (g := realTailAverage (fun x ↦ u x.toNNReal)) (p := 2)).1 hmap
  have heq : tailAverage u = realTailAverage (fun x ↦ u x.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) := by
    funext t
    exact (realTailAverage_coe u t).symm
  rw [heq]
  exact hcomp

end TailAverage

/-- [kallenberg2021], Lemma 19.10 (ii): tail averages of square-integrable functions are square
integrable, with the centered covariance identity on the unit interval. -/
theorem integral_sub_tailAverage_mul {u v : ℝ≥0 → ℝ}
    (hu : MemLp u 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)))
    (hv : MemLp v 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1))) :
    MemLp (tailAverage u) 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)) ∧
      MemLp (tailAverage v) 2 (Measure.restrict lebesgueNNReal (Set.Ioc 0 1)) ∧
        ∫ t in Set.Ioc 0 1, (u t - tailAverage u t) * (v t - tailAverage v t) ∂lebesgueNNReal =
          (∫ t in Set.Ioc 0 1, u t * v t ∂lebesgueNNReal) -
            (∫ t in Set.Ioc 0 1, u t ∂lebesgueNNReal) * ∫ t in Set.Ioc 0 1, v t ∂lebesgueNNReal := by
  let f : ℝ → ℝ := fun x ↦ u x.toNNReal
  let g : ℝ → ℝ := fun x ↦ v x.toNNReal
  have hr := TailAverage.integral_sub_realTailAverage_mul
    (TailAverage.memLp_real_of_memLp hu) (TailAverage.memLp_real_of_memLp hv)
  refine ⟨TailAverage.memLp_tailAverage_of_real hr.1, TailAverage.memLp_tailAverage_of_real hr.2.1, ?_⟩
  have hcenter := TailAverage.integral_coe_Ioc 0 1
    (fun x ↦ (f x - TailAverage.realTailAverage f x) * (g x - TailAverage.realTailAverage g x))
  have hmul := TailAverage.integral_coe_Ioc 0 1 (fun x ↦ f x * g x)
  have hfmean := TailAverage.integral_coe_Ioc 0 1 f
  have hgmean := TailAverage.integral_coe_Ioc 0 1 g
  simp only [f, g, Real.toNNReal_coe, TailAverage.realTailAverage_coe, NNReal.coe_one] at hcenter hmul hfmean hgmean
  rw [← hcenter, ← hmul, ← hfmean, ← hgmean]
  exact hr.2.2

end Kallenberg.Internal.BrownianCalculus
