/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.LeastDerivative

import Kallenberg.Internal.MalliavinCalculus.ClosedChain
import Kallenberg.Internal.MalliavinCalculus.DirectionalStein
import Kallenberg.Internal.MalliavinCalculus.GaussianModels
import Kallenberg.Internal.MalliavinCalculus.GraphLimits
import all Kallenberg.Internal.MalliavinCalculus.RankExtension -- for the private helper `integral_mul_tendsto`
import Kallenberg.Internal.MalliavinCalculus.SmoothCore
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Auxiliary results: A strictly larger derivative on two half-lines

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace SplitLine

private abbrev P : Measure ℝ := gaussianReal 0 1

private abbrev ζ : ℝ → ℝ → ℝ := fun h x => h * x

private abbrev D : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
  fun X U => HasMalliavinDerivative ζ P 2 X U

private instance splitLineNullSingletonClass : NullSingletonClass P :=
  nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)

private instance splitLineHolderTriple_two_two_one :
    ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 where
  inv_add_inv_eq_inv := by
    simpa using ENNReal.inv_two_add_inv_two

/-- The folded coordinate map `T_s(x) = s |x|`. -/
private def T (s x : ℝ) : ℝ := s * |x|

/-- The folded derivative multiplier `J_s(x) = s sign x`. -/
private def J (s x : ℝ) : ℝ := s * Real.sign x

private lemma measurable_T (s : ℝ) : Measurable (T s) := by
  unfold T
  exact measurable_const.mul continuous_abs.measurable

private lemma measurable_sign : Measurable (Real.sign : ℝ → ℝ) := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma measurable_J (s : ℝ) : Measurable (J s) := by
  unfold J
  exact measurable_const.mul measurable_sign

private lemma abs_J_le_one {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) : |J s x| ≤ 1 := by
  have hsign : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  rcases hs with rfl | rfl
  · simp [J, hsign]
  · simp [J, hsign]

private lemma processMeasurableSpace_mul_eq :
    processMeasurableSpace (fun (h : ℝ) (x : ℝ) ↦ h * x) = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · apply processMeasurableSpace_le
    intro h
    exact measurable_const.mul measurable_id
  · have hle := le_iSup (fun h : ℝ ↦ MeasurableSpace.comap (fun x : ℝ ↦ h * x) inferInstance) (1 : ℝ)
    have hid : MeasurableSpace.comap (fun x : ℝ ↦ (1 : ℝ) * x) inferInstance =
        (inferInstance : MeasurableSpace ℝ) := by
      have hfun : (fun x : ℝ ↦ (1 : ℝ) * x) = id := by funext x; simp
      rw [hfun]
      exact MeasurableSpace.comap_id
    rw [hid] at hle
    simpa only [processMeasurableSpace] using hle

private lemma memGaussianLp_iff_memLp {p : ℝ≥0∞} {f : ℝ → ℝ} :
    MemGaussianLp (fun (h : ℝ) (x : ℝ) ↦ h * x) f p P ↔ MemLp f p P := by
  rw [MemGaussianLp, processMeasurableSpace_mul_eq]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, h.aestronglyMeasurable⟩

private lemma map_T_le_smul {s : ℝ} (hs : s = 1 ∨ s = -1) :
    P.map (T s) ≤ (2 : ℝ≥0∞) • P := by
  rw [Measure.le_iff]
  intro A hA
  have hpre : T s ⁻¹' A ⊆ A ∪ (fun x : ℝ ↦ -x) ⁻¹' A := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_union] at hx ⊢
    rcases hs with rfl | rfl
    · simp only [T, one_mul] at hx
      rcases le_or_gt 0 x with hx0 | hx0
      · left
        rwa [abs_of_nonneg hx0] at hx
      · right
        rwa [abs_of_neg hx0] at hx
    · simp only [T, neg_one_mul] at hx
      rcases le_or_gt 0 x with hx0 | hx0
      · right
        rwa [abs_of_nonneg hx0] at hx
      · left
        rwa [abs_of_neg hx0, neg_neg] at hx
  calc
    (P.map (T s)) A = P (T s ⁻¹' A) := Measure.map_apply (measurable_T s) hA
    _ ≤ P (A ∪ (fun x : ℝ ↦ -x) ⁻¹' A) := measure_mono hpre
    _ ≤ P A + P ((fun x : ℝ ↦ -x) ⁻¹' A) := measure_union_le _ _
    _ = P A + (P.map (fun x : ℝ ↦ -x)) A := by
      rw [Measure.map_apply (by fun_prop) hA]
    _ = P A + P A := by
      have hneg : P.map (fun x : ℝ ↦ -x) = P := by
        simpa [P] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
      rw [hneg]
    _ = ((2 : ℝ≥0∞) • P) A := by
      rw [Measure.smul_apply]
      simp [two_mul]

private lemma map_T_absolutelyContinuous {s : ℝ} (hs : s = 1 ∨ s = -1) :
    P.map (T s) ≪ P := by
  intro A hA
  have h := Measure.le_iff'.mp (map_T_le_smul hs) A
  rw [Measure.smul_apply] at h
  have hzero : ((2 : ℝ≥0∞) • P A) = 0 := by
    rw [hA]
    simp
  exact le_antisymm (h.trans_eq hzero) zero_le

private lemma ae_eq_comp_T {s : ℝ} (hs : s = 1 ∨ s = -1) {f g : ℝ → ℝ}
    (h : f =ᵐ[P] g) : (f ∘ T s) =ᵐ[P] (g ∘ T s) :=
  mem_ae_of_mem_ae_map (measurable_T s).aemeasurable
    ((map_T_absolutelyContinuous hs).ae_eq h)

private lemma eLpNorm_comp_T_le {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℝ → ℝ}
    (hf : MemLp f 2 P) :
    eLpNorm (f ∘ T s) 2 P ≤
      (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 P := by
  have hTac : P.map (T s) ≪ P := map_T_absolutelyContinuous hs
  have hae : AEStronglyMeasurable f (P.map (T s)) :=
    hf.aestronglyMeasurable.mono_ac hTac
  have heq : eLpNorm (f ∘ T s) 2 P = eLpNorm f 2 (P.map (T s)) :=
    (eLpNorm_map_measure hae (measurable_T s).aemeasurable).symm
  rw [heq]
  have hle := eLpNorm_le_of_measure_le_smul (μ := P) (μ' := P.map (T s))
    (map_T_le_smul hs) (f := f) (p := 2)
  simpa [smul_eq_mul] using hle

private lemma memLp_comp_T {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℝ → ℝ}
    (hf : MemLp f 2 P) : MemLp (f ∘ T s) 2 P := by
  rw [memLp_iff]
  have hle := eLpNorm_comp_T_le hs hf
  have hc : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hc hf)

private lemma memLp_J_comp_T {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℝ → ℝ}
    (hf : MemLp f 2 P) :
    MemLp (fun x => J s x * f (T s x)) 2 P := by
  have hcomp : MemLp (f ∘ T s) 2 P := memLp_comp_T hs hf
  have haes : AEStronglyMeasurable (fun x => J s x * f (T s x)) P :=
    (measurable_J s).aestronglyMeasurable.mul hcomp.aestronglyMeasurable
  rw [memLp_iff]
  have hle : eLpNorm (fun x => J s x * f (T s x)) 2 P ≤ eLpNorm (f ∘ T s) 2 P := by
    apply eLpNorm_mono haes
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |J s x| * |f (T s x)| ≤ 1 * |f (T s x)| :=
        mul_le_mul_of_nonneg_right (abs_J_le_one hs x) (abs_nonneg _)
      _ = |f (T s x)| := one_mul _
  exact lt_of_le_of_lt hle hcomp

private lemma tendsto_eLpNorm_comp_T {s : ℝ} (hs : s = 1 ∨ s = -1)
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hf₀ : MemLp f₀ 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n (T s x) - f₀ (T s x)) 2 P) atTop (𝓝 0) := by
  have hc : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)).ne
  have hbound (n : ℕ) :
      eLpNorm (fun x => f n (T s x) - f₀ (T s x)) 2 P ≤
        (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (fun x => f n x - f₀ x) 2 P := by
    have h := eLpNorm_comp_T_le hs (f := fun x => f n x - f₀ x) ((hf n).sub hf₀)
    simpa only [Function.comp_def, Pi.sub_apply] using h
  have hconst : Tendsto (fun n => (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm (fun x => f n x - f₀ x) 2 P) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (a := (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal) hlim (Or.inr hc)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst
    (fun _ => zero_le) hbound

private lemma tendsto_eLpNorm_J_comp_T {s : ℝ} (hs : s = 1 ∨ s = -1)
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hf₀ : MemLp f₀ 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => J s x * (f n (T s x) - f₀ (T s x))) 2 P) atTop
      (𝓝 0) := by
  have hcomp := tendsto_eLpNorm_comp_T hs hf hf₀ hlim
  have hbound (n : ℕ) :
      eLpNorm (fun x => J s x * (f n (T s x) - f₀ (T s x))) 2 P ≤
        eLpNorm (fun x => f n (T s x) - f₀ (T s x)) 2 P := by
    have haes : AEStronglyMeasurable
        (fun x => J s x * (f n (T s x) - f₀ (T s x))) P := by
      have hdiff : AEStronglyMeasurable (fun x => f n (T s x) - f₀ (T s x)) P := by
        have hae' : AEStronglyMeasurable (f n - f₀) (P.map (T s)) :=
          ((hf n).sub hf₀).aestronglyMeasurable.mono_ac (map_T_absolutelyContinuous hs)
        have h0 := hae'.comp_measurable (measurable_T s)
        simpa only [Function.comp_def, Pi.sub_apply] using h0
      exact (measurable_J s).aestronglyMeasurable.mul hdiff
    apply eLpNorm_mono haes
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |J s x| * |f n (T s x) - f₀ (T s x)| ≤
          1 * |f n (T s x) - f₀ (T s x)| :=
        mul_le_mul_of_nonneg_right (abs_J_le_one hs x) (abs_nonneg _)
      _ = |f n (T s x) - f₀ (T s x)| := one_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
    (fun _ => zero_le) hbound

private lemma T_one_eq_self_of_pos {x : ℝ} (hx : 0 < x) : T 1 x = x := by
  simp [T, abs_of_pos hx]

private lemma J_one_eq_one_of_pos {x : ℝ} (hx : 0 < x) : J 1 x = 1 := by
  simp [J, Real.sign_of_pos hx]

private lemma T_neg_one_eq_self_of_neg {x : ℝ} (hx : x < 0) : T (-1) x = x := by
  simp [T, abs_of_neg hx]

private lemma J_neg_one_eq_one_of_neg {x : ℝ} (hx : x < 0) : J (-1) x = 1 := by
  simp [J, Real.sign_of_neg hx]

private lemma ae_eq_of_ae_eq_Ioi_Iio {f g : ℝ → ℝ}
    (hpos : f =ᵐ[P.restrict (Set.Ioi 0)] g)
    (hneg : f =ᵐ[P.restrict (Set.Iio 0)] g) : f =ᵐ[P] g := by
  have hpos' : ∀ᵐ x ∂P, x ∈ Set.Ioi 0 → f x = g x :=
    (ae_restrict_iff' measurableSet_Ioi).mp hpos
  have hneg' : ∀ᵐ x ∂P, x ∈ Set.Iio 0 → f x = g x :=
    (ae_restrict_iff' measurableSet_Iio).mp hneg
  filter_upwards [hpos', hneg', Measure.ae_ne P (0 : ℝ)] with x hpx hnx hx0
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact hnx hlt
  · exact hpx hgt

private lemma memLp_of_comp_T_halves {X : ℝ → ℝ}
    (h1 : MemLp (X ∘ T 1) 2 P) (h2 : MemLp (X ∘ T (-1)) 2 P) : MemLp X 2 P := by
  have h1r : MemLp (X ∘ T 1) 2 (P.restrict (Set.Ioi 0)) := h1.restrict _
  have h2r : MemLp (X ∘ T (-1)) 2 (P.restrict (Set.Iio 0)) := h2.restrict _
  have hpos : X =ᵐ[P.restrict (Set.Ioi 0)] X ∘ T 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [T_one_eq_self_of_pos hx]
  have hneg : X =ᵐ[P.restrict (Set.Iio 0)] X ∘ T (-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    simp [T_neg_one_eq_self_of_neg hx]
  have hXpos : MemLp X 2 (P.restrict (Set.Ioi 0)) := h1r.ae_eq hpos.symm
  have hXneg : MemLp X 2 (P.restrict (Set.Iio 0)) := h2r.ae_eq hneg.symm
  have hcomp : P.restrict (Set.Ioi 0)ᶜ = P.restrict (Set.Iio 0) := by
    have h := Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := P) (a := (0 : ℝ)))
    simpa [Set.compl_Ioi] using h.symm
  have hXneg' : MemLp X 2 (P.restrict (Set.Ioi 0)ᶜ) := by
    rwa [hcomp]
  have hp := MemLp.piecewise (s := Set.Ioi 0) measurableSet_Ioi.nullMeasurableSet hXpos hXneg'
  convert hp using 1
  funext x
  by_cases hx : x ∈ Set.Ioi 0 <;> simp [Set.piecewise, hx]

private lemma memLp_of_J_comp_T_halves {X : ℝ → ℝ}
    (h1 : MemLp (fun x => J 1 x * X (T 1 x)) 2 P)
    (h2 : MemLp (fun x => J (-1) x * X (T (-1) x)) 2 P) : MemLp X 2 P := by
  have h1r : MemLp (fun x => J 1 x * X (T 1 x)) 2 (P.restrict (Set.Ioi 0)) :=
    h1.restrict _
  have h2r : MemLp (fun x => J (-1) x * X (T (-1) x)) 2 (P.restrict (Set.Iio 0)) :=
    h2.restrict _
  have hpos : X =ᵐ[P.restrict (Set.Ioi 0)] fun x => J 1 x * X (T 1 x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [J_one_eq_one_of_pos hx, T_one_eq_self_of_pos hx, one_mul]
  have hneg : X =ᵐ[P.restrict (Set.Iio 0)] fun x => J (-1) x * X (T (-1) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    rw [J_neg_one_eq_one_of_neg hx, T_neg_one_eq_self_of_neg hx, one_mul]
  have hXpos : MemLp X 2 (P.restrict (Set.Ioi 0)) := h1r.ae_eq hpos.symm
  have hXneg : MemLp X 2 (P.restrict (Set.Iio 0)) := h2r.ae_eq hneg.symm
  have hcomp : P.restrict (Set.Ioi 0)ᶜ = P.restrict (Set.Iio 0) := by
    have h := Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := P) (a := (0 : ℝ)))
    simpa [Set.compl_Ioi] using h.symm
  have hXneg' : MemLp X 2 (P.restrict (Set.Ioi 0)ᶜ) := by
    rwa [hcomp]
  have hp := MemLp.piecewise (s := Set.Ioi 0) measurableSet_Ioi.nullMeasurableSet hXpos hXneg'
  convert hp using 1
  funext x
  by_cases hx : x ∈ Set.Ioi 0 <;> simp [Set.piecewise, hx]

private lemma abs_le_sqrt_sq_add {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    |x| ≤ Real.sqrt (x ^ 2 + c) := by
  have hsq : |x| ^ 2 ≤ x ^ 2 + c := by
    rw [sq_abs]
    linarith
  calc
    |x| = Real.sqrt (|x| ^ 2) := (Real.sqrt_sq (abs_nonneg x)).symm
    _ ≤ Real.sqrt (x ^ 2 + c) := Real.sqrt_le_sqrt hsq

private lemma tendsto_sqrt_sq_add_inv (x : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 |x|) := by
  have hc : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have harg : Tendsto (fun n : ℕ => x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2)) := by
    simpa using tendsto_const_nhds.add hc
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.sqrt (x ^ 2))) :=
    (Real.continuous_sqrt.tendsto (x ^ 2)).comp harg
  simpa [Real.sqrt_sq_eq_abs] using hsqrt

private lemma deriv_sqrt_sq_add {c : ℝ} (hc : 0 < c) (x : ℝ) :
    deriv (fun y : ℝ => Real.sqrt (y ^ 2 + c)) x = x / Real.sqrt (x ^ 2 + c) := by
  have hpos : x ^ 2 + c ≠ 0 := by positivity
  have hf : HasDerivAt (fun y : ℝ => y ^ 2 + c) (2 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    simpa using h1.add_const c
  have hsq := hf.sqrt hpos
  rw [hsq.deriv]
  have hsqrt_ne : Real.sqrt (x ^ 2 + c) ≠ 0 := by positivity
  field_simp

private lemma abs_deriv_sqrt_sq_add_le_one {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |deriv (fun y : ℝ => Real.sqrt (y ^ 2 + c)) x| ≤ 1 := by
  rw [deriv_sqrt_sq_add hc x]
  have hpos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_le_sqrt_sq_add (le_of_lt hc) x

private lemma tendsto_deriv_sqrt_sq_add_inv (x : ℝ) :
    Tendsto (fun n : ℕ => x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.sign x)) := by
  have hsqrt := tendsto_sqrt_sq_add_inv x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hdiv : Tendsto (fun n : ℕ => x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (x / |x|)) :=
      tendsto_const_nhds.div hsqrt (by simpa [abs_of_neg hx] using ne_of_lt hx)
    have hval : x / |x| = -1 := by
      rw [abs_of_neg hx, div_neg, div_self (ne_of_lt hx)]
    rw [hval] at hdiv
    rw [Real.sign_of_neg hx]
    exact hdiv
  · simp [Real.sign_zero]
  · have hdiv : Tendsto (fun n : ℕ => x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (x / |x|)) :=
      tendsto_const_nhds.div hsqrt (by simpa [abs_of_pos hx] using ne_of_gt hx)
    have hval : x / |x| = 1 := by
      rw [abs_of_pos hx, div_self (ne_of_gt hx)]
    rw [hval] at hdiv
    rw [Real.sign_of_pos hx]
    exact hdiv

private lemma abs_sqrt_sq_add_inv_sub_abs_le_one (n : ℕ) (x : ℝ) :
    abs (Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) - |x|) ≤ 1 := by
  have hcpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hcle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    norm_num
  have hge : |x| ≤ Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) :=
    abs_le_sqrt_sq_add (le_of_lt hcpos) x
  have hnonneg : 0 ≤ Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) - |x| := sub_nonneg.mpr hge
  rw [abs_of_nonneg hnonneg]
  have hup : Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) ≤ |x| + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_abs x, abs_nonneg x, hcle]
  linarith

private lemma abs_deriv_sub_sign_le_two (n : ℕ) (x : ℝ) :
    |x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) - Real.sign x| ≤ 2 := by
  have h1 : |x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))| ≤ 1 := by
    rw [← deriv_sqrt_sq_add (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) x]
    exact abs_deriv_sqrt_sq_add_le_one (by positivity) x
  have h2 : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  calc
    |x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) - Real.sign x|
        ≤ |x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))| + |Real.sign x| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma hasMalliavinDerivative_abs_sign
    (hζ : IsIsonormal (fun (h : ℝ) (x : ℝ) ↦ h * x) P)
    (hζm : ∀ h : ℝ, Measurable (fun x : ℝ ↦ h * x)) :
    HasMalliavinDerivative (fun (h : ℝ) (x : ℝ) ↦ h * x) P 2
      (fun x : ℝ => |x|) (fun x : ℝ => Real.sign x) := by
  let g : ℕ → ℝ → ℝ := fun n x => Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hζ1 : HasMalliavinDerivative (fun (h : ℝ) (x : ℝ) ↦ h * x) P 2
      (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top
      (isSmoothCylinderDerivative_coordinate (ζ := fun (h : ℝ) (x : ℝ) ↦ h * x) (1 : ℝ))
    simpa using h
  have hsm (n : ℕ) : HasMalliavinDerivative (fun (h : ℝ) (x : ℝ) ↦ h * x) P 2
      (g n) (fun x => deriv (g n) x) := by
    have hcont : ContDiff ℝ 1 (g n) := by
      apply ContDiff.sqrt
      · fun_prop
      · intro x
        positivity
    have hbound : ∃ C : ℝ, ∀ x, |deriv (g n) x| ≤ C := by
      refine ⟨1, fun x => ?_⟩
      exact abs_deriv_sqrt_sq_add_le_one (by positivity) x
    have h := ClosedChain.unary hζ hζm hp1 hp_top hcont hbound hζ1
    refine hasMalliavinDerivative_congr h ?_ ?_
    · filter_upwards with x
      rfl
    · filter_upwards with x
      rw [smul_eq_mul, mul_one]
  have hg_lim : Tendsto (fun n => eLpNorm (fun x => g n x - |x|) 2 P) atTop (𝓝 0) := by
    have hm : ∀ n, AEStronglyMeasurable (fun x => g n x - |x|) P := by
      intro n
      have hmeas_g : Measurable (g n) := by
        have hcont : ContDiff ℝ 1 (g n) := by
          apply ContDiff.sqrt
          · fun_prop
          · intro x
            positivity
        exact hcont.continuous.measurable
      exact (hmeas_g.sub continuous_abs.measurable).aestronglyMeasurable
    have hb : MemLp (fun _ : ℝ => (1 : ℝ)) 2 P := memLp_const 1
    have hle : ∀ n, ∀ᵐ x ∂P, ‖g n x - |x|‖ ≤ (fun _ : ℝ => (1 : ℝ)) x := by
      intro n
      filter_upwards with x
      simpa [g] using abs_sqrt_sq_add_inv_sub_abs_le_one n x
    have hl : ∀ᵐ x ∂P, Tendsto (fun n => g n x - |x|) atTop (𝓝 ((fun _ : ℝ => (0 : ℝ)) x)) :=
      Eventually.of_forall fun x => by
        have hlim := (tendsto_sqrt_sq_add_inv x).sub (tendsto_const_nhds (x := |x|))
        simpa [g] using hlim
    have h := GraphLimits.dominated (P := P) (p := 2) hp1 hp_top
      (X := fun n x => g n x - |x|) (x := fun _ => (0 : ℝ)) (B := fun _ => (1 : ℝ))
      hm hb hle hl
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae (Eventually.of_forall fun x => by simp)
  have hd_lim : Tendsto (fun n => eLpNorm (fun x => deriv (g n) x - Real.sign x) 2 P) atTop
      (𝓝 0) := by
    have hm : ∀ n, AEStronglyMeasurable (fun x => deriv (g n) x - Real.sign x) P := by
      intro n
      have hderiv_eq : deriv (g n) = fun x => x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) := by
        funext x
        exact deriv_sqrt_sq_add (by positivity) x
      rw [hderiv_eq]
      have hcont : Continuous (fun x : ℝ => x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) := by
        apply Continuous.div continuous_id
        · exact Real.continuous_sqrt.comp (by fun_prop)
        · intro x
          positivity
      exact (hcont.measurable.sub measurable_sign).aestronglyMeasurable
    have hb : MemLp (fun _ : ℝ => (2 : ℝ)) 2 P := memLp_const 2
    have hle : ∀ n, ∀ᵐ x ∂P, ‖deriv (g n) x - Real.sign x‖ ≤ (fun _ : ℝ => (2 : ℝ)) x := by
      intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have hderiv_eq : deriv (g n) x = x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) :=
        deriv_sqrt_sq_add (by positivity) x
      rw [hderiv_eq]
      exact abs_deriv_sub_sign_le_two n x
    have hl : ∀ᵐ x ∂P, Tendsto (fun n => deriv (g n) x - Real.sign x) atTop
        (𝓝 ((fun _ : ℝ => (0 : ℝ)) x)) :=
      Eventually.of_forall fun x => by
        have hderiv_eq (n : ℕ) : deriv (g n) x = x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) :=
          deriv_sqrt_sq_add (by positivity) x
        simp_rw [hderiv_eq]
        have hlim := (tendsto_deriv_sqrt_sq_add_inv x).sub
          (tendsto_const_nhds (x := Real.sign x))
        simpa using hlim
    have h := GraphLimits.dominated (P := P) (p := 2) hp1 hp_top
      (X := fun n x => deriv (g n) x - Real.sign x) (x := fun _ => (0 : ℝ))
      (B := fun _ => (2 : ℝ)) hm hb hle hl
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae (Eventually.of_forall fun x => by simp)
  exact SmoothCore.closed hζm hp1 hp_top
    (fun n => g n) (fun n x => deriv (g n) x)
    (fun x => |x|) (fun x => Real.sign x)
    (fun n => hsm n) hg_lim hd_lim

private lemma not_D_indicator_zero
    (hζ : IsIsonormal ζ P) :
    ¬ D ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) (0 : ℝ → ℝ) := by
  intro hD
  obtain ⟨-, -, ξs, Us, hsmooth, hξlim, hUlim⟩ := hD
  have hξ_mem : MemLp ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hx_mem : MemLp (fun x : ℝ => x) 2 P := by
    have h := (hζ.isGaussianProcess.hasGaussianLaw_eval (1 : ℝ)).memLp
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hfun : ζ (1 : ℝ) = fun x : ℝ => x := by
      funext x
      simp [ζ]
    rw [hfun] at h
    exact h
  have hUs_mem (n : ℕ) : MemLp (Us n) 2 P := by
    have h := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hsmooth n)
    exact memGaussianLp_iff_memLp.mp h.2.1
  have hξs_mem (n : ℕ) : MemLp (ξs n) 2 P := by
    have h := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hsmooth n)
    exact memGaussianLp_iff_memLp.mp h.1
  have hprod_int : Integrable (fun x : ℝ => ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x) P :=
    hξ_mem.integrable_mul hx_mem
  have hprod_nonneg : 0 ≤ fun x : ℝ => ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x := by
    intro x
    change (0 : ℝ) ≤ ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x
    by_cases hx : x ∈ Set.Ioi 0
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      exact le_of_lt hx
    · rw [Set.indicator_of_notMem hx, zero_mul]
  have hIoi_pos : 0 < P (Set.Ioi 0) := by
    have hac : volume ≪ P :=
      gaussianReal_absolutelyContinuous' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (by norm_num)
    by_contra hle
    have h0 : P (Set.Ioi 0) = 0 := le_antisymm (le_of_not_gt hle) zero_le
    have hv : volume (Set.Ioi (0 : ℝ)) = 0 := hac h0
    rw [Real.volume_Ioi] at hv
    simp at hv
  have hsupp : Set.Ioi (0 : ℝ) ⊆ Function.support
      (fun x : ℝ => ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x) := by
    intro x hx
    simp only [Function.mem_support, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    exact ne_of_gt hx
  have hpos : 0 < ∫ x : ℝ, ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x ∂P := by
    rw [integral_pos_iff_support_of_nonneg hprod_nonneg hprod_int]
    exact lt_of_lt_of_le hIoi_pos (measure_mono hsupp)
  have hLHS : Tendsto (fun n : ℕ => ∫ x : ℝ, Us n x ∂P) atTop (𝓝 0) := by
    have h := RankExtension.integral_mul_tendsto (P := P) (X := Us) (Y := fun _ : ℕ => fun _ : ℝ => (1 : ℝ))
      (x := 0) (y := fun _ : ℝ => (1 : ℝ))
      hUs_mem MemLp.zero (fun _ ↦ memLp_const (1 : ℝ)) (memLp_const (1 : ℝ)) hUlim (by
        have h0 : (fun _ : ℕ => eLpNorm ((fun _ : ℝ => (1 : ℝ)) - fun _ : ℝ => (1 : ℝ)) 2 P) =
            fun _ => 0 := by
          funext n; simp
        rw [h0]; exact tendsto_const_nhds)
    simpa using h
  have hRHS : Tendsto (fun n : ℕ => ∫ x : ℝ, ξs n x * x ∂P) atTop
      (𝓝 (∫ x : ℝ, ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x ∂P)) :=
    RankExtension.integral_mul_tendsto (P := P) (X := ξs) (Y := fun _ : ℕ => fun x : ℝ => x)
      (x := (Set.Ioi 0).indicator (1 : ℝ → ℝ)) (y := fun x : ℝ => x)
      hξs_mem hξ_mem (fun _ ↦ hx_mem) hx_mem hξlim (by
        have h0 : (fun _ : ℕ => eLpNorm ((fun x : ℝ => x) - fun x : ℝ => x) 2 P) = fun _ => 0 := by
          funext n; simp
        rw [h0]; exact tendsto_const_nhds)
  have hstein (n : ℕ) :
      ∫ x : ℝ, Us n x ∂P = ∫ x : ℝ, ξs n x * x ∂P := by
    have h := integral_inner_smoothCylinderDerivative hζ (hsmooth n) (1 : ℝ)
    simpa [ζ, Real.inner_apply] using h
  have hlim_eq : Tendsto (fun n : ℕ => ∫ x : ℝ, ξs n x * x ∂P) atTop (𝓝 0) :=
    hLHS.congr' (Eventually.of_forall fun n => hstein n)
  have hzero : ∫ x : ℝ, ((Set.Ioi 0).indicator (1 : ℝ → ℝ)) x * x ∂P = 0 :=
    tendsto_nhds_unique hRHS hlim_eq
  linarith [hpos, hzero]

private def splitR : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
  fun X U =>
    MemGaussianLp ζ X 2 P ∧ MemGaussianLp ζ U 2 P ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) → D (X ∘ T s) (fun x => J s x * U (T s x))

private lemma splitR_isClosedLinear
    (hζm : ∀ h : ℝ, Measurable (ζ h))
    (hDax : SatisfiesMalliavinAxioms ζ P 2 D) :
    IsClosedLinearMalliavinRelation ζ P 2 splitR := by
  have hDclosed := hDax.1
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U hXU
    exact ⟨hXU.1, hXU.2.1⟩
  · refine ⟨memGaussianLp_zero ζ 2 P, memGaussianLp_zero ζ 2 P, ?_⟩
    intro s hs
    refine hasMalliavinDerivative_congr hDclosed.2.1 ?_ ?_
    · filter_upwards with x
      rfl
    · filter_upwards with x
      simp
  · intro a b X Y U V hXU hYV
    have hX_mem : MemLp X 2 P := memGaussianLp_iff_memLp.mp hXU.1
    have hU_mem : MemLp U 2 P := memGaussianLp_iff_memLp.mp hXU.2.1
    have hY_mem : MemLp Y 2 P := memGaussianLp_iff_memLp.mp hYV.1
    have hV_mem : MemLp V 2 P := memGaussianLp_iff_memLp.mp hYV.2.1
    have hXsmul : MemLp (fun x => a * X x + b * Y x) 2 P :=
      (hX_mem.const_mul a).add (hY_mem.const_mul b)
    have hUsmul : MemLp (fun x => a • U x + b • V x) 2 P := by
      have h := (hU_mem.const_smul a).add (hV_mem.const_smul b)
      have hfun : (a • U + b • V : ℝ → ℝ) = fun x => a • U x + b • V x := by
        funext x
        simp [Pi.add_apply, Pi.smul_apply]
      rw [hfun] at h
      exact h
    refine ⟨memGaussianLp_iff_memLp.mpr hXsmul, memGaussianLp_iff_memLp.mpr hUsmul, ?_⟩
    intro s hs
    have hDlin := hDclosed.2.2.1 a b (X ∘ T s) (Y ∘ T s)
      (fun x => J s x * U (T s x)) (fun x => J s x * V (T s x))
      (hXU.2.2 s hs) (hYV.2.2 s hs)
    refine hasMalliavinDerivative_congr hDlin ?_ ?_
    · filter_upwards with x
      rfl
    · filter_upwards with x
      simp only [smul_eq_mul]
      ring
  · intro ξs Us ξ U hR hξlim hUlim
    have hξ_memG : MemGaussianLp ζ ξ 2 P :=
      SmoothCore.memLimit hζm hp1 hp_top (fun n => (hR n).1) hξlim
    have hU_memG : MemGaussianLp ζ U 2 P :=
      SmoothCore.memLimit hζm hp1 hp_top (fun n => (hR n).2.1) hUlim
    refine ⟨hξ_memG, hU_memG, ?_⟩
    intro s hs
    have hξlim_s :
        Tendsto (fun n => eLpNorm (fun x => (ξs n ∘ T s) x - (ξ ∘ T s) x) 2 P)
          atTop (𝓝 0) := by
      have hf : ∀ n, MemLp (ξs n) 2 P := fun n => memGaussianLp_iff_memLp.mp (hR n).1
      have hf0 : MemLp ξ 2 P := memGaussianLp_iff_memLp.mp hξ_memG
      have h := tendsto_eLpNorm_comp_T hs hf hf0 hξlim
      simpa only [Function.comp_def] using h
    have hUlim_s : Tendsto
        (fun n => eLpNorm (fun x => J s x * Us n (T s x) - J s x * U (T s x)) 2 P)
        atTop (𝓝 0) := by
      have hf : ∀ n, MemLp (Us n) 2 P := fun n => memGaussianLp_iff_memLp.mp (hR n).2.1
      have hf0 : MemLp U 2 P := memGaussianLp_iff_memLp.mp hU_memG
      have h := tendsto_eLpNorm_J_comp_T hs hf hf0 hUlim
      refine h.congr' (Eventually.of_forall fun n => ?_)
      exact eLpNorm_congr_ae (Eventually.of_forall fun x => by ring)
    exact SmoothCore.closed hζm hp1 hp_top
      (fun n => ξs n ∘ T s) (fun n x => J s x * Us n (T s x))
      (ξ ∘ T s) (fun x => J s x * U (T s x))
      (fun n => (hR n).2.2 s hs) hξlim_s hUlim_s

private lemma splitR_functional (hDax : SatisfiesMalliavinAxioms ζ P 2 D) :
    ∀ (ξ η : ℝ → ℝ) (U V : ℝ → ℝ), splitR ξ U → splitR η V → ξ =ᵐ[P] η → U =ᵐ[P] V := by
  intro ξ η U V hξU hηV hξη
  have hDfunc := hDax.2.1
  have hU1 : (fun x => J 1 x * U (T 1 x)) =ᵐ[P] (fun x => J 1 x * V (T 1 x)) :=
    hDfunc (ξ ∘ T 1) (η ∘ T 1)
      (fun x => J 1 x * U (T 1 x)) (fun x => J 1 x * V (T 1 x))
      (hξU.2.2 1 (Or.inl rfl)) (hηV.2.2 1 (Or.inl rfl))
      (ae_eq_comp_T (s := 1) (Or.inl rfl) hξη)
  have hpos : U =ᵐ[P.restrict (Set.Ioi 0)] V := by
    filter_upwards [hU1.restrict (s := Set.Ioi 0), ae_restrict_mem measurableSet_Ioi] with x hx hx0
    rw [J_one_eq_one_of_pos hx0, T_one_eq_self_of_pos hx0, one_mul, one_mul] at hx
    exact hx
  have hUneg : (fun x => J (-1) x * U (T (-1) x)) =ᵐ[P]
      (fun x => J (-1) x * V (T (-1) x)) :=
    hDfunc (ξ ∘ T (-1)) (η ∘ T (-1))
      (fun x => J (-1) x * U (T (-1) x)) (fun x => J (-1) x * V (T (-1) x))
      (hξU.2.2 (-1) (Or.inr rfl)) (hηV.2.2 (-1) (Or.inr rfl))
      (ae_eq_comp_T (s := -1) (Or.inr rfl) hξη)
  have hneg : U =ᵐ[P.restrict (Set.Iio 0)] V := by
    filter_upwards [hUneg.restrict (s := Set.Iio 0), ae_restrict_mem measurableSet_Iio] with x hx hx0
    rw [J_neg_one_eq_one_of_neg hx0, T_neg_one_eq_self_of_neg hx0, one_mul, one_mul] at hx
    exact hx
  exact ae_eq_of_ae_eq_Ioi_Iio hpos hneg

private lemma splitR_coordinates
    (hζ : IsIsonormal ζ P)
    (hζm : ∀ h : ℝ, Measurable (ζ h))
    (hAbs : D (fun x : ℝ => |x|) (fun x : ℝ => Real.sign x)) :
    ∀ h : ℝ, splitR (ζ h) (fun _ => h) := by
  intro h
  have hcoord : D (ζ h) (fun _ : ℝ => h) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (isSmoothCylinderDerivative_coordinate ζ h)
  refine ⟨hcoord.1, hcoord.2.1, ?_⟩
  intro s hs
  let g : ℝ → ℝ := fun y => (s * h) * y
  have hg : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun _ : ℝ => s * h) := contDiff_const
    have h2 : ContDiff ℝ 1 (fun y : ℝ => y) := contDiff_id
    simpa [g] using h1.mul h2
  have hgb : ∃ C : ℝ, ∀ y, |deriv g y| ≤ C := by
    refine ⟨|s * h|, fun y => ?_⟩
    have hd : deriv g y = s * h := by
      simp [g]
    rw [hd]
  have hunary := ClosedChain.unary hζ hζm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hg hgb hAbs
  refine hasMalliavinDerivative_congr hunary ?_ ?_
  · filter_upwards with x
    simp only [Function.comp_apply, ζ, T, g]
    ring
  · filter_upwards with x
    have hd : deriv g (|x|) = s * h := by
      simp [g]
    rw [hd, smul_eq_mul, J]
    ring

private lemma splitR_chainRule (hDax : SatisfiesMalliavinAxioms ζ P 2 D) :
    SatisfiesMalliavinChainRule splitR := by
  intro n ξ U f hf hfb hR
  have hDchain : SatisfiesMalliavinChainRule D := (hDax.2.2).2
  have hfold (s : ℝ) (hs : s = 1 ∨ s = -1) :
      D ((fun ω => f (fun i => ξ i ω)) ∘ T s)
        (fun x => J s x *
          (fun ω => ∑ i, partialDeriv i f (fun j => ξ j ω) • U i ω) (T s x)) := by
    let Fx : Fin n → ℝ → ℝ := fun i => ξ i ∘ T s
    let FU : Fin n → ℝ → ℝ := fun i => fun x => J s x * U i (T s x)
    have hF : ∀ i, D (Fx i) (FU i) := fun i => (hR i).2.2 s hs
    have h := hDchain Fx FU f hf hfb hF
    refine hasMalliavinDerivative_congr h ?_ ?_
    · filter_upwards with x
      rfl
    · filter_upwards with x
      simp only [Finset.mul_sum, Fx, FU, Function.comp_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hfcomp_mem (s : ℝ) (hs : s = 1 ∨ s = -1) :
      MemLp ((fun ω => f (fun i => ξ i ω)) ∘ T s) 2 P :=
    memGaussianLp_iff_memLp.mp (hfold s hs).1
  have hfcomp_deriv_mem (s : ℝ) (hs : s = 1 ∨ s = -1) :
      MemLp (fun x => J s x *
        (fun ω => ∑ i, partialDeriv i f (fun j => ξ j ω) • U i ω) (T s x)) 2 P :=
    memGaussianLp_iff_memLp.mp (hfold s hs).2.1
  have hout_mem : MemLp (fun ω => f (fun i => ξ i ω)) 2 P :=
    memLp_of_comp_T_halves (hfcomp_mem 1 (Or.inl rfl)) (hfcomp_mem (-1) (Or.inr rfl))
  have hderiv_mem : MemLp (fun ω => ∑ i, partialDeriv i f (fun j => ξ j ω) • U i ω) 2 P :=
    memLp_of_J_comp_T_halves
      (hfcomp_deriv_mem 1 (Or.inl rfl)) (hfcomp_deriv_mem (-1) (Or.inr rfl))
  exact ⟨memGaussianLp_iff_memLp.mpr hout_mem, memGaussianLp_iff_memLp.mpr hderiv_mem, hfold⟩

private lemma D_const (hDax : SatisfiesMalliavinAxioms ζ P 2 D) (c : ℝ) :
    D (fun _ : ℝ => c) (0 : ℝ → ℝ) := by
  have hchain : SatisfiesMalliavinChainRule D := (hDax.2.2).2
  have h := hchain (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun _ : Fin 0 → ℝ => c) (differentiable_const c) ⟨0, fun i => Fin.elim0 i⟩
    (fun i => Fin.elim0 i)
  refine hasMalliavinDerivative_congr h ?_ ?_
  · filter_upwards with x
    rfl
  · filter_upwards with x
    simp

private abbrev ξ₀ : ℝ → ℝ := (Set.Ioi 0).indicator (1 : ℝ → ℝ)

private lemma splitR_indicator_zero (hDax : SatisfiesMalliavinAxioms ζ P 2 D) :
    splitR ξ₀ (0 : ℝ → ℝ) := by
  have hξ_mem : MemGaussianLp ζ ξ₀ 2 P := by
    apply memGaussianLp_iff_memLp.mpr
    exact (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  refine ⟨hξ_mem, memGaussianLp_zero ζ 2 P, ?_⟩
  intro s hs
  rcases hs with rfl | rfl
  · -- s = 1
    have hξ1 : ξ₀ ∘ T 1 =ᵐ[P] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [Measure.ae_ne P (0 : ℝ)] with x hx
      have hpos : T 1 x ∈ Set.Ioi 0 := by
        simp [T, abs_pos.mpr hx]
      simp [ξ₀, Set.indicator_of_mem hpos]
    refine hasMalliavinDerivative_congr (D_const hDax 1) hξ1.symm ?_
    filter_upwards with x
    simp
  · -- s = -1
    have hξneg : ξ₀ ∘ T (-1) = fun _ : ℝ => (0 : ℝ) := by
      funext x
      have hnot : T (-1) x ∉ Set.Ioi 0 := by
        simp [T, abs_nonneg]
      simp [ξ₀, Set.indicator_of_notMem hnot]
    refine hasMalliavinDerivative_congr (D_const hDax 0) ?_ ?_
    · rw [hξneg]
    · filter_upwards with x
      simp

end SplitLine

/-- A counterexample to uniqueness in [kallenberg2021], Theorem 21.1, without the condition that the
smooth cylinders are dense for the graph norm: on the standard normal isonormal process on `ℝ`, a
second relation satisfies the same four requirements as the closure of the smooth graph. It is
differentiation on each of the two open half-lines, and it gives the indicator of the positive
half-line the derivative zero, which the closure of the smooth graph does not. -/
theorem exists_satisfiesMalliavinAxioms_not_le_hasMalliavinDerivative :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := (Set.Ioi 0).indicator 1
    IsIsonormal ζ (gaussianReal 0 1) ∧ (∀ h, Measurable (ζ h)) ∧
      ¬ HasMalliavinDerivative ζ (gaussianReal 0 1) 2 ξ (0 : ℝ → ℝ) ∧
      ∃ R : (ℝ → ℝ) → (ℝ → ℝ) → Prop,
        SatisfiesMalliavinAxioms ζ (gaussianReal 0 1) 2 R ∧ R ξ (0 : ℝ → ℝ) := by
  dsimp only
  have hstd : IsIsonormal (fun (h : ℝ) (x : ℝ) => h * x) (gaussianReal 0 1) ∧
      ∀ h : ℝ, Measurable (fun x : ℝ => h * x) := GaussianModels.standard
  rcases hstd with ⟨hζ, hζm⟩
  have hDax : SatisfiesMalliavinAxioms (fun (h : ℝ) (x : ℝ) => h * x) (gaussianReal 0 1) 2
      (fun X U => HasMalliavinDerivative (fun (h : ℝ) (x : ℝ) => h * x) (gaussianReal 0 1) 2 X U) :=
    (hasMalliavinDerivative_satisfiesMalliavinAxioms_and_least hζ hζm
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).1
  have hAbs : HasMalliavinDerivative (fun (h : ℝ) (x : ℝ) => h * x) (gaussianReal 0 1) 2
      (fun x : ℝ => |x|) (fun x : ℝ => Real.sign x) :=
    SplitLine.hasMalliavinDerivative_abs_sign hζ hζm
  refine ⟨hζ, hζm, ?_, ?_⟩
  · exact SplitLine.not_D_indicator_zero hζ
  · refine ⟨SplitLine.splitR, ?_, ?_⟩
    · refine ⟨SplitLine.splitR_isClosedLinear hζm hDax, ?_, ?_, ?_⟩
      · exact SplitLine.splitR_functional hDax
      · exact SplitLine.splitR_coordinates hζ hζm hAbs
      · exact SplitLine.splitR_chainRule hDax
    · exact SplitLine.splitR_indicator_zero hDax

end

end Kallenberg.Internal.MalliavinCalculus
