/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.StochasticCalculus.TimeChangeErrors
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Auxiliary results: Bounded densities for a common continuous clock

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InducedConnections`:
finitely many continuous adapted processes of locally finite variation have progressive densities,
bounded by `1`, with respect to one continuous nondecreasing adapted process, the clock. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Kallenberg.Internal.StochasticCalculus

/-! ### The density of a path with respect to a clock -/

section Paths

/-- The density of the path `a` with respect to the clock `c`: the limit of the backward slopes,
clipped to `[-1, 1]`. -/
private noncomputable def slopeDensity (a c : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  max (-1) (min 1 (limUnder atTop fun n ↦ PrimitiveTests.back a s n / PrimitiveTests.back c s n))

private lemma abs_slopeDensity_le (a c : ℝ≥0 → ℝ) (s : ℝ≥0) : |slopeDensity a c s| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

variable {a c : ℝ≥0 → ℝ}

/-- A strictly increasing continuous clock with `t ≤ c t` and `c 0 = 0`, read in `ℝ≥0`, is an order
isomorphism. -/
private lemma exists_orderIso_clock (hc : Continuous c) (hm : StrictMono c) (h0 : c 0 = 0) (hle : ∀ t : ℝ≥0, (t : ℝ) ≤ c t) :
    ∃ e : ℝ≥0 ≃o ℝ≥0, ∀ t, (e t : ℝ) = c t := by
  have hcoe (t : ℝ≥0) : ((c t).toNNReal : ℝ) = c t := Real.coe_toNNReal _ (t.coe_nonneg.trans (hle t))
  have hmono : StrictMono fun t ↦ (c t).toNNReal := fun s t hst ↦ by
    rw [← NNReal.coe_lt_coe, hcoe, hcoe]
    exact hm hst
  have hsurj : Function.Surjective fun t ↦ (c t).toNNReal := fun y ↦ by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le (a := y)) hc.continuousOn (show (y : ℝ) ∈ Set.Icc (c 0) (c y) from ⟨h0 ▸ y.coe_nonneg, hle y⟩)
    exact ⟨x, by simp [hx]⟩
  exact ⟨hmono.orderIsoOfSurjective _ hsurj, hcoe⟩

/-- A clock transports its own measure to Lebesgue measure. -/
private lemma map_pathMeasure_clock (hc : Continuous c) {e : ℝ≥0 ≃o ℝ≥0} (he : ∀ t, (e t : ℝ) = c t) :
    (pathMeasure c).map e = lebesgueNNReal := by
  have hm : Monotone c := fun s t hst ↦ by
    rw [← he, ← he]
    exact_mod_cast e.monotone hst
  have heI (t : ℝ≥0) : e ⁻¹' Set.Ioc 0 t = Set.Ioc 0 (e.symm t) := by
    rw [e.preimage_Ioc]
    congr 1
    exact e.symm.map_bot
  have hem : Measurable e := e.monotone.measurable
  have hval (t : ℝ≥0) : (pathMeasure c).map e (Set.Ioc 0 t) = t := by
    have h0 : (e 0 : ℝ) = 0 := by
      rw [NNReal.coe_eq_zero]
      exact e.map_bot
    rw [Measure.map_apply hem measurableSet_Ioc, heI, (Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1, ← he, ← he,
      e.apply_symm_apply, h0, sub_zero, ENNReal.ofReal_coe_nnreal]
  refine Internal.BrownianCalculus.measure_eq_of_Ioc_zero ?_ (Internal.JumpProcess.lebesgueNNReal_singleton 0) (fun t ↦ ?_) fun t ↦ ?_
  · rw [Measure.map_apply hem (measurableSet_singleton 0)]
    have h : e ⁻¹' {0} = {e.symm 0} := by
      ext x
      exact e.toEquiv.eq_symm_apply.symm
    rw [h]
    exact pathMeasure_singleton_zero_of_continuous hc _
  · rw [hval]
    exact ENNReal.coe_ne_top
  · rw [hval, Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp

/-- A path whose increments are bounded by those of the clock is the integral of its slope density
with respect to the clock. -/
private lemma eq_pathIntegral_slopeDensity (hc : Continuous c) (hm : StrictMono c) (h0 : c 0 = 0) (hle : ∀ t : ℝ≥0, (t : ℝ) ≤ c t)
    (ha0 : a 0 = 0) (hac : ∀ s t, s ≤ t → |a t - a s| ≤ c t - c s) (t : ℝ≥0) :
    a t = pathIntegral (slopeDensity a c) c t := by
  obtain ⟨e, he⟩ := exists_orderIso_clock hc hm h0 hle
  have hmap := map_pathMeasure_clock hc he
  have hem : Measurable e := e.monotone.measurable
  have he0 : e 0 = 0 := e.map_bot
  -- the path read in the time of the clock
  let b : ℝ → ℝ := fun x ↦ a (e.symm x.toNNReal)
  have hbc (s : ℝ≥0) : b (c s) = a s := by simp [b, ← he]
  have hb1 (x y : ℝ) (hxy : x ≤ y) : |b y - b x| ≤ |y - x| := by
    refine (hac _ _ (e.symm.monotone (Real.toNNReal_le_toNNReal hxy))).trans ?_
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply, Real.coe_toNNReal', Real.coe_toNNReal']
    exact (le_abs_self _).trans (abs_max_sub_max_le_abs _ _ _)
  have hb : LipschitzWith 1 b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hb1 x y h
    · exact hb1 y x h
  -- the slope density is the derivative of `b` at the clock
  have hdiff : ∀ᵐ s ∂pathMeasure c, DifferentiableAt ℝ b (c s) := by
    have h1 := ae_restrict_of_ae (s := Set.Ici (0 : ℝ)) hb.ae_differentiableAt_real
    rw [← Internal.BrownianCalculus.lebesgueNNReal_map_coe, ← hmap] at h1
    have h2 := ae_of_ae_map hem.aemeasurable (ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1)
    simpa only [he] using h2
  have hne : ∀ᵐ s ∂pathMeasure c, s ≠ 0 := by
    rw [ae_iff]
    simpa using pathMeasure_singleton_zero_of_continuous hc 0
  have hdens : ∀ᵐ s ∂pathMeasure c, slopeDensity a c s = deriv b (c s) := by
    filter_upwards [hdiff, hne] with s hs hs0
    have hlt (n : ℕ) : s - ((n : ℝ≥0) + 1)⁻¹ < s := tsub_lt_self (pos_iff_ne_zero.2 hs0) (by positivity)
    have ht : Tendsto (fun n : ℕ ↦ s - ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 s) := by
      have h := (tendsto_const_nhds (x := s)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      simpa only [one_div, tsub_zero] using h
    have hct : Tendsto (fun n : ℕ ↦ c (s - ((n : ℝ≥0) + 1)⁻¹)) atTop (𝓝[≠] (c s)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto s).comp ht, .of_forall fun n ↦ (hm (hlt n)).ne⟩
    have hlim : Tendsto (fun n ↦ PrimitiveTests.back a s n / PrimitiveTests.back c s n) atTop (𝓝 (deriv b (c s))) := by
      refine (hs.hasDerivAt.tendsto_slope.comp hct).congr fun n ↦ ?_
      have hd : (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 (hlt n))).ne'
      rw [Function.comp_apply, slope_comm, slope_def_field, hbc, hbc]
      exact (div_div_div_cancel_right₀ hd _ _).symm
    have hbd := abs_le.1 (show |deriv b (c s)| ≤ 1 by simpa using norm_deriv_le_of_lipschitz (x₀ := c s) hb)
    rw [slopeDensity, hlim.limUnder_eq, min_eq_right hbd.2, max_eq_right hbd.1]
  -- change of variables and fundamental theorem of calculus
  have hpre : e ⁻¹' Set.Ioc 0 (e t) = Set.Ioc 0 t := by
    rw [e.preimage_Ioc, e.symm_apply_apply, e.symm_apply_eq.2 he0.symm]
  have hft := (hb.lipschitzOnWith (s := Set.uIcc 0 (c t))).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hb0 : b 0 = 0 := by simpa only [h0, ha0] using hbc 0
  rw [((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hm.monotone) hc.isRightContinuous).2.2.2 hm.monotone).2,
    setIntegral_congr_ae (g := fun s ↦ deriv b (c s)) measurableSet_Ioc (hdens.mono fun _ h _ ↦ h)]
  calc a t = ∫ x in (0 : ℝ)..c t, deriv b x := by rw [hft, hbc, hb0, sub_zero]
    _ = ∫ s in Set.Ioc 0 (e t), deriv b (s : ℝ) ∂lebesgueNNReal := by
      rw [Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq zero_le, he, NNReal.coe_zero]
    _ = ∫ s in Set.Ioc 0 t, deriv b (c s) ∂pathMeasure c := by
      rw [← hmap, setIntegral_map (f := fun s : ℝ≥0 ↦ deriv b (s : ℝ)) measurableSet_Ioc
        ((measurable_deriv b).comp NNReal.continuous_coe.measurable).aestronglyMeasurable hem.aemeasurable, hpre]
      simp only [he]

end Paths

/-! ### Progressive measurability -/

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The backward difference quotients of a continuous adapted process are progressive. -/
private lemma isStronglyProgressive_back {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous fun t ↦ X t ω) (n : ℕ) :
    IsStronglyProgressive 𝓕 fun s ω ↦ PrimitiveTests.back (fun t ↦ X t ω) s n := by
  have h1 : IsStronglyProgressive 𝓕 fun s ω ↦ X s ω - X (s - ((n : ℝ≥0) + 1)⁻¹) ω :=
    isStronglyProgressive_of_isRightContinuous
      (fun s ↦ ((hX s).sub ((hX _).mono (𝓕.mono tsub_le_self) le_rfl)).stronglyMeasurable)
      fun ω ↦ ((hc ω).sub ((hc ω).comp (continuous_id.sub continuous_const))).isRightContinuous
  have h2 : Measurable fun s : ℝ≥0 ↦ (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) := by fun_prop
  intro t
  exact ((h1 t).measurable.div (h2.comp (measurable_subtype_coe.comp measurable_fst))).stronglyMeasurable

/-- The slope density of a continuous adapted process with respect to a continuous adapted clock is
progressive. -/
private lemma isStronglyProgressive_slopeDensity {X C : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hC : Adapted 𝓕 C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) :
    IsStronglyProgressive 𝓕 fun s ω ↦ slopeDensity (fun t ↦ X t ω) (fun t ↦ C t ω) s := by
  have h := isStronglyProgressive_limUnder (𝓖 := 𝓕)
    (F := fun n s ω ↦ PrimitiveTests.back (fun t ↦ X t ω) s n / PrimitiveTests.back (fun t ↦ C t ω) s n) fun n t ↦
      ((isStronglyProgressive_back hX hXc n t).measurable.div (isStronglyProgressive_back hC hCc n t).measurable).stronglyMeasurable
  intro t
  exact (measurable_const.max (measurable_const.min (h t).measurable)).stronglyMeasurable

variable {P : Measure Ω}

/-- Finitely many continuous adapted processes of locally finite variation, with value `0` at time
`0`, are the integrals of progressive processes bounded by `1` with respect to one continuous
nondecreasing adapted process `C`, a common clock. -/
theorem ClockDensity.clock (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (A : Fin n → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, Adapted 𝓕 (A i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ A i t ω)
    (hv : ∀ i, HasLocallyFiniteVariation P (A i)) (hz : ∀ i, ∀ᵐ ω ∂P, A i 0 ω = 0) :
    ∃ (C : ℝ≥0 → Ω → ℝ) (H : Fin n → ℝ≥0 → Ω → ℝ), Adapted 𝓕 C ∧
      (∀ ω, Continuous fun t ↦ C t ω) ∧ (∀ ω, Monotone fun t ↦ C t ω) ∧
      (∀ ω, C 0 ω = 0) ∧ (∀ i, IsStronglyProgressive 𝓕 (H i)) ∧
      (∀ i t ω, |H i t ω| ≤ 1) ∧ ∀ i, Indistinguishable P (A i) (finiteVariationIntegral (H i) C) := by
  have hzero : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ :=
    locallyBoundedVariationOn_of_monotone monotone_const
  choose Y hY hYp hAY using fun i ↦ exists_continuous_indistinguishable_of_ae h𝓕 (fun t ↦ (ha i t).stronglyMeasurable) (hc i)
    (p := fun x ↦ LocallyBoundedVariationOn x Set.univ ∧ x 0 = 0) ⟨hzero, rfl⟩ ((hv i).and (hz i))
  have hYa (i : Fin n) : Adapted 𝓕 (Y i) := fun t ↦ (hY i t).measurable
  let C : ℝ≥0 → Ω → ℝ := fun t ω ↦ (t : ℝ) + ∑ i, pathVariation (fun s ↦ Y i s ω) t
  have hCa : Adapted 𝓕 C := fun t ↦ measurable_const.add
    (Finset.measurable_sum _ fun i _ ↦ adapted_pathVariation (hYa i) (fun ω ↦ (hYp i ω).1.isRightContinuous) t)
  have hCc (ω : Ω) : Continuous fun t ↦ C t ω :=
    NNReal.continuous_coe.add (continuous_finsetSum _ fun i _ ↦ continuous_pathVariation (hYp i ω).2.1 (hYp i ω).1)
  have hCm (ω : Ω) : StrictMono fun t ↦ C t ω := fun s t hst ↦
    add_lt_add_of_lt_of_le (NNReal.coe_lt_coe.2 hst) (Finset.sum_le_sum fun i _ ↦ monotone_pathVariation (hYp i ω).2.1 hst.le)
  have hC0 (ω : Ω) : C 0 ω = 0 := by simp [C, pathVariation_zero]
  have hCle (ω : Ω) (t : ℝ≥0) : (t : ℝ) ≤ C t ω :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ pathVariation_nonneg _ _)
  have hinc (i : Fin n) (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t) : |Y i t ω - Y i s ω| ≤ C t ω - C s ω := by
    refine (abs_sub_le_pathVariation_sub (hYp i ω).2.1 hst).trans ?_
    have h1 := Finset.single_le_sum
      (f := fun j ↦ pathVariation (fun r ↦ Y j r ω) t - pathVariation (fun r ↦ Y j r ω) s)
      (fun j _ ↦ sub_nonneg.2 (monotone_pathVariation (hYp j ω).2.1 hst)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at h1
    have h2 := NNReal.coe_le_coe.2 hst
    simp only [C]
    linarith
  refine ⟨C, fun i s ω ↦ slopeDensity (fun t ↦ Y i t ω) (fun t ↦ C t ω) s, hCa, hCc, fun ω ↦ (hCm ω).monotone, hC0,
    fun i ↦ isStronglyProgressive_slopeDensity (hYa i) (fun ω ↦ (hYp i ω).1) hCa hCc,
    fun i t ω ↦ abs_slopeDensity_le _ _ _, fun i ↦ ?_⟩
  filter_upwards [hAY i] with ω hω t
  rw [hω t]
  exact eq_pathIntegral_slopeDensity (hCc ω) (hCm ω) (hC0 ω) (hCle ω) (hYp i ω).2.2 (hinc i ω) t

end Processes

end Kallenberg.Internal.StochasticGeometry
