/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Auxiliary results: The integral equation and its solution map

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.PerturbedSystems`.

* `continuous_setIntegral_Ioc_lebesgueNNReal`: continuity of integrals on `(0, t]`.
* `integralOperator`: the operator `Θ x t = ∫_{(0,t]} b(x_s) ds` on continuous paths, and its
  continuity.
* `norm_sub_solution_le_exp_mul`: the Gronwall stability bound for solutions of `x = z + Θ x`.
* `existsUnique_continuousMap_eq_add_integral`: existence and uniqueness of continuous solutions.
* `solutionMap`, `solutionMapInv`: the solution map and its inverse `G x = x - Θ x`, which are
  continuous on `C(ℝ≥0, E)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

private lemma intervalIntegrable_extendNNReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ≥0 → E} (hf : Continuous f) :
    ∀ a b : ℝ, IntervalIntegrable (Kallenberg.Internal.BrownianCalculus.extendNNReal f) volume a b := by
  intro a b
  let g : ℝ → E := Kallenberg.Internal.BrownianCalculus.extendNNReal f
  have hg_meas : Measurable g := Kallenberg.Internal.BrownianCalculus.measurable_extendNNReal hf.measurable
  have hbound : ∃ C : ℝ, ∀ x ∈ Set.uIcc a b, ‖g x‖ ≤ C := by
    let R : ℝ≥0 := (max 0 (max a b)).toNNReal
    have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) R) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ≥0) R) (f := f)
      (hf.continuousOn.mono (Set.subset_univ _))
    refine ⟨max C ‖f 0‖, ?_⟩
    intro x hx
    rw [Set.mem_uIcc] at hx
    by_cases hx0 : 0 ≤ x
    · have hxle : x ≤ max a b := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2.trans (le_max_right _ _)
        · exact h2.trans (le_max_left _ _)
      have hxR : x.toNNReal ∈ Set.Icc (0 : ℝ≥0) R := by
        constructor
        · exact bot_le
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0]
          have hle : x ≤ max 0 (max a b) := hxle.trans (le_max_right _ _)
          have hR : (R : ℝ) = max 0 (max a b) := by
            simp [R, Real.coe_toNNReal _ (le_max_left _ _)]
          rw [hR]
          exact hle
      have h1 : ‖f (Real.toNNReal x)‖ ≤ C := hC (Real.toNNReal x) hxR
      have hg_eq : g x = f (Real.toNNReal x) := by
        simp [g, Kallenberg.Internal.BrownianCalculus.extendNNReal, hx0]
      rw [hg_eq]
      exact h1.trans (le_max_left _ _)
    · have hxlt : x < 0 := lt_of_not_ge hx0
      have hg0 : g x = 0 := by
        simp [g, Kallenberg.Internal.BrownianCalculus.extendNNReal, not_le.mpr hxlt]
      rw [hg0, norm_zero]
      exact (norm_nonneg (f 0)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound
  rw [intervalIntegrable_iff']
  refine IntegrableOn.of_bound ?_ (hg_meas.aestronglyMeasurable).restrict C
    (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIcc] with x hx; exact hC x hx)
  rw [Set.uIcc]
  exact measure_Icc_lt_top

/-- The primitive `t ↦ ∫_{(0,t]} f(s) ds` of a continuous path `f : ℝ≥0 → E` is continuous for the
measure `lebesgueNNReal`. -/
lemma continuous_setIntegral_Ioc_lebesgueNNReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ≥0 → E} (hf : Continuous f) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
  have hint := intervalIntegrable_extendNNReal hf
  have hcont : Continuous fun r : ℝ ↦
      ∫ x in (0 : ℝ)..r, Kallenberg.Internal.BrownianCalculus.extendNNReal f x ∂volume :=
    intervalIntegral.continuous_primitive hint 0
  have hcomp : Continuous fun t : ℝ≥0 ↦
      ∫ x in (0 : ℝ)..(t : ℝ), Kallenberg.Internal.BrownianCalculus.extendNNReal f x ∂volume :=
    hcont.comp continuous_subtype_val
  convert hcomp using 1
  funext t
  rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_eq_integral_extendNNReal f t]
  exact (intervalIntegral.integral_of_le (f := Kallenberg.Internal.BrownianCalculus.extendNNReal f) t.coe_nonneg).symm

/-- The integral operator `Θ` sending a continuous path `x` to the continuous path
`t ↦ ∫_{(0,t]} b(x_s) ds` on `ℝ≥0`, used for the integral equation of [kallenberg2021], Theorem
24.14. -/
noncomputable def integralOperator {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  fun x =>
    ⟨fun t ↦ ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal,
     continuous_setIntegral_Ioc_lebesgueNNReal (hb.continuous.comp x.continuous)⟩

/-- Evaluation of `integralOperator`: `Θ x t = ∫_{(0,t]} b(x_s) ds`. -/
lemma integralOperator_apply {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    integralOperator hb x t = ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := rfl

private lemma integralOperator_sub_apply {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    integralOperator hb x t - integralOperator hb y t =
      ∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal := by
  rw [integralOperator_apply, integralOperator_apply, ← integral_sub]
  · exact (integrableOn_Ioc_lebesgueNNReal (hb.continuous.comp x.continuous) t).integrable
  · exact (integrableOn_Ioc_lebesgueNNReal (hb.continuous.comp y.continuous) t).integrable

private lemma norm_integralOperator_sub_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {R : ℝ≥0} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s : ℝ≥0, s ≤ R → ‖x s - y s‖ ≤ M) {t : ℝ≥0} (ht : t ≤ R) :
    ‖integralOperator hb x t - integralOperator hb y t‖ ≤ (K : ℝ) * (R : ℝ) * M := by
  have h1 : ‖∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖
      ≤ ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal :=
    norm_integral_le_integral_norm _
  have hb_cont : Continuous fun s : ℝ≥0 => b (x s) - b (y s) :=
    (hb.continuous.comp x.continuous).sub (hb.continuous.comp y.continuous)
  have hxy_cont : Continuous fun s : ℝ≥0 => ‖x s - y s‖ :=
    continuous_norm.comp (x.continuous.sub y.continuous)
  have h2 : ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal
      ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact ((integrableOn_Ioc_lebesgueNNReal (f := fun s => b (x s) - b (y s)) hb_cont t).integrable).norm
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => (K : ℝ) * ‖x s - y s‖)
        (continuous_const.mul hxy_cont) t).integrable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have hdist := hb.dist_le_mul (x s) (y s)
      have hdist' : ‖b (x s) - b (y s)‖ ≤ (K : ℝ) * ‖x s - y s‖ := by
        simpa [dist_eq_norm] using hdist
      exact hdist'
  have h3 : ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal
      = (K : ℝ) * ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal := by
    rw [integral_const_mul]
  have h4 : ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal ≤ ∫ s in Set.Ioc 0 t, (M : ℝ) ∂lebesgueNNReal := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => ‖x s - y s‖) hxy_cont t).integrable
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun _ : ℝ≥0 => M) continuous_const t).integrable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      exact hM s (hs.2.trans ht)
  have h5 : ∫ s in Set.Ioc 0 t, (M : ℝ) ∂lebesgueNNReal = M * (t : ℝ) := by
    rw [integral_const, smul_eq_mul]
    simp [Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 t, tsub_zero, mul_comm]
  calc
    ‖integralOperator hb x t - integralOperator hb y t‖
        = ‖∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖ := by
          rw [integralOperator_sub_apply]
    _ ≤ ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal := h1
    _ ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := h2
    _ = (K : ℝ) * ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal := h3
    _ ≤ (K : ℝ) * (M * (t : ℝ)) := by gcongr; exact (h4.trans_eq h5)
    _ ≤ (K : ℝ) * (R : ℝ) * M := by
      have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
      have htR : (t : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr ht
      have hMt : M * (t : ℝ) ≤ M * (R : ℝ) := mul_le_mul_of_nonneg_left htR hM0
      nlinarith

private lemma eventually_forall_norm_sub_lt {α : Type*} [TopologicalSpace α]
    {E : Type*} [NormedAddCommGroup E] (x : C(α, E)) {S : Set α} (hS : IsCompact S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ S, ‖y t - x t‖ < δ := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn
    (F := fun y : C(α, E) => y) (f := x) (p := 𝓝 x)).mp tendsto_id S hS
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h δ hδ] with y hy t ht
  have hdist : dist (x t) (y t) < δ := hy t ht
  simpa [dist_eq_norm, norm_sub_rev] using hdist

/-- The integral operator `integralOperator hb` is continuous for the compact-open topology on
`C(ℝ≥0, E)`. -/
lemma continuous_integralOperator {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b) :
    Continuous (integralOperator hb) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro S hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hS.bddAbove
  have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) R) := isCompact_Icc
  let δ : ℝ := ε / ((K : ℝ) * (R : ℝ) + 1)
  have hden : 0 < (K : ℝ) * (R : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [eventually_forall_norm_sub_lt x hcompact hδ] with y hy
  intro t ht
  have htR : t ≤ R := hR ht
  have hbound := norm_integralOperator_sub_le hb y x (M := δ) hδ.le (fun s hs => (hy s ⟨bot_le, hs⟩).le) htR
  have hmul : (K : ℝ) * (R : ℝ) * δ = ((K : ℝ) * (R : ℝ) / ((K : ℝ) * (R : ℝ) + 1)) * ε := by
    simp only [δ]
    field_simp [hden.ne']
  have hratio : (K : ℝ) * (R : ℝ) / ((K : ℝ) * (R : ℝ) + 1) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hlt : (K : ℝ) * (R : ℝ) * δ < ε := by
    rw [hmul]
    calc ((K : ℝ) * (R : ℝ) / ((K : ℝ) * (R : ℝ) + 1)) * ε
        < 1 * ε := by gcongr
      _ = ε := one_mul ε
  rw [dist_eq_norm, norm_sub_rev]
  exact hbound.trans_lt hlt

private lemma le_exp_mul_of_le_add_integral {u : ℝ≥0 → ℝ} (hu : Continuous u)
    (hu_nonneg : ∀ t, 0 ≤ u t) {a : ℝ} (ha : 0 ≤ a) {K : ℝ≥0} {R : ℝ≥0}
    (h : ∀ t : ℝ≥0, t ≤ R → u t ≤ a + (K : ℝ) * ∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal) :
    ∀ t : ℝ≥0, t ≤ R → u t ≤ a * Real.exp ((K : ℝ) * (t : ℝ)) := by
  let uExt : ℝ → ℝ := fun r => u (Real.toNNReal (max 0 r))
  have huExt_cont : Continuous uExt := by
    exact hu.comp (continuous_real_toNNReal.comp (continuous_const.max continuous_id))
  let U : ℝ → ℝ := fun r => a + (K : ℝ) * ∫ x in (0 : ℝ)..r, uExt x ∂volume
  have hU_cont : Continuous U := by
    have hint : Continuous fun r : ℝ => ∫ x in (0 : ℝ)..r, uExt x ∂volume :=
      intervalIntegral.continuous_primitive (fun a b => huExt_cont.intervalIntegrable a b) 0
    exact continuous_const.add (continuous_const.mul hint)
  have hU_deriv : ∀ r ∈ Set.Ico (0 : ℝ) (R : ℝ),
      HasDerivWithinAt U ((K : ℝ) * uExt r) (Set.Ici r) r := by
    intro r _
    have hIntDeriv : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, uExt t ∂volume) (uExt r) r :=
      intervalIntegral.integral_hasDerivAt_right (huExt_cont.intervalIntegrable 0 r)
        (huExt_cont.stronglyMeasurableAtFilter volume (𝓝 r)) huExt_cont.continuousAt
    have hderiv := (hIntDeriv.const_mul (K : ℝ)).const_add a
    simpa [U] using hderiv.hasDerivWithinAt
  have hU_eq : ∀ (t : ℝ≥0),
      U (t : ℝ) = a + (K : ℝ) * ∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal := by
    intro t
    simp only [U]
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_eq_integral_extendNNReal u t]
    congr 2
    refine setIntegral_congr_fun (s := Set.Ioc (0 : ℝ) (t : ℝ)) measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx.1
    simp [uExt, Kallenberg.Internal.BrownianCalculus.extendNNReal, hx0]
  have hU0 : U 0 = a := by simp [U]
  have ha_bound : ‖U 0‖ ≤ a := by
    rw [hU0, Real.norm_eq_abs, abs_of_nonneg ha]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) (R : ℝ),
      ‖(K : ℝ) * uExt r‖ ≤ (K : ℝ) * ‖U r‖ + 0 := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrR : r ≤ (R : ℝ) := le_of_lt hr.2
    let t : ℝ≥0 := ⟨r, hr0⟩
    have htR : t ≤ R := NNReal.coe_le_coe.mp hrR
    have hU_ge : 0 ≤ U r := by
      change 0 ≤ U (t : ℝ)
      rw [hU_eq t]
      exact le_trans (hu_nonneg t) (h t htR)
    have hu_ext_eq : uExt r = u t := by
      have hmax : max (0 : ℝ) r = r := max_eq_right hr0
      simp only [uExt, hmax]
      have hnn : Real.toNNReal r = t := by
        rw [Real.toNNReal_of_nonneg hr0]
        rfl
      rw [hnn]
    have hut_le : uExt r ≤ U r := by
      rw [hu_ext_eq]
      change u t ≤ U (t : ℝ)
      rw [hU_eq t]
      exact h t htR
    have huExt_nonneg : 0 ≤ uExt r := by rw [hu_ext_eq]; exact hu_nonneg t
    rw [add_zero]
    simpa [Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg, abs_of_nonneg huExt_nonneg,
      abs_of_nonneg hU_ge] using mul_le_mul_of_nonneg_left hut_le K.coe_nonneg
  have hGron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := U) (f' := fun r => (K : ℝ) * uExt r)
    (δ := a) (K := (K : ℝ)) (ε := 0) (a := 0) (b := (R : ℝ))
    hU_cont.continuousOn hU_deriv ha_bound hbound
  intro t ht
  have htRle : (t : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr ht
  have htmem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (R : ℝ) := ⟨t.coe_nonneg, htRle⟩
  have h1 := hGron (t : ℝ) htmem
  rw [gronwallBound_ε0, sub_zero] at h1
  have hut_le : u t ≤ U (t : ℝ) := by
    rw [hU_eq t]
    exact h t ht
  have hU_nonneg : 0 ≤ U (t : ℝ) := le_trans (hu_nonneg t) hut_le
  have hnorm : U (t : ℝ) ≤ a * Real.exp ((K : ℝ) * (t : ℝ)) := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hU_nonneg] at h1
  exact hut_le.trans hnorm

private lemma norm_sub_solution_le_add_integral {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    {x y z w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal)
    (hy : ∀ t : ℝ≥0, y t = w t + ∫ s in Set.Ioc 0 t, b (y s) ∂lebesgueNNReal)
    (t : ℝ≥0) :
    ‖x t - y t‖ ≤ ‖z t - w t‖ + (K : ℝ) * ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal := by
  have hdiff : x t - y t =
      (z t - w t) + ∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal := by
    rw [hx t, hy t]
    have hsub : ∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal
        = (∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal) -
          ∫ s in Set.Ioc 0 t, b (y s) ∂lebesgueNNReal :=
      integral_sub (integrableOn_Ioc_lebesgueNNReal (hb.continuous.comp x.continuous) t).integrable
        (integrableOn_Ioc_lebesgueNNReal (hb.continuous.comp y.continuous) t).integrable
    rw [hsub]
    abel
  have hb_cont : Continuous fun s : ℝ≥0 => b (x s) - b (y s) :=
    (hb.continuous.comp x.continuous).sub (hb.continuous.comp y.continuous)
  have hxy_cont : Continuous fun s : ℝ≥0 => ‖x s - y s‖ :=
    continuous_norm.comp (x.continuous.sub y.continuous)
  have hint_le : ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal
      ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact ((integrableOn_Ioc_lebesgueNNReal hb_cont t).integrable).norm
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => (K : ℝ) * ‖x s - y s‖)
        (continuous_const.mul hxy_cont) t).integrable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s _
      have hdist := hb.dist_le_mul (x s) (y s)
      simpa [dist_eq_norm] using hdist
  have hconst : ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal
      = (K : ℝ) * ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal := by
    rw [integral_const_mul]
  calc
    ‖x t - y t‖ = ‖(z t - w t) + ∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖ := by
      rw [hdiff]
    _ ≤ ‖z t - w t‖ + ‖∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖ :=
      norm_add_le _ _
    _ ≤ ‖z t - w t‖ + ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ ≤ ‖z t - w t‖ + ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := by
      gcongr
    _ = ‖z t - w t‖ + (K : ℝ) * ∫ s in Set.Ioc 0 t, ‖x s - y s‖ ∂lebesgueNNReal := by
      rw [hconst]

/-- Step for [kallenberg2021], Theorem 24.14, by Gronwall's inequality: if `x = z + Θ x` and
`y = w + Θ y`, and if `‖z s - w s‖ ≤ a` for `s ≤ R`, then `‖x t - y t‖ ≤ a exp (K t)` for `t ≤ R`,
where `K` is a Lipschitz constant of `b`. -/
lemma norm_sub_solution_le_exp_mul {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    {x y z w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal)
    (hy : ∀ t : ℝ≥0, y t = w t + ∫ s in Set.Ioc 0 t, b (y s) ∂lebesgueNNReal)
    {R : ℝ≥0} {a : ℝ} (ha : 0 ≤ a) (hzw : ∀ t : ℝ≥0, t ≤ R → ‖z t - w t‖ ≤ a) :
    ∀ t : ℝ≥0, t ≤ R → ‖x t - y t‖ ≤ a * Real.exp ((K : ℝ) * (t : ℝ)) := by
  have hu : Continuous fun t : ℝ≥0 => ‖x t - y t‖ :=
    continuous_norm.comp (x.continuous.sub y.continuous)
  have hu_nonneg : ∀ t : ℝ≥0, 0 ≤ ‖x t - y t‖ := fun _ => norm_nonneg _
  refine le_exp_mul_of_le_add_integral hu hu_nonneg ha ?_
  intro t ht
  have h := norm_sub_solution_le_add_integral hb hx hy t
  have hzwt := hzw t ht
  nlinarith

private lemma integral_Ioc_pow_mul (M : ℝ) (K : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    (K : ℝ) * ∫ s in Set.Ioc 0 t,
        M * ((K : ℝ) * (s : ℝ)) ^ n / (n.factorial : ℝ) ∂lebesgueNNReal
      = M * ((K : ℝ) * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let g : ℝ≥0 → ℝ := fun s => M * ((K : ℝ) * (s : ℝ)) ^ n / (n.factorial : ℝ)
  have htransfer := Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal (g := g) t
  rw [htransfer]
  have hcongr : ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal
      = ∫ x in (0 : ℝ)..(t : ℝ), M * ((K : ℝ) * x) ^ n / (n.factorial : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hx
    have hx0 : 0 ≤ x := hx.1
    simp [g, Real.coe_toNNReal x hx0]
  rw [hcongr]
  let F : ℝ → ℝ := fun x => M * ((K : ℝ) * x) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt F ((K : ℝ) * (M * ((K : ℝ) * x) ^ n / (n.factorial : ℝ))) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => (K : ℝ) * y) (K : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (K : ℝ)
    have hpow := hlin.pow (n + 1)
    have hconst := hpow.const_mul M
    have hdiv := hconst.div_const ((((n + 1).factorial : ℕ) : ℝ))
    convert hdiv using 1
    have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  have hcont : Continuous fun x : ℝ => (K : ℝ) * (M * ((K : ℝ) * x) ^ n / (n.factorial : ℝ)) := by
    fun_prop
  have hint : IntervalIntegrable (fun x : ℝ => (K : ℝ) * (M * ((K : ℝ) * x) ^ n / (n.factorial : ℝ)))
      volume 0 (t : ℝ) := hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← intervalIntegral.integral_const_mul]
  rw [hFTC]
  have hF0 : F 0 = 0 := by
    simp [F]
  rw [hF0, sub_zero]

private lemma norm_integralOperator_sub_le_of_bound {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {f : ℝ≥0 → ℝ} (hf : Continuous f) {t : ℝ≥0}
    (hbound : ∀ s : ℝ≥0, s ≤ t → ‖x s - y s‖ ≤ f s) :
    ‖integralOperator hb x t - integralOperator hb y t‖
      ≤ (K : ℝ) * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
  have h1 : ‖∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖
      ≤ ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal :=
    norm_integral_le_integral_norm _
  have hb_cont : Continuous fun s : ℝ≥0 => b (x s) - b (y s) :=
    (hb.continuous.comp x.continuous).sub (hb.continuous.comp y.continuous)
  have hxy_cont : Continuous fun s : ℝ≥0 => ‖x s - y s‖ :=
    continuous_norm.comp (x.continuous.sub y.continuous)
  have h2 : ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal
      ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact ((integrableOn_Ioc_lebesgueNNReal hb_cont t).integrable).norm
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => (K : ℝ) * ‖x s - y s‖)
        (continuous_const.mul hxy_cont) t).integrable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s _
      have hdist := hb.dist_le_mul (x s) (y s)
      simpa [dist_eq_norm] using hdist
  have h3 : ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal
      ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * f s ∂lebesgueNNReal := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => (K : ℝ) * ‖x s - y s‖)
        (continuous_const.mul hxy_cont) t).integrable
    · exact (integrableOn_Ioc_lebesgueNNReal (f := fun s => (K : ℝ) * f s)
        (continuous_const.mul hf) t).integrable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_le_mul_of_nonneg_left (hbound s hs.2) K.coe_nonneg
  have h4 : ∫ s in Set.Ioc 0 t, (K : ℝ) * f s ∂lebesgueNNReal
      = (K : ℝ) * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := integral_const_mul _ _
  calc
    ‖integralOperator hb x t - integralOperator hb y t‖
        = ‖∫ s in Set.Ioc 0 t, (b (x s) - b (y s)) ∂lebesgueNNReal‖ := by
          rw [integralOperator_sub_apply]
    _ ≤ ∫ s in Set.Ioc 0 t, ‖b (x s) - b (y s)‖ ∂lebesgueNNReal := h1
    _ ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * ‖x s - y s‖ ∂lebesgueNNReal := h2
    _ ≤ ∫ s in Set.Ioc 0 t, (K : ℝ) * f s ∂lebesgueNNReal := h3
    _ = (K : ℝ) * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := h4

private noncomputable def picardIterate {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d))
  | 0 => z
  | n + 1 => z + integralOperator hb (picardIterate hb z n)

private lemma norm_picardIterate_succ_sub_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {R : ℝ≥0} {M : ℝ}
    (hM : ∀ t : ℝ≥0, t ≤ R → ‖integralOperator hb z t‖ ≤ M) :
    ∀ (n : ℕ) (t : ℝ≥0), t ≤ R →
      ‖picardIterate hb z (n + 1) t - picardIterate hb z n t‖
        ≤ M * ((K : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have hdiff : picardIterate hb z 1 t - picardIterate hb z 0 t = integralOperator hb z t := by
      simp [picardIterate]
    rw [hdiff]
    simpa using hM t ht
  | succ n ih =>
    intro t ht
    let f : ℝ≥0 → ℝ := fun s => M * ((K : ℝ) * (s : ℝ)) ^ n / (n.factorial : ℝ)
    have hf : Continuous f := by fun_prop
    have hbound : ∀ s : ℝ≥0, s ≤ t → ‖picardIterate hb z (n + 1) s - picardIterate hb z n s‖ ≤ f s :=
      fun s hs => ih s (hs.trans ht)
    have hdiff : picardIterate hb z (n + 2) t - picardIterate hb z (n + 1) t
        = integralOperator hb (picardIterate hb z (n + 1)) t
          - integralOperator hb (picardIterate hb z n) t := by
      simp [picardIterate]
    rw [hdiff]
    have h := norm_integralOperator_sub_le_of_bound hb
      (picardIterate hb z (n + 1)) (picardIterate hb z n) hf hbound
    refine h.trans_eq ?_
    exact integral_Ioc_pow_mul M K n t

private lemma cauchySeq_picardIterate {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    CauchySeq (picardIterate hb z) := by
  let x : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := picardIterate hb z
  rw [show picardIterate hb z = x from rfl, cauchySeq_iff]
  intro X hX
  rw [ContinuousMap.mem_compactConvergence_entourage_iff] at hX
  obtain ⟨S, V, hS, hV, hsub⟩ := hX
  rw [Metric.mem_uniformity_dist] at hV
  obtain ⟨ε, hε, hVε⟩ := hV
  obtain ⟨R, hR⟩ := hS.bddAbove
  have hbound_exists : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ≥0) R, ‖integralOperator hb z t‖ ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) R)).exists_bound_of_continuousOn
      (f := fun t : ℝ≥0 => ‖integralOperator hb z t‖)
      ((continuous_norm.comp (integralOperator hb z).continuous).continuousOn)
    refine ⟨max C 0, fun t ht => ?_⟩
    have h1 : ‖‖integralOperator hb z t‖‖ ≤ C := hC t ht
    have h2 : ‖integralOperator hb z t‖ ≤ C := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1
    exact h2.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbound_exists
  have hM_le : ∀ t : ℝ≥0, t ≤ R → ‖integralOperator hb z t‖ ≤ M :=
    fun t ht => hM t ⟨bot_le, ht⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  let a : ℕ → ℝ := fun k => M * ((K : ℝ) * (R : ℝ)) ^ k / (k.factorial : ℝ)
  have hsummable : Summable a := by
    have hbase : Summable fun k : ℕ => ((K : ℝ) * (R : ℝ)) ^ k / (k.factorial : ℝ) :=
      (NormedSpace.expSeries_div_hasSum_exp ((K : ℝ) * (R : ℝ))).summable
    simpa [a, mul_div_assoc] using hbase.mul_left M
  have hcauchyS : CauchySeq (fun N : ℕ => ∑ k ∈ Finset.range N, a k) :=
    hsummable.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchyS
  obtain ⟨N, hN⟩ := hcauchyS ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  apply hsub
  intro t ht
  have hRt : t ≤ R := hR ht
  have hnorm_le_sum : ∀ {m n : ℕ}, n ≤ m → ‖x m t - x n t‖ ≤ ∑ k ∈ Finset.Ico n m, a k := by
    intro m n hnm
    have htele : x m t - x n t = ∑ k ∈ Finset.Ico n m, (x (k + 1) t - x k t) := by
      have hm' := Finset.sum_range_sub (fun k => x k t) m
      have hn' := Finset.sum_range_sub (fun k => x k t) n
      have h0 : x 0 t = z t := rfl
      rw [h0] at hm' hn'
      rw [Finset.sum_Ico_eq_sub (fun k => x (k + 1) t - x k t) hnm, hm', hn']
      abel
    rw [htele]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := norm_picardIterate_succ_sub_le hb z (M := M) hM_le k t hRt
    have hKt : (K : ℝ) * (t : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
      gcongr
    have hpow : ((K : ℝ) * (t : ℝ)) ^ k ≤ ((K : ℝ) * (R : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hKt k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc ‖x (k + 1) t - x k t‖
        ≤ M * ((K : ℝ) * (t : ℝ)) ^ k / (k.factorial : ℝ) := h1
      _ ≤ a k := by
          simp only [a]
          gcongr
  have hsum_lt : ∀ {a' b : ℕ}, b ≤ a' → N ≤ a' → N ≤ b →
      ∑ k ∈ Finset.Ico b a', a k < ε := by
    intro a' b hba ha hb
    have hdistS : dist (∑ k ∈ Finset.range a', a k) (∑ k ∈ Finset.range b, a k) < ε :=
      hN a' ha b hb
    rw [Finset.sum_Ico_eq_sub _ hba]
    have hdist_eq : |(∑ k ∈ Finset.range a', a k) - (∑ k ∈ Finset.range b, a k)| < ε := by
      simpa [Real.dist_eq] using hdistS
    exact lt_of_le_of_lt (le_abs_self _) hdist_eq
  have hdist : dist (x m t) (x n t) < ε := by
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · exact (hnorm_le_sum hnm).trans_lt (hsum_lt hnm hm hn)
    · have h1 : ‖x n t - x m t‖ < ε :=
        (hnorm_le_sum hmn).trans_lt (hsum_lt hmn hn hm)
      rwa [norm_sub_rev] at h1
  exact hVε hdist

private lemma exists_solution {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ∃ x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)),
      ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
  have hcauchy := cauchySeq_picardIterate hb z
  obtain ⟨x, hxlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hshift : Tendsto (fun n : ℕ => z + integralOperator hb (picardIterate hb z n)) atTop (𝓝 x) := by
    have h := hxlim.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, picardIterate] using h
  have hΘlim : Tendsto (fun n : ℕ => integralOperator hb (picardIterate hb z n)) atTop
      (𝓝 (integralOperator hb x)) :=
    (continuous_integralOperator hb).continuousAt.tendsto.comp hxlim
  have hlim : Tendsto (fun n : ℕ => z + integralOperator hb (picardIterate hb z n)) atTop
      (𝓝 (z + integralOperator hb x)) :=
    tendsto_const_nhds.add hΘlim
  have heq : x = z + integralOperator hb x := tendsto_nhds_unique hshift hlim
  refine ⟨x, fun t => ?_⟩
  have h := congrArg (fun f : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => f t) heq
  simpa [integralOperator_apply] using h

private lemma solution_unique {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    {z x y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal)
    (hy : ∀ t : ℝ≥0, y t = z t + ∫ s in Set.Ioc 0 t, b (y s) ∂lebesgueNNReal) :
    x = y := by
  apply ContinuousMap.ext
  intro t
  have h := norm_sub_solution_le_exp_mul hb hx hy (R := t) (a := 0) le_rfl
    (fun s _ => by simp)
  have h0 := h t le_rfl
  have hnorm : ‖x t - y t‖ = 0 := le_antisymm (by simpa using h0) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- [kallenberg2021], formula (29) of Chapter 24: for a Lipschitz drift `b`, the integral equation
`x_t = z_t + ∫_0^t b(x_s) ds` has a unique continuous solution `x` for every continuous `z`. -/
theorem existsUnique_continuousMap_eq_add_integral {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ∃! x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)),
      ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
  obtain ⟨x, hx⟩ := exists_solution hb z
  refine ⟨x, hx, fun y hy => ?_⟩
  exact solution_unique hb hy hx

/-- The solution map `F` of the integral equation: `solutionMap hb z` is the unique continuous path
`x` with `x t = z t + ∫_{(0,t]} b(x_s) ds` for all `t`. -/
noncomputable def solutionMap {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (existsUnique_continuousMap_eq_add_integral hb z)

/-- The solution map satisfies the integral equation. -/
lemma solutionMap_spec {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ∀ t : ℝ≥0, solutionMap hb z t =
      z t + ∫ s in Set.Ioc 0 t, b (solutionMap hb z s) ∂lebesgueNNReal :=
  (Classical.choose_spec (existsUnique_continuousMap_eq_add_integral hb z)).1

/-- The inverse of the solution map: `G x = x - Θ x`. -/
noncomputable def solutionMapInv {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  x - integralOperator hb x

/-- Evaluation of the inverse solution map: `(G x) t = x t - ∫_{(0,t]} b(x_s) ds`. -/
lemma solutionMapInv_apply {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    solutionMapInv hb x t = x t - ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
  simp [solutionMapInv, integralOperator_apply]

/-- The solution map is a right inverse to its inverse: `F (G x) = x`. -/
lemma solutionMap_apply_inv {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    solutionMap hb (solutionMapInv hb x) = x := by
  refine solution_unique hb (solutionMap_spec hb (solutionMapInv hb x)) fun t => ?_
  simp [solutionMapInv, integralOperator_apply]

/-- The solution map is a left inverse to its inverse: `G (F z) = z`. -/
lemma solutionMapInv_solutionMap {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    solutionMapInv hb (solutionMap hb z) = z := by
  apply ContinuousMap.ext
  intro t
  have h := solutionMap_spec hb z t
  simp only [solutionMapInv, ContinuousMap.sub_apply, integralOperator_apply]
  rw [h]
  abel

/-- The inverse solution map `G(x) = x - Θ x` is continuous. -/
lemma continuous_solutionMapInv {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b) :
    Continuous (solutionMapInv hb) := by
  unfold solutionMapInv
  exact continuous_id.sub (continuous_integralOperator hb)

/-- The solution map `F` is continuous for the compact-open topology on `C(ℝ≥0, E)`. -/
lemma continuous_solutionMap {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b) :
    Continuous (solutionMap hb) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro S hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hS.bddAbove
  let E_R : ℝ := Real.exp ((K : ℝ) * (R : ℝ))
  let δ : ℝ := ε / (E_R + 1)
  have hden : 0 < E_R + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) R) := isCompact_Icc
  filter_upwards [eventually_forall_norm_sub_lt z hcompact hδ] with w hw
  intro t ht
  have hRt : t ≤ R := hR ht
  have hbound := norm_sub_solution_le_exp_mul hb
    (solutionMap_spec hb w) (solutionMap_spec hb z) (R := R) (a := δ) hδ.le
    (fun s hs => (hw s ⟨bot_le, hs⟩).le)
  have hKt : (K : ℝ) * (t : ℝ) ≤ (K : ℝ) * (R : ℝ) := by gcongr
  have hexp : Real.exp ((K : ℝ) * (t : ℝ)) ≤ E_R := Real.exp_le_exp.mpr hKt
  have hle : ‖solutionMap hb w t - solutionMap hb z t‖ ≤ δ * E_R :=
    (hbound t hRt).trans (mul_le_mul_of_nonneg_left hexp hδ.le)
  have hmul : δ * E_R = (E_R / (E_R + 1)) * ε := by
    simp only [δ]
    field_simp [hden.ne']
  have hratio : E_R / (E_R + 1) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hlt : δ * E_R < ε := by
    rw [hmul]
    calc (E_R / (E_R + 1)) * ε < 1 * ε := by gcongr
      _ = ε := one_mul ε
  rw [dist_eq_norm, norm_sub_rev]
  exact hle.trans_lt hlt

end Kallenberg.Internal.LargeDeviations
