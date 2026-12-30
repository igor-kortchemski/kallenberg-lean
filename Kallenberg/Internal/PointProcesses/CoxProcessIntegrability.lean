/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms

/-! # Auxiliary results ([kallenberg2021], 15.6)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.CoxAndThinning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The compactified negative exponential of a nonnegative real multiple of a finite `ℝ≥0∞` value.
-/
private lemma expNeg_ofReal_mul_nnreal (t : ℝ) (ht : 0 ≤ t) (x : ℝ≥0) :
    ENNReal.expNeg (ENNReal.ofReal t * (x : ℝ≥0∞)) = Real.exp (-(t * (x : ℝ))) := by
  have hx : (x : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  rw [hx, ← ENNReal.ofReal_mul ht, ENNReal.expNeg, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg ht x.coe_nonneg)]

/-- `1 - e^{-t x} ≤ min x 1` for `0 ≤ t ≤ 1` and `x ≥ 0`. -/
private lemma one_sub_exp_neg_mul_le_min {t : ℝ} (ht1 : t ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-(t * x)) ≤ min x 1 := by
  have h1 : 1 - Real.exp (-(t * x)) ≤ t * x := by linarith [Real.one_sub_le_exp_neg (t * x)]
  have h2 : 0 ≤ Real.exp (-(t * x)) := (Real.exp_pos _).le
  rw [le_min_iff]
  refine ⟨?_, by linarith⟩
  nlinarith [h1, hx, ht1]

/-- `(1 - e^{-t}) min x 1 ≤ 1 - e^{-t x}` for `t > 0` and `x ≥ 0`. -/
private lemma mul_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    (1 - Real.exp (-t)) * min x 1 ≤ 1 - Real.exp (-(t * x)) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [min_eq_left hx1]
    have hconv := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ (0 : ℝ))
      (by linarith : 0 ≤ x) (by linarith : 0 ≤ 1 - x) (by ring : x + (1 - x) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at hconv
    have hconv' : Real.exp (-(t * x)) ≤ x * Real.exp (-t) + (1 - x) := by
      have harg : -(t * x) = x * (-t) := by ring
      rw [harg]; linarith
    have ht' : 0 < Real.exp (-t) := Real.exp_pos (-t)
    nlinarith
  · rw [min_eq_right hx1.le]
    have htx : t ≤ t * x := by nlinarith
    have := Real.exp_le_exp.mpr (neg_le_neg htx)
    linarith

/-- The real minimum with one matches the `ℝ≥0∞` minimum with one. -/
private lemma ofReal_min_one (x : ℝ≥0) :
    ENNReal.ofReal (min (x : ℝ) 1) = min (x : ℝ≥0∞) 1 := by
  rcases le_or_gt (x : ℝ) 1 with h | h
  · have h' : (x : ℝ≥0∞) ≤ 1 := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left h', ENNReal.ofReal_coe_nnreal]
  · have h' : (1 : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by exact_mod_cast h.le
    rw [min_eq_right h.le, min_eq_right h']
    simp

/-- For positive `t n → 0`, `e^{-t_n X}` tends to `1` if `X < ∞` and to `0` if `X = ∞`. -/
private lemma tendsto_expNeg_mul_of_tendsto_zero {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 0)) (X : ℝ≥0∞) :
    Tendsto (fun n => ENNReal.expNeg (ENNReal.ofReal (t n) * X)) atTop
      (𝓝 (if X < ∞ then (1 : ℝ) else 0)) := by
  by_cases hX : X = ∞
  · subst hX
    have hconst : ∀ n, ENNReal.expNeg (ENNReal.ofReal (t n) * ∞) = 0 := by
      intro n
      have hne : ENNReal.ofReal (t n) ≠ 0 := (ENNReal.ofReal_pos.mpr (ht0 n)).ne'
      rw [ENNReal.mul_top hne]
      simp [ENNReal.expNeg]
    simp only [hconst, lt_irrefl, ite_false]
    exact tendsto_const_nhds
  · have hXfin : X < ∞ := lt_top_iff_ne_top.mpr hX
    rw [ite_eq_left hXfin]
    have h1 : (1 : ℝ) = ENNReal.expNeg 0 := by simp [ENNReal.expNeg]
    rw [h1, ENNReal.tendsto_expNeg_iff]
    have hreal : Tendsto (fun n => t n * X.toReal) atTop (𝓝 0) := by
      simpa using ht.mul_const X.toReal
    have hof : Tendsto (fun n => ENNReal.ofReal (t n * X.toReal)) atTop (𝓝 0) := by
      have : Tendsto (fun n => ENNReal.ofReal (t n * X.toReal)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.tendsto_ofReal hreal
      simpa using this
    have heq : ∀ n, ENNReal.ofReal (t n) * X = ENNReal.ofReal (t n * X.toReal) := by
      intro n
      rw [ENNReal.ofReal_mul (ht0 n).le, ENNReal.ofReal_toReal hX]
    simpa [heq] using hof

/-- [kallenberg2021], Lemma 15.6 (ii): for a Cox process directed by `η` and a measurable function
`f ≥ 0`, almost surely `ξ f < ∞` iff `η (f ∧ 1) < ∞`. The function `f` has finite values, as in the
book; its support need not be bounded. -/
theorem ae_lintegral_lt_top_iff_of_isCoxProcess {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {f : S → ℝ≥0} (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∫⁻ s, f s ∂ξ ω < ∞ ↔ ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂η ω < ∞ := by
  classical
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n => by
    simp only [t]
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    simp
  have htend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : MeasurableSpace.comap η inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hξ.directing.measurable.comap_le
  have hminmeas : Measurable (fun s : S => min (f s : ℝ≥0∞) (1 : ℝ≥0∞)) :=
    (measurable_coe_nnreal_ennreal.comp hf).min (measurable_const : Measurable fun _ : S => (1 : ℝ≥0∞))
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω
  let Y : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂η ω
  have hXmeas : Measurable X :=
    (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hf)).comp hξ.measurable
  have hYmeas : Measurable Y :=
    (Measure.measurable_lintegral hminmeas).comp hξ.directing.measurable
  let g : ℕ → S → ℝ≥0∞ := fun n s => ENNReal.ofReal (t n) * (f s : ℝ≥0∞)
  have hgmeas : ∀ n, Measurable (g n) := fun n =>
    measurable_const.mul (measurable_coe_nnreal_ennreal.comp hf)
  let k : ℕ → S → ℝ≥0∞ := fun n s =>
    ENNReal.ofReal (1 - ENNReal.expNeg (g n s))
  have hkmeas : ∀ n, Measurable (k n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_expNeg.comp (hgmeas n)))
  let H : ℕ → Measure S → ℝ≥0∞ := fun n μ => ∫⁻ s, k n s ∂μ
  have hHmeas : ∀ n, Measurable (H n) := fun n => Measure.measurable_lintegral (hkmeas n)
  let fs : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg (ENNReal.ofReal (t n) * X ω)
  let gs : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg (H n (η ω))
  let Flim : Ω → ℝ := fun ω => if X ω < ∞ then 1 else 0
  let Glim : Ω → ℝ := fun ω => if Y ω < ∞ then 1 else 0
  have hcond : ∀ n, P[fs n | MeasurableSpace.comap η inferInstance] =ᵐ[P] gs n := by
    intro n
    have h := condExp_expNeg_of_isCoxProcess hξ (hgmeas n)
    have hlin : ∀ ω, ∫⁻ s, g n s ∂ξ ω = ENNReal.ofReal (t n) * X ω := by
      intro ω
      exact lintegral_const_mul (ENNReal.ofReal (t n)) (measurable_coe_nnreal_ennreal.comp hf)
    have hfun : (fun ω => ENNReal.expNeg (∫⁻ s, g n s ∂ξ ω)) = fs n := by
      funext ω; simp only [fs, hlin ω]
    have hfun2 : (fun ω => ENNReal.expNeg (H n (η ω))) = gs n := rfl
    rw [hfun, hfun2] at h
    exact h
  have hfs_int : ∀ n, Integrable (fs n) P := by
    intro n
    refine Integrable.of_bound ((measurable_expNeg.comp
      (measurable_const.mul hXmeas)).aestronglyMeasurable) 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hgs_int : ∀ n, Integrable (gs n) P := by
    intro n
    have hm' : Measurable (gs n) := ((measurable_expNeg.comp (hHmeas n)).comp hξ.directing.measurable)
    refine Integrable.of_bound hm'.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hfs_lim : ∀ᵐ ω ∂P, Tendsto (fun n => fs n ω) atTop (𝓝 (Flim ω)) := by
    refine Eventually.of_forall fun ω => ?_
    simpa [fs, Flim] using tendsto_expNeg_mul_of_tendsto_zero ht0 htend (X ω)
  have hH_lim : ∀ μ : Measure S,
      Tendsto (fun n => H n μ) atTop (𝓝 (if ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ < ∞ then 0 else ∞)) := by
    intro μ
    let Yμ : ℝ≥0∞ := ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ
    by_cases hY : Yμ < ∞
    · rw [ite_eq_left hY]
      have hbound : ∀ n, ∀ᵐ s ∂μ, k n s ≤ min (f s : ℝ≥0∞) 1 := by
        intro n
        refine Eventually.of_forall fun s => ?_
        have h := one_sub_exp_neg_mul_le_min (ht1 n) (f s).coe_nonneg
        have hk_eq : k n s = ENNReal.ofReal (1 - Real.exp (-(t n * (f s : ℝ)))) := by
          simp only [k, g]
          rw [expNeg_ofReal_mul_nnreal (t n) (ht0 n).le (f s)]
        rw [hk_eq, ← ofReal_min_one (f s)]
        exact ENNReal.ofReal_le_ofReal h
      have hYfin : ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ ≠ ∞ := ne_of_lt hY
      have hlim : ∀ᵐ s ∂μ, Tendsto (fun n => k n s) atTop (𝓝 0) := by
        refine Eventually.of_forall fun s => ?_
        have hk_eq : ∀ n, k n s = ENNReal.ofReal (1 - Real.exp (-(t n * (f s : ℝ)))) := by
          intro n
          simp only [k, g]
          rw [expNeg_ofReal_mul_nnreal (t n) (ht0 n).le (f s)]
        simp_rw [hk_eq]
        have hreal : Tendsto (fun n => 1 - Real.exp (-(t n * (f s : ℝ)))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => t n * (f s : ℝ)) atTop (𝓝 0) := by
            simpa using htend.mul_const (f s : ℝ)
          have h2 : Tendsto (fun n => Real.exp (-(t n * (f s : ℝ)))) atTop (𝓝 1) := by
            have hneg : Tendsto (fun n => -(t n * (f s : ℝ))) atTop (𝓝 0) := by
              simpa using h1.neg
            have h3 := (Real.continuous_exp.tendsto 0).comp hneg
            simpa [Function.comp_def] using h3
          have hsub : Tendsto (fun n => (1 : ℝ) - Real.exp (-(t n * (f s : ℝ)))) atTop (𝓝 (1 - 1)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub h2
          simpa using hsub
        have hcont := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
        simpa [Function.comp_def] using hcont
      have hlint := tendsto_lintegral_of_dominated_convergence
        (F := k) (f := fun _ => (0 : ℝ≥0∞)) (μ := μ) (bound := fun s => min (f s : ℝ≥0∞) 1)
        hkmeas hbound hYfin hlim
      simpa [H] using hlint
    · have hYtop : Yμ = ∞ := top_unique (le_of_not_gt hY)
      rw [ite_eq_right hY]
      have hconst : ∀ n, H n μ = ∞ := by
        intro n
        let c : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(t n)))
        have hcpos : 0 < c := by
          have : 0 < 1 - Real.exp (-(t n)) := by
            have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ht0 n))
            linarith
          exact ENNReal.ofReal_pos.mpr this
        have hle : ∀ s, c * min (f s : ℝ≥0∞) 1 ≤ k n s := by
          intro s
          have h := mul_one_sub_exp_neg_le (ht0 n) (f s).coe_nonneg
          have hk_eq : k n s = ENNReal.ofReal (1 - Real.exp (-(t n * (f s : ℝ)))) := by
            simp only [k, g]
            rw [expNeg_ofReal_mul_nnreal (t n) (ht0 n).le (f s)]
          rw [hk_eq, ← ofReal_min_one (f s), ← ENNReal.ofReal_mul (by
            have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ht0 n))
            linarith)]
          exact ENNReal.ofReal_le_ofReal h
        have hge : c * Yμ ≤ H n μ := by
          calc c * Yμ = c * (∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ) := rfl
            _ = ∫⁻ s, c * min (f s : ℝ≥0∞) 1 ∂μ := by
                rw [lintegral_const_mul (f := fun s : S => min (f s : ℝ≥0∞) (1 : ℝ≥0∞)) c hminmeas]
            _ ≤ ∫⁻ s, k n s ∂μ := lintegral_mono hle
            _ = H n μ := rfl
        rw [hYtop, ENNReal.mul_top hcpos.ne'] at hge
        exact top_unique hge
      simp only [hconst]
      exact tendsto_const_nhds
  have hgs_lim : ∀ᵐ ω ∂P, Tendsto (fun n => gs n ω) atTop (𝓝 (Glim ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hH := hH_lim (η ω)
    by_cases hY : Y ω < ∞
    · have h1 : Tendsto (fun n => H n (η ω)) atTop (𝓝 0) := by
        simpa [Y, hY] using hH
      have h2 : Tendsto (fun n => ENNReal.expNeg (H n (η ω))) atTop (𝓝 1) := by
        rw [← expNeg_zero, ENNReal.tendsto_expNeg_iff]
        exact h1
      simpa [gs, Glim, hY] using h2
    · have h1 : Tendsto (fun n => H n (η ω)) atTop (𝓝 ∞) := by
        simpa [Y, hY] using hH
      have h2 : Tendsto (fun n => ENNReal.expNeg (H n (η ω))) atTop (𝓝 0) := by
        rw [← expNeg_top, ENNReal.tendsto_expNeg_iff]
        exact h1
      simpa [gs, Glim, hY] using h2
  have hbound1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hgs_condExp : ∀ n, P[gs n | MeasurableSpace.comap η inferInstance] =ᵐ[P] gs n := by
    intro n
    have hmeas : Measurable[MeasurableSpace.comap η inferInstance] (gs n) := by
      change Measurable[MeasurableSpace.comap η inferInstance] (fun ω => ENNReal.expNeg (H n (η ω)))
      exact (measurable_expNeg.comp (hHmeas n)).comp (comap_measurable η)
    have hstrong : StronglyMeasurable[MeasurableSpace.comap η inferInstance] (gs n) :=
      hmeas.stronglyMeasurable
    rw [condExp_of_stronglyMeasurable hm hstrong (hgs_int n)]
  have hfg : ∀ n, P[fs n | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      P[gs n | MeasurableSpace.comap η inferInstance] := by
    intro n
    exact (hcond n).trans (hgs_condExp n).symm
  have hlim := tendsto_condExp_unique (m := MeasurableSpace.comap η inferInstance) (μ := P)
    fs gs Flim Glim hfs_int hgs_int hfs_lim hgs_lim
    (fun _ => 1) hbound1 (fun _ => 1) hbound1
    (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]; exact expNeg_le_one _)
    (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]; exact expNeg_le_one _)
    hfg
  have hGlim_strong : StronglyMeasurable[MeasurableSpace.comap η inferInstance] Glim := by
    have hB : MeasurableSet[MeasurableSpace.comap η inferInstance] {ω | Y ω < ∞} := by
      have hset : MeasurableSet {μ : Measure S | ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ < ∞} :=
        measurableSet_lt (Measure.measurable_lintegral hminmeas) measurable_const
      exact hset.preimage (comap_measurable η)
    have hfun : Glim = {ω | Y ω < ∞}.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ω ∈ {ω | Y ω < ∞}
      · rw [Set.indicator_of_mem h]
        have h' : Y ω < ∞ := h
        change (if Y ω < ∞ then (1 : ℝ) else 0) = 1
        rw [ite_eq_left h']
      · rw [Set.indicator_of_notMem h]
        have h' : ¬ Y ω < ∞ := h
        change (if Y ω < ∞ then (1 : ℝ) else 0) = 0
        rw [ite_eq_right h']
    rw [hfun]
    exact (stronglyMeasurable_const.indicator hB)
  have hGlim_amb_meas : Measurable Glim :=
    Measurable.ite (measurableSet_lt hYmeas measurable_const) measurable_const measurable_const
  have hGlim_int : Integrable Glim P :=
    Integrable.of_bound hGlim_amb_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      by_cases h : Y ω < ∞ <;> simp [Glim, h])
  have hGlim_condExp : P[Glim | MeasurableSpace.comap η inferInstance] =ᵐ[P] Glim := by
    rw [condExp_of_stronglyMeasurable hm hGlim_strong hGlim_int]
  have hFlim_condExp : P[Flim | MeasurableSpace.comap η inferInstance] =ᵐ[P] Glim :=
    hlim.trans hGlim_condExp
  let A : Set Ω := {ω | X ω < ∞}
  let B : Set Ω := {ω | Y ω < ∞}
  have hAmeas : MeasurableSet A := measurableSet_lt hXmeas measurable_const
  have hBmeas : MeasurableSet[MeasurableSpace.comap η inferInstance] B := by
    have hset : MeasurableSet {μ : Measure S | ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂μ < ∞} :=
      measurableSet_lt (Measure.measurable_lintegral hminmeas) measurable_const
    exact hset.preimage (comap_measurable η)
  have hFlim_ind : Flim = A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      have h' : X ω < ∞ := h
      change (if X ω < ∞ then (1 : ℝ) else 0) = 1
      rw [ite_eq_left h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ X ω < ∞ := h
      change (if X ω < ∞ then (1 : ℝ) else 0) = 0
      rw [ite_eq_right h']
  have hGlim_ind : Glim = B.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h]
      have h' : Y ω < ∞ := h
      change (if Y ω < ∞ then (1 : ℝ) else 0) = 1
      rw [ite_eq_left h']
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ Y ω < ∞ := h
      change (if Y ω < ∞ then (1 : ℝ) else 0) = 0
      rw [ite_eq_right h']
  have hFlim_meas : Measurable Flim :=
    Measurable.ite (measurableSet_lt hXmeas measurable_const) measurable_const measurable_const
  have hFlim_int : Integrable Flim P :=
    Integrable.of_bound hFlim_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      by_cases h : X ω < ∞ <;> simp [Flim, h])
  have hInt : ∀ C : Set Ω, MeasurableSet[MeasurableSpace.comap η inferInstance] C →
      ∫ ω in C, Flim ω ∂P = ∫ ω in C, Glim ω ∂P := by
    intro C hC
    rw [← setIntegral_condExp hm hFlim_int hC]
    exact setIntegral_congr_ae (hm C hC) (hFlim_condExp.mono fun _ hx _ => hx)
  have hB_le : P (B \ A) = 0 := by
    have h1 := hInt B hBmeas
    rw [hFlim_ind, hGlim_ind] at h1
    have hAint : ∫ ω in B, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = P.real (A ∩ B) := by
      rw [integral_indicator hAmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      congr 1
      rw [Measure.restrict_apply hAmeas, Set.inter_comm]
    have hBint : ∫ ω in B, B.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = P.real B := by
      rw [integral_indicator (hm B hBmeas), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      congr 1
      rw [Measure.restrict_apply (hm B hBmeas), Set.inter_self]
    rw [hAint, hBint] at h1
    have hdiff : P.real (B \ A) = 0 := by
      have hBA : P.real (B ∩ A) = P.real B := by rwa [Set.inter_comm]
      have hsplit := measureReal_inter_add_sdiff (μ := P) (s := B) (t := A) hAmeas
      linarith
    exact (measureReal_eq_zero_iff (by finiteness : P (B \ A) ≠ ∞)).mp hdiff
  have hA_le : P (A \ B) = 0 := by
    have hCmeas : MeasurableSet[MeasurableSpace.comap η inferInstance] Bᶜ := hBmeas.compl
    have h1 := hInt Bᶜ hCmeas
    rw [hFlim_ind, hGlim_ind] at h1
    have hAint : ∫ ω in Bᶜ, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = P.real (A \ B) := by
      rw [integral_indicator hAmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      congr 1
      rw [Measure.restrict_apply hAmeas, Set.sdiff_eq, Set.inter_comm]
    have hBint : ∫ ω in Bᶜ, B.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = 0 := by
      rw [integral_indicator (hm B hBmeas), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rw [Measure.restrict_apply (hm B hBmeas), Set.inter_comm, Set.compl_inter_self, measure_empty]
      simp
    rw [hAint, hBint] at h1
    have hzero : P.real (A \ B) = 0 := h1
    exact (measureReal_eq_zero_iff (by finiteness : P (A \ B) ≠ ∞)).mp hzero
  have hnull : P ((B \ A) ∪ (A \ B)) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨hB_le, hA_le⟩
  have hae : ∀ᵐ ω ∂P, (ω ∈ A ↔ ω ∈ B) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with ω hω
    simp only [Set.mem_union, Set.mem_sdiff, not_or] at hω
    constructor
    · intro hA; by_contra hB; exact hω.2 ⟨hA, hB⟩
    · intro hB; by_contra hA; exact hω.1 ⟨hB, hA⟩
  simpa [A, B, X, Y] using hae

/-- For a Cox process, a measurable property of the process holds almost surely iff it holds
almost surely under the Poisson kernel, conditionally on the directing measure. -/
private lemma ae_iff_poissonKernel_of_isCoxProcess {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {p : Measure S → Prop} (hp : MeasurableSet {x : Measure S | p x}) :
    (∀ᵐ ω ∂P, p (ξ ω)) ↔ ∀ᵐ μ ∂(P.map η), ∀ᵐ x ∂(poissonKernel S μ), p x := by
  classical
  have hmarkov : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have : IsFiniteKernel (poissonKernel S) :=
    ⟨⟨1, ENNReal.one_lt_top, fun a => by
      have : IsProbabilityMeasure (poissonKernel S a) := hmarkov.isProbabilityMeasure a
      simp⟩⟩
  have hcd : HasCondDistrib ξ η (poissonKernel S) P := hξ.hasCondDistrib
  have hp' : Measurable (fun z : Measure S × Measure S => p z.2) :=
    measurableSet_setOfPred.mp (hp.preimage measurable_snd)
  have h1 : (∀ᵐ ω ∂P, p (ξ ω)) ↔
      ∀ᵐ z ∂((P.map η) ⊗ₘ poissonKernel S), p z.2 := by
    simpa using (ProbabilityTheory.HasLaw.ae_iff hcd hp')
  rw [h1]
  exact Measure.ae_compProd_iff (hp.preimage measurable_snd)

/-- Under the Poisson kernel with boundedly finite intensity `μ`, the identity measure is almost
surely simple iff `μ` has no singleton atoms. -/
private lemma poissonKernel_isSimplePointMeasure_iff [StandardBorelSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    (∀ᵐ x ∂(poissonKernel S μ), x.IsSimplePointMeasure) ↔ NullSingletonClass μ := by
  classical
  have hmarkov : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have : IsProbabilityMeasure (poissonKernel S μ) := hmarkov.isProbabilityMeasure μ
  have hproc : IsPoissonProcess (fun x : Measure S => x) μ (poissonKernel S μ) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  constructor
  · intro hs
    by_contra hns
    have hExists : ∃ s, μ {s} ≠ 0 := by
      by_contra h
      apply hns
      refine ⟨fun s => ?_⟩
      exact not_not.mp (fun hs0 => h ⟨s, hs0⟩)
    obtain ⟨s, hs0⟩ := hExists
    have hpos : 0 < μ {s} := pos_iff_ne_zero.mpr hs0
    have hfin : μ {s} < ∞ := hμ.measure_lt_top_of_isBounded Bornology.isBounded_singleton
    have hlaw := hproc.hasLaw_apply {s} (measurableSet_singleton s) hfin.ne
    have hset_meas : MeasurableSet {y : ℝ≥0∞ | 2 ≤ y} :=
      measurableSet_le measurable_const measurable_id
    have h1 := hlaw.measure_eq (p := fun y : ℝ≥0∞ => 2 ≤ y) hset_meas
    have hpos2 : 0 < poissonKernel S μ {x : Measure S | 2 ≤ x {s}} := by
      rw [h1, Measure.map_apply (measurable_of_countable _) hset_meas]
      have hpre : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {y : ℝ≥0∞ | 2 ≤ y} = {k : ℕ | 2 ≤ k} := by
        ext k
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact Nat.cast_le
      rw [hpre]
      have hrpos : 0 < (μ {s}).toNNReal := ENNReal.toNNReal_pos hs0 hfin.ne
      have h2pos : 0 < poissonMeasure (μ {s}).toNNReal {2} := by
        rw [poissonMeasure_singleton]
        apply ENNReal.ofReal_pos.mpr
        have hexp : 0 < Real.exp (-((μ {s}).toNNReal : ℝ)) := Real.exp_pos _
        positivity
      have hsub : ({2} : Set ℕ) ⊆ {k : ℕ | 2 ≤ k} := by
        intro k hk
        simp only [Set.mem_singleton_iff] at hk
        subst hk
        simp
      exact lt_of_lt_of_le h2pos (measure_mono hsub)
    have hsubset : {x : Measure S | 2 ≤ x {s}} ⊆ {x : Measure S | ¬ x.IsSimplePointMeasure} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      intro hsimp
      rcases hsimp.2 s with h0 | h1
      · rw [h0] at hx; norm_num at hx
      · rw [h1] at hx; norm_num at hx
    have hnot : ¬ ∀ᵐ x ∂(poissonKernel S μ), x.IsSimplePointMeasure := by
      intro h
      rw [ae_iff] at h
      exact (ne_of_gt (lt_of_lt_of_le hpos2 (measure_mono hsubset))) h
    exact hnot hs
  · intro hns
    have hpt : IsPointProcess (fun x : Measure S => x) (poissonKernel S μ) :=
      Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hproc
    have := localizedSpace_unit
    let f : S → S × Unit := fun s ↦ (s, ())
    have hf : MeasurableEmbedding f := by
      refine ⟨fun a b h ↦ congrArg Prod.fst h, by fun_prop, fun {A} hA ↦ ?_⟩
      have hA' : f '' A = Prod.fst ⁻¹' A := by ext ⟨s, u⟩; simp [f]
      exact hA' ▸ measurable_fst hA
    have hfib (s : S) : f ⁻¹' ({s} ×ˢ Set.univ) = {s} := by ext; simp [f]
    have : (μ.map f).IsBoundedlyFinite := by
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B _ hBb
      rw [hf.map_apply]
      exact hμ.measure_lt_top_of_isBounded (hBb.image_fst.subset fun s hs ↦ ⟨(s, ()), hs, rfl⟩)
    have hall := ae_forall_fibre_le_one (isPoissonProcess_map hf hproc)
      fun s ↦ by rw [hf.map_apply, hfib]; exact measure_singleton s
    filter_upwards [hall, hpt.ae_isPointMeasure] with x hx hxpt
    refine ⟨hxpt, fun s => ?_⟩
    have hle1 : x {s} ≤ 1 := by simpa only [hf.map_apply, hfib] using hx s
    obtain ⟨k, hk⟩ := hxpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    rw [hk] at hle1 ⊢
    have hk1 : k ≤ 1 := by exact_mod_cast hle1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with h | h <;> simp [h]

/-- [kallenberg2021], Lemma 15.6 (i): a Cox process is almost surely simple iff its directing
measure is almost surely diffuse. -/
theorem ae_isSimplePointMeasure_iff_of_isCoxProcess [StandardBorelSpace S]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) :
    (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ↔ ∀ᵐ ω ∂P, NullSingletonClass (η ω) := by
  have hpS : MeasurableSet {x : Measure S | x.IsSimplePointMeasure} :=
    measurableSet_isSimplePointMeasure
  have hpD : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ NullSingletonClass μ} :=
    measurableSet_isBoundedlyFinite_and_nullSingletonClass
  have h1 : (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ↔
      ∀ᵐ μ ∂(P.map η), ∀ᵐ x ∂(poissonKernel S μ), x.IsSimplePointMeasure :=
    ae_iff_poissonKernel_of_isCoxProcess hξ hpS
  have h2 : (∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite ∧ NullSingletonClass (η ω)) ↔
      ∀ᵐ μ ∂(P.map η), μ.IsBoundedlyFinite ∧ NullSingletonClass μ :=
    (ae_map_iff hξ.directing.measurable.aemeasurable hpD).symm
  have hQbf : ∀ᵐ μ ∂(P.map η), μ.IsBoundedlyFinite := by
    exact (ae_map_iff hξ.directing.measurable.aemeasurable
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S))).mpr
      hξ.directing.ae_isBoundedlyFinite
  have h3 : (∀ᵐ μ ∂(P.map η), ∀ᵐ x ∂(poissonKernel S μ), x.IsSimplePointMeasure) ↔
      ∀ᵐ μ ∂(P.map η), NullSingletonClass μ := by
    have heq : ∀ᵐ μ ∂(P.map η),
        ((∀ᵐ x ∂(poissonKernel S μ), x.IsSimplePointMeasure) ↔ NullSingletonClass μ) :=
      hQbf.mono fun μ hμ => poissonKernel_isSimplePointMeasure_iff hμ
    constructor
    · intro h
      filter_upwards [h, heq] with μ hP hiff
      exact hiff.mp hP
    · intro h
      filter_upwards [h, heq] with μ hR hiff
      exact hiff.mpr hR
  have hQ : (∀ᵐ μ ∂(P.map η), NullSingletonClass μ) ↔
      ∀ᵐ μ ∂(P.map η), μ.IsBoundedlyFinite ∧ NullSingletonClass μ := by
    constructor
    · intro h
      filter_upwards [h, hQbf] with μ hns hbf
      exact ⟨hbf, hns⟩
    · intro h
      filter_upwards [h] with μ h
      exact h.2
  have h4 : (∀ᵐ ω ∂P, NullSingletonClass (η ω)) ↔
      ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite ∧ NullSingletonClass (η ω) := by
    constructor
    · intro h
      filter_upwards [h, hξ.directing.ae_isBoundedlyFinite] with ω hns hbf
      exact ⟨hbf, hns⟩
    · intro h
      filter_upwards [h] with ω h
      exact h.2
  exact h1.trans (h3.trans (hQ.trans (h2.symm.trans h4.symm)))

end Kallenberg.Internal.PointProcesses
