/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.SincBounds

/-! # Tightness of compensated Poisson integrals and integrability of the intensity

`lintegral_lt_top_of_isTightMeasureSet_symmetrizedLaw_compensatedJumpSum`: [kallenberg2021],
Proposition 16.4, from (i) to (ii). If the symmetrized laws of the compensated sums of the jumps
larger than `r` are tight as `r → 0`, then `|x|² ∧ 1` is integrable for the intensity up to every
time. The proof compares `|x|² ∧ 1` with averages of `1 - cos`, which are given by the
characteristic functions of the symmetrized laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses

universe v

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

private lemma charFun_symmetrizedLaw {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (symmetrizedLaw μ) u = charFun μ u * charFun μ (-u) := by
  rw [charFun_apply, charFun_apply, charFun_apply]
  unfold symmetrizedLaw
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2 :=
    measurable_fst.sub measurable_snd
  rw [integral_map hsub.aemeasurable (by fun_prop)]
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      cexp (⟪p.1 - p.2, u⟫ * I)) =
      fun p ↦ cexp (⟪p.1, u⟫ * I) * cexp (⟪p.2, -u⟫ * I) := by
    funext p
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left, inner_neg_right]
    push_cast
    ring
  rw [hfun]
  exact integral_prod_mul (fun x => cexp (⟪x, u⟫ * I)) (fun y => cexp (⟪y, -u⟫ * I))

private lemma charFun_compensated_integral {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {d : ℕ} {η : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hη : IsPoissonProcess η μ P) {A : Set S} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) {f : S → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (m : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ (∫ x in A, f x ∂η ω) - m) u =
      cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂μ - ((⟪u, m⟫ : ℝ) : ℂ) * I) := by
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in A, f x ∂η ω
  have hsupp := Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hA hμA hf
  have hXm : AEMeasurable X P := (hsupp u).1
  have hYm : AEMeasurable (fun ω ↦ X ω - m) P := hXm.sub_const m
  rw [charFun_apply]
  rw [integral_map hYm (by fun_prop)]
  have hstep : (fun ω ↦ cexp (⟪X ω - m, u⟫ * I)) =
      fun ω ↦ cexp (-(((⟪u, m⟫ : ℝ) : ℂ) * I)) * cexp (⟪u, X ω⟫ * I) := by
    funext ω
    rw [← Complex.exp_add]
    congr 1
    have hinner : ⟪X ω - m, u⟫ = ⟪u, X ω⟫ - ⟪u, m⟫ := by
      rw [inner_sub_left, real_inner_comm (X ω) u, real_inner_comm m u]
    rw [hinner]
    push_cast
    ring
  rw [hstep, integral_const_mul]
  have hmain : ∫ ω, cexp (⟪u, X ω⟫ * I) ∂P =
      cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂μ) := (hsupp u).2.2
  rw [hmain, ← Complex.exp_add]
  congr 1
  ring

private lemma charFun_symmetrizedLaw_compensated {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {d : ℕ} {η : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hη : IsPoissonProcess η μ P) {A : Set S} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) {f : S → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (m : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (symmetrizedLaw (P.map fun ω ↦ (∫ x in A, f x ∂η ω) - m)) u =
      cexp (((-(2 * (∫ x in A, (1 - Real.cos (⟪u, f x⟫)) ∂μ)) : ℝ) : ℂ)) := by
  rw [charFun_symmetrizedLaw]
  rw [charFun_compensated_integral hη hA hμA hf m u,
    charFun_compensated_integral hη hA hμA hf m (-u)]
  rw [← Complex.exp_add]
  congr 1
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hμA⟩
  have hinner_neg : ∀ x : S, ⟪-u, f x⟫ = -⟪u, f x⟫ := fun x => by
    simp [inner_neg_left]
  have ha_meas : Measurable fun x : S ↦ ⟪u, f x⟫ :=
    ((continuous_const.inner continuous_id).measurable).comp hf
  have hg1_meas : Measurable fun x : S ↦ cexp ((⟪u, f x⟫ : ℝ) * I) - 1 := by
    exact ((Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ha_meas).mul measurable_const))).sub
        measurable_const
  have hg2_meas : Measurable fun x : S ↦ cexp ((⟪-u, f x⟫ : ℝ) * I) - 1 := by
    have hnegmeas : Measurable fun x : S ↦ ⟪-u, f x⟫ :=
      ((continuous_const.inner continuous_id).measurable).comp hf
    exact ((Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hnegmeas).mul measurable_const))).sub
        measurable_const
  have hg1_int : Integrable (fun x : S ↦ cexp ((⟪u, f x⟫ : ℝ) * I) - 1) (μ.restrict A) := by
    refine Integrable.of_bound hg1_meas.aestronglyMeasurable 2 ?_
    filter_upwards with x
    have h1 : ‖cexp ((⟪u, f x⟫ : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (⟪u, f x⟫)
    calc ‖cexp ((⟪u, f x⟫ : ℝ) * I) - 1‖ ≤
        ‖cexp ((⟪u, f x⟫ : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, norm_one]; norm_num
  have hg2_int : Integrable (fun x : S ↦ cexp ((⟪-u, f x⟫ : ℝ) * I) - 1) (μ.restrict A) := by
    refine Integrable.of_bound hg2_meas.aestronglyMeasurable 2 ?_
    filter_upwards with x
    have h1 : ‖cexp ((⟪-u, f x⟫ : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (⟪-u, f x⟫)
    calc ‖cexp ((⟪-u, f x⟫ : ℝ) * I) - 1‖ ≤
        ‖cexp ((⟪-u, f x⟫ : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, norm_one]; norm_num
  have hsum : (∫ x in A, (cexp ((⟪u, f x⟫ : ℝ) * I) - 1) ∂μ) +
        (∫ x in A, (cexp ((⟪-u, f x⟫ : ℝ) * I) - 1) ∂μ) =
      (((-(2 * (∫ x in A, (1 - Real.cos (⟪u, f x⟫)) ∂μ))) : ℝ) : ℂ) := by
    rw [← integral_add hg1_int hg2_int]
    have hpt : ∀ x : S, (cexp ((⟪u, f x⟫ : ℝ) * I) - 1) +
        (cexp ((⟪-u, f x⟫ : ℝ) * I) - 1) =
        (((2 * (Real.cos (⟪u, f x⟫) - 1)) : ℝ) : ℂ) := by
      intro x
      rw [hinner_neg x]
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      push_cast
      ring
    rw [integral_congr_ae (ae_of_all _ hpt)]
    have hio : (∫ x in A, ((2 * (Real.cos (⟪u, f x⟫) - 1) : ℝ) : ℂ) ∂μ) =
        ↑(∫ x in A, 2 * (Real.cos (⟪u, f x⟫) - 1) ∂μ) :=
      integral_ofReal (μ := μ.restrict A) (𝕜 := ℂ)
        (f := fun x : S => 2 * (Real.cos (⟪u, f x⟫) - 1))
    rw [hio]
    congr 1
    have hcos_meas : Measurable fun x : S ↦ Real.cos (⟪u, f x⟫) :=
      Real.continuous_cos.measurable.comp ha_meas
    have hcos_int : IntegrableOn (fun x : S ↦ Real.cos (⟪u, f x⟫)) A μ := by
      refine Integrable.of_bound hcos_meas.aestronglyMeasurable 1 ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (⟪u, f x⟫)
    have hconst_int : IntegrableOn (fun _ : S ↦ (1 : ℝ)) A μ := integrable_const _
    have hsub_int : IntegrableOn (fun x : S ↦ (1 : ℝ) - Real.cos (⟪u, f x⟫)) A μ :=
      hconst_int.sub hcos_int
    have hcal : (fun x : S ↦ (2 * (Real.cos (⟪u, f x⟫) - 1))) =
        fun x ↦ (-2) * (1 - Real.cos (⟪u, f x⟫)) := by
      funext x; ring
    rw [hcal, integral_const_mul]
    ring
  have hE : (∫ x in A, (cexp ((⟪u, f x⟫ : ℝ) * I) - 1) ∂μ - ((⟪u, m⟫ : ℝ) : ℂ) * I) +
        (∫ x in A, (cexp ((⟪-u, f x⟫ : ℝ) * I) - 1) ∂μ - ((⟪-u, m⟫ : ℝ) : ℂ) * I) =
      (∫ x in A, (cexp ((⟪u, f x⟫ : ℝ) * I) - 1) ∂μ) +
        (∫ x in A, (cexp ((⟪-u, f x⟫ : ℝ) * I) - 1) ∂μ) := by
    have hnegm : ⟪-u, m⟫ = -⟪u, m⟫ := by simp [inner_neg_left]
    rw [hnegm]
    push_cast
    ring
  rw [hE, hsum]

private lemma intervalIntegral_one_sub_cos_mul (δ x : ℝ) :
    ∫ s in (0:ℝ)..δ, (1 - Real.cos (s * x)) = δ * (1 - Real.sinc (δ * x)) := by
  by_cases hx : x = 0
  · subst x
    simp [Real.sinc_zero]
  · have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t - Real.sin (t * x) / x)
        (1 - Real.cos (s * x)) s := by
      intro s
      have hinner : HasDerivAt (fun t : ℝ => t * x) x s := by
        simpa using (hasDerivAt_id s).mul_const x
      have hcomp := (Real.hasDerivAt_sin (s * x)).comp s hinner
      change HasDerivAt (fun t : ℝ => Real.sin (t * x)) (Real.cos (s * x) * x) s at hcomp
      have hquot : HasDerivAt (fun t : ℝ => Real.sin (t * x) / x) (Real.cos (s * x)) s := by
        have h1 := hcomp.div_const x
        have heq : Real.cos (s * x) * x / x = Real.cos (s * x) := by field_simp
        simpa only [heq] using h1
      have h := (hasDerivAt_id s).sub hquot
      change HasDerivAt (fun t : ℝ => t - Real.sin (t * x) / x) (1 - Real.cos (s * x)) s at h
      exact h
    have hint : IntervalIntegrable (fun s : ℝ => 1 - Real.cos (s * x)) volume 0 δ := by
      exact (continuous_const.sub (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 δ
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t - Real.sin (t * x) / x)
      (f' := fun s : ℝ => 1 - Real.cos (s * x))
      (fun s _ => hderiv s) hint
    rw [hFTC]
    change (δ - Real.sin (δ * x) / x) - (0 - Real.sin (0 * x) / x) =
      δ * (1 - Real.sinc (δ * x))
    simp only [zero_mul, Real.sin_zero, zero_div, sub_zero]
    by_cases hδ : δ = 0
    · subst δ; simp [Real.sinc_zero]
    · have hδx : δ * x ≠ 0 := mul_ne_zero hδ hx
      rw [Real.sinc_of_ne_zero hδx]
      field_simp [hx, hδ]

private lemma average_one_sub_cos_le {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {t : ℝ≥0} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hμ : μ.IsBoundedlyFinite) (i : Fin d)
    {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpoint : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ∫ p in {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖},
        (1 - Real.cos (s * (p.2.val.ofLp i))) ∂μ ≤ C) :
    ∫ p in {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖},
        min ((p.2.val.ofLp i) ^ 2) 1 ∂μ ≤ (32 / δ ^ 2) * C := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set (ℝ≥0 × JumpVector E) := {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖}
  have hAmeas : MeasurableSet A := by
    have hEq : A = jumpShell E r t ∪ largeJumps E t :=
      (jumpShell_union_largeJumps E hr1 t).symm
    rw [hEq]
    exact (measurableSet_jumpShell E r t).union (measurableSet_largeJumps E t)
  have hμA : μ A ≠ ∞ := by
    have hbdd : Bornology.IsBounded A := by
      rw [show A = jumpShell E r t ∪ largeJumps E t from (jumpShell_union_largeJumps E hr1 t).symm]
      exact isBounded_jumpShell_union_largeJumps E hr t
    exact (hμ.measure_lt_top_of_isBounded hbdd).ne
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hμA⟩
  let x : (ℝ≥0 × JumpVector E) → ℝ := fun p => p.2.val.ofLp i
  have hx_meas : Measurable x := by
    have hproj : Measurable fun y : E => y.ofLp i :=
      (EuclideanSpace.proj i).continuous.measurable
    exact hproj.comp (JumpVector.measurable_val.comp measurable_snd)
  let g : ℝ → ℝ := fun s => ∫ p in A, (1 - Real.cos (s * x p)) ∂μ
  have hcont_g : Continuous g := by
    refine continuous_of_dominated (μ := μ.restrict A)
      (F := fun s p => 1 - Real.cos (s * x p)) (bound := fun _ => (2 : ℝ)) ?_ ?_ ?_ ?_
    · intro s
      exact (measurable_const.sub
        (Real.continuous_cos.measurable.comp (hx_meas.const_mul s))).aestronglyMeasurable
    · intro s
      filter_upwards with p
      have hc : |Real.cos (s * x p)| ≤ 1 := Real.abs_cos_le_one (s * x p)
      have hb : |1 - Real.cos (s * x p)| ≤ 2 := by
        have := abs_sub (1 : ℝ) (Real.cos (s * x p))
        have h1 : |(1 : ℝ)| = 1 := by simp
        have : |1 - Real.cos (s * x p)| ≤ |(1 : ℝ)| + |Real.cos (s * x p)| := abs_sub _ _
        rw [h1] at this
        linarith
      simpa [Real.norm_eq_abs] using hb
    · exact integrable_const 2
    · filter_upwards with p
      exact continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hg_int : IntervalIntegrable g volume 0 δ := hcont_g.intervalIntegrable 0 δ
  have hmono : ∫ s in (0 : ℝ)..δ, g s ≤ ∫ s in (0 : ℝ)..δ, C := by
    refine intervalIntegral.integral_mono_on hδ0.le hg_int intervalIntegrable_const ?_
    intro s hs
    exact hpoint s hs
  rw [intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  -- Fubini
  let B : Set ℝ := Set.Ioc (0 : ℝ) δ
  let F : ℝ × (ℝ≥0 × JumpVector E) → ℝ := fun z => 1 - Real.cos (z.1 * x z.2)
  have hF_meas : Measurable F := by
    have hcomp : Measurable fun z : ℝ × (ℝ≥0 × JumpVector E) => z.1 * x z.2 :=
      measurable_fst.mul (hx_meas.comp measurable_snd)
    exact measurable_const.sub (Real.continuous_cos.measurable.comp hcomp)
  have hBfin : IsFiniteMeasure (volume.restrict B) := by
    constructor
    rw [Measure.restrict_apply_univ]
    have : volume B = ENNReal.ofReal δ := by
      rw [Real.volume_Ioc]
      simp
    rw [this]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure (volume.restrict B) := hBfin
  have hF_int : Integrable F ((volume.restrict B).prod (μ.restrict A)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 2 ?_
    filter_upwards with z
    have h := Real.abs_cos_le_one (z.1 * x z.2)
    have hb : |1 - Real.cos (z.1 * x z.2)| ≤ 2 := by
      have h1 : |(1 : ℝ)| = 1 := by simp
      have := abs_sub (1 : ℝ) (Real.cos (z.1 * x z.2))
      linarith
    simpa [F, Real.norm_eq_abs] using hb
  have hprod := integral_prod (μ := volume.restrict B) (ν := μ.restrict A) F hF_int
  have hsymm := integral_prod_symm (μ := volume.restrict B) (ν := μ.restrict A) F hF_int
  have hFubini : (∫ s in (0 : ℝ)..δ, g s) =
      ∫ p in A, (δ * (1 - Real.sinc (δ * x p))) ∂μ := by
    rw [intervalIntegral.integral_of_le hδ0.le]
    have hleft : ∫ s in B, g s = ∫ s in B, ∫ p in A, F (s, p) ∂μ ∂volume := rfl
    rw [hleft]
    have hstep := (hprod.symm.trans hsymm)
    -- hstep : (∫ s, ∫ p, F (s,p)) = ∫ p, ∫ s, F (s,p)
    rw [hstep]
    congr 1
    funext p
    rw [← intervalIntegral.integral_of_le hδ0.le]
    change ∫ s in (0 : ℝ)..δ, (1 - Real.cos (s * x p)) = δ * (1 - Real.sinc (δ * x p))
    exact intervalIntegral_one_sub_cos_mul δ (x p)
  rw [hFubini] at hmono
  have hconst_int : IntegrableOn (fun p : ℝ≥0 × JumpVector E =>
      δ * (1 - Real.sinc (δ * x p))) A μ := by
    refine Integrable.of_bound ?_ (2 * |δ|) ?_
    · have hsinc : Measurable fun p : ℝ≥0 × JumpVector E => 1 - Real.sinc (δ * x p) :=
        measurable_const.sub (Real.continuous_sinc.measurable.comp
          (measurable_const.mul hx_meas))
      exact (measurable_const.mul hsinc).aestronglyMeasurable
    · filter_upwards with p
      have h1 : |1 - Real.sinc (δ * x p)| ≤ 2 := by
        have hs := Real.abs_sinc_le_one (δ * x p)
        have h2 : |(1 : ℝ)| = 1 := by simp
        have := abs_sub (1 : ℝ) (Real.sinc (δ * x p))
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      have hδabs : |δ| = δ := abs_of_nonneg hδ0.le
      rw [hδabs]
      nlinarith [abs_nonneg (1 - Real.sinc (δ * x p))]
  have hsinc_bound : ∫ p in A, (1 - Real.sinc (δ * x p)) ∂μ ≤ C := by
    have h1 : (∫ p in A, δ * (1 - Real.sinc (δ * x p)) ∂μ) =
        δ * ∫ p in A, (1 - Real.sinc (δ * x p)) ∂μ := by
      rw [← integral_const_mul]
    rw [h1] at hmono
    exact (mul_le_mul_iff_of_pos_left hδ0).mp hmono
  -- integrate min bound
  have hminmeas : Measurable fun p : ℝ≥0 × JumpVector E => min ((x p) ^ 2) 1 :=
    (hx_meas.pow_const 2).min measurable_const
  have hmin_int : IntegrableOn (fun p : ℝ≥0 × JumpVector E => min ((x p) ^ 2) 1) A μ := by
    refine Integrable.of_bound hminmeas.aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hpt_int : ∀ p ∈ A, min ((x p) ^ 2) 1 ≤
      (32 / δ ^ 2) * (1 - Real.sinc (δ * x p)) := fun p _ =>
    min_sq_one_le_mul_one_sub_sinc hδ0 hδ1 (x p)
  have hint_sinc : IntegrableOn (fun p : ℝ≥0 × JumpVector E => 1 - Real.sinc (δ * x p)) A μ := by
    refine Integrable.of_bound ?_ 2 ?_
    · have hsinc : Measurable fun p : ℝ≥0 × JumpVector E => 1 - Real.sinc (δ * x p) :=
        measurable_const.sub (Real.continuous_sinc.measurable.comp
          (measurable_const.mul hx_meas))
      exact hsinc.aestronglyMeasurable
    · filter_upwards with p
      have h1 : |1 - Real.sinc (δ * x p)| ≤ 2 := by
        have hs := Real.abs_sinc_le_one (δ * x p)
        have h2 : |(1 : ℝ)| = 1 := by simp
        have := abs_sub (1 : ℝ) (Real.sinc (δ * x p))
        linarith
      simpa [Real.norm_eq_abs] using h1
  have hint_scaled : IntegrableOn
      (fun p : ℝ≥0 × JumpVector E => (32 / δ ^ 2) * (1 - Real.sinc (δ * x p))) A μ :=
    hint_sinc.const_mul (32 / δ ^ 2)
  have hmono2 : ∫ p in A, min ((x p) ^ 2) 1 ∂μ ≤
      ∫ p in A, (32 / δ ^ 2) * (1 - Real.sinc (δ * x p)) ∂μ :=
    setIntegral_mono_on hmin_int hint_scaled hAmeas hpt_int
  have h2 : ∫ p in A, (32 / δ ^ 2) * (1 - Real.sinc (δ * x p)) ∂μ =
      (32 / δ ^ 2) * ∫ p in A, (1 - Real.sinc (δ * x p)) ∂μ := by
    rw [← integral_const_mul]
  rw [h2] at hmono2
  have hfac : 0 ≤ 32 / δ ^ 2 := by positivity
  calc ∫ p in A, min ((x p) ^ 2) 1 ∂μ ≤
      (32 / δ ^ 2) * ∫ p in A, (1 - Real.sinc (δ * x p)) ∂μ := hmono2
    _ ≤ (32 / δ ^ 2) * C := by
      exact mul_le_mul_of_nonneg_left hsinc_bound hfac

private lemma charFun_symmetrizedLaw_compensatedJumpSum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)) u =
      cexp (((-(2 * (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t ∪
          largeJumps (EuclideanSpace ℝ (Fin d)) t,
            (1 - Real.cos (⟪u, p.2.val⟫)) ∂μ)) : ℝ) : ℂ)) := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  let A := jumpShell E r t ∪ largeJumps E t
  let mm : E := ∫ p in jumpShell E r t, p.2.val ∂μ
  have hAmeas : MeasurableSet A := (measurableSet_jumpShell E r t).union (measurableSet_largeJumps E t)
  have hμA : μ A ≠ ∞ :=
    (hμ.measure_lt_top_of_isBounded (isBounded_jumpShell_union_largeJumps E hr t)).ne
  have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hae := ae_compensatedJumpSum_eq_integral_union hη hμ hr t
  have hmap : P.map (fun ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove E r) t) =
      P.map (fun ω ↦ (∫ p in A, p.2.val ∂η ω) - mm) := by
    refine Measure.map_congr ?_
    filter_upwards [hae] with ω hω
    simpa [mm, A] using hω
  rw [hmap]
  exact charFun_symmetrizedLaw_compensated hη hAmeas hμA hf mm u

private lemma tightness_one_sub_cos_bound {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (htight : ∀ t : ℝ≥0, IsTightMeasureSet
      ((fun r : ℝ ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)) '' Set.Ioi 0))
    (t : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ < δ →
        ∫ p in {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖},
          (1 - Real.cos (⟪u, p.2.val⟫)) ∂μ ≤ Real.log 2 / 2 := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  let ν : ℝ → Measure E := fun r ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
    (jumpsAbove E r) t)
  let κ := {r : ℝ // 0 < r}
  let Pν : κ → ProbabilityMeasure E := fun a => ⟨ν a.1, by
    change IsProbabilityMeasure (symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
      (jumpsAbove E a.1) t))
    unfold symmetrizedLaw
    infer_instance⟩
  have hrange : Set.range (fun a : κ => (Pν a : Measure E)) = ν '' Set.Ioi (0 : ℝ) := by
    ext ρ
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr⟩, rfl⟩
  have hT : IsTightMeasureSet (Set.range fun a : κ => (Pν a : Measure E)) := by
    rw [hrange]
    exact htight t
  have heq := (Kallenberg.uniformEquicontinuous_charFun_of_tight Pν hT).equicontinuous 0
  rw [Metric.equicontinuousAt_iff] at heq
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := heq (1 / 2) (by norm_num)
  refine ⟨min (δ₀ / 2) 1, ?_, ?_, ?_⟩
  · exact lt_min (by positivity) zero_lt_one
  · exact min_le_right _ _
  · intro r hr hr1 u hu
    have hdist0 : dist u 0 < δ₀ := by
      rw [dist_zero_right]
      have hu' : ‖u‖ < δ₀ / 2 := lt_of_lt_of_le hu (min_le_left _ _)
      linarith
    let a : κ := ⟨r, hr⟩
    have hd := hδ₀ u hdist0 a
    have hzero : charFun (Pν a : Measure E) 0 = 1 := by
      rw [charFun_zero]
      rw [probReal_univ]
      simp
    have hchar : charFun (Pν a : Measure E) u =
        cexp (((-(2 * (∫ p in {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖},
            (1 - Real.cos (⟪u, p.2.val⟫)) ∂μ)) : ℝ) : ℂ)) := by
      have h := charFun_symmetrizedLaw_compensatedJumpSum hη hμ hr t u
      rw [jumpShell_union_largeJumps E hr1 t] at h
      simpa [Pν, ν, a] using h
    rw [hzero, hchar] at hd
    set I : ℝ := ∫ p in {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖},
      (1 - Real.cos (⟪u, p.2.val⟫)) ∂μ with hIdef
    have h2 : ‖(1 : ℂ) - cexp (((-(2 * I)) : ℝ) : ℂ)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hd
    have h1 : |(1 - cexp (((-(2 * I)) : ℝ) : ℂ)).re| < 1 / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) h2
    have hre : (1 - cexp (((-(2 * I)) : ℝ) : ℂ)).re < 1 / 2 :=
      lt_of_le_of_lt (le_abs_self _) h1
    have hreval : (1 - cexp (((-(2 * I)) : ℝ) : ℂ)).re = 1 - Real.exp (-(2 * I)) := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_re]
    rw [hreval] at hre
    have hexp_gt : (1 : ℝ) / 2 < Real.exp (-(2 * I)) := by linarith
    have hhalf : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalf] at hexp_gt
    have hlt : -Real.log 2 < -(2 * I) := Real.exp_lt_exp.mp hexp_gt
    have hIle : I ≤ Real.log 2 / 2 := by linarith
    exact hIle

private lemma min_norm_sq_one_le_sum_coords {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    min (‖x‖ ^ 2) 1 ≤ (d : ℝ) * ∑ i : Fin d, min ((x.ofLp i) ^ 2) 1 := by
  by_cases hd0 : d = 0
  · subst d
    have hnorm : ‖x‖ = 0 := by
      have hsq : ‖x‖ ^ 2 = 0 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp
      nlinarith [norm_nonneg x]
    simp [hnorm]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
  by_cases hx : ‖x‖ ≤ 1
  · have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hxi : ∀ i, min ((x.ofLp i) ^ 2) 1 = (x.ofLp i) ^ 2 := by
      intro i
      apply min_eq_left
      have hle := PiLp.norm_apply_le x i
      have hle2 : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg (x.ofLp i)) hle 2
        rwa [Real.norm_eq_abs, sq_abs] at hsq
      exact hle2.trans hx2
    rw [min_eq_left hx2, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hxi]
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, (x.ofLp i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · have hxgt : 1 < ‖x‖ := lt_of_not_ge hx
    have hx2gt : 1 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [min_eq_right hx2gt.le]
    by_cases hex : ∃ j : Fin d, 1 ≤ (x.ofLp j) ^ 2
    · obtain ⟨j, hj⟩ := hex
      have hterm : min ((x.ofLp j) ^ 2) 1 = 1 := min_eq_right hj
      have hle_sum : min ((x.ofLp j) ^ 2) 1 ≤ ∑ i : Fin d, min ((x.ofLp i) ^ 2) 1 :=
        Finset.single_le_sum (fun i _ => le_min (sq_nonneg _) zero_le_one) (Finset.mem_univ j)
      have hsum1 : 1 ≤ ∑ i : Fin d, min ((x.ofLp i) ^ 2) 1 := by
        have h := hle_sum
        rw [hterm] at h
        exact h
      nlinarith [hd1, hsum1]
    · push Not at hex
      have hxi : ∀ i, min ((x.ofLp i) ^ 2) 1 = (x.ofLp i) ^ 2 := by
        intro i
        apply min_eq_left
        linarith [hex i]
      have hsum_eq : ∑ i : Fin d, min ((x.ofLp i) ^ 2) 1 = ‖x‖ ^ 2 := by
        simp_rw [hxi]
        rw [EuclideanSpace.real_norm_sq_eq]
      have hsum1 : 1 ≤ ∑ i : Fin d, min ((x.ofLp i) ^ 2) 1 := by linarith
      nlinarith [hd1, hsum1]

/-- [kallenberg2021], Proposition 16.4, (i) implies (ii): if for every time `t` the laws of the
symmetrizations of the compensated jump sums `Y^r_t`, `r > 0`, are tight, then
`∫_0^t ∫ (|x|² ∧ 1) μ(ds dx) < ∞`. -/
theorem lintegral_lt_top_of_isTightMeasureSet_symmetrizedLaw_compensatedJumpSum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (htight : ∀ t : ℝ≥0, IsTightMeasureSet
      ((fun r : ℝ ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)) '' Set.Ioi 0))
    (t : ℝ≥0) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, hδpos, hδ1, hbound⟩ := tightness_one_sub_cos_bound hη hμ htight t
  let δ₀ : ℝ := min (δ / 2) 1
  have hδ₀pos : 0 < δ₀ := lt_min (by positivity) zero_lt_one
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  let C : ℝ := Real.log 2 / 2
  let A : ℝ → Set (ℝ≥0 × JumpVector E) := fun r => {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖}
  have hAmeas : ∀ r, MeasurableSet (A r) := by
    intro r
    have hEq : A r = Set.Ioc 0 t ×ˢ {x : JumpVector E | r < ‖x.val‖} := by
      ext p; simp [A]
    rw [hEq]
    refine measurableSet_Ioc.prod ?_
    have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
      continuous_norm.measurable.comp JumpVector.measurable_val
    exact measurableSet_lt measurable_const hnorm
  have hAfinite : ∀ r, 0 < r → μ (A r) ≠ ∞ := by
    intro r hr
    have hbdd : Bornology.IsBounded (A r) := by
      rw [show A r = Set.Ioc 0 t ×ˢ {x : JumpVector E | r < ‖x.val‖} from by ext p; simp [A]]
      refine (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod ?_
      exact (isBounded_setOf_le_norm hr).subset (fun x hx ↦ by
        change r ≤ ‖x.val‖
        exact le_of_lt hx)
    exact (hμ.measure_lt_top_of_isBounded hbdd).ne
  have hcoord : ∀ r, 0 < r → r ≤ 1 → ∀ i : Fin d,
      ∫ p in A r, min ((p.2.val.ofLp i) ^ 2) 1 ∂μ ≤ (32 / δ₀ ^ 2) * C := by
    intro r hr hr1 i
    refine average_one_sub_cos_le hr hr1 hμ i hδ₀pos hδ₀1 ?_
    intro s hs
    have hnorm : ‖s • (EuclideanSpace.single i (1 : ℝ) : E)‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by
        simp
      rw [hsingle, mul_one]
      have hsle : s ≤ δ₀ := hs.2
      have hle : δ₀ < δ := by
        have h1 : δ₀ ≤ δ / 2 := min_le_left _ _
        linarith
      linarith
    have hq := hbound r hr hr1 (s • (EuclideanSpace.single i (1 : ℝ) : E)) hnorm
    have hinner : ∀ p : ℝ≥0 × JumpVector E,
        ⟪s • (EuclideanSpace.single i (1 : ℝ) : E), p.2.val⟫ = s * (p.2.val.ofLp i) := by
      intro p
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp
    have heq :
        (∫ p in A r, (1 - Real.cos (⟪s • (EuclideanSpace.single i (1 : ℝ) : E), p.2.val⟫)) ∂μ) =
          ∫ p in A r, (1 - Real.cos (s * (p.2.val.ofLp i))) ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hinner p]
    rw [← heq]
    exact hq
  have hsum_coord : ∀ r, 0 < r → r ≤ 1 →
      ∫ p in A r, min (‖p.2.val‖ ^ 2) 1 ∂μ ≤
        (d : ℝ) * ((d : ℝ) * ((32 / δ₀ ^ 2) * C)) := by
    intro r hr hr1
    have hAmeasr := hAmeas r
    have hfin : IsFiniteMeasure (μ.restrict (A r)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (hAfinite r hr)⟩
    let _ : IsFiniteMeasure (μ.restrict (A r)) := hfin
    let x : ℝ≥0 × JumpVector E → E := fun p => p.2.val
    have hx_meas : Measurable x := JumpVector.measurable_val.comp measurable_snd
    have hmin_meas : Measurable fun p : ℝ≥0 × JumpVector E => min (‖x p‖ ^ 2) 1 :=
      ((continuous_norm.measurable.comp hx_meas).pow_const 2).min measurable_const
    have hmin_int : IntegrableOn (fun p : ℝ≥0 × JumpVector E => min (‖x p‖ ^ 2) 1) (A r) μ := by
      refine Integrable.of_bound hmin_meas.aestronglyMeasurable 1 ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
      exact min_le_right _ _
    have hterm_meas : ∀ i : Fin d, Measurable fun p : ℝ≥0 × JumpVector E => min (((x p).ofLp i) ^ 2) 1 := by
      intro i
      have hcoordm : Measurable fun p : ℝ≥0 × JumpVector E => (x p).ofLp i :=
        (EuclideanSpace.proj i).continuous.measurable.comp hx_meas
      exact (hcoordm.pow_const 2).min measurable_const
    have hterm_int : ∀ i : Fin d,
        IntegrableOn (fun p : ℝ≥0 × JumpVector E => min (((x p).ofLp i) ^ 2) 1) (A r) μ := by
      intro i
      refine Integrable.of_bound (hterm_meas i).aestronglyMeasurable 1 ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
      exact min_le_right _ _
    have hsum_int : IntegrableOn
        (fun p : ℝ≥0 × JumpVector E => ∑ i : Fin d, min (((x p).ofLp i) ^ 2) 1) (A r) μ :=
      integrable_finsetSum Finset.univ (fun i _ => hterm_int i)
    have hscaled_int : IntegrableOn
        (fun p : ℝ≥0 × JumpVector E => (d : ℝ) * ∑ i : Fin d, min (((x p).ofLp i) ^ 2) 1) (A r) μ :=
      hsum_int.const_mul (d : ℝ)
    have hpoint : ∀ p ∈ A r, min (‖x p‖ ^ 2) 1 ≤
        (d : ℝ) * ∑ i : Fin d, min (((x p).ofLp i) ^ 2) 1 :=
      fun p _ => min_norm_sq_one_le_sum_coords (x p)
    have hmono := setIntegral_mono_on hmin_int hscaled_int hAmeasr hpoint
    rw [integral_const_mul] at hmono
    have hsumint_eq : ∫ p in A r, (∑ i : Fin d, min (((x p).ofLp i) ^ 2) 1) ∂μ =
        ∑ i : Fin d, ∫ p in A r, min (((x p).ofLp i) ^ 2) 1 ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => hterm_int i)
    rw [hsumint_eq] at hmono
    have hle_sum : ∑ i : Fin d, ∫ p in A r, min (((x p).ofLp i) ^ 2) 1 ∂μ ≤
        ∑ i : Fin d, (32 / δ₀ ^ 2) * C := by
      apply Finset.sum_le_sum
      intro i _
      exact hcoord r hr hr1 i
    have hconst : ∑ i : Fin d, (32 / δ₀ ^ 2) * C = (d : ℝ) * ((32 / δ₀ ^ 2) * C) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    calc ∫ p in A r, min (‖x p‖ ^ 2) 1 ∂μ
        ≤ (d : ℝ) * ∑ i : Fin d, ∫ p in A r, min (((x p).ofLp i) ^ 2) 1 ∂μ := hmono
      _ ≤ (d : ℝ) * ∑ i : Fin d, (32 / δ₀ ^ 2) * C := by
        exact mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg d)
      _ = (d : ℝ) * ((d : ℝ) * ((32 / δ₀ ^ 2) * C)) := by rw [hconst]
  let h : ℝ≥0 × JumpVector E → ℝ≥0∞ := fun p => min (‖p.2.val‖ₑ ^ 2) 1
  have hh_meas : Measurable h := by
    have hnorm : Measurable fun p : ℝ≥0 × JumpVector E => ‖p.2.val‖ₑ :=
      (JumpVector.measurable_val.comp measurable_snd).enorm
    exact (hnorm.pow_const 2).min measurable_const
  let rseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos : ∀ n, 0 < rseq n := fun n => by positivity
  have hrle1 : ∀ n, rseq n ≤ 1 := fun n => by
    dsimp [rseq]
    have hden : 0 < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hden]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hAmono : Monotone (fun n => A (rseq n)) := by
    intro m n hmn p hp
    refine ⟨hp.1, ?_⟩
    have hrmn : rseq n ≤ rseq m := by
      dsimp [rseq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      nlinarith
    exact lt_of_le_of_lt hrmn hp.2
  let F : ℕ → ℝ≥0 × JumpVector E → ℝ≥0∞ := fun n => (A (rseq n)).indicator h
  have hF_meas : ∀ n, Measurable (F n) := fun n => hh_meas.indicator (hAmeas (rseq n))
  have hF_mono : Monotone F := by
    intro m n hmn p
    by_cases hp : p ∈ A (rseq m)
    · have hp' : p ∈ A (rseq n) := hAmono hmn hp
      simp [F, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · by_cases hpn : p ∈ A (rseq n)
      · simp [F, Set.indicator_of_notMem hp, Set.indicator_of_mem hpn]
      · simp [F, Set.indicator_of_notMem hp, Set.indicator_of_notMem hpn]
  have hUnion : (⋃ n, A (rseq n)) = Set.Ioc 0 t ×ˢ Set.univ := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩
      exact ⟨hp.1, Set.mem_univ _⟩
    · rintro ⟨hp1, -⟩
      have hpos : 0 < ‖p.2.val‖ := norm_pos_iff.mpr p.2.property
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖p.2.val‖)
      refine ⟨n, ?_⟩
      refine ⟨hp1, ?_⟩
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have h1 : 1 / ‖p.2.val‖ < (n : ℝ) + 1 := by linarith
      have hmul : 1 < ((n : ℝ) + 1) * ‖p.2.val‖ := by
        have := (div_lt_iff₀ hpos).mp h1
        linarith
      show 1 / ((n : ℝ) + 1) < ‖p.2.val‖
      exact (div_lt_iff₀ hden).mpr (by linarith)
  have hsup_eq : (fun p => ⨆ n, F n p) = (Set.Ioc 0 t ×ˢ Set.univ).indicator h := by
    funext p
    by_cases hp : p ∈ Set.Ioc 0 t ×ˢ Set.univ
    · have hpU : p ∈ ⋃ n, A (rseq n) := by rw [hUnion]; exact hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hpU
      have hsup : (⨆ n, F n p) = h p := by
        apply le_antisymm
        · refine iSup_le fun k => ?_
          by_cases hk : p ∈ A (rseq k)
          · simp [F, Set.indicator_of_mem hk]
          · simp [F, Set.indicator_of_notMem hk]
        · exact le_iSup_of_le n (by simp [F, Set.indicator_of_mem hn])
      simpa [Set.indicator_of_mem hp] using hsup
    · have hpU : p ∉ ⋃ n, A (rseq n) := by rwa [hUnion]
      have h0 : ∀ n, F n p = 0 := by
        intro n
        have : p ∉ A (rseq n) := fun h => hpU (Set.mem_iUnion.mpr ⟨n, h⟩)
        simp [F, Set.indicator_of_notMem this]
      simp [Set.indicator_of_notMem hp, h0]
  have hmono_set : MeasurableSet (Set.Ioc 0 t ×ˢ Set.univ : Set (ℝ≥0 × JumpVector E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  calc ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, h p ∂μ
      = ∫⁻ p, (Set.Ioc 0 t ×ˢ Set.univ).indicator h p ∂μ := by
        rw [lintegral_indicator hmono_set]
    _ = ∫⁻ p, ⨆ n, F n p ∂μ := by rw [← hsup_eq]
    _ = ⨆ n, ∫⁻ p, F n p ∂μ := lintegral_iSup hF_meas hF_mono
    _ ≤ ENNReal.ofReal ((d : ℝ) * ((d : ℝ) * ((32 / δ₀ ^ 2) * C))) := by
        refine iSup_le fun n => ?_
        rw [show ∫⁻ p, F n p ∂μ = ∫⁻ p in A (rseq n), h p ∂μ from
          lintegral_indicator (hAmeas (rseq n)) h]
        have hfi : IsFiniteMeasure (μ.restrict (A (rseq n))) := ⟨by
          rw [Measure.restrict_apply_univ]
          exact lt_top_iff_ne_top.mpr (hAfinite (rseq n) (hrpos n))⟩
        let _ : IsFiniteMeasure (μ.restrict (A (rseq n))) := hfi
        let x : ℝ≥0 × JumpVector E → E := fun p => p.2.val
        have hx_meas : Measurable x := JumpVector.measurable_val.comp measurable_snd
        have hmin_meas : Measurable fun p : ℝ≥0 × JumpVector E => min (‖x p‖ ^ 2) 1 :=
          ((continuous_norm.measurable.comp hx_meas).pow_const 2).min measurable_const
        have hint : IntegrableOn (fun p : ℝ≥0 × JumpVector E => min (‖x p‖ ^ 2) 1)
            (A (rseq n)) μ := by
          refine Integrable.of_bound hmin_meas.aestronglyMeasurable 1 ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
          exact min_le_right _ _
        have hnn : 0 ≤ᵐ[μ.restrict (A (rseq n))]
            fun p : ℝ≥0 × JumpVector E => min (‖x p‖ ^ 2) 1 :=
          Filter.Eventually.of_forall fun p => le_min (sq_nonneg _) zero_le_one
        have hconv : ∫⁻ p in A (rseq n), h p ∂μ =
            ENNReal.ofReal (∫ p in A (rseq n), min (‖x p‖ ^ 2) 1 ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
          apply lintegral_congr
          intro p
          exact Kallenberg.Internal.InfinitelyDivisible.node_min_enorm_sq_eq_ofReal (x p)
        rw [hconv]
        exact ENNReal.ofReal_le_ofReal (hsum_coord (rseq n) (hrpos n) (hrle1 n))
    _ < ∞ := ENNReal.ofReal_lt_top

end Kallenberg.Internal.LevyProcesses
