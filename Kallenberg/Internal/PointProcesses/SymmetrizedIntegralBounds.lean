/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.IntegralInProbability
public import Kallenberg.Internal.PointProcesses.PoissonIntegralCriteria
public import Kallenberg.Internal.PointProcesses.PoissonMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # SymmetrizedIntegralBounds

Bounds for elementary symmetrized integrals: exponential and cosine estimates, L² bounds for the
elementary symmetrized integral, and tightness implications. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma integrable_of_bounded_support {S E : Type*} [MeasurableSpace S] [Bornology S]
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [SecondCountableTopology E]
    {ν : Measure S} (hν : ν.IsBoundedlyFinite) {g : S → E} (hg : Measurable g)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) (hb : Bornology.IsBounded (Function.support g)) :
    Integrable g ν := by
  rw [← integrableOn_iff_integrable_of_support_subset (Set.Subset.refl (Function.support g))]
  exact IntegrableOn.of_bound (hν.measure_lt_top_of_isBounded hb)
    hg.aestronglyMeasurable.restrict C (Filter.Eventually.of_forall hC)

private lemma integral_cexp_symmetrized_elementary {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hg : IsElementaryAbsLE f g) (r : ℝ) :
    (∫ ω, cexp ((r * elementaryIntegral ξ ξ' g ω : ℝ) * Complex.I) ∂P) =
      cexp (((-2 * ∫ s, (1 - Real.cos (r * g s)) ∂μ : ℝ) : ℂ)) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let X : Ω → ℝ := fun ω => ∫ s, g s ∂ξ ω
  let Y : Ω → ℝ := fun ω => ∫ s, g s ∂ξ' ω
  let G : Measure S → ℝ := fun ν =>
    (∫⁻ s, ENNReal.ofReal (g s) ∂ν).toReal - (∫⁻ s, ENNReal.ofReal (-g s) ∂ν).toReal
  have hGm : Measurable G := by
    exact ENNReal.measurable_toReal.comp
      (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.measurable)) |>.sub
      (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp hg.measurable.neg)))
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ => by simp⟩
  have hinfo := aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b hg
  have hinfo' := aemeasurable_elementaryIntegral hξ'.measurable measurable_const hξ'b h0b hg
  have hGX : G ∘ ξ =ᵐ[P] X := by
    filter_upwards [hinfo.2] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω.1).symm
  have hGY : G ∘ ξ' =ᵐ[P] Y := by
    filter_upwards [hinfo'.2] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω.1).symm
  have hX : AEMeasurable X P := (hGm.comp hξ.measurable).aemeasurable.congr hGX
  have hY : AEMeasurable Y P := (hGm.comp hξ'.measurable).aemeasurable.congr hGY
  have hindXY : IndepFun X Y P := (hind.comp hGm hGm).congr hGX hGY
  let φ : ℝ → ℂ := fun x => cexp ((r * x : ℝ) * Complex.I)
  let ψ : ℝ → ℂ := fun x => cexp ((-r * x : ℝ) * Complex.I)
  have hφ : Measurable φ := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hindExp : IndepFun (φ ∘ X) (ψ ∘ Y) P := hindXY.comp hφ hψ
  have hprod := hindExp.integral_mul_eq_mul_integral
    (hφ.comp_aemeasurable hX).aestronglyMeasurable (hψ.comp_aemeasurable hY).aestronglyMeasurable
  have hpos := integral_cexp_poisson_elementary hξ hg r
  have hneg := integral_cexp_poisson_elementary hξ' hg (-r)
  have hleft : (fun ω => cexp ((r * elementaryIntegral ξ ξ' g ω : ℝ) * Complex.I)) =ᵐ[P]
      fun ω => (φ ∘ X) ω * (ψ ∘ Y) ω := by
    filter_upwards [] with ω
    dsimp [φ, ψ, X, Y, elementaryIntegral]
    rw [show r * ((∫ s, g s ∂ξ ω) - ∫ s, g s ∂ξ' ω) =
      r * (∫ s, g s ∂ξ ω) + -r * (∫ s, g s ∂ξ' ω) by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  have htrig (s : S) :
      (cexp ((r * g s : ℝ) * Complex.I) - 1) + (cexp ((-r * g s : ℝ) * Complex.I) - 1) =
        (((-2 * (1 - Real.cos (r * g s)) : ℝ) : ℂ)) := by
    rw [show -r * g s = -(r * g s) by ring]
    simp only [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hμbf : μ.IsBoundedlyFinite := ‹_›
  have hint (t : ℝ) : Integrable (fun s => cexp ((t * g s : ℝ) * Complex.I) - 1) μ := by
    have hm : Measurable (fun x : ℝ => cexp ((t * x : ℝ) * Complex.I) - 1) := by fun_prop
    apply integrable_of_bounded_support hμbf (hm.comp hg.measurable) (C := 2)
    · intro s
      calc
        _ ≤ ‖cexp ((t * g s : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I]; norm_num
    · apply hg.isBounded_support.subset
      intro s hs
      simp only [Function.mem_support] at hs ⊢
      intro hgs
      exact hs (by simp [hgs])
  have hsum : (∫ s, (cexp ((r * g s : ℝ) * Complex.I) - 1) ∂μ) +
      (∫ s, (cexp ((-r * g s : ℝ) * Complex.I) - 1) ∂μ) =
        (((-2 * ∫ s, (1 - Real.cos (r * g s)) ∂μ : ℝ) : ℂ)) := by
    calc
      _ = ∫ s, ((cexp ((r * g s : ℝ) * Complex.I) - 1) +
          (cexp ((-r * g s : ℝ) * Complex.I) - 1)) ∂μ :=
        (integral_add (hint r) (hint (-r))).symm
      _ = ∫ s, (((-2 * (1 - Real.cos (r * g s)) : ℝ) : ℂ)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall htrig)
      _ = _ := by
        have hof := (integral_ofReal (X := S) (μ := μ) (𝕜 := ℂ)
          (f := fun s => -2 * (1 - Real.cos (r * g s))))
        rw [integral_const_mul] at hof
        exact hof
  calc
    _ = ∫ ω, (φ ∘ X) ω * (ψ ∘ Y) ω ∂P := integral_congr_ae hleft
    _ = (∫ ω, (φ ∘ X) ω ∂P) * ∫ ω, (ψ ∘ Y) ω ∂P := hprod
    _ = cexp (∫ s, (cexp ((r * g s : ℝ) * Complex.I) - 1) ∂μ) *
        cexp (∫ s, (cexp ((-r * g s : ℝ) * Complex.I) - 1) ∂μ) := by
      dsimp only [φ, ψ, X, Y]
      simp only [Function.comp_apply]
      rw [hpos, hneg]
    _ = cexp ((∫ s, (cexp ((r * g s : ℝ) * Complex.I) - 1) ∂μ) +
        ∫ s, (cexp ((-r * g s : ℝ) * Complex.I) - 1) ∂μ) := (Complex.exp_add _ _).symm
    _ = _ := by rw [hsum]

private lemma integral_cos_symmetrized_elementary {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hg : IsElementaryAbsLE f g) (r : ℝ) :
    (∫ ω, Real.cos (r * elementaryIntegral ξ ξ' g ω) ∂P) =
      Real.exp (-2 * ∫ s, (1 - Real.cos (r * g s)) ∂μ) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ => by simp⟩
  have hZ := (aemeasurable_elementaryIntegral hξ.measurable hξ'.measurable hξb hξ'b hg).1
  have hφ : AEMeasurable (fun ω => cexp ((r * elementaryIntegral ξ ξ' g ω : ℝ) * Complex.I)) P := by
    exact (by fun_prop : Measurable (fun x : ℝ => cexp ((r * x : ℝ) * Complex.I))).comp_aemeasurable hZ
  have hInt : Integrable (fun ω => cexp ((r * elementaryIntegral ξ ξ' g ω : ℝ) * Complex.I)) P := by
    apply Integrable.of_bound hφ.aestronglyMeasurable 1
    filter_upwards [] with ω
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hre := congrArg Complex.re (integral_cexp_symmetrized_elementary hξ hξ' hind hg r)
  have hi := integral_re hInt
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at hi
  rw [← hi] at hre
  simpa only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re] using hre

private lemma cosine_bounds_of_tail {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hg : IsElementaryAbsLE f g) {r M : ℝ}
    (hscale : ∀ ω, |elementaryIntegral ξ ξ' g ω| ≤ M → |r * elementaryIntegral ξ ξ' g ω| ≤ 1 / 2)
    (htail : P {ω | M < |elementaryIntegral ξ ξ' g ω|} ≤ (1 / 8 : ℝ≥0∞)) :
    (1 / 2 : ℝ) ≤ ∫ ω, Real.cos (r * elementaryIntegral ξ ξ' g ω) ∂P ∧
      (∫ s, (1 - Real.cos (r * g s)) ∂μ) ≤ Real.log 2 / 2 := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let Z : Ω → ℝ := elementaryIntegral ξ ξ' g
  let B : Set Ω := {ω | M < |Z ω|}
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  have hZ : AEMeasurable Z P :=
    (aemeasurable_elementaryIntegral hξ.measurable hξ'.measurable hξb hξ'b hg).1
  have hB : NullMeasurableSet B P := by
    change NullMeasurableSet ((fun ω => |Z ω|) ⁻¹' Set.Ioi M) P
    simpa only [Real.norm_eq_abs] using hZ.norm.nullMeasurable measurableSet_Ioi
  have hcos : AEMeasurable (fun ω => Real.cos (r * Z ω)) P :=
    Real.measurable_cos.comp_aemeasurable (hZ.const_mul r)
  have hcosInt : Integrable (fun ω => Real.cos (r * Z ω)) P := by
    apply Integrable.of_mem_Icc (-1) 1 hcos
    filter_upwards [] with ω
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hIndInt : Integrable (B.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hB
  have hleftInt : Integrable (fun ω => (7 / 8 : ℝ) - (15 / 8 : ℝ) * B.indicator (fun _ => 1) ω) P :=
    (integrable_const _).sub (hIndInt.const_mul _)
  have hpoint (ω : Ω) : (7 / 8 : ℝ) - (15 / 8 : ℝ) * B.indicator (fun _ => 1) ω ≤
      Real.cos (r * Z ω) := by
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, mul_one]
      norm_num
      exact Real.neg_one_le_cos _
    · have hω' : |Z ω| ≤ M := le_of_not_gt hω
      have hs := hscale ω hω'
      have hsq := (sq_le_sq₀ (abs_nonneg (r * Z ω)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hs
      rw [sq_abs] at hsq
      have hc := Real.one_sub_sq_div_two_le_cos (x := r * Z ω)
      simp only [Set.indicator_of_notMem hω, mul_zero, sub_zero]
      norm_num at hsq hc ⊢
      linarith
  have hmono := integral_mono hleftInt hcosInt hpoint
  have heval : (∫ ω, ((7 / 8 : ℝ) - (15 / 8 : ℝ) * B.indicator (fun _ => 1) ω) ∂P) =
      7 / 8 - (15 / 8 : ℝ) * P.real B := by
    rw [integral_sub (integrable_const _) (hIndInt.const_mul _), integral_const_mul,
      integral_const, integral_indicator₀ hB, integral_const]
    simp [measureReal_def]
  rw [heval] at hmono
  have hPB : P.real B ≤ 1 / 8 := by
    rw [measureReal_def]
    have h := (ENNReal.toReal_le_toReal (measure_ne_top P B)
      (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ∞)).2 htail
    norm_num at h ⊢
    exact h
  have hcos : (1 / 2 : ℝ) ≤ ∫ ω, Real.cos (r * Z ω) ∂P := by
    norm_num at hmono hPB ⊢
    linarith
  refine ⟨hcos, ?_⟩
  rw [integral_cos_symmetrized_elementary hξ hξ' hind hg] at hcos
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hcos
  rw [Real.log_exp] at hlog
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hhalf] at hlog
  linarith

private lemma integral_min_sq_le_of_tail {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hg : IsElementaryAbsLE f g) {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hscale : ∀ r ∈ Set.Icc 0 (2 * r₀), ∀ ω, |elementaryIntegral ξ ξ' g ω| ≤ M →
      |r * elementaryIntegral ξ ξ' g ω| ≤ 1 / 2)
    (htail : P {ω | M < |elementaryIntegral ξ ξ' g ω|} ≤ (1 / 8 : ℝ≥0∞)) :
    min (r₀ ^ 3 / 12) (r₀ / 4) * (∫ s, min (g s ^ 2) 1 ∂μ) ≤ r₀ * (Real.log 2 / 4) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have : SigmaFinite μ := hξ.sigmaFinite
  let F : ℝ → S → ℝ := fun t s => Real.sin (t * g s) ^ 2
  let J : ℝ → ℝ := fun t => ∫ s, F t s ∂μ
  let A : Set S := Function.support g
  let C : ℝ := min (r₀ ^ 3 / 12) (r₀ / 4)
  have hC : 0 < C := lt_min (by positivity) (by positivity)
  have hD (t : ℝ) (ht : t ∈ Set.Icc 0 r₀) : J t ≤ Real.log 2 / 4 := by
    have ht2 : 2 * t ∈ Set.Icc 0 (2 * r₀) := by
      refine ⟨mul_nonneg (by norm_num) ht.1, ?_⟩
      nlinarith [ht.2]
    have hb := cosine_bounds_of_tail hξ hξ' hind hg (hscale (2 * t) ht2) htail
    have hhalf (s : S) : F t s = (1 / 2 : ℝ) * (1 - Real.cos ((2 * t) * g s)) := by
      have h1 := Real.cos_two_mul' (t * g s)
      have h2 := Real.sin_sq (t * g s)
      dsimp [F]
      rw [show (2 * t) * g s = 2 * (t * g s) by ring]
      nlinarith
    calc
      J t = ∫ s, (1 / 2 : ℝ) * (1 - Real.cos ((2 * t) * g s)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hhalf)
      _ = (1 / 2 : ℝ) * ∫ s, (1 - Real.cos ((2 * t) * g s)) ∂μ := integral_const_mul _ _
      _ ≤ Real.log 2 / 4 := by linarith [hb.2]
  have hA : MeasurableSet A := measurableSet_support hg.measurable
  have hμbf : μ.IsBoundedlyFinite := ‹_›
  have hμA : μ A ≠ ∞ := (hμbf.measure_lt_top_of_isBounded hg.isBounded_support).ne
  have hvol : volume (Set.uIoc 0 r₀) ≠ ∞ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  let _ : IsFiniteMeasure (volume.restrict (Set.uIoc 0 r₀)) := isFiniteMeasure_restrict.2 hvol
  have hFm : Measurable (Function.uncurry F) := by
    exact (Real.measurable_sin.comp (measurable_fst.mul (hg.measurable.comp measurable_snd))).pow_const 2
  have hIntRest : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 r₀)).prod (μ.restrict A)) := by
    apply Integrable.of_bound hFm.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hsupp : Function.support (Function.uncurry F) ⊆ Set.univ ×ˢ A := by
    intro p hp
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hpa
    apply hp
    have hg0 : g p.2 = 0 := by
      by_contra hne
      exact hpa hne
    simp [Function.uncurry, F, hg0]
  have hOn : IntegrableOn (Function.uncurry F) (Set.univ ×ˢ A)
      ((volume.restrict (Set.uIoc 0 r₀)).prod μ) := by
    change Integrable (Function.uncurry F)
      (((volume.restrict (Set.uIoc 0 r₀)).prod μ).restrict (Set.univ ×ˢ A))
    rw [← Measure.prod_restrict (μ := volume.restrict (Set.uIoc 0 r₀)) (ν := μ) Set.univ A,
      Measure.restrict_univ]
    exact hIntRest
  have hInt : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 r₀)).prod μ) :=
    (integrableOn_iff_integrable_of_support_subset hsupp).1 hOn
  have hswap := intervalIntegral_integral_swap hInt
  have hleftInt : Integrable (fun s => C * min (g s ^ 2) 1) μ := by
    apply integrable_of_bounded_support hμbf
      (measurable_const.mul ((hg.measurable.pow_const 2).min measurable_const)) (C := C)
    · intro s
      change ‖C * min (g s ^ 2) 1‖ ≤ C
      have h0 : 0 ≤ min (g s ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
      have h1 : min (g s ^ 2) 1 ≤ 1 := min_le_right _ _
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC.le, abs_of_nonneg h0]
      nlinarith
    · apply hg.isBounded_support.subset
      intro s hs
      simp only [Function.mem_support] at hs ⊢
      intro hgs
      exact hs (by simp [hgs])
  have hKc : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..r₀, Real.sin (t * x) ^ 2) := by fun_prop
  have hrightInt : Integrable (fun s => ∫ t in (0 : ℝ)..r₀, F t s) μ := by
    apply integrable_of_bounded_support hμbf (hKc.measurable.comp hg.measurable) (C := r₀)
    · intro s
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r₀) (C := 1)
        (f := fun t => Real.sin (t * g s) ^ 2) (fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact Real.sin_sq_le_one _)
      rwa [sub_zero, abs_of_pos hr₀, one_mul] at hb
    · apply hg.isBounded_support.subset
      intro s hs
      simp only [Function.mem_support] at hs ⊢
      intro hgs
      exact hs (by simp [hgs])
  have hmain : C * (∫ s, min (g s ^ 2) 1 ∂μ) ≤ ∫ t in (0 : ℝ)..r₀, J t := by
    calc
      _ = ∫ s, C * min (g s ^ 2) 1 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ s, (∫ t in (0 : ℝ)..r₀, F t s) ∂μ := by
        apply integral_mono hleftInt hrightInt
        intro s
        exact Kallenberg.Internal.LimitTheorems.ThreeSeries.integral_sin_sq_mul_ge hr₀ (g s)
      _ = _ := hswap.symm
  have hJi : IntervalIntegrable J volume 0 r₀ := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hr₀.le]
    change Integrable (fun t => ∫ s, F t s ∂μ) (volume.restrict (Set.Ioc 0 r₀))
    simpa only [Function.uncurry_apply_pair, Set.uIoc_of_le hr₀.le] using hInt.integral_prod_left
  have hcomp := intervalIntegral.integral_mono_on hr₀.le hJi intervalIntegrable_const hD
  rw [intervalIntegral.integral_const] at hcomp
  exact hmain.trans (by simpa using hcomp)

/-- If the symmetrized elementary integral laws are tight, then the intensity integral of
`min (f²) 1` is finite. -/
lemma lintegral_min_sq_lt_top_of_isTightMeasureSet_symmetrized {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hf : Measurable f)
    (ht : IsTightMeasureSet (elementaryIntegralLaws ξ ξ' f P)) :
    ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hξ.measurable hξ'.measurable hξb hξ'b] at ht
  obtain ⟨M, hM⟩ := ht (1 / 8) (by norm_num)
  let N : ℝ := max M 0
  let r₀ : ℝ := (4 * (N + 1))⁻¹
  let C : ℝ := min (r₀ ^ 3 / 12) (r₀ / 4)
  let K : ℝ := (r₀ * (Real.log 2 / 4)) / C
  have hN0 : 0 ≤ N := le_max_right _ _
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hC : 0 < C := lt_min (by positivity) (by positivity)
  have htail (g : S → ℝ) (hg : IsElementaryAbsLE f g) :
      P {ω | N < |elementaryIntegral ξ ξ' g ω|} ≤ (1 / 8 : ℝ≥0∞) := by
    calc
      _ ≤ P {ω | M < |elementaryIntegral ξ ξ' g ω|} := by
        apply measure_mono
        intro ω hω
        exact (le_max_left M 0).trans_lt hω
      _ ≤ _ := hM g hg
  have hscale (g : S → ℝ) (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * r₀)) (ω : Ω)
      (hω : |elementaryIntegral ξ ξ' g ω| ≤ N) :
      |r * elementaryIntegral ξ ξ' g ω| ≤ 1 / 2 := by
    calc
      _ = r * |elementaryIntegral ξ ξ' g ω| := by rw [abs_mul, abs_of_nonneg hr.1]
      _ ≤ (2 * r₀) * N := mul_le_mul hr.2 hω (abs_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by
        dsimp [r₀]
        rw [show 2 * (4 * (N + 1))⁻¹ * N = N / (2 * (N + 1)) by field_simp; ring]
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N + 1))).2
        nlinarith
  have hbound (n : ℕ) : (∫ s, min (truncatedFunction f n s ^ 2) 1 ∂μ) ≤ K := by
    have hb := integral_min_sq_le_of_tail hξ hξ' hind (isElementaryAbsLE_truncatedFunction hf n)
      hr₀ (fun r hr ω hω => hscale (truncatedFunction f n) r hr ω hω)
      (htail (truncatedFunction f n) (isElementaryAbsLE_truncatedFunction hf n))
    apply (le_div_iff₀ hC).2
    simpa only [C, K, mul_comm] using hb
  have hboundE (n : ℕ) : (∫⁻ s, ENNReal.ofReal (min (truncatedFunction f n s ^ 2) 1) ∂μ) ≤
      ENNReal.ofReal K := by
    have hi : Integrable (fun s => min (truncatedFunction f n s ^ 2) 1) μ := by
      apply integrable_of_bounded_support (ν := μ) ‹_›
        (((isElementaryAbsLE_truncatedFunction hf n).measurable.pow_const 2).min measurable_const)
        (C := 1)
      · intro s
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right _ _
      · apply (isElementaryAbsLE_truncatedFunction hf n).isBounded_support.subset
        intro s hs
        simp only [Function.mem_support] at hs ⊢
        intro hgs
        exact hs (by simp [hgs])
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun s => le_min (sq_nonneg _) zero_le_one)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hm (n : ℕ) : Measurable (fun s => ENNReal.ofReal (min (truncatedFunction f n s ^ 2) 1)) :=
    ENNReal.measurable_ofReal.comp
      (((isElementaryAbsLE_truncatedFunction hf n).measurable.pow_const 2).min measurable_const)
  have hmono : Monotone (fun n s => ENNReal.ofReal (min (truncatedFunction f n s ^ 2) 1)) := by
    intro m n hmn s
    apply ENNReal.ofReal_le_ofReal
    by_cases hs : s ∈ truncSet f m
    · have hsn : s ∈ truncSet f n := monotone_truncSet f hmn hs
      simp [truncatedFunction, Set.indicator_of_mem hs, Set.indicator_of_mem hsn]
    · simp [truncatedFunction, Set.indicator_of_notMem hs, le_min (sq_nonneg _) zero_le_one]
  have hsup : (⨆ n, ∫⁻ s, ENNReal.ofReal (min (truncatedFunction f n s ^ 2) 1) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ := by
    rw [← lintegral_iSup hm hmono]
    congr 1
    funext s
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun m n hmn => hmono hmn s))
    apply ENNReal.tendsto_ofReal
    simpa only [pow_two] using
      (((tendsto_truncatedFunction f s).mul (tendsto_truncatedFunction f s)).min tendsto_const_nhds)
  rw [← hsup]
  exact (iSup_le hboundE).trans_lt ENNReal.ofReal_lt_top

/-- For an almost everywhere measurable real function, the square of its `L²` seminorm is the
integral of `X²`. -/
lemma eLpNorm_two_sq_eq_lintegral_ofReal_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    eLpNorm X 2 P ^ (2 : ℕ) = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hX.aestronglyMeasurable
  norm_num at hpow
  rw [hpow]
  apply lintegral_congr
  intro ω
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg (X ω)), sq_abs]

/-- The squared `L²` seminorm of a symmetrized elementary integral is at most `4 ∫ g² dμ`. -/
lemma eLpNorm_symmetrized_elementary_sq_le {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hg : IsElementaryAbsLE f g) :
    eLpNorm (elementaryIntegral ξ ξ' g) 2 P ^ (2 : ℕ) ≤
      ENNReal.ofReal (4 * ∫ s, g s ^ 2 ∂μ) := by
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  have hZ := (aemeasurable_elementaryIntegral hξ.measurable hξ'.measurable hξb hξ'b hg).1
  have hs := integral_sq_symmetrized_elementary_le hξ hξ' hg
  rw [eLpNorm_two_sq_eq_lintegral_ofReal_sq hZ, ← ofReal_integral_eq_lintegral_ofReal hs.1.integrable_sq
    (Filter.Eventually.of_forall fun ω => sq_nonneg (elementaryIntegral ξ ξ' g ω))]
  exact ENNReal.ofReal_le_ofReal hs.2

/-- Elementary integrals are almost surely additive on differences of elementary bounds. -/
lemma elementaryIntegral_sub {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] {P : Measure Ω} {ξ ξ' : Ω → Measure S}
    {f g₁ g₂ : S → ℝ} (hξ : Measurable ξ) (hξ' : Measurable ξ')
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hξ'b : ∀ᵐ ω ∂P, (ξ' ω).IsBoundedlyFinite)
    (hg₁ : IsElementaryAbsLE f g₁) (hg₂ : IsElementaryAbsLE f g₂) :
    ∀ᵐ ω ∂P, elementaryIntegral ξ ξ' (g₁ - g₂) ω =
      elementaryIntegral ξ ξ' g₁ ω - elementaryIntegral ξ ξ' g₂ ω := by
  have h1 := aemeasurable_elementaryIntegral hξ hξ' hξb hξ'b hg₁
  have h2 := aemeasurable_elementaryIntegral hξ hξ' hξb hξ'b hg₂
  filter_upwards [h1.2, h2.2] with ω h1ω h2ω
  simp only [elementaryIntegral, Pi.sub_apply]
  rw [integral_sub h1ω.1 h2ω.1, integral_sub h1ω.2 h2ω.2]
  ring

/-- Elementary integrals are almost surely additive on sums of elementary bounds. -/
lemma elementaryIntegral_add {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] {P : Measure Ω} {ξ ξ' : Ω → Measure S}
    {f g₁ g₂ : S → ℝ} (hξ : Measurable ξ) (hξ' : Measurable ξ')
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hξ'b : ∀ᵐ ω ∂P, (ξ' ω).IsBoundedlyFinite)
    (hg₁ : IsElementaryAbsLE f g₁) (hg₂ : IsElementaryAbsLE f g₂) :
    ∀ᵐ ω ∂P, elementaryIntegral ξ ξ' (g₁ + g₂) ω =
      elementaryIntegral ξ ξ' g₁ ω + elementaryIntegral ξ ξ' g₂ ω := by
  have h1 := aemeasurable_elementaryIntegral hξ hξ' hξb hξ'b hg₁
  have h2 := aemeasurable_elementaryIntegral hξ hξ' hξb hξ'b hg₂
  filter_upwards [h1.2, h2.2] with ω h1ω h2ω
  simp only [elementaryIntegral, Pi.add_apply]
  rw [integral_add h1ω.1 h2ω.1, integral_add h1ω.2 h2ω.2]
  ring

/-- If `g₁` and `g₂` are elementary bounds for `f`, then `g₁ - g₂` is an elementary bound for
`|f| + |f|`. -/
lemma isElementaryAbsLE_sub {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g₁ g₂ : S → ℝ} (hg₁ : IsElementaryAbsLE f g₁) (hg₂ : IsElementaryAbsLE f g₂) :
    IsElementaryAbsLE (fun s => |f s| + |f s|) (g₁ - g₂) := by
  obtain ⟨C₁, hC₁⟩ := hg₁.exists_abs_le
  obtain ⟨C₂, hC₂⟩ := hg₂.exists_abs_le
  refine ⟨hg₁.measurable.sub hg₂.measurable, ⟨C₁ + C₂, fun s => ?_⟩, ?_, ?_⟩
  · calc
      |g₁ s - g₂ s| ≤ |g₁ s| + |g₂ s| := abs_sub _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ s) (hC₂ s)
  · apply (hg₁.isBounded_support.union hg₂.isBounded_support).subset
    intro s hs
    by_cases h1 : g₁ s = 0
    · right
      intro h2
      apply hs
      simp [h1, h2]
    · exact Or.inl h1
  · intro s
    calc
      |g₁ s - g₂ s| ≤ |g₁ s| + |g₂ s| := abs_sub _ _
      _ ≤ |f s| + |f s| := add_le_add (hg₁.abs_le_abs s) (hg₂.abs_le_abs s)
      _ ≤ |(|f s| + |f s|)| := le_abs_self _

end Kallenberg.Internal.PointProcesses
