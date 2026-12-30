/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Measure.Definitions
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Brownian.GaussianProcesses
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
import all Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues -- private continuity helper for exponential integrals
public import Kallenberg.Internal.WienerChaos.GramLift
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: Interval isometries and stopped Gaussian extension

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedDerivatives`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

namespace Kallenberg.Internal.MalliavinCalculus.BrownianKernels

noncomputable section

private lemma eq_zero_of_ofReal_eq_ofReal_neg (a : ℝ) (h : ENNReal.ofReal a = ENNReal.ofReal (-a)) : a = 0 := by
  have h' : max a 0 = max (-a) 0 := by
    simpa [ENNReal.toReal_ofReal'] using congrArg ENNReal.toReal h
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, max_eq_right (by linarith : -a ≤ 0)] at h'
    linarith
  · rw [max_eq_right (by linarith : a ≤ 0), max_eq_left (by linarith : 0 ≤ -a)] at h'
    linarith

private theorem dense_span_Ioc {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ0 : μ {0} = 0) (hfin : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) ≠ ∞) :
    (Submodule.span ℝ (Set.range (fun t : ℝ≥0 ↦
      indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)))).topologicalClosure = ⊤ := by
  classical
  let x : ℝ≥0 → Lp ℝ 2 μ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  let K : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range x)
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  have hint (t : ℝ≥0) : ∫ s in Set.Ioc 0 t, (h : ℝ≥0 → ℝ) s ∂μ = 0 := by
    have horth := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (s := Set.range x) ⟨t, rfl⟩) hh
    rw [L2.inner_indicatorConstLp_one] at horth
    exact horth
  let f₁ : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (h s)
  let f₂ : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (-h s)
  let ρ₁ : Measure ℝ≥0 := μ.withDensity f₁
  let ρ₂ : Measure ℝ≥0 := μ.withDensity f₂
  have hlin (t : ℝ≥0) :
      (∫⁻ s in Set.Ioc 0 t, f₁ s ∂μ) ≠ ∞ ∧ (∫⁻ s in Set.Ioc 0 t, f₂ s ∂μ) ≠ ∞ := by
    have : IsFiniteMeasure (μ.restrict (Set.Ioc 0 t)) := isFiniteMeasure_restrict.2 (hfin t)
    have hint_t : Integrable (h : ℝ≥0 → ℝ) (μ.restrict (Set.Ioc 0 t)) :=
      (Lp.memLp h).mono_measure Measure.restrict_le_self |>.integrable (by norm_num)
    have h1 : ∫⁻ s, ‖(h : ℝ≥0 → ℝ) s‖ₑ ∂(μ.restrict (Set.Ioc 0 t)) ≠ ∞ := hint_t.2.ne
    have hbound (s : ℝ≥0) : f₁ s ≤ ENNReal.ofReal ‖(h : ℝ≥0 → ℝ) s‖ := by
      simp only [f₁]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    have hbound2 (s : ℝ≥0) : f₂ s ≤ ENNReal.ofReal ‖(h : ℝ≥0 → ℝ) s‖ := by
      simp only [f₂, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    constructor
    · refine ne_top_of_le_ne_top h1 ?_
      refine lintegral_mono_ae ?_
      filter_upwards with s
      rw [← ofReal_norm]; exact hbound s
    · refine ne_top_of_le_ne_top h1 ?_
      refine lintegral_mono_ae ?_
      filter_upwards with s
      rw [← ofReal_norm]; exact hbound2 s
  have hvol (t : ℝ≥0) : ρ₁ (Set.Ioc 0 t) = ρ₂ (Set.Ioc 0 t) := by
    rw [show ρ₁ (Set.Ioc 0 t) = ∫⁻ s in Set.Ioc 0 t, f₁ s ∂μ from withDensity_apply f₁ measurableSet_Ioc,
      show ρ₂ (Set.Ioc 0 t) = ∫⁻ s in Set.Ioc 0 t, f₂ s ∂μ from withDensity_apply f₂ measurableSet_Ioc]
    have : IsFiniteMeasure (μ.restrict (Set.Ioc 0 t)) := isFiniteMeasure_restrict.2 (hfin t)
    have hint_t : Integrable (h : ℝ≥0 → ℝ) (μ.restrict (Set.Ioc 0 t)) :=
      (Lp.memLp h).mono_measure Measure.restrict_le_self |>.integrable (by norm_num)
    have hmain := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_t
    rw [hint t] at hmain
    have hAB : (∫⁻ s in Set.Ioc 0 t, f₁ s ∂μ).toReal =
        (∫⁻ s in Set.Ioc 0 t, f₂ s ∂μ).toReal := by
      simpa [f₁, f₂] using sub_eq_zero.mp hmain.symm
    exact (ENNReal.toReal_eq_toReal_iff' (hlin t).1 (hlin t).2).mp hAB
  have hν₁0 : ρ₁ {0} = 0 := by
    rw [show ρ₁ {0} = ∫⁻ s in {0}, f₁ s ∂μ from withDensity_apply f₁ (measurableSet_singleton 0)]
    rw [show (∫⁻ s in {0}, f₁ s ∂μ) = ∫⁻ s, f₁ s ∂(μ.restrict ({0} : Set ℝ≥0)) from rfl,
      show μ.restrict ({0} : Set ℝ≥0) = 0 from Measure.restrict_eq_zero.2 hμ0]
    exact lintegral_zero_measure _
  have hν₂0 : ρ₂ {0} = 0 := by
    rw [show ρ₂ {0} = ∫⁻ s in {0}, f₂ s ∂μ from withDensity_apply f₂ (measurableSet_singleton 0)]
    rw [show (∫⁻ s in {0}, f₂ s ∂μ) = ∫⁻ s, f₂ s ∂(μ.restrict ({0} : Set ℝ≥0)) from rfl,
      show μ.restrict ({0} : Set ℝ≥0) = 0 from Measure.restrict_eq_zero.2 hμ0]
    exact lintegral_zero_measure _
  have hνfin (t : ℝ≥0) : ρ₁ (Set.Ioc 0 t) ≠ ∞ := by
    rw [show ρ₁ (Set.Ioc 0 t) = ∫⁻ s in Set.Ioc 0 t, f₁ s ∂μ from withDensity_apply f₁ measurableSet_Ioc]
    exact (hlin t).1
  have hmeas : ρ₁ = ρ₂ := Kallenberg.Internal.BrownianCalculus.measure_eq_of_Ioc_zero hν₁0 hν₂0 hνfin hvol
  have hfeq : f₁ =ᵐ[μ] f₂ := by
    have hf₁ : AEMeasurable f₁ μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Lp.stronglyMeasurable h).measurable.aemeasurable
    have hf₂ : AEMeasurable f₂ μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Lp.stronglyMeasurable h).measurable.neg.aemeasurable
    exact (withDensity_eq_iff_of_sigmaFinite hf₁ hf₂).mp hmeas
  have hzero_ae : (h : ℝ≥0 → ℝ) =ᵐ[μ] 0 := by
    filter_upwards [hfeq] with s hs
    exact eq_zero_of_ofReal_eq_ofReal_neg (h s) (by simpa [f₁, f₂] using hs)
  exact Lp.ext (hzero_ae.trans (Lp.coeFn_zero (p := 2) (μ := μ) (E := ℝ)).symm)

private noncomputable def clip (μ : Measure ℝ≥0) (s : ℝ≥0) (h : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  MemLp.toLp ((Set.Ioc 0 s).indicator (h : ℝ≥0 → ℝ))
    ((Lp.memLp h).indicator measurableSet_Ioc.nullMeasurableSet)

private lemma clip_coeFn {μ : Measure ℝ≥0} (s : ℝ≥0) (h : Lp ℝ 2 μ) :
    (clip μ s h : ℝ≥0 → ℝ) =ᵐ[μ] (Set.Ioc 0 s).indicator (h : ℝ≥0 → ℝ) := MemLp.coeFn_toLp _

private lemma clip_add {μ : Measure ℝ≥0} (s : ℝ≥0) (h₁ h₂ : Lp ℝ 2 μ) :
    clip μ s (h₁ + h₂) = clip μ s h₁ + clip μ s h₂ := by
  apply Lp.ext
  filter_upwards [clip_coeFn s (h₁ + h₂), Lp.coeFn_add h₁ h₂, Lp.coeFn_add (clip μ s h₁) (clip μ s h₂),
    clip_coeFn s h₁, clip_coeFn s h₂] with x hx h1 h2 h3 h4
  rw [hx]
  simp only [Set.indicator_apply, Pi.add_apply, h1, h2, h3, h4]
  by_cases hmem : x ∈ Set.Ioc 0 s <;> simp [hmem]

private lemma clip_smul {μ : Measure ℝ≥0} (s : ℝ≥0) (c : ℝ) (h : Lp ℝ 2 μ) :
    clip μ s (c • h) = c • clip μ s h := by
  apply Lp.ext
  filter_upwards [clip_coeFn s (c • h), Lp.coeFn_smul c h, Lp.coeFn_smul c (clip μ s h),
    clip_coeFn s h] with x hx h1 h2 h3
  rw [hx]
  simp only [Set.indicator_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  by_cases hmem : x ∈ Set.Ioc 0 s <;> simp [hmem]

private lemma clip_zero {μ : Measure ℝ≥0} (s : ℝ≥0) : clip μ s (0 : Lp ℝ 2 μ) = 0 := by
  have h := clip_smul (μ := μ) s 0 (0 : Lp ℝ 2 μ)
  simpa using h

private lemma mem_Ioc_min_iff (s t x : ℝ≥0) :
    x ∈ Set.Ioc 0 (min t s) ↔ x ∈ Set.Ioc 0 s ∧ x ∈ Set.Ioc 0 t := by
  constructor
  · intro hx
    exact ⟨⟨hx.1, hx.2.trans (min_le_right _ _)⟩, ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩
  · rintro ⟨⟨h0, hs⟩, ⟨_, ht⟩⟩
    exact ⟨h0, le_min ht hs⟩

private lemma clip_x {μ : Measure ℝ≥0} (hfin : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) ≠ ∞) (s t : ℝ≥0) :
    clip μ s (indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)) =
      indicatorConstLp 2 measurableSet_Ioc (hfin (min t s)) (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [clip_coeFn s _, indicatorConstLp_coeFn (p := 2) (μ := μ)
    (s := Set.Ioc 0 t) (hs := measurableSet_Ioc) (hμs := hfin t) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc 0 (min t s)) (hs := measurableSet_Ioc)
      (hμs := hfin (min t s)) (c := (1 : ℝ))] with x hx hxt hxmin
  rw [hx]
  simp only [Set.indicator_apply, hxt, hxmin]
  by_cases hxs : x ∈ Set.Ioc 0 s
  · by_cases hxt' : x ∈ Set.Ioc 0 t
    · simp [hxs, hxt', (mem_Ioc_min_iff s t x).mpr ⟨hxs, hxt'⟩]
    · have hmin : x ∉ Set.Ioc 0 (min t s) := fun hm => hxt' ((mem_Ioc_min_iff s t x).mp hm).2
      simp [hxs, hxt', hmin]
  · have hmin : x ∉ Set.Ioc 0 (min t s) := fun hm => hxs ((mem_Ioc_min_iff s t x).mp hm).1
    simp [hxs, hmin]

private lemma clip_h_of_supported {μ : Measure ℝ≥0} (hμ0 : μ {0} = 0) (s : ℝ≥0)
    {h : Lp ℝ 2 μ} (hh : h =ᵐ[μ.restrict (Set.Iic s)ᶜ] 0) : clip μ s h = h := by
  have hh' : ∀ᵐ x ∂μ, x ∈ (Set.Iic s)ᶜ → (h : ℝ≥0 → ℝ) x = 0 :=
    (ae_restrict_iff' measurableSet_Iic.compl).mp hh
  have hae0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    have hset : {x : ℝ≥0 | ¬ x ≠ 0} = {0} := by ext x; simp
    exact (ae_iff (μ := μ) (p := fun x => x ≠ 0)).2 (by rw [hset]; exact hμ0)
  apply Lp.ext
  filter_upwards [clip_coeFn s h, hh', hae0] with x hx hx_supp hx0
  rw [hx]
  by_cases hxs : x ≤ s
  · have hxmem : x ∈ Set.Ioc 0 s := ⟨pos_iff_ne_zero.2 hx0, hxs⟩
    rw [Set.indicator_of_mem hxmem]
  · have hxnot : x ∉ Set.Ioc 0 s := fun hm => hxs hm.2
    have hxsupp : x ∈ (Set.Iic s)ᶜ := fun hm => hxs hm
    rw [Set.indicator_of_notMem hxnot, hx_supp hxsupp]

private lemma norm_clip_le {μ : Measure ℝ≥0} (s : ℝ≥0) (h : Lp ℝ 2 μ) :
    ‖clip μ s h‖ ≤ ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) ?_
  rw [eLpNorm_congr_ae (clip_coeFn s h)]
  exact eLpNorm_indicator_le (h : ℝ≥0 → ℝ) measurableSet_Ioc.nullMeasurableSet

private theorem mem_topologicalClosure_span_Ioc_of_supported {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ0 : μ {0} = 0) (hfin : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) ≠ ∞) (s : ℝ≥0)
    {h : Lp ℝ 2 μ} (hh : h =ᵐ[μ.restrict (Set.Iic s)ᶜ] 0) :
    h ∈ (Submodule.span ℝ (Set.range (fun t : {t : ℝ≥0 // t ≤ s} ↦
      indicatorConstLp 2 measurableSet_Ioc (hfin t.1) (1 : ℝ)))).topologicalClosure := by
  classical
  let x : ℝ≥0 → Lp ℝ 2 μ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  let x_s : {t : ℝ≥0 // t ≤ s} → Lp ℝ 2 μ := fun t ↦ x t.1
  let K : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range x)
  let K_s : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range x_s)
  have hd : K.topologicalClosure = ⊤ := dense_span_Ioc hμ0 hfin
  have hmem : h ∈ closure (K : Set (Lp ℝ 2 μ)) := by
    change h ∈ (K.topologicalClosure : Set (Lp ℝ 2 μ))
    rw [hd]; trivial
  obtain ⟨g, hgK, hgtendsto⟩ := mem_closure_iff_seq_limit.mp hmem
  have hclipK_s : ∀ g ∈ K, clip μ s g ∈ K_s := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      have hx : clip μ s (x t) = x_s ⟨min t s, min_le_right _ _⟩ := by
        simpa [x, x_s] using clip_x hfin s t
      rw [hx]
      exact Submodule.subset_span ⟨⟨min t s, min_le_right _ _⟩, rfl⟩
    | zero => rw [clip_zero]; exact K_s.zero_mem
    | add u v _ _ hu hv => rw [clip_add]; exact K_s.add_mem hu hv
    | smul c u _ hu => rw [clip_smul]; exact K_s.smul_mem c hu
  have hclip_tendsto : Tendsto (fun n ↦ clip μ s (g n)) atTop (𝓝 h) := by
    have h1 : clip μ s h = h := clip_h_of_supported hμ0 s hh
    rw [tendsto_iff_norm_sub_tendsto_zero] at hgtendsto ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hgtendsto
    have hsub : h - clip μ s (g n) = clip μ s (h - g n) := by
      have hsum : h - g n + g n = h := sub_add_cancel h (g n)
      have hclip_sum := clip_add (μ := μ) s (h - g n) (g n)
      rw [hsum, h1] at hclip_sum
      exact sub_eq_iff_eq_add.mpr hclip_sum
    rw [norm_sub_rev, hsub]
    exact (norm_clip_le s (h - g n)).trans_eq (norm_sub_rev h (g n))
  change h ∈ (K_s.topologicalClosure : Set (Lp ℝ 2 μ))
  rw [Submodule.topologicalClosure_coe]
  exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ clip μ s (g n), fun n ↦ hclipK_s (g n) (hgK n), hclip_tendsto⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def isonormalLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) (h : H) : Lp ℝ 2 P :=
  (hi.isGaussianProcess.hasGaussianLaw_eval h).memLp_two.toLp (ζ h)

omit [IsProbabilityMeasure P] in
private lemma isonormalLp_coeFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) (h : H) :
    (isonormalLp hi h : Ω → ℝ) =ᵐ[P] ζ h :=
  MemLp.coeFn_toLp _

private lemma isonormalLp_add_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) (a b : ℝ) (h k : H) :
    isonormalLp hi (a • h + b • k) = a • isonormalLp hi h + b • isonormalLp hi k := by
  apply Lp.ext
  have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hi a b h k).1
  filter_upwards [isonormalLp_coeFn hi (a • h + b • k), Lp.coeFn_add (a • isonormalLp hi h) (b • isonormalLp hi k),
    Lp.coeFn_smul a (isonormalLp hi h), Lp.coeFn_smul b (isonormalLp hi k),
    isonormalLp_coeFn hi h, isonormalLp_coeFn hi k, hlin] with ω h1 h2 h3 h4 h5 h6 hlin
  rw [h1, hlin]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h3, h4, h5, h6]

private lemma norm_isonormalLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) (h : H) :
    ‖isonormalLp hi h‖ = ‖h‖ := by
  have hsq : ‖isonormalLp hi h‖ ^ 2 = ‖h‖ ^ 2 := by
    calc ‖isonormalLp hi h‖ ^ 2
        = ∫ ω, ((isonormalLp hi h : Ω → ℝ) ω) ^ 2 ∂P := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1
          ext ω
          simp [sq]
      _ = ∫ ω, (ζ h ω) ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [isonormalLp_coeFn hi h] with ω hω
          rw [hω]
      _ = ‖h‖ ^ 2 := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hi 0 0 h h).2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma isonormalLp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) (h k : H) :
    isonormalLp hi (h - k) = isonormalLp hi h - isonormalLp hi k := by
  have hlin := isonormalLp_add_smul hi 1 (-1) h k
  simpa [sub_eq_add_neg] using hlin

private lemma tendsto_isonormalLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) {u : ℕ → H} {h : H}
    (hu : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n ↦ isonormalLp hi (u n)) atTop (𝓝 (isonormalLp hi h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  refine hu.congr fun n => ?_
  rw [← isonormalLp_sub hi (u n) h, norm_isonormalLp]

private lemma isonormalLp_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hi : IsIsonormal ζ P) : isonormalLp hi (0 : H) = 0 := by
  have h := isonormalLp_add_smul hi 0 0 (0 : H) (0 : H)
  simpa using h

omit [IsProbabilityMeasure P] in
private lemma aestronglyMeasurable_add_lp {F : MeasurableSpace Ω} {f g : Lp ℝ 2 P}
    (hf : AEStronglyMeasurable[F] (f : Ω → ℝ) P) (hg : AEStronglyMeasurable[F] (g : Ω → ℝ) P) :
    AEStronglyMeasurable[F] ((f + g : Lp ℝ 2 P) : Ω → ℝ) P := by
  have hcoef : ((f + g : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] (f : Ω → ℝ) + (g : Ω → ℝ) := Lp.coeFn_add f g
  exact (hf.add hg).congr hcoef.symm

omit [IsProbabilityMeasure P] in
private lemma aestronglyMeasurable_smul_lp {F : MeasurableSpace Ω} (c : ℝ) {f : Lp ℝ 2 P}
    (hf : AEStronglyMeasurable[F] (f : Ω → ℝ) P) :
    AEStronglyMeasurable[F] ((c • f : Lp ℝ 2 P) : Ω → ℝ) P := by
  have hcoef : ((c • f : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => c * (f : Ω → ℝ) ω := by
    filter_upwards [Lp.coeFn_smul c f] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
  exact (hf.const_mul c).congr hcoef.symm

private lemma aestronglyMeasurable_completionWithin_iff {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : MeasurableSpace Ω} (hF : F ≤ m) (f : Ω → ℝ) :
    AEStronglyMeasurable[P.completionWithin F hF] f P ↔ AEStronglyMeasurable[F] f P := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hgm : Measurable[P.completionWithin F hF] g := stronglyMeasurable_iff_measurable.mp hg
    obtain ⟨k, hk, hgk⟩ := (Measure.measurable_completionWithin_iff F hF P g).mp hgm
    exact ⟨k, stronglyMeasurable_iff_measurable.mpr hk, hfg.trans hgk⟩
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g, hg.mono (Measure.le_completionWithin F hF P), hfg⟩

end

private abbrev inducedSpace {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hb : ∀ t, Measurable (B t)) (s : ℝ≥0) : MeasurableSpace Ω :=
  Filtration.induced B hb s

private abbrev supportedSpace {Ω : Type*} {μ : Measure ℝ≥0}
    (ζ : Lp ℝ 2 μ → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  supportedGaussianMeasurableSpace μ ζ (Set.Iic s)

section Past

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The σ-field generated by `B` up to `s` and the σ-field generated by the Gaussian coordinates
supported in `Iic s` have the same almost-everywhere strongly measurable functions and the same
conditional expectations. -/
theorem past {μ : Measure ℝ≥0} [SigmaFinite μ] (hz : μ {0} = 0)
    {B : ℝ≥0 → Ω → ℝ} (hb : ∀ t, Measurable (B t))
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hi : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h))
    (hl : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (s : ℝ≥0) (f : Ω → ℝ) :
    let F := Filtration.induced B hb s
    let G := supportedGaussianMeasurableSpace μ ζ (Set.Iic s)
    (AEStronglyMeasurable[F] f P ↔ AEStronglyMeasurable[G] f P) ∧
      (Integrable f P → P[f | F] =ᵐ[P] P[f | G]) := by
  classical
  let mΩ : MeasurableSpace Ω := (inferInstance : MeasurableSpace Ω)
  let hfin : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) ≠ ∞ := fun t ↦ (hl t).choose
  have hBζ : ∀ t : ℝ≥0, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)) :=
    fun t ↦ (hl t).choose_spec
  let x : ℝ≥0 → Lp ℝ 2 μ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  change (AEStronglyMeasurable[inducedSpace hb s] f P ↔ AEStronglyMeasurable[supportedSpace ζ s] f P) ∧
    (Integrable f P → P[f | inducedSpace hb s] =ᵐ[P] P[f | supportedSpace ζ s])
  have hF : inducedSpace hb s ≤ mΩ := (Filtration.induced B hb).le s
  have hG : supportedSpace ζ s ≤ mΩ := by
    refine iSup₂_le fun h _ ↦ ?_
    exact (hm h).comap_le
  -- `G` is contained in the completion of `F`
  have hG_le : supportedSpace ζ s ≤ P.completionWithin (inducedSpace hb s) hF := by
    refine iSup₂_le fun h hh ↦ ?_
    have hAES : AEStronglyMeasurable[inducedSpace hb s] (ζ h) P := by
      let x_s : {t : ℝ≥0 // t ≤ s} → Lp ℝ 2 μ := fun t ↦ x t.1
      let K_s : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range x_s)
      have hmem : h ∈ (K_s.topologicalClosure : Set (Lp ℝ 2 μ)) :=
        mem_topologicalClosure_span_Ioc_of_supported hz hfin s hh
      rw [Submodule.topologicalClosure_coe] at hmem
      obtain ⟨u, huK, hutend⟩ := mem_closure_iff_seq_limit.mp hmem
      have hmem_span : ∀ v ∈ K_s, AEStronglyMeasurable[inducedSpace hb s] ((isonormalLp hi v : Lp ℝ 2 P) : Ω → ℝ) P := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨t, rfl⟩ := hy
          have hBF : Measurable[inducedSpace hb s] (B t.1) := by
            have hle : MeasurableSpace.comap (B t.1) inferInstance ≤ inducedSpace hb s :=
              le_iSup₂ (f := fun (u : ℝ≥0) (_ : u ≤ s) ↦
                MeasurableSpace.comap (B u) inferInstance) t.1 t.2
            exact measurable_iff_comap_le.mpr hle
          have hB_aes : AEStronglyMeasurable[inducedSpace hb s] (B t.1) P := hBF.stronglyMeasurable.aestronglyMeasurable
          have hcoe : ((isonormalLp hi (x t.1) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] B t.1 := by
            filter_upwards [isonormalLp_coeFn hi (x t.1), hBζ t.1] with ω hω hBω
            rw [hω, ← hBω]
          exact hB_aes.congr hcoe.symm
        | zero =>
          have h0 : isonormalLp hi (0 : Lp ℝ 2 μ) = 0 := isonormalLp_zero hi
          rw [h0]
          exact ((stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable).congr
            (Lp.coeFn_zero (p := 2) (μ := P) (E := ℝ)).symm
        | add a b _ _ ha hb =>
          have hlin := isonormalLp_add_smul hi 1 1 a b
          simp only [one_smul] at hlin
          rw [hlin]
          exact aestronglyMeasurable_add_lp ha hb
        | smul c a _ ha =>
          have hlin := isonormalLp_add_smul hi c 0 a 0
          simp only [zero_smul, add_zero] at hlin
          rw [hlin]
          exact aestronglyMeasurable_smul_lp c ha
      have hmem_lp : ∀ n, AEStronglyMeasurable[inducedSpace hb s] ((isonormalLp hi (u n) : Lp ℝ 2 P) : Ω → ℝ) P :=
        fun n ↦ hmem_span (u n) (huK n)
      have hlim_mem : AEStronglyMeasurable[inducedSpace hb s] ((isonormalLp hi h : Lp ℝ 2 P) : Ω → ℝ) P :=
        (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) hF).mem_of_tendsto
          (tendsto_isonormalLp hi hutend) (Eventually.of_forall hmem_lp)
      exact hlim_mem.congr (isonormalLp_coeFn hi h)
    obtain ⟨g, hg_strong, hζg⟩ := hAES
    have hg_meas : Measurable[inducedSpace hb s] g := stronglyMeasurable_iff_measurable.mp hg_strong
    have hcomp : Measurable[P.completionWithin (inducedSpace hb s) hF] (ζ h) :=
      (Measure.measurable_completionWithin_iff (inducedSpace hb s) hF P (ζ h)).mpr ⟨g, hg_meas, hζg⟩
    exact measurable_iff_comap_le.mp hcomp
  -- `F` is contained in the completion of `G`
  have hF_le : inducedSpace hb s ≤ P.completionWithin (supportedSpace ζ s) hG := by
    refine iSup₂_le fun t ht ↦ ?_
    have hx_supp : x t =ᵐ[μ.restrict (Set.Iic s)ᶜ] 0 := by
      refine (ae_restrict_iff' (μ := μ) (s := (Set.Iic s)ᶜ)
        (p := fun y ↦ (x t : ℝ≥0 → ℝ) y = 0) measurableSet_Iic.compl).mpr ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc 0 t) (hs := measurableSet_Ioc)
        (hμs := hfin t) (c := (1 : ℝ))] with y hy hy_notin
      rw [hy]
      have hy_notin_t : y ∉ Set.Ioc 0 t := fun hm => hy_notin (Set.mem_Iic.2 (hm.2.trans ht))
      exact Set.indicator_of_notMem hy_notin_t _
    have hG_gen : MeasurableSpace.comap (ζ (x t)) inferInstance ≤ supportedSpace ζ s :=
      le_iSup₂ (f := fun (h : Lp ℝ 2 μ) (_ : h =ᵐ[μ.restrict (Set.Iic s)ᶜ] 0) ↦
        MeasurableSpace.comap (ζ h) inferInstance) (x t) hx_supp
    have hG_meas : Measurable[supportedSpace ζ s] (ζ (x t)) := measurable_iff_comap_le.mpr hG_gen
    have hcomp : Measurable[P.completionWithin (supportedSpace ζ s) hG] (B t) :=
      (Measure.measurable_completionWithin_iff (supportedSpace ζ s) hG P (B t)).mpr ⟨ζ (x t), hG_meas, hBζ t⟩
    exact measurable_iff_comap_le.mp hcomp
  constructor
  · constructor
    · intro hf
      have h1 : AEStronglyMeasurable[P.completionWithin (supportedSpace ζ s) hG] f P := hf.mono hF_le
      exact (aestronglyMeasurable_completionWithin_iff hG f).mp h1
    · intro hf
      have h1 : AEStronglyMeasurable[P.completionWithin (inducedSpace hb s) hF] f P := hf.mono hG_le
      exact (aestronglyMeasurable_completionWithin_iff hF f).mp h1
  · intro hf_int
    have hsup_le_G : inducedSpace hb s ⊔ supportedSpace ζ s ≤ P.completionWithin (supportedSpace ζ s) hG :=
      sup_le hF_le (Measure.le_completionWithin (supportedSpace ζ s) hG P)
    have hsup_le_F : inducedSpace hb s ⊔ supportedSpace ζ s ≤ P.completionWithin (inducedSpace hb s) hF :=
      sup_le (Measure.le_completionWithin (inducedSpace hb s) hF P) hG_le
    have h1 : P[f | inducedSpace hb s ⊔ supportedSpace ζ s] =ᵐ[P] P[f | supportedSpace ζ s] :=
      Kallenberg.Internal.Exchangeability.condExp_ae_eq_of_le_completionWithin hG (sup_le hF hG) le_sup_right hsup_le_G hf_int
    have h2 : P[f | inducedSpace hb s ⊔ supportedSpace ζ s] =ᵐ[P] P[f | inducedSpace hb s] :=
      Kallenberg.Internal.Exchangeability.condExp_ae_eq_of_le_completionWithin hF (sup_le hF hG) le_sup_left hsup_le_F hf_int
    exact h2.symm.trans h1

end Past

section ExtendHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma nu_real_Ioc (t : ℝ≥0) :
    (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))) (Set.Ioc 0 t) = ((min t 1 : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.restrict_apply measurableSet_Ioc]
  have hset : Set.Ioc 0 t ∩ Set.Iic (1 : ℝ≥0) = Set.Ioc 0 (min t 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]
    tauto
  rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simp

private lemma nu_real_singleton :
    (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))) {0} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton 0)]
  have hset : ({0} : Set ℝ≥0) ∩ Set.Iic (1 : ℝ≥0) = {0} := by
    ext x; simp
  rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]

private lemma sigmaFinite_nu_real :
    SigmaFinite (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  infer_instance

end ExtendHelpers

section Extend

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A centered Gaussian process with covariance `min (min s t) 1` extends to an isonormal Gaussian
process on `L²` of Lebesgue measure on `[0, 1]`, by continuous extension from the initial interval
indicators. -/
theorem extend {B : ℝ≥0 → Ω → ℝ} (hg : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ w, B t w ∂P = 0)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) :
    ∃ ζ : Lp ℝ 2 ν₁ → Ω → ℝ, IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧
      ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := by
  classical
  have hν_sigma : SigmaFinite ν₁ := sigmaFinite_nu_real
  have hν0 : ν₁ {0} = 0 := nu_real_singleton
  have hνfin : ∀ t : ℝ≥0, ν₁ (Set.Ioc 0 t) ≠ ∞ := fun t ↦ by
    rw [nu_real_Ioc t]
    exact ENNReal.coe_ne_top
  let x : ℝ≥0 → Lp ℝ 2 ν₁ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hνfin t) (1 : ℝ)
  let y : ℝ≥0 → Lp ℝ 2 P := fun t ↦ (hg.hasGaussianLaw_eval t).memLp_two.toLp (B t)
  have hy_coeFn (t : ℝ≥0) : (y t : Ω → ℝ) =ᵐ[P] B t := MemLp.coeFn_toLp _
  have hxy (s t : ℝ≥0) : inner ℝ (y s) (y t) = ((min (min s t) 1 : ℝ≥0) : ℝ) := by
    rw [L2.inner_def]
    have h1 : ∫ ω, inner ℝ ((y s : Ω → ℝ) ω) ((y t : Ω → ℝ) ω) ∂P = ∫ ω, B s ω * B t ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hy_coeFn s, hy_coeFn t] with ω hsω htω
      rw [hsω, htω]
      simp [mul_comm]
    rw [h1]
    have hcov := covariance_eq_sub (hg.hasGaussianLaw_eval s).memLp_two (hg.hasGaussianLaw_eval t).memLp_two
    rw [h0 s, h0 t] at hcov
    simp only [mul_zero, sub_zero] at hcov
    have hcov' : cov[B s, B t; P] = ∫ ω, B s ω * B t ω ∂P := by
      simpa [Pi.mul_apply] using hcov
    rw [← hcov']
    exact hc s t
  have hxx (s t : ℝ≥0) : inner ℝ (x s) (x t) = ((min (min s t) 1 : ℝ≥0) : ℝ) := by
    change inner ℝ (indicatorConstLp 2 measurableSet_Ioc (hνfin s) (1 : ℝ))
      (indicatorConstLp 2 measurableSet_Ioc (hνfin t) (1 : ℝ)) = _
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hμs := hνfin s) (hμt := hνfin t)]
    have hset : Set.Ioc 0 s ∩ Set.Ioc 0 t = Set.Ioc 0 (min s t) := by
      ext z
      rw [Set.mem_inter_iff, mem_Ioc_min_iff t s z, and_comm]
    rw [hset, measureReal_def, nu_real_Ioc (min s t), ENNReal.coe_toReal]
  have hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
    dense_span_Ioc hν0 hνfin
  have hgram : ∀ s t : ℝ≥0,
      inner ℝ (y s) (y t) = 1 * inner ℝ ((ContinuousLinearMap.id ℝ (Lp ℝ 2 ν₁)) (x s))
        ((ContinuousLinearMap.id ℝ (Lp ℝ 2 ν₁)) (x t)) := by
    intro s t
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, one_mul]
    exact (hxy s t).trans (hxx s t).symm
  obtain ⟨J, hJx, hJnorm⟩ :=
    Kallenberg.Internal.WienerChaos.GramLift.extend x y (ContinuousLinearMap.id ℝ (Lp ℝ 2 ν₁)) 1 zero_le_one hd hgram
  have hJnorm' (z : Lp ℝ 2 ν₁) : ‖J z‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa using hJnorm z
  let ζ : Lp ℝ 2 ν₁ → Ω → ℝ := fun h ↦ (J h : Ω → ℝ)
  have hζm : ∀ h, Measurable (ζ h) := fun h ↦ (Lp.stronglyMeasurable (J h)).measurable
  let K : Submodule ℝ (Lp ℝ 2 ν₁) := Submodule.span ℝ (Set.range x)
  -- Characteristic function identity on K
  have hchar_span (h : Lp ℝ 2 ν₁) (hh : h ∈ K) (u : ℝ) :
      charFun (P.map (ζ h)) u = Complex.exp (-(u ^ 2 * ‖h‖ ^ 2 : ℝ) / 2 : ℂ) := by
    -- write `h` as a finite linear combination
    have hrange : (Finsupp.linearCombination ℝ x).range = K :=
      Finsupp.range_linearCombination ℝ
    rw [← hrange] at hh
    obtain ⟨a, rfl⟩ := hh
    let s : Finset ℝ≥0 := a.support
    have hlin_comb : Finsupp.linearCombination ℝ x a = ∑ t ∈ s, a t • x t := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, s]
    have hJh : J (Finsupp.linearCombination ℝ x a) = ∑ t ∈ s, a t • y t := by
      rw [hlin_comb]
      simp [map_sum, map_smul, hJx]
    -- the finite combination of `B`
    let η : Ω → ℝ := fun ω ↦ ∑ t ∈ s, a t * B t ω
    have hJh_coe : ((J (Finsupp.linearCombination ℝ x a) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] η := by
      rw [hJh]
      have h2 : ∀ᵐ ω ∂P, ∀ t ∈ s, ((a t • y t : Lp ℝ 2 P) : Ω → ℝ) ω = a t * B t ω :=
        (Finset.eventually_all s).2 fun t _ ↦ by
          filter_upwards [Lp.coeFn_smul (a t) (y t), hy_coeFn t] with ω hω hyω
          rw [hω, Pi.smul_apply, smul_eq_mul, hyω]
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun t ↦ a t • y t), h2] with ω h1ω h2ω
      rw [h1ω, Finset.sum_congr rfl fun t ht ↦ h2ω t ht]
    have hη_gauss : HasGaussianLaw η P := by
      have hproc : IsGaussianProcess (fun t ω ↦ a t * B t ω) P := by
        simpa [smul_eq_mul] using hg.smul a
      simpa [η] using hproc.hasGaussianLaw_fun_sum (I := s)
    have hB_int (t : ℝ≥0) : Integrable (B t) P :=
      (hg.hasGaussianLaw_eval t).memLp_two.integrable (by norm_num)
    have hη_mean : ∫ ω, η ω ∂P = 0 := by
      simp only [η]
      rw [integral_finsetSum s (fun t _ ↦ (hB_int t).const_mul (a t))]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [integral_const_mul, h0 t, mul_zero]
    have hη_mem : MemLp η 2 P := MemLp.ae_eq hJh_coe (Lp.memLp (J (Finsupp.linearCombination ℝ x a)))
    have hη_sq : ∫ ω, η ω ^ 2 ∂P = ‖J (Finsupp.linearCombination ℝ x a)‖ ^ 2 := by
      have h1 : ∫ ω, η ω ^ 2 ∂P =
          ∫ ω, ((J (Finsupp.linearCombination ℝ x a) : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hJh_coe] with ω hω
        rw [hω]
      rw [h1]
      calc ∫ ω, ((J (Finsupp.linearCombination ℝ x a) : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 ∂P
          = ∫ ω, inner ℝ (((J (Finsupp.linearCombination ℝ x a) : Lp ℝ 2 P) : Ω → ℝ) ω)
              (((J (Finsupp.linearCombination ℝ x a) : Lp ℝ 2 P) : Ω → ℝ) ω) ∂P := by
            congr 1
            ext ω
            simp [sq]
        _ = inner ℝ (J (Finsupp.linearCombination ℝ x a)) (J (Finsupp.linearCombination ℝ x a)) :=
            (L2.inner_def _ _).symm
        _ = ‖J (Finsupp.linearCombination ℝ x a)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hη_var : Var[η; P] = ‖Finsupp.linearCombination ℝ x a‖ ^ 2 := by
      have hη_sq' : ∫ ω, (η ^ 2) ω ∂P = ‖J (Finsupp.linearCombination ℝ x a)‖ ^ 2 := by
        simpa [Pi.pow_apply] using hη_sq
      rw [ProbabilityTheory.variance_eq_sub hη_mem, hη_mean, hη_sq', hJnorm']
      ring

    have hη_law : P.map η = gaussianReal 0 (‖Finsupp.linearCombination ℝ x a‖ ^ 2).toNNReal := by
      have hmean_map : (P.map η)[id] = 0 := by
        change ∫ x, id x ∂(P.map η) = 0
        rw [integral_map hη_gauss.aemeasurable (by fun_prop)]
        exact hη_mean
      have hvar_map : Var[id; P.map η] = ‖Finsupp.linearCombination ℝ x a‖ ^ 2 := by
        rw [variance_map (measurable_id.aemeasurable) hη_gauss.aemeasurable]
        simpa using hη_var
      have h := IsGaussian.eq_gaussianReal (P.map η) hη_gauss.isGaussian_map
      rw [hmean_map, hvar_map] at h
      exact h
    have hmap_ζ_η : P.map (ζ (Finsupp.linearCombination ℝ x a)) = P.map η :=
      Measure.map_congr hJh_coe
    rw [hmap_ζ_η, hη_law, ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    congr 1
    push_cast
    ring
  -- Extension to all `h` by continuity
  have hchar_all (h : Lp ℝ 2 ν₁) (u : ℝ) :
      charFun (P.map (ζ h)) u = Complex.exp (-(u ^ 2 * ‖h‖ ^ 2 : ℝ) / 2 : ℂ) := by
    have hchar_eq_integral (k : Lp ℝ 2 ν₁) :
        charFun (P.map (ζ k)) u =
          ∫ ω in Set.univ, Complex.exp (Complex.I * ((u • J k : Lp ℝ 2 P) : Ω → ℝ) ω) ∂P := by
      rw [charFun_apply_real, integral_map (hζm k).aemeasurable (by fun_prop), setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul u (J k)] with ω hω
      have hω' : ((u • J k : Lp ℝ 2 P) : Ω → ℝ) ω = u * ζ k ω := by
        simpa [ζ, Pi.smul_apply, smul_eq_mul] using hω
      rw [hω']
      congr 1
      push_cast
      ring
    have hcont_left : Continuous fun k : Lp ℝ 2 ν₁ ↦
        ∫ ω in Set.univ, Complex.exp (Complex.I * ((u • J k : Lp ℝ 2 P) : Ω → ℝ) ω) ∂P := by
      have hJcont : Continuous fun k : Lp ℝ 2 ν₁ ↦ u • J k := by
        fun_prop
      exact (Kallenberg.Internal.BrownianCalculus.continuous_setIntegral_exp Set.univ).comp hJcont
    have hcont_right : Continuous fun k : Lp ℝ 2 ν₁ ↦
        Complex.exp (-(u ^ 2 * ‖k‖ ^ 2 : ℝ) / 2 : ℂ) := by
      fun_prop
    have hdense : Dense (K : Set (Lp ℝ 2 ν₁)) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hd]
      simp
    have heq : (fun k : Lp ℝ 2 ν₁ ↦
        ∫ ω in Set.univ, Complex.exp (Complex.I * ((u • J k : Lp ℝ 2 P) : Ω → ℝ) ω) ∂P) =
        fun k : Lp ℝ 2 ν₁ ↦ Complex.exp (-(u ^ 2 * ‖k‖ ^ 2 : ℝ) / 2 : ℂ) :=
      Continuous.ext_on hdense hcont_left hcont_right (fun k hk ↦ by
        rw [← hchar_eq_integral k]
        exact hchar_span k hk u)
    rw [hchar_eq_integral h]
    exact congrFun heq h
  -- Gaussian law of every coordinate
  have hζ_map_eq (h : Lp ℝ 2 ν₁) :
      P.map (ζ h) = gaussianReal 0 (‖h‖ ^ 2).toNNReal := by
    refine Measure.ext_of_charFun ?_
    funext u
    rw [hchar_all h u, ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    congr 1
    push_cast
    ring
  have hζ_law (h : Lp ℝ 2 ν₁) : HasGaussianLaw (ζ h) P := by
    refine ⟨(hζm h).aemeasurable, ?_⟩
    rw [hζ_map_eq h]
    infer_instance
  have hζ_int (h : Lp ℝ 2 ν₁) : ∫ ω, ζ h ω ∂P = 0 := by
    have hmap : ∫ ω, ζ h ω ∂P = ∫ x, x ∂(P.map (ζ h)) := by
      simpa only [id_eq] using (integral_map (hζm h).aemeasurable
        (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) (P.map (ζ h)))).symm
    rw [hmap, hζ_map_eq h, ProbabilityTheory.integral_id_gaussianReal]
  have hζ_cov (h k : Lp ℝ 2 ν₁) : cov[ζ h, ζ k; P] = inner ℝ h k := by
    have hcov_eq : cov[ζ h, ζ k; P] = ∫ ω, ζ h ω * ζ k ω ∂P := by
      rw [covariance_eq_sub (hζ_law h).memLp_two (hζ_law k).memLp_two]
      simp [hζ_int h, hζ_int k]
    rw [hcov_eq]
    have hinner_J : inner ℝ (J h) (J k) = ∫ ω, ζ h ω * ζ k ω ∂P := by
      rw [L2.inner_def]
      congr 1
      ext ω
      simp [ζ, mul_comm]
    rw [← hinner_J]
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (J h) (J k),
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two h k]
    have hadd : J h + J k = J (h + k) := (map_add J h k).symm
    rw [hadd]
    simp only [← sq, hJnorm']
  have hζ_gp : IsGaussianProcess ζ P := by
    rw [Kallenberg.isGaussianProcess_iff_linearCombination]
    intro n t c
    let h : Lp ℝ 2 ν₁ := ∑ i : Fin n, c i • t i
    have hJh : J h = ∑ i : Fin n, c i • J (t i) := by
      simp [h, map_sum, map_smul]
    have hcoe : (ζ h : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i : Fin n, c i * ζ (t i) ω := by
      have h1 : ((J h : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ ∑ i : Fin n, ((c i • J (t i) : Lp ℝ 2 P) : Ω → ℝ) ω := by
        rw [hJh]
        exact Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • J (t i))
      have h2 : ∀ᵐ ω ∂P, ∀ i : Fin n, ((c i • J (t i) : Lp ℝ 2 P) : Ω → ℝ) ω = c i * ζ (t i) ω := by
        filter_upwards [Finset.eventually_all (Finset.univ : Finset (Fin n)) |>.2 fun i _ ↦ by
          filter_upwards [Lp.coeFn_smul (c i) (J (t i))] with ω hω
          simpa [ζ, Pi.smul_apply, smul_eq_mul] using hω] with ω hω
        simpa using hω
      filter_upwards [h1, h2] with ω h1ω h2ω
      change ((J h : Lp ℝ 2 P) : Ω → ℝ) ω = _
      rw [h1ω]
      exact Finset.sum_congr rfl fun i _ ↦ h2ω i
    exact (hζ_law h).congr hcoe
  refine ⟨ζ, ⟨hζ_gp, hζ_int, hζ_cov⟩, hζm, ?_⟩
  intro t
  refine ⟨hνfin t, ?_⟩
  have hJxt : ζ (x t) = (y t : Ω → ℝ) := by
    change ((J (x t) : Lp ℝ 2 P) : Ω → ℝ) = (y t : Ω → ℝ)
    rw [hJx t]
  filter_upwards [hy_coeFn t] with ω hω
  change B t ω = ζ (x t) ω
  rw [hJxt, ← hω]

end Extend

end Kallenberg.Internal.MalliavinCalculus.BrownianKernels
