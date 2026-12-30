/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Bases

/-! # Auxiliary results: Measurable versions and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Check of `IsLpProcessVersion`: the zero process represents the zero random element. -/
theorem isLpProcessVersion_zero {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) :
    IsLpProcessVersion ζ P (0 : T → Ω → ℝ) (0 : Ω → Lp ℝ 2 μ) := by
  refine ⟨?_, ?_, memGaussianLp_zero ζ 2 P, ?_⟩
  · exact MemLp.zero
  · exact stronglyMeasurable_zero.aestronglyMeasurable
  · intro h
    simp

/-- For a process version, almost every sample path represents the random `L²` class. -/
theorem ProcessRealization.section {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (h : IsLpProcessVersion ζ P X Y) :
    ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y ω) := by
  have hmp : MeasurePreserving Prod.swap (P.prod μ) (μ.prod P) :=
    Measure.measurePreserving_swap (μ := P) (ν := μ)
  have hX' : MemLp (fun p : Ω × T ↦ X p.2 p.1) 2 (P.prod μ) := by
    simpa [Function.comp_def, Function.uncurry] using h.1.comp_measurePreserving hmp
  let f : Lp ℝ 2 (P.prod μ) := hX'.toLp (fun p : Ω × T ↦ X p.2 p.1)
  have hf : (f : Ω × T → ℝ) =ᵐ[P.prod μ] (fun p : Ω × T ↦ X p.2 p.1) :=
    MemLp.coeFn_toLp hX'
  obtain ⟨e, he⟩ := SectionIsometry.sections P μ
  have hsec : ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(e f ω) := by
    filter_upwards [he f, Measure.ae_ae_of_ae_prod hf] with ω hω hfω
    have hfω' : (fun t ↦ f (ω, t)) =ᵐ[μ] (fun t ↦ X t ω) := hfω
    exact hfω'.symm.trans hω
  have horth (φ : Lp ℝ 2 μ) : ∀ᵐ ω ∂P, inner ℝ (e f ω - Y ω) φ = 0 := by
    filter_upwards [hsec, h.2.2.2 φ] with ω hsecω hpairω
    have h1 : ∫ t, φ t * X t ω ∂μ = ∫ t, φ t * (e f ω t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsecω] with t ht
      rw [ht]
    have h2 : ∫ t, φ t * (e f ω t) ∂μ = inner ℝ (e f ω) φ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards with t
      rw [Real.inner_apply, mul_comm]
    rw [inner_sub_left, ← h2, ← h1, hpairω, sub_self]
  have hg : AEStronglyMeasurable (fun ω ↦ e f ω - Y ω) P :=
    (Lp.aestronglyMeasurable (e f)).sub h.2.2.1.1.aestronglyMeasurable
  obtain ⟨t, htsep, htae⟩ := AEStronglyMeasurable.isSeparable_ae_range hg
  obtain ⟨c, hccount, hct⟩ := htsep
  have hcount : ∀ᵐ ω ∂P, ∀ h ∈ c, inner ℝ (e f ω - Y ω) h = 0 := by
    rw [MeasureTheory.ae_ball_iff hccount]
    intro h _
    exact horth h
  have hYeq : ∀ᵐ ω ∂P, e f ω = Y ω := by
    filter_upwards [hcount, htae] with ω hω hmemω
    have hclosed : IsClosed {h : Lp ℝ 2 μ | inner ℝ (e f ω - Y ω) h = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hcsub : c ⊆ {h : Lp ℝ 2 μ | inner ℝ (e f ω - Y ω) h = 0} := fun h hh ↦ hω h hh
    have hmemcl : e f ω - Y ω ∈ closure c := hct hmemω
    have hself : inner ℝ (e f ω - Y ω) (e f ω - Y ω) = 0 :=
      closure_minimal hcsub hclosed hmemcl
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  filter_upwards [hsec, hYeq] with ω hsecω heqω
  rwa [heqω] at hsecω

/-- The joint `L²(μ ⊗ P)` norm of a version equals its `L²(P; L²(μ))` norm. -/
theorem ProcessRealization.norm {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (h : IsLpProcessVersion ζ P X Y) :
    eLpNorm (Function.uncurry X) 2 (μ.prod P) = eLpNorm Y 2 P := by
  have hsec := ProcessRealization.section h
  have hXasm : AEStronglyMeasurable (Function.uncurry X) (μ.prod P) := h.1.aestronglyMeasurable
  have hYasm : AEStronglyMeasurable Y P := h.2.2.1.1.aestronglyMeasurable
  have hmeas : AEMeasurable (fun z : T × Ω ↦ ‖Function.uncurry X z‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
    have h1 : AEMeasurable (fun z : T × Ω ↦ ‖Function.uncurry X z‖ₑ) (μ.prod P) :=
      hXasm.aemeasurable.enorm
    simpa only [ENNReal.rpow_natCast] using h1.pow_const 2
  have hinner : ∀ᵐ ω ∂P,
      ∫⁻ t, ‖X t ω‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ t, ‖(Y ω : T → ℝ) t‖ₑ ^ (2 : ℝ) ∂μ := by
    filter_upwards [hsec] with ω hsecω
    apply lintegral_congr_ae
    filter_upwards [hsecω] with t ht
    rw [ht]
  have hYslice (ω : Ω) :
      ∫⁻ t, ‖(Y ω : T → ℝ) t‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm (Y ω) 2 μ ^ (2 : ℝ) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
      (Lp.aestronglyMeasurable (Y ω))).symm
  have hL : eLpNorm (Function.uncurry X) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ z, ‖Function.uncurry X z‖ₑ ^ (2 : ℝ) ∂(μ.prod P) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hXasm
  have hR : eLpNorm Y 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hYasm
  have hpow : eLpNorm (Function.uncurry X) 2 (μ.prod P) ^ (2 : ℝ) =
      eLpNorm Y 2 P ^ (2 : ℝ) := by
    rw [hL, lintegral_prod_symm _ hmeas]
    simp only [Function.uncurry]
    rw [lintegral_congr_ae hinner]
    simp_rw [hYslice]
    have hfun : (fun ω ↦ eLpNorm (Y ω) 2 μ ^ (2 : ℝ)) = fun ω ↦ ‖Y ω‖ₑ ^ (2 : ℝ) := by
      funext ω
      rw [Lp.enorm_def (Y ω)]
    rw [hfun, ← hR]
  exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) hpow

/-- The joint `L²(μ ⊗ P)` norm of the difference of two versions equals the `L²(P; L²(μ))` norm of
the difference of their random elements. -/
theorem ProcessRealization.norm_sub {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : T → Ω → ℝ} {Y₁ Y₂ : Ω → Lp ℝ 2 μ}
    (h₁ : IsLpProcessVersion ζ P X₁ Y₁) (h₂ : IsLpProcessVersion ζ P X₂ Y₂) :
    eLpNorm (Function.uncurry X₁ - Function.uncurry X₂) 2 (μ.prod P) =
      eLpNorm (Y₁ - Y₂) 2 P := by
  have hmem : MemLp (Function.uncurry (X₁ - X₂)) 2 (μ.prod P) := h₁.1.sub h₂.1
  have hasm : AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      (Function.uncurry (X₁ - X₂)) (μ.prod P) := h₁.2.1.sub h₂.2.1
  have hY : MemGaussianLp ζ (Y₁ - Y₂) 2 P :=
    ⟨h₁.2.2.1.1.sub h₂.2.2.1.1, h₁.2.2.1.2.sub h₂.2.2.1.2⟩
  have hpair : ∀ φ : Lp ℝ 2 μ, (fun ω ↦ ∫ t, φ t * (X₁ - X₂) t ω ∂μ) =ᵐ[P]
      (fun ω ↦ inner ℝ ((Y₁ - Y₂) ω) φ) := by
    intro φ
    have hs₁ := ProcessRealization.section h₁
    have hs₂ := ProcessRealization.section h₂
    filter_upwards [hs₁, hs₂] with ω hω₁ hω₂
    have hsub : (fun t ↦ (X₁ - X₂) t ω) =ᵐ[μ] ⇑((Y₁ - Y₂) ω) := by
      have hcoe : ⇑((Y₁ - Y₂) ω) =ᵐ[μ] (fun t ↦ X₁ t ω - X₂ t ω) := by
        have h1 : ⇑((Y₁ - Y₂) ω) =ᵐ[μ] (⇑(Y₁ ω) - ⇑(Y₂ ω)) :=
          Lp.coeFn_sub (Y₁ ω) (Y₂ ω)
        filter_upwards [h1, hω₁, hω₂] with t ht h1t h2t
        rw [ht, h1t, h2t]
        rfl
      exact hcoe.symm
    rw [show ∫ t, φ t * (X₁ - X₂) t ω ∂μ =
        ∫ t, φ t * ⇑((Y₁ - Y₂) ω) t ∂μ from by
      apply integral_congr_ae
      filter_upwards [hsub] with t ht
      rw [ht]]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with t
    rw [Real.inner_apply, mul_comm]
  have hdiff : IsLpProcessVersion ζ P (X₁ - X₂) (Y₁ - Y₂) := ⟨hmem, hasm, hY, hpair⟩
  have huncurry : Function.uncurry (X₁ - X₂) = Function.uncurry X₁ - Function.uncurry X₂ := by
    funext p
    rfl
  rw [← huncurry]
  exact ProcessRealization.norm hdiff

/-- The product of a measure with a trimmed measure is the trim of the product measure to the
product σ-algebra. -/
private lemma prod_trim_eq_trim_prod {Ω T : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [mT : MeasurableSpace T]
    {μ : Measure T} {P : Measure Ω} [hP : IsProbabilityMeasure P] (hm : m ≤ m0) :
    @Measure.prod T Ω mT m μ (P.trim hm) =
      @Measure.trim (T × Ω) (@Prod.instMeasurableSpace T Ω mT m)
        (@Prod.instMeasurableSpace T Ω mT m0) (μ.prod P)
        (sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)) := by
  have : IsFiniteMeasure P := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hhm : @Prod.instMeasurableSpace T Ω mT m ≤ @Prod.instMeasurableSpace T Ω mT m0 :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)
  refine @Measure.ext (T × Ω) (@Prod.instMeasurableSpace T Ω mT m) _ _ ?_
  intro s hs
  rw [trim_measurableSet_eq hhm hs,
    @Measure.prod_apply T Ω mT m μ (P.trim hm) inferInstance s hs,
    @Measure.prod_apply T Ω mT m0 μ P inferInstance s (hhm s hs)]
  apply lintegral_congr
  intro t
  exact trim_measurableSet_eq hm ((@measurable_prodMk_left T Ω mT m t) hs)

/-- Comparison of the `L²` norms of a strongly measurable function and its coordinate swap, between
the trimmed product and the original product. -/
private lemma eLpNorm_swap_of_stronglyMeasurable {Ω T : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [mT : MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [hP : IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : Ω × T → ℝ}
    (hF : StronglyMeasurable[@Prod.instMeasurableSpace Ω T m mT] F) :
    @eLpNorm (T × Ω) ℝ _ _ (@Prod.instMeasurableSpace T Ω mT m0)
        (fun p : T × Ω ↦ F p.swap) 2 (μ.prod P) =
      @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T m mT)
        F 2 (@Measure.prod Ω T m mT (P.trim hm) μ) := by
  have hhm : @Prod.instMeasurableSpace T Ω mT m ≤ @Prod.instMeasurableSpace T Ω mT m0 :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)
  have hswap_sm : StronglyMeasurable[@Prod.instMeasurableSpace T Ω mT m]
      (fun p : T × Ω ↦ F p.swap) :=
    hF.comp_measurable measurable_swap
  have hX_trim : AEStronglyMeasurable[@Prod.instMeasurableSpace T Ω mT m]
      (fun p : T × Ω ↦ F p.swap) ((μ.prod P).trim hhm) := by
    rw [← prod_trim_eq_trim_prod hm]
    exact hswap_sm.aestronglyMeasurable
  have hX_small : AEStronglyMeasurable[@Prod.instMeasurableSpace T Ω mT m]
      (fun p : T × Ω ↦ F p.swap) (μ.prod P) := by
    obtain ⟨g, hgsm, hgeq⟩ := hX_trim
    exact ⟨g, hgsm, ae_of_ae_trim hhm hgeq⟩
  have hX_asm : AEStronglyMeasurable[@Prod.instMeasurableSpace T Ω mT m0]
      (fun p : T × Ω ↦ F p.swap) (μ.prod P) :=
    hX_small.mono hhm
  have hmeasX : @AEMeasurable (T × Ω) ℝ≥0∞ _ (@Prod.instMeasurableSpace T Ω mT m0)
      (fun z : T × Ω ↦ ‖(fun p : T × Ω ↦ F p.swap) z‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
    have h1 : @AEMeasurable (T × Ω) ℝ≥0∞ _ (@Prod.instMeasurableSpace T Ω mT m0)
        (fun z : T × Ω ↦ ‖(fun p : T × Ω ↦ F p.swap) z‖ₑ) (μ.prod P) :=
      hX_asm.aemeasurable.enorm
    have h2 : @AEMeasurable (T × Ω) ℝ≥0∞ _ (@Prod.instMeasurableSpace T Ω mT m0)
        (fun z : T × Ω ↦ ‖(fun p : T × Ω ↦ F p.swap) z‖ₑ ^ (2 : ℕ)) (μ.prod P) :=
      h1.pow_const 2
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using h2
  have hFmeas : Measurable[@Prod.instMeasurableSpace Ω T m mT] F := hF.measurable
  have hfm : Measurable[@Prod.instMeasurableSpace Ω T m mT]
      (fun z : Ω × T ↦ ‖F z‖ₑ ^ (2 : ℝ)) := by
    have h1 : Measurable[@Prod.instMeasurableSpace Ω T m mT]
        (fun z : Ω × T ↦ ‖F z‖ₑ) :=
      @Measurable.enorm (Ω × T) ℝ _ _ _ _ (@Prod.instMeasurableSpace Ω T m mT) F hFmeas
    have h2 : Measurable[@Prod.instMeasurableSpace Ω T m mT]
        (fun z : Ω × T ↦ ‖F z‖ₑ ^ (2 : ℕ)) := h1.pow_const 2
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using h2
  have hg : Measurable[m] (fun ω ↦ ∫⁻ t, ‖F (ω, t)‖ₑ ^ (2 : ℝ) ∂μ) :=
    @Measurable.lintegral_prod_right' Ω T m mT μ inferInstance
      (fun z : Ω × T ↦ ‖F z‖ₑ ^ (2 : ℝ)) hfm
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  have : IsFiniteMeasure P := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hXpow : @eLpNorm (T × Ω) ℝ _ _ (@Prod.instMeasurableSpace T Ω mT m0)
      (fun p : T × Ω ↦ F p.swap) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ ω, ∫⁻ t, ‖F (ω, t)‖ₑ ^ (2 : ℝ) ∂μ ∂P := by
    rw [show @eLpNorm (T × Ω) ℝ _ _ (@Prod.instMeasurableSpace T Ω mT m0)
          (fun p : T × Ω ↦ F p.swap) 2 (μ.prod P) ^ (2 : ℝ) =
        ∫⁻ z : T × Ω, ‖(fun p : T × Ω ↦ F p.swap) z‖ₑ ^ (2 : ℝ) ∂(μ.prod P) from by
      simpa using @eLpNorm_nnreal_pow_eq_lintegral (T × Ω) ℝ
        (@Prod.instMeasurableSpace T Ω mT m0) _ (μ.prod P) _
        (fun p : T × Ω ↦ F p.swap) 2 (by norm_num) hX_asm]
    rw [lintegral_prod_symm _ hmeasX]
    apply lintegral_congr
    intro ω
    apply lintegral_congr
    intro t
    rfl
  have hFpow : @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T m mT)
      F 2 (@Measure.prod Ω T m mT (P.trim hm) μ) ^ (2 : ℝ) =
      ∫⁻ ω, ∫⁻ t, ‖F (ω, t)‖ₑ ^ (2 : ℝ) ∂μ ∂P := by
    have hFasm : AEStronglyMeasurable[@Prod.instMeasurableSpace Ω T m mT] F
        (@Measure.prod Ω T m mT (P.trim hm) μ) :=
      hF.aestronglyMeasurable (μ := @Measure.prod Ω T m mT (P.trim hm) μ)
    rw [show @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T m mT)
          F 2 (@Measure.prod Ω T m mT (P.trim hm) μ) ^ (2 : ℝ) =
        ∫⁻ z : Ω × T, ‖F z‖ₑ ^ (2 : ℝ)
          ∂(@Measure.prod Ω T m mT (P.trim hm) μ) from by
      simpa using @eLpNorm_nnreal_pow_eq_lintegral (Ω × T) ℝ
        (@Prod.instMeasurableSpace Ω T m mT) _ (@Measure.prod Ω T m mT (P.trim hm) μ) _
        F 2 (by norm_num) hFasm]
    rw [@lintegral_prod Ω T m mT (P.trim hm) μ inferInstance
      (fun z : Ω × T ↦ ‖F z‖ₑ ^ (2 : ℝ)) hfm.aemeasurable,
      @lintegral_trim Ω m m0 P hm (fun ω ↦ ∫⁻ t, ‖F (ω, t)‖ₑ ^ (2 : ℝ) ∂μ) hg]
  exact hXpow.trans hFpow.symm

/-- The pairing condition of `IsLpProcessVersion` follows from almost sure equality of the sections.
-/
private lemma pairing_of_section {Ω T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} {P : Measure Ω} {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hsec : ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y ω)) :
    ∀ φ : Lp ℝ 2 μ, (fun ω ↦ ∫ t, φ t * X t ω ∂μ) =ᵐ[P]
      (fun ω ↦ inner ℝ (Y ω) φ) := by
  intro φ
  filter_upwards [hsec] with ω hω
  rw [show ∫ t, φ t * X t ω ∂μ = ∫ t, φ t * ⇑(Y ω) t ∂μ from by
    apply integral_congr_ae
    filter_upwards [hω] with t ht
    rw [ht]]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.inner_apply, mul_comm]

/-- Every square-integrable random class measurable for the generated σ-field has a jointly
measurable process version. -/
theorem ProcessRealization.realize {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P]
    (hm : ∀ h, Measurable (ζ h)) {Y : Ω → Lp ℝ 2 μ} (h : MemGaussianLp ζ Y 2 P) :
    ∃ X : T → Ω → ℝ, IsLpProcessVersion ζ P X Y := by
  have hm_le : processMeasurableSpace ζ ≤ m := processMeasurableSpace_le hm
  have : IsFiniteMeasure P := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (P.trim hm_le) := isFiniteMeasure_trim hm_le
  let Y₀ : Ω → Lp ℝ 2 μ := h.2.mk Y
  have hY₀_sm : StronglyMeasurable[processMeasurableSpace ζ] Y₀ := h.2.stronglyMeasurable_mk
  have hY₀_ae : Y =ᵐ[P] Y₀ := h.2.ae_eq_mk
  have hY₀_mem : MemLp Y₀ 2 P := MemLp.ae_eq hY₀_ae h.1
  have hY₀_trim : MemLp Y₀ 2 (P.trim hm_le) := by
    rw [memLp_iff]
    rw [@eLpNorm_trim Ω (Lp ℝ 2 μ) (processMeasurableSpace ζ) m 2 P _ _ hm_le Y₀ hY₀_sm]
    exact hY₀_mem
  let Ytr : Lp (Lp ℝ 2 μ) 2 (P.trim hm_le) := hY₀_trim.toLp Y₀
  have hYtr_coe : (Ytr : Ω → Lp ℝ 2 μ) =ᵐ[P.trim hm_le] Y₀ := MemLp.coeFn_toLp hY₀_trim
  obtain ⟨e, he⟩ := @SectionIsometry.sections Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T) (P.trim hm_le) μ inferInstance inferInstance
  let F : Lp ℝ 2 (@Measure.prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) := e.symm Ytr
  have hF_sec : ∀ᵐ ω ∂P.trim hm_le,
      (fun t ↦ (F : Ω × T → ℝ) (ω, t)) =ᵐ[μ] ⇑(Y₀ ω) := by
    filter_upwards [he F, hYtr_coe] with ω hω hcoew
    have h1 : (fun t ↦ (F : Ω × T → ℝ) (ω, t)) =ᵐ[μ] ⇑(Ytr ω) := by
      simpa [F, e.apply_symm_apply] using hω
    rw [hcoew] at h1
    exact h1
  let X : T → Ω → ℝ := fun t ω ↦ (F : Ω × T → ℝ) (ω, t)
  have hF_asm : AEStronglyMeasurable[@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T)]
      (F : Ω × T → ℝ) (@Measure.prod Ω T (processMeasurableSpace ζ)
        (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) :=
    Lp.aestronglyMeasurable F
  let F₀ : Ω × T → ℝ := hF_asm.mk (F : Ω × T → ℝ)
  have hF₀_sm : StronglyMeasurable[@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T)] F₀ := hF_asm.stronglyMeasurable_mk
  have hF_eq : (F : Ω × T → ℝ) =ᵐ[@Measure.prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ] F₀ := hF_asm.ae_eq_mk
  have hmp := @Measure.measurePreserving_swap T Ω (inferInstance : MeasurableSpace T)
    (processMeasurableSpace ζ) μ (P.trim hm_le) inferInstance inferInstance
  have hF_eq_swap_trim : (Function.uncurry X) =ᵐ[
      @Measure.prod T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) μ (P.trim hm_le)]
      (fun p : T × Ω ↦ F₀ p.swap) := by
    have hswap_aemeas : @AEMeasurable (T × Ω) (Ω × T)
        (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T))
        (@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
        Prod.swap
        (@Measure.prod T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) μ (P.trim hm_le)) :=
      ⟨Prod.swap, @measurable_swap T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ),
        EventuallyEq.rfl⟩
    have h := @ae_of_ae_map (T × Ω) (Ω × T)
      (@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
      (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T))
      (@Measure.prod T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) μ (P.trim hm_le))
      Prod.swap hswap_aemeas
      (p := fun y => F y = F₀ y)
      (by
        have hmap_eq : @Measure.map (T × Ω) (Ω × T)
            (@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
            (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T))
            Prod.swap
            (@Measure.prod T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) μ (P.trim hm_le)) =
            @Measure.prod Ω T (processMeasurableSpace ζ)
              (inferInstance : MeasurableSpace T) (P.trim hm_le) μ :=
          @MeasurePreserving.map_eq (T × Ω) (Ω × T)
            (@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ))
            (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T))
            Prod.swap
            (@Measure.prod T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) μ (P.trim hm_le))
            (@Measure.prod Ω T (processMeasurableSpace ζ)
              (inferInstance : MeasurableSpace T) (P.trim hm_le) μ)
            hmp
        rw [hmap_eq]
        exact hF_eq)
    exact h
  have hhm : @Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) (processMeasurableSpace ζ) ≤
      @Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) m :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono hm_le)
  have hF_eq_swap : (Function.uncurry X) =ᵐ[μ.prod P]
      (fun p : T × Ω ↦ F₀ p.swap) := by
    have h1 : (Function.uncurry X) =ᵐ[(μ.prod P).trim hhm]
        (fun p : T × Ω ↦ F₀ p.swap) := by
      rw [← prod_trim_eq_trim_prod hm_le]
      exact hF_eq_swap_trim
    exact ae_of_ae_trim hhm h1
  have hF₀sm_swap : StronglyMeasurable[@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T)
      (processMeasurableSpace ζ)] (fun p : T × Ω ↦ F₀ p.swap) :=
    hF₀_sm.comp_measurable measurable_swap
  have hX_asm : AEStronglyMeasurable[@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T)
      (processMeasurableSpace ζ)] (Function.uncurry X) (μ.prod P) :=
    (hF₀sm_swap.aestronglyMeasurable (μ := μ.prod P)).congr hF_eq_swap.symm
  have hX_norm : eLpNorm (Function.uncurry X) 2 (μ.prod P) = eLpNorm Y 2 P := by
    rw [eLpNorm_congr_ae hF_eq_swap]
    calc
      @eLpNorm (T × Ω) ℝ _ _ (@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T) m)
          (fun p : T × Ω ↦ F₀ p.swap) 2 (μ.prod P)
          = @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
              (inferInstance : MeasurableSpace T))
              F₀ 2 (@Measure.prod Ω T (processMeasurableSpace ζ)
                (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) :=
            eLpNorm_swap_of_stronglyMeasurable (m := processMeasurableSpace ζ) (m0 := m)
              (mT := (inferInstance : MeasurableSpace T)) (μ := μ) (P := P) hm_le hF₀_sm
      _ = @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
              (inferInstance : MeasurableSpace T))
              (F : Ω × T → ℝ) 2 (@Measure.prod Ω T (processMeasurableSpace ζ)
                (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) :=
            (eLpNorm_congr_ae hF_eq).symm
      _ = ‖F‖ₑ := (Lp.enorm_def F).symm
      _ = ‖Ytr‖ₑ := by
            rw [show F = e.symm Ytr from rfl, e.symm.enorm_map]
      _ = eLpNorm Ytr 2 (P.trim hm_le) := Lp.enorm_def Ytr
      _ = eLpNorm Y₀ 2 (P.trim hm_le) := eLpNorm_congr_ae hYtr_coe
      _ = eLpNorm Y₀ 2 P := @eLpNorm_trim Ω (Lp ℝ 2 μ) (processMeasurableSpace ζ) m 2 P _ _
            hm_le Y₀ hY₀_sm
      _ = eLpNorm Y 2 P := (eLpNorm_congr_ae hY₀_ae).symm
  have hX_mem : MemLp (Function.uncurry X) 2 (μ.prod P) := by
    rw [memLp_iff, hX_norm]
    exact h.1
  have hsecY : ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y ω) := by
    have hsecP : ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y₀ ω) :=
      ae_of_ae_trim hm_le hF_sec
    filter_upwards [hsecP, hY₀_ae] with ω hω hYω
    rw [← hYω] at hω
    exact hω
  refine ⟨X, hX_mem, hX_asm, h, pairing_of_section hsecY⟩

/-- Every jointly square-integrable process whose product coordinate is measurable for the product
of the time σ-field and the generated σ-field bundles into an `Lp`-valued random element. -/
theorem ProcessRealization.bundle {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P]
    (hm : ∀ h, Measurable (ζ h)) {X : T → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (μ.prod P))
    (hg : AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      (Function.uncurry X) (μ.prod P)) :
    ∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P X Y := by
  have hm_le : processMeasurableSpace ζ ≤ m := processMeasurableSpace_le hm
  have : IsFiniteMeasure P := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (P.trim hm_le) := isFiniteMeasure_trim hm_le
  let X₀ : T × Ω → ℝ := hg.mk (Function.uncurry X)
  have hX₀_sm : StronglyMeasurable[@Prod.instMeasurableSpace T Ω (inferInstance : MeasurableSpace T)
      (processMeasurableSpace ζ)] X₀ := hg.stronglyMeasurable_mk
  have hX₀_eq : Function.uncurry X =ᵐ[μ.prod P] X₀ := hg.ae_eq_mk
  have hX₀_mem : MemLp X₀ 2 (μ.prod P) := MemLp.ae_eq hX₀_eq hx
  let F₀ : Ω × T → ℝ := fun p ↦ X₀ p.swap
  have hF₀_sm : StronglyMeasurable[@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T)] F₀ :=
    hX₀_sm.comp_measurable (@measurable_swap Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T))
  have hF₀_norm : eLpNorm X₀ 2 (μ.prod P) =
      @eLpNorm (Ω × T) ℝ _ _ (@Prod.instMeasurableSpace Ω T (processMeasurableSpace ζ)
        (inferInstance : MeasurableSpace T)) F₀ 2
        (@Measure.prod Ω T (processMeasurableSpace ζ) (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) := by
    have hswapX : (fun p : T × Ω ↦ F₀ p.swap) = X₀ := by
      funext p
      simp [F₀]
    rw [← hswapX]
    exact eLpNorm_swap_of_stronglyMeasurable (m := processMeasurableSpace ζ) (m0 := m)
      (mT := (inferInstance : MeasurableSpace T)) (μ := μ) (P := P) hm_le hF₀_sm
  have hF₀_mem : MemLp F₀ 2 (@Measure.prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) := by
    rw [memLp_iff, ← hF₀_norm]
    exact hX₀_mem
  let Fclass : Lp ℝ 2 (@Measure.prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ) := hF₀_mem.toLp F₀
  have hFclass_coe : (Fclass : Ω × T → ℝ) =ᵐ[@Measure.prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ] F₀ := MemLp.coeFn_toLp hF₀_mem
  obtain ⟨e, he⟩ := @SectionIsometry.sections Ω T (processMeasurableSpace ζ)
    (inferInstance : MeasurableSpace T) (P.trim hm_le) μ inferInstance inferInstance
  let Ytr : Lp (Lp ℝ 2 μ) 2 (P.trim hm_le) := e Fclass
  let Y : Ω → Lp ℝ 2 μ := ⇑Ytr
  have hY_sm_trim : AEStronglyMeasurable[processMeasurableSpace ζ] Y (P.trim hm_le) :=
    Lp.aestronglyMeasurable Ytr
  have hY_sm_P : AEStronglyMeasurable[processMeasurableSpace ζ] Y P := by
    obtain ⟨g, hgsm, hgeq⟩ := hY_sm_trim
    exact ⟨g, hgsm, ae_of_ae_trim hm_le hgeq⟩
  have hY_mem : MemLp Y 2 P := by
    rw [memLp_iff]
    rw [← @eLpNorm_trim_ae Ω (Lp ℝ 2 μ) (processMeasurableSpace ζ) m 2 P _ _ hm_le Y hY_sm_trim]
    exact Lp.eLpNorm_lt_top Ytr
  have hYG : MemGaussianLp ζ Y 2 P := ⟨hY_mem, hY_sm_P⟩
  have hsec_trim : ∀ᵐ ω ∂P.trim hm_le, (fun t ↦ X₀ (t, ω)) =ᵐ[μ] ⇑(Y ω) := by
    have hFclass_prod := @Measure.ae_ae_of_ae_prod Ω T (processMeasurableSpace ζ)
      (inferInstance : MeasurableSpace T) (P.trim hm_le) μ inferInstance
      (p := fun z : Ω × T => (Fclass : Ω × T → ℝ) z = F₀ z) hFclass_coe
    filter_upwards [he Fclass, hFclass_prod] with ω hω hFω
    have h1 : (fun t ↦ Fclass (ω, t)) =ᵐ[μ] (fun t ↦ F₀ (ω, t)) := hFω
    have h2 : (fun t ↦ F₀ (ω, t)) =ᵐ[μ] ⇑(Y ω) := by
      -- he Fclass gives (fun t ↦ Fclass (ω, t)) =ᵐ ⇑(Ytr ω)
      have hω' : (fun t ↦ Fclass (ω, t)) =ᵐ[μ] ⇑(Ytr ω) := by
        simpa [Ytr, Y] using hω
      exact h1.symm.trans hω'
    exact h2
  have hsec_P : ∀ᵐ ω ∂P, (fun t ↦ X₀ (t, ω)) =ᵐ[μ] ⇑(Y ω) :=
    ae_of_ae_trim hm_le hsec_trim
  have hswap_eq : (fun p : Ω × T ↦ X p.2 p.1) =ᵐ[P.prod μ]
      (fun p : Ω × T ↦ X₀ p.swap) := by
    have hmp : MeasurePreserving Prod.swap (P.prod μ) (μ.prod P) :=
      Measure.measurePreserving_swap (μ := P) (ν := μ)
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hX₀_eq
    simpa [Function.comp_def, Function.uncurry, Prod.swap] using hcomp
  have hsecY : ∀ᵐ ω ∂P, (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y ω) := by
    filter_upwards [hsec_P, Measure.ae_ae_of_ae_prod hswap_eq] with ω hω hXω
    have hXeq : (fun t ↦ X t ω) =ᵐ[μ] (fun t ↦ X₀ (t, ω)) := by
      filter_upwards [hXω] with t ht
      exact ht
    exact hXeq.trans hω
  exact ⟨Y, hx, hg, hYG, pairing_of_section hsecY⟩

end

end Kallenberg.Internal.MalliavinCalculus
