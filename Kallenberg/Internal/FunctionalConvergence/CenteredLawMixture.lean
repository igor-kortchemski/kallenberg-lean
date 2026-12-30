/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks

/-! # Auxiliary results: a centered law is a mixture of two-point laws, measurably

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The positive first moment, as an extended nonnegative lower integral. -/
private noncomputable def positivePartMass (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi 0, ENNReal.ofReal x ∂μ

/-- The absolute negative first moment, as an extended nonnegative lower integral. -/
private noncomputable def negativePartMass (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Iio 0, ENNReal.ofReal (-x) ∂μ

private lemma measurable_positivePartMass : Measurable positivePartMass := by
  unfold positivePartMass
  simp_rw [← lintegral_indicator measurableSet_Ioi]
  exact Measure.measurable_lintegral (Measurable.indicator (by fun_prop) measurableSet_Ioi)

private lemma measurable_negativePartMass : Measurable negativePartMass := by
  unfold negativePartMass
  simp_rw [← lintegral_indicator measurableSet_Iio]
  exact Measure.measurable_lintegral (Measurable.indicator (by fun_prop) measurableSet_Iio)

/-- A finite kernel which agrees with the identity on probability measures. -/
private noncomputable def normalizedKernel : Kernel (Measure ℝ) ℝ where
  toFun μ := (μ Set.univ)⁻¹ • μ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hs)

private lemma isFiniteKernel_normalizedKernel : IsFiniteKernel normalizedKernel :=
  ⟨⟨1, ENNReal.one_lt_top, fun μ ↦ by
    change ((μ Set.univ)⁻¹ • μ) Set.univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _⟩⟩

attribute [local instance] isFiniteKernel_normalizedKernel

private noncomputable def negativeKernel : Kernel (Measure ℝ) ℝ :=
  normalizedKernel.restrict (s := Set.Iio (0 : ℝ)) measurableSet_Iio

private noncomputable def positiveKernel : Kernel (Measure ℝ) ℝ :=
  normalizedKernel.restrict (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi

private lemma isFiniteKernel_negativeKernel : IsFiniteKernel negativeKernel := by
  unfold negativeKernel
  infer_instance

private lemma isFiniteKernel_positiveKernel : IsFiniteKernel positiveKernel := by
  unfold positiveKernel
  infer_instance

attribute [local instance] isFiniteKernel_negativeKernel isFiniteKernel_positiveKernel

private noncomputable def mixingDensity (μ : Measure ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ((((positivePartMass μ)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (p.2 - p.1)

private lemma measurable_mixingDensity : Measurable (Function.uncurry mixingDensity) := by
  unfold Function.uncurry mixingDensity
  exact (measurable_coe_nnreal_ennreal.comp
      (measurable_positivePartMass.comp measurable_fst).inv.ennreal_toNNReal).mul
    (Measurable.ennreal_ofReal (measurable_snd.snd.sub measurable_snd.fst))

private noncomputable def weightedProductKernel : Kernel (Measure ℝ) (ℝ × ℝ) :=
  Kernel.withDensity (negativeKernel ×ₖ positiveKernel) mixingDensity

private lemma isSFiniteKernel_weightedProductKernel : IsSFiniteKernel weightedProductKernel :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

attribute [local instance] isSFiniteKernel_weightedProductKernel

private noncomputable def originAtomKernel : Kernel (Measure ℝ) (ℝ × ℝ) where
  toFun μ := μ {0} • Measure.dirac (0, 0)
  measurable' := (Measure.measurable_coe (measurableSet_singleton 0)).smul_measure _

private noncomputable def regularKernel : Kernel (Measure ℝ) (ℝ × ℝ) :=
  originAtomKernel + weightedProductKernel

private def admissibleSet : Set (Measure ℝ) :=
  {μ | μ Set.univ = 1 ∧ positivePartMass μ = negativePartMass μ ∧
    0 < positivePartMass μ ∧ positivePartMass μ < ∞}

private lemma measurableSet_admissibleSet : MeasurableSet admissibleSet := by
  unfold admissibleSet
  refine (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const).inter ?_
  refine (measurableSet_eq_fun measurable_positivePartMass measurable_negativePartMass).inter ?_
  exact (measurableSet_lt measurable_const measurable_positivePartMass).inter
    (measurableSet_lt measurable_positivePartMass measurable_const)

open Classical in
/-- The candidate mixing kernel, with the origin as its default value. -/
private noncomputable def mixingKernel : Kernel (Measure ℝ) (ℝ × ℝ) :=
  Kernel.piecewise measurableSet_admissibleSet regularKernel
    (Kernel.deterministic (fun _ : Measure ℝ ↦ (0, 0)) measurable_const)

open Classical in
private lemma mixingKernel_apply (μ : Measure ℝ) :
    mixingKernel μ = if μ ∈ admissibleSet then regularKernel μ else Measure.dirac (0, 0) := by
  rw [mixingKernel, Kernel.piecewise_apply, Kernel.deterministic_apply]

private lemma normalizedKernel_apply_of_mem {μ : Measure ℝ} (hμ : μ ∈ admissibleSet) :
    normalizedKernel μ = μ := by
  change (μ Set.univ)⁻¹ • μ = μ
  rw [hμ.1, inv_one, one_smul]

private lemma weightedProductKernel_apply_of_mem {μ : Measure ℝ} (hμ : μ ∈ admissibleSet) :
    weightedProductKernel μ = ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity
      (fun p ↦ (positivePartMass μ)⁻¹ * ENNReal.ofReal (p.2 - p.1)) := by
  rw [weightedProductKernel, Kernel.withDensity_apply _ measurable_mixingDensity,
    Kernel.prod_apply]
  rw [show negativeKernel μ = μ.restrict (Set.Iio 0) by
      rw [negativeKernel, Kernel.restrict_apply, normalizedKernel_apply_of_mem hμ],
    show positiveKernel μ = μ.restrict (Set.Ioi 0) by
      rw [positiveKernel, Kernel.restrict_apply, normalizedKernel_apply_of_mem hμ]]
  congr 1
  funext p
  simp only [mixingDensity]
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hμ.2.2.1.ne')]

private lemma regularKernel_apply_of_mem {μ : Measure ℝ} (hμ : μ ∈ admissibleSet) :
    regularKernel μ = μ {0} • Measure.dirac (0, 0) +
      ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity
        (fun p ↦ (positivePartMass μ)⁻¹ * ENNReal.ofReal (p.2 - p.1)) := by
  change originAtomKernel μ + weightedProductKernel μ = _
  rw [weightedProductKernel_apply_of_mem hμ]
  rfl

private lemma mixingKernel_support (μ : Measure ℝ) :
    mixingKernel μ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0 := by
  rw [mixingKernel_apply]
  split_ifs with hμ
  · rw [regularKernel_apply_of_mem hμ]
    let _ : IsProbabilityMeasure μ := ⟨hμ.1⟩
    have hprod : ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0)))
        ((Set.Iio 0 ×ˢ Set.Ioi 0)ᶜ) = 0 :=
      Measure.measure_prod_compl_eq_zero
        (by
          rw [Measure.restrict_apply measurableSet_Iio.compl,
            show (Set.Iio (0 : ℝ))ᶜ ∩ Set.Iio 0 = ∅ by ext x; simp, measure_empty])
        (by
          rw [Measure.restrict_apply measurableSet_Ioi.compl,
            show (Set.Ioi (0 : ℝ))ᶜ ∩ Set.Ioi 0 = ∅ by ext x; simp, measure_empty])
    have hsub : (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ ⊆
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ := by
      intro p hp hmem
      exact hp ⟨Set.mem_Iic.mpr hmem.1.le, Set.mem_Ici.mpr hmem.2.le⟩
    have hzero : ((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0)))
        (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0 := measure_mono_null hsub hprod
    have hatom : (μ {0} • Measure.dirac ((0, 0) : ℝ × ℝ))
        (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 := by
      rw [Measure.smul_apply, Measure.dirac_apply]
      simp
    rw [Measure.add_apply, hatom, zero_add]
    exact withDensity_absolutelyContinuous _ _ hzero
  · simp

private lemma ofReal_sub_mul_centeredTwoPoint_apply {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal (b - a) * Measure.centeredTwoPoint a b s =
      ENNReal.ofReal b * s.indicator 1 a + ENNReal.ofReal (-a) * s.indicator 1 b := by
  have hab : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have h₁ : ENNReal.ofReal (b - a) * ENNReal.ofReal (b / (b - a)) = ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul hab.le, show (b - a) * (b / (b - a)) = b by
      field_simp [hab.ne']]
  have h₂ : ENNReal.ofReal (b - a) * ENNReal.ofReal (-a / (b - a)) = ENNReal.ofReal (-a) := by
    rw [← ENNReal.ofReal_mul hab.le, show (b - a) * (-a / (b - a)) = -a by
      field_simp [hab.ne']]
  simp only [Measure.centeredTwoPoint, ha, hb, and_self, ↓reduceIte]
  simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, mul_add, ← mul_assoc, h₁, h₂]

private lemma measure_eq_negative_add_origin_add_positive (μ : Measure ℝ) (s : Set ℝ) :
    μ s = (μ.restrict (Set.Iio 0)) s + μ {0} * Measure.dirac 0 s +
      (μ.restrict (Set.Ioi 0)) s := by
  have h₁ : μ.restrict (Set.Iio 0) + μ.restrict (Set.Ici 0) = μ := by
    rw [← Measure.restrict_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Set.Iio_union_Ici, Measure.restrict_univ]
  have h₂ : μ.restrict (Set.Ici 0) = μ.restrict {0} + μ.restrict (Set.Ioi 0) := by
    rw [← Set.Ioi_union_left, Measure.restrict_union (by simp) (measurableSet_singleton 0),
      add_comm]
  calc
    μ s = (μ.restrict (Set.Iio 0) + μ.restrict (Set.Ici 0)) s := by rw [h₁]
    _ = (μ.restrict (Set.Iio 0) + (μ.restrict {0} + μ.restrict (Set.Ioi 0))) s := by rw [h₂]
    _ = _ := by simp [Measure.restrict_singleton, add_assoc]

private lemma positive_inner_integral {μ : Measure ℝ} {a : ℝ} (ha : a < 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ b, ENNReal.ofReal (b - a) * Measure.centeredTwoPoint a b s ∂μ.restrict (Set.Ioi 0) =
      positivePartMass μ * s.indicator 1 a + ENNReal.ofReal (-a) * (μ.restrict (Set.Ioi 0)) s := by
  calc
    _ = ∫⁻ b, (ENNReal.ofReal b * s.indicator 1 a +
        ENNReal.ofReal (-a) * s.indicator 1 b) ∂μ.restrict (Set.Ioi 0) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      exact ofReal_sub_mul_centeredTwoPoint_apply ha hb hs
    _ = _ := by
      rw [lintegral_add_left (μ := μ.restrict (Set.Ioi 0))
        (f := fun b ↦ ENNReal.ofReal b * s.indicator 1 a)
        (g := fun b ↦ ENNReal.ofReal (-a) * s.indicator 1 b)
        ((Measurable.ennreal_ofReal measurable_id).mul measurable_const),
        lintegral_mul_const (μ := μ.restrict (Set.Ioi 0)) (f := fun b ↦ ENNReal.ofReal b)
        _ (Measurable.ennreal_ofReal measurable_id),
        lintegral_const_mul (μ := μ.restrict (Set.Ioi 0)) (f := s.indicator 1)
        _ (measurable_one.indicator hs), lintegral_indicator_one hs]
      rfl

private lemma negative_inner_integral {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ a, (positivePartMass μ * s.indicator 1 a +
      ENNReal.ofReal (-a) * (μ.restrict (Set.Ioi 0)) s) ∂μ.restrict (Set.Iio 0) =
      positivePartMass μ * (μ.restrict (Set.Iio 0)) s +
        negativePartMass μ * (μ.restrict (Set.Ioi 0)) s := by
  rw [lintegral_add_left (μ := μ.restrict (Set.Iio 0))
    (f := fun a ↦ positivePartMass μ * s.indicator 1 a)
    (g := fun a ↦ ENNReal.ofReal (-a) * (μ.restrict (Set.Ioi 0)) s)
    (measurable_const.mul (measurable_one.indicator hs)),
    lintegral_const_mul _ (measurable_one.indicator hs),
    lintegral_mul_const (μ := μ.restrict (Set.Iio 0)) (f := fun a ↦ ENNReal.ofReal (-a))
      _ (Measurable.ennreal_ofReal measurable_id.neg), lintegral_indicator_one hs]
  rfl

private lemma weightedProductKernel_bind_apply_of_mem {μ : Measure ℝ}
    (hμ : μ ∈ admissibleSet) {s : Set ℝ} (hs : MeasurableSet s) :
    (weightedProductKernel μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) s =
      (μ.restrict (Set.Iio 0)) s + (μ.restrict (Set.Ioi 0)) s := by
  let _ : IsProbabilityMeasure μ := ⟨hμ.1⟩
  have hν : Measurable fun p : ℝ × ℝ ↦ Measure.centeredTwoPoint p.1 p.2 :=
    measurable_and_isProbabilityMeasure_centeredTwoPoint.1
  have hνs : Measurable fun p : ℝ × ℝ ↦ Measure.centeredTwoPoint p.1 p.2 s :=
    (Measure.measurable_coe hs).comp hν
  have hintegrand : Measurable fun p : ℝ × ℝ ↦
      (positivePartMass μ)⁻¹ * ENNReal.ofReal (p.2 - p.1) *
        Measure.centeredTwoPoint p.1 p.2 s := by fun_prop
  rw [weightedProductKernel_apply_of_mem hμ, Measure.bind_apply hs hν.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hνs]
  change (∫⁻ p, (positivePartMass μ)⁻¹ * ENNReal.ofReal (p.2 - p.1) *
    Measure.centeredTwoPoint p.1 p.2 s ∂(μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))) = _
  rw [lintegral_prod _ hintegrand.aemeasurable]
  simp_rw [mul_assoc]
  calc
    _ = ∫⁻ a, (positivePartMass μ)⁻¹ * (positivePartMass μ * s.indicator 1 a +
        ENNReal.ofReal (-a) * (μ.restrict (Set.Ioi 0)) s) ∂μ.restrict (Set.Iio 0) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
      rw [lintegral_const_mul _ (by fun_prop), positive_inner_integral ha hs]
    _ = (positivePartMass μ)⁻¹ * (∫⁻ a, (positivePartMass μ * s.indicator 1 a +
        ENNReal.ofReal (-a) * (μ.restrict (Set.Ioi 0)) s) ∂μ.restrict (Set.Iio 0)) := by
      rw [lintegral_const_mul _ (by fun_prop)]
    _ = (positivePartMass μ)⁻¹ * (positivePartMass μ * (μ.restrict (Set.Iio 0)) s +
        negativePartMass μ * (μ.restrict (Set.Ioi 0)) s) := by rw [negative_inner_integral hs]
    _ = _ := by
      rw [← hμ.2.1, ← mul_add, ENNReal.inv_mul_cancel_left hμ.2.2.1.ne' hμ.2.2.2.ne]

private lemma regularKernel_bind_apply_of_mem {μ : Measure ℝ} (hμ : μ ∈ admissibleSet)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (regularKernel μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) s = μ s := by
  rw [regularKernel_apply_of_mem hμ,
    Measure.bind_apply hs measurable_and_isProbabilityMeasure_centeredTwoPoint.1.aemeasurable,
    lintegral_add_measure]
  have hatom : ∫⁻ p, Measure.centeredTwoPoint p.1 p.2 s ∂(μ {0} • Measure.dirac (0, 0)) =
      μ {0} * Measure.dirac 0 s := by
    rw [lintegral_smul_measure, lintegral_dirac]
    simp [Measure.centeredTwoPoint]
  have hweighted : ∫⁻ p, Measure.centeredTwoPoint p.1 p.2 s
      ∂((μ.restrict (Set.Iio 0)).prod (μ.restrict (Set.Ioi 0))).withDensity
        (fun p ↦ (positivePartMass μ)⁻¹ * ENNReal.ofReal (p.2 - p.1)) =
      (μ.restrict (Set.Iio 0)) s + (μ.restrict (Set.Ioi 0)) s := by
    have h := weightedProductKernel_bind_apply_of_mem hμ hs
    rw [weightedProductKernel_apply_of_mem hμ,
      Measure.bind_apply hs measurable_and_isProbabilityMeasure_centeredTwoPoint.1.aemeasurable] at h
    exact h
  rw [hatom, hweighted, measure_eq_negative_add_origin_add_positive μ s]
  ac_rfl

private lemma regularKernel_bind_of_mem {μ : Measure ℝ} (hμ : μ ∈ admissibleSet) :
    (regularKernel μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ := by
  ext s hs
  exact regularKernel_bind_apply_of_mem hμ hs

private lemma regularKernel_isProbabilityMeasure {μ : Measure ℝ} (hμ : μ ∈ admissibleSet) :
    IsProbabilityMeasure (regularKernel μ) := by
  let _ : IsProbabilityMeasure μ := ⟨hμ.1⟩
  have hνmass (p : ℝ × ℝ) : Measure.centeredTwoPoint p.1 p.2 Set.univ = 1 := by
    let _ := measurable_and_isProbabilityMeasure_centeredTwoPoint.2 p.1 p.2
    exact measure_univ
  refine ⟨?_⟩
  calc
    regularKernel μ Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂regularKernel μ := lintegral_one.symm
    _ = ∫⁻ p, Measure.centeredTwoPoint p.1 p.2 Set.univ ∂regularKernel μ :=
      lintegral_congr fun p ↦ (hνmass p).symm
    _ = (regularKernel μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) Set.univ :=
      (Measure.bind_apply MeasurableSet.univ
        measurable_and_isProbabilityMeasure_centeredTwoPoint.1.aemeasurable).symm
    _ = μ Set.univ := by rw [regularKernel_bind_of_mem hμ]
    _ = 1 := measure_univ

private lemma positivePartMass_eq_ofReal_integral {μ : Measure ℝ}
    (hint : Integrable (fun x ↦ x) μ) :
    positivePartMass μ = ENNReal.ofReal (∫ x in Set.Ioi 0, x ∂μ) := by
  unfold positivePartMass
  symm
  apply ofReal_integral_eq_lintegral_ofReal hint.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hx.le

private lemma negativePartMass_eq_ofReal_integral {μ : Measure ℝ}
    (hint : Integrable (fun x ↦ x) μ) :
    negativePartMass μ = ENNReal.ofReal (∫ x in Set.Iio 0, -x ∂μ) := by
  unfold negativePartMass
  symm
  apply ofReal_integral_eq_lintegral_ofReal hint.neg.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  exact neg_nonneg.mpr hx.le

private lemma positivePartMass_eq_negativePartMass {μ : Measure ℝ}
    (hint : Integrable (fun x ↦ x) μ) (hmean : ∫ x, x ∂μ = 0) :
    positivePartMass μ = negativePartMass μ := by
  have hsplit : (∫ x in Set.Iio 0, x ∂μ) + (∫ x in Set.Ici 0, x ∂μ) = 0 := by
    have h := integral_add_compl (μ := μ) (f := fun x ↦ x) (s := Set.Iio (0 : ℝ)) measurableSet_Iio hint
    rw [Set.compl_Iio, hmean] at h
    exact h
  have hIci : (∫ x in Set.Ici 0, x ∂μ) = ∫ x in Set.Ioi 0, x ∂μ := by
    rw [← Set.Ioi_union_left, setIntegral_union (by simp) (measurableSet_singleton 0)
      hint.integrableOn hint.integrableOn]
    simp
  rw [hIci] at hsplit
  rw [positivePartMass_eq_ofReal_integral hint, negativePartMass_eq_ofReal_integral hint]
  congr 1
  rw [integral_neg]
  linarith

private lemma eq_dirac_zero_of_partMass_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : positivePartMass μ = 0) (hneg : negativePartMass μ = 0) :
    μ = Measure.dirac 0 := by
  have hIoi : μ (Set.Ioi 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have h := (setLIntegral_eq_zero_iff measurableSet_Ioi
      (Measurable.ennreal_ofReal measurable_id)).mp hpos
    filter_upwards [h] with x hx hxi
    have hx0 : x ≤ 0 := ENNReal.ofReal_eq_zero.mp (hx hxi)
    exact (not_le_of_gt hxi) hx0
  have hIio : μ (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have h := (setLIntegral_eq_zero_iff measurableSet_Iio
      (Measurable.ennreal_ofReal (measurable_id.neg))).mp hneg
    filter_upwards [h] with x hx hxi
    have hx0 : -x ≤ 0 := ENNReal.ofReal_eq_zero.mp (hx hxi)
    exact (not_le_of_gt (neg_pos.mpr hxi)) hx0
  have hcompl : μ ({0}ᶜ : Set ℝ) = 0 := by
    rw [← Set.Iio_union_Ioi, measure_union_null_iff]
    exact ⟨hIio, hIoi⟩
  have hzero : μ {0} = 1 := by
    have h := measure_add_measure_compl (μ := μ) (measurableSet_singleton 0)
    rw [hcompl, add_zero, measure_univ] at h
    exact h
  calc
    μ = μ.restrict {0} + μ.restrict ({0}ᶜ : Set ℝ) :=
      (Measure.restrict_add_restrict_compl (measurableSet_singleton 0)).symm
    _ = μ.restrict {0} := by rw [Measure.restrict_eq_zero.mpr hcompl, add_zero]
    _ = μ {0} • Measure.dirac 0 := Measure.restrict_singleton μ 0
    _ = Measure.dirac 0 := by rw [hzero, one_smul]

/-- [kallenberg2021], Lemma 22.4: a centered law is measurably a mixture of centered two-point laws.
-/
theorem exists_kernel_bind_centeredTwoPoint :
    ∃ κ : Kernel (Measure ℝ) (ℝ × ℝ), IsMarkovKernel κ ∧ (∀ μ, κ μ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x ↦ x) μ → ∫ x, x ∂μ = 0 →
        (κ μ).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ := by
  refine ⟨mixingKernel, ⟨fun μ ↦ ?_⟩, mixingKernel_support, fun μ hμ hint hmean ↦ ?_⟩
  · rw [mixingKernel_apply]
    split_ifs with h
    · exact regularKernel_isProbabilityMeasure h
    · infer_instance
  · let _ : IsProbabilityMeasure μ := hμ
    have hmasses : positivePartMass μ = negativePartMass μ :=
      positivePartMass_eq_negativePartMass hint hmean
    by_cases hpos : positivePartMass μ = 0
    · have hzero : μ = Measure.dirac 0 :=
        eq_dirac_zero_of_partMass_zero hpos (hmasses ▸ hpos)
      have hnot : μ ∉ admissibleSet := fun h ↦ h.2.2.1.ne' hpos
      simp only [mixingKernel_apply, hnot, ↓reduceIte,
        Measure.dirac_bind measurable_and_isProbabilityMeasure_centeredTwoPoint.1]
      simp [Measure.centeredTwoPoint, hzero]
    · have hpos' : 0 < positivePartMass μ := bot_lt_iff_ne_bot.mpr hpos
      have hfin : positivePartMass μ < ∞ := by
        rw [positivePartMass_eq_ofReal_integral hint]
        exact ENNReal.ofReal_lt_top
      have hmem : μ ∈ admissibleSet := ⟨measure_univ, hmasses, hpos', hfin⟩
      simp only [mixingKernel_apply, hmem, ↓reduceIte]
      exact regularKernel_bind_of_mem hmem

end Kallenberg.Internal.FunctionalConvergence
