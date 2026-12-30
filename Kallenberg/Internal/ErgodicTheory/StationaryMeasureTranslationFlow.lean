/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.SampleIntensity
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results

Stationary random measures as flows on boundedly finite measures; convolution with a law.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightFunctions`.

A stationary random measure `ξ` on `ℝ^d` has a version `ω ↦ (ξ ω).boundedlyFiniteVersion` in the
space of the measures that are finite on bounded sets. On this space the translations form a
measurable flow, `boundedlyFiniteTranslate`, which preserves the law of the version. The sample
intensity of `ξ` is the conditional expectation of the mass of the unit cube given the invariant
σ-field of this flow. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Translations of measures -/

section Translate

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- Two successive translations of a measure are the translation by the sum. -/
theorem translate_translate (μ : Measure E) (s t : E) : (μ.translate s).translate t = μ.translate (s + t) := by
  rw [Measure.translate, Measure.translate, Measure.translate, Measure.map_map (measurable_add_const t) (measurable_add_const s)]
  congr 1
  funext x
  simp [add_assoc]

/-- The translation of a measure by `0` is the measure. -/
theorem translate_zero (μ : Measure E) : μ.translate 0 = μ := by
  simp [Measure.translate]

/-- The translation by `s` is a measurable map of the space of measures. -/
theorem measurable_translate (s : E) : Measurable fun μ : Measure E ↦ μ.translate s :=
  Measure.measurable_map _ (measurable_add_const s)

end Translate

/-- The translations of a measure that is finite on bounded sets are finite on bounded sets. -/
theorem isBoundedlyFinite_translate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsBoundedlyFinite] (s : EuclideanSpace ℝ (Fin d)) :
    (μ.translate s).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hb
  rw [Measure.translate, Measure.map_apply (measurable_add_const s) hB]
  exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded ((IsometryEquiv.addRight s).isometry.antilipschitzWith.isBounded_preimage hb)

/-! ### The flow of the translations on the boundedly finite measures -/

section Flow

variable {d : ℕ}

/-- The flow of the translations on the measures on `ℝ^d` that are finite on bounded sets: `T_s μ`
is the translation of `μ` by `-s`, so that `(T_s μ) B = μ {x | x - s ∈ B}`. -/
noncomputable def boundedlyFiniteTranslate (s : EuclideanSpace ℝ (Fin d)) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨(μ : Measure (EuclideanSpace ℝ (Fin d))).translate (-s), isBoundedlyFinite_translate _ _⟩

/-- The measure underlying `T_s μ` is the translation of `μ` by `-s`. -/
theorem coe_boundedlyFiniteTranslate (s : EuclideanSpace ℝ (Fin d)) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    (boundedlyFiniteTranslate s μ : Measure (EuclideanSpace ℝ (Fin d))) = (μ : Measure (EuclideanSpace ℝ (Fin d))).translate (-s) :=
  rfl

/-- The mass of a measurable set for `T_s μ`: `(T_s μ) B = μ {x | x - s ∈ B}`. -/
theorem boundedlyFiniteTranslate_apply (s : EuclideanSpace ℝ (Fin d)) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (boundedlyFiniteTranslate s μ : Measure (EuclideanSpace ℝ (Fin d))) B = (μ : Measure (EuclideanSpace ℝ (Fin d))) {x | x - s ∈ B} := by
  rw [coe_boundedlyFiniteTranslate, Measure.translate, Measure.map_apply (measurable_add_const (-s)) hB]
  simp only [← sub_eq_add_neg]
  rfl

/-- The translations of the measures that are finite on bounded sets form a measurable flow. -/
theorem isMeasurableFlow_boundedlyFiniteTranslate : IsMeasurableFlow (boundedlyFiniteTranslate (d := d)) where
  add s t := by
    funext μ
    refine Subtype.ext ?_
    change (μ : Measure (EuclideanSpace ℝ (Fin d))).translate (-(s + t)) =
      ((μ : Measure (EuclideanSpace ℝ (Fin d))).translate (-t)).translate (-s)
    rw [translate_translate, neg_add_rev]
  measurable_uncurry := by
    refine Measurable.subtype_mk ?_
    exact (measurable_translate_boundedlyFiniteMeasure (d := d)).comp (measurable_fst.prodMk measurable_snd.neg)

/-- Integrals against a random measure with values in the measures that are finite on bounded sets
are measurable: if `η` is measurable, then so is `a ↦ ∫ f(a, x) η_a(dx)` for every measurable
`f ≥ 0` of two variables. -/
theorem measurable_lintegral_boundedlyFinite {S α : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace α]
    {η : α → BoundedlyFiniteMeasure S} (hη : Measurable η) {f : α × S → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a ↦ ∫⁻ x, f (a, x) ∂(η a : Measure S) := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  exact hf.lintegral_kernel_prod_right' (κ := (BoundedlyFiniteMeasure.evalKernel (S := S)).comap η hη)

end Flow

/-! ### Convolution with a law -/

section Conv

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The convolution with an s-finite measure `ν` is a measurable map of the space of all measures.
No finiteness of `μ` is needed. -/
theorem measurable_conv_right (ν : Measure E) [SFinite ν] : Measurable fun μ : Measure E ↦ μ ∗ ν := by
  have h : (fun μ : Measure E ↦ μ ∗ ν) = fun μ : Measure E ↦ (μ.bind fun x ↦ ν.map (Prod.mk x)).map fun p : E × E ↦ p.1 + p.2 := by
    funext μ
    rw [Measure.conv, Measure.prod_eq_of_sfinite]
  rw [h]
  exact (Measure.measurable_map _ measurable_add).comp (Measure.measurable_bind' Measurable.map_prodMk_left)

/-- Translations commute with the convolution by an s-finite measure. No finiteness of `μ` is
needed. -/
theorem translate_conv (μ ν : Measure E) [SFinite ν] (s : E) : (μ ∗ ν).translate s = μ.translate s ∗ ν := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfs : Measurable fun x ↦ f (x + s) := hf.comp (measurable_add_const s)
  have hF : Measurable fun x ↦ ∫⁻ y, f (x + y) ∂ν := (hf.comp measurable_add).lintegral_prod_right'
  rw [Measure.translate, lintegral_map hf (measurable_add_const s), Measure.lintegral_conv hfs, Measure.lintegral_conv hf, Measure.translate,
    lintegral_map hF (measurable_add_const s)]
  simp only [add_right_comm]

end Conv

/-! ### Stationary random measures: the version, the flow, the sample intensity -/

section Stationary

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- The version of a random measure in the space of the measures that are finite on bounded sets is
measurable. -/
theorem measurable_boundedlyFiniteVersion_comp (hξ : Measurable ξ) : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
  Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ

/-- The version of a stationary random measure in the space of the measures that are finite on
bounded sets is almost surely equal to it. -/
theorem coe_boundedlyFiniteVersion_ae_eq (hξ : IsStationaryRandomMeasure ξ P) :
    (fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[P] ξ := by
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω

/-- The translations preserve the law of the version of a stationary random measure. -/
theorem measurePreserving_boundedlyFiniteTranslate (hξ : IsStationaryRandomMeasure ξ P) (s : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (boundedlyFiniteTranslate s) (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion)
      (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) := by
  have hT : Measurable (boundedlyFiniteTranslate s) :=
    isMeasurableFlow_boundedlyFiniteTranslate.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  refine ⟨hT, ?_⟩
  rw [Measure.map_map hT (measurable_boundedlyFiniteVersion_comp hξ.measurable)]
  have h := ((hξ.identDistrib_translate (-s)).comp
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := EuclideanSpace ℝ (Fin d)))).map_eq
  refine Eq.trans (Measure.map_congr ?_) h
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have h1 : (ξ ω).boundedlyFiniteVersion = ⟨ξ ω, hω⟩ := Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk hω
  have h2 : ((ξ ω).translate (-s)).boundedlyFiniteVersion = ⟨(ξ ω).translate (-s), isBoundedlyFinite_translate _ _⟩ :=
    Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk (isBoundedlyFinite_translate _ _)
  simp only [Function.comp_apply]
  rw [h1, h2]
  rfl

/-- The invariant σ-field of a measurable random measure is contained in the σ-field of the sample
space. -/
theorem comap_jointInvariants_translate_le (hξ : Measurable ξ) :
    (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ ≤ m :=
  (MeasurableSpace.comap_mono (jointInvariants_le _)).trans hξ.comap_le

/-- A function on the space of measures that is measurable for the invariant σ-field is invariant
under the translations. -/
theorem apply_translate_of_measurable_jointInvariants {F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hF : Measurable[MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))] F)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)) : F (μ.translate s) = F μ := by
  have h := (measurableSet_jointInvariants_iff.1 (hF (measurableSet_singleton (F μ)))).2 s
  have hμ : μ ∈ Measure.translate s ⁻¹' (F ⁻¹' {F μ}) := by
    rw [h]
    exact rfl
  exact hμ

/-- The sample intensity as a function of the measure: the conditional expectation of
`μ ↦ μ [0, 1)^d` given the invariant σ-field, under the law of `ξ`. The sample intensity of `ξ` is
the composition of this function with `ξ`, see `sampleIntensity_ae_eq_intensityFunctional`. -/
noncomputable def intensityFunctional (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
  (P.map ξ)⁻[fun μ ↦ μ (Kallenberg.euclideanCube 1) | MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))]

/-- The function `intensityFunctional ξ P` is measurable for the invariant σ-field. -/
theorem measurable_intensityFunctional (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) :
    Measurable[MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))] (intensityFunctional ξ P) :=
  measurable_condLExp _ _ _

/-- The function `intensityFunctional ξ P` is invariant under the translations, for every measure
and every shift. -/
theorem intensityFunctional_translate (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) : intensityFunctional ξ P (μ.translate s) = intensityFunctional ξ P μ :=
  apply_translate_of_measurable_jointInvariants (measurable_intensityFunctional ξ P) μ s

/-- The sample intensity is measurable for the invariant σ-field of `ξ`. -/
theorem measurable_sampleIntensity (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) :
    Measurable[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] (sampleIntensity ξ P) :=
  measurable_condLExp _ _ _

variable [IsProbabilityMeasure P]

/-- The sample intensity of `ξ` is almost surely the invariant function `intensityFunctional ξ P` of
`ξ`. -/
theorem sampleIntensity_ae_eq_intensityFunctional (hξ : Measurable ξ) :
    sampleIntensity ξ P =ᵐ[P] fun ω ↦ intensityFunctional ξ P (ξ ω) := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  exact condLExp_comp_measurePreserving (jointInvariants_le _) (hξ.measurePreserving P)
    (Measure.measurable_coe (Kallenberg.Internal.Measure.measurableSet_euclideanCube 1))

/-- For a stationary random measure `ξ` with version `ξ'` in the measures that are finite on bounded
sets, the conditional expectation of `g(ξ)` given the invariant σ-field of `ξ` is almost surely the
conditional expectation of `g(ξ')` given the invariant σ-field of the flow of the translations. -/
theorem condLExp_comap_ae_eq_condLExp_boundedlyFiniteVersion (hξ : IsStationaryRandomMeasure ξ P)
    {g : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hg : Measurable g) :
    P⁻[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] =ᵐ[P]
      P⁻[fun ω ↦ g ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap fun ω ↦ (ξ ω).boundedlyFiniteVersion] := by
  have hprob : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.measurable.aemeasurable).2 inferInstance
  have hver := measurable_boundedlyFiniteVersion_comp hξ.measurable
  have hae := coe_boundedlyFiniteVersion_ae_eq hξ
  -- the conditional expectation given the invariant σ-field, as an invariant function `G` of the measure
  let G : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    (P.map ξ)⁻[g | MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))]
  have hG : Measurable[MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))] G := measurable_condLExp _ _ _
  have hGξ : P⁻[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] =ᵐ[P]
      fun ω ↦ G (ξ ω) := condLExp_comp_measurePreserving (jointInvariants_le _) (hξ.measurable.measurePreserving P) hg
  have hGval : Measurable[MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))]
      fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ G μ.1 := by
    intro A hA
    obtain ⟨hJ, hinv⟩ := measurableSet_jointInvariants_iff.1 (hG hA)
    refine measurableSet_jointInvariants_iff.2 ⟨BoundedlyFiniteMeasure.measurableEmbedding_val.measurable hJ, fun s ↦ ?_⟩
    ext μ
    exact Set.ext_iff.1 (hinv (-s)) μ.1
  have hle : (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ≤ m :=
    (MeasurableSpace.comap_mono (jointInvariants_le _)).trans hver.comap_le
  have hGver : (fun ω ↦ G (ξ ω)) =ᵐ[P] fun ω ↦ G ((ξ ω).boundedlyFiniteVersion).1 := by
    filter_upwards [hae] with ω hω
    exact congrArg G hω.symm
  refine (hGξ.trans hGver).trans (ae_eq_condLExp hle P _ (hGval.comp (comap_measurable _)) fun s hs ↦ ?_)
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  obtain ⟨hAm, hAinv⟩ := measurableSet_jointInvariants_iff.1 hA
  -- the image of `A` in the space of all measures is measurable and invariant
  have hJ : MeasurableSet[MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))]
      ((fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ μ.1) '' A) := by
    refine measurableSet_jointInvariants_iff.2 ⟨BoundedlyFiniteMeasure.measurableEmbedding_val.measurableSet_image' hAm, fun s ↦ ?_⟩
    ext μ
    constructor
    · rintro ⟨a, ha, haμ⟩
      refine ⟨boundedlyFiniteTranslate s a, ?_, ?_⟩
      · exact (Set.ext_iff.1 (hAinv s) a).2 ha
      · change a.1.translate (-s) = μ
        rw [show a.1 = μ.translate s from haμ, translate_translate, add_neg_cancel, translate_zero]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨boundedlyFiniteTranslate (-s) a, (Set.ext_iff.1 (hAinv (-s)) a).2 ha, ?_⟩
      change a.1.translate (- -s) = a.1.translate s
      rw [neg_neg]
  have hset : (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' A =ᵐ[P]
      ξ ⁻¹' ((fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ μ.1) '' A) := by
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h ↦ ⟨_, h, hω⟩, ?_⟩
    rintro ⟨a, ha, haω⟩
    have h : a = (ξ ω).boundedlyFiniteVersion := Subtype.ext (haω.trans hω.symm)
    rw [h] at ha
    exact ha
  calc ∫⁻ ω in (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' A, G ((ξ ω).boundedlyFiniteVersion).1 ∂P
      = ∫⁻ ω in (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' A,
          P⁻[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] ω ∂P :=
        lintegral_congr_ae (ae_restrict_of_ae (hGξ.trans hGver).symm)
    _ = ∫⁻ ω in ξ ⁻¹' ((fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ μ.1) '' A),
          P⁻[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] ω ∂P :=
        setLIntegral_congr hset
    _ = ∫⁻ ω in ξ ⁻¹' ((fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ μ.1) '' A), g (ξ ω) ∂P :=
        setLIntegral_condLExp (comap_jointInvariants_translate_le hξ.measurable) P _ ⟨_, hJ, rfl⟩
    _ = ∫⁻ ω in (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' A, g (ξ ω) ∂P := (setLIntegral_congr hset).symm
    _ = ∫⁻ ω in (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' A,
          g ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) ∂P := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hae] with ω hω
        exact congrArg g hω.symm

/-- The sample intensity of a stationary random measure is the conditional expectation of the mass
of the unit cube for its version in the measures that are finite on bounded sets, given the
invariant σ-field of the flow of the translations. -/
theorem sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion (hξ : IsStationaryRandomMeasure ξ P) :
    sampleIntensity ξ P =ᵐ[P]
      P⁻[fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap fun ω ↦ (ξ ω).boundedlyFiniteVersion] :=
  condLExp_comap_ae_eq_condLExp_boundedlyFiniteVersion hξ
    (Measure.measurable_coe (Kallenberg.Internal.Measure.measurableSet_euclideanCube 1))

/-- Real form of `sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion`, for a stationary random
measure of finite intensity. -/
theorem condExp_toReal_boundedlyFiniteVersion_ae_eq_toReal_sampleIntensity (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P < ∞) :
    P[fun ω ↦ (((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1)).toReal |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap fun ω ↦ (ξ ω).boundedlyFiniteVersion] =ᵐ[P]
      fun ω ↦ (sampleIntensity ξ P ω).toReal := by
  have hmeas : Measurable fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) :=
    (Measure.measurable_coe (Kallenberg.Internal.Measure.measurableSet_euclideanCube 1)).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp (measurable_boundedlyFiniteVersion_comp hξ.measurable))
  have hint : ∫⁻ ω, ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P ≠ ∞ := by
    have h : ∫⁻ ω, ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P =
        ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
      rw [hω]
    rw [h]
    exact hfin.ne
  refine (toReal_condLExp _ hmeas.aemeasurable hint).symm.trans ?_
  filter_upwards [sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion hξ] with ω hω
  rw [hω]

/-! ### Integrals over invariant events -/

/-- On an event of the invariant σ-field, the mass of the unit cube and the sample intensity have
the same integral. -/
theorem setLIntegral_sampleIntensity (hξ : Measurable ξ) {H : Set Ω}
    (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H) :
    ∫⁻ ω in H, sampleIntensity ξ P ω ∂P = ∫⁻ ω in H, ξ ω (Kallenberg.euclideanCube 1) ∂P :=
  setLIntegral_condLExp (comap_jointInvariants_translate_le hξ) P _ hH

/-- On an event `H` of the invariant σ-field, `E[ξ B; H] = λ^d(B) E[ξ [0, 1)^d; H]` for a stationary
random measure `ξ`. -/
theorem setLIntegral_measure_eq_volume_mul (hξ : IsStationaryRandomMeasure ξ P) {H : Set Ω}
    (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ ω in H, ξ ω B ∂P = volume B * ∫⁻ ω in H, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
  obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hH
  exact setLIntegral_measure_eq_mul_volume_euclideanCube_of_isStationaryRandomMeasure hξ hB hI

/-- On an event `H` of the invariant σ-field, `E[∫ g dξ; H] = (∫ g dλ^d) E[ξ [0, 1)^d; H]` for every
measurable `g ≥ 0`. -/
theorem setLIntegral_lintegral_eq_lintegral_mul (hξ : IsStationaryRandomMeasure ξ P) {H : Set Ω}
    (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in H, ∫⁻ x, g x ∂ξ ω ∂P = (∫⁻ x, g x) * ∫⁻ ω in H, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
  have hbind : (P.restrict H).bind ξ = (∫⁻ ω in H, ξ ω (Kallenberg.euclideanCube 1) ∂P) • volume := by
    ext B hB
    rw [Measure.bind_apply hB hξ.measurable.aemeasurable, setLIntegral_measure_eq_volume_mul hξ hH hB, Measure.smul_apply, smul_eq_mul, mul_comm]
  rw [← Measure.lintegral_bind hξ.measurable.aemeasurable hg.aemeasurable, hbind, lintegral_smul_measure, smul_eq_mul, mul_comm]

/-- On an event `H` of the invariant σ-field, `E[∫ g dξ; H]` is `∫ g dλ^d` times the integral over
`H` of the sample intensity. -/
theorem setLIntegral_lintegral_eq_lintegral_mul_sampleIntensity (hξ : IsStationaryRandomMeasure ξ P) {H : Set Ω}
    (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in H, ∫⁻ x, g x ∂ξ ω ∂P = (∫⁻ x, g x) * ∫⁻ ω in H, sampleIntensity ξ P ω ∂P := by
  rw [setLIntegral_lintegral_eq_lintegral_mul hξ hH hg, setLIntegral_sampleIntensity hξ.measurable hH]

/-- On an event `H` of the invariant σ-field, `E[∫ g d(ξ ∗ ν); H]` is `∫ g dλ^d` times the integral
over `H` of the sample intensity of `ξ`, for every law `ν` and every measurable `g ≥ 0`. -/
theorem setLIntegral_lintegral_conv (hξ : IsStationaryRandomMeasure ξ P) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {H : Set Ω} (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in H, ∫⁻ x, g x ∂(ξ ω ∗ ν) ∂P = (∫⁻ x, g x) * ∫⁻ ω in H, sampleIntensity ξ P ω ∂P := by
  have hG : Measurable fun x ↦ ∫⁻ y, g (x + y) ∂ν := (hg.comp measurable_add).lintegral_prod_right'
  have hvol : ∫⁻ x, ∫⁻ y, g (x + y) ∂ν = ∫⁻ x, g x := by
    have hunc : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ g (x + y)) := hg.comp measurable_add
    rw [lintegral_lintegral_swap hunc.aemeasurable]
    simp only [lintegral_add_right_eq_self, lintegral_const, measure_univ, mul_one]
  simp only [Measure.lintegral_conv hg]
  rw [setLIntegral_lintegral_eq_lintegral_mul_sampleIntensity hξ hH hG, hvol]

/-- On an event `H` of the invariant σ-field, `E[(ξ ∗ ν) B; H]` is `λ^d(B)` times the integral over
`H` of the sample intensity of `ξ`, for every law `ν`. -/
theorem setLIntegral_conv_apply (hξ : IsStationaryRandomMeasure ξ P) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {H : Set Ω} (hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ ω in H, (ξ ω ∗ ν) B ∂P = volume B * ∫⁻ ω in H, sampleIntensity ξ P ω ∂P := by
  have h := setLIntegral_lintegral_conv hξ ν hH (measurable_one.indicator hB)
  simpa only [lintegral_indicator_one hB] using h

/-! ### The target -/

/-- Used for [kallenberg2021], Theorem 30.12: the convolution `ξ ∗ ν` with a law `ν` is a stationary
random measure, if the sample intensity of `ξ` is almost surely finite. In particular it is almost
surely finite on bounded sets. -/
theorem isStationaryRandomMeasure_conv {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsStationaryRandomMeasure (fun ω ↦ ξ ω ∗ ν) P := by
  have hmeas : Measurable fun ω ↦ ξ ω ∗ ν := (measurable_conv_right ν).comp hξ.measurable
  refine ⟨⟨hmeas, ?_⟩, fun s ↦ ?_⟩
  · -- on the invariant event where the sample intensity is at most `r`, the mean of the mass of a bounded set is finite
    have hkey : ∀ r n : ℕ, ∀ᵐ ω ∂P, sampleIntensity ξ P ω ≤ r → (ξ ω ∗ ν) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) < ∞ := by
      intro r n
      have hB := LocalizedSpace.measurableSet_seq (S := EuclideanSpace ℝ (Fin d)) n
      have hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ]
          {ω | sampleIntensity ξ P ω ≤ r} := measurable_sampleIntensity ξ P measurableSet_Iic
      have hH' : MeasurableSet {ω | sampleIntensity ξ P ω ≤ r} := comap_jointInvariants_translate_le hξ.measurable _ hH
      have hint : ∫⁻ ω in {ω | sampleIntensity ξ P ω ≤ r}, sampleIntensity ξ P ω ∂P ≤ r :=
        calc ∫⁻ ω in {ω | sampleIntensity ξ P ω ≤ r}, sampleIntensity ξ P ω ∂P
            ≤ ∫⁻ _ in {ω | sampleIntensity ξ P ω ≤ r}, (r : ℝ≥0∞) ∂P := setLIntegral_mono measurable_const fun ω hω ↦ hω
          _ = r * P {ω | sampleIntensity ξ P ω ≤ r} := setLIntegral_const _ _
          _ ≤ r := mul_le_of_le_one_right' prob_le_one
      have hmean : ∫⁻ ω in {ω | sampleIntensity ξ P ω ≤ r}, (ξ ω ∗ ν) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) ∂P ≠ ∞ := by
        rw [setLIntegral_conv_apply hξ ν hH hB]
        exact ENNReal.mul_ne_top (LocalizedSpace.isBounded_seq n).measure_lt_top.ne (hint.trans_lt (ENNReal.natCast_lt_top r)).ne
      exact (ae_restrict_iff' hH').1 (ae_lt_top ((Measure.measurable_coe hB).comp hmeas) hmean)
    filter_upwards [hfin, ae_all_iff.2 fun r ↦ ae_all_iff.2 (hkey r)] with ω hω hall
    rw [Measure.isBoundedlyFinite_iff_seq]
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hω.ne
    exact fun n ↦ hall r n hr.le
  · have h := (hξ.identDistrib_translate s).comp (measurable_conv_right ν)
    simp only [translate_conv]
    exact h

end Stationary

end Kallenberg.Internal.ErgodicTheory
