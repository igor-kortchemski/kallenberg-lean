/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.Internal.LevyProcesses.MonotonePathJumps

/-! # The representation of nondecreasing processes with independent increments

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The integral with respect to the marks over `B` is the integral against the restricted
product measure. -/
private theorem lintegral_marksOver_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure (S × T)) {B : Set S} {f : T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ.marksOver B = ∫⁻ p in B ×ˢ Set.univ, f p.2 ∂μ := by
  rw [Measure.marksOver, Measure.snd, lintegral_map hf measurable_snd]

/-- Marks over a time set after applying a mark map are the images of the marks over that set. -/
private theorem marksOver_map_prod {S T T' : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace T'] (μ : Measure (S × T)) {f : T → T'} (hf : Measurable f)
    {B : Set S} (hB : MeasurableSet B) :
    (μ.map (fun p : S × T ↦ (p.1, f p.2))).marksOver B = (μ.marksOver B).map f := by
  have hg : Measurable (fun p : S × T ↦ (p.1, f p.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  ext C hC
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (μ.map (fun p : S × T ↦ (p.1, f p.2))) hC,
    Measure.map_apply hg (hB.prod hC),
    Measure.map_apply hf hC,
    Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ (hf hC)]
  have hpre : (fun p : S × T ↦ (p.1, f p.2)) ⁻¹' (B ×ˢ C) = B ×ˢ (f ⁻¹' C) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod]
  rw [hpre]

/-- The norm map from jump vectors to jump sizes. -/
private noncomputable def jumpNormMark {d : ℕ} :
    JumpVector (EuclideanSpace ℝ (Fin d)) → JumpSize :=
  fun x ↦ ⟨‖x.val‖₊, nnnorm_pos.mpr x.2⟩

private theorem measurable_jumpNormMark {d : ℕ} : Measurable (jumpNormMark (d := d)) := by
  have hmeas : Measurable (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (‖x.val‖₊ : ℝ≥0)) :=
    continuous_nnnorm.measurable.comp JumpVector.measurable_val
  exact Measurable.subtype_mk hmeas (h := fun x ↦ nnnorm_pos.mpr x.2)

private theorem jumpNormMark_toNNReal {d : ℕ} (x : JumpVector (EuclideanSpace ℝ (Fin d))) :
    (jumpNormMark x).toNNReal = ‖x.val‖₊ := rfl

/-- A bounded subset of the product with jump sizes pulls back to a bounded subset of the product
with jump vectors. -/
private theorem isBounded_preimage_jumpNormMark {d : ℕ} (B : Set (ℝ≥0 × JumpSize))
    (hB : Bornology.IsBounded B) :
    Bornology.IsBounded {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      (p.1, jumpNormMark p.2) ∈ B} := by
  refine Bornology.isBounded_image_fst_and_snd.1 ⟨?_, ?_⟩
  · refine hB.image_fst.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, jumpNormMark p.2), hp, rfl⟩
  · have hBs : Bornology.IsBounded (Prod.snd '' B) := hB.image_snd
    obtain ⟨ε, hεpos, hε⟩ := (MeasureTheory.JumpSize.isBounded_iff (A := Prod.snd '' B)).1 hBs
    have hjb : Bornology.IsBounded {x : JumpVector (EuclideanSpace ℝ (Fin d)) |
        ε ≤ ‖x.val‖₊} := by
      rw [Kallenberg.Internal.LevyProcesses.JumpVector_isBounded_iff]
      refine ⟨(ε : ℝ), by exact_mod_cast hεpos, fun x hx ↦ ?_⟩
      exact_mod_cast hx
    refine hjb.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have : (p.1, jumpNormMark p.2) ∈ B := hp
    have hmem : jumpNormMark p.2 ∈ Prod.snd '' B := ⟨_, this, rfl⟩
    simpa [jumpNormMark_toNNReal] using hε _ hmem

/-- The image of a point measure under a measurable map whose bounded preimages are bounded is a
point measure. -/
private theorem isPointMeasure_map_of_bounded_preimage {S T : Type*} [MeasurableSpace S]
    [Bornology S] [MeasurableSpace T] [Bornology T] {μ : Measure S} (hμ : μ.IsPointMeasure)
    {f : S → T} (hf : Measurable f)
    (hpre : ∀ B : Set T, Bornology.IsBounded B → Bornology.IsBounded (f ⁻¹' B)) :
    (μ.map f).IsPointMeasure := by
  intro B hB hBb
  rw [Measure.map_apply hf hB]
  exact hμ _ (hf hB) (hpre B hBb)

/-- The image of a boundedly finite measure under a map whose bounded preimages are bounded is
boundedly finite. -/
private theorem isBoundedlyFinite_map_of_bounded_preimage {S T : Type*} [MeasurableSpace S]
    [Bornology S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T] {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → T} (hf : Measurable f)
    (hpre : ∀ B : Set T, Bornology.IsBounded B → Bornology.IsBounded (f ⁻¹' B)) :
    (μ.map f).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [Measure.map_apply hf hB]
  exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (hpre B hBb)

/-- The image of an extended Poisson process under the norm on jump vectors is an extended Poisson
process. -/
private theorem isExtendedPoissonProcess_jumpNormMark {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsMarkedPointProcess η P) (hηext : IsExtendedPoissonProcess η P) :
    IsExtendedPoissonProcess (fun ω ↦ (η ω).map (fun p ↦ (p.1, jumpNormMark p.2))) P := by
  let g : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ≥0 × JumpSize :=
    fun p ↦ (p.1, jumpNormMark p.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_jumpNormMark.comp measurable_snd)
  let η' : Ω → Measure (ℝ≥0 × JumpSize) := fun ω ↦ (η ω).map g
  have hη'pt : IsMarkedPointProcess η' P := {
    measurable := (Measure.measurable_map g hg).comp hη.measurable
    ae_isBoundedlyFinite := by
      filter_upwards [hη.ae_isBoundedlyFinite] with ω hω
      exact isBoundedlyFinite_map_of_bounded_preimage hg (isBounded_preimage_jumpNormMark ·)
    ae_isPointMeasure := by
      filter_upwards [hη.ae_isPointMeasure] with ω hω
      exact isPointMeasure_map_of_bounded_preimage hω hg (isBounded_preimage_jumpNormMark ·)
    ae_le_one := by
      filter_upwards [hη.ae_le_one] with ω hω s
      have hpre : g ⁻¹' ({s} ×ˢ Set.univ) = ({s} ×ˢ Set.univ : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) := by
        ext p
        simp [g]
      rw [Measure.map_apply hg ((measurableSet_singleton s).prod MeasurableSet.univ), hpre]
      exact hω s }
  rw [← Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη'pt]
  intro n B hB hBb hd
  have hind : HasIndepMarkedMasses η P :=
    (Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη).2 hηext
  have hcomp : iIndepFun (fun i ω ↦ ((η ω).marksOver (B i)).map jumpNormMark) P :=
    (hind n B hB hBb hd).comp (fun _ ρ ↦ ρ.map jumpNormMark) fun _ ↦
      Measure.measurable_map _ measurable_jumpNormMark
  refine (iIndepFun_congr fun i ↦ ?_).1 hcomp
  filter_upwards with ω
  exact (marksOver_map_prod (η ω) measurable_jumpNormMark (hB i)).symm

/-- The integral of the mark norm against the norm-marked measure is the integral of the vector
norm against the original measure. -/
private theorem lintegral_jumpNormMark_marksOver {d : ℕ}
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) {B : Set ℝ≥0} :
    ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(μ.marksOver B).map jumpNormMark =
      ∫⁻ p in B ×ˢ Set.univ, ‖p.2.val‖ₑ ∂μ := by
  have hmeas : Measurable fun x : JumpSize ↦ (x.toNNReal : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp measurable_subtype_coe
  have hmap := lintegral_map (μ := μ.marksOver B) (g := jumpNormMark)
    (f := fun x : JumpSize ↦ (x.toNNReal : ℝ≥0∞)) hmeas measurable_jumpNormMark
  rw [hmap]
  have hfun : (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦
      ((jumpNormMark x).toNNReal : ℝ≥0∞)) = fun x ↦ ‖x.val‖ₑ := by
    funext x
    simp [jumpNormMark, JumpSize.toNNReal, enorm_eq_nnnorm]
  rw [hfun]
  exact lintegral_marksOver_eq μ (measurable_enorm.comp JumpVector.measurable_val)

/-- The truncated integral of the mark norm against the norm-marked measure is the truncated
integral of the vector norm against the original measure. -/
private theorem lintegral_jumpNormMark_min_marksOver {d : ℕ}
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) {B : Set ℝ≥0} :
    ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(μ.marksOver B).map jumpNormMark =
      ∫⁻ p in B ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂μ := by
  have hmeas : Measurable fun x : JumpSize ↦ min (x.toNNReal : ℝ≥0∞) 1 :=
    (measurable_coe_nnreal_ennreal.comp measurable_subtype_coe).min measurable_const
  have hmap := lintegral_map (μ := μ.marksOver B) (g := jumpNormMark)
    (f := fun x : JumpSize ↦ min (x.toNNReal : ℝ≥0∞) 1) hmeas measurable_jumpNormMark
  rw [hmap]
  have hfun : (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦
      min ((jumpNormMark x).toNNReal : ℝ≥0∞) 1) = fun x ↦ min ‖x.val‖ₑ 1 := by
    funext x
    simp [jumpNormMark, JumpSize.toNNReal, enorm_eq_nnnorm]
  rw [hfun]
  exact lintegral_marksOver_eq μ
    ((measurable_enorm.comp JumpVector.measurable_val).min measurable_const)

end Basic

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 16.3 (ii): let `X` be as in (i), and non-decreasing: `X_t - X_s ∈ ℝ₊ᵈ`
almost surely for `s ≤ t`. Then `X` has a version `Y` with the representation
`a_t + ∫_0^t ∫ x η(ds dx)` of `IsMonotoneRepresentation`, where `η` is the jump point process of
`Y`. The function `a` is then continuous. -/
theorem exists_isMonotoneRepresentation {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, AEMeasurable (X t) P) (hX : IsCadlagInProbability X P)
    (hindep : HasIndepIncrements X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hmono : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, X t ω - X s ω ∈ nonnegOrthant d) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsVersion P X Y ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsMonotoneRepresentation Y a η P ∧
          (∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) ∧ Continuous a := by
  obtain ⟨Y, hYm, hXY, hYcad_all⟩ :=
    exists_isCadlag_version_of_hasIndepIncrements hXm hindep hX
  have hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω := Eventually.of_forall hYcad_all
  have hYind : HasIndepIncrements Y P := hasIndepIncrements_of_isVersion hindep hXY
  have hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [hzero, hXY 0] with ω h0 hxy
    rw [← hxy]
    exact h0
  have hYmono : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → Y t ω - Y s ω ∈ nonnegOrthant d :=
    ae_forall_sub_mem_nonnegOrthant_of_isVersion hXY hYcad hmono
  obtain ⟨J, hJm, hJq, hJc, hJprop⟩ :=
    exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin d))
  let η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    fun ω ↦ J (fun t ↦ Y t ω)
  have hηmeas : Measurable η := hJm.comp (measurable_pi_iff.2 hYm)
  have hηzero : ∀ ω, η ω ({0} ×ˢ Set.univ) = 0 :=
    fun ω ↦ (hJprop (fun t ↦ Y t ω)).2.2.1
  have hηcad_eq : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω := by
    filter_upwards [hYcad] with ω hω
    exact hJc (fun t ↦ Y t ω) hω
  have hηpoint : IsMarkedPointProcess η P := {
    measurable := hηmeas
    ae_isBoundedlyFinite := Eventually.of_forall fun ω ↦ (hJprop (fun t ↦ Y t ω)).2.1
    ae_isPointMeasure := Eventually.of_forall fun ω ↦ (hJprop (fun t ↦ Y t ω)).1
    ae_le_one := Eventually.of_forall fun ω s ↦ (hJprop (fun t ↦ Y t ω)).2.2.2 s }
  have hηext : IsExtendedPoissonProcess η P :=
    isExtendedPoissonProcess_jumpMeasure (fun t ↦ (hYm t).aemeasurable) hYcad hYind hηpoint hηcad_eq
  have hbind_zero : P.bind η ({0} ×ˢ Set.univ) = 0 := by
    rw [Measure.bind_apply ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)
      hηmeas.aemeasurable]
    simp [hηzero]
  have hbind_orth : P.bind η {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.2.val ∉ nonnegOrthant d} = 0 := by
    let S := {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.2.val ∉ nonnegOrthant d}
    have hS : MeasurableSet S :=
      (measurableSet_nonnegOrthant _).compl.preimage (JumpVector.measurable_val.comp measurable_snd)
    rw [Measure.bind_apply hS hηmeas.aemeasurable]
    have hae0 : ∀ᵐ ω ∂P, η ω S = 0 := by
      filter_upwards [hηcad_eq, hYcad, hYmono] with ω hηeq hcad hmono
      rw [hηeq]
      exact jumpPointMeasure_setOf_notMem_nonnegOrthant hcad hmono
    rw [lintegral_congr_ae hae0]
    simp
  have hInt : ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (η ω) := by
    filter_upwards [hηcad_eq, hYcad, hYmono] with ω hηeq hcad hmono
    intro t
    rw [hηeq]
    exact integrableOn_jumpPointMeasure_Ioc_of_mono hcad hmono t
  have hlintegral : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ,
      min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞ := by
    intro t
    let g : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ≥0 × JumpSize :=
      fun p ↦ (p.1, jumpNormMark p.2)
    have hg : Measurable g :=
      measurable_fst.prodMk (measurable_jumpNormMark.comp measurable_snd)
    let ηhat : Ω → Measure (ℝ≥0 × JumpSize) := fun ω ↦ (η ω).map g
    have hηhat_ext : IsExtendedPoissonProcess ηhat P :=
      isExtendedPoissonProcess_jumpNormMark hηpoint hηext
    have hB : MeasurableSet (Set.Ioc 0 t) := measurableSet_Ioc
    have hleft : ∀ᵐ ω ∂P, ∫⁻ x, (x.toNNReal : ℝ≥0∞)
        ∂(ηhat ω).marksOver (Set.Ioc 0 t) < ∞ := by
      filter_upwards [hInt] with ω hω
      have hmarks : (ηhat ω).marksOver (Set.Ioc 0 t) =
          ((η ω).marksOver (Set.Ioc 0 t)).map jumpNormMark :=
        marksOver_map_prod (η ω) measurable_jumpNormMark hB
      rw [hmarks, lintegral_jumpNormMark_marksOver]
      exact (hω t).2
    have hright : ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1
        ∂(P.bind ηhat).marksOver (Set.Ioc 0 t) < ∞ :=
      (Kallenberg.ae_lintegral_marksOver_lt_top_iff hηhat_ext hB).mp hleft
    have hbindhat : P.bind ηhat = (P.bind η).map g := by
      rw [← Measure.map_bind hηmeas.aemeasurable hg.aemeasurable]
    have hmarksbind : (P.bind ηhat).marksOver (Set.Ioc 0 t) =
        ((P.bind η).marksOver (Set.Ioc 0 t)).map jumpNormMark := by
      rw [hbindhat]
      exact marksOver_map_prod (P.bind η) measurable_jumpNormMark hB
    rw [hmarksbind, lintegral_jumpNormMark_min_marksOver] at hright
    exact hright
  obtain ⟨a, ha_cont, ha_zero, ha_mono, hAeq⟩ :=
    exists_continuous_eq_candidateDrift hYm hYind hYzero hYcad hYmono hJm hJc
  have hae_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω =
      a t + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω := by
    filter_upwards [hAeq, hYcad, hηcad_eq] with ω hAeqω hcad hηω
    intro t
    have hcand : candidateDrift Y J t ω = a t := hAeqω t
    have hcand_eq := candidateDrift_eq_of_isCadlag hJc hcad t
    have hsub : Y t ω - ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂
        jumpPointMeasure (fun s ↦ Y s ω) = a t := by
      rw [← hcand_eq]
      exact hcand
    have hηint : (∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω) =
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure (fun s ↦ Y s ω) := by
      rw [hηω]
      rfl
    rw [hηint]
    exact eq_add_of_sub_eq hsub
  refine ⟨Y, a, η, hXY, hYcad, ?_, hηcad_eq, ha_cont⟩
  exact ⟨ha_cont.isCadlag, ha_mono, ha_zero, hηext, hbind_zero, hbind_orth,
    hlintegral, hInt, hae_eq⟩

end Main

end Kallenberg.Internal.LevyProcesses
