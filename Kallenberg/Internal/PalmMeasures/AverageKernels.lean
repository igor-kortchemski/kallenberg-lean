/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: Measurable kernels and integral formulas

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### General measurability helpers -/

/-- The scalar multiplication of a measure by an extended nonnegative number is jointly measurable.
-/
private theorem measurable_smul_measure_prod {S : Type*} [MeasurableSpace S] :
    Measurable fun p : ℝ≥0∞ × Measure S ↦ p.1 • p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact measurable_fst.mul ((Measure.measurable_coe hA).comp measurable_snd)

/-- A fixed shift with a boundedly finite measure is measurable in the direction parameter. -/
private theorem measurable_vaddPair_of_isBoundedlyFinite {S T : Type*} [MeasurableSpace S] [AddCommGroup S]
    [MeasurableAdd₂ S] [MeasurableNeg S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [AddAction S T] [MeasurableVAdd₂ S T] {z : Measure S × T}
    (hz : z.1.IsBoundedlyFinite) :
    Measurable fun y : S ↦ Measure.vaddPair y z := by
  have h : Measurable fun y : S ↦ Measure.vaddPair (-y) z :=
    measurable_vaddPair_neg_of_isBoundedlyFinite hz
  simpa [Function.comp_def] using h.comp measurable_neg

/-- The map `ω ↦ μ.map (x ↦ θ_x (ξ' ω, η ω))` is measurable when `ξ'` takes values among the
measures finite on bounded sets and `μ` is s-finite. -/
private theorem measurable_map_vaddPair_pos_boundedlyFinite {S T : Type*} [MeasurableSpace S] [AddCommGroup S]
    [MeasurableAdd₂ S] [MeasurableNeg S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [AddAction S T] [MeasurableVAdd₂ S T]
    {Ω : Type*} {m : MeasurableSpace Ω} {ξ' : Ω → BoundedlyFiniteMeasure S} {η : Ω → T}
    {μ : Measure S} [SFinite μ] (hξ' : Measurable ξ') (hη : Measurable η) :
    Measurable fun ω ↦ μ.map fun x ↦ Measure.vaddPair x ((ξ' ω : Measure S), η ω) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hF : Measurable fun q : Ω × S ↦
      (A.indicator (1 : Measure S × T → ℝ≥0∞)) (Measure.vaddPair q.2 ((ξ' q.1 : Measure S), η q.1)) := by
    have hpair : Measurable fun q : Ω × S ↦
        (q.2, (ξ' q.1, η q.1)) :=
      measurable_snd.prodMk ((hξ'.comp measurable_fst).prodMk (hη.comp measurable_fst))
    have hshift : Measurable fun q : Ω × S ↦
        Measure.vaddPair q.2 ((ξ' q.1 : Measure S), η q.1) :=
      measurable_vaddPair_boundedlyFinite.comp hpair
    exact ((measurable_const : Measurable fun _ : Measure S × T ↦ (1 : ℝ≥0∞)).indicator hA).comp hshift
  have hint : Measurable fun ω ↦ ∫⁻ x, (A.indicator (1 : Measure S × T → ℝ≥0∞))
      (Measure.vaddPair x ((ξ' ω : Measure S), η ω)) ∂μ :=
    hF.lintegral_prod_right' (ν := μ)
  have hEq : (fun ω ↦ (μ.map fun x ↦ Measure.vaddPair x ((ξ' ω : Measure S), η ω)) A) =
      fun ω ↦ ∫⁻ x, (A.indicator (1 : Measure S × T → ℝ≥0∞))
        (Measure.vaddPair x ((ξ' ω : Measure S), η ω)) ∂μ := by
    funext ω
    have hpairω : Measurable fun x : S ↦ (x, (ξ' ω, η ω)) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    have hshiftω : Measurable fun x : S ↦ Measure.vaddPair x ((ξ' ω : Measure S), η ω) :=
      measurable_vaddPair_boundedlyFinite.comp hpairω
    rw [Measure.map_apply hshiftω hA]
    set s : Set S := (fun x : S ↦ Measure.vaddPair x ((ξ' ω : Measure S), η ω)) ⁻¹' A with hs_def
    have hs : MeasurableSet s := hshiftω hA
    have hfun : (fun x : S ↦ (A.indicator (1 : Measure S × T → ℝ≥0∞))
        (Measure.vaddPair x ((ξ' ω : Measure S), η ω))) = s.indicator (1 : S → ℝ≥0∞) := by
      funext x
      have hiff : x ∈ s ↔ Measure.vaddPair x ((ξ' ω : Measure S), η ω) ∈ A := by
        rw [hs_def]
        rfl
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx, hiff.mp hx]
      · have hx' : Measure.vaddPair x ((ξ' ω : Measure S), η ω) ∉ A := fun h ↦ hx (hiff.mpr h)
        simp [Set.indicator, hx, hx']
    rw [hfun, lintegral_indicator_one hs]
  rw [hEq]
  exact hint

/-- The map `ω ↦ μ.map (x ↦ θ_x (ξ ω, η ω))` is almost everywhere measurable for a random measure
`ξ` and a measurable mark `η`. -/
private theorem aemeasurable_map_vaddPair_pos {d : ℕ} {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    AEMeasurable (fun ω ↦ μ.map fun x ↦ Measure.vaddPair x (ξ ω, η ω)) P := by
  let ξ' : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hξ' : Measurable ξ' :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hmeas : Measurable fun ω ↦
      μ.map fun x ↦ Measure.vaddPair x ((ξ' ω : Measure (EuclideanSpace ℝ (Fin d))), η ω) :=
    measurable_map_vaddPair_pos_boundedlyFinite (μ := μ) hξ' hη
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hver_eq : ((ξ' ω : Measure (EuclideanSpace ℝ (Fin d)))) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  rw [hver_eq]

/-- The integral `ω ↦ ∫ p dξ(ω)` is measurable. -/
private theorem measurable_lintegral_p {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : Measurable p) (hξ : IsRandomMeasure ξ P) :
    Measurable fun ω ↦ ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω :=
  (Measure.measurable_lintegral (f := fun x : EuclideanSpace ℝ (Fin d) ↦ (p x : ℝ≥0∞))
    (measurable_coe_nnreal_ennreal.comp hp)).comp hξ.measurable

/-- The kernel of the windowed Palm average is almost everywhere measurable. -/
private theorem aemeasurable_window_kernel {d : ℕ} {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    AEMeasurable (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      (((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω))) P := by
  let η' := hη.mk η
  have hη' : Measurable η' := hη.measurable_mk
  have hver : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hK₀ : Measurable fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      palmMeasureOnMap (T := T) B ((ξ ω).boundedlyFiniteVersion, η' ω) := by
    have hc : Measurable fun ω ↦ (sampleIntensity ξ P ω)⁻¹ :=
      measurable_inv.comp ((Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
        (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) le_rfl)
    have hκ : Measurable fun ω ↦ palmMeasureOnMap (T := T) B ((ξ ω).boundedlyFiniteVersion, η' ω) :=
      (measurable_palmMeasureOnMap hB).comp (hver.prodMk hη')
    exact measurable_smul_measure_prod.comp (hc.prodMk hκ)
  refine (aemeasurable_congr ?_).2 hK₀.aemeasurable
  filter_upwards [hξ.ae_isBoundedlyFinite, hη.ae_eq_mk] with ω hω hηω
  have hver_eq : ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  rw [palmMeasureOnMap, hver_eq, hηω]

/-- The kernel of the point-averaged law is almost everywhere measurable. -/
private theorem aemeasurable_pointAveragedLaw_kernel {d : ℕ} {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : Measurable p) (hξ : IsRandomMeasure ξ P)
    (hη : AEMeasurable η P) :
    AEMeasurable (fun ω ↦ (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω)⁻¹ •
      ((ξ ω).withDensity fun x ↦ (p x : ℝ≥0∞)).map
        fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) P := by
  let η' := hη.mk η
  have hη' : Measurable η' := hη.measurable_mk
  have hver : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  let y : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T :=
    fun ω ↦ ((ξ ω).boundedlyFiniteVersion, η' ω)
  have hy : Measurable y := hver.prodMk hη'
  have hκ : Measurable fun ω ↦
      (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ (p x : ℝ≥0∞)).map
        fun x ↦ Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let F : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦
      (p q.2 : ℝ≥0∞) * (A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞))
        (Measure.vaddPair (-q.2) ((q.1.1 : Measure (EuclideanSpace ℝ (Fin d))), q.1.2))
    have hF : Measurable F := by
      have hpair : Measurable fun q :
          (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
            EuclideanSpace ℝ (Fin d) ↦ (-q.2, (q.1.1, q.1.2)) :=
        measurable_snd.neg.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)
      have hshift : Measurable fun q :
          (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
            EuclideanSpace ℝ (Fin d) ↦
          Measure.vaddPair (-q.2) ((q.1.1 : Measure (EuclideanSpace ℝ (Fin d))), q.1.2) :=
        measurable_vaddPair_boundedlyFinite.comp hpair
      have hind : Measurable fun q :
          (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
            EuclideanSpace ℝ (Fin d) ↦
          (A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞))
            (Measure.vaddPair (-q.2) ((q.1.1 : Measure (EuclideanSpace ℝ (Fin d))), q.1.2)) :=
        ((measurable_const : Measurable fun _ :
          Measure (EuclideanSpace ℝ (Fin d)) × T ↦ (1 : ℝ≥0∞)).indicator hA).comp hshift
      have hp' : Measurable fun q :
          (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
            EuclideanSpace ℝ (Fin d) ↦ (p q.2 : ℝ≥0∞) :=
        measurable_coe_nnreal_ennreal.comp (hp.comp measurable_snd)
      exact hp'.mul hind
    have hint : Measurable fun z : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦
        ∫⁻ x, F (z, x) ∂((Prod.fst z : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) :=
      Kallenberg.Internal.ErgodicTheory.measurable_lintegral_boundedlyFinite
        (η := Prod.fst) measurable_fst hF
    have hcomp : Measurable fun ω ↦
        ∫⁻ x, F (y ω, x) ∂((Prod.fst (y ω) :
          BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) :=
      hint.comp hy
    have hEq : (fun ω ↦
        ((((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ (p x : ℝ≥0∞)).map
          fun x ↦ Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2)) A) =
        fun ω ↦ ∫⁻ x, F (y ω, x) ∂((Prod.fst (y ω) :
          BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
      funext ω
      have hshiftω : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
          Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2) :=
        measurable_vaddPair_neg_of_isBoundedlyFinite (y ω).1.2
      rw [Measure.map_apply hshiftω hA, withDensity_apply _ (hshiftω hA)]
      set s : Set (EuclideanSpace ℝ (Fin d)) :=
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2)) ⁻¹' A
        with hs_def
      have hs : MeasurableSet s := hshiftω hA
      rw [← lintegral_indicator hs (fun x : EuclideanSpace ℝ (Fin d) ↦ (p x : ℝ≥0∞))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ s
      · have hmem : Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2) ∈ A := hx
        simp [F, Set.indicator, hx, hmem]
      · have hmem : Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2) ∉ A :=
          fun h ↦ hx h
        simp [F, Set.indicator, hx, hmem]
    rw [hEq]
    exact hcomp
  have hc : Measurable fun ω ↦ (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω)⁻¹ :=
    measurable_inv.comp (measurable_lintegral_p (p := p) hp hξ)
  have hK : Measurable fun ω ↦ (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω)⁻¹ •
      (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ (p x : ℝ≥0∞)).map
        fun x ↦ Measure.vaddPair (-x) (((y ω).1 : Measure (EuclideanSpace ℝ (Fin d))), (y ω).2) :=
    measurable_smul_measure_prod.comp (hc.prodMk hκ)
  refine (aemeasurable_congr ?_).2 hK.aemeasurable
  filter_upwards [hξ.ae_isBoundedlyFinite, hη.ae_eq_mk] with ω hω hηω
  have hver_eq : ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  simp only [η', y, hver_eq, hηω]

/-- The windowed integral over a set `B` is almost everywhere equal to the integral of
`f` against `palmMeasureOnMap B` evaluated at the boundedly finite version of `ξ`. -/
private theorem lintegral_restrict_ae_eq_lintegral_palmMeasureOnMap {d : ℕ} {Ω T : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) {B : Set (EuclideanSpace ℝ (Fin d))}
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    (fun ω ↦ ∫⁻ x in B, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) =ᵐ[P]
      fun ω ↦ ∫⁻ z, f z ∂palmMeasureOnMap (T := T) B
        ((ξ ω).boundedlyFiniteVersion, η ω) := by
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hver : (((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d)))) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  have hshift : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      Measure.vaddPair (-y) (((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))), η ω) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite (ξ ω).boundedlyFiniteVersion.2
  rw [palmMeasureOnMap, lintegral_map hf hshift, hver]

/-! ### The window formula -/

section Window

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
  [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- The window formula for the modified Palm distribution: for a measurable set `B` and a
measurable integrand `g ≥ 0`,
`∫ g d(P.bind (ω ↦ ξ̄(ω)⁻¹ • (ξ(ω)|_B).map (x ↦ θ_{-x}(ξ(ω), η(ω))))) =
  E[ξ̄⁻¹ ∫_B g(θ_{-x}(ξ, η)) ξ(dx)]`. -/
theorem AverageKernels.window
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) {g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂(P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      (((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)))) =
    ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
      ∫⁻ x in B, g (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  rw [Measure.lintegral_bind (aemeasurable_window_kernel hξ hη hB) hg.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hshift : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.vaddPair (-x) (ξ ω, η ω) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite hω
  exact lintegral_map hg hshift

end Window

/-! ### Target statements -/

section Targets

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- [kallenberg2021], before Theorem 31.6, the definition of the modified Palm distribution:
`Ē f = E ξ̄⁻¹ ∫_{[0,1)^d} f(θ_{-x} (ξ, η)) ξ(dx)` for measurable `f ≥ 0`. -/
theorem lintegral_modifiedPalmDistribution [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(modifiedPalmDistribution ξ η P) =
      ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
        ∫⁻ x in euclideanCube 1, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  exact AverageKernels.window hξ hη
    (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1) hf

/-- [kallenberg2021], before Theorem 31.8, the definition of the averaged law for a measure `μ`: the
integral of a measurable `f ≥ 0` is `E ‖μ‖⁻¹ ∫ f(θ_x (ξ, η)) μ(dx)`. -/
theorem lintegral_shiftAveragedLaw [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(shiftAveragedLaw μ ξ η P) =
      ∫⁻ ω, (μ Set.univ)⁻¹ *
        ∫⁻ x, f (Measure.vaddPair x (ξ ω, η ω)) ∂μ ∂P := by
  let η' := hη.mk η
  have hη' : Measurable η' := hη.measurable_mk
  have hmap : AEMeasurable (fun ω ↦ μ.map fun x ↦ Measure.vaddPair x (ξ ω, η' ω)) P :=
    aemeasurable_map_vaddPair_pos (μ := μ) hξ hη'
  have hmapη : AEMeasurable (fun ω ↦ μ.map fun x ↦ Measure.vaddPair x (ξ ω, η ω)) P := by
    refine (aemeasurable_congr ?_).2 hmap
    filter_upwards [hη.ae_eq_mk] with ω hηω
    simp only [η', hηω]
  have hK : AEMeasurable (fun ω ↦ (μ Set.univ)⁻¹ •
      μ.map fun x ↦ Measure.vaddPair x (ξ ω, η ω)) P :=
    measurable_smul_measure_prod.comp_aemeasurable
      (aemeasurable_const.prodMk hmapη)
  rw [shiftAveragedLaw, Measure.lintegral_bind hK hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hshift : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.vaddPair x (ξ ω, η ω) :=
    measurable_vaddPair_of_isBoundedlyFinite hω
  exact lintegral_map hf hshift

/-- In the setting before Theorem 31.8 of [kallenberg2021], for a measurable weight `p` the integral
of a measurable `f ≥ 0` against the averaged law is `E (ξ p)⁻¹ ∫ f(θ_{-x} (ξ, η)) p(x) ξ(dx)`. -/
theorem lintegral_pointAveragedLaw [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : Measurable p) (hξ : IsRandomMeasure ξ P)
    (hη : AEMeasurable η P) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(pointAveragedLaw p ξ η P) =
      ∫⁻ ω, (∫⁻ x, p x ∂ξ ω)⁻¹ *
        ∫⁻ x, p x * f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  rw [pointAveragedLaw,
    Measure.lintegral_bind (aemeasurable_pointAveragedLaw_kernel hp hξ hη) hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hshift : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.vaddPair (-x) (ξ ω, η ω) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite hω
  rw [lintegral_map hf hshift]
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      f (Measure.vaddPair (-x) (ξ ω, η ω)) := hf.comp hshift
  calc
    ∫⁻ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂((ξ ω).withDensity fun x ↦ (p x : ℝ≥0∞))
        = ∫⁻ x, (fun x : EuclideanSpace ℝ (Fin d) ↦ (p x : ℝ≥0∞)) x *
            f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω :=
          lintegral_withDensity_eq_lintegral_mul (ξ ω)
            (f := fun x : EuclideanSpace ℝ (Fin d) ↦ (p x : ℝ≥0∞))
            (measurable_coe_nnreal_ennreal.comp hp) hg
    _ = ∫⁻ x, p x * f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω := rfl

/-- [kallenberg2021], before Theorem 31.8: the averaged law for a weight `p` can be defective: its
mass is `P {0 < ξ p < ∞}`. -/
theorem pointAveragedLaw_univ [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : Measurable p) (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) :
    pointAveragedLaw p ξ η P Set.univ = P {ω | 0 < ∫⁻ x, p x ∂ξ ω ∧ ∫⁻ x, p x ∂ξ ω < ∞} := by
  have hm : Measurable fun ω ↦ ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω :=
    measurable_lintegral_p (p := p) hp hξ
  have hA : MeasurableSet {ω | 0 < ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω ∧ ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω < ∞} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  calc
    pointAveragedLaw p ξ η P Set.univ
        = ∫⁻ z, (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞) z ∂(pointAveragedLaw p ξ η P) := by
          simpa only [Pi.one_apply] using
            (lintegral_one (μ := pointAveragedLaw p ξ η P)).symm
    _ = ∫⁻ ω, (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω)⁻¹ *
          ∫⁻ x, (p x : ℝ≥0∞) * (1 : ℝ≥0∞) ∂ξ ω ∂P := by
          exact lintegral_pointAveragedLaw hp hξ hη measurable_const
    _ = ∫⁻ ω, (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω)⁻¹ *
          ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          simp
    _ = ∫⁻ ω, ({ω | 0 < ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω ∧ ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω < ∞}.indicator
          (1 : Ω → ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          by_cases h0 : (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω) = 0
          · simp [Set.indicator, h0]
          · by_cases htop : (∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω) = ∞
            · simp [Set.indicator, htop]
            · have hmem : ω ∈ {ω | 0 < ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω ∧
                  ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω < ∞} := by
                refine ⟨lt_of_le_of_ne' bot_le h0, lt_top_iff_ne_top.2 htop⟩
              simp [Set.indicator, hmem, ENNReal.inv_mul_cancel h0 htop]
    _ = P {ω | 0 < ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω ∧ ∫⁻ x, (p x : ℝ≥0∞) ∂ξ ω < ∞} := by
          rw [lintegral_indicator_one hA]

end Targets

end Kallenberg.Internal.PalmMeasures
