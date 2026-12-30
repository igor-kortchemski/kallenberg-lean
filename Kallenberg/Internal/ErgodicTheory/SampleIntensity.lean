/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.Measure.TotalVariation
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Auxiliary results

The intensity and the sample intensity of a stationary random measure on ℝ^d.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- The volume of the unit half-open cube in `ℝ^d` is `1`. -/
private lemma volume_euclideanCube_one (d : ℕ) :
    volume (Kallenberg.euclideanCube (d := d) 1) = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hneg : volume (Neg.neg ⁻¹' C) = volume C :=
    (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage hCmeas.nullMeasurableSet
  have hvol : volume (Neg.neg ⁻¹' C) = 1 := by
    simpa [C, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.volume_neg_euclideanCube (d := d) (h := 1) (zero_le_one))
  rw [← hneg, hvol]

/-- On the preimage of an invariant measurable set of measures, integrating the mass of a
translated set gives the same value as integrating the mass of the original set. -/
private lemma setLIntegral_translate_eq_of_invariant {Ω E : Type*} [MeasurableSpace Ω]
    [AddGroup E] [MeasurableSpace E] [MeasurableAdd E] {P : Measure Ω}
    {ξ : Ω → Measure E} (hξmeas : Measurable ξ)
    (hstat : ∀ s, IdentDistrib (fun ω ↦ (ξ ω).translate s) ξ P P)
    {I : Set (Measure E)} (hImeas : MeasurableSet I)
    (hIinv : ∀ s, Measure.translate s ⁻¹' I = I)
    {B : Set E} (hB : MeasurableSet B) (s : E) :
    (∫⁻ ω in ξ ⁻¹' I, (ξ ω).translate s B ∂P) =
      ∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P := by
  let φ : Ω → Measure E := fun ω ↦ (ξ ω).translate s
  have hφ : Measurable φ :=
    (Measure.measurable_map (fun x : E ↦ x + s) (measurable_add_const s)).comp hξmeas
  have hψ : Measurable fun μ : Measure E ↦ μ B := Measure.measurable_coe hB
  have hpre : φ ⁻¹' I = ξ ⁻¹' I := by
    change ξ ⁻¹' (Measure.translate s ⁻¹' I) = ξ ⁻¹' I
    rw [hIinv s]
  have hmap : P.map φ = P.map ξ := (hstat s).map_eq
  calc
    (∫⁻ ω in ξ ⁻¹' I, (ξ ω).translate s B ∂P)
        = ∫⁻ ω in φ ⁻¹' I, (φ ω) B ∂P := by rw [hpre]
    _ = ∫⁻ μ in I, μ B ∂(P.map φ) := (setLIntegral_map hImeas hψ hφ).symm
    _ = ∫⁻ μ in I, μ B ∂(P.map ξ) := by rw [hmap]
    _ = ∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P := setLIntegral_map hImeas hψ hξmeas

/-- Along a fixed measure finite on bounded sets, integrating the masses of the translates of a
measurable set over the unit cube equals integrating the masses of `y - C` over `y` in that set. -/
private lemma lintegral_translate_apply_eq_lintegral_preimage_sub {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite μ]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (∫⁻ t in Kallenberg.euclideanCube (d := d) 1,
        (μ.translate t) B ∂volume) =
      ∫⁻ y in B, μ {x | y - x ∈ Kallenberg.euclideanCube (d := d) 1} ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hCnegmeas : MeasurableSet (Neg.neg ⁻¹' C : Set E) := measurable_neg hCmeas
  let f : E → E → ℝ≥0∞ := fun t x ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + t)
  have hf : Measurable (Function.uncurry f) := by
    change Measurable fun p : E × E ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 + p.1)
    exact (measurable_const.indicator hB).comp (measurable_snd.add measurable_fst)
  have hleft : (∫⁻ t in C, (μ.translate t) B ∂volume) =
      ∫⁻ t in C, ∫⁻ x, f t x ∂μ ∂volume := by
    refine setLIntegral_congr_fun hCmeas fun t _ ↦ ?_
    rw [Measure.translate, Measure.map_apply (measurable_add_const t) hB]
    change μ {x : E | x + t ∈ B} = ∫⁻ x, f t x ∂μ
    have hset : MeasurableSet {x : E | x + t ∈ B} := (measurable_add_const t) hB
    rw [← lintegral_indicator_one hset]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x + t ∈ B <;> simp [f, Set.indicator, hx]
  have hswap : (∫⁻ t in C, ∫⁻ x, f t x ∂μ ∂volume) =
      ∫⁻ x, ∫⁻ t in C, f t x ∂volume ∂μ := by
    have hfa : AEMeasurable (Function.uncurry f) ((volume.restrict C).prod μ) :=
      hf.aemeasurable
    exact lintegral_lintegral_swap (μ := volume.restrict C) (ν := μ) hfa
  have hright : (∫⁻ x, ∫⁻ t in C, f t x ∂volume ∂μ) =
      ∫⁻ x, (volume.restrict C) {t : E | x + t ∈ B} ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hS : MeasurableSet {t : E | x + t ∈ B} := (measurable_const_add x) hB
    rw [← lintegral_indicator_one hS]
    refine setLIntegral_congr_fun hCmeas fun t _ ↦ ?_
    by_cases ht : x + t ∈ B <;> simp [f, Set.indicator, ht]
  have hprod : (∫⁻ x, (volume.restrict C) {t : E | x + t ∈ B} ∂μ) =
      (μ.prod (volume.restrict C)) {p : E × E | p.1 + p.2 ∈ B} := by
    have hP : MeasurableSet {p : E × E | p.1 + p.2 ∈ B} :=
      hB.preimage (measurable_fst.add measurable_snd)
    exact (Measure.prod_apply hP).symm
  have hconv_left : (∫⁻ t in C, (μ.translate t) B ∂volume) =
      (μ ∗ volume.restrict C) B := by
    calc
      (∫⁻ t in C, (μ.translate t) B ∂volume)
          = ∫⁻ t in C, ∫⁻ x, f t x ∂μ ∂volume := hleft
      _ = ∫⁻ x, ∫⁻ t in C, f t x ∂volume ∂μ := hswap
      _ = ∫⁻ x, (volume.restrict C) {t : E | x + t ∈ B} ∂μ := hright
      _ = (μ.prod (volume.restrict C)) {p : E × E | p.1 + p.2 ∈ B} := hprod
      _ = (μ ∗ volume.restrict C) B := by
        rw [Measure.conv]
        exact (Measure.map_apply (μ := μ.prod (volume.restrict C))
          (f := fun p : E × E ↦ p.1 + p.2)
          (measurable_fst.add measurable_snd) hB).symm
  have hconv_right : (μ ∗ volume.restrict C) B =
      ∫⁻ y in B, μ {x | y - x ∈ C} ∂volume := by
    have h := Kallenberg.Internal.Measure.conv_restrict_neg_apply (G := E) μ
      (volume : Measure E) (C := Neg.neg ⁻¹' C) hCnegmeas hB
    have hres : Neg.neg ⁻¹' (Neg.neg ⁻¹' C : Set E) = C := by
      ext x
      change -(-x) ∈ C ↔ x ∈ C
      rw [neg_neg]
    have himg : ∀ y : E, (fun b : E ↦ y + b) '' (Neg.neg ⁻¹' C) =
        {x : E | y - x ∈ C} := by
      intro y
      ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hb' : -b ∈ C := by simpa using hb
        have hsub : y - (y + b) = -b := by abel
        simpa only [Set.mem_ofPred_eq, hsub] using hb'
      · intro hx
        refine ⟨x - y, ?_, ?_⟩
        · have hneg : -(x - y) = y - x := by abel
          rw [Set.mem_preimage, hneg]
          exact hx
        · change y + (x - y) = x
          rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
          exact add_sub_cancel_left y x
    rw [hres] at h
    calc
      (μ ∗ volume.restrict C) B
          = ∫⁻ y in B, μ ((fun b : E ↦ y + b) '' (Neg.neg ⁻¹' C)) ∂volume := h
      _ = ∫⁻ y in B, μ {x : E | y - x ∈ C} ∂volume := by
        refine setLIntegral_congr_fun hB fun y _ ↦ ?_
        rw [himg y]
  exact hconv_left.trans hconv_right

/-- On the preimage of an invariant measurable set of measures, the integral of `ξ B` for a
stationary random measure with boundedly finite values is `λ^d B` times the integral of
`ξ (euclideanCube 1)`. -/
private lemma setLIntegral_measure_eq_mul_volume_of_isBoundedlyFinite_stationary
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξmeas : Measurable ξ) (hξbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hstat : ∀ s, IdentDistrib (fun ω ↦ (ξ ω).translate s) ξ P P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {I : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hImeas : MeasurableSet I)
    (hIinv : ∀ s, Measure.translate s ⁻¹' I = I) :
    (∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P) =
      volume B * ∫⁻ ω in ξ ⁻¹' I, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let Cneg : Set E := Neg.neg ⁻¹' C
  let A : Set Ω := ξ ⁻¹' I
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hCnegmeas : MeasurableSet Cneg := measurable_neg hCmeas
  have hAmeas : MeasurableSet A := hξmeas hImeas
  let ξbfm : Ω → BoundedlyFiniteMeasure E := fun ω ↦ ⟨ξ ω, hξbf ω⟩
  have hξbfm : Measurable ξbfm := hξmeas.subtype_mk
  have htrans_meas : Measurable fun p : Ω × E ↦ (ξ p.1).translate p.2 := by
    have hpair : Measurable fun p : Ω × E ↦ (ξbfm p.1, p.2) :=
      (hξbfm.comp measurable_fst).prodMk measurable_snd
    exact (measurable_translate_boundedlyFiniteMeasure (d := d)).comp hpair
  have hHC_meas : Measurable fun p : Ω × E ↦ (ξ p.1).translate (-p.2) Cneg := by
    have hpair : Measurable fun p : Ω × E ↦ (ξbfm p.1, -p.2) :=
      (hξbfm.comp measurable_fst).prodMk measurable_snd.neg
    have htr : Measurable fun p : Ω × E ↦ (ξ p.1).translate (-p.2) :=
      (measurable_translate_boundedlyFiniteMeasure (d := d)).comp hpair
    exact (Measure.measurable_coe hCnegmeas).comp htr
  have hshift : ∀ (D : Set E), MeasurableSet D → ∀ s : E,
      (∫⁻ ω in A, (ξ ω).translate s D ∂P) = ∫⁻ ω in A, ξ ω D ∂P :=
    fun D hD s ↦ setLIntegral_translate_eq_of_invariant hξmeas hstat hImeas hIinv hD s
  have hFor : ∀ {D : Set E}, MeasurableSet D →
      (∫⁻ ω in A, ξ ω D ∂P) = volume D * ∫⁻ ω in A, ξ ω Cneg ∂P := by
    intro D hD
    let FD : Ω × E → ℝ≥0∞ := fun p ↦ (ξ p.1).translate p.2 D
    have hFD_meas : Measurable FD := (Measure.measurable_coe hD).comp htrans_meas
    have hconst : (∫⁻ s in C, ∫⁻ ω in A, ξ ω D ∂P ∂volume) =
        ∫⁻ ω in A, ξ ω D ∂P := by
      rw [setLIntegral_const, volume_euclideanCube_one d]
      simp
    have hLstep : (∫⁻ s in C, ∫⁻ ω in A, ξ ω D ∂P ∂volume) =
        ∫⁻ s in C, ∫⁻ ω in A, (ξ ω).translate s D ∂P ∂volume := by
      refine setLIntegral_congr_fun hCmeas fun s _ ↦ ?_
      exact (hshift D hD s).symm
    have hswap1 : (∫⁻ s in C, ∫⁻ ω in A, (ξ ω).translate s D ∂P ∂volume) =
        ∫⁻ ω in A, ∫⁻ s in C, (ξ ω).translate s D ∂volume ∂P := by
      have hfun_meas : Measurable
          (Function.uncurry fun (s : E) (ω : Ω) ↦ (ξ ω).translate s D) :=
        hFD_meas.comp measurable_swap
      have hle : (volume.restrict C).prod (P.restrict A) ≤
          (volume : Measure E).prod P :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      have hswap := lintegral_lintegral_swap (μ := volume.restrict C) (ν := P.restrict A)
        (f := fun (s : E) (ω : Ω) ↦ (ξ ω).translate s D)
        (hfun_meas.aemeasurable.mono_ac hle.absolutelyContinuous)
      simpa using hswap
    have hpoint : ∀ ω : Ω,
        (∫⁻ s in C, (ξ ω).translate s D ∂volume) =
          ∫⁻ y in D, (ξ ω).translate (-y) Cneg ∂volume := by
      intro ω
      have : SigmaFinite (ξ ω) := Measure.sigmaFinite_of_isBoundedlyFinite (ξ ω)
      rw [lintegral_translate_apply_eq_lintegral_preimage_sub (μ := ξ ω) hD]
      refine setLIntegral_congr_fun hD fun y _ ↦ ?_
      rw [Measure.translate, Measure.map_apply (measurable_add_const (-y)) hCnegmeas]
      have hset : {x : E | y - x ∈ C} = (fun x : E ↦ x + (-y)) ⁻¹' Cneg := by
        ext x
        change y - x ∈ C ↔ -(x + (-y)) ∈ C
        have hEq : -(x + (-y)) = y - x := by
          rw [neg_add, neg_neg, sub_eq_add_neg, add_comm]
        rw [hEq]
      rw [hset]
    have hmid : (∫⁻ ω in A, ∫⁻ s in C, (ξ ω).translate s D ∂volume ∂P) =
        ∫⁻ ω in A, ∫⁻ y in D, (ξ ω).translate (-y) Cneg ∂volume ∂P := by
      refine setLIntegral_congr_fun hAmeas fun ω _ ↦ ?_
      exact hpoint ω
    have hswap2 : (∫⁻ ω in A, ∫⁻ y in D, (ξ ω).translate (-y) Cneg ∂volume ∂P) =
        ∫⁻ y in D, ∫⁻ ω in A, (ξ ω).translate (-y) Cneg ∂P ∂volume := by
      have hle : (P.restrict A).prod (volume.restrict D) ≤ P.prod (volume : Measure E) :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      exact lintegral_lintegral_swap (μ := P.restrict A) (ν := volume.restrict D)
        (f := fun (ω : Ω) (y : E) ↦ (ξ ω).translate (-y) Cneg)
        (hHC_meas.aemeasurable.mono_ac hle.absolutelyContinuous)
    have hfinal : (∫⁻ y in D, ∫⁻ ω in A, (ξ ω).translate (-y) Cneg ∂P ∂volume) =
        volume D * ∫⁻ ω in A, ξ ω Cneg ∂P := by
      calc
        (∫⁻ y in D, ∫⁻ ω in A, (ξ ω).translate (-y) Cneg ∂P ∂volume)
            = ∫⁻ y in D, ∫⁻ ω in A, ξ ω Cneg ∂P ∂volume := by
              refine setLIntegral_congr_fun hD fun y _ ↦ ?_
              exact hshift Cneg hCnegmeas (-y)
        _ = (∫⁻ ω in A, ξ ω Cneg ∂P) * volume D := by
              rw [setLIntegral_const]
        _ = volume D * ∫⁻ ω in A, ξ ω Cneg ∂P := mul_comm _ _
    calc
      (∫⁻ ω in A, ξ ω D ∂P)
          = ∫⁻ s in C, ∫⁻ ω in A, ξ ω D ∂P ∂volume := hconst.symm
      _ = ∫⁻ s in C, ∫⁻ ω in A, (ξ ω).translate s D ∂P ∂volume := hLstep
      _ = ∫⁻ ω in A, ∫⁻ s in C, (ξ ω).translate s D ∂volume ∂P := hswap1
      _ = ∫⁻ ω in A, ∫⁻ y in D, (ξ ω).translate (-y) Cneg ∂volume ∂P := hmid
      _ = ∫⁻ y in D, ∫⁻ ω in A, (ξ ω).translate (-y) Cneg ∂P ∂volume := hswap2
      _ = volume D * ∫⁻ ω in A, ξ ω Cneg ∂P := hfinal
  have hCeq : (∫⁻ ω in A, ξ ω C ∂P) = ∫⁻ ω in A, ξ ω Cneg ∂P := by
    have h := hFor hCmeas
    rw [volume_euclideanCube_one d] at h
    simpa using h
  have hBD := hFor hB
  rw [hBD, ← hCeq]

/-- Used for `bind_eq_smul_volume_of_isStationaryRandomMeasure` and for the check of
`sampleIntensity`: let `ξ` be a stationary random measure on `ℝ^d` and let `I` be an invariant
measurable set of measures. The integral of `ξ B` over `{ξ ∈ I}` is `λ^d B` times the integral of
`ξ (euclideanCube 1)` over the same event. -/
theorem setLIntegral_measure_eq_mul_volume_euclideanCube_of_isStationaryRandomMeasure
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {I : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hI : MeasurableSet[MeasurableSpace.jointInvariants
      (Measure.translate (E := EuclideanSpace ℝ (Fin d)))] I) :
    (∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P) =
      volume B * ∫⁻ ω in ξ ⁻¹' I, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
  obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
  let E := EuclideanSpace ℝ (Fin d)
  let ξ' : Ω → Measure E := fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure E)
  have hξ'meas : Measurable ξ' := by
    have hcomp : Measurable (fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure E)) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp
        ((Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := E)).comp hξ.measurable)
    simpa [ξ'] using hcomp
  have hξ'bf : ∀ ω, (ξ' ω).IsBoundedlyFinite := fun _ ↦ inferInstance
  have hξ'ae : ξ' =ᵐ[P] ξ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  have hstat' : ∀ s : E, IdentDistrib (fun ω ↦ (ξ' ω).translate s) ξ' P P := by
    have hξ'ξ : IdentDistrib ξ' ξ P P := IdentDistrib.of_ae_eq hξ'meas.aemeasurable hξ'ae
    have hξξ' : IdentDistrib ξ ξ' P P := hξ'ξ.symm
    intro s
    have hTmeas : Measurable (fun μ : Measure E ↦ μ.translate s) :=
      Measure.measurable_map (fun x : E ↦ x + s) (measurable_add_const s)
    exact ((hξ'ξ.comp hTmeas).trans (hξ.identDistrib_translate s)).trans hξξ'
  have hkey := setLIntegral_measure_eq_mul_volume_of_isBoundedlyFinite_stationary
    hξ'meas hξ'bf hstat' hB hImeas hIinv
  have hset_ae : ξ' ⁻¹' I =ᵐ[P] ξ ⁻¹' I := by
    filter_upwards [hξ'ae] with ω hω
    simp only [Set.mem_preimage]
    rw [hω]
  have htransfer : ∀ {D : Set E}, MeasurableSet D →
      (∫⁻ ω in ξ' ⁻¹' I, ξ' ω D ∂P) = ∫⁻ ω in ξ ⁻¹' I, ξ ω D ∂P := by
    intro D hD
    calc
      (∫⁻ ω in ξ' ⁻¹' I, ξ' ω D ∂P)
          = ∫⁻ ω in ξ' ⁻¹' I, ξ ω D ∂P := by
            refine setLIntegral_congr_fun_ae (hξ'meas hImeas) ?_
            filter_upwards [hξ'ae] with ω hω _
            rw [hω]
      _ = ∫⁻ ω in ξ ⁻¹' I, ξ ω D ∂P :=
            setLIntegral_congr (f := fun ω ↦ ξ ω D) hset_ae
  have hB' := htransfer hB
  have hC' := htransfer (Kallenberg.Internal.Measure.measurableSet_euclideanCube 1)
  calc
    (∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P)
        = ∫⁻ ω in ξ' ⁻¹' I, ξ' ω B ∂P := hB'.symm
    _ = volume B * ∫⁻ ω in ξ' ⁻¹' I, ξ' ω (Kallenberg.euclideanCube 1) ∂P := hkey
    _ = volume B * ∫⁻ ω in ξ ⁻¹' I, ξ ω (Kallenberg.euclideanCube 1) ∂P :=
          congrArg (fun z : ℝ≥0∞ ↦ volume B * z) hC'

/-- [kallenberg2021], before Lemma 25.16: the mean measure of a stationary random measure on
`ℝ^d` is a multiple of Lebesgue measure. The factor, which can be infinite, is the intensity. -/
theorem bind_eq_smul_volume_of_isStationaryRandomMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) :
    P.bind ξ = P.bind ξ (Kallenberg.euclideanCube 1) • volume := by
  refine Measure.ext fun B hB ↦ ?_
  have hCmeas : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  rw [Measure.bind_apply hB hξ.measurable.aemeasurable, Measure.smul_apply,
    Measure.bind_apply hCmeas hξ.measurable.aemeasurable]
  have hkey := setLIntegral_measure_eq_mul_volume_euclideanCube_of_isStationaryRandomMeasure
    (P := P) (d := d) (B := B) (I := Set.univ) hξ hB MeasurableSet.univ
  have hkey' : (∫⁻ ω, ξ ω B ∂P) =
      volume B * ∫⁻ ω, ξ ω (Kallenberg.euclideanCube (d := d) 1) ∂P := by
    simpa [Set.preimage_univ] using hkey
  calc
    (∫⁻ ω, ξ ω B ∂P)
        = volume B * ∫⁻ ω, ξ ω (Kallenberg.euclideanCube (d := d) 1) ∂P := hkey'
    _ = (∫⁻ ω, ξ ω (Kallenberg.euclideanCube (d := d) 1) ∂P) * volume B := mul_comm _ _

/-- The exactly invariant σ-field of translations on measures on `ℝ^d`. -/
private noncomputable abbrev euclideanInvariants (d : ℕ) :
    MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))

/-- Check of `sampleIntensity`: the unit cube of the definition can be replaced by any measurable
`B` with `0 < λ^d B < ∞`, that is `ξ̄ = E(ξ B | 𝓘_ξ) / λ^d B` almost surely. -/
theorem sampleIntensity_ae_eq_condLExp_div_volume {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hB₀ : volume B ≠ 0)
    (hB₁ : volume B ≠ ∞) :
    sampleIntensity ξ P =ᵐ[P] fun ω ↦ P⁻[fun ω ↦ ξ ω B |
      (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] ω /
        volume B := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let mB : ℝ≥0∞ := volume B
  let fB : Ω → ℝ≥0∞ := fun ω ↦ ξ ω B
  let fC : Ω → ℝ≥0∞ := fun ω ↦ ξ ω C
  have hset_eq : ∀ s, MeasurableSet[(euclideanInvariants d).comap ξ] s →
      (∫⁻ ω in s, fB ω ∂P) = mB * ∫⁻ ω in s, fC ω ∂P := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    simpa [mB, fB, fC, C] using
      setLIntegral_measure_eq_mul_volume_euclideanCube_of_isStationaryRandomMeasure
        hξ hB hI
  have hle : ((euclideanInvariants d).comap ξ) ≤ m := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hξ.measurable (measurableSet_jointInvariants_iff.mp hI).1
  have hYmeas : Measurable[(euclideanInvariants d).comap ξ]
      fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω / mB := by
    have hcomm : (fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω / mB) =
        fun ω ↦ mB⁻¹ * P⁻[fB | (euclideanInvariants d).comap ξ] ω := by
      funext ω
      rw [div_eq_mul_inv, mul_comm]
    rw [hcomm]
    exact measurable_const.mul (measurable_condLExp ((euclideanInvariants d).comap ξ) P fB)
  have hY_eq : (fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω / mB) =ᵐ[P]
      P⁻[fC | (euclideanInvariants d).comap ξ] := by
    refine ae_eq_condLExp (mΩ := (euclideanInvariants d).comap ξ) (hm := hle) P fC hYmeas ?_
    intro s hs
    have hcondInt := setLIntegral_condLExp hle P fB hs
    have hcond_meas : Measurable fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω :=
      measurable_condLExp' ((euclideanInvariants d).comap ξ) P fB
    have hcomm : (fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω / mB) =
        fun ω ↦ mB⁻¹ * P⁻[fB | (euclideanInvariants d).comap ξ] ω := by
      funext ω
      rw [div_eq_mul_inv, mul_comm]
    rw [hcomm]
    calc
      (∫⁻ ω in s, mB⁻¹ * P⁻[fB | (euclideanInvariants d).comap ξ] ω ∂P)
          = mB⁻¹ * ∫⁻ ω in s, P⁻[fB | (euclideanInvariants d).comap ξ] ω ∂P :=
            lintegral_const_mul mB⁻¹ hcond_meas
      _ = mB⁻¹ * ∫⁻ ω in s, fB ω ∂P := by rw [hcondInt]
      _ = mB⁻¹ * (mB * ∫⁻ ω in s, fC ω ∂P) := by rw [hset_eq s hs]
      _ = ∫⁻ ω in s, fC ω ∂P := ENNReal.inv_mul_cancel_left hB₀ hB₁
  change P⁻[fC | (euclideanInvariants d).comap ξ] =ᵐ[P]
    fun ω ↦ P⁻[fB | (euclideanInvariants d).comap ξ] ω / mB
  exact hY_eq.symm

end Kallenberg.Internal.ErgodicTheory
