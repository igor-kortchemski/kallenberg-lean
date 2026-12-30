/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.AverageKernels
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
-- `import all` for the private `lintegral_palmMeasureOn_eq`
import all Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
-- `import all` for the private `isVAddStationaryPair_of_ae_eq`
import all Kallenberg.Internal.PalmMeasures.InvariantAgreement
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Basic.ENNReal.Inv

/-! # Auxiliary results: Change of window and invariant density

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Density

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

private theorem integral_windowBind_eq_lintegral_palmMeasureOn
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {w : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_inv : ∀ (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T),
      w (Measure.vaddPair x z) = w z)
    (hw_eq : ∀ᵐ ω ∂P, w (ξ ω, η ω) = (sampleIntensity ξ P ω)⁻¹)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    {g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂(P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω))) =
      ∫⁻ z, w z * g z ∂palmMeasureOn B ξ η P := by
  rw [AverageKernels.window hξ hη.aemeasurable hB hg,
    lintegral_palmMeasureOn_eq (F := fun z ↦ w z * g z) hB hξ hη (hw_meas.mul hg)]
  apply lintegral_congr_ae
  filter_upwards [hξ.ae_isBoundedlyFinite, hw_eq] with ω hω hwω
  have hshift : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.vaddPair (-x) (ξ ω, η ω) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite hω
  have hg_shift : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      g (Measure.vaddPair (-x) (ξ ω, η ω)) := hg.comp hshift
  rw [← hwω, ← lintegral_const_mul (w (ξ ω, η ω)) hg_shift]
  apply lintegral_congr
  intro x
  rw [← hw_inv (-x) (ξ ω, η ω)]

/-- For a stationary pair, the modified Palm distribution integrates a measurable function `g ≥ 0`
as the Palm measure integrates `w * g`, for an invariant weight `w` equal to the inverse sample
intensity. -/
theorem PalmWindow.density (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    ∃ w : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞,
      Measurable w ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T),
        w (Measure.vaddPair x z) = w z) ∧
      (fun ω ↦ w (ξ ω, η ω)) =ᵐ[P] (fun ω ↦ (sampleIntensity ξ P ω)⁻¹) ∧
      ∀ g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞, Measurable g →
        (∫⁻ z, g z ∂modifiedPalmDistribution ξ η P) =
          ∫⁻ z, w z * g z ∂palmMeasure ξ η P := by
  obtain ⟨F, hF, hFcomp⟩ := Measurable.exists_eq_measurable_comp
    (mY := MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d))))
    (f := ξ) (g := sampleIntensity ξ P)
    (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P)
  let w : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞ := fun z ↦ (F z.1)⁻¹
  have hF_meas : Measurable F := hF.mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le _) le_rfl
  have hw_meas : Measurable w := measurable_inv.comp (hF_meas.comp measurable_fst)
  have hw_inv : ∀ (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T),
      w (Measure.vaddPair x z) = w z := by
    intro x z
    change (F (Measure.vaddPair x z).1)⁻¹ = (F z.1)⁻¹
    rw [vaddPair_fst]
    have htrans : z.1.map (x + ·) = Measure.translate x z.1 := by
      rw [Measure.translate]
      congr 1
      funext y
      exact add_comm x y
    rw [htrans, Kallenberg.Internal.ErgodicTheory.apply_translate_of_measurable_jointInvariants hF z.1 x]
  have hw_eq : ∀ ω, w (ξ ω, η ω) = (sampleIntensity ξ P ω)⁻¹ := by
    intro ω
    change (F (ξ ω))⁻¹ = (sampleIntensity ξ P ω)⁻¹
    rw [hFcomp]
    rfl
  let η' : Ω → T := ((hst 0).aemeasurable_snd.snd).mk η
  have hη'_meas : Measurable η' := ((hst 0).aemeasurable_snd.snd).measurable_mk
  have hη'_ae : η =ᵐ[P] η' := ((hst 0).aemeasurable_snd.snd).ae_eq_mk
  have hw_eq' : ∀ᵐ ω ∂P, w (ξ ω, η' ω) = (sampleIntensity ξ P ω)⁻¹ := by
    filter_upwards [hη'_ae] with ω hω
    rw [← hω]
    exact hw_eq ω
  have hcube_meas : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hη'_ident : ∀ g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞, Measurable g →
      (∫⁻ z, g z ∂modifiedPalmDistribution ξ η' P) =
        ∫⁻ z, w z * g z ∂palmMeasure ξ η' P := by
    intro g hg
    exact integral_windowBind_eq_lintegral_palmMeasureOn hξ hη'_meas hw_meas hw_inv hw_eq' hcube_meas hg
  refine ⟨w, hw_meas, hw_inv, ?_, ?_⟩
  · filter_upwards with ω
    exact hw_eq ω
  · intro g hg
    have hker_mod : (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
          fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) =ᵐ[P]
        (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
          fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
      filter_upwards [hη'_ae] with ω hω
      simp only [hω]
    have hmod_eq : modifiedPalmDistribution ξ η P = modifiedPalmDistribution ξ η' P :=
      Measure.bind_congr_right hker_mod
    have hker_palm : (fun ω ↦ ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
          fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) =ᵐ[P]
        (fun ω ↦ ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
          fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
      filter_upwards [hη'_ae] with ω hω
      simp only [hω]
    have hpalm_eq : palmMeasure ξ η P = palmMeasure ξ η' P :=
      Measure.bind_congr_right hker_palm
    calc
      (∫⁻ z, g z ∂modifiedPalmDistribution ξ η P)
          = ∫⁻ z, g z ∂modifiedPalmDistribution ξ η' P := by rw [hmod_eq]
      _ = ∫⁻ z, w z * g z ∂palmMeasure ξ η' P := hη'_ident g hg
      _ = ∫⁻ z, w z * g z ∂palmMeasure ξ η P := by rw [hpalm_eq]

end Density

section Target

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- For a stationary pair, the cube in the definition of the modified Palm distribution can be
replaced by any measurable set `B` of finite positive volume, with the factor `1 / λ^d B`. -/
theorem modifiedPalmDistribution_eq_inv_volume_smul_bind [IsFiniteMeasure P]
    (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB₀ : volume B ≠ 0) (hB₁ : volume B ≠ ∞) :
    modifiedPalmDistribution ξ η P = (volume B)⁻¹ • P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω) := by
  obtain ⟨w, hw_meas, hw_inv, hw_eq_ae, hw_int⟩ := PalmWindow.density hξ hst
  let η' : Ω → T := ((hst 0).aemeasurable_snd.snd).mk η
  have hη'_meas : Measurable η' := ((hst 0).aemeasurable_snd.snd).measurable_mk
  have hη'_ae : η =ᵐ[P] η' := ((hst 0).aemeasurable_snd.snd).ae_eq_mk
  have hst' : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η' P :=
    isVAddStationaryPair_of_ae_eq hst hη'_ae
  have hw_eq_ae' : ∀ᵐ ω ∂P, w (ξ ω, η' ω) = (sampleIntensity ξ P ω)⁻¹ := by
    filter_upwards [hη'_ae, hw_eq_ae] with ω hω hwω
    rw [← hω]
    exact hwω
  have hker_palm (B' : Set (EuclideanSpace ℝ (Fin d))) :
      (fun ω ↦ ((ξ ω).restrict B').map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) =ᵐ[P]
        (fun ω ↦ ((ξ ω).restrict B').map fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
    filter_upwards [hη'_ae] with ω hω
    simp only [hω]
  have hker_mod : (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
        fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) =ᵐ[P]
      (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      ((ξ ω).restrict (Kallenberg.euclideanCube (d := d) 1)).map
        fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
    filter_upwards [hη'_ae] with ω hω
    simp only [hω]
  have hmod_eq : modifiedPalmDistribution ξ η P = modifiedPalmDistribution ξ η' P :=
    Measure.bind_congr_right hker_mod
  have hpalm_eq : palmMeasure ξ η P = palmMeasure ξ η' P :=
    Measure.bind_congr_right (hker_palm (Kallenberg.euclideanCube (d := d) 1))
  have hwindow_eq (B' : Set (EuclideanSpace ℝ (Fin d))) :
      (P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict B').map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)) =
      (P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict B').map fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
    exact Measure.bind_congr_right (by
      filter_upwards [hη'_ae] with ω hω
      simp only [hω])
  have hN : ∀ g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞, Measurable g →
      (∫⁻ z, g z ∂(P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
        ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω))) =
      volume B * ∫⁻ z, g z ∂modifiedPalmDistribution ξ η P := by
    intro g hg
    calc
      (∫⁻ z, g z ∂(P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
          ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)))
          = ∫⁻ z, g z ∂(P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
              ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η' ω)) := by
            rw [hwindow_eq B]
      _ = ∫⁻ z, w z * g z ∂palmMeasureOn B ξ η' P :=
            integral_windowBind_eq_lintegral_palmMeasureOn hξ hη'_meas hw_meas hw_inv hw_eq_ae' hB hg
      _ = ∫⁻ z, w z * g z ∂(volume B • palmMeasure ξ η' P) := by
            rw [palmMeasureOn_eq_smul_palmMeasure hξ hη'_meas hst' hB]
      _ = volume B * ∫⁻ z, w z * g z ∂palmMeasure ξ η' P := by
            rw [lintegral_smul_measure]
            rfl
      _ = volume B * ∫⁻ z, w z * g z ∂palmMeasure ξ η P := by rw [hpalm_eq]
      _ = volume B * ∫⁻ z, g z ∂modifiedPalmDistribution ξ η P := by rw [hw_int g hg]
  refine (Measure.ext_iff_lintegral (μ := modifiedPalmDistribution ξ η P)
    ((volume B)⁻¹ • P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω))).2 ?_
  intro g hg
  rw [lintegral_smul_measure, hN g hg, smul_eq_mul, ENNReal.inv_mul_cancel_left hB₀ hB₁]

end Target

end Kallenberg.Internal.PalmMeasures
