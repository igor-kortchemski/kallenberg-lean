/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
-- `import all` for the private `lintegral_palmMeasureOn_eq`
import all Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
import Kallenberg.Internal.PalmMeasures.AverageKernels
-- `import all` for the private `lintegral_restrict_ae_eq_lintegral_palmMeasureOnMap`
import all Kallenberg.Internal.PalmMeasures.AverageKernels
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.Exchangeability.SecondMomentTightness

/-! # Auxiliary results: Ergodic density, mass, normalization and versions

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

private noncomputable abbrev palmMassEuclideanInvariants (d : ℕ) :
    MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- [kallenberg2021], before Theorem 31.6: if the law of `ξ` is ergodic, then `ξ̄ = E ξ [0,1)^d`
almost surely. -/
theorem sampleIntensity_ae_eq_lintegral_of_ergodicFamily [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (herg : ErgodicFamily (Measure.translate (E := EuclideanSpace ℝ (Fin d))) (P.map ξ)) :
    sampleIntensity ξ P =ᵐ[P] fun _ ↦ ∫⁻ ω, ξ ω (euclideanCube 1) ∂P := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := euclideanCube (d := d) 1
  have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  have hle : (palmMassEuclideanInvariants d).comap ξ ≤ m :=
    Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ
  have hconst : Measurable[(palmMassEuclideanInvariants d).comap ξ]
      (fun _ : Ω ↦ ∫⁻ ω, ξ ω C ∂P) := measurable_const
  have hXY : ∀ s, MeasurableSet[(palmMassEuclideanInvariants d).comap ξ] s →
      ∫⁻ ω in s, (fun _ : Ω ↦ ∫⁻ ω, ξ ω C ∂P) ω ∂P = ∫⁻ ω in s, ξ ω C ∂P := by
    intro s hs
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    obtain ⟨hAm, hAinv⟩ := Kallenberg.Internal.ErgodicTheory.measurableSet_jointInvariants_iff.mp hA
    rcases herg.measure_eq_zero_or hAm hAinv with h0 | h0
    · have hP0 : P (ξ ⁻¹' A) = 0 := by
        rw [← Measure.map_apply hξ hAm]
        exact h0
      rw [Measure.restrict_zero_set hP0]
      simp
    · have hP0 : P (ξ ⁻¹' A)ᶜ = 0 := by
        have h : (P.map ξ) Aᶜ = P (ξ ⁻¹' A)ᶜ := by
          rw [Measure.map_apply hξ hAm.compl, Set.preimage_compl]
        rw [← h]
        exact h0
      have hae : ∀ᵐ ω ∂P, ω ∈ ξ ⁻¹' A := by
        rw [ae_iff]
        exact hP0
      rw [Measure.restrict_eq_self_of_ae_mem hae]
      rw [lintegral_const]
      simp
  have h := ae_eq_condLExp hle P (fun ω ↦ ξ ω C) hconst hXY
  exact h.symm

/-- The mass of the modified Palm distribution is `P {0 < ξ̄ < ∞}`. So, for a probability measure
`P`, it is a probability measure in the case considered by the book, and only then. -/
theorem modifiedPalmDistribution_univ [IsFiniteMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) :
    modifiedPalmDistribution ξ η P Set.univ = P {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := euclideanCube (d := d) 1
  have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  have hle : (palmMassEuclideanInvariants d).comap ξ ≤ m :=
    Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable
  have hYmeas : Measurable (fun ω ↦ ξ ω C) := (Measure.measurable_coe hC).comp hξ.measurable
  have hw : Measurable[(palmMassEuclideanInvariants d).comap ξ]
      (fun ω ↦ (sampleIntensity ξ P ω)⁻¹) :=
    measurable_inv.comp (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P)
  have hsmeas : Measurable (sampleIntensity ξ P) :=
    (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono hle le_rfl
  have hA : MeasurableSet {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} :=
    (measurableSet_lt measurable_const hsmeas).inter (measurableSet_lt hsmeas measurable_const)
  calc
    modifiedPalmDistribution ξ η P Set.univ
        = ∫⁻ z, (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞) z ∂(modifiedPalmDistribution ξ η P) := by
          simpa only [Pi.one_apply] using
            (lintegral_one (μ := modifiedPalmDistribution ξ η P)).symm
    _ = ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
          ∫⁻ x in C, (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
            (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P :=
          lintegral_modifiedPalmDistribution hξ hη measurable_const
    _ = ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ * ξ ω C ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          congr 1
          simp_rw [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ]
    _ = ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ * sampleIntensity ξ P ω ∂P := by
          change ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ * ξ ω C ∂P =
            ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
              P⁻[fun ω ↦ ξ ω C | (palmMassEuclideanInvariants d).comap ξ] ω ∂P
          exact (Kallenberg.Internal.Exchangeability.lintegral_mul_condLExp hle P hYmeas hw).symm
    _ = P {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} := by
          rw [← lintegral_indicator_one hA]
          refine lintegral_congr fun ω ↦ ?_
          by_cases h0 : sampleIntensity ξ P ω = 0
          · simp [Set.indicator, h0]
          · by_cases htop : sampleIntensity ξ P ω = ∞
            · simp [Set.indicator, htop]
            · have hmem : ω ∈ {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} :=
                ⟨lt_of_le_of_ne' bot_le h0, lt_top_iff_ne_top.2 htop⟩
              simp [Set.indicator, hmem, ENNReal.inv_mul_cancel h0 htop]

/-- Under the hypotheses of `modifiedPalmDistribution_univ`, the modified Palm distribution is a
probability measure. -/
theorem PalmMass.probability [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) :
    IsProbabilityMeasure (modifiedPalmDistribution ξ η P) := by
  rw [isProbabilityMeasure_iff, modifiedPalmDistribution_univ hξ hη]
  have hle : (palmMassEuclideanInvariants d).comap ξ ≤ m :=
    Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable
  have hsmeas : Measurable (sampleIntensity ξ P) :=
    (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono hle le_rfl
  have hA : MeasurableSet {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} :=
    (measurableSet_lt measurable_const hsmeas).inter (measurableSet_lt hsmeas measurable_const)
  exact (mem_ae_iff_prob_eq_one hA).mp hpos

/-- Check of `IsModifiedPalmVersion`: under the hypotheses of 31.6, the space of a modified Palm
version is a probability space. -/
theorem isProbabilityMeasure_of_isModifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) : IsProbabilityMeasure P' := by
  exact hver.isProbabilityMeasure_iff.2 (PalmMass.probability hξ hη hpos)

/-- In the setting before Theorem 31.6 of [kallenberg2021], if the sample intensity is almost surely
constant, then the modified Palm distribution is the Palm distribution, that is, the Palm measure
divided by its mass. By `sampleIntensity_ae_eq_lintegral_of_ergodicFamily` this applies to an
ergodic `ξ`. If the constant is `0` or `∞`, both sides are `0` in Lean. -/
theorem modifiedPalmDistribution_eq_palmDistribution_of_ae_eq_const [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) {c : ℝ≥0∞}
    (hc : sampleIntensity ξ P =ᵐ[P] fun _ ↦ c) :
    modifiedPalmDistribution ξ η P = palmDistribution ξ η P := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := euclideanCube (d := d) 1
  have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  let η' := hη.mk η
  have hη' : Measurable η' := hη.measurable_mk
  have hη_eq : η =ᵐ[P] η' := hη.ae_eq_mk
  have hle : (palmMassEuclideanInvariants d).comap ξ ≤ m :=
    Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable
  have hmod_eq : modifiedPalmDistribution ξ η P = modifiedPalmDistribution ξ η' P := by
    unfold modifiedPalmDistribution
    refine Measure.bind_congr_right ?_
    filter_upwards [hη_eq] with ω hω
    simp only [η', hω]
  have hpalm_eq : palmMeasure ξ η P = palmMeasure ξ η' P := by
    unfold palmMeasure palmMeasureOn
    refine Measure.bind_congr_right ?_
    filter_upwards [hη_eq] with ω hω
    simp only [η', hω]
  have hPalmMass : palmMeasure ξ η' P Set.univ = c := by
    rw [palmMeasure_apply_univ_eq_bind_cube hξ hη']
    rw [Measure.bind_apply hC hξ.measurable.aemeasurable]
    have hsample_lin : ∫⁻ ω, sampleIntensity ξ P ω ∂P = ∫⁻ ω, ξ ω C ∂P := by
      change ∫⁻ ω, P⁻[fun ω ↦ ξ ω C | (palmMassEuclideanInvariants d).comap ξ] ω ∂P =
        ∫⁻ ω, ξ ω C ∂P
      exact lintegral_condLExp hle P (fun ω ↦ ξ ω C)
    have hsample_const : ∫⁻ ω, sampleIntensity ξ P ω ∂P = c := by
      calc
        ∫⁻ ω, sampleIntensity ξ P ω ∂P = ∫⁻ ω, c ∂P := lintegral_congr_ae hc
        _ = c * P Set.univ := lintegral_const c
        _ = c := by simp
    exact hsample_lin.symm.trans hsample_const
  have hmod_smul : modifiedPalmDistribution ξ η' P = c⁻¹ • palmMeasure ξ η' P := by
    apply (Measure.ext_iff_lintegral _).2
    intro f hf
    rw [lintegral_modifiedPalmDistribution hξ hη'.aemeasurable hf]
    rw [lintegral_smul_measure, smul_eq_mul]
    have hpalm_int : ∫⁻ z, f z ∂(palmMeasure ξ η' P) =
        ∫⁻ ω, ∫⁻ x in C, f (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂ξ ω ∂P := by
      simpa [palmMeasure, C] using
        lintegral_palmMeasureOn_eq (B := C) hC hξ hη' (F := f) hf
    rw [hpalm_int]
    have hF_eq : (fun ω ↦ ∫⁻ x in C, f (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂ξ ω) =ᵐ[P]
        fun ω ↦ ∫⁻ z, f z ∂palmMeasureOnMap (T := T) C ((ξ ω).boundedlyFiniteVersion, η' ω) :=
      lintegral_restrict_ae_eq_lintegral_palmMeasureOnMap hξ (B := C) (f := f) hf
    have hF_aemeas : AEMeasurable
        (fun ω ↦ ∫⁻ x in C, f (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂ξ ω) P := by
      have hmeas : Measurable fun ω ↦
          ∫⁻ z, f z ∂palmMeasureOnMap (T := T) C ((ξ ω).boundedlyFiniteVersion, η' ω) := by
        have hcomp : Measurable fun p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦
            ∫⁻ z, f z ∂palmMeasureOnMap (T := T) C p :=
          (Measure.measurable_lintegral hf).comp (measurable_palmMeasureOnMap hC)
        have hpair : Measurable fun ω ↦ ((ξ ω).boundedlyFiniteVersion, η' ω) :=
          (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hη'
        exact hcomp.comp hpair
      exact (aemeasurable_congr hF_eq).2 hmeas.aemeasurable
    have hsc : (fun ω ↦ (sampleIntensity ξ P ω)⁻¹ *
          ∫⁻ x in C, f (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂ξ ω) =ᵐ[P]
        fun ω ↦ c⁻¹ * ∫⁻ x in C, f (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂ξ ω := by
      filter_upwards [hc] with ω hω
      rw [hω]
    rw [lintegral_congr_ae hsc, lintegral_const_mul'' c⁻¹ hF_aemeas]
  have hpalm_dist_eq : palmDistribution ξ η' P = palmDistribution ξ η P := by
    unfold palmDistribution
    rw [hpalm_eq]
  calc
    modifiedPalmDistribution ξ η P
        = modifiedPalmDistribution ξ η' P := hmod_eq
    _ = c⁻¹ • palmMeasure ξ η' P := hmod_smul
    _ = palmDistribution ξ η' P := by rw [palmDistribution, hPalmMass]
    _ = palmDistribution ξ η P := hpalm_dist_eq

end Kallenberg.Internal.PalmMeasures
