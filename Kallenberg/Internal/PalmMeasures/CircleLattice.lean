/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.CircleOrbit
public import Kallenberg.Internal.PalmMeasures.AverageKernels
public import Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
-- `import all` for the private `setLIntegral_shift_periodic`
import all Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow

/-! # Auxiliary results: Ergodicity, unit density and deterministic Palm law

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmShiftCouplings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

private abbrev lineE := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev lineP := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

private lemma lineP_isProbabilityMeasure : IsProbabilityMeasure lineP := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rw [Real.volume_Ico]
  norm_num

private lemma lintegral_pair_shift {T : Type*} [MeasurableSpace T]
    {ξ : ℝ → Measure lineE} {η : ℝ → T}
    (hper : ∀ u, (ξ (u + 1), η (u + 1)) = (ξ u, η u))
    (f : Measure lineE × T → ℝ≥0∞) (r : ℝ) :
    ∫⁻ u in Set.Ico (0 : ℝ) 1, f (ξ (u + r), η (u + r))
      = ∫⁻ u in Set.Ico (0 : ℝ) 1, f (ξ u, η u) := by
  have hg : ∀ x : ℝ, (fun u ↦ f (ξ u, η u)) (x + 1) = (fun u ↦ f (ξ u, η u)) x :=
    fun x ↦ by simp [hper x]
  exact setLIntegral_shift_periodic (g := fun u ↦ f (ξ u, η u)) hg r

private lemma map_pair_vadd {T : Type*} [MeasurableSpace T] [AddAction lineE T]
    [MeasurableVAdd₂ lineE T]
    {ξ : ℝ → Measure lineE} {η : ℝ → T}
    (hξ : Measurable ξ) (hη : Measurable η)
    (hper : ∀ u, (ξ (u + 1), η (u + 1)) = (ξ u, η u))
    (hvadd : ∀ (x : lineE) (u : ℝ), Measure.vaddPair x (ξ u, η u) = (ξ (u + x 0), η (u + x 0)))
    (r : lineE) :
    (lineP.map fun u ↦ Measure.vaddPair r (ξ u, η u)) = lineP.map fun u ↦ (ξ u, η u) := by
  have hpair : Measurable fun u : ℝ ↦ (ξ u, η u) := hξ.prodMk hη
  have hf : Measurable fun u : ℝ ↦ Measure.vaddPair r (ξ u, η u) :=
    (measurable_vaddPair_const r).comp hpair
  ext A hA
  have hInd : Measurable (A.indicator (1 : Measure lineE × T → ℝ≥0∞)) :=
    measurable_const.indicator hA
  calc
    (lineP.map fun u ↦ Measure.vaddPair r (ξ u, η u)) A
        = ∫⁻ z, (A.indicator (1 : Measure lineE × T → ℝ≥0∞)) z
            ∂(lineP.map fun u ↦ Measure.vaddPair r (ξ u, η u)) := by
          rw [lintegral_indicator_one hA]
    _ = ∫⁻ u, (A.indicator (1 : Measure lineE × T → ℝ≥0∞))
          (Measure.vaddPair r (ξ u, η u)) ∂lineP := by
          rw [lintegral_map hInd hf]
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1, (A.indicator (1 : Measure lineE × T → ℝ≥0∞))
          (Measure.vaddPair r (ξ u, η u)) ∂(volume : Measure ℝ) := rfl
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1, (A.indicator (1 : Measure lineE × T → ℝ≥0∞))
          (ξ (u + r 0), η (u + r 0)) ∂(volume : Measure ℝ) := by
          refine lintegral_congr fun u ↦ ?_
          rw [hvadd r u]
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1, (A.indicator (1 : Measure lineE × T → ℝ≥0∞))
          (ξ u, η u) ∂(volume : Measure ℝ) :=
          lintegral_pair_shift hper (A.indicator (1 : Measure lineE × T → ℝ≥0∞)) (r 0)
    _ = ∫⁻ u, (A.indicator (1 : Measure lineE × T → ℝ≥0∞)) (ξ u, η u) ∂lineP := rfl
    _ = (lineP.map fun u ↦ (ξ u, η u)) A := by
          rw [← lintegral_map hInd hpair, lintegral_indicator_one hA]

private lemma isVAddStationaryPair_pair {T : Type*} [MeasurableSpace T] [AddAction lineE T]
    [MeasurableVAdd₂ lineE T]
    {ξ : ℝ → Measure lineE} {η : ℝ → T}
    (hξ : Measurable ξ) (hη : Measurable η)
    (hper : ∀ u, (ξ (u + 1), η (u + 1)) = (ξ u, η u))
    (hvadd : ∀ (x : lineE) (u : ℝ), Measure.vaddPair x (ξ u, η u) = (ξ (u + x 0), η (u + x 0))) :
    IsVAddStationaryPair lineE ξ η lineP := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · exact ((measurable_vaddPair_const r).comp (hξ.prodMk hη)).aemeasurable
  · exact (hξ.prodMk hη).aemeasurable
  · exact map_pair_vadd hξ hη hper hvadd r

private lemma ergodicFamily_pair {T : Type*} [MeasurableSpace T] [AddAction lineE T]
    [MeasurableVAdd₂ lineE T]
    {ξ : ℝ → Measure lineE} {η : ℝ → T} {e : ℝ → lineE}
    (hξ : Measurable ξ) (hη : Measurable η)
    (hper : ∀ u, (ξ (u + 1), η (u + 1)) = (ξ u, η u))
    (hvadd : ∀ (x : lineE) (u : ℝ), Measure.vaddPair x (ξ u, η u) = (ξ (u + x 0), η (u + x 0)))
    (he : ∀ u, e u 0 = u) :
    ErgodicFamily (Measure.vaddPair : lineE → Measure lineE × T → Measure lineE × T)
      (lineP.map fun u ↦ (ξ u, η u)) := by
  have hpair : Measurable fun u : ℝ ↦ (ξ u, η u) := hξ.prodMk hη
  refine ⟨?_, ?_⟩
  · intro r
    refine ⟨measurable_vaddPair_const r, ?_⟩
    calc
      (lineP.map fun u ↦ (ξ u, η u)).map (Measure.vaddPair r)
          = lineP.map ((Measure.vaddPair r) ∘ fun u ↦ (ξ u, η u)) := by
            rw [Measure.map_map (measurable_vaddPair_const r) hpair]
      _ = lineP.map fun u ↦ Measure.vaddPair r (ξ u, η u) := rfl
      _ = lineP.map fun u ↦ (ξ u, η u) := map_pair_vadd hξ hη hper hvadd r
  · intro I hIM hI
    rw [Measure.map_apply hpair hIM]
    have hpu : ∀ u : ℝ, (ξ u, η u) = Measure.vaddPair (e u) (ξ 0, η 0) := by
      intro u
      rw [hvadd (e u) 0]
      simp [he u]
    have hinv : ∀ u : ℝ, Measure.vaddPair (e u) (ξ 0, η 0) ∈ I ↔ (ξ 0, η 0) ∈ I := by
      intro u
      have := Set.ext_iff.1 (hI (e u)) (ξ 0, η 0)
      simpa using this
    by_cases h0 : (ξ 0, η 0) ∈ I
    · right
      rw [Measure.map_apply hpair hIM.compl]
      have hempty : (fun u : ℝ ↦ (ξ u, η u)) ⁻¹' Iᶜ = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rw [hpu u]
        simpa using (hinv u).2 h0
      rw [hempty, measure_empty]
    · left
      have hempty : (fun u : ℝ ↦ (ξ u, η u)) ⁻¹' I = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rw [hpu u]
        exact fun h ↦ h0 ((hinv u).1 h)
      rw [hempty, measure_empty]

private lemma sampleIntensity_ae_eq_one
    {ξ : ℝ → Measure lineE} {e : ℝ → lineE}
    (hξ : Measurable ξ)
    (hcube : ∀ u ∈ Set.Ico (0 : ℝ) 1, (ξ u).restrict (Kallenberg.euclideanCube 1) = Measure.dirac (e u))
    (he : ∀ u, e u 0 = u) :
    sampleIntensity ξ lineP =ᵐ[lineP] (fun _ ↦ 1) := by
  have hprob : IsProbabilityMeasure lineP := lineP_isProbabilityMeasure
  have : IsFiniteMeasure lineP := ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hm : (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ ≤
      (inferInstance : MeasurableSpace ℝ) :=
    Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ
  have : IsFiniteMeasure (lineP.trim hm) := isFiniteMeasure_trim hm
  have : SigmaFinite (lineP.trim hm) := inferInstance
  have hcube_meas : MeasurableSet (Kallenberg.euclideanCube (d := 1) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hg : (fun u : ℝ ↦ ξ u (Kallenberg.euclideanCube 1)) =ᵐ[lineP] (fun _ ↦ 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    have hres := hcube u hu
    have hmem : e u ∈ Kallenberg.euclideanCube (d := 1) 1 := by
      intro i
      rw [Subsingleton.elim i 0]
      rw [he u]
      exact hu
    have h := congrArg (fun μ : Measure lineE ↦ μ (Kallenberg.euclideanCube (d := 1) 1)) hres
    rw [Measure.restrict_apply hcube_meas] at h
    have hset : Kallenberg.euclideanCube (d := 1) 1 ∩ Kallenberg.euclideanCube (d := 1) 1 =
        Kallenberg.euclideanCube (d := 1) 1 := Set.inter_self _
    rw [hset] at h
    rw [h, Measure.dirac_apply' (e u) hcube_meas]
    simp [hmem]
  have hcongr : lineP⁻[(fun u : ℝ ↦ ξ u (Kallenberg.euclideanCube 1)) |
      (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ] =ᵐ[lineP]
      lineP⁻[(fun _ : ℝ ↦ (1 : ℝ≥0∞)) |
      (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ] :=
    condLExp_congr_ae (P := lineP)
      (mΩ := (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ)
      (mΩ₀ := (inferInstance : MeasurableSpace ℝ)) hg
  have hconst : lineP⁻[(fun _ : ℝ ↦ (1 : ℝ≥0∞)) |
      (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ] = fun _ ↦ 1 :=
    condLExp_const (mΩ := (MeasurableSpace.jointInvariants (Measure.translate (E := lineE))).comap ξ)
      (mΩ₀ := (inferInstance : MeasurableSpace ℝ)) (hm := hm) lineP 1
  exact hcongr.trans (Filter.EventuallyEq.of_eq hconst)

private lemma modifiedPalmDistribution_eq_dirac {T : Type*} [MeasurableSpace T]
    [AddAction lineE T] [MeasurableVAdd₂ lineE T]
    {ξ : ℝ → Measure lineE} {η : ℝ → T} {e : ℝ → lineE}
    (hfin : ∀ u, (ξ u).IsBoundedlyFinite)
    (hcube : ∀ u ∈ Set.Ico (0 : ℝ) 1, (ξ u).restrict (Kallenberg.euclideanCube 1) = Measure.dirac (e u))
    (hvadd : ∀ (x : lineE) (u : ℝ), Measure.vaddPair x (ξ u, η u) = (ξ (u + x 0), η (u + x 0)))
    (he : ∀ u, e u 0 = u)
    (hsample : sampleIntensity ξ lineP =ᵐ[lineP] (fun _ ↦ 1)) :
    modifiedPalmDistribution ξ η lineP = Measure.dirac (ξ 0, η 0) := by
  have hprob : IsProbabilityMeasure lineP := lineP_isProbabilityMeasure
  have h1 : (fun u : ℝ ↦ (sampleIntensity ξ lineP u)⁻¹ •
      (((ξ u).restrict (Kallenberg.euclideanCube 1)).map
        fun x ↦ Measure.vaddPair (-x) (ξ u, η u))) =ᵐ[lineP]
      (fun _ ↦ Measure.dirac (ξ 0, η 0)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hsample] with u hu hsu
    have hmu : (ξ u).restrict (Kallenberg.euclideanCube 1) = Measure.dirac (e u) := hcube u hu
    have hneg : Measurable fun x : lineE ↦ Measure.vaddPair (-x) (ξ u, η u) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite (hfin u)
    have hmap : (((ξ u).restrict (Kallenberg.euclideanCube 1)).map
          (fun x ↦ Measure.vaddPair (-x) (ξ u, η u))) =
        Measure.dirac (Measure.vaddPair (-e u) (ξ u, η u)) := by
      rw [hmu, Measure.map_dirac' hneg]
    have hv : Measure.vaddPair (-e u) (ξ u, η u) = (ξ 0, η 0) := by
      rw [hvadd (-e u) u]
      have hzero : u + (-e u) 0 = 0 := by
        simp [he u]
      rw [hzero]
    rw [hsu, hmap, hv]
    simp
  have h2 : lineP.bind (fun _ ↦ Measure.dirac (ξ 0, η 0)) = Measure.dirac (ξ 0, η 0) := by
    rw [Measure.bind_const, hprob.measure_univ]
    exact one_smul _ _
  exact (Measure.bind_congr_right h1).trans h2

/-- An example of a stationary ergodic pair of a random measure on the line and a mark on the
circle, with unit sample intensity and deterministic modified Palm law: the unit lattice shifted by
a uniform point `u` in `[0, 1)`, with the mark `u` modulo `1`. -/
theorem CircleLattice.exampleLaw :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T)
      (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T) (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T)
      (ξ : ℝ → Measure (EuclideanSpace ℝ (Fin 1))) (η : ℝ → T),
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ∧
      IsRandomMeasure ξ ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ∧
      Measurable η ∧
      IsVAddStationaryPair (EuclideanSpace ℝ (Fin 1)) ξ η ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ∧
      ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin 1) →
        Measure (EuclideanSpace ℝ (Fin 1)) × T → _)
        (((volume : Measure ℝ).restrict (Set.Ico 0 1)).map fun u ↦ (ξ u, η u)) ∧
      sampleIntensity ξ ((volume : Measure ℝ).restrict (Set.Ico 0 1)) =ᵐ[((volume : Measure ℝ).restrict (Set.Ico 0 1))] (fun _ ↦ 1) ∧
      modifiedPalmDistribution ξ η ((volume : Measure ℝ).restrict (Set.Ico 0 1)) = Measure.dirac (ξ 0, η 0) ∧
      IsModifiedPalmVersion (fun _ : Unit ↦ ξ 0) (fun _ : Unit ↦ η 0) (Measure.dirac ())
        ξ η ((volume : Measure ℝ).restrict (Set.Ico 0 1)) ∧
      (∀ t, ((volume : Measure ℝ).restrict (Set.Ico 0 1)) {u | η u = t} = 0) ∧
      ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Ico 0 1)), ∀ᵐ x ∂ξ u, x +ᵥ η u ≠ η 0 := by
  obtain ⟨T, mT, hSB, hAct, hMV, ξ, η, e, hξm, hηm, hfin, hcube, hper, hvadd, he, hatom, hae⟩ :=
    CircleOrbit.orbit
  have hprob : IsProbabilityMeasure lineP := lineP_isProbabilityMeasure
  have hrand : IsRandomMeasure ξ lineP := ⟨hξm, Filter.Eventually.of_forall hfin⟩
  have hstat : IsVAddStationaryPair lineE ξ η lineP := isVAddStationaryPair_pair hξm hηm hper hvadd
  have herg : ErgodicFamily (Measure.vaddPair : lineE → Measure lineE × T → Measure lineE × T)
      (lineP.map fun u ↦ (ξ u, η u)) := ergodicFamily_pair hξm hηm hper hvadd he
  have hsample : sampleIntensity ξ lineP =ᵐ[lineP] (fun _ ↦ 1) :=
    sampleIntensity_ae_eq_one hξm hcube he
  have hpalm : modifiedPalmDistribution ξ η lineP = Measure.dirac (ξ 0, η 0) :=
    modifiedPalmDistribution_eq_dirac hfin hcube hvadd he hsample
  have hver : IsModifiedPalmVersion (fun _ : Unit ↦ ξ 0) (fun _ : Unit ↦ η 0)
      (Measure.dirac ()) ξ η lineP := by
    unfold IsModifiedPalmVersion
    refine ⟨?_, ?_⟩
    · exact measurable_const.aemeasurable
    · rw [Measure.map_dirac' measurable_const]
      exact hpalm.symm
  exact ⟨T, mT, hSB, hAct, hMV, ξ, η, hprob, hrand, hηm, hstat, herg, hsample, hpalm, hver, hatom, hae⟩

end Kallenberg.Internal.PalmMeasures
