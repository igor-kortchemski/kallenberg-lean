/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.SpatialTransfer
import Kallenberg.ErgodicTheory.ConvexAverages
import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Almost sure spatial convergence on convex windows

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

/-- For the almost sure convergence in [kallenberg2021], Theorem 31.6 (i), use the setup of
`tendstoInMeasure_average_modifiedPalmVersion_condExp` with normalized Lebesgue measure on bounded,
convex Borel sets `B_0 ⊆ B_1 ⊆ …` whose inner radius tends to infinity. The averages of
`f(θ_x (ξ', η'))` converge almost surely to the same conditional expectation evaluated at
`(ξ', η')`. -/
theorem ae_tendsto_average_modifiedPalmVersion_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P', Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂volume) atTop
      (𝓝 ((P.map fun ω ↦ (ξ ω, η ω))[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ' ω, η' ω))) := by
  classical
  let R : Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) := P.map fun ω ↦ (ξ ω, η ω)
  let L : Measure (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) := R.map PairFlow.retract
  have hpair : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  obtain ⟨hLprob, hLi, hLact⟩ := SpatialTransfer.setup (d := d) hξ hst
  have hLinst : IsProbabilityMeasure L := hLprob
  have hRinst : IsProbabilityMeasure R := hR
  have hfm : Measurable (fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦ f (PairFlow.incl y)) :=
    hf.comp PairFlow.measurable_incl
  have hfintR : Integrable f R :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfC z)
  have hfintL : Integrable (fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦ f (PairFlow.incl y)) L :=
    Integrable.of_bound hfm.aestronglyMeasurable C (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using hfC (PairFlow.incl y))
  have hconv := Kallenberg.ae_integrableOn_and_tendsto_inv_volume_mul_setIntegral_condExp_jointInvariants
    (P := L) (ξ := id) (T := PairFlow.act (d := d) (T := T)) (B := B)
    measurable_id (PairFlow.flow (d := d) (T := T))
    (fun s ↦ by simpa only [Measure.map_id] using hLact s)
    hB (f := fun y ↦ f (PairFlow.incl y)) (by simpa only [Measure.map_id] using hfintL)
  have htrace : (MeasurableSpace.jointInvariants (PairFlow.act (d := d) (T := T))).comap id =
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap PairFlow.incl := by
    rw [PairFlow.trace, MeasurableSpace.comap_id]
  have hcond : L[fun y ↦ f (PairFlow.incl y) | (MeasurableSpace.jointInvariants (PairFlow.act (d := d) (T := T))).comap id]
      =ᵐ[L] fun y ↦ R[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (PairFlow.incl y) := by
    have h := Kallenberg.Internal.ErgodicTheory.condExp_comp_measurePreserving
      (P := R) (P' := L) (π := PairFlow.incl)
      (m₁ := Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T)
      (Kallenberg.Internal.ErgodicTheory.jointInvariants_le
        (Measure.vaddPair : EuclideanSpace ℝ (Fin d) →
          Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d)) × T))
      hLi hfintR
    rw [← htrace] at h
    exact h
  have hLconv : ∀ᵐ y ∂L,
      Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x y)) ∂(Kallenberg.Internal.ErgodicTheory.convexAverageMeasure B n)) atTop
        (𝓝 (R[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (PairFlow.incl y))) := by
    filter_upwards [hconv, hcond] with y hy hycond
    simp only [id_eq] at hy
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ f (PairFlow.incl (PairFlow.act s y))
    have hcong := Kallenberg.Internal.ErgodicTheory.integral_convexAverageMeasure_eventually hB g
    have hlim := Tendsto.congr' (hcong.mono fun n hn ↦ hn.symm) hy.2
    simpa only [g, hycond] using hlim
  have hμprob : ∀ n, IsProbabilityMeasure (Kallenberg.Internal.ErgodicTheory.convexAverageMeasure B n) :=
    Kallenberg.Internal.ErgodicTheory.convexAverageMeasure_isProbabilityMeasure hB
  have htransfer := SpatialTransfer.transfer (d := d) (P := P) (P' := P') hξ hst hpos hver
    (μ := Kallenberg.Internal.ErgodicTheory.convexAverageMeasure B)
    (Kallenberg.Internal.ErgodicTheory.isAsymptoticallyInvariant_convexAverageMeasure hB)
    hf hfC hLconv
  filter_upwards [htransfer] with ω hω
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f (Measure.vaddPair x (ξ' ω, η' ω))
  have hcong := Kallenberg.Internal.ErgodicTheory.integral_convexAverageMeasure_eventually hB g
  have hpart : Tendsto (fun n ↦ (volume.real (B n))⁻¹ * ∫ x in B n, g x ∂volume) atTop
      (𝓝 ((P.map fun ω ↦ (ξ ω, η ω))[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ' ω, η' ω))) :=
    Tendsto.congr' hcong hω
  refine hpart.congr fun n ↦ ?_
  simp only [g]
  rw [setAverage_eq, smul_eq_mul]

end Kallenberg.Internal.PalmMeasures
