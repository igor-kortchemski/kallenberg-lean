/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.ErgodicTheory.WienerAlmostSureConvergence
-- `import all` for the private `condExp_jointInvariants_comp_eq`
import all Kallenberg.Internal.ErgodicTheory.WienerAlmostSureConvergence
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.ShiftDifference

/-! # Auxiliary results: Invariant event of spatial convergence

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`.

* `SpatialTransfer.setup`: the law of a stationary pair, moved to the pairs with a boundedly finite
  measure, is preserved by the flow `PairFlow.act`.
* `SpatialTransfer.transfer`: the almost sure convergence of the spatial averages of a bounded
  function passes from the law of a stationary pair to its modified Palm versions. The reason is
  that the event of convergence is invariant under the shifts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

namespace SpatialTransfer

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- The law of a stationary pair `(ξ, η)`, moved by the retraction `PairFlow.retract` to the pairs
with a boundedly finite measure, is a probability measure. The inclusion `PairFlow.incl` maps it
back to the law of `(ξ, η)`, and all the shifts `PairFlow.act x` preserve it. -/
theorem setup [IsProbabilityMeasure P] (hξ : IsRandomMeasure ξ P) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    let R := P.map fun ω ↦ (ξ ω, η ω)
    let L := R.map PairFlow.retract
    IsProbabilityMeasure L ∧ MeasurePreserving PairFlow.incl L R ∧
      ∀ x : EuclideanSpace ℝ (Fin d), MeasurePreserving (PairFlow.act x) L L := by
  intro R L
  have hpair : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hR : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  have hbf : ∀ᵐ z ∂R, z.1.IsBoundedlyFinite :=
    (ae_map_iff hpair (measurable_fst BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite)).2 hξ.ae_isBoundedlyFinite
  refine ⟨(Measure.isProbabilityMeasure_map_iff PairFlow.measurable_retract.aemeasurable).2 hR,⟨PairFlow.measurable_incl, ?_⟩, fun x ↦ ?_⟩
  · have hir : PairFlow.incl ∘ PairFlow.retract =ᵐ[R] id := hbf.mono fun z hz ↦ PairFlow.incl_retract hz
    rw [Measure.map_map PairFlow.measurable_incl PairFlow.measurable_retract, Measure.map_congr hir, Measure.map_id]
  · have hact : Measurable (PairFlow.act (T := T) x) :=
      PairFlow.flow.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
    refine ⟨hact, ?_⟩
    have hθ : R.map (Measure.vaddPair x) = R :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_vaddPair_const x).aemeasurable hpair).trans (hst x).map_eq
    have hcomm : PairFlow.act x ∘ PairFlow.retract = PairFlow.retract ∘ Measure.vaddPair (S := EuclideanSpace ℝ (Fin d)) (T := T) x :=
      funext fun z ↦ (PairFlow.retract_vaddPair x z).symm
    rw [Measure.map_map hact PairFlow.measurable_retract, hcomm, ← Measure.map_map PairFlow.measurable_retract (measurable_vaddPair_const x), hθ]

/-- For a bounded measurable function `f` and an invariant function `G`, the convergence of the
averages of `f` along the orbit of `y` to `G` passes to the orbit of `θ_a y`. -/
private theorem tendsto_act {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariant μ atTop) {f G : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) (hG : ∀ (x : EuclideanSpace ℝ (Fin d)) z, G (Measure.vaddPair x z) = G z) (a : EuclideanSpace ℝ (Fin d))
    {y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T}
    (hy : Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x y)) ∂μ n) atTop (𝓝 (G (PairFlow.incl y)))) :
    Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x (PairFlow.act a y))) ∂μ n) atTop (𝓝 (G (PairFlow.incl (PairFlow.act a y)))) := by
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ f (PairFlow.incl (PairFlow.act x y)) :=
    (hf.comp PairFlow.measurable_incl).comp (PairFlow.flow.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
  have h := (ShiftDifference.moving hμ a (fun _ ↦ hg) (fun _ _ ↦ hfC _)).add hy
  simp only [sub_add_cancel, zero_add] at h
  have hadd : ∀ x : EuclideanSpace ℝ (Fin d), PairFlow.act x (PairFlow.act a y) = PairFlow.act (x + a) y := fun x ↦
    (congrFun (PairFlow.flow.add x a) y).symm
  rw [PairFlow.incl_act, hG]
  simpa only [hadd] using h

/-- If the averages of a bounded measurable function `f` along the orbits converge almost surely,
for the law of a stationary pair `(ξ, η)`, to the conditional expectation of `f` given the invariant
σ-field, then they converge almost surely to the same function at every modified Palm version of
`(ξ, η)`. -/
theorem transfer [IsProbabilityMeasure P] (hξ : IsRandomMeasure ξ P) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (ha : ∀ᵐ y ∂((P.map fun ω ↦ (ξ ω, η ω)).map PairFlow.retract),
      Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x y)) ∂μ n) atTop
        (𝓝 (((P.map fun ω ↦ (ξ ω, η ω))[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T])
          (PairFlow.incl y)))) :
    ∀ᵐ ω ∂P', Tendsto (fun n ↦ ∫ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop
      (𝓝 (((P.map fun ω ↦ (ξ ω, η ω))[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T])
        (ξ' ω, η' ω))) := by
  have hpair : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  let G : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ :=
    (P.map fun ω ↦ (ξ ω, η ω))[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T]
  have hGm : Measurable G := (stronglyMeasurable_condExp.mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le _)).measurable
  have hG : ∀ (x : EuclideanSpace ℝ (Fin d)) z, G (Measure.vaddPair x z) = G z := fun x z ↦
    congrFun (Kallenberg.Internal.ErgodicTheory.condExp_jointInvariants_comp_eq (Q := P.map fun ω ↦ (ξ ω, η ω))
      (T := (Measure.vaddPair : EuclideanSpace ℝ (Fin d) →
        Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d)) × T)) (g := f) x) z
  -- the event of convergence, on the pairs with a boundedly finite measure
  let A : Set (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :=
    {y | Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x y)) ∂μ n) atTop (𝓝 (G (PairFlow.incl y)))}
  have hAm : MeasurableSet A := by
    refine measurableSet_tendsto_fun (fun n ↦ ?_) (hGm.comp PairFlow.measurable_incl)
    have hF : Measurable fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) ↦
        f (PairFlow.incl (PairFlow.act p.2 p.1)) := (hf.comp PairFlow.measurable_incl).comp PairFlow.flow.measurable_uncurry
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ n)).measurable
  have hA : MeasurableSet[MeasurableSpace.jointInvariants PairFlow.act] A := by
    refine Kallenberg.measurableSet_jointInvariants_iff.2 ⟨hAm, fun a ↦ Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
    · have hback : PairFlow.act (-a) (PairFlow.act a y) = y := by
        rw [← PairFlow.retract_incl (PairFlow.act (-a) (PairFlow.act a y)), PairFlow.incl_act, PairFlow.incl_act, vaddPair_neg, PairFlow.retract_incl]
      have h : PairFlow.act (-a) (PairFlow.act a y) ∈ A := tendsto_act hμ hf hfC hG (-a) hy
      rwa [hback] at h
    · exact tendsto_act hμ hf hfC hG a hy
  -- the same event, on all the pairs
  have hB : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T]
      {z | PairFlow.retract z ∈ A ∧ z.1.IsBoundedlyFinite} := by
    refine MeasurableSet.inter (PairFlow.pull hA) (measurableSet_vaddPairInvariants_iff.2 ⟨?_, fun x ↦ ?_⟩)
    · exact measurable_fst BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
    · exact Set.ext fun z ↦ PairFlow.isBoundedlyFinite_vaddPair x z
  have hP : ∀ᵐ ω ∂P, PairFlow.retract (ξ ω, η ω) ∈ A ∧ (ξ ω).IsBoundedlyFinite :=
    (ae_of_ae_map hpair (ae_of_ae_map PairFlow.measurable_retract.aemeasurable ha)).and hξ.ae_isBoundedlyFinite
  have hQ := (InvariantAgreement.events hξ hst hpos hB).2 hP
  rw [← hver.map_eq] at hQ
  filter_upwards [ae_of_ae_map hver.aemeasurable hQ] with ω hω
  have h : Tendsto (fun n ↦ ∫ x, f (PairFlow.incl (PairFlow.act x (PairFlow.retract (ξ' ω, η' ω)))) ∂μ n) atTop
      (𝓝 (G (PairFlow.incl (PairFlow.retract (ξ' ω, η' ω))))) := hω.1
  simpa only [PairFlow.incl_act, PairFlow.incl_retract (z := (ξ' ω, η' ω)) hω.2] using h

end SpatialTransfer

end Kallenberg.Internal.PalmMeasures
