/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.SpatialTransfer
public import Kallenberg.Internal.PalmMeasures.PalmMass
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
import Kallenberg.ErgodicTheory.ConvexAverages
import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Spatial convergence in probability

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

/-- For the convergence in probability in [kallenberg2021], Theorem 31.6 (i), let `(ξ', η')` be a
modified Palm version of the stationary pair `(ξ, η)`, with `0 < ξ̄ < ∞` almost surely. Spatial
averages of a bounded measurable `f` along the shifts `θ_x` of `(ξ', η')`, for asymptotically
invariant probability measures, converge in probability to the conditional expectation of `f` for
the law of `(ξ, η)` given the invariant σ-field of the pair, evaluated at `(ξ', η')`. -/
theorem tendstoInMeasure_average_modifiedPalmVersion_condExp [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P' (fun n ω ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop fun ω ↦
      (P.map fun ω ↦ (ξ ω, η ω))[f | Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ' ω, η' ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D := BoundedlyFiniteMeasure E × T
  let X : Ω → Measure E × T := fun ω ↦ (ξ ω, η ω)
  let R : Measure (Measure E × T) := P.map X
  let L : Measure D := R.map PairFlow.retract
  let G : Measure E × T → ℝ := R[f | Measure.vaddPairInvariants E E T]
  let F : D → ℝ := fun y ↦ f (PairFlow.incl y)
  have hpair : AEMeasurable X P := (hst 0).aemeasurable_snd
  have hRprob : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  have hP'prob : IsProbabilityMeasure P' :=
    isProbabilityMeasure_of_isModifiedPalmVersion hξ (hst 0).aemeasurable_snd.snd hpos hver
  have hsetup := SpatialTransfer.setup (P := P) (ξ := ξ) (η := η) (d := d) (T := T) hξ hst
  dsimp only [E, X, R, L] at hsetup
  obtain ⟨hLprob, hLR, hLact⟩ := hsetup
  have : IsProbabilityMeasure L := hLprob
  have : IsProbabilityMeasure R := hRprob
  have : IsProbabilityMeasure P' := hP'prob
  have hFmeas : Measurable F := hf.comp PairFlow.measurable_incl
  have hFbound : ∀ y, |F y| ≤ C := fun y ↦ hfC (PairFlow.incl y)
  have hFmemLp : MemLp F 1 L :=
    MemLp.of_bound hFmeas.aestronglyMeasurable C (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using hFbound y)
  have hLp0 : Tendsto (fun n ↦ eLpNorm (fun y : D ↦
      ∫ s, F (PairFlow.act s (id y)) ∂μ n -
        L[fun y ↦ F (id y) | (MeasurableSpace.jointInvariants (PairFlow.act (d := d) (T := T))).comap id] y) 1 L)
      atTop (𝓝 0) :=
    Kallenberg.tendsto_eLpNorm_integral_flow_sub_condExp_jointInvariants
      (P := L) (d := d) (μ := μ) (S := D) (ξ := id) measurable_id
      (T := PairFlow.act (d := d) (T := T)) PairFlow.flow
      (fun s ↦ by simpa only [Measure.map_id] using hLact s)
      (p := 1) le_rfl (by simp) (f := F)
      (by simpa only [Measure.map_id] using hFmemLp) hμ
  simp only [id_eq, MeasurableSpace.comap_id] at hLp0
  have hfint : Integrable f R :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfC z)
  have hcomp : L[f ∘ PairFlow.incl | (Measure.vaddPairInvariants E E T).comap PairFlow.incl] =ᵐ[L]
      R[f | Measure.vaddPairInvariants E E T] ∘ PairFlow.incl :=
    Kallenberg.Internal.ErgodicTheory.condExp_comp_measurePreserving
      (P := R) (P' := L) (π := PairFlow.incl) (m₁ := Measure.vaddPairInvariants E E T)
      (Kallenberg.Internal.ErgodicTheory.jointInvariants_le (Measure.vaddPair : E → Measure E × T → Measure E × T))
      hLR hfint
  have hcond : L[F | MeasurableSpace.jointInvariants (PairFlow.act (d := d) (T := T))] =ᵐ[L]
      G ∘ PairFlow.incl := by
    rw [PairFlow.trace (d := d) (T := T)]
    simpa only [F, G, Function.comp_def] using hcomp
  have hLp1 : Tendsto (fun n ↦ eLpNorm (fun y : D ↦ ∫ s, F (PairFlow.act s y) ∂μ n - G (PairFlow.incl y)) 1 L)
      atTop (𝓝 0) := by
    refine hLp0.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hcond] with y hy
    rw [hy, Function.comp_apply]
  have hLtim : TendstoInMeasure L (fun n y ↦ ∫ s, F (PairFlow.act s y) ∂μ n) atTop
      (fun y ↦ G (PairFlow.incl y)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by simp) hLp1
  have hA_meas (n : ℕ) : Measurable (fun y : D ↦ ∫ x, F (PairFlow.act x y) ∂μ n) := by
    have hFprod : StronglyMeasurable (fun p : D × E ↦ f (PairFlow.incl (PairFlow.act p.2 p.1))) :=
      (hf.comp (PairFlow.measurable_incl.comp PairFlow.flow.measurable_uncurry)).stronglyMeasurable
    have h := hFprod.integral_prod_right' (ν := μ n)
    simpa only [F] using h.measurable
  have hP'bf : ∀ᵐ ω ∂P', (ξ' ω).IsBoundedlyFinite := by
    have hmeas_bf : MeasurableSet {z : Measure E × T | z.1.IsBoundedlyFinite} :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage measurable_fst
    have hbf_inv : MeasurableSet[Measure.vaddPairInvariants E E T]
        {z : Measure E × T | z.1.IsBoundedlyFinite} :=
      measurableSet_vaddPairInvariants_iff.2
        ⟨hmeas_bf, fun x ↦ Set.ext fun z ↦ PairFlow.isBoundedlyFinite_vaddPair x z⟩
    have hbf_mod : ∀ᵐ z ∂modifiedPalmDistribution ξ η P, z.1.IsBoundedlyFinite :=
      (InvariantAgreement.events hξ hst hpos hbf_inv).2 hξ.ae_isBoundedlyFinite
    rw [← hver.map_eq] at hbf_mod
    exact (ae_map_iff hver.aemeasurable hmeas_bf).1 hbf_mod
  have hA_aemeas (n : ℕ) :
      AEMeasurable (fun ω : Ω' ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) P' := by
    have hbase : Measurable (fun y : D ↦ ∫ x, F (PairFlow.act x y) ∂μ n) := hA_meas n
    have hH : AEMeasurable
        (fun ω : Ω' ↦ ∫ x, F (PairFlow.act x (PairFlow.retract (ξ' ω, η' ω))) ∂μ n) P' :=
      (hbase.comp PairFlow.measurable_retract).comp_aemeasurable hver.aemeasurable
    have hEq : (fun ω : Ω' ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) =ᵐ[P']
        fun ω : Ω' ↦ ∫ x, F (PairFlow.act x (PairFlow.retract (ξ' ω, η' ω))) ∂μ n := by
      filter_upwards [hP'bf] with ω hbf
      rw [average_eq_integral]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hia := PairFlow.incl_act x (PairFlow.retract (ξ' ω, η' ω))
      rw [PairFlow.incl_retract hbf] at hia
      change f (Measure.vaddPair x (ξ' ω, η' ω)) =
        f (PairFlow.incl (PairFlow.act x (PairFlow.retract (ξ' ω, η' ω))))
      rw [← hia]
    exact hH.congr hEq.symm
  have hgoal : TendstoInMeasure P' (fun n ω ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop
      (fun ω ↦ G (ξ' ω, η' ω)) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hA_aemeas n).aestronglyMeasurable)]
    intro φ hφ
    have hLtimφ : TendstoInMeasure L (fun i y ↦ ∫ s, F (PairFlow.act s y) ∂μ (φ i)) atTop
        (fun y ↦ G (PairFlow.incl y)) :=
      hLtim.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hψ_ae⟩ := hLtimφ.exists_seq_tendsto_ae
    have hμseq : Measure.IsAsymptoticallyInvariant (fun i ↦ μ (φ (ψ i))) atTop :=
      ⟨⟨1, by simp, fun i ↦ by simp⟩, fun x ↦ (hμ.2 x).comp (hφ.comp hψ).tendsto_atTop⟩
    have hconv : ∀ᵐ ω ∂P', Tendsto (fun i ↦ ∫ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ (φ (ψ i))) atTop
        (𝓝 (G (ξ' ω, η' ω))) :=
      SpatialTransfer.transfer (d := d) (T := T) hξ hst hpos hver hμseq hf hfC
        (by simpa only [L, R, X, E] using hψ_ae)
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hconv] with ω hω
    simpa only [average_eq_integral] using hω
  exact hgoal

end Kallenberg.Internal.PalmMeasures
