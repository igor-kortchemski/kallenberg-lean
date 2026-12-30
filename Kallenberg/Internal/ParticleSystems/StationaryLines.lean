/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.InvariantScattering
public import Kallenberg.Internal.PointProcesses.MarkedProcessDisintegration
-- `import all` for the private `ae_fst_eq_of_isRandomization`, `measurable_measure_fst`
import all Kallenberg.Internal.PointProcesses.MarkedProcessDisintegration
public import Kallenberg.Internal.VagueConvergence.LocalTotalVariation
-- `import all` for the private `map_eq_comp_of_hasCondDistrib`
import all Kallenberg.Internal.VagueConvergence.LocalTotalVariation
import Kallenberg.Internal.ParticleSystems.ReturnDisplacements
import Kallenberg.Internal.ParticleSystems.FixedIntensity
import Kallenberg.Internal.ParticleSystems.RecoverIntensity
import Kallenberg.Internal.ParticleSystems.MarkKernels
import Kallenberg.Internal.ParticleSystems.ParticleMotion
import Kallenberg.Internal.Conditioning.ConditionalIndependence
import Kallenberg.Conditioning.Basic
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.HasCondDistrib
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Equivalence of marking, Cox law and stationarity

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-! ### Auxiliary measure-theoretic lemmas -/

private lemma isBoundedlyFinite_prod_of_isBoundedlyFinite {S T : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T] {μ : Measure S} {ν : Measure T}
    [μ.IsBoundedlyFinite] [ν.IsBoundedlyFinite] :
    (μ.prod ν).IsBoundedlyFinite :=
  ⟨fun B hB => by
    have hsig : SigmaFinite ν := Measure.sigmaFinite_of_isBoundedlyFinite ν
    have hsub : B ⊆ (Prod.fst '' B : Set S) ×ˢ (Prod.snd '' B : Set T) :=
      fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    calc (μ.prod ν) B ≤ (μ.prod ν) ((Prod.fst '' B : Set S) ×ˢ (Prod.snd '' B : Set T)) :=
          measure_mono hsub
      _ = μ (Prod.fst '' B) * ν (Prod.snd '' B) := Measure.prod_prod _ _
      _ < ∞ := ENNReal.mul_lt_top
          (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hB.image_fst)
          (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hB.image_snd)⟩

private lemma map_add_right_smul_volume (c : ℝ≥0∞) (a : D) :
    (c • (volume : Measure D)).map (fun x ↦ x + a) = c • (volume : Measure D) := by
  rw [Measure.map_smul _ (measurable_add_const a).aemeasurable]
  congr 1
  exact Measure.IsAddRightInvariant.map_add_right_eq_self a

private lemma map_shear_prod_smul_volume (c : ℝ≥0∞) (hc : c ≠ ∞) {μ : Measure D} [IsProbabilityMeasure μ]
    (h : D) (s : ℝ) :
    (((c • (volume : Measure D)).prod μ).map (fun p : D × D ↦ (p.1 + s • p.2 + h, p.2))) =
      (c • (volume : Measure D)).prod μ := by
  have hbf : (c • (volume : Measure D)).IsBoundedlyFinite := by
    refine ⟨fun B hB ↦ ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) hB.measure_lt_top
  have hsig : SigmaFinite (c • (volume : Measure D)) :=
    Measure.sigmaFinite_of_isBoundedlyFinite _
  let T : D × D → D × D := fun p ↦ (p.1 + s • p.2 + h, p.2)
  have hT : Measurable T :=
    ((measurable_fst.add (measurable_snd.const_smul s)).add measurable_const).prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hT hA]
  rw [Measure.prod_apply_symm (hT hA)]
  rw [Measure.prod_apply_symm hA]
  refine lintegral_congr fun v ↦ ?_
  have hset : (fun x : D ↦ (x, v)) ⁻¹' (T ⁻¹' A) =
      (fun x : D ↦ x + (s • v + h)) ⁻¹' ((fun y : D ↦ (y, v)) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, T]
    rw [add_assoc]
  rw [hset]
  have hB : MeasurableSet ((fun y : D ↦ (y, v)) ⁻¹' A) :=
    (measurable_prodMk_right (y := v)) hA
  rw [← Measure.map_apply (measurable_add_const (s • v + h)) hB]
  rw [map_add_right_smul_volume c (s • v + h)]

private lemma hasCondDistrib_of_identDistrib {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {Xf Xf' : Ω → X} {Yf Yf' : Ω → Y} {κ : Kernel X Y}
    [IsSFiniteKernel κ] (hCD : HasCondDistrib Yf Xf κ P)
    (hpair : IdentDistrib (fun ω ↦ (Xf' ω, Yf' ω)) (fun ω ↦ (Xf ω, Yf ω)) P P)
    (hX : IdentDistrib Xf' Xf P P) :
    HasCondDistrib Yf' Xf' κ P := by
  refine ⟨hpair.aemeasurable_fst, ?_⟩
  calc P.map (fun ω ↦ (Xf' ω, Yf' ω))
      = P.map (fun ω ↦ (Xf ω, Yf ω)) := hpair.map_eq
    _ = (P.map Xf) ⊗ₘ κ := hCD.map_eq
    _ = (P.map Xf') ⊗ₘ κ := by rw [← hX.map_eq]

private lemma isPointProcess_of_identDistrib {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} (hmeas : Measurable ξ') (h : IdentDistrib ξ' ξ P P) (hξ : IsPointProcess ξ P) :
    IsPointProcess ξ' P := by
  have hset : MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} :=
    Kallenberg.Internal.PointProcesses.measurableSet_isBoundedlyFinite_and_isPointMeasure
  have hae : ∀ᵐ ω ∂P, (ξ' ω).IsBoundedlyFinite ∧ (ξ' ω).IsPointMeasure :=
    h.symm.ae_snd hset (hξ.ae_isBoundedlyFinite.and hξ.ae_isPointMeasure)
  exact ⟨⟨hmeas, hae.mono fun _ h ↦ h.1⟩, hae.mono fun _ h ↦ h.2⟩

private lemma isSpaceTimeStationary_of_isCoxProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero d] {ξ : Ω → Measure D} {μ : Measure D} [IsProbabilityMeasure μ]
    {ζ : Ω → Measure (D × D)}
    (hξ : IsStationaryRandomMeasure ξ P)
    (hζ : IsRandomization ζ ξ (Kernel.const D μ) P)
    (h3 : IsCoxProcess ξ (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) P) :
    IsSpaceTimeStationary ζ P := by
  let L : Ω → Measure D := fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)
  let mD : MeasurableSpace (Measure D) := inferInstance
  let mDD : MeasurableSpace (Measure (D × D)) := inferInstance
  have h3L : IsCoxProcess ξ L P := h3
  have hL_meas : Measurable[MeasurableSpace.comap ξ mD] L :=
    ((Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
      (MeasurableSpace.comap_mono
        (Kallenberg.Internal.ErgodicTheory.jointInvariants_le (Measure.translate (E := D)))) le_rfl).smul_measure volume
  have hL_le : MeasurableSpace.comap L mD ≤ MeasurableSpace.comap ξ mD := hL_meas.comap_le
  have hξ_le : MeasurableSpace.comap ξ mD ≤ m := hξ.measurable.comap_le
  have hζ_le : MeasurableSpace.comap ζ mDD ≤ m := hζ.target.measurable.comap_le
  have hind : CondIndepField (MeasurableSpace.comap ξ mD)
      (MeasurableSpace.comap ζ mDD) (MeasurableSpace.comap L mD) P := by
    rw [Kallenberg.Internal.Conditioning.condIndepField_comm]
    refine (Kallenberg.condIndepField_iff_condExp_sup_ae_eq
      (hL_le.trans hξ_le) hξ_le hζ_le).2 fun H hH ↦ ?_
    rw [sup_eq_right.mpr hL_le]
  have hmarkov_rand : IsMarkovKernel (randomizationKernel (Kernel.const D μ)) := hζ.isMarkovKernel
  let μk : Kernel D (D × D) := randomizationKernel (Kernel.const D μ)
  have hζcox_bind : IsCoxProcess ζ (fun ω ↦ (L ω).bind μk) P :=
    Kallenberg.Internal.PointProcesses.isCoxProcess_of_isKernelTransform h3L hζ hind
  let M : Ω → Measure (D × D) := fun ω ↦ (L ω).prod μ
  have hEq_bind_prod : (fun ω ↦ (L ω).bind μk) =ᵐ[P] M := by
    filter_upwards [h3L.directing.ae_isBoundedlyFinite] with ω hbf
    have hsig : SigmaFinite (L ω) := Measure.sigmaFinite_of_isBoundedlyFinite (L ω)
    change (L ω).bind (randomizationKernel (Kernel.const D μ)) = (L ω).prod μ
    have hcomp : (L ω).bind (randomizationKernel (Kernel.const D μ)) =
        (L ω) ⊗ₘ Kernel.const D μ := by
      rw [Measure.compProd_eq_comp_prod]
      rfl
    rw [hcomp, Measure.compProd_const]
  have hM_meas : Measurable M := by
    have hM_eq : M = fun ω ↦ (fun x : D ↦ Measure.map (Prod.mk x) μ) ∘ₘ (L ω) := by
      funext ω
      exact Measure.prod_eq_of_sfinite (L ω) μ
    rw [hM_eq]
    exact (Measure.measurable_bind' (Measurable.map_prodMk_left (ν := μ))).comp h3L.directing.measurable
  have hM_bf : ∀ᵐ ω ∂P, (M ω).IsBoundedlyFinite := by
    filter_upwards [h3L.directing.ae_isBoundedlyFinite] with ω hbf
    have hbfμ : (μ : Measure D).IsBoundedlyFinite := inferInstance
    exact isBoundedlyFinite_prod_of_isBoundedlyFinite
  have hCD_M : HasCondDistrib ζ M (poissonKernel (D × D)) P := by
    have hpair_ae : (fun ω ↦ (M ω, ζ ω)) =ᵐ[P]
        (fun ω ↦ ((fun ω ↦ (L ω).bind μk) ω, ζ ω)) := by
      filter_upwards [hEq_bind_prod] with ω hω
      rw [hω]
    refine ⟨(hM_meas.prodMk hζcox_bind.measurable).aemeasurable, ?_⟩
    calc P.map (fun ω ↦ (M ω, ζ ω))
        = P.map (fun ω ↦ ((fun ω ↦ (L ω).bind μk) ω, ζ ω)) := Measure.map_congr hpair_ae
      _ = (P.map (fun ω ↦ (L ω).bind μk)) ⊗ₘ poissonKernel (D × D) := hζcox_bind.hasCondDistrib.map_eq
      _ = (P.map M) ⊗ₘ poissonKernel (D × D) := by
          rw [(Measure.map_congr hEq_bind_prod).symm]
  have hM : IsCoxProcess ζ M P :=
    ⟨⟨hM_meas, hM_bf⟩, hζcox_bind.measurable, hCD_M⟩
  have hPK : IsMarkovKernel (poissonKernel (D × D)) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := D × D)).1.isMarkovKernel
  intro h s
  let T : D × D → D × D := fun p ↦ (p.1 + s • p.2 + h, p.2)
  have hT : Measurable T :=
    ((measurable_fst.add (measurable_snd.const_smul s)).add measurable_const).prodMk measurable_snd
  have hM_inv : ∀ᵐ ω ∂P, (M ω).map T = M ω := by
    filter_upwards [h3L.directing.ae_isBoundedlyFinite] with ω hbf
    have hc_ne_top : sampleIntensity ξ P ω ≠ ∞ := by
      have hball : (sampleIntensity ξ P ω • (volume : Measure D)) (Metric.ball (0 : D) 1) < ∞ :=
        hbf.measure_lt_top_of_isBounded (Metric.isBounded_ball (x := (0 : D)) (r := (1 : ℝ)))
      rw [Measure.smul_apply, smul_eq_mul] at hball
      have hv : (volume : Measure D) (Metric.ball (0 : D) 1) ≠ 0 :=
        (Metric.measure_ball_pos (μ := (volume : Measure D)) 0 zero_lt_one).ne'
      intro htop
      rw [htop, ENNReal.top_mul hv] at hball
      exact lt_irrefl ∞ hball
    exact map_shear_prod_smul_volume (sampleIntensity ξ P ω) hc_ne_top h s
  let F_T : Measure (D × D) → Measure (D × D) := fun ν ↦ ν.map T
  have hF_T : Measurable F_T := Measure.measurable_map T hT
  have hGoodP : ∀ᵐ ω ∂P,
      (poissonKernel (D × D) (M ω)).map F_T = poissonKernel (D × D) (M ω) := by
    filter_upwards [hM_bf, hM_inv] with ω hbf hminv
    have hsig_m : SigmaFinite (M ω) := Measure.sigmaFinite_of_isBoundedlyFinite (M ω)
    have hsig_map : SigmaFinite (F_T (M ω)) := by
      rw [show F_T (M ω) = M ω from hminv]
      exact hsig_m
    have hproc : IsPoissonProcess (fun ν : Measure (D × D) ↦ ν) (M ω)
        (poissonKernel (D × D) (M ω)) :=
      (Kallenberg.isPoissonKernel_poissonKernel (S := D × D)).1.isPoissonProcess (M ω) hbf
    have hproc_map : IsPoissonProcess (fun ν : Measure (D × D) ↦ ν.map T) (F_T (M ω))
        (poissonKernel (D × D) (M ω)) :=
      Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable hT hproc
    rw [show F_T (M ω) = M ω from hminv] at hproc_map
    have hid := Kallenberg.identDistrib_of_isPoissonProcess hproc_map hproc
    simpa [F_T] using hid.map_eq
  have hG : Measurable (fun q : Measure (D × D) × Measure (D × D) ↦ (q.1, F_T q.2)) :=
    measurable_fst.prodMk (hF_T.comp measurable_snd)
  have hG_id : ((P.map M) ⊗ₘ poissonKernel (D × D)).map
        (fun q : Measure (D × D) × Measure (D × D) ↦ (q.1, F_T q.2)) =
      (P.map M) ⊗ₘ poissonKernel (D × D) := by
    have hQprob : IsProbabilityMeasure (P.map M) :=
      (Measure.isProbabilityMeasure_map_iff hM.directing.measurable.aemeasurable).2 inferInstance
    ext C hC
    rw [Measure.map_apply hG hC]
    rw [Measure.compProd_apply (hG hC)]
    rw [Measure.compProd_apply hC]
    let f : Measure (D × D) → ℝ≥0∞ := fun m ↦
      poissonKernel (D × D) m (Prod.mk m ⁻¹' ((fun q ↦ (q.1, F_T q.2)) ⁻¹' C))
    let g : Measure (D × D) → ℝ≥0∞ := fun m ↦ poissonKernel (D × D) m (Prod.mk m ⁻¹' C)
    change ∫⁻ m, f m ∂(P.map M) = ∫⁻ m, g m ∂(P.map M)
    have hf_meas : Measurable f := Kernel.measurable_kernel_prodMk_left (hG hC)
    have hg_meas : Measurable g := Kernel.measurable_kernel_prodMk_left hC
    have hfg_P : (fun ω ↦ f (M ω)) =ᵐ[P] (fun ω ↦ g (M ω)) := by
      filter_upwards [hGoodP] with ω hω
      change poissonKernel (D × D) (M ω)
          (Prod.mk (M ω) ⁻¹' ((fun q ↦ (q.1, F_T q.2)) ⁻¹' C)) =
        poissonKernel (D × D) (M ω) (Prod.mk (M ω) ⁻¹' C)
      have hpre : Prod.mk (M ω) ⁻¹'
            ((fun q : Measure (D × D) × Measure (D × D) ↦ (q.1, F_T q.2)) ⁻¹' C) =
          F_T ⁻¹' (Prod.mk (M ω) ⁻¹' C) := rfl
      have hB : MeasurableSet (Prod.mk (M ω) ⁻¹' C) := measurable_prodMk_left hC
      rw [hpre, ← Measure.map_apply hF_T hB, hω]
    have hfg_Q : f =ᵐ[P.map M] g :=
      (ae_map_iff hM.directing.measurable.aemeasurable
        (measurableSet_eq_fun hf_meas hg_meas)).2 hfg_P
    exact lintegral_congr_ae hfg_Q
  have hCD : HasCondDistrib ζ M (poissonKernel (D × D)) P := hM.hasCondDistrib
  have hpair_T : P.map (fun ω ↦ (M ω, (ζ ω).map T)) =
      (P.map M) ⊗ₘ poissonKernel (D × D) := by
    have hf : Measurable (fun ω ↦ (M ω, ζ ω)) := hM.directing.measurable.prodMk hM.measurable
    have hpair_fun : (fun ω ↦ (M ω, (ζ ω).map T)) =
        (fun q : Measure (D × D) × Measure (D × D) ↦ (q.1, F_T q.2)) ∘
          (fun ω ↦ (M ω, ζ ω)) := rfl
    rw [hpair_fun, ← Measure.map_map hG hf, hCD.map_eq, hG_id]
  have hCD_T : HasCondDistrib (fun ω ↦ (ζ ω).map T) M (poissonKernel (D × D)) P :=
    ⟨(hM.directing.measurable.prodMk ((Measure.measurable_map T hT).comp hM.measurable)).aemeasurable,
      hpair_T⟩
  have hmap3 : P.map (fun ω ↦ (ζ ω).map T) = P.map ζ := by
    exact (Kallenberg.Internal.VagueConvergence.map_eq_comp_of_hasCondDistrib hCD_T).trans
      (Kallenberg.Internal.VagueConvergence.map_eq_comp_of_hasCondDistrib hCD).symm
  have hmeasT : Measurable (fun ω ↦ (ζ ω).map T) :=
    (Measure.measurable_map T hT).comp hM.measurable
  exact ⟨hmeasT.aemeasurable, hM.measurable.aemeasurable, hmap3⟩

private lemma isRandomization_freeMotion_of_isSpaceTimeStationary {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure D} {μ : Measure D}
    {ζ : Ω → Measure (D × D)} {t : ℝ≥0}
    (hζ : IsRandomization ζ ξ (Kernel.const D μ) P)
    (h4 : IsSpaceTimeStationary ζ P) :
    IsRandomization (fun ω ↦ (ζ ω).freeMotion (t : ℝ)) (fun ω ↦ (ζ ω).positionsAt (t : ℝ))
      (Kernel.const D μ) P := by
  have hμprob : IsProbabilityMeasure μ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hζ.isMarkovKernel
  have hconst : IsMarkovKernel (Kernel.const D μ) := ⟨fun _ ↦ inferInstance⟩
  let C : Ω → Measure (D × D) := fun ω ↦ (ζ ω).freeMotion (t : ℝ)
  let B : Ω → Measure D := fun ω ↦ (ζ ω).positionsAt (t : ℝ)
  have hEqfst : ∀ᵐ ω ∂P, (ζ ω).fst = ξ ω :=
    Kallenberg.Internal.PointProcesses.ae_fst_eq_of_isRandomization (ν := Kernel.const D μ) hζ
  have hIdC : IdentDistrib C ζ P P := by
    have h := h4 0 (t : ℝ)
    simpa [C, Measure.freeMotion] using h
  have hmot : Measurable (fun p : D × D ↦ (p.1 + (t : ℝ) • p.2, p.2)) :=
    (measurable_fst.add (measurable_snd.const_smul (t : ℝ))).prodMk measurable_snd
  have hC_meas : Measurable C :=
    (Measure.measurable_map (fun p : D × D ↦ (p.1 + (t : ℝ) • p.2, p.2)) hmot).comp
      hζ.target.measurable
  have hC_pt : IsPointProcess C P :=
    isPointProcess_of_identDistrib hC_meas hIdC hζ.target
  have hB_eq : B = fun ω ↦ (C ω).fst := by
    funext ω
    exact (Kallenberg.Internal.ParticleSystems.freeMotion_spec (ζ ω)).2.2 (t : ℝ)
  have hfst_meas : Measurable (fun ω ↦ (ζ ω).fst) :=
    Kallenberg.Internal.PointProcesses.measurable_measure_fst.comp hζ.target.measurable
  have hIdfst : IdentDistrib (fun ω ↦ (ζ ω).fst) ξ P P :=
    ⟨hfst_meas.aemeasurable, hζ.source.measurable.aemeasurable, by
      rw [Measure.map_congr hEqfst]⟩
  have hfst_pt : IsPointProcess (fun ω ↦ (ζ ω).fst) P :=
    isPointProcess_of_identDistrib hfst_meas hIdfst hζ.source
  have hIdB : IdentDistrib B (fun ω ↦ (ζ ω).fst) P P := by
    have h := hIdC.comp (u := fun m : Measure (D × D) ↦ m.fst)
      Kallenberg.Internal.PointProcesses.measurable_measure_fst
    simpa [hB_eq, Function.comp_def] using h
  have hB_meas : Measurable B :=
    (Measure.measurable_map (fun p : D × D ↦ p.1 + (t : ℝ) • p.2)
      (measurable_fst.add (measurable_snd.const_smul (t : ℝ)))).comp hζ.target.measurable
  have hB_pt : IsPointProcess B P :=
    isPointProcess_of_identDistrib hB_meas hIdB hfst_pt
  let κ : Kernel (Measure D) (Measure (D × D)) :=
    transformKernel (randomizationKernel (Kernel.const D μ))
  have hmarkov_rand : IsMarkovKernel (randomizationKernel (Kernel.const D μ)) := hζ.isMarkovKernel
  have hmarkovκ : IsMarkovKernel κ :=
    (Kallenberg.isTransformKernel_transformKernel (randomizationKernel (Kernel.const D μ))).1.isMarkovKernel
  have hCDξη : HasCondDistrib ζ ξ κ P := hζ.hasCondDistrib
  have hpair_ae : (fun ω ↦ ((ζ ω).fst, ζ ω)) =ᵐ[P] (fun ω ↦ (ξ ω, ζ ω)) := by
    filter_upwards [hEqfst] with ω hω
    rw [hω]
  have hCDζ_fst : HasCondDistrib ζ (fun ω ↦ (ζ ω).fst) κ P := by
    refine ⟨hCDξη.aemeasurable.congr hpair_ae.symm, ?_⟩
    calc P.map (fun ω ↦ ((ζ ω).fst, ζ ω))
        = P.map (fun ω ↦ (ξ ω, ζ ω)) := Measure.map_congr hpair_ae
      _ = (P.map ξ) ⊗ₘ κ := hCDξη.map_eq
      _ = (P.map (fun ω ↦ (ζ ω).fst)) ⊗ₘ κ := by rw [← Measure.map_congr hEqfst]
  have hpair_id : IdentDistrib (fun ω ↦ (B ω, C ω))
      (fun ω ↦ ((ζ ω).fst, ζ ω)) P P := by
    have h := hIdC.comp (u := fun m : Measure (D × D) ↦ (m.fst, m))
      (Kallenberg.Internal.PointProcesses.measurable_measure_fst.prodMk measurable_id)
    simpa [hB_eq, Function.comp_def] using h
  have hCD : HasCondDistrib C B κ P :=
    hasCondDistrib_of_identDistrib hCDζ_fst hpair_id hIdB
  exact ⟨hζ.isMarkovKernel, hB_pt, hC_pt, hCD⟩

private lemma isCoxProcess_of_isRandomization {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero d] {ξ : Ω → Measure D} {μ : Measure D} [IsProbabilityMeasure μ]
    {ζ : Ω → Measure (D × D)} {t : ℝ≥0} (ht : 0 < t)
    (hξ : IsStationaryRandomMeasure ξ P) (hμ : IsNonLattice μ)
    (hζ : IsRandomization ζ ξ (Kernel.const D μ) P)
    (h1 : ∃ ρ : Measure D, IsRandomization (fun ω ↦ (ζ ω).freeMotion (t : ℝ))
      (fun ω ↦ (ζ ω).positionsAt (t : ℝ)) (Kernel.const D ρ) P) :
    IsCoxProcess ξ (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) P := by
  obtain ⟨ρ, hρ⟩ := h1
  obtain ⟨σ, hσ_prob, hσ_nl, hσ_hi⟩ :=
    Kallenberg.Internal.ParticleSystems.ReturnDisplacements.iterate ht hμ hζ hρ
  have : IsProbabilityMeasure σ := hσ_prob
  obtain ⟨hfin, hl⟩ := Kallenberg.Internal.ParticleSystems.FixedIntensity.mixture hξ hσ_nl hσ_hi
  exact Kallenberg.Internal.ParticleSystems.RecoverIntensity.recover hξ hfin hl

/-- [kallenberg2021], Corollary 30.16. Let `ξ` be a stationary point process on `ℝ^d`, `d ≥ 1`, with
sample intensity `ξ̄`, and let its points move with independent constant velocities of non-lattice
law `μ`. For fixed `t > 0`, the following are equivalent. (1) Given the positions `ξ_t`, the
velocity marks are independent with a common law that does not depend on the positions. (2) The same
holds with common law `μ`. (3) `ξ` is a Cox process directed by `ξ̄ λ^d`. (4) The line process is
space-time stationary. It is not needed to assume that `ξ̄ < ∞` almost surely, since each condition
implies it. Non-lattice refers to closed subgroups, as in Theorem 30.14. -/
theorem isRandomization_freeMotion_tfae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [NeZero d]
    (hξ : IsStationaryRandomMeasure ξ P) (hμ : IsNonLattice μ)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) {t : ℝ≥0} (ht : 0 < t) :
    List.TFAE [
      ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)),
        IsRandomization (fun ω ↦ (ζ ω).freeMotion t) (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ ρ) P,
      IsRandomization (fun ω ↦ (ζ ω).freeMotion t) (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ μ) P,
      IsCoxProcess ξ (fun ω ↦ sampleIntensity ξ P ω • volume) P,
      IsSpaceTimeStationary ζ P] := by
  have hμprob : IsProbabilityMeasure μ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hζ.isMarkovKernel
  tfae_have 2 → 1 := fun h ↦ ⟨μ, h⟩
  tfae_have 1 → 3 := fun h1 ↦
    isCoxProcess_of_isRandomization ht hξ hμ hζ h1
  tfae_have 3 → 4 := fun h3 ↦
    isSpaceTimeStationary_of_isCoxProcess (d := d) hξ hζ h3
  tfae_have 4 → 2 := fun h4 ↦
    isRandomization_freeMotion_of_isSpaceTimeStationary (d := d) hζ h4
  tfae_finish

end Kallenberg.Internal.ParticleSystems
