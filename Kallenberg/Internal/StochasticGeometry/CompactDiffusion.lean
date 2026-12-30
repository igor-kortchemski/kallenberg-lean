/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
import Kallenberg.Internal.StochasticGeometry.SmoothDiffusion
import Kallenberg.Internal.StochasticGeometry.InfiniteLifetime
import Kallenberg.Internal.StochasticGeometry.KilledContinuity
import Kallenberg.Internal.StochasticGeometry.KilledUniqueness
import Kallenberg.Internal.StochasticGeometry.CompactOperator
import Kallenberg.Internal.StochasticGeometry.TestClosure
import Kallenberg.Internal.StochasticGeometry.LawReduction
import Kallenberg.Internal.StochasticGeometry.AdaptedTests
import Kallenberg.Internal.Feller.CanonicalFellerProcess
import Kallenberg.Feller.Operators
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
-- `import all` for the private `symm_of_nonneg`
import all Kallenberg.Internal.StochasticGeometry.CompactRecovery
-- `import all` for the private `adapted_of_ae_eq`
import all Kallenberg.Internal.StochasticGeometry.MarkovTransfer

/-! # Auxiliary results: Conservativity and Feller operators

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe u w

namespace Kallenberg.Internal.StochasticGeometry

namespace CompactDiffusion

open Kallenberg.Internal.StochasticCalculus

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

omit [T2Space S] [SecondCountableTopology S] in
private lemma isOpen_infty [CompactSpace S] :
    IsOpen ({OnePoint.infty} : Set (OnePoint S)) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rw [OnePoint.hasBasis_nhds_infty.mem_iff]
  exact ⟨Set.univ, ⟨isClosed_univ, isCompact_univ⟩, by simp⟩

omit [T2Space S] [SecondCountableTopology S] in
private lemma continuousMap_ne_infty_of_zero_ne_infty [CompactSpace S]
    {p : C(ℝ≥0, OnePoint S)} (h0 : p 0 ≠ OnePoint.infty) :
    ∀ t : ℝ≥0, p t ≠ OnePoint.infty := by
  intro t ht
  have hclopen : IsClopen {s : ℝ≥0 | p s = OnePoint.infty} :=
    ⟨OnePoint.isClosed_infty.preimage p.continuous,
      (isOpen_infty (S := S)).preimage p.continuous⟩
  rcases isClopen_iff.1 hclopen with hempty | huniv
  · exact (Set.eq_empty_iff_forall_notMem.1 hempty t) ht
  · have h0mem : (0 : ℝ≥0) ∈ {s : ℝ≥0 | p s = OnePoint.infty} := huniv ▸ Set.mem_univ 0
    exact h0 h0mem

omit [SecondCountableTopology S] in
private lemma ae_eval_ne_infty [CompactSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)) (κ : Kernel (OnePoint S) (FellerPath S))
    (hk0 : ∀ z, ∀ᵐ p ∂k z, p 0 = z)
    (hkκ : ∀ z, (k z).map (fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t) =
      (κ z).map Subtype.val)
    (x : S) (t : ℝ≥0) : ∀ᵐ y ∂κ (x : OnePoint S), y.1 t ≠ OnePoint.infty := by
  have hk_t : ∀ᵐ p ∂k (x : OnePoint S), p t ≠ OnePoint.infty := by
    filter_upwards [hk0 (x : OnePoint S)] with p hp
    have hp0 : p 0 ≠ OnePoint.infty := by
      rw [hp]
      exact OnePoint.coe_ne_infty x
    exact continuousMap_ne_infty_of_zero_ne_infty hp0 t
  have hmeas : Measurable fun (p : C(ℝ≥0, OnePoint S)) (s : ℝ≥0) ↦ p s :=
    measurable_pi_iff.2 fun s => ContinuousMap.measurable_eval s
  have hset : MeasurableSet {q : ℝ≥0 → OnePoint S | q t = OnePoint.infty} :=
    (measurable_pi_apply t) (measurableSet_singleton _)
  have hq0 : (k (x : OnePoint S)).map (fun (p : C(ℝ≥0, OnePoint S)) (s : ℝ≥0) ↦ p s)
      {q | q t = OnePoint.infty} = 0 := by
    rw [Measure.map_apply hmeas hset]
    change (k (x : OnePoint S)) {p | p t = OnePoint.infty} = 0
    exact measure_eq_zero_iff_ae_notMem.2 hk_t
  have hκ0 : (κ (x : OnePoint S)).map Subtype.val {q | q t = OnePoint.infty} = 0 := by
    rw [← hkκ (x : OnePoint S), hq0]
  have hκset : (κ (x : OnePoint S)) {y : FellerPath S | y.1 t = OnePoint.infty} = 0 := by
    change (κ (x : OnePoint S)) (Subtype.val ⁻¹' {q : ℝ≥0 → OnePoint S | q t = OnePoint.infty}) = 0
    rw [← Measure.map_apply measurable_subtype_coe hset]
    exact hκ0
  rw [ae_iff]
  simpa using hκset

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
private lemma continuous_op (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯) :
    Continuous (DenseJets.op D a c f) :=
  (CompactOperator.calculus D a c hc f).1.continuous

private lemma continuous_probe (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (i : ℕ) :
    Continuous (TestClosure.probe D a c i) := by
  unfold TestClosure.probe
  refine (continuous_abs.comp ?_).add (continuous_abs.comp ?_)
  · exact (CompactOperator.contMDiff_mvfderiv_apply a (TestClosure.tests D a c i)).continuous
  · exact (hc (TestClosure.forms D a c i)).continuous

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
private lemma isMeasurableVectorField_of_smooth [MeasurableSpace S] [BorelSpace S]
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    IsMeasurableVectorField I (⇑a) := fun f =>
  (CompactOperator.contMDiff_mvfderiv_apply a f).continuous.measurable

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
private lemma isMeasurableTensorField_of_smooth [MeasurableSpace S] [BorelSpace S]
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) : IsMeasurableTensorField I c := fun b =>
  (hc b).continuous.measurable

private lemma exists_rateProblemLaw [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c)
    (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (μ : Measure S) (hμ : IsProbabilityMeasure μ) :
    ∃ Q : Measure (ℝ≥0 → S), IsRateProblemLaw D a c Q ∧ Q.map (fun x ↦ x 0) = μ := by
  classical
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨Ω, m, P, 𝓕, ζ, X, hP, hrc, hcomp, hXmax, hX0⟩ :=
    SmoothDiffusion.exists_maximal.{0} D a c hc hcn μ
  let : IsProbabilityMeasure P := hP
  let : Filtration.IsRightContinuous 𝓕 := hrc
  have hζ : ∀ᵐ ω ∂P, ζ ω = ⊤ :=
    IsManifoldExplosionTime_eq_top hXmax.isManifoldExplosionTime
  obtain ⟨Y, hFull, hYeq⟩ := KilledContinuity.extend hcomp D a c hc hXmax
  have hYcoeeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y ω t = ((X t ω : S) : OnePoint S) := by
    filter_upwards [hζ, hYeq] with ω hζω hYω t
    rw [hYω t]
    unfold killedProcess
    rw [hζω, ite_eq_left (WithTop.coe_lt_top t)]
  have hXcont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [hYcoeeq] with ω hω
    have hYcont : Continuous fun t : ℝ≥0 ↦ (X t ω : OnePoint S) := by
      have h := (Y ω).continuous
      rwa [show Y ω = (fun t : ℝ≥0 ↦ (X t ω : OnePoint S)) from funext hω] at h
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff
      (f := fun t : ℝ≥0 ↦ X t ω)).2 hYcont
  let G : Set Ω := {ω | Continuous fun t ↦ X t ω}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := hXcont_ae
  have hG_m (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h0 : MeasurableSet[𝓕 t] Gᶜ := hcomp.measurableSet_of_null t Gᶜ (ae_iff.1 hG_ae)
    simpa using h0.compl
  let XS : Ω → C(ℝ≥0, S) := fun ω =>
    if hω : ω ∈ G then ⟨fun t ↦ X t ω, hω⟩ else ⟨fun _ ↦ X 0 ω, continuous_const⟩
  have hXS_val (t : ℝ≥0) (ω : Ω) : XS ω t = if ω ∈ G then X t ω else X 0 ω := by
    by_cases hω : ω ∈ G
    · have h1 : XS ω = ⟨fun t ↦ X t ω, hω⟩ := by
        dsimp only [XS]
        exact dite_eq_left hω
      rw [h1]
      change X t ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_left hω]
    · have h1 : XS ω = ⟨fun _ ↦ X 0 ω, continuous_const⟩ := by
        dsimp only [XS]
        exact dite_eq_right hω
      rw [h1]
      change X 0 ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_right hω]
  have hYadapt : Adapted 𝓕 fun t ω ↦ Y ω t := hFull.1
  have hXcoe_adapt : Adapted 𝓕 fun t ω ↦ (X t ω : OnePoint S) :=
    adapted_of_ae_eq hcomp hYadapt fun t => hYcoeeq.mono fun ω hω => (hω t).symm
  have hXadapt : Adapted 𝓕 X := by
    intro t
    let : MeasurableSpace Ω := 𝓕 t
    exact (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurable_comp_iff).1 (hXcoe_adapt t)
  have hXS_adapt : Adapted 𝓕 fun t ω ↦ XS ω t := by
    intro t
    change Measurable[𝓕 t] (fun ω => XS ω t)
    have hite : (fun ω => XS ω t) = fun ω => if ω ∈ G then X t ω else X 0 ω := by
      funext ω
      exact hXS_val t ω
    rw [hite]
    refine Measurable.ite (hG_m t) ?_ ?_
    · exact hXadapt t
    · exact (hXadapt 0).mono (𝓕.mono zero_le) le_rfl
  let d : StoppedTests.Spec S := TestClosure.spec D a c (isMeasurableVectorField_of_smooth a) (isMeasurableTensorField_of_smooth hc)
  have hfin_Ioc : ∀ t : ℝ≥0, lebesgueNNReal (Set.Ioc 0 t) ≠ ⊤ := fun t => by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_ne_top
  have hint_Ioc : ∀ {f : ℝ≥0 → ℝ}, Continuous f → ∀ t : ℝ≥0,
      IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal := by
    intro f hf t
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hf.continuousOn
    refine Measure.integrableOn_of_bounded (M := C) (hfin_Ioc t) hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hC r ⟨zero_le, hr.2⟩
  have hOK : ∀ ω : Ω, StoppedTests.IsOK d (XS ω) := by
    intro ω
    refine ⟨?_, ?_⟩
    · intro i k
      have hci : Continuous fun r : ℝ≥0 ↦ TestClosure.probe D a c i (XS ω r) :=
        (continuous_probe D a hc i).comp (XS ω).continuous
      have hint : IntegrableOn (fun r : ℝ≥0 ↦ TestClosure.probe D a c i (XS ω r))
          (Set.Ioc 0 (k : ℝ≥0)) lebesgueNNReal :=
        hint_Ioc hci (k : ℝ≥0)
      exact hint.2
    · intro i t
      have hci : Continuous fun r : ℝ≥0 ↦ d.g i (XS ω r) := by
        change Continuous fun r : ℝ≥0 ↦ DenseJets.op D a c (TestClosure.tests D a c i) (XS ω r)
        exact (continuous_op D a hc (TestClosure.tests D a c i)).comp (XS ω).continuous
      exact hint_Ioc hci t
  have hsymm : ∀ (t : ℝ≥0) (ω : Ω) (b b' : TangentSpace I (XS ω t) →L[ℝ] TangentSpace I (XS ω t) →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c (XS ω t) b' = c (XS ω t) b :=
    fun t ω b b' hb => CompactRecovery.symm_of_nonneg _ (hcn (XS ω t)) b b' hb
  have hval_eq : ∀ i : ℕ, Indistinguishable P
      (fun t ω ↦ StoppedTests.val d i t (XS ω))
      (fun t ω ↦ CompactOperator.inc (TestClosure.tests D a c i)
        (DenseJets.op D a c (TestClosure.tests D a c i)) t (Y ω)) := by
    intro i
    filter_upwards [hζ, hYcoeeq, hG_ae] with ω hζω hYω hGω
    have hcoe : ∀ r : ℝ≥0, Y ω r = (XS ω r : OnePoint S) := by
      intro r
      have hXS : XS ω r = X r ω := by
        simp only [hXS_val, hGω, ite_true]
      rw [hYω r, hXS]
    intro t
    simp only [StoppedTests.val, CompactOperator.inc, d, TestClosure.spec, ContinuousMap.coe_mk]
    rw [hcoe t, hcoe 0]
    congr 1
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [hcoe r]
    rfl
  have hM_i : ∀ i : ℕ, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ StoppedTests.val d i t (XS ω)) := by
    intro i
    have hMart : Martingale (fun t ω ↦ CompactOperator.inc (TestClosure.tests D a c i)
        (DenseJets.op D a c (TestClosure.tests D a c i)) t (Y ω)) 𝓕 P :=
      hFull.2.2 (TestClosure.tests D a c i) (HasCompactSupport.of_compactSpace _)
    have hLM_inc : IsLocalMartingale 𝓕 P (fun t ω ↦ CompactOperator.inc (TestClosure.tests D a c i)
        (DenseJets.op D a c (TestClosure.tests D a c i)) t (Y ω)) :=
      Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hMart
    have hLM_val : IsLocalMartingale 𝓕 P (fun t ω ↦ StoppedTests.val d i t (XS ω)) :=
      IsLocalMartingale.congr_indistinguishable hcomp hLM_inc (hval_eq i).symm
    have hcont_val : ∀ᵐ ω ∂P, Continuous fun t ↦ StoppedTests.val d i t (XS ω) := by
      filter_upwards with ω
      exact StoppedTests.continuous_val (hOK ω) i
    exact ⟨hLM_val, hcont_val⟩
  have hRuns : StoppedTests.IsRuns d 𝓕 P XS :=
    ⟨hXS_adapt, .of_forall hOK, hM_i⟩
  have ha_meas : IsMeasurableVectorField I (⇑a) := isMeasurableVectorField_of_smooth a
  have hc_meas : IsMeasurableTensorField I c := isMeasurableTensorField_of_smooth hc
  have hXS_sol : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ XS ω t)
      (fun t ω ↦ a (XS ω t)) (fun t ω ↦ c (XS ω t)) :=
    ((TestClosure.characterize D (⇑a) c ha_meas hc_meas).2.2 Ω m P 𝓕 hcomp XS hsymm).1 hRuns
  refine ⟨P.map (fun ω t ↦ XS ω t), ?_, ?_⟩
  · exact IsRateMartingaleProblemSolution_isRateProblemLaw_map hcomp ha_meas hc_meas hXS_sol
  · have hpathm : Measurable (fun (ω : Ω) (t : ℝ≥0) ↦ XS ω t) :=
      measurable_pi_iff.2 fun t => (hXS_adapt t).mono (𝓕.le t) le_rfl
    have hcomp0 : (fun ω : Ω ↦ (fun t : ℝ≥0 ↦ XS ω t) 0) = X 0 := by
      funext ω
      simp only [hXS_val]
      split_ifs <;> rfl
    calc
      (P.map (fun ω t ↦ XS ω t)).map (fun x : ℝ≥0 → S ↦ x 0)
          = P.map (fun ω : Ω ↦ (fun t : ℝ≥0 ↦ XS ω t) 0) := by
              rw [Measure.map_map (measurable_pi_apply 0) hpathm]
              rfl
      _ = P.map (X 0) := by rw [hcomp0]
      _ = μ := hX0

private lemma rateProblemLaw_unique [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c)
    (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (μ : Measure S) (hμ : IsProbabilityMeasure μ)
    {Q Q' : Measure (ℝ≥0 → S)} (hQ : IsRateProblemLaw D a c Q) (hQ0 : Q.map (fun x ↦ x 0) = μ)
    (hQ' : IsRateProblemLaw D a c Q') (hQ'0 : Q'.map (fun x ↦ x 0) = μ) : Q = Q' := by
  classical
  have hne : Nonempty S := by
    rcases isEmpty_or_nonempty S with hS | hne
    · exfalso
      have h1 : μ Set.univ = 1 := measure_univ
      have h2 : (Set.univ : Set S) = ∅ := Set.eq_empty_iff_forall_notMem.2 (fun x => isEmptyElim x)
      rw [h2, measure_empty] at h1
      norm_num at h1
    · exact hne
  obtain ⟨x₀⟩ := hne
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcomp, hXsol, hXmeas, hXmap⟩ := hQ
  obtain ⟨Ω', m', P', 𝓕', X', hP', hrc', hcomp', hX'sol, hX'meas, hX'map⟩ := hQ'
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure P' := hP'
  let : Filtration.IsRightContinuous 𝓕 := hrc
  let : Filtration.IsRightContinuous 𝓕' := hrc'
  have hXmax : IsMaximalRateSolution D a c 𝓕 P (fun _ ↦ ⊤) X :=
    (Kallenberg.Internal.StochasticGeometry.isMaximalRateSolution_top_iff hcomp
      (fun f => hXsol.isStronglyProgressive_drift f)
      (fun b => hXsol.isStronglyProgressive_diffusion b)).2 hXsol
  have hX'max : IsMaximalRateSolution D a c 𝓕' P' (fun _ ↦ ⊤) X' :=
    (Kallenberg.Internal.StochasticGeometry.isMaximalRateSolution_top_iff hcomp'
      (fun f => hX'sol.isStronglyProgressive_drift f)
      (fun b => hX'sol.isStronglyProgressive_diffusion b)).2 hX'sol
  have hP0 : P.map (X 0) = μ := by
    calc
      P.map (X 0) = P.map ((fun x : ℝ≥0 → S ↦ x 0) ∘ (fun (ω : Ω) (t : ℝ≥0) ↦ X t ω)) := rfl
      _ = (P.map (fun (ω : Ω) (t : ℝ≥0) ↦ X t ω)).map (fun x : ℝ≥0 → S ↦ x 0) :=
          (Measure.map_map (measurable_pi_apply 0) hXmeas).symm
      _ = Q.map (fun x : ℝ≥0 → S ↦ x 0) := by rw [hXmap]
      _ = μ := hQ0
  have hP'0 : P'.map (X' 0) = μ := by
    calc
      P'.map (X' 0) = P'.map ((fun x : ℝ≥0 → S ↦ x 0) ∘ (fun (ω : Ω') (t : ℝ≥0) ↦ X' t ω)) := rfl
      _ = (P'.map (fun (ω : Ω') (t : ℝ≥0) ↦ X' t ω)).map (fun x : ℝ≥0 → S ↦ x 0) :=
          (Measure.map_map (measurable_pi_apply 0) hX'meas).symm
      _ = Q'.map (fun x : ℝ≥0 → S ↦ x 0) := by rw [hX'map]
      _ = μ := hQ'0
  have hKill := Kallenberg.Internal.StochasticGeometry.IsMaximalRateSolution_map_killedProcess_eq hc hcn hcomp hXmax hcomp' hX'max (hP0.trans hP'0.symm)
  rw [Kallenberg.killedProcess_top, Kallenberg.killedProcess_top] at hKill
  let coePath : (ℝ≥0 → S) → (ℝ≥0 → OnePoint S) := fun x t ↦ (x t : OnePoint S)
  have hcoePath_m : Measurable coePath :=
    measurable_pi_iff.2 fun t => OnePoint.continuous_coe.measurable.comp (measurable_pi_apply t)
  have hP_one : P.map (fun (ω : Ω) (t : ℝ≥0) ↦ (X t ω : OnePoint S)) =
      (P.map (fun (ω : Ω) (t : ℝ≥0) ↦ X t ω)).map coePath :=
    (Measure.map_map hcoePath_m hXmeas).symm
  have hP'_one : P'.map (fun (ω : Ω') (t : ℝ≥0) ↦ (X' t ω : OnePoint S)) =
      (P'.map (fun (ω : Ω') (t : ℝ≥0) ↦ X' t ω)).map coePath :=
    (Measure.map_map hcoePath_m hX'meas).symm
  have hQcoe : Q.map coePath = Q'.map coePath := by
    calc
      Q.map coePath = (P.map (fun (ω : Ω) (t : ℝ≥0) ↦ X t ω)).map coePath := by rw [hXmap]
      _ = P.map (fun (ω : Ω) (t : ℝ≥0) ↦ (X t ω : OnePoint S)) := hP_one.symm
      _ = P'.map (fun (ω : Ω') (t : ℝ≥0) ↦ (X' t ω : OnePoint S)) := hKill
      _ = (P'.map (fun (ω : Ω') (t : ℝ≥0) ↦ X' t ω)).map coePath := hP'_one
      _ = Q'.map coePath := by rw [hX'map]
  have hOpen : IsOpen ({OnePoint.infty} : Set (OnePoint S)) := isOpen_infty (S := S)
  have hcont_dec : Continuous fun z : OnePoint S => z.elim x₀ id := by
    rw [continuous_iff_continuousAt]
    intro z
    induction z using OnePoint.rec with
    | infty =>
        have h : (fun _ : OnePoint S => x₀) =ᶠ[𝓝 (OnePoint.infty : OnePoint S)]
            fun z : OnePoint S => z.elim x₀ id := by
          filter_upwards [hOpen.mem_nhds (Set.mem_singleton _)] with y hy
          rw [Set.mem_singleton_iff.1 hy]
          rfl
        exact (continuousAt_congr h).1 continuousAt_const
    | coe x =>
        rw [OnePoint.continuousAt_coe]
        change ContinuousAt (fun y : S => (OnePoint.some y).elim x₀ id) x
        have h : (fun y : S => (OnePoint.some y).elim x₀ id) = id := by
          funext y
          rfl
        rw [h]
        exact continuousAt_id
  let r : (ℝ≥0 → OnePoint S) → (ℝ≥0 → S) := fun y t => (y t).elim x₀ id
  have hr_m : Measurable r :=
    measurable_pi_iff.2 fun t => hcont_dec.measurable.comp (measurable_pi_apply t)
  have hcomp_r : r ∘ coePath = id := by
    funext x t
    rfl
  have hmap_eq : ∀ Q : Measure (ℝ≥0 → S), Q = (Q.map coePath).map r := by
    intro Q
    calc
      Q = Q.map id := (Measure.map_id).symm
      _ = Q.map (r ∘ coePath) := by rw [hcomp_r]
      _ = (Q.map coePath).map r := (Measure.map_map hr_m hcoePath_m).symm
  calc
    Q = (Q.map coePath).map r := hmap_eq Q
    _ = (Q'.map coePath).map r := by rw [hQcoe]
    _ = Q' := (hmap_eq Q').symm

private lemma isDiffusion_of_solution [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {κ : Kernel (OnePoint S) (FellerPath S)}
    (hd : ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S),
        IsMaximalRateSolution D a c 𝓕 P ζ X → IsDiffusion κ 𝓕 P (killedProcess ζ X))
    {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → S}
    (hX : IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω))) :
    IsDiffusion κ 𝓕 P (fun t ω ↦ (X t ω : OnePoint S)) := by
  have hXmax : IsMaximalRateSolution D a c 𝓕 P (fun _ ↦ ⊤) X :=
    (Kallenberg.Internal.StochasticGeometry.isMaximalRateSolution_top_iff h𝓕
      (fun f => hX.isStronglyProgressive_drift f)
      (fun b => hX.isStronglyProgressive_diffusion b)).2 hX
  have hD := hd Ω m P 𝓕 h𝓕 (fun _ ↦ ⊤) X hXmax
  rwa [Kallenberg.killedProcess_top] at hD

end Helpers

end CompactDiffusion

open CompactDiffusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- [kallenberg2021], Corollary 35.18 (ii), for a compact manifold: the local martingale problem
with smooth autonomous rates has a unique solution law for every initial law, and the solutions form
a conservative Feller diffusion. -/
theorem exists_isFellerFamily_of_smooth_rates [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c)
    (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (κ : Kernel (OnePoint S) (FellerPath S)),
      IsFellerFamily T κ ∧ IsConservativeSemigroup T ∧ IsDiffusionFamily κ ∧
      HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * c x (D.hessian f x) + mvfderiv I f x (a x)) ∧
        (∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ) ∧
          ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
            (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
            ∀ X : ℝ≥0 → Ω → S, IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) →
              IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S) := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨k, κ, hkm, hk, hkκ, hκ, hG, hd, hcont⟩ := SmoothDiffusion.family.{w} D a c hc hcn
  have hnoinf : ∀ (t : ℝ≥0) (x : S), ∀ᵐ y ∂κ (x : OnePoint S), y.1 t ≠ OnePoint.infty :=
    fun t x => ae_eval_ne_infty k κ (fun z => (hk z).2) hkκ x t
  have hH : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)),
      ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ (x : OnePoint S) = g x := by
    intro t f
    have hcontf : Continuous fun x : S ↦ ∫ y, (y.1 t).elim 0 f ∂κ (x : OnePoint S) :=
      hcont t (hnoinf t) f.toBCF
    let g : C₀(S, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty ⟨_, hcontf⟩
    refine ⟨g, fun x => ?_⟩
    rfl
  obtain ⟨T, hT⟩ := (Kallenberg.Internal.StochasticGeometry.IsDiffusionFamily_exists_isFellerFamily_iff hκ).2 hH
  have hCons : IsConservativeSemigroup T := by
    obtain ⟨μk, hμk, -⟩ := hT.exists_kernels
    rw [Kallenberg.Internal.Feller.isConservativeSemigroup_iff_measure_infty hμk]
    intro t x
    have hmap := Kallenberg.Internal.Feller.map_eval_eq_kernel hT hμk (x : OnePoint S) t
    rw [← hmap,
      Measure.map_apply (Kallenberg.Internal.Feller.measurable_fellerPath_eval t) (measurableSet_singleton _)]
    exact measure_eq_zero_iff_ae_notMem.2 (hnoinf t x)
  have hG' : HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * c x (D.hessian f x) + mvfderiv I f x (a x)) := by
    unfold DenseJets.op at hG
    exact hG
  have hWell : ∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ := by
    intro μ hμ
    obtain ⟨Q, hQlaw, hQ0⟩ := exists_rateProblemLaw D a hc hcn μ hμ
    refine ⟨Q, ⟨hQlaw, hQ0⟩, fun Q' hQ' => ?_⟩
    obtain ⟨hQ'law, hQ'0⟩ := hQ'
    exact (rateProblemLaw_unique D a hc hcn μ hμ hQlaw hQ0 hQ'law hQ'0).symm
  refine ⟨T, κ, hT, hCons, hκ, hG', hWell, ?_⟩
  intro Ω m P _ 𝓕 _ h𝓕 X hX
  exact isDiffusion_of_solution.{w} D a hd h𝓕 hX

end Kallenberg.Internal.StochasticGeometry
