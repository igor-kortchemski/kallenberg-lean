/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.ParticleSystems.SurvivorMarks
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.ParticleSystems.SurvivorMarks
import Kallenberg.Internal.ParticleSystems.ClusterMarks
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.Internal.ParticleSystems.LivingForest
import Kallenberg.Internal.ParticleSystems.BrownianCuts
import Kallenberg.Internal.ParticleSystems.LabelPositions
import Kallenberg.Internal.JumpProcess.GenealogyLaw
import Kallenberg.Internal.JumpProcess.GenealogyPaths
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Conditional marks and superposition

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems
open Kallenberg.Internal.ParticleSystems.BrownianCuts Kallenberg.Internal.ParticleSystems.LabelPositions
open Kallenberg.Internal.ParticleSystems.LivingForest

namespace Kallenberg.Internal.ParticleSystems

section DescendantLawSection
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure (EuclideanSpace ℝ (Fin d))
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd
private local instance descLawIsProbabilityMeasureH (n : ℕ) : IsProbabilityMeasure (BrownianCuts.H n) :=
  BrownianCuts.prob n
/-- The positive number `(1 + h)⁻¹`, viewed as an extended nonnegative real. -/
private noncomputable def survivalMass (h : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + (h : ℝ))⁻¹
private lemma survivalMass_ne_zero (h : ℝ≥0) : survivalMass h ≠ 0 := by
  unfold survivalMass
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity)))
private lemma survivalMass_ne_top (h : ℝ≥0) : survivalMass h ≠ ⊤ := by
  unfold survivalMass
  exact ENNReal.ofReal_ne_top
private lemma inv_survivalMass_mul (h : ℝ≥0) : (survivalMass h)⁻¹ * survivalMass h = 1 :=
  ENNReal.inv_mul_cancel (survivalMass_ne_zero h) (survivalMass_ne_top h)
private lemma survivalMass_mul_inv (h : ℝ≥0) : survivalMass h * (survivalMass h)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (survivalMass_ne_zero h) (survivalMass_ne_top h)
/-- The pushforward law of the branching tree `LabelPositions.X x h` under the joint tree and path
law. -/
private noncomputable def lambdaMeasure (x : E) (h : ℝ≥0) : Measure M :=
  (BrownianCuts.H d).map (fun z : F => LabelPositions.X x h z)
/-- The measurable set of measures with positive total mass. -/
private def positiveMassSet : Set M :=
  {m | 0 < m Set.univ}
private lemma measurableSet_positiveMass : MeasurableSet (positiveMassSet (d := d)) := by
  unfold positiveMassSet
  exact measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ))
private lemma measurable_X_fixed (x : E) (h : ℝ≥0) :
    Measurable fun z : F => LabelPositions.X x h z := by
  have hm : Measurable fun z : F => ((x : E), (h, z)) :=
    (measurable_const (a := x)).prodMk ((measurable_const (a := h)).prodMk measurable_id)
  simpa only [Function.comp_def] using (LabelPositions.measurable_branchingTree (d := d)).comp hm
private lemma lambdaMeasure_positiveMass (x : E) (h : ℝ≥0) :
    lambdaMeasure (d := d) x h positiveMassSet = survivalMass h := by
  unfold lambdaMeasure survivalMass
  rw [Measure.map_apply (measurable_X_fixed x h) measurableSet_positiveMass]
  have hpre : (fun z : F => LabelPositions.X x h z) ⁻¹' positiveMassSet =
      {z : F | 0 < LabelPositions.X x h z Set.univ} := rfl
  rw [hpre]
  exact SurvivorMarks.survival x h
private lemma measurable_lambdaMeasure (h : ℝ≥0) :
    Measurable fun x : E => lambdaMeasure (d := d) x h := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hXm : Measurable fun p : E × F => LabelPositions.X p.1 h p.2 := by
    have hm : Measurable fun p : E × F => (p.1, (h, p.2)) :=
      measurable_fst.prodMk ((measurable_const (a := h)).prodMk measurable_snd)
    simpa only [Function.comp_def] using (LabelPositions.measurable_branchingTree (d := d)).comp hm
  have hfun : (fun x : E => lambdaMeasure (d := d) x h B) =
      fun x : E => ∫⁻ z : F, B.indicator (fun _ => (1 : ℝ≥0∞)) (LabelPositions.X x h z) ∂BrownianCuts.H d := by
    funext x
    change ((BrownianCuts.H d).map (fun z : F => LabelPositions.X x h z)) B = _
    have hXxf : Measurable fun z : F => LabelPositions.X x h z := measurable_X_fixed x h
    rw [Measure.map_apply hXxf hB, ← lintegral_indicator_one (hB.preimage hXxf)]
    rfl
  rw [hfun]
  exact Measurable.lintegral_prod_right' (measurable_const.indicator (hB.preimage hXm))
/-- The cluster kernel `κ x`: the law of a Brownian branching tree of age `h` started at `x`,
restricted to positive populations and normalized by the survival probability `(1 + h)⁻¹`. -/
private noncomputable def clusterKernelMeasure (h : ℝ≥0) (x : E) : Measure M :=
  (survivalMass h)⁻¹ • ((lambdaMeasure (d := d) x h).restrict positiveMassSet)
private lemma measurable_clusterKernelMeasure (h : ℝ≥0) :
    Measurable (clusterKernelMeasure (d := d) h) := by
  have hrestrict : Measurable fun μ : Measure M => μ.restrict (positiveMassSet (d := d)) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hEq : (fun μ : Measure M => (μ.restrict (positiveMassSet (d := d))) B) =
        fun μ : Measure M => μ (B ∩ positiveMassSet (d := d)) := by
      funext μ
      exact Measure.restrict_apply hB
    rw [hEq]
    exact Measure.measurable_coe (hB.inter measurableSet_positiveMass)
  have hsmul := Kallenberg.Internal.PointProcesses.measurable_smul_measure (S := M) (survivalMass h)⁻¹
  exact hsmul.comp (hrestrict.comp (measurable_lambdaMeasure h))
private noncomputable def clusterKernel (h : ℝ≥0) : Kernel E M :=
  ⟨clusterKernelMeasure (d := d) h, measurable_clusterKernelMeasure h⟩
private lemma clusterKernel_apply (h : ℝ≥0) (x : E) :
    clusterKernel (d := d) h x = clusterKernelMeasure (d := d) h x := rfl
private lemma clusterKernelMeasure_isProbability (h : ℝ≥0) (x : E) :
    IsProbabilityMeasure (clusterKernelMeasure (d := d) h x) := by
  constructor
  unfold clusterKernelMeasure
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    lambdaMeasure_positiveMass]
  exact inv_survivalMass_mul h
private instance descLawClusterKernelIsMarkovKernel (h : ℝ≥0) :
    IsMarkovKernel (clusterKernel (d := d) h) :=
  ⟨fun x => clusterKernelMeasure_isProbability h x⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
private lemma map_branchingTree_eq_lambdaMeasure (hT : IsBrownianBranching L D W P)
    (x : E) (h : ℝ≥0) :
    P.map (branchingTree x L D W h) = lambdaMeasure (d := d) x h := by
  obtain ⟨hcfg, hlaw⟩ := BrownianCuts.law hT
  have hXeq : (fun ω : Ω => LabelPositions.X x h (cfg hT ω)) =
      fun ω : Ω => branchingTree x L D W h ω := by
    funext ω; rfl
  have hXmeas : Measurable fun z : F => LabelPositions.X x h z := measurable_X_fixed x h
  calc
    P.map (branchingTree x L D W h)
        = P.map (fun ω : Ω => LabelPositions.X x h (cfg hT ω)) := by rw [hXeq]
    _ = (P.map (cfg hT)).map (fun z : F => LabelPositions.X x h z) := by
        rw [Measure.map_map hXmeas hcfg]; rfl
    _ = (BrownianCuts.H d).map (fun z : F => LabelPositions.X x h z) := by rw [hlaw]
    _ = lambdaMeasure (d := d) x h := rfl
private lemma measure_positive_population (hT : IsBrownianBranching L D W P)
    (x : E) (h : ℝ≥0) :
    P {ω : Ω | 0 < population L D h ω} = survivalMass h := by
  have hf : Measurable (branchingTree x L D W h) :=
    (isPointProcess_branchingTree hT x h h).1.measurable
  have hae : ∀ᵐ ω ∂P, branchingTree x L D W h ω Set.univ = (population L D h ω : ℝ≥0∞) :=
    (isPointProcess_branchingTree hT x h h).2.2.1
  have hset : {ω : Ω | 0 < population L D h ω} =ᵐ[P]
      (branchingTree x L D W h) ⁻¹' positiveMassSet := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, positiveMassSet]
    rw [hω]
    simp
  calc
    P {ω : Ω | 0 < population L D h ω}
        = P ((branchingTree x L D W h) ⁻¹' positiveMassSet) := measure_congr hset
    _ = (P.map (branchingTree x L D W h)) positiveMassSet := by
        rw [Measure.map_apply hf measurableSet_positiveMass]
    _ = (lambdaMeasure (d := d) x h) positiveMassSet := by
        rw [map_branchingTree_eq_lambdaMeasure hT x h]
    _ = survivalMass h := lambdaMeasure_positiveMass x h
private lemma clusterKernel_apply_conditional (hT : IsBrownianBranching L D W P)
    (x : E) (h : ℝ≥0) :
    clusterKernel (d := d) h x =
      (P[|{ω : Ω | 0 < population L D h ω}]).map (branchingTree x L D W h) := by
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  have hf : Measurable (branchingTree x L D W h) :=
    (isPointProcess_branchingTree hT x h h).1.measurable
  have hae : ∀ᵐ ω ∂P, branchingTree x L D W h ω Set.univ = (population L D h ω : ℝ≥0∞) :=
    (isPointProcess_branchingTree hT x h h).2.2.1
  have hset : {ω : Ω | 0 < population L D h ω} =ᵐ[P]
      (branchingTree x L D W h) ⁻¹' positiveMassSet := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, positiveMassSet]
    rw [hω]
    simp
  have hPA : P {ω : Ω | 0 < population L D h ω} = survivalMass h :=
    measure_positive_population hT x h
  calc
    clusterKernel (d := d) h x
        = (survivalMass h)⁻¹ • ((lambdaMeasure (d := d) x h).restrict positiveMassSet) := rfl
    _ = (P {ω : Ω | 0 < population L D h ω})⁻¹ •
          ((P.map (branchingTree x L D W h)).restrict positiveMassSet) := by
        rw [hPA, map_branchingTree_eq_lambdaMeasure hT x h]
    _ = (P {ω : Ω | 0 < population L D h ω})⁻¹ •
          ((P.restrict ((branchingTree x L D W h) ⁻¹' positiveMassSet)).map
            (branchingTree x L D W h)) := by
        rw [Measure.restrict_map hf measurableSet_positiveMass]
    _ = (P {ω : Ω | 0 < population L D h ω})⁻¹ •
          ((P.restrict {ω : Ω | 0 < population L D h ω}).map
            (branchingTree x L D W h)) := by
        rw [Measure.restrict_congr_set hset]
    _ = ((P {ω : Ω | 0 < population L D h ω})⁻¹ • P.restrict {ω : Ω | 0 < population L D h ω}).map
          (branchingTree x L D W h) := by
        rw [Measure.map_smul (f := branchingTree x L D W h) (μ := P.restrict {ω : Ω | 0 < population L D h ω})
          (c := (P {ω : Ω | 0 < population L D h ω})⁻¹) hf.aemeasurable]
    _ = (P[|{ω : Ω | 0 < population L D h ω}]).map (branchingTree x L D W h) := rfl
private lemma clusterKernel_ae_isBoundedlyFinite (hT : IsBrownianBranching L D W P)
    (h : ℝ≥0) (x : E) :
    ∀ᵐ μ ∂clusterKernel (d := d) h x, μ.IsBoundedlyFinite := by
  rw [clusterKernel_apply_conditional hT x h]
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  have hf : Measurable (branchingTree x L D W h) :=
    (isPointProcess_branchingTree hT x h h).1.measurable
  have hPc : IsProbabilityMeasure (P[|{ω : Ω | 0 < population L D h ω}]) :=
    cond_isProbabilityMeasure (by rw [measure_positive_population hT x h]; exact survivalMass_ne_zero h)
  have hae : ∀ᵐ ω ∂(P[|{ω : Ω | 0 < population L D h ω}]), (branchingTree x L D W h ω).IsBoundedlyFinite :=
    (cond_absolutelyContinuous (μ := P) (s := {ω : Ω | 0 < population L D h ω})).ae_le
      (isPointProcess_branchingTree hT x h h).1.ae_isBoundedlyFinite
  rw [ae_map_iff hf.aemeasurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
  exact hae
private lemma clusterKernel_ae_isPointMeasure (hT : IsBrownianBranching L D W P)
    (h : ℝ≥0) (x : E) :
    ∀ᵐ μ ∂clusterKernel (d := d) h x, μ.IsPointMeasure := by
  rw [clusterKernel_apply_conditional hT x h]
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  have hf : Measurable (branchingTree x L D W h) :=
    (isPointProcess_branchingTree hT x h h).1.measurable
  have hPc : IsProbabilityMeasure (P[|{ω : Ω | 0 < population L D h ω}]) :=
    cond_isProbabilityMeasure (by rw [measure_positive_population hT x h]; exact survivalMass_ne_zero h)
  have hae : ∀ᵐ ω ∂(P[|{ω : Ω | 0 < population L D h ω}]), (branchingTree x L D W h ω).IsPointMeasure :=
    (cond_absolutelyContinuous (μ := P) (s := {ω : Ω | 0 < population L D h ω})).ae_le
      (isPointProcess_branchingTree hT x h h).1.ae_isPointMeasure
  rw [ae_map_iff hf.aemeasurable Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure]
  exact hae
private lemma isClusterKernel_clusterKernel (hT : IsBrownianBranching L D W P) (h : ℝ≥0) :
    IsClusterKernel (clusterKernel (d := d) h) :=
  ⟨inferInstance, fun x => clusterKernel_ae_isBoundedlyFinite hT h x,
    fun x => clusterKernel_ae_isPointMeasure hT h x⟩
private lemma mem_ancestorsAt_iff_descendantCluster_pos {Ω : Type*}
    {x₀ : E} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (s t : ℝ≥0) (ω : Ω) (v : U) :
    v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s t ↔
      v ∈ aliveAt (fun u => L u ω) (fun u => D u ω) s ∧
        0 < descendantCluster x₀ L D W t v ω Set.univ := by
  rw [ancestorsAt, Set.mem_ofPred_eq, descendantCluster_pos_iff x₀ t v ω]
private lemma sum_dirac_eq_sum_finset_of_live {Ω : Type*} {α : Type*} [MeasurableSpace α]
    {x₀ : E} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (s h : ℝ≥0) (ω : Ω) (J : Finset U) (hω : live L D s ω = ↑J) (f : U → α) :
    (Measure.sum fun v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) =>
        Measure.dirac (f v)) =
    Measure.sum fun v : J =>
      (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) •
        Measure.dirac (f v) := by
  classical
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]
  let g : U → ENNReal := fun v => (Measure.dirac (f v) : Measure α) B
  change (∑' v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h), g v) =
    ∑' v : J, (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) * g v
  have hmem : ∀ v : U, v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) ↔
      v ∈ ↑J ∧ 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ := by
    intro v
    rw [mem_ancestorsAt_iff_descendantCluster_pos]
    constructor
    · rintro ⟨hv, hq⟩
      refine ⟨?_, hq⟩
      have hv' : v ∈ live L D s ω := hv
      simpa [hω] using hv'
    · rintro ⟨hvJ, hq⟩
      refine ⟨?_, hq⟩
      have hv' : v ∈ live L D s ω := by simpa [hω] using hvJ
      exact hv'
  exact tsum_subtype_eq_finset_indicator hmem g

private noncomputable def markedSum {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d)) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
    (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) :=
  Measure.sum fun v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) =>
    Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
      descendantCluster x₀ L D W (s + h) v ω)
private lemma markedSum_eq_sum_of_live {Ω : Type*}
    {x₀ : E} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (s h : ℝ≥0) (ω : Ω) (J : Finset U) (hω : live L D s ω = ↑J) :
    markedSum x₀ L D W s h ω =
      Measure.sum fun v : J =>
        (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) •
          Measure.dirac (pos x₀ L W s ω v, descendantCluster x₀ L D W (s + h) v ω) := by
  unfold markedSum
  exact sum_dirac_eq_sum_finset_of_live s h ω J hω
    (fun v => (pos x₀ L W s ω v, descendantCluster x₀ L D W (s + h) v ω))
set_option linter.style.haveILetI false in
private lemma branchingTree_eq_sum_descendantCluster_of_finite {Ω : Type*}
    {x₀ : E} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (s h : ℝ≥0) (ω : Ω)
    (hpos : ∀ u, 0 < L u ω)
    (hfin_t : (aliveAt (fun u => L u ω) (fun u => D u ω) (s + h)).Finite)
    (hfin_s : (aliveAt (fun u => L u ω) (fun u => D u ω) s).Finite) :
    branchingTree x₀ L D W (s + h) ω =
      Measure.sum fun v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) =>
        descendantCluster x₀ L D W (s + h) v ω := by
  classical
  let aliveT := aliveAt (fun u => L u ω) (fun u => D u ω) (s + h)
  let aliveS := aliveAt (fun u => L u ω) (fun u => D u ω) s
  let ancS := ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h)
  have hfin_aliveT : aliveT.Finite := hfin_t
  have hfin_aliveS : aliveS.Finite := hfin_s
  have hfin_ancS : ancS.Finite := hfin_aliveS.subset (fun u hu => hu.1)
  letI : Fintype aliveT := hfin_aliveT.fintype
  letI : Fintype ancS := hfin_ancS.fintype
  have hposT : ∀ u, 0 < treeLife (fun u => (L u ω, D u ω)) u := by
    simpa [treeLife] using hpos
  have hancOf_exists : ∀ u : aliveT, ∃ v : ancS, (v : U) <+: (u : U) := by
    intro u
    have hu : (u : U) ∈ aliveAt (treeLife (fun u => (L u ω, D u ω)))
        (treeSplit (fun u => (L u ω, D u ω))) (s + h) := u.2
    obtain ⟨v, hv, hvu⟩ := exists_prefix_aliveAt (T := fun u => (L u ω, D u ω))
      hposT (s := s) (t := s + h) le_self_add (u := (u : U)) hu
    refine ⟨⟨v, ?_⟩, hvu⟩
    exact ⟨hv, (u : U), u.2, hvu⟩
  choose ancOf hancOf_pref using hancOf_exists
  have hpref_iff : ∀ (v : ancS) (u : aliveT), (v : U) <+: (u : U) ↔ ancOf u = v := by
    intro v u
    constructor
    · intro hvu
      have hv_s : (v : U) ∈ aliveS := (v : ancS).2.1
      have hanc_s : (ancOf u : U) ∈ aliveS := (ancOf u).2.1
      rcases List.prefix_or_prefix_of_prefix hvu (hancOf_pref u) with h | h
      · exact Subtype.ext (aliveAt_prefix_free (l := fun u => L u ω) (d := fun u => D u ω)
          hpos hv_s hanc_s h).symm
      · exact Subtype.ext (aliveAt_prefix_free (l := fun u => L u ω) (d := fun u => D u ω)
          hpos hanc_s hv_s h)
    · intro h
      rw [← h]
      exact hancOf_pref u
  ext B hB
  let wt : aliveT → ENNReal := fun u =>
    (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) (u : U) (s + h)) : Measure E) B
  have hL : branchingTree x₀ L D W (s + h) ω B = ∑ u : aliveT, wt u := by
    dsimp only [branchingTree]
    rw [Measure.sum_apply _ hB]
    change (∑' u : aliveT, wt u) = ∑ u : aliveT, wt u
    exact tsum_fintype wt
  have hR : (Measure.sum fun v : ancS => descendantCluster x₀ L D W (s + h) (v : U) ω) B =
      ∑ v : ancS, ∑ u : {u : aliveT // (v : U) <+: (u : U)}, wt u := by
    dsimp only [ancS]
    rw [Measure.sum_apply _ hB]
    change (∑' v : ancS, (descendantCluster x₀ L D W (s + h) (v : U) ω) B) =
      ∑ v : ancS, ∑ u : {u : aliveT // (v : U) <+: (u : U)}, wt u
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfin_sub : ({u : U | u ∈ aliveT ∧ (v : U) <+: u}).Finite :=
      hfin_aliveT.subset (fun u hu => hu.1)
    letI : Fintype {u : U // u ∈ aliveT ∧ (v : U) <+: u} := hfin_sub.fintype
    dsimp only [descendantCluster]
    rw [Measure.sum_apply _ hB]
    change (∑' u : {u : U // u ∈ aliveT ∧ (v : U) <+: u}, wt ⟨u.1, u.2.1⟩) =
      ∑ u : {u : aliveT // (v : U) <+: (u : U)}, wt u
    rw [tsum_fintype]
    let e : {u : U // u ∈ aliveT ∧ (v : U) <+: u} ≃ {u : aliveT // (v : U) <+: (u : U)} :=
      { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        left_inv := fun u => by rfl
        right_inv := fun u => by rfl }
    exact Fintype.sum_equiv e _ _ (fun u => by rfl)
  rw [hL, hR]
  have hfib : ∀ v : ancS, (∑ u : {u : aliveT // (v : U) <+: (u : U)}, wt u) =
      ∑ u ∈ Finset.univ.filter (fun u : aliveT => ancOf u = v), wt u := by
    intro v
    refine (Finset.sum_subtype (Finset.univ.filter (fun u : aliveT => ancOf u = v))
      (fun x => ?_) wt).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hpref_iff v x).symm
  simp_rw [hfib]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset aliveT)) (t := (Finset.univ : Finset ancS))
    (g := ancOf) (f := wt) (fun u _ => Finset.mem_univ (ancOf u))
  simp only [Finset.sum_filter] at hfiber ⊢
  exact hfiber.symm
private lemma ae_life_pos (hT : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ u, 0 < L u ω := by
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  have hTmeas : Measurable fun ω : Ω => (fun u => (L u ω, D u ω) : Tree) := by
    refine measurable_pi_iff.2 fun u => ?_
    exact (hT.isCriticalSplitting.measurable_life u).prodMk
      (hT.isCriticalSplitting.measurable_split u)
  have hlaw : HasLaw (fun ω : Ω => (fun u => (L u ω, D u ω) : Tree)) treeLaw P :=
    hasLaw_tree (h := hT.isCriticalSplitting)
  have h := ae_of_ae_map hTmeas.aemeasurable
    (p := fun T : Tree => ∀ u, 0 < treeLife T u) (by
      rw [hlaw.map_eq]
      exact ae_treeLife_pos)
  filter_upwards [h] with ω hω
  simpa [treeLife] using hω
private lemma ae_bornBy_finite (hT : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (bornBy (fun u => (L u ω, D u ω) : Tree) τ).Finite := by
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  have hTmeas : Measurable fun ω : Ω => (fun u => (L u ω, D u ω) : Tree) := by
    refine measurable_pi_iff.2 fun u => ?_
    exact (hT.isCriticalSplitting.measurable_life u).prodMk
      (hT.isCriticalSplitting.measurable_split u)
  have hlaw : HasLaw (fun ω : Ω => (fun u => (L u ω, D u ω) : Tree)) treeLaw P :=
    hasLaw_tree (h := hT.isCriticalSplitting)
  exact ae_of_ae_map hTmeas.aemeasurable
    (p := fun T : Tree => ∀ τ : ℝ≥0, (bornBy T τ).Finite) (by
      rw [hlaw.map_eq]
      filter_upwards [ae_finite_born] with T hT
      intro τ
      simpa [bornBy] using hT τ)
private lemma ae_aliveAt_finite (hT : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (aliveAt (fun u => L u ω) (fun u => D u ω) t).Finite := by
  filter_upwards [ae_bornBy_finite hT] with ω hω t
  change (aliveAt (treeLife (fun u => (L u ω, D u ω) : Tree))
    (treeSplit (fun u => (L u ω, D u ω) : Tree)) t).Finite
  exact aliveAt_finite hω t
private lemma branchingTree_eq_sum_descendantCluster_ae (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    ∀ᵐ ω ∂P, branchingTree x₀ L D W (s + h) ω =
      Measure.sum fun v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) =>
        descendantCluster x₀ L D W (s + h) v ω := by
  filter_upwards [ae_life_pos hT, ae_aliveAt_finite hT] with ω hpos hfin
  exact branchingTree_eq_sum_descendantCluster_of_finite s h ω hpos (hfin (s + h)) (hfin s)
private lemma measurable_branchPosition_of_branching (hT : IsBrownianBranching L D W P)
    (x₀ : E) (v : U) (s : ℝ≥0) :
    Measurable fun ω : Ω => branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s := by
  unfold branchPosition
  have hterm : ∀ u : U, Measurable fun ω : Ω => W u (L u ω).toNNReal ω := by
    intro u
    have hcont : Measurable fun ω : Ω =>
        (⟨fun r => W u r ω, hT.isBrownianMotionFamily.continuous u ω⟩ : C₀) :=
      ContinuousMap.measurable_iff_eval.2 fun r => hT.isBrownianMotionFamily.measurable u r
    have htime : Measurable fun ω : Ω => (L u ω).toNNReal :=
      measurable_real_toNNReal.comp (hT.isCriticalSplitting.measurable_life u)
    exact ContinuousEval.continuous_eval.measurable.comp (hcont.prodMk htime)
  have hsum : Measurable fun ω : Ω =>
      ∑ k ∈ Finset.range v.length, W (v.take k) (L (v.take k) ω).toNNReal ω :=
    Finset.measurable_sum _ fun k _ => hterm (v.take k)
  have hbt : Measurable fun ω : Ω => birthTime (fun u => L u ω) v := by
    unfold birthTime
    exact Finset.measurable_sum _ fun k _ => hT.isCriticalSplitting.measurable_life (v.take k)
  have hlast : Measurable fun ω : Ω =>
      W v ((s : ℝ) - birthTime (fun u => L u ω) v).toNNReal ω := by
    have htime : Measurable fun ω : Ω =>
        ((s : ℝ) - birthTime (fun u => L u ω) v).toNNReal :=
      measurable_real_toNNReal.comp (measurable_const.sub hbt)
    have hcont : Measurable fun ω : Ω =>
        (⟨fun r => W v r ω, hT.isBrownianMotionFamily.continuous v ω⟩ : C₀) :=
      ContinuousMap.measurable_iff_eval.2 fun r => hT.isBrownianMotionFamily.measurable v r
    exact ContinuousEval.continuous_eval.measurable.comp (hcont.prodMk htime)
  exact ((measurable_const.add hsum).add hlast)
private lemma measurableSet_mem_aliveAt (hT : IsBrownianBranching L D W P)
    (t : ℝ≥0) (v : U) :
    MeasurableSet {ω : Ω | v ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t} := by
  have hTmeas : Measurable fun ω : Ω => (fun u => (L u ω, D u ω) : Tree) := by
    refine measurable_pi_iff.2 fun u => ?_
    exact (hT.isCriticalSplitting.measurable_life u).prodMk
      (hT.isCriticalSplitting.measurable_split u)
  have hm : Measurable fun ω : Ω => ((t : ℝ≥0), (fun u => (L u ω, D u ω) : Tree)) :=
    (measurable_const (a := t)).prodMk hTmeas
  exact (LabelPositions.member v).preimage hm
private lemma measurableSet_mem_ancestorsAt (hT : IsBrownianBranching L D W P)
    (s t : ℝ≥0) (v : U) :
    MeasurableSet {ω : Ω | v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s t} := by
  have hset : {ω : Ω | v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s t} =
      {ω : Ω | v ∈ aliveAt (fun u => L u ω) (fun u => D u ω) s} ∩
        ⋃ v' : U, {ω : Ω | v <+: v' ∧ v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hv, v', hv', hpref⟩
      exact ⟨hv, v', hpref, hv'⟩
    · rintro ⟨hv, v', hpref, hv'⟩
      exact ⟨hv, v', hv', hpref⟩
  rw [hset]
  refine (measurableSet_mem_aliveAt hT s v).inter ?_
  refine MeasurableSet.iUnion fun v' => ?_
  by_cases hv' : v <+: v'
  · have hEq : {ω : Ω | v <+: v' ∧ v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t} =
        {ω : Ω | v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t} := by
      ext ω
      simp [hv']
    rw [hEq]
    exact measurableSet_mem_aliveAt hT t v'
  · have hEq : {ω : Ω | v <+: v' ∧ v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t} = ∅ := by
      ext ω
      simp [hv']
    rw [hEq]
    exact MeasurableSet.empty
private lemma measurable_markedSum (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    Measurable (fun ω : Ω => markedSum (d := d) x₀ L D W s h ω) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hce : ∀ ω : Ω, (markedSum (d := d) x₀ L D W s h ω) B =
      ∑' v : U, if v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) then
        (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω)) B
        else 0 := by
    intro ω
    rw [markedSum, Measure.sum_apply _ hB]
    rw [tsum_subtype (s := ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h))
      (f := fun v : U => (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
        descendantCluster x₀ L D W (s + h) v ω)) B)]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) <;>
      simp [Set.indicator, hv]
  have hterms : ∀ v : U, Measurable fun ω : Ω =>
      if v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) then
        (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω)) B
        else 0 := by
    intro v
    have hmem := measurableSet_mem_ancestorsAt hT s (s + h) v
    have hbranch := measurable_branchPosition_of_branching hT x₀ v s
    have hdesc := LabelPositions.measurable_descendantCluster hT x₀ (s + h) v
    have hpair : Measurable fun ω : Ω =>
        (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω) :=
      hbranch.prodMk hdesc
    have hdirac : Measurable fun ω : Ω =>
        (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω) : Measure (E × M)) :=
      Measure.measurable_dirac.comp hpair
    have hcoe : Measurable fun ω : Ω =>
        (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω)) B :=
      (Measure.measurable_coe hB).comp hdirac
    exact Measurable.ite hmem hcoe measurable_const
  have hmeas : Measurable fun ω : Ω =>
      ∑' v : U, if v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) then
        (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s,
          descendantCluster x₀ L D W (s + h) v ω)) B
        else 0 :=
    Measurable.tsum fun v => hterms v
  simpa only [hce] using hmeas
private lemma pi_smul {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  have hfin : ∀ i, IsFiniteMeasure (c • μ i) := fun i =>
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact lt_top_iff_ne_top.2 hc⟩
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
set_option linter.style.haveILetI false in
private lemma integral_marked_sum_of_surviving
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (κ : Kernel S (Measure S)) [IsMarkovKernel κ]
    {ι : Type} [Fintype ι] (s : ι → S)
    (Bset : Set (Measure (S × Measure S))) (hB : MeasurableSet Bset) :
    ∫⁻ a : ι → Measure S,
      Bset.indicator (fun _ => (1 : ℝ≥0∞))
        (Measure.sum fun i : ι => Measure.dirac (s i, a i))
      ∂(Measure.pi fun i : ι => κ (s i)) =
    (transformKernel (randomizationKernel κ)) (Measure.sum fun i : ι => Measure.dirac (s i)) Bset := by
  classical
  let ξ : Measure S := Measure.sum fun i : ι => Measure.dirac (s i)
  let T : (ι → Measure S) → (ι → S × Measure S) := fun a i => (s i, a i)
  let S' : (ι → S × Measure S) → Measure (S × Measure S) := fun t =>
    Measure.sum fun i : ι => Measure.dirac (t i)
  haveI hRK : IsMarkovKernel (randomizationKernel κ) := by
    rw [randomizationKernel]
    infer_instance
  have hTmeas : Measurable T :=
    measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i)
  have hS'meas : Measurable S' := Kallenberg.Internal.PointProcesses.measurable_sum_dirac
  have hbf : ξ.IsBoundedlyFinite := sum_dirac_isBoundedlyFinite s
  have hTK : IsTransformKernel (randomizationKernel κ) (transformKernel (randomizationKernel κ)) :=
    (Kallenberg.isTransformKernel_transformKernel (randomizationKernel κ)).1
  have hmapT : (Measure.pi fun i : ι => κ (s i)).map T =
      Measure.pi fun i : ι => (κ (s i)).map (fun a => (s i, a)) := by
    refine Measure.pi_map_pi (μ := fun i : ι => κ (s i)) (f := fun i a => (s i, a)) ?_
    intro i
    exact (measurable_const.prodMk measurable_id).aemeasurable
  have hmap_prod : ∀ i : ι, (κ (s i)).map (fun a => (s i, a)) = randomizationKernel κ (s i) := by
    intro i
    rw [randomizationKernel_apply κ (s i)]
    exact (Measure.dirac_prod (s i)).symm
  have hpi_eq : (Measure.infinitePi fun i : ι => randomizationKernel κ (s i)) =
      (Measure.pi fun i : ι => κ (s i)).map T := by
    rw [Measure.infinitePi_eq_pi]
    have hfun : (fun i : ι => randomizationKernel κ (s i)) =
        fun i : ι => (κ (s i)).map (fun a => (s i, a)) := by
      funext i
      exact (hmap_prod i).symm
    rw [hfun]
    exact hmapT.symm
  have hlaw : transformKernel (randomizationKernel κ) ξ =
      (Measure.pi fun i : ι => κ (s i)).map (S' ∘ T) := by
    rw [hTK.apply_sum_dirac ι s hbf]
    unfold transformLaw
    rw [hpi_eq, Measure.map_map hS'meas hTmeas]
  rw [hlaw, Measure.map_apply (hS'meas.comp hTmeas) hB]
  rw [← lintegral_indicator_one (hB.preimage (hS'meas.comp hTmeas))]
  rfl
set_option linter.style.haveILetI false in
private lemma integral_slice_marked_eq
    (J : Finset U) (R : Finset J) (y : J → E) (h : ℝ≥0)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    ∫⁻ m in (Set.univ.pi fun v : J => if v ∈ R then positiveMassSet else (positiveMassSet)ᶜ),
      Bset.indicator (fun _ => (1 : ℝ≥0∞))
        (Measure.sum fun v : R => Measure.dirac (y v, m v))
      ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) =
    (Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h)
        (Set.univ.pi fun v : J => if v ∈ R then positiveMassSet else (positiveMassSet)ᶜ) *
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))
        (Measure.sum fun v : R => Measure.dirac (y v))) Bset := by
  classical
  letI hRfin : Fintype R := Subtype.fintype (fun v : J => v ∈ R)
  letI hRcfin : Fintype {v : J // v ∉ R} := Subtype.fintype (fun v : J => v ∉ R)
  let Upos : Set M := positiveMassSet (d := d)
  let lam : J → Measure M := fun v => lambdaMeasure (d := d) (y v) h
  let ν : J → Measure M := fun v => (lam v).restrict (if v ∈ R then Upos else Uposᶜ)
  let E_R : Set (J → M) := Set.univ.pi fun v : J => if v ∈ R then Upos else Uposᶜ
  let hfun : (R → M) → ℝ≥0∞ := fun a =>
    Bset.indicator (fun _ => (1 : ℝ≥0∞)) (Measure.sum fun v : R => Measure.dirac (y v, a v))
  let proj : (J → M) → (R → M) := fun m v => m v.1
  have hfun_meas : Measurable hfun := by
    have hsum : Measurable fun a : R → M => Measure.sum fun v : R => Measure.dirac (y v, a v) := by
      refine Kallenberg.Internal.PointProcesses.measurable_sum_dirac.comp ?_
      exact measurable_pi_iff.2 fun v =>
        measurable_const.prodMk (measurable_pi_apply v)
    exact measurable_const.indicator (hB.preimage hsum)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.2 fun v => measurable_pi_apply v.1
  have hlam_prob : ∀ v : J, IsProbabilityMeasure (lam v) := by
    intro v
    refine ⟨?_⟩
    dsimp only [lam, lambdaMeasure]
    rw [Measure.map_apply (measurable_X_fixed (y v) h) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  haveI : ∀ v : J, IsProbabilityMeasure (lam v) := hlam_prob
  have hν_fin : ∀ v : J, IsFiniteMeasure (ν v) := by
    intro v
    dsimp only [ν]
    infer_instance
  have hν_sig : ∀ v : J, SigmaFinite (ν v) := by
    intro v
    infer_instance
  have h1 : ∫⁻ m in E_R, hfun (proj m) ∂(Measure.pi lam) =
      ∫⁻ m, hfun (proj m) ∂(Measure.pi ν) := by
    rw [Measure.restrict_pi_pi (μ := lam) (s := fun v : J => if v ∈ R then Upos else Uposᶜ)]
  have h2 : ∫⁻ m, hfun (proj m) ∂(Measure.pi ν) =
      ∫⁻ q : (R → M) × ({v : J // v ∉ R} → M), hfun q.1
        ∂((Measure.pi fun v : R => ν v).prod
          (Measure.pi fun v : {v : J // v ∉ R} => ν v)) := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => M) (fun v : J => v ∈ R)
    have hmp : MeasurePreserving e (Measure.pi ν)
        ((Measure.pi fun v : R => ν v).prod
          (Measure.pi fun v : {v : J // v ∉ R} => ν v)) :=
      measurePreserving_piEquivPiSubtypeProd ν (p := fun v : J => v ∈ R)
    rw [← hmp.map_eq]
    have hcomp : (fun q : (R → M) × ({v : J // v ∉ R} → M) => hfun q.1) =
        hfun ∘ Prod.fst := rfl
    rw [hcomp, lintegral_map (hfun_meas.comp measurable_fst) e.measurable]
    rfl
  have h3 : ∫⁻ q : (R → M) × ({v : J // v ∉ R} → M), hfun q.1
        ∂((Measure.pi fun v : R => ν v).prod
          (Measure.pi fun v : {v : J // v ∉ R} => ν v)) =
      ∫⁻ a : R → M, hfun a * (Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ
        ∂(Measure.pi fun v : R => ν v) := by
    rw [lintegral_prod (fun q : (R → M) × ({v : J // v ∉ R} → M) => hfun q.1)
      (hfun_meas.comp measurable_fst).aemeasurable]
    refine lintegral_congr fun a => ?_
    simpa only [Prod.fst] using lintegral_const (hfun a)
  have h4 : ∫⁻ a : R → M, hfun a * (Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ
        ∂(Measure.pi fun v : R => ν v) =
      ((Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ) *
        ∫⁻ a : R → M, hfun a ∂(Measure.pi fun v : R => ν v) := by
    rw [lintegral_mul_const _ hfun_meas, mul_comm]
  have hνR : ∀ v : R, ν v = survivalMass h • clusterKernel (d := d) h (y v) := by
    intro v
    dsimp only [ν, lam, Upos]
    rw [ite_eq_left v.2]
    change (lambdaMeasure (d := d) (y v) h).restrict positiveMassSet =
      survivalMass h • clusterKernelMeasure (d := d) h (y v)
    rw [clusterKernelMeasure, smul_smul, ENNReal.mul_inv_cancel (survivalMass_ne_zero h) (survivalMass_ne_top h),
      one_smul]
  have hpiR : Measure.pi (fun v : R => ν v) =
      (survivalMass h) ^ R.card • Measure.pi (fun v : R => clusterKernel (d := d) h (y v)) := by
    have hfun : (fun v : R => ν v) =
        fun v : R => survivalMass h • clusterKernel (d := d) h (y v) := funext hνR
    rw [hfun]
    haveI hscale : ∀ v : R, SigmaFinite (survivalMass h • clusterKernel (d := d) h (y v)) := by
      intro v
      have hfin : IsFiniteMeasure (survivalMass h • clusterKernel (d := d) h (y v)) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact lt_top_iff_ne_top.2 (survivalMass_ne_top h)⟩
      infer_instance
    have hcard : Fintype.card R = R.card := by rw [Fintype.card_coe]
    have hpi := pi_smul (α := M) (ι := R) (c := survivalMass h) (hc := survivalMass_ne_top h)
      (μ := fun v : R => clusterKernel (d := d) h (y v))
    rw [hpi, hcard]
  have hintR : ∫⁻ a : R → M, hfun a ∂(Measure.pi fun v : R => ν v) =
      (survivalMass h) ^ R.card *
        ∫⁻ a : R → M, hfun a ∂(Measure.pi fun v : R => clusterKernel (d := d) h (y v)) := by
    rw [hpiR, lintegral_smul_measure, smul_eq_mul]
  have hintκ : ∫⁻ a : R → M, hfun a
        ∂(Measure.pi fun v : R => clusterKernel (d := d) h (y v)) =
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))
        (Measure.sum fun v : R => Measure.dirac (y v))) Bset :=
    integral_marked_sum_of_surviving (clusterKernel (d := d) h) (fun v : R => y v) Bset hB
  have hnuR_univ : (Measure.pi fun v : R => ν v) Set.univ = (survivalMass h) ^ R.card := by
    rw [Measure.pi_univ]
    have hterm : ∀ v : R, ν v Set.univ = survivalMass h := by
      intro v
      rw [hνR v, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hnu_univ : (Measure.pi ν) Set.univ =
      ((Measure.pi fun v : R => ν v) Set.univ) *
        ((Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ) := by
    rw [Measure.pi_univ, Measure.pi_univ, Measure.pi_univ]
    exact (Fintype.prod_subtype_mul_prod_subtype (p := fun v : J => v ∈ R)
      (fun v : J => ν v Set.univ)).symm
  have hmass : (Measure.pi lam) E_R =
      (Measure.pi fun v : R => ν v) Set.univ *
        (Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ := by
    rw [← Set.univ_inter E_R,
      ← Measure.restrict_apply (μ := Measure.pi lam) (s := E_R) MeasurableSet.univ]
    rw [Measure.restrict_pi_pi (μ := lam) (s := fun v : J => if v ∈ R then Upos else Uposᶜ)]
    exact hnu_univ
  rw [hnuR_univ] at hmass
  calc
    ∫⁻ m in E_R, hfun (proj m) ∂(Measure.pi lam)
        = ∫⁻ m, hfun (proj m) ∂(Measure.pi ν) := h1
    _ = ∫⁻ q : (R → M) × ({v : J // v ∉ R} → M), hfun q.1
          ∂((Measure.pi fun v : R => ν v).prod
            (Measure.pi fun v : {v : J // v ∉ R} => ν v)) := h2
    _ = ∫⁻ a : R → M, hfun a * (Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ
          ∂(Measure.pi fun v : R => ν v) := h3
    _ = ((Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ) *
          ∫⁻ a : R → M, hfun a ∂(Measure.pi fun v : R => ν v) := h4
    _ = ((Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ) *
          ((survivalMass h) ^ R.card *
            ∫⁻ a : R → M, hfun a ∂(Measure.pi fun v : R => clusterKernel (d := d) h (y v))) := by
        rw [hintR]
    _ = ((Measure.pi fun v : {v : J // v ∉ R} => ν v) Set.univ) *
          ((survivalMass h) ^ R.card *
            (transformKernel (randomizationKernel (clusterKernel (d := d) h))
              (Measure.sum fun v : R => Measure.dirac (y v))) Bset) := by
        rw [hintκ]
    _ = (Measure.pi lam) E_R *
          (transformKernel (randomizationKernel (clusterKernel (d := d) h))
            (Measure.sum fun v : R => Measure.dirac (y v))) Bset := by
        rw [hmass]
        ring
private lemma sum_indicator_smul_eq_sum_subtype {α : Type*} [MeasurableSpace α] {ι : Type*}
    [Fintype ι] (R : Finset ι) [DecidablePred (fun v => v ∈ R)] (f : ι → α) :
    (Measure.sum fun v : ι => (if v ∈ R then (1 : ℝ≥0∞) else 0) • Measure.dirac (f v)) =
      Measure.sum fun v : R => Measure.dirac (f v) := by
  classical
  rw [Measure.sum_fintype, Measure.sum_fintype]
  have hL : (∑ v : ι, (if v ∈ R then (1 : ℝ≥0∞) else 0) • Measure.dirac (f v)) =
      ∑ v ∈ Finset.univ with v ∈ R, Measure.dirac (f v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ R <;> simp [hv]
  have hsub : (∑ v ∈ Finset.univ with v ∈ R, Measure.dirac (f v)) =
      ∑ v : R, Measure.dirac (f v) := by
    have hEq : (Finset.univ.filter (fun v : ι => v ∈ R)) = R := by
      ext v; simp
    rw [hEq]
    exact Finset.sum_subtype R (p := fun v => v ∈ R) (fun v => Finset.mem_coe)
      (fun v => Measure.dirac (f v))
  rw [hL, hsub]

private noncomputable def fixedYMeasure (J : Finset U) (y : J → E) (m : J → M) : Measure E :=
  Measure.sum fun v : J => (if 0 < (m v) Set.univ then (1 : ℝ≥0∞) else 0) • Measure.dirac (y v)
private noncomputable def fixedYMarked (J : Finset U) (y : J → E) (m : J → M) : Measure (E × M) :=
  Measure.sum fun v : J => (if 0 < (m v) Set.univ then (1 : ℝ≥0∞) else 0) • Measure.dirac (y v, m v)
private lemma measurable_fixedYMeasure_joint (J : Finset U) :
    Measurable fun p : (J → E) × (J → M) => fixedYMeasure (d := d) J p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hce : ∀ p : (J → E) × (J → M),
      (fixedYMeasure (d := d) J p.1 p.2) B =
      ∑' v : J, (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v) : Measure E) B := by
    intro p
    rw [fixedYMeasure, Measure.sum_apply _ hB]
    simp only [Measure.smul_apply, smul_eq_mul]
  have hterms : ∀ v : J, Measurable fun p : (J → E) × (J → M) =>
      (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v) : Measure E) B := by
    intro v
    have hset : MeasurableSet {p : (J → E) × (J → M) | 0 < (p.2 v) Set.univ} := by
      have hm : Measurable fun p : (J → E) × (J → M) => (p.2 v) Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp
          ((measurable_pi_apply v).comp measurable_snd)
      exact measurableSet_lt measurable_const hm
    have hdirac : Measurable fun p : (J → E) × (J → M) => (Measure.dirac (p.1 v) : Measure E) B := by
      have hf : Measurable fun p : (J → E) × (J → M) => p.1 v :=
        (measurable_pi_apply v).comp measurable_fst
      exact (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp hf)
    have hfun : (fun p : (J → E) × (J → M) =>
        (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) * (Measure.dirac (p.1 v) : Measure E) B) =
        fun p : (J → E) × (J → M) => if p ∈ {p : (J → E) × (J → M) | 0 < (p.2 v) Set.univ} then
          (Measure.dirac (p.1 v) : Measure E) B else 0 := by
      funext p
      by_cases hp : 0 < (p.2 v) Set.univ <;> simp [hp]
    rw [hfun]
    exact Measurable.ite hset hdirac measurable_const
  have hmeas : Measurable fun p : (J → E) × (J → M) =>
      ∑' v : J, (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v) : Measure E) B :=
    Measurable.tsum fun v => hterms v
  simpa only [hce] using hmeas
private lemma measurable_fixedYMarked_joint (J : Finset U) :
    Measurable fun p : (J → E) × (J → M) => fixedYMarked (d := d) J p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hce : ∀ p : (J → E) × (J → M),
      (fixedYMarked (d := d) J p.1 p.2) B =
      ∑' v : J, (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B := by
    intro p
    rw [fixedYMarked, Measure.sum_apply _ hB]
    simp only [Measure.smul_apply, smul_eq_mul]
  have hterms : ∀ v : J, Measurable fun p : (J → E) × (J → M) =>
      (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B := by
    intro v
    have hset : MeasurableSet {p : (J → E) × (J → M) | 0 < (p.2 v) Set.univ} := by
      have hm : Measurable fun p : (J → E) × (J → M) => (p.2 v) Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp
          ((measurable_pi_apply v).comp measurable_snd)
      exact measurableSet_lt measurable_const hm
    have hpair : Measurable fun p : (J → E) × (J → M) => (p.1 v, p.2 v) :=
      ((measurable_pi_apply v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd)
    have hdirac : Measurable fun p : (J → E) × (J → M) =>
        (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B :=
      (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp hpair)
    have hfun : (fun p : (J → E) × (J → M) =>
        (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
          (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B) =
        fun p : (J → E) × (J → M) => if p ∈ {p : (J → E) × (J → M) | 0 < (p.2 v) Set.univ} then
          (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B else 0 := by
      funext p
      by_cases hp : 0 < (p.2 v) Set.univ <;> simp [hp]
    rw [hfun]
    exact Measurable.ite hset hdirac measurable_const
  have hmeas : Measurable fun p : (J → E) × (J → M) =>
      ∑' v : J, (if 0 < (p.2 v) Set.univ then (1 : ℝ≥0∞) else 0) *
        (Measure.dirac (p.1 v, p.2 v) : Measure (E × M)) B :=
    Measurable.tsum fun v => hterms v
  simpa only [hce] using hmeas
private lemma measurable_fixedYMeasure (J : Finset U) (y : J → E) :
    Measurable (fixedYMeasure (d := d) J y) :=
  (measurable_fixedYMeasure_joint (d := d) J).comp (measurable_const.prodMk measurable_id)
private lemma measurable_fixedYMarked (J : Finset U) (y : J → E) :
    Measurable (fixedYMarked (d := d) J y) :=
  (measurable_fixedYMarked_joint (d := d) J).comp (measurable_const.prodMk measurable_id)
private lemma fixedY_E_measurable (J : Finset U) (R : Finset J) :
    MeasurableSet (Set.univ.pi fun v : J =>
      if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) := by
  refine MeasurableSet.univ_pi fun v => ?_
  by_cases hv : v ∈ R
  · simp [hv, measurableSet_positiveMass]
  · simp [hv, measurableSet_positiveMass.compl]
private lemma fixedY_partition (J : Finset U) (y : J → E) (h : ℝ≥0)
    (g : (J → M) → ℝ≥0∞) :
    ∫⁻ m, g m ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) =
      ∑ R : Finset J, ∫⁻ m in (Set.univ.pi fun v : J =>
          if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ),
        g m ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) := by
  classical
  let E_R : Finset J → Set (J → M) := fun R =>
    Set.univ.pi fun v : J => if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ
  have hmeas : ∀ R : Finset J, MeasurableSet (E_R R) := fun R => fixedY_E_measurable J R
  have hdisj : Pairwise (Function.onFun Disjoint E_R) := by
    intro R S hne
    refine Set.disjoint_left.2 fun m hmR hmS => hne ?_
    ext v
    have hmR' : m v ∈ (if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) := by
      exact hmR v (Set.mem_univ v)
    have hmS' : m v ∈ (if v ∈ S then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) := by
      exact hmS v (Set.mem_univ v)
    constructor
    · intro hvR
      by_contra hvS
      have h1 : m v ∈ positiveMassSet (d := d) := by simpa [hvR] using hmR'
      have h2 : m v ∈ (positiveMassSet (d := d))ᶜ := by simpa [hvS] using hmS'
      exact h2 h1
    · intro hvS
      by_contra hvR
      have h1 : m v ∈ positiveMassSet (d := d) := by simpa [hvS] using hmS'
      have h2 : m v ∈ (positiveMassSet (d := d))ᶜ := by simpa [hvR] using hmR'
      exact h2 h1
  have hunion : (⋃ R : Finset J, E_R R) = (Set.univ : Set (J → M)) := by
    ext m
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Finset.univ.filter (fun v : J => m v ∈ positiveMassSet (d := d)), ?_⟩
    intro v
    by_cases hv : m v ∈ positiveMassSet (d := d) <;> simp [hv]
  have hpartition := lintegral_iUnion (μ := Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h)
    hmeas hdisj g
  simp only [hunion, Measure.restrict_univ, tsum_fintype] at hpartition
  exact hpartition
private lemma fixedY_coef_eq (J : Finset U) (R : Finset J) {m : J → M}
    (hm : m ∈ Set.univ.pi fun v : J =>
      if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) (v : J) :
    (if 0 < (m v) Set.univ then (1 : ℝ≥0∞) else 0) =
      (if v ∈ R then (1 : ℝ≥0∞) else 0) := by
  have hv := hm v (Set.mem_univ v)
  by_cases hvR : v ∈ R
  · have hpos : m v ∈ positiveMassSet (d := d) := by simpa [hvR] using hv
    simp [hvR, show 0 < (m v) Set.univ from hpos]
  · have hneg : m v ∈ (positiveMassSet (d := d))ᶜ := by simpa [hvR] using hv
    simp [hvR, show ¬ 0 < (m v) Set.univ from hneg]
private lemma fixedYMeasure_eq_sum_of_mem (J : Finset U) (R : Finset J) (y : J → E) {m : J → M}
    (hm : m ∈ Set.univ.pi fun v : J =>
      if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) :
    fixedYMeasure (d := d) J y m = Measure.sum fun v : R => Measure.dirac (y v) := by
  unfold fixedYMeasure
  simp_rw [fixedY_coef_eq J R hm]
  exact sum_indicator_smul_eq_sum_subtype R (fun v => y v)
private lemma fixedYMarked_eq_sum_of_mem (J : Finset U) (R : Finset J) (y : J → E) {m : J → M}
    (hm : m ∈ Set.univ.pi fun v : J =>
      if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ) :
    fixedYMarked (d := d) J y m =
      Measure.sum fun v : R => Measure.dirac (y v, m v) := by
  unfold fixedYMarked
  simp_rw [fixedY_coef_eq J R hm]
  exact sum_indicator_smul_eq_sum_subtype R (fun v => (y v, m v))
private lemma measurable_fixedY_GL_joint (J : Finset U) (A : Set M) (hA : MeasurableSet A)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    Measurable fun p : (J → E) × (J → M) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J p.1 p.2) *
      Bset.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMarked (d := d) J p.1 p.2) := by
  have hFM := measurable_fixedYMeasure_joint (d := d) J
  have hMk := measurable_fixedYMarked_joint (d := d) J
  exact (measurable_const.indicator (hA.preimage hFM)).mul
    (measurable_const.indicator (hB.preimage hMk))
private lemma measurable_fixedY_GR_joint (J : Finset U) (h : ℝ≥0) (A : Set M) (hA : MeasurableSet A)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    Measurable fun p : (J → E) × (J → M) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J p.1 p.2) *
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))
        (fixedYMeasure (d := d) J p.1 p.2)) Bset := by
  have hFM := measurable_fixedYMeasure_joint (d := d) J
  have hK : Measurable fun μ : M =>
      (transformKernel (randomizationKernel (clusterKernel (d := d) h)) μ) Bset :=
    Kernel.measurable_coe _ hB
  exact (measurable_const.indicator (hA.preimage hFM)).mul (hK.comp hFM)
private lemma measurable_fixedY_GL (J : Finset U) (y : J → E) (A : Set M) (hA : MeasurableSet A)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    Measurable fun m : J → M =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
      Bset.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMarked (d := d) J y m) := by
  exact (measurable_const.indicator (hA.preimage (measurable_fixedYMeasure (d := d) J y))).mul
    (measurable_const.indicator (hB.preimage (measurable_fixedYMarked (d := d) J y)))
private lemma measurable_fixedY_GR (J : Finset U) (y : J → E) (h : ℝ≥0)
    (A : Set M) (hA : MeasurableSet A)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    Measurable fun m : J → M =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))
        (fixedYMeasure (d := d) J y m)) Bset := by
  have hK : Measurable fun μ : M =>
      (transformKernel (randomizationKernel (clusterKernel (d := d) h)) μ) Bset :=
    Kernel.measurable_coe _ hB
  exact (measurable_const.indicator (hA.preimage (measurable_fixedYMeasure (d := d) J y))).mul
    (hK.comp (measurable_fixedYMeasure (d := d) J y))

set_option linter.style.haveILetI false in
private lemma integral_fixed_y_marked_eq (J : Finset U) (y : J → E) (h : ℝ≥0)
    (A : Set M)
    (Bset : Set (Measure (E × M))) (hB : MeasurableSet Bset) :
    ∫⁻ m : J → M,
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
      Bset.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMarked (d := d) J y m)
      ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) =
    ∫⁻ m : J → M,
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))
        (fixedYMeasure (d := d) J y m)) Bset
      ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) := by
  classical
  let KR : Kernel (Measure E) (Measure (E × M)) :=
    transformKernel (randomizationKernel (clusterKernel (d := d) h))
  let gL : (J → M) → ℝ≥0∞ := fun m =>
    A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
    Bset.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMarked (d := d) J y m)
  let gR : (J → M) → ℝ≥0∞ := fun m =>
    A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J y m) *
    (KR (fixedYMeasure (d := d) J y m)) Bset
  let E_R : Finset J → Set (J → M) := fun R =>
    Set.univ.pi fun v : J => if v ∈ R then positiveMassSet (d := d) else (positiveMassSet (d := d))ᶜ
  let μ : Measure (J → M) := Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h
  have hterm : ∀ R : Finset J,
      ∫⁻ m in E_R R, gL m ∂μ = ∫⁻ m in E_R R, gR m ∂μ := by
    intro R
    let ξ_R : Measure E := Measure.sum fun v : R => Measure.dirac (y v)
    let hfun_R : (R → M) → ℝ≥0∞ := fun a =>
      Bset.indicator (fun _ => (1 : ℝ≥0∞)) (Measure.sum fun v : R => Measure.dirac (y v, a v))
    let proj_R : (J → M) → (R → M) := fun m v => m v.1
    let c : ℝ≥0∞ := A.indicator (fun _ => (1 : ℝ≥0∞)) ξ_R
    have hER_meas : MeasurableSet (E_R R) := fixedY_E_measurable J R
    have hc : c ≠ ⊤ := by
      dsimp only [c]
      by_cases hmem : ξ_R ∈ A
      · rw [Set.indicator_of_mem hmem]
        simp
      · rw [Set.indicator_of_notMem hmem]
        simp
    have hL : ∫⁻ m in E_R R, gL m ∂μ = ∫⁻ m in E_R R, c * hfun_R (proj_R m) ∂μ := by
      refine setLIntegral_congr_fun hER_meas fun m hm => ?_
      have h1 := fixedYMeasure_eq_sum_of_mem J R y hm
      have h2 := fixedYMarked_eq_sum_of_mem J R y hm
      dsimp only [gL, c, hfun_R, proj_R, ξ_R]
      rw [h1, h2]
    have hR : ∫⁻ m in E_R R, gR m ∂μ = ∫⁻ m in E_R R, c * (KR ξ_R) Bset ∂μ := by
      refine setLIntegral_congr_fun hER_meas fun m hm => ?_
      have h1 := fixedYMeasure_eq_sum_of_mem J R y hm
      dsimp only [gR, c, ξ_R]
      rw [h1]
    have hL_int : ∫⁻ m in E_R R, c * hfun_R (proj_R m) ∂μ =
        c * (μ (E_R R) * (KR ξ_R) Bset) := by
      rw [lintegral_const_mul' _ _ hc]
      congr 1
      dsimp only [μ, KR, ξ_R, E_R]
      rw [integral_slice_marked_eq J R y h Bset hB]
    have hR_int : ∫⁻ m in E_R R, c * (KR ξ_R) Bset ∂μ =
        c * (μ (E_R R) * (KR ξ_R) Bset) := by
      rw [lintegral_const_mul' _ _ hc]
      congr 1
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
    calc
      ∫⁻ m in E_R R, gL m ∂μ = ∫⁻ m in E_R R, c * hfun_R (proj_R m) ∂μ := hL
      _ = c * (μ (E_R R) * (KR ξ_R) Bset) := hL_int
      _ = ∫⁻ m in E_R R, c * (KR ξ_R) Bset ∂μ := hR_int.symm
      _ = ∫⁻ m in E_R R, gR m ∂μ := hR.symm
  calc
    ∫⁻ m, gL m ∂μ = ∑ R : Finset J, ∫⁻ m in E_R R, gL m ∂μ :=
      fixedY_partition J y h gL
    _ = ∑ R : Finset J, ∫⁻ m in E_R R, gR m ∂μ :=
      Finset.sum_congr rfl fun R _ => hterm R
    _ = ∫⁻ m, gR m ∂μ := (fixedY_partition J y h gR).symm
set_option linter.style.haveILetI false in
private lemma hasCondDistrib_markedSum (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    HasCondDistrib (fun ω : Ω => markedSum (d := d) x₀ L D W s h ω)
      (fun ω : Ω => ancestralTree x₀ L D W (s + h) s ω)
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))) P := by
  classical
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let B : Ω → M := fun ω => ancestralTree x₀ L D W (s + h) s ω
  let Mf : Ω → Measure (E × M) := fun ω => markedSum (d := d) x₀ L D W s h ω
  let K : Kernel M (Measure (E × M)) :=
    transformKernel (randomizationKernel (clusterKernel (d := d) h))
  haveI hKmk : IsMarkovKernel K := by
    haveI hRK : IsMarkovKernel (randomizationKernel (clusterKernel (d := d) h)) := by
      rw [randomizationKernel]
      infer_instance
    exact (Kallenberg.isTransformKernel_transformKernel
      (randomizationKernel (clusterKernel (d := d) h))).1.isMarkovKernel
  have hBmeas : Measurable B :=
    (isPointProcess_branchingTree hT x₀ s (s + h)).2.1.measurable
  have hMmeas : Measurable Mf := measurable_markedSum hT x₀ s h
  refine ⟨(hBmeas.prodMk hMmeas).aemeasurable, ?_⟩
  refine Measure.ext_prod fun {A Bset} hA hB => ?_
  have hpair_meas : Measurable fun ω : Ω => (B ω, Mf ω) := hBmeas.prodMk hMmeas
  have hleft : (P.map (fun ω : Ω => (B ω, Mf ω))) (A ×ˢ Bset) =
      P {ω : Ω | B ω ∈ A ∧ Mf ω ∈ Bset} := by
    rw [Measure.map_apply hpair_meas (hA.prod hB)]
    rfl
  have hright : ((P.map B) ⊗ₘ K) (A ×ˢ Bset) =
      ∫⁻ ω in {ω : Ω | B ω ∈ A}, K (B ω) Bset ∂P := by
    rw [Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hBmeas]
    rfl
  let gL : Ω → ℝ≥0∞ := fun ω =>
    {ω' : Ω | B ω' ∈ A ∧ Mf ω' ∈ Bset}.indicator (fun _ => (1 : ℝ≥0∞)) ω
  let gR : Ω → ℝ≥0∞ := fun ω =>
    {ω' : Ω | B ω' ∈ A}.indicator (fun ω' => K (B ω') Bset) ω
  have hLint : P {ω : Ω | B ω ∈ A ∧ Mf ω ∈ Bset} = ∫⁻ ω, gL ω ∂P := by
    dsimp only [gL]
    exact (lintegral_indicator_one ((hA.prod hB).preimage hpair_meas)).symm
  have hRint : ∫⁻ ω in {ω : Ω | B ω ∈ A}, K (B ω) Bset ∂P = ∫⁻ ω, gR ω ∂P := by
    dsimp only [gR]
    exact (lintegral_indicator (hA.preimage hBmeas) (fun ω => K (B ω) Bset)).symm
  have hslice : ∀ J : Finset U,
      ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gL ω ∂P =
      ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gR ω ∂P := by
    intro J
    let gLJ : ((J → E) × (J → M)) → ℝ≥0∞ := fun p =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J p.1 p.2) *
      Bset.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMarked (d := d) J p.1 p.2)
    let gRJ : ((J → E) × (J → M)) → ℝ≥0∞ := fun p =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (fixedYMeasure (d := d) J p.1 p.2) *
      (K (fixedYMeasure (d := d) J p.1 p.2)) Bset
    have hSmeas : MeasurableSet {ω : Ω | live L D s ω = ↑J} := measurableSet_live_eq hT s J
    have hGLmeas : Measurable gLJ := by
      dsimp only [gLJ]
      exact measurable_fixedY_GL_joint (d := d) J A hA Bset hB
    have hGRmeas : Measurable gRJ := by
      dsimp only [gRJ]
      exact measurable_fixedY_GR_joint (d := d) J h A hA Bset hB
    have h1 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gL ω ∂P =
        ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
          gLJ ((fun v => pos x₀ L W s ω v), fun v => descendantCluster x₀ L D W (s + h) v ω) ∂P := by
      refine setLIntegral_congr_fun hSmeas fun ω hω => ?_
      let yω : J → E := fun v => pos x₀ L W s ω v
      let mω : J → M := fun v => descendantCluster x₀ L D W (s + h) v ω
      have hBeq : B ω = fixedYMeasure (d := d) J yω mω := by
        dsimp only [B, fixedYMeasure, yω, mω]
        exact ancestralTree_eq_sum_of_live (x₀ := x₀) (L := L) (D := D) (W := W) s h ω J hω
      have hMeq : Mf ω = fixedYMarked (d := d) J yω mω := by
        dsimp only [Mf, fixedYMarked, yω, mω]
        exact markedSum_eq_sum_of_live (x₀ := x₀) (L := L) (D := D) (W := W) s h ω J hω
      have hBeqA : B ω ∈ A ↔ fixedYMeasure (d := d) J yω mω ∈ A := by rw [hBeq]
      have hMeqB : Mf ω ∈ Bset ↔ fixedYMarked (d := d) J yω mω ∈ Bset := by rw [hMeq]
      dsimp only [gL, gLJ]
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      by_cases h₁ : fixedYMeasure (d := d) J yω mω ∈ A <;>
        by_cases h₂ : fixedYMarked (d := d) J yω mω ∈ Bset <;>
        simp [Set.indicator, hBeqA, hMeqB, h₁, h₂, yω, mω]
    have h2 := LivingForest.slice hT x₀ s h J gLJ hGLmeas
    have hinner : ∀ y : J → E,
        ∫⁻ z : J → F, gLJ (y, fun v => LabelPositions.X (y v) h (z v))
          ∂(Measure.pi fun _ : J => BrownianCuts.H d) =
        ∫⁻ z : J → F, gRJ (y, fun v => LabelPositions.X (y v) h (z v))
          ∂(Measure.pi fun _ : J => BrownianCuts.H d) := by
      intro y
      let Φy : (J → F) → (J → M) := fun z v => LabelPositions.X (y v) h (z v)
      have hΦmeas : Measurable Φy :=
        measurable_pi_iff.2 fun v => (measurable_X_fixed (y v) h).comp (measurable_pi_apply v)
      have hpush : (Measure.pi fun _ : J => BrownianCuts.H d).map Φy =
          Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h := by
        have h := Measure.pi_map_pi (μ := fun _ : J => BrownianCuts.H d)
          (f := fun v (z : F) => LabelPositions.X (y v) h z) ?_
        · simpa [Φy, lambdaMeasure] using h
        · intro v
          exact (measurable_X_fixed (y v) h).aemeasurable
      have hGL_y_meas : Measurable fun m : J → M => gLJ (y, m) :=
        measurable_fixedY_GL (d := d) J y A hA Bset hB
      have hGR_y_meas : Measurable fun m : J → M => gRJ (y, m) :=
        measurable_fixedY_GR (d := d) J y h A hA Bset hB
      have hLz : ∫⁻ z : J → F, gLJ (y, Φy z)
            ∂(Measure.pi fun _ : J => BrownianCuts.H d) =
          ∫⁻ m : J → M, gLJ (y, m)
            ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) := by
        have hmap := lintegral_map (μ := Measure.pi fun _ : J => BrownianCuts.H d)
          (f := fun m : J → M => gLJ (y, m)) (g := Φy) hGL_y_meas hΦmeas
        rw [hpush] at hmap
        exact hmap.symm
      have hRz : ∫⁻ z : J → F, gRJ (y, Φy z)
            ∂(Measure.pi fun _ : J => BrownianCuts.H d) =
          ∫⁻ m : J → M, gRJ (y, m)
            ∂(Measure.pi fun v : J => lambdaMeasure (d := d) (y v) h) := by
        have hmap := lintegral_map (μ := Measure.pi fun _ : J => BrownianCuts.H d)
          (f := fun m : J → M => gRJ (y, m)) (g := Φy) hGR_y_meas hΦmeas
        rw [hpush] at hmap
        exact hmap.symm
      rw [hLz, hRz]
      exact integral_fixed_y_marked_eq (d := d) J y h A Bset hB
    have h3 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
          ∫⁻ z : J → F, gLJ ((fun v => pos x₀ L W s ω v),
            fun v => LabelPositions.X (pos x₀ L W s ω v) h (z v))
          ∂(Measure.pi fun _ : J => BrownianCuts.H d) ∂P =
        ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
          ∫⁻ z : J → F, gRJ ((fun v => pos x₀ L W s ω v),
            fun v => LabelPositions.X (pos x₀ L W s ω v) h (z v))
          ∂(Measure.pi fun _ : J => BrownianCuts.H d) ∂P := by
      refine setLIntegral_congr_fun hSmeas fun ω _ => ?_
      exact hinner (fun v => pos x₀ L W s ω v)
    have h4 := LivingForest.slice hT x₀ s h J gRJ hGRmeas
    have h5 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
          gRJ ((fun v => pos x₀ L W s ω v), fun v => descendantCluster x₀ L D W (s + h) v ω) ∂P =
        ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gR ω ∂P := by
      refine setLIntegral_congr_fun hSmeas fun ω hω => ?_
      let yω : J → E := fun v => pos x₀ L W s ω v
      let mω : J → M := fun v => descendantCluster x₀ L D W (s + h) v ω
      have hBeq : B ω = fixedYMeasure (d := d) J yω mω := by
        dsimp only [B, fixedYMeasure, yω, mω]
        exact ancestralTree_eq_sum_of_live (x₀ := x₀) (L := L) (D := D) (W := W) s h ω J hω
      have hBeqA : B ω ∈ A ↔ fixedYMeasure (d := d) J yω mω ∈ A := by rw [hBeq]
      have hKBeq : K (B ω) Bset = K (fixedYMeasure (d := d) J yω mω) Bset := by rw [hBeq]
      dsimp only [gR, gRJ]
      symm
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      by_cases h₁ : fixedYMeasure (d := d) J yω mω ∈ A <;>
        simp [Set.indicator, hBeqA, hKBeq, h₁, yω, mω]
    exact h1.trans (h2.trans (h3.trans (h4.symm.trans h5)))
  have hsum : ∫⁻ ω, gL ω ∂P = ∫⁻ ω, gR ω ∂P := by
    rw [SurvivorMarks.sumSlices hT s gL, SurvivorMarks.sumSlices hT s gR]
    exact tsum_congr hslice
  calc
    (P.map (fun ω : Ω => (B ω, Mf ω))) (A ×ˢ Bset)
        = P {ω : Ω | B ω ∈ A ∧ Mf ω ∈ Bset} := hleft
    _ = ∫⁻ ω, gL ω ∂P := hLint
    _ = ∫⁻ ω, gR ω ∂P := hsum
    _ = ∫⁻ ω in {ω : Ω | B ω ∈ A}, K (B ω) Bset ∂P := hRint.symm
    _ = ((P.map B) ⊗ₘ K) (A ×ˢ Bset) := hright.symm
private noncomputable def forgetMarks :
    Measure (E × M) → Measure E :=
  fun μ => Measure.join (μ.map Prod.snd)
private lemma measurable_forgetMarks :
    Measurable (forgetMarks (d := d)) := by
  have h1 : Measurable fun μ : Measure (E × M) => μ.map (Prod.snd : E × M → M) :=
    Measure.measurable_map _ measurable_snd
  exact Measure.measurable_join.comp h1
private lemma forgetMarks_sum_dirac {ι : Type*} [Countable ι] (t : ι → E × M) :
    forgetMarks (d := d) (Measure.sum fun i => Measure.dirac (t i)) =
      Measure.sum fun i => (t i).2 := by
  unfold forgetMarks
  rw [Measure.map_sum (f := Prod.snd) (m := fun i => Measure.dirac (t i)) measurable_snd.aemeasurable]
  simp_rw [Measure.map_dirac' measurable_snd]
  rw [Measure.join_sum]
  simp only [Measure.join_dirac]
private lemma forgetMarks_zero : forgetMarks (d := d) (0 : Measure (E × M)) = 0 := by
  simp [forgetMarks]
set_option linter.style.haveILetI false in
private lemma clusterStepKernel_eq_map_forgetMarks (h : ℝ≥0) :
    (transformKernel (randomizationKernel (clusterKernel (d := d) h))).map
      (forgetMarks (d := d)) =
      clusterStepKernel (clusterKernel (d := d) h) := by
  classical
  letI hRK : IsMarkovKernel (randomizationKernel (clusterKernel (d := d) h)) := by
    rw [randomizationKernel]
    infer_instance
  refine Kernel.ext fun μ => ?_
  by_cases hvalid : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
  · obtain ⟨ι, hcount, s, hs⟩ :=
      Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hvalid.1 hvalid.2
    letI : Countable ι := hcount
    have hbf : (Measure.sum fun i : ι => Measure.dirac (s i)).IsBoundedlyFinite := by
      rw [hs]
      exact hvalid.1
    have hLHS : ((transformKernel (randomizationKernel (clusterKernel (d := d) h))).map
          (forgetMarks (d := d))) μ =
        Measure.map (forgetMarks (d := d))
          (transformKernel (randomizationKernel (clusterKernel (d := d) h)) μ) := by
      rw [Kernel.map_apply _ (measurable_forgetMarks (d := d))]
    rw [hLHS, ← hs]
    have hTK := (Kallenberg.isTransformKernel_transformKernel
      (randomizationKernel (clusterKernel (d := d) h))).1
    rw [hTK.apply_sum_dirac ι s hbf]
    unfold transformLaw
    have hF : Measurable fun t : ι → E × M => Measure.sum fun i : ι => Measure.dirac (t i) :=
      Kallenberg.Internal.PointProcesses.measurable_sum_dirac
    rw [Measure.map_map (measurable_forgetMarks (d := d)) hF]
    have hforget : (forgetMarks (d := d) ∘ fun t : ι → E × M =>
          Measure.sum fun i : ι => Measure.dirac (t i)) =
        fun t : ι → E × M => Measure.sum fun i : ι => (t i).2 := by
      funext t
      exact forgetMarks_sum_dirac t
    rw [hforget]
    let T2 : (ι → E × M) → (ι → M) := fun t i => (t i).2
    have hT2meas : Measurable T2 :=
      measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
    have hcomp : (fun t : ι → E × M => Measure.sum fun i : ι => (t i).2) =
        (fun χ : ι → M => Measure.sum χ) ∘ T2 := by
      funext t
      rfl
    rw [hcomp, ← Measure.map_map (Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun i => measurable_pi_apply i)) hT2meas]
    have hpi : (Measure.infinitePi fun i : ι =>
          (randomizationKernel (clusterKernel (d := d) h)) (s i)).map T2 =
        Measure.infinitePi fun i : ι => clusterKernel (d := d) h (s i) := by
      have h := Measure.infinitePi_map_pi
        (μ := fun i : ι => (randomizationKernel (clusterKernel (d := d) h)) (s i))
        (f := fun _ : ι => (Prod.snd : E × M → M)) (fun _ => measurable_snd)
      simpa [T2, randomizationKernel_apply, Measure.map_snd_prod] using h
    rw [hpi]
    exact (clusterStepKernel_sum_dirac (clusterKernel (d := d) h) (s := s) hbf).symm
  · have hGZ : transformKernel (randomizationKernel (clusterKernel (d := d) h)) μ =
        Measure.dirac (0 : Measure (E × M)) :=
      (Kallenberg.isTransformKernel_transformKernel
        (randomizationKernel (clusterKernel (d := d) h))).1.eq_dirac_zero μ hvalid
    have hκZ : transformKernel (clusterKernel (d := d) h) μ =
        Measure.dirac (0 : Measure (Measure E)) :=
      (Kallenberg.isTransformKernel_transformKernel (clusterKernel (d := d) h)).1.eq_dirac_zero μ hvalid
    have hjoin0 : Measure.join (0 : Measure (Measure E)) = (0 : Measure E) := by
      simp [Measure.join]
    rw [Kernel.map_apply _ (measurable_forgetMarks (d := d)), hGZ,
      Measure.map_dirac' (measurable_forgetMarks (d := d)), forgetMarks_zero]
    rw [clusterStepKernel, Kernel.map_apply _ Measure.measurable_join, hκZ,
      Measure.map_dirac' Measure.measurable_join, hjoin0]

private lemma forgetMarks_markedSum_eq_branchingTree (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    (fun ω : Ω => forgetMarks (d := d) (markedSum (d := d) x₀ L D W s h ω)) =ᵐ[P]
      fun ω : Ω => branchingTree x₀ L D W (s + h) ω := by
  filter_upwards [branchingTree_eq_sum_descendantCluster_ae (d := d) hT x₀ s h] with ω hω
  dsimp only [markedSum]
  rw [forgetMarks_sum_dirac, hω]
set_option linter.style.haveILetI false in
private lemma hasCondDistrib_branchingTree (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    HasCondDistrib (fun ω : Ω => branchingTree x₀ L D W (s + h) ω)
      (fun ω : Ω => ancestralTree x₀ L D W (s + h) s ω)
      (clusterStepKernel (clusterKernel (d := d) h)) P := by
  have hP : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  haveI hRK : IsMarkovKernel (randomizationKernel (clusterKernel (d := d) h)) := by
    rw [randomizationKernel]
    infer_instance
  haveI hTKmk : IsMarkovKernel
      (transformKernel (randomizationKernel (clusterKernel (d := d) h))) :=
    (Kallenberg.isTransformKernel_transformKernel
      (randomizationKernel (clusterKernel (d := d) h))).1.isMarkovKernel
  have hmarked := hasCondDistrib_markedSum (d := d) hT x₀ s h
  have hcomp := hmarked.comp_left (f := forgetMarks (d := d)) (measurable_forgetMarks (d := d))
  rw [clusterStepKernel_eq_map_forgetMarks (d := d) h] at hcomp
  have hEq := forgetMarks_markedSum_eq_branchingTree (d := d) hT x₀ s h
  have hpair : (fun ω : Ω => (ancestralTree x₀ L D W (s + h) s ω,
        branchingTree x₀ L D W (s + h) ω)) =ᵐ[P]
      fun ω : Ω => (ancestralTree x₀ L D W (s + h) s ω,
        forgetMarks (d := d) (markedSum (d := d) x₀ L D W s h ω)) := by
    filter_upwards [hEq] with ω hω
    simp [hω]
  change HasLaw (fun ω : Ω => (ancestralTree x₀ L D W (s + h) s ω,
      forgetMarks (d := d) (markedSum (d := d) x₀ L D W s h ω)))
      ((P.map (fun ω : Ω => ancestralTree x₀ L D W (s + h) s ω)) ⊗ₘ
        clusterStepKernel (clusterKernel (d := d) h)) P at hcomp
  exact hcomp.congr hpair

end DescendantLawSection

/-- [kallenberg2021], Corollary 13.17 (ii), with the conditioning made explicit: for `t = s + h`,
the process `ξ_t` is almost surely the sum, over the ancestors `v` at time `s`, of the clusters of
the descendants of `v`. Given the ancestral process `ζ_s^t`, these clusters are independent, and the
cluster of an ancestor at `x` has the law `κ x` of a critical, unit rate Brownian branching tree of
age `h` started from `x`, conditioned to survive up to time `h`. The conditioning is necessary,
since every ancestor has a descendant at time `t`. The last assertion is the consequence for the
sum. -/
theorem hasCondDistrib_descendantClusters {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))), IsClusterKernel κ ∧
      (∀ x, κ x = (P[|{ω | 0 < population L D h ω}]).map (branchingTree x L D W h)) ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W (s + h) ω =
        Measure.sum fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s (s + h) ↦ descendantCluster x₀ L D W (s + h) v ω) ∧
      HasCondDistrib (fun ω ↦ Measure.sum fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s (s + h) ↦
          Measure.dirac (branchPosition x₀ (fun u ↦ L u ω) (fun u r ↦ W u r ω) v s, descendantCluster x₀ L D W (s + h) v ω))
        (ancestralTree x₀ L D W (s + h) s) (transformKernel (randomizationKernel κ)) P ∧
      HasCondDistrib (branchingTree x₀ L D W (s + h)) (ancestralTree x₀ L D W (s + h) s) (clusterStepKernel κ) P := by
  refine ⟨clusterKernel (d := d) h, isClusterKernel_clusterKernel (d := d) hT h, ?_, ?_, ?_, ?_⟩
  · intro x
    exact clusterKernel_apply_conditional (d := d) hT x h
  · exact branchingTree_eq_sum_descendantCluster_ae (d := d) hT x₀ s h
  · exact hasCondDistrib_markedSum (d := d) hT x₀ s h
  · exact hasCondDistrib_branchingTree (d := d) hT x₀ s h
end Kallenberg.Internal.ParticleSystems
