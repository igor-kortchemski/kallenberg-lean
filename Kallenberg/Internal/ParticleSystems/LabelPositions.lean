/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.JumpProcess.GenealogyPaths
-- `import all` for the private `measurable_birthTime`, `measurable_treeLife`, `measurable_treeSplit`
import all Kallenberg.Internal.JumpProcess.GenealogyPaths
public import Kallenberg.Internal.Brownian.FutureIncrements
-- `import all` for the private `eval_zero_ae_eq_zero_of_isBrownianVec`
import all Kallenberg.Internal.Brownian.FutureIncrements
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Auxiliary results: Measurable positions and finite populations

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.Brownian

namespace Kallenberg.Internal.ParticleSystems

section LabelPositions

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd

/-- The branching tree as a function of the starting point, the time and the tree with its paths. -/
noncomputable def LabelPositions.X (x : E) (t : ℝ≥0) (z : F) : Measure E :=
  branchingTree x (fun u (_ : Unit) ↦ treeLife z.1 u) (fun u _ ↦ treeSplit z.1 u)
    (fun u r _ ↦ z.2 u r) t ()

/-- The ancestral tree as a function of the starting point, the horizon, the time and the tree with
its paths. -/
noncomputable def LabelPositions.A (x : E) (t s : ℝ≥0) (z : F) : Measure E :=
  ancestralTree x (fun u (_ : Unit) ↦ treeLife z.1 u) (fun u _ ↦ treeSplit z.1 u)
    (fun u r _ ↦ z.2 u r) t s ()

/-- Membership in `aliveAt` is measurable in the time and the tree. -/
theorem LabelPositions.member (u : U) :
    MeasurableSet {z : ℝ≥0 × Tree | u ∈ aliveAt (treeLife z.2) (treeSplit z.2) z.1} := by
  have hpref : MeasurableSet {z : ℝ≥0 × Tree | ∀ k < u.length, treeSplit z.2 (u.take k) = true} := by
    have h : {z : ℝ≥0 × Tree | ∀ k < u.length, treeSplit z.2 (u.take k) = true} =
        ⋂ k ∈ Finset.range u.length, {z : ℝ≥0 × Tree | treeSplit z.2 (u.take k) = true} := by
      ext z; simp [Finset.mem_range]
    rw [h]
    exact Finset.measurableSet_biInter _ fun k _ ↦
      (measurableSet_singleton true).preimage ((measurable_treeSplit (u.take k)).comp measurable_snd)
  have hτ : Measurable fun z : ℝ≥0 × Tree ↦ (z.1 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst
  have hbirth : MeasurableSet {z : ℝ≥0 × Tree | birthTime (treeLife z.2) u ≤ (z.1 : ℝ)} :=
    measurableSet_le ((measurable_birthTime u).comp measurable_snd) hτ
  have hdeath : MeasurableSet {z : ℝ≥0 × Tree | (z.1 : ℝ) < birthTime (treeLife z.2) u + treeLife z.2 u} :=
    measurableSet_lt hτ
      (((measurable_birthTime u).comp measurable_snd).add ((measurable_treeLife u).comp measurable_snd))
  have hset : {z : ℝ≥0 × Tree | u ∈ aliveAt (treeLife z.2) (treeSplit z.2) z.1} =
      {z : ℝ≥0 × Tree | ∀ k < u.length, treeSplit z.2 (u.take k) = true} ∩
        {z : ℝ≥0 × Tree | birthTime (treeLife z.2) u ≤ (z.1 : ℝ)} ∩
        {z : ℝ≥0 × Tree | (z.1 : ℝ) < birthTime (treeLife z.2) u + treeLife z.2 u} := by
    ext z; simp [aliveAt, and_assoc]
  rw [hset]
  exact (hpref.inter hbirth).inter hdeath

/-- The coefficient of a moving Dirac mass on a fixed measurable set is measurable. -/
private theorem measurable_dirac_apply {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {B : Set S} (hB : MeasurableSet B) {f : α → S} (hf : Measurable f) :
    Measurable fun a : α ↦ (Measure.dirac (f a)) B := by
  classical
  have hpre : MeasurableSet {a : α | f a ∈ B} := hB.preimage hf
  have h := (measurable_const : Measurable fun _ : α ↦ (1 : ℝ≥0∞)).indicator hpre
  convert h using 1
  funext a
  rw [Measure.dirac_apply' _ hB]
  simp [Set.indicator]

/-- The position of a fixed individual is jointly measurable in its starting point, time, tree and
paths. -/
private theorem measurable_branchPosition (u : U) :
    Measurable fun p : E × ℝ≥0 × F ↦
      branchPosition p.1 (treeLife p.2.2.1) (fun v r ↦ p.2.2.2 v r) u p.2.1 := by
  unfold branchPosition
  have hterm : ∀ k ∈ Finset.range u.length,
      Measurable fun p : E × ℝ≥0 × F ↦
        (p.2.2.2 (u.take k)) (treeLife p.2.2.1 (u.take k)).toNNReal := by
    intro k _
    have hlife : Measurable fun p : E × ℝ≥0 × F ↦ treeLife p.2.2.1 (u.take k) :=
      (measurable_treeLife (u.take k)).comp (by measurability)
    have htime : Measurable fun p : E × ℝ≥0 × F ↦ (treeLife p.2.2.1 (u.take k)).toNNReal :=
      measurable_real_toNNReal.comp hlife
    have hpath : Measurable fun p : E × ℝ≥0 × F ↦ p.2.2.2 (u.take k) :=
      (measurable_pi_apply (u.take k)).comp (by measurability)
    exact ContinuousEval.continuous_eval.measurable.comp (hpath.prodMk htime)
  have hsum : Measurable fun p : E × ℝ≥0 × F ↦
      ∑ k ∈ Finset.range u.length,
        (p.2.2.2 (u.take k)) (treeLife p.2.2.1 (u.take k)).toNNReal :=
    Finset.measurable_sum _ hterm
  have hτ : Measurable fun p : E × ℝ≥0 × F ↦ (p.2.1 : ℝ) :=
    measurable_coe_nnreal_real.comp (by measurability)
  have hbt : Measurable fun p : E × ℝ≥0 × F ↦ birthTime (treeLife p.2.2.1) u :=
    (measurable_birthTime u).comp (by measurability)
  have htime : Measurable fun p : E × ℝ≥0 × F ↦
      ((p.2.1 : ℝ) - birthTime (treeLife p.2.2.1) u).toNNReal :=
    measurable_real_toNNReal.comp (hτ.sub hbt)
  have hpath : Measurable fun p : E × ℝ≥0 × F ↦ p.2.2.2 u :=
    (measurable_pi_apply u).comp (by measurability)
  have hlast : Measurable fun p : E × ℝ≥0 × F ↦
      (p.2.2.2 u) ((p.2.1 : ℝ) - birthTime (treeLife p.2.2.1) u).toNNReal :=
    ContinuousEval.continuous_eval.measurable.comp (hpath.prodMk htime)
  exact (measurable_fst.add hsum).add hlast

/-- The branching tree is jointly measurable in the starting point, time, tree and paths. -/
theorem LabelPositions.measurable_branchingTree :
    Measurable fun p : E × ℝ≥0 × F ↦ LabelPositions.X p.1 p.2.1 p.2.2 := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hce : ∀ p : E × ℝ≥0 × F, (LabelPositions.X p.1 p.2.1 p.2.2) B =
      ∑' v : U, if v ∈ aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.1) (fun w r ↦ p.2.2.2 w r) v p.2.1)) B
        else 0 := by
    intro p
    rw [LabelPositions.X, branchingTree, Measure.sum_apply _ hB]
    rw [tsum_subtype (s := aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1)
      (f := fun v : U ↦
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.1) (fun w r ↦ p.2.2.2 w r) v p.2.1)) B)]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1 <;>
      simp [Set.indicator, hv]
  have hterms : ∀ v : U, Measurable fun p : E × ℝ≥0 × F ↦
      if v ∈ aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.1) (fun w r ↦ p.2.2.2 w r) v p.2.1)) B
        else 0 := by
    intro v
    have hm : Measurable fun p : E × ℝ≥0 × F ↦ (p.2.1, p.2.2.1) := by measurability
    have hmem : MeasurableSet {p : E × ℝ≥0 × F |
        v ∈ aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1} :=
      hm (LabelPositions.member v)
    have hdirac : Measurable fun p : E × ℝ≥0 × F ↦
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.1) (fun w r ↦ p.2.2.2 w r) v p.2.1)) B :=
      measurable_dirac_apply hB (measurable_branchPosition v)
    exact Measurable.ite hmem hdirac measurable_const
  have hmeas : Measurable fun p : E × ℝ≥0 × F ↦
      ∑' v : U, if v ∈ aliveAt (treeLife p.2.2.1) (treeSplit p.2.2.1) p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.1) (fun w r ↦ p.2.2.2 w r) v p.2.1)) B
        else 0 :=
    Measurable.tsum (fun v ↦ hterms v)
  simpa only [hce] using hmeas

/-- The ancestral tree is jointly measurable in the starting point, horizon, time, tree and paths.
-/
theorem LabelPositions.measurable_ancestralTree :
    Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦ LabelPositions.A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hce : ∀ p : E × ℝ≥0 × ℝ≥0 × F, (LabelPositions.A p.1 p.2.1 p.2.2.1 p.2.2.2) B =
      ∑' v : U, if v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1)) B
        else 0 := by
    intro p
    rw [LabelPositions.A, ancestralTree, Measure.sum_apply _ hB]
    rw [tsum_subtype (s := ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1)
      (f := fun v : U ↦
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1)) B)]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1 <;>
      simp [Set.indicator, hv]
  have hanc : ∀ v : U, MeasurableSet {p : E × ℝ≥0 × ℝ≥0 × F |
      v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1} := by
    intro v
    have hset : {p : E × ℝ≥0 × ℝ≥0 × F |
        v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1} =
        {p : E × ℝ≥0 × ℝ≥0 × F |
          v ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 ∧
          ∃ w : U, w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w} := by
      ext p
      simp [ancestorsAt]
    rw [hset]
    refine MeasurableSet.inter ?_ ?_
    · have hm : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦ (p.2.2.1, p.2.2.2.1) := by measurability
      exact hm (LabelPositions.member v)
    · have hunion : MeasurableSet (⋃ w : U, {p : E × ℝ≥0 × ℝ≥0 × F |
          w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w}) := by
        refine MeasurableSet.iUnion fun w ↦ ?_
        by_cases hvw : v <+: w
        · have hw : {p : E × ℝ≥0 × ℝ≥0 × F |
              w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w} =
              {p : E × ℝ≥0 × ℝ≥0 × F |
                w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1} := by
            ext p; simp [hvw]
          rw [hw]
          have hm : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦ (p.2.1, p.2.2.2.1) := by measurability
          exact hm (LabelPositions.member w)
        · have hw : {p : E × ℝ≥0 × ℝ≥0 × F |
              w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w} = ∅ := by
            ext p; simp [hvw]
          rw [hw]
          exact MeasurableSet.empty
      have hsetU : {p : E × ℝ≥0 × ℝ≥0 × F |
          ∃ w : U, w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w} =
          ⋃ w : U, {p : E × ℝ≥0 × ℝ≥0 × F |
            w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w} := by
        ext p; simp
      change MeasurableSet {p : E × ℝ≥0 × ℝ≥0 × F |
        ∃ w : U, w ∈ aliveAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.1 ∧ v <+: w}
      rw [hsetU]
      exact hunion
  have hterms : ∀ v : U, Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦
      if v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1)) B
        else 0 := by
    intro v
    have hdirac : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1)) B := by
      have hm : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F => (p.1, p.2.2.1, p.2.2.2) := by measurability
      have hbranch : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦
          branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1 :=
        (measurable_branchPosition v).comp hm
      exact measurable_dirac_apply hB hbranch
    exact Measurable.ite (hanc v) hdirac measurable_const
  have hmeas : Measurable fun p : E × ℝ≥0 × ℝ≥0 × F ↦
      ∑' v : U, if v ∈ ancestorsAt (treeLife p.2.2.2.1) (treeSplit p.2.2.2.1) p.2.2.1 p.2.1 then
        (Measure.dirac (branchPosition p.1 (treeLife p.2.2.2.1) (fun w r ↦ p.2.2.2.2 w r) v p.2.2.1)) B
        else 0 :=
    Measurable.tsum (fun v ↦ hterms v)
  simpa only [hce] using hmeas

/-- The descendant cluster of a fixed label is measurable. -/
theorem LabelPositions.measurable_descendantCluster {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsBrownianBranching L D W P) (x : E) (t : ℝ≥0) (v : U) :
    Measurable (descendantCluster x L D W t v) := by
  classical
  let T : Ω → Tree := fun ω u ↦ (L u ω, D u ω)
  let w : Ω → Wd := fun ω u ↦ ⟨fun r ↦ W u r ω, h.isBrownianMotionFamily.continuous u ω⟩
  have hT : Measurable T := by
    refine measurable_pi_iff.2 fun u ↦ ?_
    exact (h.isCriticalSplitting.measurable_life u).prodMk (h.isCriticalSplitting.measurable_split u)
  have hw : Measurable w := by
    refine measurable_pi_iff.2 fun u ↦ ?_
    exact ContinuousMap.measurable_iff_eval.2 fun r ↦ h.isBrownianMotionFamily.measurable u r
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hce : ∀ ω : Ω, (descendantCluster x L D W t v ω) B =
      ∑' v' : U, if v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v' then
        (Measure.dirac (branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)) B
        else 0 := by
    intro ω
    rw [descendantCluster, Measure.sum_apply _ hB]
    rw [tsum_subtype (s := {v' : U | v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v'})
      (f := fun v' : U ↦
        (Measure.dirac (branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)) B)]
    refine tsum_congr fun v' ↦ ?_
    by_cases hv' : v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v' <;>
      simp [Set.indicator, hv']
  have hterms : ∀ v' : U, Measurable fun ω : Ω ↦
      if v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v' then
        (Measure.dirac (branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)) B
        else 0 := by
    intro v'
    have hmem : MeasurableSet {ω : Ω |
        v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v'} := by
      by_cases hvv' : v <+: v'
      · have hset : {ω : Ω |
            v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v'} =
            {ω : Ω | v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t} := by
          ext ω; simp [hvv']
        rw [hset]
        have ht : Measurable fun _ : Ω ↦ t := measurable_const
        exact (LabelPositions.member v').preimage (ht.prodMk hT)
      · have hset : {ω : Ω |
            v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v'} = ∅ := by
          ext ω; simp [hvv']
        rw [hset]
        exact MeasurableSet.empty
    have hbranch : Measurable fun ω : Ω ↦
        branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t := by
      have hx : Measurable fun _ : Ω ↦ x := measurable_const
      have ht : Measurable fun _ : Ω ↦ t := measurable_const
      have hpair : Measurable fun ω : Ω ↦ (T ω, w ω) := hT.prodMk hw
      have hm : Measurable fun ω : Ω ↦ (x, t, (T ω, w ω)) := hx.prodMk (ht.prodMk hpair)
      exact (measurable_branchPosition v').comp hm
    have hdirac : Measurable fun ω : Ω ↦
        (Measure.dirac (branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)) B :=
      measurable_dirac_apply hB hbranch
    exact Measurable.ite hmem hdirac measurable_const
  have hmeas : Measurable fun ω : Ω ↦
      ∑' v' : U, if v' ∈ aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t ∧ v <+: v' then
        (Measure.dirac (branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) v' t)) B
        else 0 :=
    Measurable.tsum (fun v' ↦ hterms v')
  simpa only [hce] using hmeas

/-- The properties of a sum of Dirac masses indexed by a finite set of words. -/
private theorem sum_dirac_props {S : Type*} [MeasurableSpace S] [Bornology S]
    (s : Set U) (hs : s.Finite) (f : s → S) :
    (Measure.sum fun i : s ↦ Measure.dirac (f i)).IsBoundedlyFinite ∧
      (Measure.sum fun i : s ↦ Measure.dirac (f i)).IsPointMeasure ∧
      (Measure.sum fun i : s ↦ Measure.dirac (f i)) Set.univ = (s.ncard : ℝ≥0∞) := by
  let : Fintype s := hs.fintype
  have hcard : (Fintype.card s : ℝ≥0∞) = (s.ncard : ℝ≥0∞) := by
    have h1 : Fintype.card s = s.ncard := by
      rw [← Set.Finite.card_toFinset hs, Set.ncard_eq_toFinset_card s hs]
    exact_mod_cast h1
  have hbf : (Measure.sum fun i : s ↦ Measure.dirac (f i)).IsBoundedlyFinite := by
    refine ⟨fun B _ ↦ ?_⟩
    have hle : (Measure.sum fun i : s ↦ Measure.dirac (f i)) B ≤
        (Measure.sum fun i : s ↦ Measure.dirac (f i)) Set.univ := measure_mono (Set.subset_univ B)
    have htop : (Measure.sum fun i : s ↦ Measure.dirac (f i)) Set.univ = (Fintype.card s : ℝ≥0∞) := by
      rw [Measure.sum_fintype, Measure.finsetSum_apply]
      simp
    rw [htop, hcard] at hle
    exact hle.trans_lt (by simp)
  refine ⟨hbf, ?_, ?_⟩
  · exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac f hbf
  · rw [Measure.sum_fintype, Measure.finsetSum_apply]
    simp

/-- The branching tree at a finite population has the point-measure properties and total mass
`population`. -/
private theorem branchingTree_props_of_finite {Ω : Type*} {x : E}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} {τ : ℝ≥0}
    (hfin : (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) τ).Finite) :
    (branchingTree x L D W τ ω).IsBoundedlyFinite ∧
      (branchingTree x L D W τ ω).IsPointMeasure ∧
      branchingTree x L D W τ ω Set.univ = (population L D τ ω : ℝ≥0∞) := by
  simpa [branchingTree, population] using
    sum_dirac_props (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) τ) hfin
      (fun v : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) τ ↦
        branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) (v : U) τ)

/-- The ancestral tree at a finite population has the point-measure properties and total mass
`ancestorCount`. -/
private theorem ancestralTree_props_of_finite {Ω : Type*} {x : E}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} {τ : ℝ≥0} {s : ℝ≥0}
    (hfin : (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) s).Finite) :
    (ancestralTree x L D W τ s ω).IsBoundedlyFinite ∧
      (ancestralTree x L D W τ s ω).IsPointMeasure ∧
      ancestralTree x L D W τ s ω Set.univ = (ancestorCount L D τ s ω : ℝ≥0∞) := by
  have hfin' : (ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s τ).Finite :=
    hfin.subset (fun u hu ↦ hu.1)
  simpa [ancestralTree, ancestorCount] using
    sum_dirac_props (ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s τ) hfin'
      (fun v : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s τ ↦
        branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) (v : U) s)

/-- The branching tree at time zero is the Dirac mass at the root when the first life is positive
and the root starts at zero. -/
private theorem branchingTree_zero_of_pos_of_eval_zero {Ω : Type*} {x : E}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hpos : ∀ u, 0 < L u ω) (hW0 : W [] 0 ω = 0) :
    branchingTree x L D W 0 ω = Measure.dirac x := by
  classical
  have hsub : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) 0 = {[]} := by
    have h0 := aliveAt_zero (T := fun u ↦ (L u ω, D u ω)) (by simpa [treeLife] using hpos)
    have hAlive : aliveAt (treeLife (fun u ↦ (L u ω, D u ω)))
        (treeSplit (fun u ↦ (L u ω, D u ω))) 0 =
        aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) 0 := rfl
    rw [hAlive] at h0
    exact h0
  let v0 : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) 0 := ⟨[], by rw [hsub]; simp⟩
  refine Measure.ext fun B hB ↦ ?_
  rw [branchingTree, Measure.sum_apply _ hB]
  have hterm : ∀ v : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) 0, v = v0 := by
    intro v
    apply Subtype.ext
    have hv : (v : U) ∈ ({[]} : Set U) := (Set.ext_iff.mp hsub (v : U)).mp v.2
    simpa using Set.mem_singleton_iff.mp hv
  rw [tsum_eq_single v0 (fun v hv ↦ absurd (hterm v) hv)]
  have hpos' : branchPosition x (fun u ↦ L u ω) (fun u r ↦ W u r ω) [] 0 = x := by
    simp [branchPosition, birthTime_nil, hW0]
  rw [show (v0 : U) = [] from rfl, hpos']

/-- At equal times, the ancestral tree is the branching tree. -/
private theorem ancestralTree_self {Ω : Type*} {x : E}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (t : ℝ≥0) :
    ancestralTree x L D W t t = branchingTree x L D W t := by
  funext ω
  have hsub : ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) t t =
      aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t := by
    ext u
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, u, h, List.prefix_refl u⟩⟩
  rw [ancestralTree, branchingTree, hsub]

end LabelPositions

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd

/-- Check of `branchingTree` and `ancestralTree`: these are point processes; almost surely their
sizes are the population `X_t` and the number `Z_s^t` of ancestors; the tree starts from one
particle at `x₀`; and for `s = t` the ancestors are the population. -/
theorem isPointProcess_branchingTree (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) :
    IsPointProcess (branchingTree x₀ L D W t) P ∧ IsPointProcess (ancestralTree x₀ L D W t s) P ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W t ω Set.univ = population L D t ω) ∧ (∀ᵐ ω ∂P, ancestralTree x₀ L D W t s ω Set.univ = ancestorCount L D t s ω) ∧
      (∀ᵐ ω ∂P, branchingTree x₀ L D W 0 ω = Measure.dirac x₀) ∧ ancestralTree x₀ L D W t t = branchingTree x₀ L D W t := by
  classical
  have : IsProbabilityMeasure P := hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let T : Ω → Tree := fun ω u ↦ (L u ω, D u ω)
  let w : Ω → Wd := fun ω u ↦ ⟨fun r ↦ W u r ω, hT.isBrownianMotionFamily.continuous u ω⟩
  have hTmeas : Measurable T := by
    refine measurable_pi_iff.2 fun u ↦ ?_
    exact (hT.isCriticalSplitting.measurable_life u).prodMk (hT.isCriticalSplitting.measurable_split u)
  have hwmeas : Measurable w := by
    refine measurable_pi_iff.2 fun u ↦ ?_
    exact ContinuousMap.measurable_iff_eval.2 fun r ↦ hT.isBrownianMotionFamily.measurable u r
  have hpair : Measurable fun ω : Ω ↦ (T ω, w ω) := hTmeas.prodMk hwmeas
  have hlaw : HasLaw T treeLaw P := hasLaw_tree (h := hT.isCriticalSplitting)
  have hae_pos : ∀ᵐ ω ∂P, ∀ u, 0 < L u ω := by
    have h := ae_of_ae_map hlaw.aemeasurable (p := fun T : Tree ↦ ∀ u, 0 < treeLife T u)
      (by rw [hlaw.map_eq]; exact ae_treeLife_pos)
    filter_upwards [h] with ω hω
    simpa [T, treeLife] using hω
  have hae_born : ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (bornBy (T ω) τ).Finite := by
    have h := ae_of_ae_map hlaw.aemeasurable
      (p := fun T : Tree ↦ ∀ τ : ℝ≥0, (bornBy T τ).Finite) (by
        rw [hlaw.map_eq]
        filter_upwards [ae_finite_born] with T hT
        intro τ
        simpa [bornBy] using hT τ)
    exact h
  have hae_alive_t : ∀ᵐ ω ∂P, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).Finite := by
    filter_upwards [hae_born] with ω hω
    change (aliveAt (treeLife (T ω)) (treeSplit (T ω)) t).Finite
    exact aliveAt_finite hω t
  have hae_alive_s : ∀ᵐ ω ∂P, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) s).Finite := by
    filter_upwards [hae_born] with ω hω
    change (aliveAt (treeLife (T ω)) (treeSplit (T ω)) s).Finite
    exact aliveAt_finite hω s
  have hXmeas : Measurable fun ω : Ω ↦ branchingTree x₀ L D W t ω := by
    have hx : Measurable fun _ : Ω ↦ x₀ := measurable_const
    have ht : Measurable fun _ : Ω ↦ t := measurable_const
    have hm : Measurable fun ω : Ω ↦ (x₀, t, (T ω, w ω)) := hx.prodMk (ht.prodMk hpair)
    have hXeq : (fun ω : Ω ↦ LabelPositions.X x₀ t (T ω, w ω)) =
        fun ω : Ω ↦ branchingTree x₀ L D W t ω := by
      funext ω
      rfl
    simpa [Function.comp_def, hXeq] using (LabelPositions.measurable_branchingTree (d := d)).comp hm
  have hAmeas : Measurable fun ω : Ω ↦ ancestralTree x₀ L D W t s ω := by
    have hx : Measurable fun _ : Ω ↦ x₀ := measurable_const
    have ht : Measurable fun _ : Ω ↦ t := measurable_const
    have hs : Measurable fun _ : Ω ↦ s := measurable_const
    have hm : Measurable fun ω : Ω ↦ (x₀, t, s, (T ω, w ω)) :=
      hx.prodMk (ht.prodMk (hs.prodMk hpair))
    have hAeq : (fun ω : Ω ↦ LabelPositions.A x₀ t s (T ω, w ω)) =
        fun ω : Ω ↦ ancestralTree x₀ L D W t s ω := by
      funext ω
      rfl
    simpa [Function.comp_def, hAeq] using (LabelPositions.measurable_ancestralTree (d := d)).comp hm
  have hae_X : ∀ᵐ ω ∂P, (branchingTree x₀ L D W t ω).IsBoundedlyFinite ∧
      (branchingTree x₀ L D W t ω).IsPointMeasure ∧
      branchingTree x₀ L D W t ω Set.univ = (population L D t ω : ℝ≥0∞) := by
    filter_upwards [hae_alive_t] with ω hω
    exact branchingTree_props_of_finite (x := x₀) (L := L) (D := D) (W := W) (ω := ω) (τ := t) hω
  have hae_A : ∀ᵐ ω ∂P, (ancestralTree x₀ L D W t s ω).IsBoundedlyFinite ∧
      (ancestralTree x₀ L D W t s ω).IsPointMeasure ∧
      ancestralTree x₀ L D W t s ω Set.univ = (ancestorCount L D t s ω : ℝ≥0∞) := by
    filter_upwards [hae_alive_s] with ω hω
    exact ancestralTree_props_of_finite (x := x₀) (L := L) (D := D) (W := W) (ω := ω) (τ := t) (s := s) hω
  have hW0 : ∀ᵐ ω ∂P, W [] 0 ω = 0 :=
    eval_zero_ae_eq_zero_of_isBrownianVec (hT.isBrownianMotionFamily.isBrownianVec [])
  have hzero : ∀ᵐ ω ∂P, branchingTree x₀ L D W 0 ω = Measure.dirac x₀ := by
    filter_upwards [hae_pos, hW0] with ω hpos hW0
    exact branchingTree_zero_of_pos_of_eval_zero (x := x₀) (L := L) (D := D) (W := W) (ω := ω) hpos hW0
  have hself : ancestralTree x₀ L D W t t = branchingTree x₀ L D W t :=
    ancestralTree_self (x := x₀) (L := L) (D := D) (W := W) t
  have hprocX : IsPointProcess (branchingTree x₀ L D W t) P :=
    ⟨⟨hXmeas, hae_X.mono fun _ h ↦ h.1⟩, hae_X.mono fun _ h ↦ h.2.1⟩
  have hprocA : IsPointProcess (ancestralTree x₀ L D W t s) P :=
    ⟨⟨hAmeas, hae_A.mono fun _ h ↦ h.1⟩, hae_A.mono fun _ h ↦ h.2.1⟩
  exact ⟨hprocX, hprocA, hae_X.mono fun _ h ↦ h.2.2, hae_A.mono fun _ h ↦ h.2.2, hzero, hself⟩

end Target

end Kallenberg.Internal.ParticleSystems
