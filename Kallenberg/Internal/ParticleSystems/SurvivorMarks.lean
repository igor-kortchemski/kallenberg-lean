/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.LivingForest
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
public import Kallenberg.Internal.ParticleSystems.LabelPositions
import Kallenberg.Internal.JumpProcess.GenealogyPopulation
import Kallenberg.Internal.JumpProcess.GenealogyPaths
import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
import Kallenberg.Internal.JumpProcess.GenealogyMarkov
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.PointProcesses.DefinitionChecks
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Conditional thinning at the cut

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems
open Kallenberg.Internal.ParticleSystems.BrownianCuts Kallenberg.Internal.ParticleSystems.LabelPositions
open Kallenberg.Internal.ParticleSystems.LivingForest

namespace Kallenberg.Internal.ParticleSystems

section SurvivorMarksSection

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure (EuclideanSpace ℝ (Fin d))
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd

local instance survivorMarksIsProbabilityMeasureH (n : ℕ) : IsProbabilityMeasure (BrownianCuts.H n) :=
  BrownianCuts.prob n

private lemma encard_univ_subtype {α : Type*} (s : Set α) :
    (Set.univ : Set {v // v ∈ s}).encard = s.encard := by
  rw [Set.encard, Set.encard]
  exact ENat.card_congr (Equiv.Set.univ {v // v ∈ s})

private lemma X_univ_eq_treePop_of_finite (x : E) (h : ℝ≥0) (z : F)
    (hfin : (aliveAt (treeLife z.1) (treeSplit z.1) h).Finite) :
    LabelPositions.X x h z Set.univ = (treePop z.1 h : ENNReal) := by
  classical
  rw [LabelPositions.X, branchingTree,
    Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard _ MeasurableSet.univ]
  change (↑(Set.univ : Set {v // v ∈ aliveAt (treeLife z.1) (treeSplit z.1) h}).encard : ENNReal) =
    (treePop z.1 h : ENNReal)
  rw [encard_univ_subtype, ← hfin.cast_ncard_eq]
  simp [treePop]

/-- The probability that a critical, unit rate binary splitting process started from one individual
survives up to time `h` is `(1 + h)⁻¹`. -/
theorem SurvivorMarks.survival (x : E) (h : ℝ≥0) :
    BrownianCuts.H d {z | 0 < LabelPositions.X x h z Set.univ} =
      ENNReal.ofReal (1 + (h : ℝ))⁻¹ := by
  classical
  have hfin_all : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite := by
    filter_upwards [ae_finite_born] with T hT t
    exact aliveAt_finite hT t
  have hfin : ∀ᵐ T ∂treeLaw, (aliveAt (treeLife T) (treeSplit T) h).Finite :=
    hfin_all.mono fun T hT => hT h
  have hfin_prod : ∀ᵐ z ∂BrownianCuts.H d,
      (aliveAt (treeLife z.1) (treeSplit z.1) h).Finite :=
    Measure.quasiMeasurePreserving_fst.ae hfin
  have hEq : {z : F | 0 < LabelPositions.X x h z Set.univ} =ᵐ[BrownianCuts.H d]
      Prod.fst ⁻¹' {T : Tree | 0 < treePop T h} := by
    have hmem : ∀ᵐ z ∂BrownianCuts.H d,
        (z ∈ {z : F | 0 < LabelPositions.X x h z Set.univ} ↔
          z ∈ Prod.fst ⁻¹' {T : Tree | 0 < treePop T h}) := by
      filter_upwards [hfin_prod] with z hz
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, X_univ_eq_treePop_of_finite x h z hz]
      rw [← ENNReal.coe_natCast (treePop z.1 h), ENNReal.coe_pos]
      simp
    rw [ae_eq_set]
    have hnull : BrownianCuts.H d {z : F | ¬ (z ∈ {z : F | 0 < LabelPositions.X x h z Set.univ} ↔
        z ∈ Prod.fst ⁻¹' {T : Tree | 0 < treePop T h})} = 0 := ae_iff.mp hmem
    constructor
    · refine measure_mono_null ?_ hnull
      intro z hz
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage] at hz ⊢
      tauto
    · refine measure_mono_null ?_ hnull
      intro z hz
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage] at hz ⊢
      tauto
  rw [measure_congr hEq]
  have hpre : Prod.fst ⁻¹' ({T : Tree | 0 < treePop T h} : Set Tree) =
      ({T : Tree | 0 < treePop T h} : Set Tree) ×ˢ (Set.univ : Set Wd) := by
    ext z; simp
  rw [hpre]
  have : IsProbabilityMeasure (MotionInputs.β d) := (MotionInputs.brown d).1
  change (treeLaw.prod (Measure.infinitePi fun _ : U => MotionInputs.β d))
    ({T : Tree | 0 < treePop T h} ×ˢ Set.univ) = ENNReal.ofReal (1 + (h : ℝ))⁻¹
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact treeLaw_treePop_pos hfin_all h

private lemma measurableSet_live_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (ht : IsBrownianBranching L D W P) (s : ℝ≥0) (J : Finset (List Bool)) :
    MeasurableSet {ω : Ω | live L D s ω = ↑J} := by
  let Tof : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hTmeas : Measurable Tof := by
    refine measurable_pi_iff.2 fun u => ?_
    exact (ht.isCriticalSplitting.measurable_life u).prodMk
      (ht.isCriticalSplitting.measurable_split u)
  have hpre : {ω : Ω | live L D s ω = ↑J} = Tof ⁻¹'
      {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑J} := by
    ext ω; rfl
  rw [hpre]
  exact hTmeas (treePast_le s _ (measurableSet_treePast_aliveAt_eq le_rfl J))

/-- The slices where the living labels at time `s` are finite form a measurable disjoint countable
partition of the probability space almost surely. -/
theorem SurvivorMarks.sumSlices {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (ht : IsBrownianBranching L D W P) (s : ℝ≥0) (g : Ω → ℝ≥0∞) :
    (∫⁻ ω, g ω ∂P) = ∑' J : Finset (List Bool),
      ∫⁻ ω in {ω | live L D s ω = ↑J}, g ω ∂P := by
  classical
  have hPprob : IsProbabilityMeasure P :=
    ht.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let Tof : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hSmeas : ∀ J : Finset (List Bool),
      MeasurableSet {ω : Ω | live L D s ω = ↑J} :=
    fun J => measurableSet_live_eq ht s J
  have hdisj : Pairwise (Function.onFun Disjoint fun J : Finset (List Bool) => {ω : Ω | live L D s ω = ↑J}) := by
    intro J₁ J₂ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact hne (by
      have : (J₁ : Set (List Bool)) = (J₂ : Set (List Bool)) := by rw [← h1, ← h2]
      exact Finset.coe_injective this)
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ J : Finset (List Bool), {ω : Ω | live L D s ω = ↑J} := by
    have hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
        (aliveAt (treeLife T) (treeSplit T) t).Finite := by
      filter_upwards [ae_finite_born] with T hT t
      exact aliveAt_finite hT t
    have hfinP : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (aliveAt (treeLife (Tof ω)) (treeSplit (Tof ω)) t).Finite :=
      ae_of_ae_treeLaw ht.isCriticalSplitting hfin
    filter_upwards [hfinP] with ω hω
    obtain ⟨J, hJ⟩ := (hω s).exists_finset_coe
    exact Set.mem_iUnion.2 ⟨J, by
      change live L D s ω = ↑J
      rw [live]
      exact hJ.symm⟩
  have hrestrict : P.restrict (⋃ J : Finset (List Bool), {ω : Ω | live L D s ω = ↑J}) = P :=
    Measure.restrict_eq_self_of_ae_mem hcover
  calc
    (∫⁻ ω, g ω ∂P) =
        ∫⁻ ω in (⋃ J : Finset (List Bool), {ω : Ω | live L D s ω = ↑J}), g ω ∂P := by
      rw [hrestrict]
    _ = ∑' J : Finset (List Bool), ∫⁻ ω in {ω | live L D s ω = ↑J}, g ω ∂P :=
      lintegral_iUnion hSmeas hdisj g

private lemma descendantCluster_pos_iff {Ω : Type*}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (x₀ : E) (t : ℝ≥0) (v : List Bool) (ω : Ω) :
    0 < descendantCluster x₀ L D W t v ω Set.univ ↔
      ∃ v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t, v <+: v' := by
  rw [descendantCluster, Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard _ MeasurableSet.univ]
  change 0 < (↑(Set.univ : Set {v' // v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t ∧ v <+: v'}).encard : ENNReal) ↔
    ∃ v' ∈ aliveAt (fun u => L u ω) (fun u => D u ω) t, v <+: v'
  rw [pos_iff_ne_zero, ne_eq, ENat.toENNReal_eq_zero, Set.encard_eq_zero,
    Set.univ_eq_empty_iff, not_isEmpty_iff]
  constructor
  · rintro ⟨⟨v', hv', hpref⟩⟩
    exact ⟨v', hv', hpref⟩
  · rintro ⟨v', hv', hpref⟩
    exact ⟨⟨v', hv', hpref⟩⟩

private lemma tsum_subtype_eq_finset_indicator {ι : Type*} {J : Finset ι} {S : Set ι} {P : ι → Prop}
    [DecidablePred P] (hS : ∀ v : ι, v ∈ S ↔ v ∈ ↑J ∧ P v) (g : ι → ENNReal) :
    (∑' v : S, g v) = ∑' v : J, (if P v then (1 : ENNReal) else 0) * g v := by
  classical
  have h1 : (∑' v : S, g v) = ∑' v : ι, S.indicator g v := tsum_subtype S g
  have h2 : (∑' v : ι, S.indicator g v) =
      ∑' v : ι, (if v ∈ ↑J ∧ P v then g v else 0) := by
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ S
    · have hv' := (hS v).1 hv
      simp [Set.indicator, hv, hv']
    · have hv' : ¬ (v ∈ ↑J ∧ P v) := fun h => hv ((hS v).2 h)
      simp [Set.indicator, hv, hv']
  have h3 : (∑' v : ι, (if v ∈ ↑J ∧ P v then g v else 0)) =
      ∑ v ∈ J, (if v ∈ ↑J ∧ P v then g v else 0) := by
    refine tsum_eq_sum (L := SummationFilter.unconditional ι) (s := J)
      (f := fun v : ι => if v ∈ ↑J ∧ P v then g v else 0) ?_
    intro v hv
    have hnot : v ∉ (↑J : Set ι) := by simpa using hv
    exact ite_eq_right fun h => hnot h.1
  have h4 : (∑' v : J, (if P v then (1 : ENNReal) else 0) * g v) =
      ∑ v ∈ J, (if P v then (1 : ENNReal) else 0) * g v := by
    exact Finset.tsum_subtype J (fun v => (if P v then (1 : ENNReal) else 0) * g v)
  rw [h1, h2, h3, h4]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases hP : P v <;> simp [hv, hP]

private lemma measure_sum_subtype_eq_finset {α : Type*} [MeasurableSpace α] {ι : Type*}
    {J : Finset ι} {s : Set ι} (hs : s = ↑J) (f : ι → α) (B : Set α) :
    (∑' v : s, (Measure.dirac (f v) : Measure α) B) = ∑' v : J, (Measure.dirac (f v) : Measure α) B := by
  let g : ι → ENNReal := fun v => (Measure.dirac (f v) : Measure α) B
  change (∑' v : s, g v) = ∑' v : J, g v
  have hts : (∑' v : s, g v) = ∑' v : ι, s.indicator g v := tsum_subtype s g
  rw [hts, hs]
  have hsum : (∑' v : ι, (↑J : Set ι).indicator g v) = (∑ v ∈ J, g v : ENNReal) := by
    calc (∑' v : ι, (↑J : Set ι).indicator g v)
        = ∑ v ∈ J, (↑J : Set ι).indicator g v := by
            exact tsum_eq_sum (L := SummationFilter.unconditional ι) (s := J)
              (f := fun v : ι => (↑J : Set ι).indicator g v) (by
                intro v hv
                simp [Set.indicator, hv])
      _ = ∑ v ∈ J, g v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [Set.indicator, Finset.mem_coe.2 hv]
  have hfin : (∑' v : J, g v) = (∑ v ∈ J, g v : ENNReal) := by
    exact Finset.tsum_subtype J g
  rw [hsum, ← hfin]

private lemma branchingTree_eq_sum_dirac_of_live {Ω : Type*}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (x₀ : E) (s : ℝ≥0) (ω : Ω) (J : Finset (List Bool))
    (hω : live L D s ω = ↑J) :
    branchingTree x₀ L D W s ω =
      Measure.sum fun v : J => Measure.dirac (pos x₀ L W s ω v) := by
  ext B hB
  rw [branchingTree, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  rw [measure_sum_subtype_eq_finset (s := aliveAt (fun u => L u ω) (fun u => D u ω) s)
    (J := J) (by simpa [live] using hω)
    (fun v => branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s) B]
  rfl

private lemma ancestralTree_eq_sum_of_live {Ω : Type*}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (x₀ : E) (s h : ℝ≥0) (ω : Ω) (J : Finset (List Bool))
    (hω : live L D s ω = ↑J) :
    ancestralTree x₀ L D W (s + h) s ω =
      Measure.sum fun v : J =>
        (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) •
        Measure.dirac (pos x₀ L W s ω v) := by
  classical
  ext B hB
  rw [ancestralTree, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  let g : List Bool → ENNReal := fun v =>
    (Measure.dirac (branchPosition x₀ (fun u => L u ω) (fun u r => W u r ω) v s) : Measure E) B
  change (∑' v : ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h), g v) =
    ∑' v : J, (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) * g v
  have hS : ∀ v : List Bool, v ∈ ancestorsAt (fun u => L u ω) (fun u => D u ω) s (s + h) ↔
      v ∈ ↑J ∧ 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ := by
    intro v
    rw [ancestorsAt]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, v', hv', hpref⟩
      refine ⟨?_, (descendantCluster_pos_iff x₀ (s + h) v ω).2 ⟨v', hv', hpref⟩⟩
      have hvJ : v ∈ (↑J : Set (List Bool)) := by
        rw [← hω]
        exact hv
      exact hvJ
    · rintro ⟨hv, hp⟩
      have hval : v ∈ aliveAt (fun u => L u ω) (fun u => D u ω) s := by
        change v ∈ live L D s ω
        rw [hω]
        exact Finset.mem_coe.2 hv
      exact ⟨hval, (descendantCluster_pos_iff x₀ (s + h) v ω).1 hp⟩
  exact tsum_subtype_eq_finset_indicator hS g

private lemma sum_dirac_isBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S]
    {ι : Type*} [Fintype ι] (s : ι → S) :
    (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
  refine ⟨fun B _ => ?_⟩
  rw [Measure.sum_fintype, Measure.finsetSum_apply]
  calc ∑ i : ι, (Measure.dirac (s i)) B ≤ ∑ i : ι, (1 : ENNReal) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa using measure_mono (μ := Measure.dirac (s i)) (Set.subset_univ B)
    _ = (Fintype.card ι : ENNReal) := by simp
    _ < ⊤ := ENNReal.natCast_lt_top _

private lemma hasLaw_of_hasCondDistrib_const {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {κ : Kernel 𝓧 𝓨}
    [IsProbabilityMeasure P] [IsSFiniteKernel κ]
    {X : Ω → 𝓨} {a : 𝓧} (h : HasCondDistrib X (fun _ : Ω => a) κ P) :
    HasLaw X (κ a) P := by
  have hmap : P.map (fun _ : Ω => a) = Measure.dirac a := by simp
  have hlaw : HasLaw (fun ω => (a, X ω)) ((Measure.dirac a) ⊗ₘ κ) P := by
    rw [← hmap]
    exact h
  have hpair_aemeas : AEMeasurable (fun ω => (a, X ω)) P :=
    aemeasurable_const.prodMk h.aemeasurable_snd
  have hproj : (P.map (fun ω => (a, X ω))).map Prod.snd = P.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_aemeas]
    rfl
  refine ⟨h.aemeasurable_snd, ?_⟩
  rw [← hproj, hlaw.map_eq, ← Measure.snd, Measure.snd_compProd]
  exact Measure.dirac_bind (Kernel.measurable κ) a

private lemma measurable_sliceIntegrand (J : Finset (List Bool)) {A B : Set (Measure E)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun p : (J → E) × (J → Measure E) =>
      A.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J => (Measure.dirac (p.1 v) : Measure E)) *
      B.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J =>
          (if 0 < (p.2 v) Set.univ then (1 : ENNReal) else 0) • Measure.dirac (p.1 v)) := by
  classical
  have h1 : Measurable fun p : (J → E) × (J → Measure E) =>
      Measure.sum fun v : J => (Measure.dirac (p.1 v) : Measure E) := by
    have hm : Measurable fun t : J → E => Measure.sum fun v : J => (Measure.dirac (t v) : Measure E) :=
      Kallenberg.Internal.PointProcesses.measurable_sum_dirac
    exact hm.comp measurable_fst
  have hterm : ∀ v : J, Measurable fun p : (J → E) × (J → Measure E) =>
      (if 0 < (p.2 v) Set.univ then (1 : ENNReal) else 0) • Measure.dirac (p.1 v) := by
    intro v
    let f : (J → E) × (J → Measure E) → Measure E := fun p => Measure.dirac (p.1 v)
    have hf : Measurable f := by
      exact Measure.measurable_dirac.comp ((measurable_pi_apply v).comp measurable_fst)
    have hs : MeasurableSet {p : (J → E) × (J → Measure E) | 0 < (p.2 v) Set.univ} := by
      have hcoe : Measurable fun q : J → Measure E => (q v) Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp (measurable_pi_apply v)
      exact measurableSet_lt measurable_const (hcoe.comp measurable_snd)
    have hi := hf.indicator hs
    convert hi using 1
    funext p
    by_cases h : 0 < (p.2 v) Set.univ
    · have hmem : p ∈ {p : (J → E) × (J → Measure E) | 0 < (p.2 v) Set.univ} := h
      rw [Set.indicator_of_mem hmem, ite_eq_left h, one_smul]
    · have hmem : p ∉ {p : (J → E) × (J → Measure E) | 0 < (p.2 v) Set.univ} := h
      rw [Set.indicator_of_notMem hmem, ite_eq_right h, zero_smul]
  have h2 : Measurable fun p : (J → E) × (J → Measure E) =>
      Measure.sum fun v : J =>
        (if 0 < (p.2 v) Set.univ then (1 : ENNReal) else 0) • Measure.dirac (p.1 v) := by
    have hm : Measurable fun q : J → Measure E => Measure.sum fun v : J => q v := by
      simp_rw [Measure.sum_fintype]
      exact Finset.measurable_sum Finset.univ fun v _ => measurable_pi_apply v
    exact hm.comp (measurable_pi_iff.2 hterm)
  have hind1 : Measurable fun p : (J → E) × (J → Measure E) =>
      A.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J => (Measure.dirac (p.1 v) : Measure E)) :=
    measurable_const.indicator (hA.preimage h1)
  have hind2 : Measurable fun p : (J → E) × (J → Measure E) =>
      B.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J =>
          (if 0 < (p.2 v) Set.univ then (1 : ENNReal) else 0) • Measure.dirac (p.1 v)) :=
    measurable_const.indicator (hB.preimage h2)
  exact hind1.mul hind2

private lemma thinning_sum_dirac (J : Finset (List Bool)) (y : J → E) (h : ℝ≥0)
    (B : Set (Measure E)) (hB : MeasurableSet B) :
    ∫⁻ z : J → F,
      B.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J =>
          (if 0 < LabelPositions.X (y v) h (z v) Set.univ then (1 : ENNReal) else 0) •
            Measure.dirac (y v))
      ∂(Measure.pi fun _ : J => BrownianCuts.H d) =
    (thinningKernel (fun _ : E => splittingSurvivalProb h)
      (Measure.sum fun v : J => Measure.dirac (y v))) B := by
  classical
  let Ppi := Measure.pi fun _ : J => BrownianCuts.H d
  have : IsProbabilityMeasure Ppi := by dsimp [Ppi]; infer_instance
  let A : J → Set (J → F) := fun v =>
    {z | 0 < LabelPositions.X (y v) h (z v) Set.univ}
  have hA : ∀ v : J, MeasurableSet (A v) := by
    intro v
    have hXm : Measurable fun z : J → F => LabelPositions.X (y v) h (z v) := by
      have hm : Measurable fun p : E × ℝ≥0 × F => LabelPositions.X p.1 p.2.1 p.2.2 :=
        LabelPositions.measurable_branchingTree
      have hpair : Measurable fun z : J → F => ((y v : E), h, z v) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply v))
      have hc := hm.comp hpair
      simpa only [Function.comp_def] using hc
    exact measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp hXm)
  let C : J → Set F := fun v => {z : F | 0 < LabelPositions.X (y v) h z Set.univ}
  have hC : ∀ v : J, BrownianCuts.H d (C v) = ENNReal.ofReal (splittingSurvivalProb h : ℝ) := by
    intro v
    rw [show C v = {z : F | 0 < LabelPositions.X (y v) h z Set.univ} from rfl]
    rw [SurvivorMarks.survival (y v) h]
    simp [splittingSurvivalProb]
  have hpi : ∀ v : J, Ppi (A v) = BrownianCuts.H d (C v) := by
    intro v
    have heq : A v = (Function.eval v) ⁻¹' C v := by
      ext z; simp [A, C]
    rw [heq]
    change (Measure.pi fun _ : J => BrownianCuts.H d)
      ((Function.eval v) ⁻¹' C v) = BrownianCuts.H d (C v)
    have hset : (Function.eval v) ⁻¹' C v =
        (↑({v} : Finset J) : Set J).pi (fun i => if i = v then C v else Set.univ) := by
      ext z
      simp
    rw [hset, Measure.pi_pi_finset]
    simp
  have hPA : ∀ v : J, Ppi (A v) = ENNReal.ofReal (splittingSurvivalProb h : ℝ) := by
    intro v
    rw [hpi v, hC v]
  have hind : iIndepSet A Ppi := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro s
    have hInter : (⋂ v ∈ s, A v) = (↑s : Set J).pi C := by
      ext z
      simp [Set.mem_pi, A, C]
    rw [hInter, Measure.pi_pi_finset]
    exact Finset.prod_congr rfl fun v _ => (hpi v).symm
  have hbf : (Measure.sum fun v : J => Measure.dirac (y v)).IsBoundedlyFinite :=
    sum_dirac_isBoundedlyFinite y
  have hthin := Kallenberg.Internal.PointProcesses.isThinning_sum_indicator_smul_dirac
      (P := Ppi) (p := fun _ : E => splittingSurvivalProb h) measurable_const hbf hA hPA hind
  let Y : (J → F) → Measure E := fun z =>
    Measure.sum fun v : J => (A v).indicator (fun _ => (1 : ENNReal)) z • Measure.dirac (y v)
  let full : Measure E := Measure.sum fun v : J => Measure.dirac (y v)
  have hYmeas : Measurable Y := by
    have hterm : ∀ v : J, Measurable fun z : J → F =>
        (A v).indicator (fun _ => (1 : ENNReal)) z • Measure.dirac (y v) := by
      intro v
      have hfun : (fun z : J → F =>
          (A v).indicator (fun _ => (1 : ENNReal)) z • Measure.dirac (y v)) =
          fun z => (A v).indicator (fun _ => Measure.dirac (y v)) z := by
        funext z
        by_cases hz : z ∈ A v <;> simp [Set.indicator, hz]
      rw [hfun]
      exact measurable_const.indicator (hA v)
    have hm : Measurable fun q : J → Measure E => Measure.sum fun v : J => q v := by
      simp_rw [Measure.sum_fintype]
      exact Finset.measurable_sum Finset.univ fun v _ => measurable_pi_apply v
    exact hm.comp (measurable_pi_iff.2 hterm)
  have : IsMarkovKernel (thinningKernel (fun _ : E => splittingSurvivalProb h)) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_thinningKernel (p := fun _ : E => splittingSurvivalProb h)
      measurable_const
  have hlaw : HasLaw Y (thinningKernel (fun _ : E => splittingSurvivalProb h) full) Ppi :=
    hasLaw_of_hasCondDistrib_const hthin.hasCondDistrib
  have hsum_eq : ∀ z : J → F,
      Measure.sum (fun v : J =>
        (if 0 < LabelPositions.X (y v) h (z v) Set.univ then (1 : ENNReal) else 0) •
          Measure.dirac (y v)) = Y z := by
    intro z
    dsimp only [Y]
    rw [Measure.sum_fintype, Measure.sum_fintype]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < LabelPositions.X (y v) h (z v) Set.univ
    · have hmem : z ∈ A v := hv
      rw [ite_eq_left hv, Set.indicator_of_mem hmem]
    · have hmem : z ∉ A v := hv
      rw [ite_eq_right hv, Set.indicator_of_notMem hmem]
  calc
    ∫⁻ z : J → F,
      B.indicator (fun _ => (1 : ENNReal))
        (Measure.sum fun v : J =>
          (if 0 < LabelPositions.X (y v) h (z v) Set.univ then (1 : ENNReal) else 0) •
            Measure.dirac (y v))
      ∂Ppi
      = ∫⁻ z : J → F, B.indicator (fun _ => (1 : ENNReal)) (Y z) ∂Ppi := by
          refine lintegral_congr fun z => ?_
          rw [hsum_eq z]
    _ = Ppi {z | Y z ∈ B} := by
          have hfun : (fun z : J → F => B.indicator (fun _ => (1 : ENNReal)) (Y z)) =
              (Y ⁻¹' B).indicator (fun _ => (1 : ENNReal)) := by
            funext z
            by_cases hz : Y z ∈ B <;> simp [Set.indicator, Set.mem_preimage, hz]
          rw [hfun]
          exact lintegral_indicator_one (hB.preimage hYmeas)
    _ = (thinningKernel (fun _ : E => splittingSurvivalProb h) full) B :=
          hlaw.measure_eq hB

end SurvivorMarksSection

section BrownianTreeTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure (EuclideanSpace ℝ (Fin d))
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd

local instance survivorMarksIsProbabilityMeasureHTarget (n : ℕ) :
    IsProbabilityMeasure (BrownianCuts.H n) :=
  BrownianCuts.prob n

/-- The conditional distribution of the ancestral tree given the branching tree at time `s` is the
thinning kernel with retention probability `(1 + h)⁻¹`. -/
private lemma hasCondDistrib_ancestralTree (hT : IsBrownianBranching L D W P)
    (x₀ : E) (s h : ℝ≥0) :
    HasCondDistrib (ancestralTree x₀ L D W (s + h) s) (branchingTree x₀ L D W s)
      (thinningKernel fun _ : E => splittingSurvivalProb h) P := by
  classical
  have hPprob : IsProbabilityMeasure P :=
    hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let ξ : Ω → Measure E := branchingTree x₀ L D W s
  let ζ : Ω → Measure E := ancestralTree x₀ L D W (s + h) s
  have hξproc : IsPointProcess ξ P := (isPointProcess_branchingTree hT x₀ s s).1
  have hζproc : IsPointProcess ζ P := (isPointProcess_branchingTree hT x₀ s (s + h)).2.1
  have hξmeas : Measurable ξ := hξproc.measurable
  have hζmeas : Measurable ζ := hζproc.measurable
  have hκmk : IsMarkovKernel (thinningKernel fun _ : E => splittingSurvivalProb h) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_thinningKernel
      (p := fun _ : E => splittingSurvivalProb h) measurable_const
  change HasLaw (fun ω : Ω => (ξ ω, ζ ω))
    ((P.map ξ) ⊗ₘ thinningKernel (fun _ : E => splittingSurvivalProb h)) P
  refine ⟨?_, ?_⟩
  · exact (hξmeas.prodMk hζmeas).aemeasurable
  · refine Measure.ext_prod fun {A B} hA hB => ?_
    have hpairmeas : Measurable fun ω : Ω => (ξ ω, ζ ω) := hξmeas.prodMk hζmeas
    have hleft : (P.map (fun ω : Ω => (ξ ω, ζ ω))) (A ×ˢ B) =
        P {ω : Ω | ξ ω ∈ A ∧ ζ ω ∈ B} := by
      rw [Measure.map_apply hpairmeas (hA.prod hB)]
      rfl
    have hright : ((P.map ξ) ⊗ₘ thinningKernel (fun _ : E => splittingSurvivalProb h)) (A ×ˢ B) =
        ∫⁻ ω in {ω : Ω | ξ ω ∈ A},
          (thinningKernel fun _ : E => splittingSurvivalProb h) (ξ ω) B ∂P := by
      rw [Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (Kernel.measurable_coe _ hB) hξmeas]
      rfl
    let gL : Ω → ENNReal := fun ω =>
      {ω' : Ω | ξ ω' ∈ A ∧ ζ ω' ∈ B}.indicator (fun _ => (1 : ENNReal)) ω
    let gR : Ω → ENNReal := fun ω =>
      {ω' : Ω | ξ ω' ∈ A}.indicator
        (fun ω' => (thinningKernel fun _ : E => splittingSurvivalProb h) (ξ ω') B) ω
    have hLmeas : MeasurableSet {ω : Ω | ξ ω ∈ A ∧ ζ ω ∈ B} := (hA.prod hB).preimage hpairmeas
    have hRmeas : MeasurableSet {ω : Ω | ξ ω ∈ A} := hA.preimage hξmeas
    have hL_int : P {ω : Ω | ξ ω ∈ A ∧ ζ ω ∈ B} = ∫⁻ ω, gL ω ∂P := by
      dsimp only [gL]
      exact (lintegral_indicator_one hLmeas).symm
    have hR_int : ∫⁻ ω, gR ω ∂P =
        ∫⁻ ω in {ω : Ω | ξ ω ∈ A},
          (thinningKernel fun _ : E => splittingSurvivalProb h) (ξ ω) B ∂P := by
      dsimp only [gR]
      exact lintegral_indicator hRmeas
        (fun ω' => (thinningKernel fun _ : E => splittingSurvivalProb h) (ξ ω') B)
    have hslice : ∀ J : Finset U,
        ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gL ω ∂P =
        ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gR ω ∂P := by
      intro J
      let G : ((J → E) × (J → Measure E)) → ENNReal := fun q =>
        A.indicator (fun _ => (1 : ENNReal))
          (Measure.sum fun v : J => (Measure.dirac (q.1 v) : Measure E)) *
        B.indicator (fun _ => (1 : ENNReal))
          (Measure.sum fun v : J =>
            (if 0 < (q.2 v) Set.univ then (1 : ENNReal) else 0) • Measure.dirac (q.1 v))
      have hGmeas : Measurable G := measurable_sliceIntegrand J hA hB
      have hSmeas : MeasurableSet {ω : Ω | live L D s ω = ↑J} := measurableSet_live_eq hT s J
      have h1 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gL ω ∂P =
          ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
            G ((fun v : J => pos x₀ L W s ω v),
              fun v : J => descendantCluster x₀ L D W (s + h) v ω) ∂P := by
        refine setLIntegral_congr_fun_ae hSmeas ?_
        filter_upwards with ω hω
        have hξeq : ξ ω = Measure.sum fun v : J => Measure.dirac (pos x₀ L W s ω v) :=
          branchingTree_eq_sum_dirac_of_live (x₀ := x₀) (s := s) (ω := ω) (J := J) hω
        have hζeq : ζ ω = Measure.sum fun v : J =>
            (if 0 < descendantCluster x₀ L D W (s + h) v ω Set.univ then (1 : ENNReal) else 0) •
              Measure.dirac (pos x₀ L W s ω v) :=
          ancestralTree_eq_sum_of_live (x₀ := x₀) (s := s) (h := h) (ω := ω) (J := J) hω
        dsimp only [gL, G, ξ, ζ] at hξeq hζeq ⊢
        rw [← hξeq, ← hζeq]
        by_cases hA' : branchingTree x₀ L D W s ω ∈ A <;>
          by_cases hB' : ancestralTree x₀ L D W (s + h) s ω ∈ B <;>
          simp [Set.indicator, hA', hB']
      have h2 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J},
            G ((fun v : J => pos x₀ L W s ω v),
              fun v : J => descendantCluster x₀ L D W (s + h) v ω) ∂P =
          ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, ∫⁻ z : J → F,
            G ((fun v : J => pos x₀ L W s ω v),
              fun v : J => LabelPositions.X (pos x₀ L W s ω v) h (z v))
            ∂(Measure.pi fun _ : J => BrownianCuts.H d) ∂P :=
        LivingForest.slice hT x₀ s h J G hGmeas
      have h3 : ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, ∫⁻ z : J → F,
            G ((fun v : J => pos x₀ L W s ω v),
              fun v : J => LabelPositions.X (pos x₀ L W s ω v) h (z v))
            ∂(Measure.pi fun _ : J => BrownianCuts.H d) ∂P =
          ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gR ω ∂P := by
        refine setLIntegral_congr_fun_ae hSmeas ?_
        filter_upwards with ω hω
        let y : J → E := fun v => pos x₀ L W s ω v
        have hξeq : ξ ω = Measure.sum fun v : J => Measure.dirac (y v) := by
          dsimp only [ξ, y]
          exact branchingTree_eq_sum_dirac_of_live (x₀ := x₀) (s := s) (ω := ω) (J := J) hω
        change ∫⁻ z : J → F,
            G (y, fun v : J => LabelPositions.X (y v) h (z v))
            ∂(Measure.pi fun _ : J => BrownianCuts.H d) = gR ω
        have hG_eq : (fun z : J → F =>
              G (y, fun v : J => LabelPositions.X (y v) h (z v))) =
            fun z : J → F =>
              A.indicator (fun _ => (1 : ENNReal))
                (Measure.sum fun v : J => (Measure.dirac (y v) : Measure E)) *
              B.indicator (fun _ => (1 : ENNReal))
                (Measure.sum fun v : J =>
                  (if 0 < LabelPositions.X (y v) h (z v) Set.univ then (1 : ENNReal) else 0) •
                    Measure.dirac (y v)) := by
          funext z; rfl
        rw [hG_eq]
        let c : ENNReal := A.indicator (fun _ => (1 : ENNReal))
          (Measure.sum fun v : J => (Measure.dirac (y v) : Measure E))
        have hc : c ≠ ⊤ := by
          dsimp only [c]
          by_cases h : (Measure.sum fun v : J => (Measure.dirac (y v) : Measure E)) ∈ A
          · rw [Set.indicator_of_mem h]
            simp
          · rw [Set.indicator_of_notMem h]
            simp
        rw [lintegral_const_mul' c _ hc]
        rw [thinning_sum_dirac J y h B hB]
        dsimp only [gR, c]
        rw [← hξeq]
        by_cases hmem : ξ ω ∈ A <;> simp [Set.indicator, hmem]
      exact h1.trans (h2.trans h3)
    calc
      (P.map (fun ω : Ω => (ξ ω, ζ ω))) (A ×ˢ B)
          = P {ω : Ω | ξ ω ∈ A ∧ ζ ω ∈ B} := hleft
      _ = ∫⁻ ω, gL ω ∂P := hL_int
      _ = ∑' J : Finset U, ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gL ω ∂P :=
            SurvivorMarks.sumSlices hT s gL
      _ = ∑' J : Finset U, ∫⁻ ω in {ω : Ω | live L D s ω = ↑J}, gR ω ∂P := by
            refine tsum_congr fun J => ?_
            exact hslice J
      _ = ∫⁻ ω, gR ω ∂P := (SurvivorMarks.sumSlices hT s gR).symm
      _ = ∫⁻ ω in {ω : Ω | ξ ω ∈ A},
            (thinningKernel fun _ : E => splittingSurvivalProb h) (ξ ω) B ∂P := hR_int
      _ = ((P.map ξ) ⊗ₘ thinningKernel (fun _ : E => splittingSurvivalProb h)) (A ×ˢ B) :=
            hright.symm

/-- [kallenberg2021], Corollary 13.17 (i): in a critical, unit rate Brownian branching tree in
`ℝ^d`, for `t = s + h`, the ancestors at time `s` of `ξ_t` form a `p_h`-thinning `ζ_s^t` of `ξ_s`,
where `p_h = (1 + h)⁻¹`. -/
theorem isThinning_ancestralTree (hT : IsBrownianBranching L D W P)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0) :
    IsThinning (ancestralTree x₀ L D W (s + h) s) (branchingTree x₀ L D W s)
      (fun _ ↦ splittingSurvivalProb h) P :=
  ⟨(isPointProcess_branchingTree hT x₀ s s).1,
    measurable_const,
    (isPointProcess_branchingTree hT x₀ s (s + h)).2.1.measurable,
    hasCondDistrib_ancestralTree hT x₀ s h⟩

end BrownianTreeTarget

end Kallenberg.Internal.ParticleSystems
