/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PairIteration
public import Mathlib.Probability.ProductMeasure
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Auxiliary results: Independent arrays and joint spine law

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`: the Palm tree is
built from independent blocks with the same law. A block is a displacement of the spine, with a path
of the branching process started from the siblings of the selected child. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.SpineBlocks

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-! ### The spine, the increments and the tree -/

/-- The position of the spine after `n` blocks: the sum of the displacements of the first `n`
blocks. -/
noncomputable def spinePosition (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.range n, (ω i).1

/-- The increment of the tree given by the block `n`: the generation `n` of the path of this block,
seen from the position of the spine after `n` blocks. The finite version makes the increment a
finite measure for every `ω`. -/
noncomputable def treeIncrement (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Kallenberg.Internal.ParticleSystems.PalmCenter.shift (-spinePosition n ω) (((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d)))

/-- The tree after `n` blocks: the point at the origin and the increments of the first `n` blocks.
-/
noncomputable def treeAfterBlocks (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) + ∑ i ∈ Finset.range n, treeIncrement i ω

/-- The position of the spine is measurable. -/
private theorem measurable_S (n : ℕ) : Measurable (spinePosition (d := d) n) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).fst

/-- The map that shifts the finite version of a measure is jointly measurable. -/
private theorem measurable_shift_finiteVersion :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
      PalmCenter.shift (-p.1) (p.2.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) :=
  PalmCenter.measurable_shift.comp (measurable_fst.neg.prodMk
    (measurable_subtype_coe.comp (Internal.VagueConvergence.measurable_finiteVersion.comp measurable_snd)))

/-- A generation of the path of a block is measurable. -/
private theorem measurable_generation (n : ℕ) :
    Measurable fun b : EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ b.2 n :=
  (measurable_pi_apply n).comp measurable_snd

/-- The increments are measurable. -/
private theorem measurable_D (n : ℕ) : Measurable (treeIncrement (d := d) n) :=
  measurable_shift_finiteVersion.comp
    ((measurable_S n).prodMk ((measurable_pi_apply n).comp (measurable_pi_apply n).snd))

/-- The sum of the first increments is measurable. -/
private theorem measurable_sum_D (n : ℕ) :
    Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ ∑ i ∈ Finset.range n, treeIncrement i ω :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_D i

/-- The position of the spine depends on the first blocks only. -/
private theorem S_congr {n : ℕ} {ω ω' : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))} (h : ∀ i < n, ω i = ω' i) :
    spinePosition n ω = spinePosition n ω' :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

/-- The sum of the first increments depends on the first blocks only. -/
private theorem sum_D_congr {n : ℕ} {ω ω' : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))} (h : ∀ i < n, ω i = ω' i) :
    ∑ i ∈ Finset.range n, treeIncrement i ω = ∑ i ∈ Finset.range n, treeIncrement i ω' :=
  Finset.sum_congr rfl fun i hi ↦ by
    have hi' := Finset.mem_range.1 hi
    rw [treeIncrement, treeIncrement, h i hi', S_congr fun j hj ↦ h j (hj.trans hi')]

/-! ### Independence of a block and of the past -/

/-- Under the product law, a block and the pair of the spine and of the sum of the increments before
this block are independent. -/
private theorem map_block_past (ρ : Measure (EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))))) [IsProbabilityMeasure ρ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ρ).map (fun ω ↦ (ω n, (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω))) =
      ρ.prod ((Measure.infinitePi fun _ : ℕ ↦ ρ).map fun ω ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω)) := by
  classical
  have hX : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω) :=
    (measurable_S n).prodMk (measurable_sum_D n)
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ ρ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h := hind.indepFun_finset {n} (Finset.range n) (by simp) fun i ↦ measurable_pi_apply i
  -- the first blocks, continued by a constant
  let e : ((i : Finset.range n) → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) →
      ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) :=
    fun r i ↦ if hi : i ∈ Finset.range n then r ⟨i, hi⟩ else (0, fun _ ↦ 0)
  have he : Measurable e := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ Finset.range n
    · simpa only [e, hi, dite_true] using measurable_pi_apply (⟨i, hi⟩ : Finset.range n)
    · simpa only [e, hi, dite_false] using measurable_const
  have h' := h.comp (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))) (hX.comp he)
  have hpast : ((fun ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω)) ∘ e) ∘
      (fun ω (i : Finset.range n) ↦ ω i) = fun ω ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω) := by
    funext ω
    have hω : ∀ i < n, e (fun i : Finset.range n ↦ ω i) i = ω i := fun i hi ↦ by
      simp only [e, Finset.mem_range.2 hi, dite_true]
    exact Prod.ext (S_congr hω) (sum_D_congr hω)
  rw [hpast] at h'
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply n).aemeasurable hX.aemeasurable).1 h'
  rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ρ) n] at h2
  exact h2

/-! ### The law of a block -/

/-- The generation `n` of the branching process started from a finite point measure is the sum of
independent clusters of age `n`. -/
private theorem pow_eq (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hp : μ.IsPointMeasure) (n : ℕ) : (clusterStepKernel ν ^ n) μ = clusterStepKernel (clusterIterate ν n) μ := by
  refine RegroupFamilies.regroup hν hc hp (fun j ↦ ?_) n
  have hI := (clusterIterate_add hν hc).1 j
  have := hI.1.isMarkovKernel
  have hfin : IsFiniteMeasure (clusterStepKernel (clusterIterate ν j) μ).join := by
    refine ⟨?_⟩
    rw [FamilyMoments.mean hp MeasurableSet.univ]
    have h1 (s : EuclideanSpace ℝ (Fin d)) : (clusterIterate ν j s).join Set.univ = 1 := by
      rw [Measure.join_apply MeasurableSet.univ]
      exact hI.2.1 s
    simp only [h1, lintegral_one]
    exact measure_lt_top μ Set.univ
  infer_instance

/-- The law of the independent blocks, the law of the positions and of the sums of the increments,
and the marginal law of the displacements. -/
private theorem exists_block (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = (ν 0).join ∧
      ∀ (n : ℕ) {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}, Measurable f →
        ∫⁻ q, ∫⁻ b, f (b.1 + q.1, PalmCenter.shift (-q.1) ((b.2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + q.2) ∂ρ
          ∂reducedPalmPair (clusterIterate ν n 0) = ∫⁻ p, f p ∂reducedPalmPair (clusterIterate ν (n + 1) 0) := by
  have hM : IsMarkovKernel ν := hν.isMarkovKernel
  have hK : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  have h1 : clusterIterate ν 1 = ν := (clusterIterate_zero_and_one ν).2
  have hR : IsProbabilityMeasure (reducedPalmPair (ν 0)) := h1 ▸ PairIteration.isProbabilityMeasure_reducedPalmPair hν hc 1
  have hQ : ∀ᵐ μ ∂ν 0, IsFiniteMeasure μ ∧ μ.IsPointMeasure := by
    have h := ((clusterIterate_add hν hc).1 1).2.2 0
    rw [h1] at h
    exact h.and (hν.ae_isPointMeasure 0)
  have hQb : ∀ᵐ μ ∂ν 0, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := (hν.ae_isBoundedlyFinite 0).and (hν.ae_isPointMeasure 0)
  have hproj : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦
      (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  refine ⟨(reducedPalmPair (ν 0) ⊗ₘ ((clusterStepKernel ν).pathKernel.comap Prod.snd measurable_snd)).map fun p ↦ (p.1.1, p.2),
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 inferInstance, ?_, fun n f hf ↦ ?_⟩
  · rw [Measure.map_map measurable_fst hproj]
    have hcomp : (Prod.fst ∘ fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦
        (p.1.1, p.2)) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
    change (Measure.fst (_ ⊗ₘ _)).map Prod.fst = _
    rw [Measure.fst_compProd]
    exact (lintegral_reducedPalmPair hQb measurable_one).2.1
  · have hI := (clusterIterate_add hν hc).1 n
    have hMn : IsMarkovKernel (clusterIterate ν n) := hI.1.isMarkovKernel
    have hKn : IsMarkovKernel (clusterStepKernel (clusterIterate ν n)) := (isMarkovKernel_clusterStepKernel _).1
    have hRn : IsProbabilityMeasure (reducedPalmPair (clusterIterate ν n 0)) := PairIteration.isProbabilityMeasure_reducedPalmPair hν hc n
    -- the recombination, with the finite version
    have hG : Measurable fun u : ((EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) × Measure (EuclideanSpace ℝ (Fin d)) ↦
        (u.1.1.1 + u.1.2.1, PalmCenter.shift (-u.1.2.1) (u.2.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + u.1.2.2) :=
      (measurable_fst.fst.fst.add measurable_fst.snd.fst).prodMk
        ((measurable_shift_finiteVersion.comp (measurable_fst.snd.fst.prodMk measurable_snd)).add measurable_fst.snd.snd)
    have hsec (p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) :
        Measurable fun ζ : Measure (EuclideanSpace ℝ (Fin d)) ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) (ζ.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + p.2.2) :=
      hG.comp measurable_prodMk_left
    have hint {g : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hg : Measurable g) :
        Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
          ∫⁻ ζ, g (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) (ζ.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + p.2.2)
            ∂clusterStepKernel (clusterIterate ν n) p.1.2 :=
      (hg.comp hG).lintegral_kernel_prod_right'
        (κ := (clusterStepKernel (clusterIterate ν n)).comap (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦ p.1.2) measurable_fst.snd)
    have hmap : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
          (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
            (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) (ζ.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + p.2.2) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      convert hint (measurable_one.indicator hA) using 1
      funext p
      rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (hsec p)]
    -- the translation in the recursion is replaced by its measurable version
    have hcongr : (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
          (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2))
        =ᵐ[(reducedPalmPair (ν 0)).prod (reducedPalmPair (clusterIterate ν n 0))]
        fun p ↦ (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) (ζ.finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + p.2.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (PalmCenter.support hQ)] with p hp
      have := hp.1
      refine Measure.map_congr ?_
      filter_upwards [FamilyMoments.finiteStep hI.1 hI.2.2 hp.2] with ζ hζ
      rw [Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hζ.1,
        PalmCenter.shift_of_isBoundedlyFinite (Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hζ.2)]
    have hrec := reducedPalmPair_clusterIterate_add hν hc hi 1 n
    rw [h1, Measure.bind_congr_right hcongr, add_comm 1 n] at hrec
    rw [hrec, Measure.lintegral_bind hmap.aemeasurable hf.aemeasurable, lintegral_congr fun p ↦ lintegral_map hf (hsec p),
      lintegral_prod_symm _ (hint hf).aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    -- the integral over a block
    have hfb : Measurable fun b : EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦
        f (b.1 + q.1, PalmCenter.shift (-q.1) ((b.2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + q.2) := by
      have hs : Measurable fun b : EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦
          PalmCenter.shift (-q.1) ((b.2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) :=
        measurable_shift_finiteVersion.comp ((measurable_const (a := q.1)).prodMk (measurable_generation n))
      exact hf.comp ((measurable_fst.add_const _).prodMk (hs.add measurable_const))
    rw [lintegral_map hfb hproj]
    refine (Measure.lintegral_compProd (hfb.comp hproj)).trans (lintegral_congr_ae ?_)
    filter_upwards [PalmCenter.support hQ] with p hp
    have := hp.1
    have heval : Measurable fun w : ℕ → Measure (EuclideanSpace ℝ (Fin d)) ↦ w n := measurable_pi_apply n
    rw [← pow_eq hν hc hp.2 n, ← Kallenberg.Internal.Markov.map_eval_pathKernel (clusterStepKernel ν) n p.2, Kernel.comap_apply]
    exact (lintegral_map (hf.comp (hsec (p, q))) heval).symm

/-! ### The joint law -/

/-- The construction of the Palm tree: there is a law `ρ` of a block, whose displacement has as law
the mean measure of the cluster of the origin, such that, for independent blocks of law `ρ`, the
sequence `treeAfterBlocks` is a Palm tree, and the pair of the position of the spine and of the tree
after `n` blocks has the joint Palm law of the cluster of age `n`. -/
theorem blocks (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = (ν 0).join ∧
      (let P := Measure.infinitePi (fun _ : ℕ => ρ)
       IsPalmTree ν treeAfterBlocks P ∧ (∀ n, HasLaw (fun ω => (spinePosition n ω, treeAfterBlocks n ω)) (centeredPalmPair (clusterIterate ν n 0)) P) ∧
        (∀ n, Measurable (spinePosition (d := d) n)) ∧ (∀ n, Measurable (treeIncrement (d := d) n))) := by
  obtain ⟨ρ, hρ, hfst, hstep⟩ := exists_block hν hc hi
  refine ⟨ρ, hρ, hfst, ?_⟩
  intro P
  have hX (n : ℕ) : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω) :=
    (measurable_S n).prodMk (measurable_sum_D n)
  have hη (n : ℕ) : Measurable (treeAfterBlocks (d := d) n) := measurable_const.add (measurable_sum_D n)
  -- the law of the spine and of the sum of the increments
  have hlaw (n : ℕ) : P.map (fun ω ↦ (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω)) = reducedPalmPair (clusterIterate ν n 0) := by
    induction n with
    | zero =>
      rw [PairIteration.reducedPalmPair_zero hν]
      simp only [spinePosition, Finset.range_zero, Finset.sum_empty, Measure.map_const, measure_univ, one_smul, P]
    | succ n ih =>
      have hprob : IsProbabilityMeasure (reducedPalmPair (clusterIterate ν n 0)) := PairIteration.isProbabilityMeasure_reducedPalmPair hν hc n
      have hG : Measurable fun u : (EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
          (u.1.1 + u.2.1, PalmCenter.shift (-u.2.1) ((u.1.2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + u.2.2) :=
        (measurable_fst.fst.add measurable_snd.fst).prodMk ((measurable_shift_finiteVersion.comp
          (measurable_snd.fst.prodMk ((measurable_generation n).comp measurable_fst))).add measurable_snd.snd)
      have hsucc : (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d))) ↦ (spinePosition (n + 1) ω, ∑ i ∈ Finset.range (n + 1), treeIncrement i ω)) =
          (fun u : (EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
            (u.1.1 + u.2.1, PalmCenter.shift (-u.2.1) ((u.1.2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) + u.2.2)) ∘
            fun ω ↦ (ω n, (spinePosition n ω, ∑ i ∈ Finset.range n, treeIncrement i ω)) := by
        funext ω
        refine Prod.ext ?_ ?_
        · exact (Finset.sum_range_succ _ n).trans (add_comm _ _)
        · exact (Finset.sum_range_succ _ n).trans (add_comm _ _)
      rw [hsucc, ← Measure.map_map hG ((measurable_pi_apply n).prodMk (hX n)), map_block_past ρ n, ih]
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      rw [lintegral_map hf hG]
      exact (lintegral_prod_symm _ (hf.comp hG).aemeasurable).trans (hstep n hf)
  -- the point at the origin is added
  have hpair (n : ℕ) : P.map (fun ω ↦ (spinePosition n ω, treeAfterBlocks n ω)) = centeredPalmPair (clusterIterate ν n 0) := by
    have hI := ((clusterIterate_add hν hc).1 n).1
    have hrestore : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2 + Measure.dirac 0) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    rw [← PalmCenter.restore ((hI.ae_isBoundedlyFinite 0).and (hI.ae_isPointMeasure 0)), ← hlaw n, Measure.map_map hrestore (hX n)]
    refine congrArg (fun g ↦ P.map g) (funext fun ω ↦ Prod.ext rfl ?_)
    exact add_comm _ _
  refine ⟨⟨hη, ae_of_all _ fun ω ↦ monotone_nat_of_le_succ fun n ↦ ?_, fun n ↦ ⟨(hη n).aemeasurable, ?_⟩⟩,
    fun n ↦ ⟨((measurable_S n).prodMk (hη n)).aemeasurable, hpair n⟩, measurable_S, measurable_D⟩
  · rw [treeAfterBlocks, treeAfterBlocks, Finset.sum_range_succ, ← add_assoc]
    exact Measure.le_add_right le_rfl
  · rw [centeredPalmLaw, ← hpair n, Measure.snd, Measure.map_map measurable_snd ((measurable_S n).prodMk (hη n))]
    rfl

end Kallenberg.Internal.ParticleSystems.SpineBlocks
