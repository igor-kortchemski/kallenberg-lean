/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PairRecursion
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Auxiliary results: Iteration and the shifted marginal

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

/-- The joint reduced Palm law of a cluster of age `n` is a probability measure. -/
theorem PairIteration.isProbabilityMeasure_reducedPalmPair
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hc : IsCriticalCluster ν) (n : ℕ) :
    IsProbabilityMeasure (reducedPalmPair (clusterIterate ν n 0)) := by
  have hI := (clusterIterate_add hν hc).1 n
  have hQ : ∀ᵐ μ ∂clusterIterate ν n 0, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
    (hI.1.ae_isBoundedlyFinite 0).and (hI.1.ae_isPointMeasure 0)
  refine ⟨?_⟩
  have hfst := (lintegral_reducedPalmPair hQ measurable_one).2.1
  rw [← Measure.fst_univ, hfst, Measure.join_apply MeasurableSet.univ]
  exact hI.2.1 0

/-- At age zero the joint reduced Palm law is the Dirac mass at the origin and the empty reduced
cluster. -/
theorem PairIteration.reducedPalmPair_zero
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν) :
    reducedPalmPair (clusterIterate ν 0 0) = Measure.dirac (0, 0) := by
  have hMK : IsMarkovKernel ν := hν.isMarkovKernel
  rw [(clusterIterate_zero_and_one ν).1 0]
  -- compute `centeredPalmPair` of the Dirac mass via the s-finite kernel `evalKernelVersion`
  have hQbf : ∀ᵐ μ ∂(Measure.dirac (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) : Measure (Measure (EuclideanSpace ℝ (Fin d)))),
      μ.IsBoundedlyFinite := by
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance
  have hcent : centeredPalmPair (Measure.dirac (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) =
      Measure.dirac ((0 : EuclideanSpace ℝ (Fin d)), Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hg : Measurable fun q : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        (q.2, PalmCenter.shift (-q.2) q.1) :=
      measurable_snd.prodMk (PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk measurable_fst))
    have hfg : Measurable fun q : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        f (q.2, PalmCenter.shift (-q.2) q.1) :=
      hf.comp hg
    have hEval : IsSFiniteKernel (Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))) :=
      Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
    rw [PalmCenter.pair (Q := Measure.dirac (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) hQbf,
      lintegral_map hf hg, Measure.lintegral_compProd hfg]
    have hHmeas : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ x, f (x, PalmCenter.shift (-x) μ) ∂(Kallenberg.Internal.PalmMeasures.evalKernelVersion μ) :=
      hfg.lintegral_kernel_prod_right' (κ := Kallenberg.Internal.PalmMeasures.evalKernelVersion)
    rw [lintegral_dirac' _ hHmeas]
    have heval : Kallenberg.Internal.PalmMeasures.evalKernelVersion (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
        Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite]
      infer_instance
    rw [heval, lintegral_dirac (0 : EuclideanSpace ℝ (Fin d))]
    have hsh0 : PalmCenter.shift (-(0 : EuclideanSpace ℝ (Fin d))) (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
        Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [neg_zero, PalmCenter.shift_of_isBoundedlyFinite (inferInstance)]
      unfold Measure.translate
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) => y + (0 : EuclideanSpace ℝ (Fin d))) = id := by
        funext y
        simp
      rw [hfun, Measure.map_id]
    rw [hsh0, lintegral_dirac' _ hf]
  -- deduce the reduced pair by mapping with deletion
  have hdelete : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) =>
      (p.1, p.2 - Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
    measurable_fst.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp measurable_snd)
  rw [reducedPalmPair, hcent, Measure.map_dirac' hdelete]
  simp

/-- For the joint Palm measures in [kallenberg2021], Lemma 30.24, let `Q_j` be the joint measure of
the selected point and the reduced cluster of age `j` viewed from that point, for a critical,
invariant cluster kernel. Start from the product of `Q_m` and `Q_n`, with pairs `(U, A)` and
`(V, Z)`. Replace each point of `A` by a cluster of age `n` rooted at that point, independently, to
obtain `Y`. The resulting pair `(U + V, θ_{-V} Y + Z)` has joint measure `Q_{m+n}`. This recursion
is used to construct the Palm tree. -/
theorem reducedPalmPair_clusterIterate_add
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (m n : ℕ) :
    reducedPalmPair (clusterIterate ν (m + n) 0) =
      ((reducedPalmPair (clusterIterate ν m 0)).prod (reducedPalmPair (clusterIterate ν n 0))).bind fun p ↦
        (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2) := by
  have hMK : IsMarkovKernel ν := hν.isMarkovKernel
  have hIter := clusterIterate_add hν hcrit
  have hI := hIter.1
  have hcomp := hIter.2 m n
  rw [hcomp, Kernel.comp_apply]
  have hMKm : IsMarkovKernel (clusterIterate ν m) := (hI m).1.isMarkovKernel
  have hMKn : IsMarkovKernel (clusterIterate ν n) := (hI n).1.isMarkovKernel
  have hQ : ∀ᵐ μ ∂clusterIterate ν m 0, IsFiniteMeasure μ ∧ μ.IsPointMeasure :=
    ((hI m).2.2 0).and ((hI m).1.ae_isPointMeasure 0)
  exact reducedPalmPair_bind_clusterStepKernel hQ ((hI n).1) ((hI n).2.2) (SpatialShift.age hinv n)

/-- For the reduced Palm measures in [kallenberg2021], Lemma 30.24, let `ν_n = 𝓛(χ_n)` be the laws
of the clusters of a critical, invariant cluster kernel. Let `Y` have law `ν_m^0 ∘ ν_n`, and let
`(V, Z)` be independent of `Y`, where `V` is the position of the selected point of a cluster of age
`n` and `Z` is the reduced cluster viewed from it. Then `θ_{-V} Y + Z` has law `ν_{m+n}^0`. For a
counterexample to the identity without the shift `θ_{-V}`, see `exists_reducedPalmLaw_ne_conv`. -/
theorem reducedPalmLaw_clusterIterate_add
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) (m n : ℕ) :
    reducedPalmLaw (clusterIterate ν (m + n) 0) =
      (((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))).prod (reducedPalmPair (clusterIterate ν n 0))).map
        fun p ↦ p.1.translate (-p.2.1) + p.2.2 := by
  have hMK : IsMarkovKernel ν := hν.isMarkovKernel
  have hIter := clusterIterate_add hν hcrit
  have hI := hIter.1
  have hMKm : IsMarkovKernel (clusterIterate ν m) := (hI m).1.isMarkovKernel
  have hMKn : IsMarkovKernel (clusterIterate ν n) := (hI n).1.isMarkovKernel
  have hQm : ∀ᵐ μ ∂clusterIterate ν m 0, IsFiniteMeasure μ ∧ μ.IsPointMeasure :=
    ((hI m).2.2 0).and ((hI m).1.ae_isPointMeasure 0)
  have hQn : ∀ᵐ μ ∂clusterIterate ν n 0, IsFiniteMeasure μ ∧ μ.IsPointMeasure :=
    ((hI n).2.2 0).and ((hI n).1.ae_isPointMeasure 0)
  have hRm : ∀ᵐ p ∂reducedPalmPair (clusterIterate ν m 0), IsFiniteMeasure p.2 ∧ p.2.IsPointMeasure :=
    PalmCenter.support hQm
  have hRn : ∀ᵐ p ∂reducedPalmPair (clusterIterate ν n 0), IsFiniteMeasure p.2 ∧ p.2.IsPointMeasure :=
    PalmCenter.support hQn
  have hRm_sfin : SFinite (reducedPalmPair (clusterIterate ν m 0)) :=
    PairRecursion.sFinite_reducedPalmPair (hQm.mono fun _ h => Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2)
  have hRn_sfin : SFinite (reducedPalmPair (clusterIterate ν n 0)) :=
    PairRecursion.sFinite_reducedPalmPair (hQn.mono fun _ h => Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2)
  have hLm_sfin : SFinite (reducedPalmLaw (clusterIterate ν m 0)) := by
    rw [reducedPalmLaw]
    infer_instance
  have hK : IsClusterKernel (clusterIterate ν n) := (hI n).1
  have hKfin : ∀ s, ∀ᵐ μ ∂clusterIterate ν n s, IsFiniteMeasure μ := (hI n).2.2
  have hK_step : IsMarkovKernel (clusterStepKernel (clusterIterate ν n)) :=
    (isMarkovKernel_clusterStepKernel (clusterIterate ν n)).1
  -- the integral against the cluster of the first residual is measurable
  have hint {g0 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hg0 : Measurable g0) :
      Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        ∫⁻ ζ, g0 (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2)
          ∂clusterStepKernel (clusterIterate ν n) p.1.2 :=
    (hg0.comp PairRecursion.measurable_recombine).lintegral_kernel_prod_right'
      (κ := (clusterStepKernel (clusterIterate ν n)).comap
        (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦ p.1.2) measurable_fst.snd)
  have hsec (p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) :
      Measurable fun ζ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) :=
    PairRecursion.measurable_recombine.comp measurable_prodMk_left
  have hGmap : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    convert hint (measurable_one.indicator hA) using 1
    funext p
    rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (hsec p)]
  -- the translation in the pair recursion is replaced by its measurable version
  have hpair_congr :
      (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2))
      =ᵐ[(reducedPalmPair (clusterIterate ν m 0)).prod (reducedPalmPair (clusterIterate ν n 0))]
      (fun p ↦ (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hRm] with p hp
    have := hp.1
    refine Measure.map_congr ?_
    filter_upwards [FamilyMoments.finiteStep hK hKfin hp.2] with ζ hζ
    rw [PalmCenter.shift_of_isBoundedlyFinite (Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hζ.2)]
  have hpair_eq : reducedPalmPair (clusterIterate ν (m + n) 0) =
      ((reducedPalmPair (clusterIterate ν m 0)).prod (reducedPalmPair (clusterIterate ν n 0))).bind
        (fun p ↦ (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2)) := by
    rw [reducedPalmPair_clusterIterate_add hν hcrit hinv m n]
    exact Measure.bind_congr_right hpair_congr
  -- the measurable replacement of the translation on the right-hand side
  have hsh (x : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ PalmCenter.shift x μ) :=
    PalmCenter.measurable_shift.comp (measurable_const.prodMk measurable_id)
  have hLm_bind_bf :
      ∀ᵐ x ∂((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))),
        x.IsBoundedlyFinite := by
    have hS : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | IsFiniteMeasure μ ∧ μ.IsPointMeasure} :=
      FiniteMeasure.measurableSet_isFiniteMeasure.inter Internal.PointProcesses.measurableSet_isPointMeasure
    have hLm_supp : ∀ᵐ μ ∂reducedPalmLaw (clusterIterate ν m 0), IsFiniteMeasure μ ∧ μ.IsPointMeasure := by
      rw [reducedPalmLaw, Measure.snd]
      exact (ae_map_iff measurable_snd.aemeasurable hS).2 hRm
    have hLm_bind_supp :
        ∀ᵐ x ∂((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))),
          IsFiniteMeasure x ∧ x.IsPointMeasure := by
      refine Measure.ae_comp_of_ae_ae hS ?_
      filter_upwards [hLm_supp] with μ hμ
      have := hμ.1
      exact FamilyMoments.finiteStep hK hKfin hμ.2
    exact hLm_bind_supp.mono fun _ h => Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hshMap : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
      PalmCenter.shift (-p.2.1) p.1 + p.2.2 :=
    (PalmCenter.measurable_shift.comp ((measurable_snd.fst.neg).prodMk measurable_fst)).add
      measurable_snd.snd
  have hHmeas : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
      f (PalmCenter.shift (-p.2.1) p.1 + p.2.2) :=
    hf.comp hshMap
  have hIntMeas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        ∫⁻ ζ, f (PalmCenter.shift (-p.2.1) ζ + p.2.2)
          ∂clusterStepKernel (clusterIterate ν n) p.1.2 :=
    hint (hf.comp measurable_snd)
  have hFmeas : Measurable fun q : Measure (EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
      ∫⁻ x : Measure (EuclideanSpace ℝ (Fin d)),
        f (PalmCenter.shift (-q.2.1) x + q.2.2) ∂clusterStepKernel (clusterIterate ν n) q.1 := by
    have hΦ : Measurable fun u : (Measure (EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) × Measure (EuclideanSpace ℝ (Fin d)) ↦
        f (PalmCenter.shift (-u.1.2.1) u.2 + u.1.2.2) := by
      refine hf.comp ?_
      have h1 : Measurable fun u : (Measure (EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) × Measure (EuclideanSpace ℝ (Fin d)) ↦
          PalmCenter.shift (-u.1.2.1) u.2 :=
        PalmCenter.measurable_shift.comp ((measurable_fst.snd.fst.neg).prodMk measurable_snd)
      exact h1.add measurable_fst.snd.snd
    exact hΦ.lintegral_kernel_prod_right'
      (κ := (clusterStepKernel (clusterIterate ν n)).comap Prod.fst measurable_fst)
  have hShiftCongr :
      (fun p : Measure (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        p.1.translate (-p.2.1) + p.2.2)
      =ᵐ[((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))).prod (reducedPalmPair (clusterIterate ν n 0))]
      (fun p ↦ PalmCenter.shift (-p.2.1) p.1 + p.2.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hLm_bind_bf] with p hp
    rw [PalmCenter.shift_of_isBoundedlyFinite hp (-p.2.1)]
  rw [Measure.map_congr hShiftCongr]
  have hg_meas (p2 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) :
      Measurable fun μ0 : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ ζ, f (PalmCenter.shift (-p2.1) ζ + p2.2)
          ∂clusterStepKernel (clusterIterate ν n) μ0 := by
    have hζ : Measurable fun ζ : Measure (EuclideanSpace ℝ (Fin d)) =>
        f (PalmCenter.shift (-p2.1) ζ + p2.2) := by
      refine hf.comp ?_
      exact (hsh (-p2.1)).add measurable_const
    exact (Measure.measurable_lintegral hζ).comp (clusterStepKernel (clusterIterate ν n)).measurable
  have h_discard (p2 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) :
      ∫⁻ p1 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
          ∫⁻ ζ, f (PalmCenter.shift (-p2.1) ζ + p2.2)
            ∂clusterStepKernel (clusterIterate ν n) p1.2 ∂reducedPalmPair (clusterIterate ν m 0)
      = ∫⁻ μ0 : Measure (EuclideanSpace ℝ (Fin d)),
          ∫⁻ ζ, f (PalmCenter.shift (-p2.1) ζ + p2.2)
            ∂clusterStepKernel (clusterIterate ν n) μ0 ∂reducedPalmLaw (clusterIterate ν m 0) := by
    rw [reducedPalmLaw, Measure.snd]
    exact (lintegral_map (hg_meas p2) measurable_snd).symm
  have hInnerMeas : Measurable fun μ0 : Measure (EuclideanSpace ℝ (Fin d)) =>
      ∫⁻ y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
        f (PalmCenter.shift (-y.1) μ0 + y.2) ∂reducedPalmPair (clusterIterate ν n 0) :=
    hHmeas.lintegral_prod_right' (ν := reducedPalmPair (clusterIterate ν n 0))
  have hRHS :
      ∫⁻ ξ : Measure (EuclideanSpace ℝ (Fin d)), f ξ ∂(((reducedPalmLaw (clusterIterate ν m 0)).bind (clusterStepKernel (clusterIterate ν n))).prod (reducedPalmPair (clusterIterate ν n 0))).map
            (fun p ↦ PalmCenter.shift (-p.2.1) p.1 + p.2.2) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
        ∫⁻ μ0 : Measure (EuclideanSpace ℝ (Fin d)),
          ∫⁻ x : Measure (EuclideanSpace ℝ (Fin d)),
            f (PalmCenter.shift (-y.1) x + y.2)
              ∂clusterStepKernel (clusterIterate ν n) μ0
              ∂reducedPalmLaw (clusterIterate ν m 0)
              ∂reducedPalmPair (clusterIterate ν n 0) := by
    rw [lintegral_map hf hshMap]
    refine (lintegral_prod (f := fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        f (PalmCenter.shift (-p.2.1) p.1 + p.2.2)) hHmeas.aemeasurable).trans ?_
    refine (Measure.lintegral_bind
      (m := reducedPalmLaw (clusterIterate ν m 0))
      (μ := clusterStepKernel (clusterIterate ν n))
      (f := fun μ0 : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
          f (PalmCenter.shift (-y.1) μ0 + y.2) ∂reducedPalmPair (clusterIterate ν n 0))
      (clusterStepKernel (clusterIterate ν n)).measurable.aemeasurable
      (show AEMeasurable (fun μ0 : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
          f (PalmCenter.shift (-y.1) μ0 + y.2) ∂reducedPalmPair (clusterIterate ν n 0)) _ from
        hInnerMeas.aemeasurable)).trans ?_
    refine (lintegral_congr fun μ0 =>
      lintegral_lintegral_swap
        (f := fun (x : Measure (EuclideanSpace ℝ (Fin d)))
          (y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) =>
          f (PalmCenter.shift (-y.1) x + y.2))
        (μ := clusterStepKernel (clusterIterate ν n) μ0)
        (ν := reducedPalmPair (clusterIterate ν n 0)) hHmeas.aemeasurable).trans ?_
    refine (lintegral_lintegral_swap
      (f := fun (μ0 : Measure (EuclideanSpace ℝ (Fin d)))
        (y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) =>
        ∫⁻ x : Measure (EuclideanSpace ℝ (Fin d)),
          f (PalmCenter.shift (-y.1) x + y.2) ∂clusterStepKernel (clusterIterate ν n) μ0)
      (μ := reducedPalmLaw (clusterIterate ν m 0))
      (ν := reducedPalmPair (clusterIterate ν n 0)) hFmeas.aemeasurable).trans ?_
    rfl
  have hLHS : ∫⁻ ζ, f ζ ∂reducedPalmLaw (clusterIterate ν (m + n) 0) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
        ∫⁻ μ0 : Measure (EuclideanSpace ℝ (Fin d)),
          ∫⁻ x : Measure (EuclideanSpace ℝ (Fin d)),
            f (PalmCenter.shift (-y.1) x + y.2)
              ∂clusterStepKernel (clusterIterate ν n) μ0
              ∂reducedPalmLaw (clusterIterate ν m 0)
              ∂reducedPalmPair (clusterIterate ν n 0) := by
    rw [reducedPalmLaw, Measure.snd, lintegral_map hf measurable_snd, hpair_eq]
    refine (Measure.lintegral_bind
      (m := (reducedPalmPair (clusterIterate ν m 0)).prod (reducedPalmPair (clusterIterate ν n 0)))
      (μ := fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        (clusterStepKernel (clusterIterate ν n) p.1.2).map fun ζ ↦
          (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2))
      (f := fun q : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) => f q.2)
      hGmap.aemeasurable
      (show AEMeasurable (fun q : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) => f q.2) _ from
        (hf.comp measurable_snd).aemeasurable)).trans ?_
    have hcongr : (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
          (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        ∫⁻ x : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)),
          f x.2 ∂Measure.map (fun ζ => (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2))
            (clusterStepKernel (clusterIterate ν n) p.1.2))
        = (fun p => ∫⁻ ζ, f (PalmCenter.shift (-p.2.1) ζ + p.2.2)
          ∂clusterStepKernel (clusterIterate ν n) p.1.2) := by
      funext p
      exact lintegral_map
        (f := fun q : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) => f q.2)
        (hf.comp measurable_snd) (hsec p)
    rw [hcongr]
    refine (lintegral_prod (f := fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        ∫⁻ ζ, f (PalmCenter.shift (-p.2.1) ζ + p.2.2)
          ∂clusterStepKernel (clusterIterate ν n) p.1.2) hIntMeas.aemeasurable).trans ?_
    refine (lintegral_lintegral_swap
      (f := fun (p1 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))
        (p2 : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) =>
        ∫⁻ ζ, f (PalmCenter.shift (-p2.1) ζ + p2.2)
          ∂clusterStepKernel (clusterIterate ν n) p1.2)
      (μ := reducedPalmPair (clusterIterate ν m 0))
      (ν := reducedPalmPair (clusterIterate ν n 0)) hIntMeas.aemeasurable).trans ?_
    exact lintegral_congr fun p2 => h_discard p2
  exact hLHS.trans hRHS.symm

end Kallenberg.Internal.ParticleSystems
