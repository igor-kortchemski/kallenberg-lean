/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.FamilyMoments
public import Kallenberg.Internal.ParticleSystems.PalmCenter
public import Kallenberg.Internal.ParticleSystems.SelectedFamily
-- `import all` for the private `aemeasurable_lintegral_apply`, `sfin_reducedPalmPair`
import all Kallenberg.Internal.ParticleSystems.SelectedFamily
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Auxiliary results: Integration of the two selection measures

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`: selecting a point
after one generation is the same as selecting a parent, then a point of the cluster of this parent.
The translation in the recursion is only almost everywhere measurable, and it is replaced by
`PalmCenter.shift`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

/-- The joint reduced Palm law of an s-finite law on the measures finite on bounded sets is
s-finite. -/
theorem PairRecursion.sFinite_reducedPalmPair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) : SFinite (reducedPalmPair Q) :=
  SelectedFamily.sfin_reducedPalmPair hQ

/-- If the initial law is carried by the finite point measures, and if the clusters are finite, then
the law of the next generation is carried by the finite point measures. -/
theorem PairRecursion.ae_bind_clusterStepKernel {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ μ ∂Q, IsFiniteMeasure μ ∧ μ.IsPointMeasure) {κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hκ : IsClusterKernel κ)
    (hfin : ∀ s, ∀ᵐ μ ∂κ s, IsFiniteMeasure μ) :
    ∀ᵐ μ ∂Q.bind (clusterStepKernel κ), IsFiniteMeasure μ ∧ μ.IsPointMeasure := by
  refine Measure.ae_comp_of_ae_ae (FiniteMeasure.measurableSet_isFiniteMeasure.inter Internal.PointProcesses.measurableSet_isPointMeasure) ?_
  filter_upwards [hQ] with μ hμ
  have := hμ.1
  exact FamilyMoments.finiteStep hκ hfin hμ.2

/-- The map that gives the position of the selected point and the reduced process seen from it, from
the two selections and from the clusters of the other points, is jointly measurable, when the
translation is replaced by `PalmCenter.shift`. -/
theorem PairRecursion.measurable_recombine :
    Measurable fun q : ((EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) ×
      Measure (EuclideanSpace ℝ (Fin d)) ↦ (q.1.1.1 + q.1.2.1, PalmCenter.shift (-q.1.2.1) q.2 + q.1.2.2) := by
  have hsh : Measurable fun q : ((EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) × Measure (EuclideanSpace ℝ (Fin d)) ↦ PalmCenter.shift (-q.1.2.1) q.2 :=
    PalmCenter.measurable_shift.comp (measurable_fst.snd.fst.neg.prodMk measurable_snd)
  exact (measurable_fst.fst.fst.add measurable_fst.snd.fst).prodMk (hsh.add measurable_fst.snd.snd)

/-- The integral with respect to the joint reduced Palm law of the next generation: a parent `x` is
selected, then a point of its cluster, and the clusters of the other parents are shifted. -/
theorem PairRecursion.lintegral_reducedPalmPair_bind {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ μ ∂Q, IsFiniteMeasure μ ∧ μ.IsPointMeasure) {κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hκ : IsClusterKernel κ)
    (hfin : ∀ s, ∀ᵐ μ ∂κ s, IsFiniteMeasure μ) (hinv : IsShiftInvariantCluster κ)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂reducedPalmPair (Q.bind (clusterStepKernel κ)) =
      ∫⁻ μ, ∫⁻ x, ∫⁻ p, ∫⁻ ζ, f (x + p.1, PalmCenter.shift (-p.1) ζ + p.2) ∂clusterStepKernel κ (PalmCenter.shift (-x) μ - Measure.dirac 0)
        ∂reducedPalmPair (κ 0) ∂μ ∂Q := by
  have hb : ∀ᵐ μ ∂Q.bind (clusterStepKernel κ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
    (PairRecursion.ae_bind_clusterStepKernel hQ hκ hfin).mono fun μ h ↦ ⟨Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2, h.2⟩
  have hF : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      f (p.2, PalmCenter.shift (-p.2) p.1 - Measure.dirac 0) :=
    hf.comp (measurable_snd.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp
      (PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk measurable_fst))))
  have hshift : ∫⁻ ζ, ∫⁻ z, f (z, ζ.translate (-z) - Measure.dirac 0) ∂ζ ∂Q.bind (clusterStepKernel κ) =
      ∫⁻ ζ, ∫⁻ z, f (z, PalmCenter.shift (-z) ζ - Measure.dirac 0) ∂ζ ∂Q.bind (clusterStepKernel κ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hb] with ζ hζ
    simp only [PalmCenter.shift_of_isBoundedlyFinite hζ.1]
  rw [(lintegral_reducedPalmPair hb hf).1, hshift]
  refine (Measure.lintegral_bind (clusterStepKernel κ).measurable.aemeasurable
    (SelectedFamily.aemeasurable_lintegral_apply measurable_id (hb.mono fun _ h ↦ h.1) hF)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with μ hμ
  have := hμ.1
  exact SelectedFamily.select hκ hfin hinv hμ.2 hf

/-- [kallenberg2021], formula (9) of Chapter 30: a point of the next generation is selected by the
selection of a point `x` of the first process and of a point `w` of the cluster of `x`, and the two
pairs of a selected point and of a reduced process have the product of the measures
`reducedPalmPair` as joint law. The selected point is at `x + w`; seen from it, the other points are
the clusters of the other points of the first process, shifted by `-w`, and the reduced cluster. -/
theorem reducedPalmPair_bind_clusterStepKernel {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, IsFiniteMeasure μ ∧ μ.IsPointMeasure) {κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hκ : IsClusterKernel κ)
    (hfin : ∀ s, ∀ᵐ μ ∂κ s, IsFiniteMeasure μ) (hinv : IsShiftInvariantCluster κ) :
    reducedPalmPair (Q.bind (clusterStepKernel κ)) =
      ((reducedPalmPair Q).prod (reducedPalmPair (κ 0))).bind fun p ↦
        (clusterStepKernel κ p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2) := by
  have hM : IsMarkovKernel κ := hκ.isMarkovKernel
  have hK : IsMarkovKernel (clusterStepKernel κ) := (isMarkovKernel_clusterStepKernel κ).1
  have hR : SFinite (reducedPalmPair (κ 0)) := PairRecursion.sFinite_reducedPalmPair (hκ.ae_isBoundedlyFinite 0)
  have hb : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
    hQ.mono fun μ h ↦ ⟨Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2, h.2⟩
  -- the translation is replaced by its measurable version
  have hcongr : (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        (clusterStepKernel κ p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, ζ.translate (-p.2.1) + p.2.2)) =ᵐ[(reducedPalmPair Q).prod (reducedPalmPair (κ 0))]
      fun p ↦ (clusterStepKernel κ p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (PalmCenter.support hQ)] with p hp
    have := hp.1
    refine Measure.map_congr ?_
    filter_upwards [FamilyMoments.finiteStep hκ hfin hp.2] with ζ hζ
    rw [PalmCenter.shift_of_isBoundedlyFinite (Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hζ.2)]
  rw [Measure.bind_congr_right hcongr]
  -- integrals with respect to the clusters of the other points
  have hint {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
      Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        ∫⁻ ζ, f (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) ∂clusterStepKernel κ p.1.2 :=
    (hf.comp PairRecursion.measurable_recombine).lintegral_kernel_prod_right'
      (κ := (clusterStepKernel κ).comap (fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
        (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦ p.1.2) measurable_fst.snd)
  have hsec (p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) × (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)))) :
      Measurable fun ζ : Measure (EuclideanSpace ℝ (Fin d)) ↦ (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) :=
    PairRecursion.measurable_recombine.comp measurable_prodMk_left
  have hmap : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d))) ↦
        (clusterStepKernel κ p.1.2).map fun ζ ↦ (p.1.1 + p.2.1, PalmCenter.shift (-p.2.1) ζ + p.2.2) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    convert hint (measurable_one.indicator hA) using 1
    funext p
    rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (hsec p)]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [PairRecursion.lintegral_reducedPalmPair_bind hQ hκ hfin hinv hf, Measure.lintegral_bind hmap.aemeasurable hf.aemeasurable]
  rw [lintegral_congr fun p ↦ lintegral_map hf (hsec p),lintegral_prod _ (hint hf).aemeasurable, (lintegral_reducedPalmPair hb (hint hf).lintegral_prod_right').1]
  refine lintegral_congr_ae ?_
  filter_upwards [hb] with μ hμ
  simp only [PalmCenter.shift_of_isBoundedlyFinite hμ.1]

end Kallenberg.Internal.ParticleSystems
