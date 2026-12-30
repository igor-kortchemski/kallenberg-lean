/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Euclidean.PerpBisector

/-! # Auxiliary results: Inversion by the Voronoi cell

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Euclidean

/-! ### Measurability of ball masses and Voronoi cells -/

/-- The product-evaluation kernel on `E × E`: on boundedly finite measures it is the product of
the measure with itself. -/
private noncomputable def pairEvalKernel (d : ℕ) :
    Kernel (Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (evalKernelVersion (S := EuclideanSpace ℝ (Fin d))) ⊗ₖ
    ((evalKernelVersion (S := EuclideanSpace ℝ (Fin d))).comap Prod.fst measurable_fst)

/-- On a boundedly finite measure, `pairEvalKernel` is the product measure. -/
private lemma pairEvalKernel_apply_of_isBoundedlyFinite {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsBoundedlyFinite) :
    pairEvalKernel d μ = μ.prod μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Kernel (Measure E × E) E :=
    (evalKernelVersion (S := E)).comap Prod.fst measurable_fst
  have hEval : IsSFiniteKernel (evalKernelVersion (S := E)) := isSFiniteKernel_evalKernelVersion
  have hKfin : IsSFiniteKernel K :=
    Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := E)) (g := Prod.fst) measurable_fst
  have hSigma : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  change (evalKernelVersion (S := E) ⊗ₖ K) μ = μ.prod μ
  ext s hs
  rw [Kernel.compProd_apply (κ := evalKernelVersion (S := E)) (η := K) hs]
  rw [Measure.prod_apply hs, evalKernelVersion_apply_of_isBoundedlyFinite hμ]
  apply lintegral_congr
  intro b
  have hKb : K (μ, b) = μ := by
    change evalKernelVersion (S := E) (Prod.fst (μ, b)) = μ
    exact evalKernelVersion_apply_of_isBoundedlyFinite hμ
  rw [hKb]

private lemma measurable_evalKernelVersion_ball_zero {d : ℕ} :
    Measurable (fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) p.1 (Metric.ball 0 ‖p.2‖)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcomp : Measurable fun p : Measure E × E => (p.1, ((0 : E), ‖p.2‖)) :=
    measurable_fst.prodMk (measurable_const.prodMk
      (continuous_norm.measurable.comp measurable_snd))
  exact measurable_evalKernelVersion_ball.comp hcomp

/-- The indicator of the condition `μ (ball 0 ‖x‖) = 0`, multiplied by a measurable function of
`(μ, t)`, is jointly measurable. -/
private lemma measurable_voronoiIndicator {d : ℕ} {T : Type*} [MeasurableSpace T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : (Measure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) =>
      f q.1 * if evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) q.1.1
          (Metric.ball 0 ‖q.2‖) = 0 then 1 else 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : (Measure E × T) × E → Measure E × E := fun q => (q.1.1, q.2)
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hball : Measurable fun q : (Measure E × T) × E =>
      evalKernelVersion (S := E) q.1.1 (Metric.ball 0 ‖q.2‖) :=
    (measurable_evalKernelVersion_ball_zero (d := d)).comp hφ
  have hA : MeasurableSet {q : (Measure E × T) × E |
      evalKernelVersion (S := E) q.1.1 (Metric.ball 0 ‖q.2‖) = 0} :=
    hball (measurableSet_singleton 0)
  have hg : Measurable fun q : (Measure E × T) × E =>
      if evalKernelVersion (S := E) q.1.1 (Metric.ball 0 ‖q.2‖) = 0 then
        (1 : ℝ≥0∞) else 0 :=
    Measurable.ite hA measurable_const measurable_const
  exact (hf.comp measurable_fst).mul hg

/-- The Voronoi cell of `0` is measurable for a boundedly finite measure. -/
private lemma measurableSet_voronoiCell_of_isBoundedlyFinite {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsBoundedlyFinite) :
    MeasurableSet (voronoiCell μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcomp : Measurable fun x : E => (μ, (x, ‖x‖)) :=
    measurable_const.prodMk (measurable_id.prodMk continuous_norm.measurable)
  have hfun : Measurable fun x : E =>
      evalKernelVersion (S := E) μ (Metric.ball x ‖x‖) :=
    measurable_evalKernelVersion_ball.comp hcomp
  have hset : voronoiCell μ = {x : E | evalKernelVersion (S := E) μ (Metric.ball x ‖x‖) = 0} := by
    ext x
    change μ (Metric.ball x ‖x‖) = 0 ↔
      evalKernelVersion (S := E) μ (Metric.ball x ‖x‖) = 0
    rw [evalKernelVersion_apply_of_isBoundedlyFinite hμ]
  rw [hset]
  exact hfun (measurableSet_singleton 0)

/-! ### Ties between two points at equal distance from the origin -/

/-- Pairs of distinct points with the same norm. -/
private def tiePairs (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ≠ p.2 ∧ ‖p.1‖ = ‖p.2‖}

private lemma measurableSet_tiePairs (d : ℕ) : MeasurableSet (tiePairs d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hne : MeasurableSet {p : E × E | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have heq : MeasurableSet {p : E × E | ‖p.1‖ = ‖p.2‖} :=
    (isClosed_eq (continuous_norm.comp continuous_fst)
      (continuous_norm.comp continuous_snd)).measurableSet
  exact hne.inter heq

/-- For a boundedly finite point measure, the set of translations making two distinct points
equidistant from the origin is Lebesgue null. -/
private lemma volume_set_tieKernel_map_add_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hbf : μ.IsBoundedlyFinite)
    (hpt : μ.IsPointMeasure) :
    volume {u : EuclideanSpace ℝ (Fin d) |
      0 < pairEvalKernel d (μ.map (u + ·)) (tiePairs d)} = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨ι, hcount, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  let A : ι × ι → Set E := fun p =>
    if s p.1 ≠ s p.2 then
      (AffineSubspace.perpBisector (-s p.1) (-s p.2) : Set E)
    else ∅
  have hA_null : ∀ p : ι × ι, volume (A p) = 0 := by
    intro p
    change volume (if s p.1 ≠ s p.2 then
      (AffineSubspace.perpBisector (-s p.1) (-s p.2) : Set E) else ∅) = 0
    by_cases hp : s p.1 ≠ s p.2
    · rw [ite_eq_left hp]
      refine Measure.addHaar_affineSubspace (volume : Measure E) _ ?_
      intro htop
      have heq : -s p.1 = -s p.2 := (AffineSubspace.perpBisector_eq_top).1 htop
      exact hp (neg_injective heq)
    · rw [ite_eq_right hp]
      simp
  have hsub : {u : E | 0 < pairEvalKernel d (μ.map (u + ·)) (tiePairs d)} ⊆
      ⋃ p : ι × ι, A p := by
    intro u hu
    change 0 < pairEvalKernel d (μ.map (u + ·)) (tiePairs d) at hu
    have hbf_shift : (μ.map (u + ·)).IsBoundedlyFinite :=
      isBoundedlyFinite_map_add_left hbf u
    rw [pairEvalKernel_apply_of_isBoundedlyFinite hbf_shift] at hu
    have hsum_map : μ.map (u + ·) = Measure.sum fun i => Measure.dirac (u + s i) := by
      calc
        μ.map (u + ·) = (Measure.sum fun i => Measure.dirac (s i)).map (u + ·) := by rw [hs]
        _ = Measure.sum (fun i => (Measure.dirac (s i)).map (u + ·)) :=
            Measure.map_sum (measurable_const_add u).aemeasurable
        _ = Measure.sum fun i => Measure.dirac (u + s i) := by
            simp_rw [Measure.map_dirac' (measurable_const_add u)]
    rw [hsum_map, Measure.prod_sum] at hu
    simp_rw [Measure.dirac_prod_dirac] at hu
    have hval := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard
      (fun p : ι × ι => (u + s p.1, u + s p.2)) (measurableSet_tiePairs d)
    rw [hval] at hu
    have hpos : (0 : ℕ∞) <
        ({p : ι × ι | (u + s p.1, u + s p.2) ∈ tiePairs d} : Set (ι × ι)).encard :=
      (ENat.toENNReal_lt (m := (0 : ℕ∞))
        (n := ({p : ι × ι | (u + s p.1, u + s p.2) ∈ tiePairs d} : Set (ι × ι)).encard)).mp
        (by simpa using hu)
    obtain ⟨p, hp⟩ := Set.encard_pos.mp hpos
    have hp_ne : s p.1 ≠ s p.2 := by
      intro h
      exact hp.1 (by simp [h])
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    change u ∈ (if s p.1 ≠ s p.2 then
      (AffineSubspace.perpBisector (-s p.1) (-s p.2) : Set E) else ∅)
    rw [ite_eq_left hp_ne]
    change u ∈ AffineSubspace.perpBisector (-s p.1) (-s p.2)
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : u - -s p.1 = u + s p.1 := by abel
    have h2 : u - -s p.2 = u + s p.2 := by abel
    rw [h1, h2, hp.2]
  exact measure_mono_null hsub (measure_iUnion_null hA_null)

/-- Under stationarity, a point process has no two distinct points at equal distance from the
origin almost surely. -/
private lemma measure_set_tieKernel_eq_zero {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    [SFinite P] (hξ : IsRandomMeasure ξ P)
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    P {ω | 0 < pairEvalKernel d (ξ ω) (tiePairs d)} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Kallenberg.euclideanCube (d := d) 1
  have hB : MeasurableSet B := by
    simpa only [B, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hvolB : volume B = 1 := volume_euclideanCube_one d
  let ν : Measure E := (volume : Measure E).restrict B
  let Z : Set (Measure E × T) :=
    {z | 0 < pairEvalKernel d z.1 (tiePairs d)}
  have hZ : MeasurableSet Z := by
    have hm : Measurable fun z : Measure E × T =>
        pairEvalKernel d z.1 (tiePairs d) :=
      ((pairEvalKernel d).measurable_coe (measurableSet_tiePairs d)).comp measurable_fst
    exact measurableSet_lt measurable_const hm
  let c : ℝ≥0∞ := P {ω | 0 < pairEvalKernel d (ξ ω) (tiePairs d)}
  have hφ : Measurable fun p : Ω × E =>
      (Measure.vaddPair p.2
        ((((ξ p.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E),
          η p.1)).1 := by
    have hpair : Measurable fun p : Ω × E =>
        (p.2, ((ξ p.1).boundedlyFiniteVersion, η p.1)) := by
      have hv : Measurable fun p : Ω × E =>
          (ξ p.1).boundedlyFiniteVersion :=
        (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := E)).comp
          (hξ.measurable.comp measurable_fst)
      have ht : Measurable fun p : Ω × E => η p.1 := hη.comp measurable_fst
      exact measurable_snd.prodMk (hv.prodMk ht)
    have hvv : Measurable fun p : Ω × E =>
        Measure.vaddPair p.2
          ((((ξ p.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E),
            η p.1) :=
      (measurable_vaddPair_boundedlyFinite (E := E) (T := T)).comp hpair
    exact measurable_fst.comp hvv
  let F : Ω × E → ℝ≥0∞ := fun p =>
    if 0 < pairEvalKernel d
        (Measure.vaddPair p.2
          ((((ξ p.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E),
            η p.1)).1 (tiePairs d) then 1 else 0
  have hF : Measurable F := by
    have hm : Measurable fun p : Ω × E =>
        pairEvalKernel d
          (Measure.vaddPair p.2
            ((((ξ p.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E),
              η p.1)).1 (tiePairs d) :=
      ((pairEvalKernel d).measurable_coe (measurableSet_tiePairs d)).comp hφ
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have hslice : ∀ u : E, ∫⁻ ω, F (ω, u) ∂P = c := by
    intro u
    have hshift : Measurable fun ω : Ω =>
        (Measure.vaddPair u (ξ ω, η ω)).1 := by
      change Measurable fun ω => (ξ ω).map (u + ·)
      exact (Measure.measurable_map _ (measurable_const_add u)).comp hξ.measurable
    have hm : Measurable fun ω : Ω =>
        pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d) :=
      ((pairEvalKernel d).measurable_coe (measurableSet_tiePairs d)).comp hshift
    have hset : MeasurableSet {ω : Ω |
        0 < pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d)} :=
      measurableSet_lt measurable_const hm
    have hae : (fun ω => F (ω, u)) =ᵐ[P]
        ({ω : Ω | 0 < pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1)
          (tiePairs d)}.indicator (1 : Ω → ℝ≥0∞)) := by
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hbfω
      have hcoe :=
        Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbfω
      by_cases hω : 0 < pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d)
      · simp [F, hcoe, hω, Set.indicator]
      · simp [F, hcoe, hω, Set.indicator]
    rw [lintegral_congr_ae hae, lintegral_indicator_one hset]
    have hstat := (hst u).measure_mem_eq hZ
    have hpre1 : (fun ω : Ω => Measure.vaddPair u (ξ ω, η ω)) ⁻¹' Z =
        {ω : Ω | 0 < pairEvalKernel d
          ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d)} := by
      ext ω
      change (0 < pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d)) ↔
        (0 < pairEvalKernel d ((Measure.vaddPair u (ξ ω, η ω)).1) (tiePairs d))
      rfl
    have hpre2 : (fun ω : Ω => (ξ ω, η ω)) ⁻¹' Z =
        {ω : Ω | 0 < pairEvalKernel d (ξ ω) (tiePairs d)} := by
      ext ω
      change (0 < pairEvalKernel d (ξ ω) (tiePairs d)) ↔
        (0 < pairEvalKernel d (ξ ω) (tiePairs d))
      rfl
    rw [hpre1, hpre2] at hstat
    simpa only [c] using hstat
  have hinner_zero : ∀ᵐ ω ∂P, ∫⁻ u, F (ω, u) ∂ν = 0 := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hpt] with ω hbfω hptω
    let s : Set E := {u : E |
      0 < pairEvalKernel d ((ξ ω).map (u + ·)) (tiePairs d)}
    have hFslice : (fun u : E => F (ω, u)) =
        s.indicator (1 : E → ℝ≥0∞) := by
      funext u
      have hcoe :=
        Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbfω
      have hv : (Measure.vaddPair u (ξ ω, η ω)).1 = (ξ ω).map (u + ·) := rfl
      rw [show F (ω, u) = _ from rfl]
      simp only [F, s, Set.indicator, Set.mem_ofPred_eq]
      rw [hcoe, hv]
      by_cases hc : 0 < pairEvalKernel d ((ξ ω).map (u + ·)) (tiePairs d)
      · simp [hc]
        exact ne_of_gt hc
      · simp [hc]
        exact nonpos_iff_eq_zero.mp (le_of_not_gt hc)
    have hslice_meas : Measurable fun u : E => F (ω, u) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hs : MeasurableSet s := by
      have heq : s = {u : E | F (ω, u) = 1} := by
        ext u
        change u ∈ s ↔ F (ω, u) = 1
        rw [show F (ω, u) = s.indicator (1 : E → ℝ≥0∞) u from congrFun hFslice u]
        by_cases hu : u ∈ s <;> simp [Set.indicator, hu]
      rw [heq]
      exact hslice_meas (measurableSet_singleton 1)
    have hvol_s : volume s = 0 := by
      exact volume_set_tieKernel_map_add_eq_zero (d := d) hbfω hptω
    rw [hFslice, lintegral_indicator_one hs, Measure.restrict_apply hs]
    exact measure_mono_null Set.inter_subset_left hvol_s
  have houter_left : ∫⁻ u, ∫⁻ ω, F (ω, u) ∂P ∂ν = c := by
    calc
      ∫⁻ u, ∫⁻ ω, F (ω, u) ∂P ∂ν = ∫⁻ u, c ∂ν := by
        exact lintegral_congr hslice
      _ = c := by
        rw [lintegral_const, Measure.restrict_apply_univ, hvolB, mul_one]
  have houter_right : ∫⁻ ω, ∫⁻ u, F (ω, u) ∂ν ∂P = 0 := by
    calc
      ∫⁻ ω, ∫⁻ u, F (ω, u) ∂ν ∂P = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by
        exact lintegral_congr_ae hinner_zero
      _ = 0 := by simp
  have hprod1 := lintegral_prod (μ := P) (ν := ν) F hF.aemeasurable
  have hprod2 := lintegral_prod_symm (μ := P) (ν := ν) F hF.aemeasurable
  have hc0 : c = 0 := by
    calc
      c = ∫⁻ u, ∫⁻ ω, F (ω, u) ∂P ∂ν := houter_left.symm
      _ = ∫⁻ z, F z ∂(P.prod ν) := hprod2.symm
      _ = ∫⁻ ω, ∫⁻ u, F (ω, u) ∂ν ∂P := hprod1
      _ = 0 := houter_right
  have hset_eq : {ω : Ω | 0 < pairEvalKernel d (ξ ω) (tiePairs d)} =
      {ω : Ω | (ξ ω, η ω) ∈ Z} := by
    ext ω
    change 0 < pairEvalKernel d (ξ ω) (tiePairs d) ↔
      0 < pairEvalKernel d (ξ ω) (tiePairs d)
    rfl
  rw [hset_eq]
  exact hc0

/-- For a simple boundedly finite point measure with no equal-norm pair, the set of points
nearest to the origin has mass one, unless the measure is zero. -/
private lemma originNearestCount_eq_of_simple_not_tie {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) (hsimple : μ.IsSimplePointMeasure)
    (hne : μ ≠ 0) (hnotie : ¬ 0 < pairEvalKernel d μ (tiePairs d)) :
    μ {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball 0 ‖x‖) = 0} = 1 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set E := {x : E | μ (Metric.ball 0 ‖x‖) = 0}
  obtain ⟨ι, hcount, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  have hAmeas : MeasurableSet A := by
    have hfun : Measurable fun x : E =>
        evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) :=
      (measurable_evalKernelVersion_ball_zero (d := d)).comp
        (measurable_const.prodMk measurable_id)
    have hset : A = {x : E |
        evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0} := by
      ext x
      change μ (Metric.ball 0 ‖x‖) = 0 ↔
        evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hbf]
    rw [hset]
    exact hfun (measurableSet_singleton 0)
  have hcountA : μ A = ({i | s i ∈ A} : Set ι).encard := by
    rw [← hs]
    exact Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s hAmeas
  have hne_ι : Nonempty ι := by
    by_contra h
    have hI : IsEmpty ι := not_nonempty_iff.mp h
    apply hne
    rw [← hs]
    simp
  obtain ⟨i0⟩ := hne_ι
  let I : Set ι := {i | ‖s i‖ ≤ ‖s i0‖}
  have hI_fin : I.Finite := by
    have hclosed : Bornology.IsBounded (Metric.closedBall (0 : E) ‖s i0‖) :=
      Metric.isBounded_closedBall
    have hlt := hbf.measure_lt_top_of_isBounded hclosed
    have hcard : (I : Set ι).encard < ⊤ := by
      have hEq : I = {i : ι | s i ∈ Metric.closedBall (0 : E) ‖s i0‖} := by
        ext i
        simp [I, Metric.mem_closedBall, dist_zero_right]
      rw [hEq, ← ENat.toENNReal_lt_top,
        ← Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s
          Metric.isClosed_closedBall.measurableSet, hs]
      exact hlt
    exact Set.encard_lt_top_iff.mp hcard
  obtain ⟨i_min, hi_minI, hmin⟩ :=
    Set.exists_min_image I (fun i => ‖s i‖) hI_fin ⟨i0, by simp [I]⟩
  have hmin_all : ∀ j : ι, ‖s i_min‖ ≤ ‖s j‖ := by
    intro j
    by_cases hj : ‖s j‖ ≤ ‖s i0‖
    · exact hmin j hj
    · have hji : ‖s i0‖ < ‖s j‖ := not_le.mp hj
      have hi : ‖s i_min‖ ≤ ‖s i0‖ := hi_minI
      linarith
  have hcard_singleton : ∀ i : ι, ({k | s k = s i} : Set ι).encard = 1 := by
    intro i
    have hval := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s
      (measurableSet_singleton (s i))
    rw [hs] at hval
    have hval' : μ {s i} = ({k : ι | s k = s i} : Set ι).encard := by simpa using hval
    have hmem_i : i ∈ {k : ι | s k = s i} := rfl
    have hne0 : ({k : ι | s k = s i} : Set ι).encard ≠ 0 :=
      Set.encard_ne_zero_of_mem hmem_i
    rcases hsimple.2 (s i) with h0 | h1
    · exfalso
      have hcast0 : ({k : ι | s k = s i} : Set ι).encard = 0 := by
        apply ENat.toENNReal_inj.mp
        rw [← hval', h0]
        simp
      exact hne0 hcast0
    · apply ENat.toENNReal_inj.mp
      rw [← hval', h1]
      simp
  have hs_inj : Function.Injective s := by
    intro i j hij
    obtain ⟨a, ha⟩ := Set.encard_eq_one.mp (hcard_singleton i)
    have hi : i ∈ {k : ι | s k = s i} := rfl
    have hj : j ∈ {k : ι | s k = s i} := by simp [hij]
    rw [ha] at hi hj
    simp only [Set.mem_singleton_iff] at hi hj
    exact hi.trans hj.symm
  have hsingleton_pos : ∀ i : ι, 0 < μ {s i} := by
    intro i
    have hval := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s
      (measurableSet_singleton (s i))
    rw [hs] at hval
    have hval' : μ {s i} = ({k : ι | s k = s i} : Set ι).encard := by simpa using hval
    rw [hval']
    have hpos : (0 : ℕ∞) < ({k : ι | s k = s i} : Set ι).encard :=
      Set.encard_pos.mpr ⟨i, rfl⟩
    exact (by simpa only [ENat.toENNReal_zero] using
      (ENat.toENNReal_lt (m := (0 : ℕ∞))
        (n := ({k : ι | s k = s i} : Set ι).encard)).mpr hpos)
  have hmemA : ∀ i : ι, s i ∈ A ↔ ‖s i‖ = ‖s i_min‖ := by
    intro i
    have hval := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard
      (B := Metric.ball (0 : E) ‖s i‖) s measurableSet_ball
    rw [hs] at hval
    change μ (Metric.ball 0 ‖s i‖) = 0 ↔ ‖s i‖ = ‖s i_min‖
    have hset : {j : ι | s j ∈ Metric.ball (0 : E) ‖s i‖} =
        {j : ι | ‖s j‖ < ‖s i‖} := by
      ext j
      simp [Metric.mem_ball, dist_zero_right]
    rw [hval, hset, ENat.toENNReal_eq_zero, Set.encard_eq_zero]
    constructor
    · intro hno
      have hle : ‖s i‖ ≤ ‖s i_min‖ := by
        by_contra hlt
        have hlt' : ‖s i_min‖ < ‖s i‖ := lt_of_not_ge hlt
        exact (Set.eq_empty_iff_forall_notMem.mp hno) i_min hlt'
      exact le_antisymm hle (hmin_all i)
    · intro heq
      rw [Set.eq_empty_iff_forall_notMem]
      intro j hj
      change ‖s j‖ < ‖s i‖ at hj
      have := hmin_all j
      linarith
  have hsetA : {i : ι | s i ∈ A} = {i_min} := by
    ext i
    change s i ∈ A ↔ i = i_min
    rw [hmemA i]
    constructor
    · intro heqnorm
      by_contra hne
      have hsi_ne : s i ≠ s i_min := fun h => hne (hs_inj h)
      have htie_pos : 0 < pairEvalKernel d μ (tiePairs d) := by
        rw [pairEvalKernel_apply_of_isBoundedlyFinite hbf]
        have hsub : ({s i} ×ˢ {s i_min} : Set (E × E)) ⊆ tiePairs d := by
          intro p hp
          simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
          rcases hp with ⟨hp1, hp2⟩
          exact ⟨by simpa [hp1, hp2] using hsi_ne,
            by simpa [hp1, hp2] using heqnorm⟩
        have hSigma : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
        have hpos : 0 < μ.prod μ ({s i} ×ˢ {s i_min}) := by
          rw [Measure.prod_prod]
          exact pos_iff_ne_zero.mpr
            (mul_ne_zero (ne_of_gt (hsingleton_pos i)) (ne_of_gt (hsingleton_pos i_min)))
        exact lt_of_lt_of_le hpos (measure_mono hsub)
      exact hnotie htie_pos
    · intro hi
      subst hi
      rfl
  rw [hcountA, hsetA]
  simp

/-- The inner integral over the Palm coordinate: shifting by `x` turns the origin-ball
condition into membership of `-x` in the Voronoi cell of the origin. -/
private lemma lintegral_voronoiCell_integrand_eq {d : ℕ} {T : Type*} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞}
    {z : Measure (EuclideanSpace ℝ (Fin d)) × T} (hz : z.1.IsBoundedlyFinite) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        f (Measure.vaddPair x z) *
          (if evalKernelVersion (S := EuclideanSpace ℝ (Fin d))
              (Measure.vaddPair x z).1 (Metric.ball 0 ‖x‖) = 0 then 1 else 0) ∂volume
      = ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B →
      Bornology.IsBounded ((a + ·) '' B) := fun a _ hB => isBounded_image_add_left a hB
  have hVmeas : MeasurableSet (voronoiCell z.1) := measurableSet_voronoiCell_of_isBoundedlyFinite hz
  have hcond : ∀ x : E,
      (evalKernelVersion (S := E) (Measure.vaddPair x z).1 (Metric.ball 0 ‖x‖) = 0) ↔
        -x ∈ voronoiCell z.1 := by
    intro x
    have hbf_shift : (Measure.vaddPair x z).1.IsBoundedlyFinite := by
      rw [show (Measure.vaddPair x z).1 = z.1.map (x + ·) from rfl]
      exact isBoundedlyFinite_map_add_left hz x
    have hmap : (Measure.vaddPair x z).1 (Metric.ball 0 ‖x‖) =
        z.1 (Metric.ball (-x) ‖-x‖) := by
      rw [show (Measure.vaddPair x z).1 = z.1.map (x + ·) from rfl]
      rw [Measure.map_apply (measurable_const_add x) measurableSet_ball]
      congr 1
      ext y
      simp [Metric.mem_ball, dist_eq_norm, add_comm]
    rw [evalKernelVersion_apply_of_isBoundedlyFinite hbf_shift, hmap]
    change z.1 (Metric.ball (-x) ‖-x‖) = 0 ↔ -x ∈ voronoiCell z.1
    rfl
  have hpoint : ∀ x : E,
      f (Measure.vaddPair x z) *
          (if evalKernelVersion (S := E) (Measure.vaddPair x z).1
              (Metric.ball 0 ‖x‖) = 0 then 1 else 0)
        = (voronoiCell z.1).indicator (fun y : E => f (Measure.vaddPair (-y) z)) (-x) := by
    intro x
    by_cases hx : -x ∈ voronoiCell z.1
    · have hx' : evalKernelVersion (S := E) (Measure.vaddPair x z).1
          (Metric.ball 0 ‖x‖) = 0 := (hcond x).mpr hx
      have hnn : (- -x : E) = x := neg_neg x
      rw [Set.indicator_of_mem hx]
      simp only [hnn]
      simp [hx']
    · have hx' : ¬ evalKernelVersion (S := E) (Measure.vaddPair x z).1
          (Metric.ball 0 ‖x‖) = 0 := fun h => hx ((hcond x).mp h)
      simp [Set.indicator, hx, hx']
  calc
    ∫⁻ x : E, f (Measure.vaddPair x z) *
        (if evalKernelVersion (S := E) (Measure.vaddPair x z).1
            (Metric.ball 0 ‖x‖) = 0 then 1 else 0) ∂volume
      = ∫⁻ x : E, (voronoiCell z.1).indicator
          (fun y : E => f (Measure.vaddPair (-y) z)) (-x) ∂volume :=
        lintegral_congr hpoint
    _ = ∫⁻ x : E, (voronoiCell z.1).indicator
          (fun y : E => f (Measure.vaddPair (-y) z)) x ∂volume :=
        lintegral_neg_eq_self _
    _ = ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume :=
        lintegral_indicator hVmeas _

/-- The inner integral over a simple point measure with a unique nearest point to the origin. -/
private lemma lintegral_originNearest_integrand_eq_of_ne_zero {d : ℕ} {T : Type*}
    [MeasurableSpace T]
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {t : T}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) (hsimple : μ.IsSimplePointMeasure)
    (hne : μ ≠ 0) (hnotie : ¬ 0 < pairEvalKernel d μ (tiePairs d)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        f (μ, t) * (if evalKernelVersion (S := EuclideanSpace ℝ (Fin d))
          μ (Metric.ball 0 ‖x‖) = 0 then 1 else 0) ∂μ
      = f (μ, t) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfun : Measurable fun x : E =>
      evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) :=
    (measurable_evalKernelVersion_ball_zero (d := d)).comp
      (measurable_const.prodMk measurable_id)
  have hAmeas : MeasurableSet {x : E |
      evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0} :=
    hfun (measurableSet_singleton 0)
  have hintegrand : (fun x : E => f (μ, t) *
        (if evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0 then 1 else 0)) =
      fun x : E => f (μ, t) * ({x : E |
        evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0}.indicator
          (1 : E → ℝ≥0∞) x) := by
    funext x
    by_cases hx : evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0 <;>
      simp [Set.indicator, hx]
  have hind : Measurable fun x : E =>
      ({x : E | evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0}.indicator
        (1 : E → ℝ≥0∞) x) :=
    (measurable_const : Measurable fun _ : E => (1 : ℝ≥0∞)).indicator hAmeas
  rw [hintegrand, lintegral_const_mul _ hind, lintegral_indicator_one hAmeas]
  have hset : {x : E | evalKernelVersion (S := E) μ (Metric.ball 0 ‖x‖) = 0} =
      {x : E | μ (Metric.ball 0 ‖x‖) = 0} := by
    ext x
    rw [evalKernelVersion_apply_of_isBoundedlyFinite hbf]
  rw [hset, originNearestCount_eq_of_simple_not_tie hbf hpt hsimple hne hnotie, mul_one]

/-- [kallenberg2021], Theorem 31.3 (ii): for a simple point process on `ℝ^d`,
`E{f(ζ); ξ ≠ 0} = E^ξ ∫_{V_0(ξ)} f(θ_{-x} ζ) dx`, where `V_0` is the Voronoi cell of
`0`. -/
theorem setLIntegral_ne_zero_eq_lintegral_voronoiCell {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    [SFinite P] (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume
        ∂(palmMeasure ξ η P) := by
  let E := EuclideanSpace ℝ (Fin d)
  let h : (Measure E × T) × E → ℝ≥0∞ := fun q =>
    f q.1 * if evalKernelVersion (S := E) q.1.1 (Metric.ball 0 ‖q.2‖) = 0 then 1 else 0
  have hh : Measurable h := measurable_voronoiIndicator (d := d) hf
  have hcamp := lintegral_palmMeasure_vaddPair (d := d)
    hξ.toIsRandomMeasure hη hst hh
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B →
      Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  have hc : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) := by
    simpa only [Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hae_bf : ∀ᵐ z ∂(palmMeasure ξ η P), z.1.IsBoundedlyFinite := by
    have h := ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ.toIsRandomMeasure hη hborn hc
    simpa only [palmMeasure] using h
  have hPalm : ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P) =
      ∫⁻ z, ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume
        ∂(palmMeasure ξ η P) := by
    apply lintegral_congr_ae
    filter_upwards [hae_bf] with z hz
    exact lintegral_voronoiCell_integrand_eq (d := d) (f := f) hz
  have hset_meas : MeasurableSet {ω : Ω | ξ ω ≠ 0} := by
    have hzero : MeasurableSet {μ : Measure E | μ = 0} :=
      (measurableSet_measure_ne_zero (E := E)).compl.congr (by ext μ; simp)
    exact hzero.compl.preimage hξ.toIsRandomMeasure.measurable
  have hnotie_ae : ∀ᵐ ω ∂P, ¬ 0 < pairEvalKernel d (ξ ω) (tiePairs d) := by
    rw [ae_iff]
    simpa only [not_not] using
      measure_set_tieKernel_eq_zero (d := d) hξ.toIsRandomMeasure hξ.ae_isPointMeasure hη hst
  have hRand_full : ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P =
      ∫⁻ ω, ({ω : Ω | ξ ω ≠ 0}.indicator (fun ω => f (ξ ω, η ω)) ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure, hsimple, hnotie_ae]
      with ω hbf hpt hsimp hnotie
    by_cases h0 : ξ ω = 0
    · have hinner0 : ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) = 0 := by
        rw [h0]
        simp
      rw [hinner0]
      simp [h0]
    · have hinnerf : ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) = f (ξ ω, η ω) := by
        have hEq := lintegral_originNearest_integrand_eq_of_ne_zero (d := d)
          (f := f) (μ := ξ ω) (t := η ω) hbf hpt hsimp h0 hnotie
        simpa only [h] using hEq
      rw [hinnerf]
      simp [h0]
  have hRand : ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P =
      ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P := by
    rw [hRand_full]
    exact lintegral_indicator hset_meas (fun ω => f (ξ ω, η ω))
  calc
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P
      = ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := hRand.symm
    _ = ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume
          ∂(palmMeasure ξ η P) := hcamp.symm
    _ = ∫⁻ z, ∫⁻ x in voronoiCell z.1, f (Measure.vaddPair (-x) z) ∂volume
          ∂(palmMeasure ξ η P) := hPalm

end Euclidean

end Kallenberg.Internal.PalmMeasures
