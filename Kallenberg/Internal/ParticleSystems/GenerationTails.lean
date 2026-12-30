/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.SumTail
public import Kallenberg.Internal.ParticleSystems.StationaryLaws
public import Kallenberg.Internal.ParticleSystems.SparseBounds
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results: Uniform integrability from sparse mass

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.GenerationTails

open Kallenberg.Internal.ParticleSystems.PalmLimits

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- Uniform integrability of the generations: for every stationary point process of finite
intensity and every bounded Borel set `B`, the tail integrals of the number of points in `B` tend
to `0`, uniformly over the generations. -/
def IsUniformlyIntegrableGenerations (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))), IsStationaryPointLaw Q →
    Q.join (euclideanCube 1) < ∞ → ∀ B, MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun b : ℝ≥0 => ⨆ n, ∫⁻ μ in {μ | (b : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n)
        atTop (𝓝 0)

/-! ### The part of a number above a threshold -/

/-- The number `t` if it exceeds the threshold `k`, and `0` otherwise. -/
private noncomputable def cut (k t : ℝ≥0∞) : ℝ≥0∞ := (Set.Ioi k).indicator id t

private lemma measurable_cut (k : ℝ≥0∞) : Measurable (cut k) :=
  measurable_id.indicator measurableSet_Ioi

private lemma measurable_cut_apply {S : Type*} [MeasurableSpace S] {U : Set S}
    (hU : MeasurableSet U) (k : ℝ≥0∞) : Measurable fun m : Measure S => cut k (m U) :=
  (measurable_cut k).comp (Measure.measurable_coe hU)

private lemma cut_mono{k l s t : ℝ≥0∞} (hkl : k ≤ l) (hst : s ≤ t) : cut l s ≤ cut k t := by
  unfold cut
  by_cases h : l < s
  · rw [Set.indicator_of_mem (show s ∈ Set.Ioi l from h),
      Set.indicator_of_mem (show t ∈ Set.Ioi k from hkl.trans_lt (h.trans_le hst))]
    exact hst
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi l from h)]
    exact zero_le

private lemma cut_le (k t : ℝ≥0∞) : cut k t ≤ t := Set.indicator_le_self _ _ _

private lemma le_add_cut (k t : ℝ≥0∞) : t ≤ k + cut k t := by
  unfold cut
  by_cases h : k < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi k from h)]
    exact le_add_self
  · exact (not_lt.1 h).trans le_self_add

private lemma setLIntegral_eq_cut {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ≥0∞}
    (hX : Measurable X) (k : ℝ≥0∞) :
    ∫⁻ ω in {ω | k < X ω}, X ω ∂P = ∫⁻ ω, cut k (X ω) ∂P := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hX)]
  refine lintegral_congr fun ω => ?_
  by_cases h : k < X ω <;> simp [cut, Set.indicator, h]

/-! ### One population -/

/-- The bound for the clusters of age `n` rooted at the points of a fixed population `μ`. -/
private lemma population (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    (hi : IsShiftInvariantCluster ν) (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hb : μ.IsBoundedlyFinite)
    (hp : μ.IsPointMeasure) (k b : ℕ) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ∞) :
    ∫⁻ m, cut (k + g) (m U) ∂clusterStepKernel (clusterIterate ν n) μ ≤
      (∫⁻ x, ∫⁻ χ, cut k (χ U) ∂clusterIterate ν n x ∂μ) + ((2 * b : ℝ≥0∞) ^ 2 / g +
        2 * ∫⁻ y, cut b (μ {x | y + x ∈ U}) ∂(clusterIterate ν n 0).join) := by
  have hiter := (clusterIterate_add hν hc).1 n
  have : IsMarkovKernel (clusterIterate ν n) := hiter.1.isMarkovKernel
  have hρ : IsProbabilityMeasure (clusterIterate ν n 0).join :=
    ⟨by rw [Measure.join_apply MeasurableSet.univ]; exact hiter.2.1 0⟩
  have hR := LocalPopulations.average hν hc hi n U hU μ hb
  have hmean : ∫⁻ x, (clusterIterate ν n x).join U ∂μ ≤
      b + ∫⁻ y, cut b (μ {x | y + x ∈ U}) ∂(clusterIterate ν n 0).join := by
    rw [hR]
    calc _ ≤ ∫⁻ y, ((b : ℝ≥0∞) + cut b (μ {x | y + x ∈ U})) ∂(clusterIterate ν n 0).join :=
          lintegral_mono fun y => le_add_cut _ _
      _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hev : Measurable fun m : Measure (EuclideanSpace ℝ (Fin d)) => m U :=
    Measure.measurable_coe hU
  have hjoin : Measurable fun x => (clusterIterate ν n x).join U :=
    hev.comp (Measure.measurable_join.comp (Kernel.measurable _))
  have htail : Measurable fun x => ∫⁻ χ, cut k (χ U) ∂clusterIterate ν n x :=
    (Measure.measurable_lintegral ((measurable_cut _).comp hev)).comp (Kernel.measurable _)
  obtain ⟨ι, hι, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have hsum : Measurable fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp_rw [Measure.sum_apply _ hB]
    exact Measurable.tsum fun i => (Measure.measurable_coe hB).comp (measurable_pi_apply i)
  have hcoord : ∀ (i : ι) {f : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}, Measurable f →
      ∫⁻ χ, f (χ i) ∂(Measure.infinitePi fun i => clusterIterate ν n (s i)) =
        ∫⁻ m, f m ∂clusterIterate ν n (s i) := fun i f hf =>
    (measurePreserving_eval_infinitePi (fun i => clusterIterate ν n (s i)) i).lintegral_comp hf
  have hXm : ∀ i : ι, Measurable fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => χ i U :=
    fun i => hev.comp (measurable_pi_apply i)
  have hind : iIndepFun (fun (i : ι) (χ : ι → Measure (EuclideanSpace ℝ (Fin d))) => χ i U)
      (Measure.infinitePi fun i => clusterIterate ν n (s i)) :=
    iIndepFun_infinitePi (P := fun i => clusterIterate ν n (s i))
      (X := fun _ (m : Measure (EuclideanSpace ℝ (Fin d))) => m U) fun _ => hev
  have hmean' : ∑' i, ∫⁻ χ, χ i U ∂(Measure.infinitePi fun i => clusterIterate ν n (s i)) ≤
      b + ∫⁻ y, cut b ((Measure.sum fun i => Measure.dirac (s i)) {x | y + x ∈ U})
        ∂(clusterIterate ν n 0).join := by
    refine le_trans (le_of_eq ?_) hmean
    rw [lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    rw [lintegral_dirac' _ hjoin, Measure.join_apply hU]
    exact hcoord i hev
  have key := SumTail.bound hXm hind k b hg hg' hmean'
  rw [setLIntegral_eq_cut (Measurable.tsum hXm)] at key
  rw [clusterStepKernel_sum_dirac _ hb,
    lintegral_map (measurable_cut_apply hU _) hsum, lintegral_sum_measure]
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · exact lintegral_congr fun χ => by rw [Measure.sum_apply _ hU]
  · congr 1
    refine tsum_congr fun i => ?_
    rw [setLIntegral_eq_cut (hXm i), lintegral_dirac' _ htail]
    exact hcoord i ((measurable_cut _).comp hev)

/-! ### The two averages over the initial population -/

private lemma add_mem_ball_iff (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    {x | y + x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r} = Metric.ball (-y) r := by
  ext x
  simp [Metric.mem_ball, dist_eq_norm, add_comm]

/-- The tail of the mass of a shifted ball, averaged over the shift and over a stationary
population, is the tail for the ball centered at the origin. -/
private lemma lintegral_shifted {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsStationaryPointLaw Q) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (r : ℝ) (b : ℝ≥0∞) :
    ∫⁻ μ, ∫⁻ y, cut b (μ {x | y + x ∈ Metric.ball 0 r}) ∂ρ ∂Q =
      ∫⁻ μ, cut b (μ (Metric.ball 0 r)) ∂Q := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let ev := Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))
  have hbf : ∀ᵐ μ ∂Q, ev μ = μ := hQ.isPointProcess.ae_isBoundedlyFinite.mono fun μ hμ =>
    Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ
  have hmeas : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      cut b (ev p.1 (Metric.ball (-p.2) r)) :=
    (measurable_cut b).comp ((Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball
      (S := EuclideanSpace ℝ (Fin d))).comp
        (measurable_fst.prodMk (measurable_snd.neg.prodMk measurable_const)))
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ μ, cut b (μ (Metric.ball (-y) r)) ∂Q = ∫⁻ μ, cut b (μ (Metric.ball 0 r)) ∂Q := by
    intro y
    have hf : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
        cut b (μ (Metric.ball 0 r)) :=
      (measurable_cut b).comp (Measure.measurable_coe measurableSet_ball)
    have h := ((hQ.isStationaryRandomMeasure.identDistrib_translate y).comp hf).lintegral_eq
    simp only [Function.comp_def] at h
    rw [← h]
    refine lintegral_congr fun μ => ?_
    rw [Measure.translate, Measure.map_apply (measurable_add_const y) measurableSet_ball,
      ← add_mem_ball_iff]
    simp only [Set.preimage, add_comm]
  simp_rw [add_mem_ball_iff]
  calc ∫⁻ μ, ∫⁻ y, cut b (μ (Metric.ball (-y) r)) ∂ρ ∂Q
      = ∫⁻ μ, ∫⁻ y, cut b (ev μ (Metric.ball (-y) r)) ∂ρ ∂Q :=
        lintegral_congr_ae (hbf.mono fun μ hμ => by simp only [hμ])
    _ = ∫⁻ y, ∫⁻ μ, cut b (ev μ (Metric.ball (-y) r)) ∂Q ∂ρ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ y, ∫⁻ μ, cut b (μ (Metric.ball (-y) r)) ∂Q ∂ρ :=
        lintegral_congr fun y => lintegral_congr_ae (hbf.mono fun μ hμ => by simp only [hμ])
    _ = ∫⁻ μ, cut b (μ (Metric.ball 0 r)) ∂Q := by
        simp_rw [hinner]
        rw [lintegral_const, measure_univ, mul_one]

/-- The individual tails, averaged over the position of the root, are bounded by the sparse mass
that is lost. -/
private lemma lintegral_root (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    (hi : IsShiftInvariantCluster ν) {r : ℝ} (n k : ℕ) :
    ∫⁻ x, ∫⁻ χ, cut k (χ (Metric.ball 0 r)) ∂clusterIterate ν n x ≤
      SparseBounds.ballVolume d r * (1 - truncatedMean ν (2 * r) n k) := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have hev : ∀ x : EuclideanSpace ℝ (Fin d), Measurable
      fun m : Measure (EuclideanSpace ℝ (Fin d)) => m (Metric.ball x r) :=
    fun x => Measure.measurable_coe measurableSet_ball
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ χ, cut k (χ (Metric.ball 0 r)) ∂clusterIterate ν n x =
        ∫⁻ χ, cut k (χ (Metric.ball (-x) r)) ∂clusterIterate ν n 0 := by
    intro x
    have hx : clusterIterate ν n x = (clusterIterate ν n 0).map (Measure.translate x) := by
      simpa using SpatialShift.age hi n 0 x
    have hT : Measurable (Measure.translate x :
        Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d))) := by
      unfold Measure.translate
      exact Measure.measurable_map _ (measurable_add_const x)
    rw [hx, lintegral_map (measurable_cut_apply measurableSet_ball _) hT]
    refine lintegral_congr fun χ => ?_
    rw [Measure.translate, Measure.map_apply (measurable_add_const x) measurableSet_ball,
      ← add_mem_ball_iff]
    simp only [Set.preimage, add_comm]
  simp_rw [hshift]
  rw [lintegral_neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun x => ∫⁻ χ, cut k (χ (Metric.ball x r)) ∂clusterIterate ν n 0)]
  refine le_trans (le_of_eq ?_) (SparseBounds.tail hν hc n k)
  exact lintegral_congr fun x => (setLIntegral_eq_cut (hev x) _).symm

/-- The bound for one generation. -/
private lemma generation (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    (hi : IsShiftInvariantCluster ν) {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsStationaryPointLaw Q) (hf : Q.join (euclideanCube 1) < ∞) {r : ℝ}
    (n k b : ℕ) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ∞) :
    ∫⁻ m, cut (k + g) (m (Metric.ball 0 r)) ∂clusterLaw ν Q n ≤
      Q.join (euclideanCube 1) * (SparseBounds.ballVolume d r * (1 - truncatedMean ν (2 * r) n k)) +
        ((2 * b : ℝ≥0∞) ^ 2 / g + 2 * ∫⁻ μ, cut b (μ (Metric.ball 0 r)) ∂Q) := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hiter := (clusterIterate_add hν hc).1 n
  have hρ : IsProbabilityMeasure (clusterIterate ν n 0).join :=
    ⟨by rw [Measure.join_apply MeasurableSet.univ]; exact hiter.2.1 0⟩
  have hU : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := measurableSet_ball
  have hev : Measurable fun m : Measure (EuclideanSpace ℝ (Fin d)) => m (Metric.ball 0 r) :=
    Measure.measurable_coe hU
  have htail : Measurable fun x => ∫⁻ χ, cut k (χ (Metric.ball 0 r)) ∂clusterIterate ν n x :=
    (Measure.measurable_lintegral ((measurable_cut _).comp hev)).comp (Kernel.measurable _)
  have hjoin : Q.join = Q.join (euclideanCube 1) •
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure
      hQ.isStationaryRandomMeasure
    simp only [Measure.join_eq_bind] at h ⊢
    exact h
  rw [(clusterLaw_eq_bind_clusterStepKernel_clusterIterate hν hc hi hQ hf n).2,
    Measure.lintegral_bind (Kernel.aemeasurable _) (measurable_cut_apply hU _).aemeasurable]
  calc _ ≤ ∫⁻ μ, ((∫⁻ x, ∫⁻ χ, cut k (χ (Metric.ball 0 r)) ∂clusterIterate ν n x ∂μ) +
          ((2 * b : ℝ≥0∞) ^ 2 / g + 2 * ∫⁻ y, cut b (μ {x | y + x ∈ Metric.ball 0 r})
            ∂(clusterIterate ν n 0).join)) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ.isPointProcess.ae_isBoundedlyFinite,
          hQ.isPointProcess.ae_isPointMeasure] with μ hb hp
        exact population hν hc hi n hU hb hp k b hg hg'
    _ = (∫⁻ x, ∫⁻ χ, cut k (χ (Metric.ball 0 r)) ∂clusterIterate ν n x ∂Q.join) +
          ((2 * b : ℝ≥0∞) ^ 2 / g + 2 * ∫⁻ μ, cut b (μ (Metric.ball 0 r)) ∂Q) := by
        rw [lintegral_add_left (Measure.measurable_lintegral htail),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_shifted hQ,
          Measure.lintegral_join htail.aemeasurable]
    _ ≤ _ := by
        gcongr
        conv_lhs => rw [hjoin]
        rw [lintegral_smul_measure, smul_eq_mul]
        gcongr
        exact lintegral_root hν hc hi n k

/-! ### The limit -/

/-- The cluster of age zero is one point, which is retained as soon as `1 ≤ k`. -/
private lemma one_le_a_zero (hν : IsClusterKernel ν) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ truncatedMean ν r 0 k := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have h0 : clusterIterate ν 0 0 =
      Measure.dirac (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
    (clusterIterate_zero_and_one ν).1 0
  have hae : ∀ᵐ χ ∂clusterIterate ν 0 0, χ Set.univ = 1 := by
    have hs : MeasurableSet {χ : Measure (EuclideanSpace ℝ (Fin d)) | χ Set.univ = 1} :=
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
    rw [h0, ae_dirac_iff hs]
    simp
  have : IsProbabilityMeasure (clusterIterate ν 0 0) := by rw [h0]; infer_instance
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂clusterIterate ν 0 0 := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae (hae.mono fun χ hχ => ?_)
      have hset : {x | χ (Metric.ball x r) ≤ (k : ℝ≥0∞)} = Set.univ :=
        Set.eq_univ_of_forall fun x => (measure_mono (Set.subset_univ _)).trans
          (hχ.le.trans (by exact_mod_cast hk))
      rw [Measure.sparsePart, hset, Measure.restrict_univ, hχ]

/-- The tails of the initial population tend to `0`. -/
private lemma tendsto_initial {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (hf : Q.join U ≠ ∞) :
    Tendsto (fun j : ℕ => ∫⁻ μ, cut j (μ U) ∂Q) atTop (𝓝 0) := by
  have hev : Measurable fun m : Measure (EuclideanSpace ℝ (Fin d)) => m U :=
    Measure.measurable_coe hU
  rw [Measure.join_apply hU] at hf
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q)
    (F := fun (j : ℕ) μ => cut j (μ U)) (f := fun _ => 0) (fun μ => μ U)
    (fun j => (measurable_cut _).comp hev) (fun j => ae_of_all _ fun μ => cut_le _ _) hf ?_
  · simpa using h
  · filter_upwards [ae_lt_top hev hf] with μ hμ
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hμ.ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    have hle : μ U ≤ (j : ℝ≥0∞) := hN.le.trans (by exact_mod_cast hj)
    exact (Set.indicator_of_notMem (show μ U ∉ Set.Ioi (j : ℝ≥0∞) from not_lt.2 hle) _).symm

/-- Uniform integrability from sparse mass: if, for every radius, the mean mass retained by the
truncation at level `k` tends to `1` as `k → ∞`, uniformly over the positive ages, then the numbers
of points of the generations in a bounded Borel set are uniformly integrable, for every initial
stationary point process of finite intensity. -/
theorem ui (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    (ha : ∀ r : ℝ, 0 < r → Tendsto (fun k => ⨅ n, truncatedMean ν r (n + 1) k) atTop (𝓝 1)) : IsUniformlyIntegrableGenerations ν := by
  intro Q hQ hf B hB hBb
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  obtain ⟨r, hr, hBr⟩ := hBb.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin d))
  have hU : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := measurableSet_ball
  have hV : SparseBounds.ballVolume d r ≠ ∞ := measure_ball_lt_top.ne
  have hQU : Q.join (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ∞ := by
    have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure (P := Q)
      (hξ := hQ.isStationaryRandomMeasure)
    have hjoin : Q.join = Q.join (euclideanCube 1) •
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simp only [Measure.join_eq_bind] at h ⊢
      exact h
    rw [hjoin, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hf.ne hV
  let F : ℕ → ℝ≥0∞ := fun j => Q.join (euclideanCube 1) *
      (SparseBounds.ballVolume d r * (1 - ⨅ n, truncatedMean ν (2 * r) (n + 1) j)) +
    ((2 * j : ℝ≥0∞) ^ 2 / (j : ℝ≥0∞) ^ 3 + 2 * ∫⁻ μ, cut j (μ (Metric.ball 0 r)) ∂Q)
  have hloss : Tendsto (fun j : ℕ => 1 - ⨅ n, truncatedMean ν (2 * r) (n + 1) j) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop))
      (ha (2 * r) (by positivity)) (Or.inl ENNReal.one_ne_top)
    simpa using h
  have hgap : Tendsto (fun j : ℕ => (2 * j : ℝ≥0∞) ^ 2 / (j : ℝ≥0∞) ^ 3) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_div (a := (4 : ℝ≥0∞)) ENNReal.tendsto_nat_nhds_top
      (Or.inr ENNReal.ofNat_ne_top)
    rw [ENNReal.div_top] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hj2 : (j : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 hj0
    have hj2' : (j : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top j)
    rw [show (2 * j : ℝ≥0∞) ^ 2 = (j : ℝ≥0∞) ^ 2 * 4 by ring,
      show (j : ℝ≥0∞) ^ 3 = (j : ℝ≥0∞) ^ 2 * j by ring,
      ENNReal.mul_div_mul_left _ _ hj2 hj2']
  have hF : Tendsto F atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul hloss (Or.inr hV)) (Or.inr hf.ne)
    have h2 := ENNReal.Tendsto.const_mul (tendsto_initial hU hQU)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa [F] using h1.add (hgap.add h2)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨j, hjε, hj⟩ := ((ENNReal.tendsto_nhds_zero.1 hF ε hε).and (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_ge_atTop ((j : ℝ≥0) + (j : ℝ≥0) ^ 3)] with t ht
  refine iSup_le fun n => le_trans ?_ hjε
  have hj0 : (0 : ℝ≥0∞) < (j : ℝ≥0∞) := by exact_mod_cast hj
  have hthr : (j : ℝ≥0∞) + (j : ℝ≥0∞) ^ 3 ≤ t := by exact_mod_cast ht
  have hloss' : 1 - truncatedMean ν (2 * r) n j ≤ 1 - ⨅ n, truncatedMean ν (2 * r) (n + 1) j := by
    cases n with
    | zero => rw [tsub_eq_zero_of_le (one_le_a_zero hν (2 * r) hj)]; exact zero_le
    | succ n => exact tsub_le_tsub_left (iInf_le (fun n => truncatedMean ν (2 * r) (n + 1) j) n) 1
  calc ∫⁻ μ in {μ | (t : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n
      = ∫⁻ μ, cut t (μ B) ∂clusterLaw ν Q n := setLIntegral_eq_cut (Measure.measurable_coe hB) _
    _ ≤ ∫⁻ μ, cut (j + (j : ℝ≥0∞) ^ 3) (μ (Metric.ball 0 r)) ∂clusterLaw ν Q n :=
        lintegral_mono fun μ => cut_mono hthr (measure_mono hBr)
    _ ≤ _ := generation hν hc hi hQ hf n j j (ENNReal.pow_pos hj0 3)
        (ENNReal.pow_lt_top (ENNReal.natCast_lt_top j))
    _ ≤ F j := by
        simp only [F]
        gcongr

end Kallenberg.Internal.ParticleSystems.GenerationTails
