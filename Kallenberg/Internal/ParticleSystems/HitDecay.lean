/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
public import Kallenberg.Internal.ParticleSystems.SpatialShift
import Kallenberg.Internal.PointProcesses.PointMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Hit inequality, monotonicity and finite covers

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`: the
hitting bound by a mean measure, monotonicity and the limit of the hitting integrals, and the finite
cover estimate comparing balls of different radii. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section HitDecay

variable {d : ℕ}
  {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-! ### Measurability and translation of balls -/

private lemma measurable_measureTranslate (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ.translate y := by
  unfold Measure.translate
  exact Measure.measurable_map (fun z : EuclideanSpace ℝ (Fin d) => z + y)
    (measurable_add_const y)

private lemma measurableSet_hitBall (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} :=
  measurableSet_lt measurable_const
    (Measure.measurable_coe Metric.isOpen_ball.measurableSet)

private lemma measure_translate_ball (y x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (μ.translate y) (Metric.ball x r) = μ (Metric.ball (x - y) r) := by
  rw [Measure.translate, Measure.map_apply (measurable_add_const y)
    Metric.isOpen_ball.measurableSet]
  congr 1
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball]
  have h : z + y - x = z - (x - y) := by abel
  rw [dist_eq_norm, dist_eq_norm, h]

private lemma measurable_hitBall_eval (Q : Measure (Measure (EuclideanSpace ℝ (Fin d))))
    [IsFiniteMeasure Q] (r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      Q {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion μ (Metric.ball (x + c) r)} := by
  have hS : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) |
        0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion p.2 (Metric.ball (p.1 + c) r)} := by
    have hcomp : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) =>
        Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))
          p.2 (Metric.ball (p.1 + c) r) := by
      have hf : Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) =>
          (p.2, (p.1 + c, r)) :=
        measurable_snd.prodMk ((measurable_fst.add measurable_const).prodMk measurable_const)
      exact Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball.comp hf
    exact measurableSet_lt measurable_const hcomp
  simpa [Set.preimage] using (measurable_measure_prodMk_left (ν := Q) hS)

private lemma measurable_hitBall_of_ae_isBoundedlyFinite
    (Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))) [IsFiniteMeasure Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) (r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      Q {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (x + c) r)} := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
        Q {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (x + c) r)}) =
      fun x : EuclideanSpace ℝ (Fin d) =>
        Q {μ : Measure (EuclideanSpace ℝ (Fin d)) |
          0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion μ (Metric.ball (x + c) r)} := by
    funext x
    refine measure_congr ?_
    filter_upwards [hQ] with μ hμ
    rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ]
  rw [heq]
  exact measurable_hitBall_eval Q r c

private lemma lintegral_clusterIterate_ball [IsMarkovKernel ν]
    (hinv : IsShiftInvariantCluster ν) (n : ℕ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, clusterIterate ν n y {μ : Measure (EuclideanSpace ℝ (Fin d)) |
      0 < μ (Metric.ball x r)} =
      clusterHitIntegral ν n r := by
  let k := clusterIterate ν n
  have hkshift : IsShiftInvariantCluster k := SpatialShift.age hinv n
  have hky : k y = (k 0).map (Measure.translate y) := by
    simpa using hkshift 0 y
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      k y {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} =
      k 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (x - y) r)} := by
    intro x
    rw [hky, Measure.map_apply (measurable_measureTranslate y) (measurableSet_hitBall x r)]
    congr 1
    ext μ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [measure_translate_ball]
  have hstep : ∫⁻ x, k y {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} =
      ∫⁻ x, k 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (x - y) r)} :=
    lintegral_congr fun x => hpt x
  rw [hstep]
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u =>
    k 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball u r)}
  have hshift : (∫⁻ x, k 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
      0 < μ (Metric.ball (x - y) r)}) = ∫⁻ x, F (x + (-y)) := by
    refine lintegral_congr fun x => ?_
    rw [sub_eq_add_neg]
  rw [hshift, lintegral_add_right_eq_self F (-y)]
  rfl

/-! ### The hitting bound and the finite cover -/

/-- For a point measure `μ`, the probability that one generation charges a measurable set `B` is at
most the integral of the one-particle hitting probability against `μ`. -/
theorem HitDecay.bound [IsMarkovKernel ν] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : μ.IsPointMeasure) {B : Set (EuclideanSpace ℝ (Fin d))} (hm : MeasurableSet B) :
    clusterStepKernel ν μ {m | 0 < m B} ≤
      ∫⁻ x, ν x {m | 0 < m B} ∂μ := by
  classical
  have hbf : μ.IsBoundedlyFinite :=
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
  obtain ⟨ι, hcnt, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hp
  let : Countable ι := hcnt
  have hμ : μ = Measure.sum fun i => Measure.dirac (s i) := hs.symm
  have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := hμ ▸ hbf
  have hA : MeasurableSet {m : Measure (EuclideanSpace ℝ (Fin d)) | 0 < m B} :=
    measurableSet_lt measurable_const (Measure.measurable_coe hm)
  have hLHS : clusterStepKernel ν μ {m | 0 < m B} =
      (Measure.infinitePi fun i => ν (s i))
        {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (Measure.sum χ) B} := by
    rw [hμ, clusterStepKernel_sum_dirac (ν := ν) (s := s) hbf_sum,
      Measure.map_apply (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i) hA]
    rfl
  have hRHS : ∫⁻ x, ν x {m | 0 < m B} ∂μ =
      ∑' i, ν (s i) {m | 0 < m B} := by
    rw [hμ, lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    exact lintegral_dirac' (s i) (f := fun a => ν a {m | 0 < m B})
      ((Measure.measurable_coe hA).comp (Kernel.measurable ν))
  have hsub : {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (Measure.sum χ) B} ⊆
      ⋃ i, {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (χ i) B} := by
    intro χ hχ
    rw [Set.mem_ofPred_eq] at hχ
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    have hzero : (Measure.sum χ) B = 0 := by
      rw [Measure.sum_apply _ hm]
      exact ENNReal.tsum_eq_zero.mpr fun i =>
        le_antisymm (le_of_not_gt (hnot i)) bot_le
    exact hχ.ne' hzero
  calc clusterStepKernel ν μ {m | 0 < m B}
      = (Measure.infinitePi fun i => ν (s i))
          {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (Measure.sum χ) B} := hLHS
    _ ≤ (Measure.infinitePi fun i => ν (s i))
          (⋃ i, {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (χ i) B}) :=
        measure_mono hsub
    _ ≤ ∑' i, (Measure.infinitePi fun i => ν (s i))
          {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (χ i) B} :=
        measure_iUnion_le _
    _ = ∑' i, ν (s i) {m | 0 < m B} := by
        refine tsum_congr fun i => ?_
        have hpre : {χ : ι → Measure (EuclideanSpace ℝ (Fin d)) | 0 < (χ i) B} =
            (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => χ i) ⁻¹'
              {m : Measure (EuclideanSpace ℝ (Fin d)) | 0 < m B} := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hA,
          Measure.infinitePi_map_eval (μ := fun i => ν (s i)) i]
    _ = ∫⁻ x, ν x {m | 0 < m B} ∂μ := hRHS.symm

/-- A ball of radius `R` can be covered by finitely many balls of radius `r > 0`, hence the
hitting integral for `R` is at most a finite constant times the hitting integral for `r`. -/
theorem HitDecay.cover (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) {r : ℝ} (hr : 0 < r)
    (R : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ,
      clusterHitIntegral ν n R ≤ (N : ℝ≥0∞) * clusterHitIntegral ν n r := by
  classical
  by_cases hR : 0 < R
  · obtain ⟨t, -, htfin, hcover⟩ :=
      finite_cover_balls_of_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) hr
    let T : Finset (EuclideanSpace ℝ (Fin d)) := htfin.toFinset
    have hT : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        ⋃ c ∈ T, Metric.ball c r := by
      simpa [T, htfin.mem_toFinset] using hcover
    refine ⟨T.card, fun n => ?_⟩
    have hclusters : IsClusterKernel (clusterIterate ν n) :=
      ((clusterIterate_add hν hc).1 n).1
    have : IsMarkovKernel (clusterIterate ν n) := hclusters.isMarkovKernel
    have hQbf : ∀ᵐ μ ∂(clusterIterate ν n 0), μ.IsBoundedlyFinite :=
      hclusters.ae_isBoundedlyFinite 0
    have hmeasF : ∀ c : EuclideanSpace ℝ (Fin d), Measurable fun x : EuclideanSpace ℝ (Fin d) =>
        clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
          0 < μ (Metric.ball (x + c) r)} :=
      fun c => measurable_hitBall_of_ae_isBoundedlyFinite
        (clusterIterate ν n 0) hQbf r c
    have h_event : ∀ x : EuclideanSpace ℝ (Fin d),
        {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x R)} ⊆
        ⋃ c ∈ T, {μ : Measure (EuclideanSpace ℝ (Fin d)) |
          0 < μ (Metric.ball (x + c) r)} := by
      intro x μ hμ
      have hsub : Metric.ball x R ⊆ ⋃ c ∈ T, Metric.ball (x + c) r := by
        intro z hz
        have hz' : z - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          rw [Metric.mem_ball, dist_eq_norm] at hz
          exact hz.le
        obtain ⟨c, hcT, hzc⟩ := Set.mem_iUnion₂.mp (hT hz')
        refine Set.mem_iUnion₂.mpr ⟨c, hcT, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hzc ⊢
        have heq : z - (x + c) = (z - x) - c := by abel
        rw [heq]
        exact hzc
      have hpos : 0 < μ (⋃ c ∈ T, Metric.ball (x + c) r) :=
        lt_of_lt_of_le hμ (measure_mono hsub)
      by_contra hnot
      rw [Set.mem_iUnion₂] at hnot
      push Not at hnot
      have hzero : μ (⋃ c ∈ T, Metric.ball (x + c) r) = 0 := by
        refine le_antisymm ?_ bot_le
        calc μ (⋃ c ∈ T, Metric.ball (x + c) r)
            ≤ ∑ c ∈ T, μ (Metric.ball (x + c) r) := measure_biUnion_finset_le _ _
          _ = 0 := by
              refine Finset.sum_eq_zero fun c hc => ?_
              exact le_antisymm (le_of_not_gt (hnot c hc)) bot_le
      exact hpos.ne' hzero
    have h_bound_x : ∀ x : EuclideanSpace ℝ (Fin d),
        clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball x R)} ≤
          ∑ c ∈ T, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball (x + c) r)} := by
      intro x
      calc clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball x R)}
          ≤ clusterIterate ν n 0 (⋃ c ∈ T, {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball (x + c) r)}) :=
            measure_mono (h_event x)
        _ ≤ ∑ c ∈ T, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball (x + c) r)} :=
            measure_biUnion_finset_le _ _
    calc clusterHitIntegral ν n R
        = ∫⁻ x, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball x R)} := rfl
      _ ≤ ∫⁻ x, ∑ c ∈ T, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball (x + c) r)} :=
          lintegral_mono h_bound_x
      _ = ∑ c ∈ T, ∫⁻ x, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
            0 < μ (Metric.ball (x + c) r)} :=
          lintegral_finsetSum T fun c _ => hmeasF c
      _ = ∑ c ∈ T, clusterHitIntegral ν n r := by
          refine Finset.sum_congr rfl fun c _ => ?_
          let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u =>
            clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
              0 < μ (Metric.ball u r)}
          have htrans : ∫⁻ x, clusterIterate ν n 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
                0 < μ (Metric.ball (x + c) r)} = ∫⁻ x, F (x + c) := rfl
          rw [htrans, lintegral_add_right_eq_self F c]
          rfl
      _ = (T.card : ℝ≥0∞) * clusterHitIntegral ν n r := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · have hR0 : R ≤ 0 := le_of_not_gt hR
    refine ⟨0, fun n => ?_⟩
    have hball : ∀ x : EuclideanSpace ℝ (Fin d), Metric.ball x R = ∅ :=
      fun x => Metric.ball_eq_empty.mpr hR0
    have hzero : clusterHitIntegral ν n R = 0 := by
      unfold clusterHitIntegral
      have hset : ∀ x : EuclideanSpace ℝ (Fin d),
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x R)} = ∅ := by
        intro x
        simp [hball x]
      simp [hset]
    rw [hzero]
    exact bot_le

/-! ### Monotonicity and the limit of the hitting integrals -/

/-- [kallenberg2021], Lemma 30.21 (i): the hitting integral is non-increasing in the generation. -/
theorem antitone_clusterHitIntegral (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν)
    (hinv : IsShiftInvariantCluster ν) (r : ℝ) :
    Antitone fun n ↦ clusterHitIntegral ν n r := by
  refine antitone_nat_of_succ_le ?_
  intro n
  let k := clusterIterate ν n
  have hI := (clusterIterate_add hν hcrit).1 n
  have hk : IsClusterKernel k := hI.1
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have : IsMarkovKernel k := hk.isMarkovKernel
  let η : Measure (EuclideanSpace ℝ (Fin d)) := (ν 0).join
  have hη_univ : η Set.univ = 1 := by
    dsimp only [η]
    rw [Measure.join_apply MeasurableSet.univ]
    exact hcrit 0
  have : IsProbabilityMeasure η := ⟨by simp [hη_univ]⟩
  have hstep : clusterIterate ν (n + 1) 0 = (ν 0).bind (clusterStepKernel k) := by
    have h := congrArg (fun κ => κ 0) ((clusterIterate_add hν hcrit).2 1 n)
    rw [Kernel.comp_apply, add_comm 1 n] at h
    simpa [k, (clusterIterate_zero_and_one ν).2] using h
  have hmeasF : ∀ x : EuclideanSpace ℝ (Fin d), Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      k y {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} := by
    intro x
    exact (Measure.measurable_coe (measurableSet_hitBall x r)).comp (Kernel.measurable k)
  have hjoint_g : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      k p.2 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion μ (Metric.ball p.1 r)}) := by
    let K : Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (Measure (EuclideanSpace ℝ (Fin d))) := k.comap Prod.snd measurable_snd
    have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap k measurable_snd
    have hS : MeasurableSet {p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          Measure (EuclideanSpace ℝ (Fin d)) |
        0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion p.2 (Metric.ball p.1.1 r)} := by
      have hcomp : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          Measure (EuclideanSpace ℝ (Fin d)) =>
          Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))
            p.2 (Metric.ball p.1.1 r) := by
        have hf : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            Measure (EuclideanSpace ℝ (Fin d)) => (p.2, (p.1.1, r)) :=
          measurable_snd.prodMk ((measurable_fst.fst).prodMk measurable_const)
        exact Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball.comp hf
      exact measurableSet_lt measurable_const hcomp
    have hmeas := Kernel.measurable_kernel_prodMk_left (κ := K) hS
    simpa [K, Kernel.comap_apply] using hmeas
  have hfg : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        k p.2 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball p.1 r)}) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        k p.2 {μ : Measure (EuclideanSpace ℝ (Fin d)) |
          0 < Kallenberg.Internal.PalmMeasures.evalKernelVersion μ (Metric.ball p.1 r)}) := by
    funext p
    refine measure_congr ?_
    filter_upwards [hk.ae_isBoundedlyFinite p.2] with μ hμ
    rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ]
  have hae_f : AEMeasurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) =>
      k y {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)})
      (volume.prod η) := by
    change AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      k p.2 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball p.1 r)})
      (volume.prod η)
    rw [hfg]
    exact hjoint_g.aemeasurable
  calc clusterHitIntegral ν (n + 1) r
      = ∫⁻ x, ((ν 0).bind (clusterStepKernel k))
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} := by
          rw [clusterHitIntegral, hstep]
    _ = ∫⁻ x, ∫⁻ μ, clusterStepKernel k μ
          {μ' : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ' (Metric.ball x r)} ∂(ν 0) := by
          refine lintegral_congr fun x => ?_
          rw [Measure.bind_apply (measurableSet_hitBall x r)
            (Kernel.measurable (clusterStepKernel k)).aemeasurable]
    _ ≤ ∫⁻ x, ∫⁻ μ, ∫⁻ y, k y
          {μ' : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ' (Metric.ball x r)} ∂μ ∂(ν 0) := by
          refine lintegral_mono fun x => ?_
          refine lintegral_mono_ae ?_
          filter_upwards [hν.ae_isPointMeasure 0] with μ hμ
          exact HitDecay.bound (ν := k) (μ := μ) hμ Metric.isOpen_ball.measurableSet
    _ = ∫⁻ x, ∫⁻ y, k y
          {μ' : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ' (Metric.ball x r)} ∂η := by
          refine lintegral_congr fun x => ?_
          exact (Measure.lintegral_join (hmeasF x).aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, k y
          {μ' : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ' (Metric.ball x r)} ∂volume ∂η := by
          exact lintegral_lintegral_swap hae_f
    _ = ∫⁻ y, clusterHitIntegral ν n r ∂η := by
          refine lintegral_congr fun y => ?_
          exact lintegral_clusterIterate_ball hinv n r y
    _ = clusterHitIntegral ν n r := by
          rw [lintegral_const, hη_univ, mul_one]

/-- Check of `clusterHitLimit`: it is the limit of the hitting integrals. -/
theorem tendsto_clusterHitIntegral (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν)
    (hinv : IsShiftInvariantCluster ν) (r : ℝ) :
    Tendsto (fun n ↦ clusterHitIntegral ν n r) atTop (𝓝 (clusterHitLimit ν r)) := by
  simpa [clusterHitLimit] using
    tendsto_atTop_iInf (antitone_clusterHitIntegral hν hcrit hinv r)

/-- [kallenberg2021], Lemma 30.21 (ii): the limit is zero for all positive radii, or positive for
all positive radii. -/
theorem clusterHitLimit_eq_zero_or_pos (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν)
    (hinv : IsShiftInvariantCluster ν) :
    (∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0) ∨
      ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r := by
  by_cases h : ∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨r, hr, hne⟩ := h
    intro R hR
    by_contra hRpos
    have hR0 : clusterHitLimit ν R = 0 := le_antisymm (le_of_not_gt hRpos) bot_le
    obtain ⟨N, hN⟩ := HitDecay.cover hν hcrit hR r
    have hlimN : Tendsto (fun n => (N : ℝ≥0∞) * clusterHitIntegral ν n R) atTop (𝓝 0) := by
      have hlim := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞))
        (hm := tendsto_clusterHitIntegral hν hcrit hinv R) (hb := Or.inr (by simp))
      simpa [hR0] using hlim
    have hle0 : clusterHitLimit ν r ≤ 0 :=
      le_of_tendsto_of_tendsto' (tendsto_clusterHitIntegral hν hcrit hinv r) hlimN hN
    have hzero : clusterHitLimit ν r = 0 := le_antisymm hle0 bot_le
    exact hne hzero

end HitDecay

end Kallenberg.Internal.ParticleSystems
