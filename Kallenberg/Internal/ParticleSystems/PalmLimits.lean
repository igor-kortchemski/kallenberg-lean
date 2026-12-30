/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PalmCenter
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Decreasing events for any increasing coupling

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

/-- [kallenberg2021], proof of Theorem 30.25: the mean size of the truncated cluster, read on the
Palm tree: `E ‖χ_n^{r,k}‖ = P{η_n B_0^r ≤ k}`. This is a check of `sparsePart` and of
`centeredPalmLaw`: in both the selected point is counted. -/
theorem lintegral_sparsePart_eq_measure_ball_le {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) (r : ℝ) (k : ℕ) :
    ∫⁻ χ, χ.sparsePart r k Set.univ ∂Q = centeredPalmLaw Q {μ | μ (Metric.ball 0 r) ≤ k} := by
  have hS : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} :=
    measurableSet_le (Measure.measurable_coe measurableSet_ball) measurable_const
  have hg : Measurable ({μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}.indicator
      (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS]
  rw [(lintegral_centeredPalmPair (f := fun _ => 0)
    (g := {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}.indicator
      (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) hQ measurable_const hg).2]
  refine (lintegral_congr_ae ?_).symm
  filter_upwards [hQ] with μ hμ
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) => μ (Metric.ball x r) := by
    have h := (Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball (S := EuclideanSpace ℝ (Fin d))).comp
      (f := fun x : EuclideanSpace ℝ (Fin d) => (μ, (x, r)))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    simpa only [Function.comp_def, Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ] using h
  have hT : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)} :=
    measurableSet_le hmeas measurable_const
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}.indicator
        (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (μ.translate (-x)) =
      ({x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)}).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x := by
    intro x
    have hball : (μ.translate (-x)) (Metric.ball 0 r) = μ (Metric.ball x r) := by
      rw [Measure.translate, Measure.map_apply (measurable_add_const (-x)) measurableSet_ball]
      congr 1
      ext y
      simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    by_cases hx : μ (Metric.ball x r) ≤ (k : ℝ≥0∞)
    · have hx' : μ.translate (-x) ∈ {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} := by
        rw [Set.mem_ofPred_eq, hball]
        exact hx
      rw [Set.indicator_of_mem (s := {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}) hx',
        Set.indicator_of_mem (s := {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)})
          (show x ∈ {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)} from hx)]
      simp
    · have hx' : μ.translate (-x) ∉ {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} := by
        rw [Set.mem_ofPred_eq, hball]
        exact hx
      rw [Set.indicator_of_notMem (s := {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}) hx',
        Set.indicator_of_notMem (s := {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)})
          (show x ∉ {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)} from hx)]
  calc ∫⁻ x, {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)}.indicator
        (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (μ.translate (-x)) ∂μ
      = ∫⁻ x, ({x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)}).indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x ∂μ := lintegral_congr hinner
    _ = μ {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)} := lintegral_indicator_one hT
    _ = (μ.restrict {x : EuclideanSpace ℝ (Fin d) | μ (Metric.ball x r) ≤ (k : ℝ≥0∞)}) Set.univ :=
        (Measure.restrict_apply_univ _).symm
    _ = μ.sparsePart r k Set.univ := rfl

namespace PalmLimits

/-- The centered Palm law of a law carried by boundedly finite measures is carried by boundedly
finite measures. -/
theorem ae_isBoundedlyFinite_centeredPalmLaw {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    ∀ᵐ μ ∂centeredPalmLaw Q, μ.IsBoundedlyFinite := by
  rw [ae_iff]
  have hS : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have hSc : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | ¬ μ.IsBoundedlyFinite} := hS.compl
  rw [← lintegral_indicator_one hSc]
  have hg : Measurable ({μ : Measure (EuclideanSpace ℝ (Fin d)) | ¬ μ.IsBoundedlyFinite}.indicator
      (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) := measurable_one.indicator hSc
  rw [(lintegral_centeredPalmPair (f := fun _ => 0)
    (g := {μ : Measure (EuclideanSpace ℝ (Fin d)) | ¬ μ.IsBoundedlyFinite}.indicator
      (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) hQ measurable_const hg).2]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hQ] with μ hμ
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine ae_of_all _ fun x => ?_
  have hbf : (μ.translate (-x)).IsBoundedlyFinite := by
    simpa [Measure.translate, add_comm] using Kallenberg.Internal.PalmMeasures.isBoundedlyFinite_map_add_left hμ (-x)
  exact Set.indicator_of_notMem (by simpa using hbf) _

variable {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- The mean size of the truncated cluster of age `n`: `E ‖χ_n^{r,k}‖`. -/
noncomputable def truncatedMean (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))) (r : ℝ) (n k : ℕ) : ℝ≥0∞ :=
  ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0

/-- For a critical cluster kernel with a Palm tree `(η_n)`, the mean truncated masses of the cluster
converge to the probabilities of the Palm tree staying at most `k` in the ball `B_0^r`, and the
infima of the successor means converge to the probability that the supremum over `n` is finite. -/
theorem limits (hk : IsClusterKernel ν) (hc : IsCriticalCluster ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (h : IsPalmTree ν η P) (r : ℝ) :
    IsProbabilityMeasure P ∧
      (∀ k, Tendsto (fun n => truncatedMean ν r n k) atTop (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ k}))) ∧
      Tendsto (fun k => ⨅ n, truncatedMean ν r (n + 1) k) atTop (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞})) := by
  have hiter := clusterIterate_add hk hc
  have hQn : ∀ n, ∀ᵐ μ ∂clusterIterate ν n 0, μ.IsBoundedlyFinite :=
    fun n => (hiter.1 n).1.ae_isBoundedlyFinite 0
  have hProbP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hmap : (P.map (η 0)) Set.univ = P Set.univ := by
      rw [Measure.map_apply_of_aemeasurable (h.hasLaw 0).aemeasurable MeasurableSet.univ]
      simp
    have h0 : clusterIterate ν 0 0 = Measure.dirac (Measure.dirac 0) := by
      rw [clusterIterate, Kernel.comap_apply, pow_zero]
      exact Kernel.id_apply (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    rw [← hmap, (h.hasLaw 0).map_eq]
    have hcentered : centeredPalmLaw (clusterIterate ν 0 0) Set.univ =
        ∫⁻ μ, ∫⁻ x, (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (μ.translate (-x)) ∂μ ∂clusterIterate ν 0 0 := by
      rw [← lintegral_one (μ := centeredPalmLaw (clusterIterate ν 0 0))]
      exact (lintegral_centeredPalmPair (f := fun _ => 0)
        (g := fun _ : Measure (EuclideanSpace ℝ (Fin d)) => 1) (hQn 0) measurable_const measurable_const).2
    rw [hcentered]
    simp only [Pi.one_apply, lintegral_one]
    rw [h0]
    rw [lintegral_dirac' _ (Measure.measurable_coe MeasurableSet.univ)]
    simp
  have hbf_η : ∀ n, ∀ᵐ ω ∂P, (η n ω).IsBoundedlyFinite := by
    intro n
    have hlaw : ∀ᵐ μ ∂centeredPalmLaw (clusterIterate ν n 0), μ.IsBoundedlyFinite :=
      ae_isBoundedlyFinite_centeredPalmLaw (hQn n)
    rw [← (h.hasLaw n).map_eq] at hlaw
    exact (ae_map_iff (h.hasLaw n).aemeasurable
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d)))).1 hlaw
  have ha_eq : ∀ n k, truncatedMean ν r n k = P {ω | η n ω (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} := by
    intro n k
    rw [truncatedMean, lintegral_sparsePart_eq_measure_ball_le (hQn n) r k]
    have hS : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} :=
      measurableSet_le (Measure.measurable_coe measurableSet_ball) measurable_const
    exact ((h.hasLaw n).measure_eq hS).symm
  have ha_anti : ∀ k, Antitone (fun n => truncatedMean ν r n k) := by
    intro k m n hmn
    change truncatedMean ν r n k ≤ truncatedMean ν r m k
    rw [ha_eq m k, ha_eq n k]
    refine measure_mono_ae ?_
    filter_upwards [h.ae_monotone] with ω hmon h
    exact (Measure.le_iff.1 (hmon hmn) (Metric.ball 0 r) measurableSet_ball).trans h
  have hlim_k : ∀ k, Tendsto (fun n => truncatedMean ν r n k) atTop (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)})) := by
    intro k
    let b : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)) (η n ω) (Metric.ball 0 r)
    have hb_meas : ∀ n, Measurable (b n) := by
      intro n
      exact (Kallenberg.Internal.PalmMeasures.measurable_evalKernelVersion_ball (S := EuclideanSpace ℝ (Fin d))).comp
        (f := fun ω => (η n ω, ((0 : EuclideanSpace ℝ (Fin d)), r)))
        ((h.measurable n).prodMk (measurable_const.prodMk measurable_const))
    have hb_eq : ∀ n, ∀ᵐ ω ∂P, b n ω = η n ω (Metric.ball 0 r) := fun n =>
      (hbf_η n).mono fun ω hω => by
        simp only [b, Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hω]
    have hb_all : ∀ᵐ ω ∂P, ∀ j, b j ω = η j ω (Metric.ball 0 r) := by
      rw [eventually_countable_forall]
      exact hb_eq
    let E : ℕ → Set Ω := fun n => {ω | ∀ j ≤ n, b j ω ≤ (k : ℝ≥0∞)}
    have hE_meas : ∀ n, MeasurableSet (E n) := by
      intro n
      have hEq : E n = ⋂ j ∈ Finset.range (n + 1), {ω | b j ω ≤ (k : ℝ≥0∞)} := by
        ext ω
        simp [E, Finset.mem_range]
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hb_meas j) measurable_const
    have hE_anti : Antitone E := by
      intro m n hmn ω hω j hj
      exact hω j (le_trans hj hmn)
    have hE_prob : ∀ n, P (E n) = truncatedMean ν r n k := by
      intro n
      have h1 : P (E n) = P {ω | η n ω (Metric.ball 0 r) ≤ (k : ℝ≥0∞)} := by
        refine measure_congr ?_
        filter_upwards [h.ae_monotone, hb_all] with ω hmon hbeq
        simp only [Set.mem_ofPred_eq, E]
        apply propext
        constructor
        · intro h
          simpa [hbeq n] using h n (le_refl n)
        · intro h j hj
          rw [hbeq j]
          exact (Measure.le_iff.1 (hmon hj) (Metric.ball 0 r) measurableSet_ball).trans h
      rw [h1, ← ha_eq n k]
    have hInter : P (⋂ n, E n) = P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} := by
      refine measure_congr ?_
      filter_upwards [hb_all] with ω hbeq
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
      apply propext
      constructor
      · intro h
        rw [iSup_le_iff]
        intro j
        simpa [hbeq j] using h j j (le_refl j)
      · intro h n j hj
        have hj' := (iSup_le_iff.1 h) j
        simpa [hbeq j] using hj'
    have hfin : ∃ n, P (E n) ≠ ∞ := by
      refine ⟨0, ne_of_lt ?_⟩
      have hle : P (E 0) ≤ P Set.univ := measure_mono (Set.subset_univ _)
      rw [hProbP.measure_univ] at hle
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have htend : Tendsto (fun n => P (E n)) atTop (𝓝 (P (⋂ n, E n))) :=
      tendsto_measure_iInter_atTop (fun n => (hE_meas n).nullMeasurableSet) hE_anti hfin
    rw [hInter] at htend
    have hfun : (fun n => P (E n)) = (fun n => truncatedMean ν r n k) := funext hE_prob
    rwa [hfun] at htend
  have hsuccessor : ∀ k, (⨅ n, truncatedMean ν r (n + 1) k) = P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} := by
    intro k
    have hant : Antitone (fun n => truncatedMean ν r (n + 1) k) :=
      fun m n hmn => ha_anti k (Nat.add_le_add_right hmn 1)
    have hlim1 : Tendsto (fun n => truncatedMean ν r (n + 1) k) atTop (𝓝 (⨅ n, truncatedMean ν r (n + 1) k)) :=
      tendsto_atTop_iInf hant
    have hlim2 : Tendsto (fun n => truncatedMean ν r (n + 1) k) atTop
        (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)})) :=
      (tendsto_add_atTop_iff_nat 1).2 (hlim_k k)
    exact tendsto_nhds_unique hlim1 hlim2
  have hmono : Monotone (fun k : ℕ => {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)}) := by
    intro m n hmn ω hω
    exact hω.trans (by exact_mod_cast hmn : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞))
  have hUnion : (⋃ k : ℕ, {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)}) =
      {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.trans_lt (ENNReal.natCast_lt_top k)
    · intro hlt
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ne_of_lt hlt)
      exact ⟨k, le_of_lt hk⟩
  have htend_union : Tendsto (fun k : ℕ => P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)}) atTop
      (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞})) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hmono
    rwa [hUnion] at h
  refine ⟨hProbP, hlim_k, ?_⟩
  have hfun : (fun k : ℕ => ⨅ n, truncatedMean ν r (n + 1) k) =
      (fun k : ℕ => P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)}) := funext hsuccessor
  rw [hfun]
  exact htend_union

end PalmLimits

end Kallenberg.Internal.ParticleSystems
