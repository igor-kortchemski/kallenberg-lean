/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexSetAlmostSureAverages
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.Internal.ErgodicTheory.VagueConvergenceSubsequences
public import Kallenberg.Internal.ErgodicTheory.WeightAverageL1Convergence

/-! # Auxiliary results: Averages with weight functions, convergence in probability without moments

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SampleAverages`.

The proof reduces to random measures of finite mean by two truncations, which commute with the
translations: `truncateByBall k μ` keeps the points whose unit ball has mass at most `k`, and
`truncateByValue F r μ` keeps `μ` if `F μ ≤ r`, for an invariant `F`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ}

/-! ### Truncation by the mass of the unit balls -/

/-- The set of the points whose open unit ball has mass at most `k` for the measure `μ`. -/
def lightPoints (k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | μ (Metric.ball x 1) ≤ k}

/-- The restriction of the measure `μ` to the points whose open unit ball has mass at most `k`. Used
for [kallenberg2021], Theorem 30.11. -/
noncomputable def truncateByBall (k : ℕ) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ : Measure (EuclideanSpace ℝ (Fin d))).restrict (lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d))))

/-- The mass of the open unit ball centered at `x` is a jointly measurable function of the measure
and of `x`. -/
theorem measurable_apply_ball_one :
    Measurable fun p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      (p.1 : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball p.2 1) := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := EuclideanSpace ℝ (Fin d))
  have ht : MeasurableSet {q : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      dist q.2 q.1.2 < 1} :=
    measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  exact Kernel.measurable_kernel_prodMk_left
    (κ := (BoundedlyFiniteMeasure.evalKernel (S := EuclideanSpace ℝ (Fin d))).comap Prod.fst measurable_fst) ht

/-- The set of the light points is measurable in the pair of the measure and the point. -/
private lemma measurableSet_prod_lightPoints (k : ℕ) :
    MeasurableSet {p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ lightPoints k (p.1 : Measure (EuclideanSpace ℝ (Fin d)))} :=
  measurable_apply_ball_one measurableSet_Iic

/-- The set of the light points is measurable. -/
theorem measurableSet_lightPoints (k : ℕ) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet (lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d)))) :=
  measurable_prodMk_left (measurableSet_prod_lightPoints k)

/-- The truncation by the mass of the unit balls is measurable. -/
theorem measurable_truncateByBall (k : ℕ) : Measurable (truncateByBall (d := d) k) := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := EuclideanSpace ℝ (Fin d))
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h : Measurable fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
      (μ : Measure (EuclideanSpace ℝ (Fin d))) (B ∩ lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d)))) :=
    Kernel.measurable_kernel_prodMk_left (κ := BoundedlyFiniteMeasure.evalKernel (S := EuclideanSpace ℝ (Fin d)))
      ((measurable_snd hB).inter (measurableSet_prod_lightPoints k))
  have heq : (fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ truncateByBall k μ B) =
      fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ (μ : Measure (EuclideanSpace ℝ (Fin d))) (B ∩ lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d)))) :=
    funext fun μ ↦ Measure.restrict_apply hB
  rw [heq]
  exact h

/-- The truncation by the mass of the unit balls is dominated by the measure. -/
theorem truncateByBall_le (k : ℕ) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    truncateByBall k μ ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
  Measure.restrict_le_self

/-- The truncation by the mass of the unit balls commutes with the translations. -/
theorem truncateByBall_boundedlyFiniteTranslate (k : ℕ) (s : EuclideanSpace ℝ (Fin d))
    (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    truncateByBall k (boundedlyFiniteTranslate s μ) = (truncateByBall k μ).translate (-s) := by
  have hpre : (fun x ↦ x + -s) ⁻¹' lightPoints k (boundedlyFiniteTranslate s μ : Measure (EuclideanSpace ℝ (Fin d))) =
      lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext x
    have hball : {y | y - s ∈ Metric.ball (x + -s) 1} = Metric.ball x 1 := by
      ext y
      rw [Set.mem_ofPred_eq, Metric.mem_ball, Metric.mem_ball, ← sub_eq_add_neg, dist_sub_right]
    simp only [Set.mem_preimage, lightPoints, Set.mem_ofPred_eq]
    rw [boundedlyFiniteTranslate_apply s μ Metric.isOpen_ball.measurableSet, hball]
  have h := Measure.restrict_map (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))) (measurable_add_const (-s))
    (measurableSet_lightPoints k (boundedlyFiniteTranslate s μ))
  rw [hpre] at h
  exact h

/-- The truncation has mass at most `k` on every ball of radius `1 / 2`. -/
private lemma truncateByBall_ball_half_le (k : ℕ) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    truncateByBall k μ (Metric.ball c (1 / 2)) ≤ k := by
  rw [truncateByBall, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  rcases (Metric.ball c (1 / 2) ∩ lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d)))).eq_empty_or_nonempty with h | ⟨x, hx, hxk⟩
  · rw [h, measure_empty]
    exact zero_le
  · refine (measure_mono fun y hy ↦ ?_).trans hxk
    have h1 := Metric.mem_ball.1 hy.1
    have h2 := Metric.mem_ball.1 hx
    have h3 := dist_triangle_right y x c
    exact Metric.mem_ball.2 (by linarith)

/-- The mass of the unit cube for the truncation at level `k` is at most `N k`, where `N` only
depends on the dimension. -/
theorem exists_truncateByBall_euclideanCube_le (d : ℕ) :
    ∃ N : ℕ, ∀ (k : ℕ) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      truncateByBall k μ (Kallenberg.euclideanCube 1) ≤ N * k := by
  have hbdd : Bornology.IsBounded (Kallenberg.euclideanCube (d := d) 1) := isBounded_euclideanCube_one d
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).totallyBounded.subset subset_closure) (1 / 2) (by norm_num)
  refine ⟨ht.toFinset.card, fun k μ ↦ ?_⟩
  calc truncateByBall k μ (Kallenberg.euclideanCube 1)
      ≤ truncateByBall k μ (⋃ y ∈ ht.toFinset, Metric.ball y (1 / 2)) := measure_mono (by simpa using hcover)
    _ ≤ ∑ y ∈ ht.toFinset, truncateByBall k μ (Metric.ball y (1 / 2)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ ht.toFinset, (k : ℝ≥0∞) := Finset.sum_le_sum fun y _ ↦ truncateByBall_ball_half_le k μ y
    _ = ht.toFinset.card * k := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The mass of a set for the truncations at the levels `k` increases with `k`. -/
theorem monotone_truncateByBall_apply {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) : Monotone fun k ↦ truncateByBall k μ B := by
  intro j k hjk
  simp only [truncateByBall, Measure.restrict_apply hB]
  refine measure_mono (Set.inter_subset_inter_right B fun x hx ↦ ?_)
  exact le_trans (show _ ≤ (j : ℝ≥0∞) from hx) (by exact_mod_cast hjk)

/-- The mass of a measurable set is the supremum of its masses for the truncations at the levels
`k`. -/
theorem iSup_truncateByBall_apply {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    ⨆ k, truncateByBall k μ B = (μ : Measure (EuclideanSpace ℝ (Fin d))) B := by
  simp only [truncateByBall, Measure.restrict_apply hB]
  have hmono : Monotone fun k : ℕ ↦ B ∩ lightPoints k (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j k hjk
    refine Set.inter_subset_inter_right B fun x hx ↦ ?_
    exact le_trans (show _ ≤ (j : ℝ≥0∞) from hx) (by exact_mod_cast hjk)
  rw [← hmono.measure_iUnion, ← Set.inter_iUnion]
  congr 1
  refine Set.inter_eq_left.2 fun x _ ↦ ?_
  have hfin : (μ : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball x 1) < ∞ :=
    Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded Metric.isBounded_ball
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hfin.ne
  exact Set.mem_iUnion.2 ⟨k, hk.le⟩

/-! ### Truncation by the value of an invariant function -/

/-- The measure `μ` if `F μ ≤ r`, and `0` otherwise. Used for [kallenberg2021], Theorem 30.11, with
an invariant function `F`. -/
noncomputable def truncateByValue (F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (r : ℕ)
    (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if F (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r then (μ : Measure (EuclideanSpace ℝ (Fin d))) else 0

/-- The truncation by the value of a measurable function is measurable. -/
theorem measurable_truncateByValue {F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hF : Measurable F) (r : ℕ) :
    Measurable (truncateByValue F r) :=
  Measurable.ite ((hF.comp BoundedlyFiniteMeasure.measurableEmbedding_val.measurable) measurableSet_Iic)
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable measurable_const

/-- The truncation by the value of a function is dominated by the measure. -/
theorem truncateByValue_le (F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (r : ℕ)
    (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    truncateByValue F r μ ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
  unfold truncateByValue
  split_ifs
  · exact le_rfl
  · exact Measure.zero_le _

/-- The truncation by the value of an invariant function commutes with the translations. -/
theorem truncateByValue_boundedlyFiniteTranslate {F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hF : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)), F (μ.translate s) = F μ) (r : ℕ)
    (s : EuclideanSpace ℝ (Fin d)) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    truncateByValue F r (boundedlyFiniteTranslate s μ) = (truncateByValue F r μ).translate (-s) := by
  simp only [truncateByValue, coe_boundedlyFiniteTranslate, hF]
  split_ifs
  · rfl
  · simp [Measure.translate]

/-! ### The two truncations of a stationary random measure -/

section Stationary

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- The sample intensities of the truncations of `ξ` by the mass of the unit balls have almost
surely the sample intensity of `ξ` as supremum. -/
theorem iSup_sampleIntensity_truncateByBall_ae_eq (hξ : IsStationaryRandomMeasure ξ P) :
    (fun ω ↦ ⨆ k, sampleIntensity (fun ω ↦ truncateByBall k ((ξ ω).boundedlyFiniteVersion)) P ω) =ᵐ[P] sampleIntensity ξ P := by
  have hC : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hsup := condLExp_iSup_ae_eq (P := P) (comap_jointInvariants_translate_le hξ.measurable)
    (f := fun k ω ↦ truncateByBall k ((ξ ω).boundedlyFiniteVersion) (Kallenberg.euclideanCube 1))
    (fun k ↦ (Measure.measurable_coe hC).comp ((measurable_truncateByBall k).comp (measurable_boundedlyFiniteVersion_comp hξ.measurable)))
    (fun j k hjk ω ↦ monotone_truncateByBall_apply hC _ hjk)
  have hcongr : (⨆ k, fun ω ↦ truncateByBall k ((ξ ω).boundedlyFiniteVersion) (Kallenberg.euclideanCube 1)) =ᵐ[P]
      fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) := by
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
    rw [iSup_apply, iSup_truncateByBall_apply hC, hω]
  have hk := ae_all_iff.2 fun k ↦ sampleIntensity_comp_boundedlyFiniteVersion_ae_eq_condLExp hξ (measurable_truncateByBall k)
    (truncateByBall_le k) (truncateByBall_boundedlyFiniteTranslate k)
  filter_upwards [hsup, condLExp_congr_ae hcongr, hk] with ω h1 h2 h3
  simp only [h3]
  exact h1.symm.trans h2

/-- The mean mass of the unit cube for the truncation of `ξ` at the level `r` of its sample
intensity is at most `r`. -/
theorem lintegral_truncateByValue_intensityFunctional_le (hξ : IsStationaryRandomMeasure ξ P) (r : ℕ) :
    ∫⁻ ω, truncateByValue (intensityFunctional ξ P) r ((ξ ω).boundedlyFiniteVersion) (Kallenberg.euclideanCube 1) ∂P ≤ r := by
  have hS : MeasurableSet[MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))]
      (intensityFunctional ξ P ⁻¹' Set.Iic (r : ℝ≥0∞)) := measurable_intensityFunctional ξ P measurableSet_Iic
  let H : Set Ω := ξ ⁻¹' (intensityFunctional ξ P ⁻¹' Set.Iic (r : ℝ≥0∞))
  have hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H :=
    ⟨_, hS, rfl⟩
  have hHm : MeasurableSet H := comap_jointInvariants_translate_le hξ.measurable _ hH
  calc ∫⁻ ω, truncateByValue (intensityFunctional ξ P) r ((ξ ω).boundedlyFiniteVersion) (Kallenberg.euclideanCube 1) ∂P
      = ∫⁻ ω, H.indicator (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) ω ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
        by_cases h : intensityFunctional ξ P (ξ ω) ≤ r
        · rw [Set.indicator_of_mem (show ω ∈ H from h), truncateByValue, hω, ite_eq_left h]
        · rw [Set.indicator_of_notMem (show ω ∉ H from h), truncateByValue, hω, ite_eq_right h]
          simp
    _ = ∫⁻ ω in H, sampleIntensity ξ P ω ∂P := by
        rw [lintegral_indicator hHm, setLIntegral_sampleIntensity hξ.measurable hH]
    _ ≤ ∫⁻ _ω in H, (r : ℝ≥0∞) ∂P := by
        refine lintegral_mono_ae ((ae_restrict_iff' hHm).2 ?_)
        filter_upwards [sampleIntensity_ae_eq_intensityFunctional (P := P) hξ.measurable] with ω hω h
        rw [hω]
        exact h
    _ ≤ r := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-- Almost surely, if the sample intensity of `ξ` is at most `r`, then it is also the sample
intensity of the truncation of `ξ` at the level `r`. -/
theorem sampleIntensity_truncateByValue_ae_eq (hξ : IsStationaryRandomMeasure ξ P) (r : ℕ)
    (hr : IsStationaryRandomMeasure (fun ω ↦ truncateByValue (intensityFunctional ξ P) r ((ξ ω).boundedlyFiniteVersion)) P) :
    ∀ᵐ ω ∂P, sampleIntensity ξ P ω ≤ r →
      sampleIntensity (fun ω ↦ truncateByValue (intensityFunctional ξ P) r ((ξ ω).boundedlyFiniteVersion)) P ω = sampleIntensity ξ P ω := by
  filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ, sampleIntensity_ae_eq_intensityFunctional (P := P) hξ.measurable,
    ae_tendsto_div_volume_sampleIntensity hξ (isConvexAveragingSequence_ball (d := d)),
    ae_tendsto_div_volume_sampleIntensity hr (isConvexAveragingSequence_ball (d := d))] with ω hω hF h1 h2 hle
  have heq : truncateByValue (intensityFunctional ξ P) r ((ξ ω).boundedlyFiniteVersion) = ξ ω := by
    rw [truncateByValue, hω, ite_eq_left (hF ▸ hle)]
  simp only [heq] at h2
  exact tendsto_nhds_unique h2 h1

/-- [kallenberg2021], Theorem 30.11 (i): let `ξ` be a stationary random measure on `ℝ^d`, and let
the weight functions `f_n` be asymptotically invariant. Then `ξ f_n` tends in probability to the
sample intensity of `ξ`. No moment is assumed, and the limit may be infinite. -/
theorem tendstoInMeasureENNReal_lintegral_sampleIntensity {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) :
    TendstoInMeasureENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) P := by
  let F := intensityFunctional ξ P
  let ξl : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun k ω ↦ truncateByBall k ((ξ ω).boundedlyFiniteVersion)
  let ξu : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun r ω ↦ truncateByValue F r ((ξ ω).boundedlyFiniteVersion)
  have hF : Measurable F := (measurable_intensityFunctional ξ P).mono (jointInvariants_le _) le_rfl
  have hl : ∀ k, IsStationaryRandomMeasure (ξl k) P := fun k ↦
    isStationaryRandomMeasure_comp_boundedlyFiniteVersion hξ (measurable_truncateByBall k) (truncateByBall_le k)
      (truncateByBall_boundedlyFiniteTranslate k)
  have hu : ∀ r, IsStationaryRandomMeasure (ξu r) P := fun r ↦
    isStationaryRandomMeasure_comp_boundedlyFiniteVersion hξ (measurable_truncateByValue hF r) (truncateByValue_le F r)
      (truncateByValue_boundedlyFiniteTranslate (intensityFunctional_translate ξ P) r)
  have hlfin : ∀ k, ∫⁻ ω, ξl k ω (Kallenberg.euclideanCube 1) ∂P < ∞ := by
    intro k
    obtain ⟨N, hN⟩ := exists_truncateByBall_euclideanCube_le d
    calc ∫⁻ ω, ξl k ω (Kallenberg.euclideanCube 1) ∂P ≤ ∫⁻ _ω, (N * k : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ hN k _
      _ = N * k := by simp
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (ENNReal.natCast_lt_top k)
  have hufin : ∀ r, ∫⁻ ω, ξu r ω (Kallenberg.euclideanCube 1) ∂P < ∞ := fun r ↦
    (lintegral_truncateByValue_intensityFunctional_le hξ r).trans_lt (ENNReal.natCast_lt_top r)
  -- the convergence for the truncations, from the case of a finite mean
  have hfinite : ∀ {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}, IsStationaryRandomMeasure η P →
      ∫⁻ ω, η ω (Kallenberg.euclideanCube 1) ∂P < ∞ →
      TendstoInMeasureENNReal (fun n ω ↦ ∫⁻ x, f n x ∂η ω) atTop (sampleIntensity η P) P := fun hη hfin ↦
    tendstoInMeasureENNReal_of_tendstoInLpENNReal one_ne_zero
      ((tendstoInLpENNReal_one_lintegral_sampleIntensity_iff_lintegral_lt_top hη hf hinv).2 hfin)
  have hX : ∀ n, AEMeasurable (fun ω ↦ ∫⁻ x, f n x ∂ξ ω) P := fun n ↦
    ((Measure.measurable_lintegral (hf n).measurable.coe_nnreal_ennreal).comp hξ.measurable).aemeasurable
  have hZ : AEMeasurable (sampleIntensity ξ P) P :=
    ((measurable_sampleIntensity ξ P).mono (comap_jointInvariants_translate_le hξ.measurable) le_rfl).aemeasurable
  refine (tendstoInMeasureENNReal_iff_forall_exists_subseq hX hZ).2 fun φ hφ ↦ ?_
  obtain ⟨ψ₁, hψ₁, h₁⟩ := exists_strictMono_subseq_forall_tendsto_ae_of_tendstoInMeasureENNReal
    fun k ↦ (hfinite (hl k) (hlfin k)).comp hφ.tendsto_atTop
  obtain ⟨ψ₂, hψ₂, h₂⟩ := exists_strictMono_subseq_forall_tendsto_ae_of_tendstoInMeasureENNReal
    fun r ↦ (hfinite (hu r) (hufin r)).comp (hφ.comp hψ₁).tendsto_atTop
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  filter_upwards [h₁, h₂, coe_boundedlyFiniteVersion_ae_eq hξ, sampleIntensity_ae_eq_intensityFunctional (P := P) hξ.measurable,
    iSup_sampleIntensity_truncateByBall_ae_eq hξ, ae_all_iff.2 fun r ↦ sampleIntensity_truncateByValue_ae_eq hξ r (hu r)]
    with ω h₁ h₂ hω hFω hsup huω
  by_cases htop : sampleIntensity ξ P ω = ∞
  · -- the limit is infinite: compare with the truncations from below
    rw [htop]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha not_top_lt⟩
    rw [← htop, ← hsup] at ha
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 ha
    filter_upwards [((h₁ k).comp hψ₂.tendsto_atTop).eventually (lt_mem_nhds hk)] with n hn
    refine lt_of_lt_of_le hn (lintegral_mono' ?_ le_rfl)
    exact (truncateByBall_le k _).trans_eq hω
  · -- the limit is finite: `ξ` is equal to one of the truncations from above
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt htop
    have heq : ξu r ω = ξ ω := by
      change truncateByValue F r _ = _
      rw [truncateByValue, hω, ite_eq_left (show intensityFunctional ξ P (ξ ω) ≤ r from hFω ▸ hr.le)]
    have h := h₂ r
    rw [huω r hr.le] at h
    simpa only [heq, Function.comp_apply] using h

end Stationary

end Kallenberg.Internal.ErgodicTheory
