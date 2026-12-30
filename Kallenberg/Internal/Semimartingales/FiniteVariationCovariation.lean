/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.StepProcesses

/-! # The covariation with a process of locally finite variation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Partitions and step approximations of a path -/

section Partitions

/-- The piecewise constant approximation of a path `x` on the partition `s`.
For `r ∈ (s k, s (k + 1)]`, its value is `x (s (k + 1)) - x (s k)`. -/
private noncomputable def partitionStepApprox (x : ℝ≥0 → ℝ) (κ : ℕ) (s : ℕ → ℝ≥0) : ℝ≥0 → ℝ :=
  fun r ↦ ∑ k ∈ Finset.range κ, (x (s (k + 1)) - x (s k)) *
    (Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ (1 : ℝ)) r

private lemma measurable_partitionStepApprox (x : ℝ≥0 → ℝ) (κ : ℕ) (s : ℕ → ℝ≥0) :
    Measurable (partitionStepApprox x κ s) := by
  unfold partitionStepApprox
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

private lemma partitionStepApprox_eq_of_mem_Ioc {x : ℝ≥0 → ℝ} {κ : ℕ} {s : ℕ → ℝ≥0}
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) {j : ℕ} (hj : j < κ) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc (s j) (s (j + 1))) :
    partitionStepApprox x κ s r = x (s (j + 1)) - x (s j) := by
  have h1 : partitionStepApprox x κ s r =
      ∑ k ∈ Finset.range κ,
        (Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ x (s (k + 1)) - x (s k)) r := by
    unfold partitionStepApprox
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : r ∈ Set.Ioc (s k) (s (k + 1))
    · simp [Set.indicator_of_mem hk]
    · simp [Set.indicator_of_notMem hk]
  rw [h1]
  exact sum_indicator_Ioc_of_mem hmono (fun k ↦ x (s (k + 1)) - x (s k)) hj hr

private lemma partitionStepApprox_eq_zero_of_notMem_Ioc {x : ℝ≥0 → ℝ} {κ : ℕ} {s : ℕ → ℝ≥0} {t : ℝ≥0}
    (hst : s κ = t) (hmono : ∀ k < κ, s k ≤ s (k + 1)) {r : ℝ≥0} (hr : r ∉ Set.Ioc 0 t) :
    partitionStepApprox x κ s r = 0 := by
  unfold partitionStepApprox
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.1 hk
  have hsub : Set.Ioc (s k) (s (k + 1)) ⊆ Set.Ioc 0 t := fun q hq ↦
    ⟨lt_of_le_of_lt zero_le hq.1, hq.2.trans (partition_le_top hst hmono (Nat.succ_le_of_lt hk'))⟩
  rw [Set.indicator_of_notMem (fun hmem ↦ hr (hsub hmem)), mul_zero]

/-- The Stieltjes integral of a partition step approximation is the sum of the elementary
increments. -/
private lemma pathIntegral_partitionStepApprox_eq_sum {x a : ℝ≥0 → ℝ}
    (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a)
    {t : ℝ≥0} {κ : ℕ} {s : ℕ → ℝ≥0} (hst : s κ = t)
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) :
    pathIntegral (partitionStepApprox x κ s) a t =
      ∑ k ∈ Finset.range κ, (x (s (k + 1)) - x (s k)) * (a (s (k + 1)) - a (s k)) := by
  have hfin : pathVariationMeasure a (Set.Ioc 0 t) ≠ ∞ :=
    (pathVariationMeasure_Ioc_lt_top ha harc t).ne
  have hbase : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 t) (pathVariationMeasure a) :=
    integrableOn_const hfin
  have hint : ∀ k ∈ Finset.range κ,
      IntegrableOn (fun r ↦ (x (s (k + 1)) - x (s k)) *
        (Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ (1 : ℝ)) r)
        (Set.Ioc 0 t) (pathVariationMeasure a) := by
    intro k _
    exact (hbase.indicator measurableSet_Ioc).const_mul _
  have hstep : partitionStepApprox x κ s = fun r ↦ ∑ k ∈ Finset.range κ,
      (x (s (k + 1)) - x (s k)) * (Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ (1 : ℝ)) r := rfl
  rw [hstep, pathIntegral_finset_sum _ ha harc hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [pathIntegral_const_mul]
  have hI : pathIntegral ((Set.Ioc (s k) (s (k + 1))).indicator (fun _ ↦ (1 : ℝ))) a t =
      a (s (k + 1)) - a (s k) := by
    have h := Kallenberg.Internal.StochasticCalculus.pathIntegral_indicator_Ioc (x := a) ha harc
      (a := (s k : WithTop ℝ≥0)) (b := (s (k + 1) : WithTop ℝ≥0))
      (WithTop.coe_le_coe.2 (hmono k hk')) t
    have hind : Set.Ioc (s k) (s (k + 1)) =
        {r : ℝ≥0 | (s k : WithTop ℝ≥0) < r ∧ r ≤ (s (k + 1) : WithTop ℝ≥0)} := by
      ext r
      simp only [Set.mem_Ioc, Set.mem_ofPred_eq, WithTop.coe_lt_coe, WithTop.coe_le_coe]
    rw [hind]
    simpa only [Kallenberg.Internal.StochasticCalculus.untopA_min_coe,
      min_eq_right (partition_le_top hst hmono (Nat.succ_le_of_lt hk')),
      min_eq_right (partition_le_top hst hmono hk'.le)] using h
  rw [hI]

/-- If `r` lies in `(s n (k n), s n (k n + 1)]` and the mesh tends to `0`, then `s n (k n + 1) → r`
from the right. -/
private lemma tendsto_nhdsGE_of_partition {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0}
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0))
    {r : ℝ≥0} {k : ℕ → ℕ} (hk : ∀ n, k n < κ n)
    (hr : ∀ n, r ∈ Set.Ioc (s n (k n)) (s n (k n + 1))) :
    Tendsto (fun n ↦ s n (k n + 1)) atTop (𝓝[≥] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hr n).2⟩
  have h2 : Tendsto (fun n ↦ r + (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hmesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ (hr n).2) fun n ↦ ?_
  have hsup : s n (k n + 1) - s n (k n) ≤ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k :=
    Finset.le_sup (f := fun k ↦ s n (k + 1) - s n k) (Finset.mem_range.2 (hk n))
  have hle : s n (k n + 1) ≤ ((Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) + s n (k n) :=
    tsub_le_iff_right.1 hsup
  have hle' : s n (k n + 1) ≤
      r + ((Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) := by
    calc
      s n (k n + 1) ≤ ((Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) + s n (k n) := hle
      _ = s n (k n) + ((Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) := add_comm _ _
      _ ≤ r + ((Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) :=
        add_le_add_left (hr n).1.le _
  exact hle' 

private lemma rightContinuous_tendsto_nhdsGE {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (r : ℝ≥0) :
    Tendsto f (𝓝[≥] r) (𝓝 (f r)) := by
  rw [← nhdsGT_sup_nhdsWithin_singleton r, tendsto_sup]
  refine ⟨(hf r).tendsto, ?_⟩
  rw [nhdsWithin_singleton]
  exact tendsto_pure_nhds f r

end Partitions

/-! ### Convergence of the increments sums for a cadlag path and a path of locally finite variation
-/

section Deterministic

/-- The step approximations of a cadlag path along partitions with mesh tending to `0` converge in
the Stieltjes integral against a right-continuous path of locally bounded variation to the integral
of the jumps. The convergence holds for the integrals against every `s ≤ t`. -/
private lemma tendsto_partitionStepApprox_pathIntegral {x a : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a)
    {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0}
    (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t)
    (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ pathIntegral (partitionStepApprox x (κ n) (s n)) a t) atTop
      (𝓝 (pathIntegral (pathJump x) a t)) ∧
    IntegrableOn (pathJump x) (Set.Ioc 0 t) (pathVariationMeasure a) := by
  classical
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hx (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  have hC' : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, |x r| ≤ C := fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using hC (x r) ⟨r, hr, rfl⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg (x 0)) (hC' 0 ⟨le_rfl, zero_le⟩)
  let v : ℕ → ℝ≥0 → ℝ := fun n ↦ partitionStepApprox x (κ n) (s n)
  let w : ℝ≥0 → ℝ := pathJump x
  let μ : Measure ℝ≥0 := pathVariationMeasure a
  let μr : Measure ℝ≥0 := μ.restrict (Set.Ioc 0 t)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (v n) μr :=
    (measurable_partitionStepApprox x (κ n) (s n)).aestronglyMeasurable
  have hg : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * C) (Set.Ioc 0 t) μ :=
    integrableOn_const (pathVariationMeasure_Ioc_lt_top ha harc t).ne
  have hval_bound (n : ℕ) (r : ℝ≥0) : |v n r| ≤ 2 * C := by
    by_cases hr : r ∈ Set.Ioc 0 t
    · obtain ⟨j, hj, hrj⟩ := exists_mem_Ioc_of_partition (hs0 n) (hst n) hr.1 hr.2
      have hval : v n r = x (s n (j + 1)) - x (s n j) :=
        partitionStepApprox_eq_of_mem_Ioc (hmono n) hj hrj
      have hx1 : |x (s n (j + 1))| ≤ C :=
        hC' _ ⟨zero_le, partition_le_top (hst n) (hmono n) (Nat.succ_le_of_lt hj)⟩
      have hx0 : |x (s n j)| ≤ C :=
        hC' _ ⟨zero_le, partition_le_top (hst n) (hmono n) hj.le⟩
      rw [hval]
      calc
        |x (s n (j + 1)) - x (s n j)| ≤ |x (s n (j + 1))| + |x (s n j)| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    · have hval : v n r = 0 :=
        partitionStepApprox_eq_zero_of_notMem_Ioc (hst n) (hmono n) hr
      rw [hval, abs_zero]
      linarith
  have hle : ∀ n : ℕ, ∀ᵐ r ∂μr, |v n r| ≤ 2 * C := fun n ↦
    Filter.Eventually.of_forall fun r ↦ hval_bound n r
  have hlim_all : ∀ r : ℝ≥0, r ∈ Set.Ioc 0 t →
      Tendsto (fun n ↦ v n r) atTop (𝓝 (w r)) := by
    intro r hr
    have hkex : ∀ n, ∃ k, k < κ n ∧ r ∈ Set.Ioc (s n k) (s n (k + 1)) := fun n ↦
      exists_mem_Ioc_of_partition (hs0 n) (hst n) hr.1 hr.2
    let k : ℕ → ℕ := fun n ↦ Classical.choose (hkex n)
    have hk : ∀ n, k n < κ n := fun n ↦ (Classical.choose_spec (hkex n)).1
    have hkr : ∀ n, r ∈ Set.Ioc (s n (k n)) (s n (k n + 1)) := fun n ↦
      (Classical.choose_spec (hkex n)).2
    have hleft : Tendsto (fun n ↦ x (s n (k n))) atTop (𝓝 (Function.leftLim x r)) :=
      (hx.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsLT_of_partition hmesh hk hkr)
    have hright : Tendsto (fun n ↦ x (s n (k n + 1))) atTop (𝓝 (x r)) :=
      ((rightContinuous_tendsto_nhdsGE hx.isRightContinuous r).comp (tendsto_nhdsGE_of_partition hmesh hk hkr))
    have hdiff : Tendsto (fun n ↦ x (s n (k n + 1)) - x (s n (k n))) atTop
        (𝓝 (x r - Function.leftLim x r)) := hright.sub hleft
    have hdiff' : Tendsto (fun n ↦ x (s n (k n + 1)) - x (s n (k n))) atTop (𝓝 (w r)) := by
      simpa only [w, pathJump] using hdiff
    have hstep : ∀ n, v n r = x (s n (k n + 1)) - x (s n (k n)) := fun n ↦
      partitionStepApprox_eq_of_mem_Ioc (hmono n) (hk n) (hkr n)
    exact hdiff'.congr fun n ↦ (hstep n).symm
  have hlim : ∀ᵐ r ∂μr, Tendsto (fun n ↦ v n r) atTop (𝓝 (w r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hlim_all r hr
  have hw_meas : AEStronglyMeasurable w μr :=
    aestronglyMeasurable_of_tendsto_ae atTop hv_meas hlim
  have hle_w : ∀ᵐ r ∂μr, |w r| ≤ 2 * C := by
    filter_upwards [hlim] with r hconv
    exact le_of_tendsto hconv.abs (Filter.Eventually.of_forall fun n ↦ hval_bound n r)
  have hw_int : IntegrableOn w (Set.Ioc 0 t) μ :=
    Integrable.mono' hg hw_meas hle_w
  have hconv := tendsto_pathIntegral_of_dominated ha harc hv_meas hg hle hlim
  exact ⟨hconv.2 t le_rfl, hw_int⟩

/-- Step for [kallenberg2021], Theorem 20.6 (viii): for a cadlag path `x`, a right-continuous path
`a` of locally bounded variation, and partitions with mesh tending to `0`, the sums of the products
of increments converge to the integral of the jumps of `x` against `a`. -/
theorem tendsto_sum_increments_mul_increments {x a : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a)
    {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0}
    (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t)
    (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (κ n),
        (x (s n (k + 1)) - x (s n k)) * (a (s n (k + 1)) - a (s n k))) atTop
      (𝓝 (pathIntegral (fun r ↦ pathJump x r) a t)) := by
  have hconv := (tendsto_partitionStepApprox_pathIntegral hx ha harc hs0 hst hmono hmesh).1
  have heq (n : ℕ) : pathIntegral (partitionStepApprox x (κ n) (s n)) a t =
      ∑ k ∈ Finset.range (κ n), (x (s n (k + 1)) - x (s n k)) * (a (s n (k + 1)) - a (s n k)) :=
    pathIntegral_partitionStepApprox_eq_sum ha harc (hst n) (hmono n)
  exact hconv.congr fun n ↦ (heq n)

private lemma integrableOn_pathJump_of_isCadlag {x a : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a)
    (t : ℝ≥0) :
    IntegrableOn (pathJump x) (Set.Ioc 0 t) (pathVariationMeasure a) := by
  have h := tendsto_partitionStepApprox_pathIntegral (x := x) (a := a) hx ha harc
    (κ := fun n ↦ 2 ^ n) (s := fun n ↦ dyadicPartition t n)
    (fun n ↦ dyadicPartition_zero t n) (fun n ↦ dyadicPartition_top t n)
    (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
    (tendsto_dyadicPartition_mesh t)
  exact h.2

end Deterministic

/-! ### Jumps of a cadlag path and the integral of its jumps -/

section Jumps

private lemma pathIntegral_pathJump_eq_tsum {x a : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : IsCadlag x) (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a) :
    pathIntegral (fun r ↦ pathJump x r) a t =
      ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) * pathJump a (s : ℝ≥0) := by
  have hv : IntegrableOn (pathJump x) (Set.Ioc 0 t) (pathVariationMeasure a) :=
    integrableOn_pathJump_of_isCadlag hx ha harc t
  exact pathIntegral_eq_tsum_of_countable_support ha harc hv (Kallenberg.Internal.LevyProcesses.countable_setOf_pathJump_ne_zero hx)

private lemma summable_abs_mul_pathJump_Iic {x a : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : IsCadlag x) (ha : LocallyBoundedVariationOn a Set.univ) (harc : IsRightContinuous a) :
    Summable fun s : Set.Iic t ↦
      |pathJump x (s : ℝ≥0) * pathJump a (s : ℝ≥0)| := by
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hx (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  have hC' : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, |x r| ≤ C := fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using hC (x r) ⟨r, hr, rfl⟩
  have hsum_a : Summable fun s : Set.Iic t ↦ |pathJump a (s : ℝ≥0)| :=
    summable_abs_pathJump ha harc t
  have hmajor : Summable fun s : Set.Iic t ↦ (2 * C) * |pathJump a (s : ℝ≥0)| :=
    hsum_a.mul_left (2 * C)
  have hxjump : ∀ s : Set.Iic t, |pathJump x (s : ℝ≥0)| ≤ 2 * C :=
    fun s ↦ abs_pathJump_le_of_isCadlag_of_bound hx hC' (s : ℝ≥0) s.2
  refine Summable.of_nonneg_of_le (f := fun s : Set.Iic t ↦ (2 * C) * |pathJump a (s : ℝ≥0)|)
    (fun s ↦ abs_nonneg _) (fun s ↦ ?_) hmajor
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hxjump s) (abs_nonneg _)

end Jumps

/-! ### Proof of Theorem 20.6 (viii) -/

section CovariationWithFiniteVariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.6 (viii): if `A` has locally finite variation, then almost surely,
for all `t`, `[X, A]_t = ∑_{s ≤ t} ΔX_s ΔA_s`, and the sum converges absolutely. -/
theorem ae_optionalCovariation_eq_tsum (h𝓕 : 𝓕.IsCompleteFor P) {X A C : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyFiniteVariation P A) (hC : IsOptionalCovariation 𝓕 P X A C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦
        |pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
        C t ω = ∑' s : Set.Iic t,
          pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
  have hXsem : IsSemimartingale 𝓕 P X := (isSemimartingale_of_isOptionalCovariation hC).1
  have hAsem : IsSemimartingale 𝓕 P A := (isSemimartingale_of_isOptionalCovariation hC).2
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω :=
    ae_isCadlag_of_isSemimartingale hXsem
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω :=
    ae_isCadlag_of_isSemimartingale hAsem
  have hCprop := (exists_isOptionalCovariation_and_unique h𝓕 hXsem hAsem).2.2 C hC
  have hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω := hCprop.2.1
  have hCzero : ∀ᵐ ω ∂P, C 0 ω = 0 := hCprop.2.2.1
  have hq_all : ∀ q : ℚ≥0, ∀ᵐ ω ∂P,
      C (q : ℝ≥0) ω =
        pathIntegral (fun r ↦ pathJump (fun s ↦ X s ω) r) (fun r ↦ A r ω) (q : ℝ≥0) := by
    intro q
    let t : ℝ≥0 := (q : ℝ≥0)
    have hTI := tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 hC
      (t := t) (κ := fun n ↦ 2 ^ n) (s := fun n ↦ dyadicPartition t n)
      (fun n ↦ dyadicPartition_zero t n) (fun n ↦ dyadicPartition_top t n)
      (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
      (tendsto_dyadicPartition_mesh t)
    obtain ⟨u, hu, hconv⟩ := hTI.exists_seq_tendsto_ae
    filter_upwards [hA, hXcad, hAcad, hconv] with ω hAω hXω hAωcad hconvω
    have hdet : Tendsto (fun m ↦ ∑ k ∈ Finset.range (2 ^ m),
        (X (dyadicPartition t m (k + 1)) ω - X (dyadicPartition t m k) ω) *
          (A (dyadicPartition t m (k + 1)) ω - A (dyadicPartition t m k) ω)) atTop
        (𝓝 (pathIntegral (fun r ↦ pathJump (fun s ↦ X s ω) r) (fun r ↦ A r ω) t)) :=
      tendsto_sum_increments_mul_increments hXω hAω hAωcad.isRightContinuous
        (fun n ↦ dyadicPartition_zero t n) (fun n ↦ dyadicPartition_top t n)
        (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
        (tendsto_dyadicPartition_mesh t)
    have hdet_sub : Tendsto (fun n ↦ ∑ k ∈ Finset.range (2 ^ (u n)),
        (X (dyadicPartition t (u n) (k + 1)) ω - X (dyadicPartition t (u n) k) ω) *
          (A (dyadicPartition t (u n) (k + 1)) ω - A (dyadicPartition t (u n) k) ω)) atTop
        (𝓝 (pathIntegral (fun r ↦ pathJump (fun s ↦ X s ω) r) (fun r ↦ A r ω) t)) :=
      hdet.comp hu.tendsto_atTop
    have huniq := tendsto_nhds_unique hdet_sub hconvω
    exact huniq.symm
  have hq_ae : ∀ᵐ ω ∂P, ∀ q : ℚ≥0,
      C (q : ℝ≥0) ω =
        pathIntegral (fun r ↦ pathJump (fun s ↦ X s ω) r) (fun r ↦ A r ω) (q : ℝ≥0) :=
    ae_all_iff.2 hq_all
  filter_upwards [hA, hXcad, hAcad, hCcad, hCzero, hq_ae] with ω hAω hXω hAωcad hCωcad hCωzero hqω
  intro t
  let x : ℝ≥0 → ℝ := fun r ↦ X r ω
  let a : ℝ≥0 → ℝ := fun r ↦ A r ω
  have hx : IsCadlag x := hXω
  have ha_cad : IsCadlag a := hAωcad
  have ha : LocallyBoundedVariationOn a Set.univ := hAω
  have harc : IsRightContinuous a := ha_cad.isRightContinuous
  have hsumm : Summable fun s : Set.Iic t ↦
      |pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0)| := by
    simpa only [x, a] using summable_abs_mul_pathJump_Iic hx ha harc (t := t)
  have hF_eq : pathIntegral (fun r ↦ pathJump x r) a t =
      ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) * pathJump a (s : ℝ≥0) :=
    pathIntegral_pathJump_eq_tsum hx ha harc
  have hF_rc : IsRightContinuous (pathIntegral (fun r ↦ pathJump x r) a) :=
    isRightContinuous_pathIntegral ha harc (fun s ↦ integrableOn_pathJump_of_isCadlag hx ha harc s)
  have hC_rc : IsRightContinuous (fun s ↦ C s ω) := hCωcad.isRightContinuous
  have hEq_t : C t ω = pathIntegral (fun r ↦ pathJump x r) a t :=
    Kallenberg.Internal.Feller.eq_of_forall_rat_lt hC_rc hF_rc (n := t + 1)
      (fun q _ ↦ hqω q) (lt_add_one t)
  refine ⟨?_, ?_⟩
  · simpa only [x, a] using hsumm
  · calc
      C t ω = pathIntegral (fun r ↦ pathJump x r) a t := hEq_t
      _ = ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) * pathJump a (s : ℝ≥0) := hF_eq
      _ = ∑' s : Set.Iic t,
          pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
            simp only [x, a]

end CovariationWithFiniteVariation

end Kallenberg.Internal.Semimartingales
