/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PalmLimits
public import Kallenberg.Internal.ParticleSystems.SpineBlocks
public import Kallenberg.Internal.ParticleSystems.SparseBounds
public import Kallenberg.Internal.ParticleSystems.HitDecay
import Kallenberg.Process.LawsAndPaths
import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results: Finite permutation invariance of local finiteness

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.SpinePermutations

open Kallenberg.Internal.ParticleSystems.PalmLimits
open Kallenberg.Internal.ParticleSystems.SpineBlocks
open Kallenberg.Internal.ParticleSystems.SparseBounds

variable {d : ℕ}
variable {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- The type of a block along the spine. -/
private abbrev Block (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × (ℕ → Measure (EuclideanSpace ℝ (Fin d)))

/-- The mass of the ball at the origin in the tree after `n` blocks, written as the point at
the origin plus the sum of the increments. -/
private lemma eta_ball (n : ℕ) (ω : ℕ → Block d) (r : ℝ) (hr : 0 < r) :
    treeAfterBlocks n ω (Metric.ball 0 r) = 1 + ∑ i ∈ Finset.range n, treeIncrement i ω (Metric.ball 0 r) := by
  rw [treeAfterBlocks, Measure.add_apply, Measure.finsetSum_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 r := by
    simp [Metric.mem_ball, hr]
  rw [Measure.dirac_apply, Set.indicator_of_mem h0]
  simp

/-- Each increment is finite on the ball. -/
private lemma D_ball_lt_top (n : ℕ) (ω : ℕ → Block d) (r : ℝ) :
    treeIncrement n ω (Metric.ball 0 r) < ∞ := by
  have hbf : (((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))).IsBoundedlyFinite :=
    inferInstance
  have hsh : treeIncrement n ω =
      ((((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d)))).translate (-spinePosition n ω) := by
    rw [treeIncrement, PalmCenter.shift_of_isBoundedlyFinite hbf]
  rw [hsh]
  calc ((((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d)))).translate (-spinePosition n ω)
        (Metric.ball 0 r)
      ≤ ((((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d)))).translate (-spinePosition n ω)
          Set.univ :=
        measure_mono (Set.subset_univ _)
    _ = (((ω n).2 n).finiteVersion : Measure (EuclideanSpace ℝ (Fin d))) Set.univ := by
        rw [Measure.translate, Measure.map_apply (measurable_add_const _) MeasurableSet.univ]
        simp
    _ < ∞ := measure_lt_top _ _

/-- The tree after `n` blocks is finite on the ball. -/
private lemma eta_ball_lt_top (n : ℕ) (ω : ℕ → Block d) (r : ℝ) (hr : 0 < r) :
    treeAfterBlocks n ω (Metric.ball 0 r) < ∞ := by
  rw [eta_ball n ω r hr]
  exact ENNReal.add_lt_top.mpr
    ⟨by norm_num, WithTop.sum_lt_top.mpr fun i _ => D_ball_lt_top i ω r⟩

/-- The mass of the ball in the tree is monotone in the number of blocks. -/
private lemma eta_ball_mono (ω : ℕ → Block d) {m n : ℕ} (hmn : m ≤ n) (r : ℝ) (hr : 0 < r) :
    treeAfterBlocks m ω (Metric.ball 0 r) ≤ treeAfterBlocks n ω (Metric.ball 0 r) := by
  rw [eta_ball m ω r hr, eta_ball n ω r hr]
  gcongr

/-- A permutation with finite support fixes all sufficiently large natural numbers. -/
private lemma exists_bound_fix (π : Equiv.Perm ℕ) (hπ : {n | π n ≠ n}.Finite) :
    ∃ N : ℕ, ∀ n > N, π n = n := by
  obtain ⟨N, hN⟩ := hπ.bddAbove
  refine ⟨N, fun n hn => ?_⟩
  have : n ∉ {m : ℕ | π m ≠ m} := fun h => not_lt_of_ge (hN h) hn
  simpa using this

/-- A permutation fixing all numbers larger than `N` maps the range below `n > N` to itself. -/
private lemma range_image_perm (π : Equiv.Perm ℕ) {N n : ℕ} (hN : ∀ m > N, π m = m)
    (hn : N < n) : (Finset.range n).image π = Finset.range n := by
  have hsub : (Finset.range n).image π ⊆ Finset.range n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' : i < n := Finset.mem_range.mp hi
    rw [Finset.mem_range]
    by_cases h1 : i > N
    · rw [hN i h1]
      exact hi'
    · push Not at h1
      by_cases hpi : π i = i
      · rw [hpi]
        exact hi'
      · have hpiN : π i ≤ N := by
          by_contra h
          push Not at h
          have h1' := hN (π i) h
          have h2 : π i = i := by
            have := congrArg π.symm h1'
            simpa using this
          exact hpi h2
        exact lt_of_le_of_lt hpiN hn
  have hcard : ((Finset.range n).image π).card = (Finset.range n).card :=
    Finset.card_image_of_injective _ π.injective
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- Permuting the blocks by a permutation fixing all indices above `N` preserves the spine
position after `n > N` blocks. -/
private lemma S_perm (n : ℕ) (ω : ℕ → Block d) (π : Equiv.Perm ℕ) {N : ℕ}
    (hN : ∀ m > N, π m = m) (hn : N < n) : spinePosition n (ω ∘ π) = spinePosition n ω := by
  have hrange := range_image_perm π hN hn
  unfold spinePosition
  have hsum : ∑ x ∈ (Finset.range n).image π, (ω x).1 = ∑ x ∈ Finset.range n, (ω (π x)).1 :=
    Finset.sum_image (s := Finset.range n) (g := π) (f := fun i => (ω i).1)
      (by intro a ha b hb h; exact π.injective h)
  rw [hrange] at hsum
  exact hsum.symm

/-- The increments after `n > N` blocks are unchanged by a permutation fixing all indices
above `N`. -/
private lemma D_perm (n : ℕ) (ω : ℕ → Block d) (π : Equiv.Perm ℕ) {N : ℕ}
    (hN : ∀ m > N, π m = m) (hn : N < n) : treeIncrement n (ω ∘ π) = treeIncrement n ω := by
  unfold treeIncrement
  simp only [Function.comp_apply]
  rw [S_perm n ω π hN hn, hN n hn]

/-- Splitting the tree after `n ≥ M` blocks at `M`. -/
private lemma eta_ball_eq_add_Ico {M n : ℕ} (hmn : M ≤ n) (ω : ℕ → Block d) (r : ℝ)
    (hr : 0 < r) :
    treeAfterBlocks n ω (Metric.ball 0 r) = treeAfterBlocks M ω (Metric.ball 0 r) +
      ∑ i ∈ Finset.Ico M n, treeIncrement i ω (Metric.ball 0 r) := by
  rw [eta_ball n ω r hr, eta_ball M ω r hr]
  have hsplit := Finset.sum_range_add_sum_Ico (fun i => treeIncrement i ω (Metric.ball 0 r)) hmn
  rw [← hsplit, add_assoc]

/-- The finiteness of the supremum of the tree masses on the ball is invariant under a finite
permutation of the blocks. -/
private lemma sup_eta_perm_iff (r : ℝ) (hr : 0 < r) (ω : ℕ → Block d) (π : Equiv.Perm ℕ)
    {N : ℕ} (hN : ∀ m > N, π m = m) :
    (⨆ n, treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r)) < ∞ ↔ (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞ := by
  let M := N + 1
  have hM_gt : N < M := Nat.lt_succ_self N
  have hD : ∀ i ≥ M, treeIncrement i (ω ∘ π) = treeIncrement i ω :=
    fun i hi => D_perm i ω π hN (lt_of_lt_of_le hM_gt hi)
  have htail_eq : ∀ {m n : ℕ}, M ≤ m → m ≤ n →
      ∑ i ∈ Finset.Ico m n, treeIncrement i (ω ∘ π) (Metric.ball 0 r) =
        ∑ i ∈ Finset.Ico m n, treeIncrement i ω (Metric.ball 0 r) := by
    intro m n hm hmn
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hD i (le_trans hm (Finset.mem_Ico.mp hi).1)]
  have hbound : ∀ n, treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r) ≤
      treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k ω (Metric.ball 0 r)) := by
    intro n
    by_cases hmn : M ≤ n
    · have hsplit' := eta_ball_eq_add_Ico hmn (ω ∘ π) r hr
      have hsplit := eta_ball_eq_add_Ico hmn ω r hr
      rw [hsplit', htail_eq le_rfl hmn]
      have hle : ∑ i ∈ Finset.Ico M n, treeIncrement i ω (Metric.ball 0 r) ≤ treeAfterBlocks n ω (Metric.ball 0 r) := by
        rw [hsplit]
        exact le_add_self
      calc treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + ∑ i ∈ Finset.Ico M n, treeIncrement i ω (Metric.ball 0 r)
          ≤ treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + treeAfterBlocks n ω (Metric.ball 0 r) := by gcongr
        _ ≤ treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k ω (Metric.ball 0 r)) := by
            gcongr
            exact le_iSup (fun k => treeAfterBlocks k ω (Metric.ball 0 r)) n
    · push Not at hmn
      calc treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r) ≤ treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) :=
            eta_ball_mono (ω ∘ π) hmn.le r hr
        _ ≤ treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k ω (Metric.ball 0 r)) :=
            self_le_add_right _ _
  have hbound' : ∀ n, treeAfterBlocks n ω (Metric.ball 0 r) ≤
      treeAfterBlocks M ω (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k (ω ∘ π) (Metric.ball 0 r)) := by
    intro n
    by_cases hmn : M ≤ n
    · have hsplit' := eta_ball_eq_add_Ico hmn (ω ∘ π) r hr
      have hsplit := eta_ball_eq_add_Ico hmn ω r hr
      rw [← htail_eq le_rfl hmn] at hsplit
      rw [hsplit]
      have hle : ∑ i ∈ Finset.Ico M n, treeIncrement i (ω ∘ π) (Metric.ball 0 r) ≤
          treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r) := by
        rw [hsplit']
        exact le_add_self
      calc treeAfterBlocks M ω (Metric.ball 0 r) + ∑ i ∈ Finset.Ico M n, treeIncrement i (ω ∘ π) (Metric.ball 0 r)
          ≤ treeAfterBlocks M ω (Metric.ball 0 r) + treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r) := by gcongr
        _ ≤ treeAfterBlocks M ω (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k (ω ∘ π) (Metric.ball 0 r)) := by
            gcongr
            exact le_iSup (fun k => treeAfterBlocks k (ω ∘ π) (Metric.ball 0 r)) n
    · push Not at hmn
      calc treeAfterBlocks n ω (Metric.ball 0 r) ≤ treeAfterBlocks M ω (Metric.ball 0 r) :=
            eta_ball_mono ω hmn.le r hr
        _ ≤ treeAfterBlocks M ω (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k (ω ∘ π) (Metric.ball 0 r)) :=
            self_le_add_right _ _
  constructor
  · intro h
    have hle : (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) ≤
        treeAfterBlocks M ω (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k (ω ∘ π) (Metric.ball 0 r)) := iSup_le hbound'
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨eta_ball_lt_top M ω r hr, h⟩)
  · intro h
    have hle : (⨆ n, treeAfterBlocks n (ω ∘ π) (Metric.ball 0 r)) ≤
        treeAfterBlocks M (ω ∘ π) (Metric.ball 0 r) + (⨆ k, treeAfterBlocks k ω (Metric.ball 0 r)) := iSup_le hbound
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨eta_ball_lt_top M (ω ∘ π) r hr, h⟩)

/-- Under iid blocks, the event that the supremum of the tree masses on the ball is finite has
probability `0` or `1`. -/
private lemma event_measure_zero_or_one (ρ : Measure (Block d)) [IsProbabilityMeasure ρ]
    (hPalm : IsPalmTree ν treeAfterBlocks (Measure.infinitePi (fun _ : ℕ => ρ))) (r : ℝ) (hr : 0 < r) :
    (Measure.infinitePi (fun _ : ℕ => ρ)) {ω | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞} = 0 ∨
      (Measure.infinitePi (fun _ : ℕ => ρ)) {ω | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞} = 1 := by
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let S := Block d
  let E : Set (ℕ → S) := {ω | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞}
  change P E = 0 ∨ P E = 1
  have hmeas_sup : Measurable fun ω : ℕ → S => ⨆ n, treeAfterBlocks n ω (Metric.ball 0 r) :=
    Measurable.iSup fun n =>
      (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (hPalm.measurable n)
  have hE_meas : MeasurableSet E := measurableSet_lt hmeas_sup measurable_const
  have hE_perm : MeasurableSet[MeasurableSpace.permInvariants S] E := by
    rw [MeasurableSpace.measurableSet_permInvariants]
    refine ⟨hE_meas, fun π hπ => ?_⟩
    obtain ⟨N, hN⟩ := exists_bound_fix π hπ
    ext ω
    rw [Set.mem_preimage]
    exact sup_eta_perm_iff r hr ω π hN
  have hind : iIndepFun (fun n (ω : ℕ → S) => ω n) P := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hid : ∀ n, IdentDistrib (fun ω : ℕ → S => ω n) (fun ω : ℕ → S => ω 0) P P := by
    intro n
    refine ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  refine Kallenberg.hewitt_savage_zero_one (ξ := fun n (ω : ℕ → S) => ω n) (P := P)
    (fun n => measurable_pi_apply n) hind hid E ?_
  rw [MeasurableSpace.measurableSet_comap]
  exact ⟨E, hE_perm, rfl⟩

/-- For a finite number `a` and a positive number `L`, there is a positive natural number `k`
with `a / k < L`. -/
private lemma exists_nat_div_lt {a L : ℝ≥0∞} (ha : a < ∞) (hL : 0 < L) :
    ∃ k : ℕ, 0 < k ∧ a / (k : ℝ≥0∞) < L := by
  have hlim : Tendsto (fun k : ℕ => a / (k : ℝ≥0∞)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => a * (k : ℝ≥0∞)⁻¹) atTop (𝓝 (a * 0)) :=
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (ne_of_lt ha))
    simpa [div_eq_mul_inv] using h1
  have hev : ∀ᶠ k : ℕ in atTop, 0 < k ∧ a / (k : ℝ≥0∞) < L := by
    filter_upwards [hlim.eventually (Iio_mem_nhds hL), eventually_ge_atTop 1] with k hk hk1
    exact ⟨Nat.pos_of_ne_zero (by omega), hk⟩
  exact hev.exists

/-- If `clusterHitLimit ν r` is positive, the infima of the successor truncated means tend to
`1`; if it is zero, each truncated mean tends to `0`. -/
theorem alternatives (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    (hi : IsShiftInvariantCluster ν) {r : ℝ} (hr : 0 < r) :
    (0 < clusterHitLimit ν r → Tendsto (fun k => ⨅ n, truncatedMean ν r (n + 1) k) atTop (𝓝 1)) ∧
      (clusterHitLimit ν r = 0 → ∀ k, Tendsto (fun n => truncatedMean ν r n k) atTop (𝓝 0)) := by
  obtain ⟨ρ, hρ, _, hmain⟩ := SpineBlocks.blocks (d := d) hν hc hi
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  dsimp only at hmain
  have hPalm : IsPalmTree ν treeAfterBlocks P := hmain.1
  have : IsProbabilityMeasure ρ := hρ
  have hlim := PalmLimits.limits (ν := ν) hν hc hPalm r
  have hE01 := event_measure_zero_or_one (ν := ν) ρ hPalm r hr
  have hVpos : 0 < ballVolume d r := Metric.measure_ball_pos volume 0 hr
  have hVlt : ballVolume d r < ∞ := measure_ball_lt_top
  have hV2lt : ballVolume d (2 * r) < ∞ := measure_ball_lt_top
  constructor
  · intro hLpos
    have hEeq : P {ω | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞} = 1 := by
      rcases hE01 with h0 | h1
      · exfalso
        have hle_all : ∀ k : ℕ, 0 < k → clusterHitLimit ν r ≤ ballVolume d (2 * r) / (k : ℝ≥0∞) := by
          intro k hk
          have hzero_k : P {ω | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} = 0 := by
            have hsub : {ω : ℕ → Block d | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} ⊆
                {ω : ℕ → Block d | (⨆ n, treeAfterBlocks n ω (Metric.ball 0 r)) < ∞} := by
              intro ω hω
              exact lt_of_le_of_lt hω (ENNReal.natCast_lt_top k)
            exact measure_mono_null hsub h0
          have hlim_a : Tendsto (fun n => truncatedMean ν r n k) atTop (𝓝 0) := by
            have := hlim.2.1 k
            rwa [hzero_k] at this
          have hRHS : Tendsto (fun n => ballVolume d r * truncatedMean ν r n k + ballVolume d (2 * r) / (k : ℝ≥0∞)) atTop
              (𝓝 (ballVolume d r * 0 + ballVolume d (2 * r) / (k : ℝ≥0∞))) := by
            have h1 : Tendsto (fun n => ballVolume d r * truncatedMean ν r n k) atTop (𝓝 (ballVolume d r * 0)) :=
              ENNReal.Tendsto.const_mul hlim_a (Or.inr (ne_of_lt hVlt))
            exact h1.add tendsto_const_nhds
          have hLHS : Tendsto (fun n => clusterHitIntegral ν n r) atTop (𝓝 (clusterHitLimit ν r)) :=
            tendsto_clusterHitIntegral hν hc hi r
          have hbound := fun n => SparseBounds.upper (ν := ν) (r := r) hν hc n k hk
          have := le_of_tendsto_of_tendsto' hLHS hRHS hbound
          simpa using this
        obtain ⟨k, hkpos, hklt⟩ := exists_nat_div_lt hV2lt hLpos
        exact (not_le_of_gt hklt) (hle_all k hkpos)
      · exact h1
    have hliminf := hlim.2.2
    rwa [hEeq] at hliminf
  · intro hL0 k
    obtain ⟨C, hC⟩ := SparseBounds.lower (ν := ν) hν hc r
    have hhit : Tendsto (fun n => clusterHitIntegral ν n r) atTop (𝓝 0) := by
      have := tendsto_clusterHitIntegral hν hc hi r
      rwa [hL0] at this
    let K : ℝ≥0∞ := (C : ℝ≥0∞) * (k : ℝ≥0∞)
    have hKm : Tendsto (fun n => K * clusterHitIntegral ν n r) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hhit (Or.inr (show K ≠ ∞ from ne_of_lt (by
        simp only [K]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top C) (ENNReal.natCast_lt_top k))))
      simpa using h
    have hbound : Tendsto (fun n => (ballVolume d r)⁻¹ * (K * clusterHitIntegral ν n r)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hKm (Or.inr (ENNReal.inv_ne_top.mpr (ne_of_gt hVpos)))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
    · intro n
      exact zero_le
    · intro n
      have hle := hC n k
      have hle' := mul_le_mul_right hle (ballVolume d r)⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hVpos) (ne_of_lt hVlt), one_mul] at hle'

end Kallenberg.Internal.ParticleSystems.SpinePermutations
