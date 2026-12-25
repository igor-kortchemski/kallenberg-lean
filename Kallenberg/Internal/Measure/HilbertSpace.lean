/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Auxiliary results for `Kallenberg.Appendix.HilbertSpace` -/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Kallenberg.Internal.Measure

/-- A locally compact, σ-compact Hausdorff space carries a continuous real function whose
sublevel sets are all compact (a proper exhaustion function). Used for [kallenberg2021],
Lemma A2.4 (ii). -/
theorem exists_continuous_isCompact_setOf_le (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [T2Space X] :
    ∃ f : X → ℝ, Continuous f ∧ ∀ c : ℝ, IsCompact {x | f x ≤ c} := by
  let K := CompactExhaustion.choice X
  have hU : ∀ n, ∃ g : C(X, ℝ), EqOn g 1 (K n) ∧ EqOn g 0 (interior (K (n + 1)))ᶜ ∧
      HasCompactSupport g ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun n =>
    exists_continuous_one_zero_of_isCompact (K.isCompact n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
  choose g hg1 hg0 _ hgI using hU
  -- terms vanish on `K m` from index `m` on
  have hvan : ∀ m y, y ∈ K m → ∀ n ∉ Finset.range m, (1 - g n y) = 0 := by
    intro m y hy n hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hg1 n (K.subset hn hy)]
    simp
  have hcont : Continuous fun x => ∑' n, (1 - g n x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    have heq : (fun y => ∑' n, (1 - g n y)) =ᶠ[𝓝 x]
        fun y => ∑ n ∈ Finset.range m, (1 - g n y) := by
      filter_upwards [hm] with y hy
      exact tsum_eq_sum (hvan m y hy)
    refine ContinuousAt.congr ?_ heq.symm
    exact (continuous_finsetSum _ fun n _ => continuous_const.sub (g n).continuous).continuousAt
  refine ⟨fun x => ∑' n, (1 - g n x), hcont, fun c => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge c
  refine (K.isCompact (N + 1)).of_isClosed_subset (isClosed_le hcont continuous_const) ?_
  intro x hx
  by_contra hxK
  simp only [mem_ofPred_eq] at hx
  obtain ⟨m, hm⟩ := K.exists_mem x
  have hsum : Summable fun n => (1 - g n x) := summable_of_ne_finset_zero (hvan m x hm)
  have hle : ∑ n ∈ Finset.range (N + 1), (1 - g n x) ≤ ∑' n, (1 - g n x) :=
    hsum.sum_le_tsum _ fun n _ => sub_nonneg.mpr (hgI n x).2
  have hterm : ∀ n ∈ Finset.range (N + 1), (1 - g n x) = 1 := by
    intro n hn
    simp only [Finset.mem_range] at hn
    have hx' : x ∈ (interior (K (n + 1)))ᶜ := fun hxi =>
      hxK (K.subset (by omega) (interior_subset hxi))
    rw [hg0 n hx']
    simp
  rw [Finset.sum_congr rfl hterm] at hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
  push_cast at hle
  linarith

/-- A locally compact, second countable Hausdorff space carries a metric inducing its
topology for which it is a proper metric space (closed balls are compact). Used for
[kallenberg2021], Lemma A2.4 (ii). -/
theorem exists_metricSpace_properSpace (X : Type*) [t : TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @ProperSpace X m.toPseudoMetricSpace := by
  obtain ⟨f, hf, hfc⟩ := exists_continuous_isCompact_setOf_le X
  obtain ⟨d, hd⟩ : ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = t :=
    ⟨TopologicalSpace.metrizableSpaceMetric X, rfl⟩
  subst hd
  have hinj : Function.Injective fun x : X => (x, f x) := fun x y h => congrArg Prod.fst h
  have htop : (MetricSpace.induced (fun x : X => (x, f x)) hinj
      (inferInstance : MetricSpace (X × ℝ))).toUniformSpace.toTopologicalSpace =
      d.toUniformSpace.toTopologicalSpace :=
    (isEmbedding_graph hf).eq_induced.symm
  refine ⟨MetricSpace.induced (fun x : X => (x, f x)) hinj
      (inferInstance : MetricSpace (X × ℝ)), htop, ?_⟩
  refine @ProperSpace.mk X (MetricSpace.induced (fun x : X => (x, f x)) hinj
      (inferInstance : MetricSpace (X × ℝ))).toPseudoMetricSpace fun x r => ?_
  rw [htop]
  have hcl : IsClosed ((fun y : X => (y, f y)) ⁻¹' Metric.closedBall (x, f x) r) :=
    Metric.isClosed_closedBall.preimage (continuous_id.prodMk hf)
  have hsub : (fun y : X => (y, f y)) ⁻¹' Metric.closedBall (x, f x) r ⊆
      {y | f y ≤ f x + r} := by
    intro y hy
    simp only [mem_preimage, Metric.mem_closedBall, Prod.dist_eq] at hy
    have h2 : dist (f y) (f x) ≤ r := le_trans (le_max_right _ _) hy
    rw [Real.dist_eq] at h2
    simp only [mem_ofPred_eq]
    linarith [(abs_le.mp h2).2]
  exact (hfc _).of_isClosed_subset hcl hsub

/-- If `P_K + P_L = P_R` for orthogonal projections onto subspaces `K`, `L`, `R` of a real inner
product space, then `P_L` vanishes on `K`. Used for [kallenberg2021], Lemma A4.7. -/
theorem starProjection_eq_zero_of_add_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K L R : Submodule ℝ H} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (h : ∀ x, K.starProjection x + L.starProjection x = R.starProjection x)
    {x : H} (hx : x ∈ K) : L.starProjection x = 0 := by
  set y := L.starProjection x with hy
  have hRx : R.starProjection x = x + y := by
    rw [← h x, K.starProjection_eq_self_iff.mpr hx]
  have hxy : ⟪x, y⟫_ℝ = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy, L.inner_starProjection_left_eq_right,
      L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x)]
  have hle : ‖x + y‖ ≤ ‖x‖ := hRx ▸ R.norm_starProjection_apply_le x
  have hsq : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_add_sq_real, hxy] at hsq
  have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hy0)

end Kallenberg.Internal.Measure
