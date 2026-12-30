/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.BallBasis
public import Kallenberg.Internal.FunctionalConvergence.ClockFit
public import Kallenberg.Internal.FunctionalConvergence.SmallCuts

/-! # Auxiliary results: Compatible uniformity from logarithmic slopes

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`.

Two paths are close when a time change with small logarithmic distortion brings one close to the
other on a large ball of the time axis. These relations form a basis of a countably generated
uniform structure, and its topology is the Skorohod topology. -/

@[expose] public section

open Filter
open scoped Topology Uniformity
open Kallenberg.Internal.FunctionalConvergence.ClockFit

namespace Kallenberg.Internal.FunctionalConvergence.LogWindows

/-- The path `y` is `e`-close to the path `x` on the window of radius `L`: for some time change `φ`
of distortion at most `e`, the points `y (φ t)` and `x t` are at distance at most `e` for every `t`
at distance at most `L` from the least time. -/
def rel {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] {S : Type*} [PseudoMetricSpace S] (L e : ℝ)
    (x y : CadlagMap T S) : Prop :=
  ∃ φ : T ≃o T, Good e φ ∧ ∀ t, dist t ⊥ ≤ L → dist (y (φ t)) (x t) ≤ e

section Clocks

variable {T : Type} [MetricSpace T] [LinearOrder T]

private lemma good_mono {e e' : ℝ} (h : e ≤ e') {φ : T ≃o T} (hφ : Good e φ) : Good e' φ :=
  ⟨fun t ↦ (hφ.1 t).trans h, fun s t ↦
    ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h)) dist_nonneg).trans (hφ.2 s t).1,
      (hφ.2 s t).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) dist_nonneg)⟩⟩

private lemma good_refl {e : ℝ} (he : 0 ≤ e) : Good e (OrderIso.refl T) := by
  refine ⟨fun t ↦ by simpa using he, fun s t ↦ ⟨?_, ?_⟩⟩
  · exact mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2 he))
  · exact le_mul_of_one_le_left dist_nonneg (Real.one_le_exp he)

private lemma good_symm {e : ℝ} {φ : T ≃o T} (hφ : Good e φ) : Good e φ.symm := by
  have h1 : Real.exp (-e) * Real.exp e = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨fun t ↦ ?_, fun s t ↦ ?_⟩
  · have := hφ.1 (φ.symm t)
    rwa [φ.apply_symm_apply, dist_comm] at this
  · obtain ⟨h2, h3⟩ := hφ.2 (φ.symm s) (φ.symm t)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h2 h3
    constructor
    · calc Real.exp (-e) * dist s t ≤ Real.exp (-e) * (Real.exp e * dist (φ.symm s) (φ.symm t)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = dist (φ.symm s) (φ.symm t) := by rw [← mul_assoc, h1, one_mul]
    · calc dist (φ.symm s) (φ.symm t) = Real.exp e * (Real.exp (-e) * dist (φ.symm s) (φ.symm t)) := by
            rw [← mul_assoc, mul_comm (Real.exp e), h1, one_mul]
        _ ≤ Real.exp e * dist s t := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

private lemma good_trans {e e' : ℝ} {φ ψ : T ≃o T} (hφ : Good e φ) (hψ : Good e' ψ) : Good (e + e') (φ.trans ψ) := by
  refine ⟨fun t ↦ ?_, fun s t ↦ ?_⟩
  · have h1 := dist_triangle (ψ (φ t)) (φ t) t
    have h2 := hφ.1 t
    have h3 := hψ.1 (φ t)
    change dist (ψ (φ t)) t ≤ e + e'
    linarith
  · obtain ⟨h1, h2⟩ := hφ.2 s t
    obtain ⟨h3, h4⟩ := hψ.2 (φ s) (φ t)
    change _ ≤ dist (ψ (φ s)) (ψ (φ t)) ∧ dist (ψ (φ s)) (ψ (φ t)) ≤ _
    constructor
    · rw [neg_add, add_comm, Real.exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h3
    · rw [add_comm, Real.exp_add, mul_assoc]
      exact h4.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

end Clocks

section Relations

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] {S : Type*} [PseudoMetricSpace S]

/-- The relation `rel L e` decreases in the radius `L` and increases in the error `e`. -/
theorem rel_mono {L L' e e' : ℝ} (hL : L' ≤ L) (he : e ≤ e') {x y : CadlagMap T S} (h : rel L e x y) : rel L' e' x y := by
  obtain ⟨φ, hφ, hxy⟩ := h
  exact ⟨φ, good_mono he hφ, fun t ht ↦ (hxy t (ht.trans hL)).trans he⟩

/-- The relation `rel L e` is reflexive for `e ≥ 0`. -/
theorem rel_refl (L : ℝ) {e : ℝ} (he : 0 ≤ e) (x : CadlagMap T S) : rel L e x x :=
  ⟨OrderIso.refl T, good_refl he, fun t _ ↦ by simpa using he⟩

private lemma dist_apply_bot_le {e : ℝ} {φ : T ≃o T} (hφ : Good e φ) (t : T) : dist (φ t) ⊥ ≤ dist t ⊥ + e := by
  linarith [dist_triangle (φ t) t ⊥, hφ.1 t]

/-- Inversion of the time change: `rel` is symmetric, up to a loss of `e` in the radius. -/
theorem rel_symm {L e : ℝ} {x y : CadlagMap T S} (h : rel (L + e) e x y) : rel L e y x := by
  obtain ⟨φ, hφ, hxy⟩ := h
  refine ⟨φ.symm, good_symm hφ, fun t ht ↦ ?_⟩
  have h1 := hxy (φ.symm t) ((dist_apply_bot_le (good_symm hφ) t).trans (by linarith))
  rwa [φ.apply_symm_apply, dist_comm] at h1

/-- Composition of the time changes: `rel` satisfies a triangle inequality, up to a loss of `e` in
the radius of the second relation. -/
theorem rel_trans {L e e' : ℝ} {x y z : CadlagMap T S} (h : rel L e x y) (h' : rel (L + e) e' y z) : rel L (e + e') x z := by
  obtain ⟨φ, hφ, hxy⟩ := h
  obtain ⟨ψ, hψ, hyz⟩ := h'
  refine ⟨φ.trans ψ, good_trans hφ hψ, fun t ht ↦ ?_⟩
  have h1 := hxy t ht
  have h2 := hyz (φ t) ((dist_apply_bot_le hφ t).trans (by linarith))
  have h3 := dist_triangle (z (ψ (φ t))) (y (φ t)) (x t)
  change dist (z (ψ (φ t))) (x t) ≤ e + e'
  linarith

variable (T S) in
/-- The filter generated by the relations `rel L e`, `e > 0`. -/
private def windowFilter : Filter (CadlagMap T S × CadlagMap T S) where
  sets := {s | ∃ L e : ℝ, 0 < e ∧ {q | rel L e q.1 q.2} ⊆ s}
  univ_sets := ⟨0, 1, one_pos, Set.subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨L, e, he, h⟩ hst
    exact ⟨L, e, he, h.trans hst⟩
  inter_sets := by
    rintro s t ⟨L, e, he, h⟩ ⟨L', e', he', h'⟩
    exact ⟨max L L', min e e', lt_min he he', fun _ hq ↦
      ⟨h (rel_mono (le_max_left _ _) (min_le_left _ _) hq), h' (rel_mono (le_max_right _ _) (min_le_right _ _) hq)⟩⟩

private lemma hasBasis_windowFilter :
    (windowFilter T S).HasBasis (fun p : ℝ × ℝ ↦ 0 < p.2) fun p ↦ {q | rel p.1 p.2 q.1 q.2} :=
  ⟨fun _ ↦ ⟨fun ⟨L, e, he, h⟩ ↦ ⟨(L, e), he, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p.1, p.2, hp, h⟩⟩⟩

private lemma isCountablyGenerated_windowFilter : (windowFilter T S).IsCountablyGenerated := by
  have h : (windowFilter T S).HasBasis (fun _ : ℕ ↦ True) fun n ↦ {q | rel (n : ℝ) (1 / ((n : ℝ) + 1)) q.1 q.2} := by
    refine hasBasis_windowFilter.to_hasBasis (fun p hp ↦ ?_) fun n _ ↦ ⟨((n : ℝ), 1 / ((n : ℝ) + 1)), by positivity, subset_rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
    refine ⟨max n m, trivial, fun q hq ↦ rel_mono (hn.trans (Nat.cast_le.2 (le_max_left n m))) ?_ hq⟩
    exact (Nat.one_div_le_one_div (le_max_right n m)).trans hm.le
  exact h.isCountablyGenerated

variable (T S) in
/-- The uniform structure with entourages generated by the relations `rel L e`, `e > 0`. -/
private def windowCore : UniformSpace.Core (CadlagMap T S) :=
  .mk' (windowFilter T S) (fun _ ⟨L, _, he, h⟩ x ↦ h (rel_refl L he.le x))
    (fun _ ⟨L, e, he, h⟩ ↦ ⟨L + e, e, he, fun _ hq ↦ h (rel_symm hq)⟩)
    fun r ⟨L, e, he, h⟩ ↦ by
      refine ⟨_, ⟨max L (L + e / 2), e / 2, half_pos he, subset_rfl⟩, ?_⟩
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      refine h ?_
      have := rel_trans (rel_mono (le_max_left _ _) le_rfl hxy) (rel_mono (le_max_right _ _) le_rfl hyz)
      rwa [add_halves] at this

end Relations

section Topology

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T] [DenselyOrdered T] [ProperSpace T]
  {S : Type*} [PseudoMetricSpace S]

omit [OrderTopology T] [DenselyOrdered T] [ProperSpace T] in
/-- Every Skorohod neighbourhood of `x` contains a window around `x`. -/
private lemma exists_window_subset {x : CadlagMap T S} {G : Set (CadlagMap T S)} (hG : G ∈ 𝓝 x) :
    ∃ L e : ℝ, 0 < e ∧ {y | rel L e x y} ⊆ G := by
  obtain ⟨K, hK, U, hU, V, hV, h⟩ := BallBasis.exists_skorohodBall_subset hG
  obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (⊥ : T)
  obtain ⟨a, ha, haU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨b, hb, hbV⟩ := Metric.mem_uniformity_dist.1 hV
  have hab : 0 < min a b := lt_min ha hb
  refine ⟨L, min a b / 2, half_pos hab, fun y ⟨φ, hφ, hxy⟩ ↦ h ⟨φ, fun t ht ↦ ⟨haU ?_, hbV ?_⟩⟩⟩
  · linarith [hφ.1 t, min_le_left a b]
  · linarith [hxy t (hL ht), min_le_right a b]

/-- The points of a finite set in a metric space have a positive lower bound on their mutual
distances. -/
theorem exists_pos_le_dist {X : Type*} [MetricSpace X] (C : Finset X) : ∃ h > 0, ∀ s ∈ C, ∀ t ∈ C, s ≠ t → h ≤ dist s t := by
  classical
  let D : Finset ℝ := insert 1 (C.offDiag.image fun p ↦ dist p.1 p.2)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨D.min' hD, (Finset.lt_min'_iff _ _).2 fun r hr ↦ ?_, fun s hs t ht hst ↦ D.min'_le _ ?_⟩
  · rcases Finset.mem_insert.1 hr with rfl | hr
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      exact dist_pos.2 (Finset.mem_offDiag.1 hp).2.2
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(s, t), Finset.mem_offDiag.2 ⟨hs, ht, hst⟩, rfl⟩)

/-- The windows around `x` are Skorohod neighbourhoods of `x`. -/
private lemma window_mem_nhds (a : Axis T) (x : CadlagMap T S) (L : ℝ) {e : ℝ} (he : 0 < e) : {y | rel L e x y} ∈ 𝓝 x := by
  obtain ⟨C, hbot, htop, hC⟩ := SmallCuts.cuts a.1 x (L + 2) (e / 2) (half_pos he)
  obtain ⟨h, hh, hsep⟩ := exists_pos_le_dist C
  obtain ⟨δ, hδ, hfit⟩ := exists_orderIso_good a (lt_min one_pos (half_pos he)) hh
  have hη : 0 < min 1 (min δ (e / 2)) := lt_min one_pos (lt_min hδ (half_pos he))
  have hη1 : min 1 (min δ (e / 2)) ≤ 1 := min_le_left _ _
  have hη2 : min 1 (min δ (e / 2)) ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : min 1 (min δ (e / 2)) ≤ e / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hK : IsCompact ((C : Set T) ∪ Metric.closedBall ⊥ (L + 2)) := C.finite_toSet.isCompact.union (isCompact_closedBall _ _)
  refine mem_of_superset (BallBasis.skorohodBall_mem_nhds x hK (Metric.dist_mem_uniformity hη) (Metric.dist_mem_uniformity hη)) ?_
  rintro y ⟨ψ, hψ⟩
  obtain ⟨φ, hφ, hφC⟩ := hfit C ψ hbot ψ.map_bot
    (fun t ht ↦ ⟨htop t ht, le_antisymm (ht _) (by simpa using ψ.monotone (ht (ψ.symm t)))⟩) hsep
    fun s hs ↦ (hψ s (.inl hs)).1.le.trans hη2
  refine ⟨φ, good_mono ((min_le_right _ _).trans (half_le_self he.le)) hφ, fun t ht ↦ ?_⟩
  have hψs : ψ (ψ.symm (φ t)) = φ t := ψ.apply_symm_apply _
  set s := ψ.symm (φ t) with hs
  have hφt : dist (φ t) ⊥ ≤ L + 1 := by
    linarith [dist_apply_bot_le hφ t, min_le_left (1 : ℝ) (e / 2)]
  have hsL : dist s ⊥ ≤ L + 2 := by
    by_contra! hlt
    have hL : 0 ≤ L := dist_nonneg.trans ht
    obtain ⟨p, hp, hpL⟩ := intermediate_value_Icc (bot_le : (⊥ : T) ≤ s) (f := fun u ↦ dist u ⊥) (by fun_prop)
      (show L + 2 ∈ Set.Icc _ _ from ⟨by rw [dist_self]; linarith, hlt.le⟩)
    dsimp only at hpL
    have h1 : dist (ψ p) p < 1 := (hψ p (.inr hpL.le)).1.trans_le hη1
    have h2 : ψ p ≤ φ t := hψs ▸ ψ.monotone hp.2
    have h3 := a.1 _ _ h2
    have h4 := dist_triangle p (ψ p) ⊥
    rw [dist_comm p (ψ p)] at h4
    linarith [dist_nonneg (x := ψ p) (y := φ t)]
  have hcut : ∀ c ∈ C, c ≤ s ↔ c ≤ t := fun c hc ↦ by
    rw [← ψ.le_iff_le, hψs, ← hφC c hc, φ.le_iff_le]
  have h1 := (hψ s (.inr hsL)).2
  change dist (y (ψ s)) (x s) < _ at h1
  rw [hψs] at h1
  linarith [dist_triangle (y (φ t)) (x s) (x t), hC s t hsL (by linarith) hcut]

/-- On a time axis, the Skorohod topology comes from a countably generated uniform structure, for
which the relations `rel L e` with `e > 0` form a basis of entourages. -/
theorem exists_uniformSpace_skorohodTopology (a : Kallenberg.Internal.FunctionalConvergence.ClockFit.Axis T) :
    ∃ U : UniformSpace (CadlagMap T S), CadlagMap.skorohodTopology = U.toTopologicalSpace ∧ (𝓤[U]).IsCountablyGenerated ∧
      (𝓤[U]).HasBasis (fun p : ℝ × ℝ => 0 < p.2) (fun p => {q | rel p.1 p.2 q.1 q.2}) := by
  refine ⟨.ofCore (windowCore T S), ?_, isCountablyGenerated_windowFilter, hasBasis_windowFilter⟩
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  have h := @nhds_basis_uniformity' _ _ (.ofCore (windowCore T S)) _ _ hasBasis_windowFilter x
  refine Filter.ext fun G ↦ Iff.trans ⟨fun hG ↦ ?_, ?_⟩ h.mem_iff.symm
  · obtain ⟨L, e, he, hLe⟩ := exists_window_subset hG
    exact ⟨(L, e), he, hLe⟩
  · rintro ⟨p, hp, hpG⟩
    exact mem_of_superset (window_mem_nhds a x p.1 hp) hpG

end Topology

end Kallenberg.Internal.FunctionalConvergence.LogWindows
