/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.DefinitionsMeasurePaths

import Kallenberg.Internal.FunctionalConvergence.BallBasis
import Kallenberg.Internal.FunctionalConvergence.SmallCuts
import Kallenberg.Internal.FunctionalConvergence.LogWindows

/-! # Auxiliary results: Uniform control of triples by scalar projections

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`.

The three-time control holds on a Skorohod neighbourhood of every path, hence uniformly on a
relatively compact set of paths. It passes from the projections to the paths by compactness of the
set of triples. -/

@[expose] public section

open Filter
open scoped NNReal Topology Uniformity

namespace Kallenberg.Internal.VagueConvergence.JointOscillation

/-- Before the time `T`, the path `y` moves by less than `q` from time `0` within a time `D`, and
among three times within a distance `D` one of the two successive increments is smaller than `q`. -/
private def Controlled {S : Type*} [PseudoMetricSpace S] (T : ℝ≥0) (q D : ℝ) (y : ℝ≥0 → S) : Prop :=
  (∀ r : ℝ≥0, r < T → (r : ℝ) < D → dist (y 0) (y r) < q) ∧
    ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → (t : ℝ) - r < D → dist (y r) (y s) < q ∨ dist (y s) (y t) < q

private theorem Controlled.anti {S : Type*} [PseudoMetricSpace S] {T : ℝ≥0} {q D D' : ℝ} {y : ℝ≥0 → S} (h : Controlled T q D y)
    (hD : D' ≤ D) : Controlled T q D' y :=
  ⟨fun r hr hr' ↦ h.1 r hr (hr'.trans_le hD), fun r s t hrs hst ht htr ↦ h.2 r s t hrs hst ht (htr.trans_le hD)⟩

/-- Every càdlàg path has a Skorohod neighbourhood on which the three-time control holds with the
same spacing. -/
private theorem exists_eventually_controlled {S : Type*} [PseudoMetricSpace S] (x : CadlagMap ℝ≥0 S) (T : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    ∃ D > 0, ∀ᶠ y : CadlagMap ℝ≥0 S in 𝓝 x, Controlled T q D y := by
  have hq4 : 0 < q / 4 := by positivity
  obtain ⟨C, h0, -, hC⟩ := FunctionalConvergence.SmallCuts.cuts (T := ℝ≥0) (fun s t hst ↦ by
    have : (s : ℝ) ≤ t := hst
    simp only [bot_eq_zero', NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [abs_of_nonpos (by linarith)]
    ring) x (T + 1) (q / 4) hq4
  obtain ⟨g, hg, hsep⟩ := FunctionalConvergence.LogWindows.exists_pos_le_dist C
  let δ : ℝ := min g 1
  have hδ : 0 < δ := lt_min hg one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsep' : ∀ a ∈ C, ∀ b ∈ C, a < b → δ ≤ (b : ℝ) - a := by
    intro a ha b hb hab
    have h := hsep a ha b hb (ne_of_lt hab)
    rw [dist_comm, NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab))] at h
    exact (min_le_left _ _).trans h
  have hδ4 : 0 < δ / 4 := by positivity
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [FunctionalConvergence.BallBasis.skorohodBall_mem_nhds x (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1))
    (Metric.dist_mem_uniformity hδ4) (Metric.dist_mem_uniformity hq4)] with y hy
  obtain ⟨φ, hφ⟩ := hy
  -- The time change pulls the times before `T` back into the range of the cuts.
  have hback (s : ℝ≥0) (hs : s < T) : φ.symm s ≤ T + 1 ∧ |(s : ℝ) - φ.symm s| < δ / 4 ∧ dist (y s) (x (φ.symm s)) < q / 4 := by
    have hle : φ.symm s ≤ T + 1 := by
      by_contra! hlt
      have h1 : φ (T + 1) < s := by simpa using φ.strictMono hlt
      have h2 := (hφ (T + 1) ⟨zero_le, le_rfl⟩).1
      simp only [Set.mem_ofPred_eq, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_one] at h2
      have h3 := (abs_lt.1 h2).1
      have h4 : (φ (T + 1) : ℝ) < T := NNReal.coe_lt_coe.2 (h1.trans hs)
      linarith
    have h := hφ (φ.symm s) ⟨zero_le, hle⟩
    simp only [Set.mem_ofPred_eq, OrderIso.apply_symm_apply, NNReal.dist_eq] at h
    exact ⟨hle, h⟩
  -- Two times whose pullbacks are not separated by a cut have close values.
  have hclose (s t : ℝ≥0) (hs : s < T) (ht : t < T) (hst : s ≤ t) (hcut : ∀ c ∈ C, c ≤ φ.symm t → c ≤ φ.symm s) :
      dist (y s) (y t) < q := by
    obtain ⟨hs1, -, hs3⟩ := hback s hs
    obtain ⟨ht1, -, ht3⟩ := hback t ht
    have hnorm (a : ℝ≥0) (ha : a ≤ T + 1) : dist a ⊥ ≤ (T : ℝ) + 1 := by
      simpa [NNReal.dist_eq] using NNReal.coe_le_coe.2 ha
    have h := hC _ _ (hnorm _ hs1) (hnorm _ ht1) fun c hc ↦ ⟨fun h ↦ h.trans (φ.symm.monotone hst), hcut c hc⟩
    have h1 := dist_triangle4 (y s) (x (φ.symm s)) (x (φ.symm t)) (y t)
    rw [dist_comm (x (φ.symm t))] at h1
    linarith
  refine ⟨fun r hr hrD ↦ ?_, fun r s t hrs hst ht htr ↦ ?_⟩
  · have hT : 0 < T := zero_le.trans_lt hr
    refine hclose 0 r hT hr zero_le fun c hc hcr ↦ ?_
    by_contra! hlt
    have h1 := hsep' ⊥ h0 c hc (bot_le.trans_lt hlt)
    have h2 := (abs_lt.1 (hback r hr).2.1).1
    have h3 : (c : ℝ) ≤ φ.symm r := NNReal.coe_le_coe.2 hcr
    simp only [bot_eq_zero', NNReal.coe_zero] at h1
    linarith
  · by_contra! hcon
    have hs := hst.trans_lt ht
    have hr := hrs.trans_lt hs
    have h1 : ∃ c ∈ C, c ≤ φ.symm s ∧ φ.symm r < c := by
      by_contra! h
      exact hcon.1.not_gt (hclose r s hr hs hrs h)
    have h2 : ∃ c ∈ C, c ≤ φ.symm t ∧ φ.symm s < c := by
      by_contra! h
      exact hcon.2.not_gt (hclose s t hs ht hst h)
    obtain ⟨c, hc, hcs, hrc⟩ := h1
    obtain ⟨d, hd, hdt, hsd⟩ := h2
    have h3 := hsep' c hc d hd (hcs.trans_lt hsd)
    have h4 := (abs_lt.1 (hback r hr).2.1).2
    have h5 := (abs_lt.1 (hback t ht).2.1).1
    have h6 : (d : ℝ) ≤ φ.symm t := NNReal.coe_le_coe.2 hdt
    have h7 : (φ.symm r : ℝ) < c := NNReal.coe_lt_coe.2 hrc
    linarith

/-- The three-time control is uniform on a relatively compact set of càdlàg paths. -/
private theorem exists_forall_controlled {S : Type*} [PseudoMetricSpace S] {B : Set (CadlagMap ℝ≥0 S)} (hB : IsCompact (closure B))
    (T : ℝ≥0) {q : ℝ} (hq : 0 < q) : ∃ D > 0, ∀ y ∈ B, Controlled T q D y := by
  suffices h : ∃ D > 0, ∀ y ∈ closure B, Controlled T q D y by
    obtain ⟨D, hD, h⟩ := h
    exact ⟨D, hD, fun y hy ↦ h y (subset_closure hy)⟩
  refine hB.induction_on (p := fun s ↦ ∃ D > 0, ∀ y ∈ s, Controlled T q D y) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨D, hD, h⟩
    exact ⟨D, hD, fun y hy ↦ h y (hst hy)⟩
  · rintro s t ⟨D, hD, h⟩ ⟨D', hD', h'⟩
    exact ⟨min D D', lt_min hD hD', fun y hy ↦ hy.elim (fun hy ↦ (h y hy).anti (min_le_left _ _))
      fun hy ↦ (h' y hy).anti (min_le_right _ _)⟩
  · intro x _
    obtain ⟨D, hD, h⟩ := exists_eventually_controlled x T hq
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, D, hD, fun _ hy ↦ hy⟩

/-- Let `A` be a set of càdlàg paths in a metric space `E`, with values in a compact set `K` up to
the time `T`. Suppose that countably many continuous functions `p j` separate, by a single index,
the middle point of every triple from its two neighbours, and that the images of `A` under all `p j`
are relatively compact for the Skorohod topology. Then for all small `h`, uniformly over `A`, the
path moves by at most `ε` from time `0` within a time `h`, and among three times of `[0, T)` within
a distance `3 * h`, one of the two successive increments is at most `ε`. -/
theorem eventually_forall_dist_le {E : Type*} [MetricSpace E] (p : ℕ → C(E, ℝ≥0))
    (sep : ∀ a b c : E, a ≠ b → b ≠ c → ∃ j, p j a ≠ p j b ∧ p j b ≠ p j c)
    {A : Set (CadlagMap ℝ≥0 E)}
    (hc : ∀ j, IsCompact (closure (CadlagMap.postcomp (p j) '' A)))
    {T : ℝ≥0} {K : Set E} (hk : IsCompact K)
    (hv : ∀ x ∈ A, ∀ t ≤ T, x t ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ A,
      (∀ r : ℝ≥0, r < T → (r : ℝ) < h → dist (x 0) (x r) ≤ ε) ∧
      ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → (t : ℝ) - r < 3 * h →
        dist (x r) (x s) ≤ ε ∨ dist (x s) (x t) ≤ ε := by
  -- The compact set of the triples whose two successive distances are at least `ε`.
  let bad : Set (E × E × E) := K ×ˢ K ×ˢ K ∩ ({z | ε ≤ dist z.1 z.2.1} ∩ {z | ε ≤ dist z.2.1 z.2.2})
  have hbad : IsCompact bad := (hk.prod (hk.prod hk)).inter_right
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
  -- For small `h`, no path of `A` visits the triples of `bad` at times that are close.
  have key : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ A, (∀ r : ℝ≥0, r < T → (r : ℝ) < h → (x 0, x r, x 0) ∉ bad) ∧
      ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → (t : ℝ) - r < 3 * h → (x r, x s, x t) ∉ bad := by
    refine hbad.induction_on (p := fun B ↦ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ A,
      (∀ r : ℝ≥0, r < T → (r : ℝ) < h → (x 0, x r, x 0) ∉ B) ∧
        ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → (t : ℝ) - r < 3 * h → (x r, x s, x t) ∉ B) (by simp) ?_ ?_ ?_
    · intro B B' hBB' h
      filter_upwards [h] with h hh x hx
      exact ⟨fun r h1 h2 h3 ↦ (hh x hx).1 r h1 h2 (hBB' h3), fun r s t h1 h2 h3 h4 h5 ↦ (hh x hx).2 r s t h1 h2 h3 h4 (hBB' h5)⟩
    · intro B B' h h'
      filter_upwards [h, h'] with h hh hh' x hx
      exact ⟨fun r h1 h2 h3 ↦ h3.elim ((hh x hx).1 r h1 h2) ((hh' x hx).1 r h1 h2),
        fun r s t h1 h2 h3 h4 h5 ↦ h5.elim ((hh x hx).2 r s t h1 h2 h3 h4) ((hh' x hx).2 r s t h1 h2 h3 h4)⟩
    · rintro ⟨a, b, c⟩ ⟨-, hab, hbc⟩
      obtain ⟨j, h1, h2⟩ := sep a b c (dist_pos.1 (he.trans_le hab)) (dist_pos.1 (he.trans_le hbc))
      obtain ⟨q, hq, hq'⟩ := exists_between (lt_min (dist_pos.2 h1) (dist_pos.2 h2))
      have hopen : IsOpen ({z : E × E × E | q < dist (p j z.1) (p j z.2.1)} ∩ {z | q < dist (p j z.2.1) (p j z.2.2)}) :=
        (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (lt_min_iff.1 hq')), ?_⟩
      obtain ⟨D, hD, hctrl⟩ := exists_forall_controlled (hc j) T hq
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < D / 3 by positivity)] with h hh x hx
      have hx' := hctrl _ (Set.mem_image_of_mem _ hx)
      have hhD : 3 * h < D := by linarith [hh.2]
      refine ⟨fun r hr hrh hz ↦ ?_, fun r s t hrs hst ht htr hz ↦ ?_⟩
      · exact lt_asymm hz.1 (hx'.1 r hr (by linarith [hh.1]))
      · exact (hx'.2 r s t hrs hst ht (htr.trans hhD)).elim (lt_asymm hz.1) (lt_asymm hz.2)
  filter_upwards [key] with h hh x hx
  refine ⟨fun r hr hrh ↦ ?_, fun r s t hrs hst ht htr ↦ ?_⟩
  · by_contra! hlt
    exact (hh x hx).1 r hr hrh ⟨⟨hv x hx 0 zero_le, hv x hx r hr.le, hv x hx 0 zero_le⟩, hlt.le, by
      simpa [dist_comm] using hlt.le⟩
  · by_contra! hlt
    have hs := hst.trans ht.le
    exact (hh x hx).2 r s t hrs hst ht htr ⟨⟨hv x hx r (hrs.trans hs), hv x hx s hs, hv x hx t ht.le⟩, hlt.1.le, hlt.2.le⟩

end Kallenberg.Internal.VagueConvergence.JointOscillation
