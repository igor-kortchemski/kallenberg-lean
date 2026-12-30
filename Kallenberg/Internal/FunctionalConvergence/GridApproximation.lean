/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.CutSets
public import Kallenberg.Internal.FunctionalConvergence.LogWindows
public import Kallenberg.Internal.FunctionalConvergence.StepSampler
-- `import all` for the private `good_mono`
import all Kallenberg.Internal.FunctionalConvergence.LogWindows

/-! # Auxiliary results: Clock fitted to dense observations

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`.

A path whose modified modulus is small is close, for the relations `LogWindows.rel`, to the step
path built from its values on a finite grid. The grid is taken in a given dense set of times, and it
does not depend on the path. -/

@[expose] public section

open scoped ENNReal NNReal

namespace Kallenberg.Internal.FunctionalConvergence.GridApproximation

/-- A dense set of times contains a finite grid with, right after each time of `[0, H]`, a point at
distance less than `r`. -/
private theorem exists_grid {A : Set ℝ≥0} (ha : Dense A) (H : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset ℝ≥0, (∀ b ∈ G, b ∈ A) ∧ ∀ s ≤ H, ∃ b ∈ G, s < b ∧ dist b s < r := by
  classical
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := H)).elim_finite_subcover (fun b : A ↦ Set.Iio (b : ℝ≥0) ∩ Metric.ball (b : ℝ≥0) r)
    (fun b ↦ isOpen_Iio.inter Metric.isOpen_ball) fun s _ ↦ by
      obtain ⟨b, hb, hsb, hbr⟩ := ha.exists_between (lt_add_of_pos_right s (Real.toNNReal_pos.2 hr))
      refine Set.mem_iUnion.2 ⟨⟨b, hb⟩, hsb, ?_⟩
      have h1 : (s : ℝ) < b := hsb
      have h2 : (b : ℝ) < s + r := by simpa [hr.le] using NNReal.coe_lt_coe.2 hbr
      rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
      constructor <;> linarith
  refine ⟨F.image Subtype.val, fun b hb ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
    exact c.2
  · obtain ⟨b, hbF, hsb, hbr⟩ := Set.mem_iUnion₂.1 (hF ⟨zero_le, hs⟩)
    exact ⟨b, Finset.mem_image_of_mem _ hbF, hsb, by rwa [dist_comm]⟩

/-- The grid point used at time `t` is at most `t`, or it is the least point of the grid. -/
private theorem pick_le_or {G : Finset ℝ≥0} (hg : G.Nonempty) (t : ℝ≥0) :
    (StepSampler.pick G hg t : ℝ≥0) ≤ t ∨ ∀ r ∈ G, (StepSampler.pick G hg t : ℝ≥0) ≤ r := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  push Not at h
  exact (StepSampler.le_pick_iff hg (StepSampler.pick G hg t).2 le_rfl (fun _ _ ↦ id) h t).1 le_rfl

/-- Approximation by finitely many observations: for a dense set `A` of times, a radius `L`, an
error `e > 0` and a spacing `h > 0`, there is a finite grid `G ⊆ A` such that every path `x` with
modified modulus `w̃ (x, h) < e` up to the time `max L 0 + 2` is `e`-close, on the window of radius
`L`, to the step path built from the values of `x` on `G`. The grid does not depend on `x`. -/
theorem exists_finset_rel_step {S : Type*} [PseudoMetricSpace S] {A : Set ℝ≥0} (ha : Dense A) (L e h : ℝ) (he : 0 < e) (hh : 0 < h) :
    ∃ (G : Finset ℝ≥0) (hg : G.Nonempty), (∀ r ∈ G, r ∈ A) ∧ ∀ x : CadlagMap ℝ≥0 S,
      modifiedModulus x (Real.toNNReal L + 2) h < ENNReal.ofReal e →
        Kallenberg.Internal.FunctionalConvergence.LogWindows.rel L e x (Kallenberg.Internal.FunctionalConvergence.StepSampler.step G hg (fun i => x i)) := by
  classical
  obtain ⟨δ, hδ, hfit⟩ := ClockFit.exists_orderIso_good ClockFit.axis_nnreal (lt_min one_pos he) hh
  obtain ⟨G, hGA, hG⟩ := exists_grid ha (Real.toNNReal L + 2) (lt_min hδ (lt_min hh one_pos))
  obtain ⟨b₀, hb₀G, -, hb₀⟩ := hG 0 zero_le
  have hb₀' : (b₀ : ℝ) < min δ (min h 1) := by simpa [NNReal.dist_eq] using hb₀
  have hb₀h : (b₀ : ℝ) < h := hb₀'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb₀1 : (b₀ : ℝ) < 1 := hb₀'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hg : G.Nonempty := ⟨b₀, hb₀G⟩
  refine ⟨G, hg, hGA, fun x hx ↦ ?_⟩
  obtain ⟨C, ⟨h0, hlt, hsep⟩, a, hab, hq⟩ := CutSets.exists_finset_of_modifiedModulus_lt (by positivity) hx
  -- the first grid point after a cut
  have hnext : ∀ c : ℝ≥0, ∃ b, c ∈ C → b ∈ G ∧ c ≤ b ∧ dist b c ≤ δ ∧ ∀ r ∈ G, c ≤ r → b ≤ r := fun c ↦ by
    by_cases hc : c ∈ C
    · obtain ⟨b, hbG, hcb, hbc⟩ := hG c (hlt c hc).le
      have hne : (G.filter (c ≤ ·)).Nonempty := ⟨b, Finset.mem_filter.2 ⟨hbG, hcb.le⟩⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
      have h3 : (G.filter (c ≤ ·)).min' hne ≤ b := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hbG, hcb.le⟩)
      refine ⟨_, fun _ ↦ ⟨h1, h2, ?_, fun r hr hcr ↦ Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hr, hcr⟩)⟩⟩
      have h2' : (c : ℝ) ≤ (G.filter (c ≤ ·)).min' hne := h2
      have h3' : ((G.filter (c ≤ ·)).min' hne : ℝ) ≤ b := h3
      rw [NNReal.dist_eq] at hbc ⊢
      rw [abs_of_nonneg (sub_nonneg.2 h2')]
      linarith [le_abs_self ((b : ℝ) - c), min_le_left δ (min h 1)]
    · exact ⟨0, fun h ↦ (hc h).elim⟩
  choose g hgC using hnext
  obtain ⟨φ, hφ, hφC⟩ := hfit C (fun c ↦ if c = 0 then 0 else g c) h0 (ite_eq_left rfl) (fun t ht ↦ (not_isTop t ht).elim)
    (fun s hs t ht hst ↦ by
      rw [NNReal.dist_eq]
      rcases lt_or_gt_of_ne hst with hst | hst
      · linarith [hsep s hs t ht hst, neg_abs_le ((s : ℝ) - t)]
      · exact (hsep t ht s hs hst).trans (le_abs_self _))
    fun s hs ↦ by
      by_cases hs0 : s = 0
      · simpa [hs0] using hδ.le
      · simpa [hs0] using (hgC s hs).2.2.1
  refine ⟨φ, LogWindows.good_mono (min_le_right _ _) hφ, fun t ht ↦ ?_⟩
  rw [StepSampler.step_apply]
  have htL : (t : ℝ) ≤ L := by simpa [NNReal.dist_eq] using ht
  have hL : ((Real.toNNReal L : ℝ≥0) : ℝ) = L := Real.coe_toNNReal _ (t.2.trans htL)
  have hφt : (φ t : ℝ) ≤ L + 1 := by
    have h1 := (hφ.1 t).trans (min_le_left _ _)
    rw [NNReal.dist_eq] at h1
    linarith [le_abs_self ((φ t : ℝ) - t)]
  have htH : t < Real.toNNReal L + 2 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, hL, NNReal.coe_ofNat]
    linarith
  have hpH : (StepSampler.pick G hg (φ t) : ℝ≥0) < Real.toNNReal L + 2 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, hL, NNReal.coe_ofNat]
    rcases pick_le_or hg (φ t) with h1 | h1
    · linarith [NNReal.coe_le_coe.2 h1]
    · linarith [NNReal.coe_le_coe.2 (h1 b₀ hb₀G), t.coe_nonneg]
  have hcut : ∀ c ∈ C, c ≤ (StepSampler.pick G hg (φ t) : ℝ≥0) ↔ c ≤ t := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact iff_of_true zero_le zero_le
    · obtain ⟨h1, h2, -, h3⟩ := hgC c hc
      have h4 : b₀ < c := by
        have := hsep 0 h0 c hc (pos_iff_ne_zero.2 hc0)
        rw [NNReal.coe_zero, sub_zero] at this
        exact NNReal.coe_lt_coe.1 (hb₀h.trans_le this)
      have h5 : φ c = g c := by simpa [hc0] using hφC c hc
      rw [StepSampler.le_pick_iff _ h1 h2 h3 ⟨b₀, hb₀G, h4⟩, ← h5, φ.le_iff_le]
  have hfin := (hq _ _ hpH htH hcut).trans hab.le
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff he.le] at hfin

end Kallenberg.Internal.FunctionalConvergence.GridApproximation
