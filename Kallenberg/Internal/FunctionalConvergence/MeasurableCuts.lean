/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
public import Kallenberg.Internal.FunctionalConvergence.CutSets
public import Kallenberg.FunctionalConvergence.SkorohodSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Auxiliary results: Compact feasibility for rational observations

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`.

The modified modulus is an infimum over uncountably many partitions. It is smaller than `a` iff, for
some number `n` of cuts and some rational `b < a`, a vector of `n` cuts in a compact set satisfies
countably many closed constraints: between two rational times that no cut separates, the path moves
by at most `b`. By compactness it is enough to satisfy every finite set of constraints, and this is
a measurable condition on the path. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace MeasurableCuts

/-- The existence of a point of a compact set that satisfies countably many alternatives, each
between a measurable condition on the parameter and a closed condition on the point, is a measurable
condition on the parameter. -/
private lemma measurableSet_feasible {X α ι : Type*} [MeasurableSpace X] [TopologicalSpace α] [Countable ι] {A : Set α}
    (hA : IsCompact A) {G : ι → Set X} (hG : ∀ p, MeasurableSet (G p)) {H : ι → Set α} (hH : ∀ p, IsClosed (H p)) :
    MeasurableSet {x | ∃ u ∈ A, ∀ p, x ∈ G p ∨ u ∈ H p} := by
  classical
  have key : {x | ∃ u ∈ A, ∀ p, x ∈ G p ∨ u ∈ H p} =
      ⋂ P : Finset ι, ⋃ J : Finset ι, ⋃ _ : ∃ u ∈ A, ∀ p ∈ J, u ∈ H p, ⋂ p ∈ P, ⋂ _ : p ∉ J, G p := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, hu, hx⟩ P ↦ ?_, fun hx ↦ ?_⟩
    · exact ⟨P.filter fun p ↦ u ∈ H p, ⟨u, hu, fun p hp ↦ (Finset.mem_filter.1 hp).2⟩, fun p hp hpJ ↦
        (hx p).resolve_right fun h ↦ hpJ (Finset.mem_filter.2 ⟨hp, h⟩)⟩
    · obtain ⟨u, hu, hu'⟩ := hA.inter_iInter_nonempty (fun p ↦ {u | x ∈ G p ∨ u ∈ H p})
        (fun p ↦ IsClosed.union isClosed_const (hH p)) fun P ↦ by
          obtain ⟨J, ⟨u, hu, hJ⟩, hP⟩ := hx P
          refine ⟨u, hu, Set.mem_iInter₂.2 fun p hp ↦ ?_⟩
          by_cases hpJ : p ∈ J
          · exact .inr (hJ p hpJ)
          · exact .inl (hP p hp hpJ)
      exact ⟨u, hu, Set.mem_iInter.1 hu'⟩
  rw [key]
  exact .iInter fun P ↦ .iUnion fun J ↦ .iUnion fun _ ↦ .iInter fun p ↦ .iInter fun _ ↦ .iInter fun _ ↦ hG p

/-- A property that holds just after `t` holds at some rational time after `t`. -/
private lemma exists_nnrat_of_eventually {t : ℝ≥0} {p : ℝ≥0 → Prop} (h : ∀ᶠ s in 𝓝[>] t, p s) : ∃ q : ℚ≥0, t < q ∧ p q := by
  obtain ⟨v, hv, hvp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ := denseRange_nnratCast.exists_between hv
  exact ⟨q, h1, hvp ⟨h1, h2⟩⟩

section Paths

variable {S : Type*} [PseudoMetricSpace S]

/-- An excessive distance persists when the first time moves slightly to the right. -/
private lemma eventually_lt_edist (x : CadlagMap ℝ≥0 S) {r : ℝ≥0} {a : S} {b : ℝ≥0∞} (h : b < edist (x r) a) :
    ∀ᶠ s in 𝓝[>] r, b < edist (x s) a :=
  ((x.isCadlag.isRightContinuous r).tendsto.edist tendsto_const_nhds).eventually (lt_mem_nhds h)

/-- The vectors of `n` cuts of `[0, t]` at distance at least `h` from `0` and from each other. -/
private def cutVectors (t : ℝ≥0) (h : ℝ) (n : ℕ) : Set (Fin n → ℝ≥0) :=
  {u | (∀ i, u i ∈ Set.Icc 0 t) ∧ (∀ i, h ≤ u i) ∧ ∀ i j, i ≠ j → h ≤ dist (u i) (u j)}

private lemma isCompact_cutVectors (t : ℝ≥0) (h : ℝ) (n : ℕ) : IsCompact (cutVectors t h n) := by
  have h1 : IsCompact {u : Fin n → ℝ≥0 | ∀ i, u i ∈ Set.Icc 0 t} := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have h2 : IsClosed {u : Fin n → ℝ≥0 | ∀ i, h ≤ u i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (NNReal.continuous_coe.comp (continuous_apply i))
  have h3 : IsClosed {u : Fin n → ℝ≥0 | ∀ i j, i ≠ j → h ≤ dist (u i) (u j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  exact h1.inter_right (h2.inter h3)

/-- The ordered pairs of rational times before `t`. -/
private abbrev RatPair (t : ℝ≥0) : Type := {p : ℚ≥0 × ℚ≥0 // p.1 < p.2 ∧ (p.2 : ℝ≥0) < t}

/-- The modified modulus is smaller than `a` iff some vector of cuts satisfies the constraints at
the rational times, for some rational bound smaller than `a`. -/
private lemma modifiedModulus_lt_iff (x : CadlagMap ℝ≥0 S) {t : ℝ≥0} (ht : 0 < t) (h : ℝ) (a : ℝ≥0∞) :
    modifiedModulus x t h < a ↔ ∃ (n : ℕ) (b : ℚ) (_ : (Real.toNNReal b : ℝ≥0∞) < a), ∃ u ∈ cutVectors t h n, ∀ p : RatPair t,
      edist (x p.1.1) (x p.1.2) ≤ (Real.toNNReal b : ℝ≥0∞) ∨ ∃ i, u i ∈ Set.Icc (p.1.1 : ℝ≥0) p.1.2 := by
  classical
  constructor
  · intro hlt
    obtain ⟨C, ⟨h0, hCt, hsep⟩, b', hb', hq⟩ := CutSets.exists_finset_of_modifiedModulus_lt ht hlt
    obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb'
    let e := (C.erase 0).equivFin
    have he (i) : ((e.symm i : ℝ≥0) ≠ 0) ∧ (e.symm i : ℝ≥0) ∈ C := Finset.mem_erase.1 (e.symm i).2
    refine ⟨_, b, hb2, fun i ↦ (e.symm i : ℝ≥0), ⟨fun i ↦ ⟨zero_le, (hCt _ (he i).2).le⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun p ↦ ?_⟩
    · simpa using hsep 0 h0 _ (he i).2 (pos_iff_ne_zero.2 (he i).1)
    · have hne : (e.symm i : ℝ≥0) ≠ e.symm j := fun h ↦ hij (e.symm.injective (Subtype.ext h))
      rw [NNReal.dist_eq]
      rcases lt_or_gt_of_ne hne with hl | hl
      · rw [abs_sub_comm]
        exact (hsep _ (he i).2 _ (he j).2 hl).trans (le_abs_self _)
      · exact (hsep _ (he j).2 _ (he i).2 hl).trans (le_abs_self _)
    · refine or_iff_not_imp_right.2 fun hp ↦ ?_
      have hrs : (p.1.1 : ℝ≥0) < p.1.2 := NNRat.cast_lt.2 p.2.1
      refine (hq _ _ (hrs.trans p.2.2) p.2.2 fun c hc ↦ ⟨fun h ↦ h.trans hrs.le, fun hcs ↦ ?_⟩).trans hb1.le
      by_contra hcr
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hcr zero_le
      exact hp ⟨e ⟨c, Finset.mem_erase.2 ⟨hc0, hc⟩⟩, by simpa using ⟨(not_le.1 hcr).le, hcs⟩⟩
  · rintro ⟨n, b, hb, u, ⟨-, hu0, hsep⟩, hp⟩
    refine lt_of_le_of_lt (CutSets.bound (C := insert 0 ((Finset.univ.image u).filter (· < t))) ⟨by simp, ?_, ?_⟩ ?_) hb
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ht
      · exact (Finset.mem_filter.1 hc).2
    · intro c hc d hd hcd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd hcd not_lt_zero
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hd).1
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simpa using hu0 j
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
      have := hsep j i fun hij ↦ hcd.ne (hij ▸ rfl)
      rwa [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hcd))] at this
    · -- it is enough to treat two times in increasing order
      have main (r s : ℝ≥0) (hrs : r < s) (hs : s < t)
          (hc : ∀ c ∈ insert 0 ((Finset.univ.image u).filter (· < t)), c ≤ r ↔ c ≤ s) :
          edist (x r) (x s) ≤ (Real.toNNReal b : ℝ≥0∞) := by
        by_contra! hlt
        have hu (i) (hi : u i ≤ s) : u i ≤ r :=
          (hc _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi.trans_lt hs⟩))).2 hi
        obtain ⟨r', hr', hr's, hlt'⟩ :=
          exists_nnrat_of_eventually ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hrs)).and (eventually_lt_edist x hlt))
        rw [edist_comm] at hlt'
        have hcut : ∀ᶠ s' in 𝓝[>] s, ∀ i, s < u i → s' < u i := eventually_all.2 fun i ↦ by
          by_cases hi : s < u i
          · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hi)] with s' hs' _ using hs'
          · exact .of_forall fun _ h ↦ absurd h hi
        obtain ⟨s', hs', ⟨hs't, hlt''⟩, hcut'⟩ := exists_nnrat_of_eventually
          (((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hs)).and (eventually_lt_edist x hlt')).and hcut)
        rcases hp ⟨(r', s'), NNRat.cast_lt.1 (lt_trans (Set.mem_Iio.1 hr's) hs'), hs't⟩ with h | ⟨i, hi1, hi2⟩
        · rw [edist_comm] at hlt''
          exact h.not_gt hlt''
        · rcases le_or_gt (u i) s with his | his
          · exact ((hu i his).trans_lt hr').not_ge hi1
          · exact (hcut' i his).not_ge hi2
      intro r s hr hs hc
      rcases lt_trichotomy r s with hrs | rfl | hrs
      · exact main r s hrs hs hc
      · simp
      · rw [edist_comm]
        exact main s r hrs hr fun c hcC ↦ (hc c hcC).symm

/-- The rational times up to `t`, with `t` itself. -/
private def ratTimes (t : ℝ≥0) : Set ℝ≥0 := insert t (Set.range (fun q : ℚ≥0 ↦ (q : ℝ≥0)) ∩ Set.Iic t)

private lemma countable_ratTimes (t : ℝ≥0) : (ratTimes t).Countable :=
  ((Set.countable_range _).mono Set.inter_subset_left).insert t

private lemma le_of_mem_ratTimes {t s : ℝ≥0} (hs : s ∈ ratTimes t) : s ≤ t :=
  hs.elim (fun h ↦ h.le) fun h ↦ h.2

/-- The ordinary modulus of a càdlàg path on `[0, t]` is a supremum over rational times and `t`. -/
private lemma modulusOfContinuityOn_eq (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) (h : ℝ) :
    modulusOfContinuityOn (Set.Iic t) x h =
      ⨆ (p : ratTimes t × ratTimes t) (_ : dist (p.1 : ℝ≥0) p.2 ≤ h), edist (x p.1) (x p.2) := by
  refine le_antisymm ?_ (iSup₂_le fun p hp ↦ le_iSup₂_of_le (p.1 : ℝ≥0) (le_of_mem_ratTimes p.1.2) <|
    le_iSup₂_of_le (p.2 : ℝ≥0) (le_of_mem_ratTimes p.2.2) <| le_iSup_of_le hp le_rfl)
  have main (r s : ℝ≥0) (hrs : r < s) (hs : s ≤ t) (hd : (s : ℝ) - r ≤ h) : edist (x r) (x s) ≤
      ⨆ (p : ratTimes t × ratTimes t) (_ : dist (p.1 : ℝ≥0) p.2 ≤ h), edist (x p.1) (x p.2) := by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨r', hr', hr's, hlt⟩ :=
      exists_nnrat_of_eventually ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hrs)).and (eventually_lt_edist x hc))
    have hr's' : ((r' : ℝ≥0) : ℝ) < s := NNReal.coe_lt_coe.2 hr's
    have hr'' : (r : ℝ) < (r' : ℝ≥0) := NNReal.coe_lt_coe.2 hr'
    have hr't : (r' : ℝ≥0) ∈ ratTimes t := .inr ⟨⟨r', rfl⟩, (le_of_lt hr's).trans hs⟩
    rcases hs.eq_or_lt with rfl | hst
    · refine hlt.trans_le (le_iSup₂_of_le (⟨r', hr't⟩, ⟨s, .inl rfl⟩) ?_ le_rfl)
      rw [dist_comm, NNReal.dist_eq, abs_of_pos (sub_pos.2 hr's')]
      linarith
    · rw [edist_comm] at hlt
      have hslack : ∀ᶠ s' : ℝ≥0 in 𝓝[>] s, (s' : ℝ) < (r' : ℝ≥0) + h :=
        eventually_nhdsWithin_of_eventually_nhds (NNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const (by linarith))
      obtain ⟨s', hs', ⟨hs't, hlt'⟩, hsl⟩ := exists_nnrat_of_eventually
        (((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hst)).and (eventually_lt_edist x hlt)).and hslack)
      rw [edist_comm] at hlt'
      refine hlt'.trans_le (le_iSup₂_of_le (⟨r', hr't⟩, ⟨s', .inr ⟨⟨s', rfl⟩, le_of_lt hs't⟩⟩) ?_ le_rfl)
      have hs'' : (s : ℝ) < (s' : ℝ≥0) := NNReal.coe_lt_coe.2 hs'
      rw [dist_comm, NNReal.dist_eq, abs_of_pos (by linarith)]
      linarith
  refine iSup₂_le fun r hr ↦ iSup₂_le fun s hs ↦ iSup_le fun hd ↦ ?_
  rw [NNReal.dist_eq] at hd
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact main r s hrs hs (by linarith [neg_abs_le ((r : ℝ) - s)])
  · simp
  · rw [edist_comm]
    exact main s r hrs hr (by linarith [le_abs_self ((r : ℝ) - s)])

end Paths

end MeasurableCuts

open MeasurableCuts in
/-- Check of `modifiedModulus` and of `modulusOfContinuityOn`: for fixed `t` and `h`, both moduli of
a càdlàg path are measurable for the σ-field of the evaluations. -/
theorem measurable_modifiedModulus_and_modulusOfContinuityOn {S : Type*} [PseudoMetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (t : ℝ≥0) (h : ℝ) :
    (Measurable fun x : CadlagMap ℝ≥0 S ↦ modifiedModulus x t h) ∧
      Measurable fun x : CadlagMap ℝ≥0 S ↦ modulusOfContinuityOn (Set.Iic t) x h := by
  have hedist (r s : ℝ≥0) : Measurable fun x : CadlagMap ℝ≥0 S ↦ edist (x r) (x s) :=
    (measurable_cadlagMap_eval r).edist (measurable_cadlagMap_eval s)
  constructor
  · rcases eq_or_ne t 0 with rfl | ht
    · simp only [CutSets.modifiedModulus_zero, measurable_const]
    refine measurable_of_Iio fun a ↦ ?_
    have hset : (fun x : CadlagMap ℝ≥0 S ↦ modifiedModulus x t h) ⁻¹' Set.Iio a =
        ⋃ (n : ℕ) (b : ℚ) (_ : (Real.toNNReal b : ℝ≥0∞) < a), {x | ∃ u ∈ cutVectors t h n, ∀ p : RatPair t,
          x ∈ {x : CadlagMap ℝ≥0 S | edist (x p.1.1) (x p.1.2) ≤ (Real.toNNReal b : ℝ≥0∞)} ∨
            u ∈ {u : Fin n → ℝ≥0 | ∃ i, u i ∈ Set.Icc (p.1.1 : ℝ≥0) p.1.2}} := by
      ext x
      simp only [Set.mem_iUnion]
      exact modifiedModulus_lt_iff x (pos_iff_ne_zero.2 ht) h a
    rw [hset]
    refine .iUnion fun n ↦ .iUnion fun b ↦ .iUnion fun _ ↦ measurableSet_feasible (isCompact_cutVectors t h n)
      (fun p ↦ measurableSet_le (hedist _ _) measurable_const) fun p ↦ ?_
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  · simp only [modulusOfContinuityOn_eq]
    have := (countable_ratTimes t).to_subtype
    exact .iSup fun p ↦ .iSup fun _ ↦ hedist _ _

end Kallenberg.Internal.FunctionalConvergence
