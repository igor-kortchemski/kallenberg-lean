/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
import Kallenberg.Internal.FunctionalConvergence.CutSets
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Kallenberg.Internal.Feller.FellerPathChecks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Auxiliary results: Measurability of the modified modulus from the distances at fixed times

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.MeasurableDistanceCriteria`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace ModulusMeasurable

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

/-- An excessive distance persists when the first time moves slightly to the right. -/
private lemma eventually_lt_edist {S : Type*} [PseudoEMetricSpace S] (x : CadlagMap ℝ≥0 S) {r : ℝ≥0} {a : S} {b : ℝ≥0∞}
    (h : b < edist (x r) a) : ∀ᶠ s in 𝓝[>] r, b < edist (x s) a :=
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

/-- A path oscillates by at most `b` between two times before `t` that no cut separates. -/
private def quiet {S : Type*} [PseudoEMetricSpace S] (x : ℝ≥0 → S) (t : ℝ≥0) (C : Finset ℝ≥0) (b : ℝ≥0∞) : Prop :=
  ∀ r s : ℝ≥0, r < t → s < t → (∀ c ∈ C, c ≤ r ↔ c ≤ s) → edist (x r) (x s) ≤ b

/-- Every time before the last point of a finite increasing sequence that starts at `0` lies in one
of its intervals. -/
private lemma exists_cell {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hzero : u 0 = 0) {r : ℝ≥0}
    (hr : r < u (Fin.last n)) : ∃ k : Fin n, r ∈ Set.Ico (u k.castSucc) (u k.succ) := by
  by_contra hne
  have key (i : Fin (n + 1)) : u i ≤ r := by
    induction i using Fin.induction with
    | zero => exact hzero.trans_le zero_le
    | succ k ih => exact not_lt.1 fun hk ↦ hne ⟨k, ih, hk⟩
  exact (key _).not_gt hr

/-- The modified modulus on the empty interval `[0, 0)` vanishes. -/
private lemma modifiedModulus_zero_gen {S : Type*} [PseudoEMetricSpace S] (x : ℝ≥0 → S) (h : ℝ) :
    modifiedModulus x 0 h = 0 := by
  refine nonpos_iff_eq_zero.1 <| iInf_le_of_le 0 <| iInf_le_of_le (fun _ ↦ 0) <|
    iInf_le_of_le ⟨Subsingleton.strictMono (α := Fin 1) _, rfl, rfl, fun k ↦ k.elim0⟩ ?_
  exact iSup_le fun k ↦ k.elim0

/-- A set of cuts of `[0, t)` with spacings at least `h`, between which the path oscillates by at
most `b`, bounds the modified modulus by `b`. -/
private lemma bound {S : Type*} [PseudoEMetricSpace S] {x : ℝ≥0 → S} {t : ℝ≥0} {h : ℝ} {b : ℝ≥0∞}
    {C : Finset ℝ≥0} (hc : CutSets.Fits t h C) (hq : quiet x t C b) : modifiedModulus x t h ≤ b := by
  obtain ⟨h0, hlt, hsep⟩ := hc
  have hcard : (insert t C).card = C.card + 1 := Finset.card_insert_of_notMem fun ht ↦ (hlt t ht).false
  set u := (insert t C).orderEmbOfFin hcard with hu
  have hmem (i) : u i = t ∨ u i ∈ C := Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ hcard i)
  have hle (i) : u i ≤ t := (hmem i).elim (fun e ↦ e.le) fun hi ↦ (hlt _ hi).le
  have hex {c : ℝ≥0} (hcm : c ∈ insert t C) : ∃ i, u i = c := by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hcard] at hcm
    exact hcm
  have hzero : u 0 = 0 := by
    obtain ⟨i, hi⟩ := hex (Finset.mem_insert_of_mem h0)
    exact le_antisymm (hi ▸ u.monotone (Fin.zero_le i)) zero_le
  have hlast : u (Fin.last _) = t := by
    obtain ⟨i, hi⟩ := hex (Finset.mem_insert_self t C)
    exact le_antisymm (hle _) (hi ▸ u.monotone (Fin.le_last i))
  have hleft (k : Fin C.card) : u k.castSucc ∈ C :=
    (hmem _).resolve_left ((u.strictMono k.castSucc_lt_succ).trans_le (hle _)).ne
  refine iInf_le_of_le C.card <| iInf_le_of_le u <| iInf_le_of_le ⟨u.strictMono, hzero, hlast, fun k hk ↦ ?_⟩ ?_
  · exact hsep _ (hleft k) _ ((hmem _).resolve_left hk.ne) (u.strictMono k.castSucc_lt_succ)
  · refine iSup_le fun k ↦ iSup₂_le fun r hr ↦ iSup₂_le fun s hs ↦
      hq r s (hr.2.trans_le (hle _)) (hs.2.trans_le (hle _)) fun c hcC ↦ ?_
    obtain ⟨j, rfl⟩ := hex (Finset.mem_insert_of_mem hcC)
    rcases le_or_gt j k.castSucc with hj | hj
    · exact iff_of_true ((u.monotone hj).trans hr.1) ((u.monotone hj).trans hs.1)
    · have hj' : u k.succ ≤ u j := u.monotone (Fin.castSucc_lt_iff_succ_le.1 hj)
      exact iff_of_false (hr.2.trans_le hj').not_ge (hs.2.trans_le hj').not_ge

/-- If the modified modulus is smaller than `b`, some set of cuts of `[0, t)` has spacings at least
`h`, and the path oscillates between its cuts by at most some `a < b`. -/
private lemma exists_finset_of_modifiedModulus_lt {S : Type*} [PseudoEMetricSpace S] {x : ℝ≥0 → S} {t : ℝ≥0} {h : ℝ} {b : ℝ≥0∞}
    (ht : 0 < t) (hm : modifiedModulus x t h < b) : ∃ C, CutSets.Fits t h C ∧ ∃ a < b, quiet x t C a := by
  simp only [modifiedModulus, iInf_lt_iff] at hm
  obtain ⟨n, u, ⟨hu, hzero, hlast, hsep⟩, hb⟩ := hm
  have hltt (i : Fin n) : u i.castSucc < t := hlast ▸ hu i.castSucc_lt_last
  refine ⟨Finset.univ.image fun i : Fin n ↦ u i.castSucc, ⟨?_, ?_, ?_⟩, _, hb, fun r s hr hs hrs ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_cell hzero (hlast.symm ▸ ht)
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, le_antisymm hk.1 zero_le⟩
  · simpa using hltt
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    intro i j hij
    have hle : u i.succ ≤ u j.castSucc := hu.monotone (Fin.castSucc_lt_iff_succ_le.1 (hu.lt_iff_lt.1 hij))
    have hle' : (u i.succ : ℝ) ≤ u j.castSucc := hle
    linarith [hsep i (hle.trans_lt (hltt j))]
  · obtain ⟨k, hk⟩ := exists_cell hzero (hlast.symm ▸ hr)
    obtain ⟨l, hl⟩ := exists_cell hzero (hlast.symm ▸ hs)
    have hkl : k = l := by
      have h1 : u k.castSucc ≤ s := (hrs _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1 hk.1
      have h2 : u l.castSucc ≤ r := (hrs _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).2 hl.1
      have h3 := hu.lt_iff_lt.1 (h1.trans_lt hl.2)
      have h4 := hu.lt_iff_lt.1 (h2.trans_lt hk.2)
      rw [Fin.castSucc_lt_succ_iff] at h3 h4
      exact le_antisymm h3 h4
    subst hkl
    exact le_iSup_of_le k <| le_iSup₂_of_le r hk <| le_iSup₂_of_le s hl le_rfl

/-- The modified modulus is smaller than `a` iff some vector of cuts satisfies the constraints at
the rational times, for some rational bound smaller than `a`. -/
private lemma modifiedModulus_lt_iff {S : Type*} [PseudoEMetricSpace S] (x : CadlagMap ℝ≥0 S) {t : ℝ≥0} (ht : 0 < t) (h : ℝ)
    (a : ℝ≥0∞) :
    modifiedModulus x t h < a ↔ ∃ (n : ℕ) (b : ℚ) (_ : (Real.toNNReal b : ℝ≥0∞) < a), ∃ u ∈ cutVectors t h n, ∀ p : RatPair t,
      edist (x p.1.1) (x p.1.2) ≤ (Real.toNNReal b : ℝ≥0∞) ∨ ∃ i, u i ∈ Set.Icc (p.1.1 : ℝ≥0) p.1.2 := by
  classical
  constructor
  · intro hlt
    obtain ⟨C, ⟨h0, hCt, hsep⟩, b', hb', hq⟩ := exists_finset_of_modifiedModulus_lt ht hlt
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
    refine lt_of_le_of_lt (bound (C := insert 0 ((Finset.univ.image u).filter (· < t))) ⟨by simp, ?_, ?_⟩ ?_) hb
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

end ModulusMeasurable

open ModulusMeasurable in
/-- A measurability statement for [kallenberg2021], formula (11) of Chapter 23: the expectation in
this formula is that of a random variable, in a metric space that need not be separable. If `X` is a
random càdlàg path such that `ρ (X s, X t)` is a random variable for all deterministic times `s` and
`t`, then the modified modulus `w̃_t (X, h)` is a random variable, for all `t` and `h`. No σ-field
on `S` is needed. If the distance of `S` is jointly measurable, one can take for `X` the identity
map of the path space: the modified modulus is measurable for the σ-field of the evaluations. -/
theorem measurable_modifiedModulus_of_measurable_edist {Ω S : Type*} {m : MeasurableSpace Ω} [PseudoEMetricSpace S] {X : Ω → CadlagMap ℝ≥0 S}
    (hd : ∀ s t : ℝ≥0, Measurable fun ω ↦ edist (X ω s) (X ω t)) (t : ℝ≥0) (h : ℝ) :
    Measurable fun ω ↦ modifiedModulus (X ω) t h := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hconst : (fun ω ↦ modifiedModulus (X ω) 0 h) = fun _ ↦ (0 : ℝ≥0∞) := by
      funext ω
      exact modifiedModulus_zero_gen (X ω) h
    rw [hconst]
    exact measurable_const
  refine measurable_of_Iio fun a ↦ ?_
  have hset : (fun ω ↦ modifiedModulus (X ω) t h) ⁻¹' Set.Iio a =
      ⋃ (n : ℕ) (b : ℚ) (_ : (Real.toNNReal b : ℝ≥0∞) < a), {ω | ∃ u ∈ cutVectors t h n, ∀ p : RatPair t,
        ω ∈ {ω | edist (X ω p.1.1) (X ω p.1.2) ≤ (Real.toNNReal b : ℝ≥0∞)} ∨
          u ∈ {u : Fin n → ℝ≥0 | ∃ i, u i ∈ Set.Icc (p.1.1 : ℝ≥0) p.1.2}} := by
    ext ω
    simp only [Set.mem_iUnion]
    exact modifiedModulus_lt_iff (X ω) (pos_iff_ne_zero.2 ht) h a
  rw [hset]
  refine .iUnion fun n ↦ .iUnion fun b ↦ .iUnion fun _ ↦ measurableSet_feasible (isCompact_cutVectors t h n)
    (fun (p : RatPair t) ↦ measurableSet_le (hd p.1.1 p.1.2) measurable_const) fun p ↦ ?_
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_Icc.preimage (continuous_apply i)

/-- What the joint measurability of the distance means for the processes: it holds if and only if
the distance between the values of a càdlàg path at two given distinct times `s < t` is measurable
for the σ-field of the evaluations on the path space. So the distance `ρ (X s, X t)` is a random
variable for every measurable process `X` exactly when the distance is jointly measurable. -/
theorem measurable_edist_iff_measurable_edist_eval {S : Type*} [PseudoEMetricSpace S] [MeasurableSpace S] {s t : ℝ≥0} (hst : s < t) :
    Measurable (fun p : S × S ↦ edist p.1 p.2) ↔ Measurable fun x : CadlagMap ℝ≥0 S ↦ edist (x s) (x t) := by
  constructor
  · intro h
    exact h.comp ((measurable_cadlagMap_eval s).prodMk (measurable_cadlagMap_eval t))
  · intro h
    let j : S × S → CadlagMap ℝ≥0 S :=
      fun (p : S × S) ↦ ⟨fun u : ℝ≥0 ↦ if u < t then p.1 else p.2, Kallenberg.Internal.Feller.isCadlag_ite_lt p.1 p.2 t⟩
    have hj : Measurable j := by
      refine measurable_comap_iff.2 (measurable_pi_iff.2 fun u ↦ ?_)
      by_cases hu : u < t
      · simpa [j, hu] using (measurable_fst : Measurable fun p : S × S ↦ p.1)
      · simpa [j, hu] using (measurable_snd : Measurable fun p : S × S ↦ p.2)
    have hjs : ∀ p : S × S, j p s = p.1 := fun p ↦ by simp [j, hst]
    have hjt : ∀ p : S × S, j p t = p.2 := fun p ↦ by simp [j]
    have heq : (fun p : S × S ↦ edist (j p s) (j p t)) = fun p : S × S ↦ edist p.1 p.2 := by
      funext p
      rw [hjs p, hjt p]
    rw [← heq]
    exact h.comp hj

end Kallenberg.Internal.FunctionalConvergence
