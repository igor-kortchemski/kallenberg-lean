/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.BallBasis

/-! # Auxiliary results: Finite observations and step reconstruction

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter Topology
open scoped Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence.StepSampler

noncomputable section

section OrderOnly

variable {T : Type*} [LinearOrder T]

/-- The grid point associated with `t`: the greatest element of the finite grid `G` that is at
most `t`, or the minimum of `G` if no point of `G` is at most `t`. -/
def pick (G : Finset T) (h : G.Nonempty) (t : T) : ↥G :=
  if hp : (G.filter fun r => r ≤ t).Nonempty then
    ⟨(G.filter fun r => r ≤ t).max' hp,
      (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hp)).1⟩
  else
    ⟨G.min' h, G.min'_mem h⟩

private lemma pick_eq_max' {G : Finset T} (h : G.Nonempty) (t : T)
    (hp : (G.filter fun r => r ≤ t).Nonempty) :
    (pick G h t : T) = (G.filter fun r => r ≤ t).max' hp := by
  rw [pick, dite_eq_left hp]

private lemma pick_eq_min' {G : Finset T} (h : G.Nonempty) (t : T)
    (hp : ¬ (G.filter fun r => r ≤ t).Nonempty) :
    (pick G h t : T) = G.min' h := by
  rw [pick, dite_eq_right hp]

private lemma pick_mem {G : Finset T} (h : G.Nonempty) (t : T) :
    (pick G h t : T) ∈ G :=
  (pick G h t).2

private lemma pick_le {G : Finset T} (h : G.Nonempty) (t : T)
    (hp : (G.filter fun r => r ≤ t).Nonempty) :
    (pick G h t : T) ≤ t := by
  rw [pick_eq_max' h t hp]
  exact (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hp)).2

private lemma le_pick {G : Finset T} (h : G.Nonempty) {t r : T}
    (hr : r ∈ G) (hrt : r ≤ t) :
    r ≤ (pick G h t : T) := by
  have hp : (G.filter fun r => r ≤ t).Nonempty :=
    ⟨r, Finset.mem_filter.2 ⟨hr, hrt⟩⟩
  rw [pick_eq_max' h t hp]
  exact Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, hrt⟩)

/-- The membership test for the step lookup: if `b` is the first grid point at or above `c` and
there is a grid point below `c`, then `pick G h t` is at or above `c` exactly when `b ≤ t`. -/
theorem le_pick_iff {G : Finset T} (h : G.Nonempty) {c b : T} (hb : b ∈ G) (hc : c ≤ b)
    (hfirst : ∀ r ∈ G, c ≤ r → b ≤ r) (hprev : ∃ r ∈ G, r < c) (t : T) :
    c ≤ (pick G h t : T) ↔ b ≤ t := by
  by_cases hp : (G.filter fun r => r ≤ t).Nonempty
  · constructor
    · intro hc_pick
      have hb_pick : b ≤ (pick G h t : T) := hfirst _ (pick_mem h t) hc_pick
      exact hb_pick.trans (pick_le h t hp)
    · intro hbt
      exact hc.trans (le_pick h hb hbt)
  · obtain ⟨r, hrG, hrc⟩ := hprev
    have hbt : ¬ b ≤ t := fun hbt => hp ⟨b, Finset.mem_filter.2 ⟨hb, hbt⟩⟩
    have hcp : ¬ c ≤ (pick G h t : T) := by
      intro hc_pick
      have hmin : (pick G h t : T) = G.min' h := pick_eq_min' h t hp
      have hmin_le_r : G.min' h ≤ r := Finset.min'_le G r hrG
      have hr_min : r < G.min' h := hrc.trans_le (hmin ▸ hc_pick)
      exact (not_lt_of_ge hmin_le_r) hr_min
    constructor
    · exact fun hc_pick => (hcp hc_pick).elim
    · exact fun hbt' => (hbt hbt').elim

end OrderOnly

section Topology

variable {T : Type*} [MetricSpace T] [LinearOrder T] [OrderTopology T]
variable {S : Type*} [PseudoMetricSpace S]

private lemma pick_eventually_nhdsGT {G : Finset T} (h : G.Nonempty) (t : T) :
    ∀ᶠ s in 𝓝[>] t, pick G h s = pick G h t := by
  by_cases hpL : (G.filter fun r => r ≤ t).Nonempty
  · by_cases hpU : (G.filter fun r => t < r).Nonempty
    · set r0 := (G.filter fun r => t < r).min' hpU
      have hr0_prop : r0 ∈ G ∧ t < r0 :=
        Finset.mem_filter.1 ((G.filter fun r => t < r).min'_mem hpU)
      refine mem_of_superset (Ioo_mem_nhdsGT hr0_prop.2) ?_
      intro s hs
      have hts : t < s := hs.1
      have hs_r0 : s < r0 := hs.2
      have hps : (G.filter fun r => r ≤ s).Nonempty := by
        obtain ⟨r, hr⟩ := hpL
        exact ⟨r, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1,
          (Finset.mem_filter.1 hr).2.trans hts.le⟩⟩
      apply Subtype.ext
      rw [pick_eq_max' h s hps, pick_eq_max' h t hpL]
      apply le_antisymm
      · refine Finset.max'_le _ hps _ ?_
        intro y hy
        have hyG : y ∈ G := (Finset.mem_filter.1 hy).1
        have hys : y ≤ s := (Finset.mem_filter.1 hy).2
        have hyt : y ≤ t := by
          by_contra hnot
          have hty : t < y := lt_of_not_ge hnot
          have hyU : y ∈ G.filter (fun r => t < r) := Finset.mem_filter.2 ⟨hyG, hty⟩
          have hr0_le : r0 ≤ y := Finset.min'_le _ y hyU
          exact not_lt_of_ge hr0_le (hys.trans_lt hs_r0)
        exact Finset.le_max' _ y (Finset.mem_filter.2 ⟨hyG, hyt⟩)
      · refine Finset.le_max' _ _ (Finset.mem_filter.2 ⟨?_, ?_⟩)
        · exact (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hpL)).1
        · exact (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hpL)).2.trans hts.le
    · have hUempty : ∀ r ∈ G, r ≤ t := by
        intro r hr
        by_contra hle
        exact hpU ⟨r, Finset.mem_filter.2 ⟨hr, lt_of_not_ge hle⟩⟩
      refine mem_of_superset self_mem_nhdsWithin ?_
      intro s hs
      have hts : t < s := hs
      have hps : (G.filter fun r => r ≤ s).Nonempty := by
        obtain ⟨r, hr⟩ := hpL
        exact ⟨r, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1,
          (Finset.mem_filter.1 hr).2.trans hts.le⟩⟩
      apply Subtype.ext
      rw [pick_eq_max' h s hps, pick_eq_max' h t hpL]
      apply le_antisymm
      · refine Finset.max'_le _ hps _ ?_
        intro y hy
        have hyG : y ∈ G := (Finset.mem_filter.1 hy).1
        exact Finset.le_max' _ y (Finset.mem_filter.2 ⟨hyG, hUempty y hyG⟩)
      · refine Finset.le_max' _ _ (Finset.mem_filter.2 ⟨?_, ?_⟩)
        · exact (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hpL)).1
        · exact (Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hpL)).2.trans hts.le
  · have ht_m : t < G.min' h := by
      exact lt_of_not_ge fun hle => hpL ⟨G.min' h, Finset.mem_filter.2 ⟨G.min'_mem h, hle⟩⟩
    refine mem_of_superset (Ioo_mem_nhdsGT ht_m) ?_
    intro s hs
    have hs_m : s < G.min' h := hs.2
    have hLs_empty : ¬ (G.filter fun r => r ≤ s).Nonempty := by
      rintro ⟨r, hr⟩
      have hrG : r ∈ G := (Finset.mem_filter.1 hr).1
      have hrs : r ≤ s := (Finset.mem_filter.1 hr).2
      have hm_le_r : G.min' h ≤ r := Finset.min'_le G r hrG
      exact not_lt_of_ge hm_le_r (hrs.trans_lt hs_m)
    apply Subtype.ext
    rw [pick_eq_min' h s hLs_empty, pick_eq_min' h t hpL]

private lemma exists_pick_eventually_nhdsLT {G : Finset T} (h : G.Nonempty) (t : T) :
    ∃ a : ↥G, ∀ᶠ s in 𝓝[<] t, pick G h s = a := by
  by_cases hpL : (G.filter fun r => r ≤ t).Nonempty
  · set p := (G.filter fun r => r ≤ t).max' hpL
    have hp_prop : p ∈ G ∧ p ≤ t :=
      Finset.mem_filter.1 ((G.filter fun r => r ≤ t).max'_mem hpL)
    rcases lt_or_eq_of_le hp_prop.2 with hpt | hpeq
    · refine ⟨⟨p, hp_prop.1⟩, ?_⟩
      refine mem_of_superset (Ioo_mem_nhdsLT hpt) ?_
      intro s hs
      have hps : (G.filter fun r => r ≤ s).Nonempty :=
        ⟨p, Finset.mem_filter.2 ⟨hp_prop.1, hs.1.le⟩⟩
      apply Subtype.ext
      rw [pick_eq_max' h s hps]
      apply le_antisymm
      · refine Finset.max'_le _ hps _ ?_
        intro y hy
        have hyG : y ∈ G := (Finset.mem_filter.1 hy).1
        have hys : y ≤ s := (Finset.mem_filter.1 hy).2
        exact Finset.le_max' (G.filter fun r => r ≤ t) y
          (Finset.mem_filter.2 ⟨hyG, hys.trans hs.2.le⟩)
      · exact Finset.le_max' _ p (Finset.mem_filter.2 ⟨hp_prop.1, hs.1.le⟩)
    · by_cases hpV : (G.filter fun r => r < t).Nonempty
      · set q := (G.filter fun r => r < t).max' hpV
        have hq_prop : q ∈ G ∧ q < t :=
          Finset.mem_filter.1 ((G.filter fun r => r < t).max'_mem hpV)
        refine ⟨⟨q, hq_prop.1⟩, ?_⟩
        refine mem_of_superset (Ioo_mem_nhdsLT hq_prop.2) ?_
        intro s hs
        have hps : (G.filter fun r => r ≤ s).Nonempty :=
          ⟨q, Finset.mem_filter.2 ⟨hq_prop.1, hs.1.le⟩⟩
        apply Subtype.ext
        rw [pick_eq_max' h s hps]
        apply le_antisymm
        · refine Finset.max'_le _ hps _ ?_
          intro y hy
          have hyG : y ∈ G := (Finset.mem_filter.1 hy).1
          have hys : y ≤ s := (Finset.mem_filter.1 hy).2
          exact Finset.le_max' (G.filter fun r => r < t) y
            (Finset.mem_filter.2 ⟨hyG, hys.trans_lt hs.2⟩)
        · exact Finset.le_max' _ q (Finset.mem_filter.2 ⟨hq_prop.1, hs.1.le⟩)
      · have htG : t ∈ G := hpeq ▸ hp_prop.1
        refine ⟨⟨t, htG⟩, ?_⟩
        refine mem_of_superset self_mem_nhdsWithin ?_
        intro s hs
        have hLs_empty : ¬ (G.filter fun r => r ≤ s).Nonempty := by
          rintro ⟨r, hr⟩
          have hrG : r ∈ G := (Finset.mem_filter.1 hr).1
          have hrs : r ≤ s := (Finset.mem_filter.1 hr).2
          exact hpV ⟨r, Finset.mem_filter.2 ⟨hrG, hrs.trans_lt hs⟩⟩
        have hmin_eq : G.min' h = t := by
          apply le_antisymm
          · exact Finset.min'_le G t htG
          · exact le_of_not_gt fun hlt =>
              hpV ⟨G.min' h, Finset.mem_filter.2 ⟨G.min'_mem h, hlt⟩⟩
        apply Subtype.ext
        rw [pick_eq_min' h s hLs_empty, hmin_eq]
  · refine ⟨pick G h t, ?_⟩
    refine mem_of_superset self_mem_nhdsWithin ?_
    intro s hs
    have hLs_empty : ¬ (G.filter fun r => r ≤ s).Nonempty := by
      rintro ⟨r, hr⟩
      have hrG : r ∈ G := (Finset.mem_filter.1 hr).1
      have hrs : r ≤ s := (Finset.mem_filter.1 hr).2
      exact hpL ⟨r, Finset.mem_filter.2 ⟨hrG, hrs.trans hs.le⟩⟩
    apply Subtype.ext
    rw [pick_eq_min' h s hLs_empty, pick_eq_min' h t hpL]

/-- Composing the grid lookup with values on the grid gives a càdlàg function. -/
lemma isCadlag_step (G : Finset T) (h : G.Nonempty) (v : ↥G → S) :
    IsCadlag (fun t => v (pick G h t)) := by
  refine ⟨?_, ?_⟩
  · intro t
    rw [ContinuousWithinAt]
    have hev : (fun s => v (pick G h s)) =ᶠ[𝓝[>] t] (fun _ => v (pick G h t)) :=
      (pick_eventually_nhdsGT h t).mono fun s hs => congrArg v hs
    exact Tendsto.congr' hev.symm tendsto_const_nhds
  · intro t
    obtain ⟨a, ha⟩ := exists_pick_eventually_nhdsLT h t
    refine ⟨v a, ?_⟩
    have hev : (fun s => v (pick G h s)) =ᶠ[𝓝[<] t] (fun _ => v a) :=
      ha.mono fun s hs => congrArg v hs
    exact Tendsto.congr' hev.symm tendsto_const_nhds

/-- The step path on the grid `G` with grid values `v`: at time `t` it takes the value of `v` at
the grid point `pick G h t`. -/
def step (G : Finset T) (h : G.Nonempty) (v : ↥G → S) : CadlagMap T S :=
  ⟨fun t => v (pick G h t), isCadlag_step G h v⟩

/-- The step path takes at time `t` the value of `v` at the grid point `pick G h t`. -/
@[simp] theorem step_apply (G : Finset T) (h : G.Nonempty) (v : ↥G → S) (t : T) :
    step G h v t = v (pick G h t) :=
  rfl

/-- The map sending grid values to the associated step path is continuous for the Skorohod
topology. -/
theorem continuous_step (G : Finset T) (h : G.Nonempty) :
    Continuous (step (S := S) G h) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_nhds]
  intro O hO hxO
  obtain ⟨K, _hK, U, hU, V, hV, hball⟩ :=
    BallBasis.exists_skorohodBall_subset (hO.mem_nhds hxO)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  let N : Set (↥G → S) := ⋂ a : ↥G, {w | w a ∈ Metric.ball (v a) ε}
  have hNopen : IsOpen N := by
    refine isOpen_iInter_of_finite fun a => ?_
    exact Metric.isOpen_ball.preimage (continuous_apply a)
  have hvN : v ∈ N := by
    simp only [N, Set.mem_iInter, Set.mem_ofPred_eq, Metric.mem_ball, dist_self]
    exact fun _ => hε
  refine mem_of_superset (hNopen.mem_nhds hvN) ?_
  intro w hw
  have hw' : ∀ a : ↥G, w a ∈ Metric.ball (v a) ε := by
    simpa only [N, Set.mem_iInter, Set.mem_ofPred_eq] using hw
  have hwb : step G h w ∈ (step G h v).skorohodBall K U V := by
    refine ⟨OrderIso.refl T, fun t _ => ⟨?_, ?_⟩⟩
    · exact refl_mem_uniformity hU
    · rw [step_apply, step_apply, OrderIso.refl_apply]
      exact hεV (by simpa only [Metric.mem_ball] using hw' (pick G h t))
  exact hball hwb

end Topology

end

end Kallenberg.Internal.FunctionalConvergence.StepSampler
