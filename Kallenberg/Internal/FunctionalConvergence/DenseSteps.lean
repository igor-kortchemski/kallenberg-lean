/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.ClockFit
public import Kallenberg.Internal.FunctionalConvergence.StepSampler
public import Kallenberg.Internal.FunctionalConvergence.SmallCuts
public import Kallenberg.Internal.FunctionalConvergence.ClockChoice
public import Kallenberg.Internal.FunctionalConvergence.LogWindows
public import Kallenberg.Internal.FunctionalConvergence.HorizonLimit
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.CompletelyMetrizable
-- `import all` for the private `pick_le`, `pick_mem`
import all Kallenberg.Internal.FunctionalConvergence.StepSampler
-- `import all` for the private `dist_apply_bot_le`, `good_mono`
import all Kallenberg.Internal.FunctionalConvergence.LogWindows

/-! # Auxiliary results: Separable path spaces and Polish instances

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter
open scoped NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

namespace DenseSteps

private lemma exists_gt_dist_lt {T : Type*} [MetricSpace T] [LinearOrder T] [OrderTopology T]
    [DenselyOrdered T] {c : T} (hnot : ¬ IsTop c) {r : ℝ} (hr : 0 < r) :
    ∃ b : T, c < b ∧ dist b c < r := by
  have hy : ∃ y : T, c < y := by
    simpa [IsTop, not_forall, not_le] using hnot
  obtain ⟨y, hcy⟩ := hy
  have hball_nhds : Metric.ball c r ∈ 𝓝 c := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  obtain ⟨u, hcu, hu⟩ := exists_Ico_subset_of_mem_nhds hball_nhds ⟨y, hcy⟩
  obtain ⟨b, hcb, hbu⟩ := exists_between hcu
  have hb_ball : b ∈ Metric.ball c r := hu ⟨hcb.le, hbu⟩
  refine ⟨b, hcb, ?_⟩
  simpa [Metric.mem_ball, dist_comm] using hb_ball

private lemma dist_between_le {T : Type} [MetricSpace T] [LinearOrder T] [OrderBot T]
    (a : ClockFit.Axis T) {x y z : T} (hxy : x ≤ y) (hyz : y ≤ z) :
    dist y x ≤ dist z x := by
  have hx := a.1 x y hxy
  have hy := a.1 x z (hxy.trans hyz)
  have hyz' := a.1 y z hyz
  have hle : dist x y ≤ dist x z := by linarith [dist_nonneg (x := y) (y := z)]
  simpa [dist_comm] using hle

/-- On a proper, densely ordered time axis, a dense sequence yields a sequence of finite grids for
which the step paths sampled from any càdlàg path converge to it for the Skorohod topology. -/
theorem exists_grid_step_tendsto {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T] {S : Type*} [PseudoMetricSpace S]
    (a : ClockFit.Axis T) :
    ∃ (G : ℕ → Finset T) (h : ∀ n, (G n).Nonempty),
      ∀ x : CadlagMap T S,
        Tendsto (fun n => StepSampler.step (G n) (h n) (fun i => x i)) atTop (𝓝 x) := by
  classical
  have : Nonempty T := ⟨⊥⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (α := T)
  let topE : T := if h : ∃ t : T, IsTop t then h.choose else ⊥
  have htopE : ∀ t : T, IsTop t → t = topE := by
    intro t ht
    by_cases h : ∃ s : T, IsTop s
    · have hE : topE = h.choose := dite_eq_left h
      rw [hE]
      exact le_antisymm (h.choose_spec t) (ht h.choose)
    · exact absurd ⟨t, ht⟩ h
  let G : ℕ → Finset T := fun n => insert ⊥ (insert topE ((Finset.range n).image u))
  have hG : ∀ n, (G n).Nonempty := fun n => ⟨⊥, by simp [G]⟩
  have hbotG : ∀ n, (⊥ : T) ∈ G n := fun n => by simp [G]
  have htopG : ∀ n, topE ∈ G n := fun n => by simp [G]
  refine ⟨G, hG, fun x => ?_⟩
  obtain ⟨U, htU, -, hbasis⟩ := LogWindows.exists_uniformSpace_skorohodTopology (T := T) (S := S) a
  have hev : ∀ (L e : ℝ), 0 < e →
      ∀ᶠ n in atTop, LogWindows.rel L e x (StepSampler.step (G n) (hG n) (fun i => x i)) := by
    intro L e he
    obtain ⟨C, hbotC, htopC, hC⟩ := SmallCuts.cuts a.1 x (L + 2) (e / 2) (half_pos he)
    obtain ⟨h0, hh0, hsep0⟩ := LogWindows.exists_pos_le_dist C
    obtain ⟨δ, hδ, hfit⟩ := ClockFit.exists_orderIso_good a (lt_min one_pos (half_pos he)) hh0
    have hk_exists : ∀ c : T, ¬ IsTop c → ∃ k : ℕ, c < u k ∧ dist (u k) c < δ / 2 := by
      intro c hnot
      obtain ⟨b, hcb, hbc⟩ := exists_gt_dist_lt hnot (half_pos hδ)
      have hopen : IsOpen (Metric.ball c (δ / 2) ∩ Set.Ioi c) :=
        Metric.isOpen_ball.inter isOpen_Ioi
      have hne : (Metric.ball c (δ / 2) ∩ Set.Ioi c).Nonempty :=
        ⟨b, Metric.mem_ball.2 (by simpa [dist_comm] using hbc), hcb⟩
      obtain ⟨k, hk⟩ := hu.exists_mem_open hopen hne
      refine ⟨k, hk.2, ?_⟩
      have h1 : u k ∈ Metric.ball c (δ / 2) := hk.1
      have h2 := Metric.mem_ball.1 h1
      simpa [dist_comm] using h2
    let k : T → ℕ := fun c => if h : ¬ IsTop c then (hk_exists c h).choose else 0
    have hk_spec : ∀ c : T, ¬ IsTop c → c < u (k c) ∧ dist (u (k c)) c < δ / 2 := by
      intro c hnot
      simp only [k, dite_eq_left hnot]
      exact (hk_exists c hnot).choose_spec
    let g : ℕ → T → T := fun n c =>
      if h : ((G n).filter fun r => c ≤ r).Nonempty then
        ((G n).filter fun r => c ≤ r).min' h
      else c
    have hg_bot : ∀ n, g n ⊥ = ⊥ := by
      intro n
      have hne : ((G n).filter fun r => (⊥ : T) ≤ r).Nonempty :=
        ⟨⊥, Finset.mem_filter.2 ⟨hbotG n, le_rfl⟩⟩
      simp only [g, dite_eq_left hne]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hbotG n, le_rfl⟩)
      · exact bot_le
    have hg_top : ∀ n t, IsTop t → g n t = t := by
      intro n t ht
      have htG : t ∈ G n := by
        rw [htopE t ht]
        exact htopG n
      have hne : ((G n).filter fun r => t ≤ r).Nonempty :=
        ⟨t, Finset.mem_filter.2 ⟨htG, le_rfl⟩⟩
      simp only [g, dite_eq_left hne]
      have hle : t ≤ ((G n).filter fun r => t ≤ r).min' hne :=
        Finset.le_min' _ hne t (fun r hr => (Finset.mem_filter.1 hr).2)
      exact le_antisymm (ht _) hle
    let N : ℕ := C.sup k + 1
    have hN_event : ∀ n, N ≤ n → ∀ c ∈ C, g n c ∈ G n ∧ c ≤ g n c ∧
        (∀ r ∈ G n, c ≤ r → g n c ≤ r) ∧ dist (g n c) c ≤ δ := by
      intro n hn c hc
      by_cases ht : IsTop c
      · have hg_eq : g n c = c := hg_top n c ht
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hg_eq, htopE c ht]
          exact htopG n
        · rw [hg_eq]
        · intro r _ hcr; rw [hg_eq]; exact hcr
        · rw [hg_eq, dist_self]; exact hδ.le
      · have hk_lt : k c < n := by
          have hle : k c ≤ C.sup k := Finset.le_sup hc
          omega
        have hmem_u : u (k c) ∈ G n :=
          Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨k c, Finset.mem_range.2 hk_lt, rfl⟩))
        have hspec := hk_spec c ht
        have hne : ((G n).filter fun r => c ≤ r).Nonempty :=
          ⟨u (k c), Finset.mem_filter.2 ⟨hmem_u, hspec.1.le⟩⟩
        have hg_def : g n c = ((G n).filter fun r => c ≤ r).min' hne := by
          simp only [g, dite_eq_left hne]
        have hg_mem_filter : g n c ∈ (G n).filter fun r => c ≤ r := by
          rw [hg_def]; exact Finset.min'_mem _ _
        have hgG : g n c ∈ G n := (Finset.mem_filter.1 hg_mem_filter).1
        have hcg : c ≤ g n c := (Finset.mem_filter.1 hg_mem_filter).2
        have hmin : ∀ r ∈ G n, c ≤ r → g n c ≤ r := by
          intro r hr hcr
          rw [hg_def]
          exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hr, hcr⟩)
        have hdist : dist (g n c) c ≤ δ := by
          have hle_u : g n c ≤ u (k c) := hmin _ hmem_u hspec.1.le
          exact (dist_between_le a hcg hle_u).trans (by linarith [hspec.2])
        exact ⟨hgG, hcg, hmin, hdist⟩
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    obtain ⟨φ, hφ, hφC⟩ := hfit C (g n) hbotC (hg_bot n)
      (fun t ht => ⟨htopC t ht, hg_top n t ht⟩)
      (fun s hs t ht hst => hsep0 s hs t ht hst)
      (fun s hs => (hN_event n hn s hs).2.2.2)
    have hgood : ClockFit.Good e φ :=
      LogWindows.good_mono ((min_le_right _ _).trans (half_le_self he.le)) hφ
    refine ⟨φ, hgood, fun t ht => ?_⟩
    have hφt : dist (φ t) ⊥ ≤ L + 1 := by
      have h1 := LogWindows.dist_apply_bot_le hφ t
      have h2 : min (1 : ℝ) (e / 2) ≤ 1 := min_le_left _ _
      linarith
    have hbot_mem : (⊥ : T) ∈ G n := hbotG n
    have hp_ne : ((G n).filter fun r => r ≤ φ t).Nonempty :=
      ⟨⊥, Finset.mem_filter.2 ⟨hbot_mem, bot_le⟩⟩
    let p : T := StepSampler.pick (G n) (hG n) (φ t)
    have hp_le : p ≤ φ t := StepSampler.pick_le (hG n) (φ t) hp_ne
    have hp_mem : p ∈ G n := StepSampler.pick_mem (hG n) (φ t)
    have hp_dist : dist p ⊥ ≤ L + 2 := by
      have hax := a.1 p (φ t) hp_le
      have htri : dist p ⊥ ≤ dist (φ t) ⊥ := by
        linarith [dist_nonneg (x := p) (y := (φ t))]
      linarith
    have ht_horizon : dist t ⊥ ≤ L + 2 := by linarith
    have hcut : ∀ c ∈ C, c ≤ p ↔ c ≤ t := by
      intro c hc
      by_cases hc0 : c = ⊥
      · subst hc0
        exact iff_of_true bot_le bot_le
      · have hlt : (⊥ : T) < c := lt_of_le_of_ne bot_le (Ne.symm hc0)
        obtain ⟨hgG, hcg, hmin, -⟩ := hN_event n hn c hc
        have hprev : ∃ r ∈ G n, r < c := ⟨⊥, hbot_mem, hlt⟩
        have htest := StepSampler.le_pick_iff (hG n) hgG hcg hmin hprev (φ t)
        have hb_eq : g n c = φ c := (hφC c hc).symm
        have htest' : c ≤ p ↔ g n c ≤ φ t := by
          simpa [p] using htest
        rw [htest', hb_eq, φ.le_iff_le]
    have hdist_xt : dist (x p) (x t) ≤ e / 2 := hC p t hp_dist ht_horizon hcut
    calc
      dist (StepSampler.step (G n) (hG n) (fun i => x i) (φ t)) (x t)
          = dist (x p) (x t) := by rw [StepSampler.step_apply]
      _ ≤ e / 2 := hdist_xt
      _ ≤ e := half_le_self he.le
  have hU : Tendsto (fun n => StepSampler.step (G n) (hG n) (fun i => x i)) atTop
      (@nhds (CadlagMap T S) U.toTopologicalSpace x) := by
    refine (@nhds_basis_uniformity (CadlagMap T S) (ℝ × ℝ) U (fun p : ℝ × ℝ => 0 < p.2)
      (fun p => {q | LogWindows.rel p.1 p.2 q.1 q.2}) hbasis x).tendsto_right_iff.2 ?_
    rintro ⟨L, e⟩ he
    filter_upwards [hev (L + e) e he] with n hn
    exact LogWindows.rel_symm hn
  exact htU.symm ▸ hU

/-- On a proper, densely ordered time axis and a second-countable metric space of values, the
Skorohod path space is metrizable and separable. -/
theorem metrizableSpace_and_separableSpace {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T] {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] (a : ClockFit.Axis T) :
    TopologicalSpace.MetrizableSpace (CadlagMap T S) ∧
      TopologicalSpace.SeparableSpace (CadlagMap T S) := by
  classical
  obtain ⟨U, htU, hcount, -⟩ := LogWindows.exists_uniformSpace_skorohodTopology (T := T) (S := S) a
  have ht0 : T0Space (CadlagMap T S) := t0Space_cadlagMap
  have hmet : TopologicalSpace.MetrizableSpace (CadlagMap T S) := by
    let u' : UniformSpace (CadlagMap T S) := U.replaceTopology htU
    let : UniformSpace (CadlagMap T S) := u'
    have hUeq : u' = U := UniformSpace.replaceTopology_eq U htU
    have hcount' : (𝓤 (CadlagMap T S)).IsCountablyGenerated := by
      show (𝓤[u']).IsCountablyGenerated
      rw [hUeq]
      exact hcount
    exact UniformSpace.metrizableSpace
  refine ⟨hmet, ?_⟩
  obtain ⟨G, hG, hsamples⟩ := exists_grid_step_tendsto (S := S) a
  let f : (n : ℕ) → (↥(G n) → S) → CadlagMap T S := fun n => StepSampler.step (G n) (hG n)
  let Uset : Set (CadlagMap T S) := ⋃ n : ℕ, Set.range (f n)
  have hdense : Dense Uset := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    rw [mem_closure_iff]
    intro O hO hxO
    have hev := (hsamples x).eventually (hO.mem_nhds hxO)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨f n (fun i => x i), hn, Set.mem_iUnion.2 ⟨n, ⟨fun i => x i, rfl⟩⟩⟩
  have hsepU : TopologicalSpace.IsSeparable Uset := by
    refine TopologicalSpace.IsSeparable.iUnion (fun n => ?_)
    have hcont : Continuous (f n) := StepSampler.continuous_step (G n) (hG n)
    exact TopologicalSpace.isSeparable_range hcont
  exact hdense.isSeparable_iff.1 hsepU

/-- On a time axis, if the space of values is Polish, then the Skorohod path space is Polish. -/
private theorem polishSpace_of_axis {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T] (a : ClockFit.Axis T)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] : PolishSpace (CadlagMap T S) := by
  classical
  let : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace S :=
    TopologicalSpace.upgradeIsCompletelyMetrizable S
  obtain ⟨U, htU, hcount, hbasis⟩ := LogWindows.exists_uniformSpace_skorohodTopology (T := T) (S := S) a
  have hmet := metrizableSpace_and_separableSpace (T := T) (S := S) a
  have hsep : TopologicalSpace.SeparableSpace (CadlagMap T S) := hmet.2
  have hcomp : @CompleteSpace (CadlagMap T S) U :=
    HorizonLimit.completeSpace_of_hasBasis_rel (T := T) (S := S) a U htU hcount hbasis
  let u' : UniformSpace (CadlagMap T S) := U.replaceTopology htU
  let : UniformSpace (CadlagMap T S) := u'
  have hUeq : u' = U := UniformSpace.replaceTopology_eq U htU
  have hcount' : (𝓤 (CadlagMap T S)).IsCountablyGenerated := by
    show (𝓤[u']).IsCountablyGenerated
    rw [hUeq]
    exact hcount
  have : CompleteSpace (CadlagMap T S) := by
    show @CompleteSpace (CadlagMap T S) u'
    rw [hUeq]
    exact hcomp
  have : T0Space (CadlagMap T S) := t0Space_cadlagMap
  have : TopologicalSpace.IsCompletelyMetrizableSpace (CadlagMap T S) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact inferInstance

end DenseSteps

/-- [kallenberg2021], Lemma A5.3 (ii): for a Polish space `S`, the space of càdlàg paths on `ℝ≥0` is
Polish for the Skorohod topology. -/
theorem polishSpace_nnreal {S : Type*} [TopologicalSpace S] [PolishSpace S] :
    PolishSpace (CadlagMap ℝ≥0 S) :=
  DenseSteps.polishSpace_of_axis (T := ℝ≥0) (S := S) ClockFit.axis_nnreal

/-- [kallenberg2021], Lemma A5.3 (ii), for the time set `[0, 1]`: for a Polish space `S`, the space
of càdlàg paths on `[0, 1]` is Polish for the Skorohod topology. -/
theorem polishSpace_unitInterval {S : Type*} [TopologicalSpace S] [PolishSpace S] :
    PolishSpace (CadlagMap unitInterval S) :=
  DenseSteps.polishSpace_of_axis (T := unitInterval) (S := S) ClockFit.axis_unitInterval

end Kallenberg.Internal.FunctionalConvergence
