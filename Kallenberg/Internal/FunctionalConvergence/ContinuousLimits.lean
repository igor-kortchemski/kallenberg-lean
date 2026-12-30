/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.ClockChoice
import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Inverse clocks and the ordinary modulus

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-- In `ℝ≥0`, a point within distance `1` of `b` is strictly below `b + 1`. -/
private lemma lt_add_one_of_dist_lt_one {a b : ℝ≥0} (h : dist a b < 1) : a < b + 1 := by
  rw [NNReal.dist_eq, abs_lt] at h
  have hreal : (a : ℝ) < (b : ℝ) + 1 := by linarith [h.2]
  exact_mod_cast hreal

/-- The interval `[0, t]` in `ℝ≥0` is compact. -/
private lemma isCompact_Iic_nnreal (t : ℝ≥0) : IsCompact (Set.Iic t : Set ℝ≥0) := by
  rw [← Set.Icc_bot (a := t)]
  exact isCompact_Icc

/-- If the uniform error on a set converges to `0`, the supremum of the pointwise `edist`s converges
to `0`. -/
private lemma tendsto_iSup_edist_of_tendstoUniformlyOn {ι T S : Type*} [PseudoMetricSpace S] {l : Filter ι}
    {K : Set T} {x : ι → T → S} {y : T → S} (h : TendstoUniformlyOn x y l K) :
    Tendsto (fun i => ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · filter_upwards with i
    simp [hεtop]
  · have hεhalf : 0 < ε.toReal / 2 := by
      have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      linarith
    have hh := (Metric.tendstoUniformlyOn_iff.mp h) (ε.toReal / 2) hεhalf
    filter_upwards [hh] with i hi
    refine iSup₂_le fun t ht => ?_
    calc
      edist (x i t) (y t) = ENNReal.ofReal (dist (x i t) (y t)) := edist_dist _ _
      _ = ENNReal.ofReal (dist (y t) (x i t)) := by rw [dist_comm]
      _ ≤ ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_le_ofReal (hi t ht).le
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
            linarith [ENNReal.toReal_nonneg (a := ε)])
      _ = ε := ENNReal.ofReal_toReal hεtop

/-- The limit superior of the moduli of continuity is bounded by the modulus of the limit. -/
private lemma limsup_modulusOfContinuityOn_le {ι T S : Type*} [PseudoMetricSpace T] [PseudoEMetricSpace S]
    {l : Filter ι} (K : Set T) {x : ι → T → S} {y : T → S}
    (hxy : Tendsto (fun i => ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0)) (h : ℝ) :
    limsup (fun i => modulusOfContinuityOn K (x i) h) l ≤ modulusOfContinuityOn K y h := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos hε0 (by norm_num)
  have hev : ∀ᶠ i in l, (⨆ t ∈ K, edist (x i t) (y t)) < (ε : ℝ≥0∞) / 2 :=
    hxy.eventually (Iio_mem_nhds hhalf)
  have hle : ∀ᶠ i in l,
      modulusOfContinuityOn K (x i) h ≤ modulusOfContinuityOn K y h + (ε : ℝ≥0∞) := by
    filter_upwards [hev] with i hi
    have hmul : 2 * (⨆ t ∈ K, edist (x i t) (y t)) ≤ (ε : ℝ≥0∞) := by
      calc
        2 * (⨆ t ∈ K, edist (x i t) (y t))
            ≤ 2 * ((ε : ℝ≥0∞) / 2) := mul_le_mul_right hi.le 2
        _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    exact (modulusOfContinuityOn_le_add K (x i) y h).trans
      (add_le_add_right hmul (modulusOfContinuityOn K y h))
  exact limsup_le_of_le (by isBoundedDefault) hle

/-- If an `edist` is at most a quantity strictly below `ofReal c`, then the `dist` is strictly below
`c`. -/
private lemma dist_lt_of_edist_le_ofReal_lt {S : Type*} [PseudoMetricSpace S] {a b : S} {m : ℝ≥0∞} {c : ℝ}
    (h1 : edist a b ≤ m) (h2 : m < ENNReal.ofReal c) (hc : 0 < c) : dist a b < c := by
  have hlt : edist a b < ENNReal.ofReal c := lt_of_le_of_lt h1 h2
  rw [edist_dist] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hc).mp hlt

/-- At any time `r`, a dense set contains a point strictly to the right of `r`, close to `r`, at
which a càdlàg path is close to its value at `r`. -/
private lemma exists_mem_dense_gt_near {S : Type*} [PseudoMetricSpace S] {A : Set ℝ≥0} (hA : Dense A)
    {y : CadlagMap ℝ≥0 S} (r : ℝ≥0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ a ∈ A, r < a ∧ dist a r < δ ∧ dist (y a) (y r) < ε := by
  have hrc : ContinuousWithinAt y (Set.Ioi r) r := y.isCadlag.isRightContinuous r
  rw [Metric.continuousWithinAt_iff] at hrc
  obtain ⟨η, hηpos, hη⟩ := hrc ε hε
  let γ : ℝ≥0 := ⟨min η δ, (lt_min hηpos hδ).le⟩
  have hγpos : 0 < γ := by
    exact_mod_cast (lt_min hηpos hδ : 0 < min η δ)
  have hlt : r < r + γ := lt_add_of_pos_right r hγpos
  obtain ⟨c, hrc', hcγ⟩ := exists_between hlt
  obtain ⟨a, haA, haIoo⟩ := hA.exists_mem_open isOpen_Ioo ⟨c, hrc', hcγ⟩
  have hdistγ : dist a r < γ := by
    rw [NNReal.dist_eq]
    have hra : (r : ℝ) < (a : ℝ) := by exact_mod_cast haIoo.1
    have hag : (a : ℝ) < (r : ℝ) + (γ : ℝ) := by exact_mod_cast haIoo.2
    rw [abs_of_pos (sub_pos.mpr hra)]
    linarith
  have hdistδ : dist a r < δ :=
    lt_of_lt_of_le hdistγ (by exact_mod_cast min_le_right η δ : (γ : ℝ) ≤ δ)
  have hdistη : dist a r < η :=
    lt_of_lt_of_le hdistγ (by exact_mod_cast min_le_left η δ : (γ : ℝ) ≤ η)
  exact ⟨a, haA, haIoo.1, hdistδ, hη haIoo.1 hdistη⟩

/-- Pointwise convergence on a dense set and vanishing moduli of continuity on `[0, t]` imply
continuity of the limit. -/
private lemma continuous_of_pointwise_and_modulus
    {ι S : Type*} [PseudoMetricSpace S] {l : Filter ι} [l.NeBot]
    {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hpt : ∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t)))
    (hmod : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn (Set.Iic t) (x i) h) l) (𝓝[>] 0) (𝓝 0)) :
    Continuous y := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ≥0 := r + 1
  let L : ℝ≥0 := T + 1
  have hLpos : 0 < L := by positivity
  let ε0 : ℝ := ε / 8
  have hε0pos : 0 < ε0 := by positivity
  have hev_lim : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      limsup (fun i ↦ modulusOfContinuityOn (Set.Iic L) (x i) h) l < ENNReal.ofReal ε0 :=
    (hmod L hLpos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε0pos))
  have hev_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨h, ⟨hhpos, hh1⟩, hh_lim⟩ := (hev_small.and hev_lim).exists
  have hev_mod : ∀ᶠ i in l, modulusOfContinuityOn (Set.Iic L) (x i) h < ENNReal.ofReal ε0 :=
    eventually_lt_of_limsup_lt hh_lim
  let δ : ℝ := min (h / 2) 1
  have hδpos : 0 < δ := lt_min (by linarith) one_pos
  refine ⟨δ, hδpos, ?_⟩
  intro s hs_dist
  have hs_half : dist s r < h / 2 := lt_of_lt_of_le hs_dist (min_le_left _ _)
  have hs_one : dist s r < 1 := lt_of_lt_of_le hs_dist (min_le_right _ _)
  have hsT : s < T := by
    have h := lt_add_one_of_dist_lt_one hs_one
    simpa [T] using h
  have hsL : s < L := lt_trans hsT (by simp [L])
  obtain ⟨a, haA, hra, hdist_ar, hya_yr⟩ :=
    exists_mem_dense_gt_near (S := S) hA r (δ := h / 4) (ε := ε0) (by linarith) hε0pos
  obtain ⟨b, hbA, hsb, hdist_bs, hyb_ys⟩ :=
    exists_mem_dense_gt_near (S := S) hA s (δ := h / 4) (ε := ε0) (by linarith) hε0pos
  have hdist_ar_one : dist a r < 1 := by linarith
  have haT : a < T := by
    have h := lt_add_one_of_dist_lt_one hdist_ar_one
    simpa [T] using h
  have haL : a ≤ L := le_of_lt (lt_trans haT (by simp [L]))
  have hdist_bs_one : dist b s < 1 := by linarith
  have hsb1 : b < s + 1 := lt_add_one_of_dist_lt_one hdist_bs_one
  have hbL : b ≤ L := by
    have : b < s + 1 := hsb1
    have hs1T1 : s + 1 < T + 1 := add_lt_add_left hsT 1
    exact le_of_lt (lt_trans this (by simpa [L] using hs1T1))
  have hab_lt : dist a b < h := by
    have h1 : dist r s < h / 2 := by rwa [dist_comm] at hs_half
    have h2 : dist s b < h / 4 := by rwa [dist_comm] at hdist_bs
    calc
      dist a b ≤ dist a r + dist r s + dist s b := dist_triangle4 a r s b
      _ < h / 4 + h / 2 + h / 4 := add_lt_add (add_lt_add hdist_ar h1) h2
      _ = h := by ring
  have hab : dist a b ≤ h := hab_lt.le
  have hev_a : ∀ᶠ i in l, dist (x i a) (y a) < ε0 :=
    (Metric.tendsto_nhds.mp (hpt a haA)) ε0 hε0pos
  have hev_b : ∀ᶠ i in l, dist (x i b) (y b) < ε0 :=
    (Metric.tendsto_nhds.mp (hpt b hbA)) ε0 hε0pos
  have hev : ∀ᶠ i in l,
      dist (x i a) (y a) < ε0 ∧ dist (x i b) (y b) < ε0 ∧
        modulusOfContinuityOn (Set.Iic L) (x i) h < ENNReal.ofReal ε0 := by
    filter_upwards [hev_a, hev_b, hev_mod] with i hia hib himod
    exact ⟨hia, hib, himod⟩
  obtain ⟨i, hia, hib, himod⟩ := hev.exists
  have h_ab_mod : edist (x i a) (x i b) ≤ modulusOfContinuityOn (Set.Iic L) (x i) h :=
    edist_le_modulusOfContinuityOn (Set.mem_Iic.mpr haL) (Set.mem_Iic.mpr hbL) hab
  have h_ab_dist : dist (x i a) (x i b) < ε0 :=
    dist_lt_of_edist_le_ofReal_lt h_ab_mod himod hε0pos
  have h_ya_yb : dist (y a) (y b) < 3 * ε0 := by
    have h1 : dist (y a) (x i a) < ε0 := by rwa [dist_comm] at hia
    have h3 : dist (x i b) (y b) < ε0 := hib
    calc
      dist (y a) (y b) ≤ dist (y a) (x i a) + dist (x i a) (x i b) + dist (x i b) (y b) :=
        dist_triangle4 _ _ _ _
      _ < ε0 + ε0 + ε0 := add_lt_add (add_lt_add h1 h_ab_dist) h3
      _ = 3 * ε0 := by ring
  have h_final : dist (y r) (y s) < ε := by
    have h1 : dist (y r) (y a) < ε0 := by rwa [dist_comm] at hya_yr
    have h3 : dist (y b) (y s) < ε0 := hyb_ys
    calc
      dist (y r) (y s) ≤ dist (y r) (y a) + dist (y a) (y b) + dist (y b) (y s) :=
        dist_triangle4 _ _ _ _
      _ < ε0 + 3 * ε0 + ε0 := add_lt_add (add_lt_add h1 h_ya_yb) h3
      _ = 5 * ε0 := by ring
      _ < ε := by dsimp [ε0]; linarith
  rw [dist_comm]
  exact h_final

/-- Pointwise convergence on a dense set and vanishing moduli of continuity on `[0, t]`, together
with continuity of the limit, imply locally uniform convergence. -/
private lemma tendstoLocallyUniformly_of_pointwise_and_modulus
    {ι S : Type*} [PseudoMetricSpace S] {l : Filter ι}
    {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hy : Continuous y)
    (hpt : ∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t)))
    (hmod : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn (Set.Iic t) (x i) h) l) (𝓝[>] 0) (𝓝 0)) :
    TendstoLocallyUniformly (fun i t ↦ x i t) y l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, hKT⟩ := hK.bddAbove
  let L : ℝ≥0 := T + 1
  have hLpos : 0 < L := by positivity
  have hLcompact : IsCompact (Set.Iic L : Set ℝ≥0) := isCompact_Iic_nnreal L
  have hε4pos : 0 < ε / 4 := by linarith
  have hev_lim : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      limsup (fun i ↦ modulusOfContinuityOn (Set.Iic L) (x i) h) l < ENNReal.ofReal (ε / 4) :=
    (hmod L hLpos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε4pos))
  have hev_y : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      modulusOfContinuityOn (Set.Iic L) y h < ENNReal.ofReal (ε / 4) :=
    (tendsto_modulusOfContinuityOn hLcompact hy.continuousOn).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε4pos))
  have hev_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨h, ⟨⟨hhpos, hh1⟩, hh_lim⟩, hh_y⟩ := ((hev_small.and hev_lim).and hev_y).exists
  have hev_mod : ∀ᶠ i in l, modulusOfContinuityOn (Set.Iic L) (x i) h < ENNReal.ofReal (ε / 4) :=
    eventually_lt_of_limsup_lt hh_lim
  have hcover : (Set.Iic T : Set ℝ≥0) ⊆
      ⋃ a : {a : ℝ≥0 // a ∈ A ∧ a ≤ L}, Metric.ball (a : ℝ≥0) (h / 4) := by
    intro t ht
    have hball : (Metric.ball t (h / 4)).Nonempty := ⟨t, Metric.mem_ball_self (by linarith)⟩
    obtain ⟨a, haA, hta⟩ := hA.exists_mem_open Metric.isOpen_ball hball
    have hdist_at : dist a t < h / 4 := Metric.mem_ball.mp hta
    have hdist_at_one : dist a t < 1 := by linarith
    have hat1 : a < t + 1 := lt_add_one_of_dist_lt_one hdist_at_one
    have haL : a ≤ L := by
      have htT1 : t + 1 ≤ T + 1 := add_le_add_left ht 1
      exact le_of_lt (lt_of_lt_of_le hat1 (by simpa [L] using htT1))
    have hta_mem : t ∈ Metric.ball (a : ℝ≥0) (h / 4) := by
      rw [Metric.mem_ball]
      rwa [dist_comm]
    exact Set.mem_iUnion.mpr ⟨⟨a, haA, haL⟩, hta_mem⟩
  have hIicT : IsCompact (Set.Iic T : Set ℝ≥0) := isCompact_Iic_nnreal T
  obtain ⟨s, hs_sub⟩ := hIicT.elim_finite_subcover
    (fun a : {a : ℝ≥0 // a ∈ A ∧ a ≤ L} => Metric.ball (a : ℝ≥0) (h / 4))
    (fun _ => Metric.isOpen_ball) hcover
  have hev_centers : ∀ᶠ i in l, ∀ a ∈ s, dist (x i (a : ℝ≥0)) (y (a : ℝ≥0)) < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro a _
    exact (Metric.tendsto_nhds.mp (hpt (a : ℝ≥0) a.property.1)) (ε / 4) hε4pos
  filter_upwards [hev_centers, hev_mod] with i hi_centers hi_mod
  intro t ht
  have htIic : t ∈ Set.Iic T := hKT ht
  have htcover : t ∈ ⋃ a ∈ s, Metric.ball (a : ℝ≥0) (h / 4) := hs_sub htIic
  simp only [Set.mem_iUnion] at htcover
  obtain ⟨a, has, hta⟩ := htcover
  have hta_ball : dist t (a : ℝ≥0) < h / 4 := Metric.mem_ball.mp hta
  have htL : t ≤ L := by
    have : t ≤ T := htIic
    exact le_trans this (by simp [L])
  have haL : (a : ℝ≥0) ≤ L := a.property.2
  have h_ta_h : dist t (a : ℝ≥0) ≤ h := by linarith
  have h_x_mod : edist (x i t) (x i (a : ℝ≥0)) ≤ modulusOfContinuityOn (Set.Iic L) (x i) h :=
    edist_le_modulusOfContinuityOn (Set.mem_Iic.mpr htL) (Set.mem_Iic.mpr haL) h_ta_h
  have h_x_dist : dist (x i t) (x i (a : ℝ≥0)) < ε / 4 :=
    dist_lt_of_edist_le_ofReal_lt h_x_mod hi_mod hε4pos
  have h_y_mod : edist (y (a : ℝ≥0)) (y t) ≤ modulusOfContinuityOn (Set.Iic L) y h :=
    edist_le_modulusOfContinuityOn (Set.mem_Iic.mpr haL) (Set.mem_Iic.mpr htL) (by rw [dist_comm]; exact h_ta_h)
  have h_y_dist : dist (y (a : ℝ≥0)) (y t) < ε / 4 :=
    dist_lt_of_edist_le_ofReal_lt h_y_mod hh_y hε4pos
  have h1 : dist (y t) (y (a : ℝ≥0)) < ε / 4 := by rwa [dist_comm] at h_y_dist
  have h2 : dist (y (a : ℝ≥0)) (x i (a : ℝ≥0)) < ε / 4 := by
    have := hi_centers a has
    rwa [dist_comm] at this
  have h3 : dist (x i (a : ℝ≥0)) (x i t) < ε / 4 := by rwa [dist_comm] at h_x_dist
  calc
    dist (y t) (x i t) ≤ dist (y t) (y (a : ℝ≥0)) + dist (y (a : ℝ≥0)) (x i (a : ℝ≥0)) +
        dist (x i (a : ℝ≥0)) (x i t) := dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add h1 h2) h3
    _ < ε := by linarith

/-- Skorohod convergence to a continuous limit implies locally uniform convergence. -/
private lemma tendstoLocallyUniformly_of_tendsto_cadlagMap
    {ι S : Type*} [PseudoMetricSpace S] {l : Filter ι}
    {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} (hy : Continuous y)
    (hxy : Tendsto x l (𝓝 y)) :
    TendstoLocallyUniformly (fun i t ↦ x i t) y l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, hKT⟩ := hK.bddAbove
  let L : ℝ≥0 := T + 1
  have hLcompact : IsCompact (Set.Iic L : Set ℝ≥0) := isCompact_Iic_nnreal L
  obtain ⟨φ, hφ, hxφ⟩ := tendsto_cadlagMap_iff_exists_orderIso.mp hxy
  have hφ_unif : TendstoUniformlyOn (fun i t => φ i t) id l (Set.Iic L) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hφ) (Set.Iic L) hLcompact
  have hxφ_unif : TendstoUniformlyOn (fun i t => x i (φ i t)) y l (Set.Iic L) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hxφ) (Set.Iic L) hLcompact
  have huc : UniformContinuousOn y (Set.Iic L) :=
    hLcompact.uniformContinuousOn_of_continuous hy.continuousOn
  have hε4pos : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 4) hε4pos
  let η : ℝ := min δ 1
  have hηpos : 0 < η := lt_min hδpos one_pos
  have hev_φ : ∀ᶠ i in l, ∀ s ∈ Set.Iic L, dist (φ i s) s < η := by
    have h := (Metric.tendstoUniformlyOn_iff.mp hφ_unif) η hηpos
    filter_upwards [h] with i hi s hs
    have := hi s hs
    rwa [dist_comm] at this
  have hev_x : ∀ᶠ i in l, ∀ s ∈ Set.Iic L, dist (y s) (x i (φ i s)) < ε / 4 :=
    (Metric.tendstoUniformlyOn_iff.mp hxφ_unif) (ε / 4) hε4pos
  filter_upwards [hev_φ, hev_x] with i hi_φ hi_x
  intro t ht
  have htT : t ≤ T := hKT ht
  have htL : t ∈ Set.Iic L := Set.mem_Iic.mpr (le_trans htT (by simp [L]))
  have hLmem : L ∈ Set.Iic L := Set.mem_Iic.mpr le_rfl
  have hφL_dist : dist (φ i L) L < η := hi_φ L hLmem
  have hφL_one : dist (φ i L) L < 1 := lt_of_lt_of_le hφL_dist (min_le_right _ _)
  have hL_lt_φL1 : L < φ i L + 1 :=
    lt_add_one_of_dist_lt_one (by rwa [dist_comm] at hφL_one)
  have hT_lt_φL : T < φ i L := by
    have h : T + 1 < φ i L + 1 := by simpa [L] using hL_lt_φL1
    exact lt_of_add_lt_add_right h
  have ht_lt_φL : t < φ i L := lt_of_le_of_lt htT hT_lt_φL
  let s : ℝ≥0 := (φ i).symm t
  have hsL : s < L := by
    have hlt : φ i ((φ i).symm t) < φ i L := by simpa using ht_lt_φL
    exact ((φ i).lt_iff_lt).mp hlt
  have hs_mem : s ∈ Set.Iic L := Set.mem_Iic.mpr hsL.le
  have hψs : φ i s = t := (φ i).apply_symm_apply t
  have h_s_time : dist s t < δ := by
    have h := hi_φ s hs_mem
    have hst : dist t s < η := by simpa [hψs] using h
    have hstδ : dist t s < δ := lt_of_lt_of_le hst (min_le_left _ _)
    rwa [dist_comm]
  have h_ys_yt : dist (y s) (y t) < ε / 4 := hδ s hs_mem t htL h_s_time
  have h_ys_xt : dist (y s) (x i t) < ε / 4 := by
    have h := hi_x s hs_mem
    simpa [hψs] using h
  calc
    dist (y t) (x i t) ≤ dist (y t) (y s) + dist (y s) (x i t) := dist_triangle _ _ _
    _ < ε / 4 + ε / 4 := add_lt_add (by rwa [dist_comm] at h_ys_yt) h_ys_xt
    _ < ε := by linarith

/-- [kallenberg2021], Lemma 23.10 (ii): let `A` be dense in `ℝ≥0`. Then `x_i → y` locally uniformly
and `y` is continuous, iff `x_i t → y t` for every `t ∈ A`, and `limsup_i w_t (x_i, h) → 0` as
`h → 0`, for every `t > 0`, where `w_t` is the ordinary modulus on `[0, t]`. The continuity of `y`
is a part of the conclusion in the second implication; for this the filter must be proper. -/
theorem tendstoLocallyUniformly_and_continuous_iff_modulusOfContinuityOn {ι S : Type*} [PseudoMetricSpace S]
    {l : Filter ι} {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} {A : Set ℝ≥0} [l.NeBot] (hA : Dense A) :
    (TendstoLocallyUniformly (fun i t ↦ x i t) y l ∧ Continuous y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn (Set.Iic t) (x i) h) l) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨hlu, hy⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      exact (tendstoLocallyUniformlyOn_univ.mpr hlu).tendsto_at (Set.mem_univ a)
    · intro t ht
      have hIic : IsCompact (Set.Iic t : Set ℝ≥0) := isCompact_Iic_nnreal t
      have hxy : Tendsto (fun i => ⨆ s ∈ Set.Iic t, edist (x i s) (y s)) l (𝓝 0) :=
        tendsto_iSup_edist_of_tendstoUniformlyOn
          ((tendstoLocallyUniformly_iff_forall_isCompact.mp hlu) (Set.Iic t) hIic)
      have hbound : ∀ h : ℝ,
          limsup (fun i => modulusOfContinuityOn (Set.Iic t) (x i) h) l ≤
            modulusOfContinuityOn (Set.Iic t) y h :=
        fun h => limsup_modulusOfContinuityOn_le (Set.Iic t) hxy h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_modulusOfContinuityOn hIic hy.continuousOn) (fun _ => bot_le) hbound
  · rintro ⟨hpt, hmod⟩
    have hy : Continuous y := continuous_of_pointwise_and_modulus hA hpt hmod
    exact ⟨tendstoLocallyUniformly_of_pointwise_and_modulus hA hy hpt hmod, hy⟩

/-- [kallenberg2021], Lemma 23.10 (iii): for a continuous limit `y`, Skorohod convergence and
locally uniform convergence are the same. -/
theorem tendsto_cadlagMap_iff_tendstoLocallyUniformly {ι S : Type*} [PseudoMetricSpace S]
    {l : Filter ι} {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} (hy : Continuous y) :
    Tendsto x l (𝓝 y) ↔ TendstoLocallyUniformly (fun i t ↦ x i t) y l := by
  constructor
  · intro hxy
    exact tendstoLocallyUniformly_of_tendsto_cadlagMap hy hxy
  · intro hlu
    refine tendsto_cadlagMap_iff_exists_orderIso.mpr ⟨fun _ => OrderIso.refl ℝ≥0, ?_, ?_⟩
    · intro u hu t
      exact ⟨Set.univ, univ_mem, Eventually.of_forall fun i y _ => refl_mem_uniformity hu⟩
    · simpa using hlu

/-- Evaluation at a continuity time is continuous for the Skorohod topology. -/
theorem ContinuousLimits.eval {S : Type*} [PseudoMetricSpace S] {y : CadlagMap ℝ≥0 S} {t : ℝ≥0}
    (hc : ContinuousAt y t) :
    ContinuousAt (fun x : CadlagMap ℝ≥0 S => x t) y := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2pos : 0 < ε / 2 := by linarith
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hc (ε / 2) hε2pos
  let L : ℝ≥0 := t + 1
  let K : Set ℝ≥0 := Set.Icc 0 L
  have hK : IsCompact K := isCompact_Icc
  let η : ℝ := min δ1 1
  have hηpos : 0 < η := lt_min hδ1pos zero_lt_one
  let U : Set (ℝ≥0 × ℝ≥0) := {p | dist p.1 p.2 < η}
  have hU : U ∈ 𝓤 ℝ≥0 := Metric.dist_mem_uniformity hηpos
  let V : Set (S × S) := {p | dist p.1 p.2 < ε / 2}
  have hV : V ∈ 𝓤 S := Metric.dist_mem_uniformity hε2pos
  have hball_sub : y.skorohodBall K U V ⊆ {z | dist (z t) (y t) < ε} := by
    rintro z ⟨ψ, hψ⟩
    let s : ℝ≥0 := ψ.symm t
    have hLmem : L ∈ K := Set.mem_Icc.mpr ⟨zero_le, le_rfl⟩
    have hψL_U : (ψ L, L) ∈ U := (hψ L hLmem).1
    have hψL_dist : dist (ψ L) L < η := by simpa [U] using hψL_U
    have hψL_one : dist (ψ L) L < 1 := lt_of_lt_of_le hψL_dist (min_le_right _ _)
    have hL_lt_ψL1 : L < ψ L + 1 :=
      lt_add_one_of_dist_lt_one (by rwa [dist_comm] at hψL_one)
    have ht_lt_ψL : t < ψ L := by
      have h : t + 1 < ψ L + 1 := by simpa [L] using hL_lt_ψL1
      exact lt_of_add_lt_add_right h
    have hsL : s < L := by
      have hlt : ψ (ψ.symm t) < ψ L := by simpa using ht_lt_ψL
      exact (ψ.lt_iff_lt).mp hlt
    have hsK : s ∈ K := Set.mem_Icc.mpr ⟨zero_le, hsL.le⟩
    have hψs : ψ s = t := ψ.apply_symm_apply t
    have hψs_U : (ψ s, s) ∈ U := (hψ s hsK).1
    have hψs_dist : dist (ψ s) s < η := by simpa [U] using hψs_U
    have hts : dist t s < δ1 := by
      have h1 : dist t s < η := by simpa [hψs] using hψs_dist
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hst : dist s t < δ1 := by rwa [dist_comm]
    have hys_yt : dist (y s) (y t) < ε / 2 := hδ1 hst
    have hψs_V : (z (ψ s), y s) ∈ V := (hψ s hsK).2
    have hzs_ys : dist (z t) (y s) < ε / 2 := by
      have h := hψs_V
      simpa [V, hψs] using h
    calc
      dist (z t) (y t) ≤ dist (z t) (y s) + dist (y s) (y t) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hzs_ys hys_yt
      _ = ε := by ring
  exact Filter.mem_of_superset (BallBasis.skorohodBall_mem_nhds y hK hU hV) hball_sub

end Kallenberg.Internal.FunctionalConvergence
