/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.PoissonCounts
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.GapObservations
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Kallenberg.Internal.FunctionalConvergence.EmbeddingClocks
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Auxiliary results: Sparse descent and convergence in probability

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Algebraic and measurability helpers -/

/-- For `s ≤ z ≤ v`, the weak extended distance from `z` to `y` is bounded by the maximum of
the distances from the endpoints `s` and `v` to `y`. -/
private lemma edist_le_max_of_le_le {s z v y : ℝ≥0∞} (hsz : s ≤ z) (hzv : z ≤ v) :
    edist z y ≤ max (edist s y) (edist v y) := by
  rw [ENNReal.edist_eq_max]
  refine max_le ?_ ?_
  · calc
      z - y ≤ v - y := tsub_le_tsub_right hzv y
      _ ≤ edist v y := by
        rw [ENNReal.edist_eq_max]
        exact le_max_left _ _
      _ ≤ max (edist s y) (edist v y) := le_max_right _ _
  · calc
      y - z ≤ y - s := tsub_le_tsub_left hsz y
      _ ≤ edist s y := by
        rw [ENNReal.edist_eq_max]
        exact le_max_right _ _
      _ ≤ max (edist s y) (edist v y) := le_max_left _ _

/-- Bracketing inequality for `edist` in `ℝ≥0∞`: if `a ≤ z ≤ b`, `c ≤ y ≤ d`, and `d ≤ c + η`,
then `edist z y ≤ max (edist a c) (edist b d) + η`. -/
private lemma edist_le_max_of_bracket {a b c d z y η : ℝ≥0∞}
    (hab : a ≤ z) (hzb : z ≤ b) (hcd : c ≤ y) (hyd : y ≤ d) (hdb : d ≤ c + η) :
    edist z y ≤ max (edist a c) (edist b d) + η := by
  have hzc : z - y ≤ b - c := tsub_le_tsub hzb hcd
  have hbc : b - c ≤ edist b d + η := by
    have h1 : b - c ≤ b - d + (d - c) := tsub_le_tsub_add_tsub
    have h2 : b - d ≤ edist b d := ENNReal.sub_le_dist b d
    have h3 : d - c ≤ η := (tsub_le_iff_left.mpr hdb)
    exact h1.trans (add_le_add h2 h3)
  have hyz : y - z ≤ d - a := tsub_le_tsub hyd hab
  have hda : d - a ≤ η + edist a c := by
    have h1 : d - a ≤ d - c + (c - a) := tsub_le_tsub_add_tsub
    have h2 : d - c ≤ η := (tsub_le_iff_left.mpr hdb)
    have h3 : c - a ≤ edist a c := by
      rw [ENNReal.edist_eq_max]
      exact le_max_right _ _
    exact h1.trans (add_le_add h2 h3)
  have h1 : z - y ≤ max (edist a c) (edist b d) + η :=
    hzc.trans (hbc.trans (add_le_add_left (le_max_right _ _) η))
  have h2 : y - z ≤ max (edist a c) (edist b d) + η := by
    have hda' : d - a ≤ edist a c + η := by rwa [add_comm] at hda
    exact hyz.trans (hda'.trans (add_le_add_left (le_max_left _ _) η))
  rw [ENNReal.edist_eq_max]
  exact max_le h1 h2

/-- If `a ≤ b`, then the metric distance between `a` and `b` in `ℝ≥0` is `b - a`. -/
private lemma dist_eq_tsub_of_le {a b : ℝ≥0} (hab : a ≤ b) :
    dist a b = ((b - a : ℝ≥0) : ℝ) := by
  rw [NNReal.dist_eq, abs_of_nonpos]
  · rw [show (a : ℝ) - (b : ℝ) = -((b - a : ℝ≥0) : ℝ) from by rw [NNReal.coe_sub hab]; ring,
      neg_neg]
  · exact sub_nonpos.mpr (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))

private lemma div_three_lt_self {δ : ℝ≥0} (hδ : 0 < δ) : δ / 3 < δ := by
  rw [← NNReal.coe_lt_coe]
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  push_cast
  linarith

private lemma two_mul_div_three_lt_self {δ : ℝ≥0} (hδ : 0 < δ) : 2 * (δ / 3) < δ := by
  rw [← NNReal.coe_lt_coe]
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  push_cast
  linarith

/-! ### A countable dense family in `[0, u]` -/

/-- A countable family in `[0, u]` containing `0` and `u` and dense in `[0, u]`. -/
private noncomputable def denseSeqIic (d : ℕ → ℝ≥0) (u : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | 1 => u
  | k + 2 => min (d k) u

private lemma denseSeqIic_le (d : ℕ → ℝ≥0) (u : ℝ≥0) (j : ℕ) :
    denseSeqIic d u j ≤ u := by
  match j with
  | 0 => simp [denseSeqIic]
  | 1 => simp [denseSeqIic]
  | k + 2 => simp [denseSeqIic]

private lemma denseSeqIic_bracket (d : ℕ → ℝ≥0) (hd : DenseRange d) (u : ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ u) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ j₁ j₂ : ℕ, denseSeqIic d u j₁ ≤ t ∧ t ≤ denseSeqIic d u j₂ ∧
      denseSeqIic d u j₂ - denseSeqIic d u j₁ < δ := by
  rcases eq_or_lt_of_le ht with htu | hltu
  · -- `t = u`
    rw [htu]
    by_cases hu : u = 0
    · rw [hu]
      refine ⟨0, 1, ?_⟩
      simp [denseSeqIic, hδ]
    · have hu0 : 0 < u := pos_iff_ne_zero.mpr hu
      let ε : ℝ≥0 := δ / 3
      have hε : 0 < ε := by dsimp [ε]; positivity
      have hlt : u - ε < u := tsub_lt_self hu0 hε
      obtain ⟨k, hk⟩ := hd.exists_mem_open (s := Set.Ioo (u - ε) u) isOpen_Ioo
        (Set.nonempty_Ioo.mpr hlt)
      have hku : d k < u := hk.2
      have hke : denseSeqIic d u (k + 2) = d k := by
        simp [denseSeqIic, min_eq_left hku.le]
      refine ⟨k + 2, 1, ?_, ?_, ?_⟩
      · rw [hke]
        exact hk.2.le
      · simp [denseSeqIic]
      · rw [hke]
        change u - d k < δ
        have hu_le : u ≤ d k + ε := by
          by_contra hnot
          have hlt' : d k + ε < u := lt_of_not_ge hnot
          have : d k < u - ε := (lt_tsub_iff_right).mpr hlt'
          exact (not_lt_of_ge hk.1.le) this
        have hsub : u - d k ≤ ε := tsub_le_iff_left.mpr hu_le
        exact hsub.trans_lt (div_three_lt_self hδ)
  · -- `t < u`
    by_cases ht0 : t = 0
    · -- `t = 0 < u`
      rw [ht0]
      have hltu0 : (0 : ℝ≥0) < u := by rwa [ht0] at hltu
      let ε : ℝ≥0 := δ / 3
      have hε : 0 < ε := by dsimp [ε]; positivity
      have hmin : 0 < min ε u := lt_min hε hltu0
      obtain ⟨k, hk⟩ := hd.exists_mem_open (s := Set.Ioo 0 (min ε u)) isOpen_Ioo
        (Set.nonempty_Ioo.mpr hmin)
      have hku : d k < u := lt_of_lt_of_le hk.2 (min_le_right _ _)
      have hke : denseSeqIic d u (k + 2) = d k := by
        simp [denseSeqIic, min_eq_left hku.le]
      refine ⟨0, k + 2, ?_, ?_, ?_⟩
      · simp [denseSeqIic]
      · rw [hke]
        exact bot_le.trans hk.1.le
      · rw [hke, show denseSeqIic d u 0 = 0 from rfl, tsub_zero]
        exact (hk.2.trans_le (min_le_left _ _)).trans (div_three_lt_self hδ)
    · -- `0 < t < u`
      have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      let ε : ℝ≥0 := δ / 3
      have hε : 0 < ε := by dsimp [ε]; positivity
      have hleft : t - ε < t := tsub_lt_self htpos hε
      have hright : t < min u (t + ε) := lt_min hltu (lt_add_of_pos_right t hε)
      obtain ⟨k₁, hk₁⟩ := hd.exists_mem_open (s := Set.Ioo (t - ε) t) isOpen_Ioo
        (Set.nonempty_Ioo.mpr hleft)
      obtain ⟨k₂, hk₂⟩ := hd.exists_mem_open (s := Set.Ioo t (min u (t + ε))) isOpen_Ioo
        (Set.nonempty_Ioo.mpr hright)
      have hk₁u : d k₁ < u := lt_of_lt_of_le hk₁.2 hltu.le
      have hk₂u : d k₂ < u := lt_of_lt_of_le hk₂.2 (min_le_left _ _)
      have hk₁e : denseSeqIic d u (k₁ + 2) = d k₁ := by
        simp [denseSeqIic, min_eq_left hk₁u.le]
      have hk₂e : denseSeqIic d u (k₂ + 2) = d k₂ := by
        simp [denseSeqIic, min_eq_left hk₂u.le]
      refine ⟨k₁ + 2, k₂ + 2, ?_, ?_, ?_⟩
      · rw [hk₁e]
        exact hk₁.2.le
      · rw [hk₂e]
        exact hk₂.1.le
      · rw [hk₁e, hk₂e]
        have h1 : d k₂ < t + ε := lt_of_lt_of_le hk₂.2 (min_le_right _ _)
        have ht_le : t ≤ d k₁ + ε := by
          by_contra hnot
          have hlt' : d k₁ + ε < t := lt_of_not_ge hnot
          have : d k₁ < t - ε := (lt_tsub_iff_right).mpr hlt'
          exact (not_lt_of_ge hk₁.1.le) this
        have hdk_le : d k₂ ≤ d k₁ + 2 * ε := by
          have hsum : t + ε ≤ d k₁ + 2 * ε := by
            calc
              t + ε ≤ (d k₁ + ε) + ε := add_le_add_left ht_le ε
              _ = d k₁ + 2 * ε := by ring
          exact h1.le.trans hsum
        have hsub : d k₂ - d k₁ ≤ 2 * ε := tsub_le_iff_left.mpr hdk_le
        exact hsub.trans_lt (two_mul_div_three_lt_self hδ)

/-- For a nondecreasing `ℝ≥0∞`-valued function `f` and a continuous nondecreasing real-valued
function `h` with `0 ≤ h 0`, the supremum of `edist (f t) (ofReal (h t))` on `[0, u]` equals
the supremum on any countable dense subset of `[0, u]` containing `0` and `u`. -/
private lemma iSup_edist_le_dense_ofReal (e : ℕ → ℝ≥0) (u : ℝ≥0)
    (he_le : ∀ j, e j ≤ u)
    (he_bracket : ∀ t : ℝ≥0, t ≤ u → ∀ δ : ℝ≥0, 0 < δ →
      ∃ j₁ j₂ : ℕ, e j₁ ≤ t ∧ t ≤ e j₂ ∧ e j₂ - e j₁ < δ)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Monotone f) {h : ℝ≥0 → ℝ} (hhcont : Continuous h)
    (hhmono : Monotone h) (hh0 : 0 ≤ h 0) :
    (⨆ t : Set.Iic u, edist (f t) (ENNReal.ofReal (h t))) =
      ⨆ j : ℕ, edist (f (e j)) (ENNReal.ofReal (h (e j))) := by
  let M : ℝ≥0∞ := ⨆ j : ℕ, edist (f (e j)) (ENNReal.ofReal (h (e j)))
  have hhnonneg : ∀ s : ℝ≥0, 0 ≤ h s := fun s ↦
    hh0.trans (hhmono (bot_le : (0 : ℝ≥0) ≤ s))
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ ?_
    have ht : (t : ℝ≥0) ≤ u := t.2
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rcases eq_top_or_lt_top η with hηtop | hηlt_top
    · rw [hηtop, add_top]
      exact le_top
    · have hη_ne : η ≠ 0 := hη.ne'
      have hηreal_pos : 0 < η.toReal := ENNReal.toReal_pos hη_ne hηlt_top.ne
      let r : ℝ := η.toReal / 4
      have hr : 0 < r := by dsimp [r]; positivity
      obtain ⟨δ, hδpos, hδcont⟩ :=
        Metric.continuousAt_iff.mp (hhcont.continuousAt (x := (t : ℝ≥0))) r hr
      let δ' : ℝ≥0 := δ.toNNReal
      have hδ'pos : 0 < δ' := by rwa [Real.toNNReal_pos]
      have hδ'coe : (δ' : ℝ) = δ := Real.coe_toNNReal δ hδpos.le
      obtain ⟨j₁, j₂, hj₁t, htj₂, hj₂j₁⟩ := he_bracket (t : ℝ≥0) ht δ' hδ'pos
      have hsub₁ : (t : ℝ≥0) - e j₁ < δ' :=
        (tsub_le_tsub_right htj₂ _).trans_lt hj₂j₁
      have hsub₂ : e j₂ - (t : ℝ≥0) < δ' :=
        (tsub_le_tsub_left hj₁t _).trans_lt hj₂j₁
      have hdist₁ : dist (e j₁) (t : ℝ≥0) < δ := by
        rw [dist_eq_tsub_of_le hj₁t]
        rw [← hδ'coe]
        exact_mod_cast hsub₁
      have hdist₂ : dist (e j₂) (t : ℝ≥0) < δ := by
        rw [dist_comm, dist_eq_tsub_of_le htj₂]
        rw [← hδ'coe]
        exact_mod_cast hsub₂
      have hH₁ : |h (e j₁) - h (t : ℝ≥0)| < r := by
        simpa [Real.dist_eq] using hδcont hdist₁
      have hH₂ : |h (e j₂) - h (t : ℝ≥0)| < r := by
        simpa [Real.dist_eq] using hδcont hdist₂
      have hh₁ : h (t : ℝ≥0) ≤ h (e j₁) + 2 * r := by
        have := (abs_lt.mp hH₁).1
        linarith
      have hh₂ : h (e j₂) ≤ h (t : ℝ≥0) + 2 * r := by
        have := (abs_lt.mp hH₂).2
        linarith
      have hnonneg₁ : 0 ≤ h (e j₁) := hhnonneg _
      have hnonneg_t : 0 ≤ h (t : ℝ≥0) := hhnonneg _
      have hg₁ : ENNReal.ofReal (h (t : ℝ≥0)) ≤
          ENNReal.ofReal (h (e j₁)) + ENNReal.ofReal (2 * r) := by
        calc
          ENNReal.ofReal (h (t : ℝ≥0)) ≤ ENNReal.ofReal (h (e j₁) + 2 * r) :=
            ENNReal.ofReal_le_ofReal hh₁
          _ = ENNReal.ofReal (h (e j₁)) + ENNReal.ofReal (2 * r) :=
            ENNReal.ofReal_add hnonneg₁ (by positivity)
      have hg₂ : ENNReal.ofReal (h (e j₂)) ≤
          ENNReal.ofReal (h (t : ℝ≥0)) + ENNReal.ofReal (2 * r) := by
        calc
          ENNReal.ofReal (h (e j₂)) ≤ ENNReal.ofReal (h (t : ℝ≥0) + 2 * r) :=
            ENNReal.ofReal_le_ofReal hh₂
          _ = ENNReal.ofReal (h (t : ℝ≥0)) + ENNReal.ofReal (2 * r) :=
            ENNReal.ofReal_add hnonneg_t (by positivity)
      have h2rmul : ENNReal.ofReal (2 * r) * 2 = η := by
        have hno : (0 : ℝ) ≤ 2 * r := by positivity
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        rw [← ENNReal.ofReal_mul hno]
        have harg : (2 * r) * 2 = η.toReal := by dsimp [r]; ring
        rw [harg, ENNReal.ofReal_toReal hηlt_top.ne]
      have hd₂ : ENNReal.ofReal (h (e j₂)) ≤
          ENNReal.ofReal (h (e j₁)) + η := by
        calc
          ENNReal.ofReal (h (e j₂)) ≤
              ENNReal.ofReal (h (t : ℝ≥0)) + ENNReal.ofReal (2 * r) := hg₂
          _ ≤ (ENNReal.ofReal (h (e j₁)) + ENNReal.ofReal (2 * r)) +
              ENNReal.ofReal (2 * r) := add_le_add_left hg₁ _
          _ = ENNReal.ofReal (h (e j₁)) + ENNReal.ofReal (2 * r) * 2 := by
            rw [add_assoc, ← mul_two]
          _ = ENNReal.ofReal (h (e j₁)) + η := by rw [h2rmul]
      have hbracket := edist_le_max_of_bracket (hf hj₁t) (hf htj₂)
        (ENNReal.ofReal_le_ofReal (hhmono hj₁t)) (ENNReal.ofReal_le_ofReal (hhmono htj₂))
        hd₂
      have hmax : max (edist (f (e j₁)) (ENNReal.ofReal (h (e j₁))))
          (edist (f (e j₂)) (ENNReal.ofReal (h (e j₂)))) ≤ M :=
        max_le (le_iSup (fun j ↦ edist (f (e j)) (ENNReal.ofReal (h (e j)))) j₁)
          (le_iSup (fun j ↦ edist (f (e j)) (ENNReal.ofReal (h (e j)))) j₂)
      exact hbracket.trans (add_le_add_left hmax η)
  · refine iSup_le fun j ↦ ?_
    exact le_iSup (fun t : Set.Iic u ↦ edist (f (t : ℝ≥0))
      (ENNReal.ofReal (h (t : ℝ≥0)))) ⟨e j, he_le j⟩

/-! ### Measurability of the supremum error for Borel sets -/

private lemma monotone_excursionCount {S : Type*} [TopologicalSpace S] (a : S) (x : CadlagPath S)
    (A : Set (CadlagPath S)) :
    Monotone fun t : ℝ≥0∞ ↦ x.excursionCount a t A := by
  intro t₁ t₂ h
  unfold CadlagPath.excursionCount
  apply Set.encard_mono
  intro s hs
  exact ⟨hs.1, hs.2.1.trans h, hs.2.2⟩

private lemma monotone_excursionCount_div {S : Type*} [TopologicalSpace S] (a : S) (x : CadlagPath S)
    (A : Set (CadlagPath S)) (m : ℝ≥0∞) :
    Monotone fun t : ℝ≥0 ↦ ((x.excursionCount a (t : ℝ≥0∞) A : ℝ≥0∞) / m) := by
  intro s t hst
  have h1 : x.excursionCount a (s : ℝ≥0∞) A ≤ x.excursionCount a (t : ℝ≥0∞) A :=
    monotone_excursionCount a x A (by exact_mod_cast hst)
  exact ENNReal.div_le_div_right (ENat.toENNReal_mono h1) m

private lemma aemeasurable_supErr_of_measurable
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0}
    {L : ℝ≥0 → Ω → ℝ}
    (hP : IsProbabilityMeasure P)
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)} (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) (u : ℝ≥0) :
    AEMeasurable (fun ω ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) P := by
  classical
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let e := denseSeqIic d u
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j : ℕ,
    edist (((X ω).excursionCount a (e j : ℝ≥0∞) (A n) : ℝ≥0∞) / ν (A n))
      (ENNReal.ofReal (L (e j) ω))
  have hM : AEMeasurable M P := by
    refine AEMeasurable.iSup fun j ↦ ?_
    have hcnt : AEMeasurable (fun ω ↦ (X ω).excursionCount a (e j : ℝ≥0∞) (A n)) P :=
      GapObservations.aemeasurable_count (hX.aemeasurable) (e j : ℝ≥0∞) (hA n)
    have hcast : Measurable fun x : ℕ∞ ↦ ((x : ℝ≥0∞) / ν (A n)) :=
      Measurable.of_discrete
    have hcnt_div : AEMeasurable (fun ω ↦
        ((X ω).excursionCount a (e j : ℝ≥0∞) (A n) : ℝ≥0∞) / ν (A n)) P :=
      hcast.comp_aemeasurable hcnt
    have hLmeas : Measurable (fun ω ↦ L (e j) ω) :=
      (hL.adapted (e j)).mono (𝓕.le' (e j)) le_rfl
    have hLofReal : AEMeasurable (fun ω ↦ ENNReal.ofReal (L (e j) ω)) P :=
      (ENNReal.measurable_ofReal.comp hLmeas).aemeasurable
    exact (Kallenberg.Internal.FunctionalConvergence.measurable_edist_ennreal measurable_fst measurable_snd).comp_aemeasurable
      (hcnt_div.prodMk hLofReal)
  have hEq : (fun ω ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) =ᵐ[P] M := by
    filter_upwards [hL.ae_zero, hL.ae_monotone, hL.ae_continuous] with ω h0 hmono hcont
    have hh0 : 0 ≤ L 0 ω := by rw [h0]
    have hf : Monotone fun t : ℝ≥0 ↦
        ((X ω).excursionCount a (t : ℝ≥0∞) (A n) : ℝ≥0∞) / ν (A n) :=
      monotone_excursionCount_div a (X ω) (A n) (ν (A n))
    have h := iSup_edist_le_dense_ofReal (e := e) (u := u) (denseSeqIic_le d u)
      (fun t ht δ hδ ↦ denseSeqIic_bracket d hd u ht hδ) hf hcont hmono hh0
    simpa [M, e] using h
  exact hM.congr hEq.symm

/-! ### Convergence in probability helpers -/

/-- A sequence in `ℝ≥0∞` whose terms are eventually bounded by `1 / (k + 1)` for every `k`
converges to `0`. -/
private lemma tendsto_nhds_zero_of_nat_inv {f : ℕ → ℝ≥0∞}
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, f n ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ k in atTop, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < ε :=
    htend.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  filter_upwards [h k] with n hn
  exact hn.trans hk.le

/-- If a sequence in `ℝ≥0∞` tends to `0`, then for every positive `ε` it is eventually `< ε`. -/
private lemma eventually_lt_of_tendsto_nhds_zero {f : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ k in atTop, f k < ε := by
  rcases eq_top_or_lt_top ε with rfl | hεtop
  · filter_upwards [ENNReal.tendsto_nhds_zero.mp hf 1 zero_lt_one] with k hk
    exact hk.trans_lt ENNReal.one_lt_top
  · have hε_ne : ε ≠ 0 := hε.ne'
    let δ : ℝ≥0∞ := min 1 (ε / 2)
    have hδpos : 0 < δ := lt_min zero_lt_one (ENNReal.div_pos_iff.mpr ⟨hε_ne, by finiteness⟩)
    have hδlt : δ < ε := by
      have hhalf : ε / 2 < ε := ENNReal.half_lt_self hε_ne hεtop.ne
      exact (min_le_right _ _).trans_lt hhalf
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hf δ hδpos] with k hk
    exact hk.trans_lt hδlt

/-- Almost sure uniform convergence of the supremum error at integer times, for a Borel family
of sets with mass growing at least quadratically. -/
private lemma ae_tendsto_supErr_int_of_measurable
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0}
    {L : ℝ≥0 → Ω → ℝ}
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)} (hA : ∀ n, MeasurableSet (A n))
    (hfin : ∀ n, ν (A n) ≠ ∞)
    (hg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (A n)) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, Tendsto (fun n ↦ ⨆ t : Set.Iic (N : ℝ≥0),
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) atTop (𝓝 0) := by
  classical
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  let _ : MeasurableSpace Ω' := m'
  let _ : IsProbabilityMeasure P' :=
    Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  have hP : IsProbabilityMeasure P := by
    rw [← hξ.measurePreserving.map_eq]
    infer_instance
  let _ : IsProbabilityMeasure P := hP
  let _ : SigmaFinite ν := hξ.sigmaFinite
  let _ : StandardBorelSpace (CadlagPath S) :=
    (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  -- The Poisson sandwich on the extension.
  have hsand : ∀ᵐ ω' ∂P', ∀ R : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      ∀ s : ℝ≥0, s ≤ R → ∀ z : ℝ≥0∞,
        ξ ω' (Set.Iio s ×ˢ A n) ≤ z → z ≤ ξ ω' (Set.Iic s ×ˢ A n) →
        edist (z / ν (A n)) (s : ℝ≥0∞) ≤ ε :=
    ae_sandwich (hξ := hξ.isPoissonProcess) (ν := ν) (A := A)
      (fun n ↦ (hA n).nullMeasurableSet) hfin hg
  have hrestrict' : ∀ᵐ ω' ∂P',
      (ξ ω').restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (L r (π ω'))} ×ˢ Set.univ) =
        (X (π ω')).excursionPointMeasure a (fun t ↦ L t (π ω')) := by
    filter_upwards [hξ.ae_restrict_eq] with ω' hω'
    simpa only [terminalValue] using hω'
  have hL0' : ∀ᵐ ω' ∂P', L 0 (π ω') = 0 :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_zero
  have hLmono' : ∀ᵐ ω' ∂P', Monotone fun t ↦ L t (π ω') :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_monotone
  have hLcont' : ∀ᵐ ω' ∂P', Continuous fun t ↦ L t (π ω') :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_continuous
  have hLsupp' : ∀ᵐ ω' ∂P', (pathMeasure fun t ↦ L t (π ω')).support =
      closure ((X (π ω')).timesAt a) :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_support_eq
  -- The good event upstairs, over all integers and all rational test levels.
  have hgood : ∀ᵐ ω' ∂P', ∀ N : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
      ∀ t : Set.Iic (N : ℝ≥0),
        edist (((X (π ω')).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) (π ω'))) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    filter_upwards [hsand, hrestrict', hL0', hLmono', hLcont', hLsupp']
      with ω' hω'sand hω'restrict hω'0 hω'mono hω'cont hω'supp
    intro N k
    have hεk_pos : 0 < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_pos]
      exact ENNReal.natCast_ne_top (k + 1)
    have hN := hω'sand (L (N : ℝ≥0) (π ω')).toNNReal (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) hεk_pos
    filter_upwards [hN] with n hn
    intro t
    let t0 : ℝ≥0 := (t : ℝ≥0)
    have htN : t0 ≤ (N : ℝ≥0) := t.2
    let s : ℝ≥0 := (L t0 (π ω')).toNNReal
    have hs_le_R : s ≤ (L (N : ℝ≥0) (π ω')).toNNReal :=
      Real.toNNReal_le_toNNReal (hω'mono htN)
    let z : ℝ≥0∞ := ((X (π ω')).excursionCount a t0 (A n) : ℝ≥0∞)
    have hbounds := ClockSupport.count_bounds (a := a) (x := X (π ω'))
      (l := fun r ↦ L r (π ω')) (μ := ξ ω')
      hω'0 hω'mono hω'cont hω'supp hω'restrict t0 (A n)
    have hlo : ξ ω' (Set.Iio s ×ˢ A n) ≤ z := hbounds.1
    have hhi : z ≤ ξ ω' (Set.Iic s ×ˢ A n) := hbounds.2
    have hdist := hn s hs_le_R z hlo hhi
    have hnonneg : 0 ≤ L t0 (π ω') := by
      have h0le : L 0 (π ω') ≤ L t0 (π ω') := hω'mono (by simp : (0 : ℝ≥0) ≤ t0)
      rwa [hω'0] at h0le
    have hs_eq : (s : ℝ≥0∞) = ENNReal.ofReal (L t0 (π ω')) := by
      have hcoe : ((s : ℝ) = L t0 (π ω')) := Real.coe_toNNReal _ hnonneg
      calc
        (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ = ENNReal.ofReal (L t0 (π ω')) := by rw [hcoe]
    rwa [hs_eq] at hdist
  -- The corresponding downstairs event.
  let εk : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  let Q_int : Set Ω := {ω | ∀ N : ℕ, ∀ k : ℕ, ∀ᶠ n in atTop,
    (⨆ t : Set.Iic (N : ℝ≥0),
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) ≤ εk k}
  have hQ_ae' : ∀ᵐ ω' ∂P', π ω' ∈ Q_int := by
    filter_upwards [hgood] with ω' hω'
    intro N k
    filter_upwards [hω' N k] with n hn
    exact iSup_le_iff.mpr hn
  have hQ_compl_null : NullMeasurableSet Q_intᶜ P := by
    have hset : Q_intᶜ = ⋃ N : ℕ, ⋃ k : ℕ,
        {ω | ∃ᶠ n in atTop, εk k < (⨆ t : Set.Iic (N : ℝ≥0),
          edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
            (ENNReal.ofReal (L (t : ℝ≥0) ω)))} := by
      ext ω
      constructor
      · intro hω
        simp only [Set.mem_compl_iff, Q_int, Set.mem_ofPred_eq, not_forall] at hω
        obtain ⟨N, k, hnot⟩ := hω
        refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        change ∃ᶠ n in atTop, εk k < _
        rw [Filter.not_eventually] at hnot
        exact hnot.mono (fun n hn ↦ not_le.mp hn)
      · intro hω hQ
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω
        obtain ⟨N, k, hfreq⟩ := hω
        change ∃ᶠ n in atTop, εk k < _ at hfreq
        have hnot : ¬ ∀ᶠ n in atTop, (⨆ t : Set.Iic (N : ℝ≥0),
            edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
              (ENNReal.ofReal (L (t : ℝ≥0) ω))) ≤ εk k := by
          rw [Filter.not_eventually]
          exact hfreq.mono (fun n hn ↦ not_le.mpr hn)
        exact hnot (hQ N k)
    rw [hset]
    refine NullMeasurableSet.iUnion fun N ↦ NullMeasurableSet.iUnion fun k ↦ ?_
    have hfreq : {ω | ∃ᶠ n in atTop, εk k < (⨆ t : Set.Iic (N : ℝ≥0),
          edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
            (ENNReal.ofReal (L (t : ℝ≥0) ω)))} =
        ⋂ N0 : ℕ, ⋃ n : ℕ, ⋃ (_ : N0 ≤ n),
          {ω | εk k < (⨆ t : Set.Iic (N : ℝ≥0),
            edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
              (ENNReal.ofReal (L (t : ℝ≥0) ω)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Filter.frequently_atTop]
      constructor
      · intro h N0
        obtain ⟨n, hn, hlt⟩ := h N0
        exact ⟨n, hn, hlt⟩
      · intro h N0
        obtain ⟨n, hn, hlt⟩ := h N0
        exact ⟨n, hn, hlt⟩
    rw [hfreq]
    refine NullMeasurableSet.iInter fun N0 ↦ NullMeasurableSet.iUnion fun n ↦
      NullMeasurableSet.iUnion fun _ ↦ ?_
    have hAE : AEMeasurable (fun ω ↦ ⨆ t : Set.Iic (N : ℝ≥0),
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω))) P :=
      aemeasurable_supErr_of_measurable hP hX hL hA n (N : ℝ≥0)
    exact hAE.nullMeasurableSet_preimage measurableSet_Ioi
  have hP'Q : P' (π ⁻¹' Q_intᶜ) = 0 := by
    have h := MeasureTheory.ae_iff.mp hQ_ae'
    have hset : π ⁻¹' Q_intᶜ = {ω' : Ω' | ¬ (π ω' ∈ Q_int)} := by
      ext ω'
      simp
    rw [hset]
    exact h
  have hP_Qcompl : P Q_intᶜ = 0 := by
    rw [← hξ.measurePreserving.measure_preimage hQ_compl_null]
    exact hP'Q
  have hQ_ae : ∀ᵐ ω ∂P, ω ∈ Q_int := by
    rw [MeasureTheory.ae_iff]
    exact hP_Qcompl
  filter_upwards [hQ_ae] with ω hω
  intro N
  exact tendsto_nhds_zero_of_nat_inv (fun k ↦ hω N k)

/-- Almost sure uniform convergence of the supremum error on every `[0, u]`, for a Borel family
of sets with mass growing at least quadratically. -/
private lemma ae_tendsto_supErr_of_measurable
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0}
    {L : ℝ≥0 → Ω → ℝ}
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)} (hA : ∀ n, MeasurableSet (A n))
    (hfin : ∀ n, ν (A n) ≠ ∞)
    (hg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (A n)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, Tendsto (fun n ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_supErr_int_of_measurable hX hL hA hfin hg] with ω hω
  intro u
  obtain ⟨N, hN⟩ := exists_nat_ge u
  have hsup_le : ∀ n, (⨆ t : Set.Iic u,
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω))) ≤
      (⨆ t : Set.Iic (N : ℝ≥0),
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω))) := by
    intro n
    refine iSup_le fun t ↦ ?_
    exact le_iSup (fun t' : Set.Iic (N : ℝ≥0) ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t' : ℝ≥0) ω))) ⟨(t : ℝ≥0), t.2.trans hN⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω N)
    (fun n ↦ bot_le) (fun n ↦ hsup_le n)

/-- Helper lemma for Proposition 29.12 (ii): if the masses of sets of excursions grow at least
quadratically, then the normalized completed excursion counts converge to the local time uniformly
on every `[0, u]`, almost surely and simultaneously for all `u`. -/
theorem SparseCounts.ae_sparse
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0}
    {L : ℝ≥0 → Ω → ℝ}
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hfin : ∀ n, ν (A n) ≠ ∞)
    (hg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (A n)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, Tendsto (fun n ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) atTop (𝓝 0) := by
  classical
  choose B hBsub hBmeas hBeq using fun n ↦ (hA n).exists_measurable_subset_ae_eq
  choose C hCsup hCmeas hCeq using fun n ↦ (hA n).exists_measurable_superset_ae_eq
  have hBmass : ∀ n, ν (B n) = ν (A n) := fun n ↦ measure_congr (hBeq n)
  have hCmass : ∀ n, ν (C n) = ν (A n) := fun n ↦ measure_congr (hCeq n)
  have hBfin : ∀ n, ν (B n) ≠ ∞ := fun n ↦ by rw [hBmass n]; exact hfin n
  have hCfin : ∀ n, ν (C n) ≠ ∞ := fun n ↦ by rw [hCmass n]; exact hfin n
  have hBg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (B n) := by
    filter_upwards [hg] with n hn
    rwa [hBmass n]
  have hCg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (C n) := by
    filter_upwards [hg] with n hn
    rwa [hCmass n]
  have hB := ae_tendsto_supErr_of_measurable hX hL hBmeas hBfin hBg
  have hC := ae_tendsto_supErr_of_measurable hX hL hCmeas hCfin hCg
  filter_upwards [hB, hC] with ω hωB hωC
  intro u
  let UB : ℕ → ℝ≥0∞ := fun n ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (B n) : ℝ≥0∞) / ν (B n))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  let UC : ℕ → ℝ≥0∞ := fun n ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (C n) : ℝ≥0∞) / ν (C n))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  let UA : ℕ → ℝ≥0∞ := fun n ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  have hmax : Tendsto (fun n ↦ max (UB n) (UC n)) atTop (𝓝 0) := by
    simpa using Tendsto.max (hωB u) (hωC u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
    (fun n ↦ bot_le) ?_
  intro n
  refine iSup_le fun t ↦ ?_
  have hcntB : ((X ω).excursionCount a (t : ℝ≥0) (B n) : ℝ≥0∞) ≤
      ((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) := by
    apply ENat.toENNReal_mono
    unfold CadlagPath.excursionCount
    apply Set.encard_mono
    intro s hs
    exact ⟨hs.1, hs.2.1, hBsub n hs.2.2⟩
  have hcntC : ((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) ≤
      ((X ω).excursionCount a (t : ℝ≥0) (C n) : ℝ≥0∞) := by
    apply ENat.toENNReal_mono
    unfold CadlagPath.excursionCount
    apply Set.encard_mono
    intro s hs
    exact ⟨hs.1, hs.2.1, hCsup n hs.2.2⟩
  have hBdiv : ((X ω).excursionCount a (t : ℝ≥0) (B n) : ℝ≥0∞) / ν (B n) ≤
      ((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n) := by
    rw [hBmass n]
    exact ENNReal.div_le_div_right hcntB _
  have hCdiv : ((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n) ≤
      ((X ω).excursionCount a (t : ℝ≥0) (C n) : ℝ≥0∞) / ν (C n) := by
    rw [hCmass n]
    exact ENNReal.div_le_div_right hcntC _
  have hbracket : edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
      (ENNReal.ofReal (L (t : ℝ≥0) ω)) ≤
      max (edist (((X ω).excursionCount a (t : ℝ≥0) (B n) : ℝ≥0∞) / ν (B n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω)))
        (edist (((X ω).excursionCount a (t : ℝ≥0) (C n) : ℝ≥0∞) / ν (C n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω))) :=
    edist_le_max_of_le_le (y := ENNReal.ofReal (L (t : ℝ≥0) ω)) hBdiv hCdiv
  refine hbracket.trans (max_le ?_ ?_)
  · exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) (B n) : ℝ≥0∞) / ν (B n))
        (ENNReal.ofReal (L (t' : ℝ≥0) ω))) t).trans (le_max_left _ _)
  · exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) (C n) : ℝ≥0∞) / ν (C n))
        (ENNReal.ofReal (L (t' : ℝ≥0) ω))) t).trans (le_max_right _ _)

/-- For nested sets `B ⊆ A ⊆ C` of equal `ν`-mass, the supremum error for `A` is bounded by the
maximum of the errors for `B` and `C`. -/
private lemma supErr_le_max_of_subset
    {Ω : Type u} {S : Type v} [TopologicalSpace S] [MeasurableSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)}
    {L : ℝ≥0 → Ω → ℝ}
    {B A C : Set (CadlagPath S)} (hBA : B ⊆ A) (hAC : A ⊆ C)
    (hBmass : ν B = ν A) (hCmass : ν C = ν A)
    (ω : Ω) (u : ℝ≥0) :
    (⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) A : ℝ≥0∞) / ν A)
        (ENNReal.ofReal (L (t : ℝ≥0) ω))) ≤
      max (⨆ t : Set.Iic u,
        edist (((X ω).excursionCount a (t : ℝ≥0) B : ℝ≥0∞) / ν B)
          (ENNReal.ofReal (L (t : ℝ≥0) ω)))
        (⨆ t : Set.Iic u,
          edist (((X ω).excursionCount a (t : ℝ≥0) C : ℝ≥0∞) / ν C)
            (ENNReal.ofReal (L (t : ℝ≥0) ω))) := by
  refine iSup_le fun t ↦ ?_
  have hcntB : ((X ω).excursionCount a (t : ℝ≥0) B : ℝ≥0∞) ≤
      ((X ω).excursionCount a (t : ℝ≥0) A : ℝ≥0∞) := by
    apply ENat.toENNReal_mono
    unfold CadlagPath.excursionCount
    apply Set.encard_mono
    intro s hs
    exact ⟨hs.1, hs.2.1, hBA hs.2.2⟩
  have hcntC : ((X ω).excursionCount a (t : ℝ≥0) A : ℝ≥0∞) ≤
      ((X ω).excursionCount a (t : ℝ≥0) C : ℝ≥0∞) := by
    apply ENat.toENNReal_mono
    unfold CadlagPath.excursionCount
    apply Set.encard_mono
    intro s hs
    exact ⟨hs.1, hs.2.1, hAC hs.2.2⟩
  have hBdiv : ((X ω).excursionCount a (t : ℝ≥0) B : ℝ≥0∞) / ν B ≤
      ((X ω).excursionCount a (t : ℝ≥0) A : ℝ≥0∞) / ν A := by
    rw [hBmass]
    exact ENNReal.div_le_div_right hcntB _
  have hCdiv : ((X ω).excursionCount a (t : ℝ≥0) A : ℝ≥0∞) / ν A ≤
      ((X ω).excursionCount a (t : ℝ≥0) C : ℝ≥0∞) / ν C := by
    rw [hCmass]
    exact ENNReal.div_le_div_right hcntC _
  have hbracket := edist_le_max_of_le_le (y := ENNReal.ofReal (L (t : ℝ≥0) ω)) hBdiv hCdiv
  refine hbracket.trans (max_le ?_ ?_)
  · exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) B : ℝ≥0∞) / ν B)
        (ENNReal.ofReal (L (t' : ℝ≥0) ω))) t).trans (le_max_left _ _)
  · exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((X ω).excursionCount a (t' : ℝ≥0) C : ℝ≥0∞) / ν C)
        (ENNReal.ofReal (L (t' : ℝ≥0) ω))) t).trans (le_max_right _ _)

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
  {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Proposition 29.12 (i): let `L` be an excursion local time normalized by `ν`,
and let `A_0, A_1, …` be sets of excursions with finite measures `ν A_n → ∞`. Then
`sup_{t ≤ u} |η_t A_n / ν A_n - L_t| → 0` in probability, for every `u`. The sets need only be
measurable for the completion of `ν`, so that the sets `D_h` are allowed. That such sets exist
forces `ν` to be infinite. The distance and the supremum are in `[0, ∞]`. -/
theorem tendstoInMeasure_excursionCount_div (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)}
    (hA : ∀ n, NullMeasurableSet (A n) ν) (hfin : ∀ n, ν (A n) ≠ ∞)
    (hlim : Tendsto (fun n ↦ ν (A n)) atTop (𝓝 ∞)) (u : ℝ≥0) :
    TendstoInMeasure P (fun n ω ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L t ω))) atTop fun _ ↦ 0 := by
  classical
  -- Recover that `P` is a probability measure from the extension.
  have hP : IsProbabilityMeasure P := by
    obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
    let _ : MeasurableSpace Ω' := m'
    let _ : IsProbabilityMeasure P' :=
      Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
    rw [← hξ.measurePreserving.map_eq]
    infer_instance
  let _ : IsProbabilityMeasure P := hP
  unfold TendstoInMeasure
  simp_rw [ENNReal.edist_zero_right]
  intro ε hε
  by_contra hconv
  rw [ENNReal.tendsto_nhds_zero] at hconv
  have hconv' : ∃ δ : ℝ≥0∞, 0 < δ ∧ ¬ ∀ᶠ n in atTop,
      P {ω | ε ≤ (⨆ t : Set.Iic u,
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω)))} ≤ δ := by
    by_contra h
    apply hconv
    intro δ hδ
    by_contra hnot
    exact h ⟨δ, hδ, hnot⟩
  obtain ⟨δ, hδpos, hδnot⟩ := hconv'
  have hfreq : ∃ᶠ n in atTop,
      δ < P {ω | ε ≤ (⨆ t : Set.Iic u,
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω)))} := by
    rw [Filter.not_eventually] at hδnot
    exact hδnot.mono (fun n hn ↦ not_le.mp hn)
  have hlimk : ∀ k : ℕ, ∀ᶠ n in atTop, (k : ℝ≥0∞) ^ 2 ≤ ν (A n) := by
    intro k
    have hM : (k : ℝ≥0∞) ^ 2 < ∞ := by finiteness
    have hmem : Set.Ioi ((k : ℝ≥0∞) ^ 2) ∈ 𝓝 (∞ : ℝ≥0∞) :=
      isOpen_Ioi.mem_nhds hM
    filter_upwards [hlim.eventually hmem] with n hn
    exact hn.le
  have hfreqk : ∀ k : ℕ, ∃ᶠ n in atTop,
      δ < P {ω | ε ≤ (⨆ t : Set.Iic u,
        edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
          (ENNReal.ofReal (L (t : ℝ≥0) ω)))} ∧ (k : ℝ≥0∞) ^ 2 ≤ ν (A n) :=
    fun k ↦ hfreq.and_eventually (hlimk k)
  obtain ⟨m, _hm_strict, hm_prop⟩ := Filter.extraction_forall_of_frequently hfreqk
  let A' : ℕ → Set (CadlagPath S) := fun k ↦ A (m k)
  have hA' : ∀ k, NullMeasurableSet (A' k) ν := fun k ↦ hA (m k)
  have hfin' : ∀ k, ν (A' k) ≠ ∞ := fun k ↦ hfin (m k)
  have hm_bad : ∀ k : ℕ, δ < P {ω | ε ≤ (⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A' k) : ℝ≥0∞) / ν (A' k))
        (ENNReal.ofReal (L (t : ℝ≥0) ω)))} := fun k ↦ (hm_prop k).1
  have hm_mass : ∀ k : ℕ, ((k : ℕ) : ℝ≥0∞) ^ 2 ≤ ν (A' k) := fun k ↦ (hm_prop k).2
  -- Borel brackets of the subsequence.
  choose B hBsub hBmeas hBeq using fun k ↦ (hA' k).exists_measurable_subset_ae_eq
  choose C hCsup hCmeas hCeq using fun k ↦ (hA' k).exists_measurable_superset_ae_eq
  have hBmass : ∀ k : ℕ, ν (B k) = ν (A' k) := fun k ↦ measure_congr (hBeq k)
  have hCmass : ∀ k : ℕ, ν (C k) = ν (A' k) := fun k ↦ measure_congr (hCeq k)
  have hBfin : ∀ k : ℕ, ν (B k) ≠ ∞ := fun k ↦ by rw [hBmass k]; exact hfin' k
  have hCfin : ∀ k : ℕ, ν (C k) ≠ ∞ := fun k ↦ by rw [hCmass k]; exact hfin' k
  have hBg : ∀ᶠ (k : ℕ) in atTop, ((k : ℕ) : ℝ≥0∞) ^ 2 ≤ ν (B k) := by
    filter_upwards [Filter.Eventually.of_forall hm_mass] with k hk
    rwa [hBmass k]
  have hCg : ∀ᶠ (k : ℕ) in atTop, ((k : ℕ) : ℝ≥0∞) ^ 2 ≤ ν (C k) := by
    filter_upwards [Filter.Eventually.of_forall hm_mass] with k hk
    rwa [hCmass k]
  have hBconv := ae_tendsto_supErr_of_measurable hX hL hBmeas hBfin hBg
  have hCconv := ae_tendsto_supErr_of_measurable hX hL hCmeas hCfin hCg
  let UB : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (B k) : ℝ≥0∞) / ν (B k))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  let UC : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (C k) : ℝ≥0∞) / ν (C k))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  let UA : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ t : Set.Iic u,
    edist (((X ω).excursionCount a (t : ℝ≥0) (A' k) : ℝ≥0∞) / ν (A' k))
      (ENNReal.ofReal (L (t : ℝ≥0) ω))
  have hUA_le : ∀ k ω, UA k ω ≤ max (UB k ω) (UC k ω) := fun k ω ↦
    supErr_le_max_of_subset (hBsub k) (hCsup k) (hBmass k) (hCmass k) ω u
  have hBC : ∀ᵐ ω ∂P, Tendsto (fun k ↦ max (UB k ω) (UC k ω)) atTop (𝓝 0) := by
    filter_upwards [hBconv, hCconv] with ω hωB hωC
    simpa [UB, UC] using Tendsto.max (hωB u) (hωC u)
  let EB : ℕ → Set Ω := fun k ↦ {ω | ε ≤ UB k ω}
  let EC : ℕ → Set Ω := fun k ↦ {ω | ε ≤ UC k ω}
  let U : ℕ → Set Ω := fun N ↦ {ω | ∃ k : ℕ, N ≤ k ∧ ω ∈ EB k ∪ EC k}
  have hEB_null : ∀ k, NullMeasurableSet (EB k) P := by
    intro k
    have hAE := aemeasurable_supErr_of_measurable hP hX hL hBmeas k u
    have hset : EB k = (UB k) ⁻¹' Set.Ici ε := rfl
    rw [hset]
    exact hAE.nullMeasurableSet_preimage (measurableSet_le measurable_const measurable_id)
  have hEC_null : ∀ k, NullMeasurableSet (EC k) P := by
    intro k
    have hAE := aemeasurable_supErr_of_measurable hP hX hL hCmeas k u
    have hset : EC k = (UC k) ⁻¹' Set.Ici ε := rfl
    rw [hset]
    exact hAE.nullMeasurableSet_preimage (measurableSet_le measurable_const measurable_id)
  have hU_null : ∀ N, NullMeasurableSet (U N) P := by
    intro N
    have hset : U N = ⋃ k : ℕ, ⋃ (_ : N ≤ k), (EB k ∪ EC k) := by
      ext ω
      simp [U]
    rw [hset]
    exact NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦
      (hEB_null k).union (hEC_null k)
  have hU_anti : Antitone U := by
    intro N₁ N₂ h12 ω hω
    obtain ⟨k, hk, hmem⟩ := hω
    exact ⟨k, h12.trans hk, hmem⟩
  have hU_fin : ∃ N, P (U N) ≠ ∞ := by
    refine ⟨0, ?_⟩
    have hle : P (U 0) ≤ P Set.univ := measure_mono (Set.subset_univ (U 0))
    rw [hP.measure_univ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hU_inter_zero : P (⋂ N, U N) = 0 := by
    have hsub : (⋂ N, U N) ⊆
        {ω | ¬ Tendsto (fun k ↦ max (UB k ω) (UC k ω)) atTop (𝓝 0)} := by
      intro ω hω hTend
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (eventually_lt_of_tendsto_nhds_zero hTend hε)
      have hmem : ω ∈ U N := Set.mem_iInter.mp hω N
      obtain ⟨k, hkN, hmemk⟩ := hmem
      have hlt : max (UB k ω) (UC k ω) < ε := hN k hkN
      rcases hmemk with hB | hC
      · have hle : ε ≤ UB k ω := hB
        exact (not_lt_of_ge (hle.trans (le_max_left _ _))) hlt
      · have hle : ε ≤ UC k ω := hC
        exact (not_lt_of_ge (hle.trans (le_max_right _ _))) hlt
    exact measure_mono_null hsub (MeasureTheory.ae_iff.mp hBC)
  have hU_tend : Tendsto (fun N ↦ P (U N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hU_null hU_anti hU_fin
    have h' : Tendsto (fun N ↦ P (U N)) atTop (𝓝 (P (⋂ N, U N))) := h
    rwa [hU_inter_zero] at h' 
  have hδ_le_U : ∀ N, δ < P (U N) := by
    intro N
    have hsub1 : {ω | ε ≤ UA N ω} ⊆ EB N ∪ EC N := by
      intro ω hω
      have hle : ε ≤ max (UB N ω) (UC N ω) := hω.trans (hUA_le N ω)
      rw [le_max_iff] at hle
      exact hle
    have hsub2 : EB N ∪ EC N ⊆ U N := by
      intro ω hω
      exact ⟨N, le_rfl, hω⟩
    exact lt_of_lt_of_le ((hm_bad N).trans_le (measure_mono hsub1)) (measure_mono hsub2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_lt_of_tendsto_nhds_zero hU_tend hδpos)
  exact lt_asymm (hδ_le_U N) (hN N le_rfl)

end Kallenberg.Internal.LocalTime
