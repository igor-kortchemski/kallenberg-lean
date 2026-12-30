/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-! # Auxiliary results: Interpolation with small logarithmic distortion

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`.

On a time axis whose metric is additive along the order, a map that moves the points of a finite
separated set very little, and fixes the endpoints, extends to an increasing bijection that is
uniformly close to the identity and whose slopes are close to `1`. -/

@[expose] public section

open scoped NNReal

namespace Kallenberg.Internal.FunctionalConvergence.ClockFit

/-- A time axis: the distance to the least element is additive along the order, and the axis has a
greatest element or is unbounded. The examples are the half-line, see `ClockFit.axis_nnreal`, and
the unit interval, see `ClockFit.axis_unitInterval`. -/
def Axis (T : Type) [MetricSpace T] [LinearOrder T] [OrderBot T] : Prop :=
  (∀ s t : T, s ≤ t → dist t ⊥ = dist s ⊥ + dist s t) ∧ ((∃ t : T, IsTop t) ∨ ∀ R : ℝ, ∃ t : T, R < dist t ⊥)

/-- A time change `φ` with small distortion: `φ` moves no point by more than `e`, and it multiplies
the distances by factors between `exp (-e)` and `exp e`. -/
def Good {T : Type} [MetricSpace T] [LinearOrder T] (e : ℝ) (φ : T ≃o T) : Prop :=
  (∀ t, dist (φ t) t ≤ e) ∧ ∀ s t, Real.exp (-e) * dist s t ≤ dist (φ s) (φ t) ∧ dist (φ s) (φ t) ≤ Real.exp e * dist s t

private lemma Axis.dist_eq {T : Type} [MetricSpace T] [LinearOrder T] [OrderBot T] (a : Axis T) (s t : T) :
    dist s t = |dist s ⊥ - dist t ⊥| := by
  rcases le_total s t with h | h
  · rw [a.1 s t h, sub_add_cancel_left, abs_neg, abs_of_nonneg dist_nonneg]
  · rw [a.1 t s h, add_sub_cancel_left, abs_of_nonneg dist_nonneg, dist_comm]

private lemma Axis.strictMono {T : Type} [MetricSpace T] [LinearOrder T] [OrderBot T] (a : Axis T) :
    StrictMono fun t : T ↦ dist t ⊥ := fun s t h ↦ by
  have := a.1 s t h.le
  have := dist_pos.2 h.ne
  dsimp only
  linarith

/-- Let `a : Axis T`. If `c : T → ℝ` is bounded, has Lipschitz constant less than `1`, and vanishes
at `⊥` and at the top element if one exists, then there is an increasing bijection `φ` with
`dist (φ t) ⊥ = dist t ⊥ + c t` for every `t`. -/
private lemma Axis.exists_orderIso {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T]
    [DenselyOrdered T] (a : Axis T) {k : ℝ≥0} (hk : (k : ℝ) < 1) {δ : ℝ} {c : T → ℝ} (hc : LipschitzWith k c) (hδ : ∀ t, |c t| ≤ δ)
    (h0 : c ⊥ = 0) (h1 : ∀ t, IsTop t → c t = 0) : ∃ φ : T ≃o T, ∀ t, dist (φ t) ⊥ = dist t ⊥ + c t := by
  have hp : Continuous fun t : T ↦ dist t ⊥ := by fun_prop
  have hq : Continuous fun t : T ↦ dist t ⊥ + c t := hp.add hc.continuous
  have hmono : StrictMono fun t : T ↦ dist t ⊥ + c t := fun s t h ↦ by
    have h2 := a.1 s t h.le
    have h3 : 0 < dist s t := dist_pos.2 h.ne
    have h4 := hc.dist_le_mul s t
    rw [Real.dist_eq] at h4
    have h5 := (abs_le.1 h4).2
    have h6 : (k : ℝ) * dist s t < 1 * dist s t := mul_lt_mul_of_pos_right hk h3
    dsimp only
    linarith
  have hr : ∀ t, ∃ s, dist s ⊥ = dist t ⊥ + c t := fun t ↦ by
    refine mem_range_of_exists_le_of_exists_ge hp ⟨⊥, ?_⟩ ?_
    · have := hmono.monotone (bot_le : ⊥ ≤ t)
      simpa [h0] using this
    · rcases a.2 with ⟨m, hm⟩ | hu
      · refine ⟨m, ?_⟩
        have := hmono.monotone (hm t)
        simpa [h1 m hm] using this
      · obtain ⟨b, hb⟩ := hu (dist t ⊥ + c t)
        exact ⟨b, hb.le⟩
  have hs : ∀ t : T, ∃ s, dist s ⊥ + c s = dist t ⊥ := fun t ↦ by
    refine mem_range_of_exists_le_of_exists_ge hq ⟨⊥, ?_⟩ ?_
    · rw [h0, dist_self, add_zero]
      exact dist_nonneg
    rcases a.2 with ⟨m, hm⟩ | hu
    · refine ⟨m, ?_⟩
      have := a.strictMono.monotone (hm t)
      simpa [h1 m hm] using this
    · obtain ⟨b, hb⟩ := hu (dist t ⊥ + δ)
      have := (abs_le.1 (hδ b)).1
      exact ⟨b, by linarith⟩
  choose f hf using hr
  choose g hg using hs
  have hfm : StrictMono f := fun s t h ↦ a.strictMono.lt_iff_lt.1 (by simpa only [hf] using hmono h)
  exact ⟨hfm.orderIsoOfRightInverse f g fun t ↦ a.strictMono.injective ((hf _).trans (hg t)), hf⟩

/-- Interpolation with small logarithmic distortion: for `e > 0` and `h > 0` there is `δ > 0` such
that every map `g` that moves the points of a finite set `C` by at most `δ` agrees on `C` with a
time change of distortion at most `e`, provided that the points of `C` are at mutual distances at
least `h`, and that `C` contains the endpoints and `g` fixes them. The number `δ` depends on neither
`C` nor `g`. -/
theorem exists_orderIso_good {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T] [DenselyOrdered T]
    (a : Axis T) {e h : ℝ} (he : 0 < e) (hh : 0 < h) :
    ∃ δ > 0, ∀ (C : Finset T) (g : T → T), ⊥ ∈ C → g ⊥ = ⊥ → (∀ t, IsTop t → t ∈ C ∧ g t = t) →
      (∀ s ∈ C, ∀ t ∈ C, s ≠ t → h ≤ dist s t) → (∀ s ∈ C, dist (g s) s ≤ δ) → ∃ φ : T ≃o T, Good e φ ∧ ∀ s ∈ C, φ s = g s := by
  have hm : 0 < min (1 - Real.exp (-e)) (Real.exp e - 1) :=
    lt_min (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 he))) (sub_pos.2 (Real.one_lt_exp_iff.2 he))
  obtain ⟨r, hr0, hr⟩ := exists_between hm
  lift r to ℝ≥0 using hr0.le with k
  have hk1 : Real.exp (-e) ≤ 1 - k := by linarith [hr.trans_le (min_le_left _ _)]
  have hk2 : 1 + k ≤ Real.exp e := by linarith [hr.trans_le (min_le_right _ _)]
  have hk : (k : ℝ) < 1 := by linarith [Real.exp_pos (-e)]
  have hδ : 0 < min e (k * h / 2) := lt_min he (by positivity)
  refine ⟨min e (k * h / 2), hδ, fun C g hbot hg0 htop hsep hg ↦ ?_⟩
  set δ := min e (k * h / 2) with hδdef
  have hδe : δ ≤ e := min_le_left _ _
  have hδk : 2 * δ ≤ k * h := by linarith [min_le_right e (k * h / 2)]
  have hu : ∀ s ∈ C, |dist (g s) ⊥ - dist s ⊥| ≤ δ := fun s hs ↦ by
    rw [← a.dist_eq]
    exact hg s hs
  have hL : LipschitzOnWith k (fun s ↦ dist (g s) ⊥ - dist s ⊥) (C : Set T) := by
    refine lipschitzOnWith_iff_dist_le_mul.2 fun s hs t ht ↦ ?_
    rcases eq_or_ne s t with rfl | hst
    · simp
    · have h1 := hu s hs
      have h2 := hu t ht
      have h3 : (k : ℝ) * h ≤ k * dist s t := mul_le_mul_of_nonneg_left (hsep s hs t ht hst) k.2
      rw [Real.dist_eq]
      refine (abs_sub _ _).trans ?_
      linarith
  obtain ⟨F, hF, hFC⟩ := hL.extend_real
  have hc : LipschitzWith k fun t ↦ max (min (F t) δ) (-δ) := (hF.min_const δ).max_const (-δ)
  have hcC : ∀ s ∈ C, max (min (F s) δ) (-δ) = dist (g s) ⊥ - dist s ⊥ := fun s hs ↦ by
    have h1 := abs_le.1 (hu s hs)
    rw [← hFC hs, min_eq_left h1.2, max_eq_left h1.1]
  have hcδ : ∀ t, |max (min (F t) δ) (-δ)| ≤ δ := fun t ↦
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  obtain ⟨φ, hφ⟩ := a.exists_orderIso hk hc hcδ (by rw [hcC ⊥ hbot, hg0, sub_self])
    fun t ht ↦ by rw [hcC t (htop t ht).1, (htop t ht).2, sub_self]
  refine ⟨φ, ⟨fun t ↦ ?_, fun s t ↦ ?_⟩, fun s hs ↦ a.strictMono.injective ?_⟩
  · rw [a.dist_eq, hφ, add_sub_cancel_left]
    exact (hcδ t).trans hδe
  · have h1 := hc.dist_le_mul s t
    rw [Real.dist_eq] at h1
    have h2 : dist (φ s) (φ t) =
        |(dist s ⊥ - dist t ⊥) + (max (min (F s) δ) (-δ) - max (min (F t) δ) (-δ))| := by
      rw [a.dist_eq, hφ, hφ]
      congr 1
      ring
    have h3 := abs_add_le (dist s ⊥ - dist t ⊥) (max (min (F s) δ) (-δ) - max (min (F t) δ) (-δ))
    have h4 := abs_sub_abs_le_abs_add (dist s ⊥ - dist t ⊥) (max (min (F s) δ) (-δ) - max (min (F t) δ) (-δ))
    rw [← h2, ← a.dist_eq] at h3 h4
    have h5 := mul_le_mul_of_nonneg_right hk1 (dist_nonneg (x := s) (y := t))
    have h6 := mul_le_mul_of_nonneg_right hk2 (dist_nonneg (x := s) (y := t))
    constructor <;> linarith
  · simp only [hφ, hcC s hs, add_sub_cancel]

/-- The half-line is a time axis. -/
theorem axis_nnreal : Axis ℝ≥0 := by
  refine ⟨fun s t h ↦ ?_, .inr fun R ↦ ⟨Real.nnabs R + 1, ?_⟩⟩
  · have h' : (s : ℝ) ≤ t := h
    simp only [NNReal.dist_eq, bot_eq_zero', NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h')]
    ring
  · rw [bot_eq_zero', NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_add, Real.coe_nnabs, NNReal.coe_one]
    linarith [le_abs_self R]

/-- The unit interval is a time axis. -/
theorem axis_unitInterval : Axis unitInterval := by
  refine ⟨fun s t h ↦ ?_, .inl ⟨1, fun t ↦ t.2.2⟩⟩
  have h' : (s : ℝ) ≤ t := h
  have h0 : ((⊥ : unitInterval) : ℝ) = 0 := rfl
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, h0, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_nonneg t.2.1, abs_of_nonneg s.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h')]
  ring

end Kallenberg.Internal.FunctionalConvergence.ClockFit
