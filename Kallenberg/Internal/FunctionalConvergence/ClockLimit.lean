/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.ClockFit
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
-- `import all` for the private `Axis.dist_eq`, `Axis.strictMono`
import all Kallenberg.Internal.FunctionalConvergence.ClockFit

/-! # Auxiliary results: Limit of successive time changes

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.FunctionalConvergence.ClockLimit

/-- Successive time changes with geometrically decreasing distortion: if `φ n` moves no point by
more than `(1 / 2) ^ n` and distorts distances by factors between `exp (-(1 / 2) ^ n)` and
`exp ((1 / 2) ^ n)`, then their partial compositions converge uniformly to a time change `g`, and
every partial composition is within distance `2` of the identity. -/
theorem exists_orderIso_tendstoUniformly {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T] [DenselyOrdered T]
    [ProperSpace T] (a : Kallenberg.Internal.FunctionalConvergence.ClockFit.Axis T) (φ : ℕ → T ≃o T)
    (hφ : ∀ n, Kallenberg.Internal.FunctionalConvergence.ClockFit.Good ((1 / 2 : ℝ) ^ n) (φ n)) :
    ∃ (ψ : ℕ → T ≃o T) (g : T ≃o T), ψ 0 = OrderIso.refl T ∧ (∀ n, ψ (n + 1) = (ψ n).trans (φ n)) ∧
      (∀ n t, dist (ψ n t) t ≤ 2) ∧ TendstoUniformly (fun n t => ψ n t) g atTop := by
  classical
  let d : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let ψ : ℕ → T ≃o T := fun n => Nat.rec (OrderIso.refl T) (fun k ψk => ψk.trans (φ k)) n
  have hψ0 : ψ 0 = OrderIso.refl T := rfl
  have hψsucc : ∀ n, ψ (n + 1) = (ψ n).trans (φ n) := fun n => rfl
  have hd_succ : ∀ n, d (n + 1) = d n / 2 := by
    intro n
    simp [d, pow_succ]
    ring
  have hd_nonneg : ∀ n, 0 ≤ d n := by
    intro n
    simp [d]
  have hdisp : ∀ n t, dist (ψ n t) t ≤ 2 - 2 * d n := by
    intro n
    induction n with
    | zero =>
      intro t
      simp [hψ0, d]
    | succ n ih =>
      intro t
      have h1 : dist (ψ (n + 1) t) (ψ n t) ≤ d n := by
        rw [hψsucc n]
        simp only [OrderIso.trans_apply]
        exact (hφ n).1 (ψ n t)
      calc dist (ψ (n + 1) t) t
          ≤ dist (ψ (n + 1) t) (ψ n t) + dist (ψ n t) t := dist_triangle _ _ _
        _ ≤ d n + (2 - 2 * d n) := add_le_add h1 (ih t)
        _ = 2 - 2 * d (n + 1) := by rw [hd_succ n]; ring
  have hsec : ∀ n s t, Real.exp (-(2 - 2 * d n)) * dist s t ≤ dist (ψ n s) (ψ n t) ∧
      dist (ψ n s) (ψ n t) ≤ Real.exp (2 - 2 * d n) * dist s t := by
    intro n
    induction n with
    | zero =>
      intro s t
      simp [hψ0, d]
    | succ n ih =>
      intro s t
      have hgood := (hφ n).2 (ψ n s) (ψ n t)
      have hprev := ih s t
      have h1 : dist (ψ (n + 1) s) (ψ (n + 1) t) = dist (φ n (ψ n s)) (φ n (ψ n t)) := by
        rw [hψsucc n]
        simp only [OrderIso.trans_apply]
      constructor
      · calc Real.exp (-(2 - 2 * d (n + 1))) * dist s t
            = Real.exp (-d n + -(2 - 2 * d n)) * dist s t := by
                rw [hd_succ n]
                congr 2
                ring
          _ = Real.exp (-d n) * Real.exp (-(2 - 2 * d n)) * dist s t := by rw [Real.exp_add]
          _ = Real.exp (-d n) * (Real.exp (-(2 - 2 * d n)) * dist s t) := by ring
          _ ≤ Real.exp (-d n) * dist (ψ n s) (ψ n t) :=
                mul_le_mul_of_nonneg_left hprev.1 (Real.exp_pos _).le
          _ ≤ dist (ψ (n + 1) s) (ψ (n + 1) t) := by
                rw [h1]
                exact hgood.1
      · calc dist (ψ (n + 1) s) (ψ (n + 1) t)
            = dist (φ n (ψ n s)) (φ n (ψ n t)) := h1
          _ ≤ Real.exp (d n) * dist (ψ n s) (ψ n t) := hgood.2
          _ ≤ Real.exp (d n) * (Real.exp (2 - 2 * d n) * dist s t) :=
                mul_le_mul_of_nonneg_left hprev.2 (Real.exp_pos _).le
          _ = Real.exp (d n + (2 - 2 * d n)) * dist s t := by rw [Real.exp_add]; ring
          _ = Real.exp (2 - 2 * d (n + 1)) * dist s t := by
                rw [hd_succ n]
                congr 2
                ring
  have hgeom : ∀ t : T, ∀ n, dist (ψ n t) (ψ (n + 1) t) ≤ (1 : ℝ) * (1 / 2) ^ n := by
    intro t n
    rw [dist_comm, hψsucc n]
    simp only [OrderIso.trans_apply]
    simpa [d] using (hφ n).1 (ψ n t)
  have hcauchy : ∀ t : T, CauchySeq fun n => ψ n t := fun t =>
    cauchySeq_of_le_geometric (r := 1 / 2) (C := 1) (by norm_num) (hgeom t)
  have hlim : ∀ t : T, ∃ y : T, Tendsto (fun n => ψ n t) atTop (𝓝 y) := fun t =>
    cauchySeq_tendsto_of_complete (hcauchy t)
  choose gfun hgfun using hlim
  have hdist : ∀ n t, dist (ψ n t) (gfun t) ≤ 2 * d n := by
    intro n t
    have h := dist_le_of_le_geometric_of_tendsto (r := 1 / 2) (C := 1) (by norm_num) (hgeom t) (hgfun t) n
    have h' : (1 : ℝ) * (1 / 2) ^ n / (1 - 1 / 2) = 2 * d n := by
      simp [d]
      ring
    rwa [h'] at h
  have htu_gfun : TendstoUniformly (fun n t => ψ n t) gfun atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hd0 : Tendsto (fun n : ℕ => 2 * d n) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa [d] using h.const_mul 2
    filter_upwards [hd0.eventually_lt tendsto_const_nhds hε] with n hn
    intro x
    rw [dist_comm]
    exact lt_of_le_of_lt (hdist n x) hn
  have hg_cont : Continuous gfun := by
    refine TendstoUniformly.continuous htu_gfun ?_
    exact Filter.Frequently.of_forall fun n => (ψ n).continuous
  have hg_disp : ∀ t : T, dist (gfun t) t ≤ 2 := by
    intro t
    have hdist0 : dist (gfun t) (ψ 0 t) ≤ 2 * d 0 := by
      rw [dist_comm]
      exact hdist 0 t
    have hdisp0 : dist (ψ 0 t) t ≤ 2 - 2 * d 0 := hdisp 0 t
    calc dist (gfun t) t
        ≤ dist (gfun t) (ψ 0 t) + dist (ψ 0 t) t := dist_triangle _ _ _
      _ ≤ 2 * d 0 + (2 - 2 * d 0) := add_le_add hdist0 hdisp0
      _ = 2 := by ring
  have hsec_g : ∀ s t : T, Real.exp (-2) * dist s t ≤ dist (gfun s) (gfun t) := by
    intro s t
    have hd0 : Tendsto d atTop (𝓝 0) := by
      simpa [d] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have harg : Tendsto (fun n : ℕ => -(2 - 2 * d n)) atTop (𝓝 (-2)) := by
      have h : Tendsto (fun n : ℕ => 2 - 2 * d n) atTop (𝓝 2) := by
        have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub (hd0.const_mul 2)
        simpa using hsub
      simpa using h.neg
    have hexp : Tendsto (fun n : ℕ => Real.exp (-(2 - 2 * d n))) atTop (𝓝 (Real.exp (-2))) :=
      (Real.continuous_exp.tendsto (-2)).comp harg
    have hleft : Tendsto (fun n : ℕ => Real.exp (-(2 - 2 * d n)) * dist s t) atTop
        (𝓝 (Real.exp (-2) * dist s t)) := hexp.mul_const (dist s t)
    have hright : Tendsto (fun n : ℕ => dist (ψ n s) (ψ n t)) atTop (𝓝 (dist (gfun s) (gfun t))) :=
      (hgfun s).dist (hgfun t)
    exact le_of_tendsto_of_tendsto' hleft hright fun n => (hsec n s t).1
  have hmono : Monotone gfun := by
    intro s t hst
    exact le_of_tendsto_of_tendsto' (hgfun s) (hgfun t) fun n => (ψ n).le_iff_le.2 hst
  have hstrict : StrictMono gfun := by
    intro s t hst
    have hle : gfun s ≤ gfun t := hmono hst.le
    have hpos : 0 < dist (gfun s) (gfun t) :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos (-2)) (dist_pos.2 hst.ne)) (hsec_g s t)
    exact lt_of_le_of_ne hle (dist_pos.1 hpos)
  let c : T → ℝ := fun t => dist t ⊥
  have hcg_cont : Continuous fun t : T => c (gfun t) := hg_cont.dist continuous_const
  have hcoord_close : ∀ t : T, |c (gfun t) - c t| ≤ 2 := by
    intro t
    rw [← a.dist_eq (gfun t) t]
    exact hg_disp t
  have hbot : gfun ⊥ = ⊥ := by
    have hfix : ∀ n, ψ n ⊥ = ⊥ := fun n => (ψ n).map_bot
    have hlim_bot : Tendsto (fun n => ψ n ⊥) atTop (𝓝 (⊥ : T)) := by
      simp [hfix]
    exact tendsto_nhds_unique (hgfun ⊥) hlim_bot
  have hsurj : Function.Surjective gfun := by
    intro y
    have hq : ∃ q : T, c y ≤ c q ∧ c y ≤ c (gfun q) := by
      rcases a.2 with ⟨m, hm⟩ | hunb
      · have hfix : ∀ n, ψ n m = m := fun n => by
          apply le_antisymm (hm _)
          have h1 : (ψ n).symm m ≤ m := hm _
          have h2 : ψ n ((ψ n).symm m) ≤ ψ n m := (ψ n).monotone h1
          have h3 : m ≤ ψ n m := by simpa using h2
          exact h3
        have hlim_top : Tendsto (fun n => ψ n m) atTop (𝓝 m) := by
          simp [hfix]
        have hgm : gfun m = m := tendsto_nhds_unique (hgfun m) hlim_top
        have hcm : c y ≤ c m := a.strictMono.monotone (hm y)
        exact ⟨m, hcm, by simpa [hgm] using hcm⟩
      · obtain ⟨q, hq⟩ := hunb (c y + 2)
        have hge : c q - c (gfun q) ≤ 2 := by
          have h := (abs_le.1 (hcoord_close q)).1
          linarith
        exact ⟨q, by linarith, by linarith⟩
    obtain ⟨q, _, hqg⟩ := hq
    have hmem : c y ∈ Set.Icc (c (gfun ⊥)) (c (gfun q)) := by
      refine ⟨?_, hqg⟩
      simp [c, hbot]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (bot_le : (⊥ : T) ≤ q) hcg_cont.continuousOn hmem
    exact ⟨x, a.strictMono.injective hx⟩
  choose inv hinv using hsurj
  let g : T ≃o T := StrictMono.orderIsoOfRightInverse gfun hstrict inv hinv
  refine ⟨ψ, g, hψ0, hψsucc, ?_, ?_⟩
  · intro n t
    exact (hdisp n t).trans (by linarith [hd_nonneg n])
  · have hg_coe : (⇑g : T → T) = gfun := rfl
    rw [hg_coe]
    exact htu_gfun

end Kallenberg.Internal.FunctionalConvergence.ClockLimit
