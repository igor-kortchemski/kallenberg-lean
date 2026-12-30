/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Increments of a path with jumps along partitions

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-! ### Finiteness of large jumps of a càdlàg path -/

/-- For a càdlàg real path, any positive time has a left-neighbourhood where the path stays
within half a given jump size of its value at the left limit. -/
private lemma exists_left_near_of_jump {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {t b : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (hbt : b < t)
    (hjump : ε ≤ |pathJump x t|) :
    ∃ s : ℝ≥0, b < s ∧ s < t ∧ ε / 2 ≤ |x s - x t| := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  let l := Function.leftLim x t
  have hlim : Tendsto x (𝓝[<] t) (𝓝 l) := hx.tendsto_nhdsLT_leftLim t
  have hball : ∀ᶠ s in 𝓝[<] t, dist (x s) l < ε / 2 :=
    hlim.eventually (Metric.ball_mem_nhds l (half_pos hε))
  have hgt : ∀ᶠ s in 𝓝[<] t, b < s :=
    (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  obtain ⟨s, hball, hbgt, hst⟩ := (hball.and (hgt.and hlt)).exists
  refine ⟨s, hbgt, hst, ?_⟩
  have hdist : |x s - l| < ε / 2 := by simpa [Real.dist_eq] using hball
  have harg : (x s - l) - (x s - x t) = x t - l := by ring
  have htri : |x t - l| ≤ |x s - l| + |x s - x t| := by
    calc
      |x t - l| = |(x s - l) - (x s - x t)| := by rw [harg]
      _ ≤ |x s - l| + |x s - x t| := abs_sub _ _
  have hpath : |x t - l| = |pathJump x t| := rfl
  have : ε / 2 < |x s - x t| := by linarith
  exact le_of_lt this

/-- For a càdlàg real path, there are finitely many times `s ≤ t` with `ε ≤ |Δx_s|`. -/
private lemma finite_setOf_le_abs_pathJump {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) :
    {s : ℝ≥0 | s ≤ t ∧ ε ≤ |pathJump x s|}.Finite := by
  set S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ t ∧ ε ≤ |pathJump x s|} with hS
  by_contra hfin
  have hInf : S.Infinite := hfin
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hInf
  let u : ℕ → ℝ≥0 := fun n => (e n).1
  have hu_mem (n : ℕ) : u n ≤ t := (e n).2.1
  have hu_jump (n : ℕ) : ε ≤ |pathJump x (u n)| := (e n).2.2
  obtain ⟨a, haK, φ, hφ, hφtend⟩ := isCompact_Icc.tendsto_subseq
    (x := u) (fun n => ⟨bot_le, hu_mem n⟩)
  let v : ℕ → ℝ≥0 := fun n => u (φ n)
  have hv_tend : Tendsto v atTop (𝓝 a) := by
    simpa [v, Function.comp_def] using hφtend
  have hv_mem (n : ℕ) : v n ≤ t ∧ ε ≤ |pathJump x (v n)| := (e (φ n)).2
  have hv_inj : Function.Injective v := by
    intro m n hmn
    exact hφ.injective (e.injective (Subtype.ext hmn))
  have hnev : ∀ᶠ n in atTop, v n ≠ a := by
    have hsub : ({n : ℕ | v n = a}).Subsingleton := by
      intro m hm n hn
      exact hv_inj (hm.trans hn.symm)
    have hfin' : ({n : ℕ | v n = a}).Finite := hsub.finite
    obtain ⟨M, hM⟩ := hfin'.bddAbove
    filter_upwards [eventually_gt_atTop M] with n hn hvn
    have hle : n ≤ M := hM hvn
    exact not_lt_of_ge hle hn
  have ha0 : (0 : ℝ≥0) ≤ a := haK.1
  have hcontra_right (ψ : ℕ → ℕ) (hψmono : StrictMono ψ)
      (hψgt : ∀ n, a < v (ψ n)) : False := by
    let w : ℕ → ℝ≥0 := fun n => v (ψ n)
    have hw_tend : Tendsto w atTop (𝓝 a) := by
      simpa [w, Function.comp_def] using hv_tend.comp hψmono.tendsto_atTop
    have hw_gt (n : ℕ) : a < w n := hψgt n
    have hw_jump (n : ℕ) : ε ≤ |pathJump x (w n)| := (hv_mem (ψ n)).2
    choose s hs_bound hs_lt hs_abs using fun n => exists_left_near_of_jump hx hε
      (lt_of_le_of_lt ha0 (hw_gt n)) (hw_gt n) (hw_jump n)
    have hs_tend : Tendsto s atTop (𝓝 a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend
        (fun n => (hs_bound n).le) (fun n => (hs_lt n).le)
    have hw_mem : Tendsto w atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hw_tend, Filter.Eventually.of_forall hw_gt⟩
    have hs_mem : Tendsto s atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hs_tend, Filter.Eventually.of_forall hs_bound⟩
    have hxw : Tendsto (fun n => x (w n)) atTop (𝓝 (x a)) := by
      simpa [Function.comp_def] using (hx.isRightContinuous a).tendsto.comp hw_mem
    have hxs : Tendsto (fun n => x (s n)) atTop (𝓝 (x a)) := by
      simpa [Function.comp_def] using (hx.isRightContinuous a).tendsto.comp hs_mem
    have hdiff : Tendsto (fun n => x (s n) - x (w n)) atTop (𝓝 0) := by
      simpa using hxs.sub hxw
    have hdist : Tendsto (fun n => |x (s n) - x (w n)|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hdiff.norm
    obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (half_pos hε))).exists
    exact absurd hn (not_lt.mpr (hs_abs n))
  have hcontra_left (ψ : ℕ → ℕ) (hψmono : StrictMono ψ)
      (hψlt : ∀ n, v (ψ n) < a) : False := by
    let w : ℕ → ℝ≥0 := fun n => v (ψ n)
    have hw_tend : Tendsto w atTop (𝓝 a) := by
      simpa [w, Function.comp_def] using hv_tend.comp hψmono.tendsto_atTop
    have hw_lt (n : ℕ) : w n < a := hψlt n
    have hw_jump (n : ℕ) : ε ≤ |pathJump x (w n)| := (hv_mem (ψ n)).2
    have hw_pos (n : ℕ) : 0 < w n := by
      have hpe : 0 < |pathJump x (w n)| := lt_of_lt_of_le hε (hw_jump n)
      have hne : w n ≠ 0 := by
        intro h0
        rw [h0, Kallenberg.Internal.Compensator.pathJump_zero, abs_zero] at hpe
        exact lt_irrefl _ hpe
      exact pos_iff_ne_zero.mpr hne
    let b : ℕ → ℝ≥0 := fun n => w n * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have hb_lt (n : ℕ) : b n < w n := by
      have hfac : ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact lt_add_one (n : ℝ≥0)
      have := mul_lt_mul_of_pos_left hfac (hw_pos n)
      simpa [b] using this
    choose s hs_bound hs_lt hs_abs using fun n => exists_left_near_of_jump hx hε
      (hw_pos n) (hb_lt n) (hw_jump n)
    have hfac_tend : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) 1
    have hb_tend : Tendsto b atTop (𝓝 a) := by
      have := hw_tend.mul hfac_tend
      simpa [b] using this
    have hs_tend : Tendsto s atTop (𝓝 a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hb_tend hw_tend
        (fun n => (hs_bound n).le) (fun n => (hs_lt n).le)
    have hs_lt_a (n : ℕ) : s n < a := lt_trans (hs_lt n) (hw_lt n)
    have hw_mem : Tendsto w atTop (𝓝[<] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hw_tend, Filter.Eventually.of_forall hw_lt⟩
    have hs_mem : Tendsto s atTop (𝓝[<] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hs_tend, Filter.Eventually.of_forall hs_lt_a⟩
    have hxw : Tendsto (fun n => x (w n)) atTop (𝓝 (Function.leftLim x a)) := by
      simpa [Function.comp_def] using (hx.tendsto_nhdsLT_leftLim a).comp hw_mem
    have hxs : Tendsto (fun n => x (s n)) atTop (𝓝 (Function.leftLim x a)) := by
      simpa [Function.comp_def] using (hx.tendsto_nhdsLT_leftLim a).comp hs_mem
    have hdiff : Tendsto (fun n => x (s n) - x (w n)) atTop (𝓝 0) := by
      simpa using hxs.sub hxw
    have hdist : Tendsto (fun n => |x (s n) - x (w n)|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hdiff.norm
    obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (half_pos hε))).exists
    exact absurd hn (not_lt.mpr (hs_abs n))
  by_cases hfreq : ∃ᶠ n in atTop, a < v n
  · obtain ⟨ψ, hψmono, hψgt⟩ := extraction_of_frequently_atTop hfreq
    exact hcontra_right ψ hψmono hψgt
  · rw [not_frequently] at hfreq
    have hevlt : ∀ᶠ n in atTop, v n < a :=
      (hnev.and hfreq).mono fun n h => lt_of_le_of_ne (le_of_not_gt h.2) h.1
    obtain ⟨ψ, hψmono, hψlt⟩ := extraction_of_frequently_atTop hevlt.frequently
    exact hcontra_left ψ hψmono hψlt

/-- Step for [kallenberg2021], Theorem 20.7: a càdlàg real path has only finitely many jumps
of absolute size larger than `ε` on `[0, t]`. -/
theorem finite_setOf_lt_abs_pathJump {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) :
    {s : ℝ≥0 | s ≤ t ∧ ε < |pathJump x s|}.Finite := by
  refine (finite_setOf_le_abs_pathJump hx (t := t) (ε := ε / 2) (half_pos hε)).subset ?_
  intro s hs
  exact ⟨hs.1, le_of_lt (lt_trans (half_lt_self hε) hs.2)⟩

/-- Coordinate projections of a càdlàg path in `Fin d → ℝ` are càdlàg. -/
private lemma isCadlag_coord {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x) (i : Fin d) :
    IsCadlag (fun s => x s i) :=
  hx.continuous_comp (continuous_apply i)

/-- Step for [kallenberg2021], Theorem 20.7: a càdlàg path in `Fin d → ℝ` has only finitely many
jumps of norm larger than `ε` on `[0, t]`. -/
theorem finite_setOf_lt_norm_jump {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x) {t : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ≥0 | s ≤ t ∧ ε < ‖x s - Function.leftLim x s‖}.Finite := by
  have hsub : {s : ℝ≥0 | s ≤ t ∧ ε < ‖x s - Function.leftLim x s‖} ⊆
      ⋃ i : Fin d, {s : ℝ≥0 | s ≤ t ∧ ε < |pathJump (fun r => x r i) s|} := by
    intro s hs
    obtain ⟨hst, hnorm⟩ := hs
    have hex : ∃ i : Fin d, ε < |(x s - Function.leftLim x s) i| := by
      by_contra h
      have hle : ‖x s - Function.leftLim x s‖ ≤ ε :=
        (pi_norm_le_iff_of_nonneg hε.le).2 fun i => by
          have hi : ¬ ε < |(x s - Function.leftLim x s) i| := fun hlt => h ⟨i, hlt⟩
          simpa [Real.norm_eq_abs] using not_lt.mp hi
      exact not_lt.mpr hle hnorm
    obtain ⟨i, hi⟩ := hex
    refine Set.mem_iUnion.2 ⟨i, hst, ?_⟩
    have happly : (x s - Function.leftLim x s) i =
        x s i - Function.leftLim (fun r => x r i) s := by
      rw [Pi.sub_apply, leftLim_apply_of_isCadlag hx i s]
    rw [pathJump, ← happly]
    exact hi
  exact (Set.finite_iUnion fun i : Fin d =>
    finite_setOf_lt_abs_pathJump (isCadlag_coord hx i) hε (t := t)).subset hsub

/-- A right-continuous function is continuous at each point when restricted to `[s, ∞)`. -/
private lemma tendsto_nhdsGE_of_isRightContinuous {E : Type*} [TopologicalSpace E] {x : ℝ≥0 → E}
    (hx : IsRightContinuous x) (s : ℝ≥0) :
    Tendsto x (𝓝[≥] s) (𝓝 (x s)) := by
  rw [← nhdsGT_sup_nhdsWithin_singleton]
  refine tendsto_sup.mpr ⟨(hx s).tendsto, ?_⟩
  rw [nhdsWithin_singleton]
  exact tendsto_pure_left.2 fun U hU => mem_of_mem_nhds hU

/-- For a càdlàg path, an interval in `[0, t]` containing no jump of norm larger than `ε`
has increment at most `2 * ε` as soon as it is short enough. -/
theorem exists_mesh_increment_le {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x)
    {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ≥0, a ≤ b → b ≤ t → b - a < δ →
      (∀ s : ℝ≥0, a < s → s ≤ b → ‖x s - Function.leftLim x s‖ ≤ ε) →
      ‖x b - x a‖ ≤ 2 * ε := by
  by_contra hno
  push Not at hno
  let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  choose A B hAB hBt hlen hnojump hinc using fun n : ℕ => hno (δ n) (hδ_pos n)
  obtain ⟨a₀, ha₀, φ, hφ, hφtend⟩ := isCompact_Icc.tendsto_subseq
    (x := A) (fun n => ⟨bot_le, (hAB n).trans (hBt n)⟩)
  let A' : ℕ → ℝ≥0 := fun n => A (φ n)
  let B' : ℕ → ℝ≥0 := fun n => B (φ n)
  have hA'_tend : Tendsto A' atTop (𝓝 a₀) := by
    simpa [A', Function.comp_def] using hφtend
  have hA'B' (n : ℕ) : A' n ≤ B' n := hAB (φ n)
  have hB't (n : ℕ) : B' n ≤ t := hBt (φ n)
  have hB'len (n : ℕ) : B' n - A' n < δ (φ n) := hlen (φ n)
  have hB'nojump (n : ℕ) : ∀ s : ℝ≥0, A' n < s → s ≤ B' n →
      ‖x s - Function.leftLim x s‖ ≤ ε := hnojump (φ n)
  have hB'inc (n : ℕ) : 2 * ε < ‖x (B' n) - x (A' n)‖ := hinc (φ n)
  obtain ⟨b₀, hb₀, ψ, hψ, hψtend⟩ := isCompact_Icc.tendsto_subseq
    (x := B') (fun n => ⟨bot_le, hB't n⟩)
  let A'' : ℕ → ℝ≥0 := fun n => A' (ψ n)
  let B'' : ℕ → ℝ≥0 := fun n => B' (ψ n)
  have hA''_tend : Tendsto A'' atTop (𝓝 a₀) :=
    hA'_tend.comp hψ.tendsto_atTop
  have hB''_tend : Tendsto B'' atTop (𝓝 b₀) := by
    simpa [A'', B'', B', Function.comp_def] using hψtend
  have hA''B'' (n : ℕ) : A'' n ≤ B'' n := hA'B' (ψ n)
  have hB''t (n : ℕ) : B'' n ≤ t := hB't (ψ n)
  have hB''nojump (n : ℕ) : ∀ s : ℝ≥0, A'' n < s → s ≤ B'' n →
      ‖x s - Function.leftLim x s‖ ≤ ε := hB'nojump (ψ n)
  have hB''inc (n : ℕ) : 2 * ε < ‖x (B'' n) - x (A'' n)‖ := hB'inc (ψ n)
  have hδ_tend : Tendsto (fun n => δ (φ (ψ n))) atTop (𝓝 0) := by
    simpa [δ, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp
        ((hφ.comp hψ).tendsto_atTop)
  have hsub_tend : Tendsto (fun n => B'' n - A'' n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0))) hδ_tend
      (fun _ => bot_le) (fun n => le_of_lt (hB'len (ψ n)))
  have hab₀ : a₀ ≤ b₀ := le_of_tendsto_of_tendsto hA''_tend hB''_tend
    (Eventually.of_forall hA''B'')
  have hb₀_eq : b₀ = a₀ := by
    have hsub0 : b₀ - a₀ = 0 := tendsto_nhds_unique (hB''_tend.sub hA''_tend) hsub_tend
    exact le_antisymm (tsub_eq_zero_iff_le.mp hsub0) hab₀
  have hB''_tend_a : Tendsto B'' atTop (𝓝 a₀) := by
    rwa [hb₀_eq] at hB''_tend
  have hright : Tendsto x (𝓝[≥] a₀) (𝓝 (x a₀)) :=
    tendsto_nhdsGE_of_isRightContinuous hx.isRightContinuous a₀
  have hlim_right_seq : ∀ u : ℕ → ℝ≥0, Tendsto u atTop (𝓝 a₀) →
      (∀ᶠ n in atTop, a₀ ≤ u n) → Tendsto (fun n => x (u n)) atTop (𝓝 (x a₀)) := by
    intro u hu hge
    exact hright.comp (tendsto_nhdsWithin_iff.2 ⟨hu, hge⟩)
  have hlim_left_seq : ∀ u : ℕ → ℝ≥0, Tendsto u atTop (𝓝 a₀) →
      (∀ᶠ n in atTop, u n < a₀) →
      Tendsto (fun n => x (u n)) atTop (𝓝 (Function.leftLim x a₀)) := by
    intro u hu hlt
    exact (hx.tendsto_nhdsLT_leftLim a₀).comp (tendsto_nhdsWithin_iff.2 ⟨hu, hlt⟩)
  by_cases hgeA : ∀ᶠ n in atTop, a₀ ≤ A'' n
  · have hgeB : ∀ᶠ n in atTop, a₀ ≤ B'' n :=
      hgeA.mono fun n hn => hn.trans (hA''B'' n)
    have hxA := hlim_right_seq A'' hA''_tend hgeA
    have hxB := hlim_right_seq B'' hB''_tend_a hgeB
    have hdist : Tendsto (fun n => ‖x (B'' n) - x (A'' n)‖) atTop (𝓝 0) := by
      simpa using (hxB.sub hxA).norm
    obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < 2 * ε))).exists
    linarith [hB''inc n, hn]
  · rw [not_eventually] at hgeA
    have hfreqA : ∃ᶠ n in atTop, A'' n < a₀ := hgeA.mono fun n hn => not_le.mp hn
    obtain ⟨ψ₁, hψ₁, hltA⟩ := extraction_of_frequently_atTop hfreqA
    let A₁ : ℕ → ℝ≥0 := fun n => A'' (ψ₁ n)
    let B₁ : ℕ → ℝ≥0 := fun n => B'' (ψ₁ n)
    have hA₁_tend : Tendsto A₁ atTop (𝓝 a₀) := hA''_tend.comp hψ₁.tendsto_atTop
    have hB₁_tend : Tendsto B₁ atTop (𝓝 a₀) := hB''_tend_a.comp hψ₁.tendsto_atTop
    have hA₁_lt (n : ℕ) : A₁ n < a₀ := hltA n
    have hB₁_nojump (n : ℕ) : ∀ s : ℝ≥0, A₁ n < s → s ≤ B₁ n →
        ‖x s - Function.leftLim x s‖ ≤ ε := fun s h1 h2 => hB''nojump (ψ₁ n) s h1 h2
    have hB₁_inc (n : ℕ) : 2 * ε < ‖x (B₁ n) - x (A₁ n)‖ := hB''inc (ψ₁ n)
    have hA₁_lim : Tendsto (fun n => x (A₁ n)) atTop (𝓝 (Function.leftLim x a₀)) :=
      hlim_left_seq A₁ hA₁_tend (Eventually.of_forall hA₁_lt)
    by_cases hgtB : ∀ᶠ n in atTop, a₀ < B₁ n
    · have hB₁_lim : Tendsto (fun n => x (B₁ n)) atTop (𝓝 (x a₀)) :=
        hlim_right_seq B₁ hB₁_tend (hgtB.mono fun n hn => hn.le)
      have hle_a₀ : ‖x a₀ - Function.leftLim x a₀‖ ≤ ε := by
        obtain ⟨n, hn⟩ := hgtB.exists
        exact hB₁_nojump n a₀ (hA₁_lt n) hn.le
      have hdist : Tendsto (fun n => ‖x (B₁ n) - x (A₁ n)‖) atTop
          (𝓝 ‖x a₀ - Function.leftLim x a₀‖) := by
        simpa using (hB₁_lim.sub hA₁_lim).norm
      obtain ⟨n, hn⟩ := (hdist.eventually
        (eventually_lt_nhds (lt_of_le_of_lt hle_a₀ (by linarith : ε < 2 * ε)))).exists
      linarith [hB₁_inc n, hn]
    · rw [not_eventually] at hgtB
      have hfreqB : ∃ᶠ n in atTop, B₁ n ≤ a₀ := hgtB.mono fun n hn => not_lt.mp hn
      obtain ⟨ψ₂, hψ₂, hleB⟩ := extraction_of_frequently_atTop hfreqB
      let A₂ : ℕ → ℝ≥0 := fun n => A₁ (ψ₂ n)
      let B₂ : ℕ → ℝ≥0 := fun n => B₁ (ψ₂ n)
      have hA₂_tend : Tendsto A₂ atTop (𝓝 a₀) := hA₁_tend.comp hψ₂.tendsto_atTop
      have hB₂_tend : Tendsto B₂ atTop (𝓝 a₀) := hB₁_tend.comp hψ₂.tendsto_atTop
      have hA₂_lt (n : ℕ) : A₂ n < a₀ := hA₁_lt (ψ₂ n)
      have hB₂_nojump (n : ℕ) : ∀ s : ℝ≥0, A₂ n < s → s ≤ B₂ n →
          ‖x s - Function.leftLim x s‖ ≤ ε := fun s h1 h2 => hB₁_nojump (ψ₂ n) s h1 h2
      have hB₂_inc (n : ℕ) : 2 * ε < ‖x (B₂ n) - x (A₂ n)‖ := hB₁_inc (ψ₂ n)
      have hA₂_lim : Tendsto (fun n => x (A₂ n)) atTop (𝓝 (Function.leftLim x a₀)) :=
        hlim_left_seq A₂ hA₂_tend (Eventually.of_forall hA₂_lt)
      have hB₂_le (n : ℕ) : B₂ n ≤ a₀ := hleB n
      by_cases hltB : ∀ᶠ n in atTop, B₂ n < a₀
      · have hB₂_lim : Tendsto (fun n => x (B₂ n)) atTop (𝓝 (Function.leftLim x a₀)) :=
          hlim_left_seq B₂ hB₂_tend hltB
        have hdist : Tendsto (fun n => ‖x (B₂ n) - x (A₂ n)‖) atTop (𝓝 0) := by
          simpa using (hB₂_lim.sub hA₂_lim).norm
        obtain ⟨n, hn⟩ := (hdist.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < 2 * ε))).exists
        linarith [hB₂_inc n, hn]
      · rw [not_eventually] at hltB
        have hfreq_eq : ∃ᶠ n in atTop, B₂ n = a₀ :=
          hltB.mono fun n hn => le_antisymm (hB₂_le n) (not_lt.mp hn)
        obtain ⟨ψ₃, hψ₃, hBeq⟩ := extraction_of_frequently_atTop hfreq_eq
        let A₃ : ℕ → ℝ≥0 := fun n => A₂ (ψ₃ n)
        let B₃ : ℕ → ℝ≥0 := fun n => B₂ (ψ₃ n)
        have hA₃_tend : Tendsto A₃ atTop (𝓝 a₀) := hA₂_tend.comp hψ₃.tendsto_atTop
        have hA₃_lt (n : ℕ) : A₃ n < a₀ := hA₂_lt (ψ₃ n)
        have hB₃_eq (n : ℕ) : B₃ n = a₀ := hBeq n
        have hB₃_inc (n : ℕ) : 2 * ε < ‖x (B₃ n) - x (A₃ n)‖ := hB₂_inc (ψ₃ n)
        have hA₃_lim : Tendsto (fun n => x (A₃ n)) atTop (𝓝 (Function.leftLim x a₀)) :=
          hlim_left_seq A₃ hA₃_tend (Eventually.of_forall hA₃_lt)
        have hle_a₀ : ‖x a₀ - Function.leftLim x a₀‖ ≤ ε := by
          exact hB₂_nojump (ψ₃ 0) a₀ (hA₂_lt (ψ₃ 0)) (by rw [hBeq 0])
        have hdist : Tendsto (fun n => ‖x (B₃ n) - x (A₃ n)‖) atTop
            (𝓝 ‖x a₀ - Function.leftLim x a₀‖) := by
          have hfun : (fun n => ‖x (B₃ n) - x (A₃ n)‖) = fun n => ‖x a₀ - x (A₃ n)‖ := by
            funext n
            rw [hB₃_eq n]
          rw [hfun]
          simpa using ((tendsto_const_nhds (x := x a₀)).sub hA₃_lim).norm
        obtain ⟨n, hn⟩ := (hdist.eventually
          (eventually_lt_nhds (lt_of_le_of_lt hle_a₀ (by linarith : ε < 2 * ε)))).exists
        linarith [hB₃_inc n, hn]

/-! ### Helpers for partitions and finite sets -/

/-- Monotone partition points remain ordered up to the number of cells. -/
private lemma partition_monotone {s : ℕ → ℝ≥0} {κ : ℕ}
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ κ → s i ≤ s j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih =>
    intro hj
    have hjκ : j < κ := Nat.lt_of_succ_le hj
    exact (ih (Nat.le_of_succ_le hj)).trans (hmono j hjκ)

/-- A finite set in a pseudo-metric space has a positive separation constant. -/
private lemma exists_dist_sep_of_finite {α : Type*} [MetricSpace α] {F : Set α}
    (hF : F.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ dist x y := by
  classical
  let S : Finset α := hF.toFinset
  by_cases h : S.offDiag.Nonempty
  · refine ⟨S.offDiag.inf' h (fun p => dist p.1 p.2), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro p hp
      exact dist_pos.mpr (by
        have hp' := (Finset.mem_offDiag.mp hp)
        exact hp'.2.2)
    · intro x hx y hy hxy
      have hmem : (x, y) ∈ S.offDiag := by
        rw [Finset.mem_offDiag]
        exact ⟨hF.mem_toFinset.mpr hx, hF.mem_toFinset.mpr hy, hxy⟩
      exact Finset.inf'_le (s := S.offDiag) (f := fun p => dist p.1 p.2) hmem
  · refine ⟨1, one_pos, ?_⟩
    intro x hx y hy hxy
    exfalso
    apply h
    refine ⟨(x, y), ?_⟩
    rw [Finset.mem_offDiag]
    exact ⟨hF.mem_toFinset.mpr hx, hF.mem_toFinset.mpr hy, hxy⟩

/-- The sum of `G (x_{s-}) (x_s)` over `s ≤ t` has finite support when `G` vanishes on
increments of norm at most `ε`. -/
theorem finite_support_tsum_increments_of_vanishing {d : ℕ} {x : ℝ≥0 → Fin d → ℝ}
    (hx : IsCadlag x) {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {G : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hG0 : ∀ a b : Fin d → ℝ, ‖b - a‖ ≤ ε → G a b = 0) :
    {r : Set.Iic t | G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)) ≠ 0}.Finite := by
  let F : Set ℝ≥0 := {r : ℝ≥0 | r ≤ t ∧ ε < ‖x r - Function.leftLim x r‖}
  have hF : F.Finite := finite_setOf_lt_norm_jump hx hε (t := t)
  have hsub : {r : Set.Iic t | G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)) ≠ 0} ⊆
      (fun r : Set.Iic t => (r : ℝ≥0)) ⁻¹' F := by
    intro r hr
    change (r : ℝ≥0) ∈ F
    refine ⟨r.2, ?_⟩
    by_contra hle
    exact hr (hG0 _ _ (not_lt.mp hle))
  exact (hF.preimage Subtype.val_injective.injOn).subset hsub

/-! ### Convergence of sums of increments along partitions -/

/-- Step for [kallenberg2021], Theorem 20.7: if `G` is continuous and vanishes on small increments
`‖b - a‖ ≤ ε`, then along partitions of `[0, t]` with mesh tending to `0`, the Riemann-type sums
`∑_k G (x_{t_k}) (x_{t_{k+1}})` tend to the finite sum `∑_{s ≤ t} G (x_{s-}) (x_s)` over jumps. -/
theorem tendsto_sum_increments_of_vanishing {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x)
    {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {G : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (hG : Continuous (Function.uncurry G))
    (hG0 : ∀ a b : Fin d → ℝ, ‖b - a‖ ≤ ε → G a b = 0)
    {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0)
    (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n => (Finset.range (κ n)).sup fun k => s n (k + 1) - s n k) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (κ n), G (x (s n k)) (x (s n (k + 1)))) atTop
      (𝓝 (∑' r : Set.Iic t, G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))) := by
  classical
  let F : Set ℝ≥0 := {r : ℝ≥0 | r ≤ t ∧ ε / 2 < ‖x r - Function.leftLim x r‖}
  have hF_fin : F.Finite := finite_setOf_lt_norm_jump hx (by positivity : 0 < ε / 2) (t := t)
  let Ffin : Finset ℝ≥0 := hF_fin.toFinset
  have hF_mem : ∀ r : ℝ≥0, r ∈ Ffin ↔ r ∈ F := fun r => hF_fin.mem_toFinset
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_mesh_increment_le hx (by positivity : 0 < ε / 2) (t := t)
  obtain ⟨δsep, hδsep_pos, hδsep⟩ := exists_dist_sep_of_finite hF_fin
  have hF_pos : ∀ r ∈ Ffin, 0 < r := by
    intro r hr
    have hnr : ε / 2 < ‖x r - Function.leftLim x r‖ := ((hF_mem r).mp hr).2
    have hne : r ≠ 0 := by
      intro h0
      rw [h0] at hnr
      have hleft : Function.leftLim x 0 = x 0 :=
        leftLim_eq_of_isBot (f := x) (a := (0 : ℝ≥0)) (fun b => bot_le)
      rw [hleft, sub_self, norm_zero] at hnr
      linarith
    exact pos_iff_ne_zero.mpr hne
  have hor : ∀ (n : ℕ) (r : ℝ≥0), r ∈ F → ∃ j : ℕ, j ≤ κ n ∧ r ≤ s n j := by
    intro n r hr
    refine ⟨κ n, le_rfl, ?_⟩
    rw [hst n]
    exact hr.1
  let jidx : ℕ → ℝ≥0 → ℕ := fun n r =>
    if hr : r ∈ F then Nat.find (hor n r hr) else 0
  let cell : ℕ → ℝ≥0 → ℕ := fun n r => jidx n r - 1
  have hcell_props : ∀ (n : ℕ) (r : ℝ≥0) (hr : r ∈ F),
      cell n r < κ n ∧ s n (cell n r) < r ∧ r ≤ s n (cell n r + 1) := by
    intro n r hr
    have hspec : jidx n r ≤ κ n ∧ r ≤ s n (jidx n r) := by
      have hj : jidx n r = Nat.find (hor n r hr) := by simp [jidx, hr]
      rw [hj]
      exact Nat.find_spec (hor n r hr)
    have hjpos : 0 < jidx n r := by
      rcases Nat.eq_zero_or_pos (jidx n r) with h0 | hpos
      · exfalso
        have hrle0 : r ≤ 0 := by
          rw [h0] at hspec
          simpa [hs0 n] using hspec.2
        exact absurd (hF_pos r ((hF_mem r).mpr hr)) (not_lt.mpr hrle0)
      · exact hpos
    have hcell_eq : cell n r + 1 = jidx n r := Nat.sub_add_cancel hjpos
    have hcell_lt : cell n r < κ n := by
      have h1 : cell n r < jidx n r := Nat.sub_lt hjpos (by norm_num)
      exact lt_of_lt_of_le h1 hspec.1
    have hcell_lt_r : s n (cell n r) < r := by
      by_contra hnot
      have hrle : r ≤ s n (cell n r) := le_of_not_gt hnot
      have hfind_le : jidx n r ≤ cell n r := by
        have hj : jidx n r = Nat.find (hor n r hr) := by simp [jidx, hr]
        rw [hj]
        exact Nat.find_min' (hor n r hr) ⟨le_of_lt hcell_lt, hrle⟩
      omega
    refine ⟨hcell_lt, hcell_lt_r, ?_⟩
    rw [hcell_eq]
    exact hspec.2
  have hcell_eq_of_mem : ∀ (n : ℕ) (k : ℕ) (r : ℝ≥0), k < κ n → s n k < r →
      r ≤ s n (k + 1) → r ∈ F → cell n r = k := by
    intro n k r hk hkr hrk hrF
    have hspec : jidx n r ≤ κ n ∧ r ≤ s n (jidx n r) := by
      have hj : jidx n r = Nat.find (hor n r hrF) := by simp [jidx, hrF]
      rw [hj]
      exact Nat.find_spec (hor n r hrF)
    have hjle : jidx n r ≤ k + 1 := by
      have hj : jidx n r = Nat.find (hor n r hrF) := by simp [jidx, hrF]
      rw [hj]
      exact Nat.find_min' (hor n r hrF) ⟨Nat.succ_le_of_lt hk, hrk⟩
    have hjpos : 0 < jidx n r := by
      rcases Nat.eq_zero_or_pos (jidx n r) with h0 | hpos
      · exfalso
        have hrle0 : r ≤ 0 := by
          rw [h0] at hspec
          simpa [hs0 n] using hspec.2
        exact absurd (hF_pos r ((hF_mem r).mpr hrF)) (not_lt.mpr hrle0)
      · exact hpos
    have hcell_le : cell n r ≤ k := by
      simp only [cell]
      omega
    have hcell_ge : ¬ cell n r < k := by
      intro hlt
      have hjle_k : jidx n r ≤ k := by
        have hplus : cell n r + 1 = jidx n r := Nat.sub_add_cancel hjpos
        omega
      have hle : s n (jidx n r) ≤ s n k :=
        partition_monotone (s := s n) (κ := κ n) (hmono n) hjle_k (le_of_lt hk)
      exact not_lt_of_ge (hspec.2.trans hle) hkr
    omega
  let mesh : ℕ → ℝ≥0 := fun n => (Finset.range (κ n)).sup fun k => s n (k + 1) - s n k
  have hmesh_coe : Tendsto (fun n => (mesh n : ℝ)) atTop (𝓝 0) := by
    simpa [mesh, Function.comp_def] using (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp hmesh
  have hev_large : ∀ᶠ n in atTop, mesh n < δ₁ ∧ (mesh n : ℝ) < δsep :=
    (hmesh.eventually (eventually_lt_nhds hδ₁_pos)).and
      (hmesh_coe.eventually (eventually_lt_nhds hδsep_pos))
  let g : ℕ → ℕ → ℝ := fun n k => G (x (s n k)) (x (s n (k + 1)))
  let H : ℕ → ℝ≥0 → ℝ := fun n r => G (x (s n (cell n r))) (x (s n (cell n r + 1)))
  have heq_eventually : ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (κ n), g n k) = ∑ r ∈ Ffin, H n r := by
    filter_upwards [hev_large] with n hn
    have hmesh_le (k : ℕ) (hk : k < κ n) :
        s n (k + 1) - s n k ≤ mesh n :=
      Finset.le_sup (s := Finset.range (κ n)) (f := fun k => s n (k + 1) - s n k)
        (Finset.mem_range.mpr hk)
    have hcell_image_sub : Ffin.image (fun r => cell n r) ⊆ Finset.range (κ n) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (hcell_props n r ((hF_mem r).mp hr)).1
    have hzero_out : ∀ k ∈ Finset.range (κ n),
        k ∉ Ffin.image (fun r => cell n r) → g n k = 0 := by
      intro k hk hnot
      have hk' : k < κ n := Finset.mem_range.mp hk
      have hnojump : ∀ r : ℝ≥0, s n k < r → r ≤ s n (k + 1) →
          ‖x r - Function.leftLim x r‖ ≤ ε / 2 := by
        intro r hkr hrk
        by_contra hle
        have hgt : ε / 2 < ‖x r - Function.leftLim x r‖ := lt_of_not_ge hle
        have hrF : r ∈ F := by
          refine ⟨?_, hgt⟩
          calc r ≤ s n (k + 1) := hrk
            _ ≤ s n (κ n) := partition_monotone (hmono n) (Nat.succ_le_of_lt hk') le_rfl
            _ = t := hst n
        have hc : cell n r = k := hcell_eq_of_mem n k r hk' hkr hrk hrF
        exact hnot (Finset.mem_image.mpr ⟨r, (hF_mem r).mpr hrF, hc⟩)
      have hinc := hδ₁ (s n k) (s n (k + 1)) (hmono n k hk')
        (by
          calc s n (k + 1) ≤ s n (κ n) :=
                partition_monotone (hmono n) (Nat.succ_le_of_lt hk') le_rfl
            _ = t := hst n)
        (lt_of_le_of_lt (hmesh_le k hk') hn.1) hnojump
      exact hG0 _ _ (by linarith)
    have himage_inj : Set.InjOn (fun r => cell n r) (Ffin : Set ℝ≥0) := by
      intro r₁ hr₁ r₂ hr₂ hc
      have hc' : cell n r₁ = cell n r₂ := hc
      by_contra hne
      have hF1 : r₁ ∈ F := (hF_mem r₁).mp hr₁
      have hF2 : r₂ ∈ F := (hF_mem r₂).mp hr₂
      have hp1 := hcell_props n r₁ hF1
      have hp2 := hcell_props n r₂ hF2
      have hk : cell n r₁ < κ n := hp1.1
      have hb1 : (s n (cell n r₁) : ℝ) < (r₁ : ℝ) ∧ (r₁ : ℝ) ≤ (s n (cell n r₁ + 1) : ℝ) := by
        constructor
        · exact_mod_cast hp1.2.1
        · exact_mod_cast hp1.2.2
      have hb2 : (s n (cell n r₁) : ℝ) < (r₂ : ℝ) ∧ (r₂ : ℝ) ≤ (s n (cell n r₁ + 1) : ℝ) := by
        have hb2' : (s n (cell n r₂) : ℝ) < (r₂ : ℝ) ∧ (r₂ : ℝ) ≤ (s n (cell n r₂ + 1) : ℝ) := by
          constructor
          · exact_mod_cast hp2.2.1
          · exact_mod_cast hp2.2.2
        rwa [← hc'] at hb2'
      have habs : |(r₁ : ℝ) - r₂| ≤ (s n (cell n r₁ + 1) : ℝ) - (s n (cell n r₁) : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      have hsub_coe : ((s n (cell n r₁ + 1) - s n (cell n r₁) : ℝ≥0) : ℝ) =
          (s n (cell n r₁ + 1) : ℝ) - (s n (cell n r₁) : ℝ) :=
        NNReal.coe_sub (hmono n (cell n r₁) hk)
      have hlen_le : ((s n (cell n r₁ + 1) - s n (cell n r₁) : ℝ≥0) : ℝ) ≤ (mesh n : ℝ) := by
        exact_mod_cast hmesh_le (cell n r₁) hk
      have hdist_lt : dist r₁ r₂ < δsep := by
        rw [NNReal.dist_eq]
        exact lt_of_le_of_lt (habs.trans_eq hsub_coe.symm) (lt_of_le_of_lt hlen_le hn.2)
      have hsep := hδsep r₁ hF1 r₂ hF2 hne
      linarith
    have hsum_step1 : ∑ k ∈ Finset.range (κ n), g n k
        = ∑ k ∈ Ffin.image (fun r => cell n r), g n k :=
      (Finset.sum_subset hcell_image_sub (fun k hk hnot => hzero_out k hk hnot)).symm
    have hsum_step2 : ∑ k ∈ Ffin.image (fun r => cell n r), g n k
        = ∑ r ∈ Ffin, H n r := by
      have := Finset.sum_image (s := Ffin) (f := g n) (g := fun r => cell n r) himage_inj
      simpa [H, g] using this
    exact hsum_step1.trans hsum_step2
  have hterm_tend : ∀ r ∈ Ffin,
      Tendsto (fun n => H n r) atTop (𝓝 (G (Function.leftLim x r) (x r))) := by
    intro r hr
    have hrF : r ∈ F := (hF_mem r).mp hr
    have hcell_len (n : ℕ) :
        s n (cell n r + 1) - s n (cell n r) ≤ mesh n :=
      Finset.le_sup (s := Finset.range (κ n)) (f := fun k => s n (k + 1) - s n k)
        (Finset.mem_range.mpr (hcell_props n r hrF).1)
    have hleft_diff : Tendsto (fun n => r - s n (cell n r)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0))) hmesh
        (fun _ => bot_le)
        (fun n => (tsub_le_tsub_right (hcell_props n r hrF).2.2 (s n (cell n r))).trans (hcell_len n))
    have hleft_tend : Tendsto (fun n => s n (cell n r)) atTop (𝓝 r) := by
      have h := (tendsto_const_nhds (x := r)).sub hleft_diff
      have hfun : (fun n => r - (r - s n (cell n r))) = fun n => s n (cell n r) := by
        funext n
        exact tsub_tsub_cancel_of_le (le_of_lt (hcell_props n r hrF).2.1)
      simpa [hfun] using h
    have hright_diff : Tendsto (fun n => s n (cell n r + 1) - r) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0))) hmesh
        (fun _ => bot_le)
        (fun n => (tsub_le_tsub_left (le_of_lt (hcell_props n r hrF).2.1)
          (s n (cell n r + 1))).trans (hcell_len n))
    have hright_tend : Tendsto (fun n => s n (cell n r + 1)) atTop (𝓝 r) := by
      have h := (tendsto_const_nhds (x := r)).add hright_diff
      have hfun : (fun n => r + (s n (cell n r + 1) - r)) = fun n => s n (cell n r + 1) := by
        funext n
        exact add_tsub_cancel_of_le (hcell_props n r hrF).2.2
      simpa [hfun] using h
    have hxleft : Tendsto (fun n => x (s n (cell n r))) atTop (𝓝 (Function.leftLim x r)) :=
      (hx.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsWithin_iff.2
        ⟨hleft_tend, Eventually.of_forall fun n => (hcell_props n r hrF).2.1⟩)
    have hxright : Tendsto (fun n => x (s n (cell n r + 1))) atTop (𝓝 (x r)) :=
      (tendsto_nhdsGE_of_isRightContinuous hx.isRightContinuous r).comp
        (tendsto_nhdsWithin_iff.2
          ⟨hright_tend, Eventually.of_forall fun n => (hcell_props n r hrF).2.2⟩)
    have hpair : Tendsto (fun n => (x (s n (cell n r)), x (s n (cell n r + 1)))) atTop
        (𝓝 (Function.leftLim x r, x r)) := hxleft.prodMk_nhds hxright
    simpa [H, Function.comp_def] using (hG.tendsto (Function.leftLim x r, x r)).comp hpair
  have hfinsum_tend : Tendsto (fun n => ∑ r ∈ Ffin, H n r) atTop
      (𝓝 (∑ r ∈ Ffin, G (Function.leftLim x r) (x r))) :=
    tendsto_finsetSum Ffin (fun r hr => hterm_tend r hr)
  have hmain_fin : Tendsto (fun n => ∑ k ∈ Finset.range (κ n), g n k) atTop
      (𝓝 (∑ r ∈ Ffin, G (Function.leftLim x r) (x r))) :=
    hfinsum_tend.congr' (heq_eventually.mono fun n hn => hn.symm)
  have hsupp := finite_support_tsum_increments_of_vanishing (t := t) hx hε hG0
  let S : Finset (Set.Iic t) := hsupp.toFinset
  have htsum1 : (∑' r : Set.Iic t, G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))
      = ∑ r ∈ S, G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)) := by
    refine tsum_eq_sum (s := S) ?_
    intro r hr
    by_contra hne
    exact hr (hsupp.mem_toFinset.mpr hne)
  have hGset_sub : S.image (fun r : Set.Iic t => (r : ℝ≥0)) ⊆ Ffin := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨r, hrS, rfl⟩
    have hne : G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)) ≠ 0 :=
      hsupp.mem_toFinset.mp hrS
    have hgt : ε < ‖x (r : ℝ≥0) - Function.leftLim x (r : ℝ≥0)‖ := by
      by_contra hle
      exact hne (hG0 _ _ (not_lt.mp hle))
    exact (hF_mem (r : ℝ≥0)).mpr ⟨r.2, by linarith⟩
  have hGset_zero : ∀ s ∈ Ffin, s ∉ S.image (fun r : Set.Iic t => (r : ℝ≥0)) →
      G (Function.leftLim x s) (x s) = 0 := by
    intro s hs hnot
    by_contra hne
    have hsmem : s ∈ F := (hF_mem s).mp hs
    have hrS : (⟨s, hsmem.1⟩ : Set.Iic t) ∈ S := by
      refine hsupp.mem_toFinset.mpr ?_
      change G (Function.leftLim x s) (x s) ≠ 0
      exact hne
    exact hnot (Finset.mem_image.mpr ⟨⟨s, hsmem.1⟩, hrS, rfl⟩)
  have htsum2 : ∑ r ∈ S, G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0))
      = ∑ s ∈ Ffin, G (Function.leftLim x s) (x s) := by
    have hinj_val : Set.InjOn (fun r : Set.Iic t => (r : ℝ≥0)) (S : Set (Set.Iic t)) := by
      intro r₁ _ r₂ _ h
      exact Subtype.ext h
    rw [← Finset.sum_image (f := fun s : ℝ≥0 => G (Function.leftLim x s) (x s)) hinj_val]
    exact Finset.sum_subset hGset_sub hGset_zero
  have htsum_eq : (∑' r : Set.Iic t, G (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))
      = ∑ r ∈ Ffin, G (Function.leftLim x r) (x r) := htsum1.trans htsum2
  simpa [g, htsum_eq.symm] using hmain_fin

end Kallenberg.Internal.Semimartingales
