/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Auxiliary results: Uniform deterministic delay estimate

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.DelayBound

private lemma cast_sigma_eq {Ω : ℕ → Type*} {a : ℕ → ℕ} {σ : ∀ k, Ω (a k) → ℝ≥0}
    {j k : ℕ} (hk : j = k) (h : a j = a k) : h ▸ σ j = σ k := by
  subst hk
  rw [Subsingleton.elim h rfl]

private lemma finite_range_cast {Ω : ℕ → Type*} {a : ℕ → ℕ} {j n : ℕ} (h : a j = n)
    (σ : Ω (a j) → ℝ≥0) (hr : (Set.range σ).Finite) :
    (Set.range (h ▸ σ)).Finite := by
  subst h
  exact hr

private lemma isStoppingTime_cast {Ω : ℕ → Type*} {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    {m : ∀ n, MeasurableSpace (Ω n)}
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {hx : ∀ n, Measurable (X n)}
    {a : ℕ → ℕ} {j n : ℕ} (h : a j = n) (σ : Ω (a j) → ℝ≥0)
    (hσ : IsStoppingTime (CadlagMap.inducedFiltration (X (a j)) (hx (a j)))
      (fun ω => (σ ω : WithTop ℝ≥0))) :
    IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => ((h ▸ σ) ω : WithTop ℝ≥0)) := by
  subst h
  exact hσ

private lemma cast_apply_le {Ω : ℕ → Type*} {a : ℕ → ℕ} {j n : ℕ} (h : a j = n)
    (σ : Ω (a j) → ℝ≥0) {u : ℝ≥0} (hb : ∀ ω, σ ω ≤ u) :
    ∀ ω : Ω n, (h ▸ σ) ω ≤ u := by
  subst h
  exact hb

private lemma lintegral_min_edist_le_add_measure {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Type*} [PseudoMetricSpace S]
    (f g : Ω → S) (c : ℝ≥0∞) :
    ∫⁻ ω, min (edist (f ω) (g ω)) 1 ∂P ≤ c + P {ω | c ≤ edist (f ω) (g ω)} := by
  set A : Set Ω := {ω | c ≤ edist (f ω) (g ω)}
  calc
    ∫⁻ ω, min (edist (f ω) (g ω)) 1 ∂P
      ≤ ∫⁻ ω, c + Set.indicator A (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h]
          exact (min_le_right _ _).trans le_add_self
        · rw [Set.indicator_of_notMem h, add_zero]
          exact (min_le_left _ _).trans (le_of_lt (not_le.mp h))
    _ = ∫⁻ ω, c ∂P + ∫⁻ ω, Set.indicator A (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
        lintegral_add_left measurable_const _
    _ = c * P Set.univ + ∫⁻ ω, Set.indicator A (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_const]
    _ = c + ∫⁻ ω, Set.indicator A (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        rw [measure_univ, mul_one]
    _ ≤ c + P A := by
        gcongr
        exact lintegral_indicator_one_le A

private lemma tendsto_lintegral_min_edist
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    (ha : AldousCondition X P
      (fun n => {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite}))
    {τ : ∀ n, Ω n → ℝ≥0}
    (hτ : ∀ n, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ n ω : WithTop ℝ≥0)) ∧ (Set.range (τ n)).Finite)
    (hbound : ∃ u, ∀ n ω, τ n ω ≤ u)
    {h : ℕ → ℝ≥0} (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, min (edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))) 1 ∂P n)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro a ha_pos
  rw [← eventually_atTop]
  let c : ℝ≥0∞ := a / 2
  have hc_pos : 0 < c := ENNReal.half_pos (ne_of_gt ha_pos)
  have hc_add : c + c = a := ENNReal.add_halves a
  have hprob : ∀ᶠ n in atTop,
      P n {ω | c ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} ≤ c := by
    have h := ha τ hτ hbound h hh hlim c hc_pos
    rw [ENNReal.tendsto_nhds_zero] at h
    exact h c hc_pos
  filter_upwards [hprob] with n hn
  calc
    ∫⁻ ω, min (edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))) 1 ∂P n
      ≤ c + P n {ω | c ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} :=
        lintegral_min_edist_le_add_measure (P n)
          (fun ω => X n ω (τ n ω)) (fun ω => X n ω (τ n ω + h n)) c
    _ ≤ c + c := by gcongr
    _ = a := hc_add

/-- Suppose `X n` are measurable and satisfy Aldous's condition for finite-range stopping times of
their induced filtrations. For every bound `t` and every `b > 0`, there is a positive deterministic
delay `d` such that, eventually in `n`, the lower integral under `P n` of
`min (ρ (X n σ, X n (σ + u))) 1` is at most `b` for every such stopping time `σ` bounded pointwise
by `t` and every delay `0 ≤ u ≤ d`. The measures `P n` are probability measures. It is not needed
that `S` be separable or that its σ-field be the Borel σ-field. -/
theorem exists_uniform_delay
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    (ha : AldousCondition X P
      (fun n => {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite}))
    (t : ℝ≥0) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop, ∀ σ : Ω n → ℝ≥0,
      IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (σ ω : WithTop ℝ≥0)) →
      (Set.range σ).Finite → (∀ ω, σ ω ≤ t) → ∀ u : ℝ≥0, u ≤ d →
      (∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (σ ω + u))) 1 ∂P n) ≤ b := by
  classical
  let Violation : ℝ≥0 → ℕ → Prop := fun d n =>
    ∃ σ : Ω n → ℝ≥0,
      IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
          (fun ω => (σ ω : WithTop ℝ≥0)) ∧
      (Set.range σ).Finite ∧ (∀ ω, σ ω ≤ t) ∧
      ∃ u : ℝ≥0, u ≤ d ∧
        b < ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (σ ω + u))) 1 ∂P n
  let Good : ℝ≥0 → ℕ → Prop := fun d n =>
    ∀ σ : Ω n → ℝ≥0,
      IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
          (fun ω => (σ ω : WithTop ℝ≥0)) →
      (Set.range σ).Finite → (∀ ω, σ ω ≤ t) → ∀ u : ℝ≥0, u ≤ d →
      (∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (σ ω + u))) 1 ∂P n) ≤ b
  by_contra hnot
  have hnot' : ∀ d : ℝ≥0, 0 < d → ∃ᶠ n in atTop, Violation d n := by
    intro d hd
    have h1 : ¬ ∀ᶠ n in atTop, Good d n := fun hev => hnot ⟨d, hd, hev⟩
    rw [Filter.not_eventually] at h1
    refine h1.mono fun n hn => ?_
    dsimp only [Good, Violation] at hn ⊢
    push Not at hn
    exact hn
  let d : ℕ → ℝ≥0 := fun k => ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have hd_pos : ∀ k, 0 < d k := by
    intro k
    dsimp only [d]
    positivity
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ≥0))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    exact h2.comp h1
  obtain ⟨a, ha_strict, ha_viol⟩ : ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ k, Violation (d k) (a k) :=
    extraction_forall_of_frequently (fun k => hnot' (d k) (hd_pos k))
  let σ : ∀ k, Ω (a k) → ℝ≥0 := fun k => Classical.choose (ha_viol k)
  have hσ_spec : ∀ k, IsStoppingTime (CadlagMap.inducedFiltration (X (a k)) (hx (a k)))
        (fun ω => (σ k ω : WithTop ℝ≥0)) ∧
      (Set.range (σ k)).Finite ∧ (∀ ω, σ k ω ≤ t) ∧
      ∃ u : ℝ≥0, u ≤ d k ∧
        b < ∫⁻ ω, min (edist (X (a k) ω (σ k ω)) (X (a k) ω (σ k ω + u))) 1 ∂P (a k) := by
    intro k
    exact Classical.choose_spec (ha_viol k)
  let u : ℕ → ℝ≥0 := fun k => Classical.choose (hσ_spec k).2.2.2
  have hu_spec : ∀ k, u k ≤ d k ∧
      b < ∫⁻ ω, min (edist (X (a k) ω (σ k ω)) (X (a k) ω (σ k ω + u k))) 1 ∂P (a k) := by
    intro k
    exact Classical.choose_spec (hσ_spec k).2.2.2
  have hu_pos : ∀ k, 0 < u k := by
    intro k
    rcases hu_spec k with ⟨hle, hgt⟩
    by_contra h0
    have hzero : u k = 0 := le_antisymm (le_of_not_gt h0) zero_le
    rw [hzero] at hgt
    have h0int : ∫⁻ ω, min (edist (X (a k) ω (σ k ω)) (X (a k) ω (σ k ω + 0))) 1 ∂P (a k) = 0 := by
      simp
    rw [h0int] at hgt
    exact absurd hgt (not_lt.mpr zero_le)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_tendsto
      (fun _ => zero_le) (fun k => (hu_spec k).1)
  let τ : ∀ n, Ω n → ℝ≥0 := fun n =>
    if h : ∃ k, a k = n then
      (Classical.choose_spec h) ▸ σ (Classical.choose h)
    else fun _ => 0
  let delay : ℕ → ℝ≥0 := fun n =>
    if h : ∃ k, a k = n then u (Classical.choose h) else d n
  have hτ_eval : ∀ k, τ (a k) = σ k := by
    intro k
    dsimp only [τ]
    let h : ∃ j, a j = a k := ⟨k, rfl⟩
    have hchoose : Classical.choose h = k := ha_strict.injective (Classical.choose_spec h)
    rw [dite_eq_left h]
    exact cast_sigma_eq hchoose (Classical.choose_spec h)
  have hdelay_eval : ∀ k, delay (a k) = u k := by
    intro k
    dsimp only [delay]
    let h : ∃ j, a j = a k := ⟨k, rfl⟩
    have hchoose : Classical.choose h = k := ha_strict.injective (Classical.choose_spec h)
    rw [dite_eq_left h, hchoose]
  have hτ_stop : ∀ n, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ n ω : WithTop ℝ≥0)) ∧ (Set.range (τ n)).Finite := by
    intro n
    dsimp only [τ]
    by_cases h : ∃ k, a k = n
    · rw [dite_eq_left h]
      let k := Classical.choose h
      have hk : a k = n := Classical.choose_spec h
      exact ⟨isStoppingTime_cast hk (σ k) (hσ_spec k).1,
        finite_range_cast hk (σ k) (hσ_spec k).2.1⟩
    · rw [dite_eq_right h]
      exact ⟨isStoppingTime_const (CadlagMap.inducedFiltration (X n) (hx n)) 0,
        Set.finite_range_const⟩
  have hτ_bound : ∃ u₀, ∀ n ω, τ n ω ≤ u₀ := by
    refine ⟨t, fun n ω => ?_⟩
    dsimp only [τ]
    by_cases h : ∃ k, a k = n
    · rw [dite_eq_left h]
      exact cast_apply_le (Classical.choose_spec h) (σ (Classical.choose h))
        (hσ_spec (Classical.choose h)).2.2.1 ω
    · rw [dite_eq_right h]
      exact zero_le
  have hdelay_pos : ∀ n, 0 < delay n := by
    intro n
    dsimp only [delay]
    by_cases h : ∃ k, a k = n
    · rw [dite_eq_left h]
      exact hu_pos (Classical.choose h)
    · rw [dite_eq_right h]
      exact hd_pos n
  have hdelay_tendsto : Tendsto delay atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a' ha'
      exfalso
      exact not_lt_of_ge zero_le ha'
    · intro ε hε
      have hd_ev : ∀ᶠ n in atTop, d n < ε := (tendsto_order.1 hd_tendsto).2 ε hε
      have hu_ev : ∀ᶠ k in atTop, u k < ε := (tendsto_order.1 hu_tendsto).2 ε hε
      rw [Filter.eventually_atTop] at hd_ev hu_ev
      obtain ⟨N1, hN1⟩ := hd_ev
      obtain ⟨K, hK⟩ := hu_ev
      rw [Filter.eventually_atTop]
      refine ⟨max N1 (a K), fun n hn => ?_⟩
      dsimp only [delay]
      by_cases h : ∃ k, a k = n
      · rw [dite_eq_left h]
        have hk : a (Classical.choose h) = n := Classical.choose_spec h
        have hkK : K ≤ Classical.choose h := by
          by_contra hlt
          rw [not_le] at hlt
          have hlt' : a (Classical.choose h) < a K := ha_strict hlt
          have hle : a K ≤ n := le_trans (le_max_right _ _) hn
          omega
        exact hK _ hkK
      · rw [dite_eq_right h]
        exact hN1 n (le_trans (le_max_left _ _) hn)
  have htend := tendsto_lintegral_min_edist hx ha hτ_stop hτ_bound hdelay_pos hdelay_tendsto
  have ha_tendsto : Tendsto a atTop atTop := ha_strict.tendsto_atTop
  have htend_sub := htend.comp ha_tendsto
  have hle : ∀ᶠ k in atTop,
      (fun k => ∫⁻ ω, min (edist (X (a k) ω (τ (a k) ω)) (X (a k) ω (τ (a k) ω + delay (a k))))
        1 ∂P (a k)) k ≤ b :=
    (ENNReal.tendsto_nhds_zero.mp htend_sub) b hb
  rw [Filter.eventually_atTop] at hle
  obtain ⟨N, hN⟩ := hle
  have hleN : (∫⁻ ω, min (edist (X (a N) ω (τ (a N) ω)) (X (a N) ω (τ (a N) ω + delay (a N))))
      1 ∂P (a N)) ≤ b := hN N le_rfl
  have hterm : (∫⁻ ω, min (edist (X (a N) ω (τ (a N) ω))
        (X (a N) ω (τ (a N) ω + delay (a N)))) 1 ∂P (a N)) =
      ∫⁻ ω, min (edist (X (a N) ω (σ N ω)) (X (a N) ω (σ N ω + u N))) 1 ∂P (a N) := by
    rw [hτ_eval N, hdelay_eval N]
  rw [hterm] at hleN
  exact absurd hleN (not_le.mpr (hu_spec N).2)

end Kallenberg.Internal.FunctionalConvergence.DelayBound
