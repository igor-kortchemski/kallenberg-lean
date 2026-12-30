/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
public import Kallenberg.Internal.FunctionalConvergence.DelayBound
-- `import all` for the private `cast_sigma_eq`, `finite_range_cast` and `cast_apply_le`
import all Kallenberg.Internal.FunctionalConvergence.DelayBound
public import Kallenberg.Internal.FunctionalConvergence.DelayAverage
-- `import all` for the private `shift_add_eq`, `add_shift_mem_Icc`
-- and `dist_triangle_min_eq`
import all Kallenberg.Internal.FunctionalConvergence.DelayAverage
public import Kallenberg.Internal.FunctionalConvergence.TimeEquivalence
-- `import all` for the private `isWeaklyOptional_add`, `isStoppingTime_add_coe`,
-- `finite_range_add`, `dyadicRound_mono`, `tendsto_dyadicRound_nhdsGT`,
-- `aldousCondition_of_subset` and `isEquicontinuousAtTimes_of_subset`
import all Kallenberg.Internal.FunctionalConvergence.TimeEquivalence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Joint measurability of the distance process

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeDistances`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace JointDistance

/-- A function is measurable if there is a countable measurable cover on whose pieces it agrees
with measurable functions. -/
private lemma measurable_of_countable_cover {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Countable ι] (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i))
    (hcover : ∀ x, ∃ i, x ∈ s i) (f : α → β) (g : ι → α → β) (hg : ∀ i, Measurable (g i))
    (hf : ∀ i x, x ∈ s i → f x = g i x) : Measurable f := by
  intro U hU
  have hpre : f ⁻¹' U = ⋃ i, s i ∩ g i ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, hi, by rwa [← hf i x hi]⟩
    · rintro ⟨i, hi, hx⟩
      rwa [hf i x hi]
  rw [hpre]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hg i hU)

/-- The strict upper dyadic rounding is measurable on `ℝ≥0`. -/
private lemma measurable_dyadicRound (q : ℕ) : Measurable (TimeRounding.dyadicRound q) := by
  unfold TimeRounding.dyadicRound
  fun_prop

/-- Joint measurability of the distance process `(ω, s, t) ↦ ρ (X ω s, X ω t)` for a càdlàg
process whose distances at deterministic times are random variables. -/
theorem measurable_edist_joint {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoEMetricSpace S]
    {X : Ω → CadlagMap ℝ≥0 S}
    (hd : ∀ s t : ℝ≥0, Measurable fun ω ↦ edist (X ω s) (X ω t)) :
    Measurable fun p : Ω × ℝ≥0 × ℝ≥0 ↦ edist (X p.1 p.2.1) (X p.1 p.2.2) := by
  classical
  let r : ℕ → ℕ → ℝ≥0 := fun q k => ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ q
  let F : ℕ → Ω × ℝ≥0 × ℝ≥0 → ℝ≥0∞ := fun q p =>
    edist (X p.1 (TimeRounding.dyadicRound q p.2.1))
      (X p.1 (TimeRounding.dyadicRound q p.2.2))
  have hF : ∀ q, Measurable (F q) := by
    intro q
    let s : ℕ × ℕ → Set (Ω × ℝ≥0 × ℝ≥0) := fun kl =>
      {p | TimeRounding.dyadicRound q p.2.1 = r q kl.1 ∧
        TimeRounding.dyadicRound q p.2.2 = r q kl.2}
    have hs : ∀ kl, MeasurableSet (s kl) := by
      intro kl
      have h1 : Measurable fun p : Ω × ℝ≥0 × ℝ≥0 => TimeRounding.dyadicRound q p.2.1 :=
        (measurable_dyadicRound q).comp (measurable_fst.comp measurable_snd)
      have h2 : Measurable fun p : Ω × ℝ≥0 × ℝ≥0 => TimeRounding.dyadicRound q p.2.2 :=
        (measurable_dyadicRound q).comp (measurable_snd.comp measurable_snd)
      exact (h1 (measurableSet_singleton (r q kl.1))).inter
        (h2 (measurableSet_singleton (r q kl.2)))
    have hcover : ∀ p, ∃ kl : ℕ × ℕ, p ∈ s kl := by
      intro p
      refine ⟨(⌊(2 : ℝ≥0) ^ q * p.2.1⌋₊, ⌊(2 : ℝ≥0) ^ q * p.2.2⌋₊), ?_⟩
      constructor <;> simp [TimeRounding.dyadicRound, r]
    let g : ℕ × ℕ → Ω × ℝ≥0 × ℝ≥0 → ℝ≥0∞ := fun kl p =>
      edist (X p.1 (r q kl.1)) (X p.1 (r q kl.2))
    have hg : ∀ kl, Measurable (g kl) := by
      intro kl
      exact (hd (r q kl.1) (r q kl.2)).comp measurable_fst
    have hf : ∀ kl p, p ∈ s kl → F q p = g kl p := by
      intro kl p hp
      simp only [F, g]
      rw [hp.1, hp.2]
    exact measurable_of_countable_cover s hs hcover (F q) g hg hf
  have hlim : Tendsto F atTop
      (𝓝 fun p : Ω × ℝ≥0 × ℝ≥0 => edist (X p.1 p.2.1) (X p.1 p.2.2)) := by
    rw [tendsto_pi_nhds]
    intro p
    have hs : Tendsto (fun q : ℕ => TimeRounding.dyadicRound q p.2.1) atTop (𝓝[>] p.2.1) :=
      tendsto_dyadicRound_nhdsGT p.2.1
    have ht : Tendsto (fun q : ℕ => TimeRounding.dyadicRound q p.2.2) atTop (𝓝[>] p.2.2) :=
      tendsto_dyadicRound_nhdsGT p.2.2
    have hys : Tendsto (fun q : ℕ => X p.1 (TimeRounding.dyadicRound q p.2.1)) atTop
        (𝓝 (X p.1 p.2.1)) :=
      ((X p.1).isCadlag.isRightContinuous p.2.1).tendsto.comp hs
    have hyt : Tendsto (fun q : ℕ => X p.1 (TimeRounding.dyadicRound q p.2.2)) atTop
        (𝓝 (X p.1 p.2.2)) :=
      ((X p.1).isCadlag.isRightContinuous p.2.2).tendsto.comp ht
    exact hys.edist hyt
  exact measurable_of_tendsto_metrizable hF hlim

/-- The distance at two measurable random times is measurable, given joint measurability of the
distance process. -/
private lemma measurable_edist_comp {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoEMetricSpace S]
    {X : Ω → CadlagMap ℝ≥0 S}
    (hD : Measurable fun p : Ω × ℝ≥0 × ℝ≥0 => edist (X p.1 p.2.1) (X p.1 p.2.2))
    {σ τ : Ω → ℝ≥0} (hσ : Measurable σ) (hτ : Measurable τ) :
    Measurable fun ω => edist (X ω (σ ω)) (X ω (τ ω)) := by
  exact hD.comp (measurable_id.prodMk (hσ.prodMk hτ))

/-- Joint measurability of the distance at a measurable random time and its random delay. -/
private lemma measurable_delay {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoEMetricSpace S]
    {X : Ω → CadlagMap ℝ≥0 S}
    (hD : Measurable fun p : Ω × ℝ≥0 × ℝ≥0 => edist (X p.1 p.2.1) (X p.1 p.2.2))
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) =>
      min (edist (X ω (ρ ω)) (X ω (ρ ω + u.toNNReal))) 1) := by
  have hmap : Measurable fun p : ℝ × Ω =>
      (p.2, (ρ p.2, ρ p.2 + p.1.toNNReal)) :=
    measurable_snd.prodMk ((hρ.comp measurable_snd).prodMk
      ((hρ.comp measurable_snd).add (by fun_prop)))
  exact (hD.comp hmap).min measurable_const

/-- The truncated distance is bounded by a constant plus the probability that it exceeds that
constant. -/
private lemma lintegral_min_edist_le_add_measure {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Type*} [PseudoEMetricSpace S]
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

/-- Under Aldous's condition, the truncated distance at a random time and a random positive delay
tends to zero in expectation. -/
private lemma tendsto_lintegral_min_edist
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoEMetricSpace S] [MeasurableSpace S]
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

/-- Casting a stopping time along an equality of indices. -/
private lemma isStoppingTime_cast {Ω : ℕ → Type*} {S : Type*}
    [PseudoEMetricSpace S] [MeasurableSpace S]
    {m : ∀ n, MeasurableSpace (Ω n)}
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {hx : ∀ n, Measurable (X n)}
    {a : ℕ → ℕ} {j n : ℕ} (h : a j = n) (σ : Ω (a j) → ℝ≥0)
    (hσ : IsStoppingTime (CadlagMap.inducedFiltration (X (a j)) (hx (a j)))
      (fun ω => (σ ω : WithTop ℝ≥0))) :
    IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => ((h ▸ σ) ω : WithTop ℝ≥0)) := by
  subst h
  exact hσ

/-- Uniform deterministic delay estimate: under Aldous's condition for finite-range optional times
bounded by `t`, there is a positive delay `d` such that, eventually in `n`, the expectation of
`min (ρ (X n σ, X n (σ + u))) 1` is at most `b` for every finite-range optional time `σ ≤ t`
and every delay `u ≤ d`. The space `S` need not be separable, nor its σ-field the Borel one. -/
private lemma exists_uniform_delay
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoEMetricSpace S] [MeasurableSpace S]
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
    exact DelayBound.cast_sigma_eq hchoose (Classical.choose_spec h)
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
        DelayBound.finite_range_cast hk (σ k) (hσ_spec k).2.1⟩
    · rw [dite_eq_right h]
      exact ⟨isStoppingTime_const (CadlagMap.inducedFiltration (X n) (hx n)) 0,
        Set.finite_range_const⟩
  have hτ_bound : ∃ u₀, ∀ n ω, τ n ω ≤ u₀ := by
    refine ⟨t, fun n ω => ?_⟩
    dsimp only [τ]
    by_cases h : ∃ k, a k = n
    · rw [dite_eq_left h]
      exact DelayBound.cast_apply_le (Classical.choose_spec h) (σ (Classical.choose h))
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
  have hleN : (∫⁻ ω, min (edist (X (a N) ω (τ (a N) ω))
        (X (a N) ω (τ (a N) ω + delay (a N)))) 1 ∂P (a N)) ≤ b := hN N le_rfl
  have hterm : (∫⁻ ω, min (edist (X (a N) ω (τ (a N) ω))
        (X (a N) ω (τ (a N) ω + delay (a N)))) 1 ∂P (a N)) =
      ∫⁻ ω, min (edist (X (a N) ω (σ N ω)) (X (a N) ω (σ N ω + u N))) 1 ∂P (a N) := by
    rw [hτ_eval N, hdelay_eval N]
  rw [hterm] at hleN
  exact absurd hleN (not_le.mpr (hu_spec N).2)

/-- Integrated comparison of two measurable random times at distance at most `d`: if every
deterministic delay up to `2 * d` has average truncated distance at most `b` from the start, then
the two times have average truncated distance at most `3 * b`. -/
private lemma lintegral_min_edist_le_three_mul {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoEMetricSpace S]
    {X : Ω → CadlagMap ℝ≥0 S}
    (hD : Measurable fun p : Ω × ℝ≥0 × ℝ≥0 => edist (X p.1 p.2.1) (X p.1 p.2.2))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {σ τ : Ω → ℝ≥0} (hs : Measurable σ) (ht : Measurable τ) {d : ℝ≥0} (hd : 0 < d)
    (hp : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + d) {b : ℝ≥0∞}
    (hu : ∀ ρ : Ω → ℝ≥0, (ρ = σ ∨ ρ = τ) → ∀ u : ℝ≥0, u ≤ 2*d →
      (∫⁻ ω, min (edist (X ω (ρ ω)) (X ω (ρ ω + u))) 1 ∂P) ≤ b) :
    (∫⁻ ω, min (edist (X ω (σ ω)) (X ω (τ ω))) 1 ∂P) ≤ 3*b := by
  let D : Ω → ℝ≥0∞ := fun ω => min (edist (X ω (σ ω)) (X ω (τ ω))) 1
  let fσ : ℝ → Ω → ℝ≥0∞ := fun u ω =>
    min (edist (X ω (σ ω)) (X ω (σ ω + u.toNNReal))) 1
  let fτ : ℝ → Ω → ℝ≥0∞ := fun u ω =>
    min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1
  let a : Ω → ℝ := fun ω => (τ ω : ℝ) - (σ ω : ℝ)
  let I : Set ℝ := Set.Icc (0 : ℝ) (d : ℝ)
  let J : Set ℝ := Set.Icc (0 : ℝ) ((2 * d : ℝ≥0) : ℝ)
  have hσm : Measurable (Function.uncurry fσ) := measurable_delay hD hs
  have hτm : Measurable (Function.uncurry fτ) := measurable_delay hD ht
  have hDm : Measurable D := (measurable_edist_comp hD hs ht).min measurable_const
  have hmeasI : MeasurableSet I := measurableSet_Icc
  have hmeasJ : MeasurableSet J := measurableSet_Icc
  have hfτ_u : ∀ ω, Measurable fun u : ℝ => fτ u ω := fun ω =>
    hτm.comp (measurable_id.prodMk measurable_const)
  have hpoint (ω : Ω) (u : ℝ) :
      I.indicator (fun _ => D ω) u ≤
        I.indicator (fun v => fτ v ω) u +
          J.indicator (fun v => fσ v ω) (a ω + u) := by
    by_cases huI : u ∈ I
    · have hu0 : 0 ≤ u := huI.1
      have hud : u ≤ (d : ℝ) := huI.2
      have hpω := hp ω
      have hmemJ : a ω + u ∈ J := by
        dsimp only [a, J]
        exact DelayAverage.add_shift_mem_Icc hpω.1 hpω.2 hu0 hud
      rw [Set.indicator_of_mem huI, Set.indicator_of_mem huI,
        Set.indicator_of_mem hmemJ]
      have hau_nonneg : 0 ≤ a ω + u := hmemJ.1
      have hshift : σ ω + (a ω + u).toNNReal = τ ω + u.toNNReal := by
        dsimp only [a]
        exact DelayAverage.shift_add_eq hu0 hau_nonneg
      have hgoal : D ω ≤
          min (edist (X ω (σ ω)) (X ω (τ ω + u.toNNReal))) 1 +
            min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1 := by
        dsimp only [D]
        exact DelayAverage.dist_triangle_min_eq (X ω (σ ω)) (X ω (τ ω + u.toNNReal)) (X ω (τ ω))
      have hfσ_eq : fσ (a ω + u) ω =
          min (edist (X ω (σ ω)) (X ω (τ ω + u.toNNReal))) 1 := by
        dsimp only [fσ]
        rw [hshift]
      have hfτ_eq : fτ u ω =
          min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1 := rfl
      rw [← hfσ_eq, ← hfτ_eq] at hgoal
      exact hgoal.trans_eq (add_comm (fσ (a ω + u) ω) (fτ u ω))
    · simp [Set.indicator, huI]
  have hleft (ω : Ω) :
      ∫⁻ u, I.indicator (fun _ => D ω) u ∂volume = D ω * (d : ℝ≥0∞) := by
    rw [lintegral_indicator_const hmeasI (D ω), Real.volume_Icc, sub_zero]
    exact congrArg (fun x => D ω * x) (ENNReal.coe_nnreal_eq d).symm
  have hω_bound (ω : Ω) :
      D ω * (d : ℝ≥0∞) ≤
        (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
          (∫⁻ v, J.indicator (fun v => fσ v ω) v ∂volume) := by
    rw [← hleft ω]
    calc
      ∫⁻ u, I.indicator (fun _ => D ω) u ∂volume
          ≤ ∫⁻ u, (I.indicator (fun v => fτ v ω) u +
              J.indicator (fun v => fσ v ω) (a ω + u)) ∂volume :=
            lintegral_mono (hpoint ω)
      _ = (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
            (∫⁻ u, J.indicator (fun v => fσ v ω) (a ω + u) ∂volume) :=
            lintegral_add_left ((hfτ_u ω).indicator hmeasI) _
      _ = (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
            (∫⁻ v, J.indicator (fun v => fσ v ω) v ∂volume) := by
            congr 1
            exact lintegral_add_left_eq_self
              (fun v => J.indicator (fun v => fσ v ω) v) (a ω)
  let Gτ : ℝ → Ω → ℝ≥0∞ := fun u ω => I.indicator (fun v => fτ v ω) u
  let Gσ : ℝ → Ω → ℝ≥0∞ := fun u ω => J.indicator (fun v => fσ v ω) u
  have hGτm : Measurable (Function.uncurry Gτ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ I} := hmeasI.preimage measurable_fst
    have heq : Function.uncurry Gτ =
        ({p : ℝ × Ω | p.1 ∈ I}).indicator (Function.uncurry fτ) := by
      funext p
      by_cases hp : p.1 ∈ I <;> simp [Function.uncurry, Gτ, Set.indicator, hp]
    rw [heq]
    exact hτm.indicator hset
  have hGσm : Measurable (Function.uncurry Gσ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ J} := hmeasJ.preimage measurable_fst
    have heq : Function.uncurry Gσ =
        ({p : ℝ × Ω | p.1 ∈ J}).indicator (Function.uncurry fσ) := by
      funext p
      by_cases hp : p.1 ∈ J <;> simp [Function.uncurry, Gσ, Set.indicator, hp]
    rw [heq]
    exact hσm.indicator hset
  have hTτm : Measurable fun ω => ∫⁻ u, Gτ u ω ∂volume := hGτm.lintegral_prod_left
  have hTσm : Measurable fun ω => ∫⁻ u, Gσ u ω ∂volume := hGσm.lintegral_prod_left
  have hinnerτ (u : ℝ) :
      ∫⁻ ω, Gτ u ω ∂P = I.indicator (fun _ => ∫⁻ ω, fτ u ω ∂P) u := by
    by_cases huI : u ∈ I
    · rw [Set.indicator_of_mem huI]
      apply lintegral_congr
      intro ω
      dsimp only [Gτ]
      exact Set.indicator_of_mem huI _
    · rw [Set.indicator_of_notMem huI]
      have hzero : (fun ω => Gτ u ω) = fun _ => 0 := by
        funext ω
        dsimp only [Gτ]
        exact Set.indicator_of_notMem huI _
      rw [hzero]
      simp
  have hinnerσ (u : ℝ) :
      ∫⁻ ω, Gσ u ω ∂P = J.indicator (fun _ => ∫⁻ ω, fσ u ω ∂P) u := by
    by_cases huJ : u ∈ J
    · rw [Set.indicator_of_mem huJ]
      apply lintegral_congr
      intro ω
      dsimp only [Gσ]
      exact Set.indicator_of_mem huJ _
    · rw [Set.indicator_of_notMem huJ]
      have hzero : (fun ω => Gσ u ω) = fun _ => 0 := by
        funext ω
        dsimp only [Gσ]
        exact Set.indicator_of_notMem huJ _
      rw [hzero]
      simp
  have hboundτ (u : ℝ) :
      ∫⁻ ω, Gτ u ω ∂P ≤ I.indicator (fun _ => b) u := by
    rw [hinnerτ u]
    by_cases huI : u ∈ I
    · rw [Set.indicator_of_mem huI, Set.indicator_of_mem huI]
      have hut : u.toNNReal ≤ 2 * d := by
        have h1 : u.toNNReal ≤ (d : ℝ≥0) := by
          have h2 : u.toNNReal ≤ (d : ℝ).toNNReal := Real.toNNReal_le_toNNReal huI.2
          simpa using h2
        calc u.toNNReal ≤ d := h1
          _ ≤ 2 * d := by
            rw [two_mul]
            exact le_add_right le_rfl
      exact hu τ (Or.inr rfl) u.toNNReal hut
    · rw [Set.indicator_of_notMem huI, Set.indicator_of_notMem huI]
  have hboundσ (u : ℝ) :
      ∫⁻ ω, Gσ u ω ∂P ≤ J.indicator (fun _ => b) u := by
    rw [hinnerσ u]
    by_cases huJ : u ∈ J
    · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
      have hut : u.toNNReal ≤ 2 * d := by
        have h2 : u.toNNReal ≤ (((2 * d : ℝ≥0) : ℝ)).toNNReal :=
          Real.toNNReal_le_toNNReal huJ.2
        rw [Real.toNNReal_coe] at h2
        exact h2
      exact hu σ (Or.inl rfl) u.toNNReal hut
    · rw [Set.indicator_of_notMem huJ, Set.indicator_of_notMem huJ]
  have htermτ_le :
      (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume) ≤ b * (d : ℝ≥0∞) := by
    calc
      (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume)
          ≤ ∫⁻ u, I.indicator (fun _ => b) u ∂volume :=
            lintegral_mono hboundτ
      _ = b * volume I := lintegral_indicator_const hmeasI b
      _ = b * (d : ℝ≥0∞) := by
        rw [Real.volume_Icc, sub_zero]
        exact congrArg (fun x => b * x) (ENNReal.coe_nnreal_eq d).symm
  have htermσ_le :
      (∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume) ≤ b * (2 * d : ℝ≥0∞) := by
    calc
      (∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume)
          ≤ ∫⁻ u, J.indicator (fun _ => b) u ∂volume :=
            lintegral_mono hboundσ
      _ = b * volume J := lintegral_indicator_const hmeasJ b
      _ = b * (2 * d : ℝ≥0∞) := by
        rw [Real.volume_Icc, sub_zero]
        exact congrArg (fun x => b * x) (ENNReal.coe_nnreal_eq (2 * d)).symm
  have hswapτ :
      (∫⁻ ω, ∫⁻ u, Gτ u ω ∂volume ∂P) =
        ∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P) (f := Gτ) hGτm.aemeasurable).symm
  have hswapσ :
      (∫⁻ ω, ∫⁻ u, Gσ u ω ∂volume ∂P) =
        ∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P) (f := Gσ) hGσm.aemeasurable).symm
  have hmain : (∫⁻ ω, D ω ∂P) * (d : ℝ≥0∞) ≤
      b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) := by
    calc
      (∫⁻ ω, D ω ∂P) * (d : ℝ≥0∞)
          = ∫⁻ ω, D ω * (d : ℝ≥0∞) ∂P := (lintegral_mul_const _ hDm).symm
      _ ≤ ∫⁻ ω, (∫⁻ u, Gτ u ω ∂volume) + (∫⁻ v, Gσ v ω ∂volume) ∂P :=
            lintegral_mono hω_bound
      _ = (∫⁻ ω, ∫⁻ u, Gτ u ω ∂volume ∂P) +
            (∫⁻ ω, ∫⁻ v, Gσ v ω ∂volume ∂P) :=
            lintegral_add_left hTτm _
      _ = (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume) +
            (∫⁻ v, ∫⁻ ω, Gσ v ω ∂P ∂volume) := by
            rw [hswapτ, hswapσ]
      _ ≤ b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) :=
            add_le_add htermτ_le htermσ_le
  have hrhs : b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) =
      (3 * b) * (d : ℝ≥0∞) := by
    rw [← mul_add]
    ring
  have hdpos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) := ENNReal.coe_pos.mpr hd
  have hdne : (d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hcancel : (∫⁻ ω, D ω ∂P) ≤ 3 * b := by
    apply (ENNReal.mul_le_mul_iff_left hdpos.ne' hdne).mp
    exact hmain.trans hrhs.le
  exact hcancel

/-- A stopping time is weakly optional. -/
private lemma isWeaklyOptional_of_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    IsWeaklyOptional F τ :=
  fun t _ => hτ.measurableSet_lt t

private lemma aldousCondition_of_isEquicontinuousAtTimes
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoEMetricSpace S]
    {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}
    (hD : ∀ n, Measurable fun p : Ω n × ℝ≥0 × ℝ≥0 => edist (X n p.1 p.2.1) (X n p.1 p.2.2))
    {𝓣 : ∀ n, Set (Ω n → ℝ≥0)}
    (hc : IsEquicontinuousAtTimes X P 𝓣)
    (hmeas : ∀ n, ∀ ρ ∈ 𝓣 n, Measurable ρ)
    (hadd : ∀ n, ∀ ρ ∈ 𝓣 n, ∀ r : ℝ≥0, 0 < r → (fun ω => ρ ω + r) ∈ 𝓣 n) :
    AldousCondition X P 𝓣 := by
  intro τ hτ hbound h hh hlim ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨u, hu⟩ := hbound
  let e : ℝ≥0∞ := min ε 1
  have he0 : 0 < e := lt_min hε zero_lt_one
  have he_le : e ≤ 1 := min_le_right _ _
  have he_ne_top : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he_le
  have he_ne_zero : e ≠ 0 := he0.ne'
  let c : ℝ≥0∞ := e * a
  have hc0 : 0 < c := ENNReal.mul_pos he_ne_zero ha.ne'
  let T : ℝ≥0 := u + 1
  have hTpos : 0 < T := by dsimp [T]; positivity
  let Sfun : ℝ≥0 → ℕ → ℝ≥0∞ := fun d n =>
    ⨆ (σ ∈ 𝓣 n) (τ' ∈ 𝓣 n)
      (_ : ∀ ω, σ ω ≤ τ' ω ∧ τ' ω ≤ σ ω + d ∧ τ' ω ≤ T),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ' ω))) 1 ∂P n
  have hlimT : Tendsto (fun d : ℝ≥0 => limsup (fun n => Sfun d n) atTop) (𝓝[>] 0) (𝓝 0) :=
    hc T hTpos
  have hmem : ∀ᶠ d in 𝓝[>] (0 : ℝ≥0), limsup (fun n => Sfun d n) atTop < c :=
    (tendsto_order.1 hlimT).2 c hc0
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hmem
  obtain ⟨u0, hu0, hsub⟩ := hmem
  have hu0pos : 0 < u0 := hu0
  let d0 : ℝ≥0 := u0 / 2
  have hd0pos : 0 < d0 := by dsimp [d0]; exact half_pos hu0pos
  have hd0lt : d0 < u0 := by dsimp [d0]; exact half_lt_self hu0pos
  have hbdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≥ x1) (fun n => Sfun d0 n) :=
    ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩
  have hevent : ∀ᶠ n in atTop, Sfun d0 n < c :=
    eventually_lt_of_limsup_lt (hsub ⟨hd0pos, hd0lt⟩) hbdd
  have hh_ev : ∀ᶠ n in atTop, h n < d0 := (tendsto_order.1 hlim).2 d0 hd0pos
  have hh_ev1 : ∀ᶠ n in atTop, h n < 1 := (tendsto_order.1 hlim).2 1 zero_lt_one
  filter_upwards [hevent, hh_ev, hh_ev1] with n hSn hhd hh1
  let σfun : Ω n → ℝ≥0 := τ n
  let ρfun : Ω n → ℝ≥0 := fun ω => τ n ω + h n
  have hσmem : σfun ∈ 𝓣 n := hτ n
  have hρmem : ρfun ∈ 𝓣 n := hadd n (τ n) (hτ n) (h n) (hh n)
  have hpair : ∀ ω, σfun ω ≤ ρfun ω ∧ ρfun ω ≤ σfun ω + d0 ∧ ρfun ω ≤ T := by
    intro ω
    refine ⟨?_, ?_, ?_⟩
    · dsimp [σfun, ρfun]; exact le_add_of_nonneg_right zero_le
    · dsimp [σfun, ρfun]; exact add_le_add_right hhd.le (τ n ω)
    · dsimp [σfun, ρfun, T]
      exact add_le_add (hu n ω) hh1.le
  have hinner : (∫⁻ ω, min (edist (X n ω (σfun ω)) (X n ω (ρfun ω))) 1 ∂P n) ≤ Sfun d0 n := by
    dsimp only [Sfun]
    exact le_iSup_of_le σfun (le_iSup_of_le hσmem
      (le_iSup_of_le ρfun (le_iSup_of_le hρmem (le_iSup_of_le hpair le_rfl))))
  let f : Ω n → ℝ≥0∞ := fun ω => min (edist (X n ω (σfun ω)) (X n ω (ρfun ω))) 1
  have hτmeas : Measurable (τ n) := hmeas n (τ n) (hτ n)
  have hρmeas : Measurable ρfun := hmeas n ρfun hρmem
  have hfmeas : Measurable f :=
    (measurable_edist_comp (hD n) hτmeas hρmeas).min measurable_const
  have hmarkov : e * P n {ω | e ≤ f ω} ≤ ∫⁻ ω, f ω ∂P n :=
    mul_meas_ge_le_lintegral₀ hfmeas.aemeasurable e
  have hsub_event : {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} ⊆ {ω | e ≤ f ω} := by
    intro ω hω
    have hω' : ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n)) := hω
    dsimp only [f, e, σfun, ρfun]
    exact min_le_min hω' le_rfl
  have hbound_meas : e * P n {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} ≤ e * a := by
    calc e * P n {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))}
        ≤ e * P n {ω | e ≤ f ω} := by gcongr
      _ ≤ ∫⁻ ω, f ω ∂P n := hmarkov
      _ ≤ Sfun d0 n := hinner
      _ ≤ c := hSn.le
      _ = e * a := rfl
  exact (ENNReal.mul_le_mul_iff_right he_ne_zero he_ne_top).mp hbound_meas

/-- Under Aldous's condition for finite-range optional times, the equicontinuity at weakly optional
times holds. -/
private lemma isEquicontinuousAtTimes_of_aldousCondition
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoEMetricSpace S] [MeasurableSpace S]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    (hD : ∀ n, Measurable fun p : Ω n × ℝ≥0 × ℝ≥0 => edist (X n p.1 p.2.1) (X n p.1 p.2.2))
    (hAld : AldousCondition X P
      (fun n => {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})) :
    IsEquicontinuousAtTimes X P
      (fun n => {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0))}) := by
  intro t ht
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  let b : ℝ≥0∞ := min 1 (a / 4)
  have hb0 : 0 < b := lt_min zero_lt_one (ENNReal.div_pos_iff.mpr ⟨ha.ne', by simp⟩)
  have h3b_le : 3 * b ≤ a := by
    by_cases hatop : a = ⊤
    · simp [b, hatop]
    · have h4 : a / 4 = ((a.toNNReal / 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hatop]
        norm_num [div_eq_mul_inv]
      have hx3 : (3 : ℝ≥0) * (a.toNNReal / 4) ≤ a.toNNReal := by
        have h4x : (4 : ℝ≥0) * (a.toNNReal / 4) = a.toNNReal := by
          rw [div_eq_mul_inv]
          rw [mul_comm a.toNNReal 4⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        calc (3 : ℝ≥0) * (a.toNNReal / 4) ≤ 4 * (a.toNNReal / 4) := by
              gcongr
              norm_num
          _ = a.toNNReal := h4x
      calc 3 * b ≤ 3 * (a / 4) := by gcongr; exact min_le_right _ _
        _ = ((3 * (a.toNNReal / 4) : ℝ≥0) : ℝ≥0∞) := by
            rw [h4]
            rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num]
            rw [ENNReal.coe_mul]
        _ ≤ (a.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hx3
        _ = a := ENNReal.coe_toNNReal hatop
  obtain ⟨d, hd0, hgood⟩ := exists_uniform_delay hx hAld (t + 1) hb0
  let δ : ℝ≥0 := min 1 (d / 4)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  let 𝓣weak : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  let Sweak : ℝ≥0 → ℕ → ℝ≥0∞ := fun h n =>
    ⨆ (σ ∈ 𝓣weak n) (τ ∈ 𝓣weak n)
      (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n
  change ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), limsup (fun n => Sweak h n) atTop ≤ a
  have hδevent : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h ∧ h < δ := by
    have hIio : Set.Iio δ ∈ 𝓝[>] (0 : ℝ≥0) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ0)
    filter_upwards [hIio, self_mem_nhdsWithin] with h hhδ hhpos
    exact ⟨hhpos, hhδ⟩
  filter_upwards [hδevent] with h hhI
  rcases hhI with ⟨hhpos, hhδ⟩
  have hh_le_d4 : h ≤ d / 4 := le_of_lt (hhδ.trans_le (min_le_right _ _))
  have hh_le_one : h ≤ 1 := le_of_lt (hhδ.trans_le (min_le_left _ _))
  have h4h_le_d : 4 * h ≤ d := by
    calc 4 * h ≤ 4 * (d / 4) := by gcongr
      _ = d := by ring
  apply limsup_le_of_le (⟨0, fun _ _ => zero_le⟩)
  filter_upwards [hgood] with n hn
  change (⨆ (σ ∈ 𝓣weak n) (τ ∈ 𝓣weak n)
      (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n) ≤ a
  refine iSup_le fun σ => iSup_le fun hσ => iSup_le fun τ => iSup_le fun hτ =>
    iSup_le fun hpair => ?_
  have hσ_le_t1 : ∀ ω, σ ω ≤ t + 1 := fun ω =>
    (le_trans (hpair ω).1 (hpair ω).2.2).trans (le_add_of_nonneg_right zero_le)
  have hτ_le_t1 : ∀ ω, τ ω ≤ t + 1 := fun ω =>
    (hpair ω).2.2.trans (le_add_of_nonneg_right zero_le)
  have hσ_le_t : ∀ ω, σ ω ≤ t := fun ω => le_trans (hpair ω).1 (hpair ω).2.2
  have hτ_le_t : ∀ ω, τ ω ≤ t := fun ω => (hpair ω).2.2
  let sigmaQ : ℕ → Ω n → ℝ≥0 := fun q ω => TimeRounding.dyadicRound q (σ ω)
  let tauQ : ℕ → Ω n → ℝ≥0 := fun q ω => TimeRounding.dyadicRound q (τ ω)
  have hσQ_stop : ∀ q, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (sigmaQ q ω : WithTop ℝ≥0)) := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hσ hσ_le_t1).1
  have hσQ_range : ∀ q, (Set.range (sigmaQ q)).Finite := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hσ hσ_le_t1).2
  have hτQ_stop : ∀ q, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (tauQ q ω : WithTop ℝ≥0)) := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hτ hτ_le_t1).1
  have hτQ_range : ∀ q, (Set.range (tauQ q)).Finite := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hτ hτ_le_t1).2
  have hσQ_meas : ∀ q, Measurable (sigmaQ q) := fun q =>
    TimeRounding.measurable_of_isWeaklyOptional
      (isWeaklyOptional_of_isStoppingTime (hσQ_stop q))
  have hτQ_meas : ∀ q, Measurable (tauQ q) := fun q =>
    TimeRounding.measurable_of_isWeaklyOptional
      (isWeaklyOptional_of_isStoppingTime (hτQ_stop q))
  let F : ℕ → Ω n → ℝ≥0∞ := fun q ω =>
    min (edist (X n ω (sigmaQ q ω)) (X n ω (tauQ q ω))) 1
  have hpow_tend : Tendsto (fun q : ℕ => (1 / 2 : ℝ≥0) ^ q) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hpow_event : ∀ᶠ q : ℕ in atTop, (1 / 2 : ℝ≥0) ^ q ≤ h :=
    ((tendsto_order.1 hpow_tend).2 h hhpos).mono fun q hq => hq.le
  have hF_meas : ∀ q, Measurable (F q) := by
    intro q
    exact (measurable_edist_comp (hD n) (hσQ_meas q) (hτQ_meas q)).min measurable_const
  have hF_bound : ∀ q, ∀ᵐ ω ∂P n, F q ω ≤ 1 := fun q =>
    Filter.Eventually.of_forall fun ω => min_le_right _ _
  have hF_fin : ∫⁻ ω, (1 : ℝ≥0∞) ∂P n ≠ ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_ne_top
  have hF_lim : ∀ᵐ ω ∂P n,
      Tendsto (fun q => F q ω) atTop
        (𝓝 (min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1)) := by
    filter_upwards with ω
    have hσcont : Tendsto (fun t : ℝ≥0 => X n ω t) (𝓝[>] (σ ω))
        (𝓝 (X n ω (σ ω))) := (X n ω).isCadlag.isRightContinuous (σ ω)
    have hτcont : Tendsto (fun t : ℝ≥0 => X n ω t) (𝓝[>] (τ ω))
        (𝓝 (X n ω (τ ω))) := (X n ω).isCadlag.isRightContinuous (τ ω)
    have hσlim : Tendsto (fun q : ℕ => X n ω (sigmaQ q ω)) atTop
        (𝓝 (X n ω (σ ω))) :=
      Filter.Tendsto.comp hσcont (tendsto_dyadicRound_nhdsGT (σ ω))
    have hτlim : Tendsto (fun q : ℕ => X n ω (tauQ q ω)) atTop
        (𝓝 (X n ω (τ ω))) :=
      Filter.Tendsto.comp hτcont (tendsto_dyadicRound_nhdsGT (τ ω))
    exact (hσlim.edist hτlim).min tendsto_const_nhds
  have hDCT : Tendsto (fun q => ∫⁻ ω, F q ω ∂P n) atTop
      (𝓝 (∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n)) :=
    tendsto_lintegral_filter_of_dominated_convergence' (μ := P n) (l := atTop)
      (F := F) (f := fun ω => min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1)
      (bound := fun _ => 1)
      (Filter.Eventually.of_forall fun q => (hF_meas q).aemeasurable)
      (Filter.Eventually.of_forall hF_bound)
      hF_fin hF_lim
  apply le_of_tendsto hDCT
  filter_upwards [hpow_event] with q hq
  have hσQ_le_t1 : ∀ ω, sigmaQ q ω ≤ t + 1 := fun ω => by
    calc sigmaQ q ω ≤ σ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (σ ω)).2
      _ ≤ t + h := by gcongr; exact hσ_le_t ω
      _ ≤ t + 1 := by gcongr
  have hτQ_le_t1 : ∀ ω, tauQ q ω ≤ t + 1 := fun ω => by
    calc tauQ q ω ≤ τ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (τ ω)).2
      _ ≤ t + h := by gcongr; exact hτ_le_t ω
      _ ≤ t + 1 := by gcongr
  have hpq : ∀ ω, sigmaQ q ω ≤ tauQ q ω ∧ tauQ q ω ≤ sigmaQ q ω + 2 * h := by
    intro ω
    refine ⟨dyadicRound_mono q (hpair ω).1, ?_⟩
    calc tauQ q ω ≤ τ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (τ ω)).2
      _ ≤ τ ω + h := by gcongr
      _ ≤ (σ ω + h) + h := by gcongr; exact (hpair ω).2.1
      _ = σ ω + 2 * h := by ring
      _ ≤ sigmaQ q ω + 2 * h := by gcongr; exact (TimeRounding.dyadicRound_bounds q (σ ω)).1.le
  have hd2 : 0 < 2 * h := by positivity
  have hu : ∀ ρ : Ω n → ℝ≥0, (ρ = sigmaQ q ∨ ρ = tauQ q) → ∀ u : ℝ≥0, u ≤ 2 * (2 * h) →
      (∫⁻ ω, min (edist (X n ω (ρ ω)) (X n ω (ρ ω + u))) 1 ∂P n) ≤ b := by
    intro ρ hρ u hu_le
    have hu_d : u ≤ d := by
      have h2 : 2 * (2 * h) = 4 * h := by ring
      calc u ≤ 2 * (2 * h) := hu_le
        _ = 4 * h := h2
        _ ≤ d := h4h_le_d
    rcases hρ with rfl | rfl
    · exact hn (sigmaQ q) (hσQ_stop q) (hσQ_range q) hσQ_le_t1 u hu_d
    · exact hn (tauQ q) (hτQ_stop q) (hτQ_range q) hτQ_le_t1 u hu_d
  have havg := lintegral_min_edist_le_three_mul (hD n) (hσQ_meas q) (hτQ_meas q) hd2 hpq hu
  exact havg.trans h3b_le

end JointDistance

section OptionalTimesTarget

/-- [kallenberg2021], Lemma 23.12, in a metric space that need not be separable: when the
distances `ρ (X n s, X n t)` at deterministic times are random variables, the Aldous condition and
the equicontinuity at times are equivalent, for finite-range optional times as well as for optional
times and weakly optional times. -/
theorem aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n))
    (hd : ∀ n (s t : ℝ≥0), Measurable fun ω ↦ edist (X n ω s) (X n ω t)) :
    [AldousCondition X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      AldousCondition X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      AldousCondition X P fun n ↦ {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      IsEquicontinuousAtTimes X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}].TFAE := by
  let 𝓣₁ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite}
  let 𝓣₂ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  let 𝓣₃ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  change [AldousCondition X P 𝓣₁, AldousCondition X P 𝓣₂, AldousCondition X P 𝓣₃,
    IsEquicontinuousAtTimes X P 𝓣₁, IsEquicontinuousAtTimes X P 𝓣₂,
    IsEquicontinuousAtTimes X P 𝓣₃].TFAE
  have hD : ∀ n, Measurable fun p : Ω n × ℝ≥0 × ℝ≥0 => edist (X n p.1 p.2.1) (X n p.1 p.2.2) :=
    fun n => JointDistance.measurable_edist_joint (hd n)
  tfae_have 3 → 2 := by
    intro h3
    exact aldousCondition_of_subset
      (fun n τ hτ => JointDistance.isWeaklyOptional_of_isStoppingTime hτ) h3
  tfae_have 2 → 1 := by
    intro h2
    exact aldousCondition_of_subset (fun n τ hτ => hτ.1) h2
  tfae_have 6 → 5 := by
    intro h6
    exact isEquicontinuousAtTimes_of_subset
      (fun n τ hτ => JointDistance.isWeaklyOptional_of_isStoppingTime hτ) h6
  tfae_have 5 → 4 := by
    intro h5
    exact isEquicontinuousAtTimes_of_subset (fun n τ hτ => hτ.1) h5
  tfae_have 1 → 6 := by
    intro h1
    exact JointDistance.isEquicontinuousAtTimes_of_aldousCondition hX hD h1
  tfae_have 6 → 3 := by
    intro h6
    exact JointDistance.aldousCondition_of_isEquicontinuousAtTimes hD h6
      (fun n ρ hρ => TimeRounding.measurable_of_isWeaklyOptional hρ)
      (fun n ρ hρ r hr => isWeaklyOptional_add hρ hr)
  tfae_have 4 → 1 := by
    intro h4
    exact JointDistance.aldousCondition_of_isEquicontinuousAtTimes hD h4
      (fun n ρ hρ => TimeRounding.measurable_of_isWeaklyOptional
        (JointDistance.isWeaklyOptional_of_isStoppingTime hρ.1))
      (fun n ρ hρ r hr => ⟨isStoppingTime_add_coe hρ.1 hr, finite_range_add hρ.2 r⟩)
  tfae_finish

end OptionalTimesTarget

end Kallenberg.Internal.FunctionalConvergence
