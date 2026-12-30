/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Internal.Compensator.Meyer
public import Kallenberg.Internal.Compensator.NaturalProcesses
public import Kallenberg.Internal.Compensator.AccessibleTimes
public import Kallenberg.Internal.Compensator.PredictableTimeCriteria
public import Kallenberg.Internal.Compensator.DualPredictable
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Mathlib.Data.Rat.Denumerable
import all Kallenberg.Internal.Compensator.DualPredictable

/-! # Auxiliary results ([kallenberg2021], 10.17)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.JumpDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 3700

namespace Kallenberg.Internal.Compensator

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {ξ : Ω → Measure ℝ≥0}

omit [𝓕.IsRightContinuous] in
/-- For real-valued processes, adaptedness implies strong adaptedness. -/
private lemma node_stronglyAdapted_of_adapted {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    StronglyAdapted 𝓕 X :=
  fun t ↦ (hX t).stronglyMeasurable

/-- A right-continuous process measurable at each time is jointly measurable up to each fixed
time, with respect to the σ-field at that time. -/
private lemma node_measurable_uncurry_of_isRightContinuous' {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

omit [𝓕.IsRightContinuous] in
/-- An adapted right-continuous process is progressive. -/
private lemma node_isProgressive_of_adapted_isRightContinuous' {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  exact node_measurable_uncurry_of_isRightContinuous'
    (fun s hs ↦ (hX s).mono (𝓕.mono hs) le_rfl) hrc

/-- The stopped time `min t τ` never exceeds `t`. -/
private lemma node_untopA_min_le (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) τ).untopA ≤ t := by
  cases τ with
  | top =>
    rw [min_top_right]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑t) ≤ t
    rw [WithTop.untopD_coe]
  | coe c =>
    rw [show min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min t c) from WithTop.coe_min t c]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min t c)) ≤ t
    rw [WithTop.untopD_coe]
    exact min_le_left _ _

/-- `min t τ` is monotone in `t` for the untopA value. -/
private lemma node_untopA_min_mono {s t : ℝ≥0} (hst : s ≤ t) (τ : WithTop ℝ≥0) :
    (min (s : WithTop ℝ≥0) τ).untopA ≤ (min (t : WithTop ℝ≥0) τ).untopA := by
  cases τ with
  | top =>
    rw [min_top_right, min_top_right]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑s) ≤
      WithTop.untopD (Classical.arbitrary ℝ≥0) (↑t)
    rw [WithTop.untopD_coe, WithTop.untopD_coe]
    exact hst
  | coe c =>
    rw [show min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min s c) from WithTop.coe_min s c,
      show min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ↑(min t c) from WithTop.coe_min t c]
    change WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min s c)) ≤
      WithTop.untopD (Classical.arbitrary ℝ≥0) (↑(min t c))
    rw [WithTop.untopD_coe, WithTop.untopD_coe]
    exact min_le_min hst le_rfl

/-- Stopping a right-continuous path preserves right-continuity. -/
private lemma node_isRightContinuous_stoppedProcess' {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) :
    IsRightContinuous fun t ↦ stoppedProcess X τ t ω := by
  intro a
  rcases hτ : τ ω with _ | c
  · have hfun : (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω := by
      funext t
      simp only [stoppedProcess, hτ]
      rfl
    rw [hfun]
    exact hrc a
  · by_cases hac : a < c
    · have ha_eq : stoppedProcess X τ a ω = X a ω := by
        have h : (a : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hac.le
        rw [stoppedProcess_eq_of_le h]
      have hfun : (fun t : ℝ≥0 ↦ X t ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [Ioo_mem_nhdsGT hac] with t ht
        have h : (t : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 ht.2.le
        exact (stoppedProcess_eq_of_le h).symm
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact hrc a |>.congr' hfun
    · have hca : c ≤ a := le_of_not_gt hac
      have ha_eq : stoppedProcess X τ a ω = X c ω := by
        have h : τ ω ≤ (a : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hca
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      have hfun : (fun _ : ℝ≥0 ↦ X c ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h : τ ω ≤ (t : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 (hca.trans ht.le)
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact tendsto_const_nhds.congr' hfun

omit [𝓕.IsRightContinuous] in
/-- Stopping an increasing process at a stopping time gives an increasing process. -/
private lemma node_isIncreasingProcess_stoppedProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    IsIncreasingProcess 𝓕 (stoppedProcess A ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hprog : IsProgressive 𝓕 (stoppedProcess A ρ) :=
      ((node_isProgressive_of_adapted_isRightContinuous' hA.adapted hA.isRightContinuous).isStronglyProgressive.stoppedProcess hρ).isProgressive
    exact hprog.adapted
  · intro ω
    simp [stoppedProcess, hA.zero ω]
  · intro ω s t hst
    exact hA.mono ω (node_untopA_min_mono hst (ρ ω))
  · intro ω
    exact node_isRightContinuous_stoppedProcess' (hA.isRightContinuous ω) ρ

omit [𝓕.IsRightContinuous] in
/-- An increasing process with an integrable terminal value is a sub-martingale. -/
private lemma node_submartingale_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    Submartingale A 𝓕 P := by
  have hStrong : StronglyAdapted 𝓕 A := node_stronglyAdapted_of_adapted hA.adapted
  have hnonneg : ∀ t ω, 0 ≤ A t ω := by
    intro t ω
    simpa [hA.zero ω] using hA.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
  have hint_t : ∀ t, Integrable (A t) P := by
    intro t
    have hmeas : AEStronglyMeasurable (A t) P :=
      ((hStrong t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
    have hlint : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂P < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hint
      exact le_iSup (fun s ↦ ENNReal.ofReal (A s ω)) t
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall fun ω ↦ hnonneg t ω)).mp hlint.ne
  refine ⟨hStrong, fun s t hst ↦ ?_, hint_t⟩
  have hcond : P[A s | 𝓕 s] = A s :=
    condExp_of_stronglyMeasurable (𝓕.le s) (hStrong s) (hint_t s)
  have hmono : P[A s | 𝓕 s] ≤ᵐ[P] P[A t | 𝓕 s] :=
    condExp_mono (hint_t s) (hint_t t)
      (Filter.Eventually.of_forall fun ω ↦ hA.mono ω hst)
  rwa [hcond] at hmono

omit [𝓕.IsRightContinuous] in
/-- For real-valued adapted processes, the stopping-time σ-field of a stopping time is contained in
the ambient σ-field. -/
private lemma node_ambientSpace_le_ambient {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    hσ.ambientSpace ≤ m := fun _ hA => hA.1

omit [𝓕.IsRightContinuous] in
/-- A stopping time is measurable for the ambient σ-field. -/
private lemma node_measurable_of_isStoppingTime {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) : Measurable σ := by
  refine measurable_of_Iic fun x => ?_
  cases x with
  | top => simp
  | coe t => exact (𝓕.le t) _ (hσ t)

omit [𝓕.IsRightContinuous] in
/-- For an optional time, the event that it is finite belongs to its σ-field. -/
private lemma node_measurableSet_lt_top_ambientSpace {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
  refine ⟨?_, fun t => ?_⟩
  · have hset : {ω | τ ω < ⊤} =
        ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        cases hτm : τ ω with
        | top => simp [hτm] at h
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_ge r
          refine ⟨n, ?_⟩
          exact WithTop.coe_le_coe.mpr hn
      · rintro ⟨n, hn⟩
        exact hn.trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
    rw [hset]
    exact MeasurableSet.iUnion fun n => (𝓕.le (n : ℝ≥0)) _ (hτ (n : ℝ≥0))
  · have hset : {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_lt (WithTop.coe_lt_top t), h⟩⟩
    rw [hset]
    exact hτ t

omit [𝓕.IsRightContinuous] in
/-- For optional times `σ` and `τ`, the event `{σ = τ}` belongs to `𝓕_τ`. -/
private lemma node_measurableSet_time_eq {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | σ ω = τ ω} := by
  have h1 : MeasurableSet[hτ.ambientSpace] {ω | σ ω ≤ τ ω} :=
    (Kallenberg.measurableSet_ambientSpace_inter_le hσ hτ).2.1
  have h2 : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≤ σ ω} :=
    (Kallenberg.measurableSet_ambientSpace_inter_le hτ hσ).1
  convert h1.inter h2 using 1
  ext ω
  constructor
  · intro h
    exact ⟨le_of_eq h, le_of_eq h.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₁ h₂

omit [𝓕.IsRightContinuous] in
/-- The graph of a measurable map into `WithTop ℝ≥0` is measurable in the product σ-field. -/
private lemma node_measurableSet_graph_of_stoppingTime {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    MeasurableSet {p : ℝ≥0 × Ω | σ p.2 = (p.1 : WithTop ℝ≥0)} := by
  have hσm : Measurable σ := node_measurable_of_isStoppingTime hσ
  let F : ℝ≥0 × Ω → ℝ≥0 := fun p => (σ p.2).untopD 0
  have hF : Measurable F := (hσm.comp measurable_snd).untopD 0
  have hne : MeasurableSet {p : ℝ≥0 × Ω | σ p.2 ≠ ⊤} :=
    ((hσm.comp measurable_snd) (measurableSet_singleton ⊤)).compl
  have hdiag : MeasurableSet {p : ℝ≥0 × Ω | F p = p.1} :=
    measurableSet_diagonal.preimage (hF.prodMk measurable_fst)
  convert hne.inter hdiag using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, F]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro htop
      rw [htop] at h
      exact WithTop.coe_ne_top h.symm
    · rw [h, WithTop.untopD_coe]
  · rintro ⟨hne_p, heq⟩
    cases hsp : σ p.2 with
    | top => exact absurd hsp hne_p
    | coe t =>
      rw [hsp] at heq
      simp only [WithTop.untopD_coe] at heq
      rw [heq]

/-- A boundedly finite time random measure has finite mass on `(0, t]`. -/
private lemma node_mass_Ioc_lt_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω (Set.Ioc 0 t) < ⊤ :=
  (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)

/-- A boundedly finite time random measure has finite mass on `(0, t)`. -/
private lemma node_mass_Ioo_ne_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω (Set.Ioo 0 t) ≠ ⊤ := by
  have hsub : Set.Ioo (0 : ℝ≥0) t ⊆ Set.Ioc 0 t := fun _ hx => ⟨hx.1, hx.2.le⟩
  exact ne_top_of_le_ne_top (node_mass_Ioc_lt_top hξ ω t).ne (measure_mono hsub)

/-- A singleton has finite mass under a time random measure. -/
private lemma node_mass_singleton_lt_top {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω)
    (t : ℝ≥0) : ξ ω {t} < ⊤ := by
  by_cases ht : t = 0
  · subst t
    rw [hξ.measure_zero ω]
    exact ENNReal.zero_lt_top
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hsub : ({t} : Set ℝ≥0) ⊆ Set.Ioc 0 t := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨htpos, le_rfl⟩
    exact (measure_mono hsub).trans_lt (node_mass_Ioc_lt_top hξ ω t)

/-- The process `t ↦ ξ (0, t]` is nondecreasing for a time random measure. -/
private lemma node_massProcess_mono {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω) :
    Monotone fun t : ℝ≥0 => massProcess ξ t ω := by
  intro s t hst
  exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω t).ne
    (measure_mono (Set.Ioc_subset_Ioc_right hst))

/-- The left limit of the path of `massProcess ξ` at a positive time. -/
private lemma node_leftLim_massProcess {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Function.leftLim (fun s ↦ massProcess ξ s ω) t = (ξ ω (Set.Ioo 0 t)).toReal := by
  have hXmono : Monotone (fun s : ℝ≥0 ↦ massProcess ξ s ω) :=
    node_massProcess_mono hξ ω
  obtain ⟨u, hu_strict, hu_mem, hu_tend⟩ :=
    exists_seq_strictMono_tendsto' (y := (0 : ℝ≥0)) (x := t) ht
  have hmono_u : Monotone (fun n => Set.Ioc (0 : ℝ≥0) (u n)) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hu_strict.monotone hmn)
  have hUnion : (⋃ n, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioo 0 t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hx0, hxu⟩
      exact ⟨hx0, hxu.trans_lt (hu_mem n).2⟩
    · rintro ⟨hx0, hxt⟩
      have hev : ∀ᶠ n in atTop, x < u n := by
        have hmem : Set.Ioi x ∈ 𝓝 t := isOpen_Ioi.mem_nhds hxt
        exact hu_tend.eventually hmem
      obtain ⟨n, hn⟩ := eventually_atTop.mp hev
      exact ⟨n, hx0, (hn n le_rfl).le⟩
  have htend_enn : Tendsto (fun n => ξ ω (Set.Ioc (0 : ℝ≥0) (u n))) atTop
      (𝓝 (ξ ω (Set.Ioo 0 t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ ω)
      (s := fun n => Set.Ioc (0 : ℝ≥0) (u n)) hmono_u
    simpa [Function.comp_def, hUnion] using h
  have htend_real : Tendsto (fun n => (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) :=
    (ENNReal.tendsto_toReal (node_mass_Ioo_ne_top hξ ω t)).comp htend_enn
  have htend : Tendsto (fun s : ℝ≥0 ↦ massProcess ξ s ω) (𝓝[<] t)
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      have hev : ∀ᶠ n in atTop, y < (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal :=
        htend_real.eventually (isOpen_Ioi.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hmem : Set.Ioo (u N) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (hu_mem N).2
      filter_upwards [hmem] with s hs
      have hle : (ξ ω (Set.Ioc (0 : ℝ≥0) (u N))).toReal ≤ massProcess ξ s ω := by
        exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω s).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hs.1.le))
      have hNu : y < (ξ ω (Set.Ioc (0 : ℝ≥0) (u N))).toReal := hN N le_rfl
      exact lt_of_lt_of_le hNu hle
    · intro y hy
      have hev : ∀ᶠ n in atTop, (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal < y :=
        htend_real.eventually (isOpen_Iio.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun s hs => ?_
      have hst : s < t := Set.mem_Iio.mp hs
      have hevu : ∀ᶠ n in atTop, s < u n :=
        hu_tend.eventually (isOpen_Ioi.mem_nhds hst)
      obtain ⟨M, hM⟩ := eventually_atTop.mp hevu
      let n := max N M
      have hsn : s < u n := hM n (le_max_right N M)
      have hNn : N ≤ n := le_max_left N M
      have hle : massProcess ξ s ω ≤ (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal := by
        exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hξ ω (u n)).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hsn.le))
      exact lt_of_le_of_lt hle (hN n hNn)
  exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩) htend

/-- The jumps of `massProcess ξ` are the real masses of the singletons of `ξ`. -/
private lemma node_pathJump_massProcess {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (t : ℝ≥0) (ω : Ω) :
    pathJump (fun s ↦ massProcess ξ s ω) t = (ξ ω {t}).toReal := by
  by_cases ht : t = 0
  · subst t
    rw [pathJump]
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot, sub_self, hξ.measure_zero ω]
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    rw [pathJump, node_leftLim_massProcess hξ htpos ω]
    have hset : Set.Ioc (0 : ℝ≥0) t = Set.Ioo 0 t ∪ {t} := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx0, hxt⟩
        rcases lt_or_eq_of_le hxt with h | h
        · exact Or.inl ⟨hx0, h⟩
        · exact Or.inr h
      · rintro (⟨hx0, hxt⟩ | rfl)
        · exact ⟨hx0, hxt.le⟩
        · exact ⟨htpos, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ≥0) t) ({t} : Set ℝ≥0) := by
      rw [Set.disjoint_singleton_right]
      exact fun hx => lt_irrefl t hx.2
    have hdecomp : ξ ω (Set.Ioc (0 : ℝ≥0) t) =
        ξ ω (Set.Ioo 0 t) + ξ ω {t} := by
      rw [hset, measure_union hdisj (measurableSet_singleton t)]
    have hreal : (ξ ω (Set.Ioc (0 : ℝ≥0) t)).toReal =
        (ξ ω (Set.Ioo 0 t)).toReal + (ξ ω {t}).toReal := by
      rw [hdecomp, ENNReal.toReal_add (node_mass_Ioo_ne_top hξ ω t)
        (node_mass_singleton_lt_top hξ ω t).ne]
    unfold massProcess
    linarith

/-- A nonnegative rational time. -/
private noncomputable def nodeRatTime (q : ℚ) : ℝ≥0 :=
  Real.toNNReal (max (q : ℝ) 0)

/-- The real value of `nodeRatTime q` is `max q 0`. -/
private lemma nodeRatTime_coe (q : ℚ) : (nodeRatTime q : ℝ) = max (q : ℝ) 0 := by
  simp [nodeRatTime, Real.coe_toNNReal']

/-- A rational time in `ℝ≥0` equals the rational as a real number. -/
private lemma nodeRatTime_real_eq {q : ℚ} (hq : 0 ≤ (q : ℝ)) :
    (nodeRatTime q : ℝ) = (q : ℝ) := by
  rw [nodeRatTime_coe, max_eq_left hq]

/-- The hitting time of a rational level by `massProcess ξ`. -/
private noncomputable def nodeHittingTime (ξ : Ω → Measure ℝ≥0) (q : ℚ) : Ω → WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × Ω | max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2}

/-- The hitting time of a level by an adapted right-continuous increasing process is a stopping
time for a complete right-continuous filtration. -/
private lemma node_isStoppingTime_hittingTime (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    (q : ℚ) : IsStoppingTime 𝓕 (nodeHittingTime ξ q) := by
  have hXinc : IsIncreasingProcess 𝓕 (massProcess ξ) :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ hξ hadapted).1
  have hprogX : IsProgressive 𝓕 (massProcess ξ) :=
    node_isProgressive_of_adapted_isRightContinuous' hadapted hXinc.isRightContinuous
  have hA : IsProgressive 𝓕 fun t ω =>
      ({p : ℝ≥0 × Ω | max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2}).indicator (fun _ => (1 : ℝ)) (t, ω) := by
    intro t
    have hXmeas := hprogX t
    change Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)] (fun p : Set.Iic t × Ω =>
      if max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2 then (1 : ℝ) else 0)
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
        {p : Set.Iic t × Ω | max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2} :=
      measurableSet_le measurable_const hXmeas
    exact Measurable.ite hset measurable_const measurable_const
  exact Kallenberg.isStoppingTime_debut h𝓕 hA

/-- If `(t, ω)` is the least point of a set `A`, then its debut at `ω` is `t`. -/
private lemma node_debut_eq_of_isLeast {A : Set (ℝ≥0 × Ω)} {t : ℝ≥0} {ω : Ω}
    (htA : (t, ω) ∈ A) (hmin : ∀ s : ℝ≥0, (s, ω) ∈ A → t ≤ s) :
    debut A ω = (t : WithTop ℝ≥0) := by
  unfold debut
  let S : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s | (s, ω) ∈ A}
  have hmem : (t : WithTop ℝ≥0) ∈ S := ⟨t, htA, rfl⟩
  have hnon : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact WithTop.coe_le_coe.mpr (show (0 : ℝ≥0) ≤ s from zero_le)
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · refine le_csInf hnon ?_
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.mpr (hmin s hs)

/-- Every atom of an adapted time random measure occurs at a rational-level hitting time. -/
private lemma node_exists_hittingTime_eq_of_atom {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    {ω : Ω} {t : ℝ≥0} (htpos : 0 < ξ ω {t}) :
    ∃ q : ℚ, nodeHittingTime ξ q ω = t := by
  have ht0 : 0 < t := by
    by_contra h
    have ht : t = 0 := bot_unique (le_of_not_gt h)
    subst ht
    rw [hξ.measure_zero ω] at htpos
    exact lt_irrefl _ htpos
  let a : ℝ := (ξ ω (Set.Ioo 0 t)).toReal
  let b : ℝ := massProcess ξ t ω
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hL : Function.leftLim (fun s ↦ massProcess ξ s ω) t = a :=
    node_leftLim_massProcess hξ ht0 ω
  have hJ : pathJump (fun s ↦ massProcess ξ s ω) t = (ξ ω {t}).toReal :=
    node_pathJump_massProcess hξ t ω
  have hposreal : 0 < (ξ ω {t}).toReal :=
    ENNReal.toReal_pos htpos.ne' (node_mass_singleton_lt_top hξ ω t).ne
  have hab : a < b := by
    rw [pathJump, hL] at hJ
    have : b - a = (ξ ω {t}).toReal := by simpa [b] using hJ
    linarith
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  have hq_nonneg : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt ha_nonneg haq)
  have hqmax : max (q : ℝ) 0 = (q : ℝ) := max_eq_left hq_nonneg
  refine ⟨q, ?_⟩
  have htA : (t, ω) ∈ {p : ℝ≥0 × Ω | max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2} := by
    simp only [Set.mem_ofPred_eq]
    rw [hqmax]
    exact le_of_lt hqb
  have hmin : ∀ s : ℝ≥0, (s, ω) ∈ {p : ℝ≥0 × Ω | max (q : ℝ) 0 ≤ massProcess ξ p.1 p.2} →
      t ≤ s := by
    intro s hs
    by_contra hnot
    have hst : s < t := lt_of_not_ge hnot
    have hXs : massProcess ξ s ω ≤ a := by
      by_cases hs0 : s = 0
      · subst hs0
        simpa [massProcess] using ha_nonneg
      · have hsub : Set.Ioc (0 : ℝ≥0) s ⊆ Set.Ioo 0 t := by
          intro x hx
          exact ⟨hx.1, lt_of_le_of_lt hx.2 hst⟩
        exact ENNReal.toReal_mono (node_mass_Ioo_ne_top hξ ω t) (measure_mono hsub)
    have : (q : ℝ) ≤ a := by
      have hs' : max (q : ℝ) 0 ≤ massProcess ξ s ω := hs
      rw [hqmax] at hs'
      exact hs'.trans hXs
    exact (not_le_of_gt haq) this
  exact node_debut_eq_of_isLeast htA hmin

/-- The left limit of a monotone path at `t` is the supremum of its rational-level values below
`t`. -/
private lemma node_iSup_ratTime_eq_leftLim {X : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ X t ω) (hx0 : ∀ ω, X 0 ω = 0)
    (t : ℝ≥0) (ω : Ω) :
    (⨆ q : ℚ, if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
      X (nodeRatTime q) ω else 0)
      = Function.leftLim (fun s ↦ X s ω) t := by
  by_cases ht0 : t = 0
  · subst ht0
    have hleft0 : Function.leftLim (fun s ↦ X s ω) (0 : ℝ≥0) = 0 := by
      rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]
      exact hx0 ω
    rw [hleft0]
    have hzero : ∀ q : ℚ, (if (nodeRatTime q : WithTop ℝ≥0) < ((0 : ℝ≥0) : WithTop ℝ≥0) then
        X (nodeRatTime q) ω else 0) = 0 := by
      intro q
      have hnot : ¬ (nodeRatTime q : WithTop ℝ≥0) < ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [WithTop.coe_lt_coe]
        exact not_lt_of_ge zero_le
      exact ite_eq_right hnot
    have hfun : (fun q : ℚ => if (nodeRatTime q : WithTop ℝ≥0) < ((0 : ℝ≥0) : WithTop ℝ≥0)
        then X (nodeRatTime q) ω else 0) = fun _ => (0 : ℝ) := funext hzero
    rw [hfun]
    simp
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hleft : Function.leftLim (fun s ↦ X s ω) t =
        sSup ((fun s ↦ X s ω) '' Set.Iio t) := by
      let nodeNeBot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, htpos⟩
      exact (hmono ω).leftLim_eq_sSup
    rw [hleft]
    let S1 : Set ℝ := (fun s ↦ X s ω) '' Set.Iio t
    have hS1ne : S1.Nonempty := ⟨X 0 ω, 0, htpos, rfl⟩
    have hS1bdd : BddAbove S1 := by
      refine ⟨X t ω, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hmono ω hs.le
    have hbdd_g : BddAbove (Set.range fun q : ℚ =>
        if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then X (nodeRatTime q) ω else 0) := by
      refine ⟨X t ω, ?_⟩
      rintro _ ⟨q, rfl⟩
      by_cases hq' : (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0)
      · change (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0) ≤ X t ω
        rw [ite_eq_left hq']
        exact hmono ω (WithTop.coe_lt_coe.mp hq').le
      · change (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0) ≤ X t ω
        rw [ite_eq_right hq']
        have hxt : 0 ≤ X t ω := by
          have := hmono ω (zero_le : (0 : ℝ≥0) ≤ t)
          simpa [hx0 ω] using this
        exact hxt
    apply le_antisymm
    · refine ciSup_le fun q => ?_
      by_cases hq : nodeRatTime q < t
      · have hq' : (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
          WithTop.coe_lt_coe.mpr hq
        change (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0) ≤ sSup S1
        rw [ite_eq_left hq']
        exact le_csSup hS1bdd ⟨nodeRatTime q, hq, rfl⟩
      · have hq' : ¬ (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
          not_lt.mpr (by exact_mod_cast not_lt.mp hq)
        change (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0) ≤ sSup S1
        rw [ite_eq_right hq']
        have h0mem : X 0 ω ∈ S1 := ⟨0, htpos, rfl⟩
        calc (0 : ℝ) = X 0 ω := (hx0 ω).symm
          _ ≤ sSup S1 := le_csSup hS1bdd h0mem
    · refine csSup_le hS1ne ?_
      rintro _ ⟨s, hs, rfl⟩
      have hst : s < t := hs
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s : ℝ) < (t : ℝ) from hst)
      have hq_nonneg : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg s) hsq)
      have hqreal : (nodeRatTime q : ℝ) = (q : ℝ) := nodeRatTime_real_eq hq_nonneg
      have hq_lt_t : nodeRatTime q < t := by
        have hreal_lt : (nodeRatTime q : ℝ) < (t : ℝ) := by
          rw [hqreal]; exact hqt
        exact_mod_cast hreal_lt
      have hq_gt_s : s < nodeRatTime q := by
        have hreal_gt : (s : ℝ) < (nodeRatTime q : ℝ) := by
          rw [hqreal]; exact hsq
        exact_mod_cast hreal_gt
      have hq' : (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
        WithTop.coe_lt_coe.mpr hq_lt_t
      calc X s ω ≤ X (nodeRatTime q) ω := hmono ω hq_gt_s.le
        _ = (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
              X (nodeRatTime q) ω else 0) := (ite_eq_left hq').symm
        _ ≤ ⨆ q : ℚ, (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
              X (nodeRatTime q) ω else 0) := le_ciSup hbdd_g q

omit [𝓕.IsRightContinuous] in
/-- The left limit of an adapted right-continuous monotone process at a stopping time is measurable
with respect to that time's σ-field (taken as `0` at `⊤`). -/
private lemma node_measurable_leftLim_stoppingTime {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hmono : ∀ ω, Monotone fun t ↦ X t ω)
    (hx0 : ∀ ω, X 0 ω = 0) (_hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Measurable[hσ.ambientSpace] fun ω =>
      if σ ω < ⊤ then Function.leftLim (fun s ↦ X s ω) ((σ ω).untopD 0) else 0 := by
  let g : ℚ → Ω → ℝ := fun q ω =>
    if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0
  have hle : ∀ q : ℚ, MeasurableSet[hσ.ambientSpace]
      {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)} := by
    intro q
    refine ⟨?_, fun s => ?_⟩
    · exact (𝓕.le (nodeRatTime q)) _ (hσ (nodeRatTime q))
    · have hset : {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)} ∩ {ω | σ ω ≤ (s : WithTop ℝ≥0)} =
          {ω | σ ω ≤ ((min (nodeRatTime q) s : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [WithTop.coe_min]
        constructor
        · rintro ⟨h1, h2⟩
          exact le_min h1 h2
        · intro h
          exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
      rw [hset]
      exact (𝓕.mono (min_le_right _ _)) _ (hσ (min (nodeRatTime q) s))
  have hlt : ∀ q : ℚ, MeasurableSet[hσ.ambientSpace]
      {ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} := by
    intro q
    have hset : {ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} =
        {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hset]
    exact (hle q).compl
  have hLTX : ∀ (q : ℚ) {C : Set ℝ}, MeasurableSet C →
      MeasurableSet[hσ.ambientSpace]
        ({ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} ∩ {ω | X (nodeRatTime q) ω ∈ C}) := by
    intro q C hC
    refine ⟨?_, fun s => ?_⟩
    · have h1 : MeasurableSet[m] {ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} :=
        node_ambientSpace_le_ambient hσ _ (hlt q)
      have h2 : MeasurableSet[m] {ω | X (nodeRatTime q) ω ∈ C} :=
        (𝓕.le (nodeRatTime q)) _ ((hX (nodeRatTime q)) hC)
      exact h1.inter h2
    · by_cases hs : nodeRatTime q ≤ s
      · have hset : ({ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} ∩
            {ω | X (nodeRatTime q) ω ∈ C}) ∩ {ω | σ ω ≤ (s : WithTop ℝ≥0)} =
            ({ω | σ ω ≤ (s : WithTop ℝ≥0)} \ {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)}) ∩
              {ω | X (nodeRatTime q) ω ∈ C} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hltq, hXC⟩, hσs⟩
            exact ⟨⟨hσs, not_le.mpr hltq⟩, hXC⟩
          · rintro ⟨⟨hσs, hnot⟩, hXC⟩
            exact ⟨⟨lt_of_not_ge hnot, hXC⟩, hσs⟩
        rw [hset]
        have h1 : MeasurableSet[𝓕 s] {ω | σ ω ≤ (s : WithTop ℝ≥0)} := hσ s
        have h2 : MeasurableSet[𝓕 s] {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)} :=
          (𝓕.mono hs) _ (hσ (nodeRatTime q))
        have h3 : MeasurableSet[𝓕 s] {ω | X (nodeRatTime q) ω ∈ C} :=
          (𝓕.mono hs) _ ((hX (nodeRatTime q)) hC)
        exact (h1.diff h2).inter h3
      · have hset : ({ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} ∩
            {ω | X (nodeRatTime q) ω ∈ C}) ∩ {ω | σ ω ≤ (s : WithTop ℝ≥0)} = ∅ := by
          have hlt'' : (s : WithTop ℝ≥0) < (nodeRatTime q : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.mpr (lt_of_not_ge hs)
          ext ω
          constructor
          · rintro ⟨⟨hltq, _⟩, hσs⟩
            exact (not_lt_of_ge (hσs.trans hlt''.le)) hltq
          · intro h
            exact h.elim
        rw [hset]
        exact @MeasurableSet.empty Ω (𝓕 s)
  have hmeas_g : ∀ q : ℚ, Measurable[hσ.ambientSpace] (g q) := by
    intro q C hC
    by_cases h0 : (0 : ℝ) ∈ C
    · have hpre : g q ⁻¹' C = {ω | σ ω ≤ (nodeRatTime q : WithTop ℝ≥0)} ∪
          ({ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} ∩ {ω | X (nodeRatTime q) ω ∈ C}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hltq : (nodeRatTime q : WithTop ℝ≥0) < σ ω
        · have hgq : g q ω = X (nodeRatTime q) ω := by
            change (if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0) =
              X (nodeRatTime q) ω
            exact ite_eq_left hltq
          rw [hgq]
          constructor
          · intro h; exact Or.inr ⟨hltq, h⟩
          · rintro (hle | ⟨_, h⟩)
            · exact absurd hle (not_le_of_gt hltq)
            · exact h
        · have hle' : σ ω ≤ (nodeRatTime q : WithTop ℝ≥0) := le_of_not_gt hltq
          have hgq : g q ω = 0 := by
            change (if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0) = 0
            exact ite_eq_right hltq
          rw [hgq]
          constructor
          · intro _; exact Or.inl hle'
          · rintro (hle'' | ⟨hlt', _⟩)
            · exact h0
            · exact absurd hlt' hltq
      rw [hpre]
      exact (hle q).union (hLTX q hC)
    · have hpre : g q ⁻¹' C =
          {ω | (nodeRatTime q : WithTop ℝ≥0) < σ ω} ∩ {ω | X (nodeRatTime q) ω ∈ C} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hltq : (nodeRatTime q : WithTop ℝ≥0) < σ ω
        · have hgq : g q ω = X (nodeRatTime q) ω := by
            change (if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0) =
              X (nodeRatTime q) ω
            exact ite_eq_left hltq
          rw [hgq]
          constructor
          · intro h; exact ⟨hltq, h⟩
          · rintro ⟨_, h⟩; exact h
        · have hgq : g q ω = 0 := by
            change (if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0) = 0
            exact ite_eq_right hltq
          rw [hgq]
          constructor
          · intro h; exact absurd h h0
          · rintro ⟨hlt', _⟩; exact absurd hlt' hltq
      rw [hpre]
      exact hLTX q hC
  have hsup : Measurable[hσ.ambientSpace] fun ω => ⨆ q : ℚ, g q ω :=
    Measurable.iSup hmeas_g
  have hfin := node_measurableSet_lt_top_ambientSpace hσ
  have hmain : Measurable[hσ.ambientSpace] fun ω =>
      if σ ω < ⊤ then (⨆ q : ℚ, g q ω) else 0 := by
    have h := hsup.indicator hfin
    convert h using 1
    funext ω
    by_cases hω : σ ω < ⊤ <;> simp [hω]
  have heq : (fun ω => if σ ω < ⊤ then
        Function.leftLim (fun s ↦ X s ω) ((σ ω).untopD 0) else 0) =
      fun ω => if σ ω < ⊤ then (⨆ q : ℚ, g q ω) else 0 := by
    funext ω
    by_cases hω : σ ω < ⊤
    · simp only [hω, ite_true]
      let t : ℝ≥0 := (σ ω).untopD 0
      have hσeq : σ ω = (t : WithTop ℝ≥0) := by
        cases hσm : σ ω with
        | top => exact absurd hσm hω.ne
        | coe s =>
          have ht_eq : t = s := by
            simp only [t, hσm]
            rw [WithTop.untopD_coe]
          rw [ht_eq]
      have hg : (fun q : ℚ => g q ω) =
          fun q : ℚ => if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0 := by
        funext q
        change (if (nodeRatTime q : WithTop ℝ≥0) < σ ω then X (nodeRatTime q) ω else 0) =
          if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
            X (nodeRatTime q) ω else 0
        rw [hσeq]
      rw [hg]
      exact (node_iSup_ratTime_eq_leftLim hmono hx0 t ω).symm
    · simp only [hω, ite_false]
  rw [heq]
  exact hmain

omit [𝓕.IsRightContinuous] in
/-- For a stopping time `σ`, the event `{σ ≤ t}` belongs to `𝓕_σ`. -/
private lemma node_measurableSet_le_ambientSpace {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) :
    MeasurableSet[hσ.ambientSpace] {ω | σ ω ≤ (t : WithTop ℝ≥0)} := by
  refine ⟨(𝓕.le t) _ (hσ t), fun s => ?_⟩
  have hset : {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | σ ω ≤ (s : WithTop ℝ≥0)} =
      {ω | σ ω ≤ ((min t s : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [WithTop.coe_min]
    constructor
    · rintro ⟨h1, h2⟩; exact le_min h1 h2
    · intro h; exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  rw [hset]
  exact (𝓕.mono (min_le_right _ _)) _ (hσ (min t s))

omit [𝓕.IsRightContinuous] in
/-- An `𝓕_σ`-measurable function supported on an event contained in `{σ ≤ t}` is `𝓕_t`-measurable.
-/
private lemma node_measurable_indicator_of_ambientSpace {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) {f : Ω → ℝ} (hf : Measurable[hσ.ambientSpace] f)
    {t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[hσ.ambientSpace] A)
    (hAt : A ⊆ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) :
    Measurable[𝓕 t] fun ω => if ω ∈ A then f ω else 0 := by
  classical
  have hAt_field : MeasurableSet[𝓕 t] A := by
    have h := hA.2 t
    convert h using 1
    exact (Set.inter_eq_left.mpr hAt).symm
  intro C hC
  have hpre : (fun ω => if ω ∈ A then f ω else 0) ⁻¹' C =
      (if (0 : ℝ) ∈ C then Aᶜ else ∅) ∪ (A ∩ f ⁻¹' C) := by
    ext ω
    by_cases hω : ω ∈ A <;> by_cases h0 : (0 : ℝ) ∈ C <;> simp [hω, h0]
  rw [hpre]
  by_cases h0 : (0 : ℝ) ∈ C
  · rw [ite_eq_left h0]
    have hfC : MeasurableSet[𝓕 t] (A ∩ f ⁻¹' C) := by
      have h := (hf hC).2 t
      have hset : A ∩ f ⁻¹' C = A ∩ (f ⁻¹' C ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hAω, hfω⟩
          exact ⟨hAω, hfω, hAt hAω⟩
        · rintro ⟨hAω, hfω, _⟩
          exact ⟨hAω, hfω⟩
      rw [hset]
      exact hAt_field.inter h
    exact hAt_field.compl.union hfC
  · rw [ite_eq_right h0]
    have hfC : MeasurableSet[𝓕 t] (A ∩ f ⁻¹' C) := by
      have h := (hf hC).2 t
      have hset : A ∩ f ⁻¹' C = A ∩ (f ⁻¹' C ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hAω, hfω⟩
          exact ⟨hAω, hfω, hAt hAω⟩
        · rintro ⟨hAω, hfω, _⟩
          exact ⟨hAω, hfω⟩
      rw [hset]
      exact hAt_field.inter h
    simpa using hfC

omit [𝓕.IsRightContinuous] in
/-- The value at an optional time of an adapted right-continuous real process is measurable with
respect to the book's σ-field at that time. -/
private lemma node_measurable_stoppedValue_ambientSpace {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable[hρ.ambientSpace] (stoppedValue X ρ) := by
  have hprog : IsStronglyProgressive 𝓕 X :=
    (node_isProgressive_of_adapted_isRightContinuous' hX hrc).isStronglyProgressive
  have hmeas : Measurable[hρ.measurableSpace] (stoppedValue X ρ) :=
    measurable_stoppedValue hprog hρ
  have hle : hρ.measurableSpace ≤ hρ.ambientSpace := by
    rw [Kallenberg.measurableSpace_eq_ambientSpace_inf]
    exact inf_le_left
  exact Measurable.mono hmeas hle le_rfl

omit [𝓕.IsRightContinuous] in
/-- The mass at a stopping time is measurable with respect to that time's σ-field (taken as `0` at
`⊤`). -/
private lemma node_measurable_atomMass_stoppingTime {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Measurable[hσ.ambientSpace] fun ω =>
      if σ ω < ⊤ then (ξ ω {(σ ω).untopD 0}).toReal else 0 := by
  classical
  have hXinc : IsIncreasingProcess 𝓕 (massProcess ξ) :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ hξ hadapted).1
  have hstop : Measurable[hσ.ambientSpace] (stoppedValue (massProcess ξ) σ) :=
    node_measurable_stoppedValue_ambientSpace hadapted hXinc.isRightContinuous hσ
  have hleft : Measurable[hσ.ambientSpace] fun ω =>
      if σ ω < ⊤ then Function.leftLim (fun s ↦ massProcess ξ s ω) ((σ ω).untopD 0) else 0 :=
    node_measurable_leftLim_stoppingTime hadapted hXinc.mono hXinc.zero hXinc.isRightContinuous hσ
  have hfin := node_measurableSet_lt_top_ambientSpace hσ
  have hmain : Measurable[hσ.ambientSpace] fun ω =>
      if σ ω < ⊤ then stoppedValue (massProcess ξ) σ ω -
        Function.leftLim (fun s ↦ massProcess ξ s ω) ((σ ω).untopD 0) else 0 := by
    let f : Ω → ℝ := fun ω => stoppedValue (massProcess ξ) σ ω -
      (if σ ω < ⊤ then Function.leftLim (fun s ↦ massProcess ξ s ω) ((σ ω).untopD 0) else 0)
    have h := @Measurable.ite Ω ℝ f (fun _ => (0 : ℝ)) hσ.ambientSpace Real.measurableSpace
        (fun a => σ a < ⊤) (fun a => (σ a).decidableLT ⊤)
        hfin (hstop.sub hleft) (measurable_const (a := (0 : ℝ)))
    convert h using 1
    funext ω
    by_cases hω : σ ω < ⊤ <;> simp [f, hω]
  have heq : (fun ω => if σ ω < ⊤ then (ξ ω {(σ ω).untopD 0}).toReal else 0) =
      fun ω => if σ ω < ⊤ then stoppedValue (massProcess ξ) σ ω -
        Function.leftLim (fun s ↦ massProcess ξ s ω) ((σ ω).untopD 0) else 0 := by
    funext ω
    by_cases hω : σ ω < ⊤
    · simp only [hω, ite_true]
      cases hσm : σ ω with
      | top => exact absurd hσm hω.ne
      | coe t =>
        simp only [WithTop.untopD_coe]
        rw [← node_pathJump_massProcess hξ t ω, pathJump]
        simp only [stoppedValue, hσm, WithTop.untopA]
        rw [WithTop.untopD_coe]
    · simp only [hω, ite_false]
  rw [heq]
  exact hmain

/-- The mass of the restriction of `ξ` to the graph of a stopping time over an event `B` of its
σ-field, up to time `t`. -/
private lemma node_restrict_graph_mass {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    {σ : Ω → WithTop ℝ≥0} {B : Set Ω} (hBfin : ∀ ω ∈ B, σ ω < ⊤) (t : ℝ≥0) (ω : Ω) :
    ((ξ ω).restrict {s : ℝ≥0 | σ ω = (s : WithTop ℝ≥0) ∧ ω ∈ B}) (Set.Ioc 0 t) =
      if ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) then ξ ω {(σ ω).untopD 0} else 0 := by
  classical
  by_cases hBω : ω ∈ B
  · cases hσm : σ ω with
    | top => exact absurd hσm (hBfin ω hBω).ne
    | coe s =>
      simp only [WithTop.untopD_coe]
      by_cases hst : s ≤ t
      · have hset : Set.Ioc (0 : ℝ≥0) t ∩ {x : ℝ≥0 | ((s : ℝ≥0) : WithTop ℝ≥0) = (x : WithTop ℝ≥0) ∧ ω ∈ B} =
            {s} ∩ Set.Ioc (0 : ℝ≥0) t := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxI, hxs, _⟩
            exact ⟨WithTop.coe_eq_coe.mp hxs.symm, hxI⟩
          · rintro ⟨rfl, hxI⟩
            exact ⟨hxI, rfl, hBω⟩
        rw [Measure.restrict_apply measurableSet_Ioc, hset]
        by_cases hs0 : s = 0
        · subst hs0
          have hI : ({0} : Set ℝ≥0) ∩ Set.Ioc 0 t = ∅ := by ext x; simp
          rw [hI, measure_empty]
          have hc : ω ∈ B ∧ ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
            ⟨hBω, WithTop.coe_le_coe.mpr hst⟩
          rw [ite_eq_left hc, hξ.measure_zero ω]
        · have hpos : 0 < s := pos_iff_ne_zero.mpr hs0
          have hI : ({s} : Set ℝ≥0) ∩ Set.Ioc 0 t = {s} :=
            Set.inter_eq_left.mpr (by rintro x rfl; exact ⟨hpos, hst⟩)
          rw [hI]
          have hc : ω ∈ B ∧ ((s : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
            ⟨hBω, WithTop.coe_le_coe.mpr hst⟩
          rw [ite_eq_left hc]
      · have hI : Set.Ioc (0 : ℝ≥0) t ∩ {x : ℝ≥0 | ((s : ℝ≥0) : WithTop ℝ≥0) = (x : WithTop ℝ≥0) ∧ ω ∈ B} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          rintro hxI hxs _
          have hxs' : x = s := WithTop.coe_eq_coe.mp hxs.symm
          subst hxs'
          exact hst hxI.2
        rw [Measure.restrict_apply measurableSet_Ioc, hI, measure_empty]
        have hnot : ¬ (ω ∈ B ∧ ((s : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) :=
          fun h => hst (WithTop.coe_le_coe.mp h.2)
        rw [ite_eq_right hnot]
  · have hI : Set.Ioc (0 : ℝ≥0) t ∩ {x : ℝ≥0 | σ ω = (x : WithTop ℝ≥0) ∧ ω ∈ B} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ _ hx
      exact hBω hx
    rw [Measure.restrict_apply measurableSet_Ioc, hI, measure_empty]
    have hnot : ¬ (ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)) := fun h => hBω h.1
    rw [ite_eq_right hnot]

omit [𝓕.IsRightContinuous] in
/-- The process `ξ(0,t]` for a single restricted graph is measurable at each time, for an event of
the stopping-time σ-field. -/
private lemma node_adapted_restrict_graph {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {B : Set Ω} (hB : MeasurableSet[hσ.ambientSpace] B) (hBfin : ∀ ω ∈ B, σ ω < ⊤) :
    Adapted 𝓕 (massProcess fun ω =>
      (ξ ω).restrict {s : ℝ≥0 | σ ω = (s : WithTop ℝ≥0) ∧ ω ∈ B}) := by
  classical
  intro t
  have hadapted_term : Measurable[𝓕 t] fun ω =>
      if ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) then (ξ ω {(σ ω).untopD 0}).toReal else 0 := by
    have hBle : MeasurableSet[hσ.ambientSpace] (B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) :=
      hB.inter (node_measurableSet_le_ambientSpace hσ t)
    have hsubset : B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ⊆ {ω | σ ω ≤ (t : WithTop ℝ≥0)} :=
      Set.inter_subset_right
    have hf := node_measurable_atomMass_stoppingTime hξ hadapted hσ
    have h := node_measurable_indicator_of_ambientSpace hσ hf hBle hsubset
    convert h using 1
    funext ω
    by_cases hb : ω ∈ B
    · have hfin : σ ω < ⊤ := hBfin ω hb
      by_cases hst : σ ω ≤ (t : WithTop ℝ≥0)
      · have h1 : ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} := ⟨hb, hst⟩
        have h2 : ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) := ⟨hb, hst⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hfin]
      · have h1 : ¬ (ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := fun h => hst h.2
        have h2 : ¬ (ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)) := fun h => hst h.2
        rw [ite_eq_right h1, ite_eq_right h2]
    · have h1 : ¬ (ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := fun h => hb h.1
      have h2 : ¬ (ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)) := fun h => hb h.1
      rw [ite_eq_right h1, ite_eq_right h2]
  have hmeasure : ∀ ω, massProcess (fun ω =>
      (ξ ω).restrict {s : ℝ≥0 | σ ω = (s : WithTop ℝ≥0) ∧ ω ∈ B}) t ω =
      (if ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) then (ξ ω {(σ ω).untopD 0}).toReal else 0) := by
    intro ω
    unfold massProcess
    rw [node_restrict_graph_mass hξ hBfin t ω]
    by_cases hc : ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  have hfun : massProcess (fun ω =>
      (ξ ω).restrict {s : ℝ≥0 | σ ω = (s : WithTop ℝ≥0) ∧ ω ∈ B}) t =
      fun ω => if ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) then
        (ξ ω {(σ ω).untopD 0}).toReal else 0 := by
    funext ω
    exact hmeasure ω
  rw [hfun]
  exact hadapted_term

/-- The point mass `ξ ω {t}` is jointly measurable in `(t, ω)` for a random measure. -/
private lemma node_measurable_apply_singleton {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    Measurable fun p : ℝ≥0 × Ω => ξ p.2 {p.1} := by
  let κ : Kernel (Ω × ℝ≥0) ℝ≥0 :=
    { toFun := fun p => ξ p.1
      measurable' := hξ.measurable.comp measurable_fst }
  let nodeIsSFiniteKernel : IsSFiniteKernel κ :=
    ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite κ
      (fun p => hξ.isBoundedlyFinite p.1)
  let ht : Set ((Ω × ℝ≥0) × ℝ≥0) := {p | p.1.2 = p.2}
  have ht_meas : MeasurableSet ht :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) measurableSet_diagonal
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) ht_meas
  have hswap := h.comp measurable_swap
  convert hswap using 1
  funext p
  simp [κ, ht, Set.preimage, eq_comm]

/-- Restriction of a random measure to a measurable subset of `ℝ≥0 × Ω`, depending measurably on
`ω`, gives a measurable random measure. -/
private lemma node_measurable_restrict_prod {ξ : Ω → Measure ℝ≥0} (hξm : Measurable ξ)
    (hξbf : ∀ ω, (ξ ω).IsBoundedlyFinite) {D : Set (ℝ≥0 × Ω)} (hD : MeasurableSet D) :
    Measurable fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} := by
  let κ : Kernel Ω ℝ≥0 := ⟨ξ, hξm⟩
  let nodeIsSFiniteKernel : IsSFiniteKernel κ :=
    ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite κ hξbf
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let t : Set (Ω × ℝ≥0) := {p | p.2 ∈ B ∧ (p.2, p.1) ∈ D}
  have ht_meas : MeasurableSet t := by
    have hDpre : MeasurableSet {p : Ω × ℝ≥0 | (p.2, p.1) ∈ D} :=
      hD.preimage (measurable_snd.prodMk measurable_fst)
    exact (hB.preimage measurable_snd).inter hDpre
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) ht_meas
  have hfun : (fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} B) =
      fun ω => κ ω (Prod.mk ω ⁻¹' t) := by
    funext ω
    rw [Measure.restrict_apply hB]
    rfl
  rw [hfun]
  exact h

/-- The diffuse part of a time random measure is measurable as a map to measures. -/
private lemma node_measurable_diffusePart {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    Measurable fun ω => (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ := by
  have hDeq : {p : ℝ≥0 × Ω | p.1 ∉ Measure.atoms (ξ p.2)} =
      {p : ℝ≥0 × Ω | ξ p.2 {p.1} = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Measure.atoms, not_lt]
    constructor
    · intro h
      exact le_antisymm h zero_le
    · intro h
      rw [h]
  have hD : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∉ Measure.atoms (ξ p.2)} := by
    rw [hDeq]
    exact (node_measurable_apply_singleton hξ) (measurableSet_singleton 0)
  exact node_measurable_restrict_prod hξ.measurable hξ.isBoundedlyFinite hD

/-- A section of a measurable subset of `ℝ≥0 × Ω` is measurable. -/
private lemma node_measurableSet_section {D : Set (ℝ≥0 × Ω)} (hD : MeasurableSet D) (ω : Ω) :
    MeasurableSet {t : ℝ≥0 | (t, ω) ∈ D} :=
  hD.preimage (measurable_id.prodMk measurable_const)

/-- Restriction of a time random measure to a measurable subset of `ℝ≥0 × Ω` is a time random
measure. -/
private lemma node_isTimeRandomMeasure_restrict {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    {D : Set (ℝ≥0 × Ω)} (hD : MeasurableSet D) :
    IsTimeRandomMeasure fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} := by
  refine ⟨node_measurable_restrict_prod hξ.measurable hξ.isBoundedlyFinite hD, ?_, ?_⟩
  · intro ω
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null (fun x hx => hx.1) (hξ.measure_zero ω)
  · intro ω
    have hle : (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} ≤ ξ ω := Measure.restrict_le_self
    exact ⟨fun B hb => lt_of_le_of_lt (hle B)
      ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hb)⟩

omit [𝓕.IsRightContinuous] in
/-- Measurability at time `t` of the term giving the mass at a stopping time restricted to an
event of its σ-field. -/
private lemma node_measurable_graph_mass_term {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {B : Set Ω} (hB : MeasurableSet[hσ.ambientSpace] B) (hBfin : ∀ ω ∈ B, σ ω < ⊤) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω =>
      if ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) then (ξ ω {(σ ω).untopD 0}).toReal else 0 := by
  classical
  have hBle : MeasurableSet[hσ.ambientSpace] (B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) :=
    hB.inter (node_measurableSet_le_ambientSpace hσ t)
  have hsubset : B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ⊆ {ω | σ ω ≤ (t : WithTop ℝ≥0)} :=
    Set.inter_subset_right
  have hf := node_measurable_atomMass_stoppingTime hξ hadapted hσ
  have h := node_measurable_indicator_of_ambientSpace hσ hf hBle hsubset
  convert h using 1
  funext ω
  by_cases hb : ω ∈ B
  · have hfin : σ ω < ⊤ := hBfin ω hb
    by_cases hst : σ ω ≤ (t : WithTop ℝ≥0)
    · have h1 : ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} := ⟨hb, hst⟩
      have h2 : ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0) := ⟨hb, hst⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hfin]
    · have h1 : ¬ (ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := fun h => hst h.2
      have h2 : ¬ (ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)) := fun h => hst h.2
      rw [ite_eq_right h1, ite_eq_right h2]
  · have h1 : ¬ (ω ∈ B ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := fun h => hb h.1
    have h2 : ¬ (ω ∈ B ∧ σ ω ≤ (t : WithTop ℝ≥0)) := fun h => hb h.1
    rw [ite_eq_right h1, ite_eq_right h2]

omit [𝓕.IsRightContinuous] in
/-- Adaptedness of the restriction of `ξ` to the union of disjoint graphs of stopping times over
events of their σ-fields. -/
private lemma node_adapted_restrict_union_graphs {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    (σ : ℕ → Ω → WithTop ℝ≥0) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet[(hσ n).ambientSpace] (B n))
    (hBfin : ∀ n ω, ω ∈ B n → σ n ω < ⊤)
    (hdisj : ∀ ω m n, m ≠ n → ∀ t : ℝ≥0,
      ¬ (σ m ω = (t : WithTop ℝ≥0) ∧ ω ∈ B m ∧ σ n ω = (t : WithTop ℝ≥0) ∧ ω ∈ B n)) :
    let D : Set (ℝ≥0 × Ω) := ⋃ n, {p | σ n p.2 = (p.1 : WithTop ℝ≥0)} ∩
      (Set.univ ×ˢ B n)
    Adapted 𝓕 (massProcess fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}) := by
  classical
  intro D
  have hD : MeasurableSet D := by
    refine MeasurableSet.iUnion fun n => ?_
    have hg := node_measurableSet_graph_of_stoppingTime (hσ n)
    have hBm : MeasurableSet[m] (B n) := node_ambientSpace_le_ambient (hσ n) _ (hB n)
    exact hg.inter (MeasurableSet.univ.prod hBm)
  intro t
  let term : ℕ → Ω → ℝ := fun n ω =>
    if ω ∈ B n ∧ σ n ω ≤ (t : WithTop ℝ≥0) then (ξ ω {(σ n ω).untopD 0}).toReal else 0
  have hterm : ∀ n, Measurable[𝓕 t] (term n) := fun n =>
    node_measurable_graph_mass_term hξ hadapted (hσ n) (hB n) (hBfin n) t
  have hmeq : ∀ ω, (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D} =
      Measure.sum fun n => (ξ ω).restrict {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} := by
    intro ω
    have hset : {s : ℝ≥0 | (s, ω) ∈ D} =
        ⋃ n, {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} := by
      ext s
      simp [D, Set.mem_iUnion, Set.mem_prod]
    rw [hset]
    refine Measure.restrict_iUnion (μ := ξ ω) (s := fun n =>
      {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n}) ?_ ?_
    · intro m n hmn
      rw [Function.onFun, Set.disjoint_left]
      intro s hms hns
      exact hdisj ω m n hmn s ⟨hms.1, hms.2, hns.1, hns.2⟩
    · intro n
      by_cases hb : ω ∈ B n
      · have hfin : σ n ω < ⊤ := hBfin n ω hb
        have hsingle : {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} =
            {(σ n ω).untopD 0} := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hσs, _⟩
            rw [hσs]
            rfl
          · intro hs
            subst hs
            constructor
            · cases hσm : σ n ω with
              | top => exact absurd hσm hfin.ne
              | coe r => simp only [WithTop.untopD_coe]
            · exact hb
        rw [hsingle]
        exact measurableSet_singleton _
      · have hempty : {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} = ∅ := by
          ext s
          simp [hb]
        rw [hempty]
        exact MeasurableSet.empty
  have hterm_eq : ∀ ω, massProcess (fun ω => (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) t ω =
      ∑' n, term n ω := by
    intro ω
    have hms : massProcess (fun ω => (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) t ω =
        (∑' n, (ξ ω).restrict {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} (Set.Ioc 0 t)).toReal := by
      unfold massProcess
      change ((ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D} (Set.Ioc 0 t)).toReal = _
      rw [hmeq ω, Measure.sum_apply _ measurableSet_Ioc]
    rw [hms]
    have hterm_eq_enn (n : ℕ) :
        (ξ ω).restrict {s : ℝ≥0 | σ n ω = (s : WithTop ℝ≥0) ∧ ω ∈ B n} (Set.Ioc 0 t) =
          ENNReal.ofReal (term n ω) := by
      rw [node_restrict_graph_mass hξ (hBfin n) t ω]
      by_cases hc : ω ∈ B n ∧ σ n ω ≤ (t : WithTop ℝ≥0)
      · have htermval : term n ω = (ξ ω {(σ n ω).untopD 0}).toReal := by
          simp only [term]
          rw [ite_eq_left hc]
        rw [ite_eq_left hc, htermval]
        exact (ENNReal.ofReal_toReal (node_mass_singleton_lt_top hξ ω _).ne).symm
      · have htermval : term n ω = 0 := by
          simp only [term]
          rw [ite_eq_right hc]
        rw [ite_eq_right hc, htermval]
        simp
    simp_rw [hterm_eq_enn]
    have hne_top : ∀ n, ENNReal.ofReal (term n ω) ≠ ⊤ := fun n =>
      ENNReal.ofReal_ne_top
    rw [ENNReal.tsum_toReal_eq hne_top]
    congr 1
    funext n
    have hnonneg : 0 ≤ term n ω := by
      simp only [term]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    exact ENNReal.toReal_ofReal hnonneg
  have hadapted_sum : Measurable[𝓕 t] fun ω => ∑' n, term n ω := by
    have hEnn : Measurable[𝓕 t] fun ω => ∑' n, ENNReal.ofReal (term n ω) :=
      @Measurable.tsum Ω ℝ≥0∞ ℕ (𝓕 t) _ _ _ _ _ _ _ _ _ _ _
        (fun n ω => ENNReal.ofReal (term n ω))
        (fun n => ENNReal.measurable_ofReal.comp (hterm n))
    have hreal := hEnn.ennreal_toReal
    convert hreal using 1
    funext ω
    have hne_top : ∀ n, ENNReal.ofReal (term n ω) ≠ ⊤ := fun n => ENNReal.ofReal_ne_top
    rw [ENNReal.tsum_toReal_eq hne_top]
    congr 1
    funext n
    have hnonneg : 0 ≤ term n ω := by
      simp only [term]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    exact (ENNReal.toReal_ofReal hnonneg).symm
  have hfun : massProcess (fun ω => (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) t =
      fun ω => ∑' n, term n ω := by
    funext ω
    exact hterm_eq ω
  rw [hfun]
  exact hadapted_sum

/-- [kallenberg2021], before Theorem 10.17, with Lemma 10.10 assumed via `h1010`: an adapted,
locally integrable random measure on `(0, ∞)` has a compensator, which is a random measure on
`(0, ∞)`, and is almost surely unique. -/
theorem exists_isCompensator_massProcess_of_natural (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    (hint : HasLocallyIntegrableLimit 𝓕 P (massProcess ξ)) :
    ∃ η : Ω → Measure ℝ≥0, (IsTimeRandomMeasure η ∧ IsCompensator 𝓕 P (massProcess ξ) (massProcess η)) ∧
      ∀ η' : Ω → Measure ℝ≥0, IsTimeRandomMeasure η' → IsCompensator 𝓕 P (massProcess ξ) (massProcess η') →
        ∀ᵐ ω ∂P, η' ω = η ω := by
  have hXinc : IsIncreasingProcess 𝓕 (massProcess ξ) :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ hξ hadapted).1
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ massProcess ξ t ω :=
    Filter.Eventually.of_forall hXinc.isRightContinuous
  have hXsub : IsLocalSubmartingale 𝓕 P (massProcess ξ) := by
    refine ⟨hadapted, ?_⟩
    obtain ⟨τ, hτloc, hτint⟩ := hint
    refine ⟨τ, hτloc, fun n ↦ ?_⟩
    have hstop_inc : IsIncreasingProcess 𝓕 (stoppedProcess (massProcess ξ) (τ n)) :=
      node_isIncreasingProcess_stoppedProcess hXinc (hτloc.isStoppingTime n)
    have hstop_int : HasIntegrableLimit P (stoppedProcess (massProcess ξ) (τ n)) := hτint n
    have hsub := node_submartingale_of_isIncreasingProcess hstop_inc hstop_int
    have hzero : ∀ ω, massProcess ξ 0 ω = (0 : ℝ) := by
      intro ω
      simp [massProcess]
    have hfun : (fun t ω ↦ stoppedProcess (massProcess ξ) (τ n) t ω - massProcess ξ 0 ω) =
        stoppedProcess (massProcess ξ) (τ n) := by
      funext t ω
      rw [hzero ω, sub_zero]
    rw [hfun]
    exact hsub
  obtain ⟨⟨A, hAcomp⟩, huniq⟩ :=
    exists_isCompensator_and_unique_of_natural (P := P) (𝓕 := 𝓕) h𝓕 h1010 hXsub hXrc
  let η : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ A t ω
  have hη_trm : IsTimeRandomMeasure η ∧ massProcess η = A :=
    isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hAcomp.isIncreasingProcess
  have hηcomp : IsCompensator 𝓕 P (massProcess ξ) (massProcess η) := by
    rw [hη_trm.2]
    exact hAcomp
  refine ⟨η, ⟨hη_trm.1, hηcomp⟩, ?_⟩
  intro η' hη' hcomp'
  have hA'adapted : Adapted 𝓕 (massProcess η') :=
    hcomp'.isPredictable.stronglyAdapted.adapted
  have hη'_trm := isTimeRandomMeasure_pathMeasure_and_massProcess.2 η' hη' hA'adapted
  have hind : Indistinguishable P (massProcess η') A := huniq (massProcess η') A hcomp' hAcomp
  filter_upwards [hind] with ω hω
  calc
    η' ω = pathMeasure (fun t ↦ massProcess η' t ω) := (hη'_trm.2 ω).symm
    _ = pathMeasure (fun t ↦ A t ω) := by
      congr 1
      funext t
      exact hω t
    _ = η ω := rfl

/-- [kallenberg2021], before Theorem 10.17: an adapted, locally integrable random measure on
`(0, ∞)` has a compensator, which is a random measure on `(0, ∞)`, and is almost surely unique. -/
theorem exists_isCompensator_massProcess (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) (hint : HasLocallyIntegrableLimit 𝓕 P (massProcess ξ)) :
    ∃ η : Ω → Measure ℝ≥0, (IsTimeRandomMeasure η ∧ IsCompensator 𝓕 P (massProcess ξ) (massProcess η)) ∧
      ∀ η' : Ω → Measure ℝ≥0, IsTimeRandomMeasure η' → IsCompensator 𝓕 P (massProcess ξ) (massProcess η') →
        ∀ᵐ ω ∂P, η' ω = η ω :=
  exists_isCompensator_massProcess_of_natural h𝓕 (fun _ ↦ isStronglyPredictable_of_isNatural h𝓕) hξ hadapted hint

section JumpDecomposition

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A restriction of a random time equals a finite time iff the time equals it and the path is in
the restricting event. -/
private lemma node_restrictTime_eq_coe_iff {τ : Ω → WithTop ℝ≥0} {A : Set Ω} {ω : Ω} {t : ℝ≥0} :
    restrictTime τ A ω = (t : WithTop ℝ≥0) ↔ ω ∈ A ∧ τ ω = (t : WithTop ℝ≥0) := by
  constructor
  · intro h
    by_cases hA : ω ∈ A
    · exact ⟨hA, by simpa [restrictTime, hA] using h⟩
    · have htop : restrictTime τ A ω = ⊤ := by simp [restrictTime, hA]
      rw [htop] at h
      exact absurd h.symm (WithTop.coe_ne_top (a := t))
  · rintro ⟨hA, hτ⟩
    unfold restrictTime
    rw [ite_eq_left hA, hτ]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For fixed `ω`, the section of a union of restricted graphs is countable. -/
private lemma node_section_countable (τ : ℕ → Ω → WithTop ℝ≥0) (B : ℕ → Set Ω) (ω : Ω) :
    ({t : ℝ≥0 | (t, ω) ∈ ⋃ n, {p : ℝ≥0 × Ω | τ n p.2 = (p.1 : WithTop ℝ≥0)} ∩
      (Set.univ ×ˢ B n)}).Countable := by
  refine (Set.countable_range fun n => (τ n ω).untopD 0).mono ?_
  intro t ht
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_univ, true_and] at ht
  rcases ht with ⟨n, hτ, _⟩
  refine ⟨n, ?_⟩
  change WithTop.untopD 0 (τ n ω) = t
  rw [hτ, WithTop.untopD_coe]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A measure carried by a countable set is purely atomic, without a σ-finiteness assumption. -/
private lemma node_isPurelyAtomic_of_countable_carrier {μ : Measure ℝ≥0} {C : Set ℝ≥0}
    (hC : C.Countable) (hcarrier : μ Cᶜ = 0) : μ.IsPurelyAtomic := by
  unfold Measure.IsPurelyAtomic
  have hrest : μ (C ∩ (Measure.atoms μ)ᶜ) = 0 := by
    have hset : C ∩ (Measure.atoms μ)ᶜ = ⋃ x ∈ C ∩ (Measure.atoms μ)ᶜ, ({x} : Set ℝ≥0) := by
      ext x
      simp
    rw [hset]
    refine (measure_biUnion_null_iff (hC.mono Set.inter_subset_left)).2 ?_
    intro x hx
    have hx' : x ∉ Measure.atoms μ := hx.2
    have h0 : ¬ (0 < μ {x}) := by simpa [Measure.atoms] using hx'
    exact le_antisymm (not_lt.mp h0) zero_le
  have hsub : (Measure.atoms μ)ᶜ ⊆ Cᶜ ∪ (C ∩ (Measure.atoms μ)ᶜ) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inr ⟨hxC, hx⟩
    · exact Or.inl hxC
  exact measure_mono_null hsub (measure_union_null hcarrier hrest)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If a σ-finite measure's atoms are covered by two disjoint countable sets, the measure is the
sum of its diffuse restriction and its restrictions to the two sets. -/
private lemma node_measure_eq_diffuse_add_restricts {μ : Measure ℝ≥0} [SigmaFinite μ]
    {S T : Set ℝ≥0} (hSc : S.Countable) (hTc : T.Countable)
    (hdisj : Disjoint S T) (hcover : Measure.atoms μ ⊆ S ∪ T) :
    μ = μ.restrict (Measure.atoms μ)ᶜ + μ.restrict S + μ.restrict T := by
  let A : Set ℝ≥0 := Measure.atoms μ
  have hAc : A.Countable := by
    simpa [A, Measure.atoms] using
      (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
        (As := fun x : ℝ≥0 => ({x} : Set ℝ≥0))
        (fun x => measurableSet_singleton x)
        (fun x y hxy => Set.disjoint_singleton.mpr hxy))
  have hAm : MeasurableSet A := hAc.measurableSet
  have hSm : MeasurableSet S := hSc.measurableSet
  have hTm : MeasurableSet T := hTc.measurableSet
  have hSnull : μ (S ∩ Aᶜ) = 0 := by
    have hset : S ∩ Aᶜ = ⋃ x ∈ S ∩ Aᶜ, ({x} : Set ℝ≥0) := by
      ext x
      simp
    rw [hset]
    refine (measure_biUnion_null_iff (hSc.mono Set.inter_subset_left)).2 ?_
    intro x hx
    have hx' : x ∉ A := hx.2
    have h0 : ¬ (0 < μ {x}) := by simpa [A, Measure.atoms] using hx'
    exact le_antisymm (not_lt.mp h0) zero_le
  have hTnull : μ (T ∩ Aᶜ) = 0 := by
    have hset : T ∩ Aᶜ = ⋃ x ∈ T ∩ Aᶜ, ({x} : Set ℝ≥0) := by
      ext x
      simp
    rw [hset]
    refine (measure_biUnion_null_iff (hTc.mono Set.inter_subset_left)).2 ?_
    intro x hx
    have hx' : x ∉ A := hx.2
    have h0 : ¬ (0 < μ {x}) := by simpa [A, Measure.atoms] using hx'
    exact le_antisymm (not_lt.mp h0) zero_le
  have hSAeq : S ∩ A =ᵐ[μ] S := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hset : (S ∩ A) \ S = ∅ := Set.sdiff_eq_empty.mpr Set.inter_subset_left
      rw [hset, measure_empty]
    · have hset : S \ (S ∩ A) = S ∩ Aᶜ := by
        ext x; simp [Set.mem_sdiff, Set.mem_inter_iff]
      rw [hset]
      exact hSnull
  have hTAeq : T ∩ A =ᵐ[μ] T := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hset : (T ∩ A) \ T = ∅ := Set.sdiff_eq_empty.mpr Set.inter_subset_left
      rw [hset, measure_empty]
    · have hset : T \ (T ∩ A) = T ∩ Aᶜ := by
        ext x; simp [Set.mem_sdiff, Set.mem_inter_iff]
      rw [hset]
      exact hTnull
  let A0 : Set ℝ≥0 := Aᶜ
  let S0 : Set ℝ≥0 := S ∩ A
  let T0 : Set ℝ≥0 := T ∩ A
  have hdisj01 : Disjoint A0 S0 := by
    rw [Set.disjoint_left]
    intro x hx0 hxS
    exact hx0 hxS.2
  have hdisj12 : Disjoint S0 T0 := by
    rw [Set.disjoint_left]
    intro x hxS hxT
    exact Set.disjoint_left.mp hdisj hxS.1 hxT.1
  have hU : A0 ∪ S0 ∪ T0 = Set.univ := by
    ext x
    dsimp only [A0, S0, T0]
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ A
    · rcases hcover hx with hxS | hxT
      · exact Or.inl (Or.inr ⟨hxS, hx⟩)
      · exact Or.inr ⟨hxT, hx⟩
    · exact Or.inl (Or.inl hx)
  have hdisj_union12 : Disjoint (A0 ∪ S0) T0 := by
    rw [Set.disjoint_left]
    intro x hx hxT
    rcases hx with hx0 | hxS
    · exact hx0 hxT.2
    · exact Set.disjoint_left.mp hdisj12 hxS hxT
  have hmain : μ = μ.restrict A0 + μ.restrict S0 + μ.restrict T0 := by
    calc
      μ = μ.restrict Set.univ := (Measure.restrict_univ).symm
      _ = μ.restrict (A0 ∪ S0 ∪ T0) := by rw [hU]
      _ = μ.restrict (A0 ∪ S0) + μ.restrict T0 := by
        rw [Measure.restrict_union hdisj_union12 (hTm.inter hAm)]
      _ = (μ.restrict A0 + μ.restrict S0) + μ.restrict T0 := by
        rw [Measure.restrict_union hdisj01 (hSm.inter hAm)]
  have hSArestrict : μ.restrict S0 = μ.restrict S := Measure.restrict_congr_set hSAeq
  have hTArestrict : μ.restrict T0 = μ.restrict T := Measure.restrict_congr_set hTAeq
  rw [hSArestrict, hTArestrict] at hmain
  simpa [A, A0] using hmain

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A diffuse measure whose sum with a measure supported off a countable set `A` is `μ` is the
restriction of `μ` to `Aᶜ`. -/
private lemma node_eq_restrict_compl_of_diffuse_supported {μ c a : Measure ℝ≥0} {A : Set ℝ≥0}
    (hAc : A.Countable) (hAmeas : MeasurableSet A) (hdecomp : μ = c + a)
    (hdiff : ∀ t, c {t} = 0) (hsupp : a Aᶜ = 0) :
    c = μ.restrict Aᶜ := by
  have hcA : c A = 0 := by
    have hset : A = ⋃ t ∈ A, ({t} : Set ℝ≥0) := by
      ext t
      simp
    rw [hset]
    refine (measure_biUnion_null_iff hAc).2 ?_
    intro t _
    exact hdiff t
  ext B hB
  rw [Measure.restrict_apply hB]
  have hcB : c B = c (B ∩ Aᶜ) := by
    have hBsplit : B = (B ∩ A) ∪ (B \ A) := by
      ext x
      simp
    have hdisj : Disjoint (B ∩ A) (B \ A) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1.2
    calc
      c B = c ((B ∩ A) ∪ (B \ A)) := congrArg c hBsplit
      _ = c (B ∩ A) + c (B \ A) := measure_union hdisj (hB.diff hAmeas)
      _ = 0 + c (B \ A) := by
        have hzero : c (B ∩ A) = 0 := measure_mono_null Set.inter_subset_right hcA
        rw [hzero]
      _ = c (B ∩ Aᶜ) := by
        rw [zero_add]
        have hsetE : B \ A = B ∩ Aᶜ := by
          rw [Set.sdiff_eq_compl_inter, Set.inter_comm]
        rw [hsetE]
  have hμB : μ (B ∩ Aᶜ) = c (B ∩ Aᶜ) := by
    rw [hdecomp, Measure.add_apply,
      measure_mono_null Set.inter_subset_right hsupp, add_zero]
  exact hcB.trans hμB.symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Two measures supported on a countable set and agreeing on all its singletons are equal. -/
private lemma node_measure_eq_of_countable_support {μ ν : Measure ℝ≥0} {A : Set ℝ≥0}
    (hAc : A.Countable) (hμA : μ Aᶜ = 0) (hνA : ν Aᶜ = 0)
    (hsing : ∀ t ∈ A, μ {t} = ν {t}) : μ = ν := by
  have hAm : MeasurableSet A := hAc.measurableSet
  have hreduce : ∀ (ρ : Measure ℝ≥0), ρ Aᶜ = 0 → ∀ B, MeasurableSet B →
      ρ B = ρ (B ∩ A) := by
    intro ρ hρA B hB
    have hBsplit : B = (B ∩ A) ∪ (B \ A) := by
      ext x
      simp
    have hdisj : Disjoint (B ∩ A) (B \ A) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1.2
    calc
      ρ B = ρ ((B ∩ A) ∪ (B \ A)) := congrArg ρ hBsplit
      _ = ρ (B ∩ A) + ρ (B \ A) := measure_union hdisj (hB.diff hAm)
      _ = ρ (B ∩ A) := by
        have hzero : ρ (B \ A) = 0 :=
          measure_mono_null (fun x hx => hx.2) hρA
        rw [hzero, add_zero]
  ext B hB
  rw [hreduce μ hμA B hB, hreduce ν hνA B hB]
  have hset : B ∩ A = ⋃ t ∈ B ∩ A, ({t} : Set ℝ≥0) := by
    ext x
    simp
  have hpair : (B ∩ A).PairwiseDisjoint fun t : ℝ≥0 => ({t} : Set ℝ≥0) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ t ∈ B ∩ A, MeasurableSet ({t} : Set ℝ≥0) := fun t _ =>
    measurableSet_singleton t
  have hμunion : μ (B ∩ A) = ∑' t : (B ∩ A : Set ℝ≥0), μ {t.1} := by
    conv_lhs => rw [hset]
    exact measure_biUnion (hAc.mono Set.inter_subset_right) hpair hmeas
  have hνunion : ν (B ∩ A) = ∑' t : (B ∩ A : Set ℝ≥0), ν {t.1} := by
    conv_lhs => rw [hset]
    exact measure_biUnion (hAc.mono Set.inter_subset_right) hpair hmeas
  rw [hμunion, hνunion]
  congr 1
  funext t
  exact hsing t.1 t.2.2

/-- Step 1 of the proof of [kallenberg2021], Theorem 10.17: every atom of an adapted time random
measure occurs almost surely at a predictable or a totally inaccessible time, from fixed countable
families. -/
private lemma node_exists_predictable_inaccessible_cover (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ)) :
    ∃ ρ ι : ℕ → Ω → WithTop ℝ≥0,
      (∀ k, IsPredictableTime 𝓕 P (ρ k)) ∧
      (∀ k, IsTotallyInaccessibleTime 𝓕 P (ι k)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < ξ ω {t} →
        (∃ k, ρ k ω = (t : WithTop ℝ≥0)) ∨ (∃ k, ι k ω = (t : WithTop ℝ≥0)) := by
  let eQ : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let σ : ℚ → Ω → WithTop ℝ≥0 := fun q => nodeHittingTime ξ q
  have hσ : ∀ q, IsStoppingTime 𝓕 (σ q) := fun q =>
    node_isStoppingTime_hittingTime h𝓕 hξ hadapted q
  have hdata : ∀ q : ℚ, ∃ (A : Set Ω) (τ : ℕ → Ω → WithTop ℝ≥0),
      MeasurableSet[(hσ q).ambientSpace] A ∧ A ⊆ {ω | σ q ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime (σ q) A) ∧
      IsTotallyInaccessibleTime 𝓕 P (restrictTime (σ q) Aᶜ) ∧
      (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime (σ q) A) →
        (t, ω) ∈ ⋃ n, timeGraph (τ n) := by
    intro q
    obtain ⟨A, hAamb, hAsub, hAacc, hAti⟩ :=
      exists_isAccessibleTime_restrictTime h𝓕 (hσ q)
    obtain ⟨τ, hτpred, hτcov⟩ :=
      exists_isPredictableTime_timeGraph_subset h𝓕 (hσ q) hAamb hAsub hAacc hAti
    exact ⟨A, τ, hAamb, hAsub, hAacc, hAti, hτpred, hτcov⟩
  choose A τ hAamb hAsub hAacc hAti hτpred hτcov using hdata
  let e : ℕ ≃ ℚ × ℕ := (Denumerable.eqv (ℚ × ℕ)).symm
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun k => τ (e k).1 (e k).2
  let ι : ℕ → Ω → WithTop ℝ≥0 := fun k => restrictTime (σ (eQ k)) (A (eQ k))ᶜ
  refine ⟨ρ, ι, ?_, ?_, ?_⟩
  · intro k
    exact hτpred (e k).1 (e k).2
  · intro k
    exact hAti (eQ k)
  · have hcov_all : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0,
        (t, ω) ∈ timeGraph (restrictTime (σ q) (A q)) →
          (t, ω) ∈ ⋃ n, timeGraph (τ q n) := ae_all_iff.2 hτcov
    filter_upwards [hcov_all] with ω hcov t htpos
    obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hξ htpos
    have hσq : σ q ω = (t : WithTop ℝ≥0) := hq
    by_cases hωA : ω ∈ A q
    · left
      have hgraph : (t, ω) ∈ timeGraph (restrictTime (σ q) (A q)) := by
        change restrictTime (σ q) (A q) ω = (t : WithTop ℝ≥0)
        simp only [restrictTime, ite_eq_left hωA, hσq]
      have hmem := hcov q t hgraph
      rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
      refine ⟨e.symm (q, n), ?_⟩
      have he : e (e.symm (q, n)) = (q, n) := e.apply_symm_apply (q, n)
      simp only [ρ, he]
      simpa [timeGraph] using hn
    · right
      refine ⟨eQ.symm q, ?_⟩
      have heQ : eQ (eQ.symm q) = q := eQ.apply_symm_apply q
      simp only [ι, heQ]
      have hmemc : ω ∈ (A q)ᶜ := hωA
      simp only [restrictTime, ite_eq_left hmemc, hσq]

/-- [kallenberg2021], Theorem 10.17 (i), uniqueness: the three parts are almost surely unique. They
are not assumed to be adapted. -/
theorem isJumpDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) {ξc ξq ξa ηc ηq ηa : Ω → Measure ℝ≥0}
    (h : IsJumpDecomposition 𝓕 P ξ ξc ξq ξa) (h' : IsJumpDecomposition 𝓕 P ξ ηc ηq ηa) :
    ∀ᵐ ω ∂P, ξc ω = ηc ω ∧ ξq ω = ηq ω ∧ ξa ω = ηa ω := by
  obtain ⟨ρ, ι, hρ, hι, hcover⟩ :=
    node_exists_predictable_inaccessible_cover h𝓕 hξ hadapted
  have hql : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0, ρ k ω = (t : WithTop ℝ≥0) → ξq ω {t} = 0 :=
    ae_all_iff.2 fun k => h.isQuasiLeftContinuousMeasure (ρ k) (hρ k)
  have hql' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0, ρ k ω = (t : WithTop ℝ≥0) → ηq ω {t} = 0 :=
    ae_all_iff.2 fun k => h'.isQuasiLeftContinuousMeasure (ρ k) (hρ k)
  have hac : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0, ι k ω = (t : WithTop ℝ≥0) → ξa ω {t} = 0 :=
    ae_all_iff.2 fun k => h.isAccessibleMeasure.measure_eq_zero (ι k) (hι k)
  have hac' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0, ι k ω = (t : WithTop ℝ≥0) → ηa ω {t} = 0 :=
    ae_all_iff.2 fun k => h'.isAccessibleMeasure.measure_eq_zero (ι k) (hι k)
  filter_upwards [h.ae_eq, h'.ae_eq, h.diffuse, h'.diffuse, h.isPurelyAtomic,
    h'.isPurelyAtomic, hql, hql', hac, hac', hcover] with
      ω hμeq hμeq' hdiff hdiff' hpa hpa' hqlω hqlω' hacω hacω' hcovω
  have : (ξ ω).IsBoundedlyFinite := hξ.isBoundedlyFinite ω
  have : SigmaFinite (ξ ω) := Measure.sigmaFinite_of_isBoundedlyFinite (ξ ω)
  let A : Set ℝ≥0 := Measure.atoms (ξ ω)
  have hAc : A.Countable := by
    simpa [A, Measure.atoms] using
      (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ξ ω)
        (As := fun x : ℝ≥0 => ({x} : Set ℝ≥0))
        (fun x => measurableSet_singleton x)
        (fun x y hxy => Set.disjoint_singleton.mpr hxy))
  have hAm : MeasurableSet A := hAc.measurableSet
  have hAeq : A = Measure.atoms (ξq ω + ξa ω) := by
    ext t
    change (0 < ξ ω {t}) ↔ (0 < (ξq ω + ξa ω) {t})
    rw [hμeq, Measure.add_apply, Measure.add_apply, hdiff t, Measure.add_apply, zero_add]
  have hAeq' : A = Measure.atoms (ηq ω + ηa ω) := by
    ext t
    change (0 < ξ ω {t}) ↔ (0 < (ηq ω + ηa ω) {t})
    rw [hμeq', Measure.add_apply, Measure.add_apply, hdiff' t, Measure.add_apply, zero_add]
  have hpaA : (ξq ω + ξa ω) Aᶜ = 0 := by
    rw [hAeq]
    exact hpa
  have hpaA' : (ηq ω + ηa ω) Aᶜ = 0 := by
    rw [hAeq']
    exact hpa'
  have hqA : ξq ω Aᶜ = 0 := by
    have hsum : ξq ω Aᶜ + ξa ω Aᶜ = 0 := by simpa [Measure.add_apply] using hpaA
    exact le_antisymm ((le_self_add).trans_eq hsum) zero_le
  have haA : ξa ω Aᶜ = 0 := by
    have hsum : ξq ω Aᶜ + ξa ω Aᶜ = 0 := by simpa [Measure.add_apply] using hpaA
    exact le_antisymm ((le_add_self).trans_eq hsum) zero_le
  have hqA' : ηq ω Aᶜ = 0 := by
    have hsum : ηq ω Aᶜ + ηa ω Aᶜ = 0 := by simpa [Measure.add_apply] using hpaA'
    exact le_antisymm ((le_self_add).trans_eq hsum) zero_le
  have haA' : ηa ω Aᶜ = 0 := by
    have hsum : ηq ω Aᶜ + ηa ω Aᶜ = 0 := by simpa [Measure.add_apply] using hpaA'
    exact le_antisymm ((le_add_self).trans_eq hsum) zero_le
  have hdecomp : ξ ω = ξc ω + (ξq ω + ξa ω) := by rw [hμeq, add_assoc]
  have hdecomp' : ξ ω = ηc ω + (ηq ω + ηa ω) := by rw [hμeq', add_assoc]
  have hc_eq : ξc ω = (ξ ω).restrict Aᶜ :=
    node_eq_restrict_compl_of_diffuse_supported hAc hAm hdecomp hdiff hpaA
  have hc'_eq : ηc ω = (ξ ω).restrict Aᶜ :=
    node_eq_restrict_compl_of_diffuse_supported hAc hAm hdecomp' hdiff' hpaA'
  have hsing : ∀ t ∈ A, ξq ω {t} = ηq ω {t} ∧ ξa ω {t} = ηa ω {t} := by
    intro t ht
    have hμqa : ξ ω {t} = ξq ω {t} + ξa ω {t} := by
      rw [hμeq, Measure.add_apply, Measure.add_apply, hdiff t, zero_add]
    have hμqa' : ξ ω {t} = ηq ω {t} + ηa ω {t} := by
      rw [hμeq', Measure.add_apply, Measure.add_apply, hdiff' t, zero_add]
    rcases hcovω t ht with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hq0 : ξq ω {t} = 0 := hqlω k t hk
      have hq0' : ηq ω {t} = 0 := hqlω' k t hk
      refine ⟨hq0.trans hq0'.symm, ?_⟩
      have ha : ξa ω {t} = ξ ω {t} := by rw [hμqa, hq0, zero_add]
      have ha' : ηa ω {t} = ξ ω {t} := by rw [hμqa', hq0', zero_add]
      exact ha.trans ha'.symm
    · have ha0 : ξa ω {t} = 0 := hacω k t hk
      have ha0' : ηa ω {t} = 0 := hacω' k t hk
      refine ⟨?_, ha0.trans ha0'.symm⟩
      have hq : ξq ω {t} = ξ ω {t} := by rw [hμqa, ha0, add_zero]
      have hq' : ηq ω {t} = ξ ω {t} := by rw [hμqa', ha0', add_zero]
      exact hq.trans hq'.symm
  have hq_eq : ξq ω = ηq ω :=
    node_measure_eq_of_countable_support hAc hqA hqA' (fun t ht => (hsing t ht).1)
  have ha_eq : ξa ω = ηa ω :=
    node_measure_eq_of_countable_support hAc haA haA' (fun t ht => (hsing t ht).2)
  exact ⟨hc_eq.trans hc'_eq.symm, hq_eq, ha_eq⟩

/-- [kallenberg2021], Theorem 10.17 (ii): the accessible part is almost surely carried by the union
of the graphs of countably many predictable times. These graphs are pairwise disjoint, for every
`ω`. A time equal to `⊤` has an empty graph. -/
theorem exists_isPredictableTime_accessible_part (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ))
    {ξc ξq ξa : Ω → Measure ℝ≥0} (h : IsJumpDecomposition 𝓕 P ξ ξc ξq ξa) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ timeGraph (τ n)) ∧
        ∀ᵐ ω ∂P, ξa ω {t | (t, ω) ∉ ⋃ n, timeGraph (τ n)} = 0 := by
  obtain ⟨ρ, ι, hρ, hι, hcover⟩ :=
    node_exists_predictable_inaccessible_cover h𝓕 hξ hadapted
  have hρstopping : ∀ k, IsStoppingTime 𝓕 (ρ k) := fun k =>
    isStoppingTime_of_isPredictableTime h𝓕 (hρ k)
  let G : ℕ → Set Ω := fun k => ⋂ j : Fin k, {ω | ρ j.1 ω ≠ ρ k ω}
  have hG : ∀ k, MeasurableSet[𝓕.strictPast (ρ k)] (G k) := by
    intro k
    refine MeasurableSet.iInter fun j : Fin k => ?_
    have h1 : MeasurableSet[𝓕.strictPast (ρ k)] {ω | ρ j.1 ω < ρ k ω} :=
      (measurableSet_strictPast_lt h𝓕 (hρstopping j.1) (hρ k)).2
    have h2 : MeasurableSet[𝓕.strictPast (ρ k)] {ω | ρ k ω < ρ j.1 ω} :=
      (measurableSet_strictPast_lt h𝓕 (hρstopping k) (hρ j.1)).1
    have hset : {ω | ρ j.1 ω ≠ ρ k ω} =
        {ω | ρ j.1 ω < ρ k ω} ∪ {ω | ρ k ω < ρ j.1 ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hne
        exact lt_or_gt_of_ne hne
      · rintro (hlt | hgt)
        · exact ne_of_lt hlt
        · exact ne_of_gt hgt
    rw [hset]
    exact h1.union h2
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun k => restrictTime (ρ k) (G k)
  have hτpred : ∀ k, IsPredictableTime 𝓕 P (τ k) := fun k =>
    isPredictableTime_restrictTime h𝓕 (hρ k) (hG k)
  have hdisj : Pairwise (Function.onFun Disjoint fun n => timeGraph (τ n)) := by
    intro m n hmn
    change Disjoint (timeGraph (τ m)) (timeGraph (τ n))
    rw [Set.disjoint_left]
    rintro ⟨t, ω⟩ hpm hpn
    have hpm' : ω ∈ G m ∧ ρ m ω = (t : WithTop ℝ≥0) :=
      node_restrictTime_eq_coe_iff.mp (by simpa [timeGraph] using hpm)
    have hpn' : ω ∈ G n ∧ ρ n ω = (t : WithTop ℝ≥0) :=
      node_restrictTime_eq_coe_iff.mp (by simpa [timeGraph] using hpn)
    have hmG : ∀ j : Fin m, ρ j.1 ω ≠ ρ m ω := by
      simpa [G] using hpm'.1
    have hnG : ∀ j : Fin n, ρ j.1 ω ≠ ρ n ω := by
      simpa [G] using hpn'.1
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hnG ⟨m, hlt⟩ (hpm'.2.trans hpn'.2.symm)
    · exact hmG ⟨n, hgt⟩ (hpn'.2.trans hpm'.2.symm)
  have hgraph_subset : ∀ ω : Ω, ∀ t : ℝ≥0,
      (∃ k, ρ k ω = (t : WithTop ℝ≥0)) → (t, ω) ∈ ⋃ n, timeGraph (τ n) := by
    intro ω t hex
    let S : Set ℕ := {j | ρ j ω = (t : WithTop ℝ≥0)}
    have hS : S.Nonempty := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k, hk⟩
    let j := Nat.find hS
    have hjS : ρ j ω = (t : WithTop ℝ≥0) := Nat.find_spec hS
    have hjmin : ∀ i < j, ρ i ω ≠ (t : WithTop ℝ≥0) := by
      intro i hi hit
      exact Nat.find_min hS (by simpa [j] using hi) hit
    have hωG : ω ∈ G j := by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq]
      intro i
      rw [hjS]
      exact hjmin i.1 i.2
    have hτj : τ j ω = (t : WithTop ℝ≥0) := by
      have hres : τ j ω = ρ j ω := by simp [τ, restrictTime, hωG]
      rw [hres, hjS]
    exact Set.mem_iUnion.mpr ⟨j, by simpa [timeGraph] using hτj⟩
  have hac : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0,
      ι k ω = (t : WithTop ℝ≥0) → ξa ω {t} = 0 :=
    ae_all_iff.2 fun k => h.isAccessibleMeasure.measure_eq_zero (ι k) (hι k)
  refine ⟨τ, hτpred, hdisj, ?_⟩
  filter_upwards [h.ae_eq, h.isAccessibleMeasure.isPurelyAtomic, hac, hcover] with
    ω hμeq hpa hacω hcovω
  refine measure_mono_null ?_ (by simpa [Measure.IsPurelyAtomic] using hpa)
  intro t ht
  rw [Set.mem_compl_iff]
  intro htatom
  have htpos_a : 0 < ξa ω {t} := by simpa [Measure.atoms] using htatom
  have hle : ξa ω {t} ≤ ξ ω {t} := by
    rw [hμeq, Measure.add_apply, Measure.add_apply]
    exact le_add_self
  have htpos : 0 < ξ ω {t} := lt_of_lt_of_le htpos_a hle
  rcases hcovω t htpos with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ht (hgraph_subset ω t ⟨k, hk⟩)
  · exact (ne_of_gt htpos_a) (hacω k t hk)

/-- [kallenberg2021], Theorem 10.17 (i), existence: an adapted random measure `ξ` on `(0, ∞)`,
locally integrable or not, is almost surely a sum `ξc + ξq + ξa`, where `ξc` is diffuse,
`ξq + ξa` is purely atomic, `ξq` is quasi-left-continuous and `ξa` is accessible. The three parts
are adapted random measures. -/
theorem exists_isJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) :
    ∃ ξc ξq ξa : Ω → Measure ℝ≥0, IsJumpDecomposition 𝓕 P ξ ξc ξq ξa ∧
      (IsTimeRandomMeasure ξc ∧ Adapted 𝓕 (massProcess ξc)) ∧
        (IsTimeRandomMeasure ξq ∧ Adapted 𝓕 (massProcess ξq)) ∧
          IsTimeRandomMeasure ξa ∧ Adapted 𝓕 (massProcess ξa) := by
  let eQ : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n => nodeHittingTime ξ (eQ n)
  have hσ : ∀ n, IsStoppingTime 𝓕 (σ n) := fun n =>
    node_isStoppingTime_hittingTime h𝓕 hξ hadapted (eQ n)
  let E : ℕ → Set Ω := fun n =>
    {ω | σ n ω < ⊤} ∩ ⋂ k : Fin n, {ω | σ k.1 ω ≠ σ n ω}
  have hE : ∀ n, MeasurableSet[(hσ n).ambientSpace] (E n) := by
    intro n
    refine (node_measurableSet_lt_top_ambientSpace (hσ n)).inter ?_
    refine MeasurableSet.iInter fun k : Fin n => ?_
    have hk : MeasurableSet[(hσ n).ambientSpace] {ω | σ k.1 ω = σ n ω} :=
      node_measurableSet_time_eq (hσ k.1) (hσ n)
    exact hk.compl
  let θ : ℕ → Ω → WithTop ℝ≥0 := fun n => restrictTime (σ n) (E n)
  have hθ : ∀ n, IsStoppingTime 𝓕 (θ n) := fun n =>
    isStoppingTime_restrictTime (hσ n) (hE n)
  have hdata : ∀ n : ℕ, ∃ A : Set Ω,
      MeasurableSet[(hθ n).ambientSpace] A ∧ A ⊆ {ω | θ n ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime (θ n) A) ∧
      IsTotallyInaccessibleTime 𝓕 P (restrictTime (θ n) Aᶜ) := fun n =>
    exists_isAccessibleTime_restrictTime h𝓕 (hθ n)
  choose A hAamb hAsub hAacc hAti using hdata
  let B : ℕ → Set Ω := fun n => {ω | θ n ω < ⊤} \ A n
  have hBamb : ∀ n, MeasurableSet[(hθ n).ambientSpace] (B n) := fun n =>
    (node_measurableSet_lt_top_ambientSpace (hθ n)).diff (hAamb n)
  let Dq : Set (ℝ≥0 × Ω) :=
    ⋃ n, {p | θ n p.2 = (p.1 : WithTop ℝ≥0)} ∩ (Set.univ ×ˢ B n)
  let Da : Set (ℝ≥0 × Ω) :=
    ⋃ n, {p | θ n p.2 = (p.1 : WithTop ℝ≥0)} ∩ (Set.univ ×ˢ A n)
  let ξc : Ω → Measure ℝ≥0 := fun ω => (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ
  let ξq : Ω → Measure ℝ≥0 := fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ Dq}
  let ξa : Ω → Measure ℝ≥0 := fun ω => (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ Da}
  have hθdisj : ∀ ω m n, m ≠ n → ∀ t : ℝ≥0,
      ¬ (θ m ω = (t : WithTop ℝ≥0) ∧ θ n ω = (t : WithTop ℝ≥0)) := by
    intro ω m n hmn t h
    have hm := node_restrictTime_eq_coe_iff.mp h.1
    have hn := node_restrictTime_eq_coe_iff.mp h.2
    have hmE : ∀ j : Fin m, σ j.1 ω ≠ σ m ω := by
      have hmem := hm.1
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hmem
      exact hmem.2
    have hnE : ∀ j : Fin n, σ j.1 ω ≠ σ n ω := by
      have hmem := hn.1
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hmem
      exact hmem.2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hnE ⟨m, hlt⟩ (hm.2.trans hn.2.symm)
    · exact hmE ⟨n, hgt⟩ (hn.2.trans hm.2.symm)
  have hDa_meas : MeasurableSet Da := by
    refine MeasurableSet.iUnion fun n => ?_
    exact (node_measurableSet_graph_of_stoppingTime (hθ n)).inter
      (MeasurableSet.univ.prod (node_ambientSpace_le_ambient (hθ n) _ (hAamb n)))
  have hDq_meas : MeasurableSet Dq := by
    refine MeasurableSet.iUnion fun n => ?_
    exact (node_measurableSet_graph_of_stoppingTime (hθ n)).inter
      (MeasurableSet.univ.prod (node_ambientSpace_le_ambient (hθ n) _ (hBamb n)))
  have hDq_count : ∀ ω, {t : ℝ≥0 | (t, ω) ∈ Dq}.Countable := fun ω =>
    node_section_countable θ B ω
  have hDa_count : ∀ ω, {t : ℝ≥0 | (t, ω) ∈ Da}.Countable := fun ω =>
    node_section_countable θ A ω
  have hcover_atoms : ∀ ω, ∀ t : ℝ≥0, 0 < ξ ω {t} →
      t ∈ {t : ℝ≥0 | (t, ω) ∈ Dq} ∪ {t : ℝ≥0 | (t, ω) ∈ Da} := by
    intro ω t htpos
    obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hξ htpos
    have hex : ∃ n, σ n ω = (t : WithTop ℝ≥0) := by
      refine ⟨eQ.symm q, ?_⟩
      have heQ : eQ (eQ.symm q) = q := eQ.apply_symm_apply q
      simpa [σ, heQ] using hq
    let S : Set ℕ := {n | σ n ω = (t : WithTop ℝ≥0)}
    have hS : S.Nonempty := by
      rcases hex with ⟨n, hn⟩
      exact ⟨n, hn⟩
    let n0 := Nat.find hS
    have hσn0 : σ n0 ω = (t : WithTop ℝ≥0) := Nat.find_spec hS
    have hmin : ∀ k < n0, σ k ω ≠ (t : WithTop ℝ≥0) := by
      intro k hk hkt
      exact Nat.find_min hS (by simpa [n0] using hk) hkt
    have hωE : ω ∈ E n0 := by
      constructor
      · change σ n0 ω < ⊤
        rw [hσn0]
        exact WithTop.coe_lt_top t
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro k
        rw [hσn0]
        exact hmin k.1 k.2
    have hθn0 : θ n0 ω = (t : WithTop ℝ≥0) := by
      have hres : θ n0 ω = σ n0 ω := by simp [θ, restrictTime, hωE]
      rw [hres, hσn0]
    have hθfin : θ n0 ω < ⊤ := by
      rw [hθn0]
      exact WithTop.coe_lt_top t
    by_cases hA : ω ∈ A n0
    · right
      change (t, ω) ∈ Da
      simp only [Da, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
        Set.mem_univ, true_and]
      exact ⟨n0, hθn0, hA⟩
    · left
      change (t, ω) ∈ Dq
      simp only [Dq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
        Set.mem_univ, true_and]
      exact ⟨n0, hθn0, hθfin, hA⟩
  have hdisj_sections : ∀ ω, Disjoint {t : ℝ≥0 | (t, ω) ∈ Dq} {t : ℝ≥0 | (t, ω) ∈ Da} := by
    intro ω
    rw [Set.disjoint_left]
    intro t htq hta
    change (t, ω) ∈ Dq at htq
    change (t, ω) ∈ Da at hta
    simp only [Dq, Da, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_univ, true_and] at htq hta
    rcases htq with ⟨m, hθm, hmB⟩
    rcases hta with ⟨n, hθn, hnA⟩
    have hmn : m = n := by
      by_contra hne
      exact hθdisj ω m n hne t ⟨hθm, hθn⟩
    subst hmn
    exact hmB.2 hnA
  have hξa_trm : IsTimeRandomMeasure ξa := by
    simpa [ξa] using node_isTimeRandomMeasure_restrict hξ hDa_meas
  have hξq_trm : IsTimeRandomMeasure ξq := by
    simpa [ξq] using node_isTimeRandomMeasure_restrict hξ hDq_meas
  have hξc_trm : IsTimeRandomMeasure ξc := by
    refine ⟨?_, ?_, ?_⟩
    · change Measurable fun ω => (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ
      exact node_measurable_diffusePart hξ
    · intro ω
      change (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ {0} = 0
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (hξ.measure_zero ω)
    · intro ω
      change ((ξ ω).restrict (Measure.atoms (ξ ω))ᶜ).IsBoundedlyFinite
      have hle : (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ ≤ ξ ω := Measure.restrict_le_self
      exact ⟨fun Bm hb => lt_of_le_of_lt (hle Bm)
        ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hb)⟩
  have hdecomp : ∀ ω, ξ ω = ξc ω + ξq ω + ξa ω := by
    intro ω
    have : (ξ ω).IsBoundedlyFinite := hξ.isBoundedlyFinite ω
    have : SigmaFinite (ξ ω) := Measure.sigmaFinite_of_isBoundedlyFinite (ξ ω)
    have h := node_measure_eq_diffuse_add_restricts (μ := ξ ω)
      (S := {t : ℝ≥0 | (t, ω) ∈ Dq}) (T := {t : ℝ≥0 | (t, ω) ∈ Da})
      (hDq_count ω) (hDa_count ω) (hdisj_sections ω) (hcover_atoms ω)
    simpa [ξc, ξq, ξa] using h
  have hdisj_B : ∀ ω m n, m ≠ n → ∀ t : ℝ≥0,
      ¬ (θ m ω = (t : WithTop ℝ≥0) ∧ ω ∈ B m ∧ θ n ω = (t : WithTop ℝ≥0) ∧ ω ∈ B n) := by
    intro ω m n hmn t h
    exact hθdisj ω m n hmn t ⟨h.1, h.2.2.1⟩
  have hdisj_A : ∀ ω m n, m ≠ n → ∀ t : ℝ≥0,
      ¬ (θ m ω = (t : WithTop ℝ≥0) ∧ ω ∈ A m ∧ θ n ω = (t : WithTop ℝ≥0) ∧ ω ∈ A n) := by
    intro ω m n hmn t h
    exact hθdisj ω m n hmn t ⟨h.1, h.2.2.1⟩
  have hBfin : ∀ n ω, ω ∈ B n → θ n ω < ⊤ := fun n ω hω => hω.1
  have hAfin : ∀ n ω, ω ∈ A n → θ n ω < ⊤ := fun n ω hω => hAsub n hω
  have hξq_adapted : Adapted 𝓕 (massProcess ξq) := by
    have h := node_adapted_restrict_union_graphs (ξ := ξ) hξ hadapted θ hθ B hBamb hBfin hdisj_B
    simpa [ξq, Dq] using h
  have hξa_adapted : Adapted 𝓕 (massProcess ξa) := by
    have h := node_adapted_restrict_union_graphs (ξ := ξ) hξ hadapted θ hθ A hAamb hAfin hdisj_A
    simpa [ξa, Da] using h
  have hlin : ∀ t : ℝ≥0, massProcess ξ t =
      fun ω => massProcess ξc t ω + massProcess ξq t ω + massProcess ξa t ω := by
    intro t
    funext ω
    have hξc_le : ξc ω ≤ ξ ω := by
      change (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ ≤ ξ ω
      exact Measure.restrict_le_self
    have hξq_le : ξq ω ≤ ξ ω := by
      change (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ Dq} ≤ ξ ω
      exact Measure.restrict_le_self
    have hξa_le : ξa ω ≤ ξ ω := by
      change (ξ ω).restrict {t : ℝ≥0 | (t, ω) ∈ Da} ≤ ξ ω
      exact Measure.restrict_le_self
    have hc_top : ξc ω (Set.Ioc 0 t) ≠ ⊤ :=
      ne_top_of_le_ne_top (node_mass_Ioc_lt_top hξ ω t).ne (hξc_le _)
    have hq_top : ξq ω (Set.Ioc 0 t) ≠ ⊤ :=
      ne_top_of_le_ne_top (node_mass_Ioc_lt_top hξ ω t).ne (hξq_le _)
    have ha_top : ξa ω (Set.Ioc 0 t) ≠ ⊤ :=
      ne_top_of_le_ne_top (node_mass_Ioc_lt_top hξ ω t).ne (hξa_le _)
    unfold massProcess
    rw [hdecomp ω, Measure.add_apply, Measure.add_apply,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hc_top, hq_top⟩) ha_top,
      ENNReal.toReal_add hc_top hq_top]
  have hξc_adapted : Adapted 𝓕 (massProcess ξc) := by
    intro t
    have hfun : massProcess ξc t =
        fun ω => massProcess ξ t ω - massProcess ξq t ω - massProcess ξa t ω := by
      funext ω
      have hlinω := congrFun (hlin t) ω
      linarith
    rw [hfun]
    exact ((hadapted t).sub (hξq_adapted t)).sub (hξa_adapted t)
  have hξc_diff : ∀ ω t, ξc ω {t} = 0 := by
    intro ω t
    change (ξ ω).restrict (Measure.atoms (ξ ω))ᶜ {t} = 0
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    by_cases ht : t ∈ Measure.atoms (ξ ω)
    · have hdisj : ({t} : Set ℝ≥0) ∩ (Measure.atoms (ξ ω))ᶜ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hnot⟩
        exact hnot ht
      rw [hdisj, measure_empty]
    · have hzero : (ξ ω) {t} = 0 := by
        have hnotpos : ¬ (0 < (ξ ω) {t}) := by simpa [Measure.atoms] using ht
        exact le_antisymm (not_lt.mp hnotpos) zero_le
      exact measure_mono_null Set.inter_subset_left hzero
  have hξqa_pure : ∀ ω, (ξq ω + ξa ω).IsPurelyAtomic := by
    intro ω
    let S : Set ℝ≥0 := {t : ℝ≥0 | (t, ω) ∈ Dq}
    let T : Set ℝ≥0 := {t : ℝ≥0 | (t, ω) ∈ Da}
    have hC : (S ∪ T).Countable := (hDq_count ω).union (hDa_count ω)
    have hcarrier : (ξq ω + ξa ω) (S ∪ T)ᶜ = 0 := by
      rw [Measure.add_apply]
      have hSTm : MeasurableSet (S ∪ T) := hC.measurableSet
      have hq0 : ξq ω (S ∪ T)ᶜ = 0 := by
        change (ξ ω).restrict S (S ∪ T)ᶜ = 0
        rw [Measure.restrict_apply hSTm.compl]
        have hdisj : (S ∪ T)ᶜ ∩ S = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hnot, hS⟩
          exact hnot (Or.inl hS)
        rw [hdisj, measure_empty]
      have ha0 : ξa ω (S ∪ T)ᶜ = 0 := by
        change (ξ ω).restrict T (S ∪ T)ᶜ = 0
        rw [Measure.restrict_apply hSTm.compl]
        have hdisj : (S ∪ T)ᶜ ∩ T = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hnot, hT⟩
          exact hnot (Or.inr hT)
        rw [hdisj, measure_empty]
      rw [hq0, ha0, add_zero]
    exact node_isPurelyAtomic_of_countable_carrier hC hcarrier
  have hξq_ql : IsQuasiLeftContinuousMeasure 𝓕 P ξq := by
    intro τ hτ
    have hnull : ∀ n, P {ω | ω ∈ B n ∧ τ ω = θ n ω} = 0 := by
      intro n
      have hzero := (hAti n).measure_eq_zero τ hτ
      refine measure_mono_null ?_ hzero
      intro ω hω
      rcases hω with ⟨hωB, hωeq⟩
      have hnotA : ω ∉ A n := hωB.2
      have hmemc : ω ∈ (A n)ᶜ := hnotA
      have hres : restrictTime (θ n) (A n)ᶜ ω = θ n ω := by
        simp [restrictTime, hmemc]
      exact ⟨hωeq.trans hres.symm, by rw [hres]; exact hωB.1⟩
    have hgood : ∀ᵐ ω ∂P, ∀ n, ¬ (ω ∈ B n ∧ τ ω = θ n ω) :=
      ae_all_iff.2 fun n => by
        rw [ae_iff]
        simpa using hnull n
    filter_upwards [hgood] with ω hω
    intro t ht
    change (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ Dq} {t} = 0
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    have hempty : ({t} : Set ℝ≥0) ∩ {s : ℝ≥0 | (s, ω) ∈ Dq} = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hst, hsDq⟩
      change (s, ω) ∈ Dq at hsDq
      simp only [Dq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
        Set.mem_univ, true_and] at hsDq
      rcases hsDq with ⟨n, hθn, hωB⟩
      apply hω n
      refine ⟨hωB, ?_⟩
      calc τ ω = (t : WithTop ℝ≥0) := ht
        _ = (s : WithTop ℝ≥0) := by rw [hst]
        _ = θ n ω := hθn.symm
    rw [hempty, measure_empty]
  have hξa_acc : IsAccessibleMeasure 𝓕 P ξa := by
    refine ⟨?_, ?_⟩
    · filter_upwards with ω
      let T : Set ℝ≥0 := {t : ℝ≥0 | (t, ω) ∈ Da}
      have hT : T.Countable := hDa_count ω
      have hcarrier : ξa ω Tᶜ = 0 := by
        change (ξ ω).restrict T Tᶜ = 0
        rw [Measure.restrict_apply hT.measurableSet.compl, Set.compl_inter_self, measure_empty]
      exact node_isPurelyAtomic_of_countable_carrier hT hcarrier
    · intro τ hτ
      have hnull : ∀ n, P {ω | ω ∈ A n ∧ τ ω = θ n ω} = 0 := by
        intro n
        have hzero := (hAacc n).measure_eq_zero τ hτ
        refine measure_mono_null ?_ hzero
        intro ω hω
        rcases hω with ⟨hωA, hωeq⟩
        have hres : restrictTime (θ n) (A n) ω = θ n ω := by
          simp [restrictTime, hωA]
        exact ⟨hωeq.trans hres.symm, by rw [hres]; exact hAsub n hωA⟩
      have hgood : ∀ᵐ ω ∂P, ∀ n, ¬ (ω ∈ A n ∧ τ ω = θ n ω) :=
        ae_all_iff.2 fun n => by
          rw [ae_iff]
          simpa using hnull n
      filter_upwards [hgood] with ω hω
      intro t ht
      change (ξ ω).restrict {s : ℝ≥0 | (s, ω) ∈ Da} {t} = 0
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      have hempty : ({t} : Set ℝ≥0) ∩ {s : ℝ≥0 | (s, ω) ∈ Da} = ∅ := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hst, hsDa⟩
        change (s, ω) ∈ Da at hsDa
        simp only [Da, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, true_and] at hsDa
        rcases hsDa with ⟨n, hθn, hωA⟩
        apply hω n
        refine ⟨hωA, ?_⟩
        calc τ ω = (t : WithTop ℝ≥0) := ht
          _ = (s : WithTop ℝ≥0) := by rw [hst]
          _ = θ n ω := hθn.symm
      rw [hempty, measure_empty]
  have hdecomp_struct : IsJumpDecomposition 𝓕 P ξ ξc ξq ξa :=
    { ae_eq := Filter.Eventually.of_forall hdecomp
      diffuse := Filter.Eventually.of_forall fun ω t => hξc_diff ω t
      isPurelyAtomic := Filter.Eventually.of_forall hξqa_pure
      isQuasiLeftContinuousMeasure := hξq_ql
      isAccessibleMeasure := hξa_acc }
  refine ⟨ξc, ξq, ξa, hdecomp_struct, ?_⟩
  constructor
  · exact ⟨hξc_trm, hξc_adapted⟩
  constructor
  · exact ⟨hξq_trm, hξq_adapted⟩
  · exact ⟨hξa_trm, hξa_adapted⟩

end JumpDecomposition

section NodeIII

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {ξ η : Ω → Measure ℝ≥0}

omit [𝓕.IsRightContinuous] in
/-- For a time random measure, the Stieltjes integral of the mass process is the integral against
the random measure itself. -/
private lemma nodeIII_stieltjesLIntegral_massProcess {ζ : Ω → Measure ℝ≥0}
    (hζ : IsTimeRandomMeasure ζ) (hadapted : Adapted 𝓕 (massProcess ζ))
    (V : ℝ≥0 → Ω → ℝ≥0∞) (ω : Ω) :
    stieltjesLIntegral V (massProcess ζ) ω = ∫⁻ t, V t ω ∂(ζ ω) := by
  unfold stieltjesLIntegral
  rw [(isTimeRandomMeasure_pathMeasure_and_massProcess.2 ζ hζ hadapted).2 ω]

omit [𝓕.IsRightContinuous] in
/-- The left-limit process of an increasing process is adapted. -/
private lemma nodeIII_adapted_leftLim {Y : ℝ≥0 → Ω → ℝ} (hY : IsIncreasingProcess 𝓕 Y) :
    Adapted 𝓕 fun t ω => Function.leftLim (fun s => Y s ω) t := by
  intro t
  change Measurable[𝓕 t] (fun ω => Function.leftLim (fun s => Y s ω) t)
  have hEq : (fun ω => Function.leftLim (fun s => Y s ω) t) =
      fun ω => ⨆ q : ℚ, (if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
        Y (nodeRatTime q) ω else 0) := by
    funext ω
    exact (node_iSup_ratTime_eq_leftLim hY.mono hY.zero t ω).symm
  rw [hEq]
  refine Measurable.iSup fun q => ?_
  by_cases hq : (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0)
  · have hq' : nodeRatTime q < t := WithTop.coe_lt_coe.mp hq
    have hfun : (fun ω => if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
        Y (nodeRatTime q) ω else 0) = Y (nodeRatTime q) := by
      funext ω
      rw [ite_eq_left hq]
    rw [hfun]
    exact (hY.adapted (nodeRatTime q)).mono (𝓕.mono hq'.le) le_rfl
  · have hfun : (fun ω => if (nodeRatTime q : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then
        Y (nodeRatTime q) ω else 0) = fun _ => (0 : ℝ) := by
      funext ω
      rw [ite_eq_right hq]
    rw [hfun]
    exact measurable_const

omit [𝓕.IsRightContinuous] in
/-- The left-limit process of a monotone path is left-continuous. -/
private lemma nodeIII_leftLim_isLeftContinuous {x : ℝ≥0 → ℝ} (hmono : Monotone x) :
    IsLeftContinuous fun t => Function.leftLim x t := by
  intro a
  have hcontIic : ContinuousWithinAt (Function.leftLim x) (Set.Iic a) a :=
    continuousWithinAt_leftLim_Iic (hmono.tendsto_leftLim a)
  exact hcontIic.mono (fun _ hz => hz.le)

omit [𝓕.IsRightContinuous] in
/-- The left-limit process of an increasing process is strongly predictable. -/
private lemma nodeIII_stronglyPredictable_leftLim {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsIncreasingProcess 𝓕 Y) :
    IsStronglyPredictable 𝓕 fun t ω => Function.leftLim (fun s => Y s ω) t :=
  isStronglyPredictable_of_isLeftContinuous
    (fun t => (nodeIII_adapted_leftLim hY t).stronglyMeasurable)
    (fun ω => nodeIII_leftLim_isLeftContinuous (hY.mono ω))

/-- The graph of a predictable time is predictable. -/
private lemma nodeIII_predictable_graph (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsPredictableTime 𝓕 P ρ) :
    MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | ρ p.2 = (p.1 : WithTop ℝ≥0)} := by
  have hρstop : IsStoppingTime 𝓕 ρ := isStoppingTime_of_isPredictableTime h𝓕 hρ
  have hstrong : IsStronglyPredictable 𝓕 (timeProcess ρ) :=
    ((isPredictableTime_tfae h𝓕 hρstop).out 1 2).mp hρ
  have hle : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | ρ p.2 ≤ (p.1 : WithTop ℝ≥0)} := by
    have hpre : (Function.uncurry (timeProcess ρ)) ⁻¹' {(1 : ℝ)} =
        {p : ℝ≥0 × Ω | ρ p.2 ≤ (p.1 : WithTop ℝ≥0)} := by
      ext p
      simp [Function.uncurry, timeProcess]
    rw [← hpre]
    exact hstrong.measurable (measurableSet_singleton (1 : ℝ))
  have hlt : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | ρ p.2 < (p.1 : WithTop ℝ≥0)} :=
    measurableSet_predictable_lt_time hρstop
  have hEq : {p : ℝ≥0 × Ω | ρ p.2 = (p.1 : WithTop ℝ≥0)} =
      {p : ℝ≥0 × Ω | ρ p.2 ≤ (p.1 : WithTop ℝ≥0)} \
        {p : ℝ≥0 × Ω | ρ p.2 < (p.1 : WithTop ℝ≥0)} := by
    ext p
    change (ρ p.2 = (p.1 : WithTop ℝ≥0)) ↔
      (ρ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ ¬ (ρ p.2 < (p.1 : WithTop ℝ≥0)))
    constructor
    · intro h
      exact ⟨h.le, by rw [h]; exact lt_irrefl _⟩
    · rintro ⟨hle, hnotlt⟩
      exact le_antisymm hle (not_lt.mp hnotlt)
  rw [hEq]
  exact hle.diff hlt

/-- An adapted time random measure whose mass process has a compensator is locally integrable. -/
private lemma nodeIII_localIntegrable_of_isCompensator
    (h𝓕 : 𝓕.IsCompleteFor P) {ζ θ : Ω → Measure ℝ≥0}
    (hζ : IsTimeRandomMeasure ζ) (hadapted : Adapted 𝓕 (massProcess ζ))
    (_hθ : IsTimeRandomMeasure θ) (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ)) :
    HasLocallyIntegrableLimit 𝓕 P (massProcess ζ) := by
  have _ := h𝓕
  let X : ℝ≥0 → Ω → ℝ := massProcess ζ
  let Y : ℝ≥0 → Ω → ℝ := massProcess θ
  have hX : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ζ hζ hadapted).1
  have hY : IsIncreasingProcess 𝓕 Y := hcomp.isIncreasingProcess
  obtain ⟨τ', hτ'loc, hτ'int⟩ := hcomp.hasLocallyIntegrableLimit
  obtain ⟨τ, hτloc, hτmart⟩ := hcomp.isLocalMartingale.exists_localizing
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - Y t ω
  have hM0 : ∀ ω, M 0 ω = 0 := by
    intro ω
    simp [M, X, Y, hX.zero ω, hY.zero ω]
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τ n ω) (τ' n ω)
  have hρloc : IsLocalizingSequence 𝓕 ρ P := hτloc.min hτ'loc
  have hρ_le_τ (n : ℕ) : ∀ ω, ρ n ω ≤ τ n ω := fun ω => min_le_left _ _
  have hρ_le_τ' (n : ℕ) : ∀ ω, ρ n ω ≤ τ' n ω := fun ω => min_le_right _ _
  have hρstop (n : ℕ) : IsStoppingTime 𝓕 (ρ n) := hρloc.isStoppingTime n
  have hρYint (n : ℕ) : HasIntegrableLimit P (stoppedProcess Y (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hY (hρ_le_τ' n) (hτ'int n)
  have hτM_mart (n : ℕ) : Martingale (stoppedProcess M (τ n)) 𝓕 P := by
    have h := hτmart n
    have hEq : (fun t ω => stoppedProcess M (τ n) t ω - M 0 ω) =
        stoppedProcess M (τ n) := by
      funext t ω
      rw [hM0 ω, sub_zero]
    rwa [hEq] at h
  have hMrc : ∀ ω, IsRightContinuous fun t => M t ω := fun ω =>
    (hX.isRightContinuous ω).sub (hY.isRightContinuous ω)
  have hρSA (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess M (ρ n)) := by
    have hpt : stoppedProcess M (ρ n) =
        fun t ω => stoppedProcess X (ρ n) t ω - stoppedProcess Y (ρ n) t ω :=
      node_stoppedProcess_sub X Y (ρ n)
    rw [hpt]
    exact (node_stronglyAdapted_stoppedProcess_of_rightContinuous hX.adapted hX.isRightContinuous
        (hρstop n)).sub
      (node_stronglyAdapted_stoppedProcess_of_rightContinuous hY.adapted hY.isRightContinuous
        (hρstop n))
  have hρ_mart (n : ℕ) : Martingale (stoppedProcess M (ρ n)) 𝓕 P :=
    node_martingale_stoppedProcess_of_le (hρstop n) (hρ_le_τ n) (hρSA n) (hτM_mart n) hMrc
  refine ⟨ρ, hρloc, fun n => ?_⟩
  let Xn : ℝ≥0 → Ω → ℝ := stoppedProcess X (ρ n)
  let Yn : ℝ≥0 → Ω → ℝ := stoppedProcess Y (ρ n)
  let Mn : ℝ≥0 → Ω → ℝ := stoppedProcess M (ρ n)
  have hXn_inc : IsIncreasingProcess 𝓕 Xn := node_isIncreasingProcess_stoppedProcess hX (hρstop n)
  have hYn_inc : IsIncreasingProcess 𝓕 Yn := node_isIncreasingProcess_stoppedProcess hY (hρstop n)
  have hXn_meas : ∀ t, Measurable (Xn t) := fun t =>
    ((hXn_inc.adapted t).mono (𝓕.le t) le_rfl)
  have hYn_meas : ∀ t, Measurable (Yn t) := fun t =>
    ((hYn_inc.adapted t).mono (𝓕.le t) le_rfl)
  have hXn_nonneg : ∀ t ω, 0 ≤ Xn t ω := by
    intro t ω
    simpa [hXn_inc.zero ω] using hXn_inc.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
  have hYn_nonneg : ∀ t ω, 0 ≤ Yn t ω := by
    intro t ω
    simpa [hYn_inc.zero ω] using hYn_inc.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
  have hYn_int (t : ℝ≥0) : Integrable (Yn t) P :=
    integrable_of_hasIntegrableLimit hYn_inc.mono hYn_inc.zero hYn_meas (hρYint n) t
  have hMn_int (t : ℝ≥0) : Integrable (Mn t) P := (hρ_mart n).integrable t
  have hMn_eq (t : ℝ≥0) : Mn t = fun ω => Xn t ω - Yn t ω := by
    have h := congrFun (node_stoppedProcess_sub X Y (ρ n)) t
    exact h
  have hXn_int (t : ℝ≥0) : Integrable (Xn t) P := by
    have hsub : Integrable (fun ω => Xn t ω - Yn t ω) P := by
      rw [← hMn_eq t]
      exact hMn_int t
    convert hsub.add (hYn_int t) using 1
    funext ω
    simp
  have hMn_zero (t : ℝ≥0) : ∫ ω, Mn t ω ∂P = 0 := by
    have hcond := (hρ_mart n).condExp_ae_eq (i := 0) (j := t) zero_le
    calc
      ∫ ω, Mn t ω ∂P = ∫ ω, P[Mn t | 𝓕 0] ω ∂P :=
        (integral_condExp (𝓕.le 0) (f := Mn t)).symm
      _ = ∫ ω, Mn 0 ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hcond] with ω hω
        exact hω
      _ = 0 := by
        have hzero : Mn 0 = fun _ => (0 : ℝ) := by
          funext ω
          simp [Mn, stoppedProcess, M, hX.zero ω, hY.zero ω]
        rw [hzero, integral_zero]
  have hExp_eq (t : ℝ≥0) : ∫ ω, Xn t ω ∂P = ∫ ω, Yn t ω ∂P := by
    have hsubint : ∫ ω, Mn t ω ∂P = ∫ ω, Xn t ω ∂P - ∫ ω, Yn t ω ∂P := by
      rw [hMn_eq t]
      exact integral_sub (hXn_int t) (hYn_int t)
    rw [hMn_zero t] at hsubint
    linarith
  have hXterm_eq : terminalValue Xn =
      fun ω => ⨆ k : ℕ, ENNReal.ofReal (Xn (k : ℝ≥0) ω) := by
    funext ω
    exact terminalValue_eq_iSup_natCast hXn_inc.mono ω
  have hnat_bound (k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Xn (k : ℝ≥0) ω) ∂P ≤ ∫⁻ ω, terminalValue Yn ω ∂P := by
    have hx := ofReal_integral_eq_lintegral_ofReal (hXn_int (k : ℝ≥0))
      (Eventually.of_forall (fun ω => hXn_nonneg (k : ℝ≥0) ω))
    have hy := ofReal_integral_eq_lintegral_ofReal (hYn_int (k : ℝ≥0))
      (Eventually.of_forall (fun ω => hYn_nonneg (k : ℝ≥0) ω))
    calc
      ∫⁻ ω, ENNReal.ofReal (Xn (k : ℝ≥0) ω) ∂P
          = ENNReal.ofReal (∫ ω, Xn (k : ℝ≥0) ω ∂P) := hx.symm
      _ = ENNReal.ofReal (∫ ω, Yn (k : ℝ≥0) ω ∂P) := by rw [hExp_eq]
      _ = ∫⁻ ω, ENNReal.ofReal (Yn (k : ℝ≥0) ω) ∂P := hy
      _ ≤ ∫⁻ ω, terminalValue Yn ω ∂P := by
        refine lintegral_mono fun ω => ?_
        exact le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Yn s ω)) (k : ℝ≥0)
  have hmono_g : Monotone fun k : ℕ =>
      fun ω => ENNReal.ofReal (Xn (k : ℝ≥0) ω) := by
    intro i j hij ω
    refine ENNReal.ofReal_le_ofReal (hXn_inc.mono ω ?_)
    exact_mod_cast hij
  have hXterm_fin : ∫⁻ ω, terminalValue Xn ω ∂P < ∞ := by
    calc
      ∫⁻ ω, terminalValue Xn ω ∂P
          = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (Xn (k : ℝ≥0) ω) ∂P := by
            rw [hXterm_eq]
            exact lintegral_iSup (fun k => (hXn_meas (k : ℝ≥0)).ennreal_ofReal) hmono_g
      _ ≤ ∫⁻ ω, terminalValue Yn ω ∂P := iSup_le hnat_bound
      _ < ∞ := hρYint n
  exact hXterm_fin

/-- The integral of the indicator of the graph of a random time against a measure. -/
private lemma nodeIII_lintegral_graph (μ : Measure ℝ≥0) (a : WithTop ℝ≥0) :
    ∫⁻ t, (if a = (t : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂μ =
      if a < ⊤ then μ {a.untopD 0} else 0 := by
  classical
  cases a with
  | top =>
    have hfun : (fun t : ℝ≥0 => if (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) then
        (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
      funext t
      rw [ite_eq_right (WithTop.coe_ne_top.symm)]
    rw [hfun, lintegral_zero, ite_eq_right (not_lt.mpr le_rfl)]
  | coe c =>
    have hfun : (fun t : ℝ≥0 => if ((c : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) then
        (1 : ℝ≥0∞) else 0) = ({c} : Set ℝ≥0).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext t
      by_cases ht : c = t
      · subst ht
        rw [ite_eq_left rfl]
        simp
      · have hne : ((c : ℝ≥0) : WithTop ℝ≥0) ≠ (t : WithTop ℝ≥0) := by
          intro h
          exact ht (WithTop.coe_eq_coe.mp h)
        rw [ite_eq_right hne]
        simp [ht]
    rw [hfun]
    have hli : ∫⁻ t, ({c} : Set ℝ≥0).indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) t ∂μ = μ {c} := by
      simpa using (lintegral_indicator_one (μ := μ) (s := {c}) (measurableSet_singleton c))
    rw [hli, ite_eq_left (WithTop.coe_lt_top c), WithTop.untopD_coe]

/-- The integral of the indicator of the graph of a random time intersected with the set where a
measure has no atom is the atom mass at that time. -/
private lemma nodeIII_lintegral_graph_inter_zero (μ ν : Measure ℝ≥0) (a : WithTop ℝ≥0) :
    ∫⁻ t, (if a = (t : WithTop ℝ≥0) ∧ ν {t} = 0 then (1 : ℝ≥0∞) else 0) ∂μ =
      if a < ⊤ then (if ν {a.untopD 0} = 0 then μ {a.untopD 0} else 0) else 0 := by
  classical
  cases a with
  | top =>
    have hfun : (fun t : ℝ≥0 => if (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) ∧
        ν {t} = 0 then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
      funext t
      rw [ite_eq_right (fun h => WithTop.coe_ne_top.symm h.1)]
    rw [hfun, lintegral_zero, ite_eq_right (not_lt.mpr le_rfl)]
  | coe c =>
    by_cases hν : ν {c} = 0
    · have hfun : (fun t : ℝ≥0 => if ((c : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) ∧
          ν {t} = 0 then (1 : ℝ≥0∞) else 0) =
          ({c} : Set ℝ≥0).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext t
        by_cases ht : c = t
        · subst ht
          rw [ite_eq_left ⟨rfl, hν⟩]
          simp
        · have hne : ((c : ℝ≥0) : WithTop ℝ≥0) ≠ (t : WithTop ℝ≥0) := by
            intro h
            exact ht (WithTop.coe_eq_coe.mp h)
          rw [ite_eq_right (fun h => hne h.1)]
          simp [ht]
      rw [hfun]
      have hli : ∫⁻ t, ({c} : Set ℝ≥0).indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) t ∂μ = μ {c} := by
        simpa using (lintegral_indicator_one (μ := μ) (s := {c}) (measurableSet_singleton c))
      rw [hli, ite_eq_left (WithTop.coe_lt_top c), WithTop.untopD_coe, ite_eq_left hν]
    · have hfun : (fun t : ℝ≥0 => if ((c : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) ∧
          ν {t} = 0 then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
        funext t
        by_cases ht : c = t
        · subst ht
          rw [ite_eq_right (fun h => hν h.2)]
        · have hne : ((c : ℝ≥0) : WithTop ℝ≥0) ≠ (t : WithTop ℝ≥0) := by
            intro h
            exact ht (WithTop.coe_eq_coe.mp h)
          rw [ite_eq_right (fun h => hne h.1)]
      rw [hfun, lintegral_zero, ite_eq_left (WithTop.coe_lt_top c),
        WithTop.untopD_coe, ite_eq_right hν]

omit [𝓕.IsRightContinuous] in
/-- The set of times at which a time random measure has no atom is predictable if its mass process
is predictable. -/
private lemma nodeIII_predictable_D (hη : IsTimeRandomMeasure η)
    (hY : IsIncreasingProcess 𝓕 (massProcess η))
    (hYpred : IsStronglyPredictable 𝓕 (massProcess η)) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | η p.2 {p.1} = 0} := by
  have hL : IsStronglyPredictable 𝓕 fun t ω => Function.leftLim (fun s => massProcess η s ω) t :=
    nodeIII_stronglyPredictable_leftLim hY
  have hJ : IsStronglyPredictable 𝓕 fun t ω => pathJump (fun s => massProcess η s ω) t :=
    isStronglyPredictable_sub hYpred hL
  have hEq : {p : ℝ≥0 × Ω | η p.2 {p.1} = 0} =
      (fun p : ℝ≥0 × Ω => pathJump (fun s => massProcess η s p.2) p.1) ⁻¹' {0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [node_pathJump_massProcess hη p.1 p.2]
    have hfin : η p.2 {p.1} ≠ ⊤ := (node_mass_singleton_lt_top hη p.2 p.1).ne
    constructor
    · intro h
      simp [h]
    · intro h
      exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hfin
  rw [hEq]
  exact hJ.measurable (measurableSet_singleton (0 : ℝ))

/-- The fundamental duality identity of Lemma 10.13, rewritten as an integral against the random
measures. -/
private lemma nodeIII_lintegral_eq_of_isCompensator
    (h𝓕 : 𝓕.IsCompleteFor P) {ζ θ : Ω → Measure ℝ≥0}
    (hζ : IsTimeRandomMeasure ζ) (hζadapt : Adapted 𝓕 (massProcess ζ))
    (hθ : IsTimeRandomMeasure θ) (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ))
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ ω, ∫⁻ t, V t ω ∂(ζ ω) ∂P = ∫⁻ ω, ∫⁻ t, V t ω ∂(θ ω) ∂P := by
  have hθadapt : Adapted 𝓕 (massProcess θ) := hcomp.isPredictable.stronglyAdapted.adapted
  have hX : IsIncreasingProcess 𝓕 (massProcess ζ) :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ζ hζ hζadapt).1
  have hXint : HasLocallyIntegrableLimit 𝓕 P (massProcess ζ) :=
    nodeIII_localIntegrable_of_isCompensator h𝓕 hζ hζadapt hθ hcomp
  have hY : IsIncreasingProcess 𝓕 (massProcess θ) := hcomp.isIncreasingProcess
  have hlin := (isCompensator_iff_lintegral_eq h𝓕 hX hXint hY
    hcomp.hasLocallyIntegrableLimit hcomp.isPredictable).mp hcomp V hV
  calc
    ∫⁻ ω, ∫⁻ t, V t ω ∂(ζ ω) ∂P
        = ∫⁻ ω, stieltjesLIntegral V (massProcess ζ) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          exact (nodeIII_stieltjesLIntegral_massProcess hζ hζadapt V ω).symm
    _ = ∫⁻ ω, stieltjesLIntegral V (massProcess θ) ω ∂P := hlin
    _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(θ ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact nodeIII_stieltjesLIntegral_massProcess hθ hθadapt V ω

/-- At a predictable time `ρ`, the jump of the random measure vanishes almost surely where the
compensator has no atom. -/
private lemma nodeIII_ae_atom_eq_zero_of_predictable
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) (hη : IsTimeRandomMeasure η)
    (hY : IsIncreasingProcess 𝓕 (massProcess η))
    (hYpred : IsStronglyPredictable 𝓕 (massProcess η))
    (hcomp : IsCompensator 𝓕 P (massProcess ξ) (massProcess η))
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsPredictableTime 𝓕 P ρ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ρ ω = (t : WithTop ℝ≥0) → η ω {t} = 0 → ξ ω {t} = 0 := by
  classical
  have hρstop : IsStoppingTime 𝓕 ρ := isStoppingTime_of_isPredictableTime h𝓕 hρ
  let E : Set (ℝ≥0 × Ω) := {p | ρ p.2 = (p.1 : WithTop ℝ≥0) ∧ η p.2 {p.1} = 0}
  have hE : MeasurableSet[𝓕.predictable] E :=
    (nodeIII_predictable_graph h𝓕 hρ).inter (nodeIII_predictable_D hη hY hYpred)
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω =>
    if ρ ω = (t : WithTop ℝ≥0) ∧ η ω {t} = 0 then 1 else 0
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have hind : Measurable[𝓕.predictable] (E.indicator fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) :=
      measurable_const.indicator hE
    convert hind using 1
    funext p
    change (if p ∈ E then (1 : ℝ≥0∞) else 0) = E.indicator (fun _ => (1 : ℝ≥0∞)) p
    by_cases hp : p ∈ E
    · simp [hp]
    · simp [hp]
  have hlin := nodeIII_lintegral_eq_of_isCompensator h𝓕 hξ hadapted hη hcomp hV
  let G : Ω → ℝ≥0∞ := fun ω =>
    if ρ ω < ⊤ then (if η ω {(ρ ω).untopD 0} = 0 then ξ ω {(ρ ω).untopD 0} else 0) else 0
  have hleft : (fun ω => stieltjesLIntegral V (massProcess ξ) ω) = G := by
    funext ω
    rw [nodeIII_stieltjesLIntegral_massProcess hξ hadapted V ω]
    rw [nodeIII_lintegral_graph_inter_zero (ξ ω) (η ω) (ρ ω)]
  have hright : (fun ω => stieltjesLIntegral V (massProcess η) ω) = fun _ => (0 : ℝ≥0∞) := by
    funext ω
    rw [nodeIII_stieltjesLIntegral_massProcess hη hY.adapted V ω]
    rw [nodeIII_lintegral_graph_inter_zero (η ω) (η ω) (ρ ω)]
    by_cases h : ρ ω < ⊤
    · rw [ite_eq_left h]
      by_cases hη0 : η ω {(ρ ω).untopD 0} = 0
      · rw [ite_eq_left hη0]
        exact hη0
      · rw [ite_eq_right hη0]
    · rw [ite_eq_right h]
  have hGint : ∫⁻ ω, G ω ∂P = 0 := by
    calc
      ∫⁻ ω, G ω ∂P = ∫⁻ ω, stieltjesLIntegral V (massProcess ξ) ω ∂P := by rw [hleft]
      _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(ξ ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact nodeIII_stieltjesLIntegral_massProcess hξ hadapted V ω
      _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(η ω) ∂P := hlin
      _ = ∫⁻ ω, stieltjesLIntegral V (massProcess η) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          exact (nodeIII_stieltjesLIntegral_massProcess hη hY.adapted V ω).symm
      _ = 0 := by rw [hright]; simp
  let Xa : Ω → ℝ := fun ω =>
    if ρ ω < ⊤ then (ξ ω {(ρ ω).untopD 0}).toReal else 0
  let Ya : Ω → ℝ := fun ω =>
    if ρ ω < ⊤ then (η ω {(ρ ω).untopD 0}).toReal else 0
  have hXa : Measurable Xa :=
    (node_measurable_atomMass_stoppingTime hξ hadapted hρstop).mono
      (node_ambientSpace_le_ambient hρstop) le_rfl
  have hYa : Measurable Ya :=
    (node_measurable_atomMass_stoppingTime hη hY.adapted hρstop).mono
      (node_ambientSpace_le_ambient hρstop) le_rfl
  let f : Ω → ℝ := fun ω =>
    if ρ ω < ⊤ then (if Ya ω = 0 then Xa ω else 0) else 0
  have hfinmeas : MeasurableSet {ω | ρ ω < ⊤} :=
    (node_measurable_of_isStoppingTime hρstop) measurableSet_Iio
  have hf : Measurable f := by
    refine Measurable.ite hfinmeas ?_ measurable_const
    exact Measurable.ite (measurableSet_singleton (0 : ℝ) |>.preimage hYa) hXa measurable_const
  have hGeq : G = fun ω => ENNReal.ofReal (f ω) := by
    funext ω
    by_cases hfin : ρ ω < ⊤
    · cases hρm : ρ ω with
      | top => exact absurd hρm hfin.ne
      | coe c =>
        have hXaω : Xa ω = (ξ ω {c}).toReal := by
          dsimp [Xa]
          rw [hρm, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top c)]
        have hYaω : Ya ω = (η ω {c}).toReal := by
          dsimp [Ya]
          rw [hρm, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top c)]
        have hGω : G ω = (if η ω {c} = 0 then ξ ω {c} else 0) := by
          dsimp [G]
          rw [ite_eq_left hfin, hρm, WithTop.untopD_coe]
        have hfω : f ω =
            (if (η ω {c}).toReal = 0 then (ξ ω {c}).toReal else 0) := by
          dsimp [f]
          rw [ite_eq_left hfin, hYaω, hXaω]
        rw [hGω, hfω]
        have hξfin : ξ ω {c} ≠ ⊤ := (node_mass_singleton_lt_top hξ ω c).ne
        have hηfin : η ω {c} ≠ ⊤ := (node_mass_singleton_lt_top hη ω c).ne
        by_cases hη0 : η ω {c} = 0
        · have hreal0 : (η ω {c}).toReal = 0 := by rw [hη0]; simp
          rw [ite_eq_left hη0, ite_eq_left hreal0, ENNReal.ofReal_toReal hξfin]
        · have hreal0 : (η ω {c}).toReal ≠ 0 := by
            intro h0
            exact hη0 ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hηfin)
          rw [ite_eq_right hη0, ite_eq_right hreal0]
          simp
    · have hGω : G ω = 0 := by
        dsimp [G]
        rw [ite_eq_right hfin]
      have hfω : f ω = 0 := by
        dsimp [f]
        rw [ite_eq_right hfin]
      rw [hGω, hfω]
      simp
  have hGmeas : Measurable G := by
    rw [hGeq]
    exact hf.ennreal_ofReal
  have hGzero : G =ᵐ[P] 0 := (lintegral_eq_zero_iff' hGmeas.aemeasurable).mp hGint
  filter_upwards [hGzero] with ω hω t ht hη0
  have hG0 : G ω = 0 := hω
  have hGω : G ω = (if η ω {t} = 0 then ξ ω {t} else 0) := by
    dsimp [G]
    rw [ite_eq_left (by rw [ht]; exact WithTop.coe_lt_top t), ht, WithTop.untopD_coe]
  rw [hGω, ite_eq_left hη0] at hG0
  exact hG0

/-- Every atom of an adapted time random measure is almost surely carried by the graphs of countably
many predictable times and countably many totally inaccessible times. -/
private lemma nodeIII_exists_cover (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) :
    ∃ ρ ι : ℕ → Ω → WithTop ℝ≥0,
      (∀ k, IsPredictableTime 𝓕 P (ρ k)) ∧
      (∀ k, IsTotallyInaccessibleTime 𝓕 P (ι k)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < ξ ω {t} →
        (∃ k : ℕ, ρ k ω = (t : WithTop ℝ≥0)) ∨ (∃ k : ℕ, ι k ω = (t : WithTop ℝ≥0)) := by
  classical
  have hq : ∀ q : ℚ, ∃ (ρq : ℕ → Ω → WithTop ℝ≥0) (ιq : Ω → WithTop ℝ≥0),
      (∀ n, IsPredictableTime 𝓕 P (ρq n)) ∧ IsTotallyInaccessibleTime 𝓕 P ιq ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, nodeHittingTime ξ q ω = (t : WithTop ℝ≥0) →
        (∃ n : ℕ, ρq n ω = (t : WithTop ℝ≥0)) ∨ ιq ω = (t : WithTop ℝ≥0) := by
    intro q
    let σ : Ω → WithTop ℝ≥0 := nodeHittingTime ξ q
    have hσ : IsStoppingTime 𝓕 σ := node_isStoppingTime_hittingTime h𝓕 hξ hadapted q
    obtain ⟨A, hAmeas, hAsub, hAacc, hAti⟩ := exists_isAccessibleTime_restrictTime h𝓕 hσ
    obtain ⟨ρq, hρqpred, hcover⟩ :=
      exists_isPredictableTime_timeGraph_subset h𝓕 hσ hAmeas hAsub hAacc hAti
    refine ⟨ρq, restrictTime σ Aᶜ, hρqpred, hAti, ?_⟩
    filter_upwards [hcover] with ω hcov t ht
    by_cases hωA : ω ∈ A
    · left
      have hgraph : (t, ω) ∈ timeGraph (restrictTime σ A) := by
        simp only [timeGraph, Set.mem_ofPred_eq, restrictTime, ite_eq_left hωA]
        exact ht
      have hmem := hcov t hgraph
      simp only [Set.mem_iUnion, timeGraph, Set.mem_ofPred_eq] at hmem
      obtain ⟨n, hn⟩ := hmem
      exact ⟨n, hn⟩
    · right
      dsimp only [restrictTime]
      have hAc : ω ∈ Aᶜ := hωA
      rw [ite_eq_left hAc]
      exact ht
  choose ρq ιq hρq hιq hcovq using hq
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let e2 : ℕ ≃ ℚ × ℕ := (Denumerable.eqv (ℚ × ℕ)).symm
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun k => ρq (e2 k).1 (e2 k).2
  let ι : ℕ → Ω → WithTop ℝ≥0 := fun k => ιq (e k)
  refine ⟨ρ, ι, ?_, ?_, ?_⟩
  · intro k
    exact hρq (e2 k).1 (e2 k).2
  · intro k
    exact hιq (e k)
  · have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, nodeHittingTime ξ q ω = (t : WithTop ℝ≥0) →
        (∃ n : ℕ, ρq q n ω = (t : WithTop ℝ≥0)) ∨ ιq q ω = (t : WithTop ℝ≥0) :=
      ae_all_iff.mpr hcovq
    filter_upwards [hall] with ω hω t htpos
    obtain ⟨q, hqhit⟩ := node_exists_hittingTime_eq_of_atom hξ htpos
    rcases hω q t hqhit with ⟨n, hn⟩ | hι
    · left
      refine ⟨e2.symm (q, n), ?_⟩
      simp only [ρ, e2, Equiv.apply_symm_apply]
      exact hn
    · right
      refine ⟨e.symm q, ?_⟩
      simp only [ι, e, Equiv.apply_symm_apply]
      exact hι

omit [𝓕.IsRightContinuous] in
/-- The hitting time of a rational level by the mass process is at most `t` exactly when the level
has been reached at time `t`. -/
private lemma nodeIII_hittingTime_le_iff {ζ : Ω → Measure ℝ≥0} (_hζ : IsTimeRandomMeasure ζ)
    (hZ : IsIncreasingProcess 𝓕 (massProcess ζ)) (q : ℚ) (t : ℝ≥0) (ω : Ω) :
    nodeHittingTime ζ q ω ≤ (t : WithTop ℝ≥0) ↔ max (q : ℝ) 0 ≤ massProcess ζ t ω := by
  classical
  let S : Set ℝ≥0 := {s | max (q : ℝ) 0 ≤ massProcess ζ s ω}
  let Simg : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S
  have hdeb : nodeHittingTime ζ q ω = sInf Simg := rfl
  constructor
  · intro h
    by_contra hnot
    have hlt : massProcess ζ t ω < max (q : ℝ) 0 := not_le.mp hnot
    have hev : ∀ᶠ s in 𝓝[>] t, t < s ∧ massProcess ζ s ω < max (q : ℝ) 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hZ.isRightContinuous ω t).eventually (isOpen_Iio.mem_nhds hlt)] with s hs hlt'
      exact ⟨hs, hlt'⟩
    obtain ⟨u, hu⟩ := hev.exists
    obtain ⟨hu_t, hu_lt⟩ := hu
    have hlower : ∀ x ∈ Simg, (u : WithTop ℝ≥0) ≤ x := by
      rintro _ ⟨s, hs, rfl⟩
      by_contra hle
      have hsu : s ≤ u := (WithTop.coe_lt_coe.mp (lt_of_not_ge hle)).le
      exact (lt_irrefl _) (lt_of_le_of_lt (le_trans hs (hZ.mono ω hsu)) hu_lt)
    have hne : Simg.Nonempty := by
      by_contra hempty
      have htop : sInf Simg = ⊤ := by
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty]
      rw [hdeb, htop] at h
      exact (WithTop.coe_lt_top t).not_ge h
    have hge : (u : WithTop ℝ≥0) ≤ nodeHittingTime ζ q ω := by
      rw [hdeb]
      exact le_csInf hne hlower
    exact (WithTop.coe_lt_coe.mpr hu_t).not_ge (hge.trans h)
  · intro ht
    rw [hdeb]
    have hbdd : BddBelow Simg := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      exact WithTop.coe_le_coe.mpr zero_le
    exact csInf_le hbdd ⟨t, ht, rfl⟩

/-- The hitting time of a rational level by a predictable increasing mass process is a
predictable time. -/
private lemma nodeIII_isPredictableTime_hittingTime (h𝓕 : 𝓕.IsCompleteFor P)
    {θ : Ω → Measure ℝ≥0} (hθ : IsTimeRandomMeasure θ) (hadapted : Adapted 𝓕 (massProcess θ))
    (hY : IsIncreasingProcess 𝓕 (massProcess θ))
    (hYpred : IsStronglyPredictable 𝓕 (massProcess θ)) (q : ℚ) :
    IsPredictableTime 𝓕 P (nodeHittingTime θ q) := by
  classical
  let κ : Ω → WithTop ℝ≥0 := nodeHittingTime θ q
  have hκstop : IsStoppingTime 𝓕 κ :=
    node_isStoppingTime_hittingTime h𝓕 hθ hadapted q
  have hκiff := fun t ω => nodeIII_hittingTime_le_iff (𝓕 := 𝓕) hθ hY q t ω
  let S : Set (ℝ≥0 × Ω) := {p | max (q : ℝ) 0 ≤ massProcess θ p.1 p.2}
  have hS : MeasurableSet[𝓕.predictable] S :=
    measurableSet_le measurable_const hYpred.measurable
  have hstrong_eq : Function.uncurry (timeProcess κ) =
      fun p : ℝ≥0 × Ω => if max (q : ℝ) 0 ≤ massProcess θ p.1 p.2 then (1 : ℝ) else 0 := by
    funext p
    rcases p with ⟨t, ω⟩
    simp only [Function.uncurry_apply_pair, timeProcess, Set.indicator_apply, Set.mem_ofPred_eq]
    change (if κ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0) = _
    by_cases h : max (q : ℝ) 0 ≤ massProcess θ t ω
    · rw [ite_eq_left ((hκiff t ω).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hκ => h ((hκiff t ω).mp hκ)), ite_eq_right h]
  have hstrong : IsStronglyPredictable 𝓕 (timeProcess κ) := by
    rw [IsStronglyPredictable, hstrong_eq]
    exact (Measurable.ite hS measurable_const measurable_const).stronglyMeasurable
  exact ((isPredictableTime_tfae h𝓕 hκstop).out 1 2).mpr hstrong

omit [𝓕.IsRightContinuous] in
/-- The atom mass process restricted to the graph of a stopping time is measurable for the ambient
σ-field. -/
private lemma nodeIII_measurable_graph_massENNReal {ζ : Ω → Measure ℝ≥0}
    (hζ : IsTimeRandomMeasure ζ) (hadapted : Adapted 𝓕 (massProcess ζ))
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable fun ω => if ρ ω < ⊤ then ζ ω {(ρ ω).untopD 0} else 0 := by
  classical
  let g : Ω → ℝ := fun ω =>
    if ρ ω < ⊤ then (ζ ω {(ρ ω).untopD 0}).toReal else 0
  have hg : Measurable g :=
    (node_measurable_atomMass_stoppingTime hζ hadapted hρ).mono
      (node_ambientSpace_le_ambient hρ) le_rfl
  have hEq : (fun ω => if ρ ω < ⊤ then ζ ω {(ρ ω).untopD 0} else (0 : ℝ≥0∞)) =
      fun ω => ENNReal.ofReal (g ω) := by
    funext ω
    by_cases h : ρ ω < ⊤
    · have hgω : g ω = (ζ ω {(ρ ω).untopD 0}).toReal := by
        dsimp [g]
        rw [ite_eq_left h]
      rw [ite_eq_left h, hgω,
        ENNReal.ofReal_toReal (node_mass_singleton_lt_top hζ ω ((ρ ω).untopD 0)).ne]
    · rw [ite_eq_right h]
      dsimp [g]
      rw [ite_eq_right h]
      simp
  rw [hEq]
  exact hg.ennreal_ofReal

/-- Under quasi-left-continuity of the random measure, the compensator has almost surely
continuous mass process. -/
private lemma nodeIII_ae_continuous_of_qlc (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ)
    (hζadapted : Adapted 𝓕 (massProcess ζ)) (hθ : IsTimeRandomMeasure θ)
    (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ))
    (hqlc : IsQuasiLeftContinuousMeasure 𝓕 P ζ) :
    ∀ᵐ ω ∂P, Continuous fun t => massProcess θ t ω := by
  classical
  let Y : ℝ≥0 → Ω → ℝ := massProcess θ
  have hθadapted : Adapted 𝓕 Y := hcomp.isPredictable.stronglyAdapted.adapted
  have hY : IsIncreasingProcess 𝓕 Y := hcomp.isIncreasingProcess
  have hq_ae : ∀ q : ℚ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      nodeHittingTime θ q ω = (t : WithTop ℝ≥0) → θ ω {t} = 0 := by
    intro q
    let κ : Ω → WithTop ℝ≥0 := nodeHittingTime θ q
    have hκpred : IsPredictableTime 𝓕 P κ :=
      nodeIII_isPredictableTime_hittingTime h𝓕 hθ hθadapted hY hcomp.isPredictable q
    have hκstop : IsStoppingTime 𝓕 κ := isStoppingTime_of_isPredictableTime h𝓕 hκpred
    let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => if κ ω = (t : WithTop ℝ≥0) then 1 else 0
    have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
      have hE := nodeIII_predictable_graph h𝓕 hκpred
      have hind : Measurable[𝓕.predictable]
          (({p : ℝ≥0 × Ω | κ p.2 = (p.1 : WithTop ℝ≥0)}).indicator
            fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) :=
        measurable_const.indicator hE
      convert hind using 1
      funext p
      change (if p ∈ {p : ℝ≥0 × Ω | κ p.2 = (p.1 : WithTop ℝ≥0)} then (1 : ℝ≥0∞) else 0) =
        ({p : ℝ≥0 × Ω | κ p.2 = (p.1 : WithTop ℝ≥0)}).indicator (fun _ => (1 : ℝ≥0∞)) p
      by_cases hp : p ∈ {p : ℝ≥0 × Ω | κ p.2 = (p.1 : WithTop ℝ≥0)}
      · rw [ite_eq_left hp, Set.indicator_of_mem hp]
      · rw [ite_eq_right hp, Set.indicator_of_notMem hp]
    have hlin := nodeIII_lintegral_eq_of_isCompensator h𝓕 hζ hζadapted hθ hcomp hV
    let Gζ : Ω → ℝ≥0∞ := fun ω => if κ ω < ⊤ then ζ ω {(κ ω).untopD 0} else 0
    let Gθ : Ω → ℝ≥0∞ := fun ω => if κ ω < ⊤ then θ ω {(κ ω).untopD 0} else 0
    have hleft : (fun ω => stieltjesLIntegral V (massProcess ζ) ω) = Gζ := by
      funext ω
      rw [nodeIII_stieltjesLIntegral_massProcess hζ hζadapted V ω]
      rw [nodeIII_lintegral_graph (ζ ω) (κ ω)]
    have hright : (fun ω => stieltjesLIntegral V (massProcess θ) ω) = Gθ := by
      funext ω
      rw [nodeIII_stieltjesLIntegral_massProcess hθ hθadapted V ω]
      rw [nodeIII_lintegral_graph (θ ω) (κ ω)]
    have hζzero : Gζ =ᵐ[P] 0 := by
      filter_upwards [hqlc κ hκpred] with ω hω
      by_cases hfin : κ ω < ⊤
      · cases hκm : κ ω with
        | top => exact absurd hκm hfin.ne
        | coe c =>
          simp only [Gζ, hκm, WithTop.untopD_coe, WithTop.coe_lt_top, ite_eq_left]
          exact hω c hκm
      · dsimp [Gζ]
        rw [ite_eq_right hfin]
    have hright_zero : ∫⁻ ω, Gθ ω ∂P = 0 := by
      calc
        ∫⁻ ω, Gθ ω ∂P = ∫⁻ ω, Gζ ω ∂P := by
          calc
            ∫⁻ ω, Gθ ω ∂P = ∫⁻ ω, stieltjesLIntegral V (massProcess θ) ω ∂P := by rw [hright]
            _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(θ ω) ∂P := by
                refine lintegral_congr fun ω => ?_
                exact nodeIII_stieltjesLIntegral_massProcess hθ hθadapted V ω
            _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(ζ ω) ∂P := hlin.symm
            _ = ∫⁻ ω, stieltjesLIntegral V (massProcess ζ) ω ∂P := by
                refine lintegral_congr fun ω => ?_
                exact (nodeIII_stieltjesLIntegral_massProcess hζ hζadapted V ω).symm
            _ = ∫⁻ ω, Gζ ω ∂P := by rw [hleft]
        _ = 0 := by rw [lintegral_congr_ae hζzero]; simp
    have hGθmeas : Measurable Gθ := nodeIII_measurable_graph_massENNReal hθ hθadapted hκstop
    have hGθzero : Gθ =ᵐ[P] 0 :=
      (lintegral_eq_zero_iff' hGθmeas.aemeasurable).mp hright_zero
    filter_upwards [hGθzero] with ω hω t ht
    have htκ : κ ω = (t : WithTop ℝ≥0) := ht
    have hG0 : Gθ ω = 0 := hω
    have hGω : Gθ ω = θ ω {t} := by
      dsimp [Gθ]
      rw [htκ, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top t)]
    rw [hGω] at hG0
    exact hG0
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0,
      nodeHittingTime θ q ω = (t : WithTop ℝ≥0) → θ ω {t} = 0 :=
    ae_all_iff.mpr hq_ae
  have hnoatom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, θ ω {t} = 0 := by
    filter_upwards [hall] with ω hω t
    by_cases ht0 : t = 0
    · subst ht0
      exact hθ.measure_zero ω
    · by_contra hne
      have hpos : 0 < θ ω {t} := lt_of_le_of_ne zero_le (Ne.symm hne)
      obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hθ hpos
      exact hne (hω q t hq)
  filter_upwards [hnoatom] with ω hno
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · refine (hY.mono ω).continuousWithinAt_Iio_iff_leftLim_eq.mpr ?_
    have hj := node_pathJump_massProcess hθ t ω
    rw [pathJump, hno t] at hj
    have hj0 : massProcess θ t ω - Function.leftLim (fun s => massProcess θ s ω) t = 0 := by
      simpa using hj
    exact (sub_eq_zero.mp hj0).symm
  · exact hY.isRightContinuous ω t

omit [IsProbabilityMeasure P] in
/-- If the mass process of a time random measure is almost surely continuous, the measure has almost
surely no atoms. -/
private lemma nodeIII_ae_noatom_of_ae_continuous {θ : Ω → Measure ℝ≥0}
    (hθ : IsTimeRandomMeasure θ)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => massProcess θ t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, θ ω {t} = 0 := by
  filter_upwards [hcont] with ω hcontω t
  by_cases ht0 : t = 0
  · subst ht0
    exact hθ.measure_zero ω
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have hleft : ContinuousWithinAt (fun s => massProcess θ s ω) (Set.Iio t) t :=
      (continuousAt_iff_continuous_left'_right'.mp (hcontω.continuousAt (x := t))).1
    have hleft_eq : Function.leftLim (fun s => massProcess θ s ω) t =
        massProcess θ t ω :=
      leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, htpos⟩) hleft
    have hj := node_pathJump_massProcess hθ t ω
    have hreal0 : (θ ω {t}).toReal = 0 := by
      rw [pathJump, hleft_eq, sub_self] at hj
      exact hj.symm
    have hfin : θ ω {t} ≠ ⊤ := (node_mass_singleton_lt_top hθ ω t).ne
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hfin

/-- If the compensator of a random measure has almost surely continuous mass process, the random
measure is quasi-left-continuous. -/
private lemma nodeIII_qlc_of_ae_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ)
    (hζadapted : Adapted 𝓕 (massProcess ζ)) (hθ : IsTimeRandomMeasure θ)
    (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => massProcess θ t ω) :
    IsQuasiLeftContinuousMeasure 𝓕 P ζ := by
  classical
  intro τ hτpred
  have hτstop : IsStoppingTime 𝓕 τ := isStoppingTime_of_isPredictableTime h𝓕 hτpred
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => if τ ω = (t : WithTop ℝ≥0) then 1 else 0
  have hE := nodeIII_predictable_graph h𝓕 hτpred
  have hV : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have hind : Measurable[𝓕.predictable]
        (({p : ℝ≥0 × Ω | τ p.2 = (p.1 : WithTop ℝ≥0)}).indicator
          fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) :=
      measurable_const.indicator hE
    convert hind using 1
    funext p
    change (if p ∈ {p : ℝ≥0 × Ω | τ p.2 = (p.1 : WithTop ℝ≥0)} then (1 : ℝ≥0∞) else 0) =
      ({p : ℝ≥0 × Ω | τ p.2 = (p.1 : WithTop ℝ≥0)}).indicator (fun _ => (1 : ℝ≥0∞)) p
    by_cases hp : p ∈ {p : ℝ≥0 × Ω | τ p.2 = (p.1 : WithTop ℝ≥0)}
    · rw [ite_eq_left hp, Set.indicator_of_mem hp]
    · rw [ite_eq_right hp, Set.indicator_of_notMem hp]
  have hlin := nodeIII_lintegral_eq_of_isCompensator h𝓕 hζ hζadapted hθ hcomp hV
  let Gζ : Ω → ℝ≥0∞ := fun ω => if τ ω < ⊤ then ζ ω {(τ ω).untopD 0} else 0
  let Gθ : Ω → ℝ≥0∞ := fun ω => if τ ω < ⊤ then θ ω {(τ ω).untopD 0} else 0
  have hζfun : (fun ω => stieltjesLIntegral V (massProcess ζ) ω) = Gζ := by
    funext ω
    rw [nodeIII_stieltjesLIntegral_massProcess hζ hζadapted V ω]
    rw [nodeIII_lintegral_graph (ζ ω) (τ ω)]
  have hθfun : (fun ω => stieltjesLIntegral V (massProcess θ) ω) = Gθ := by
    funext ω
    rw [nodeIII_stieltjesLIntegral_massProcess hθ hcomp.isPredictable.stronglyAdapted.adapted V ω]
    rw [nodeIII_lintegral_graph (θ ω) (τ ω)]
  have hθno := nodeIII_ae_noatom_of_ae_continuous hθ hcont
  have hGθzero : Gθ =ᵐ[P] 0 := by
    filter_upwards [hθno] with ω hω
    by_cases hfin : τ ω < ⊤
    · dsimp [Gθ]
      rw [ite_eq_left hfin, hω ((τ ω).untopD 0)]
    · dsimp [Gθ]
      rw [ite_eq_right hfin]
  have hGζint : ∫⁻ ω, Gζ ω ∂P = 0 := by
    calc
      ∫⁻ ω, Gζ ω ∂P = ∫⁻ ω, stieltjesLIntegral V (massProcess ζ) ω ∂P := by rw [hζfun]
      _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(ζ ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact nodeIII_stieltjesLIntegral_massProcess hζ hζadapted V ω
      _ = ∫⁻ ω, ∫⁻ t, V t ω ∂(θ ω) ∂P := hlin
      _ = ∫⁻ ω, stieltjesLIntegral V (massProcess θ) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          exact (nodeIII_stieltjesLIntegral_massProcess hθ hcomp.isPredictable.stronglyAdapted.adapted V ω).symm
      _ = ∫⁻ ω, Gθ ω ∂P := by rw [hθfun]
      _ = 0 := by rw [lintegral_congr_ae hGθzero]; simp
  have hGζmeas : Measurable Gζ := nodeIII_measurable_graph_massENNReal hζ hζadapted hτstop
  have hGζzero : Gζ =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' hGζmeas.aemeasurable).mp hGζint
  filter_upwards [hGζzero] with ω hω t ht
  have hG0 : Gζ ω = 0 := hω
  have hτt : τ ω = (t : WithTop ℝ≥0) := ht
  have hGω : Gζ ω = ζ ω {t} := by
    dsimp [Gζ]
    rw [hτt, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top t)]
  rw [hGω] at hG0
  exact hG0

/-- Restriction of an adapted time random measure to the atoms of another adapted time random
measure is adapted. -/
private lemma nodeIII_adapted_restrict_atoms (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ) (hζadapted : Adapted 𝓕 (massProcess ζ))
    (hθ : IsTimeRandomMeasure θ) (hθadapted : Adapted 𝓕 (massProcess θ)) :
    Adapted 𝓕 (massProcess fun ω => (ζ ω).restrict (Measure.atoms (θ ω))) := by
  classical
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let κ : ℕ → Ω → WithTop ℝ≥0 := fun n => nodeHittingTime θ (e n)
  have hκstop : ∀ n, IsStoppingTime 𝓕 (κ n) := fun n =>
    node_isStoppingTime_hittingTime h𝓕 hθ hθadapted (e n)
  let δ : ℕ → Ω → ℝ := fun n ω =>
    if κ n ω < ⊤ then (θ ω {(κ n ω).untopD 0}).toReal else 0
  have hδmeas : ∀ n, Measurable[(hκstop n).ambientSpace] (δ n) := fun n =>
    node_measurable_atomMass_stoppingTime hθ hθadapted (hκstop n)
  let B : ℕ → Set Ω := fun n =>
    {ω | 0 < δ n ω ∧ ∀ m ∈ Finset.range n, κ m ω ≠ κ n ω}
  have hB : ∀ n, MeasurableSet[(hκstop n).ambientSpace] (B n) := by
    intro n
    have hpos : MeasurableSet[(hκstop n).ambientSpace] {ω | 0 < δ n ω} :=
      (hδmeas n) measurableSet_Ioi
    have hne : MeasurableSet[(hκstop n).ambientSpace]
        {ω | ∀ m ∈ Finset.range n, κ m ω ≠ κ n ω} := by
      have hset : {ω | ∀ m ∈ Finset.range n, κ m ω ≠ κ n ω} =
          ⋂ m ∈ Finset.range n, {ω | κ m ω ≠ κ n ω} := by
        ext ω
        simp
      rw [hset]
      exact Finset.measurableSet_biInter _ fun m _ =>
        (node_measurableSet_time_eq (hκstop m) (hκstop n)).compl
    exact hpos.inter hne
  have hBfin : ∀ n ω, ω ∈ B n → κ n ω < ⊤ := by
    intro n ω hω
    by_contra hnot
    have htop : κ n ω = ⊤ := eq_top_iff.mpr (not_lt.mp hnot)
    have hδ0 : δ n ω = 0 := by
      dsimp [δ]
      rw [htop]
      simp
    exact (lt_irrefl (0 : ℝ)) (hδ0 ▸ hω.1)
  have hdisj : ∀ ω m n, m ≠ n → ∀ t : ℝ≥0,
      ¬ (κ m ω = (t : WithTop ℝ≥0) ∧ ω ∈ B m ∧
        κ n ω = (t : WithTop ℝ≥0) ∧ ω ∈ B n) := by
    intro ω m n hmn t h
    rcases h with ⟨hm_t, hmB, hn_t, hnB⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmem : m ∈ Finset.range n := Finset.mem_range.mpr hlt
      exact hnB.2 m hmem (hm_t.trans hn_t.symm)
    · have hmem : n ∈ Finset.range m := Finset.mem_range.mpr hgt
      exact hmB.2 n hmem (hn_t.trans hm_t.symm)
  have hmem_iff : ∀ (p : ℝ≥0 × Ω),
      p.1 ∈ Measure.atoms (θ p.2) ↔ ∃ n, κ n p.2 = (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ B n := by
    intro p
    constructor
    · intro ha
      have htpos : 0 < θ p.2 {p.1} := ha
      obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hθ htpos
      have hex : ∃ n, κ n p.2 = (p.1 : WithTop ℝ≥0) := by
        refine ⟨e.symm q, ?_⟩
        simp only [κ, e, Equiv.apply_symm_apply]
        exact hq
      let n := Nat.find hex
      have hn : κ n p.2 = (p.1 : WithTop ℝ≥0) := Nat.find_spec hex
      refine ⟨n, hn, ?_⟩
      have hfin : κ n p.2 < ⊤ := by rw [hn]; exact WithTop.coe_lt_top p.1
      have hδeq : δ n p.2 = (θ p.2 {p.1}).toReal := by
        dsimp [δ]
        rw [hn, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top p.1)]
      have hposreal : 0 < (θ p.2 {p.1}).toReal :=
        ENNReal.toReal_pos htpos.ne' (node_mass_singleton_lt_top hθ p.2 p.1).ne
      refine ⟨?_, ?_⟩
      · rw [hδeq]
        exact hposreal
      · intro m hm
        have hmn : m < n := Finset.mem_range.mp hm
        intro heq
        exact (Nat.find_min hex hmn) (by rw [heq, hn])
    · rintro ⟨n, hn, hωB⟩
      have hδpos : 0 < δ n p.2 := hωB.1
      have hfin : κ n p.2 < ⊤ := hBfin n p.2 hωB
      have hδeq : δ n p.2 = (θ p.2 {p.1}).toReal := by
        dsimp [δ]
        rw [hn, WithTop.untopD_coe, ite_eq_left (WithTop.coe_lt_top p.1)]
      have hposreal : 0 < (θ p.2 {p.1}).toReal := by rwa [hδeq] at hδpos
      have hne : θ p.2 {p.1} ≠ 0 := by
        intro h0
        rw [h0] at hposreal
        simp at hposreal
      exact lt_of_le_of_ne zero_le (Ne.symm hne)
  let D : Set (ℝ≥0 × Ω) := ⋃ n, {p | κ n p.2 = (p.1 : WithTop ℝ≥0)} ∩
    (Set.univ ×ˢ B n)
  have hDfun : (fun ω => (ζ ω).restrict (Measure.atoms (θ ω))) =
      fun ω => (ζ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} := by
    funext ω
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, D, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, true_and]
    have h := hmem_iff (t, ω)
    simpa only [Measure.atoms] using h
  have hadapted := node_adapted_restrict_union_graphs hζ hζadapted κ hκstop B hB hBfin hdisj
  rw [hDfun]
  exact hadapted

/-- The atoms of a boundedly finite measure are countable. -/
private lemma nodeIII_countable_atoms {θ : Ω → Measure ℝ≥0} (hθ : IsTimeRandomMeasure θ) (ω : Ω) :
    (Measure.atoms (θ ω)).Countable := by
  have hbf : (θ ω).IsBoundedlyFinite := hθ.isBoundedlyFinite ω
  have hsig : SigmaFinite (θ ω) := Measure.sigmaFinite_of_isBoundedlyFinite (θ ω)
  exact Measure.countable_meas_pos_of_disjoint_iUnion (μ := θ ω)
    (As := fun t : ℝ≥0 => ({t} : Set ℝ≥0))
    (fun t => measurableSet_singleton t)
    (fun s t hst => Set.disjoint_singleton.mpr hst)

/-- Under a jump decomposition, the sum of the diffuse and quasi-left-continuous parts is almost
surely the restriction of the random measure to the complement of the compensator's atoms. -/
private lemma nodeIII_ae_decomp_eq_restrict (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ)
    (hζadapted : Adapted 𝓕 (massProcess ζ)) (hθ : IsTimeRandomMeasure θ)
    (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ))
    {ζc ζq ζa : Ω → Measure ℝ≥0}
    (hdec : IsJumpDecomposition 𝓕 P ζ ζc ζq ζa) :
    ∀ᵐ ω ∂P, ζc ω + ζq ω = (ζ ω).restrict {t : ℝ≥0 | θ ω {t} = 0} := by
  classical
  have hθadapted : Adapted 𝓕 (massProcess θ) := hcomp.isPredictable.stronglyAdapted.adapted
  have hY : IsIncreasingProcess 𝓕 (massProcess θ) := hcomp.isIncreasingProcess
  obtain ⟨ρ, ι, hρpred, hιti, hcover⟩ := nodeIII_exists_cover h𝓕 hζ hζadapted
  have hae_rho : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0,
      ρ k ω = (t : WithTop ℝ≥0) → θ ω {t} = 0 → ζ ω {t} = 0 :=
    ae_all_iff.mpr fun k =>
      nodeIII_ae_atom_eq_zero_of_predictable h𝓕 hζ hζadapted hθ hY hcomp.isPredictable hcomp
        (hρpred k)
  have hae_ι : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0,
      ι k ω = (t : WithTop ℝ≥0) → ζa ω {t} = 0 :=
    ae_all_iff.mpr fun k => hdec.isAccessibleMeasure.measure_eq_zero (ι k) (hιti k)
  have hae_qlc : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0,
      nodeHittingTime θ q ω = (t : WithTop ℝ≥0) → ζq ω {t} = 0 := by
    refine ae_all_iff.mpr fun q => ?_
    have hκpred : IsPredictableTime 𝓕 P (nodeHittingTime θ q) :=
      nodeIII_isPredictableTime_hittingTime h𝓕 hθ hθadapted hY hcomp.isPredictable q
    exact hdec.isQuasiLeftContinuousMeasure _ hκpred
  filter_upwards [hcover, hae_rho, hdec.ae_eq, hdec.diffuse,
    hdec.isAccessibleMeasure.isPurelyAtomic, hae_ι, hae_qlc] with ω hcov hρ hmain hdiff hpa hι hqlc
  let D : Set ℝ≥0 := {t | θ ω {t} = 0}
  have hξaD : ζa ω D = 0 := by
    refine measure_mono_null ?_ hpa
    intro t htD htAt
    have hξpos : 0 < ζ ω {t} := by
      have hle : ζa ω {t} ≤ ζ ω {t} := by
        rw [hmain, Measure.add_apply, Measure.add_apply]
        exact le_add_left le_rfl
      exact lt_of_lt_of_le htAt hle
    rcases hcov t hξpos with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hzero : ζ ω {t} = 0 := hρ k t hk (by simpa [D] using htD)
      exact (ne_of_gt hξpos) hzero
    · exact (ne_of_gt htAt) (hι k t hk)
  have hzero_atom (t : ℝ≥0) (ht : t ∈ Measure.atoms (θ ω)) :
      (ζc ω + ζq ω) {t} = 0 := by
    have hposθ : 0 < θ ω {t} := ht
    obtain ⟨q, hq⟩ := node_exists_hittingTime_eq_of_atom hθ hposθ
    have hq0 : ζq ω {t} = 0 := hqlc q t hq
    have hc0 : ζc ω {t} = 0 := hdiff t
    rw [Measure.add_apply, hc0, hq0, zero_add]
  have hDc_subset_atoms : Dᶜ ⊆ Measure.atoms (θ ω) := by
    intro t ht
    change t ∉ D at ht
    exact lt_of_le_of_ne zero_le (Ne.symm ht)
  have hDc_zero : (ζc ω + ζq ω) Dᶜ = 0 := by
    have hcount := nodeIII_countable_atoms hθ ω
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hcount
    have hsub : Dᶜ ⊆ ⋃ n : ℕ, ({f n} ∩ Measure.atoms (θ ω)) := by
      intro t ht
      rcases hf (hDc_subset_atoms ht) with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_, hDc_subset_atoms ht⟩
      exact Set.mem_singleton_iff.mpr hn.symm
    have hupper : (ζc ω + ζq ω) Dᶜ ≤ 0 := by
      calc
        (ζc ω + ζq ω) Dᶜ ≤ (ζc ω + ζq ω) (⋃ n : ℕ, ({f n} ∩ Measure.atoms (θ ω))) :=
          measure_mono hsub
        _ = 0 := by
          refine measure_iUnion_null fun n => ?_
          by_cases hn : f n ∈ Measure.atoms (θ ω)
          · have hset : ({f n} ∩ Measure.atoms (θ ω)) = ({f n} : Set ℝ≥0) :=
              Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hn)
            rw [hset]
            exact hzero_atom (f n) hn
          · have hset : ({f n} ∩ Measure.atoms (θ ω)) = (∅ : Set ℝ≥0) := by
              ext t
              simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false, not_and]
              rintro htf hta
              exact hn (htf ▸ hta)
            rw [hset, measure_empty]
    exact le_antisymm hupper zero_le
  have hrestrict_eq : (ζc ω + ζq ω).restrict D = ζc ω + ζq ω := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    change (ζc ω + ζq ω) Dᶜ = 0
    exact hDc_zero
  have hξa_restrict : (ζa ω).restrict D = 0 :=
    Measure.restrict_eq_zero.mpr hξaD
  have hrestrict_decomp : (ζ ω).restrict D =
      (ζc ω).restrict D + (ζq ω).restrict D := by
    rw [hmain, Measure.restrict_add, Measure.restrict_add, hξa_restrict, add_zero]
  calc
    ζc ω + ζq ω = (ζc ω + ζq ω).restrict D := hrestrict_eq.symm
    _ = (ζc ω).restrict D + (ζq ω).restrict D := by rw [Measure.restrict_add]
    _ = (ζ ω).restrict D := hrestrict_decomp.symm

/-- Restriction of an adapted time random measure to the complement of the atoms of another
adapted time random measure is adapted. -/
private lemma nodeIII_adapted_restrict_D (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ) (hζadapted : Adapted 𝓕 (massProcess ζ))
    (hθ : IsTimeRandomMeasure θ) (hθadapted : Adapted 𝓕 (massProcess θ)) :
    Adapted 𝓕 (massProcess fun ω => (ζ ω).restrict {t : ℝ≥0 | θ ω {t} = 0}) := by
  classical
  let D : Set (ℝ≥0 × Ω) := {p | θ p.2 {p.1} = 0}
  let A : Set (ℝ≥0 × Ω) := {p | p.1 ∈ Measure.atoms (θ p.2)}
  have hDmeas : MeasurableSet D :=
    (node_measurable_apply_singleton hθ) (measurableSet_singleton 0)
  have hAadapted : Adapted 𝓕 (massProcess fun ω => (ζ ω).restrict (Measure.atoms (θ ω))) :=
    nodeIII_adapted_restrict_atoms h𝓕 hζ hζadapted hθ hθadapted
  have hadd_meas : ∀ ω, (ζ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D} +
      (ζ ω).restrict (Measure.atoms (θ ω)) = ζ ω := by
    intro ω
    have hAtoms : (Measure.atoms (θ ω)) = {t : ℝ≥0 | (t, ω) ∈ D}ᶜ := by
      ext t
      change (0 < θ ω {t}) ↔ ¬ (θ ω {t} = 0)
      constructor
      · exact ne_of_gt
      · intro h
        exact lt_of_le_of_ne zero_le (Ne.symm h)
    rw [hAtoms]
    exact Measure.restrict_add_restrict_compl (μ := ζ ω)
      (node_measurableSet_section hDmeas ω)
  intro t
  have hDsec (ω : Ω) : MeasurableSet {s : ℝ≥0 | (s, ω) ∈ D} :=
    node_measurableSet_section hDmeas ω
  have hAmeas_t : Measurable[𝓕 t] fun ω =>
      massProcess (fun ω => (ζ ω).restrict (Measure.atoms (θ ω))) t ω := hAadapted t
  have hfun : massProcess (fun ω => (ζ ω).restrict {s : ℝ≥0 | θ ω {s} = 0}) t =
      fun ω => massProcess ζ t ω -
        massProcess (fun ω => (ζ ω).restrict (Measure.atoms (θ ω))) t ω := by
    funext ω
    have hval : ((ζ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) (Set.Ioc 0 t) +
        ((ζ ω).restrict (Measure.atoms (θ ω))) (Set.Ioc 0 t) = ζ ω (Set.Ioc 0 t) := by
      rw [← Measure.add_apply]
      exact congrArg (fun μ : Measure ℝ≥0 => μ (Set.Ioc 0 t)) (hadd_meas ω)
    have hDfin : ((ζ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) (Set.Ioc 0 t) ≠ ⊤ := by
      have hle : ((ζ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) (Set.Ioc 0 t) ≤ ζ ω (Set.Ioc 0 t) :=
        (Measure.restrict_le_self (μ := ζ ω) (s := {s : ℝ≥0 | (s, ω) ∈ D})) (Set.Ioc 0 t)
      exact ne_top_of_le_ne_top (node_mass_Ioc_lt_top hζ ω t).ne hle
    have hAfin : ((ζ ω).restrict (Measure.atoms (θ ω))) (Set.Ioc 0 t) ≠ ⊤ := by
      have hle : ((ζ ω).restrict (Measure.atoms (θ ω))) (Set.Ioc 0 t) ≤ ζ ω (Set.Ioc 0 t) :=
        (Measure.restrict_le_self (μ := ζ ω) (s := Measure.atoms (θ ω))) (Set.Ioc 0 t)
      exact ne_top_of_le_ne_top (node_mass_Ioc_lt_top hζ ω t).ne hle
    have hreal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_add hDfin hAfin] at hreal
    unfold massProcess
    change (((ζ ω).restrict {s : ℝ≥0 | (s, ω) ∈ D}) (Set.Ioc 0 t)).toReal =
      (ζ ω (Set.Ioc 0 t)).toReal -
        (((ζ ω).restrict (Measure.atoms (θ ω))) (Set.Ioc 0 t)).toReal
    linarith
  rw [hfun]
  exact (hζadapted t).sub hAmeas_t

omit [𝓕.IsRightContinuous] in
/-- Local integrability is preserved under pointwise domination of increasing processes. -/
private lemma nodeIII_hasLocallyIntegrable_of_le {A B : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableLimit 𝓕 P A) (hle : ∀ t ω, B t ω ≤ A t ω) :
    HasLocallyIntegrableLimit 𝓕 P B := by
  obtain ⟨τ, hτloc, hτint⟩ := hA
  refine ⟨τ, hτloc, fun n => ?_⟩
  refine hasIntegrableLimit_of_le (A := stoppedProcess A (τ n)) (B := stoppedProcess B (τ n))
    (hτint n) ?_
  intro t ω
  simp only [stoppedProcess]
  exact hle ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω

/-- Restricting a random measure and its compensator to the complement of the compensator's atoms
preserves the compensator property. -/
private lemma nodeIII_isCompensator_restrict_D (h𝓕 : 𝓕.IsCompleteFor P)
    {ζ θ : Ω → Measure ℝ≥0} (hζ : IsTimeRandomMeasure ζ)
    (hζadapted : Adapted 𝓕 (massProcess ζ)) (hθ : IsTimeRandomMeasure θ)
    (hcomp : IsCompensator 𝓕 P (massProcess ζ) (massProcess θ)) :
    IsCompensator 𝓕 P
      (massProcess fun ω => (ζ ω).restrict {t : ℝ≥0 | θ ω {t} = 0})
      (massProcess fun ω => (θ ω).restrict {t : ℝ≥0 | θ ω {t} = 0}) := by
  classical
  have hθadapted : Adapted 𝓕 (massProcess θ) := hcomp.isPredictable.stronglyAdapted.adapted
  let D : Set (ℝ≥0 × Ω) := {p | θ p.2 {p.1} = 0}
  have hDprod : MeasurableSet D :=
    (node_measurable_apply_singleton hθ) (measurableSet_singleton 0)
  let ζ' : Ω → Measure ℝ≥0 := fun ω => (ζ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}
  let θ' : Ω → Measure ℝ≥0 := fun ω => (θ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}
  have hζ' : IsTimeRandomMeasure ζ' := node_isTimeRandomMeasure_restrict hζ hDprod
  have hθ' : IsTimeRandomMeasure θ' := node_isTimeRandomMeasure_restrict hθ hDprod
  have hX'adapt : Adapted 𝓕 (massProcess ζ') :=
    nodeIII_adapted_restrict_D h𝓕 hζ hζadapted hθ hθadapted
  have hY'adapt : Adapted 𝓕 (massProcess θ') :=
    nodeIII_adapted_restrict_D h𝓕 hθ hθadapted hθ hθadapted
  have hX'inc : IsIncreasingProcess 𝓕 (massProcess ζ') :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ζ' hζ' hX'adapt).1
  have hY'inc : IsIncreasingProcess 𝓕 (massProcess θ') :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 θ' hθ' hY'adapt).1
  have hXint0 : HasLocallyIntegrableLimit 𝓕 P (massProcess ζ) :=
    nodeIII_localIntegrable_of_isCompensator h𝓕 hζ hζadapted hθ hcomp
  have hXint : HasLocallyIntegrableLimit 𝓕 P (massProcess ζ') := by
    refine nodeIII_hasLocallyIntegrable_of_le hXint0 ?_
    intro t ω
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hζ ω t).ne
      ((Measure.restrict_le_self (μ := ζ ω) (s := {s : ℝ≥0 | (s, ω) ∈ D})) (Set.Ioc 0 t))
  have hYint : HasLocallyIntegrableLimit 𝓕 P (massProcess θ') := by
    refine nodeIII_hasLocallyIntegrable_of_le hcomp.hasLocallyIntegrableLimit ?_
    intro t ω
    exact ENNReal.toReal_mono (node_mass_Ioc_lt_top hθ ω t).ne
      ((Measure.restrict_le_self (μ := θ ω) (s := {s : ℝ≥0 | (s, ω) ∈ D})) (Set.Ioc 0 t))
  have hnoatom (ω : Ω) (t : ℝ≥0) : θ' ω {t} = 0 := by
    dsimp [θ']
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    by_cases ht : (t, ω) ∈ D
    · have hθ0 : θ ω {t} = 0 := ht
      have hset : ({t} : Set ℝ≥0) ∩ {s : ℝ≥0 | (s, ω) ∈ D} = ({t} : Set ℝ≥0) :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ht)
      rw [hset]
      exact hθ0
    · have hset : ({t} : Set ℝ≥0) ∩ {s : ℝ≥0 | (s, ω) ∈ D} = (∅ : Set ℝ≥0) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hst hs
        exact ht (hst ▸ hs)
      rw [hset, measure_empty]
  have hY'cont : ∀ ω, Continuous fun t => massProcess θ' t ω := by
    intro ω
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · refine (hY'inc.mono ω).continuousWithinAt_Iio_iff_leftLim_eq.mpr ?_
      have hj := node_pathJump_massProcess hθ' t ω
      rw [pathJump, hnoatom ω t] at hj
      have hj0 : massProcess θ' t ω - Function.leftLim (fun s => massProcess θ' s ω) t = 0 := by
        simpa using hj
      exact (sub_eq_zero.mp hj0).symm
    · exact hY'inc.isRightContinuous ω t
  have hY'pred : IsStronglyPredictable 𝓕 (massProcess θ') := by
    refine isStronglyPredictable_of_isLeftContinuous (fun t => (hY'inc.adapted t).stronglyMeasurable) ?_
    intro ω a
    exact ((hY'cont ω).continuousAt (x := a)).continuousWithinAt
  have hDpred : MeasurableSet[𝓕.predictable] D :=
    nodeIII_predictable_D hθ hcomp.isIncreasingProcess hcomp.isPredictable
  refine (isCompensator_iff_lintegral_eq h𝓕 hX'inc hXint hY'inc hYint hY'pred).mpr ?_
  intro V hV
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => V t ω * (if (t, ω) ∈ D then 1 else 0)
  have hW : Measurable[𝓕.predictable] (Function.uncurry W) := by
    have hInd : Measurable[𝓕.predictable] (D.indicator fun _ : ℝ≥0 × Ω => (1 : ℝ≥0∞)) :=
      measurable_const.indicator hDpred
    have hprod := hV.mul hInd
    convert hprod using 1
    funext p
    rcases p with ⟨t, ω⟩
    change V t ω * (if (t, ω) ∈ D then (1 : ℝ≥0∞) else 0) =
      V t ω * D.indicator (fun _ => (1 : ℝ≥0∞)) (t, ω)
    by_cases hp : (t, ω) ∈ D
    · rw [ite_eq_left hp, Set.indicator_of_mem hp]
    · rw [ite_eq_right hp, Set.indicator_of_notMem hp, mul_zero]
  have hlin := nodeIII_lintegral_eq_of_isCompensator h𝓕 hζ hζadapted hθ hcomp hW
  have hpoint (μ ν' : Ω → Measure ℝ≥0) (hμ : IsTimeRandomMeasure μ)
      (hμadapted : Adapted 𝓕 (massProcess μ))
      (hν'adapted : Adapted 𝓕 (massProcess ν'))
      (hν' : ν' = fun ω => (μ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}) (ω : Ω) :
      stieltjesLIntegral V (massProcess ν') ω = stieltjesLIntegral W (massProcess μ) ω := by
    subst hν'
    have hsec : MeasurableSet {t : ℝ≥0 | (t, ω) ∈ D} := node_measurableSet_section hDprod ω
    calc
      stieltjesLIntegral V (massProcess fun ω => (μ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}) ω
          = ∫⁻ t, V t ω ∂((μ ω).restrict {t : ℝ≥0 | (t, ω) ∈ D}) := by
            exact nodeIII_stieltjesLIntegral_massProcess
              (node_isTimeRandomMeasure_restrict hμ hDprod) hν'adapted V ω
      _ = ∫⁻ t, ({t : ℝ≥0 | (t, ω) ∈ D}).indicator (fun s => V s ω) t ∂(μ ω) :=
            (lintegral_indicator hsec (fun s => V s ω)).symm
      _ = ∫⁻ t, W t ω ∂(μ ω) := by
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ {s : ℝ≥0 | (s, ω) ∈ D}
            · have hpD : (t, ω) ∈ D := ht
              rw [Set.indicator_of_mem ht]
              show V t ω = V t ω * (if (t, ω) ∈ D then 1 else 0)
              rw [ite_eq_left hpD, mul_one]
            · have hpD : (t, ω) ∉ D := ht
              rw [Set.indicator_of_notMem ht]
              show (0 : ℝ≥0∞) = V t ω * (if (t, ω) ∈ D then 1 else 0)
              rw [ite_eq_right hpD, mul_zero]
      _ = stieltjesLIntegral W (massProcess μ) ω :=
            (nodeIII_stieltjesLIntegral_massProcess hμ hμadapted W ω).symm
  have hpointζ : ∀ ω, stieltjesLIntegral V (massProcess ζ') ω =
      stieltjesLIntegral W (massProcess ζ) ω := fun ω => hpoint ζ ζ' hζ hζadapted hX'adapt rfl ω
  have hpointθ : ∀ ω, stieltjesLIntegral V (massProcess θ') ω =
      stieltjesLIntegral W (massProcess θ) ω := fun ω => hpoint θ θ' hθ hθadapted hY'adapt rfl ω
  calc
    ∫⁻ ω, stieltjesLIntegral V (massProcess ζ') ω ∂P
        = ∫⁻ ω, stieltjesLIntegral W (massProcess ζ) ω ∂P :=
          lintegral_congr hpointζ
    _ = ∫⁻ ω, ∫⁻ t, W t ω ∂(ζ ω) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact nodeIII_stieltjesLIntegral_massProcess hζ hζadapted W ω
    _ = ∫⁻ ω, ∫⁻ t, W t ω ∂(θ ω) ∂P := hlin
    _ = ∫⁻ ω, stieltjesLIntegral W (massProcess θ) ω ∂P := by
          refine (lintegral_congr fun ω => ?_).symm
          exact nodeIII_stieltjesLIntegral_massProcess hθ hθadapted W ω
    _ = ∫⁻ ω, stieltjesLIntegral V (massProcess θ') ω ∂P := by
          refine lintegral_congr fun ω => ?_
          exact (hpointθ ω).symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Strong measurability transfers across almost sure equality for a complete filtration. -/
private lemma nodeIII_stronglyMeasurable_of_ae_eq_complete (h𝓕 : 𝓕.IsCompleteFor P)
    {t : ℝ≥0} {f g : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} :=
    h𝓕.measurableSet_of_null t _ (ae_iff.1 hfg)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 hfg))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Replacing the first argument of a compensator by an almost surely equal process preserves the
compensator property. -/
private lemma nodeIII_isCompensator_of_ae_eq_massProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' Y : ℝ≥0 → Ω → ℝ} (hcomp : IsCompensator 𝓕 P X' Y)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X' t ω)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω) :
    IsCompensator 𝓕 P X Y := by
  let N : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - Y t ω
  let N' : ℝ≥0 → Ω → ℝ := fun t ω => X' t ω - Y t ω
  have hN' : IsLocalMartingale 𝓕 P N' := hcomp.isLocalMartingale
  have hN_strong : StronglyAdapted 𝓕 N := by
    intro t
    have hNae : N t =ᵐ[P] N' t := by
      filter_upwards [hXeq] with ω hω
      simp [N, N', hω t]
    exact nodeIII_stronglyMeasurable_of_ae_eq_complete h𝓕 (hN'.stronglyAdapted t) hNae.symm
  obtain ⟨τ, hτloc, hτmart⟩ := hN'.exists_localizing
  have hloc : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, Martingale (fun t ω => stoppedProcess N (τ n) t ω - N 0 ω) 𝓕 P := by
    refine ⟨τ, hτloc, fun n => ?_⟩
    let M : ℝ≥0 → Ω → ℝ := fun t ω => stoppedProcess N (τ n) t ω - N 0 ω
    let M' : ℝ≥0 → Ω → ℝ := fun t ω => stoppedProcess N' (τ n) t ω - N' 0 ω
    have hM' : Martingale M' 𝓕 P := hτmart n
    have hstop_ae (t : ℝ≥0) :
        stoppedProcess N (τ n) t =ᵐ[P] stoppedProcess N' (τ n) t := by
      filter_upwards [hXeq] with ω hω
      simp [stoppedProcess, N, N', hω]
    have hMae (t : ℝ≥0) : M t =ᵐ[P] M' t := by
      filter_upwards [hXeq, hstop_ae t] with ω hX hst
      have h0 : N 0 ω = N' 0 ω := by
        simp [N, N', hX 0]
      change stoppedProcess N (τ n) t ω - N 0 ω =
        stoppedProcess N' (τ n) t ω - N' 0 ω
      rw [hst, h0]
    have hMstrong : StronglyAdapted 𝓕 M := by
      intro t
      have hstopN : StronglyMeasurable[𝓕 t] (stoppedProcess N (τ n) t) := by
        have hN'0 : StronglyMeasurable[𝓕 t] (N' 0) :=
          (hN'.stronglyAdapted 0).mono (𝓕.mono zero_le)
        have hstopN' : StronglyMeasurable[𝓕 t] (stoppedProcess N' (τ n) t) := by
          have hfun : stoppedProcess N' (τ n) t = fun ω => M' t ω + N' 0 ω := by
            funext ω
            dsimp [M']
            ring
          rw [hfun]
          exact (hM'.stronglyAdapted t).add hN'0
        exact nodeIII_stronglyMeasurable_of_ae_eq_complete h𝓕 hstopN' (hstop_ae t).symm
      have hN0 : StronglyMeasurable[𝓕 t] (N 0) :=
        (hN_strong 0).mono (𝓕.mono zero_le)
      have hfun : M t = fun ω => stoppedProcess N (τ n) t ω - N 0 ω := rfl
      rw [hfun]
      exact hstopN.sub hN0
    exact hM'.congr hMstrong (fun t => (hMae t).symm)
  exact ⟨hcomp.isIncreasingProcess, hcomp.hasLocallyIntegrableLimit, hcomp.isPredictable,
    ⟨hN_strong, hloc⟩, hXrc⟩

end NodeIII

section NodeIIITheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {ξ : Ω → Measure ℝ≥0}

/-- [kallenberg2021], Theorem 10.17 (iii): let `ξ` be an adapted random measure on `(0, ∞)` with
compensator `η`; then `ξ` is locally integrable. The compensator of `ξc + ξq` is the diffuse part of
`η`, the restriction of `η` to the complement of its atoms. Moreover `ξ` is quasi-left-continuous
iff `η` is almost surely continuous. -/
theorem isCompensator_diffuse_part_and_iff (h𝓕 : 𝓕.IsCompleteFor P) {η : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ)
    (hadapted : Adapted 𝓕 (massProcess ξ)) (hη : IsTimeRandomMeasure η)
    (hcomp : IsCompensator 𝓕 P (massProcess ξ) (massProcess η)) :
    (∀ ξc ξq ξa : Ω → Measure ℝ≥0, IsJumpDecomposition 𝓕 P ξ ξc ξq ξa →
      IsCompensator 𝓕 P (massProcess fun ω ↦ ξc ω + ξq ω)
        (massProcess fun ω ↦ (η ω).restrict (Measure.atoms (η ω))ᶜ)) ∧
      (IsQuasiLeftContinuousMeasure 𝓕 P ξ ↔ ∀ᵐ ω ∂P, Continuous fun t ↦ massProcess η t ω) := by
  constructor
  · intro ξc ξq ξa hdec
    have hDatoms : ∀ ω : Ω, {t : ℝ≥0 | η ω {t} = 0} = (Measure.atoms (η ω))ᶜ := by
      intro ω
      ext t
      change (η ω {t} = 0) ↔ ¬ (0 < η ω {t})
      constructor
      · intro h
        rw [h]
        exact not_lt.mpr le_rfl
      · intro h
        exact le_antisymm (le_of_not_gt h) zero_le
    have hcompRaw : IsCompensator 𝓕 P
        (massProcess fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0})
        (massProcess fun ω => (η ω).restrict {t : ℝ≥0 | η ω {t} = 0}) :=
      nodeIII_isCompensator_restrict_D h𝓕 hξ hadapted hη hcomp
    have hcompAtoms : IsCompensator 𝓕 P
        (massProcess fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0})
        (massProcess fun ω => (η ω).restrict (Measure.atoms (η ω))ᶜ) := by
      simpa only [hDatoms] using hcompRaw
    have hae_measure := nodeIII_ae_decomp_eq_restrict h𝓕 hξ hadapted hη hcomp hdec
    have hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        massProcess (fun ω => ξc ω + ξq ω) t ω =
          massProcess (fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) t ω := by
      filter_upwards [hae_measure] with ω hω t
      unfold massProcess
      change ((ξc ω + ξq ω) (Set.Ioc 0 t)).toReal =
        (((ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) (Set.Ioc 0 t)).toReal
      rw [hω]
    have hXrc : ∀ᵐ ω ∂P,
        IsRightContinuous fun t => massProcess (fun ω => ξc ω + ξq ω) t ω := by
      have hDprod : MeasurableSet {p : ℝ≥0 × Ω | η p.2 {p.1} = 0} :=
        (node_measurable_apply_singleton hη) (measurableSet_singleton 0)
      have hζ' : IsTimeRandomMeasure fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0} :=
        node_isTimeRandomMeasure_restrict hξ hDprod
      have hX'adapt : Adapted 𝓕
          (massProcess fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) :=
        nodeIII_adapted_restrict_D h𝓕 hξ hadapted hη hcomp.isPredictable.stronglyAdapted.adapted
      have hinc' : IsIncreasingProcess 𝓕
          (massProcess fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) :=
        (isTimeRandomMeasure_pathMeasure_and_massProcess.2 _ hζ' hX'adapt).1
      filter_upwards [hae_measure] with ω hω
      have hpath : (fun t => massProcess (fun ω => ξc ω + ξq ω) t ω) =
          fun t => massProcess (fun ω => (ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) t ω := by
        funext t
        unfold massProcess
        change ((ξc ω + ξq ω) (Set.Ioc 0 t)).toReal =
          (((ξ ω).restrict {t : ℝ≥0 | η ω {t} = 0}) (Set.Ioc 0 t)).toReal
        rw [hω]
      rw [hpath]
      exact hinc'.isRightContinuous ω
    exact nodeIII_isCompensator_of_ae_eq_massProcess h𝓕 hcompAtoms hXeq hXrc
  · constructor
    · intro hqlc
      exact nodeIII_ae_continuous_of_qlc h𝓕 hξ hadapted hη hcomp hqlc
    · intro hcont
      exact nodeIII_qlc_of_ae_continuous h𝓕 hξ hadapted hη hcomp hcont

end NodeIIITheorem

end Decomposition

end Kallenberg.Internal.Compensator
