/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.TanakaLocalTimeProperties
public import Kallenberg.Internal.LocalTime.RationalLevels
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Cadlag

/-! # Auxiliary results: One null set for all levels; compact support in the level

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LevelRegularity`.

The properties of the local time at one level hold almost surely for all rational levels together.
They pass to every real level by the right-continuity in the level, uniform on bounded time
intervals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### Right-continuous functions on the line -/

/-- A right-continuous function on `ℝ` is Borel measurable. -/
theorem measurable_of_isRightContinuous_real {f : ℝ → ℝ} (hf : IsRightContinuous f) : Measurable f := by
  let u : ℕ → ℝ → ℝ := fun n x ↦ ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / 2 ^ n
  have hu (n : ℕ) (x : ℝ) : x < u n x ∧ u n x ≤ x + ((2 : ℝ) ^ n)⁻¹ := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    constructor
    · rw [lt_div_iff₀ hp, mul_comm]
      exact Int.lt_floor_add_one _
    · rw [div_le_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne', mul_comm x]
      exact add_le_add_left (Int.floor_le _) 1
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
  have hlim (x : ℝ) : Tendsto (fun n ↦ u n x) atTop (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hu n x).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow) (fun n ↦ (hu n x).1.le) fun n ↦ (hu n x).2
  have hmeas (n : ℕ) : Measurable fun x ↦ f (u n x) := by
    have h1 : Measurable fun k : ℤ ↦ f (((k : ℝ) + 1) / 2 ^ n) := measurable_of_countable _
    exact h1.comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun x ↦ (hf x).tendsto.comp (hlim x))

/-- A nondecreasing continuous path that is constant on every time interval on which the continuous
path `x` avoids `a` is carried by the set `{t | x t = a}`. -/
theorem pathMeasure_compl_eq_zero_of_forall_eq {x g : ℝ≥0 → ℝ} {a : ℝ} (hx : Continuous x) (hm : Monotone g) (hc : Continuous g)
    (hn : ∀ p r : ℝ≥0, p ≤ r → (∀ s ∈ Set.Icc p r, x s ≠ a) → g r = g p) : pathMeasure g {t | x t = a}ᶜ = 0 := by
  refine measure_null_of_locally_null _ fun t ht ↦ ?_
  have hopen : {t | x t = a}ᶜ ∈ 𝓝 t := (isClosed_eq hx continuous_const).isOpen_compl.mem_nhds ht
  obtain ⟨p, r, htpr, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hopen
  have hpr : p ≤ r := htpr.1.trans htpr.2
  refine ⟨Set.Icc p r, mem_nhdsWithin_of_mem_nhds hnhds, ?_⟩
  rw [← Set.Ioc_insert_left hpr, Set.insert_eq]
  refine measure_union_null (pathMeasure_singleton_zero_of_continuous hc p) ?_
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1 p r, hn p r hpr fun s hs ↦ hsub hs, sub_self,
    ENNReal.ofReal_zero]

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A process that has a field of local times has almost surely continuous paths. -/
theorem ae_continuous_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
  IsContinuousSemimartingale.continuous (isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL)

/-- Outside one null set, for all levels `a` together, the local time at `a` is constant on every
time interval on which `X` avoids `a`. -/
theorem ae_forall_eq_of_forall_ne_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (p r : ℝ≥0), p ≤ r → (∀ s ∈ Set.Icc p r, X s ω ≠ a) → L a r ω = L a p ω := by
  have h1 := ae_all_iff.2 fun q : ℚ ↦
    ae_forall_eq_on_Icc_of_isSemimartingaleLocalTime_of_ne h𝓕 (hL.isSemimartingaleLocalTime q)
  filter_upwards [ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL, h1, hL.tendstoUniformlyOn_right]
    with ω hX hn hr a p r hpr ha
  exact eq_of_forall_ne_of_forall_rat (x := fun t ↦ X t ω) (l := fun a t ↦ L a t ω) hX
    (fun q p r hpr h ↦ hn q p r hpr h r ⟨hpr, le_rfl⟩) hr hpr ha

/-- Outside one null set, on every bounded time interval all local times at the levels outside a
bounded set vanish. -/
theorem ae_exists_forall_eq_zero_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ K : ℝ, ∀ a ∉ Set.Icc (-K) K, ∀ s ≤ T, L a s ω = 0 := by
  have hX0 := isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL
  have h0 := ae_all_iff.2 fun q : ℚ ↦
    ((exists_isSemimartingaleLocalTime_and_unique h𝓕 hX0 q).2.2 (L q) (hL.isSemimartingaleLocalTime q)).2
  filter_upwards [ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_forall_eq_of_forall_ne_of_isSemimartingaleLocalTimeField h𝓕 hL, h0, hL.tendstoUniformlyOn_right] with ω hX hn h0 hr T
  obtain ⟨K, hK⟩ := exists_abs_le_of_continuous hX T
  refine ⟨K, fun a ha s hs ↦ ?_⟩
  rw [hn a 0 s zero_le fun u hu hua ↦ ha (abs_le.1 (hua ▸ hK u (hu.2.trans hs)))]
  exact eq_zero_of_forall_rat (l := fun a t ↦ L a t ω) (fun q ↦ (h0 q).2) hr a

/-- Check of `IsSemimartingaleLocalTimeField`: the properties of [kallenberg2021], Theorem 29.1 (i),
hold outside one null set for all levels together. Moreover, for every `t`, the function `a ↦ L_t^a`
vanishes outside a bounded set. In particular `L_t^a ≥ 0`. -/
theorem ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, (∀ a : ℝ, L a 0 ω = 0 ∧ Monotone (fun t ↦ L a t ω) ∧ Continuous (fun t ↦ L a t ω) ∧
      pathMeasure (fun t ↦ L a t ω) {t | X t ω = a}ᶜ = 0) ∧
        ∀ t : ℝ≥0, HasCompactSupport fun a ↦ L a t ω := by
  have hX0 := isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL
  have h0 := ae_all_iff.2 fun q : ℚ ↦
    ((exists_isSemimartingaleLocalTime_and_unique h𝓕 hX0 q).2.2 (L q) (hL.isSemimartingaleLocalTime q)).2
  have h1 := ae_all_iff.2 fun q : ℚ ↦
    ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 (hL.isSemimartingaleLocalTime q)
  filter_upwards [ae_continuous_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_forall_eq_of_forall_ne_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_exists_forall_eq_zero_of_isSemimartingaleLocalTimeField h𝓕 hL, h0, h1, hL.tendstoUniformlyOn_right]
    with ω hX hn hK h0 h1 hr
  refine ⟨fun a ↦ ?_, fun t ↦ ?_⟩
  · have hm : Monotone fun t ↦ L a t ω := monotone_of_forall_rat (l := fun a t ↦ L a t ω) (fun q ↦ (h1 q).1) hr a
    have hc : Continuous fun t ↦ L a t ω := continuous_of_forall_rat (l := fun a t ↦ L a t ω) (fun q ↦ (h1 q).2.1) hr a
    exact ⟨eq_zero_of_forall_rat (l := fun a t ↦ L a t ω) (fun q ↦ (h0 q).2) hr a, hm, hc,
      pathMeasure_compl_eq_zero_of_forall_eq hX hm hc (hn a)⟩
  · obtain ⟨K, hK⟩ := hK t
    exact HasCompactSupport.intro isCompact_Icc fun a ha ↦ hK a ha t le_rfl

/-! ### The local time as a function of the level -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Outside one null set, for every time `t`, the function `a ↦ L_t^a` is right-continuous with left
limits. -/
theorem ae_isCadlag_level_of_isSemimartingaleLocalTimeField {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsCadlag fun a ↦ L a t ω := by
  filter_upwards [hL.tendstoUniformlyOn_right, hL.exists_tendstoUniformlyOn_left] with ω hr hl t
  refine ⟨fun a ↦ (hr a t).tendsto_at (Set.mem_Iic.2 le_rfl), fun a ↦ ?_⟩
  obtain ⟨g, hg⟩ := hl a
  exact ⟨g t, (hg t).tendsto_at (Set.mem_Iic.2 le_rfl)⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Outside one null set, for every time `t`, the function `a ↦ L_t^a` is Borel measurable. -/
theorem ae_measurable_level_of_isSemimartingaleLocalTimeField {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Measurable fun a ↦ L a t ω := by
  filter_upwards [ae_isCadlag_level_of_isSemimartingaleLocalTimeField hL] with ω h t
  exact measurable_of_isRightContinuous_real (h t).isRightContinuous

/-- Outside one null set, on every bounded time interval the local times at all levels are bounded
by one constant, and they vanish at the levels outside one bounded interval. -/
theorem ae_exists_forall_abs_le_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C K : ℝ, 0 ≤ C ∧ (∀ a, ∀ s ≤ T, |L a s ω| ≤ C) ∧ ∀ a ∉ Set.Icc (-K) K, ∀ s ≤ T, L a s ω = 0 := by
  filter_upwards [ae_exists_forall_eq_zero_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_isCadlag_level_of_isSemimartingaleLocalTimeField hL] with ω hK hprop hcad T
  obtain ⟨K, hK⟩ := hK T
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact (hcad T) (isCompact_Icc (a := -K) (b := K))).exists_norm_le
  refine ⟨max C 0, K, le_max_right _ _, fun a s hs ↦ ?_, hK⟩
  by_cases ha : a ∈ Set.Icc (-K) K
  · obtain ⟨h0, hm, -⟩ := hprop.1 a
    have h1 : 0 ≤ L a s ω := h0 ▸ hm (zero_le : (0 : ℝ≥0) ≤ s)
    have h2 : L a s ω ≤ L a T ω := hm hs
    have h3 : |L a T ω| ≤ C := hC _ ⟨a, ha, rfl⟩
    rw [abs_of_nonneg h1]
    exact (h2.trans (le_abs_self _)).trans (h3.trans (le_max_left _ _))
  · rw [hK a ha s hs, abs_zero]
    exact le_max_right _ _

/-- Outside one null set, for every locally finite measure `μ` on the levels, the function
`a ↦ L_t^a` is `μ`-integrable for every time `t`, and `t ↦ ∫ L_t^a μ(da)` is continuous. -/
theorem ae_integrable_and_continuous_integral_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
      (∀ t : ℝ≥0, Integrable (fun a ↦ L a t ω) μ) ∧ Continuous fun t : ℝ≥0 ↦ ∫ a, L a t ω ∂μ := by
  filter_upwards [ae_exists_forall_abs_le_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL,
    ae_measurable_level_of_isSemimartingaleLocalTimeField hL] with ω hbdd hprop hmeas μ _
  have hdom (T : ℝ≥0) : ∃ b : ℝ → ℝ, Integrable b μ ∧ ∀ s ≤ T, ∀ a, ‖L a s ω‖ ≤ b a := by
    obtain ⟨C, K, hC0, hC, hK⟩ := hbdd T
    refine ⟨(Set.Icc (-K) K).indicator fun _ ↦ C,
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_lt_top.ne), fun s hs a ↦ ?_⟩
    by_cases ha : a ∈ Set.Icc (-K) K
    · rw [Set.indicator_of_mem ha]
      exact hC a s hs
    · rw [Set.indicator_of_notMem ha, hK a ha s hs, norm_zero]
  refine ⟨fun t ↦ ?_, continuous_iff_continuousAt.2 fun t ↦ ?_⟩
  · obtain ⟨b, hb, hle⟩ := hdom t
    exact hb.mono' (hmeas t).aestronglyMeasurable (ae_of_all _ (hle t le_rfl))
  · obtain ⟨b, hb, hle⟩ := hdom (t + 1)
    refine continuousAt_of_dominated (Eventually.of_forall fun s ↦ (hmeas s).aestronglyMeasurable) ?_ hb
      (ae_of_all _ fun a ↦ (hprop.1 a).2.2.1.continuousAt)
    filter_upwards [Iic_mem_nhds (lt_add_one t)] with s hs
    exact ae_of_all _ (hle s hs)

end Stochastic

end Kallenberg.Internal.LocalTime
