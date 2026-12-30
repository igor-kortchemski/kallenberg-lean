/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.GridMaximal
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.StochasticIntegrators.FiltrationExchangeability
public import Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension
public import Kallenberg.Internal.StochasticIntegrators.PredictableElementaryRounding
-- `import all` for the private `measure_lt_abs_le_of_tendsto_ae`
import all Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
-- `import all` for the private `ceilGridIndex_le`, `ceilGridIndex_le_iff_of_le`, `ceilGridIndex_mono`,
-- `gridTime_ceilGridIndex_le_add`, `le_gridTime_ceilGridIndex`, `tendsto_comp_of_rightContinuous`, `tendsto_gridTime_ceilGridIndex`
import all Kallenberg.Internal.StochasticIntegrators.PredictableElementaryRounding

/-! # Auxiliary results: Predictable windows on the capped process

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`.

* `extend`: a càdlàg path on `[0, 1]`, extended to `ℝ≥0` and constant from the time `1` on.
* `aldous`: exchangeable processes that are small at small deterministic times satisfy the condition
  of Aldous, for the optional times with finitely many values. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.StochasticIntegrators
open Kallenberg.Internal.LevyProcesses (realToEuclidean realToEuclidean_apply norm_realToEuclidean)
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.OptionalWindows

/-- The extension of a càdlàg path on `[0, 1]` to `ℝ≥0`, constant from the time `1` on. -/
noncomputable def extend (x : CadlagMap I ℝ) : CadlagMap ℝ≥0 ℝ :=
  ⟨fun t ↦ x (unitInterval.capOne t), Kallenberg.Internal.StochasticIntegrators.isCadlag_comp_capOne x.isCadlag⟩

/-- The extension of the paths from `[0, 1]` to `ℝ≥0` is measurable. -/
theorem measurable_extend : Measurable extend :=
  Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff.2 fun t ↦
    Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff.1 measurable_id (unitInterval.capOne t)

section OneProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A process evaluated at a function of a random time with finitely many values is measurable. -/
private lemma measurable_eval_time {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hf : (Set.range τ).Finite) {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Measurable (Z t))
    (φ : ℝ≥0 → ℝ≥0) : Measurable fun ω ↦ Z (φ (τ ω)) ω := by
  have : Countable (Set.range τ) := hf.countable
  have h1 : Measurable fun p : Ω × Set.range τ ↦ Z (φ p.2) p.1 := measurable_from_prod_countable_left fun y ↦ hZ (φ y)
  exact h1.comp (measurable_id.prodMk (hτ.subtype_mk (h := fun ω ↦ Set.mem_range_self ω)))

/-- The rounded indices of two times at distance at most `h` differ by at most `⌈N h⌉ + 1`. -/
private lemma ceilGridIndex_le_add {N : ℕ} (hN : 0 < N) {a b h : ℝ≥0} (ha : a ≤ 1) (hab : b ≤ a + h) :
    ceilGridIndex 1 N b ≤ ceilGridIndex 1 N a + (⌈(N : ℝ≥0) * h⌉₊ + 1) := by
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have h1 := gridTime_ceilGridIndex_le_add one_pos hN b
  have h2 := le_gridTime_ceilGridIndex one_pos hN ha
  have h3 : gridTime 1 N (ceilGridIndex 1 N b) ≤ gridTime 1 N (ceilGridIndex 1 N a) + h + 1 / N :=
    h1.trans (by gcongr; exact hab.trans (by gcongr))
  have h4 : (ceilGridIndex 1 N b : ℝ≥0) ≤ ceilGridIndex 1 N a + N * h + 1 := by
    simp only [gridTime, mul_one] at h3
    calc (ceilGridIndex 1 N b : ℝ≥0) = (ceilGridIndex 1 N b : ℝ≥0) / N * N := by field_simp
      _ ≤ ((ceilGridIndex 1 N a : ℝ≥0) / N + h + 1 / N) * N := by gcongr
      _ = _ := by field_simp
  have h5 : (N : ℝ≥0) * h ≤ ⌈(N : ℝ≥0) * h⌉₊ := Nat.le_ceil _
  have h6 : (ceilGridIndex 1 N b : ℝ≥0) ≤ ceilGridIndex 1 N a + (⌈(N : ℝ≥0) * h⌉₊ + 1) := by
    refine h4.trans ?_
    rw [add_assoc]
    gcongr
  exact_mod_cast h6

/-- The bound for the increment of the process between the times `τ` and `τ + h`, capped at `1` and
rounded up to the grid of order `N`. -/
private lemma measure_rounded_le [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) {h : ℝ≥0} (h4 : 4 * h < 1) {r : ℝ} {q : ℝ≥0∞}
    (hq : ∀ t ≤ 4 * h, P {ω | r < ‖Y t ω - Y 0 ω‖} ≤ q) {N : ℕ} (hN : 0 < N) (hNh : 2 ≤ N * h) :
    P {ω | 2 * r < ‖Y (gridTime 1 N (ceilGridIndex 1 N (min (τ ω + h) 1))) ω - Y (gridTime 1 N (ceilGridIndex 1 N (min (τ ω) 1))) ω‖} ≤ 3 * q := by
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set K : ℕ := ⌈(N : ℝ≥0) * h⌉₊ + 1 with hK
  have hK1 : ((2 * K : ℕ) : ℝ≥0) ≤ 4 * h * N := by
    have h1 : (⌈(N : ℝ≥0) * h⌉₊ : ℝ≥0) ≤ N * h + 1 := (Nat.ceil_lt_add_one zero_le).le
    rw [hK]
    push_cast
    calc 2 * ((⌈(N : ℝ≥0) * h⌉₊ : ℝ≥0) + 1) ≤ 2 * ((N * h + 1) + 1) := by gcongr
      _ = 2 * (N * h) + 2 * 2 := by ring
      _ ≤ 2 * (N * h) + 2 * (N * h) := by gcongr
      _ = _ := by ring
  have hK2 : 2 * K ≤ N := by
    have h1 : ((2 * K : ℕ) : ℝ≥0) ≤ N := hK1.trans (by simpa using mul_le_mul_left h4.le (N : ℝ≥0))
    exact_mod_cast h1
  let a : Fin N → Set Ω := fun j ↦
    {ω | ceilGridIndex 1 N (min (τ ω) 1) ≤ j ∧ (j : ℕ) < ceilGridIndex 1 N (min (τ ω + h) 1)}
  have hcap (j : Fin N) (s : ℝ≥0) : ceilGridIndex 1 N (min s 1) ≤ j ↔ s ≤ gridTime 1 N j := by
    rw [ceilGridIndex_le_iff_of_le one_pos hN j.2, min_le_iff, or_iff_left]
    rw [not_le, gridTime, mul_one, div_lt_one hN']
    exact_mod_cast j.2
  have ha (j : Fin N) : MeasurableSet[𝓕 (gridTime 1 N j)] (a j) := by
    have h1 : a j = {ω | τ ω ≤ gridTime 1 N j} \ {ω | τ ω + h ≤ gridTime 1 N j} := by
      ext ω
      simp only [a, Set.mem_ofPred_eq, Set.mem_sdiff, ← hcap, not_le]
    rw [h1]
    refine @MeasurableSet.diff _ (𝓕 (gridTime 1 N j)) _ _ (hτ _) ?_
    by_cases hj : h ≤ gridTime 1 N j
    · have h2 : {ω | τ ω + h ≤ gridTime 1 N j} = {ω | τ ω ≤ gridTime 1 N j - h} := by
        ext ω
        exact (le_tsub_iff_right hj).symm
      rw [h2]
      exact 𝓕.mono tsub_le_self _ (hτ _)
    · have h2 : {ω | τ ω + h ≤ gridTime 1 N j} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ hj (le_add_self.trans hω)
      rw [h2]
      exact @MeasurableSet.empty _ (𝓕 (gridTime 1 N j))
  have hmono (ω : Ω) : ceilGridIndex 1 N (min (τ ω) 1) ≤ ceilGridIndex 1 N (min (τ ω + h) 1) :=
    ceilGridIndex_mono 1 N (min_le_min_right 1 le_self_add)
  have hcard (ω : Ω) : {j : Fin N | ω ∈ a j}.ncard ∈ Set.Iic K := by
    have h1 := GridMaximal.ncard_val_Ico (N := N) (a := ceilGridIndex 1 N (min (τ ω) 1)) (ceilGridIndex_le 1 N (min (τ ω + h) 1))
    change {j : Fin N | _ ≤ j.val ∧ j.val < _}.ncard ≤ K
    rw [h1, tsub_le_iff_left]
    refine ceilGridIndex_le_add hN (min_le_right _ _) ?_
    rw [← min_add_add_right]
    exact min_le_min_left _ le_self_add
  have hsum (ω : Ω) : ∑ j, (a j).indicator (gridIncrement Y 1 N j) ω =
      Y (gridTime 1 N (ceilGridIndex 1 N (min (τ ω + h) 1))) ω - Y (gridTime 1 N (ceilGridIndex 1 N (min (τ ω) 1))) ω := by
    classical
    rw [← sum_gridIncrement_Ico Y 1 (hmono ω) (ceilGridIndex_le 1 N _) ω, Finset.sum_filter]
    simp only [Set.indicator_apply, a, Set.mem_ofPred_eq]
  have h1 := measure_ncard_mem_and_lt_norm_sum_gridIncrement_le hY ha (Set.Iic K) (2 * r)
  simp only [hcard, hsum, true_and] at h1
  refine h1.trans ((measure_mono ?_).trans (GridMaximal.bound_of_tail_probabilities hY (Nat.succ_pos _) hK2 fun i hi ↦ hq _ ?_))
  · rintro ω ⟨i, -, hi, h2⟩
    exact ⟨i, hi, h2⟩
  · rw [gridTime, mul_one, div_le_iff₀ hN']
    exact le_trans (by exact_mod_cast hi) hK1

/-- The bound for the increment of the process between the times `τ` and `τ + h`. -/
private lemma measure_window_le [IsProbabilityMeasure P] {X : Ω → CadlagMap I ℝ} (hX : Measurable X)
    (he : IsExchangeableProcess (fun t ω ↦ X ω t) P) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime (CadlagMap.inducedFiltration (extend ∘ X) (measurable_extend.comp hX)) fun ω ↦ (τ ω : WithTop ℝ≥0))
    (hf : (Set.range τ).Finite) {h : ℝ≥0} (h0 : 0 < h) (h4 : 4 * h < 1) {r : ℝ} {q : ℝ≥0∞}
    (hq : ∀ t : I, (t : ℝ) ≤ 4 * h → P {ω | r < |X ω t|} ≤ q) :
    P {ω | 2 * r < |extend (X ω) (τ ω + h) - extend (X ω) (τ ω)|} ≤ 3 * q := by
  have hXt (t : I) : Measurable fun ω ↦ X ω t := Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff.1 hX t
  have hVt (t : I) : Measurable fun ω ↦ realToEuclidean (X ω t) := realToEuclidean.continuous.measurable.comp (hXt t)
  let 𝓖 : Filtration I m := Filtration.induced (fun t ω ↦ realToEuclidean (X ω t)) hVt
  have hG : IsFiltrationExchangeableProcess 𝓖 (fun t ω ↦ realToEuclidean (X ω t)) P :=
    (isFiltrationExchangeableProcess_iff_of_induced.2 𝓖 _ fun _ ↦ rfl).2 (isExchangeableProcess_realToEuclidean he)
  have hY := isFiltrationExchangeableUpTo_extendUnitInterval hG
  have hle (s : ℝ≥0) : CadlagMap.inducedFiltration (extend ∘ X) (measurable_extend.comp hX) s ≤ 𝓖.extendUnitInterval s := by
    refine iSup₂_le fun t hts ↦ ?_
    rw [← measurable_iff_comap_le]
    have h1 : Measurable[𝓖.extendUnitInterval s] fun ω ↦ realToEuclidean (X ω (unitInterval.capOne t)) :=
      (hY.adapted t).mono (𝓖.extendUnitInterval.mono hts) le_rfl
    have h2 : Measurable[𝓖.extendUnitInterval s] fun ω ↦ X ω (unitInterval.capOne t) := by
      simpa only [Function.comp_def, realToEuclidean_apply] using (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp h1
    exact h2
  have hτ' (s : ℝ≥0) : MeasurableSet[𝓖.extendUnitInterval s] {ω | τ ω ≤ s} := by
    have h1 := hle s _ (hτ s)
    simpa only [WithTop.coe_le_coe] using h1
  have hτm : Measurable τ := measurable_of_Iic fun s ↦ 𝓖.extendUnitInterval.le s _ (hτ' s)
  have hZ (t : ℝ≥0) : Measurable fun ω ↦ extend (X ω) t := hXt _
  have hcap (x : CadlagMap I ℝ) (t : ℝ≥0) : extend x (min t 1) = extend x t := by
    change x _ = x _
    congr 1
    apply Subtype.ext
    change min ((min t 1 : ℝ≥0) : ℝ) 1 = min (t : ℝ) 1
    rw [NNReal.coe_min, NNReal.coe_one, min_assoc, min_self]
  let g (N : ℕ) (t : ℝ≥0) : ℝ≥0 := gridTime 1 N (ceilGridIndex 1 N (min t 1))
  have hlim (x : CadlagMap I ℝ) (t : ℝ≥0) : Tendsto (fun N ↦ extend x (g N t)) atTop (𝓝 (extend x t)) := by
    rw [← hcap x t]
    refine tendsto_comp_of_rightContinuous ((extend x).isCadlag.isRightContinuous _)
      (tendsto_gridTime_ceilGridIndex one_pos (min_le_right _ _)) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact le_gridTime_ceilGridIndex one_pos hN (min_le_right _ _)
  refine measure_lt_abs_le_of_tendsto_ae (Y := fun N ω ↦ extend (X ω) (g N (τ ω + h)) - extend (X ω) (g N (τ ω)))
    (fun N ↦ ?_) ?_ (ae_of_all _ fun ω ↦ (hlim _ _).sub (hlim _ _)) ?_
  · exact (measurable_eval_time hτm hf hZ fun t ↦ g N (t + h)).sub (measurable_eval_time hτm hf hZ (g N))
  · exact (measurable_eval_time hτm hf hZ fun t ↦ t + h).sub (measurable_eval_time hτm hf hZ id)
  · have hq' : ∀ t ≤ 4 * h, P {ω | r < ‖realToEuclidean (X ω (unitInterval.capOne t)) - realToEuclidean (X ω (unitInterval.capOne 0))‖} ≤ q := by
      intro t ht
      refine (measure_mono_ae ?_).trans (hq (unitInterval.capOne t) ((min_le_left _ _).trans (by exact_mod_cast ht)))
      filter_upwards [he.zero] with ω hω h1
      change r < ‖_‖ at h1
      rwa [capOne_zero, hω, map_zero, sub_zero, norm_realToEuclidean] at h1
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈2 / h⌉₊] with N hN hN2
    have hNh : 2 ≤ N * h := (div_le_iff₀ h0).1 (Nat.ceil_le.1 hN2)
    have h1 := measure_rounded_le hY hτ' h4 hq' hN hNh
    simp only [← map_sub, norm_realToEuclidean] at h1
    exact h1

end OneProcess

/-- Project helper for the proof of [kallenberg2021], Theorem 27.12, for optional times with
finitely many values: if exchangeable processes on `[0, 1]` tend to `0` in probability along all the
deterministic times that tend to `0`, then their extensions to `ℝ≥0` satisfy the condition of
Aldous, for the optional times with finitely many values. -/
theorem aldous {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap I ℝ} (hX : ∀ n, Measurable (X n)) (he : ∀ n, IsExchangeableProcess (fun t w ↦ X n w t) (P n))
    (hs : ∀ (s : ℕ → I), Tendsto s atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {w | ε < |X n w (s n)|}) atTop (𝓝 0)) :
    AldousCondition (fun n ↦ extend ∘ X n) P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (extend ∘ X n) (measurable_extend.comp (hX n))) (fun w ↦ (τ w : WithTop ℝ≥0)) ∧
        (Set.range τ).Finite} := by
  intro τ hτ _ h h0 hlim ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (2 * r) < ε := by
    obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    refine ⟨c / 2, half_pos (by exact_mod_cast hc0), ?_⟩
    rwa [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]
  let q (n : ℕ) : ℝ≥0∞ := ⨆ (t : I) (_ : (t : ℝ) ≤ 4 * h n), P n {w | r < |X n w t|}
  have hchoose (n : ℕ) : ∃ t : I, (t : ℝ) ≤ 4 * h n ∧ q n ≤ 2 * P n {w | r < |X n w t|} := by
    by_cases hq0 : q n = 0
    · exact ⟨0, by simp, by simp [hq0]⟩
    · have hqt : q n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun _ _ ↦ prob_le_one)
      obtain ⟨t, h1⟩ := lt_iSup_iff.1 (show q n / 2 < q n from ENNReal.half_lt_self hq0 hqt)
      obtain ⟨ht, h1⟩ := lt_iSup_iff.1 h1
      refine ⟨t, ht, ?_⟩
      rw [mul_comm]
      exact (ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 h1.le
  choose s hs1 hs2 using hchoose
  have hs0 : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ 4 * (h n : ℝ)) atTop (𝓝 0) := by
      simpa using (NNReal.tendsto_coe.2 hlim).const_mul 4
    exact squeeze_zero (fun n ↦ (s n).2.1) hs1 h1
  have hq : Tendsto (fun n ↦ 3 * (2 * P n {w | r < |X n w (s n)|})) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) (hs s hs0 r hr) (.inr ENNReal.ofNat_ne_top)
    simpa using ENNReal.Tendsto.const_mul (a := 3) h1 (.inr ENNReal.ofNat_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq (Eventually.of_forall fun _ ↦ zero_le) ?_
  have h4 : ∀ᶠ n in atTop, 4 * h n < 1 := by
    have h1 : Tendsto (fun n ↦ 4 * h n) atTop (𝓝 0) := by simpa using hlim.const_mul 4
    exact h1.eventually_lt_const one_pos
  filter_upwards [h4] with n hn
  refine (measure_mono fun w hw ↦ ?_).trans ((measure_window_le (hX n) (he n) (hτ n).1 (hτ n).2 (h0 n) hn
    fun t ht ↦ le_iSup₂ (f := fun (t : I) (_ : (t : ℝ) ≤ 4 * h n) ↦ P n {w | r < |X n w t|}) t ht).trans (by gcongr; exact hs2 n))
  by_contra h1
  change ¬ 2 * r < |_| at h1
  change ε ≤ edist (extend (X n w) (τ n w)) (extend (X n w) (τ n w + h n)) at hw
  rw [edist_comm, edist_dist, Real.dist_eq] at hw
  exact (hrε.trans_le hw).not_ge (ENNReal.ofReal_le_ofReal (not_lt.1 h1))

end Kallenberg.Internal.Exchangeability.OptionalWindows
