/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Auxiliary results: Zero-infinity laws for stationary random measures and sets

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.StationaryDisintegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

namespace Kallenberg.Internal.PalmMeasures

/-- **A Fatou-type principle for stationary families of events**: if a sequence of null-measurable
events of a finite measure space all have the same measure `p`, then their `limsup` has measure at
least `p`. -/
theorem measure_le_measure_limsup_of_forall_measure_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n, NullMeasurableSet (A n) P) {p : ℝ≥0∞}
    (hp : ∀ n, P (A n) = p) : p ≤ P (Filter.limsup A atTop) := by
  let B : ℕ → Set Ω := fun N => ⋃ n : ℕ, ⋃ (_ : N ≤ n), A n
  have hB_null : ∀ N, NullMeasurableSet (B N) P := by
    intro N
    exact NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hA n
  have hB_anti : Antitone B := by
    intro N M hNM x hx
    simp only [B, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hnM, hnA⟩ := hx
    exact ⟨n, le_trans hNM hnM, hnA⟩
  have hB_ge : ∀ N, p ≤ P (B N) := by
    intro N
    rw [← hp N]
    refine measure_mono ?_
    intro x hx
    exact Set.mem_iUnion₂.2 ⟨N, le_rfl, hx⟩
  have hlim : Tendsto (fun N => P (B N)) atTop (𝓝 (P (⋂ N, B N))) :=
    tendsto_measure_iInter_atTop hB_null hB_anti ⟨0, measure_ne_top P (B 0)⟩
  have hle : p ≤ P (⋂ N, B N) :=
    ge_of_tendsto hlim (Eventually.of_forall hB_ge)
  have hEq : (⋂ N, B N) = Filter.limsup A atTop := by
    ext x
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    simp only [B, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h N
      obtain ⟨n, hnN, hxA⟩ := h N
      exact ⟨n, hnN, hxA⟩
    · intro h N
      obtain ⟨n, hnN, hxA⟩ := h N
      exact ⟨n, hnN, hxA⟩
  rwa [hEq] at hle

/-- If infinitely many pairwise disjoint measurable subsets of `B` have measure larger than a
nonzero `ε`, then `μ B = ∞`. -/
private lemma measure_eq_top_of_frequently_lt_of_pairwise_disjoint_subset
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α} {s : ℕ → Set α}
    (hs : ∀ k, MeasurableSet (s k)) (hdisj : Pairwise (Disjoint on s)) (hsub : ∀ k, s k ⊆ B)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hfreq : ∃ᶠ k in atTop, ε < μ (s k)) : μ B = ∞ := by
  have hunion : μ (⋃ k, s k) = ∑' k, μ (s k) := measure_iUnion hdisj hs
  have htsum : ∑' k, μ (s k) = ∞ := by
    have hfin : ∀ n : ℕ, (n : ℝ≥0∞) * ε ≤ ∑' k, μ (s k) := by
      intro n
      let S : Set ℕ := {k | ε < μ (s k)}
      have hS : S.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
      have : Infinite S := hS.to_subtype
      obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq S n
      let F' : Finset ℕ := F.image Subtype.val
      have hF'card : F'.card = n := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hFcard]
      calc
        (n : ℝ≥0∞) * ε = ∑ k ∈ F', ε := by
          rw [Finset.sum_const, hF'card, nsmul_eq_mul]
        _ ≤ ∑ k ∈ F', μ (s k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_image] at hk
          obtain ⟨a, ha, rfl⟩ := hk
          exact le_of_lt a.2
        _ ≤ ∑' k, μ (s k) := ENNReal.sum_le_tsum F'
    have htend : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ε) atTop (𝓝 ∞) := by
      have h := ENNReal.Tendsto.mul_const (f := atTop) (m := fun n : ℕ => (n : ℝ≥0∞))
        ENNReal.tendsto_nat_nhds_top (a := ∞) (b := ε) (Or.inl (by simp))
      simpa [hε] using h
    exact top_unique (le_of_tendsto htend (Eventually.of_forall hfin))
  have hB : μ (⋃ k, s k) ≤ μ B := measure_mono (Set.iUnion_subset hsub)
  exact top_unique (by rw [← htsum, ← hunion]; exact hB)

/-- A zero-infinity principle for a stationary random measure, reduced to a uniform bound on the
probability of having mass larger than `1 / (n + 1)` on an increasing exhaustion `W n` of the
space: almost surely, the measure is nonzero exactly when it gives `B` infinite mass. -/
private lemma ae_ne_zero_iff_measure_eq_top_of_bound
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace T] {W : ℕ → Set T}
    (hW_mono : Monotone W) (hW_cover : (⋃ n, W n) = Set.univ)
    {ξ : Ω → Measure T} (hξ : AEMeasurable ξ P) {B : Set T} (hB : MeasurableSet B)
    (hbound : ∀ n : ℕ, P {ω | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ξ ω (W n)} ≤ P {ω | ξ ω B = ∞}) :
    ∀ᵐ ω ∂P, (ξ ω ≠ 0 ↔ ξ ω B = ∞) := by
  let C : ℕ → Set Ω := fun n => {ω | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ξ ω (W n)}
  have hC_mono : Monotone C := by
    intro m n hmn ω hω
    simp only [C, Set.mem_ofPred_eq] at hω ⊢
    have hW : W m ⊆ W n := hW_mono hmn
    have hmeas_le : ξ ω (W m) ≤ ξ ω (W n) := measure_mono hW
    have hle_thr : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv' (by exact_mod_cast Nat.succ_le_succ hmn)
    exact lt_of_le_of_lt hle_thr (lt_of_lt_of_le hω hmeas_le)
  have hC_union : (⋃ n : ℕ, C n) = {ω | ξ ω ≠ 0} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      simp only [C, Set.mem_ofPred_eq] at hn
      intro h0
      have h0' : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < (0 : ℝ≥0∞) := by simp [h0] at hn
      exact (not_lt_of_ge bot_le) h0'
    · intro hne
      have hexN : ∃ N : ℕ, ξ ω (W N) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero_univ : ξ ω Set.univ = 0 := by
          apply le_antisymm _ bot_le
          calc
            ξ ω Set.univ = ξ ω (⋃ n, W n) := by rw [hW_cover]
            _ ≤ ∑' n, ξ ω (W n) := measure_iUnion_le _
            _ = 0 := by simp [hall]
        exact hne (Measure.measure_univ_eq_zero.mp hzero_univ)
      obtain ⟨N, hN⟩ := hexN
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hN
      let M : ℕ := max N k
      refine ⟨M, ?_⟩
      simp only [C, Set.mem_ofPred_eq]
      have hWM : W N ⊆ W M := hW_mono (le_max_left N k)
      have hmeas_le : ξ ω (W N) ≤ ξ ω (W M) := measure_mono hWM
      have hthr : ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := by
        refine ENNReal.inv_le_inv' ?_
        exact_mod_cast (show k ≤ M + 1 by omega)
      exact lt_of_le_of_lt hthr (lt_of_lt_of_le hk hmeas_le)
  have hS_null : NullMeasurableSet {ω | ξ ω B = ∞} P := by
    have hval : AEMeasurable (fun ω => ξ ω B) P :=
      (Measure.measurable_coe hB).comp_aemeasurable hξ
    exact hval.nullMeasurableSet_preimage (measurableSet_singleton ∞)
  have hbound' : ∀ n : ℕ, P (C n) ≤ P {ω | ξ ω B = ∞} := by
    intro n
    simpa [C] using hbound n
  have hle : P (⋃ n, C n) ≤ P {ω | ξ ω B = ∞} :=
    le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) hC_mono) (Eventually.of_forall hbound')
  have hT_le : P {ω | ξ ω ≠ 0} ≤ P {ω | ξ ω B = ∞} := by rwa [hC_union] at hle
  have hS_sub_T : {ω | ξ ω B = ∞} ⊆ {ω | ξ ω ≠ 0} := by
    intro ω hω h0
    change ξ ω B = ∞ at hω
    rw [h0] at hω
    simp at hω
  have hT_ne_top : P {ω | ξ ω ≠ 0} ≠ ∞ := measure_ne_top P _
  have hae : {ω | ξ ω B = ∞} =ᵐ[P] {ω | ξ ω ≠ 0} :=
    ae_eq_of_subset_of_measure_ge hS_sub_T hT_le hS_null hT_ne_top
  filter_upwards [eventuallyEqSet_iff.mp hae] with ω hω
  exact hω.symm

/-- Consecutive half-open windows moving to the right are pairwise disjoint. -/
private lemma pairwise_disjoint_right_windows
    {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T] (h : T) :
    Pairwise (Disjoint on fun k : ℕ => Set.Ico (k • h) (k • h + h)) := by
  intro k l hkl
  have hne : (k : ℤ) ≠ (l : ℤ) := by exact_mod_cast hkl
  have H := Set.pairwise_disjoint_Ico_add_zsmul (0 : T) h hne
  simpa [Function.onFun, add_zsmul] using H

/-- Consecutive half-open windows moving to the left are pairwise disjoint. -/
private lemma pairwise_disjoint_left_windows
    {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T] (h : T) :
    Pairwise (Disjoint on fun k : ℕ => Set.Ioc (-(k • h) - h) (-(k • h))) := by
  intro k l hkl
  have hne : -(k : ℤ) ≠ -(l : ℤ) := by
    intro heq
    apply hkl
    exact_mod_cast neg_inj.mp heq
  have H := Set.pairwise_disjoint_Ioc_add_zsmul (-h) h hne
  simpa [Function.onFun, add_zsmul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using H

/-- Stationarity and a family of translates of a test window give a lower bound for the probability
of infinite mass, provided the translated windows are pairwise disjoint subsets of the target. -/
private lemma measure_threshold_le_measure_eq_top_of_stationary
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace T] [AddGroup T] {ξ : Ω → Measure T}
    (hξ : IsTranslationStationary ξ P) (hadd : ∀ r : T, Measurable (r + ·))
    {V W B : Set T} {s : ℕ → Set T} {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hs : ∀ k, MeasurableSet (s k))
    (hdisj : Pairwise (Disjoint on s)) (hsub : ∀ k, s k ⊆ B)
    (hpre : ∀ k, ∃ r : T, (r + ·) ⁻¹' s k = V)
    (hVW : ∃ r : T, (r + ·) ⁻¹' V = W) :
    P {ω | ε < ξ ω W} ≤ P {ω | ξ ω B = ∞} := by
  let A : ℕ → Set Ω := fun k => {ω | ε < ξ ω (s k)}
  have hξmeas : AEMeasurable ξ P := (hξ 0).aemeasurable_snd
  have hA : ∀ k, NullMeasurableSet (A k) P := by
    intro k
    exact hξmeas.nullMeasurableSet_preimage
      (measurableSet_lt measurable_const (Measure.measurable_coe (hs k)))
  have hV : MeasurableSet V := by
    obtain ⟨r, hr⟩ := hpre 0
    rw [← hr]
    exact (hs 0).preimage (hadd r)
  have hmeasure_aux {U : Set T} (hU : MeasurableSet U) (k : ℕ)
      (r : T) (hr : (r + ·) ⁻¹' s k = U) :
      P {ω | ε < ξ ω (s k)} = P {ω | ε < ξ ω U} := by
    have hset : MeasurableSet {μ : Measure T | ε < μ (s k)} :=
      measurableSet_lt measurable_const (Measure.measurable_coe (hs k))
    have heq := (hξ r).measure_mem_eq hset
    simpa only [Set.preimage_ofPred_eq, Function.comp_apply,
      Measure.map_apply (hadd r) (hs k), hr] using heq.symm
  have hmeasure : ∀ k, P (A k) = P {ω | ε < ξ ω W} := by
    intro k
    obtain ⟨r, hr⟩ := hpre k
    obtain ⟨q, hq⟩ := hVW
    calc
      P (A k) = P {ω | ε < ξ ω V} := hmeasure_aux hV k r hr
      _ = P {ω | ε < ξ ω W} := by
        have hset : MeasurableSet {μ : Measure T | ε < μ V} :=
          measurableSet_lt measurable_const (Measure.measurable_coe hV)
        have heq := (hξ q).measure_mem_eq hset
        simpa only [Set.preimage_ofPred_eq, Function.comp_apply,
          Measure.map_apply (hadd q) hV, hq] using heq.symm
  have hlimsup : Filter.limsup A atTop ⊆ {ω | ξ ω B = ∞} := by
    intro ω hω
    rw [Filter.mem_limsup_iff_frequently_mem] at hω
    exact measure_eq_top_of_frequently_lt_of_pairwise_disjoint_subset
      hs hdisj hsub hε hω
  calc
    P {ω | ε < ξ ω W} ≤ P (Filter.limsup A atTop) :=
      measure_le_measure_limsup_of_forall_measure_eq hA hmeasure
    _ ≤ P {ω | ξ ω B = ∞} := measure_mono hlimsup

/-- The positive half-line zero-infinity law in an Archimedean ordered additive group, with the
needed measurability of translations and intervals made explicit. -/
private lemma ae_ne_zero_iff_apply_Ici_zero_of_stationary
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace T] [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Archimedean T]
    {ξ : Ω → Measure T} (hξ : IsTranslationStationary ξ P)
    (hadd : ∀ r : T, Measurable (r + ·))
    (hIco : ∀ a b : T, MeasurableSet (Set.Ico a b)) (hIci : MeasurableSet (Set.Ici (0 : T)))
    (u : T) (hu : 0 < u) :
    ∀ᵐ ω ∂P, ξ ω ≠ 0 ↔ ξ ω (Set.Ici 0) = ∞ := by
  let a : ℕ → T := fun n => (n + 1) • u
  let W : ℕ → Set T := fun n => Set.Ico (-a n) (a n)
  have ha_mono : Monotone a := by
    intro k l hkl
    exact nsmul_le_nsmul le_rfl hu.le (Nat.add_le_add_right hkl 1)
  have hW_mono : Monotone W := by
    intro k l hkl
    exact Set.Ico_subset_Ico (neg_le_neg (ha_mono hkl)) (ha_mono hkl)
  have hW_cover : (⋃ n, W n) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn⟩ := Archimedean.arch |x| hu
    have hstep : n • u < (n + 1) • u := by
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right _ hu
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ⟨(neg_le_neg hstep.le).trans (neg_le_of_abs_le hn),
      (le_abs_self x).trans_lt (hn.trans_lt hstep)⟩
  apply ae_ne_zero_iff_measure_eq_top_of_bound hW_mono hW_cover
    (hξ 0).aemeasurable_snd hIci
  intro n
  let h : T := a n + a n
  let s : ℕ → Set T := fun k => Set.Ico (k • h) (k • h + h)
  have hpre : ∀ k, ∃ r : T, (r + ·) ⁻¹' s k = Set.Ico 0 h := by
    intro k
    refine ⟨k • h, ?_⟩
    simp [s]
  have hVW : ∃ r : T, (r + ·) ⁻¹' Set.Ico 0 h = W n := by
    refine ⟨a n, ?_⟩
    rw [Set.preimage_const_add_Ico]
    congr 1
    · simp
    · dsimp [h]
      abel
  have ha0 : 0 ≤ a n := nsmul_nonneg hu.le _
  have hh : 0 ≤ h := add_nonneg ha0 ha0
  exact measure_threshold_le_measure_eq_top_of_stationary hξ hadd (by simp)
    (fun k => hIco _ _) (pairwise_disjoint_right_windows h)
    (fun k => Set.Ico_subset_Ici_self.trans (Set.Ici_subset_Ici.2 (nsmul_nonneg hh k)))
    hpre hVW

/-- The negative half-line zero-infinity law in an Archimedean ordered additive group, with the
needed measurability of translations and intervals made explicit. -/
private lemma ae_ne_zero_iff_apply_Iic_zero_of_stationary
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace T] [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Archimedean T]
    {ξ : Ω → Measure T} (hξ : IsTranslationStationary ξ P)
    (hadd : ∀ r : T, Measurable (r + ·))
    (hIoc : ∀ a b : T, MeasurableSet (Set.Ioc a b)) (hIic : MeasurableSet (Set.Iic (0 : T)))
    (u : T) (hu : 0 < u) :
    ∀ᵐ ω ∂P, ξ ω ≠ 0 ↔ ξ ω (Set.Iic 0) = ∞ := by
  let a : ℕ → T := fun n => (n + 1) • u
  let W : ℕ → Set T := fun n => Set.Ioc (-a n) (a n)
  have ha_mono : Monotone a := by
    intro k l hkl
    exact nsmul_le_nsmul le_rfl hu.le (Nat.add_le_add_right hkl 1)
  have hW_mono : Monotone W := by
    intro k l hkl
    exact Set.Ioc_subset_Ioc (neg_le_neg (ha_mono hkl)) (ha_mono hkl)
  have hW_cover : (⋃ n, W n) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn⟩ := Archimedean.arch |x| hu
    have hstep : n • u < (n + 1) • u := by
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right _ hu
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ⟨(neg_lt_neg hstep).trans_le (neg_le_of_abs_le hn),
      (le_abs_self x).trans (hn.trans hstep.le)⟩
  apply ae_ne_zero_iff_measure_eq_top_of_bound hW_mono hW_cover
    (hξ 0).aemeasurable_snd hIic
  intro n
  let h : T := a n + a n
  let s : ℕ → Set T := fun k => Set.Ioc (-(k • h) - h) (-(k • h))
  have hpre : ∀ k, ∃ r : T, (r + ·) ⁻¹' s k = Set.Ioc (-h) 0 := by
    intro k
    refine ⟨-(k • h), ?_⟩
    rw [Set.preimage_const_add_Ioc]
    congr 1 <;> abel
  have hVW : ∃ r : T, (r + ·) ⁻¹' Set.Ioc (-h) 0 = W n := by
    refine ⟨-a n, ?_⟩
    rw [Set.preimage_const_add_Ioc]
    congr 1
    · dsimp [h]
      abel
    · simp
  have ha0 : 0 ≤ a n := nsmul_nonneg hu.le _
  have hh : 0 ≤ h := add_nonneg ha0 ha0
  exact measure_threshold_le_measure_eq_top_of_stationary hξ hadd (by simp)
    (fun k => hIoc _ _) (pairwise_disjoint_left_windows h)
    (fun k => Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.2 (neg_nonpos.2 (nsmul_nonneg hh k))))
    hpre hVW

/-- The upward zero-unboundedness law in an Archimedean ordered additive group. -/
private lemma ae_nonempty_iff_not_bddAbove_of_stationary
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [TopologicalSpace T] [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    [Archimedean T] [OrderClosedTopology T] [SeparatelyContinuousAdd T] {φ : Ω → Set T}
    (hφ : IsStationaryRandomClosedSet φ P) (u : T) (hu : 0 < u) :
    ∀ᵐ ω ∂P, (φ ω).Nonempty ↔ ¬ BddAbove (φ ω) := by
  let a : ℕ → T := fun n => (n + 1) • u
  let W : ℕ → Set T := fun n => Set.Ioo (-a n) (a n)
  let C : ℕ → Set Ω := fun n => {ω | (φ ω ∩ W n).Nonempty}
  let S : Set Ω := {ω | ¬ BddAbove (φ ω)}
  have ha_mono : Monotone a := by
    intro k l hkl
    exact nsmul_le_nsmul le_rfl hu.le (Nat.add_le_add_right hkl 1)
  have hW_mono : Monotone W := by
    intro k l hkl
    exact Set.Ioo_subset_Ioo (neg_le_neg (ha_mono hkl)) (ha_mono hkl)
  have hW_cover : (⋃ n, W n) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn⟩ := Archimedean.arch |x| hu
    have hstep : n • u < (n + 1) • u := by
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right _ hu
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ⟨(neg_lt_neg hstep).trans_le (neg_le_of_abs_le hn),
      (le_abs_self x).trans_lt (hn.trans_lt hstep)⟩
  have hC_mono : Monotone C := by
    intro k l hkl ω hω
    exact hω.mono (Set.inter_subset_inter_right _ (hW_mono hkl))
  have hC_union : (⋃ n, C n) = {ω | (φ ω).Nonempty} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n, x, hxφ, hxW⟩ := Set.mem_iUnion.1 hω
      exact ⟨x, hxφ⟩
    · rintro ⟨x, hxφ⟩
      have hx : x ∈ ⋃ n, W n := by rw [hW_cover]; trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨n, x, hxφ, hn⟩
  have hS_eq : S = ⋂ n, {ω | (φ ω ∩ Set.Ioi (a n)).Nonempty} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hω n
      obtain ⟨y, hyφ, hy⟩ := not_bddAbove_iff.1 hω (a n)
      exact ⟨y, hyφ, hy⟩
    · intro hω
      rw [not_bddAbove_iff]
      intro x
      obtain ⟨n, hn⟩ := Archimedean.arch x hu
      have hstep : n • u < (n + 1) • u := by
        rw [add_nsmul, one_nsmul]
        exact lt_add_of_pos_right _ hu
      obtain ⟨y, hyφ, hy⟩ := hω n
      exact ⟨y, hyφ, (hn.trans hstep.le).trans_lt hy⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iInter fun n => hφ.measurableSet_hit _ isOpen_Ioi
  have hbound : ∀ n, P (C n) ≤ P S := by
    intro n
    let h : T := a n + a n
    let s : ℕ → Set T := fun k => (k • h + ·) '' W n
    let A : ℕ → Set Ω := fun k => {ω | (φ ω ∩ s k).Nonempty}
    have hs_eq : ∀ k, s k = Set.Ioo (k • h - a n) (k • h + a n) := by
      intro k
      simp only [s, W, Set.image_const_add_Ioo]
      congr 1
      all_goals abel
    have hA : ∀ k, MeasurableSet (A k) := by
      intro k
      change MeasurableSet {ω | (φ ω ∩ s k).Nonempty}
      rw [hs_eq]
      exact hφ.measurableSet_hit _ isOpen_Ioo
    have hmeasure : ∀ k, P (A k) = P (C n) := by
      intro k
      simpa only [A, C, s, Finset.mem_singleton, forall_eq] using
        hφ.measure_hit_translate (k • h) {W n} (by intro U hU; rw [Finset.mem_singleton] at hU; subst U; exact isOpen_Ioo)
    have hlimsup : Filter.limsup A atTop ⊆ S := by
      intro ω hω
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
      change ¬ BddAbove (φ ω)
      rw [not_bddAbove_iff]
      intro x
      have hh : 0 < h := add_pos (nsmul_pos hu (Nat.succ_ne_zero n)) (nsmul_pos hu (Nat.succ_ne_zero n))
      obtain ⟨N, hN⟩ := Archimedean.arch (x + a n) hh
      have hstep : N • h < (N + 1) • h := by
        rw [add_nsmul, one_nsmul]
        exact lt_add_of_pos_right _ hh
      obtain ⟨k, hk, y, hyφ, hy⟩ := hω (N + 1)
      refine ⟨y, hyφ, ?_⟩
      rw [hs_eq] at hy
      have hNk : (N + 1) • h ≤ k • h := nsmul_le_nsmul le_rfl hh.le hk
      have hx : x < (N + 1) • h - a n := lt_sub_iff_add_lt.2 (hN.trans_lt hstep)
      exact (hx.trans_le (sub_le_sub_right hNk _)).trans hy.1
    exact (measure_le_measure_limsup_of_forall_measure_eq
      (fun k => (hA k).nullMeasurableSet) hmeasure).trans (measure_mono hlimsup)
  have hle : P (⋃ n, C n) ≤ P S :=
    le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) hC_mono) (Eventually.of_forall hbound)
  have hT_le : P {ω | (φ ω).Nonempty} ≤ P S := by rwa [hC_union] at hle
  have hS_sub : S ⊆ {ω | (φ ω).Nonempty} := fun _ hω => nonempty_of_not_bddAbove hω
  have hae : S =ᵐ[P] {ω | (φ ω).Nonempty} :=
    ae_eq_of_subset_of_measure_ge hS_sub hT_le hS_meas.nullMeasurableSet (measure_ne_top P _)
  filter_upwards [eventuallyEqSet_iff.mp hae] with ω hω
  exact hω.symm

/-- The downward zero-unboundedness law in an Archimedean ordered additive group. -/
private lemma ae_nonempty_iff_not_bddBelow_of_stationary
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [TopologicalSpace T] [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    [Archimedean T] [OrderClosedTopology T] [SeparatelyContinuousAdd T] {φ : Ω → Set T}
    (hφ : IsStationaryRandomClosedSet φ P) (u : T) (hu : 0 < u) :
    ∀ᵐ ω ∂P, (φ ω).Nonempty ↔ ¬ BddBelow (φ ω) := by
  exact ae_nonempty_iff_not_bddAbove_of_stationary (T := OrderDual T) hφ (-u)
    (show -u < (0 : T) from neg_lt_zero.2 hu)

/-- [kallenberg2021], Lemma 30.9 (i), on `ℝ`: almost surely, a stationary random measure is not `0`
iff its mass on `[0, ∞)` is infinite, and iff its mass on `(-∞, 0]` is infinite. -/
theorem ae_ne_zero_iff_apply_half_line_eq_top_real
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → Measure ℝ} (hξ : IsTranslationStationary ξ P) :
    ∀ᵐ ω ∂P, (ξ ω ≠ 0 ↔ ξ ω (Set.Ici 0) = ∞) ∧ (ξ ω ≠ 0 ↔ ξ ω (Set.Iic 0) = ∞) := by
  have hpos := ae_ne_zero_iff_apply_Ici_zero_of_stationary hξ
    (fun r => measurable_const_add r) (fun _ _ => measurableSet_Ico) measurableSet_Ici 1 zero_lt_one
  have hneg := ae_ne_zero_iff_apply_Iic_zero_of_stationary hξ
    (fun r => measurable_const_add r) (fun _ _ => measurableSet_Ioc) measurableSet_Iic 1 zero_lt_one
  filter_upwards [hpos, hneg] with ω hωpos hωneg
  exact ⟨hωpos, hωneg⟩

/-- [kallenberg2021], Lemma 30.9 (i), on `ℤ`: almost surely, a stationary random measure is not `0`
iff its mass on `ℤ₊` is infinite, and iff its mass on `ℤ₋` is infinite. -/
theorem ae_ne_zero_iff_apply_half_line_eq_top_int
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → Measure ℤ} (hξ : IsTranslationStationary ξ P) :
    ∀ᵐ ω ∂P, (ξ ω ≠ 0 ↔ ξ ω (Set.Ici 0) = ∞) ∧ (ξ ω ≠ 0 ↔ ξ ω (Set.Iic 0) = ∞) := by
  have hpos := ae_ne_zero_iff_apply_Ici_zero_of_stationary hξ
    (fun r => measurable_const_add r) (fun _ _ => measurableSet_Ico) measurableSet_Ici 1 zero_lt_one
  have hneg := ae_ne_zero_iff_apply_Iic_zero_of_stationary hξ
    (fun r => measurable_const_add r) (fun _ _ => measurableSet_Ioc) measurableSet_Iic 1 zero_lt_one
  filter_upwards [hpos, hneg] with ω hωpos hωneg
  exact ⟨hωpos, hωneg⟩

/-- [kallenberg2021], Lemma 30.9 (ii), on `ℝ`: almost surely, a stationary random closed set is not
empty iff it is unbounded above, and iff it is unbounded below. -/
theorem ae_nonempty_iff_not_bddAbove_and_not_bddBelow_real
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {φ : Ω → Set ℝ} (hφ : IsStationaryRandomClosedSet φ P) :
    ∀ᵐ ω ∂P, ((φ ω).Nonempty ↔ ¬ BddAbove (φ ω)) ∧ ((φ ω).Nonempty ↔ ¬ BddBelow (φ ω)) := by
  have hup := ae_nonempty_iff_not_bddAbove_of_stationary hφ 1 zero_lt_one
  have hdown := ae_nonempty_iff_not_bddBelow_of_stationary hφ 1 zero_lt_one
  filter_upwards [hup, hdown] with ω hωup hωdown
  exact ⟨hωup, hωdown⟩

/-- [kallenberg2021], Lemma 30.9 (ii), on `ℤ`: almost surely, a stationary random set is not empty
iff it is unbounded above, and iff it is unbounded below. -/
theorem ae_nonempty_iff_not_bddAbove_and_not_bddBelow_int
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {φ : Ω → Set ℤ} (hφ : IsStationaryRandomClosedSet φ P) :
    ∀ᵐ ω ∂P, ((φ ω).Nonempty ↔ ¬ BddAbove (φ ω)) ∧ ((φ ω).Nonempty ↔ ¬ BddBelow (φ ω)) := by
  have hup := ae_nonempty_iff_not_bddAbove_of_stationary hφ 1 zero_lt_one
  have hdown := ae_nonempty_iff_not_bddBelow_of_stationary hφ 1 zero_lt_one
  filter_upwards [hup, hdown] with ω hωup hωdown
  exact ⟨hωup, hωdown⟩

end Kallenberg.Internal.PalmMeasures
