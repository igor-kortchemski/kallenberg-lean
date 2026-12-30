/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.SequenceStopping
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FilteredSymmetryChecks

/-! # Auxiliary results: Predictable sampling

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.PredictableSampling`.

The finite case is proved by a downward induction on the time `t`, in
`measure_sample_eq_measure_pattern`: on an event of `𝓕 t`, the terms sampled at distinct optional
times `≥ t` have the joint law of the terms at any distinct fixed places `≥ t`. The infinite case
follows by truncation of the times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

section PredictableSampling

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] {𝓕 : Filtration ℕ m}

/-- The level sets of an optional time with values in `ℕ` are measurable at their level. -/
private lemma measurableSet_eq_of_isStoppingTime {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ)) (i : ℕ) :
    MeasurableSet[𝓕 i] {ω | τ ω = i} := by
  have h := hτ.measurableSet_eq i
  have : {ω | (τ ω : WithTop ℕ) = ((i : ℕ) : WithTop ℕ)} = {ω | τ ω = i} := Set.ext fun ω ↦ Nat.cast_inj
  exact this ▸ h

/-- A finite sequence sampled at a random place with measurable level sets is measurable. -/
private lemma measurable_sample {N : ℕ} {ξ : Fin N → Ω → S} (hξ : ∀ i, Measurable (ξ i)) {τ : Ω → Fin N}
    (hτ : ∀ i, MeasurableSet {ω | τ ω = i}) : Measurable fun ω ↦ ξ (τ ω) ω := by
  intro B hB
  have : (fun ω ↦ ξ (τ ω) ω) ⁻¹' B = ⋃ i, {ω | τ ω = i} ∩ ξ i ⁻¹' B := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun i ↦ (hτ i).inter (hξ i hB)

/-- On an event of `𝓕 t`, the terms of an `𝓕`-exchangeable finite sequence at distinct places `≥ t`
have a joint law that does not depend on the places. -/
private lemma measure_pattern_eq_measure_pattern {N : ℕ} {ξ : Fin N → Ω → S} (hξ : IsFiltrationExchangeableFin 𝓕 ξ P) {κ : Type*}
    {B : κ → Set S} (hB : ∀ k, MeasurableSet (B k)) {t : ℕ} {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) (K : Finset κ) {p q : κ → Fin N}
    (hp : Set.InjOn p K) (hpt : ∀ k ∈ K, t ≤ (p k : ℕ)) (hq : Set.InjOn q K) (hqt : ∀ k ∈ K, t ≤ (q k : ℕ)) :
    P {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (p k) ω ∈ B k} = P {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (q k) ω ∈ B k} := by
  have hm (i : Fin N) : Measurable (ξ i) := (hξ.measurable i).mono (𝓕.le _) le_rfl
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun k : K ↦ (⟨q k, hqt k k.2⟩ : {i : Fin N // t ≤ (i : ℕ)})) (fun k : K ↦ ⟨p k, hpt k k.2⟩)
    (fun a b hab ↦ Subtype.ext (hq a.2 b.2 (congrArg Subtype.val hab)))
    (fun a b hab ↦ Subtype.ext (hp a.2 b.2 (congrArg Subtype.val hab)))
  have hσ' (k : κ) (hk : k ∈ K) : σ ⟨q k, hqt k hk⟩ = ⟨p k, hpt k hk⟩ := hσ ⟨k, hk⟩
  have hC : MeasurableSet {x :{i : Fin N // t ≤ (i : ℕ)} → S | ∀ k : K, x ⟨q k, hqt k k.2⟩ ∈ B k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurable_pi_apply _ (hB k)
  have h := (isExchangeable_iff_forall_perm.1 (hξ.isExchangeableGiven t A hA) σ).measure_mem_eq hC
  rw [Measure.restrict_apply' (𝓕.le t _ hA), Measure.restrict_apply' (𝓕.le t _ hA)] at h
  convert h using 2
  · ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Subtype.forall]
    rw [and_comm]
    exact and_congr_left fun _ ↦ forall₂_congr fun k hk ↦ by rw [hσ' k hk]
  · ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Subtype.forall]
    exact and_comm

/-- The measure of an event on which the times are distinct and `≥ t` is the sum of the measures of
its parts: all times are `> t`, or one of them is `t`. -/
private lemma measure_eq_add_sum_of_injOn {N : ℕ} {κ : Type*} {τ : κ → Ω → Fin N} (hτ : ∀ k i, MeasurableSet {ω | τ k ω = i})
    (t : Fin N) (K : Finset κ) {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, ω ∈ E → Set.InjOn (fun k ↦ τ k ω) K ∧ ∀ k ∈ K, t ≤ τ k ω) :
    P E = P {ω | ω ∈ E ∧ ∀ k ∈ K, t < τ k ω} + ∑ k ∈ K, P {ω | ω ∈ E ∧ τ k ω = t} := by
  have hgt (k : κ) : MeasurableSet {ω | t < τ k ω} := by
    have : {ω | t < τ k ω} = ⋃ (i : Fin N) (_ : t < i), {ω | τ k ω = i} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hτ k i
  have hG : MeasurableSet {ω | ∀ k ∈ K, t < τ k ω} := by
    have : {ω | ∀ k ∈ K, t < τ k ω} = ⋂ k ∈ K, {ω | t < τ k ω} := by
      ext ω
      simp
    rw [this]
    exact Finset.measurableSet_biInter K fun k _ ↦ hgt k
  rw [← measure_inter_add_sdiff E hG, ← measure_biUnion_finset₀]
  · congr 1
    refine measure_congr ?_
    filter_upwards [h] with ω hω
    refine propext ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨k, hk, hkt⟩ : ∃ k ∈ K, ¬ t < τ k ω := by simpa using h2
      exact Set.mem_iUnion₂.2 ⟨k, hk, h1, le_antisymm (not_lt.1 hkt) ((hω h1).2 k hk)⟩
    · obtain ⟨k, hk, h1, h2⟩ := Set.mem_iUnion₂.1 h1
      exact ⟨h1, fun h3 ↦ (h3 k hk).ne' h2⟩
  · intro j hj k hk hjk
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro ω hω hcon
    obtain ⟨⟨h1, h2⟩, _, h3⟩ := hω
    exact hjk ((hcon h1).1 hj hk (h2.trans h3.symm))
  · exact fun k _ ↦ (hE.inter (hτ k t)).nullMeasurableSet

/-- Step for [kallenberg2021], Theorem 27.7, for finite sequences: on an event `A` of `𝓕 t`, if the
optional times `τ k`, for `k` in the finite set `K`, are almost surely distinct and `≥ t`, then the
terms sampled at these times have the joint law of the terms at any distinct fixed places `p k ≥ t`.
-/
theorem measure_sample_eq_measure_pattern {N : ℕ} {ξ : Fin N → Ω → S} (hξ : IsFiltrationExchangeableFin 𝓕 ξ P) {κ : Type*}
    {τ : κ → Ω → Fin N} (hτ : ∀ k, IsStoppingTime 𝓕 fun ω ↦ ((τ k ω : ℕ) : WithTop ℕ)) {B : κ → Set S} (hB : ∀ k, MeasurableSet (B k))
    {t : ℕ} (ht : t ≤ N) (K : Finset κ) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A)
    (h : ∀ᵐ ω ∂P, ω ∈ A → Set.InjOn (fun k ↦ τ k ω) K ∧ ∀ k ∈ K, t ≤ (τ k ω : ℕ))
    {p : κ → Fin N} (hp : Set.InjOn p K) (hpt : ∀ k ∈ K, t ≤ (p k : ℕ)) :
    P {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (τ k ω) ω ∈ B k} = P {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (p k) ω ∈ B k} := by
  classical
  have heq (k : κ) (i : Fin N) : MeasurableSet[𝓕 i] {ω | τ k ω = i} := by
    simpa only [Fin.val_inj] using measurableSet_eq_of_isStoppingTime (hτ k) (i : ℕ)
  have heq' (k : κ) (i : Fin N) : MeasurableSet {ω | τ k ω = i} := 𝓕.le _ _ (heq k i)
  have hm (i : Fin N) : Measurable (ξ i) := (hξ.measurable i).mono (𝓕.le _) le_rfl
  have hms (k : κ) : Measurable fun ω ↦ ξ (τ k ω) ω := measurable_sample hm (heq' k)
  induction ht using Nat.decreasingInduction generalizing K A p with
  | self =>
    obtain rfl : K = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ absurd (hpt k hk) (not_le.2 (p k).2)
    simp
  | of_succ t htN ih =>
    have hA' : MeasurableSet A := 𝓕.le _ _ hA
    have htN' : t < N := htN
    set s : Fin N := ⟨t, htN'⟩ with hs
    have hle (i : Fin N) : s ≤ i ↔ t ≤ (i : ℕ) := Iff.rfl
    have hlt (i : Fin N) : s < i ↔ t + 1 ≤ (i : ℕ) := Iff.rfl
    rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
    · simp
    have : Nonempty (Fin N) := ⟨s⟩
    -- An injective pattern with places `> t` exists as soon as there is enough room.
    have hroom (L : Finset κ) (hL : L.card ≤ (Finset.Ioi s).card) :
        ∃ q : κ → Fin N, Set.InjOn q L ∧ ∀ k ∈ L, t + 1 ≤ (q k : ℕ) := by
      obtain ⟨q, hq, hqi⟩ := L.finite_toSet.exists_injOn_of_encard_le (t := (Finset.Ioi s : Set (Fin N)))
        (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hL)
      exact ⟨q, hqi, fun k hk ↦ (hlt _).1 (Finset.mem_Ioi.1 (Finset.mem_coe.1 (hq hk)))⟩
    have hcard : K.card ≤ (Finset.Ioi s).card + 1 := by
      have h1 := Finset.card_le_card_of_injOn (t := Finset.Ici s) p (fun k hk ↦ Finset.mem_coe.2 (Finset.mem_Ici.2 (hpt k hk))) hp
      rwa [← Finset.Ioi_insert, Finset.card_insert_of_notMem (by simp)] at h1
    have hmL : MeasurableSet {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (τ k ω) ω ∈ B k} := by
      have : {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (τ k ω) ω ∈ B k} = A ∩ ⋂ k ∈ K, (fun ω ↦ ξ (τ k ω) ω) ⁻¹' B k := by
        ext ω
        simp
      rw [this]
      exact hA'.inter (Finset.measurableSet_biInter K fun k _ ↦ hms k (hB k))
    have hmR : MeasurableSet {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (p k) ω ∈ B k} := by
      have : {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (p k) ω ∈ B k} = A ∩ ⋂ k ∈ K, ξ (p k) ⁻¹' B k := by
        ext ω
        simp
      rw [this]
      exact hA'.inter (Finset.measurableSet_biInter K fun k _ ↦ hm (p k) (hB k))
    rw [measure_eq_add_sum_of_injOn heq' s K hmL (h.mono fun ω hω hωA ↦ hω hωA.1),
      measure_eq_add_sum_of_injOn heq' s K hmR (h.mono fun ω hω hωA ↦ hω hωA.1)]
    congr 1
    · -- All the times are `> t`.
      have hG : MeasurableSet[𝓕 t] {ω | ω ∈ A ∧ ∀ k ∈ K, s < τ k ω} := by
        have : {ω | ω ∈ A ∧ ∀ k ∈ K, s < τ k ω} = A ∩ ⋂ k ∈ K, {ω | ((τ k ω : ℕ) : WithTop ℕ) ≤ (t : ℕ)}ᶜ := by
          ext ω
          simp [Fin.lt_def, hs]
        rw [this]
        exact MeasurableSet.inter hA (Finset.measurableSet_biInter K fun k _ ↦ ((hτ k).measurableSet_le t).compl)
      have hae : ∀ᵐ ω ∂P, ω ∈ {ω | ω ∈ A ∧ ∀ k ∈ K, s < τ k ω} →
          Set.InjOn (fun k ↦ τ k ω) K ∧ ∀ k ∈ K, t + 1 ≤ (τ k ω : ℕ) :=
        h.mono fun ω hω hωA ↦ ⟨(hω hωA.1).1, hωA.2⟩
      have hcomm (f : κ → Ω → Fin N) : {ω | ω ∈ {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (f k ω) ω ∈ B k} ∧ ∀ k ∈ K, s < τ k ω} =
          {ω | ω ∈ {ω | ω ∈ A ∧ ∀ k ∈ K, s < τ k ω} ∧ ∀ k ∈ K, ξ (f k ω) ω ∈ B k} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        tauto
      rw [hcomm τ, hcomm fun k _ ↦ p k]
      by_cases hK : K.card ≤ (Finset.Ioi s).card
      · obtain ⟨q, hq, hqt⟩ := hroom K hK
        rw [ih K (𝓕.mono t.le_succ _ hG) hae hq hqt]
        exact measure_pattern_eq_measure_pattern hξ hB hG K hq (fun k hk ↦ t.le_succ.trans (hqt k hk)) hp hpt
      · have h0 : P {ω | ω ∈ A ∧ ∀ k ∈ K, s < τ k ω} = 0 := by
          have hnull := ae_iff.1 hae
          refine measure_mono_null ?_ hnull
          intro ω hω hcon
          refine hK ?_
          exact Finset.card_le_card_of_injOn (fun k ↦ τ k ω)
            (fun k hk ↦ Finset.mem_coe.2 (Finset.mem_Ioi.2 (hω.2 k hk))) (hcon hω).1
        rw [measure_mono_null (fun ω hω ↦ hω.1) h0, measure_mono_null (fun ω hω ↦ hω.1) h0]
    · -- The time `τ k` is `t`.
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcard' : (K.erase k).card ≤ (Finset.Ioi s).card := by
        rw [Finset.card_erase_of_mem hk]
        lia
      obtain ⟨q, hq, hqt⟩ := hroom _ hcard'
      have hAk : MeasurableSet[𝓕 t] {ω | ω ∈ A ∧ τ k ω = s} := MeasurableSet.inter hA (heq k s)
      have hAk' : MeasurableSet[𝓕 (t + 1)] {ω | ω ∈ {ω | ω ∈ A ∧ τ k ω = s} ∧ ξ s ω ∈ B k} :=
        MeasurableSet.inter (𝓕.mono t.le_succ _ hAk) (hξ.measurable s (hB k))
      have hae : ∀ᵐ ω ∂P, ω ∈ {ω | ω ∈ {ω | ω ∈ A ∧ τ k ω = s} ∧ ξ s ω ∈ B k} →
          Set.InjOn (fun k ↦ τ k ω) (K.erase k) ∧ ∀ j ∈ K.erase k, t + 1 ≤ (τ j ω : ℕ) := by
        refine h.mono fun ω hω hωA ↦ ?_
        obtain ⟨⟨h1, h2⟩, _⟩ := hωA
        obtain ⟨h3, h4⟩ := hω h1
        refine ⟨h3.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), fun j hj ↦ ?_⟩
        obtain ⟨hjk, hj⟩ := Finset.mem_erase.1 hj
        refine (hlt _).1 (lt_of_le_of_ne (h4 j hj) fun hsj ↦ hjk (h3 hj hk ?_))
        exact hsj.symm.trans h2.symm
      have key := ih (K.erase k) hAk' hae hq hqt
      have hq' : Set.InjOn (Function.update q k s) K := by
        intro a ha b hb hab
        by_cases hak : a = k <;> by_cases hbk : b = k
        · rw [hak, hbk]
        · rw [hak, Function.update_self, Function.update_of_ne hbk] at hab
          exact absurd ((hlt _).2 (hqt b (Finset.mem_erase.2 ⟨hbk, hb⟩))) (by rw [← hab]; exact lt_irrefl _)
        · rw [hbk, Function.update_self, Function.update_of_ne hak] at hab
          exact absurd ((hlt _).2 (hqt a (Finset.mem_erase.2 ⟨hak, ha⟩))) (by rw [hab]; exact lt_irrefl _)
        · rw [Function.update_of_ne hak, Function.update_of_ne hbk] at hab
          exact hq (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hak, ha⟩)) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hbk, hb⟩)) hab
      have hqt' (j : κ) (hj : j ∈ K) : t ≤ (Function.update q k s j : ℕ) := by
        by_cases hjk : j = k
        · rw [hjk, Function.update_self]
        · rw [Function.update_of_ne hjk]
          exact t.le_succ.trans (hqt j (Finset.mem_erase.2 ⟨hjk, hj⟩))
      have hpat := measure_pattern_eq_measure_pattern hξ hB hAk K hq' hqt' hp hpt
      calc P {ω | ω ∈ {ω | ω ∈ A ∧ ∀ k ∈ K, ξ (τ k ω) ω ∈ B k} ∧ τ k ω = s}
          = P {ω | ω ∈ {ω | ω ∈ {ω | ω ∈ A ∧ τ k ω = s} ∧ ξ s ω ∈ B k} ∧ ∀ j ∈ K.erase k, ξ (τ j ω) ω ∈ B j} := by
            congr 1
            ext ω
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              exact ⟨⟨⟨h1, h3⟩, h3 ▸ h2 k hk⟩, fun j hj ↦ h2 j (Finset.mem_of_mem_erase hj)⟩
            · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
              refine ⟨⟨h1, fun j hj ↦ ?_⟩, h3⟩
              by_cases hjk : j = k
              · rw [hjk, h3]
                exact h4
              · exact h2 j (Finset.mem_erase.2 ⟨hjk, hj⟩)
        _ = _ := key
        _ = P {ω | ω ∈ {ω | ω ∈ A ∧ τ k ω = s} ∧ ∀ j ∈ K, ξ (Function.update q k s j) ω ∈ B j} := by
            congr 1
            ext ω
            constructor
            · rintro ⟨⟨h1, h4⟩, h2⟩
              refine ⟨h1, fun j hj ↦ ?_⟩
              by_cases hjk : j = k
              · rw [hjk, Function.update_self]
                exact h4
              · rw [Function.update_of_ne hjk]
                exact h2 j (Finset.mem_erase.2 ⟨hjk, hj⟩)
            · rintro ⟨h1, h2⟩
              refine ⟨⟨h1, ?_⟩, fun j hj ↦ ?_⟩
              · simpa only [Function.update_self] using h2 k hk
              · simpa only [Function.update_of_ne (Finset.ne_of_mem_erase hj)] using h2 j (Finset.mem_of_mem_erase hj)
        _ = _ := hpat
        _ = _ := by
            congr 1
            ext ω
            simp only [Set.mem_ofPred_eq]
            tauto

variable [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 27.7, for finite sequences `ξ_1, …, ξ_N`: the times have their values
in `{1, …, N}`, that is, in `Fin N` after the subtraction of `1`. Since they are distinct, `n ≤ N`.
-/
theorem identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin {N : ℕ} {ξ : Fin N → Ω → S}
    (hξ : IsFiltrationExchangeableFin 𝓕 ξ P) {n : ℕ} {τ : Fin n → Ω → Fin N}
    (hτ : ∀ k, IsStoppingTime 𝓕 fun ω ↦ ((τ k ω : ℕ) : WithTop ℕ)) (hdist : ∀ᵐ ω ∂P, Function.Injective fun k ↦ τ k ω) :
    ∃ hn : n ≤ N, IdentDistrib (fun ω k ↦ ξ (τ k ω) ω) (fun ω (k : Fin n) ↦ ξ (Fin.castLE hn k) ω) P P := by
  obtain ⟨ω₀, hω₀⟩ := hdist.exists
  have hn : n ≤ N := by simpa using Fintype.card_le_of_injective _ hω₀
  have hm (i : Fin N) : Measurable (ξ i) := (hξ.measurable i).mono (𝓕.le _) le_rfl
  have heq (k : Fin n) (i : Fin N) : MeasurableSet {ω | τ k ω = i} := by
    simpa only [Fin.val_inj] using 𝓕.le _ _ (measurableSet_eq_of_isStoppingTime (hτ k) (i : ℕ))
  have h1 : Measurable fun ω (k : Fin n) ↦ ξ (τ k ω) ω := measurable_pi_iff.2 fun k ↦ measurable_sample hm (heq k)
  have h2 : Measurable fun ω (k : Fin n) ↦ ξ (Fin.castLE hn k) ω := measurable_pi_iff.2 fun k ↦ hm _
  refine ⟨hn, h1.aemeasurable, h2.aemeasurable, ?_⟩
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_
    (by rw [Measure.map_apply h1 .univ, Measure.map_apply h2 .univ, Set.preimage_univ, Set.preimage_univ])
  rintro _ ⟨B, hB, rfl⟩
  have hB' (k : Fin n) : MeasurableSet (B k) := hB k (Set.mem_univ k)
  rw [Measure.map_apply h1 (.univ_pi hB'), Measure.map_apply h2 (.univ_pi hB')]
  have := measure_sample_eq_measure_pattern hξ hτ hB' (Nat.zero_le N) Finset.univ (A := Set.univ) MeasurableSet.univ
    (hdist.mono fun ω hω _ ↦ ⟨hω.injOn, fun _ _ ↦ Nat.zero_le _⟩) (p := Fin.castLE hn) (Fin.castLE_injective hn).injOn
    (fun _ _ ↦ Nat.zero_le _)
  convert this using 2 <;> ext ω <;> simp

/-- [kallenberg2021], Theorem 27.7, for infinite sequences: if `ξ` is `𝓕`-exchangeable and
`τ_1, …, τ_n` are predictable times, almost surely distinct, then `(ξ_{τ_1}, …, ξ_{τ_n})` has the
law of `(ξ_1, …, ξ_n)`. Here `τ k` is the book's time minus `1`, which is optional. The times need
not be increasing. -/
theorem identDistrib_comp_isStoppingTime_of_isFiltrationExchangeable {ξ : ℕ → Ω → S} (hξ : IsFiltrationExchangeable 𝓕 ξ P) {n : ℕ}
    {τ : Fin n → Ω → ℕ} (hτ : ∀ k, IsStoppingTime 𝓕 fun ω ↦ (τ k ω : WithTop ℕ))
    (hdist : ∀ᵐ ω ∂P, Function.Injective fun k ↦ τ k ω) :
    IdentDistrib (fun ω k ↦ ξ (τ k ω) ω) (fun ω (k : Fin n) ↦ ξ k ω) P P := by
  have hm (i : ℕ) : Measurable (ξ i) := (hξ.measurable i).mono (𝓕.le _) le_rfl
  have heq (k : Fin n) (i : ℕ) : MeasurableSet[𝓕 i] {ω | τ k ω = i} :=
    measurableSet_eq_of_isStoppingTime (hτ k) i
  -- The truncated times.
  let σ (M : ℕ) (k : Fin n) (ω : Ω) : Fin (M + n) := if h : τ k ω < M then ⟨τ k ω, by lia⟩ else ⟨M + k, by lia⟩
  have hσ (M : ℕ) (k : Fin n) (ω : Ω) : (σ M k ω : ℕ) = if τ k ω < M then τ k ω else M + k := by
    dsimp only [σ]
    split_ifs <;> rfl
  have hσst (M : ℕ) (k : Fin n) : IsStoppingTime 𝓕 fun ω ↦ ((σ M k ω : ℕ) : WithTop ℕ) := by
    refine isStoppingTime_of_measurableSet_nat fun i ↦ ?_
    simp only [hσ]
    by_cases hi : i < M
    · convert heq k i using 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> lia
    · by_cases hi' : i = M + k
      · have : {ω | (if τ k ω < M then τ k ω else M + (k : ℕ)) = i} = ⋂ j ∈ Finset.range M, {ω | τ k ω = j}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
          constructor
          · intro h j hj hjτ
            split_ifs at h <;> lia
          · intro h
            rw [ite_eq_right fun hlt ↦ h _ hlt rfl, hi']
        rw [this]
        exact Finset.measurableSet_biInter _ fun j hj ↦
          (𝓕.mono (by have := Finset.mem_range.1 hj; lia) _ (heq k j)).compl
      · convert MeasurableSet.empty using 1
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> lia
  have hσd (M : ℕ) : ∀ᵐ ω ∂P, Function.Injective fun k ↦ σ M k ω := by
    refine hdist.mono fun ω hω a b hab ↦ ?_
    have h1 : (σ M a ω : ℕ) = σ M b ω := congrArg Fin.val hab
    rw [hσ, hσ] at h1
    split_ifs at h1 with ha hb hb
    · exact hω h1
    · lia
    · lia
    · exact Fin.ext (by lia)
  have hlaw (M : ℕ) : IdentDistrib (fun ω k ↦ ξ (σ M k ω) ω) (fun ω (k : Fin n) ↦ ξ k ω) P P := by
    obtain ⟨_, h⟩ := identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin
      (isFiltrationExchangeableFin_of_isFiltrationExchangeable hξ (M + n)) (hσst M) (hσd M)
    exact h
  have hσm (M : ℕ) : Measurable fun ω (k : Fin n) ↦ ξ (σ M k ω) ω := by
    refine measurable_pi_iff.2 fun k ↦ measurable_sample (ξ := fun i : Fin (M + n) ↦ ξ i) (fun i ↦ hm i) fun i ↦ ?_
    simpa only [Fin.val_inj] using 𝓕.le _ _ (measurableSet_eq_of_isStoppingTime (hσst M k) (i : ℕ))
  have h2 : Measurable fun ω (k : Fin n) ↦ ξ k ω := measurable_pi_iff.2 fun k ↦ hm _
  have h1 : Measurable fun ω (k : Fin n) ↦ ξ (τ k ω) ω := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    have : Measurable (τ k) := measurable_to_countable' fun i ↦ 𝓕.le _ _ (heq k i)
    exact (measurable_from_prod_countable_right hm : Measurable fun x : ℕ × Ω ↦ ξ x.1 x.2).comp (this.prodMk measurable_id)
  refine ⟨h1.aemeasurable, h2.aemeasurable, Measure.ext fun C hC ↦ ?_⟩
  rw [Measure.map_apply h1 hC, Measure.map_apply h2 hC]
  -- For every `ω`, the truncated times are the times themselves as soon as `M` is large.
  have hlim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (A := (fun ω (k : Fin n) ↦ ξ (τ k ω) ω) ⁻¹' C) P
    (fun M ↦ hσm M hC) fun ω ↦ by
      filter_upwards [eventually_gt_atTop (Finset.univ.sup fun k ↦ τ k ω)] with M hM
      have (k : Fin n) : (σ M k ω : ℕ) = τ k ω := by
        rw [hσ, ite_eq_left ((Finset.le_sup (f := fun k ↦ τ k ω) (Finset.mem_univ k)).trans_lt hM)]
      simp only [Set.mem_preimage, this]
  refine tendsto_nhds_unique hlim ?_
  simp only [(hlaw _).measure_mem_eq hC]
  exact tendsto_const_nhds

end PredictableSampling

end Kallenberg.Internal.Exchangeability
