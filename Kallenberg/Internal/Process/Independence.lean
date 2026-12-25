/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results: independence: grouping (4.7) and the converses of 4.8

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set

namespace ProbabilityTheory

/-- Independence across every cut in a separating family implies joint independence. -/
theorem iIndep_of_separating_cuts {Ω T : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : T → MeasurableSpace Ω}
    {C : Set (Set T)}
    (hC : ∀ s t, s ≠ t → ∃ S ∈ C, Xor (s ∈ S) (t ∈ S))
    (h : ∀ S ∈ C, Indep (⨆ t ∈ S, m t) (⨆ t ∈ Sᶜ, m t) P) : iIndep m P := by
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f hf
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · simp
    by_cases hs : ∀ b ∈ s, b = a
    · have heq : s = {a} := Finset.ext fun b ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨hs b, fun hb ↦ hb ▸ ha⟩
      simp [heq]
    push Not at hs
    obtain ⟨b, hb, hba⟩ := hs
    obtain ⟨S, hSC, hsep⟩ := hC b a hba
    have hlt : s.filter (· ∈ S) ⊂ s := by
      apply Finset.filter_ssubset.mpr
      rcases hsep with hsep | hsep
      · exact ⟨a, ha, hsep.2⟩
      · exact ⟨b, hb, hsep.2⟩
    have hlt' : s.filter (· ∉ S) ⊂ s := by
      apply Finset.filter_ssubset.mpr
      rcases hsep with hsep | hsep
      · exact ⟨b, hb, not_not.mpr hsep.1⟩
      · exact ⟨a, ha, not_not.mpr hsep.1⟩
    have heq : (⋂ i ∈ s, f i) =
        (⋂ i ∈ s.filter (· ∈ S), f i) ∩ (⋂ i ∈ s.filter (· ∉ S), f i) := by
      ext ω
      simp only [mem_inter_iff, mem_iInter, Finset.mem_filter]
      constructor
      · intro hw
        exact ⟨fun i hi ↦ hw i hi.1, fun i hi ↦ hw i hi.1⟩
      · rintro ⟨h₁, h₂⟩ i hi
        by_cases hiS : i ∈ S
        · exact h₁ i ⟨hi, hiS⟩
        · exact h₂ i ⟨hi, hiS⟩
    rw [heq, (Indep_iff _ _ _).mp (h S hSC)]
    · rw [ih _ hlt (fun i hi ↦ hf i (Finset.mem_filter.mp hi).1),
        ih _ hlt' (fun i hi ↦ hf i (Finset.mem_filter.mp hi).1)]
      exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) (fun i ↦ P (f i))
    · apply Finset.measurableSet_biInter
      intro i hi
      have hmi : m i ≤ ⨆ t ∈ S, m t :=
        le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mp hi).2 le_rfl)
      exact hmi _ (hf i (Finset.mem_filter.mp hi).1)
    · apply Finset.measurableSet_biInter
      intro i hi
      have hmi : m i ≤ ⨆ t ∈ Sᶜ, m t :=
        le_iSup_of_le i (le_iSup_of_le (Finset.mem_filter.mp hi).2 le_rfl)
      exact hmi _ (hf i (Finset.mem_filter.mp hi).1)

/-- Grouping an independent family over pairwise disjoint sets preserves independence. -/
theorem iIndep.biSup_of_pairwiseDisjoint {Ω T J : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : T → MeasurableSpace Ω}
    (hm : iIndep m P) (hle : ∀ t, m t ≤ mΩ) (B : J → Set T)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    iIndep (fun j ↦ ⨆ t ∈ B j, m t) P := by
  classical
  apply iIndep_of_separating_cuts (C := Set.range fun j ↦ ({j} : Set J))
  · intro i j hij
    exact ⟨{i}, ⟨i, rfl⟩, Or.inl ⟨by simp, by simpa using hij.symm⟩⟩
  · rintro S ⟨i, rfl⟩
    rw [iSup_singleton]
    apply indep_of_indep_of_le_right
      (indep_iSup_of_disjoint hle hm (S := B i) (T := (B i)ᶜ) disjoint_compl_right)
    refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    apply le_iSup_of_le t
    apply le_iSup_of_le
      (show t ∈ (B i)ᶜ from fun hi ↦ Set.disjoint_left.mp (hB i j
        (by simpa [eq_comm] using hj)) hi ht)
    exact le_rfl

/-- Successive independence from all preceding sigma fields implies joint independence. -/
theorem iIndep_of_indep_initialSegments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω}
    (h : ∀ n, Indep (⨆ k ∈ Iic n, m k) (m (n + 1)) P) : iIndep m P := by
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro f hf; simp
  | insert a s hmax ih =>
    intro f hf
    have ha : a ∉ s := fun ha ↦ (lt_irrefl a) (hmax a ha)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    cases a with
    | zero =>
      have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun k hk ↦ Nat.not_lt_zero k (hmax k hk))
      simp [hs]
    | succ n =>
      rw [(Indep_iff _ _ _).mp (h n).symm]
      · rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      · exact hf _ (Finset.mem_insert_self _ _)
      · apply Finset.measurableSet_biInter
        intro k hk
        have hmk : m k ≤ ⨆ j ∈ Iic n, m j :=
          le_iSup_of_le k (le_iSup_of_le (Nat.le_of_lt_succ (hmax k hk)) le_rfl)
        exact hmk _ (hf k (Finset.mem_insert_of_mem hk))

end ProbabilityTheory
