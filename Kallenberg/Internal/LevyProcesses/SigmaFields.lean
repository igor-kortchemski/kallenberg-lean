/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.Discounted.PointCompensator

/-! # Limits of independent σ-fields, and the predictable σ-field

Independence of the suprema of increasing σ-fields; monotonicity of the predictable σ-field in the
filtration, and its form for a constant filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- Independence passes to the limit along families of σ-fields which increase with an index in a
semilattice. -/
lemma iIndep_iSup_of_monotone {Ω ι κ : Type*} [SemilatticeSup κ] [OrderBot κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : ι → κ → MeasurableSpace Ω} (hmono : ∀ i, Monotone (m i)) (hle : ∀ i n, m i n ≤ mΩ)
    (h : ∀ n, iIndep (fun i ↦ m i n) P) : iIndep (fun i ↦ ⨆ n, m i n) P := by
  classical
  refine iIndepSets.iIndep (fun i ↦ iSup_le (hle i))
    (fun i ↦ ⋃ n, {s | MeasurableSet[m i n] s}) (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · exact isPiSystem_iUnion_of_directed_le _ (fun n ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m i n))
      (Monotone.directed_le fun a b hab s hs ↦ hmono i hab s hs)
  · exact (MeasurableSpace.generateFrom_iUnion_measurableSet (m i)).symm
  · rw [iIndepSets_iff]
    intro s f hf
    have hf' : ∀ i, ∃ n, i ∈ s → MeasurableSet[m i n] (f i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hf i hi)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨⊥, fun h ↦ absurd h hi⟩
    choose n hn using hf'
    exact (h (s.sup n)).meas_biInter fun i hi ↦ hmono i (Finset.le_sup hi) _ (hn i hi)

/-- The predictable σ-field of a filtration is monotone in the filtration. -/
lemma predictable_mono_of_le {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    {𝓕₁ : Filtration ℝ≥0 m₁} {𝓕₂ : Filtration ℝ≥0 m₂} (h : ∀ t, 𝓕₁ t ≤ 𝓕₂ t) :
    𝓕₁.predictable ≤ 𝓕₂.predictable := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕₂) (h ⊥ A hA)
  · exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕₂) (h i A hA)

/-- For the constant filtration equal to the ambient σ-field, the predictable σ-field is the
product σ-field on `ℝ≥0 × Ω`. -/
lemma predictable_const_eq_prod {Ω : Type*} (m : MeasurableSpace Ω) :
    (Filtration.const ℝ≥0 m le_rfl).predictable =
      MeasurableSpace.prod NNReal.measurableSpace m := by
  let 𝓕 : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  change 𝓕.predictable = _
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod hA
    · exact (isOpen_Ioi.measurableSet).prod hA
  · change NNReal.measurableSpace.prod m ≤ 𝓕.predictable
    have hfst := Kallenberg.Internal.Discounted.measurable_fst_predictable 𝓕
    have hsnd : MeasurableSpace.comap (Prod.snd : ℝ≥0 × Ω → Ω) m ≤ 𝓕.predictable := by
      intro s hs
      rcases hs with ⟨A, hA, rfl⟩
      have h0 : MeasurableSet[𝓕.predictable] (({0} : Set ℝ≥0) ×ˢ A) :=
        measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := A) hA
      have h1 : MeasurableSet[𝓕.predictable] (Set.Ioi (0 : ℝ≥0) ×ˢ A) :=
        measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (0 : ℝ≥0)) (s := A) hA
      have hu : Prod.snd ⁻¹' A = ({0} : Set ℝ≥0) ×ˢ A ∪ Set.Ioi (0 : ℝ≥0) ×ˢ A := by
        ext p
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_Ioi]
        constructor
        · intro hp
          rcases eq_or_ne p.1 0 with h | h
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨lt_of_le_of_ne zero_le (Ne.symm h), hp⟩
        · rintro (⟨-, hp⟩ | ⟨-, hp⟩) <;> exact hp
      rw [hu]
      exact h0.union h1
    rw [MeasurableSpace.prod]
    exact sup_le (Measurable.comap_le hfst) hsnd

end Kallenberg.Internal.LevyProcesses
