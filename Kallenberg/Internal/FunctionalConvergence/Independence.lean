/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Independence: suprema, constants, and iterates of a measure-preserving map

* `indep_sup_left_of_indep_sup`: `𝓐 ⊔ 𝓑` is independent of `𝓒` if `𝓐` is independent of `𝓑 ⊔ 𝓒` and
  `𝓑` of `𝓒`.
* `iIndepFun_of_const`: constant variables are independent.
* `iIndepFun_comp_iterate`: the observations of a measure-preserving map along its iterates are
  independent, if the first one is independent of the map. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If `𝓐` is independent of `𝓑 ⊔ 𝓒` and `𝓑` of `𝓒`, then `𝓐 ⊔ 𝓑` is independent of `𝓒`. -/
theorem indep_sup_left_of_indep_sup [IsProbabilityMeasure P] {𝓐 𝓑 𝓒 : MeasurableSpace Ω} (hA : 𝓐 ≤ m) (hB : 𝓑 ≤ m) (hC : 𝓒 ≤ m)
    (h1 : Indep 𝓐 (𝓑 ⊔ 𝓒) P) (h2 : Indep 𝓑 𝓒 P) : Indep (𝓐 ⊔ 𝓑) 𝓒 P := by
  let p : Set (Set Ω) := {s | ∃ a b, MeasurableSet[𝓐] a ∧ MeasurableSet[𝓑] b ∧ a ∩ b = s}
  have hp : IsPiSystem p := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ -
    exact ⟨a ∩ a', b ∩ b', MeasurableSet.inter ha ha', MeasurableSet.inter hb hb',
      Set.inter_inter_inter_comm _ _ _ _⟩
  have hgen : 𝓐 ⊔ 𝓑 = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun a ha ↦ ?_) fun b hb ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, Set.inter_univ a⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, b, MeasurableSet.univ, hb, Set.univ_inter b⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : 𝓐 ≤ 𝓐 ⊔ 𝓑) a ha) ((le_sup_right : 𝓑 ≤ 𝓐 ⊔ 𝓑) b hb)
  refine IndepSets.indep (sup_le hA hB) hC hp (@MeasurableSpace.isPiSystem_measurableSet Ω 𝓒) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω 𝓒).symm ((IndepSets_iff _ _ _).2 ?_)
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have hb' : MeasurableSet[𝓑 ⊔ 𝓒] b := (le_sup_left : 𝓑 ≤ 𝓑 ⊔ 𝓒) b hb
  have hc' : MeasurableSet[𝓑 ⊔ 𝓒] c := (le_sup_right : 𝓒 ≤ 𝓑 ⊔ 𝓒) c hc
  rw [Set.inter_assoc, (Indep_iff _ _ _).1 h1 a _ ha (MeasurableSet.inter hb' hc'),
    (Indep_iff _ _ _).1 h2 b c hb hc, (Indep_iff _ _ _).1 h1 a b ha hb', mul_assoc]

/-- If `X` is independent of `(Y, Z)` and `Y` of `Z`, then `(X, Y)` is independent of `Z`. -/
theorem indepFun_prodMk_left_of_indepFun_prodMk [IsProbabilityMeasure P] {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] {X : Ω → E} {Y : Ω → F} {Z : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h1 : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (h2 : IndepFun Y Z P) : IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  rw [IndepFun_iff_Indep] at h1 h2 ⊢
  have e1 : MeasurableSpace.comap (fun ω ↦ (Y ω, Z ω)) Prod.instMeasurableSpace = _ := MeasurableSpace.comap_prodMk Y Z
  have e2 : MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) Prod.instMeasurableSpace = _ := MeasurableSpace.comap_prodMk X Y
  rw [e1] at h1
  rw [e2]
  exact indep_sup_left_of_indep_sup hX.comap_le hY.comap_le hZ.comap_le h1 h2

/-- Two σ-fields that are independent for the image measure pull back to independent σ-fields. -/
theorem indep_comap_of_measurePreserving {Ω E : Type*} {m : MeasurableSpace Ω} {𝓐 𝓑 mE : MeasurableSpace E} {P : Measure Ω}
    {ν : Measure E} {θ : Ω → E} (hθ : MeasurePreserving θ P ν) (hA : 𝓐 ≤ mE) (hB : 𝓑 ≤ mE) (h : Indep 𝓐 𝓑 ν) :
    Indep (𝓐.comap θ) (𝓑.comap θ) P := by
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [← Set.preimage_inter, hθ.measure_preimage ((hA a ha).inter (hB b hb)).nullMeasurableSet,
    hθ.measure_preimage (hA a ha).nullMeasurableSet, hθ.measure_preimage (hB b hb).nullMeasurableSet, h a b ha hb]

/-- Constant variables are independent. -/
lemma iIndepFun_of_const {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : ι → β) : iIndepFun (fun (i : ι) (_ : Ω) ↦ g i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A _
  by_cases hall : ∀ i ∈ s, g i ∈ A i
  · have h1 : (⋂ i ∈ s, (fun _ : Ω ↦ g i) ⁻¹' A i) = Set.univ := by
      ext ω
      simpa using hall
    rw [h1, measure_univ, Finset.prod_eq_one]
    intro i hi
    simp [hall i hi]
  · push Not at hall
    obtain ⟨i, hi, hgi⟩ := hall
    have h0 : (fun _ : Ω ↦ g i) ⁻¹' A i = ∅ := by simp [hgi]
    rw [Finset.prod_eq_zero hi (by rw [h0, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [h0, measure_empty])

/-- Let `θ` be a map that preserves a probability measure, and `ψ` a variable independent of `θ`.
Then the variables `ψ (θ^n)`, `n ≥ 0`, are independent. -/
theorem iIndepFun_comp_iterate [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {θ : Ω → Ω} (hθ : MeasurePreserving θ P P)
    {ψ : Ω → E} (hψ : Measurable ψ) (h : IndepFun ψ θ P) : iIndepFun (fun n ω ↦ ψ (θ^[n] ω)) P := by
  have hm (n : ℕ) : Measurable (θ^[n]) := hθ.measurable.iterate n
  let 𝓖 (n : ℕ) : MeasurableSpace Ω := ⨆ k ∈ Set.Iic n, MeasurableSpace.comap (fun ω ↦ ψ (θ^[k] ω)) inferInstance
  have h𝓖 (n : ℕ) : 𝓖 n ≤ m := iSup₂_le fun k _ ↦ (hψ.comp (hm k)).comap_le
  have key (n : ℕ) : Indep (𝓖 n) (m.comap θ^[n + 1]) P := by
    induction n with
    | zero =>
      refine indep_of_indep_of_le_left h (iSup₂_le fun k hk ↦ ?_)
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact le_rfl
    | succ n ih =>
      have e : m.comap θ^[n + 1 + 1] = (m.comap θ^[n + 1]).comap θ := by
        rw [MeasurableSpace.comap_comp, ← Function.iterate_succ]
      rw [e]
      refine indep_of_indep_of_le_left (m₁ := MeasurableSpace.comap ψ inferInstance ⊔ (𝓖 n).comap θ) ?_ ?_
      · refine indep_sup_left_of_indep_sup hψ.comap_le ((MeasurableSpace.comap_mono (h𝓖 n)).trans hθ.measurable.comap_le)
          ((MeasurableSpace.comap_mono (hm _).comap_le).trans hθ.measurable.comap_le) ?_
          (indep_comap_of_measurePreserving hθ (h𝓖 n) (hm _).comap_le ih)
        exact indep_of_indep_of_le_right h
          (sup_le (MeasurableSpace.comap_mono (h𝓖 n)) (MeasurableSpace.comap_mono (hm _).comap_le))
      · refine iSup₂_le fun k hk ↦ ?_
        rcases k with _ | k
        · exact le_sup_left
        · refine le_trans ?_ le_sup_right
          have e' : (fun ω ↦ ψ (θ^[k + 1] ω)) = (fun ω ↦ ψ (θ^[k] ω)) ∘ θ := by
            funext ω
            rw [Function.iterate_succ]
            rfl
          rw [e', ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (le_iSup₂_of_le k (Nat.le_of_succ_le_succ hk) le_rfl)
  refine iIndep_of_indep_initialSegments fun n ↦ indep_of_indep_of_le_right (key n) ?_
  change MeasurableSpace.comap (ψ ∘ θ^[n + 1]) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hψ.comap_le

end Kallenberg.Internal.FunctionalConvergence
