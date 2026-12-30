/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UnionDifferences

/-! # Auxiliary results

A point process with a given alternating hitting function, on a finite class.

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.AlternatingFunctions`.

The largest set of the class missed by the point process is drawn with the weights given by the
iterated differences; given that this set is `U`, the process has one point in `V \ U` for each set
`V` of the class which is not contained in `U`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-! ### Weights on a finite class of sets -/

/-- On a finite class of sets, every real function is a linear combination of the functions
`subsetIndicator A`, for `A` in the class. -/
private lemma exists_eq_sum_mul_subsetIndicator {S : Type*} (T : Finset (Set S)) (F : Set S → ℝ) :
    ∃ c : Set S → ℝ, ∀ U ∈ T, F U = ∑ A ∈ T, c A * subsetIndicator A U := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨0, by simp⟩
    · obtain ⟨M, hM⟩ := T.exists_minimal hT
      obtain ⟨c, hc⟩ := ih (T.erase M) (Finset.erase_ssubset hM.prop)
      refine ⟨Function.update c M (F M - ∑ A ∈ T.erase M, c A * subsetIndicator A M), fun U hU ↦ ?_⟩
      have hsum : ∑ A ∈ T.erase M, Function.update c M (F M - ∑ A ∈ T.erase M, c A * subsetIndicator A M) A * subsetIndicator A U =
          ∑ A ∈ T.erase M, c A * subsetIndicator A U :=
        Finset.sum_congr rfl fun A hA ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hA)]
      rw [← Finset.add_sum_erase T _ hM.prop, hsum, Function.update_self]
      by_cases hUM : U = M
      · subst hUM
        simp [subsetIndicator]
      · have hnot : ¬ U ⊆ M := fun hle ↦ hUM (Set.Subset.antisymm hle (hM.le_of_le hU hle))
        rw [← hc U (Finset.mem_erase.2 ⟨hUM, hU⟩)]
        simp [subsetIndicator, hnot]

/-- The sets of the finite class `T` which are not contained in `U`, as a list. -/
private noncomputable def notSubsetList {S : Type*} (T : Finset (Set S)) (U : Set S) : List (Set S) :=
  (T.filter fun V ↦ ¬ V ⊆ U).toList

private lemma mem_notSubsetList {S : Type*} {T : Finset (Set S)} {U V : Set S} : V ∈ notSubsetList T U ↔ V ∈ T ∧ ¬ V ⊆ U := by
  simp [notSubsetList]

/-- The weight of `U`: the signed iterated difference of `F` at `U`, over all the sets of the class
`T` which are not contained in `U`. -/
private noncomputable def missWeight {S : Type*} (T : Finset (Set S)) (F : Set S → ℝ) (U : Set S) : ℝ :=
  (-1) ^ (notSubsetList T U).length * unionDifference F (notSubsetList T U) U

/-- The weights of the sets of the class containing `W` add up to `F W`. -/
private lemma sum_missWeight {S : Type*} {T : Finset (Set S)} (hunion : ∀ U ∈ T, ∀ V ∈ T, U ∪ V ∈ T) (F : Set S → ℝ) {W : Set S} (hW : W ∈ T) :
    ∑ U ∈ T, (if W ⊆ U then missWeight T F U else 0) = F W := by
  obtain ⟨c, hc⟩ := exists_eq_sum_mul_subsetIndicator T F
  have hw : ∀ U ∈ T, missWeight T F U = c U := by
    intro U hU
    have h1 : unionDifference F (notSubsetList T U) U = ∑ A ∈ T, c A * unionDifference (subsetIndicator A) (notSubsetList T U) U := by
      rw [← unionDifference_sum_mul]
      exact unionDifference_congr_of_eq_on_unionClosed (𝒰 := (T : Set (Set S))) (fun V hV W hW ↦ hunion V hV W hW) (fun W hW ↦ hc W hW) _
        (fun V hV ↦ (mem_notSubsetList.1 hV).1) U hU
    have h2 : ∀ A ∈ T, (-1) ^ (notSubsetList T U).length * (c A * unionDifference (subsetIndicator A) (notSubsetList T U) U) =
        if U = A then c A else 0 := by
      intro A hA
      rw [mul_left_comm, neg_one_pow_mul_unionDifference_subsetIndicator]
      have hiff : (U ⊆ A ∧ ∀ V ∈ notSubsetList T U, ¬ V ⊆ A) ↔ U = A := by
        constructor
        · rintro ⟨hUA, hV⟩
          refine Set.Subset.antisymm hUA ?_
          by_contra hAU
          exact hV A (mem_notSubsetList.2 ⟨hA, hAU⟩) Set.Subset.rfl
        · rintro rfl
          exact ⟨Set.Subset.rfl, fun V hV ↦ (mem_notSubsetList.1 hV).2⟩
      by_cases h : U = A
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h, mul_one]
      · rw [ite_eq_right (fun h' ↦ h (hiff.1 h')), ite_eq_right h, mul_zero]
    rw [missWeight, h1, Finset.mul_sum, Finset.sum_congr rfl h2, Finset.sum_ite_eq, ite_eq_left hU]
  rw [hc W hW]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [hw U hU, subsetIndicator]
  split_ifs <;> simp

/-- The weights of `1 - h` are nonnegative, for a function `h ≤ 1` which is alternating on the
class. -/
private lemma missWeight_nonneg {S : Type*} {T : Finset (Set S)} {h : Set S → ℝ} (hh : IsAlternatingOn h (T : Set (Set S)))
    (h1 : ∀ U ∈ T, h U ≤ 1) {U : Set S} (hU : U ∈ T) : 0 ≤ missWeight T (fun V ↦ 1 - h V) U := by
  by_cases hl : notSubsetList T U = []
  · simpa [missWeight, hl, unionDifference] using h1 U hU
  · have h2 := hh _ hl (fun V hV ↦ (mem_notSubsetList.1 hV).1) U hU
    have h3 : unionDifference (fun V ↦ 1 - h V) (notSubsetList T U) U = -unionDifference h (notSubsetList T U) U := by
      have h4 : (fun V ↦ 1 - h V) = fun V ↦ 1 + (-1) * h V := by
        funext V
        ring
      rw [h4, unionDifference_add (fun _ ↦ 1) (fun V ↦ (-1) * h V), unionDifference_const_of_ne_nil 1 _ hl, unionDifference_const_mul]
      ring
    rw [missWeight, h3]
    rw [pow_succ] at h2
    linarith

/-! ### A finite configuration of points outside a set -/

/-- For a finite class `T` of measurable sets and a set `U`, there is a finite point measure which
charges the sets of `T` not contained in `U`, and no measurable subset of `U`. -/
private lemma exists_isPointMeasure_pos {S : Type*} [MeasurableSpace S] [Bornology S] (T : Finset (Set S)) (hT : ∀ V ∈ T, MeasurableSet V)
    (U : Set S) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ.IsPointMeasure ∧ (∀ V, MeasurableSet V → V ⊆ U → μ V = 0) ∧ ∀ V ∈ T, ¬ V ⊆ U → 0 < μ V := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, inferInstance, fun _ _ _ ↦ ⟨0, by simp⟩, by simp, by simp⟩
  | insert A T _ ih =>
    obtain ⟨μ, hμ, hpt, hz, hpos⟩ := ih fun V hV ↦ hT V (Finset.mem_insert_of_mem hV)
    by_cases hAU : A ⊆ U
    · refine ⟨μ, hμ, hpt, hz, fun V hV hVU ↦ ?_⟩
      rcases Finset.mem_insert.1 hV with rfl | hV
      · exact absurd hAU hVU
      · exact hpos V hV hVU
    · obtain ⟨s, hsA, hsU⟩ := Set.not_subset.1 hAU
      refine ⟨μ + Measure.dirac s, inferInstance, fun B hB hb ↦ ?_, fun V hV hVU ↦ ?_, fun V hV hVU ↦ ?_⟩
      · obtain ⟨n, hn⟩ := hpt B hB hb
        by_cases hs : s ∈ B
        · exact ⟨n + 1, by simp [hn, Measure.dirac_apply' s hB, hs]⟩
        · exact ⟨n, by simp [hn, Measure.dirac_apply' s hB, hs]⟩
      · have hs : s ∉ V := fun h ↦ hsU (hVU h)
        simp [hz V hV hVU, Measure.dirac_apply' s hV, hs]
      · rw [Measure.add_apply]
        rcases Finset.mem_insert.1 hV with rfl | hV
        · simp [Measure.dirac_apply_of_mem hsA]
        · exact (hpos V hV hVU).trans_le le_self_add

/-! ### The point process -/

/-- [kallenberg2021], Lemma 34.23: let `𝒰` be a finite class of measurable sets, containing `∅` and
closed under unions, and let `h` be alternating on `𝒰`, with `h(∅) = 0` and `h ≤ 1`. Then there is a
point process `ξ` with `P {ξ U > 0} = h(U)` for all `U ∈ 𝒰`. That `h ≥ 0` follows from the
hypotheses. The space `S` is any localized measurable space, and the sets of `𝒰` need not be
bounded. -/
theorem exists_isPointProcess_measureReal_pos_eq_of_isAlternatingOn {S : Type*} [MeasurableSpace S] [Bornology S] {𝒰 : Set (Set S)} (hfin : 𝒰.Finite)
    (hmeas : ∀ U ∈ 𝒰, MeasurableSet U) (hempty : ∅ ∈ 𝒰) (hunion : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {h : Set S → ℝ} (hh : IsAlternatingOn h 𝒰)
    (h0 : h ∅ = 0) (h1 : ∀ U ∈ 𝒰, h U ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure S), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      ∀ U ∈ 𝒰, P.real {ω | 0 < ξ ω U} = h U := by
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  simp only [Finset.mem_coe] at hmeas hempty hunion h1 ⊢
  set w : Set S → ℝ := missWeight T fun V ↦ 1 - h V with hw
  have hsum : ∀ W ∈ T, ∑ U ∈ T, (if W ⊆ U then w U else 0) = 1 - h W := fun W hW ↦ sum_missWeight hunion (fun V ↦ 1 - h V) hW
  have htot : ∑ U ∈ T, w U = 1 := by simpa [h0] using hsum ∅ hempty
  have hw0 : ∀ U ∈ T, 0 ≤ w U := fun U hU ↦ missWeight_nonneg hh h1 hU
  let φ : Fin T.card → Set S := fun i ↦ (T.equivFin.symm i : Set S)
  have hφ : ∀ i, φ i ∈ T := fun i ↦ (T.equivFin.symm i).2
  have hφsum : ∀ g : Set S → ℝ, ∑ i, g (φ i) = ∑ U ∈ T, g U := fun g ↦
    (Equiv.sum_comp T.equivFin.symm fun U : T ↦ g U).trans (Finset.sum_coe_sort T g)
  choose ξ hξfin hξpt hξz hξpos using fun i ↦ exists_isPointMeasure_pos T hmeas (φ i)
  let mΩ : MeasurableSpace (Fin T.card) := ⊤
  let P : Measure (Fin T.card) := ∑ i, ENNReal.ofReal (w (φ i)) • Measure.dirac i
  have hP : ∀ A : Set (Fin T.card), P A = ENNReal.ofReal (∑ i, if i ∈ A then w (φ i) else 0) := by
    intro A
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> simp [hw0 _ (hφ i)]]
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' i (MeasurableSpace.measurableSet_top)]
    by_cases hi : i ∈ A <;> simp [hi]
  refine ⟨Fin T.card, mΩ, P, ξ, ⟨?_⟩, ⟨⟨measurable_from_top, ae_of_all _ fun i ↦ ?_⟩, ae_of_all _ hξpt⟩, fun W hW ↦ ?_⟩
  · rw [hP]
    simp [hφsum w, htot]
  · have := hξfin i
    infer_instance
  · have hiff : ∀ i, i ∈ {i | 0 < ξ i W} ↔ ¬ W ⊆ φ i := fun i ↦
      ⟨fun hi hWi ↦ hi.ne' (hξz i W (hmeas W hW) hWi), fun hi ↦ hξpos i W hW hi⟩
    have hcompl : ∑ i, (if i ∈ {i | 0 < ξ i W} then w (φ i) else 0) = h W := by
      have h2 : ∀ i, (if i ∈ {i | 0 < ξ i W} then w (φ i) else 0) = w (φ i) - if W ⊆ φ i then w (φ i) else 0 := by
        intro i
        by_cases hi : W ⊆ φ i
        · rw [ite_eq_right (fun h' ↦ (hiff i).1 h' hi), ite_eq_left hi, sub_self]
        · rw [ite_eq_left ((hiff i).2 hi), ite_eq_right hi, sub_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_sub_distrib, hφsum w, hφsum fun U ↦ if W ⊆ U then w U else 0, htot, hsum W hW]
      ring
    rw [measureReal_def, hP, ENNReal.toReal_ofReal]
    · convert hcompl
    · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp [hw0 _ (hφ i)]

end Kallenberg.Internal.PotentialTheory
