/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.UnionDifferences
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Internal.PotentialTheory.NestedCharges
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Alternation of capacity

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenCapacity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma foldr_union_mem_regularCompacts {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (Q : Kernel E (ContinuousPath E)) (D : Set E) :
    ∀ (l : List (Set E)) (U : Set E), U ∈ regularCompacts Q D →
      (∀ V ∈ l, V ∈ regularCompacts Q D) →
      l.foldr (· ∪ ·) U ∈ regularCompacts Q D
  | [], _, hU, _ => hU
  | V :: l, U, hU, hmem => by
      have hV : V ∈ regularCompacts Q D := hmem V (by simp)
      have htail : l.foldr (· ∪ ·) U ∈ regularCompacts Q D :=
        foldr_union_mem_regularCompacts Q D l U hU (fun W hW => hmem W (by simp [hW]))
      exact (empty_mem_regularCompacts_and_union_mem Q D).2 V hV _ htail

private lemma subset_foldr_union_self {E : Type*} (l : List (Set E)) (U : Set E) :
    U ⊆ l.foldr (· ∪ ·) U := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons V l ih => exact ih.trans Set.subset_union_right

private lemma subset_foldr_union_of_mem {E : Type*} :
    ∀ {l : List (Set E)} {V U : Set E}, V ∈ l → V ⊆ l.foldr (· ∪ ·) U
  | [], _, _, hV => by cases hV
  | W :: l, V, U, hV => by
      rcases List.mem_cons.1 hV with rfl | hV
      · exact Set.subset_union_left
      · exact (subset_foldr_union_of_mem hV).trans Set.subset_union_right

/-- [kallenberg2021], Corollary 34.16 (i) (Choquet): for a Greenian open set `D`, the capacity
`K ↦ C_K^D` is an alternating function on the class of the compact subsets of `D` with regular
boundary. The capacity is finite, so nothing is lost by taking its real value. The class is closed
under finite unions, see `empty_mem_regularCompacts_and_union_mem`. -/
theorem isAlternatingOn_greenCapacity (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hG : IsGreenian Q D) :
    IsAlternatingOn (fun K ↦ (greenCapacity Q D K).toReal) (regularCompacts Q D) := by
  classical
  intro l hl hmem U hU
  let B : Set (EuclideanSpace ℝ (Fin d)) := l.foldr (· ∪ ·) U
  have hB : B ∈ regularCompacts Q D :=
    foldr_union_mem_regularCompacts Q D l U hU hmem
  have hUB : U ⊆ B := subset_foldr_union_self l U
  have hlB : ∀ V ∈ l, V ⊆ B := fun V hV => subset_foldr_union_of_mem hV
  let 𝒰B : Set (Set (EuclideanSpace ℝ (Fin d))) := {K | K ∈ regularCompacts Q D ∧ K ⊆ B}
  have hunionB : ∀ V ∈ 𝒰B, ∀ W ∈ 𝒰B, V ∪ W ∈ 𝒰B := by
    rintro V ⟨hV, hVB⟩ W ⟨hW, hWB⟩
    exact ⟨(empty_mem_regularCompacts_and_union_mem Q D).2 V hV W hW,
      Set.union_subset hVB hWB⟩
  have hU𝒰B : U ∈ 𝒰B := ⟨hU, hUB⟩
  have hl𝒰B : ∀ V ∈ l, V ∈ 𝒰B := fun V hV => ⟨hmem V hV, hlB V hV⟩
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := equilibriumMeasure Q D B
  have hBunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hB
  have hBae : ∀ᵐ x ∂μB, x ∈ B := by
    rw [ae_iff]
    exact hBunit.1
  let φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ ω.1 '' {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) < domainExitTime D ω}
  have hhit_eq : ∀ (K : Set (EuclideanSpace ℝ (Fin d))),
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (φ ω ∩ K).Nonempty} =
        {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} := by
    intro K
    ext ω
    simp only [φ, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
    rw [Kallenberg.Internal.Martingale.hittingPos_lt_iff]
    constructor
    · rintro ⟨x, ⟨t, ⟨ht0, htζ⟩, rfl⟩, hxK⟩
      exact ⟨t, ht0, hxK, htζ⟩
    · rintro ⟨t, ht0, hxK, htζ⟩
      exact ⟨ω.1 t, ⟨t, ⟨ht0, htζ⟩, rfl⟩, hxK⟩
  have hφmeas : ∀ K ∈ regularCompacts Q D,
      MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (φ ω ∩ K).Nonempty} := by
    intro K hK
    rw [hhit_eq K]
    have hKcl : IsClosed K := hK.1.isClosed
    have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
    have hKD_eq : K ∩ D = K := Set.inter_eq_left.mpr hKD
    have hmeas := (measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval hD hKcl).1
    rwa [hKD_eq] at hmeas
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μB.bind Q
  have hQprob : ∀ x : EuclideanSpace ℝ (Fin d), IsProbabilityMeasure (Q x) :=
    fun x =>
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hP_univ : P Set.univ = μB Set.univ := by
    dsimp [P]
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable Q)]
    simp_rw [show ∀ x : EuclideanSpace ℝ (Fin d), Q x Set.univ = 1 from
      fun x => (hQprob x).measure_univ]
    simp
  have hPA : ∀ K ∈ 𝒰B, P {ω | (φ ω ∩ K).Nonempty} = greenCapacity Q D K := by
    intro K hK
    let A := {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (φ ω ∩ K).Nonempty}
    have hAmeas : MeasurableSet A := hφmeas K hK.1
    calc
      P A = (μB.bind Q) A := rfl
      _ = ∫⁻ x, Q x A ∂μB := Measure.bind_apply hAmeas (Kernel.aemeasurable Q)
      _ = ∫⁻ x in B, Q x A ∂μB := by rw [Measure.restrict_eq_self_of_ae_mem hBae]
      _ = ∫⁻ x in B, Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ∂μB := by
            dsimp only [A]
            rw [hhit_eq K]
      _ = greenCapacity Q D K := (greenCapacity_eq_lintegral hQ hD hG hK.1 hB hK.2).symm
  rcases eq_or_ne (μB Set.univ) 0 with hzero | hne
  · have hμzero : μB = 0 := by
      apply Measure.ext
      intro A _
      have hle : μB A ≤ 0 := by
        simpa [hzero] using (measure_mono (Set.subset_univ A) : μB A ≤ μB Set.univ)
      exact le_antisymm hle bot_le
    have hcongr0 : unionDifference (fun K ↦ (greenCapacity Q D K).toReal) l U =
        unionDifference (fun _ : Set (EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) l U := by
      apply unionDifference_congr_of_eq_on_unionClosed hunionB _ l hl𝒰B U hU𝒰B
      intro K hK
      have hKcap : greenCapacity Q D K = 0 := by
        have hP0 : P = 0 := by
          dsimp [P]
          rw [hμzero]
          simp
        rw [← hPA K hK, hP0]
        simp
      simp [hKcap]
    rw [hcongr0, unionDifference_const_of_ne_nil 0 l hl U, mul_zero]
  · let m : ℝ≥0∞ := μB Set.univ
    have hm_ne_zero : m ≠ 0 := hne
    have hm_ne_top : m ≠ ⊤ := measure_ne_top μB Set.univ
    let c : ℝ := m.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hm_ne_zero hm_ne_top
    have hm_eq : m = ENNReal.ofReal c := (ENNReal.ofReal_toReal hm_ne_top).symm
    let P' : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := m⁻¹ • P
    have hP'_prob : IsProbabilityMeasure P' := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, hP_univ]
      exact ENNReal.inv_mul_cancel hm_ne_zero hm_ne_top
    let hfun : Set (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun K ↦ P'.real {ω | (φ ω ∩ K).Nonempty}
    have hrel : ∀ K ∈ 𝒰B, (greenCapacity Q D K).toReal = c * hfun K := by
      intro K hK
      let A := {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (φ ω ∩ K).Nonempty}
      have hPAK : P A = greenCapacity Q D K := hPA K hK
      have hP'A : P' A = m⁻¹ * P A := rfl
      have hmul : ENNReal.ofReal c * P' A = greenCapacity Q D K := by
        rw [← hm_eq, hP'A]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm_ne_zero hm_ne_top, one_mul, hPAK]
      calc
        (greenCapacity Q D K).toReal = (ENNReal.ofReal c * P' A).toReal := by rw [hmul]
        _ = c * P'.real A := ENNReal.toReal_ofReal_mul c (P' A) hc_pos.le
        _ = c * hfun K := rfl
    have hAltP' : IsAlternatingOn (fun K ↦ P'.real {ω | (φ ω ∩ K).Nonempty})
        (regularCompacts Q D) :=
      (neg_one_pow_mul_unionDifference_eq_and_isAlternatingOn (P := P') (φ := φ) hφmeas).2
    have hnonneg : 0 ≤ (-1) ^ (l.length + 1) * unionDifference hfun l U :=
      hAltP' l hl hmem U hU
    have hcongr : unionDifference (fun K ↦ (greenCapacity Q D K).toReal) l U =
        unionDifference (fun K ↦ c * hfun K) l U :=
      unionDifference_congr_of_eq_on_unionClosed hunionB hrel l hl𝒰B U hU𝒰B
    rw [hcongr, unionDifference_const_mul]
    have hmul_comm : (-1 : ℝ) ^ (l.length + 1) * (c * unionDifference hfun l U) =
        c * ((-1 : ℝ) ^ (l.length + 1) * unionDifference hfun l U) := by ring
    rw [hmul_comm]
    exact mul_nonneg hc_pos.le hnonneg

end Kallenberg.Internal.PotentialTheory
