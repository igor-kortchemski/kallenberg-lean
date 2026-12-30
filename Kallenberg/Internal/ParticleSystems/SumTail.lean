/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results: Large summands and independent remainders

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.ParticleSystems.SumTail

/-- Large summands and independent remainders: if the sum of the means of a countable family of
independent nonnegative random variables is at most `b + R`, then the integral of their sum over the
event that it exceeds `k + a` is bounded by the sum of the integrals of the variables over their
individual tail events `{k < X i}`, plus `(2 * b)^2 / a + 2 * R`. -/
theorem bound {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ≥0∞} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (k b : ℕ) {a : ℝ≥0∞} (ha : 0 < a) (ha' : a < ∞) {R : ℝ≥0∞}
    (h : (∑' i, ∫⁻ ω, X i ω ∂P) ≤ b + R) :
    (∫⁻ ω in {ω | (k : ℝ≥0∞) + a < ∑' i, X i ω}, ∑' i, X i ω ∂P) ≤
      (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + ((2 * b : ℝ≥0∞) ^ 2 / a + 2 * R) := by
  classical
  set S : Ω → ℝ≥0∞ := fun ω => ∑' i, X i ω with hS_def
  set m : ℝ≥0∞ := ∑' i, ∫⁻ ω, X i ω ∂P with hm_def
  set A : Set Ω := {ω | (k : ℝ≥0∞) + a < S ω} with hA_def
  have hS_meas : Measurable S := by
    rw [hS_def]
    exact Measurable.tsum hm
  have hA_meas : MeasurableSet A := by
    rw [hA_def]
    exact measurableSet_lt measurable_const hS_meas
  have hint_S : ∫⁻ ω, S ω ∂P = m := by
    rw [hS_def, hm_def]
    exact lintegral_tsum (fun i => (hm i).aemeasurable)
  have hLHS : ∫⁻ ω in A, S ω ∂P = ∑' i, ∫⁻ ω in A, X i ω ∂P := by
    rw [show ∫⁻ ω in A, S ω ∂P = ∫⁻ ω, S ω ∂(P.restrict A) from rfl]
    rw [hS_def]
    exact lintegral_tsum (fun i => (hm i).aemeasurable)
  rcases lt_or_ge ((2 : ℝ≥0∞) * (b : ℝ≥0∞)) m with hlarge | hsmall
  · have hb_ne_top : (b : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top b
    have h2b_lt : (b : ℝ≥0∞) + b < (b : ℝ≥0∞) + R := by
      calc (b : ℝ≥0∞) + b = (2 : ℝ≥0∞) * b := by ring
        _ < m := hlarge
        _ ≤ (b : ℝ≥0∞) + R := h
    have hbR : (b : ℝ≥0∞) < R := (ENNReal.add_lt_add_iff_left hb_ne_top).mp h2b_lt
    have hm2R : m ≤ 2 * R := by
      calc m ≤ (b : ℝ≥0∞) + R := h
        _ ≤ R + R := add_le_add_left (le_of_lt hbR) R
        _ = 2 * R := by ring
    calc ∫⁻ ω in A, S ω ∂P ≤ ∫⁻ ω, S ω ∂P := setLIntegral_le_lintegral A S
      _ = m := hint_S
      _ ≤ 2 * R := hm2R
      _ ≤ (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + ((2 * b : ℝ≥0∞) ^ 2 / a + 2 * R) := by
          exact le_add_left (le_add_left le_rfl)
  · have h_i : ∀ i, ∫⁻ ω in A, X i ω ∂P
        ≤ (∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + (∫⁻ ω, X i ω ∂P) * (m / a) := by
      intro i
      set Y : Ω → ℝ≥0∞ := fun ω => ∑' j : ({i}ᶜ : Set ι), X j ω with hY_def
      have hY_meas : Measurable Y := by
        rw [hY_def]
        exact Measurable.tsum (fun j : ({i}ᶜ : Set ι) => hm (j : ι))
      have hS_split : ∀ ω, S ω = X i ω + Y ω := by
        intro ω
        change (∑' j : ι, X j ω) = X i ω + ∑' j : ({i}ᶜ : Set ι), X j ω
        rw [ENNReal.tsum_eq_add_tsum_ite i]
        congr 1
        rw [tsum_subtype (s := ({i}ᶜ : Set ι)) (f := fun x : ι => X x ω)]
        apply tsum_congr
        intro j
        by_cases hji : j = i
        · rw [hji]
          simp [Set.indicator]
        · simp [Set.indicator, hji]
      have hY_indep : IndepFun (X i) Y P := by
        have h_tuple : IndepFun (fun ω (j : ({i} : Set ι)) => X j ω)
            (fun ω (j : ({i}ᶜ : Set ι)) => X j ω) P :=
          hi.indepFun_set {i} {i}ᶜ disjoint_compl_right hm
        let φ : (↥({i} : Set ι) → ℝ≥0∞) → ℝ≥0∞ := fun g => g ⟨i, rfl⟩
        let ψ : (↥({i}ᶜ : Set ι) → ℝ≥0∞) → ℝ≥0∞ := fun g => ∑' j : ↥({i}ᶜ : Set ι), g j
        have hφ : Measurable φ :=
          (measurable_pi_apply (⟨i, rfl⟩ : ↥({i} : Set ι)) : Measurable fun g : (↥({i} : Set ι) → ℝ≥0∞) => g ⟨i, rfl⟩)
        have hψ : Measurable ψ :=
          Measurable.tsum (fun j : ↥({i}ᶜ : Set ι) =>
            (measurable_pi_apply j : Measurable fun g : (↥({i}ᶜ : Set ι) → ℝ≥0∞) => g j))
        have hcomp := h_tuple.comp hφ hψ
        have hleft : (φ ∘ fun ω (j : ({i} : Set ι)) => X j ω) = X i := by
          funext ω; simp [φ]
        have hright : (ψ ∘ fun ω (j : ({i}ᶜ : Set ι)) => X j ω) = Y := by
          funext ω; simp [ψ, hY_def]
        rwa [hleft, hright] at hcomp
      set B : Set Ω := {ω | (k : ℝ≥0∞) < X i ω} with hB_def
      have hB_meas : MeasurableSet B := by
        rw [hB_def]
        exact measurableSet_lt measurable_const (hm i)
      have hYset_meas : MeasurableSet {ω | a < Y ω} :=
        measurableSet_lt measurable_const hY_meas
      have hpart : P.restrict A = P.restrict (A ∩ B) + P.restrict (A \ B) := by
        have hdisj : Disjoint (A ∩ B) (A \ B) := by
          rw [Set.disjoint_iff]
          rintro ω ⟨⟨_, hB⟩, ⟨_, hBn⟩⟩
          exact hBn hB
        have hunion : (A ∩ B) ∪ (A \ B) = A := by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
        calc P.restrict A = P.restrict ((A ∩ B) ∪ (A \ B)) := by rw [hunion]
          _ = P.restrict (A ∩ B) + P.restrict (A \ B) :=
              Measure.restrict_union' hdisj (hA_meas.inter hB_meas)
      have hsplit_i : ∫⁻ ω in A, X i ω ∂P =
          (∫⁻ ω in A ∩ B, X i ω ∂P) + (∫⁻ ω in A \ B, X i ω ∂P) := by
        calc ∫⁻ ω in A, X i ω ∂P = ∫⁻ ω, X i ω ∂(P.restrict (A ∩ B) + P.restrict (A \ B)) := by
              rw [← hpart]
          _ = ∫⁻ ω, X i ω ∂(P.restrict (A ∩ B)) + ∫⁻ ω, X i ω ∂(P.restrict (A \ B)) :=
              lintegral_add_measure (X i) _ _
          _ = (∫⁻ ω in A ∩ B, X i ω ∂P) + (∫⁻ ω in A \ B, X i ω ∂P) := rfl
      have hterm1 : ∫⁻ ω in A ∩ B, X i ω ∂P ≤ ∫⁻ ω in B, X i ω ∂P :=
        lintegral_mono_set Set.inter_subset_right
      have hsubset : A \ B ⊆ {ω | a < Y ω} := by
        intro ω hω
        obtain ⟨hAω, hBω⟩ := hω
        change a < Y ω
        have hBω' : X i ω ≤ (k : ℝ≥0∞) := not_lt.mp hBω
        by_contra hle
        have hle' : Y ω ≤ a := not_lt.mp hle
        have : S ω ≤ (k : ℝ≥0∞) + a := by
          rw [hS_split ω]
          exact add_le_add hBω' hle'
        exact not_lt.mpr this hAω
      have hterm2 : ∫⁻ ω in A \ B, X i ω ∂P ≤ ∫⁻ ω in {ω | a < Y ω}, X i ω ∂P :=
        lintegral_mono_set hsubset
      have hprod : ∫⁻ ω in {ω | a < Y ω}, X i ω ∂P
          = (∫⁻ ω, X i ω ∂P) * P {ω | a < Y ω} := by
        have hI_meas : Measurable ({y : ℝ≥0∞ | a < y}.indicator fun _ : ℝ≥0∞ => (1 : ℝ≥0∞)) :=
          Measurable.indicator measurable_const (measurableSet_lt measurable_const measurable_id)
        have hind : IndepFun (X i) (({y : ℝ≥0∞ | a < y}.indicator fun _ : ℝ≥0∞ => (1 : ℝ≥0∞)) ∘ Y) P :=
          hY_indep.comp measurable_id hI_meas
        have hind' : IndepFun (X i) ({ω | a < Y ω}.indicator fun _ : Ω => (1 : ℝ≥0∞)) P := by
          have hI_eq : (({y : ℝ≥0∞ | a < y}.indicator fun _ : ℝ≥0∞ => (1 : ℝ≥0∞)) ∘ Y)
              = {ω | a < Y ω}.indicator fun _ : Ω => (1 : ℝ≥0∞) := by
            funext ω; simp [Set.indicator]
          rw [← hI_eq]
          exact hind
        calc ∫⁻ ω in {ω | a < Y ω}, X i ω ∂P
            = ∫⁻ ω, ({ω | a < Y ω}.indicator (X i)) ω ∂P := (lintegral_indicator hYset_meas (X i)).symm
          _ = ∫⁻ ω, X i ω * ({ω | a < Y ω}.indicator fun _ : Ω => (1 : ℝ≥0∞)) ω ∂P := by
              apply lintegral_congr
              intro ω
              by_cases hω : ω ∈ {ω | a < Y ω} <;> simp [Set.indicator, hω]
          _ = (∫⁻ ω, X i ω ∂P) * ∫⁻ ω, ({ω | a < Y ω}.indicator fun _ : Ω => (1 : ℝ≥0∞)) ω ∂P :=
              lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm i)
                (Measurable.indicator measurable_const hYset_meas) hind'
          _ = (∫⁻ ω, X i ω ∂P) * P {ω | a < Y ω} := by
              rw [lintegral_indicator hYset_meas (fun _ : Ω => (1 : ℝ≥0∞)), setLIntegral_one]
      have hP_bound : P {ω | a < Y ω} ≤ m / a := by
        have hmarkov : P {ω | a ≤ Y ω} ≤ (∫⁻ ω, Y ω ∂P) / a :=
          meas_ge_le_lintegral_div hY_meas.aemeasurable (ne_of_gt ha) (ne_of_lt ha')
        have hmono : P {ω | a < Y ω} ≤ P {ω | a ≤ Y ω} :=
          measure_mono (s := {ω | a < Y ω}) (t := {ω | a ≤ Y ω}) (fun ω (hω : a < Y ω) => le_of_lt hω)
        have hY_le_S : Y ≤ S := fun ω => by
          rw [hS_split ω]
          exact le_add_left le_rfl
        have hY_int : ∫⁻ ω, Y ω ∂P ≤ m := by
          calc ∫⁻ ω, Y ω ∂P ≤ ∫⁻ ω, S ω ∂P := lintegral_mono hY_le_S
            _ = m := hint_S
        exact hmono.trans (hmarkov.trans (ENNReal.div_le_div_right hY_int a))
      have hterm2' : ∫⁻ ω in A \ B, X i ω ∂P ≤ (∫⁻ ω, X i ω ∂P) * (m / a) := by
        rw [hprod] at hterm2
        exact hterm2.trans (mul_le_mul_of_nonneg_left hP_bound zero_le)
      calc ∫⁻ ω in A, X i ω ∂P
          = (∫⁻ ω in A ∩ B, X i ω ∂P) + (∫⁻ ω in A \ B, X i ω ∂P) := hsplit_i
        _ ≤ (∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P)
              + (∫⁻ ω, X i ω ∂P) * (m / a) := add_le_add hterm1 hterm2'
    calc ∫⁻ ω in A, S ω ∂P
        = ∑' i, ∫⁻ ω in A, X i ω ∂P := hLHS
      _ ≤ ∑' i, ((∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P)
              + (∫⁻ ω, X i ω ∂P) * (m / a)) := ENNReal.tsum_le_tsum h_i
      _ = (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P)
              + (∑' i, ∫⁻ ω, X i ω ∂P) * (m / a) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ = (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + m * (m / a) := by
            rw [hm_def]
      _ ≤ (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + ((2 * b : ℝ≥0∞) ^ 2 / a) := by
            exact add_le_add_right (by
              calc m * (m / a) ≤ (2 * b : ℝ≥0∞) * (m / a) :=
                    mul_le_mul_of_nonneg_right hsmall zero_le
                _ ≤ (2 * b : ℝ≥0∞) * ((2 * b : ℝ≥0∞) / a) :=
                    mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right hsmall a) zero_le
                _ = (2 * b : ℝ≥0∞) ^ 2 / a := by rw [div_eq_mul_inv, div_eq_mul_inv, sq]; ring) _
      _ ≤ (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P) + ((2 * b : ℝ≥0∞) ^ 2 / a + 2 * R) := by
            exact add_le_add_right (le_add_right le_rfl) (∑' i, ∫⁻ ω in {ω | (k : ℝ≥0∞) < X i ω}, X i ω ∂P)

end Kallenberg.Internal.ParticleSystems.SumTail
