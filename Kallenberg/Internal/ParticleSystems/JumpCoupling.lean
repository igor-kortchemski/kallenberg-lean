/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
-- `import all` for the private `isPoissonProcess_id_of_isPoissonProcess`, `part`
import all Kallenberg.Internal.PointProcesses.PoissonKernelExistence
-- `import all` for the private `measurableSet_singleton_zero_measure`
import all Kallenberg.Internal.ParticleSystems.CompoundLaws

/-! # Auxiliary results: Coupling one jump with its Poisson companion

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`.

The law `L` of a random measure and the law `Q` of the associated compound Poisson process have a
common part `R`, whose missing mass is at most the square of `L {0}ᶜ`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.ParticleSystems.JumpCoupling

open Kallenberg.Internal.PointProcesses.FiniteModel

variable {S : Type*} [MeasurableSpace S]

/-- Lower bound for the law of the superposition of a Poisson process with finite intensity `Λ` on
the space of measures: only the configurations with no point, which give `δ₀`, and with exactly one
point, which give `Λ`, are kept. -/
private theorem smul_dirac_add_le_map_join (Λ : Measure (Measure S)) [IsFiniteMeasure Λ] :
    ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal)) • (Measure.dirac 0 + Λ) ≤
      ((finP Λ).map finEta).map Measure.join := by
  rw [Measure.map_map Measure.measurable_join finEta_measurable]
  by_cases hΛ : Λ = 0
  · subst hΛ
    have hP : finP (0 : Measure (Measure S)) = Measure.dirac (Sum.inl ()) := by simp [finP]
    rw [hP, Measure.map_dirac' (Measure.measurable_join.comp finEta_measurable)]
    simp [finEta]
  have := isProbabilityMeasure_finProbNonzero Λ hΛ
  have hq0 : Λ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hΛ
  have hq : Λ Set.univ ≠ ∞ := measure_ne_top Λ _
  have hP : finP Λ = ((Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero Λ)).prod
      (poissonMeasure (Λ Set.univ).toNNReal)).map Sum.inr := by
    simp [finP, hΛ, finBaseProb]
  have hF : Measurable (Measure.join ∘ finEta (S := Measure S)) := Measure.measurable_join.comp finEta_measurable
  rw [hP, Measure.map_map hF measurable_inr]
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply (hF.comp measurable_inr) hA]
  set M := Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero Λ) with hM
  set N := poissonMeasure (Λ Set.univ).toNNReal with hN
  set c := ENNReal.ofReal (Real.exp (-(Λ Set.univ).toReal)) with hc
  -- the two rectangles
  have hsub : ({_x : ℕ → Measure S | (0 : Measure S) ∈ A} ×ˢ ({0} : Set ℕ)) ∪
      (((fun x : ℕ → Measure S ↦ x 0) ⁻¹' A) ×ˢ ({1} : Set ℕ)) ⊆
      ((Measure.join ∘ finEta) ∘ Sum.inr) ⁻¹' A := by
    rintro ⟨x, n⟩ (⟨hx, hn⟩ | ⟨hx, hn⟩)
    · obtain rfl : n = 0 := hn
      simpa [finEta] using hx
    · obtain rfl : n = 1 := hn
      simpa [finEta, Measure.join_dirac] using hx
  have hdisj : Disjoint ({_x : ℕ → Measure S | (0 : Measure S) ∈ A} ×ˢ ({0} : Set ℕ))
      (((fun x : ℕ → Measure S ↦ x 0) ⁻¹' A) ×ˢ ({1} : Set ℕ)) :=
    Set.disjoint_prod.2 (Or.inr (by simp))
  have hmeas : MeasurableSet (((fun x : ℕ → Measure S ↦ x 0) ⁻¹' A) ×ˢ ({1} : Set ℕ)) :=
    ((measurable_pi_apply 0) hA).prod (measurableSet_singleton 1)
  have hzero : M {_x : ℕ → Measure S | (0 : Measure S) ∈ A} = Measure.dirac (0 : Measure S) A := by
    rw [Measure.dirac_apply' _ hA]
    by_cases h : (0 : Measure S) ∈ A <;> simp [h]
  have hone : M ((fun x : ℕ → Measure S ↦ x 0) ⁻¹' A) = (Λ Set.univ)⁻¹ * Λ A := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hA, hM, Measure.infinitePi_map_eval]
    simp [finProbNonzero]
  have hN0 : N {0} = c := by
    rw [hN, poissonMeasure_singleton]
    simp [hc, ENNReal.toReal]
  have hN1 : N {1} = c * Λ Set.univ := by
    rw [hN, poissonMeasure_singleton]
    have h : Real.exp (-((Λ Set.univ).toNNReal : ℝ)) * ((Λ Set.univ).toNNReal : ℝ) ^ 1 / (Nat.factorial 1 : ℝ) =
        Real.exp (-(Λ Set.univ).toReal) * (Λ Set.univ).toReal := by
      simp [ENNReal.toReal]
    rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hq]
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [measure_union hdisj hmeas, Measure.prod_prod, Measure.prod_prod, hzero, hone, hN0, hN1,
    Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_add, mul_comm (Measure.dirac 0 A)]
  congr 1
  calc c * Λ A = c * Λ A * ((Λ Set.univ)⁻¹ * Λ Set.univ) := by rw [ENNReal.inv_mul_cancel hq0 hq, mul_one]
    _ = (Λ Set.univ)⁻¹ * Λ A * (c * Λ Set.univ) := by ring

/-- Let `L` be the law of a random measure. There is a law `Q` of a compound Poisson process with
characteristic measure `L`, and a measure `R` below both `L` and `Q`, such that the mass missing
from `R` is at most the square of the probability `L {0}ᶜ` that the random measure is not zero. -/
theorem common {S : Type*} [MeasurableSpace S] (L : Measure (Measure S)) [IsProbabilityMeasure L] :
    ∃ Q R : Measure (Measure S), IsProbabilityMeasure Q ∧ IsCompoundPoissonRandomMeasure (fun μ ↦ μ) L Q ∧
      R ≤ L ∧ R ≤ Q ∧ 1 - R Set.univ ≤ L {0}ᶜ * L {0}ᶜ := by
  have h0 : MeasurableSet ({0} : Set (Measure S)) := measurableSet_singleton_zero_measure
  have := isProbabilityMeasure_finP (L.restrict {0}ᶜ)
  have : IsProbabilityMeasure ((finP (L.restrict {0}ᶜ)).map finEta) :=
    (Measure.isProbabilityMeasure_map_iff finEta_measurable.aemeasurable).2 inferInstance
  have hQ := smul_dirac_add_le_map_join (L.restrict {0}ᶜ)
  rw [Measure.restrict_apply_univ] at hQ
  set q := L {0}ᶜ with hq
  set c := ENNReal.ofReal (Real.exp (-q.toReal)) with hc
  have hqtop : q ≠ ∞ := measure_ne_top L _
  have hpq : L {0} + q = 1 := prob_add_prob_compl h0
  have hcq : 1 ≤ c + q := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (Real.exp (-q.toReal) + q.toReal) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-q.toReal)])
      _ = c + q := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqtop]
  have hpc : L {0} ≤ c := (ENNReal.add_le_add_iff_right hqtop).1 (hpq.trans_le hcq)
  have hc1 : c ≤ 1 := ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by simp))
  refine ⟨((finP (L.restrict {0}ᶜ)).map finEta).map Measure.join, L.restrict {0} + c • L.restrict {0}ᶜ,
    (Measure.isProbabilityMeasure_map_iff Measure.measurable_join.aemeasurable).2 inferInstance, ⟨measurable_id, _, inferInstance,
      Kallenberg.Internal.PointProcesses.isPoissonProcess_id_of_isPoissonProcess (finite_isPoissonProcess _),
      ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩, ?_, ?_, ?_⟩
  · refine Measure.le_iff.2 fun A hA ↦ ?_
    conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := L) h0]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    gcongr
    exact mul_le_of_le_one_left' hc1
  · refine le_trans (Measure.le_iff.2 fun A hA ↦ ?_) hQ
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_add]
    gcongr
    rw [Measure.restrict_apply hA, Measure.dirac_apply' _ hA]
    by_cases h : (0 : Measure S) ∈ A
    · simpa [h, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)] using hpc
    · simp [Set.inter_singleton_eq_empty.2 h]
  · rw [tsub_le_iff_right, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, smul_eq_mul, ← hq]
    calc (1 : ℝ≥0∞) = L {0} + 1 * q := by rw [one_mul, hpq]
      _ ≤ L {0} + (c + q) * q := by gcongr
      _ = q * q + (L {0} + c * q) := by ring

end Kallenberg.Internal.ParticleSystems.JumpCoupling
