/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions

/-! # Lipschitz functions of the state; the map x + w

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`. -/

@[expose] public section

open MeasureTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-- A map whose evaluations at every time are measurable for the driver filtration is universally
adapted. -/
theorem isUniversallyAdapted_of_adapted {d r : ℕ}
    {F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)}
    (hF : ∀ t : ℝ≥0, Measurable[driverFiltration d r t] fun p ↦ F p t) :
    IsUniversallyAdapted F := by
  intro μ W _ _ _ t
  exact (hF t).mono ((μ.prod W).le_completionWithin (driverFiltration d r t)
    ((driverFiltration d r).le t)) le_rfl

/-- Check of `IsLipschitzCoefficients` and `HasLinearGrowthCoefficients`: in the diffusion case both
hold if `σ` and `b` are Lipschitz continuous on `ℝ^d`, entry by entry. -/
theorem isLipschitzCoefficients_and_hasLinearGrowthCoefficients_stateFunctional {d r : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0}
    (hσ : ∀ i j, LipschitzWith K fun x ↦ σ x i j) (hb : ∀ i, LipschitzWith K fun x ↦ b x i) :
    IsLipschitzCoefficients (stateFunctional σ) (stateFunctional b) ∧
      HasLinearGrowthCoefficients (stateFunctional σ) (stateFunctional b) := by
  constructor
  · intro _
    refine ⟨K, ?_⟩
    intro t _ x y
    constructor
    · intro i j
      change ‖σ (x t) i j - σ (y t) i j‖ₑ ≤ (K : ℝ≥0∞) * (x - y).runningNorm t
      rw [← edist_eq_enorm_sub]
      refine ((hσ i j).edist_le_mul (x t) (y t)).trans ?_
      have hxy : edist (x t) (y t) = ‖(x - y) t‖ₑ := by
        rw [edist_eq_enorm_sub]
        congr 1
      rw [hxy]
      exact mul_le_mul_right (le_iSup₂ (f := fun s (_ : s ≤ t) => ‖(x - y) s‖ₑ) t le_rfl)
        (K : ℝ≥0∞)
    · intro i
      change ‖b (x t) i - b (y t) i‖ₑ ≤ (K : ℝ≥0∞) * (x - y).runningNorm t
      rw [← edist_eq_enorm_sub]
      refine ((hb i).edist_le_mul (x t) (y t)).trans ?_
      have hxy : edist (x t) (y t) = ‖(x - y) t‖ₑ := by
        rw [edist_eq_enorm_sub]
        congr 1
      rw [hxy]
      exact mul_le_mul_right (le_iSup₂ (f := fun s (_ : s ≤ t) => ‖(x - y) s‖ₑ) t le_rfl)
        (K : ℝ≥0∞)
  · intro _
    let S : ℝ≥0 := (∑ i : Fin d, ∑ j : Fin r, ‖σ 0 i j‖₊) + ∑ i : Fin d, ‖b 0 i‖₊
    let C : ℝ≥0 := K + S
    refine ⟨C, ?_⟩
    intro t _ x
    have hx_norm : ‖x t‖ₑ ≤ x.runningNorm t := by
      rw [runningNorm]
      exact le_iSup₂ (f := fun s (_ : s ≤ t) => ‖x s‖ₑ) t le_rfl
    have hK : K ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_right zero_le
    have hσ0 : ∀ i j, ‖σ 0 i j‖₊ ≤ C := by
      intro i j
      have hinner : ‖σ 0 i j‖₊ ≤ ∑ i' : Fin d, ∑ j' : Fin r, ‖σ 0 i' j'‖₊ := by
        refine (Finset.single_le_sum (f := fun j' => ‖σ 0 i j'‖₊) (s := Finset.univ)
          (fun _ _ => zero_le) (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum (f := fun i' => ∑ j' : Fin r, ‖σ 0 i' j'‖₊) (s := Finset.univ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ i)
      have hSσ : (∑ i' : Fin d, ∑ j' : Fin r, ‖σ 0 i' j'‖₊) ≤ S := by
        dsimp [S]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => zero_le)
      calc ‖σ 0 i j‖₊ ≤ S := hinner.trans hSσ
        _ ≤ K + S := le_add_of_nonneg_left zero_le
        _ = C := rfl
    have hb0 : ∀ i, ‖b 0 i‖₊ ≤ C := by
      intro i
      have hinner : ‖b 0 i‖₊ ≤ ∑ i' : Fin d, ‖b 0 i'‖₊ :=
        Finset.single_le_sum (f := fun i' => ‖b 0 i'‖₊) (s := Finset.univ)
          (fun _ _ => zero_le) (Finset.mem_univ i)
      have hSb : (∑ i' : Fin d, ‖b 0 i'‖₊) ≤ S := by
        dsimp [S]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => zero_le)
      calc ‖b 0 i‖₊ ≤ S := hinner.trans hSb
        _ ≤ K + S := le_add_of_nonneg_left zero_le
        _ = C := rfl
    constructor
    · intro i j
      have hdiff : ‖σ (x t) i j - σ 0 i j‖ₑ ≤ (K : ℝ≥0∞) * x.runningNorm t := by
        rw [← edist_eq_enorm_sub]
        refine ((hσ i j).edist_le_mul (x t) 0).trans ?_
        have h0 : edist (x t) (0 : Fin d → ℝ) = ‖x t‖ₑ := by
          rw [edist_eq_enorm_sub]
          simp
        rw [h0]
        exact mul_le_mul_right hx_norm (K : ℝ≥0∞)
      have hsplit : ‖σ (x t) i j‖ₑ ≤ ‖σ (x t) i j - σ 0 i j‖ₑ + ‖σ 0 i j‖ₑ := by
        have h := enorm_add_le (σ (x t) i j - σ 0 i j) (σ 0 i j)
        simpa using h
      calc ‖σ (x t) i j‖ₑ
          ≤ ‖σ (x t) i j - σ 0 i j‖ₑ + ‖σ 0 i j‖ₑ := hsplit
        _ ≤ (K : ℝ≥0∞) * x.runningNorm t + ‖σ 0 i j‖ₑ := add_le_add hdiff le_rfl
        _ = (K : ℝ≥0∞) * x.runningNorm t + (‖σ 0 i j‖₊ : ℝ≥0∞) := by rw [enorm_eq_nnnorm]
        _ ≤ (C : ℝ≥0∞) * x.runningNorm t + (C : ℝ≥0∞) := by
              exact add_le_add (mul_le_mul_left (ENNReal.coe_le_coe.2 hK) (x.runningNorm t))
                (ENNReal.coe_le_coe.2 (hσ0 i j))
        _ = (C : ℝ≥0∞) * (1 + x.runningNorm t) := by
              rw [mul_add, mul_one, add_comm]
    · intro i
      have hdiff : ‖b (x t) i - b 0 i‖ₑ ≤ (K : ℝ≥0∞) * x.runningNorm t := by
        rw [← edist_eq_enorm_sub]
        refine ((hb i).edist_le_mul (x t) 0).trans ?_
        have h0 : edist (x t) (0 : Fin d → ℝ) = ‖x t‖ₑ := by
          rw [edist_eq_enorm_sub]
          simp
        rw [h0]
        exact mul_le_mul_right hx_norm (K : ℝ≥0∞)
      have hsplit : ‖b (x t) i‖ₑ ≤ ‖b (x t) i - b 0 i‖ₑ + ‖b 0 i‖ₑ := by
        have h := enorm_add_le (b (x t) i - b 0 i) (b 0 i)
        simpa using h
      calc ‖b (x t) i‖ₑ
          ≤ ‖b (x t) i - b 0 i‖ₑ + ‖b 0 i‖ₑ := hsplit
        _ ≤ (K : ℝ≥0∞) * x.runningNorm t + ‖b 0 i‖ₑ := add_le_add hdiff le_rfl
        _ = (K : ℝ≥0∞) * x.runningNorm t + (‖b 0 i‖₊ : ℝ≥0∞) := by rw [enorm_eq_nnnorm]
        _ ≤ (C : ℝ≥0∞) * x.runningNorm t + (C : ℝ≥0∞) := by
              exact add_le_add (mul_le_mul_left (ENNReal.coe_le_coe.2 hK) (x.runningNorm t))
                (ENNReal.coe_le_coe.2 (hb0 i))
        _ = (C : ℝ≥0∞) * (1 + x.runningNorm t) := by
              rw [mul_add, mul_one, add_comm]

/-- Check of `IsUniversallyAdapted`: the map `F(x, w) = x + w`, which gives the solutions of
`dX = dB`, is measurable and universally adapted. -/
theorem exists_isUniversallyAdapted_add (d : ℕ) :
    ∃ F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ),
      (∀ x w t i, F (x, w) t i = x i + w t i) ∧ Measurable F ∧ IsUniversallyAdapted F := by
  let F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ) :=
    fun p => ⟨fun t i => p.1 i + p.2 t i,
      continuous_pi fun i => continuous_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp p.2.continuous)⟩
  have hadapted : ∀ t : ℝ≥0,
      Measurable[driverFiltration d d t] (fun p ↦ F p t) := by
    intro t
    refine (@measurable_pi_iff ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (Fin d)
      (fun _ => ℝ) (driverFiltration d d t) (fun _ => inferInstance)
      (fun p => F p t)).2 ?_
    intro i
    change Measurable[driverFiltration d d t]
      (fun p : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => p.1 i + p.2 t i)
    have hfst : @Measurable _ (Fin d → ℝ) (driverFiltration d d t) _ Prod.fst := by
      apply Measurable.of_comap_le
      dsimp [driverFiltration]
      exact le_sup_left
    have h1 : Measurable[driverFiltration d d t]
        (fun p : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => p.1 i) :=
      (measurable_pi_apply i).comp hfst
    have h_eval : Measurable[evalFiltration (EuclideanSpace ℝ (Fin d)) t]
        (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => w t) := by
      apply Measurable.of_comap_le
      dsimp [evalFiltration, Filtration.induced]
      exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) =>
        MeasurableSpace.comap (fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) => x s) inferInstance)
        t le_rfl
    have h_snd : @Measurable ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
        (C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
        (driverFiltration d d t) (evalFiltration (EuclideanSpace ℝ (Fin d)) t) Prod.snd := by
      apply Measurable.of_comap_le
      dsimp [driverFiltration]
      exact le_sup_right
    have hw : Measurable[driverFiltration d d t]
        (fun p : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => p.2 t) :=
      h_eval.comp h_snd
    have hw_e : Measurable[driverFiltration d d t]
        (fun p : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) =>
          EuclideanSpace.equiv (Fin d) ℝ (p.2 t)) :=
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.comp hw
    have h2 : Measurable[driverFiltration d d t]
        (fun p : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => p.2 t i) :=
      (measurable_pi_apply i).comp hw_e
    exact h1.add h2
  have hF_meas : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact (hadapted t).mono ((driverFiltration d d).le t) le_rfl
  have hF_univ : IsUniversallyAdapted F := isUniversallyAdapted_of_adapted hadapted
  exact ⟨F, fun _ _ _ _ => rfl, hF_meas, hF_univ⟩

end Kallenberg.Internal.StochasticEquations
