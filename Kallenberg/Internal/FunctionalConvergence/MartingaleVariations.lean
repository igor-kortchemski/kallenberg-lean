/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.EmbeddingClocks
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties

/-! # Auxiliary results

The two variations compensate the square of a martingale; pull-back to an extension.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.DiscreteVariations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}

/-- The conditional second moment of a martingale increment is the conditional expectation of the
increment of its square. -/
theorem condExp_sq_sub_eq (hM : Martingale M 𝓕 P)
    (h2 : ∀ n, MemLp (M n) 2 P) (k : ℕ) :
    P[fun ω ↦ M (k + 1) ω ^ 2 - M k ω ^ 2 | 𝓕 k] =ᵐ[P]
      P[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | 𝓕 k] := by
  let D : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
  have hD2 : MemLp D 2 P := (h2 (k + 1)).sub (h2 k)
  have hD_int : Integrable D P := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hMD_int : Integrable (M k * D) P := (h2 k).integrable_mul hD2
  have hcondD : P[D | 𝓕 k] =ᵐ[P] 0 := by
    calc
      P[D | 𝓕 k] =ᵐ[P] P[M (k + 1) | 𝓕 k] - P[M k | 𝓕 k] :=
        condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (𝓕 k)
      _ =ᵐ[P] M k - M k := (hM.condExp_ae_eq k.le_succ).sub (hM.condExp_ae_eq le_rfl)
      _ =ᵐ[P] 0 := by simp
  have hcross : P[M k * D | 𝓕 k] =ᵐ[P] 0 := by
    calc
      P[M k * D | 𝓕 k] =ᵐ[P] M k * P[D | 𝓕 k] :=
        condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable k) hMD_int hD_int
      _ =ᵐ[P] 0 := by filter_upwards [hcondD] with ω hω; simp [hω]
  calc
    P[fun ω ↦ M (k + 1) ω ^ 2 - M k ω ^ 2 | 𝓕 k] =ᵐ[P]
        P[fun ω ↦ D ω ^ 2 + M k ω * D ω + M k ω * D ω | 𝓕 k] := by
      apply condExp_congr_ae
      filter_upwards [] with ω
      dsimp [D]
      ring
    _ =ᵐ[P] P[fun ω ↦ D ω ^ 2 + M k ω * D ω | 𝓕 k] + P[M k * D | 𝓕 k] :=
      condExp_add (hD2.integrable_sq.add hMD_int) hMD_int (𝓕 k)
    _ =ᵐ[P] (P[fun ω ↦ D ω ^ 2 | 𝓕 k] + P[M k * D | 𝓕 k]) + P[M k * D | 𝓕 k] :=
      (condExp_add hD2.integrable_sq hMD_int (𝓕 k)).add EventuallyEq.rfl
    _ =ᵐ[P] P[fun ω ↦ D ω ^ 2 | 𝓕 k] := by
      filter_upwards [hcross] with ω hω
      simp only [Pi.add_apply, Pi.zero_apply] at hω ⊢
      rw [hω]
      ring

/-- Taking the real part of the conditional extended second moment gives the ordinary conditional
second moment. -/
theorem toReal_condLExp_enorm_sq
    (h2 : ∀ n, MemLp (M n) 2 P) (k : ℕ) :
    (fun ω ↦ (P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k] ω).toReal) =ᵐ[P]
      P[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | 𝓕 k] := by
  let D : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
  have hD2 : MemLp D 2 P := (h2 (k + 1)).sub (h2 k)
  have hfin : ∫⁻ ω, ‖D ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    rw [show (fun ω ↦ ‖D ω‖ₑ ^ 2) = (fun ω ↦ ‖D ω ^ 2‖ₑ) by funext ω; simp]
    exact hD2.integrable_sq.2.ne
  have hmeas : AEMeasurable (fun ω ↦ ‖D ω‖ₑ ^ 2) P := hD2.aestronglyMeasurable.enorm.pow_const 2
  have h := toReal_condLExp (𝓕 k) hmeas hfin
  apply h.trans
  apply condExp_congr_ae
  filter_upwards [] with ω
  simp [D, Real.enorm_eq_ofReal_abs, sq_abs]

/-- For a square-integrable martingale, the real predictable variation is Doob's predictable part of
its square. -/
theorem toReal_discretePredictableVariation_ae_eq_predictablePart [IsProbabilityMeasure P]
    (hM : Martingale M 𝓕 P) (h2 : ∀ n, MemLp (M n) 2 P) (n : ℕ) :
    (fun ω ↦ (discretePredictableVariation 𝓕 P M n ω).toReal) =ᵐ[P]
      predictablePart (fun n ω ↦ M n ω ^ 2) 𝓕 P n := by
  have hfin (k : ℕ) : ∫⁻ ω, ‖M (k + 1) ω - M k ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    have hD2 : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P := (h2 (k + 1)).sub (h2 k)
    rw [show (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) =
        (fun ω ↦ ‖(M (k + 1) ω - M k ω) ^ 2‖ₑ) by funext ω; simp]
    exact hD2.integrable_sq.2.ne
  have hterm (k : ℕ) :
      (fun ω ↦ (P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k] ω).toReal) =ᵐ[P]
        P[fun ω ↦ M (k + 1) ω ^ 2 - M k ω ^ 2 | 𝓕 k] :=
    (toReal_condLExp_enorm_sq h2 k).trans (condExp_sq_sub_eq hM h2 k).symm
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k] ω ≠ ∞ ∧
        (P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k] ω).toReal =
          P[fun ω ↦ M (k + 1) ω ^ 2 - M k ω ^ 2 | 𝓕 k] ω :=
    ae_all_iff.2 fun k ↦ (condLExp_ne_top (hfin k)).and (hterm k)
  filter_upwards [hall] with ω hω
  simp only [discretePredictableVariation, predictablePart, Finset.sum_apply]
  rw [ENNReal.toReal_sum fun k _ ↦ (hω k).1]
  exact Finset.sum_congr rfl fun k _ ↦ (hω k).2

/-- Both discrete variations compensate the square of a square-integrable martingale. -/
theorem martingale_sq_sub_discreteQuadraticVariation_and_discretePredictableVariation
    [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (h2 : ∀ n, MemLp (M n) 2 P) :
    Martingale (fun n ω ↦ M n ω ^ 2 - (discreteQuadraticVariation M n ω).toReal) 𝓕 P ∧
      Martingale (fun n ω ↦ M n ω ^ 2 - (discretePredictableVariation 𝓕 P M n ω).toReal) 𝓕 P := by
  have hSq : StronglyAdapted 𝓕 (fun n ω ↦ M n ω ^ 2) := fun n ↦
    (hM.stronglyMeasurable n).pow 2
  have hQ : StronglyAdapted 𝓕 (fun n ω ↦ (discreteQuadraticVariation M n ω).toReal) :=
    fun n ↦ (adapted_discreteQuadraticVariation hM.stronglyAdapted.adapted n).ennreal_toReal.stronglyMeasurable
  have hP : StronglyAdapted 𝓕 (fun n ω ↦ (discretePredictableVariation 𝓕 P M n ω).toReal) :=
    fun n ↦ (adapted_discretePredictableVariation 𝓕 P M n).ennreal_toReal.stronglyMeasurable
  have hQint (n : ℕ) : Integrable (fun ω ↦ (discreteQuadraticVariation M n ω).toReal) P := by
    simp_rw [toReal_discreteQuadraticVariation]
    exact integrable_finsetSum _ fun k _ ↦ ((h2 (k + 1)).sub (h2 k)).integrable_sq
  have hmartQ : Martingale (fun n ω ↦ M n ω ^ 2 - (discreteQuadraticVariation M n ω).toReal) 𝓕 P := by
    apply martingale_of_condExp_sub_eq_zero_nat (hSq.sub hQ)
      (fun n ↦ (h2 n).integrable_sq.sub (hQint n))
    intro k
    have hD2 : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P := (h2 (k + 1)).sub (h2 k)
    have halg : (((fun ω ↦ M (k + 1) ω ^ 2) -
          fun ω ↦ (discreteQuadraticVariation M (k + 1) ω).toReal) -
        ((fun ω ↦ M k ω ^ 2) - fun ω ↦ (discreteQuadraticVariation M k ω).toReal)) =
        (fun ω ↦ (M (k + 1) ω ^ 2 - M k ω ^ 2) - (M (k + 1) ω - M k ω) ^ 2) := by
      funext ω
      simp only [Pi.sub_apply]
      rw [toReal_discreteQuadraticVariation, toReal_discreteQuadraticVariation, Finset.sum_range_succ]
      ring
    change P[((fun ω ↦ M (k + 1) ω ^ 2) - fun ω ↦ (discreteQuadraticVariation M (k + 1) ω).toReal) -
      ((fun ω ↦ M k ω ^ 2) - fun ω ↦ (discreteQuadraticVariation M k ω).toReal) | 𝓕 k] =ᵐ[P] 0
    rw [halg]
    calc
      P[fun ω ↦ (M (k + 1) ω ^ 2 - M k ω ^ 2) - (M (k + 1) ω - M k ω) ^ 2 | 𝓕 k] =ᵐ[P]
          P[fun ω ↦ M (k + 1) ω ^ 2 - M k ω ^ 2 | 𝓕 k] -
            P[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | 𝓕 k] :=
        condExp_sub ((h2 (k + 1)).integrable_sq.sub (h2 k).integrable_sq) hD2.integrable_sq (𝓕 k)
      _ =ᵐ[P] 0 := by
        filter_upwards [condExp_sq_sub_eq hM h2 k] with ω hω
        simp only [Pi.sub_apply, Pi.zero_apply, hω, sub_self]
  refine ⟨hmartQ, ?_⟩
  have hdoob : Martingale (martingalePart (fun n ω ↦ M n ω ^ 2) 𝓕 P) 𝓕 P :=
    martingale_martingalePart hSq fun n ↦ (h2 n).integrable_sq
  apply hdoob.congr (hSq.sub hP)
  intro n
  filter_upwards [toReal_discretePredictableVariation_ae_eq_predictablePart hM h2 n] with ω hω
  simp only [martingalePart, Pi.sub_apply]
  rw [hω]

/-- Subtracting the initial value from a martingale gives a martingale. -/
theorem martingale_sub_initial [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) :
    Martingale (fun k ω ↦ M k ω - M 0 ω) 𝓕 P :=
  hM.sub (martingale_const_fun 𝓕 P (hM.stronglyMeasurable 0) (hM.integrable 0))

/-- A martingale pulls back along a measure-preserving map to the pulled-back filtration. -/
theorem martingale_comp_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) (hM : Martingale M 𝓕 P) :
    Martingale (fun n ω ↦ M n (π ω)) (𝓕.comap π hπ.measurable) P' := by
  refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (hM.stronglyMeasurable n).comp_measurable (comap_measurable π)
  · change P'[(M j) ∘ π | (𝓕 i).comap π] =ᵐ[P'] M i ∘ π
    calc
      P'[(M j) ∘ π | (𝓕 i).comap π] =ᵐ[P'] (P[M j | 𝓕 i]) ∘ π :=
        Kallenberg.Internal.BrownianCalculus.condExp_comp_of_measurePreserving (𝓕.le i) hπ (hM.integrable j)
      _ =ᵐ[P'] M i ∘ π := hπ.quasiMeasurePreserving.ae_eq_comp (hM.condExp_ae_eq hij)

/-- The predictable variation pulls back almost surely along a measure-preserving map,
simultaneously at all times. -/
theorem discretePredictableVariation_comp_ae_eq {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) (hM : ∀ n, Measurable (M n)) :
    ∀ᵐ ω ∂P', ∀ n : ℕ,
      discretePredictableVariation (𝓕.comap π hπ.measurable) P' (fun n ω ↦ M n (π ω)) n ω =
        discretePredictableVariation 𝓕 P M n (π ω) := by
  have hterm (k : ℕ) :
      P'⁻[fun ω ↦ ‖M (k + 1) (π ω) - M k (π ω)‖ₑ ^ 2 | (𝓕 k).comap π] =ᵐ[P']
        (P⁻[fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2 | 𝓕 k]) ∘ π := by
    change P'⁻[(fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ∘ π | (𝓕 k).comap π] =ᵐ[P'] _
    apply Kallenberg.Internal.ErgodicTheory.condLExp_comp_measurePreserving (𝓕.le k) hπ
    exact ((hM (k + 1)).sub (hM k)).enorm.pow_const 2
  filter_upwards [ae_all_iff.2 hterm] with ω hω
  intro n
  simp only [discretePredictableVariation]
  apply Finset.sum_congr rfl
  intro k _
  exact hω k

/-- Subtracting a time-independent function does not change quadratic variation. -/
theorem discreteQuadraticVariation_sub_const (M : ℕ → Ω → ℝ) (c : Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteQuadraticVariation (fun n ω ↦ M n ω - c ω) n ω = discreteQuadraticVariation M n ω := by
  simp only [discreteQuadraticVariation, sub_sub_sub_cancel_right]

/-- Subtracting a time-independent function does not change predictable variation. -/
theorem discretePredictableVariation_sub_const (M : ℕ → Ω → ℝ) (c : Ω → ℝ) (n : ℕ) (ω : Ω) :
    discretePredictableVariation 𝓕 P (fun n ω ↦ M n ω - c ω) n ω = discretePredictableVariation 𝓕 P M n ω := by
  simp only [discretePredictableVariation, sub_sub_sub_cancel_right]

end Kallenberg.Internal.FunctionalConvergence
