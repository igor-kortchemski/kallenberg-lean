/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation

/-! # Auxiliary results ([kallenberg2021], 18.21 (i): the Fisk–Stratonovich form of Itô's formula)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section StratonovichFormula

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.21 (i) (Fisk, Stratonovich): for a continuous semi-martingale `X`
in `ℝ^d` and `f` of class `C³`, the processes `∂_i f (X)` are continuous semi-martingales, and
`f (X_t) = f (X_0) + ∑_i ∫_0^t ∂_i f (X) ∘ dX^i`, almost surely at all times together. -/
theorem stratonovich_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) :
    (∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ partialDeriv i f (X t ω)) ∧
      ∀ J : Fin d → ℝ≥0 → Ω → ℝ,
        (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (X t ω)) (J i)) →
          Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω := by
  classical
  have hsm_g : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ partialDeriv i f (X t ω) := by
    intro i
    exact isContinuousSemimartingale_comp h𝓕 hX (contDiff_partialDeriv i hf (by norm_num))
  refine ⟨hsm_g, ?_⟩
  intro J hJ
  choose C hC using fun i j =>
    (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX i) (hX j)).1
  have hJ' : ∀ i, ∃ I K : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i)
        (fun t ω ↦ partialDeriv i f (X t ω)) I ∧
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ partialDeriv i f (X t ω))
        (fun t ω ↦ X t ω i) K ∧
      Indistinguishable P (J i) fun t ω ↦ I t ω + K t ω / 2 := fun i => hJ i
  choose I K hIK using hJ'
  have hI : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (X t ω)) (I i) := fun i => (hIK i).1
  have hKcov : ∀ i, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ partialDeriv i f (X t ω)) (fun t ω ↦ X t ω i) (K i) :=
    fun i => (hIK i).2.1
  have hJind : ∀ i, Indistinguishable P (J i) fun t ω ↦ I i t ω + K i t ω / 2 :=
    fun i => (hIK i).2.2
  let D : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦
    ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j (partialDeriv i f) (X s ω)) (C j i) t ω
  have hDcov : ∀ i, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ partialDeriv i f (X t ω)) (fun t ω ↦ X t ω i) (D i) := by
    intro i
    exact isSemimartingaleCovariation_comp h𝓕 hX (contDiff_partialDeriv i hf (by norm_num))
      (hX i) (fun j => hC j i)
  have hKD : ∀ i, Indistinguishable P (K i) (D i) := fun i =>
    (exists_isSemimartingaleCovariation_and_unique h𝓕 (hsm_g i) (hX i)).2
      (K i) (D i) (hKcov i) (hDcov i)
  have hJD : ∀ i, Indistinguishable P (J i) fun t ω ↦ I i t ω + D i t ω / 2 := by
    intro i
    have hIKD : Indistinguishable P (fun t ω ↦ I i t ω + K i t ω / 2)
        (fun t ω ↦ I i t ω + D i t ω / 2) := by
      filter_upwards [hKD i] with ω hω t
      rw [hω t]
    exact (hJind i).trans hIKD
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hito := ito_formula h𝓕 hX hf2 hI hC
  have hRHS : Indistinguishable P
      (fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω)
      (fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i, ∀ t, J i t ω = I i t ω + D i t ω / 2 := ae_all_iff.mpr hJD
    filter_upwards [hall] with ω hω t
    have hDsum : (∑ i : Fin d, D i t ω) =
        ∑ i : Fin d, ∑ j : Fin d,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
      change (∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun s ω ↦ partialDeriv j (partialDeriv i f) (X s ω)) (C j i) t ω) = _
      exact Finset.sum_comm
    calc
      f (X 0 ω) + ∑ i, I i t ω +
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
            (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω
          = f (X 0 ω) + (∑ i, I i t ω +
              (∑ i, ∑ j, finiteVariationIntegral
                (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) / 2) := by ring
      _ = f (X 0 ω) + (∑ i, I i t ω + (∑ i, D i t ω) / 2) := by rw [hDsum]
      _ = f (X 0 ω) + (∑ i, I i t ω + ∑ i, D i t ω / 2) := by rw [Finset.sum_div]
      _ = f (X 0 ω) + ∑ i, (I i t ω + D i t ω / 2) := by rw [Finset.sum_add_distrib]
      _ = f (X 0 ω) + ∑ i, J i t ω := by
        rw [Finset.sum_congr rfl fun i _ => (hω i t).symm]
  exact hito.trans hRHS

end StratonovichFormula

end Kallenberg.Internal.StochasticCalculus
