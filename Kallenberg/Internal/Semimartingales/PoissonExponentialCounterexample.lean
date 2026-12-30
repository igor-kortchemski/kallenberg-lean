/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PoissonNormCounterexample
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Kallenberg.Internal.Semimartingales.PoissonQuadraticVariation
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # The exponential inequality fails for jumps below −1

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ExponentialInequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- [kallenberg2021], Lemma 20.19, for the process `X`, does not hold for any `c > 1`, where
`f (c) = ∞`, with the convention `∞ · 0 = 0`. For example, let `N` be a Poisson process of rate `1`,
and `M_t = c (t - N_t)`. The jumps are `-c`, and `[M] = c² N`. So `X_t = exp (c t)` where `N_t = 0`,
and `X_t = 0` elsewhere, and `E X_t = exp ((c - 1) t) > 1 = X_0` for `t > 0`. -/
theorem exists_not_supermartingale_exp_indicator {c : ℝ} (hc : 1 < c) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (M Q : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsLocalMartingale 𝓕 P M ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧ (∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) ∧
          IsOptionalCovariation 𝓕 P M M Q ∧
            ¬ Supermartingale (fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω) 𝓕 P := by
  obtain ⟨Ω, m, P, 𝓕, N, hP, h𝓕rc, h𝓕comp, hN, hind⟩ :=
    exists_isPoissonCounting_hasIndepFutureIncrements 1
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (N t ω : ℝ) - ((1 : ℝ≥0) : ℝ) * (t : ℝ)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ (-c) * L t ω
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ c ^ 2 * (N t ω : ℝ)
  have hL_eq : ∀ (t : ℝ≥0) (ω : Ω), L t ω = (N t ω : ℝ) - (t : ℝ) := by
    intro t ω
    simp [L]
  have hLbase := isPredictableCovariation_sub_of_isPoissonCounting (c := 1) hN hind
  have hLloc : IsLocalL2Martingale 𝓕 P L := hLbase.1
  have hLlm_cad := isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕comp hLloc hLloc
  have hLlm : IsLocalMartingale 𝓕 P L := hLlm_cad.1.1
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := hLlm_cad.1.2.1
  have hLcov : IsOptionalCovariation 𝓕 P L L (fun t ω ↦ (N t ω : ℝ)) :=
    isOptionalCovariation_sub_of_isPoissonCounting (c := 1) h𝓕comp hN hind
  have hMlm : IsLocalMartingale 𝓕 P M := by
    have h := IsLocalMartingale.const_mul hLlm (-c)
    simpa [M] using h
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    filter_upwards [hLcad] with ω hω
    exact (IsCadlag.const (c := (-c : ℝ))).mul hω
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hN.zero_ae] with ω hω
    simp [M, L, hω]
  have hMbound : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c := by
    have hcpos : 0 < c := by linarith
    filter_upwards [ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN, hLcad] with ω h01 hLcadω
    intro t
    have hycad : IsCadlag fun s : ℝ≥0 ↦ (s : ℝ) := continuous_subtype_val.isCadlag
    have hNcad : IsCadlag fun s : ℝ≥0 ↦ (N s ω : ℝ) := by
      have h := hLcadω.add hycad
      convert h using 1
      funext s
      simp only [Pi.add_apply]
      rw [hL_eq]
      ring
    have hy0 : pathJump (fun s : ℝ≥0 ↦ (s : ℝ)) t = 0 :=
      Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt continuous_subtype_val.continuousAt
    have hL_jump : pathJump (fun s : ℝ≥0 ↦ L s ω) t = pathJump (fun s : ℝ≥0 ↦ (N s ω : ℝ)) t := by
      have hsub := pathJump_sub_of_isCadlag hNcad hycad t
      have hLfun : (fun s : ℝ≥0 ↦ L s ω) = fun s : ℝ≥0 ↦ (N s ω : ℝ) - (s : ℝ) := by
        funext s
        exact hL_eq s ω
      rw [hLfun, hsub, hy0, sub_zero]
    have hM_jump : pathJump (fun s ↦ M s ω) t = (-c) * pathJump (fun s : ℝ≥0 ↦ (N s ω : ℝ)) t := by
      have hMfun : (fun s ↦ M s ω) = fun s : ℝ≥0 ↦ (-c) * L s ω := rfl
      rw [hMfun, pathJump_const_mul_of_isCadlag hLcadω (-c) t, hL_jump]
    rw [hM_jump, abs_mul, abs_neg, abs_of_pos hcpos]
    have hj : |pathJump (fun s : ℝ≥0 ↦ (N s ω : ℝ)) t| ≤ 1 := by
      rcases h01.2.1 t with h0 | h1
      · rw [h0, abs_zero]; norm_num
      · rw [h1, abs_one]
    simpa using mul_le_mul_of_nonneg_left hj hcpos.le
  have hQcov : IsOptionalCovariation 𝓕 P M M Q := by
    have hML : IsOptionalCovariation 𝓕 P M L (fun t ω ↦ (-c) * (N t ω : ℝ)) := by
      have h := isOptionalCovariation_linear h𝓕comp hLcov hLcov (-c) 0
      exact IsOptionalCovariation.congr h𝓕comp h
        (.of_forall fun ω t ↦ by simp [M])
        (.refl P L)
        (.of_forall fun ω t ↦ by ring)
    have hLM : IsOptionalCovariation 𝓕 P L M (fun t ω ↦ (-c) * (N t ω : ℝ)) :=
      isOptionalCovariation_comm.mp hML
    have hMM := isOptionalCovariation_linear h𝓕comp hLM hLM (-c) 0
    exact IsOptionalCovariation.congr h𝓕comp hMM
      (.of_forall fun ω t ↦ by simp [M])
      (.refl P M)
      (.of_forall fun ω t ↦ by simp [Q]; ring)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω
  have hX1_eq : ∀ ω, X 1 ω = {ω | N 1 ω = 0}.indicator (fun _ ↦ Real.exp c) ω := by
    intro ω
    by_cases h : N 1 ω = 0
    · have hQ0 : Q 1 ω = 0 := by simp [Q, h]
      have hM1 : M 1 ω = c := by
        simp [M, L, h]
      simp [X, hQ0, h, hM1]
    · have hQne : Q 1 ω ≠ 0 := by
        dsimp [Q]
        exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith : 0 < c))) (Nat.cast_ne_zero.mpr h)
      simp [X, hQne, h]
  have hX0_eq : ∀ᵐ ω ∂P, X 0 ω = 1 := by
    filter_upwards [hN.zero_ae] with ω h0
    have hQ0 : Q 0 ω = 0 := by simp [Q, h0]
    have hM0 : M 0 ω = 0 := by simp [M, L, h0]
    simp [X, hQ0, hM0]
  have hAmeas : MeasurableSet {ω : Ω | N 1 ω = 0} :=
    (hN.measurable 1) (measurableSet_singleton 0)
  have hLawN1 : HasLaw (fun ω : Ω ↦ N 1 ω) (poissonMeasure 1) P := by
    have h := hN.hasLaw_increment 0 1
    rw [zero_add, mul_one] at h
    refine h.congr ?_
    filter_upwards [hN.zero_ae] with ω hω
    simp [hω]
  have hAmeasure : P.real {ω : Ω | N 1 ω = 0} = Real.exp (-1) := by
    have h1 := hLawN1.measureReal_eq (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0)
    rw [Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton] at h1
    simpa using h1
  have hX1_int : ∫ ω, X 1 ω ∂P = Real.exp (c - 1) := by
    rw [show (fun ω ↦ X 1 ω) = {ω | N 1 ω = 0}.indicator (fun _ ↦ Real.exp c) from funext hX1_eq]
    rw [integral_indicator_const _ hAmeas, hAmeasure, smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have hX0_int : ∫ ω, X 0 ω ∂P = 1 := by
    rw [integral_congr_ae hX0_eq]
    simp
  refine ⟨Ω, m, P, 𝓕, M, Q, hP, h𝓕rc, h𝓕comp, hMlm, hMcad, hM0, hMbound, hQcov, ?_⟩
  exact fun hS ↦ by
    have hle := hS.setIntegral_le (i := 0) (j := 1) (by norm_num : (0 : ℝ≥0) ≤ 1)
      (s := Set.univ) (MeasurableSet.univ)
    simp only [setIntegral_univ] at hle
    rw [hX1_int, hX0_int] at hle
    have hlt : 1 < Real.exp (c - 1) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith

end Kallenberg.Internal.Semimartingales
