/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # The quadratic variation of the compensated Poisson process is the Poisson process

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section OptionalCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsOptionalCovariation`: for the compensated Poisson process `M_t = N_t - c t`,
`[M] = N`, while `⟨M⟩_t = c t` by `isPredictableCovariation_sub_of_isPoissonCounting`. -/
theorem isOptionalCovariation_sub_of_isPoissonCounting (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) (fun t ω ↦ (N t ω : ℝ) - c * t) fun t ω ↦ (N t ω : ℝ) := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ (N t ω : ℝ) - (c : ℝ) * (t : ℝ)
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ (N t ω : ℝ)
  have hbase := isPredictableCovariation_sub_of_isPoissonCounting hN hind
  have hMloc : IsLocalL2Martingale 𝓕 P M := hbase.1
  obtain ⟨hMLM, hMcad, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hMloc hMloc).1
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hMLM hMcad
  have hQvar : HasLocallyFiniteVariation P Q := by
    filter_upwards [hN.monotone_ae] with ω hmono
    refine locallyBoundedVariationOn_of_monotone (fun a b hab ↦ ?_)
    change (N a ω : ℝ) ≤ (N b ω : ℝ)
    exact_mod_cast (hmono hab : N a ω ≤ N b ω)
  have hCvar : HasLocallyFiniteVariation P (fun t (_ : Ω) ↦ (c : ℝ) * (t : ℝ)) := by
    refine ae_of_all P fun _ ↦ locallyBoundedVariationOn_of_monotone ?_
    intro a b hab
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (NNReal.coe_nonneg c)
  have hMvar : HasLocallyFiniteVariation P M := by
    have h := hasLocallyFiniteVariation_sub hQvar hCvar
    simpa only [M, Q] using h
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hMsem).1
  have htsum := ae_optionalCovariation_eq_tsum h𝓕 (X := M) (A := M) (C := C) hMvar hC
  have hC_ind : Indistinguishable P C Q := by
    filter_upwards [htsum, ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN,
      hN.pureJump_ae] with ω htsumω hjumpsω hpureω
    obtain ⟨-, h01, hsumN⟩ := hjumpsω
    have h01Q : ∀ s : ℝ≥0, pathJump (fun r ↦ Q r ω) s = 0 ∨ pathJump (fun r ↦ Q r ω) s = 1 := by
      intro s
      simpa only [Q] using h01 s
    have hsumNQ : ∀ t : ℝ≥0, (N t ω : ℝ) = ∑' s : Set.Iic t,
        pathJump (fun r ↦ Q r ω) (s : ℝ≥0) := by
      intro t
      simpa only [Q] using (hsumN t).2
    have hQω : IsCadlag fun r : ℝ≥0 ↦ Q r ω := isCadlag_natCast_of_isPureJumpPath hpureω
    have hctω : IsCadlag fun r : ℝ≥0 ↦ (c : ℝ) * (r : ℝ) :=
      (continuous_const.mul NNReal.continuous_coe).isCadlag
    have hjumpM : ∀ s : ℝ≥0, pathJump (fun r ↦ M r ω) s = pathJump (fun r ↦ Q r ω) s := by
      intro s
      have hsub := pathJump_sub_of_isCadlag (x := fun r ↦ Q r ω)
        (y := fun r : ℝ≥0 ↦ (c : ℝ) * (r : ℝ)) hQω hctω s
      have hy : pathJump (fun r : ℝ≥0 ↦ (c : ℝ) * (r : ℝ)) s = 0 :=
        Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt
          (continuous_const.mul NNReal.continuous_coe).continuousAt
      rw [hy, sub_zero] at hsub
      simpa only [M, Q] using hsub
    intro t
    have hterm : ∀ s : Set.Iic t,
        pathJump (fun r ↦ M r ω) (s : ℝ≥0) * pathJump (fun r ↦ M r ω) (s : ℝ≥0) =
          pathJump (fun r ↦ Q r ω) (s : ℝ≥0) := by
      intro s
      rw [hjumpM (s : ℝ≥0)]
      rcases h01Q (s : ℝ≥0) with h0 | h1
      · rw [h0]; ring
      · rw [h1]; norm_num
    calc
      C t ω = ∑' s : Set.Iic t,
          pathJump (fun r ↦ M r ω) (s : ℝ≥0) * pathJump (fun r ↦ M r ω) (s : ℝ≥0) := (htsumω t).2
      _ = ∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0) := tsum_congr hterm
      _ = (N t ω : ℝ) := (hsumNQ t).symm
  have hCQ : IsOptionalCovariation 𝓕 P M M Q :=
    IsOptionalCovariation.congr h𝓕 hC (Indistinguishable.refl P M) (Indistinguishable.refl P M) hC_ind
  simpa only [M, Q] using hCQ

end OptionalCovariation

end Kallenberg.Internal.Semimartingales
