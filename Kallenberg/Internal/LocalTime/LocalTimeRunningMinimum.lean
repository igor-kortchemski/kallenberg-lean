/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.SkorohodReflection
public import Kallenberg.Internal.LocalTime.TanakaLocalTimeProperties
public import Kallenberg.Internal.LocalTime.SemimartingaleIntegrands
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Mathlib.Algebra.Order.Group.CompleteLattice

/-! # Auxiliary results: Local time as a running minimum

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaFormula`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 29.1 (ii): almost surely, at all times together,
`L_t = (-|X_0 - a| - inf_{s ≤ t} ∫_0^s sgn ((X - a)-) dX) ∨ 0`, for any version `I` of the integral.
The book takes `a = 0`. The infimum is almost surely that of a continuous path on `[0, t]`. -/
theorem ae_eq_max_neg_iInf_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) {X L I : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P X a L)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ Real.leftSign (X t ω - a)) I) :
    ∀ᵐ ω ∂P, ∀ t, L t ω = max (-|X 0 ω - a| - ⨅ s : Set.Iic t, I s ω) 0 := by
  have hLgood := ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hL
  obtain ⟨I', hI', hLind⟩ := hL
  have hII' : Indistinguishable P I I' := isSemimartingaleIntegral_unique h𝓕 hI hI'
  have hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω :=
    IsContinuousSemimartingale.continuous (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).2
  have hI0 : ∀ᵐ ω ∂P, I 0 ω = 0 := ae_apply_zero_eq_zero_of_isSemimartingaleIntegral hI
  have hId : ∀ᵐ ω ∂P, ∀ t, |X t ω - a| = |X 0 ω - a| + I t ω + L t ω := by
    filter_upwards [hII', hLind] with ω hII'ω hLω t
    linarith [hLω t, hII'ω t]
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := by
    filter_upwards [hId, hI0] with ω hIdω hI0ω
    have h := hIdω 0
    rw [hI0ω, add_zero] at h
    linarith
  filter_upwards [hLgood, hL0, hIcont, hId] with ω hLω hL0ω hIcontω hIdω
  intro t
  let f : ℝ≥0 → ℝ := fun s ↦ |X 0 ω - a| + I s ω
  let g : ℝ≥0 → ℝ := fun s ↦ L s ω
  have hf : Continuous f := continuous_const.add hIcontω
  have hshift : (⨅ s : Set.Iic t, f s) = |X 0 ω - a| + ⨅ s : Set.Iic t, I s ω := by
    have hbdd : BddBelow (Set.range (fun s : Set.Iic t => I s.1 ω)) := by
      obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal t).bddBelow_image hIcontω.continuousOn
      refine ⟨C, ?_⟩
      rintro y ⟨s, rfl⟩
      exact hC ⟨s.1, s.2, rfl⟩
    simpa [f] using (add_ciInf hbdd (|X 0 ω - a|)).symm
  have hg : IsSkorohodReflectionTerm f g := by
    have hset : {s : ℝ≥0 | 0 < f s + g s} = {s : ℝ≥0 | X s ω = a}ᶜ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, f, g]
      rw [← hIdω s]
      simp [abs_pos, sub_eq_zero]
    exact
      { mono := hLω.1
        continuous := hLω.2.1
        zero := hL0ω
        nonneg := fun s ↦ by
          have hs : f s + g s = |X s ω - a| := by rw [hIdω s]
          rw [hs]
          exact abs_nonneg _
        pathMeasure_eq_zero := by rw [hset]; exact hLω.2.2 }
  have hform : L t ω = max (-(⨅ s : Set.Iic t, f s)) 0 :=
    isSkorohodReflectionTerm_eq_max_neg_iInf hf hg t
  rw [hform, hshift]
  congr 1
  ring

end Stochastic

end Kallenberg.Internal.LocalTime
