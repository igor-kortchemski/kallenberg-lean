/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticCalculus.LocalMartingales

/-! # Auxiliary results: Common stopping times for the spatial martingales

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`.

A family of continuous local martingales, indexed by a compact set of parameters and built from one
continuous adapted process `X`, is reduced to true martingales by one sequence of optional times,
which does not depend on the parameter: the first times where the norm of `X` reaches an integer
level, capped at a fixed time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Up to the first time where the norm of a continuous path reaches the level `n`, and at positive
times, the norm is at most `n`. Nothing is claimed at time `0`, where the norm can be larger. -/
private lemma norm_le_of_pos_of_le_firstLevel {d : ℕ} {Ω : Type} {X : Ω → C(ℝ≥0, Fin d → ℝ)} {c : ℝ} {ω : Ω} {s : ℝ≥0}
    (hs : 0 < s) (h : (s : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ ‖X p.2 p.1‖} ω) : ‖X ω s‖ ≤ c := by
  have h0 : ‖X ω 0‖ < c :=
    Internal.StochasticCalculus.lt_of_lt_firstLevel (Y := fun t ω ↦ ‖X ω t‖) ((WithTop.coe_lt_coe.2 hs).trans_le h)
  exact Internal.StochasticCalculus.le_of_le_firstLevel (Y := fun t ω ↦ ‖X ω t‖) (X ω).continuous.norm h0.le h

/-- Let `X` be a continuous adapted process, `I` a compact set of parameters, `u z` functions
bounded uniformly in `z ∈ I`, and `V` continuous on `I × ℝ^d`. If
`u z (X_t) - u z (X_0) - ∫₀ᵗ V z (X_v) dv` is a continuous local martingale for every `z ∈ I`, there
are times `τ n ≤ T`, almost surely equal to `T` for large `n` and independent of `z`, such that all
these processes stopped at `τ n` are martingales. Moreover `V z (X_v)` is bounded for `0 < v ≤ τ n`,
uniformly in `z ∈ I` and in `ω`. -/
theorem StoppedSlices.localize {d : ℕ} {Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hc : 𝓕.IsCompleteFor P) {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (ha : Adapted 𝓕 fun t ω ↦ X ω t)
    {u V : ℝ → (Fin d → ℝ) → ℝ} {I : Set ℝ} (hi : IsCompact I)
    {c : ℝ} (hb : ∀ z ∈ I, ∀ y, |u z y| ≤ c)
    (hv : ContinuousOn (Function.uncurry V) (I ×ˢ Set.univ))
    (hm : ∀ z ∈ I, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦
      u z (X ω t) - u z (X ω 0) - ∫ v in (0 : ℝ)..(t : ℝ), V z (X ω v.toNNReal)))
    (T : ℝ≥0) :
    ∃ τ : ℕ → Ω → ℝ≥0, (∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) ∧
      ∀ n, ∃ K : ℝ, 0 ≤ K ∧
        (∀ ω, ∀ z ∈ I, ∀ v ∈ Set.Ioc (0 : ℝ) (τ n ω : ℝ), |V z (X ω v.toNNReal)| ≤ K) ∧
        ∀ z ∈ I, Martingale (fun t ω ↦
          u z (X ω (min t (τ n ω))) - u z (X ω 0) -
            ∫ v in (0 : ℝ)..(↑(min t (τ n ω)) : ℝ), V z (X ω v.toNNReal)) 𝓕 P := by
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ ‖X p.2 p.1‖}
  have hρ : IsLocalizingSequence 𝓕 ρ P :=
    Internal.StochasticCalculus.isLocalizingSequence_firstLevel (Y := fun t ω ↦ ‖X ω t‖) hc
      (fun t ↦ (measurable_norm.comp (ha t)).stronglyMeasurable) fun ω ↦ (X ω).continuous.norm
  let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦ (min (T : WithTop ℝ≥0) (ρ n ω)).untopA
  have hτ (n : ℕ) (ω : Ω) : (τ n ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (ρ n ω) :=
    Internal.StochasticCalculus.coe_untopA_min T (ρ n ω)
  have hτT (n : ℕ) (ω : Ω) : τ n ω ≤ T := WithTop.coe_le_coe.1 ((hτ n ω).trans_le (min_le_left _ _))
  have hτρ (n : ℕ) (ω : Ω) : (τ n ω : WithTop ℝ≥0) ≤ ρ n ω := (hτ n ω).trans_le (min_le_right _ _)
  have hst (n : ℕ) : IsStoppingTime 𝓕 fun ω ↦ (τ n ω : WithTop ℝ≥0) := by
    simp only [hτ]
    exact (isStoppingTime_const 𝓕 T).min (hρ.isStoppingTime n)
  refine ⟨τ, ?_, fun n ↦ ?_⟩
  · filter_upwards [hρ.tendsto_top] with ω hω
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with n hn
    exact WithTop.coe_injective ((hτ n ω).trans (min_eq_left (le_of_lt hn)))
  · obtain ⟨K, hK⟩ := (hi.prod (isCompact_closedBall (0 : Fin d → ℝ) n)).exists_bound_of_continuousOn
      (hv.mono (Set.prod_mono_right (Set.subset_univ _)))
    have hV : ∀ ω, ∀ z ∈ I, ∀ v ∈ Set.Ioc (0 : ℝ) (τ n ω : ℝ), |V z (X ω v.toNNReal)| ≤ max K 0 := by
      intro ω z hz v hv
      have h1 : v.toNNReal ≤ τ n ω := Real.toNNReal_le_iff_le_coe.2 hv.2
      have h2 : ‖X ω v.toNNReal‖ ≤ n := norm_le_of_pos_of_le_firstLevel (Real.toNNReal_pos.2 hv.1)
        ((WithTop.coe_le_coe.2 h1).trans (hτρ n ω))
      exact (hK (z, X ω v.toNNReal) ⟨hz, mem_closedBall_zero_iff.2 h2⟩).trans (le_max_left _ _)
    refine ⟨max K 0, le_max_right _ _, hV, fun z hz ↦ ?_⟩
    have h := Kallenberg.isLocalMartingale_stoppedProcess hc (hm z hz).toIsLocalMartingale
      ((hm z hz).continuous.mono fun ω hω ↦ hω.isRightContinuous) (hst n)
    have he : stoppedProcess (fun t ω ↦
        u z (X ω t) - u z (X ω 0) - ∫ v in (0 : ℝ)..(t : ℝ), V z (X ω v.toNNReal)) (fun ω ↦ (τ n ω : WithTop ℝ≥0)) =
        fun t ω ↦ u z (X ω (min t (τ n ω))) - u z (X ω 0) -
          ∫ v in (0 : ℝ)..(↑(min t (τ n ω)) : ℝ), V z (X ω v.toNNReal) := by
      funext t ω
      simp only [stoppedProcess, Internal.StochasticCalculus.untopA_min_coe]
    rw [he] at h
    refine Kallenberg.martingale_of_isLocalMartingale_of_bounded h (C := c + c + max K 0 * T) (.of_forall fun ω t ↦ ?_)
    have hs : min t (τ n ω) ≤ τ n ω := min_le_right _ _
    have h1 : |∫ v in (0 : ℝ)..(↑(min t (τ n ω)) : ℝ), V z (X ω v.toNNReal)| ≤ max K 0 * T := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max K 0) fun v hv ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (NNReal.coe_nonneg _)] at hv
        exact hV ω z hz v ⟨hv.1, hv.2.trans (NNReal.coe_le_coe.2 hs)⟩
      · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hs.trans (hτT n ω))) (le_max_right _ _)
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hb z hz _) (hb z hz _))) h1)

end Kallenberg.Internal.PotentialTheory
