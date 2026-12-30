/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.LevyProcesses.ProcessCoupling
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Internal.Feller.LevyProcessExamples
import all Kallenberg.Internal.Feller.LevyProcessExamples -- private `isLevyProcess_uniform_motion`
import Kallenberg.Internal.Feller.PseudoPoissonExistence
import Kallenberg.Internal.Renewal.InitialLaws
import Kallenberg.Internal.LevyProcesses.PoissonProcesses
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.EMetricSpace.Weak
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Action.Defs

/-! # Auxiliary results: Counterexample from deterministic nonzero starts

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.PoissonizedWalks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

/-- A counterexample for [kallenberg2021], Corollary 16.17, without the condition that the random
walks start at `0`. In dimension `1`, let `X = 0` and `k_n = n`, and for `n ≥ 1` let `S^n` start at
`1` and have the constant steps `-1 / n`. Let `N` be a rate-one Poisson counting process independent
of the family of walks. Then `S^n_n = 0` for `n ≥ 1`, but every copy of `t ↦ S^n (N (n t))` is
almost surely `1` at time `0`. On any extension, the running suprema of the distances from `X`
therefore cannot converge to `0` in probability for every `t`. -/
theorem exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ), IsLevyProcess X P ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧
        (∀ n, ∃ μ ν, IsRandomWalkFrom (S n) μ ν P) ∧ TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
          IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
            ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
              (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                  ¬ ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  obtain ⟨Ω, mΩ, P, N, hP, hN⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type 1
  have initialOffsetProbabilityP : IsProbabilityMeasure P := hP
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ₑ = 1 := by simp [e, enorm_eq_nnnorm]
  let a : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ -(n : ℝ)⁻¹ • e
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ (t : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))
  let S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n k _ ↦ e + k • a n
  have hSn {n : ℕ} (hn : n ≠ 0) : S n n = fun _ ↦ 0 := by
    funext _
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [S, a, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [mul_neg, mul_inv_cancel₀ hnR, neg_one_smul, add_neg_cancel]
  have hX1 : X 1 = fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
    funext _
    simp [X]
  refine ⟨Ω, mΩ, P, hP, X, S, N, ?_, ?_, ?_, ?_, hN, ?_, ?_⟩
  · exact Kallenberg.Internal.Feller.isLevyProcess_uniform_motion (0 : EuclideanSpace ℝ (Fin 1))
  · refine ae_of_all _ fun ω ↦ ?_
    have hconst : (fun t : ℝ≥0 ↦ X t ω) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
      funext t
      simp [X]
    rw [hconst]
    exact IsCadlag.const
  · refine fun n ↦ ⟨Measure.dirac (a n), Measure.dirac e, ?_⟩
    rw [Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum]
    have h0 : S n 0 = fun _ ↦ e := by
      funext _
      simp [S]
    refine ⟨⟨by rw [h0]; exact aemeasurable_const, by rw [h0]; simp⟩,
      fun _ _ ↦ a n, iIndepFun_of_const _, fun _ ↦ ⟨aemeasurable_const, by simp⟩, ?_, ?_⟩
    · rw [h0]
      exact indepFun_const_left _ _
    · refine ae_of_all _ fun ω k ↦ ?_
      simp [S]
  · refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    apply Subtype.ext
    change P.map (X 1) = P.map (S n n)
    rw [hX1, hSn hn]
  · change IndepFun (fun _ (p : ℕ × ℕ) ↦ e + p.2 • a p.1) (fun ω t ↦ N t ω) P
    exact indepFun_const_left _ _
  · intro Ω' mΩ' P' π W hπ hW hconv
    have initialOffsetProbabilityP' : IsProbabilityMeasure P' :=
      ⟨by rw [← Set.preimage_univ (f := π), hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet,
        measure_univ]⟩
    let B : ℕ → Set Ω' := fun n =>
      {ω | (1 : ℝ≥0∞) ≤ edist (runningSup (fun s ω ↦ W n s ω - X s (π ω)) 0 ω) 0}
    have hconv0 : Tendsto (fun n ↦ P' (B n)) atTop (𝓝 0) := hconv 0 1 one_pos
    have hB : ∀ n, P' (B n) = 1 := by
      intro n
      have hid : IdentDistrib (fun ω : Ω' ↦ W n 0 ω) (fun ω : Ω ↦ S n (N (n * 0) ω) ω) P' P :=
        (hW n).comp (measurable_pi_apply (0 : ℝ≥0))
      have hright : ∀ᵐ ω ∂P, S n (N (n * 0) ω) ω = e := by
        filter_upwards [hN.zero_ae] with ω hω
        simp [S, hω]
      have hW0 : ∀ᵐ ω ∂P', W n 0 ω = e :=
        hid.symm.ae_snd (p := fun x : EuclideanSpace ℝ (Fin 1) ↦ x = e) (measurableSet_singleton e) hright
      have hA_null : NullMeasurableSet {ω : Ω' | W n 0 ω = e} P' := by
        simpa [Set.preimage] using hid.aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton e)
      have hA_measure : P' {ω : Ω' | W n 0 ω = e} = P' Set.univ :=
        (ae_iff_measure_eq hA_null).1 hW0
      have hA1 : P' {ω : Ω' | W n 0 ω = e} = 1 := by
        rw [hA_measure, measure_univ]
      have hsub : {ω : Ω' | W n 0 ω = e} ⊆ B n := by
        intro ω hω
        rw [Set.mem_ofPred_eq, ENNReal.edist_zero_right, runningSup]
        refine le_iSup₂_of_le (0 : ℝ≥0) le_rfl ?_
        have hX0 : X 0 (π ω) = 0 := by simp [X]
        have hterm : ‖W n 0 ω - X 0 (π ω)‖ₑ = 1 := by
          rw [hω, hX0, sub_zero, he]
        rw [hterm]
      have h1 : (1 : ℝ≥0∞) ≤ P' (B n) := by
        rw [← hA1]
        exact measure_mono hsub
      have h2 : P' (B n) ≤ 1 := by
        rw [← measure_univ (μ := P')]
        exact measure_mono (Set.subset_univ _)
      exact le_antisymm h2 h1
    simp_rw [hB] at hconv0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconv0)

end Kallenberg.Internal.LevyProcesses
