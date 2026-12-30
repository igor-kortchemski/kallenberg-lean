/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Auxiliary results: the moment condition with tightness at the origin only is not enough in ℓ²

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The unit-vector paths in `ℓ²` satisfy the moment bound but their Dirac laws are not tight. -/
theorem exists_edist_rpow_le_not_isTightMeasureSet :
    ∃ x : ℕ → C(EuclideanSpace ℝ (Fin 1), lp (fun _ : ℕ ↦ ℝ) 2), (∀ n, x n 0 = 0) ∧
      (∀ n s t, edist (x n s) (x n t) ^ (2 : ℝ) ≤ edist s t ^ (((1 : ℕ) : ℝ) + 1)) ∧
        ¬ IsTightMeasureSet (Set.range fun n ↦ Measure.dirac (x n)) := by
  classical
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  let x : ℕ → C(EuclideanSpace ℝ (Fin 1), lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦
    ⟨fun t ↦ t 0 • e n, by fun_prop⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · intro n
    simp [x]
  · intro n s t
    have hdist : dist (x n s) (x n t) = dist s t := by
      change dist (s 0 • e n) (t 0 • e n) = dist s t
      calc
        dist (s 0 • e n) (t 0 • e n) = ‖s 0 - t 0‖ * ‖e n‖ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul]
        _ = |s 0 - t 0| := by
          rw [show ‖e n‖ = 1 by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)],
            mul_one, Real.norm_eq_abs]
        _ = dist s t := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
          simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
    have hedist : edist (x n s) (x n t) = edist s t := by
      rw [edist_dist, edist_dist, hdist]
    rw [hedist]
    norm_num
  · intro htight
    obtain ⟨K, hK, hμ⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight) (1 / 2) (by norm_num)
    have hxK : ∀ n, x n ∈ K := by
      intro n
      by_contra hn
      have hle := hμ (Measure.dirac (x n)) ⟨n, rfl⟩
      rw [Measure.dirac_apply_of_mem hn] at hle
      norm_num at hle
    let one : EuclideanSpace ℝ (Fin 1) := !₂[1]
    have hmem : ∀ n, e n ∈ (fun y : C(EuclideanSpace ℝ (Fin 1), lp (fun _ : ℕ ↦ ℝ) 2) ↦ y one) '' K := by
      intro n
      refine ⟨x n, hxK n, ?_⟩
      simp [x, e, one]
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (hK.image (continuous_eval_const one)).tendsto_subseq hmem
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.lt_succ_self N).ne
    have hge : 1 ≤ dist ((e ∘ φ) N) ((e ∘ φ) (N + 1)) := by
      rw [dist_eq_norm]
      have hcoord := lp.norm_apply_le_norm (p := 2) (by norm_num)
        (e (φ N) - e (φ (N + 1))) (φ N)
      simpa [e, hne] using hcoord
    exact (not_lt_of_ge hge) hlt

end Kallenberg.Internal.FunctionalConvergence
