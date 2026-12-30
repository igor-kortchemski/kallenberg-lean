/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Feller processes: uniform killing is a Feller semigroup

Shared lemmas on `uniformKilling`, for the proofs of the statements of `Kallenberg.Internal.Feller`.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S]

/-- The action of uniform killing on a function: `T_t f (x) = e^{-ct} f(x)`. -/
theorem uniformKilling_apply (c t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    uniformKilling S c t f x = Real.exp (-(c * t)) * f x := by
  simp [uniformKilling]

/-- Uniform killing is a Feller semigroup. -/
theorem isFellerSemigroup_uniformKilling (c : ℝ≥0) :
    IsFellerSemigroup (uniformKilling S c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext f
    simp [uniformKilling]
  · intro s t
    apply ContinuousLinearMap.ext
    intro f
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change uniformKilling S c (s + t) f x = uniformKilling S c s (uniformKilling S c t f) x
    rw [uniformKilling_apply, uniformKilling_apply, uniformKilling_apply]
    rw [← mul_assoc, ← Real.exp_add]
    have harg : -((c : ℝ) * ((s + t : ℝ≥0) : ℝ)) =
        -((c : ℝ) * (s : ℝ)) + -((c : ℝ) * (t : ℝ)) := by
      rw [NNReal.coe_add]
      ring
    rw [harg]
  · intro t f hf x
    rw [uniformKilling_apply]
    exact mul_nonneg (Real.exp_pos _).le (hf x)
  · intro t
    have hexp : Real.exp (-(c * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg (c * t)))
    rw [uniformKilling, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans ContinuousLinearMap.norm_id_le
  · intro f x
    have hcont : Continuous (fun t : ℝ≥0 => Real.exp (-(c * t))) := by fun_prop
    have hlim : Tendsto (fun t : ℝ≥0 => Real.exp (-(c * t))) (𝓝 0) (𝓝 1) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto
    simpa [uniformKilling_apply] using hlim.mul tendsto_const_nhds

end Kallenberg.Internal.Feller
