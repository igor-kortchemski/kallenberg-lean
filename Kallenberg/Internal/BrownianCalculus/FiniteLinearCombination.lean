/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base

/-! # Continuous linear functionals on finite products -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-- A continuous linear form of a finite subfamily is a linear combination of the family. -/
theorem exists_coeff_restrict {T : Type*} (I : Finset T) (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ c : T → ℝ, ∀ x : T → ℝ, L (fun i : I ↦ x i) = ∑ t ∈ I, c t * x t := by
  classical
  refine ⟨fun t ↦ if ht : t ∈ I then L (Pi.single ⟨t, ht⟩ 1) else 0, fun x ↦ ?_⟩
  have h := LinearMap.pi_apply_eq_sum_univ L.toLinearMap fun i : I ↦ x i
  rw [← Finset.sum_coe_sort I]
  refine Eq.trans h (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : (fun j ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [h1]
  simp [mul_comm]

end Kallenberg.Internal.BrownianCalculus
