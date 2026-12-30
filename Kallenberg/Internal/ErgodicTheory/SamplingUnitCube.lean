/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.Internal.Measure.AsymptoticInvariance

/-! # The half-open unit cube of `ℝ^d`

Volume and boundedness of the cube `[0, 1)^d`, used for the averages of stationary random measures.
-/

@[expose] public section

open MeasureTheory

namespace Kallenberg.Internal.ErgodicTheory

/-- The volume of the half-open unit cube of `ℝ^d` is `1`. -/
theorem volume_euclideanCube_one (d : ℕ) : volume (Kallenberg.euclideanCube (d := d) 1) = 1 := by
  have hC : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  rw [← (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).measure_preimage hC.nullMeasurableSet]
  simpa [Kallenberg.euclideanCube] using
    Kallenberg.Internal.Measure.volume_neg_euclideanCube (d := d) (h := 1) zero_le_one

/-- The points of the half-open unit cube of `ℝ^d` have norm less than `d + 1`. -/
theorem norm_lt_of_mem_euclideanCube_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Kallenberg.euclideanCube (d := d) 1) : ‖x‖ < (d : ℝ) + 1 := by
  have hx' : -x ∈ Neg.neg ⁻¹' Kallenberg.euclideanCube (d := d) 1 := by
    simpa only [Set.mem_preimage, neg_neg] using hx
  simpa using Kallenberg.Internal.Measure.norm_lt_of_mem_neg_euclideanCube (d := d) (h := 1)
    (r := (d : ℝ) + 1) (by positivity) (by nlinarith) hx'

/-- The half-open unit cube of `ℝ^d` is bounded. -/
theorem isBounded_euclideanCube_one (d : ℕ) : Bornology.IsBounded (Kallenberg.euclideanCube (d := d) 1) :=
  (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (d : ℝ) + 1)).subset fun _ hx ↦
    mem_ball_zero_iff.2 (norm_lt_of_mem_euclideanCube_one hx)

end Kallenberg.Internal.ErgodicTheory
