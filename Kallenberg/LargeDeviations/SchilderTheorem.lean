/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.EnergyLevelCompactness
public import Kallenberg.Internal.LargeDeviations.SchilderPolygonalApproximation

/-! # Large deviations for Brownian paths

[kallenberg2021], 24.6, 24.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.6 and 24.7: Brownian motion on a compact interval -/

/-- [kallenberg2021], Theorem 24.6 (Schilder): let `X` be a random element of `C([0, T], ℝ^d)` with
the finite-dimensional laws of a Brownian motion `B`, which may live on another space. Then the
paths `ε X` satisfy the large deviation principle as `ε → 0`, with speed `ε²` and rate
`I(x) = ½ ‖ẋ‖₂²`, equal to `∞` outside the Cameron–Martin space. The rate is good. The book takes
`T = 1`. The map `X` is measurable up to a null set, since its values at fixed times are. -/
theorem hasLargeDeviationPrinciple_smul_brownianMotion {d : ℕ} {T : ℝ≥0} {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P')
    {X : Ω → C(Set.Iic T, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ (k : ℕ) (t : Fin k → Set.Iic T), IdentDistrib (fun ω j ↦ X ω (t j)) (fun ω j ↦ B (t j) ω) P P') :
    HasLargeDeviationPrinciple (fun ε : ℝ ↦ P.map fun ω ↦ ε • X ω) (fun ε ↦ ε ^ 2) (𝓝[>] 0) (fun x ↦ pathEnergy (Set.IicExtend x)) ∧
      IsGoodRateFunction fun x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy (Set.IicExtend x) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_smul_brownianMotion hB hX

/-- [kallenberg2021], Lemma 24.7: the sets `L_r = {x | I(x) ≤ r}` are the sets of the paths of the
Cameron–Martin space with `‖ẋ‖₂² ≤ 2 r`, and they are compact in `C([0, T], ℝ^d)`. The book takes
`T = 1` and `r > 0`. -/
theorem isCompact_setOf_pathEnergy_le {d : ℕ} (T r : ℝ≥0) :
    {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} =
        {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) |
          ∃ f, IsCameronMartinDensity f (Set.IicExtend x) ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} ∧
      IsCompact {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} := by
  exact Kallenberg.Internal.LargeDeviations.isCompact_setOf_pathEnergy_le T r

end Kallenberg

