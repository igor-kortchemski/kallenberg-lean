/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.BridgeMomentChecks
public import Kallenberg.Internal.Exchangeability.GaussianDriverChecks
public import Kallenberg.Internal.Exchangeability.ExchangeableProcessLimits

/-! # Gaussian processes and jump series

[kallenberg2021], 27.10, 27.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Checks of the definitions -/

section DriverChecks

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- Check of `IsBrownianBridgeVec`: if `W` is a Brownian motion in `ℝᵈ`, then `W_t - t W_1` is a
Brownian bridge in `ℝᵈ`. -/
theorem isBrownianBridgeVec_of_isBrownianVec {ι : Type*} {W : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hW : IsBrownianVec W P) :
    IsBrownianBridgeVec (fun (t : I) ω ↦ W (unitInterval.toNNReal t) ω - (t : ℝ) • W 1 ω) P := by
  exact Kallenberg.Internal.Exchangeability.isBrownianBridgeVec_of_isBrownianVec hW

/-- Check of `IsBrownianVecOnUnitInterval`: the paths are almost surely continuous, and the law is
that of the restriction to `[0, 1]` of a Brownian motion on `ℝ≥0`. -/
theorem isBrownianVecOnUnitInterval_iff_identDistrib {ι : Type*} [Finite ι] {W : ℝ≥0 → Ω' → EuclideanSpace ℝ ι} (hW : IsBrownianVec W P')
    {B : I → Ω → EuclideanSpace ℝ ι} :
    IsBrownianVecOnUnitInterval B P ↔ (∀ᵐ ω ∂P, Continuous (B · ω)) ∧
      IdentDistrib (fun ω t ↦ B t ω) (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω) P P' := by
  exact Kallenberg.Internal.Exchangeability.isBrownianVecOnUnitInterval_iff_identDistrib hW

/-- Check of `IsStandardGaussianSequence`: the vectors `ζ n` are independent, and each has the
standard Gaussian law of `ℝᵈ`. -/
theorem isStandardGaussianSequence_iff_stdGaussian {d : ℕ} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStandardGaussianSequence ζ P ↔ iIndepFun ζ P ∧ ∀ n, HasLaw (ζ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  exact Kallenberg.Internal.Exchangeability.isStandardGaussianSequence_iff_stdGaussian

/-- Check of `IsIndepMatrixTransform`: in coordinates, `X_t^i = ∑_k σ^i_k G_t^k`, as in the book. -/
theorem isIndepMatrixTransform_iff_sum_mul {T : Type*} {d : ℕ} {X G : T → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} :
    IsIndepMatrixTransform X σ G P ↔ Measurable σ ∧ IndepFun σ (fun ω t ↦ G t ω) P ∧
      ∀ i t, ∀ᵐ ω ∂P, X t ω i = ∑ k, σ ω i k * G t ω k := by
  exact Kallenberg.Internal.Exchangeability.isIndepMatrixTransform_iff_sum_mul

/-- Check of `centeredJumpSum`, for real jumps: the terms are `β_j (1 {τ_j ≤ t} - t)`, and the sum
is `0` at the time `1`. -/
theorem centeredJumpSum_eq_sum_and_apply_one_eq_zero (β : ℕ → ℝ) (τ : ℕ → I) (n : ℕ) :
    (∀ t : I, centeredJumpSum β τ n t = ∑ j ∈ Finset.range n, β j * ((if τ j ≤ t then 1 else 0) - t)) ∧
      centeredJumpSum β τ n 1 = 0 := by
  exact Kallenberg.Internal.Exchangeability.centeredJumpSum_eq_sum_and_apply_one_eq_zero β τ n

/-- Check of `bridgeJumpMeasure`: the mass at `0` is `σ²`, the mass at `x ≠ 0` is `x²` times the
number of the `j` with `β_j = x`, and the total mass is `σ² + ∑_j β_j²`. -/
theorem bridgeJumpMeasure_singleton_and_univ (σ : ℝ) (β : ℕ → ℝ) :
    bridgeJumpMeasure σ β {0} = ENNReal.ofReal (σ ^ 2) ∧
      (∀ x : ℝ, x ≠ 0 → bridgeJumpMeasure σ β {x} = ENNReal.ofReal (x ^ 2) * ((Set.encard {j | β j = x} : ℕ∞) : ℝ≥0∞)) ∧
        bridgeJumpMeasure σ β Set.univ = ENNReal.ofReal (σ ^ 2) + ∑' j, ENNReal.ofReal (β j ^ 2) := by
  exact Kallenberg.Internal.Exchangeability.bridgeJumpMeasure_singleton_and_univ σ β

end DriverChecks

end Kallenberg

