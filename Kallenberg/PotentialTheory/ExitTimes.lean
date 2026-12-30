/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
public import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.PotentialTheory.BrownianTimeReversal
public import Kallenberg.Internal.PotentialTheory.HeatEquation

/-! # Killed Brownian motion, heat flow and time reversal

[kallenberg2021], 34.28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: killed Brownian motion -/

section Brownian

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

open scoped Laplacian in
/-- [kallenberg2021], after the proof of Theorem 34.1: for Brownian motion and a bounded, continuous
`f`, the function `u(t, x) = E_x f(X_t)` is of class `C^{1,2}` on `(0, ∞) × ℝ^d` and solves the heat
equation `∂u/∂t = ½ Δu` there. It is continuous on `[0, ∞) × ℝ^d`, with `u(0, ·) = f`. It need not
be of class `C^{1,2}` at the time `0`. -/
theorem contDiffOneTwoOn_integral_brownian_and_hasDerivAt (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContDiffOneTwoOn (fun t x ↦ ∫ ω, f (ω.1 t.toNNReal) ∂Q x) (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s : ℝ ↦ ∫ ω, f (ω.1 s.toNNReal) ∂Q x)
        (1 / 2 * (Δ fun y ↦ ∫ ω, f (ω.1 t.toNNReal) ∂Q y) x) t) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ ω, f (ω.1 p.1.toNNReal) ∂Q p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ x, ∫ ω, f (ω.1 0) ∂Q x = f x := by
  exact Kallenberg.Internal.PotentialTheory.contDiffOneTwoOn_integral_brownian_and_hasDerivAt hQ hf hfb

/-- Check of `domainExitTime`: the exit time of an open set is a lifetime for the right-continuous
filtration. For a path started in `D` it is positive, it is the time `firstExitTime`, and if it is
finite, the path is then on the boundary. -/
theorem isTerminalTime_domainExitTime_and_mem_frontier (hD : IsOpen D) :
    IsTerminalTime (Filtration.pathRightCont Continuous) ContinuousPath.shift (domainExitTime D) ∧
      ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), ω.1 0 ∈ D →
        0 < domainExitTime D ω ∧ domainExitTime D ω = firstExitTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D ω ∧
          (domainExitTime D ω < ⊤ → ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D) := by
  exact Kallenberg.Internal.PotentialTheory.isTerminalTime_domainExitTime_and_mem_frontier hD

/-- Check of `hittingKernel`: when `{τ_B < ζ}` and `X_{τ_B}` are measurable, it is
`P_x {τ_B < ζ, X_{τ_B} ∈ dy}`. -/
theorem hittingKernel_apply_of_measurable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} (P : Kernel E Ω) {X : ℝ≥0 → Ω → E}
    {ζ : Ω → WithTop ℝ≥0} {B : Set E} (h : MeasurableSet {ω | hittingPos X B ω < ζ ω})
    (hX : Measurable fun ω ↦ X ((hittingPos X B ω).untopD 0) ω) (x : E) :
    hittingKernel P X ζ B x = ((P x).restrict {ω | hittingPos X B ω < ζ ω}).map fun ω ↦ X ((hittingPos X B ω).untopD 0) ω := by
  exact Kallenberg.Internal.PotentialTheory.hittingKernel_apply_of_measurable P h hX x

/-- Check of `hittingKernel`: the conditions of `hittingKernel_apply_of_measurable` hold for
continuous paths, for the exit time from an open set `D` and a subset of `D` that is closed in `D`.
For `D = ℝ^d` this is the case of a closed set and of the lifetime `∞`. -/
theorem measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval (hD : IsOpen D) {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | hittingPos (fun t ω ↦ ω.1 t) (C ∩ D) ω < domainExitTime D ω} ∧
      Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 ((hittingPos (fun t ω ↦ ω.1 t) (C ∩ D) ω).untopD 0) := by
  exact Kallenberg.Internal.PotentialTheory.measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval hD hC

/-- Check of `killedTransitionENNReal`: for a bounded, measurable `f ≥ 0` it is `killedTransition`.
-/
theorem ofReal_killedTransition_eq {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} (P : Kernel E Ω) [IsFiniteKernel P]
    {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t)) (ζ : Ω → WithTop ℝ≥0) (t : ℝ≥0) {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∃ C, ∀ x, f x ≤ C) (x : E) :
    ENNReal.ofReal (killedTransition P X ζ t f x) = killedTransitionENNReal P X ζ t (fun y ↦ ENNReal.ofReal (f y)) x := by
  exact Kallenberg.Internal.PotentialTheory.ofReal_killedTransition_eq P hX ζ t hf hf0 hfb x

/-- [kallenberg2021], before Lemma 34.4: for every point `a`, the probability `P_a {ζ_D = 0}` is `0`
or `1`. So a boundary point which is not regular satisfies `P_a {ζ_D = 0} = 0`. -/
theorem measure_domainExitTime_eq_zero_eq_zero_or_one (hQ : IsBrownianFamily Q) (hD : IsOpen D) (a : EuclideanSpace ℝ (Fin d)) :
    Q a {ω | domainExitTime D ω = 0} = 0 ∨ Q a {ω | domainExitTime D ω = 0} = 1 := by
  exact Kallenberg.Internal.PotentialTheory.measure_domainExitTime_eq_zero_eq_zero_or_one hQ hD a

end Brownian

/-! ### 34.24 to 34.28: super-harmonic and excessive functions, time reversal -/

section Excessive

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Lemma 34.28 (Doob): for the measure `P̄ = ∫ P_x dx`, of infinite mass if
`d ≥ 1`, the processes `t ↦ X_t` and `t ↦ X_{c - t}` on `[0, c]` have the same law. The laws are
measures on the product space; both maps take their values in the continuous functions, and the
equality determines their laws on the space of continuous paths. The book has `c > 0`; for `c = 0`
there is nothing to prove. -/
theorem map_bind_volume_eval_sub_eq (hQ : IsBrownianFamily Q) (c : ℝ≥0) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (fun ω (t : Set.Iic c) ↦ ω.1 t) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map fun ω (t : Set.Iic c) ↦ ω.1 (c - t) := by
  exact Kallenberg.Internal.PotentialTheory.map_bind_volume_eval_sub_eq hQ c

end Excessive

end Kallenberg

