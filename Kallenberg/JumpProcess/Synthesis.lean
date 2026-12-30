/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.PureJump.ClockFamilies
public import Kallenberg.Internal.PureJump.Nonexplosion

/-! # Construction of pure-jump processes from a rate kernel

[kallenberg2021], 13.4.

The singletons of the state space are measurable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Synthesis of pure-jump Markov processes -/

/-- [kallenberg2021], Theorem 13.4. For a pointwise finite kernel with zero self-mass, nonexplosion
of the embedded chain with independent unit exponential clocks, under every initial law, is
equivalent to the existence of pure-jump Markov laws from every state with that rate kernel. The
rate formula uses exit from the known initial singleton, so only measurable singletons are needed.
Zero total rates give infinite holding times and zero rate mass. -/
theorem tsum_eq_top_iff_exists_isPureJumpFamily {S : Type v} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (hself : ∀ x, α x {x} = 0) :
    (∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
      ∃ (μ : ℝ≥0 → Kernel S S) (Q : Kernel S (PureJumpPath S)),
        IsPureJumpFamily μ Q ∧
        ∀ x B, MeasurableSet B →
          α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
            Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} := by
  exact ⟨Internal.PureJump.exists_isPureJumpFamily_of_forall_tsum_eq_top hfin hself, fun ⟨_, _, hQ, hα⟩ ν _ ↦
    Internal.PureJump.forall_tsum_eq_top_of_isPureJumpFamily hfin hself hQ hα ν⟩

/-- [kallenberg2021], Theorem 13.4, the companion construction. Under the same nonexplosion
hypothesis, the process assembled from any chain with kernel `α.jumpKernel` and independent
exponential clocks has almost surely pure-jump paths, starts at the initial chain state, and is
Markov for its induced filtration, with the transition semigroup of a family with the prescribed
rate kernel. This is a statement about laws: for an arbitrary initial law the clocks need not
enumerate the actual jumps of each path. -/
theorem hasTransitionKernels_clockPath_of_measurableSingletonClass
    {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∃ (μ : ℝ≥0 → Kernel S S)
      (hm : ∀ t, Measurable fun ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
      (Q : Kernel S (PureJumpPath S)),
      IsPureJumpFamily μ Q ∧
      (∀ x B, MeasurableSet B →
        α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
          Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B}) ∧
      HasTransitionKernels (fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
        (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, IsPureJumpPath (clockPath α (fun n ↦ Y n ω) fun n ↦ γ n ω)) ∧
      ∀ᵐ ω ∂P, clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 0 = Y 0 ω := by
  exact Internal.PureJump.hasTransitionKernels_clockPath_of_measurableSingletonClass hfin hself h hY

end Kallenberg
