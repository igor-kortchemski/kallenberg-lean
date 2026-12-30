/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.GreenInjective
public import Kallenberg.Internal.PotentialTheory.SplitUniqueness
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `terminalValue_congr_indistinguishable`
import all Kallenberg.Internal.StochasticCalculus.QuadraticVariationContinuity
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Auxiliary results: Injectivity in both directions

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.InducedUniqueness

private lemma lintegral_terminalValue_congr_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (h : Indistinguishable P X Y) :
    ∫⁻ ω, terminalValue X ω ∂P = ∫⁻ ω, terminalValue Y ω ∂P :=
  lintegral_congr_ae (Kallenberg.Internal.StochasticCalculus.terminalValue_congr_indistinguishable h)

private lemma exists_nat_ball_contains_range {d : ℕ} (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    ∃ n : ℕ, ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ≥0) t) (f := ω.1) ω.2.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, fun s hst => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hle : ‖ω.1 s‖ ≤ C := hC s ⟨bot_le, hst⟩
  linarith

private lemma stoppedProcess_ball_apply_eq {d : ℕ}
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {n : ℕ}
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {t : ℝ≥0}
    (h : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) :
    stoppedProcess A (domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))) t ω = A t ω := by
  have hω0 : ω.1 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := h 0 bot_le
  have hlt : (t : WithTop ℝ≥0) < domainExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) ω :=
    (lt_domainExitTime_iff Metric.isOpen_ball hω0 t).2 h
  exact stoppedProcess_eq_of_le (i := t) hlt.le

private lemma eq_of_forall_indistinguishable {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν ν' : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν)
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A) (hB : IsInducedAdditiveFunctional Q ν' B)
    (hind : ∀ x, Indistinguishable (Q x) A B) : ν = ν' := by
  refine GreenInjective.eq_of_forall_greenPotential_eq hQ hν ?_
  intro D hD hb x hx
  have hstop : Indistinguishable (Q x)
      (stoppedProcess A (domainExitTime D)) (stoppedProcess B (domainExitTime D)) := by
    filter_upwards [hind x] with ω hω t
    simp only [stoppedProcess]
    exact hω _
  calc greenPotential Q D ν x
      = ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime D)) ω ∂Q x :=
          (hA.lintegral_eq D hD hb x hx).symm
    _ = ∫⁻ ω, terminalValue (stoppedProcess B (domainExitTime D)) ω ∂Q x :=
          lintegral_terminalValue_congr_indistinguishable hstop
    _ = greenPotential Q D ν' x := hB.lintegral_eq D hD hb x hx

private lemma forall_indistinguishable_of_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν)
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A) (hB : IsInducedAdditiveFunctional Q ν B) :
    ∀ x, Indistinguishable (Q x) A B := by
  intro x
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)
  let N : ℕ := ⌊‖x‖⌋₊
  have hN_iff : ∀ n : ℕ, x ∈ V n ↔ N ≤ n := by
    intro n
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) ↔ N ≤ n
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, ← Nat.floor_lt (norm_nonneg x)]
    exact Nat.lt_succ_iff
  have hE_n : ∀ n : ℕ, N ≤ n → ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      stoppedProcess A (domainExitTime (V n)) t ω = stoppedProcess B (domainExitTime (V n)) t ω := by
    intro n hn
    have hxV : x ∈ V n := (hN_iff n).2 hn
    have hVopen : IsOpen (V n) := Metric.isOpen_ball
    have hVbdd : Bornology.IsBounded (V n) := Metric.isBounded_ball
    let AV : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
      stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime (V n))
    let BV : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
      stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) (domainExitTime (V n))
    obtain ⟨hAk, hAind⟩ := StoppedClock.cutPath hQ hVopen hA.isContinuousPathAdditiveFunctional
    obtain ⟨hBk, hBind⟩ := StoppedClock.cutPath hQ hVopen hB.isContinuousPathAdditiveFunctional
    change IsKilledAdditiveFunctional Q (V n) AV at hAk
    change ∀ y ∈ V n, Indistinguishable (Q y) AV (stoppedProcess A (domainExitTime (V n))) at hAind
    change IsKilledAdditiveFunctional Q (V n) BV at hBk
    change ∀ y ∈ V n, Indistinguishable (Q y) BV (stoppedProcess B (domainExitTime (V n))) at hBind
    have hpotA : ∀ y ∈ V n, additivePotential Q AV 0 y = greenPotential Q (V n) ν y := by
      intro y hy
      calc additivePotential Q AV 0 y
          = ∫⁻ ω, terminalValue AV ω ∂Q y := StoppedClock.total hQ hVopen hAk hy
        _ = ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime (V n))) ω ∂Q y :=
            lintegral_terminalValue_congr_indistinguishable (hAind y hy)
        _ = greenPotential Q (V n) ν y := hA.lintegral_eq (V n) hVopen hVbdd y hy
    have hpotB : ∀ y ∈ V n, additivePotential Q BV 0 y = greenPotential Q (V n) ν y := by
      intro y hy
      calc additivePotential Q BV 0 y
          = ∫⁻ ω, terminalValue BV ω ∂Q y := StoppedClock.total hQ hVopen hBk hy
        _ = ∫⁻ ω, terminalValue (stoppedProcess B (domainExitTime (V n))) ω ∂Q y :=
            lintegral_terminalValue_congr_indistinguishable (hBind y hy)
        _ = greenPotential Q (V n) ν y := hB.lintegral_eq (V n) hVopen hVbdd y hy
    have hfin : ∀ y ∈ V n, additivePotential Q AV 0 y ≠ ∞ := by
      intro y hy
      obtain ⟨C, hC⟩ := hν (V n) hVopen hVbdd
      rw [hpotA y hy]
      exact ne_top_of_le_ne_top (by simp) (hC y hy)
    have heq : ∀ y ∈ V n, additivePotential Q AV 0 y = additivePotential Q BV 0 y := by
      intro y hy
      rw [hpotA y hy, hpotB y hy]
    have hs : ∀ y ∈ V n, Indistinguishable (Q y) AV BV :=
      SplitUniqueness.same hQ hVopen hAk hBk hfin heq
    have hAstop : Indistinguishable (Q x) AV (stoppedProcess A (domainExitTime (V n))) :=
      hAind x hxV
    have hBstop : Indistinguishable (Q x) BV (stoppedProcess B (domainExitTime (V n))) :=
      hBind x hxV
    have hAB : Indistinguishable (Q x) AV BV := hs x hxV
    exact hAstop.symm.trans (hAB.trans hBstop)
  have hE_all : ∀ᵐ ω ∂Q x, ∀ n : ℕ, N ≤ n → ∀ t : ℝ≥0,
      stoppedProcess A (domainExitTime (V n)) t ω = stoppedProcess B (domainExitTime (V n)) t ω := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : N ≤ n
    · filter_upwards [hE_n n hn] with ω hω
      intro _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h => absurd h hn
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  filter_upwards [hT.ae_eval_zero x, hE_all] with ω hω0 hE
  intro t
  obtain ⟨n, hrange⟩ := exists_nat_ball_contains_range ω t
  have hxV : x ∈ V n := by
    rw [← hω0]
    exact hrange 0 bot_le
  have hn : N ≤ n := (hN_iff n).1 hxV
  have hEq := hE n hn t
  have hAeq : stoppedProcess A (domainExitTime (V n)) t ω = A t ω :=
    stoppedProcess_ball_apply_eq hrange
  have hBeq : stoppedProcess B (domainExitTime (V n)) t ω = B t ω :=
    stoppedProcess_ball_apply_eq hrange
  rw [hAeq, hBeq] at hEq
  exact hEq

end Kallenberg.Internal.PotentialTheory.InducedUniqueness

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Proposition 34.32 (ii): `ν` and `A` determine each other. If `ν` induces `A`
and `ν'` induces `B`, then `A = B` almost surely, under `P_x` for every `x`, iff `ν = ν'`. It is
enough that one of the two measures have bounded Green potentials: on each side of the equivalence,
the other one then has them too. -/
theorem forall_indistinguishable_iff_eq_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q) {ν' : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A) (hB : IsInducedAdditiveFunctional Q ν' B) :
    (∀ x, Indistinguishable (Q x) A B) ↔ ν = ν' := by
  constructor
  · intro hind
    exact InducedUniqueness.eq_of_forall_indistinguishable hQ hν hA hB hind
  · intro hν'
    rw [← hν'] at hB
    exact InducedUniqueness.forall_indistinguishable_of_eq hQ hν hA hB

end Kallenberg.Internal.PotentialTheory
