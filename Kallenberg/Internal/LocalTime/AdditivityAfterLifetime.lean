/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Feller.Paths
public import Kallenberg.Feller.Regularization

/-! # Auxiliary results: Additivity after the terminal time

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

set_option linter.unusedSectionVars false in
/-- If a path stays at `∞` forever, then a continuous additive functional that vanishes at time `0`
and is constant after the terminal time vanishes on it. -/
theorem eval_deadPath_eq_zero (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ}
    (h0 : ∀ᵐ ω ∂Q OnePoint.infty, A 0 ω = 0)
    (hc : ∀ᵐ ω ∂Q OnePoint.infty, ∀ s t : ℝ≥0, terminalTime ω.1 ≤ s → s ≤ t → A t ω = A s ω) :
    ∀ ω : FellerPath S, (∀ t, ω.1 t = OnePoint.infty) → ∀ t, A t ω = 0 := by
  have hQm := isMarkovKernel_of_isFellerFamily hQ
  have hprob : IsProbabilityMeasure (Q OnePoint.infty) := hQm.1.isProbabilityMeasure OnePoint.infty
  have hstart : ∀ᵐ ω ∂Q OnePoint.infty, ω.1 0 = OnePoint.infty := hQm.2 OnePoint.infty
  have hev : ∀ᵐ ω ∂Q OnePoint.infty, ω.1 0 = OnePoint.infty ∧ A 0 ω = 0 ∧
      ∀ s t : ℝ≥0, terminalTime ω.1 ≤ s → s ≤ t → A t ω = A s ω := by
    filter_upwards [hstart, h0, hc] with ω hω0 hωa hωc
    exact ⟨hω0, hωa, hωc⟩
  obtain ⟨ω₀, hω₀_start, hω₀_a, hω₀_c⟩ := hev.exists
  have hζ₀ : terminalTime ω₀.1 ≤ (0 : WithTop ℝ≥0) :=
    (eq_infty_iff_terminalTime_le ω₀ 0).1.mp hω₀_start
  have hω₀_inf : ∀ t : ℝ≥0, ω₀.1 t = OnePoint.infty := fun t ↦
    (eq_infty_iff_terminalTime_le ω₀ t).1.mpr
      (hζ₀.trans (WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ t)))
  have hω₀_zero : ∀ t : ℝ≥0, A t ω₀ = 0 := fun t ↦ by
    rw [hω₀_c 0 t hζ₀ (zero_le : (0 : ℝ≥0) ≤ t), hω₀_a]
  intro ω hω t
  have hωeq : ω = ω₀ := Subtype.ext (funext fun u ↦ by rw [hω u, hω₀_inf u])
  rw [hωeq]
  exact hω₀_zero t

/-- [kallenberg2021], before Lemma 29.19, formula (11): for a Feller process the additivity
`A_{s+t} = A_s + A_t ∘ θ_s` may be asked for all `s`, also after the terminal time, still with one
null set for all `t`. -/
theorem isFellerAdditiveFunctional_iff_forall_add (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ} :
    IsFellerAdditiveFunctional Q A ↔ Adapted (fellerFiltration S) A ∧
      (∀ x, ∀ᵐ ω ∂Q x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
        ∀ s t : ℝ≥0, terminalTime ω.1 ≤ s → s ≤ t → A t ω = A s ω) ∧
      ∀ x (s : ℝ≥0), ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, A (s + t) ω = A s ω + A t (ω.shift s) := by
  constructor
  · intro hA
    refine ⟨hA.adapted, ?_, ?_⟩
    · intro x
      filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x,
        hA.ae_eq_of_lifetime_le x] with ω h0 hm hc hζ
      exact ⟨h0, hm, hc, hζ⟩
    · intro x s
      have hdead := eval_deadPath_eq_zero hQ (hA.ae_zero OnePoint.infty) (hA.ae_eq_of_lifetime_le OnePoint.infty)
      filter_upwards [hA.ae_add x s, hA.ae_eq_of_lifetime_le x] with ω hωadd hωζ
      intro t
      rcases le_or_gt (terminalTime ω.1) (s : WithTop ℝ≥0) with hζs | hζs
      · have hshift_dead : ∀ u : ℝ≥0, (ω.shift s).1 u = OnePoint.infty := fun u ↦ by
          rw [fellerShift_apply]
          exact (eq_infty_iff_terminalTime_le ω (u + s)).1.mpr
            (hζs.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ u))))
        have hdead_shift : A t (ω.shift s) = 0 := hdead (ω.shift s) hshift_dead t
        have hswap : A (s + t) ω = A s ω :=
          hωζ s (s + t) hζs (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ t))
        rw [hswap, hdead_shift, add_zero]
      · exact hωadd t hζs
  · rintro ⟨had, hpath, hadd⟩
    refine ⟨had, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      filter_upwards [hpath x] with ω hω
      exact hω.1
    · intro x
      filter_upwards [hpath x] with ω hω
      exact hω.2.1
    · intro x
      filter_upwards [hpath x] with ω hω
      exact hω.2.2.1
    · intro x
      filter_upwards [hpath x] with ω hω
      exact hω.2.2.2
    · intro x s
      filter_upwards [hadd x s] with ω hω t _
      exact hω t

/-- [kallenberg2021], before Lemma 29.19: for a perfect functional of a Feller process the
additivity holds, outside one null set, for all `s` and `t`, also after the terminal time. -/
theorem ae_forall_add_of_isPerfectAdditiveFunctional (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ}
    (hA : IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) A)
    (x : OnePoint S) :
    ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, A (s + t) ω = A s ω + A t (ω.shift s) := by
  have hdead := eval_deadPath_eq_zero hQ (hA.ae_zero OnePoint.infty) (hA.ae_eq_of_lifetime_le OnePoint.infty)
  filter_upwards [hA.ae_forall_add x, hA.ae_eq_of_lifetime_le x] with ω hωadd hωζ
  intro s t
  rcases le_or_gt (terminalTime ω.1) (s : WithTop ℝ≥0) with hζs | hζs
  · have hshift_dead : ∀ u : ℝ≥0, (ω.shift s).1 u = OnePoint.infty := fun u ↦ by
      rw [fellerShift_apply]
      exact (eq_infty_iff_terminalTime_le ω (u + s)).1.mpr
        (hζs.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ u))))
    have hdead_shift : A t (ω.shift s) = 0 := hdead (ω.shift s) hshift_dead t
    have hswap : A (s + t) ω = A s ω :=
      hωζ s (s + t) hζs (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ t))
    rw [hswap, hdead_shift, add_zero]
  · exact hωadd s t hζs

end Feller

end Kallenberg.Internal.LocalTime
