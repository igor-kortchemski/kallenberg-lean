/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.WeakErgodicityEquivalences
public import Kallenberg.Internal.Feller.TransitionOperatorChecks
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # Auxiliary results: The alternating chain is weakly ergodic, the motionless chain is not

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section SwapKernel

/-- The powers of the deterministic kernel of `Bool.not` are the deterministic kernels of its
iterates. -/
private lemma deterministic_not_pow (n : ℕ) :
    ((Kernel.deterministic Bool.not (measurable_of_countable _) : Kernel Bool Bool) ^ n) =
      Kernel.deterministic ((Bool.not)^[n]) (measurable_of_countable _) := by
  induction n with
  | zero =>
      change Kernel.id = Kernel.deterministic (fun x : Bool ↦ x) (measurable_of_countable _)
      rw [Kernel.id]
      exact Kernel.deterministic_congr rfl
  | succ n ih =>
      rw [pow_succ, ih]
      change (Kernel.deterministic ((Bool.not)^[n]) (measurable_of_countable _) ∘ₖ
        Kernel.deterministic Bool.not (measurable_of_countable _)) =
          Kernel.deterministic ((Bool.not)^[n + 1]) (measurable_of_countable _)
      rw [Kernel.deterministic_comp_deterministic, ← Function.iterate_succ Bool.not n]

/-- The `n`-step kernel of the deterministic alternating chain started at `x` is the Dirac law at
`Bool.not^[n] x`. -/
private lemma deterministic_not_pow_apply (n : ℕ) (x : Bool) :
    (((Kernel.deterministic Bool.not (measurable_of_countable _) : Kernel Bool Bool) ^ n) x) =
      Measure.dirac ((Bool.not)^[n] x) := by
  rw [deterministic_not_pow n]
  exact Kernel.deterministic_apply (measurable_of_countable _) x

/-- Under the alternating chain started at `x`, the set of paths whose value at time `n` is
`Bool.not^[n] false` has mass `1` if `x = false` and `0` if `x = true`. -/
private lemma pathKernel_shiftPath_apply (n : ℕ) (x : Bool) :
    ((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel x).map (shiftPath n)
      {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} =
        if (Bool.not)^[n] x = (Bool.not)^[n] false then 1 else 0 := by
  have hD : MeasurableSet {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} :=
    measurable_pi_apply 0 (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_shiftPath n) hD]
  have hpre : shiftPath n ⁻¹' {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} =
      (fun ω : ℕ → Bool ↦ ω n) ⁻¹' {((Bool.not)^[n] false)} := by
    ext ω
    simp [shiftPath]
  rw [hpre]
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)]
  rw [Kallenberg.Internal.Markov.map_eval_pathKernel]
  rw [deterministic_not_pow_apply, Measure.dirac_apply]
  by_cases h : (Bool.not)^[n] x = (Bool.not)^[n] false
  · simp [h]
  · simp [h]

/-- A bounded, measurable function invariant under the deterministic kernel of `Bool.not` is
constant. -/
private lemma exists_const_of_eq_transitionOp_deterministic_not {f : Bool → ℝ}
    (h : ∀ x, f x = (Kernel.deterministic Bool.not (measurable_of_countable _)).transitionOp f x) :
    ∃ c, ∀ x, f x = c := by
  have hswap : ∀ x, f x = f (!x) := by
    intro x
    rw [h x, Kernel.transitionOp, Kernel.deterministic_apply, integral_dirac]
  refine ⟨f true, ?_⟩
  rw [Bool.forall_bool]
  exact ⟨by simpa using hswap false, rfl⟩

/-- For the motionless chain, not every bounded, measurable, invariant function is constant: the
indicator of `{true}` is measurable, bounded, invariant under `Kernel.id` and not constant. -/
private lemma not_forall_const_of_id_transitionOp :
    ¬ ∀ f : Bool → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      (∀ x, f x = (Kernel.id : Kernel Bool Bool).transitionOp f x) → ∃ c, ∀ x, f x = c := by
  intro h
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  have hb : ∃ C, ∀ x, |f x| ≤ C := ⟨1, fun x ↦ by cases x <;> simp [f]⟩
  have hinv : ∀ x, f x = (Kernel.id : Kernel Bool Bool).transitionOp f x := by
    intro x
    rw [Kallenberg.Internal.Feller.transitionOp_id hf]
  obtain ⟨c, hc⟩ := h f hf hb hinv
  have htrue := hc true
  have hfalse := hc false
  simp [f] at htrue hfalse
  linarith

end SwapKernel

/-- Check of `IsWeaklyErgodic`: the alternating chain on `{0, 1}` is weakly ergodic, the
distance between the laws of `θ_n X` for the two initial states stays `2`, and the motionless chain
is not weakly ergodic. -/
theorem isWeaklyErgodic_swap_and_not_id :
    IsWeaklyErgodic (fun s : ℝ≥0 ↦ shiftPath ⌊s⌋₊) (Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel ∧
      (∀ n : ℕ, etvDist (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel false).map (shiftPath n))
        (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel true).map (shiftPath n)) = 2) ∧
      ¬ IsWeaklyErgodic (fun s : ℝ≥0 ↦ shiftPath ⌊s⌋₊) (Kernel.id : Kernel Bool Bool).pathKernel := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((isWeaklyErgodic_nat_tfae (Kernel.deterministic Bool.not (measurable_of_countable _))).out 3 4).1
      (fun f _ _ hinv ↦ exists_const_of_eq_transitionOp_deterministic_not hinv)
  · intro n
    have hD : MeasurableSet {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} :=
      measurable_pi_apply 0 (measurableSet_singleton _)
    have hμD : ((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel false).map (shiftPath n)
        {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} = 1 := by
      rw [pathKernel_shiftPath_apply n false]
      simp
    have hνD : ((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel true).map (shiftPath n)
        {y : ℕ → Bool | y 0 = (Bool.not)^[n] false} = 0 := by
      rw [pathKernel_shiftPath_apply n true]
      have hne : ∀ n : ℕ, (Bool.not)^[n] true ≠ (Bool.not)^[n] false := by
        intro n
        induction n with
        | zero => exact Bool.false_ne_true.symm
        | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact fun h ↦ ih (Bool.not_inj h)
      simp [hne n]
    have hμDc : ((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel false).map (shiftPath n)
        {y : ℕ → Bool | y 0 = (Bool.not)^[n] false}ᶜ = 0 := by
      rw [measure_compl hD (measure_ne_top _ _), hμD, measure_univ, tsub_self]
    have hms : Measure.MutuallySingular
        (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel false).map (shiftPath n))
        (((Kernel.deterministic Bool.not (measurable_of_countable _)).pathKernel true).map (shiftPath n)) :=
      ⟨{y : ℕ → Bool | y 0 = (Bool.not)^[n] false}ᶜ, hD.compl, hμDc, by simpa using hνD⟩
    rw [etvDist_of_mutuallySingular hms, measure_univ, measure_univ, one_add_one_eq_two]
  · intro hiv
    exact not_forall_const_of_id_transitionOp
      (((isWeaklyErgodic_nat_tfae (Kernel.id : Kernel Bool Bool)).out 3 4).2 hiv)

end Kallenberg.Internal.ErgodicTheory
