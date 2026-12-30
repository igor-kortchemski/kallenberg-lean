/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.FunctionalFromPotential
public import Kallenberg.Internal.LocalTime.VolkonskyFunctionalExistence

/-! # Auxiliary results ([kallenberg2021], 29.23: excessive functions are potentials)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Theorem 29.23 (Volkonsky): let `f` be uniformly `α`-excessive for a Feller
process, with `α > 0`. Then `f = U_A^α` for a perfect continuous additive functional `A`, and `A` is
almost surely unique, even among the functionals that are not assumed perfect. -/
theorem exists_isPerfectAdditiveFunctional_additivePotential_eq (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) α f) :
    ∃ A : ℝ≥0 → FellerPath S → ℝ,
      IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) A ∧
      (∀ x, additivePotential Q A α x = ENNReal.ofReal (f x)) ∧
      ∀ B, IsFellerAdditiveFunctional Q B → (∀ x, additivePotential Q B α x = ENNReal.ofReal (f x)) →
        ∀ x, Indistinguishable (Q x) A B := by
  obtain ⟨A, hAperf, hApot⟩ := exists_isPerfectAdditiveFunctional_of_isUniformlyExcessive hQ hα hf
  refine ⟨A, hAperf, hApot, fun B hB hBpot x ↦ ?_⟩
  exact indistinguishable_of_additivePotential_eq_of_isFellerFamily hQ hAperf.toIsContinuousAdditiveFunctional hB α
    (fun y ↦ (hApot (y : OnePoint S)).trans (hBpot (y : OnePoint S)).symm)
    (fun y ↦ by rw [hApot (y : OnePoint S)]; exact ENNReal.ofReal_lt_top) x

end Feller

end Kallenberg.Internal.LocalTime
