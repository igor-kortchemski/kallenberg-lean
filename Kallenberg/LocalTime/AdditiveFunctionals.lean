/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.AdditivityAfterLifetime
public import Kallenberg.Internal.LocalTime.ProgressiveAdditiveVersions
public import Kallenberg.Internal.LocalTime.DensityAdditiveFunctional
public import Kallenberg.Internal.LocalTime.FunctionalFromPotential
public import Kallenberg.Internal.LocalTime.VolkonskyApproximationBounds
public import Kallenberg.Internal.LocalTime.VolkonskyFunctionalExistence
public import Kallenberg.Internal.LocalTime.ExcessivePotentialRepresentation

/-! # Potentials and construction of additive functionals

[kallenberg2021], 29.19, 29.23.

For Feller processes, uniformly excessive functions yield perfect continuous additive functionals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

section Versions

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {P : Kernel E Ω} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {ζ : Ω → WithTop ℝ≥0} {A : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], before Lemma 29.19, the choice of a null set that does not depend on `t`: for
a Markov family, a process `A` is additive in the weak sense, with a null set for each pair
`(s, t)`, iff it is adapted and almost surely equal, under every `P_x`, to a continuous additive
functional `C` which is progressive. The book also assumes that the filtration is right-continuous;
it is not needed. So the assertion holds for a good version `C` of `A`, and in general not for `A`
itself. -/
theorem exists_isProgressive_indistinguishable_iff_ae_add_fixedTimes {X : ℝ≥0 → Ω → E} (hP : IsMarkovFamily X 𝓕 θ P) :
    (Adapted 𝓕 A ∧
      (∀ x, ∀ᵐ ω ∂P x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
        ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → A t ω = A s ω) ∧
      ∀ x (s t : ℝ≥0), ∀ᵐ ω ∂P x, (s : WithTop ℝ≥0) < ζ ω → A (s + t) ω = A s ω + A t (θ s ω)) ↔
      Adapted 𝓕 A ∧ ∃ C : ℝ≥0 → Ω → ℝ, IsContinuousAdditiveFunctional P 𝓕 θ ζ C ∧ IsProgressive 𝓕 C ∧
        ∀ x, Indistinguishable (P x) A C := by
  exact Kallenberg.Internal.LocalTime.exists_isProgressive_indistinguishable_iff_ae_add_fixedTimes hP

/-- If a continuous additive functional `C` is almost surely equal to `A` under every `P_x`, and if
`A` is progressive, then `A` is a continuous additive functional. It is not enough that `A` is
adapted, see `exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional`. -/
theorem isContinuousAdditiveFunctional_of_indistinguishable {X : ℝ≥0 → Ω → E} (hP : IsMarkovFamily X 𝓕 θ P) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsContinuousAdditiveFunctional P 𝓕 θ ζ C) (hCp : IsProgressive 𝓕 C) (hA : IsProgressive 𝓕 A)
    (hAC : ∀ x, Indistinguishable (P x) A C) : IsContinuousAdditiveFunctional P 𝓕 θ ζ A := by
  exact Kallenberg.Internal.LocalTime.isContinuousAdditiveFunctional_of_indistinguishable hP hC hCp hA hAC

/-- [kallenberg2021], Lemma 29.19, for a Markov family with any lifetime `ζ`: if two continuous
additive functionals have the same `α`-potential, for some `α ≥ 0`, and if it is finite at every
state, then they are almost surely equal, at all times together. -/
theorem indistinguishable_of_additivePotential_eq {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {P : Kernel E Ω} {ζ : Ω → WithTop ℝ≥0} (hP : IsMarkovFamily X 𝓕 θ P)
    (hζ : IsTerminalTime 𝓕 θ ζ) {A B : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A)
    (hB : IsContinuousAdditiveFunctional P 𝓕 θ ζ B) (α : ℝ≥0) (hAB : ∀ x, additivePotential P A α x = additivePotential P B α x)
    (hfin : ∀ x, additivePotential P A α x < ∞) (x : E) : Indistinguishable (P x) A B := by
  exact Kallenberg.Internal.LocalTime.indistinguishable_of_additivePotential_eq hP hζ hA hB α hAB hfin x

end Versions

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], before Lemma 29.19, formula (11): for a Feller process the additivity
`A_{s+t} = A_s + A_t ∘ θ_s` may be asked for all `s`, also after the terminal time, still with one
null set for all `t`. -/
theorem isFellerAdditiveFunctional_iff_forall_add (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ} :
    IsFellerAdditiveFunctional Q A ↔ Adapted (fellerFiltration S) A ∧
      (∀ x, ∀ᵐ ω ∂Q x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
        ∀ s t : ℝ≥0, terminalTime ω.1 ≤ s → s ≤ t → A t ω = A s ω) ∧
      ∀ x (s : ℝ≥0), ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, A (s + t) ω = A s ω + A t (ω.shift s) := by
  exact Kallenberg.Internal.LocalTime.isFellerAdditiveFunctional_iff_forall_add hQ

/-- [kallenberg2021], before Lemma 29.19: for a perfect functional of a Feller process the
additivity holds, outside one null set, for all `s` and `t`, also after the terminal time. -/
theorem ae_forall_add_of_isPerfectAdditiveFunctional (hQ : IsFellerFamily T Q) {A : ℝ≥0 → FellerPath S → ℝ}
    (hA : IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) A) (x : OnePoint S) :
    ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, A (s + t) ω = A s ω + A t (ω.shift s) := by
  exact Kallenberg.Internal.LocalTime.ae_forall_add_of_isPerfectAdditiveFunctional hQ hA x

/-- [kallenberg2021], before Lemma 29.19, formula (12): for a bounded, measurable `f ≥ 0` on `S`,
the process `A_t = ∫_0^t f(X_s) ds` is a perfect continuous additive functional, and its
`α`-potential is `U^α f(x) = ∫_0^∞ e^{-α t} E_x f(X_t) dt`. Here `f` is defined on `S ∪ {∞}`, with
`f(∞) = 0`. -/
theorem isPerfectAdditiveFunctional_integral_and_additivePotential_eq (hQ : IsFellerFamily T Q) {f : OnePoint S → ℝ≥0}
    (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) (h0 : f OnePoint.infty = 0) :
    IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
        (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      ∀ (α : ℝ≥0) x, additivePotential Q (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) α x =
        ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal := by
  exact Kallenberg.Internal.LocalTime.isPerfectAdditiveFunctional_integral_and_additivePotential_eq hQ hf hb h0

/-- [kallenberg2021], Lemma 29.19: let `A` and `B` be continuous additive functionals of a Feller
process, and `α ≥ 0`. If `U_A^α = U_B^α < ∞` on `S`, then `A = B` almost surely, under `P_x` for
every `x`. -/
theorem indistinguishable_of_additivePotential_eq_of_isFellerFamily (hQ : IsFellerFamily T Q) {A B : ℝ≥0 → FellerPath S → ℝ}
    (hA : IsFellerAdditiveFunctional Q A) (hB : IsFellerAdditiveFunctional Q B) (α : ℝ≥0)
    (hAB : ∀ x : S, additivePotential Q A α x = additivePotential Q B α x) (hfin : ∀ x : S, additivePotential Q A α x < ∞)
    (x : OnePoint S) : Indistinguishable (Q x) A B := by
  exact Kallenberg.Internal.LocalTime.indistinguishable_of_additivePotential_eq_of_isFellerFamily hQ hA hB α hAB hfin x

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
  exact Kallenberg.Internal.LocalTime.exists_isPerfectAdditiveFunctional_additivePotential_eq hQ hα hf

end Feller

end Kallenberg
