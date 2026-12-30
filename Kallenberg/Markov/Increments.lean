/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Groups
public import Kallenberg.Internal.Markov.Recursion

/-! # Independent increments and random recursions

[kallenberg2021], 11.5 and 11.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u

/-! ### Definitions: Markov processes, independent increments, random recursions, path laws -/

namespace Kallenberg

/-! ### 11.5 -/

section Groups

variable {Ω ι G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : ι → Ω → G} {𝓕 : Filtration ι m}

/-- [kallenberg2021], Theorem 11.5, the equivalence of (i) and (ii): `X` is `𝓕`-Markov with
invariant transition kernels iff it has `𝓕`-independent increments. The kernels may be asked to
satisfy (3) only, or to form an exact transition system. -/
theorem spaceHomogeneous_tfae :
    [∃ μ : ι → ι → Kernel G G, HasTransitionKernels X 𝓕 μ P ∧
        ∀ s t, s ≤ t → (μ s t).IsEquivariant G,
      ∃ μ : ι → ι → Kernel G G, Kernel.IsTransitionSystem μ ∧ HasTransitionKernels X 𝓕 μ P ∧
        ∀ s t, s ≤ t → (μ s t).IsEquivariant G,
      HasFilteredIndepIncrements X 𝓕 P].TFAE := by
  exact Kallenberg.Internal.Markov.spaceHomogeneous_tfae

/-- [kallenberg2021], Theorem 11.5, formula (6): a process with `𝓕`-independent increments has the
transition kernels `μ s t (r, B) = P((X s)⁻¹ X t ∈ r⁻¹ B)`, and they form a transition system. -/
theorem exists_transitionKernels_of_indepIncrements (hX : HasFilteredIndepIncrements X 𝓕 P) :
    ∃ μ : ι → ι → Kernel G G, Kernel.IsTransitionSystem μ ∧ HasTransitionKernels X 𝓕 μ P ∧
      ∀ s t, s ≤ t → ∀ r B, MeasurableSet B →
        μ s t r B = P {ω | r * ((X s ω)⁻¹ * X t ω) ∈ B} := by
  exact Kallenberg.Internal.Markov.exists_transitionKernels_of_indepIncrements hX

/-- [kallenberg2021], Theorem 11.5, formula (6): invariant transition kernels of `X` are given by
(6) at every point, not only almost everywhere. -/
theorem apply_eq_of_isEquivariant {μ : ι → ι → Kernel G G} (hX : HasTransitionKernels X 𝓕 μ P)
    {s t : ι} (hst : s ≤ t) (hμ : (μ s t).IsEquivariant G) (r : G) {B : Set G}
    (hB : MeasurableSet B) : μ s t r B = P {ω | r * ((X s ω)⁻¹ * X t ω) ∈ B} := by
  exact Kallenberg.Internal.Markov.apply_eq_of_isEquivariant hX hst hμ r hB

/-- [kallenberg2021], before Theorem 11.5: for the induced filtration and a time set with first
element `⊥`, the increments are `𝓕`-independent iff, for all `t₀ ≤ ⋯ ≤ tₙ`, the increments between
these times are mutually independent and jointly independent of `X ⊥`. -/
theorem hasFilteredIndepIncrements_induced_iff [OrderBot ι] (hX : ∀ t, Measurable (X t)) :
    HasFilteredIndepIncrements X (Filtration.induced X hX) P ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ι), Monotone t →
        iIndepFun (fun (i : Fin n) ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P ∧
          IndepFun (X ⊥) (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P := by
  exact Kallenberg.Internal.Markov.hasFilteredIndepIncrements_induced_iff hX

end Groups

/-! ### 11.6 -/

section Recursion

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℕ → Ω → S}

/-- [kallenberg2021], Proposition 11.6, the equivalence of (i) and (ii): a process on `ℕ` in a Borel
space is Markov, for its induced filtration, iff on an extension of the probability space it
satisfies a recursion `X (n + 1) = f n (X n, ϑ n)` with i.i.d. uniform `ϑ n` independent of `X 0`.
-/
theorem isMarkovProcess_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n)) :
    IsMarkovProcess X (Filtration.induced X hX) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : ℕ → S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P' := by
  exact Kallenberg.Internal.Markov.isMarkovProcess_iff_exists_isRandomRecursion hX

/-- [kallenberg2021], Proposition 11.6, the equivalence with given one-step kernels `κ n`: they are
transition kernels of `X` iff the recursion can be chosen with `κ n x` the law of `f n (x, ϑ)`, `ϑ`
uniform, for almost every `x` for the law of `X n`. -/
theorem hasTransitionKernels_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n))
    (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    HasTransitionKernels X (Filtration.induced X hX) (Kernel.ofSteps κ) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : ℕ → S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P' ∧
          ∀ n, ∀ᵐ x ∂P.map (X n), κ n x = (volume : Measure I).map fun v ↦ f n (x, v) := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_iff_exists_isRandomRecursion hX κ

/-- [kallenberg2021], Proposition 11.6, the kernels: if `X` satisfies the recursion, then the laws
of `f n (x, ϑ)`, `ϑ` uniform, are one-step transition kernels of `X`, and any others agree with them
for almost every `x` for the law of `X n`. -/
theorem transitionKernels_of_isRandomRecursion (hX : ∀ n, Measurable (X n)) {f : ℕ → S × I → S}
    {ϑ : ℕ → Ω → I} (h : IsRandomRecursion X f ϑ P) :
    (∃ κ : ℕ → Kernel S S, (∀ n, IsMarkovKernel (κ n)) ∧
      (∀ n x, κ n x = (volume : Measure I).map fun v ↦ f n (x, v)) ∧
      HasTransitionKernels X (Filtration.induced X hX) (Kernel.ofSteps κ) P) ∧
    ∀ μ : ℕ → ℕ → Kernel S S, HasTransitionKernels X (Filtration.induced X hX) μ P →
      ∀ n, ∀ᵐ x ∂P.map (X n), μ n (n + 1) x = (volume : Measure I).map fun v ↦ f n (x, v) := by
  exact Kallenberg.Internal.Markov.transitionKernels_of_isRandomRecursion hX h

/-- [kallenberg2021], Proposition 11.6, last assertion: `X` is a time-homogeneous Markov process iff
the recursion can be chosen, on an extension of the probability space, with the same `f` at every
step. -/
theorem timeHomogeneous_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n)) :
    (∃ μ : ℕ → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
        HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ μ (t - s)) P) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) (fun _ ↦ f) ϑ P' := by
  exact Kallenberg.Internal.Markov.timeHomogeneous_iff_exists_isRandomRecursion hX

end Recursion

end Kallenberg

