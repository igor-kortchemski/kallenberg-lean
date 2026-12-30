/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Kernels
public import Kallenberg.Internal.Markov.MarkovProperty

/-! # The Markov property and transition kernels

[kallenberg2021], 11.1.

The module compares the three notions of `Kallenberg.Markov.Definitions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u

/-! ### Definitions: induced filtration, shifts, stationarity -/

namespace MeasureTheory

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The induced filtration is the smallest one to which the process is adapted. -/
theorem Filtration.induced_le_iff [Preorder ι] {X : ι → Ω → S} (hX : ∀ t, Measurable (X t))
    {𝓕 : Filtration ι m} : Filtration.induced X hX ≤ 𝓕 ↔ Adapted 𝓕 X := by
  exact Kallenberg.Internal.Markov.Filtration_induced_le_iff hX

/-- The filtration induced by the coordinate process on `ι → S` is Mathlib's `Filtration.piLE`. -/
theorem Filtration.induced_eval_eq_piLE [Preorder ι] :
    Filtration.induced (fun (t : ι) (x : ι → S) ↦ x t) (fun t ↦ measurable_pi_apply t) =
      Filtration.piLE := by
  exact Kallenberg.Internal.Markov.Filtration_induced_eval_eq_piLE

/-- A process that does not depend on time is stationary. -/
theorem isStationaryProcess_const [Add ι] {ξ : Ω → S} (hξ : Measurable ξ) (P : Measure Ω) :
    IsStationaryProcess (fun _ : ι ↦ ξ) P := by
  exact Kallenberg.Internal.Markov.isStationaryProcess_const hξ P

end MeasureTheory

/-! ### Definitions: products of kernels, transition systems and semigroups -/

namespace ProbabilityTheory.Kernel

variable {ι S : Type*} [MeasurableSpace S]

/-- A product of probability kernels is a probability kernel. -/
theorem isMarkovKernel_chainProd {n : ℕ} (κ : Fin n → Kernel S S) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (chainProd κ) := by
  exact Kallenberg.Internal.Markov.isMarkovKernel_chainProd κ

/-- [kallenberg2021], before Proposition 11.2: the defining formula of `μ ⊗ ν`, for `μ` followed by
a product of kernels. -/
theorem lintegral_chainProd_succ {n : ℕ} (κ : Fin (n + 1) → Kernel S S) [∀ i, IsMarkovKernel (κ i)]
    (x : S) {f : (Fin (n + 1) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂chainProd κ x =
      ∫⁻ y, ∫⁻ z, f (Fin.cons (α := fun _ ↦ S) y z) ∂chainProd (fun i ↦ κ i.succ) y ∂κ 0 x := by
  exact Kallenberg.Internal.Markov.lintegral_chainProd_succ κ x hf

/-- [kallenberg2021], before Proposition 11.2: for two kernels, `chainProd` is the book's `μ ⊗ ν`,
that is `(μ ⊗ ν)(x, B) = ∫ μ(x, dy) ∫ ν(y, dz) 1_B(y, z)`. -/
theorem chainProd_two_apply (μ ν : Kernel S S) [IsMarkovKernel μ] [IsMarkovKernel ν] (x : S)
    {B : Set (Fin 2 → S)} (hB : MeasurableSet B) :
    chainProd ![μ, ν] x B = ∫⁻ y, ν y {z | ![y, z] ∈ B} ∂μ x := by
  exact Kallenberg.Internal.Markov.chainProd_two_apply μ ν x hB

/-- [kallenberg2021], before Proposition 11.6: a semigroup is a transition system
`μ s t = μ (t - s)`. The time sets `ℕ` and `ℝ≥0` are covered. -/
theorem isTransitionSystem_sub_iff [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [CanonicallyOrderedAdd ι] [Sub ι] [OrderedSub ι] {μ : ι → Kernel S S} :
    IsTransitionSystem (fun s t ↦ μ (t - s)) ↔ IsTransitionSemigroup μ := by
  exact Kallenberg.Internal.Markov.isTransitionSystem_sub_iff

/-- [kallenberg2021], before Theorem 11.4: in discrete time the exact relation (4) is no
restriction. Any one-step probability kernels are those of a transition system. -/
theorem isTransitionSystem_ofSteps (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    IsTransitionSystem (ofSteps κ) ∧ ∀ n, ofSteps κ n (n + 1) = κ n := by
  exact Kallenberg.Internal.Markov.isTransitionSystem_ofSteps κ

/-- [kallenberg2021], before Theorem 11.5: on a group acting on itself by left multiplication,
`Kernel.IsEquivariant` is the book's invariance `μ(r, B) = μ(1, r⁻¹ B)`. -/
theorem isEquivariant_self_iff {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {κ : Kernel G G} :
    κ.IsEquivariant G ↔ ∀ r B, MeasurableSet B → κ r B = κ 1 {x | r * x ∈ B} := by
  exact Kallenberg.Internal.Markov.isEquivariant_self_iff

end ProbabilityTheory.Kernel

/-! ### Definitions: Markov processes, independent increments, random recursions, path laws -/

namespace Kallenberg

/-! ### Bridges between the three layers -/

section Layers

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {μ μ' : ι → ι → Kernel S S}

/-- [kallenberg2021], after formula (1): the Markov property for a filtration implies it for any
smaller one to which the process is adapted. The weakest version is that of the induced filtration.
-/
theorem isMarkovProcess_of_le {𝓖 : Filtration ι m} (hX : IsMarkovProcess X 𝓕 P) (h : 𝓖 ≤ 𝓕)
    (hadapted : Adapted 𝓖 X) : IsMarkovProcess X 𝓖 P := by
  exact Kallenberg.Internal.Markov.isMarkovProcess_of_le hX h hadapted

/-- [kallenberg2021], after formula (1): transition kernels for a filtration are transition kernels
for any smaller one to which the process is adapted. -/
theorem hasTransitionKernels_of_le {𝓖 : Filtration ι m} (hX : HasTransitionKernels X 𝓕 μ P)
    (h : 𝓖 ≤ 𝓕) (hadapted : Adapted 𝓖 X) : HasTransitionKernels X 𝓖 μ P := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_of_le hX h hadapted

/-- [kallenberg2021], formula (3), from the second layer to the first and back: the `μ s t` are
transition kernels of `X` iff `X` is Markov and `μ s t` is the conditional distribution of `X t`
given `X s`. -/
theorem hasTransitionKernels_iff (hμ : ∀ ⦃s t⦄, s ≤ t → IsMarkovKernel (μ s t)) :
    HasTransitionKernels X 𝓕 μ P ↔
      IsMarkovProcess X 𝓕 P ∧ ∀ ⦃s t⦄, s ≤ t → HasCondDistrib (X t) (X s) (μ s t) P := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_iff hμ

/-- [kallenberg2021], formula (3), from the first layer to the second: a Markov process in a Borel
space has transition kernels. -/
theorem exists_hasTransitionKernels [StandardBorelSpace S] (hX : IsMarkovProcess X 𝓕 P) :
    ∃ μ : ι → ι → Kernel S S, HasTransitionKernels X 𝓕 μ P := by
  exact Kallenberg.Internal.Markov.exists_hasTransitionKernels hX

/-- The transition kernels of a process are unique almost everywhere: `μ s t` for the law of `X s`.
-/
theorem hasTransitionKernels_ae_unique [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) (hX' : HasTransitionKernels X 𝓕 μ' P) {s t : ι}
    (hst : s ≤ t) : μ s t =ᵐ[P.map (X s)] μ' s t := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_ae_unique hX hX' hst

/-- The kernels at equal times are the identity almost everywhere. A transition system asks for it
at every point. -/
theorem hasTransitionKernels_self_ae_eq_id [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) (t : ι) : μ t t =ᵐ[P.map (X t)] Kernel.id := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_self_ae_eq_id hX t

/-- [kallenberg2021], before Theorem 11.4, in discrete time: `X` has the transition system built on
the one-step kernels `κ` iff it is adapted and `P(X (n + 1) ∈ B | 𝓕 n) = κ n (X n, B)` a.s. -/
theorem hasTransitionKernels_ofSteps_iff {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m} (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    HasTransitionKernels X 𝓕 (Kernel.ofSteps κ) P ↔
      Adapted 𝓕 X ∧ ∀ n B, MeasurableSet B →
        P⟦X (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P] fun ω ↦ (κ n (X n ω)).real B := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_ofSteps_iff κ

/-- [kallenberg2021], before Theorem 11.4, from the second layer to the third in discrete time: any
versions of the one-step kernels of a process generate an exact transition system for it. -/
theorem hasTransitionKernels_ofSteps_self {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    {μ : ℕ → ℕ → Kernel S S} (hX : HasTransitionKernels X 𝓕 μ P) :
    Kernel.IsTransitionSystem (Kernel.ofSteps fun n ↦ μ n (n + 1)) ∧
      HasTransitionKernels X 𝓕 (Kernel.ofSteps fun n ↦ μ n (n + 1)) P := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_ofSteps_self hX

end Layers

/-! ### 11.1 to 11.3 -/

section Basic

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {μ : ι → ι → Kernel S S}

/-- [kallenberg2021], Lemma 11.1, extended Markov property: `𝓕 t` and the whole future `X u`,
`u ≥ t`, are conditionally independent given `X t`. -/
theorem condIndepField_iSup_future (hX : IsMarkovProcess X 𝓕 P) (t : ι) :
    CondIndepField (MeasurableSpace.comap (X t) inferInstance) (𝓕 t)
      (⨆ v ≥ t, MeasurableSpace.comap (X v) inferInstance) P := by
  exact Kallenberg.Internal.Markov.condIndepField_iSup_future hX t

/-- [kallenberg2021], Lemma 11.1, footnote: on `ℕ` or `ℝ≥0`, `𝓕 t` and the shifted process `θ_t X`
are conditionally independent given `X t`. -/
theorem condIndepField_shiftPath {ι : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : IsMarkovProcess X 𝓕 P) (t : ι) :
    CondIndepField (MeasurableSpace.comap (X t) inferInstance) (𝓕 t)
      (MeasurableSpace.comap (fun ω ↦ shiftPath t fun s ↦ X s ω) inferInstance) P := by
  exact Kallenberg.Internal.Markov.condIndepField_shiftPath hX t

end Basic

end Kallenberg

