/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.PathLaws

/-! # Finite-dimensional laws, existence and stationarity

[kallenberg2021], 11.2 to 11.4, 11.7 and 11.11.

The existence theorem assumes that the kernels at equal times are the identity. A counterexample
treats the reading that assumes only the Chapman–Kolmogorov relation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u

/-! ### Definitions: Markov processes, independent increments, random recursions, path laws -/

namespace Kallenberg

/-! ### 11.1 to 11.3 -/

section Basic

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {μ : ι → ι → Kernel S S}

/-- [kallenberg2021], Proposition 11.2 (i): for `t₀ ≤ ⋯ ≤ tₙ`, the law of `(X t₀, …, X tₙ)` is
`ν_{t₀} ⊗ μ_{t₀,t₁} ⊗ ⋯ ⊗ μ_{tₙ₋₁,tₙ}`, where `ν_{t₀}` is the law of `X t₀`. -/
theorem map_finite_dim_eq (hX : HasTransitionKernels X 𝓕 μ P) {n : ℕ} {t : Fin (n + 1) → ι}
    (ht : Monotone t) :
    P.map (fun ω i ↦ X (t i) ω) =
      (P.map (X (t 0)) ⊗ₘ Kernel.chainProd fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)).map
        fun p ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2 := by
  exact Kallenberg.Internal.Markov.map_finite_dim_eq hX ht

/-- [kallenberg2021], Proposition 11.2 (ii): for `t₀ ≤ ⋯ ≤ tₙ`, the conditional law of
`(X t₁, …, X tₙ)` given `𝓕 t₀` is `(μ_{t₀,t₁} ⊗ ⋯ ⊗ μ_{tₙ₋₁,tₙ})(X t₀, ·)`. -/
theorem condExp_finite_dim_ae_eq (hX : HasTransitionKernels X 𝓕 μ P) {n : ℕ} {t : Fin (n + 1) → ι}
    (ht : Monotone t) {B : Set (Fin n → S)} (hB : MeasurableSet B) :
    P⟦(fun ω (i : Fin n) ↦ X (t i.succ) ω) ⁻¹' B | 𝓕 (t 0)⟧ =ᵐ[P]
      fun ω ↦ (Kernel.chainProd (fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)) (X (t 0) ω)).real B := by
  exact Kallenberg.Internal.Markov.condExp_finite_dim_ae_eq hX ht hB

/-- [kallenberg2021], before Proposition 11.2: when time begins at `⊥`, the law of the whole process
is determined by its transition kernels and its initial distribution. -/
theorem map_path_eq_of_hasTransitionKernels [OrderBot ι] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ι → Ω' → S} {𝓖 : Filtration ι m'}
    (hX : HasTransitionKernels X 𝓕 μ P) (hY : HasTransitionKernels Y 𝓖 μ P')
    (h : P.map (X ⊥) = P'.map (Y ⊥)) :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ Y t ω) := by
  exact Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels hX hY h

/-- [kallenberg2021], Corollary 11.3 (Chapman, Smoluchovsky): for `s ≤ t ≤ u`,
`μ s u = (μ s t)(μ t u)` almost everywhere for the law of `X s`. Borel spaces are covered. -/
theorem chapmanKolmogorov_ae [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) {s t v : ι} (hst : s ≤ t) (htv : t ≤ v) :
    μ s v =ᵐ[P.map (X s)] μ t v ∘ₖ μ s t := by
  exact Kallenberg.Internal.Markov.chapmanKolmogorov_ae hX hst htv

end Basic

/-! ### 11.4 -/

section Existence

variable {ι S : Type*} [LinearOrder ι] [OrderBot ι] [MeasurableSpace S] {μ : ι → ι → Kernel S S}

/-- [kallenberg2021], Theorem 11.4 (Kolmogorov), with kernels at equal times equal to the identity.
For a time set with first element `⊥`, a Borel space, a probability measure `ν` and a transition
system `μ`, there is a Markov process with initial distribution `ν` and transition kernels `μ`: the
coordinate process on `ι → S`, under exactly one law. -/
theorem existsUnique_isPathLaw [StandardBorelSpace S] (hμ : Kernel.IsTransitionSystem μ)
    (ν : Measure S) [IsProbabilityMeasure ν] : ∃! Q : Measure (ι → S), IsPathLaw μ ν Q := by
  exact Kallenberg.Internal.Markov.existsUnique_isPathLaw hμ ν

/-- [kallenberg2021], before Lemma 11.7: the law of a process with transition kernels `μ` is the
path law for `μ` and its initial distribution. -/
theorem isPathLaw_map {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → S} {𝓕 : Filtration ι m} (hX : HasTransitionKernels X 𝓕 μ P) :
    IsPathLaw μ (P.map (X ⊥)) (P.map fun ω t ↦ X t ω) := by
  exact Kallenberg.Internal.Markov.isPathLaw_map hX

end Existence

/-- [kallenberg2021], Theorem 11.4, the counterexample to the literal reading: on `{0, 1}` and in
discrete time, the kernels all equal to `δ₀` are probability kernels and satisfy (4), but no process
with these transition kernels starts from `δ₁`. -/
theorem const_dirac_counterexample {μ : ℕ → ℕ → Kernel Bool Bool}
    (hμ : ∀ s t, μ s t = Kernel.const Bool (Measure.dirac false)) :
    (∀ s t, IsMarkovKernel (μ s t)) ∧ (∀ s t v, s ≤ t → t ≤ v → μ s v = μ t v ∘ₖ μ s t) ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℕ m) (X : ℕ → Ω → Bool),
        IsProbabilityMeasure P → HasTransitionKernels X 𝓕 μ P →
          P.map (X 0) ≠ Measure.dirac true := by
  exact Kallenberg.Internal.Markov.const_dirac_counterexample hμ

/-- [kallenberg2021], Theorem 11.4: the literal reading, without a condition on the kernels at equal
times, does not hold. -/
theorem not_existsProcessOfChapmanKolmogorovWithoutIdentity : ¬ ExistsProcessOfChapmanKolmogorovWithoutIdentity.{u} := by
  exact Kallenberg.Internal.Markov.not_existsProcessOfChapmanKolmogorovWithoutIdentity

/-! ### 11.7 -/

section Mixtures

variable {ι S : Type*} [LinearOrder ι] [OrderBot ι] [MeasurableSpace S] {μ : ι → ι → Kernel S S}

/-- [kallenberg2021], Lemma 11.7: the path laws `P_x` started from the points `x` depend measurably
on `x`, and `P_ν A = ∫ P_x A ν(dx)` for every initial distribution `ν` and measurable `A`. The
book's case is `μ s t = μ (t - s)` on `ℕ` or `ℝ≥0`. -/
theorem pathLaw_mixture {Q : S → Measure (ι → S)}
    (hQ : ∀ x, IsPathLaw μ (Measure.dirac x) (Q x)) :
    Measurable Q ∧ ∀ (ν : Measure S) (Qν : Measure (ι → S)), IsPathLaw μ ν Qν →
      ∀ A, MeasurableSet A → Qν A = ∫⁻ x, Q x A ∂ν := by
  exact Kallenberg.Internal.Markov.pathLaw_mixture hQ

/-- [kallenberg2021], Lemma 11.7, with the existence given by Theorem 11.4: a transition system on a
Borel space has a probability kernel `x ↦ P_x` from `S` to the path space, and `P_ν` is the mixture
`∫ P_x ν(dx)`. -/
theorem exists_kernel_isPathLaw [StandardBorelSpace S] (hμ : Kernel.IsTransitionSystem μ) :
    ∃ Q : Kernel S (ι → S), IsMarkovKernel Q ∧ (∀ x, IsPathLaw μ (Measure.dirac x) (Q x)) ∧
      ∀ (ν : Measure S) [IsProbabilityMeasure ν], IsPathLaw μ ν (ν.bind Q) := by
  exact Kallenberg.Internal.Markov.exists_kernel_isPathLaw hμ

end Mixtures

/-! ### 11.11 -/

section Stationarity

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [Sub ι]
  [OrderedSub ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m} {μ : ι → Kernel S S}

/-- [kallenberg2021], before Lemma 11.11: the law at time `t` of a time-homogeneous Markov process
is `ν (μ t)`, where `ν` is its initial distribution. -/
theorem map_eq_bind_initial (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) (t : ι) :
    P.map (X t) = (P.map (X 0)).bind (μ t) := by
  exact Kallenberg.Internal.Markov.map_eq_bind_initial hX t

/-- [kallenberg2021], Lemma 11.11: a time-homogeneous Markov process with transition kernels `μ t`
and initial distribution `ν` is stationary iff `ν (μ t) = ν` for every `t`. The time sets `ℕ` and
`ℝ≥0` are covered. -/
theorem isStationaryProcess_iff_invariant (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {ν : Measure S} (hν : P.map (X 0) = ν) :
    IsStationaryProcess X P ↔ ∀ t, (μ t).Invariant ν := by
  exact Kallenberg.Internal.Markov.isStationaryProcess_iff_invariant hX hν

end Stationarity

end Kallenberg

