/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Feller.Dissipative
public import Kallenberg.FunctionalConvergence.SkorohodSpace

/-! # Definitions: initial laws and convergence of the laws of paths

[kallenberg2021], 17.25, 17.28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

/-- The space `S` with one added point is Polish, if `S` is locally compact, second countable and
Hausdorff. The instance gives the σ-field of the paths in `OnePoint S` as the Borel σ-field of the
Skorohod topology. -/
instance OnePoint.polishSpace_of_locallyCompactSpace {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] : PolishSpace (OnePoint S) :=
  Kallenberg.Internal.Feller.polishSpace_onePoint S

/-! ### Definitions: convergence of the paths for all convergent initial laws -/

namespace ProbabilityTheory

section Definitions

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)]

/-- For the path convergence in [kallenberg2021], Theorem 17.25 (iv), fix a set `A` in `S ∪ {∞}`.
The condition says that for any Feller processes `X n` and `Z` with semigroups `Tn n` and `T`,
càdlàg paths in `S ∪ {∞}`, and initial values in `A` almost surely, convergence `X n 0 → Z 0` in
distribution in `S ∪ {∞}` implies `X n → Z` in distribution for the Skorohod topology. The sample
spaces, filtrations, and initial laws are arbitrary. Taking `A = Set.range (↑)` restricts the
initial values to `S`. In that case convergence in distribution in `S` is equivalent to convergence
in distribution in `S ∪ {∞}` by `Kallenberg.tendstoInDistribution_coe_onePoint_iff`. Taking
`A = Set.univ` allows initial laws that charge `∞`. The sample spaces can be in any two universes,
as described by `Kallenberg.fellerPathsTendstoFrom_iff_canonical`. -/
def FellerPathsTendstoFrom (A : Set (OnePoint S)) (Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : Prop :=
  ∀ (Ω : ℕ → Type v) (m : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n)) (Ω' : Type w) (m' : MeasurableSpace Ω') (P' : Measure Ω')
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] (𝓕 : ∀ n, Filtration ℝ≥0 (m n)) (𝓕' : Filtration ℝ≥0 m')
    (X : ∀ n, Ω n → CadlagMap ℝ≥0 (OnePoint S)) (Z : Ω' → CadlagMap ℝ≥0 (OnePoint S)),
    (∀ n, IsFellerProcess (Tn n) (fun t ω ↦ X n ω t) (𝓕 n) (P n)) → IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕' P' →
      (∀ n, ∀ᵐ ω ∂P n, X n ω 0 ∈ A) → (∀ᵐ ω ∂P', Z ω 0 ∈ A) →
        TendstoInDistribution (fun n ω ↦ X n ω 0) atTop (fun ω ↦ Z ω 0) P P' → TendstoInDistribution X atTop Z P P'

/-- For the path convergence in [kallenberg2021], Theorem 17.28 (iv), fix a set `A` in `S ∪ {∞}`.
Let `Y n` be any Markov chains in `S` with one-step kernels `κ n`, let `X n` have càdlàg paths that
almost surely satisfy `X n t = Y n [t / h n]` for all `t`, and let `Z` be any Feller process with
semigroup `T` and càdlàg paths in `S ∪ {∞}` whose initial value lies in `A` almost surely. The
condition says that convergence `Y n 0 → Z 0` in distribution in `S ∪ {∞}` implies `X n → Z` in
distribution for the Skorohod topology. The sample spaces, filtrations, and initial laws are
arbitrary. Taking `A = Set.range (↑)` restricts the initial value of `Z` to `S`. Taking
`A = Set.univ` allows the limiting initial law to charge `∞`. The chains take values in `S`. -/
def MarkovChainPathsTendstoFrom [MeasurableSpace S] [BorelSpace S] (A : Set (OnePoint S)) (κ : ℕ → Kernel S S) (h : ℕ → ℝ≥0)
    (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : Prop :=
  ∀ (Ω : ℕ → Type v) (m : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n)) (Ω' : Type w) (m' : MeasurableSpace Ω') (P' : Measure Ω')
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] (𝓕 : ∀ n, Filtration ℕ (m n)) (𝓕' : Filtration ℝ≥0 m')
    (Y : ∀ n, ℕ → Ω n → S) (X : ∀ n, Ω n → CadlagMap ℝ≥0 (OnePoint S)) (Z : Ω' → CadlagMap ℝ≥0 (OnePoint S)),
    (∀ n, HasTransitionKernels (Y n) (𝓕 n) (fun i j ↦ κ n ^ (j - i)) (P n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = (Y n ⌊t / h n⌋₊ ω : OnePoint S)) → IsFellerProcess T (fun t ω ↦ Z ω t) 𝓕' P' →
        (∀ᵐ ω ∂P', Z ω 0 ∈ A) → TendstoInDistribution (fun n ω ↦ (Y n 0 ω : OnePoint S)) atTop (fun ω ↦ Z ω 0) P P' →
          TendstoInDistribution X atTop Z P P'

end Definitions

end ProbabilityTheory
