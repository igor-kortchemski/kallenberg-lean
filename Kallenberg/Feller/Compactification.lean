/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Internal.Feller.CompactifiedSemigroup

/-! # Compactification and transition kernels

[kallenberg2021], 17.13, 17.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.13: compactification -/

section Compactification

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], Lemma 17.13: for a Feller semigroup `T` on `C₀(S)`, the operators
`T̂_t f = f(Δ) + T_t (f - f(Δ))` form a conservative Feller semigroup on the space of continuous
functions on `S ∪ {Δ}`, and it extends `T`: if `f ∈ C₀(S)` is extended by `f(Δ) = 0`, then `T̂_t f`
is the extension of `T_t f`. This holds also if `T` loses mass, and if `S` is compact. -/
theorem isFellerSemigroup_compactifiedSemigroup (hT : IsFellerSemigroup T) :
    IsFellerSemigroup (compactifiedSemigroup T) ∧ IsConservativeSemigroup (compactifiedSemigroup T) ∧
      ∀ t (f : C₀(S, ℝ)), compactifiedSemigroup T t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint) =
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint := by
  exact Kallenberg.Internal.Feller.isFellerSemigroup_compactifiedSemigroup hT

/-- A supplement to [kallenberg2021], Lemma 17.13: the semigroup `T̂` is the only conservative
Feller semigroup on the space of continuous functions on `S ∪ {Δ}` which extends `T`. -/
theorem eq_compactifiedSemigroup {V : ℝ≥0 → C₀(OnePoint S, ℝ) →L[ℝ] C₀(OnePoint S, ℝ)} (hV : IsFellerSemigroup V)
    (hV' : IsConservativeSemigroup V)
    (hext : ∀ t (f : C₀(S, ℝ)), V t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint) =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint) : V = compactifiedSemigroup T := by
  exact Kallenberg.Internal.Feller.eq_compactifiedSemigroup hV hV' hext

/-! ### 17.14: existence of the transition kernels -/

variable [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- [kallenberg2021], Proposition 17.14: for a Feller semigroup `T` on `C₀(S)` there is a unique
semigroup of probability kernels `μ_t` on `S ∪ {Δ}` with `T_t f (x) = ∫ f(y) μ_t(x, dy)` for all
`f ∈ C₀(S)` and `x ∈ S`, where `f(Δ) = 0`, and such that `Δ` is absorbing. The kernels are unique at
every starting point. -/
theorem existsUnique_hasFellerKernels (hT : IsFellerSemigroup T) :
    ∃! μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S), HasFellerKernels T μ := by
  exact Kallenberg.Internal.Feller.existsUnique_hasFellerKernels hT

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- [kallenberg2021], formula (11) of Chapter 17: the kernels `μ_t` of a Feller semigroup `T` also
represent the extended semigroup: `T̂_t f (x) = ∫ f(y) μ_t(x, dy)` for every continuous function `f`
on `S ∪ {Δ}` and every `x ∈ S ∪ {Δ}`. -/
theorem compactifiedSemigroup_eq_transitionOp {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) (t : ℝ≥0)
    (f : C₀(OnePoint S, ℝ)) (x : OnePoint S) : compactifiedSemigroup T t f x = (μ t).transitionOp f x := by
  exact Kallenberg.Internal.Feller.compactifiedSemigroup_eq_transitionOp hμ t f x

end Compactification

end Kallenberg

