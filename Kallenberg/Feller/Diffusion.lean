/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.LocalOperatorChecks
public import Kallenberg.Internal.Feller.EllipticGenerator
public import Kallenberg.Internal.Feller.DiffusionLocality
public import Kallenberg.Internal.Feller.ContinuousPathKernel

/-! # Feller diffusions and elliptic operators

[kallenberg2021], 17.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.24: Feller diffusions and elliptic operators -/

section Diffusions

section Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Check of `smoothCompactSupport`: on a finite-dimensional space, the class `Ĉ^∞` is dense in
`C₀(E)`. -/
theorem dense_smoothCompactSupport [FiniteDimensional ℝ E] : Dense (smoothCompactSupport E : Set C₀(E, ℝ)) := by
  exact Kallenberg.Internal.Feller.dense_smoothCompactSupport

/-- Check of `IsLocalOnSmooth`: if the domain contains `Ĉ^∞`, then `A` is local on `Ĉ^∞` iff
`A f(x)` depends only on the values of `f ∈ Ĉ^∞` near `x`. -/
theorem isLocalOnSmooth_iff {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : smoothCompactSupport E ≤ A.domain) :
    A.IsLocalOnSmooth ↔ ∀ (f g : smoothCompactSupport E) (x : E), (∀ᶠ y in 𝓝 x, f.1 y = g.1 y) →
      A ⟨f, hA f.2⟩ x = A ⟨g, hA g.2⟩ x := by
  exact Kallenberg.Internal.Feller.isLocalOnSmooth_iff hA

/-- Check of `IsLocalOnSmooth`: multiples of the identity are local, and the translation
`f ↦ f(· + v)` is not, for `v ≠ 0` in a finite-dimensional space. -/
theorem isLocalOnSmooth_examples [FiniteDimensional ℝ E] (c : ℝ) {v : E} (hv : v ≠ 0) {A : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ)}
    (hA : ∀ f x, A f x = f (x + v)) :
    ((c • LinearMap.id : C₀(E, ℝ) →ₗ[ℝ] C₀(E, ℝ)).toPMap ⊤).IsLocalOnSmooth ∧ ¬ (A.toPMap ⊤).IsLocalOnSmooth := by
  exact Kallenberg.Internal.Feller.isLocalOnSmooth_examples c hv hA

open scoped Laplacian in
/-- Check of `ellipticOperator`: for `a` the identity matrix, `b = 0` and `c = 0`, it is half the
Laplacian. -/
theorem ellipticOperator_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) f x = 1 / 2 * (Δ f) x := by
  exact Kallenberg.Internal.Feller.ellipticOperator_one f x

end Checks

variable {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
  {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
  {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))}

omit [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] in
/-- [kallenberg2021], before Theorem 17.24, the local positive-maximum principle: let the generator
`A` of a Feller semigroup on `ℝ^d` be local on `Ĉ^∞`, with `Ĉ^∞` in its domain. If `f ∈ Ĉ^∞` has a
local maximum at `x`, with `f(x) ≥ 0`, then `A f(x) ≤ 0`. -/
theorem generator_apply_nonpos_of_isLocalMax (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hmax : IsLocalMax f.1 x) (hx : 0 ≤ f.1 x) :
    semigroupGenerator T ⟨f, hD f.2⟩ x ≤ 0 := by
  exact Kallenberg.Internal.Feller.generator_apply_nonpos_of_isLocalMax hT hD hloc f hmax hx

/-- [kallenberg2021], Theorem 17.24 (Dynkin), (i) ⇔ (ii): let `A` be the generator of a Feller
process `X` in `ℝ^d`, with `Ĉ^∞` in its domain. Then `X` is continuous on `[0, ζ)` almost surely
under `P_ν`, for every initial law `ν` on `ℝ^d ∪ {∞}`, iff `A` is local on `Ĉ^∞`. A jump to `∞` at
time `ζ` is allowed. -/
theorem ae_continuousOn_iff_isLocalOnSmooth (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain) :
    (∀ (ν : Measure (OnePoint (EuclideanSpace ℝ (Fin d)))) [IsProbabilityMeasure ν], ∀ᵐ x ∂ν.bind Q,
        ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1}) ↔
      (semigroupGenerator T).IsLocalOnSmooth := by
  exact Kallenberg.Internal.Feller.ae_continuousOn_iff_isLocalOnSmooth hQ hD

omit [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] in
/-- [kallenberg2021], Theorem 17.24, formula (17): if the generator `A` of a Feller semigroup on
`ℝ^d` is local on `Ĉ^∞`, with `Ĉ^∞` in its domain, then there are continuous functions `a^{ij}`,
`b^i` and `c` on `ℝ^d`, with `c ≥ 0` and with `(a^{ij}(x))` symmetric and nonnegative definite for
every `x`, such that `A f(x) = ½ ∑ a^{ij}(x) ∂²_{ij} f(x) + ∑ b^i(x) ∂_i f(x) - c(x) f(x)` for all
`f ∈ Ĉ^∞` and all `x ∈ ℝ^d`. The book prints `x ∈ ℝ₊`, a misprint. -/
theorem exists_ellipticOperator_eq_generator (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) :
    ∃ (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (c : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i j, Continuous fun x ↦ a x i j) ∧ (∀ i, Continuous fun x ↦ b x i) ∧ Continuous c ∧ (∀ x, 0 ≤ c x) ∧
        (∀ x, (a x).PosSemidef) ∧
        ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
          semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x := by
  exact Kallenberg.Internal.Feller.exists_ellipticOperator_eq_generator hT hD hloc

/-- [kallenberg2021], Theorem 17.24, closing sentences: if the generator is local on `Ĉ^∞`, the
canonical space can be replaced by the set of paths that are continuous on `[0, ζ)`. The laws `P_x`
come from a unique kernel to this smaller space. The coordinate process on it is called a canonical
Feller diffusion. -/
theorem existsUnique_kernel_continuousOn (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) :
    ∃! Q' : Kernel (OnePoint (EuclideanSpace ℝ (Fin d)))
        {x : FellerPath (EuclideanSpace ℝ (Fin d)) // ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1}},
      Q'.map Subtype.val = Q := by
  exact Kallenberg.Internal.Feller.existsUnique_kernel_continuousOn hQ hD hloc

end Diffusions

end Kallenberg

