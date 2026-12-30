/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.SpaceTimeRegularity
public import Kallenberg.Internal.PotentialTheory.ExponentialKilling
public import Kallenberg.Internal.PotentialTheory.FeynmanKacGenerator
public import Kallenberg.Internal.PotentialTheory.FeynmanKacCauchyProblem
public import Kallenberg.Internal.PotentialTheory.FeynmanKacUniqueness
public import Kallenberg.Internal.PotentialTheory.ExplodingDiffusion

/-! # Feynman–Kac formula and the Cauchy problem

[kallenberg2021], 34.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 34.1: the Cauchy problem -/

section Cauchy

/-- Check of `ContDiffOneTwoOn`: a function of class `C²` in the time and the space together is of
class `C^{1,2}` on every set of times where derivatives are unique, for example on `[0, ∞)`. -/
theorem contDiffOneTwoOn_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) : ContDiffOneTwoOn u I := by
  exact Kallenberg.Internal.PotentialTheory.contDiffOneTwoOn_of_contDiff hu hI

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

omit [SecondCountableTopology S] in
/-- [kallenberg2021], after Theorem 34.1, the interpretation by killing: let `γ` be exponential with
mean `1` and independent of `X`, and kill `X` at the time `inf {s ≥ 0 ; V_s > γ}`. Then
`E_x (e^{-V_t} f(X_t))` is the expectation of `f` at the killed process, with the value `0` after
the killing. This is also a check of `feynmanKacTransition`. Functions on `S` are extended by `0` at
`∞`, and `X` may already be killed at its terminal time. The book also assumes that `S` is second
countable; it is not needed. -/
theorem feynmanKacTransition_eq_integral_prod_expMeasure (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {f : S → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) (x : S) :
    feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x =
      ∫ p in {p : FellerPath S × ℝ | (t : WithTop ℝ≥0) < min (terminalTime p.1.1)
          (debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < ∫ s in Set.Iic q.1, (q.2.1.1 s).elim 0 v ∂lebesgueNNReal} p)},
        (p.1.1 t).elim 0 f ∂(Q x).prod (expMeasure 1) := by
  exact Kallenberg.Internal.PotentialTheory.feynmanKacTransition_eq_integral_prod_expMeasure hQ hv hv0 hvb hf hfb t x

/-- [kallenberg2021], after Theorem 34.1 and in its proof: for a Feller process with generator `A`
and a bounded, continuous `v ≥ 0`, the operators `E_x (e^{-V_t} f(X_t))` form a Feller semigroup,
whose generator is `A - v`, with the same domain. -/
theorem exists_isFellerSemigroup_feynmanKacTransition (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) :
    ∃ T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T' ∧
      (∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
        (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x) ∧
      (semigroupGenerator T').domain = (semigroupGenerator T).domain ∧
      ∀ (f : (semigroupGenerator T').domain) (g : (semigroupGenerator T).domain), (f : C₀(S, ℝ)) = g →
        ∀ x, semigroupGenerator T' f x = semigroupGenerator T g x - v x * (g : C₀(S, ℝ)) x := by
  exact Kallenberg.Internal.PotentialTheory.exists_isFellerSemigroup_feynmanKacTransition hQ hv hv0 hvb

/-- [kallenberg2021], Theorem 34.1 (ii) (Feynman, Kac): let `A` be the generator of a Feller
process, `v ≥ 0` bounded and continuous, and `f` in the domain of `A`. Then
`u(t, x) = E_x (e^{-V_t} f(X_t))` solves the Cauchy problem `∂u/∂t = A u - v u`, `u(0, ·) = f`:
every `u(t, ·)` is in the domain of `A`, and the derivative is taken in the norm of `C₀(S)`,
one-sided at `t = 0`. In this sense the paths need not be continuous. The function `u` need not be
of class `C^{1,2}`: for the constant process `u(t, ·) = f`, and `f` is any function of `C₀`. -/
theorem hasDerivWithinAt_feynmanKacTransition (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) (f : (semigroupGenerator T).domain) :
    ∃ U : ℝ≥0 → (semigroupGenerator T).domain, U 0 = f ∧
      (∀ t (x : S), (U t : C₀(S, ℝ)) x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
        (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 (f : C₀(S, ℝ))) x) ∧
      ∀ t : ℝ≥0, ∃ g : C₀(S, ℝ), (∀ x, g x = semigroupGenerator T (U t) x - v x * (U t : C₀(S, ℝ)) x) ∧
        HasDerivWithinAt (fun s : ℝ ↦ (U s.toNNReal : C₀(S, ℝ))) g (Set.Ici 0) t := by
  exact Kallenberg.Internal.PotentialTheory.hasDerivWithinAt_feynmanKacTransition hQ hv hv0 hvb f

end Feller

/-- [kallenberg2021], Theorem 34.1 (i) (Feynman, Kac): let `A` be the generator of a Feller
diffusion in `ℝ^d` which does not explode, given by the elliptic operator with coefficients
`a, b, c` on the smooth functions with compact support; by Theorem 17.24 such coefficients exist
when the generator domain contains all smooth functions with compact support and the paths are
continuous before the lifetime. Let `v ≥ 0` be continuous. Then every bounded solution `u` of class
`C^{1,2}` of `∂u/∂t = A u - v u`, `u(0, ·) = f`, is given by `u(t, x) = E_x (e^{-V_t} f(X_t))`,
`V_t = ∫_0^t v(X_s) ds`. The process may be killed inside `ℝ^d`: only the exits to infinity in
finite time are excluded. With such exits the conclusion can fail, if `A` is read as a differential
operator on the functions of class `C²`, see `exists_isCauchySolutionOn_ne_feynmanKacTransition`.
The generator is only supposed to be given by `a, b, c` on the smooth functions with compact
support. That `f` is bounded and continuous follows from the properties of `u`; `v` need not be
bounded. -/
theorem eq_feynmanKacTransition_of_isCauchySolutionOn {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsFellerFamily T Q)
    (hnoExplosion : ∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      Bornology.IsBounded {y : EuclideanSpace ℝ (Fin d) | ∃ s : ℝ≥0, s ≤ t ∧ ω.1 s = (y : OnePoint (EuclideanSpace ℝ (Fin d)))})
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x)
    {v f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCauchySolutionOn (ellipticOperator a b c) v f u (Set.Ici 0)) (hub : ∃ C, ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ C) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    u t x = feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x := by
  exact Kallenberg.Internal.PotentialTheory.eq_feynmanKacTransition_of_isCauchySolutionOn hQ hnoExplosion hD hA hv hv0 hu hub t x

/-- [kallenberg2021], Theorem 34.1 (i), does not hold for a diffusion which can explode, if its
generator is read as a differential operator applied to functions of class `C²`. (If `u(t, ·)` had
to be in the domain of the generator, a subspace of `C₀`, this example would not apply.) In `ℝ`,
move along the flow of `x³ d/dx`, which goes from `x ≠ 0` to infinity in the time `1 / (2 x²)`, and
send the path to `∞` at that time. This is a Feller process with continuous paths before its
terminal time, and its generator is `x³ d/dx` on the smooth functions with compact support. For
`v = 0` and `f = 0` the function `u(t, x) = g(t - 1 / (2 x²))`, `u(t, 0) = 0`, with
`g(s) = e^{-1/s}` for `s > 0` and `g(s) = 0` for `s ≤ 0`, is a bounded solution of class `C^{1,2}`,
and it is not `0`. -/
theorem exists_isCauchySolutionOn_ne_feynmanKacTransition [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin 1)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin 1)))] :
    ∃ (T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin 1), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin 1), ℝ))
      (Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin 1))) (FellerPath (EuclideanSpace ℝ (Fin 1))))
      (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin 1)) ≤ (semigroupGenerator T).domain) (u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsFellerFamily T Q ∧
      (∀ x, ∀ᵐ ω ∂Q x, ContinuousOn ω.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime ω.1}) ∧
      (∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)),
        semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator (fun _ ↦ 0) (fun x _ ↦ x 0 ^ 3) (fun _ ↦ 0) f.1 x) ∧
      IsCauchySolutionOn (ellipticOperator (d := 1) (fun _ ↦ 0) (fun x _ ↦ x 0 ^ 3) (fun _ ↦ 0)) (fun _ ↦ 0) (fun _ ↦ 0) u (Set.Ici 0) ∧
      (∃ C, ∀ t x, |u t x| ≤ C) ∧
      ∃ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)),
        u t x ≠ feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
          (fun y ↦ y.elim 0 fun _ ↦ 0) t (fun y ↦ y.elim 0 fun _ ↦ 0) x := by
  exact Kallenberg.Internal.PotentialTheory.exists_isCauchySolutionOn_ne_feynmanKacTransition

end Cauchy

end Kallenberg

