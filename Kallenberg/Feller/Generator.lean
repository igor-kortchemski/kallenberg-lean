/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ResolventEquation
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.SemigroupUniqueness

/-! # Resolvents and generators of Feller semigroups

[kallenberg2021], 17.4 to 17.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### 17.4: resolvents and generator -/

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], before Theorem 17.4: for a Feller semigroup and `λ > 0`, the integral
`∫_0^∞ e^{-λ t} T_t f (x) dt` exists at each point `x`, since `T_t f (x)` is bounded and
right-continuous in `t`, and it is `R_λ f (x)`. In particular `R_λ f ∈ C₀(S)`. -/
theorem fellerResolvent_apply (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) (x : S) :
    (∀ t, ContinuousWithinAt (fun s ↦ T s f x) (Set.Ici t) t) ∧
      Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) * T t f x) lebesgueNNReal ∧
      fellerResolvent T lam f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal := by
  exact Kallenberg.Internal.Feller.fellerResolvent_apply hT hlam f x

/-- [kallenberg2021], before Theorem 17.4: for a Feller semigroup and `λ > 0`, the integral
`R_λ f = ∫_0^∞ e^{-λ t} T_t f dt` also exists in the Banach space `C₀(S)`. That the integrand is
measurable follows from the strong continuity of Theorem 17.6. -/
theorem fellerResolvent_eq_integral (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) • T t f) lebesgueNNReal ∧
      fellerResolvent T lam f = ∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal := by
  exact Kallenberg.Internal.Feller.fellerResolvent_eq_integral hT hlam f

/-- [kallenberg2021], formula (2) of Chapter 17: the resolvent equation
`R_λ - R_μ = (μ - λ) R_λ R_μ`, for `λ, μ > 0`. In particular the resolvents commute. They also
commute with the operators `T_t`. -/
theorem fellerResolvent_sub (hT : IsFellerSemigroup T) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    fellerResolvent T lam - fellerResolvent T nu = (nu - lam) • (fellerResolvent T lam ∘L fellerResolvent T nu) ∧
      fellerResolvent T lam ∘L fellerResolvent T nu = fellerResolvent T nu ∘L fellerResolvent T lam ∧
      ∀ t, T t ∘L fellerResolvent T lam = fellerResolvent T lam ∘L T t := by
  exact Kallenberg.Internal.Feller.fellerResolvent_sub hT hlam hnu

/-- [kallenberg2021], Theorem 17.4 (i): for `λ > 0` the operator `λ R_λ` on `C₀(S)` is an injective
contraction. It is also positive. Moreover `λ R_λ f → f` in norm as `λ → ∞`, for every `f ∈ C₀(S)`.
-/
theorem smul_fellerResolvent_injective_contraction_tendsto (hT : IsFellerSemigroup T) :
    (∀ lam : ℝ, 0 < lam → Function.Injective (lam • fellerResolvent T lam) ∧ ‖lam • fellerResolvent T lam‖ ≤ 1 ∧
        ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (lam • fellerResolvent T lam) f x) ∧
      ∀ f : C₀(S, ℝ), Tendsto (fun lam : ℝ ↦ lam • fellerResolvent T lam f) atTop (𝓝 f) := by
  exact Kallenberg.Internal.Feller.smul_fellerResolvent_injective_contraction_tendsto hT

/-- [kallenberg2021], Theorem 17.4 (ii): the range `𝒟 = R_λ C₀(S)` does not depend on `λ > 0`, and
it is dense in `C₀(S)`. -/
theorem range_fellerResolvent_eq_and_dense (hT : IsFellerSemigroup T) :
    (∀ lam nu : ℝ, 0 < lam → 0 < nu → Set.range (fellerResolvent T lam) = Set.range (fellerResolvent T nu)) ∧
      ∀ lam : ℝ, 0 < lam → Dense (Set.range (fellerResolvent T lam)) := by
  exact Kallenberg.Internal.Feller.range_fellerResolvent_eq_and_dense hT

/-- [kallenberg2021], Theorem 17.4 (iii): there is a unique operator `A` with domain `𝒟 = R_λ C₀(S)`
such that `R_λ⁻¹ = λ - A` on `𝒟`, for every `λ > 0`, and it is the generator of the semigroup. The
relation `R_λ⁻¹ = λ - A` is written: for `f ∈ 𝒟` and `g ∈ C₀(S)`, `R_λ g = f` iff `λ f - A f = g`.
-/
theorem existsUnique_operator_inverse_resolvent (hT : IsFellerSemigroup T) :
    (∃! A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ), ∀ lam : ℝ, 0 < lam →
        (A.domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) ∧
          ∀ (f : A.domain) (g : C₀(S, ℝ)), fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - A f = g) ∧
      ∀ lam : ℝ, 0 < lam →
        ((semigroupGenerator T).domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) ∧
          ∀ (f : (semigroupGenerator T).domain) (g : C₀(S, ℝ)),
            fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - semigroupGenerator T f = g := by
  exact Kallenberg.Internal.Feller.existsUnique_operator_inverse_resolvent hT

/-- [kallenberg2021], Theorem 17.4 (iii), as a description of the graph of the generator: for each
`λ > 0`, it is the set of all pairs `(R_λ g, λ R_λ g - g)`, for `g ∈ C₀(S)`. -/
theorem mem_graph_semigroupGenerator_iff_resolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (p : C₀(S, ℝ) × C₀(S, ℝ)) :
    p ∈ (semigroupGenerator T).graph ↔
      ∃ g : C₀(S, ℝ), p = (fellerResolvent T lam g, lam • fellerResolvent T lam g - g) := by
  exact Kallenberg.Internal.Feller.mem_graph_semigroupGenerator_iff_resolvent hT hlam p

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- [kallenberg2021], Theorem 17.4 (iv): `A` and `T_t` commute on `𝒟`, for every `t ≥ 0`: if
`f ∈ 𝒟`, then `T_t f ∈ 𝒟` and `A T_t f = T_t A f`. -/
theorem semigroupGenerator_comm (hT : IsFellerSemigroup T) (t : ℝ≥0) (f : (semigroupGenerator T).domain) :
    ∃ h : T t f ∈ (semigroupGenerator T).domain, semigroupGenerator T ⟨T t f, h⟩ = T t (semigroupGenerator T f) := by
  exact Kallenberg.Internal.Feller.semigroupGenerator_comm hT t f

/-! ### 17.5: uniqueness -/

/-- [kallenberg2021], Lemma 17.5: a Feller semigroup is determined by its generator. The equality of
the generators contains the equality of their domains. -/
theorem eq_of_semigroupGenerator_eq (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (h : semigroupGenerator T = semigroupGenerator T') : T = T' := by
  exact Kallenberg.Internal.Feller.eq_of_semigroupGenerator_eq hT hT' h

/-! ### 17.6: strong continuity, forward and backward equations -/

/-- [kallenberg2021], Theorem 17.6 (i): a Feller semigroup is strongly continuous, that is
`t ↦ T_t f` is continuous in norm for every `f ∈ C₀(S)`. This contains (F3). For `f ∈ 𝒟` and
`t ≥ 0`, `T_t f - f = ∫_0^t T_s A f ds`, as an integral in `C₀(S)` of a continuous function. -/
theorem continuous_and_sub_eq_integral (hT : IsFellerSemigroup T) :
    (∀ f : C₀(S, ℝ), Continuous fun t ↦ T t f) ∧
      ∀ (f : (semigroupGenerator T).domain) (t : ℝ≥0),
        T t f - f = ∫ s in Set.Iic t, T s (semigroupGenerator T f) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.Feller.continuous_and_sub_eq_integral hT

/-- [kallenberg2021], Theorem 17.6 (ii), first assertion: `t ↦ T_t f` is differentiable at `0`, in
norm and from the right, iff `f ∈ 𝒟`. Here `𝒟` is given in both forms: the domain of the generator,
and the range of `R_λ` for any `λ > 0`. -/
theorem differentiableAt_zero_tfae (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) :
    [DifferentiableWithinAt ℝ (fun s : ℝ ↦ T s.toNNReal f) (Set.Ici 0) 0,
      f ∈ (semigroupGenerator T).domain,
      f ∈ Set.range (fellerResolvent T lam)].TFAE := by
  exact Kallenberg.Internal.Feller.differentiableAt_zero_tfae hT hlam f

/-- [kallenberg2021], Theorem 17.6 (ii), forward and backward equations: for `f ∈ 𝒟` and `t ≥ 0`,
`T_t f ∈ 𝒟` and `d/dt (T_t f) = T_t A f = A T_t f`. The derivative is in norm; it is two-sided for
`t > 0`, and from the right at `t = 0`. -/
theorem hasDerivWithinAt_fellerSemigroup (hT : IsFellerSemigroup T) (f : (semigroupGenerator T).domain) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ T s.toNNReal f) (T t (semigroupGenerator T f)) (Set.Ici 0) t ∧
      ∃ h : T t f ∈ (semigroupGenerator T).domain, T t (semigroupGenerator T f) = semigroupGenerator T ⟨T t f, h⟩ := by
  exact Kallenberg.Internal.Feller.hasDerivWithinAt_fellerSemigroup hT f t

end Main

end Kallenberg

