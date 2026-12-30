/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.YosidaSemigroup
public import Kallenberg.Internal.Feller.PseudoPoissonExistence
public import Kallenberg.Internal.Feller.YosidaKernelSemigroup
public import Kallenberg.Internal.Feller.YosidaConvergence

/-! # Yosida approximations and pseudo-Poisson processes

[kallenberg2021], 17.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### 17.4: resolvents and generator -/

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-! ### 17.7: Yosida approximation -/

/-- [kallenberg2021], formula (3) of Chapter 17: for `λ > 0`, `R_λ f ∈ 𝒟` for all `f ∈ C₀(S)`, and
`A^λ f = λ A R_λ f`. If `f ∈ 𝒟`, then also `A^λ f = λ R_λ A f`. -/
theorem yosidaApprox_eq_generator_resolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    (∀ f : C₀(S, ℝ), ∃ h : fellerResolvent T lam f ∈ (semigroupGenerator T).domain,
        yosidaApprox T lam f = lam • semigroupGenerator T ⟨fellerResolvent T lam f, h⟩) ∧
      ∀ f : (semigroupGenerator T).domain,
        yosidaApprox T lam f = lam • fellerResolvent T lam (semigroupGenerator T f) := by
  exact Kallenberg.Internal.Feller.yosidaApprox_eq_generator_resolvent hT hlam

/-- [kallenberg2021], before Lemma 17.7: for `λ > 0`, the operators `T_t^λ = e^{t A^λ}` form a
Feller semigroup, with generator `A^λ` on the whole space. -/
theorem isFellerSemigroup_yosidaSemigroup (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    IsFellerSemigroup (yosidaSemigroup T lam) ∧
      semigroupGenerator (yosidaSemigroup T lam) =
        (yosidaApprox T lam : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  exact Kallenberg.Internal.Feller.isFellerSemigroup_yosidaSemigroup hT hlam

/-- [kallenberg2021], before Lemma 17.7: for `λ > 0`, `λ R_λ` is a transition operator, for a unique
probability kernel `κ` on the space `S ∪ {∞}` with one added, absorbing point. If mass is lost,
there is no such kernel on `S`. -/
theorem existsUnique_kernel_smul_resolvent [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    ∃! κ : Kernel (OnePoint S) (OnePoint S), IsMarkovKernel κ ∧
      κ OnePoint.infty = Measure.dirac OnePoint.infty ∧
      ∀ (f : C₀(S, ℝ)) (x : S), lam * fellerResolvent T lam f x = ∫ y, f.toOnePoint y ∂κ x := by
  exact Kallenberg.Internal.Feller.existsUnique_kernel_smul_resolvent hT hlam

/-- [kallenberg2021], before Lemma 17.7: the pseudo-Poisson processes of
`yosidaSemigroup_eq_integral_of_isPseudoPoisson` exist, on any measurable space. For every
probability kernel `κ`, every rate `c > 0` and every probability measure `ν`, there is a process
`X = Y ∘ N` with initial law `ν`, for a chain `Y` with transition kernel `κ` and an independent
Poisson process `N` of rate `c`. The process started from a state `x` is the case `ν = δ_x`. -/
theorem exists_isPseudoPoisson_hasLaw {E : Type u} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ] {c : ℝ≥0} (hc : 0 < c)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → E) (Y : ℕ → Ω → E) (N : ℝ≥0 → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsPseudoPoisson X Y N κ c P ∧ (∀ t, Measurable (X t)) ∧ HasLaw (X 0) ν P := by
  exact Kallenberg.Internal.Feller.exists_isPseudoPoisson_hasLaw κ hc ν

/-- [kallenberg2021], before Lemma 17.7: `T^λ` is the transition semigroup of a pseudo-Poisson
process of rate `λ`, based on the transition operator `λ R_λ`. Precisely, let `κ` be the kernel of
`λ R_λ` on `S ∪ {∞}`, and let `X = Y ∘ N`, for a chain `Y` with transition kernel `κ` and a Poisson
process `N` of rate `λ`. If `X` starts from `x`, then `T_t^λ f (x) = E f(X_t)`, where `f(∞) = 0`. -/
theorem yosidaSemigroup_eq_integral_of_isPseudoPoisson [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (hT : IsFellerSemigroup T) {lam : ℝ≥0} (hlam : 0 < lam) {κ : Kernel (OnePoint S) (OnePoint S)}
    (hκ : ∀ (f : C₀(S, ℝ)) (x : S), lam * fellerResolvent T lam f x = ∫ y, f.toOnePoint y ∂κ x)
    (hκ' : κ OnePoint.infty = Measure.dirac OnePoint.infty) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → OnePoint S} {Y : ℕ → Ω → OnePoint S} {N : ℝ≥0 → Ω → ℕ}
    (hX : IsPseudoPoisson X Y N κ lam P) {x : OnePoint S} (hx : ∀ᵐ ω ∂P, X 0 ω = x) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (yosidaSemigroup T lam t f).toOnePoint x = ∫ ω, f.toOnePoint (X t ω) ∂P := by
  exact Kallenberg.Internal.Feller.yosidaSemigroup_eq_integral_of_isPseudoPoisson hT hlam hκ hκ' hX hx t f

/-- [kallenberg2021], Lemma 17.7 (i): `‖T_t^λ f - T_t f‖ ≤ t ‖A^λ f - A f‖` for `f ∈ 𝒟` and `λ > 0`.
The book takes `t > 0`; for `t = 0` both sides are `0`. -/
theorem norm_yosidaSemigroup_sub_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0)
    (f : (semigroupGenerator T).domain) :
    ‖yosidaSemigroup T lam t f - T t f‖ ≤ t * ‖yosidaApprox T lam f - semigroupGenerator T f‖ := by
  exact Kallenberg.Internal.Feller.norm_yosidaSemigroup_sub_le hT hlam t f

/-- [kallenberg2021], Lemma 17.7 (ii): `A^λ f → A f` in norm as `λ → ∞`, for `f ∈ 𝒟`. -/
theorem tendsto_yosidaApprox (hT : IsFellerSemigroup T) (f : (semigroupGenerator T).domain) :
    Tendsto (fun lam ↦ yosidaApprox T lam f) atTop (𝓝 (semigroupGenerator T f)) := by
  exact Kallenberg.Internal.Feller.tendsto_yosidaApprox hT f

/-- [kallenberg2021], Lemma 17.7 (iii): `T_t^λ f → T_t f` in norm as `λ → ∞`, for every `f ∈ C₀(S)`,
uniformly on bounded sets of times `t ≥ 0`. -/
theorem tendstoUniformlyOn_yosidaSemigroup (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) (a : ℝ≥0) :
    TendstoUniformlyOn (fun (lam : ℝ) t ↦ yosidaSemigroup T lam t f) (fun t ↦ T t f) atTop (Set.Iic a) := by
  exact Kallenberg.Internal.Feller.tendstoUniformlyOn_yosidaSemigroup hT f a

end Main

end Kallenberg

