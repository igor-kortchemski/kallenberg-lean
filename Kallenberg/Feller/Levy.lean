/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevySemigroup
public import Kallenberg.Internal.Feller.LevyGeneratorFormula
public import Kallenberg.Internal.Feller.LevyGeneratorCores
public import Kallenberg.Internal.Feller.LevyProcessExamples

/-! # Lévy processes and their generators

[kallenberg2021], 17.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.10: Lévy processes -/

section Levy

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}

/-- [kallenberg2021], before Theorem 17.10: a Lévy process `X` in `ℝᵈ` is a Markov process for its
induced filtration, not completed. Its transition kernels `μ_t(x, ·)`, the laws of `x + X_t`, form a
transition semigroup, and the transition operators are `T_t f (x) = E f(x + X_t)`. -/
theorem IsLevyProcess.exists_transitionKernels (hX : IsLevyProcess X P) (hXm : ∀ t, Measurable (X t)) :
    ∃ μ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)), Kernel.IsTransitionSemigroup μ ∧
      (∀ t x, μ t x = P.map fun ω ↦ x + X t ω) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
      ∀ t (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x, (μ t).transitionOp f x = ∫ ω, f (x + X t ω) ∂P := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_exists_transitionKernels hX hXm

/-- [kallenberg2021], Theorem 17.10 (i): the transition operators `T_t f (x) = E f(x + X_t)` of a
Lévy process `X` in `ℝᵈ` map `C₀(ℝᵈ)` into itself, and they form a Feller semigroup. It is
conservative. -/
theorem IsLevyProcess.exists_isFellerSemigroup (hX : IsLevyProcess X P) :
    ∃ U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ t f x, U t f x = ∫ ω, f (x + X t ω) ∂P) ∧ IsFellerSemigroup U ∧ IsConservativeSemigroup U := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_exists_isFellerSemigroup hX

/-- [kallenberg2021], Theorem 17.10 (ii): the space `C₀^∞` is a core for the generator of the
semigroup `T_t f (x) = E f(x + X_t)` of a Lévy process `X` in `ℝᵈ`. In particular it is contained in
the domain. -/
theorem IsLevyProcess.hasCore_smoothSubmodule (hX : IsLevyProcess X P) (hU : ∀ t f x, U t f x = ∫ ω, f (x + X t ω) ∂P) :
    (semigroupGenerator U).HasCore (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_hasCore_smoothSubmodule hX hU

/-- [kallenberg2021], Theorem 17.10 (iii): let `X` be a Lévy process in `ℝᵈ` with characteristics
`(a, b, ν)`, which are those of the law of `X_1`, and let `A` be the generator of its semigroup.
Every `f ∈ C₀^∞` is in the domain, and for all `x`
`A f (x) = ½ ∑ a_ij ∂²_ij f (x) + ∑ b_i ∂_i f (x) + ∫ (f(x + y) - f(x) - 1{|y| ≤ 1} ∑ y_i ∂_i f (x)) ν(dy)`,
where the integral exists. -/
theorem IsLevyProcess.semigroupGenerator_eq_levyOperator (hX : IsLevyProcess X P) {T : LevyTriple d}
    (hT : HasCharacteristics (P.map (X 1)) T) (hU : ∀ t f x, U t f x = ∫ ω, f (x + X t ω) ∂P)
    {f : C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) :
    ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
      Integrable (fun y ↦ f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy ∧
        semigroupGenerator U ⟨f, h⟩ x = T.levyOperator f x := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hU hf

/-- A supplement to [kallenberg2021], Theorem 17.10 (ii): the smaller space `Ĉ^∞` of all smooth
functions with compact support is also a core for the generator of the semigroup of a Lévy process
in `ℝᵈ`. -/
theorem IsLevyProcess.hasCore_smoothCompactSupport (hX : IsLevyProcess X P)
    (hU : ∀ t f x, U t f x = ∫ ω, f (x + X t ω) ∂P) :
    (semigroupGenerator U).HasCore (smoothCompactSupport (EuclideanSpace ℝ (Fin d))) := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_hasCore_smoothCompactSupport hX hU

/-- [kallenberg2021], after Theorem 17.10: a standard Brownian motion `B` in `ℝᵈ` is a Lévy process,
with characteristics `(I, 0, 0)`. The generator of its semigroup is `½ Δ` on the core `C₀^∞`, where
`Δ` is the Laplace operator. -/
theorem generator_brownian {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (hU : ∀ t f x, U t f x = ∫ ω, f (x + B t ω) ∂P) :
    IsLevyProcess B P ∧
      (∃ T : LevyTriple d, T.cov = 1 ∧ T.drift = 0 ∧ T.levy = 0 ∧ HasCharacteristics (P.map (B 1)) T) ∧
      (semigroupGenerator U).HasCore (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) ∧
      ∀ f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)),
        ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
          semigroupGenerator U ⟨f, h⟩ x = 1 / 2 * Laplacian.laplacian (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  exact Kallenberg.Internal.Feller.generator_brownian hB hU

/-- [kallenberg2021], after Theorem 17.10: the uniform motion `X_t = t b` with velocity `b ∈ ℝᵈ` is
a Lévy process, with characteristics `(0, b, 0)`. The operators `T_t f (x) = f(x + t b)` form a
conservative Feller semigroup, and its generator is `f ↦ ⟨b, ∇f⟩` on the core `C₀^∞`. -/
theorem generator_uniform_motion [IsProbabilityMeasure P] (b : EuclideanSpace ℝ (Fin d)) :
    IsLevyProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) • b) P ∧
      (∃ T : LevyTriple d, T.cov = 0 ∧ T.drift = b ∧ T.levy = 0 ∧
        HasCharacteristics (P.map fun _ ↦ ((1 : ℝ≥0) : ℝ) • b) T) ∧
      ∃ U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ),
        (∀ t f x, U t f x = f (x + (t : ℝ) • b)) ∧ IsFellerSemigroup U ∧ IsConservativeSemigroup U ∧
        (semigroupGenerator U).HasCore (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) ∧
        ∀ f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)),
          ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x, semigroupGenerator U ⟨f, h⟩ x = inner ℝ b (gradient f x) := by
  exact Kallenberg.Internal.Feller.generator_uniform_motion b

end Levy

end Kallenberg

