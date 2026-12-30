/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.BesselScaling
public import Kallenberg.Internal.FunctionalConvergence.BranchGenerator
public import Kallenberg.Internal.FunctionalConvergence.BranchTests
public import Kallenberg.Internal.FunctionalConvergence.BranchingLimit
public import Kallenberg.Internal.FunctionalConvergence.RiccatiIntegral
public import Kallenberg.Internal.FunctionalConvergence.SquareRootLaw
public import Kallenberg.Internal.FunctionalConvergence.SquareRootTransform
public import Kallenberg.StochasticEquations.Definitions

/-! # Diffusion limit of critical branching processes

[kallenberg2021], 13.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

/-! ### Definitions: convergence of the paths for all convergent initial laws -/

namespace Kallenberg

/-! ### 13.20: the diffusion limit of critical Bienaymé processes -/

section Branching

/-- For [kallenberg2021], Theorem 13.20 (Feller), let `ν` be an offspring law with mean `1` and
variance `1`. For every `n`, let `X n` be a Bienaymé process with offspring law `ν`, started with
`n` individuals, and let `Y n` agree almost surely, for all `t` together, with `n⁻¹ X n [n t]`. Let
`Z` be any weak solution of `dZ = Z^{1/2} dB`, with `Z 0 = 1` almost surely, on any filtered
probability space. Let `Z'` agree almost surely with the whole scalar path of `Z`. Then `Y n → Z'`
in distribution for the Skorohod topology on real càdlàg paths. The coefficient is `Real.sqrt`,
equal to `0` on the negative numbers. The solutions are nonnegative by
`ae_forall_nonneg_of_isSDESolution_sqrt`. Solutions exist and have a unique law by
`weakExistence_and_uniqueness_sqrt`. The mean `1` gives integrability of `k ↦ k` for `ν`, and the
variance `1` gives square integrability. The kernels in `hX` give that `ν` is a probability measure.
For `n = 0`, `Y n` is almost surely the zero path. -/
theorem tendstoInDistribution_bienayme_div {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ℕ}
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n)) (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Y : ∀ n, Ω n → CadlagMap ℝ≥0 ℝ} (hY : ∀ n, ∀ᵐ ω ∂P n, ∀ t, Y n ω t = (X n ⌊n * t⌋₊ ω : ℝ) / n) {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z) (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1)
    {Z' : Ω' → CadlagMap ℝ≥0 ℝ} (hZ' : ∀ᵐ ω ∂P', ∀ t, Z' ω t = Z ω t 0) : TendstoInDistribution Y atTop Z' P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_bienayme_div hmean hvar hX hX0 hY hZ hZ0 hZ'

/-- [kallenberg2021], after Theorem 13.20: for the equation `dZ = Z^{1/2} dB` and every initial law,
weak existence, uniqueness in law, pathwise uniqueness and strong existence hold. The coefficient is
`Real.sqrt`, equal to `0` on the negative numbers, so that a solution started at a negative point is
constant. For Theorem 13.20 take the Dirac mass at `1`. -/
theorem weakExistence_and_uniqueness_sqrt (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ] :
    WeakExistence (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧ UniquenessInLaw (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧
      PathwiseUniqueness (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧
        StrongExistence (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ := by
  exact Kallenberg.Internal.FunctionalConvergence.weakExistence_and_uniqueness_sqrt μ

section Solutions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- A supplement to [kallenberg2021], Theorem 13.20: the solutions of `dZ = Z^{1/2} dB` started from
a nonnegative value stay nonnegative. So the values of the coefficient on the negative numbers are
not used. That `P` is a probability measure follows from the existence of `B`. -/
theorem ae_forall_nonneg_of_isSDESolution_sqrt (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓕 P B Z)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z ω t 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_forall_nonneg_of_isSDESolution_sqrt hZ hZ0

/-- In the setting after Theorem 13.20 of [kallenberg2021], `Z` solves `dZ = Z^{1/2} dB` if and only
if `4 Z` solves `dR = 2 R^{1/2} dB` with the same Brownian motion. For a nonnegative initial value,
the solutions of the second equation are squared Bessel processes of order `0`. In Theorem 13.20,
`4 Z` starts at `4`. For a negative initial value, the square root is taken to be `0` and the
solutions of both equations are constant. -/
theorem isSDESolution_sqrt_iff_four_smul {R : Ω → C(ℝ≥0, Fin 1 → ℝ)} (hR : ∀ ω t, R ω t = (4 : ℝ) • Z ω t) :
    IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓕 P B Z ↔
      IsSDESolution (scalarDiffusion fun x ↦ 2 * √x) (scalarDrift fun _ ↦ 0) 𝓕 P B R := by
  exact Kallenberg.Internal.FunctionalConvergence.isSDESolution_sqrt_iff_four_smul hR

end Solutions

end Branching

end Kallenberg
