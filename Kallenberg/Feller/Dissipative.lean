/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.DissipativeConvergenceChecks

/-! # Dissipative operators and compactified semigroups

[kallenberg2021], 17.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions -/

section OperatorChecks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Check of `LinearPMap.IsDissipative`: if `E ≠ 0`, a multiple `c I` of the identity is dissipative
iff `c ≤ 0`. -/
theorem isDissipative_smul_id_iff [Nontrivial E] (c : ℝ) :
    ((c • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤).IsDissipative ↔ c ≤ 0 := by
  exact Kallenberg.Internal.Feller.isDissipative_smul_id_iff c

/-- Check of `LinearPMap.ApproximatedOn`: for a core `D` of `A`, the condition on `D` is equivalent
to the same condition on the whole domain of `A`. So it does not depend on the core. -/
theorem approximatedOn_iff_of_hasCore {A : ℕ → E →ₗ.[ℝ] E} {A₀ : E →ₗ.[ℝ] E} {D : Submodule ℝ E} (hA : A₀.IsClosed)
    (hD : A₀.HasCore D) : LinearPMap.ApproximatedOn A A₀ D ↔ LinearPMap.ApproximatedOn A A₀ A₀.domain := by
  exact Kallenberg.Internal.Feller.approximatedOn_iff_of_hasCore hA hD

/-- Check of `LinearPMap.ApproximatedOn`: for uniformly bounded operators `B_n` and `B`, defined on
the whole space, the condition means that `B_n → B` strongly. -/
theorem approximatedOn_top_iff_tendsto {B : ℕ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} (hB : ∃ C, ∀ n, ‖B n‖ ≤ C) :
    LinearPMap.ApproximatedOn (fun n ↦ (B n : E →ₗ[ℝ] E).toPMap ⊤) ((B₀ : E →ₗ[ℝ] E).toPMap ⊤) ⊤ ↔
      ∀ f, Tendsto (fun n ↦ B n f) atTop (𝓝 (B₀ f)) := by
  exact Kallenberg.Internal.Feller.approximatedOn_top_iff_tendsto hB

end OperatorChecks

section CompactificationChecks

variable {S : Type*} [TopologicalSpace S] [R1Space S]

/-- Check of `compactifiedSemigroup`: `T̂_t f (Δ) = f(Δ)`, and `T̂_t f (x) = f(Δ) + T_t g (x)` for
`x ∈ S`, where `g ∈ C₀(S)` is the function `f - f(Δ)`. There is one such `g`. -/
theorem compactifiedSemigroup_apply (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0) (f : C₀(OnePoint S, ℝ)) :
    compactifiedSemigroup T t f OnePoint.infty = f OnePoint.infty ∧
      ∃ g : C₀(S, ℝ), (∀ y : S, g y = f y - f OnePoint.infty) ∧
        ∀ x : S, compactifiedSemigroup T t f x = f OnePoint.infty + T t g x := by
  exact Kallenberg.Internal.Feller.compactifiedSemigroup_apply T t f

/-- Check of `compactifiedSemigroup`: for uniform killing at rate `c`,
`T̂_t f (x) = e^{-c t} f(x) + (1 - e^{-c t}) f(Δ)`. The lost mass goes to the point `Δ`. -/
theorem compactifiedSemigroup_uniformKilling (c t : ℝ≥0) (f : C₀(OnePoint S, ℝ)) (x : OnePoint S) :
    compactifiedSemigroup (uniformKilling S c) t f x =
      Real.exp (-(c * t)) * f x + (1 - Real.exp (-(c * t))) * f OnePoint.infty := by
  exact Kallenberg.Internal.Feller.compactifiedSemigroup_uniformKilling c t f x

end CompactificationChecks

/-- [kallenberg2021], before Proposition 17.14: for a probability kernel `κ` on `S ∪ {Δ}`, the
condition `κ(Δ, {Δ}) = 1`, which says that `Δ` is absorbing, means that `κ(Δ, ·)` is the Dirac mass
at `Δ`. This is the form used in `HasFellerKernels`. -/
theorem kernel_infty_eq_dirac_iff {S : Type*} [TopologicalSpace S] [T1Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] (κ : Kernel (OnePoint S) (OnePoint S)) [IsMarkovKernel κ] :
    κ OnePoint.infty = Measure.dirac OnePoint.infty ↔ κ OnePoint.infty {OnePoint.infty} = 1 := by
  exact Kallenberg.Internal.Feller.kernel_infty_eq_dirac_iff κ

end Kallenberg

