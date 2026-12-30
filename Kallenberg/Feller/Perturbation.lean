/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.SemigroupPerturbation

/-! # Generator bounds and Yosida convergence

[kallenberg2021], 17.26, 17.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.26: norm inequality -/

section Perturbation

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], before Lemma 17.26: the generator `A` of a Feller semigroup is bounded on its
domain iff it is a bounded operator defined on the whole space `C₀(S)`. So the two possible readings
of "`A` is bounded" agree. -/
theorem semigroupGenerator_bounded_iff (hT : IsFellerSemigroup T) :
    (∃ C : ℝ, ∀ f : (semigroupGenerator T).domain, ‖semigroupGenerator T f‖ ≤ C * ‖(f : C₀(S, ℝ))‖) ↔
      ∃ B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), semigroupGenerator T = (B : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  exact Kallenberg.Internal.Feller.semigroupGenerator_bounded_iff hT

/-- [kallenberg2021], Lemma 17.26: let `T` and `T'` be Feller semigroups with generators `(A, 𝒟)`
and `A'`, where `A'` is bounded, that is a bounded operator `B` on the whole space `C₀(S)`. For
`f ∈ 𝒟` and `t ≥ 0`, `‖T_t f - T'_t f‖ ≤ ∫_0^t ‖(A - A') T_s f‖ ds`. Here `T_s f ∈ 𝒟` for all `s`,
and `s ↦ (A - A') T_s f` is continuous in norm, so that the integral exists. -/
theorem norm_sub_le_integral_norm_generator_sub (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    {B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hB : semigroupGenerator T' = (B : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤)
    (f : (semigroupGenerator T).domain) :
    ∃ h : ∀ s, T s f ∈ (semigroupGenerator T).domain,
      Continuous (fun s ↦ semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)) ∧
        ∀ t : ℝ≥0, ‖T t f - T' t f‖ ≤ ∫ s in Set.Iic t, ‖semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)‖ ∂lebesgueNNReal := by
  exact Kallenberg.Internal.Feller.norm_sub_le_integral_norm_generator_sub hT hT' hB f

/-! ### 17.27: continuity of the Yosida approximation -/

/-- [kallenberg2021], Lemma 17.27: let `A` and `A_n` be the generators of Feller semigroups `T` and
`T_n` on `C₀(S)`, and let `D` be a core for `A`. Assume condition (i) of Theorem 17.25: for any
`f ∈ D` there are `f_n` in the domain of `A_n` with `f_n → f` and `A_n f_n → A f`. Then the Yosida
approximations converge strongly: `A_n^λ f → A^λ f` in norm, for every `λ > 0` and every
`f ∈ C₀(S)`. -/
theorem tendsto_yosidaApprox_of_approximatedOn {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hTn : ∀ n, IsFellerSemigroup (Tn n)) {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) : Tendsto (fun n ↦ yosidaApprox (Tn n) lam f) atTop (𝓝 (yosidaApprox T lam f)) := by
  exact Kallenberg.Internal.Feller.tendsto_yosidaApprox_of_approximatedOn hT hTn hD h hlam f

end Perturbation

end Kallenberg

