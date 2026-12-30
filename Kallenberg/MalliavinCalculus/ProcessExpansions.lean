/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.ProcessIsometry
public import Kallenberg.Internal.MalliavinCalculus.ProcessSeries
public import Kallenberg.Internal.MalliavinCalculus.SectionProjection
public import Kallenberg.MalliavinCalculus.KernelIntegrals

/-! # The chaos expansion of a process

[kallenberg2021], 14.27. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

/-! ### Integrals of kernels, processes of integrals, chaos projections -/

namespace Kallenberg

/-! ### Corollary 14.27: chaos expansion of a process -/

section ProcessExpansion

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- [kallenberg2021], Corollary 14.27, existence: a process that is a version of a random element of
`L²(ζ, L²(μ))` has a chaos expansion. The kernels can be chosen measurable, and symmetric in their
first `n` variables at every point. -/
theorem exists_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) :
    ∃ f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ, (∀ n, StronglyMeasurable (f n)) ∧
      (∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))), p (Fin.last n) = Fin.last n → ∀ x, f n (x ∘ p) = f n x) ∧
      HasProcessChaosExpansion hζ X f := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasProcessChaosExpansion hζ hX

/-- The kernels in the process expansions of [kallenberg2021], Corollary 14.27, are unique. At each
order, the kernels of two expansions of the same process agree almost everywhere for the
corresponding product measure. -/
theorem hasProcessChaosExpansion_ae_eq (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {f g : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ}
    (hf : HasProcessChaosExpansion hζ X f) (hg : HasProcessChaosExpansion hζ X g) (n : ℕ) :
    f n =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] g n := by
  exact Kallenberg.Internal.MalliavinCalculus.hasProcessChaosExpansion_ae_eq hζ hf hg n

/-- [kallenberg2021], Corollary 14.27 (ii): the squared norm of the process in `L²(μ ⊗ P)` is the
sum of `n! ‖fₙ‖²`. The norm of `fₙ` is that of `L²(μⁿ⁺¹)`; since `fₙ` is symmetric in its first `n`
variables only, the factor is `n!` and not `(n + 1)!`. -/
theorem hasSum_norm_sq_of_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ) * ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (∫ q, X q.1 q.2 ^ 2 ∂(μ.prod P)) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSum_norm_sq_of_hasProcessChaosExpansion hζ hf

/-- The expansion of a process is, at almost every time, the chaos decomposition of the variable:
for almost every `t`, the variable `X t` is square integrable, and for every `n` its projection on
the chaos of order `n` is the integral of the section of `fₙ` at `t`. -/
theorem ae_chaosProjection_of_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    ∀ᵐ t ∂μ, ∃ h : MemLp (X t) 2 P, ∀ n : ℕ,
      chaosProjection hζ n (h.toLp (X t)) = hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t) := by
  exact Kallenberg.Internal.MalliavinCalculus.ae_chaosProjection_of_hasProcessChaosExpansion hζ hf

end ProcessExpansion

/-! ### Theorem 21.29: derivative of an Itô integral -/

section ItoDerivative

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

end ItoDerivative

end Kallenberg
