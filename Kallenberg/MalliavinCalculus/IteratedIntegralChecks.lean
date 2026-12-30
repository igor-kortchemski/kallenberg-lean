/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.IteratedChecks
public import Kallenberg.Internal.MalliavinCalculus.OrderChambers
public import Kallenberg.Internal.MalliavinCalculus.OrderedNorm
public import Kallenberg.Internal.MalliavinCalculus.TerminalChange
public import Kallenberg.Internal.MalliavinCalculus.TupleShift
public import Kallenberg.MalliavinCalculus.IteratedKernels

/-! # Checks on ordered kernels and iterated Itô integrals

[kallenberg2021], 19.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u w

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

/-- Check of `orderedKernel`: in order two, `f̂(s, t) = f(s, t) + f(t, s)` if `s < t`, and `0`
otherwise. -/
theorem orderedKernel_two {T : Type*} [Preorder T] [DecidableLT T] (f : (Fin 2 → T) → ℝ) (s t : T) :
    orderedKernel f ![s, t] = if s < t then f ![s, t] + f ![t, s] else 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.orderedKernel_two f s t

/-- Check of `orderedKernel`, and [kallenberg2021], end of the proof of Theorem 19.16: for `f` in
`L²(λⁿ)`, the kernel `f̂` is in `L²(λⁿ)`, it has the same symmetrization as `f` almost everywhere,
hence the same multiple integral, and `‖f̂‖² = n! ‖f̃‖²`. -/
theorem memLp_orderedKernel_and_symmetrizedKernel_ae_eq {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal)) :
    MemLp (orderedKernel f) 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal) ∧
      symmetrizedKernel (orderedKernel f) =ᵐ[Measure.pi fun _ : Fin n ↦ lebesgueNNReal] symmetrizedKernel f ∧
      ∫ x, orderedKernel f x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ lebesgueNNReal) =
        n.factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ lebesgueNNReal) := by
  exact Kallenberg.Internal.MalliavinCalculus.memLp_orderedKernel_and_symmetrizedKernel_ae_eq hf

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsIteratedItoIntegral`: the iterated integral does not depend on the versions chosen
in each step. If `V x = V' x` almost surely, for almost every `x`, then every iterated integral of
`V` is almost surely equal to every iterated integral of `V'`. -/
theorem ae_eq_of_isIteratedItoIntegral (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {n : ℕ}
    {V V' : (Fin n → ℝ≥0) → Ω → ℝ} {ξ ξ' : Ω → ℝ}
    (hV : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ lebesgueNNReal, V x =ᵐ[P] V' x)
    (hξ : IsIteratedItoIntegral 𝓕 P B V ξ) (hξ' : IsIteratedItoIntegral 𝓕 P B V' ξ') : ξ =ᵐ[P] ξ' := by
  exact Kallenberg.Internal.MalliavinCalculus.ae_eq_of_isIteratedItoIntegral hB h𝓕 hV hξ hξ'

/-- Check of `IsIteratedItoIntegral`: for one variable and a progressive integrand, it is the
integral `∫_0^∞ U dB` of the library. -/
theorem isIteratedItoIntegral_one_iff (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U) {ξ : Ω → ℝ} :
    IsIteratedItoIntegral 𝓕 P B (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) ξ ↔
      IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) ξ := by
  exact Kallenberg.Internal.MalliavinCalculus.isIteratedItoIntegral_one_iff hB h𝓕 hU

end Checks

end Kallenberg
