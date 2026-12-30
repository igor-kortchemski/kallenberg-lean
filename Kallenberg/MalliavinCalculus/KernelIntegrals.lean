/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.KernelNorm
public import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
public import Kallenberg.Internal.MalliavinCalculus.KernelSections
public import Kallenberg.Internal.MalliavinCalculus.LastSlot
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.SectionIntegrals
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Symmetrization of kernels and projections on the chaos spaces

[kallenberg2021], 14.27, 21.7, 21.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

/-! ### Kernels -/

namespace MeasureTheory

section Kernels

variable {T : Type w} [MeasurableSpace T]

/-- Check of `tensorOfKernel`: the kernel is recovered from its tensor, almost everywhere. -/
theorem hilbertTensorPowerLinearIsometryEquivLp_tensorOfKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin n → T) → ℝ} (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ f) =ᵐ[Measure.pi fun _ : Fin n ↦ μ] f := by
  exact Kallenberg.Internal.MalliavinCalculus.hilbertTensorPowerLinearIsometryEquivLp_tensorOfKernel hf

/-- Check of `tensorOfKernel`: a product of functions of one variable corresponds to the pure
tensor. -/
theorem tensorOfKernel_prod {μ : Measure T} [SigmaFinite μ] {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    tensorOfKernel μ (fun x ↦ ∏ i, h i (x i)) = pureTensor h := by
  exact Kallenberg.Internal.MalliavinCalculus.tensorOfKernel_prod h

/-- Check of `IsSymmetricKernel`: a square integrable kernel is symmetric exactly when its tensor is
symmetric in the sense of the library. -/
theorem isSymmetricTensor_tensorOfKernel_iff {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    IsSymmetricTensor (tensorOfKernel μ f) ↔ IsSymmetricKernel μ f := by
  exact Kallenberg.Internal.MalliavinCalculus.isSymmetricTensor_tensorOfKernel_iff hf

/-- Check of `symmetrizedKernel`: the symmetrization of a square integrable kernel is square
integrable, and it corresponds to the symmetrization of tensors in the library. -/
theorem tensorOfKernel_symmetrizedKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    MemLp (symmetrizedKernel f) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
      tensorOfKernel μ (symmetrizedKernel f) = symmetrization (tensorOfKernel μ f) := by
  exact Kallenberg.Internal.MalliavinCalculus.tensorOfKernel_symmetrizedKernel hf

/-- [kallenberg2021], before Theorem 21.15: if `f` is symmetric in its first `n` variables, then
`n + 1` times its full symmetrization is the sum of `f` and of the `n` kernels obtained by
exchanging the last variable with one of the others. -/
theorem succ_mul_symmetrizedKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ,
      ((n : ℝ) + 1) * symmetrizedKernel f x =
        f x + ∑ i : Fin n, f (x ∘ Equiv.swap i.castSucc (Fin.last n)) := by
  exact Kallenberg.Internal.MalliavinCalculus.succ_mul_symmetrizedKernel hf

end Kernels

end MeasureTheory

/-! ### Integrals of kernels, processes of integrals, chaos projections -/

namespace ProbabilityTheory

section KernelIntegrals

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Check of `IsIsonormal.kernelIntegral`: the integral of a product of orthogonal functions is the
product of the coordinates. -/
theorem kernelIntegral_prod_of_orthogonal (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → Lp ℝ 2 μ)
    (hh : Pairwise fun i j ↦ inner ℝ (h i) (h j) = 0) :
    hζ.kernelIntegral (fun x ↦ ∏ i, h i (x i)) =ᵐ[P] fun ω ↦ ∏ i, ζ (h i) ω := by
  exact Kallenberg.Internal.MalliavinCalculus.kernelIntegral_prod_of_orthogonal hζ h hh

/-- Check of `IsIsonormal.kernelIntegral`: a kernel and its symmetrization have the same integral,
and the squared norm of the integral is `n!` times that of the symmetrization. -/
theorem kernelIntegral_symmetrizedKernel (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hζ.kernelIntegral (symmetrizedKernel f) = hζ.kernelIntegral f ∧
      ‖hζ.kernelIntegral f‖ ^ 2 =
        n.factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin n ↦ μ := by
  exact Kallenberg.Internal.MalliavinCalculus.kernelIntegral_symmetrizedKernel hζ hf

/-- Every kernel in `L²(μⁿ⁺¹)` has a process of integrals of its sections, and this process is
unique up to a null set of `μ ⊗ P`. It is a version of a random element of `L²(μ)`. -/
theorem exists_isKernelIntegralProcess (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∃ Z : T → Ω → ℝ, IsKernelIntegralProcess hζ f Z ∧ (∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y) ∧
      ∀ Z' : T → Ω → ℝ, IsKernelIntegralProcess hζ f Z' →
        Function.uncurry Z' =ᵐ[μ.prod P] Function.uncurry Z := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isKernelIntegralProcess hζ hf

/-- Check of `IsKernelIntegralProcess`: for the kernel `g(x) h(t)` of order two, the process is
`h(t) ζg`. -/
theorem isKernelIntegralProcess_mul (hζ : IsIsonormal ζ P) (g h : Lp ℝ 2 μ) :
    IsKernelIntegralProcess hζ (fun x : Fin 2 → T ↦ g (x 0) * h (x 1)) fun t ω ↦ h t * ζ g ω := by
  exact Kallenberg.Internal.MalliavinCalculus.isKernelIntegralProcess_mul hζ g h

end KernelIntegrals

section ChaosProjections

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- Check of `chaosProjection`: the projections of a variable of `L²(ζ)` add up to it, in `L²(P)`.
-/
theorem hasSum_chaosProjection (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n ↦ chaosProjection hζ n (ξ : Lp ℝ 2 P)) (ξ : Lp ℝ 2 P) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSum_chaosProjection hζ ξ

/-- Check of `chaosProjection`: it keeps the multiple integrals of order `n` and sends those of the
other orders to zero. -/
theorem chaosProjection_multipleWienerItoIntegral (hζ : IsIsonormal ζ P) (n k : ℕ) (f : HilbertTensorPower H k) :
    chaosProjection hζ n (hζ.multipleWienerItoIntegral k f) =
      if k = n then hζ.multipleWienerItoIntegral k f else 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.chaosProjection_multipleWienerItoIntegral hζ n k f

end ChaosProjections

end ProbabilityTheory

namespace Kallenberg

/-! ### Theorem 21.29: derivative of an Itô integral -/

section ItoDerivative

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

end ItoDerivative

end Kallenberg
