/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.CreationPairing
import all Kallenberg.Internal.MalliavinCalculus.CreationPairing -- private `integral_mul_eq_inner`
public import Kallenberg.Internal.MalliavinCalculus.DivergenceClosure
import all Kallenberg.Internal.MalliavinCalculus.DivergenceClosure -- private `integral_prod_eq_inner`
public import Kallenberg.Internal.MalliavinCalculus.KernelNorm
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.SectionIntegrals
public import Kallenberg.Internal.WienerChaos.PureSpan

/-! # Auxiliary results: Adjoint on one process order

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ChaosDuality`.

The process of the integrals of the sections of a kernel is in the domain of the divergence. The
duality is checked on pure tensors, where the process is a multiple integral times a fixed function
of the time, and it extends to all kernels by linearity and continuity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Every random element in the range of the derivative has a process version, without measurability
of the coordinates. -/
theorem SingleDivergence.realize (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → Lp ℝ 2 μ}
    (hU : HasMalliavinDerivative ζ P 2 ξ U) : ∃ V : T → Ω → ℝ, IsLpProcessVersion ζ P V U := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  obtain ⟨V, h1, h2, -, h4⟩ := ProcessRealization.realize hZm ((CoordinateVersions.derivative e).1 hU).2.1
  exact ⟨V, h1, (CoordinateVersions.prod e).2 h2, hU.2.1, h4⟩

/-- The duality on the product space: a process version of the derivative of `ξ`, paired with the
process of the integrals of the sections of `f`, gives the pairing of `ξ` with the integral of the
symmetrization of `f` in all its variables. -/
theorem SingleDivergence.pairing (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ} {Z : T → Ω → ℝ}
    (hZ : IsKernelIntegralProcess hζ f Z) {ξ : Ω → ℝ} {U : Ω → Lp ℝ 2 μ} (hU : HasMalliavinDerivative ζ P 2 ξ U)
    {V : T → Ω → ℝ} (hV : IsLpProcessVersion ζ P V U) :
    ∫ q, Z q.1 q.2 * V q.1 q.2 ∂(μ.prod P) = ∫ ω, ξ ω * hζ.kernelIntegral (symmetrizedKernel f) ω ∂P := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨A, hA, hAr, -⟩ := SectionIntegrals.operator (μ := μ) hζ n
  have hleft (y : Lp ℝ 2 (μ.prod P)) :
      ∫ q, y q * V q.1 q.2 ∂(μ.prod P) = inner ℝ (hV.1.toLp (Function.uncurry V)) y := by
    simpa only [Function.uncurry, mul_comm] using CreationPairing.integral_mul_eq_inner hV.1 y
  have hright (y : Lp ℝ 2 P) : ∫ ω, ξ ω * y ω ∂P = inner ℝ (hU.1.1.toLp ξ) y :=
    CreationPairing.integral_mul_eq_inner hU.1.1 y
  -- the duality for all tensors
  have hall (F : HilbertTensorPower (Lp ℝ 2 μ) (n + 1)) : inner ℝ (hV.1.toLp (Function.uncurry V)) (A F) =
      inner ℝ (hU.1.1.toLp ξ) (hζ.multipleWienerItoIntegral (n + 1) F) := by
    refine Kallenberg.Internal.WienerChaos.PureSpan.induction (C := fun F ↦ inner ℝ (hV.1.toLp (Function.uncurry V)) (A F) =
      inner ℝ (hU.1.1.toLp ξ) (hζ.multipleWienerItoIntegral (n + 1) F)) ?_ (fun a ↦ ?_) ?_ ?_ ?_ F
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · set g := pureTensor (Fin.init a)
      set h := a (Fin.last n)
      have ha : pureTensor a = tensorRight n h g := by
        conv_lhs => rw [← Fin.snoc_init_self a]
        exact InnerProductSpace.pureTensor_snoc _ _
      have hsec (ω : Ω) : (fun t ↦ h t * hζ.multipleWienerItoIntegral n g ω) =ᵐ[μ]
          (hζ.multipleWienerItoIntegral n g ω • h : Lp ℝ 2 μ) := by
        filter_upwards [Lp.coeFn_smul (hζ.multipleWienerItoIntegral n g ω) h] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [ha, ← hleft, ← hright, ← (CreationPairing.create hζ g h).2.2 ξ U hU,
        ← DivergenceClosure.integral_prod_eq_inner ((Lp.memLp (A (tensorRight n h g))).ae_eq (hAr h g)) hV.1
          (.of_forall hsec) (ProcessRealization.section hV)]
      refine integral_congr_ae ?_
      filter_upwards [hAr h g] with q hq
      rw [hq]
      rfl
    · simp only [map_zero, inner_zero_right]
    · intro x y hx hy
      simp only [map_add, inner_add_right, hx, hy]
    · intro c x hx
      simp only [map_smul, real_inner_smul_right, hx]
  -- transfer to the given version of the process
  obtain ⟨Z₀, -, -, huniq⟩ := exists_isKernelIntegralProcess hζ hZ.1
  have hZA := (huniq Z hZ).trans (huniq _ (hA hZ.1)).symm
  rw [(kernelIntegral_symmetrizedKernel hζ hZ.1).1, IsIsonormal.kernelIntegral, hright, ← hall, ← hleft]
  refine integral_congr_ae ?_
  filter_upwards [hZA] with q hq
  exact congrArg (· * V q.1 q.2) hq

/-- The process of the integrals of the sections of a kernel represents a random element of `L²(μ)`.
Every random element that it represents has as divergence the integral of the symmetrization of the
kernel in all its variables, and the squared norm of this integral is `(n + 1)!` times that of the
symmetrization. -/
theorem SingleDivergence.term (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ} {Z : T → Ω → ℝ}
    (hZ : IsKernelIntegralProcess hζ f Z) :
    (∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y) ∧
      (∀ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y →
        HasDivergence ζ P Y (hζ.kernelIntegral (symmetrizedKernel f))) ∧
      ‖hζ.kernelIntegral (symmetrizedKernel f)‖ ^ 2 =
        (n + 1).factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  refine ⟨ProductFields.bundle hζ hZ.2.1 ((ProductFields.joint hζ hZ.2.1).1 hZ.2.2.1), fun Y hY ↦ ⟨hY.2.2.1,
    ⟨Lp.memLp _, mem_lpMeas_iff_aestronglyMeasurable.1 (hζ.multipleWienerItoIntegral_mem_lpMeas (n + 1) _)⟩,
    fun ξ U hU ↦ ?_⟩, ?_⟩
  · obtain ⟨V, hV⟩ := SingleDivergence.realize hζ hU
    rw [← SingleDivergence.pairing hζ hZ hU hV]
    exact (DivergenceClosure.integral_prod_eq_inner hY.1 hV.1 (ProcessRealization.section hY)
      (ProcessRealization.section hV)).symm
  · rw [(kernelIntegral_symmetrizedKernel hζ hZ.1).1]
    exact (KernelNorm.spec hζ hZ.1).1

/-- [kallenberg2021], Theorem 21.15, for one term of the expansion: the process `t ↦ ζⁿ f(·, t)` is
in the domain of the divergence. Its divergence is the integral of order `n + 1` of the
symmetrization of `f` in all its variables, the last one included. Its squared norm is `(n + 1)!`
times that of the symmetrization. No symmetry of `f` is assumed. -/
theorem hasDivergence_of_isKernelIntegralProcess (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    {Z : T → Ω → ℝ} (hZ : IsKernelIntegralProcess hζ f Z) :
    ∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y ∧ HasDivergence ζ P Y (hζ.kernelIntegral (symmetrizedKernel f)) ∧
      ‖hζ.kernelIntegral (symmetrizedKernel f)‖ ^ 2 =
        (n + 1).factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  obtain ⟨⟨Y, hY⟩, hdiv, hnorm⟩ := SingleDivergence.term hζ hZ
  exact ⟨Y, hY, hdiv Y hY, hnorm⟩

end Kallenberg.Internal.MalliavinCalculus
