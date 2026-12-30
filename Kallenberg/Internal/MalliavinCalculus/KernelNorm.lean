/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Integral checks and separated kernels

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

namespace KernelNorm

/-- For a square integrable function, the squared `L²` norm of its class is the integral of its
square. -/
theorem lp_norm_sq {S : Type u} [MeasurableSpace S] {ν : Measure S} {f : S → ℝ}
    (hf : MemLp f 2 ν) :
    ‖(hf.toLp f : Lp ℝ 2 ν)‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, sq]

end KernelNorm

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

namespace KernelNorm

/-- For a square integrable kernel, the squared norm of its canonical integral is `n!` times the
integral of the squared symmetrized kernel, and the squared `L²` norm of the kernel class is the
integral of its square. -/
theorem spec (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    (‖hζ.kernelIntegral f‖ ^ 2 =
        n.factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin n ↦ μ) ∧
      ‖(hf.toLp f : Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ μ))‖ ^ 2 =
        ∫ x, f x ^ 2 ∂Measure.pi fun _ : Fin n ↦ μ := by
  have havg := KernelPermutation.average hf
  have hnorm : ‖symmetrization (tensorOfKernel μ f)‖ ^ 2 =
      ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin n ↦ μ := by
    rw [← (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).norm_map
      (symmetrization (tensorOfKernel μ f))]
    rw [← havg.2, KernelPermutation.equiv_tensorOfKernel havg.1]
    exact lp_norm_sq havg.1
  refine ⟨?_, lp_norm_sq hf⟩
  unfold IsIsonormal.kernelIntegral
  rw [Kallenberg.Internal.WienerChaos.multipleWienerItoIntegral_norm_sq, hnorm]

end KernelNorm

/-- Check of `IsIsonormal.kernelIntegral`: the integral of a product of orthogonal functions is the
product of the coordinates. -/
theorem kernelIntegral_prod_of_orthogonal (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → Lp ℝ 2 μ)
    (hh : Pairwise fun i j ↦ inner ℝ (h i) (h j) = 0) :
    hζ.kernelIntegral (fun x ↦ ∏ i, h i (x i)) =ᵐ[P] fun ω ↦ ∏ i, ζ (h i) ω := by
  unfold IsIsonormal.kernelIntegral
  rw [KernelPermutation.product h]
  exact hζ.multipleWienerItoIntegral_pureTensor n h hh

/-- Check of `IsIsonormal.kernelIntegral`: a kernel and its symmetrization have the same integral,
and the squared norm of the integral is `n!` times that of the symmetrization. -/
theorem kernelIntegral_symmetrizedKernel (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hζ.kernelIntegral (symmetrizedKernel f) = hζ.kernelIntegral f ∧
      ‖hζ.kernelIntegral f‖ ^ 2 =
        n.factorial * ∫ x, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin n ↦ μ := by
  refine ⟨?_, (KernelNorm.spec hζ hf).1⟩
  unfold IsIsonormal.kernelIntegral
  rw [(KernelPermutation.average hf).2]
  exact Kallenberg.Internal.WienerChaos.WienerIsometry.symm hζ n (tensorOfKernel μ f)

/-- Check of `IsKernelIntegralProcess`: for the kernel `g(x) h(t)` of order two, the process is
`h(t) ζg`. -/
theorem isKernelIntegralProcess_mul (hζ : IsIsonormal ζ P) (g h : Lp ℝ 2 μ) :
    IsKernelIntegralProcess hζ (fun x : Fin 2 → T ↦ g (x 0) * h (x 1)) fun t ω ↦ h t * ζ g ω := by
  have hζg_mem : MemLp (ζ g) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval g).memLp_two
  have hζg_ae : AEStronglyMeasurable (ζ g) P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval g).aemeasurable.aestronglyMeasurable
  have hzg_meas : Measurable[processMeasurableSpace ζ] (ζ g) :=
    Measurable.of_comap_le (le_iSup (fun i : Lp ℝ 2 μ ↦
      MeasurableSpace.comap (ζ i) inferInstance) g)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Fin.prod_univ_two] using
      KernelPermutation.product_mem (μ := μ) (n := 2) (fun i : Fin 2 ↦ ![g, h] i)
  · have hZ_ae : AEStronglyMeasurable (fun p : T × Ω ↦ h p.1 * ζ g p.2) (μ.prod P) := by
      have h1 : AEStronglyMeasurable (fun p : T × Ω ↦ h p.1) (μ.prod P) :=
        (Lp.aestronglyMeasurable h).comp_fst
      have h2 : AEStronglyMeasurable (fun p : T × Ω ↦ ζ g p.2) (μ.prod P) :=
        hζg_ae.comp_snd
      exact h1.mul h2
    have hh2 : Integrable (fun t : T ↦ (h t) ^ 2) μ :=
      MemLp.integrable_sq (Lp.memLp h)
    have hg2 : Integrable (fun ω : Ω ↦ (ζ g ω) ^ 2) P :=
      MemLp.integrable_sq hζg_mem
    have hprod2 : Integrable (fun p : T × Ω ↦ (h p.1) ^ 2 * (ζ g p.2) ^ 2) (μ.prod P) :=
      hh2.mul_prod hg2
    have hZ_sq : Integrable (fun p : T × Ω ↦ (h p.1 * ζ g p.2) ^ 2) (μ.prod P) := by
      simpa [mul_pow] using hprod2
    exact (memLp_two_iff_integrable_sq hZ_ae).2 hZ_sq
  · have hh_meas : Measurable h := (Lp.stronglyMeasurable h).measurable
    have hZ_meas : Measurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun p : T × Ω ↦ h p.1 * ζ g p.2) :=
      (hh_meas.comp measurable_fst).mul (hzg_meas.comp measurable_snd)
    exact hZ_meas.aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    let sf : (Fin 1 → T) → ℝ := fun x ↦ g (x 0) * h t
    have hsf_mem : MemLp sf 2 (Measure.pi fun _ : Fin 1 ↦ μ) := by
      have hg0 : MemLp (fun x : Fin 1 → T ↦ g (x 0)) 2 (Measure.pi fun _ : Fin 1 ↦ μ) := by
        simpa [Fin.prod_univ_one] using
          KernelPermutation.product_mem (μ := μ) (n := 1) (fun _ : Fin 1 ↦ g)
      exact hg0.mul_const (h t)
    have hsec : tensorOfKernel μ sf =
        h t • (constantTensor g 1 : HilbertTensorPower (Lp ℝ 2 μ) 1) := by
      apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) 1).injective
      rw [KernelPermutation.equiv_tensorOfKernel hsf_mem, map_smul]
      apply Lp.ext
      filter_upwards [hsf_mem.coeFn_toLp,
        Lp.coeFn_smul (h t) (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) 1 (constantTensor g 1)),
        hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := μ) 1 (fun _ : Fin 1 ↦ g)]
        with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul]
      change sf x = h t * (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) 1
        (pureTensor (fun _ : Fin 1 ↦ g))) x
      rw [h3]
      simp [sf, mul_comm]
    have hker : hζ.kernelIntegral sf =ᵐ[P] fun ω ↦ h t * ζ g ω := by
      unfold IsIsonormal.kernelIntegral
      rw [hsec, map_smul]
      filter_upwards [Lp.coeFn_smul (h t) (hζ.multipleWienerItoIntegral 1 (constantTensor g 1)),
        Kallenberg.Internal.WienerChaos.multipleWienerItoIntegral_one hζ g] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hfune : (fun x : Fin 1 → T ↦
        (fun x : Fin 2 → T ↦ g (x 0) * h (x 1)) (Fin.snoc x t)) = sf := by
      funext x
      simp only [sf]
      have h0 : (Fin.snoc x t : Fin 2 → T) 0 = x 0 :=
        Fin.snoc_apply_zero (α := fun _ : Fin 2 ↦ T) t x
      have h1 : (Fin.snoc x t : Fin 2 → T) 1 = t := by
        have h : (1 : Fin 2) = Fin.last 1 := rfl
        rw [h]
        exact Fin.snoc_last (α := fun _ : Fin 2 ↦ T) t x
      rw [h0, h1]
    rw [hfune]
    exact hker.symm

end Kallenberg.Internal.MalliavinCalculus
