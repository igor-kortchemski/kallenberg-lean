/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.GaussianConditioning
import Kallenberg.Internal.MalliavinCalculus.KernelNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Auxiliary results: Orthogonality and energy on the product

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ProcessExpansions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

namespace ProcessIsometry

/-- [kallenberg2021], Corollary 14.27 (ii), for a single term: the squared norm in `L²(μ ⊗ P)` of a
process of integrals of sections of a kernel symmetric in its first `n` variables is `n!` times the
squared norm of the kernel in `L²(μⁿ⁺¹)`. -/
theorem energy (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    {Z : T → Ω → ℝ} (hZ : IsKernelIntegralProcess hζ f Z)
    (hfsym : IsInitSymmetricKernel μ f) :
    ∫ q : T × Ω, Z q.1 q.2 ^ 2 ∂(μ.prod P) =
      (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f x ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨e, he, -⟩ := KernelSections.split μ n
  have hmemf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) := hZ.1
  have hae : ∀ᵐ t ∂μ, ∫ ω, Z t ω ^ 2 ∂P =
      (n.factorial : ℝ) * ∫ x : Fin n → T, f (Fin.snoc x t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    filter_upwards [hZ.2.2.2, he f hmemf, (KernelSections.symmetry hmemf).mp hfsym] with t hZt hsec hsym
    let sec : (Fin n → T) → ℝ := fun x => f (Fin.snoc x t)
    have hsecmem : MemLp sec 2 (Measure.pi fun _ : Fin n ↦ μ) := hsec.1
    have hsymm : IsSymmetricTensor (tensorOfKernel μ sec) :=
      (isSymmetricTensor_tensorOfKernel_iff hsecmem).mpr hsym
    have hnorm1 : ‖hζ.kernelIntegral sec‖ ^ 2 =
        (n.factorial : ℝ) * ‖tensorOfKernel μ sec‖ ^ 2 := by
      change ‖hζ.multipleWienerItoIntegral n (tensorOfKernel μ sec)‖ ^ 2 = _
      rw [multipleWienerItoIntegral_norm_sq hζ n (tensorOfKernel μ sec),
        symmetrization_idempotent hsymm]
    have hleft : ∫ ω, Z t ω ^ 2 ∂P = ∫ ω, (hζ.kernelIntegral sec) ω ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hZt] with ω hω
      rw [hω]
    have hker : ∫ ω, (hζ.kernelIntegral sec) ω ^ 2 ∂P = ‖hζ.kernelIntegral sec‖ ^ 2 := by
      rw [← KernelNorm.lp_norm_sq (Lp.memLp (hζ.kernelIntegral sec)), Lp.toLp_coeFn]
    have htensor : ‖tensorOfKernel μ sec‖ ^ 2 =
        ∫ x : Fin n → T, sec x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      rw [← (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).norm_map (tensorOfKernel μ sec),
        KernelPermutation.equiv_tensorOfKernel hsecmem, KernelNorm.lp_norm_sq hsecmem]
    calc
      ∫ ω, Z t ω ^ 2 ∂P = ∫ ω, (hζ.kernelIntegral sec) ω ^ 2 ∂P := hleft
      _ = ‖hζ.kernelIntegral sec‖ ^ 2 := hker
      _ = (n.factorial : ℝ) * ‖tensorOfKernel μ sec‖ ^ 2 := hnorm1
      _ = (n.factorial : ℝ) * ∫ x : Fin n → T, f (Fin.snoc x t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        rw [htensor]
  have hint : Integrable (fun q : T × Ω => Z q.1 q.2 ^ 2) (μ.prod P) := by
    simpa [Function.uncurry] using hZ.2.1.integrable_sq
  rw [integral_prod (fun q : T × Ω => Z q.1 q.2 ^ 2) hint, integral_congr_ae hae,
    integral_const_mul]
  have hIntπ : Integrable (fun y : Fin (n + 1) → T => f y ^ 2)
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) := hmemf.integrable_sq
  have hIntprod : Integrable (fun p : T × (Fin n → T) => f (Fin.snoc p.2 p.1) ^ 2)
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
    rw [← memLp_one_iff_integrable] at hIntπ ⊢
    exact hIntπ.comp_measurePreserving
      (WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n)
  rw [← integral_prod (fun p : T × (Fin n → T) => f (Fin.snoc p.2 p.1) ^ 2) hIntprod]
  congr 1
  exact WienerChaos.KernelContraction.integral_comp_snoc (μ := μ) n (fun y => f y ^ 2)

/-- Two processes of integrals of orders `m ≠ n` are orthogonal in `L²(μ ⊗ P)`. -/
private theorem integral_mul_eq_zero (hζ : IsIsonormal ζ P) {m n : ℕ} (hmn : m ≠ n)
    {f : (Fin (m + 1) → T) → ℝ} {g : (Fin (n + 1) → T) → ℝ}
    {Z W : T → Ω → ℝ} (hZ : IsKernelIntegralProcess hζ f Z)
    (hW : IsKernelIntegralProcess hζ g W) :
    ∫ q : T × Ω, Z q.1 q.2 * W q.1 q.2 ∂(μ.prod P) = 0 := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hint : Integrable (fun q : T × Ω => Z q.1 q.2 * W q.1 q.2) (μ.prod P) := by
    convert hZ.2.1.integrable_mul hW.2.1 using 1
    ext q
    rfl
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hZ.2.2.2, hW.2.2.2] with t hZt hWt
  let u : Lp ℝ 2 P := hζ.kernelIntegral fun x : Fin m → T => f (Fin.snoc x t)
  let v : Lp ℝ 2 P := hζ.kernelIntegral fun x : Fin n → T => g (Fin.snoc x t)
  have huv : inner ℝ u v = 0 := by
    change inner ℝ
      (hζ.multipleWienerItoIntegral m (tensorOfKernel μ fun x : Fin m → T => f (Fin.snoc x t)))
      (hζ.multipleWienerItoIntegral n (tensorOfKernel μ fun x : Fin n → T => g (Fin.snoc x t))) = 0
    exact multipleWienerItoIntegral_orthogonal hζ _ _ hmn
  calc
    ∫ ω, Z t ω * W t ω ∂P = ∫ ω, u ω * v ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hZt, hWt] with ω h1 h2
      rw [h1, h2]
    _ = ∫ ω, inner ℝ (u ω) (v ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Real.inner_apply]
    _ = inner ℝ u v := (L2.inner_def u v).symm
    _ = 0 := huv

/-- The squared `L²(μ ⊗ P)` norm of a finite sum of processes of integrals is the sum of the term
energies. -/
private theorem integral_sq_finset_sum (hζ : IsIsonormal ζ P)
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} {Z : ℕ → T → Ω → ℝ}
    (hZ : ∀ n, IsKernelIntegralProcess hζ (f n) (Z n))
    (hfsym : ∀ n, IsInitSymmetricKernel μ (f n)) (N : ℕ) :
    ∫ q : T × Ω, (∑ n ∈ Finset.range N, Z n q.1 q.2) ^ 2 ∂(μ.prod P) =
      ∑ n ∈ Finset.range N,
        (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  have hint (n m : ℕ) : Integrable (fun q : T × Ω => Z n q.1 q.2 * Z m q.1 q.2) (μ.prod P) := by
    convert (hZ n).2.1.integrable_mul (hZ m).2.1 using 1
    ext q
    rfl
  have hdiag (n : ℕ) :
      ∫ q : T × Ω, Z n q.1 q.2 * Z n q.1 q.2 ∂(μ.prod P) =
        (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
    rw [← energy hζ (hZ n) (hfsym n)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [sq]
  calc
    ∫ q : T × Ω, (∑ n ∈ Finset.range N, Z n q.1 q.2) ^ 2 ∂(μ.prod P)
      = ∫ q : T × Ω, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          Z n q.1 q.2 * Z m q.1 q.2 ∂(μ.prod P) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ∫ q : T × Ω, Z n q.1 q.2 * Z m q.1 q.2 ∂(μ.prod P) := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun n hn => ?_
          rw [integral_finsetSum]
          intro m hm
          exact hint n m
        · intro n hn
          exact integrable_finsetSum _ fun m hm => hint n m
    _ = ∑ n ∈ Finset.range N,
          ∫ q : T × Ω, Z n q.1 q.2 * Z n q.1 q.2 ∂(μ.prod P) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_eq_single_of_mem n hn]
        intro m hm hmn
        exact integral_mul_eq_zero hζ hmn.symm (hZ n) (hZ m)
    _ = ∑ n ∈ Finset.range N,
          (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ :=
        Finset.sum_congr rfl fun n _ => hdiag n

end ProcessIsometry

open ProcessIsometry in
/-- [kallenberg2021], Corollary 14.27 (ii): the squared norm of the process in `L²(μ ⊗ P)` is the
sum of `n! ‖fₙ‖²`. The norm of `fₙ` is that of `L²(μⁿ⁺¹)`; since `fₙ` is symmetric in its first `n`
variables only, the factor is `n!` and not `(n + 1)!`. -/
theorem hasSum_norm_sq_of_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    HasSum (fun n : ℕ => (n.factorial : ℝ) * ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (∫ q, X q.1 q.2 ^ 2 ∂(μ.prod P)) := by
  obtain ⟨hX, hfsym, Z, hZ, hlim⟩ := hf
  let S : ℕ → T × Ω → ℝ := fun N q => ∑ n ∈ Finset.range N, Z n q.1 q.2
  have hS : ∀ N, MemLp (S N) 2 (μ.prod P) := fun N =>
    memLp_finsetSum (Finset.range N) fun n _ => (hZ n).2.1
  have hconv : Tendsto (fun N => (hS N).toLp (S N)) atTop (𝓝 (hX.toLp (Function.uncurry X))) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS (Function.uncurry X) hX).mpr ?_
    refine Tendsto.congr' (Eventually.of_forall fun N => ?_) hlim
    exact (eLpNorm_sub_comm (S N) (Function.uncurry X) 2 (μ.prod P)).symm
  have hlimnorm : Tendsto (fun N => ‖(hS N).toLp (S N)‖ ^ 2) atTop
      (𝓝 (‖hX.toLp (Function.uncurry X)‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hconv
  have hleft (N : ℕ) : ∫ q : T × Ω, S N q ^ 2 ∂(μ.prod P) = ‖(hS N).toLp (S N)‖ ^ 2 :=
    (KernelNorm.lp_norm_sq (hS N)).symm
  have hright : ∫ q : T × Ω, X q.1 q.2 ^ 2 ∂(μ.prod P) =
      ‖hX.toLp (Function.uncurry X)‖ ^ 2 := by
    simpa only [Function.uncurry] using (KernelNorm.lp_norm_sq hX).symm
  have hlimint : Tendsto (fun N => ∫ q : T × Ω, S N q ^ 2 ∂(μ.prod P)) atTop
      (𝓝 (∫ q : T × Ω, X q.1 q.2 ^ 2 ∂(μ.prod P))) := by
    rw [← hright] at hlimnorm
    exact hlimnorm.congr fun N => (hleft N).symm
  have hpartial (N : ℕ) : ∫ q : T × Ω, S N q ^ 2 ∂(μ.prod P) =
      ∑ n ∈ Finset.range N,
        (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ :=
    integral_sq_finset_sum hζ hZ hfsym N
  have hnonneg : ∀ n : ℕ,
      0 ≤ (n.factorial : ℝ) * ∫ x : Fin (n + 1) → T, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
    intro n
    refine mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr ?_
  exact hlimint.congr fun N => hpartial N

end Kallenberg.Internal.MalliavinCalculus
