/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Auxiliary results: Kernel and tensor permutation actions

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe w

namespace Kallenberg.Internal.MalliavinCalculus

variable {T : Type w} [MeasurableSpace T]

namespace KernelPermutation

/-- Permuting the variables preserves the product measure. -/
theorem measurePreserving_perm (μ : Measure T) [SigmaFinite μ] {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → T ↦ x ∘ p) (Measure.pi fun _ : Fin n ↦ μ)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ T) (fun _ : Fin n ↦ μ) p.symm
  have he : (fun x : Fin n → T ↦ x ∘ p) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ T) p.symm := by
    funext x i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ T) p.symm x (p i)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  rw [he]
  exact h

/-- Permuting the variables of a square integrable kernel gives a square integrable kernel with the
same `L²` norm. -/
theorem perm {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) (p : Equiv.Perm (Fin n)) :
    MemLp (fun x ↦ f (x ∘ p)) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
      eLpNorm (fun x ↦ f (x ∘ p)) 2 (Measure.pi fun _ : Fin n ↦ μ) =
        eLpNorm f 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  ⟨hf.comp_measurePreserving (measurePreserving_perm μ p),
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_perm μ p)⟩

/-- A product of square integrable functions of one variable is a square integrable kernel. -/
theorem product_mem {μ : Measure T} [SigmaFinite μ] {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    MemLp (fun x : Fin n → T ↦ ∏ i, h i (x i)) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  (memLp_congr_ae (hilbertTensorPowerLinearIsometryEquivLp_pureTensor n h)).mp (Lp.memLp _)

/-- For a square integrable kernel, the canonical isometry sends the tensor of the kernel to its
class in `L²`. -/
theorem equiv_tensorOfKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ f) = hf.toLp f := by
  rw [tensorOfKernel, dite_eq_left hf, LinearIsometryEquiv.apply_symm_apply]

/-- The kernel is recovered from its tensor, almost everywhere. -/
theorem recover {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ f) =ᵐ[Measure.pi fun _ : Fin n ↦ μ] f := by
  rw [equiv_tensorOfKernel hf]
  exact hf.coeFn_toLp

/-- A product of functions of one variable corresponds to the pure tensor. -/
theorem product {μ : Measure T} [SigmaFinite μ] {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    tensorOfKernel μ (fun x ↦ ∏ i, h i (x i)) = pureTensor h := by
  apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).injective
  apply Lp.ext
  exact (recover (product_mem h)).trans (hilbertTensorPowerLinearIsometryEquivLp_pureTensor n h).symm

/-- The linear isometry of `L²(μⁿ)` that permutes the variables. -/
noncomputable def permLp (μ : Measure T) [SigmaFinite μ] {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ μ) →ₗᵢ[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Fin n → T ↦ x ∘ p) (measurePreserving_perm μ p)

/-- The isometry `permLp` acts on the class of a kernel by permuting its variables. -/
theorem permLp_toLp {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) (p : Equiv.Perm (Fin n)) :
    permLp μ p (hf.toLp f) = (perm hf p).1.toLp (fun x ↦ f (x ∘ p)) :=
  rfl

/-- Permuting the variables of a product kernel permutes the factors of the pure tensor by the
inverse permutation. -/
theorem permLp_pureTensor {μ : Measure T} [SigmaFinite μ] {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin n → Lp ℝ 2 μ) :
    permLp μ p (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (pureTensor h)) =
      hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (pureTensor (h ∘ p.symm)) := by
  rw [← product h, ← product (h ∘ p.symm), equiv_tensorOfKernel (product_mem h),
    equiv_tensorOfKernel (product_mem (h ∘ p.symm)), permLp_toLp]
  congr 1
  funext x
  rw [← Equiv.prod_comp p fun i ↦ (h ∘ p.symm) i (x i)]
  simp

/-- Pairing with a pure tensor whose factors are permuted amounts to permuting the variables of the
kernel. -/
theorem inner_pureTensor_comp {μ : Measure T} [SigmaFinite μ] {n : ℕ} (p : Equiv.Perm (Fin n))
    (t : HilbertTensorPower (Lp ℝ 2 μ) n) (h : Fin n → Lp ℝ 2 μ) :
    inner ℝ t (pureTensor (h ∘ p)) =
      inner ℝ (permLp μ p (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t))
        (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (pureTensor h)) := by
  have hh : (h ∘ p) ∘ p.symm = h := by
    funext i
    simp
  rw [← (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).inner_map_map,
    ← (permLp μ p).inner_map_map, permLp_pureTensor, hh]

/-- A tensor over `L²(μ)` is symmetric exactly when its kernel is fixed by all permutations of the
variables. -/
theorem isSymmetricTensor_iff_permLp {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    (t : HilbertTensorPower (Lp ℝ 2 μ) n) :
    IsSymmetricTensor t ↔ ∀ p : Equiv.Perm (Fin n),
      permLp μ p (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t) =
        hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t := by
  set e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n with he
  constructor
  · intro ht p
    apply ext_inner_right ℝ
    intro y
    obtain ⟨s, rfl⟩ := e.surjective y
    apply Kallenberg.Internal.WienerChaos.PureSpan.induction
      (C := fun s ↦ inner ℝ (permLp μ p (e t)) (e s) = inner ℝ (e t) (e s)) ?_ ?_ ?_ ?_ ?_ s
    · exact isClosed_eq (continuous_const.inner e.continuous) (continuous_const.inner e.continuous)
    · intro h
      rw [he, ← inner_pureTensor_comp, ← ht p h, LinearIsometryEquiv.inner_map_map]
    · simp only [map_zero, inner_zero_right]
    · intro x y hx hy
      simp only [map_add, inner_add_right, hx, hy]
    · intro c x hx
      simp only [map_smul, inner_smul_right, hx]
  · intro ht p h
    rw [inner_pureTensor_comp, ← he, ht p, LinearIsometryEquiv.inner_map_map]

/-- A square integrable kernel is symmetric exactly when its tensor is symmetric. -/
theorem symmetric {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    IsSymmetricTensor (tensorOfKernel μ f) ↔ IsSymmetricKernel μ f := by
  rw [isSymmetricTensor_iff_permLp, equiv_tensorOfKernel hf]
  refine forall_congr' fun p ↦ ?_
  rw [permLp_toLp, MemLp.toLp_eq_toLp_iff]

/-- Under the canonical isometry, the symmetrization of tensors is the average of the permutations
of the variables. -/
theorem equiv_symmetrization {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    (t : HilbertTensorPower (Lp ℝ 2 μ) n) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (symmetrization t) =
      (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n),
        permLp μ p (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t) := by
  set e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n with he
  apply Kallenberg.Internal.WienerChaos.PureSpan.induction
    (C := fun t ↦ e (symmetrization t) =
      (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), permLp μ p (e t)) ?_ ?_ ?_ ?_ ?_ t
  · have hsum : Continuous fun t ↦ ∑ p : Equiv.Perm (Fin n), permLp μ p (e t) :=
      continuous_finsetSum _ fun p _ ↦ (permLp μ p).continuous.comp e.continuous
    exact isClosed_eq (e.continuous.comp symmetrization.continuous)
      (hsum.const_smul (n.factorial : ℝ)⁻¹)
  · intro h
    rw [symmetrization_pureTensor, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [he, permLp_pureTensor]
    rfl
  · simp only [map_zero, Finset.sum_const_zero, smul_zero]
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, smul_add, hx, hy]
  · intro c x hx
    simp only [map_smul, hx, ← Finset.smul_sum]
    exact smul_comm _ _ _

/-- The symmetrization of a square integrable kernel is square integrable. -/
theorem average_mem {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    MemLp (symmetrizedKernel f) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  (memLp_finsetSum Finset.univ fun p _ ↦ (perm hf p).1).const_mul _

/-- The symmetrization of a square integrable kernel is square integrable, and it corresponds to the
symmetrization of tensors. -/
theorem average {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    MemLp (symmetrizedKernel f) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
      tensorOfKernel μ (symmetrizedKernel f) = symmetrization (tensorOfKernel μ f) := by
  refine ⟨average_mem hf, ?_⟩
  apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).injective
  rw [equiv_symmetrization, equiv_tensorOfKernel hf, equiv_tensorOfKernel (average_mem hf)]
  apply Lp.ext
  have hterm : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, ∀ p : Equiv.Perm (Fin n),
      permLp μ p (hf.toLp f) x = f (x ∘ p) :=
    ae_all_iff.mpr fun p ↦ by
      rw [permLp_toLp]
      exact (perm hf p).1.coeFn_toLp
  filter_upwards [(average_mem hf).coeFn_toLp, hterm,
    Lp.coeFn_smul (n.factorial : ℝ)⁻¹ (∑ p : Equiv.Perm (Fin n), permLp μ p (hf.toLp f)),
    Lp.coeFn_finsetSum Finset.univ fun p : Equiv.Perm (Fin n) ↦ permLp μ p (hf.toLp f)]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4, Finset.sum_apply, smul_eq_mul, symmetrizedKernel]
  simp only [h2]

end KernelPermutation

/-- Check of `tensorOfKernel`: the kernel is recovered from its tensor, almost everywhere. -/
theorem hilbertTensorPowerLinearIsometryEquivLp_tensorOfKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin n → T) → ℝ} (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ f) =ᵐ[Measure.pi fun _ : Fin n ↦ μ] f :=
  KernelPermutation.recover hf

/-- Check of `tensorOfKernel`: a product of functions of one variable corresponds to the pure
tensor. -/
theorem tensorOfKernel_prod {μ : Measure T} [SigmaFinite μ] {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    tensorOfKernel μ (fun x ↦ ∏ i, h i (x i)) = pureTensor h :=
  KernelPermutation.product h

/-- Check of `IsSymmetricKernel`: a square integrable kernel is symmetric exactly when its tensor is
symmetric in the sense of the library. -/
theorem isSymmetricTensor_tensorOfKernel_iff {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    IsSymmetricTensor (tensorOfKernel μ f) ↔ IsSymmetricKernel μ f :=
  KernelPermutation.symmetric hf

/-- Check of `symmetrizedKernel`: the symmetrization of a square integrable kernel is square
integrable, and it corresponds to the symmetrization of tensors in the library. -/
theorem tensorOfKernel_symmetrizedKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    MemLp (symmetrizedKernel f) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
      tensorOfKernel μ (symmetrizedKernel f) = symmetrization (tensorOfKernel μ f) :=
  KernelPermutation.average hf

end Kallenberg.Internal.MalliavinCalculus
