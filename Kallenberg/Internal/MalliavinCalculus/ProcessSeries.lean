/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.SectionIntegrals
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.WienerChaos.ClosedChaos
import all Kallenberg.Internal.WienerChaos.ClosedChaos -- private `norm_le_of_isSymmetricTensor`
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private `section_memLp_ae`, `tendsto_eLpNorm_two_of_tendsto_integral_sq`
import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Kallenberg.Internal.MalliavinCalculus.KernelSections
import Kallenberg.Internal.MalliavinCalculus.ProductFields
import Kallenberg.Internal.WienerChaos.WienerIsometry
import Kallenberg.Internal.WienerChaos.SymmetricSeries
import Kallenberg.Internal.WienerChaos.KernelContraction
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Filter.Finite

/-! # Auxiliary results: Chaos expansions of processes

The kernel symmetrization formulas are used in `Kallenberg.MalliavinCalculus.ProcessExpansions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

/-! ### Pointwise symmetrization in the first variables -/

/-- The measurable map that permutes the coordinates of a tuple. -/
private lemma measurable_comp_perm {T : Type w} [MeasurableSpace T] {n : ℕ}
    (p : Equiv.Perm (Fin n)) : Measurable (fun x : Fin n → T ↦ x ∘ p) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [Function.comp_apply] using measurable_pi_apply (p i)

/-- The permutations of `Fin (n + 1)` that fix the last index. -/
private def initPerms (n : ℕ) : Finset (Equiv.Perm (Fin (n + 1))) :=
  Finset.univ.filter fun p ↦ p (Fin.last n) = Fin.last n

private lemma mem_initPerms {n : ℕ} {p : Equiv.Perm (Fin (n + 1))} :
    p ∈ initPerms n ↔ p (Fin.last n) = Fin.last n := by
  simp [initPerms]

private lemma one_mem_initPerms (n : ℕ) :
    (1 : Equiv.Perm (Fin (n + 1))) ∈ initPerms n := by
  rw [mem_initPerms]
  rfl

private lemma initPerms_card_ne_zero (n : ℕ) : ((initPerms n).card : ℝ) ≠ 0 := by
  have hpos : 0 < (initPerms n).card :=
    Finset.card_pos.mpr ⟨1, one_mem_initPerms n⟩
  exact Nat.cast_ne_zero.mpr (ne_of_gt hpos)

/-- The average of a kernel over all permutations that fix the last index. -/
private noncomputable def averageInit {T : Type w} (n : ℕ)
    (f : (Fin (n + 1) → T) → ℝ) (x : Fin (n + 1) → T) : ℝ :=
  ((initPerms n).card : ℝ)⁻¹ * ∑ p ∈ initPerms n, f (x ∘ p)

private lemma stronglyMeasurable_averageInit {T : Type w} [MeasurableSpace T] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (averageInit n f) := by
  have hsum : StronglyMeasurable (fun x : Fin (n + 1) → T ↦
      ∑ p ∈ initPerms n, f (x ∘ p)) :=
    Finset.stronglyMeasurable_fun_sum _ fun p _ ↦
      hf.comp_measurable (measurable_comp_perm p)
  change StronglyMeasurable fun x : Fin (n + 1) → T ↦
    ((initPerms n).card : ℝ)⁻¹ * ∑ p ∈ initPerms n, f (x ∘ p)
  exact hsum.const_mul ((initPerms n).card : ℝ)⁻¹

private lemma averageInit_comp_eq {T : Type w} {n : ℕ}
    (f : (Fin (n + 1) → T) → ℝ) {q : Equiv.Perm (Fin (n + 1))}
    (hq : q (Fin.last n) = Fin.last n) (x : Fin (n + 1) → T) :
    averageInit n f (x ∘ q) = averageInit n f x := by
  unfold averageInit
  set G := initPerms n
  have hmem : ∀ p, p ∈ G ↔ q * p ∈ G := by
    intro p
    rw [mem_initPerms, mem_initPerms, Equiv.Perm.mul_apply]
    constructor
    · intro h
      rw [h, hq]
    · intro h
      have h' : q (p (Fin.last n)) = q (Fin.last n) := h.trans hq.symm
      exact q.injective h'
  have hcomp (p : Equiv.Perm (Fin (n + 1))) :
      f ((x ∘ q) ∘ p) = f (x ∘ ⇑(q * p)) := rfl
  calc
    ((initPerms n).card : ℝ)⁻¹ * ∑ p ∈ G, f ((x ∘ q) ∘ p)
        = ((initPerms n).card : ℝ)⁻¹ * ∑ p ∈ G, f (x ∘ ⇑(q * p)) := by
          congr 1
    _ = ((initPerms n).card : ℝ)⁻¹ * ∑ p ∈ G, f (x ∘ p) := by
          congr 1
          exact Finset.sum_equiv (Equiv.mulLeft q)
            (fun p ↦ hmem p) (fun p _ ↦ by simp [Equiv.coe_mulLeft])

private lemma averageInit_ae_eq_of_symm {T : Type w} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    averageInit n f =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] f := by
  have hG : ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ,
      ∀ p ∈ initPerms n, f (x ∘ p) = f x :=
    (Filter.eventually_all_finset _).mpr fun p hp ↦ hf p (mem_initPerms.mp hp)
  filter_upwards [hG] with x hx
  unfold averageInit
  have hsum : ∑ p ∈ initPerms n, f (x ∘ p) = ∑ _p ∈ initPerms n, f x := by
    refine Finset.sum_congr rfl fun p hp ↦ hx p hp
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (initPerms_card_ne_zero n), one_mul]

private lemma averageInit_memLp {T : Type w} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsym : IsInitSymmetricKernel μ f) :
    MemLp (averageInit n f) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  (memLp_congr_ae (averageInit_ae_eq_of_symm hsym)).mpr hf

/-! ### Elementary kernel and residual estimates -/

private lemma tensorOfKernel_congr_ae {T : Type w} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f g : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ))
    (hg : MemLp g 2 (Measure.pi fun _ : Fin n ↦ μ))
    (hfg : f =ᵐ[Measure.pi fun _ : Fin n ↦ μ] g) :
    tensorOfKernel μ f = tensorOfKernel μ g := by
  apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).injective
  rw [KernelPermutation.equiv_tensorOfKernel hf, KernelPermutation.equiv_tensorOfKernel hg]
  exact MemLp.toLp_congr hf hg hfg

private lemma norm_sq_chaos_residual_le {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (N : ℕ) (ξ : Lp ℝ 2 P) :
    ‖ξ - ∑ n ∈ Finset.range N, chaosProjection hζ n ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  let P_N : Lp ℝ 2 P := ∑ n ∈ Finset.range N, chaosProjection hζ n ξ
  let r : Lp ℝ 2 P := ξ - P_N
  have hinner : inner ℝ r P_N = 0 := by
    have hzero (n : ℕ) (hn : n ∈ Finset.range N) :
        inner ℝ r (chaosProjection hζ n ξ) = 0 := by
      have hmem_n : chaosProjection hζ n ξ ∈ (homogeneousChaos hζ n).toSubmodule :=
        Submodule.starProjection_apply_mem (homogeneousChaos hζ n).toSubmodule ξ
      have horth_n : inner ℝ (ξ - chaosProjection hζ n ξ) (chaosProjection hζ n ξ) = 0 :=
        Submodule.starProjection_inner_eq_zero (K := (homogeneousChaos hζ n).toSubmodule)
          ξ (chaosProjection hζ n ξ) hmem_n
      let rest : Lp ℝ 2 P := ∑ m ∈ (Finset.range N).erase n, chaosProjection hζ m ξ
      have hsplit : P_N = chaosProjection hζ n ξ + rest := by
        dsimp [P_N, rest]
        exact (Finset.add_sum_erase (Finset.range N)
          (fun m ↦ chaosProjection hζ m ξ) hn).symm
      have hr : r = (ξ - chaosProjection hζ n ξ) - rest := by
        dsimp [r]
        rw [hsplit]
        abel
      have hrest : inner ℝ rest (chaosProjection hζ n ξ) = 0 := by
        dsimp [rest]
        rw [sum_inner]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
        obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ m _).mp
          (Submodule.starProjection_apply_mem (homogeneousChaos hζ m).toSubmodule ξ)
        obtain ⟨g, hg⟩ := (AmbientProjection.range_iff hζ n _).mp hmem_n
        rw [show chaosProjection hζ m ξ = hζ.multipleWienerItoIntegral m f from hf,
          show chaosProjection hζ n ξ = hζ.multipleWienerItoIntegral n g from hg]
        exact multipleWienerItoIntegral_orthogonal hζ f g hmn
      rw [hr, inner_sub_left, horth_n, hrest, sub_zero]
    dsimp [P_N]
    rw [inner_sum]
    exact Finset.sum_eq_zero fun n hn ↦ hzero n hn
  have hsum : ξ = r + P_N := by
    dsimp [r]
    abel
  calc
    ‖r‖ ^ 2 ≤ ‖r‖ ^ 2 + ‖P_N‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖r + P_N‖ ^ 2 := by
      simpa [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real hinner).symm
    _ = ‖ξ‖ ^ 2 := by rw [← hsum]

/-! ### Almost every section of an `L²` function, and `L²` convergence -/

/-! ### A bounded linear symmetric lifting of chaos projections -/

private theorem exists_symmetric_tensor_integral {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (ξ : Lp ℝ 2 P) :
    ∃ t : (symmetricTensorClosedSubmodule (H := Lp ℝ 2 μ) n).toSubmodule,
      hζ.multipleWienerItoIntegral n (t : HilbertTensorPower (Lp ℝ 2 μ) n) =
        chaosProjection hζ n ξ := by
  have hmem : chaosProjection hζ n ξ ∈ (homogeneousChaos hζ n).toSubmodule :=
    Submodule.starProjection_apply_mem (homogeneousChaos hζ n).toSubmodule ξ
  obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ n _).mp hmem
  refine ⟨⟨symmetrization f,
    (InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff (symmetrization f)).mpr
      (InnerProductSpace.isSymmetricTensor_symmetrization f)⟩, ?_⟩
  rw [Kallenberg.Internal.WienerChaos.WienerIsometry.symm hζ n f, hf]

private noncomputable def symmetricLift {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) :
    Lp ℝ 2 P →L[ℝ] (symmetricTensorClosedSubmodule (H := Lp ℝ 2 μ) n).toSubmodule := by
  classical
  let S := (symmetricTensorClosedSubmodule (H := Lp ℝ 2 μ) n).toSubmodule
  let toFun : Lp ℝ 2 P → S := fun ξ ↦ (exists_symmetric_tensor_integral hζ n ξ).choose
  have spec : ∀ ξ : Lp ℝ 2 P,
      hζ.multipleWienerItoIntegral n (toFun ξ : HilbertTensorPower (Lp ℝ 2 μ) n) =
        chaosProjection hζ n ξ :=
    fun ξ ↦ (exists_symmetric_tensor_integral hζ n ξ).choose_spec
  have add : ∀ ξ η : Lp ℝ 2 P, toFun (ξ + η) = toFun ξ + toFun η := by
    intro ξ η
    apply Subtype.ext
    refine Kallenberg.Internal.WienerChaos.SymmetricSeries.eq_of_integral_eq hζ
      ((InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp (toFun (ξ + η)).2)
      ((InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp (toFun ξ + toFun η).2) ?_
    rw [spec (ξ + η), map_add]
    change chaosProjection hζ n ξ + chaosProjection hζ n η =
      hζ.multipleWienerItoIntegral n
        ((toFun ξ : HilbertTensorPower (Lp ℝ 2 μ) n) +
          (toFun η : HilbertTensorPower (Lp ℝ 2 μ) n))
    rw [map_add, spec ξ, spec η]
  have smul : ∀ (c : ℝ) (ξ : Lp ℝ 2 P), toFun (c • ξ) = c • toFun ξ := by
    intro c ξ
    apply Subtype.ext
    refine Kallenberg.Internal.WienerChaos.SymmetricSeries.eq_of_integral_eq hζ
      ((InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp (toFun (c • ξ)).2)
      ((InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp (c • toFun ξ).2) ?_
    rw [spec (c • ξ), map_smul]
    change c • chaosProjection hζ n ξ =
      hζ.multipleWienerItoIntegral n
        (c • (toFun ξ : HilbertTensorPower (Lp ℝ 2 μ) n))
    rw [map_smul, spec ξ]
  refine LinearMap.mkContinuous
    { toFun := toFun, map_add' := add, map_smul' := smul } 1 ?_
  intro ξ
  rw [one_mul]
  calc
    ‖toFun ξ‖ ≤ ‖hζ.multipleWienerItoIntegral n (toFun ξ)‖ :=
      Kallenberg.Internal.WienerChaos.norm_le_of_isSymmetricTensor hζ n
        ((InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp (toFun ξ).2)
    _ = ‖chaosProjection hζ n ξ‖ := by rw [spec ξ]
    _ ≤ ‖ξ‖ := by
      change ‖(homogeneousChaos hζ n).toSubmodule.starProjection ξ‖ ≤ ‖ξ‖
      exact (homogeneousChaos hζ n).toSubmodule.norm_starProjection_apply_le ξ

private theorem symmetricLift_spec {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (ξ : Lp ℝ 2 P) :
    hζ.multipleWienerItoIntegral n
        (symmetricLift hζ n ξ : HilbertTensorPower (Lp ℝ 2 μ) n) =
      chaosProjection hζ n ξ := by
  classical
  unfold symmetricLift
  exact (exists_symmetric_tensor_integral hζ n ξ).choose_spec

/-! ### The raw kernel attached to a process section -/

private noncomputable def splitEquiv {T : Type w} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] (n : ℕ) :
    HilbertTensorPower (Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ]
      Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ :=
  (KernelSections.split μ n).choose

private lemma splitEquiv_apply_tensorOfKernel {T : Type w} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∀ᵐ t ∂μ, MemLp (fun x : Fin n → T ↦ f (Fin.snoc x t)) 2
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      splitEquiv (μ := μ) n (tensorOfKernel μ f) t =
        tensorOfKernel μ (fun x : Fin n → T ↦ f (Fin.snoc x t)) :=
  ((KernelSections.split μ n).choose_spec).1 f hf

private noncomputable def liftedMap {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) :
    Lp ℝ 2 P →L[ℝ] HilbertTensorPower (Lp ℝ 2 μ) n :=
  (Submodule.subtypeL
    (symmetricTensorClosedSubmodule (H := Lp ℝ 2 μ) n).toSubmodule).comp
    (symmetricLift hζ n)

private noncomputable def liftedSection {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ :=
  (liftedMap hζ n).compLpL 2 μ xSec

private lemma liftedSection_coeFn {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    ∀ᵐ t ∂μ, liftedSection hζ n xSec t =
      ((symmetricLift hζ n (xSec t) :
          (symmetricTensorClosedSubmodule (H := Lp ℝ 2 μ) n).toSubmodule) :
        HilbertTensorPower (Lp ℝ 2 μ) n) := by
  have hcomp := (liftedMap hζ n).coeFn_compLpL (p := 2) xSec
  filter_upwards [hcomp] with t ht
  simpa [liftedSection, liftedMap] using ht

private noncomputable def kernelTensor {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    HilbertTensorPower (Lp ℝ 2 μ) (n + 1) :=
  (splitEquiv (μ := μ) n).symm (liftedSection hζ n xSec)

private noncomputable def rawKernel {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    Lp ℝ 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1)
    (kernelTensor hζ n xSec)

private lemma rawKernel_tensorOfKernel {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    tensorOfKernel μ (⇑(rawKernel hζ n xSec)) = kernelTensor hζ n xSec := by
  have hmem : MemLp (⇑(rawKernel hζ n xSec)) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    Lp.memLp (rawKernel hζ n xSec)
  unfold tensorOfKernel
  rw [dite_eq_left hmem]
  have hto : hmem.toLp (⇑(rawKernel hζ n xSec)) = rawKernel hζ n xSec :=
    Lp.toLp_coeFn _ hmem
  rw [hto]
  exact (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1)).symm_apply_apply
    (kernelTensor hζ n xSec)

private lemma rawKernel_symm {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    IsInitSymmetricKernel μ (⇑(rawKernel hζ n xSec)) := by
  have hmem : MemLp (⇑(rawKernel hζ n xSec)) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    Lp.memLp (rawKernel hζ n xSec)
  refine (KernelSections.symmetry hmem).mpr ?_
  have hsplit := splitEquiv_apply_tensorOfKernel (μ := μ) (n := n) hmem
  have hlift := liftedSection_coeFn hζ n xSec
  filter_upwards [hsplit, hlift] with t ht hlt
  rw [rawKernel_tensorOfKernel hζ n xSec] at ht
  have he : splitEquiv (μ := μ) n (kernelTensor hζ n xSec) = liftedSection hζ n xSec := by
    dsimp [kernelTensor]
    exact (splitEquiv (μ := μ) n).apply_symm_apply _
  rw [he] at ht
  have htensor : tensorOfKernel μ
        (fun x : Fin n → T ↦ (⇑(rawKernel hζ n xSec)) (Fin.snoc x t)) =
      liftedSection hζ n xSec t := ht.2.symm
  exact (isSymmetricTensor_tensorOfKernel_iff ht.1).mp (by
    rw [htensor, hlt]
    exact (InnerProductSpace.mem_symmetricTensorClosedSubmodule_iff _).mp
      (symmetricLift hζ n (xSec t)).2)

private lemma rawKernel_sections_integral {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) :
    ∀ᵐ t ∂μ, hζ.kernelIntegral (fun x : Fin n → T ↦
        (⇑(rawKernel hζ n xSec)) (Fin.snoc x t)) =
      chaosProjection hζ n (xSec t) := by
  have hmem : MemLp (⇑(rawKernel hζ n xSec)) 2
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    Lp.memLp (rawKernel hζ n xSec)
  have hsplit := splitEquiv_apply_tensorOfKernel (μ := μ) (n := n) hmem
  have hlift := liftedSection_coeFn hζ n xSec
  filter_upwards [hsplit, hlift] with t ht hlt
  rw [rawKernel_tensorOfKernel hζ n xSec] at ht
  have he : splitEquiv (μ := μ) n (kernelTensor hζ n xSec) = liftedSection hζ n xSec := by
    dsimp [kernelTensor]
    exact (splitEquiv (μ := μ) n).apply_symm_apply _
  rw [he] at ht
  have htensor : tensorOfKernel μ
        (fun x : Fin n → T ↦ (⇑(rawKernel hζ n xSec)) (Fin.snoc x t)) =
      liftedSection hζ n xSec t := ht.2.symm
  unfold IsIsonormal.kernelIntegral
  rw [htensor, hlt]
  exact symmetricLift_spec hζ n (xSec t)

private lemma section_memLp_pi_ae {T : Type w} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∀ᵐ t ∂μ, MemLp (fun x : Fin n → T ↦ f (Fin.snoc x t)) 2
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hsnoc := WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
  have hfprod : MemLp (fun p : T × (Fin n → T) ↦ f (Fin.snoc p.2 p.1)) 2
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
    hf.comp_measurePreserving hsnoc
  filter_upwards [section_memLp_ae hfprod] with t ht
  exact ht

private lemma section_pi_eq_ae_of_ae_eq {T : Type w} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {n : ℕ} {f g : (Fin (n + 1) → T) → ℝ}
    (hfg : f =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] g) :
    ∀ᵐ t ∂μ, (fun x : Fin n → T ↦ f (Fin.snoc x t)) =ᵐ[
        Measure.pi fun _ : Fin n ↦ μ]
      (fun x : Fin n → T ↦ g (Fin.snoc x t)) := by
  have hsnoc := WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
  have hp := hsnoc.quasiMeasurePreserving.ae hfg
  exact Measure.ae_ae_of_ae_prod hp

private lemma kernelIntegral_eq_sections {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) {n : ℕ} {f g : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hg : MemLp g 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hfg : f =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] g) :
    ∀ᵐ t ∂μ, hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) =
      hζ.kernelIntegral (fun x : Fin n → T ↦ g (Fin.snoc x t)) := by
  filter_upwards [section_memLp_pi_ae hf, section_memLp_pi_ae hg,
    section_pi_eq_ae_of_ae_eq hfg] with t hft hgt hst
  unfold IsIsonormal.kernelIntegral
  rw [tensorOfKernel_congr_ae hft hgt hst]

private lemma isKernelIntegralProcess_of_ae_eq {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) {n : ℕ} {f g : (Fin (n + 1) → T) → ℝ} {Z : T → Ω → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hg : MemLp g 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hfg : f =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] g)
    (hZ : IsKernelIntegralProcess hζ f Z) :
    IsKernelIntegralProcess hζ g Z := by
  refine ⟨hg, hZ.2.1, hZ.2.2.1, ?_⟩
  filter_upwards [hZ.2.2.2, kernelIntegral_eq_sections hζ hf hg hfg] with t hZt hker
  simpa [hker] using hZt

private lemma section_isometry_apply_kernelProcess {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (n : ℕ) (xSec : Lp (Lp ℝ 2 P) 2 μ) {Z : T → Ω → ℝ}
    (hZ : IsKernelIntegralProcess hζ (⇑(rawKernel hζ n xSec)) Z)
    (eT : Lp ℝ 2 (μ.prod P) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 P) 2 μ)
    (heT : ∀ q : Lp ℝ 2 (μ.prod P), ∀ᵐ t ∂μ,
      (fun ω ↦ q (t, ω)) =ᵐ[P] ⇑(eT q t)) :
    eT (hZ.2.1.toLp (Function.uncurry Z)) =
      (chaosProjection hζ n).compLpL 2 μ xSec := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let Zlp : Lp ℝ 2 (μ.prod P) := hZ.2.1.toLp (Function.uncurry Z)
  have hZlp_coe : Zlp =ᵐ[μ.prod P] Function.uncurry Z := hZ.2.1.coeFn_toLp
  have hsecT : ∀ᵐ t ∂μ, (fun ω ↦ Zlp (t, ω)) =ᵐ[P] ⇑(eT Zlp t) := heT Zlp
  have hZlp_sec : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, Zlp (t, ω) = Z t ω :=
    Measure.ae_ae_of_ae_prod hZlp_coe
  have hZsec := hZ.2.2.2
  have hker := rawKernel_sections_integral hζ n xSec
  have hqcomp := (chaosProjection hζ n).coeFn_compLpL (p := 2) xSec
  apply Lp.ext
  filter_upwards [hsecT, hZlp_sec, hZsec, hker, hqcomp] with t h1 h2 h3 h4 h5
  have hZt : Z t =ᵐ[P] ⇑(chaosProjection hζ n (xSec t)) := by
    rw [h4] at h3
    exact h3
  have hq_t : ((chaosProjection hζ n).compLpL 2 μ xSec) t =
      chaosProjection hζ n (xSec t) := h5
  rw [hq_t]
  apply Lp.ext
  filter_upwards [h1, h2, hZt] with ω k1 k2 k3
  rw [← k1, k2, k3]

private lemma tendsto_residual {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P)
    (eT : Lp ℝ 2 (μ.prod P) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 P) 2 μ)
    {xSec : Lp (Lp ℝ 2 P) 2 μ}
    (hxSec_mem : ∀ᵐ t ∂μ, xSec t ∈ GaussianLp ζ ℝ 2 P)
    {Xlp : Lp ℝ 2 (μ.prod P)} (hXlp : eT Xlp = xSec)
    {Zlp : ℕ → Lp ℝ 2 (μ.prod P)}
    (hZlp : ∀ n, eT (Zlp n) = (chaosProjection hζ n).compLpL 2 μ xSec)
    {X : T → Ω → ℝ} {Z : ℕ → T → Ω → ℝ}
    (hXcoeff : Xlp =ᵐ[μ.prod P] Function.uncurry X)
    (hZcoeff : ∀ n, Zlp n =ᵐ[μ.prod P] Function.uncurry (Z n)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun q : T × Ω ↦
      X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2 (μ.prod P)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let q : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun n => (chaosProjection hζ n).compLpL 2 μ xSec
  let s : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun N => ∑ n ∈ Finset.range N, q n
  let r : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun N => xSec - s N
  have hq_coe : ∀ᵐ t ∂μ, ∀ n, q n t = chaosProjection hζ n (xSec t) := by
    rw [ae_all_iff]
    intro n
    exact (chaosProjection hζ n).coeFn_compLpL (p := 2) xSec
  have hr_coe : ∀ᵐ t ∂μ, ∀ N, r N t = xSec t - ∑ n ∈ Finset.range N, q n t := by
    rw [ae_all_iff]
    intro N
    filter_upwards [Lp.coeFn_sub xSec (s N),
      Lp.coeFn_finsetSum (Finset.range N) q] with t hsub hsum
    have hsub' : r N t = xSec t - (s N) t := by simpa [r] using hsub
    have hsum' : (s N) t = ∑ n ∈ Finset.range N, q n t := by
      simpa [s, Finset.sum_apply] using hsum
    rw [hsub', hsum']
  have hconv_t : ∀ᵐ t ∂μ, Tendsto (fun N ↦ r N t) atTop (𝓝 0) := by
    filter_upwards [hxSec_mem, hq_coe, hr_coe] with t hmem hq hr
    let ξt : IsonormalL2 ζ P := ⟨xSec t, hmem⟩
    have hsum := AmbientProjection.series hζ ξt
    have hpartial : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        chaosProjection hζ n (xSec t)) atTop (𝓝 (xSec t)) := by
      simpa [ξt] using hsum.tendsto_sum_nat
    have hsub : Tendsto (fun N ↦ xSec t - ∑ n ∈ Finset.range N,
        chaosProjection hζ n (xSec t)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => xSec t) atTop (𝓝 (xSec t)) := tendsto_const_nhds
      simpa using hconst.sub hpartial
    have hfun : (fun N : ℕ => xSec t - ∑ n ∈ Finset.range N,
        chaosProjection hζ n (xSec t)) = fun N => r N t := by
      funext N
      rw [hr N]
      congr 1
      exact Finset.sum_congr rfl fun n _ => (hq n).symm
    rwa [hfun] at hsub
  have hconv_sq : ∀ᵐ t ∂μ, Tendsto (fun N ↦ ‖r N t‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hconv_t] with t ht
    simpa using ht.norm.pow 2
  let F : ℕ → T → ℝ := fun N t => ‖r N t‖ ^ 2
  let bound : T → ℝ := fun t => ‖xSec t‖ ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := by
    intro N
    have hg : Continuous (fun x : Lp ℝ 2 P => ‖x‖ ^ 2) :=
      (continuous_pow 2).comp continuous_norm
    exact hg.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (r N))
  have hbound_int : Integrable bound μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable xSec)).mp (Lp.memLp xSec)
  have h_bound : ∀ N, ∀ᵐ t ∂μ, ‖F N t‖ ≤ bound t := by
    intro N
    filter_upwards [hq_coe, hr_coe] with t hq hr
    have hrewrite : r N t = xSec t - ∑ n ∈ Finset.range N,
        chaosProjection hζ n (xSec t) := by
      rw [hr N]
      congr 1
      exact Finset.sum_congr rfl fun n _ => hq n
    have hnonneg : 0 ≤ ‖r N t‖ ^ 2 := sq_nonneg _
    rw [show F N t = ‖r N t‖ ^ 2 from rfl, Real.norm_of_nonneg hnonneg, hrewrite]
    exact norm_sq_chaos_residual_le hζ N (xSec t)
  have hlimF : ∀ᵐ t ∂μ, Tendsto (fun N ↦ F N t) atTop (𝓝 0) :=
    hconv_sq
  have hint := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ : T => 0)
    (bound := bound) hF_meas hbound_int h_bound hlimF
  have hint0 : Tendsto (fun N ↦ ∫ t, ‖r N t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa [F] using hint
  have heLp_r : Tendsto (fun N ↦ eLpNorm (r N : T → Lp ℝ 2 P) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_two_of_tendsto_integral_sq (f := fun N => ⇑(r N))
      (fun N => Lp.memLp (r N)) hint0
  let R : ℕ → Lp ℝ 2 (μ.prod P) := fun N => Xlp - ∑ n ∈ Finset.range N, Zlp n
  have hR_eT (N : ℕ) : eT (R N) = r N := by
    dsimp [R, r, s, q]
    rw [map_sub, map_sum, hXlp]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hZlp n
  have hfun_eq (N : ℕ) : (fun q : T × Ω ↦
      X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) =ᵐ[μ.prod P] ⇑(R N) := by
    have hsubA := AEEqFun.coeFn_sub (Xlp : T × Ω →ₘ[μ.prod P] ℝ)
      (((∑ n ∈ Finset.range N, Zlp n) : Lp ℝ 2 (μ.prod P)) : T × Ω →ₘ[μ.prod P] ℝ)
    filter_upwards [hXcoeff, hsubA,
      Lp.coeFn_finsetSum (Finset.range N) Zlp,
      (Filter.eventually_all_finset (Finset.range N)).mpr
        (fun n _ => hZcoeff n)] with p hXp hsub hsum hZp
    dsimp [R]
    rw [hsub]
    simp only [Pi.sub_apply]
    have hsum' : (∑ n ∈ Finset.range N, Zlp n) p =
        ∑ n ∈ Finset.range N, Zlp n p := by
      simpa [Finset.sum_apply] using hsum
    rw [hsum', hXp]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simpa [Function.uncurry] using (hZp n hn).symm
  have heq (N : ℕ) : eLpNorm (fun q : T × Ω ↦
      X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2 (μ.prod P) =
      eLpNorm (r N : T → Lp ℝ 2 P) 2 μ := by
    calc
      eLpNorm (fun q : T × Ω ↦
          X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2 (μ.prod P)
          = eLpNorm (R N : T × Ω → ℝ) 2 (μ.prod P) := eLpNorm_congr_ae (hfun_eq N)
      _ = ‖R N‖ₑ := (Lp.enorm_def (R N)).symm
      _ = ‖eT (R N)‖ₑ := (eT.enorm_map (R N)).symm
      _ = ‖r N‖ₑ := by rw [hR_eT N]
      _ = eLpNorm (r N : T → Lp ℝ 2 P) 2 μ := Lp.enorm_def (r N)
  refine heLp_r.congr' ?_
  exact Eventually.of_forall fun N => (heq N).symm

/-! ### Existence of the process chaos expansion -/

/-- [kallenberg2021], Corollary 14.27, existence: a process that is a version of a random element of
`L²(ζ, L²(μ))` has a chaos expansion. The kernels can be chosen measurable, and symmetric in their
first `n` variables at every point. -/
theorem exists_hasProcessChaosExpansion {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) :
    ∃ f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ, (∀ n, StronglyMeasurable (f n)) ∧
      (∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))), p (Fin.last n) = Fin.last n → ∀ x, f n (x ∘ p) = f n x) ∧
      HasProcessChaosExpansion hζ X f := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨eT, heT⟩ := SectionIsometry.sections (μ := μ) (ν := P)
  let Xlp : Lp ℝ 2 (μ.prod P) := hX.1.toLp (Function.uncurry X)
  let xSec : Lp (Lp ℝ 2 P) 2 μ := eT Xlp
  have hXsec : ∀ᵐ t ∂μ, (fun ω ↦ X t ω) =ᵐ[P] ⇑(xSec t) := by
    filter_upwards [heT Xlp, Measure.ae_ae_of_ae_prod hX.1.coeFn_toLp] with t ht hcoe
    have h1 : (fun ω ↦ Xlp (t, ω)) =ᵐ[P] (fun ω ↦ X t ω) := by
      filter_upwards [hcoe] with ω hω
      exact hω
    exact h1.symm.trans ht
  have hXmem_ae : ∀ᵐ t ∂μ, MemLp (X t) 2 P := section_memLp_ae hX.1
  have hXmeas_ae : ∀ᵐ t ∂μ, AEStronglyMeasurable[processMeasurableSpace ζ] (X t) P :=
    (ProductFields.joint hζ hX.1).1 hX.2.1
  have hxSec_mem : ∀ᵐ t ∂μ, xSec t ∈ GaussianLp ζ ℝ 2 P := by
    filter_upwards [hXmem_ae, hXmeas_ae, hXsec] with t hmem hmeas hsec
    have hmem_toLp : hmem.toLp (X t) ∈ GaussianLp ζ ℝ 2 P :=
      (memGaussianLp_iff_toLp_mem hmem).mp ⟨hmem, hmeas⟩
    have heq : hmem.toLp (X t) = xSec t := by
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, hsec] with ω h1 h2
      exact h1.trans h2
    rwa [heq] at hmem_toLp
  let f0 : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ := fun n ↦ ⇑(rawKernel hζ n xSec)
  let f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ := fun n ↦ averageInit n (f0 n)
  have hf0_mem (n : ℕ) : MemLp (f0 n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    Lp.memLp (rawKernel hζ n xSec)
  have hf0_symm (n : ℕ) : IsInitSymmetricKernel μ (f0 n) :=
    rawKernel_symm hζ n xSec
  have hf_mem (n : ℕ) : MemLp (f n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    averageInit_memLp (hf0_mem n) (hf0_symm n)
  have hf_sm (n : ℕ) : StronglyMeasurable (f n) :=
    stronglyMeasurable_averageInit (Lp.stronglyMeasurable (rawKernel hζ n xSec))
  have hf_inv (n : ℕ) (p : Equiv.Perm (Fin (n + 1)))
      (hp : p (Fin.last n) = Fin.last n) (x : Fin (n + 1) → T) :
      f n (x ∘ p) = f n x :=
    averageInit_comp_eq (f0 n) hp x
  have hf_symm (n : ℕ) : IsInitSymmetricKernel μ (f n) := by
    intro p hp
    exact Filter.Eventually.of_forall fun x ↦ hf_inv n p hp x
  let Z : ℕ → T → Ω → ℝ := fun n ↦
    (exists_isKernelIntegralProcess hζ (hf0_mem n)).choose
  have hZ0 (n : ℕ) : IsKernelIntegralProcess hζ (f0 n) (Z n) :=
    (exists_isKernelIntegralProcess hζ (hf0_mem n)).choose_spec.1
  have hZ (n : ℕ) : IsKernelIntegralProcess hζ (f n) (Z n) :=
    isKernelIntegralProcess_of_ae_eq hζ (hf0_mem n) (hf_mem n)
      (averageInit_ae_eq_of_symm (hf0_symm n)).symm (hZ0 n)
  let Zlp : ℕ → Lp ℝ 2 (μ.prod P) := fun n ↦
    (hZ0 n).2.1.toLp (Function.uncurry (Z n))
  have hZcoeff (n : ℕ) : Zlp n =ᵐ[μ.prod P] Function.uncurry (Z n) :=
    (hZ0 n).2.1.coeFn_toLp
  have hZlp (n : ℕ) : eT (Zlp n) = (chaosProjection hζ n).compLpL 2 μ xSec :=
    section_isometry_apply_kernelProcess hζ n xSec (hZ0 n) eT heT
  have hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun q : T × Ω ↦
      X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2 (μ.prod P)) atTop (𝓝 0) :=
    tendsto_residual hζ eT hxSec_mem rfl hZlp hX.1.coeFn_toLp hZcoeff
  exact ⟨f, hf_sm, hf_inv, hX.1, hf_symm, Z, hZ, hconv⟩

end Kallenberg.Internal.MalliavinCalculus
