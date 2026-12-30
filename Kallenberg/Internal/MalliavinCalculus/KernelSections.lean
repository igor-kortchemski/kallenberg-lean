/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.WienerChaos.KernelContraction

/-! # Auxiliary results: Last-coordinate isometry and symmetric sections

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`.

The tensor power of order `n + 1` of `L²(μ)` is identified with the space `L²(μ; ·)` of functions
with values in the tensor power of order `n`: the isometry takes the sections of a kernel at its
last variable. A kernel is symmetric in its first `n` variables exactly when almost all these
sections are symmetric. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe w

namespace Kallenberg.Internal.MalliavinCalculus

variable {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]

namespace KernelSections

/-! ### Splitting off the last variable -/

/-- Splitting off the last coordinate preserves the product measures. -/
private theorem measurePreserving_unsnoc (μ : Measure T) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (fun z : Fin (n + 1) → T ↦ (z (Fin.last n), (Fin.init z : Fin n → T)))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
  have hfun : (fun z : Fin (n + 1) → T ↦ (z (Fin.last n), (Fin.init z : Fin n → T))) =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) (Fin.last n) := by
    funext z
    exact Prod.ext rfl (Fin.removeNth_last z).symm
  rw [hfun]
  exact h

/-- Composition with `Fin.snoc`, as an isometry of `L²` spaces. -/
private noncomputable def snocLp (μ : Measure T) [SigmaFinite μ] (n : ℕ) :
    Lp ℝ 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ (fun p : T × (Fin n → T) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → T))
      (WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n)) (by
    intro g
    have hS := WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
    have hR := measurePreserving_unsnoc μ n
    refine ⟨Lp.compMeasurePreserving _ hR g, ?_⟩
    change Lp.compMeasurePreserving _ hS (Lp.compMeasurePreserving _ hR g) = g
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hR g) hS,
      hS.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hR)] with p h1 h2
    rw [h1, Function.comp_apply, h2, Function.comp_apply, Fin.snoc_last, Fin.init_snoc])

private theorem snocLp_toLp {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    snocLp μ n (hf.toLp f) =ᵐ[μ.prod (Measure.pi fun _ : Fin n ↦ μ)]
      fun p ↦ f (Fin.snoc p.2 p.1) :=
  (hf.comp_measurePreserving
    (WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n)).coeFn_toLp

/-- Pointwise application of an isometry, as an isometry of `L²` spaces of vector functions. -/
private noncomputable def pointwise {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure T) (L : E ≃ₗᵢ[ℝ] F) :
    Lp E 2 μ ≃ₗᵢ[ℝ] Lp F 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (L.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).toLinearMap
      norm_map' := fun f ↦ by
        have h : ∀ᵐ t ∂μ, ‖L.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ f t‖ = ‖f t‖ := by
          filter_upwards [L.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) f]
            with t ht
          exact (congrArg norm ht).trans (L.norm_map (f t))
        exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ ht ↦ ht.le))
          (Lp.norm_le_norm_of_ae_le (h.mono fun _ ht ↦ ht.ge)) } (by
    intro g
    refine ⟨L.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ g, ?_⟩
    apply Lp.ext
    filter_upwards [L.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
        (L.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ g),
      L.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) g] with t h1 h2
    refine h1.trans ?_
    rw [h2]
    exact L.apply_symm_apply (g t))

omit [SigmaFinite μ] in
private theorem pointwise_coeFn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    ∀ᵐ t ∂μ, pointwise μ L f t = L (f t) :=
  L.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) f

private theorem tensorOfKernel_const_mul {n : ℕ} {f : (Fin n → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) (c : ℝ) :
    tensorOfKernel μ (fun x ↦ c * f x) = c • tensorOfKernel μ f := by
  apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).injective
  rw [map_smul, KernelPermutation.equiv_tensorOfKernel hf,
    KernelPermutation.equiv_tensorOfKernel (hf.const_mul c)]
  rfl

/-- The tensor power of order `n + 1` of `L²(μ)` is isometric to the space of square integrable
functions with values in the tensor power of order `n`. The isometry sends the tensor of a kernel to
the tensors of its sections at the last variable, which are square integrable for almost every value
of this variable. It sends `g ⊗ h` to `t ↦ h t • g`. -/
theorem split (μ : Measure T) [SigmaFinite μ] (n : ℕ) :
    ∃ e : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ] Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ,
      (∀ f : (Fin (n + 1) → T) → ℝ, MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) →
        ∀ᵐ t ∂μ, MemLp (fun x : Fin n → T ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
          e (tensorOfKernel μ f) t = tensorOfKernel μ (fun x : Fin n → T ↦ f (Fin.snoc x t))) ∧
      (∀ (g : HilbertTensorPower (Lp ℝ 2 μ) n) (h : Lp ℝ 2 μ),
        e (tensorRight n h g) =ᵐ[μ] fun t ↦ h t • g) := by
  obtain ⟨V, hV⟩ := SectionIsometry.sections μ (Measure.pi fun _ : Fin n ↦ μ)
  let e : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ] Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ :=
    (((hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1)).trans (snocLp μ n)).trans V).trans
      (pointwise μ (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).symm)
  have he : ∀ f : (Fin (n + 1) → T) → ℝ, MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) →
      ∀ᵐ t ∂μ, MemLp (fun x : Fin n → T ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
        e (tensorOfKernel μ f) t = tensorOfKernel μ (fun x : Fin n → T ↦ f (Fin.snoc x t)) := by
    intro f hf
    have heq : e (tensorOfKernel μ f) =
        pointwise μ (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).symm
          (V (snocLp μ n (hf.toLp f))) := by
      rw [← KernelPermutation.equiv_tensorOfKernel hf]
      rfl
    rw [heq]
    filter_upwards [pointwise_coeFn (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).symm
        (V (snocLp μ n (hf.toLp f))), hV (snocLp μ n (hf.toLp f)),
      Measure.ae_ae_of_ae_prod (snocLp_toLp hf)] with t h1 h2 h3
    have h4 : V (snocLp μ n (hf.toLp f)) t =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
        fun x ↦ f (Fin.snoc x t) := h2.symm.trans h3
    have hmem : MemLp (fun x : Fin n → T ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
      (memLp_congr_ae h4).mp (Lp.memLp _)
    refine ⟨hmem, ?_⟩
    rw [h1, LinearIsometryEquiv.symm_apply_eq, KernelPermutation.equiv_tensorOfKernel hmem]
    exact Lp.ext (h4.trans hmem.coeFn_toLp.symm)
  refine ⟨e, he, fun g h ↦ ?_⟩
  let M : HilbertTensorPower (Lp ℝ 2 μ) n →L[ℝ] Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip.compLpL₂ 2 μ).flip h
  have hM (g : HilbertTensorPower (Lp ℝ 2 μ) n) : M g =ᵐ[μ] fun t ↦ h t • g :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip g).coeFn_compLp h
  suffices hg : e (tensorRight n h g) = M g by
    rw [hg]
    exact hM g
  apply Kallenberg.Internal.WienerChaos.PureSpan.induction
    (C := fun g ↦ e (tensorRight n h g) = M g) ?_ ?_ ?_ ?_ ?_ g
  · exact isClosed_eq (e.continuous.comp (tensorRight n h).continuous) M.continuous
  · intro k
    apply Lp.ext
    have hmem := KernelPermutation.product_mem (μ := μ) (Fin.snoc k h : Fin (n + 1) → Lp ℝ 2 μ)
    rw [← InnerProductSpace.pureTensor_snoc, ← KernelPermutation.product]
    filter_upwards [he _ hmem, hM (pureTensor k)] with t h1 h2
    rw [h1.2, h2, ← KernelPermutation.product k,
      ← tensorOfKernel_const_mul (KernelPermutation.product_mem k)]
    congr 1
    funext x
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_comm _ _
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro c x hx
    simp only [map_smul, hx]

/-! ### Symmetry in the first variables -/

omit [MeasurableSpace T] in
/-- A permutation that fixes the last index permutes the first `n` variables and keeps the last one.
-/
theorem restrict {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n) :
    ∃ q : Equiv.Perm (Fin n), ∀ (x : Fin n → T) (t : T),
      (Fin.snoc x t : Fin (n + 1) → T) ∘ p = Fin.snoc (x ∘ q) t := by
  have hne (i : Fin n) : p i.castSucc ≠ Fin.last n := fun h ↦
    i.castSucc_ne_last (p.injective (h.trans hp.symm))
  have hinj : Function.Injective fun i : Fin n ↦ (p i.castSucc).castPred (hne i) := by
    intro i j hij
    exact Fin.castSucc_injective n (p.injective (Fin.castPred_inj.mp hij))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun x t ↦ ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Function.comp_apply, hp, Fin.snoc_last, Fin.snoc_last]
  · rw [Function.comp_apply, Fin.snoc_castSucc, Function.comp_apply, Equiv.ofBijective_apply,
      ← Fin.snoc_castSucc (α := fun _ ↦ T) t x, Fin.castSucc_castPred]

omit [MeasurableSpace T] in
/-- Every permutation of the first `n` indices extends to a permutation that fixes the last index.
-/
private theorem extend {n : ℕ} (q : Equiv.Perm (Fin n)) :
    ∃ p : Equiv.Perm (Fin (n + 1)), p (Fin.last n) = Fin.last n ∧
      ∀ (x : Fin n → T) (t : T), (Fin.snoc x t : Fin (n + 1) → T) ∘ p = Fin.snoc (x ∘ q) t := by
  let p : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.lastCases (Fin.last n) fun i ↦ (q i).castSucc
      invFun := Fin.lastCases (Fin.last n) fun i ↦ (q.symm i).castSucc
      left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp }
  have hlast : p (Fin.last n) = Fin.last n := by simp [p]
  have hcast (i : Fin n) : p i.castSucc = (q i).castSucc := by simp [p]
  refine ⟨p, hlast, fun x t ↦ ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Function.comp_apply, hlast, Fin.snoc_last, Fin.snoc_last]
  · rw [Function.comp_apply, hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]

omit [SigmaFinite μ] in
/-- Two almost everywhere measurable functions with almost everywhere equal sections are almost
everywhere equal. -/
private theorem ae_eq_of_sections {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {F G : T × S → ℝ} (hF : AEStronglyMeasurable F (μ.prod ν)) (hG : AEStronglyMeasurable G (μ.prod ν))
    (h : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, F (t, x) = G (t, x)) : F =ᵐ[μ.prod ν] G := by
  have hmk : hF.mk F =ᵐ[μ.prod ν] hG.mk G := by
    refine (Measure.ae_prod_iff_ae_ae (hF.stronglyMeasurable_mk.measurableSet_eq_fun
      hG.stronglyMeasurable_mk)).mpr ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod hF.ae_eq_mk, Measure.ae_ae_of_ae_prod hG.ae_eq_mk]
      with t h1 h2 h3
    filter_upwards [h1, h2, h3] with x k1 k2 k3
    rw [← k2, ← k3, k1]
  exact hF.ae_eq_mk.trans (hmk.trans hG.ae_eq_mk.symm)

/-- A square integrable kernel of order `n + 1` is symmetric in its first `n` variables exactly when
its sections at almost every value of the last variable are symmetric. -/
theorem symmetry {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    IsInitSymmetricKernel μ f ↔
      ∀ᵐ t ∂μ, IsSymmetricKernel μ (fun x : Fin n → T ↦ f (Fin.snoc x t)) := by
  have hS := WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
  constructor
  · intro h
    refine ae_all_iff.mpr fun q ↦ ?_
    obtain ⟨p, hp, hpq⟩ := extend (T := T) q
    filter_upwards [Measure.ae_ae_of_ae_prod (hS.quasiMeasurePreserving.ae (h p hp))] with t ht
    filter_upwards [ht] with x hx
    rw [← hpq]
    exact hx
  · intro h p hp
    obtain ⟨q, hq⟩ := restrict (T := T) p hp
    have hprod := ae_eq_of_sections (μ := μ)
      (((KernelPermutation.perm hf p).1.comp_measurePreserving hS).aestronglyMeasurable)
      ((hf.comp_measurePreserving hS).aestronglyMeasurable) (by
        filter_upwards [h] with t ht
        filter_upwards [ht q] with x hx
        simp only [Function.comp_apply]
        rw [hq]
        exact hx)
    filter_upwards [(measurePreserving_unsnoc μ n).quasiMeasurePreserving.ae hprod] with z hz
    simpa only [Function.comp_apply, Fin.snoc_init_self] using hz

end KernelSections

end Kallenberg.Internal.MalliavinCalculus
