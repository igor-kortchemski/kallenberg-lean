/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.Internal.MalliavinCalculus.KernelSections
import all Kallenberg.Internal.MalliavinCalculus.KernelSections -- private `ae_eq_of_sections`
public import Kallenberg.MalliavinCalculus.ProcessGraphs
import Kallenberg.Internal.MalliavinCalculus.ProductFields
import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Realization and contraction of parameter integrals

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-! ### Separated products -/

omit [SigmaFinite μ] in
/-- The separated product of two square integrable functions is square integrable on the product
measure. -/
private theorem memLp_separatedProduct (h : Lp ℝ 2 μ) (b : Lp ℝ 2 P) :
    MemLp (fun q : T × Ω ↦ h q.1 * b q.2) 2 (μ.prod P) := by
  have hasm : AEStronglyMeasurable (fun q : T × Ω ↦ h q.1 * b q.2) (μ.prod P) :=
    (Lp.aestronglyMeasurable h).comp_fst.mul (Lp.aestronglyMeasurable b).comp_snd
  rw [memLp_two_iff_integrable_sq hasm]
  have h1 : Integrable (fun t : T ↦ h t ^ 2) μ := (Lp.memLp h).integrable_sq
  have h2 : Integrable (fun ω : Ω ↦ b ω ^ 2) P := (Lp.memLp b).integrable_sq
  have hprod : Integrable (fun q : T × Ω ↦ h q.1 ^ 2 * b q.2 ^ 2) (μ.prod P) :=
    h1.mul_prod h2
  exact hprod.congr (Eventually.of_forall fun q ↦ by ring)

omit [SigmaFinite μ] in
/-- The class in `L²(μ ⊗ P)` of `(t, ω) ↦ h t * b ω`. -/
private noncomputable def separatedProduct (h : Lp ℝ 2 μ) (b : Lp ℝ 2 P) :
    Lp ℝ 2 (μ.prod P) :=
  (memLp_separatedProduct h b).toLp (fun q : T × Ω ↦ h q.1 * b q.2)

omit [SigmaFinite μ] in
private theorem separatedProduct_coeFn (h : Lp ℝ 2 μ) (b : Lp ℝ 2 P) :
    separatedProduct h b =ᵐ[μ.prod P] fun q : T × Ω ↦ h q.1 * b q.2 :=
  (memLp_separatedProduct h b).coeFn_toLp

/-! ### The integral operator -/

/-- The bounded operator sending a tensor of order `n + 1` to the jointly square integrable process
of canonical multiple integrals of its sections, together with its basic properties. -/
theorem SectionIntegrals.operator (hζ : IsIsonormal ζ P) (n : ℕ) :
    ∃ A : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) →L[ℝ] Lp ℝ 2 (μ.prod P),
      (∀ {f : (Fin (n + 1) → T) → ℝ}, MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) →
        IsKernelIntegralProcess hζ f (fun t ω ↦ A (tensorOfKernel μ f) (t, ω))) ∧
      (∀ (h : Lp ℝ 2 μ) (g : HilbertTensorPower (Lp ℝ 2 μ) n),
        A (tensorRight n h g) =ᵐ[μ.prod P]
          fun q ↦ h q.1 * hζ.multipleWienerItoIntegral n g q.2) ∧
      (∀ {f : (Fin (n + 1) → T) → ℝ} {Z' : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ},
        MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) → IsKernelIntegralProcess hζ f Z' →
        IsLpProcessVersion ζ P Z' Y → ∀ h : Lp ℝ 2 μ,
          (fun ω ↦ inner ℝ (Y ω) h) =ᵐ[P]
            fun ω ↦ hζ.multipleWienerItoIntegral n (tensorContract n h (tensorOfKernel μ f)) ω) := by
  let hp : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨e, he, he_right⟩ := KernelSections.split (μ := μ) n
  obtain ⟨V, hV⟩ := SectionIsometry.sections μ P
  let L : HilbertTensorPower (Lp ℝ 2 μ) n →L[ℝ] Lp ℝ 2 P :=
    hζ.multipleWienerItoIntegral n
  let A : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) →L[ℝ] Lp ℝ 2 (μ.prod P) :=
    (V.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (L.compLpL 2 μ)).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap
  have hfirst : ∀ {f : (Fin (n + 1) → T) → ℝ},
      MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) →
      IsKernelIntegralProcess hζ f (fun t ω ↦ A (tensorOfKernel μ f) (t, ω)) := by
    intro f hf
    let F : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) := tensorOfKernel μ f
    let W : Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ := e F
    let G : Lp (Lp ℝ 2 P) 2 μ := L.compLpL 2 μ W
    let B : Lp ℝ 2 (μ.prod P) := V.symm G
    let Z : T → Ω → ℝ := fun t ω ↦ A F (t, ω)
    have hAF : A F = B := rfl
    have hVG : V (A F) = G := by
      rw [hAF]
      exact V.apply_symm_apply G
    have hsecB : ∀ᵐ t ∂μ, (fun ω ↦ Z t ω) =ᵐ[P] ⇑(G t) := by
      filter_upwards [hV (A F)] with t ht
      rw [hVG] at ht
      exact ht
    have hmem : MemLp (Function.uncurry Z) 2 (μ.prod P) := by
      have hZfun : Function.uncurry Z = ⇑(A F) := by
        funext p
        rcases p with ⟨t, ω⟩
        rfl
      rw [hZfun]
      exact Lp.memLp (A F)
    have hsmall : ∀ᵐ t ∂μ, AEStronglyMeasurable[processMeasurableSpace ζ] (Z t) P := by
      filter_upwards [hsecB, L.coeFn_compLpL (p := 2) W] with t h1 h2
      have h3 : AEStronglyMeasurable[processMeasurableSpace ζ] ((L (W t) : Lp ℝ 2 P) : Ω → ℝ) P :=
        mem_lpMeas_iff_aestronglyMeasurable.mp
          (hζ.multipleWienerItoIntegral_mem_lpMeas n (W t))
      have hGt : G t = L (W t) := h2
      have h4 : AEStronglyMeasurable[processMeasurableSpace ζ] ((G t : Lp ℝ 2 P) : Ω → ℝ) P := by
        rw [hGt]
        exact h3
      exact h4.congr h1.symm
    have hjoint : AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (Function.uncurry Z) (μ.prod P) :=
      (ProductFields.joint hζ hmem).mpr hsmall
    have hval : ∀ᵐ t ∂μ, Z t =ᵐ[P]
        hζ.kernelIntegral fun x : Fin n → T ↦ f (Fin.snoc x t) := by
      filter_upwards [hsecB, L.coeFn_compLpL (p := 2) W, he f hf] with t h1 h2 h3
      have hGt : G t = L (W t) := h2
      have hKt : G t = hζ.kernelIntegral (fun x : Fin n → T ↦ f (Fin.snoc x t)) := by
        rw [hGt, h3.2]
        rfl
      have hcoe : ⇑(G t) =ᵐ[P]
          ⇑(hζ.kernelIntegral fun x : Fin n → T ↦ f (Fin.snoc x t)) := by
        rw [hKt]
      exact h1.trans hcoe
    exact ⟨hf, hmem, hjoint, hval⟩
  have hright : ∀ (h : Lp ℝ 2 μ) (g : HilbertTensorPower (Lp ℝ 2 μ) n),
      A (tensorRight n h g) =ᵐ[μ.prod P]
        fun q ↦ h q.1 * hζ.multipleWienerItoIntegral n g q.2 := by
    intro h g
    let b : Lp ℝ 2 P := hζ.multipleWienerItoIntegral n g
    let W : Lp (HilbertTensorPower (Lp ℝ 2 μ) n) 2 μ := e (tensorRight n h g)
    let G : Lp (Lp ℝ 2 P) 2 μ := L.compLpL 2 μ W
    have hVG : V (separatedProduct h b) = G := by
      apply Lp.ext
      filter_upwards [hV (separatedProduct h b), L.coeFn_compLpL (p := 2) W,
        he_right g h, Measure.ae_ae_of_ae_prod (separatedProduct_coeFn h b)] with t h1 h2 h3 h4
      apply Lp.ext
      filter_upwards [h1, h4, Lp.coeFn_smul (h t) b] with ω k1 k2 k3
      have hG : G t = h t • b := by
        rw [h2, h3, map_smul]
      have hsmul : (h t • b) ω = h t * b ω := by
        simpa [Pi.smul_apply, smul_eq_mul] using k3
      rw [hG, hsmul, ← k1, k2]
    have hAeq : A (tensorRight n h g) = separatedProduct h b := by
      change V.symm G = separatedProduct h b
      rw [← hVG, V.symm_apply_apply]
    rw [hAeq]
    exact separatedProduct_coeFn h b
  have hthird : ∀ {f : (Fin (n + 1) → T) → ℝ} {Z' : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ},
      MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) → IsKernelIntegralProcess hζ f Z' →
      IsLpProcessVersion ζ P Z' Y → ∀ h : Lp ℝ 2 μ,
        (fun ω ↦ inner ℝ (Y ω) h) =ᵐ[P]
          fun ω ↦ hζ.multipleWienerItoIntegral n (tensorContract n h (tensorOfKernel μ f)) ω := by
    intro f Z' Y hf hZ' hY h
    let F : HilbertTensorPower (Lp ℝ 2 μ) (n + 1) := tensorOfKernel μ f
    let Z : T → Ω → ℝ := fun t ω ↦ A F (t, ω)
    have hZ : IsKernelIntegralProcess hζ f Z := hfirst hf
    have hjoint_eq : Function.uncurry Z' =ᵐ[μ.prod P] Function.uncurry Z := by
      refine KernelSections.ae_eq_of_sections
        hZ'.2.1.aestronglyMeasurable hZ.2.1.aestronglyMeasurable ?_
      filter_upwards [hZ'.2.2.2, hZ.2.2.2] with t h1 h2
      exact h1.trans h2.symm
    have hZ_ae : ∀ᵐ ω ∂P, (fun t ↦ Z' t ω) =ᵐ[μ] (fun t ↦ Z t ω) := by
      have hswap : MeasurePreserving Prod.swap (P.prod μ) (μ.prod P) :=
        Measure.measurePreserving_swap (μ := P) (ν := μ)
      have h' : ∀ᵐ q ∂(P.prod μ),
          Function.uncurry Z' (q.2, q.1) = Function.uncurry Z (q.2, q.1) :=
        hswap.quasiMeasurePreserving.ae hjoint_eq
      filter_upwards [Measure.ae_ae_of_ae_prod h'] with ω hω
      filter_upwards [hω] with t ht
      exact ht
    let Lfun : Ω → ℝ := fun ω ↦ ∫ t, h t * Z t ω ∂μ
    have hZ_int : ∀ᵐ ω ∂P, (∫ t, h t * Z' t ω ∂μ) = Lfun ω := by
      filter_upwards [hZ_ae] with ω hω
      apply integral_congr_ae
      filter_upwards [hω] with t ht
      rw [ht]
    have hLfun_ae : Lfun =ᵐ[P] (fun ω ↦ inner ℝ (Y ω) h) := by
      filter_upwards [hZ_int, hY.2.2.2 h] with ω h1 h2
      rw [← h1, h2]
    have hY_mem : MemLp (fun ω ↦ inner ℝ (Y ω) h) 2 P := hY.2.2.1.1.inner_const h
    have hLfun_mem : MemLp Lfun 2 P := hY_mem.ae_eq hLfun_ae.symm
    let Llp : Lp ℝ 2 P := hLfun_mem.toLp Lfun
    let Rlp : Lp ℝ 2 P :=
      hζ.multipleWienerItoIntegral n (tensorContract n h (tensorOfKernel μ f))
    have hLlp_eq_Rlp : Llp = Rlp := by
      apply ext_inner_right ℝ
      intro b
      have hpair : ∀ F' : HilbertTensorPower (Lp ℝ 2 μ) (n + 1),
          inner ℝ (A F') (separatedProduct h b) =
            inner ℝ (hζ.multipleWienerItoIntegral n (tensorContract n h F')) b := by
        intro F'
        refine Kallenberg.Internal.WienerChaos.PureSpan.induction
          (C := fun F' ↦ inner ℝ (A F') (separatedProduct h b) =
            inner ℝ (hζ.multipleWienerItoIntegral n (tensorContract n h F')) b)
          ?_ ?_ ?_ ?_ ?_ F'
        · exact isClosed_eq
            (A.continuous.inner continuous_const)
            ((L.continuous.comp (tensorContract n h).continuous).inner continuous_const)
        · intro k
          let k' : Fin n → Lp ℝ 2 μ := Fin.init k
          let last : Lp ℝ 2 μ := k (Fin.last n)
          let b0 : Lp ℝ 2 P := hζ.multipleWienerItoIntegral n (pureTensor k')
          have hk_snoc : k = Fin.snoc k' last := (Fin.snoc_init_self k).symm
          have hk_eq : pureTensor k = tensorRight n last (pureTensor k') := by
            rw [hk_snoc, InnerProductSpace.pureTensor_snoc]
          have hAeq : A (tensorRight n last (pureTensor k')) =ᵐ[μ.prod P]
              fun q : T × Ω ↦ last q.1 * b0 q.2 := hright last (pureTensor k')
          have hL : inner ℝ (A (tensorRight n last (pureTensor k'))) (separatedProduct h b) =
              inner ℝ last h * inner ℝ b0 b := by
            calc
              inner ℝ (A (tensorRight n last (pureTensor k'))) (separatedProduct h b)
                  = ∫ q : T × Ω,
                      (A (tensorRight n last (pureTensor k')) q) * (separatedProduct h b q)
                        ∂(μ.prod P) := by
                    rw [L2.inner_def]
                    simp_rw [Real.inner_apply]
              _ = ∫ q : T × Ω, (last q.1 * b0 q.2) * (h q.1 * b q.2) ∂(μ.prod P) := by
                    apply integral_congr_ae
                    filter_upwards [hAeq, separatedProduct_coeFn h b] with q h1 h2
                    rw [h1, h2]
              _ = ∫ q : T × Ω, (last q.1 * h q.1) * (b0 q.2 * b q.2) ∂(μ.prod P) := by
                    apply integral_congr_ae
                    filter_upwards with q
                    ring
              _ = (∫ t, last t * h t ∂μ) * (∫ ω, b0 ω * b ω ∂P) :=
                    integral_prod_mul (fun t : T ↦ last t * h t) (fun ω : Ω ↦ b0 ω * b ω)
              _ = inner ℝ last h * inner ℝ b0 b := by
                    rw [L2.inner_def, L2.inner_def]
                    simp_rw [Real.inner_apply]
          have hT : tensorContract n h (pureTensor k) = inner ℝ last h • pureTensor k' := by
            rw [hk_snoc]
            exact InnerProductSpace.tensorContract_pureTensor k' h last
          calc
            inner ℝ (A (pureTensor k)) (separatedProduct h b)
                = inner ℝ (A (tensorRight n last (pureTensor k'))) (separatedProduct h b) := by
                    rw [hk_eq]
            _ = inner ℝ last h * inner ℝ b0 b := hL
            _ = inner ℝ (hζ.multipleWienerItoIntegral n (inner ℝ last h • pureTensor k')) b := by
                    rw [map_smul, real_inner_smul_left]
            _ = inner ℝ (hζ.multipleWienerItoIntegral n (tensorContract n h (pureTensor k))) b := by
                    rw [hT]
        · simp
        · intro x y hx hy
          simp only [map_add, inner_add_left, hx, hy]
        · intro c x hx
          simp only [map_smul, real_inner_smul_left, hx]
      have hprod_eq : inner ℝ (A F) (separatedProduct h b) =
          ∫ ω, Lfun ω * b ω ∂P := by
        have hint : Integrable
            (fun q : T × Ω ↦ (A F q) * (separatedProduct h b q)) (μ.prod P) :=
          MemLp.integrable_mul (Lp.memLp (A F)) (Lp.memLp (separatedProduct h b))
        have hint' : Integrable (fun q : T × Ω ↦ (A F q) * (h q.1 * b q.2)) (μ.prod P) := by
          refine hint.congr ?_
          filter_upwards [separatedProduct_coeFn h b] with q hq
          rw [hq]
        calc
          inner ℝ (A F) (separatedProduct h b)
              = ∫ q : T × Ω, (A F q) * (separatedProduct h b q) ∂(μ.prod P) := by
                  rw [L2.inner_def]
                  simp_rw [Real.inner_apply]
          _ = ∫ q : T × Ω, (A F q) * (h q.1 * b q.2) ∂(μ.prod P) := by
                  apply integral_congr_ae
                  filter_upwards [separatedProduct_coeFn h b] with q hq
                  rw [hq]
          _ = ∫ ω, ∫ t, (A F (t, ω)) * (h t * b ω) ∂μ ∂P := by
                  exact integral_prod_symm _ hint'
          _ = ∫ ω, (∫ t, (A F (t, ω)) * h t ∂μ) * b ω ∂P := by
                  apply integral_congr_ae
                  filter_upwards with ω
                  rw [← integral_mul_const (b ω) (fun t ↦ (A F (t, ω)) * h t)]
                  apply integral_congr_ae
                  filter_upwards with t
                  ring
          _ = ∫ ω, Lfun ω * b ω ∂P := by
                  apply integral_congr_ae
                  filter_upwards with ω
                  congr 1
                  simp only [Lfun, Z]
                  apply integral_congr_ae
                  filter_upwards with t
                  ring
      have hleft : inner ℝ Llp b = inner ℝ (A F) (separatedProduct h b) := by
        rw [hprod_eq]
        rw [L2.inner_def]
        simp only [Real.inner_apply]
        apply integral_congr_ae
        filter_upwards [hLfun_mem.coeFn_toLp] with ω hω
        rw [hω]
      have hright' : inner ℝ (A F) (separatedProduct h b) = inner ℝ Rlp b := by
        have := hpair (tensorOfKernel μ f)
        simpa [Rlp] using this
      rw [hleft, hright']
    have hLfun_eq_R : Lfun =ᵐ[P]
        fun ω ↦ hζ.multipleWienerItoIntegral n (tensorContract n h (tensorOfKernel μ f)) ω := by
      refine hLfun_mem.coeFn_toLp.symm.trans ?_
      have hcoe : ⇑Llp =ᵐ[P] ⇑Rlp := by rw [hLlp_eq_Rlp]
      exact hcoe
    exact hLfun_ae.symm.trans hLfun_eq_R
  exact ⟨A, hfirst, hright, hthird⟩

/-- Every kernel in `L²(μⁿ⁺¹)` has a process of integrals of its sections, and this process is
unique up to a null set of `μ ⊗ P`. It is a version of a random element of `L²(μ)`. -/
theorem exists_isKernelIntegralProcess (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∃ Z : T → Ω → ℝ, IsKernelIntegralProcess hζ f Z ∧ (∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P Z Y) ∧
      ∀ Z' : T → Ω → ℝ, IsKernelIntegralProcess hζ f Z' →
        Function.uncurry Z' =ᵐ[μ.prod P] Function.uncurry Z := by
  let hp : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨A, hA⟩ := SectionIntegrals.operator (μ := μ) (ζ := ζ) (P := P) hζ n
  let Z : T → Ω → ℝ := fun t ω ↦ A (tensorOfKernel μ f) (t, ω)
  have hZ : IsKernelIntegralProcess hζ f Z := hA.1 hf
  refine ⟨Z, hZ, ?_, ?_⟩
  · have hsmall := (ProductFields.joint hζ hZ.2.1).1 hZ.2.2.1
    exact ProductFields.bundle hζ hZ.2.1 hsmall
  · intro Z' hZ'
    refine KernelSections.ae_eq_of_sections
      hZ'.2.1.aestronglyMeasurable hZ.2.1.aestronglyMeasurable ?_
    filter_upwards [hZ'.2.2.2, hZ.2.2.2] with t h1 h2
    exact h1.trans h2.symm

end

end Kallenberg.Internal.MalliavinCalculus
