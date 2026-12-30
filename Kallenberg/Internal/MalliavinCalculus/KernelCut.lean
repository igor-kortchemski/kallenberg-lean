/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.Internal.MalliavinCalculus.WickCut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Auxiliary results: Continuous cutoff and projection of the series

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ChaosConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

namespace KernelCut

section Indicator

variable {α : Type*} [MeasurableSpace α]

/-- Multiplication of a class in `L²` by the indicator of a null measurable set, as a linear map. -/
private noncomputable def indicatorLinearMap {ν : Measure α} {D : Set α} (hD : NullMeasurableSet D ν) :
    Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν where
  toFun u := ((Lp.memLp u).indicator hD).toLp (D.indicator (u : α → ℝ))
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).indicator hD),
      MemLp.coeFn_toLp ((Lp.memLp u).indicator hD),
      MemLp.coeFn_toLp ((Lp.memLp v).indicator hD),
      Lp.coeFn_add u v,
      Lp.coeFn_add (((Lp.memLp u).indicator hD).toLp (D.indicator (u : α → ℝ)))
        (((Lp.memLp v).indicator hD).toLp (D.indicator (v : α → ℝ)))]
      with x huv hu hv hadd hsum
    rw [huv, hsum, Pi.add_apply, hu, hv]
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD, Set.indicator_of_mem hxD]
      simpa using hadd
    · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD]
      simp
  map_smul' c u := by
    let w : Lp ℝ 2 ν := ((Lp.memLp u).indicator hD).toLp (D.indicator (u : α → ℝ))
    change (((Lp.memLp (c • u)).indicator hD).toLp
      (D.indicator ((c • u : Lp ℝ 2 ν) : α → ℝ))) = c • w
    apply Lp.ext
    have h1 : ((((Lp.memLp (c • u)).indicator hD).toLp
        (D.indicator ((c • u : Lp ℝ 2 ν) : α → ℝ)) : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
        D.indicator ((c • u : Lp ℝ 2 ν) : α → ℝ) :=
      MemLp.coeFn_toLp ((Lp.memLp (c • u)).indicator hD)
    have h2 : ((c • w : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] c • (w : α → ℝ) :=
      Lp.coeFn_smul c w
    have h3 : (w : α → ℝ) =ᵐ[ν] D.indicator (u : α → ℝ) :=
      MemLp.coeFn_toLp ((Lp.memLp u).indicator hD)
    have h4 : ((c • u : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] c • (u : α → ℝ) :=
      Lp.coeFn_smul c u
    filter_upwards [h1, h2, h3, h4] with x h1x h2x h3x h4x
    rw [h1x, h2x, Pi.smul_apply, h3x]
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD, h4x, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD, smul_zero]

/-- The linear map `indicatorLinearMap` is bounded by `1`. -/
private lemma indicatorLinearMap_norm_le {ν : Measure α} {D : Set α} (hD : NullMeasurableSet D ν)
    (u : Lp ℝ 2 ν) : ‖indicatorLinearMap hD u‖ ≤ 1 * ‖u‖ := by
  change ‖((Lp.memLp u).indicator hD).toLp (D.indicator (u : α → ℝ))‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le (u : α → ℝ) hD)

/-- Multiplication by the indicator of a measurable set, as a continuous linear map on `L²`. -/
private noncomputable def indicatorLpCLM {ν : Measure α} {D : Set α} (hD : MeasurableSet D) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (indicatorLinearMap hD.nullMeasurableSet).mkContinuous 1
    (indicatorLinearMap_norm_le hD.nullMeasurableSet)

end Indicator

variable {Ω : Type u} {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
  {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 μ → Ω → ℝ}

/-- The continuous linear map on `L²(μⁿ)` given by multiplication by the indicator of `Aⁿ`. -/
private noncomputable def boxIndicatorCLM {n : ℕ} {A : Set T} (hA : MeasurableSet A) :
    Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ μ) →L[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  indicatorLpCLM (MeasurableSet.univ_pi fun _ : Fin n ↦ hA)

/-- On pure tensors, restricting each factor to `A` agrees with restricting the product kernel to
`Aⁿ`. -/
private lemma boxIndicatorCLM_pureTensor {n : ℕ} {A : Set T} (hA : MeasurableSet A)
    (u : Fin n → Lp ℝ 2 μ) :
    boxIndicatorCLM (μ := μ) (n := n) hA
        (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (pureTensor u)) =
      hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
        (pureTensor fun i ↦ ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).toLp
          (A.indicator (u i))) := by
  classical
  let ν : Measure (Fin n → T) := Measure.pi fun _ : Fin n ↦ μ
  let D : Set (Fin n → T) := Set.univ.pi fun _ : Fin n ↦ A
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
  let v : Fin n → Lp ℝ 2 μ := fun i ↦
    ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).toLp (A.indicator (u i))
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ : Fin n ↦ hA
  apply Lp.ext
  have hleft : (boxIndicatorCLM (μ := μ) (n := n) hA (e (pureTensor u)) : (Fin n → T) → ℝ) =ᵐ[ν]
      D.indicator (fun x : Fin n → T ↦ ∏ i, u i (x i)) := by
    have h1 : (boxIndicatorCLM (μ := μ) (n := n) hA (e (pureTensor u)) : (Fin n → T) → ℝ) =ᵐ[ν]
        D.indicator (e (pureTensor u) : (Fin n → T) → ℝ) := by
      change (((Lp.memLp (e (pureTensor u))).indicator hD.nullMeasurableSet).toLp
        (D.indicator (e (pureTensor u) : (Fin n → T) → ℝ))) =ᵐ[ν] _
      exact MemLp.coeFn_toLp _
    have h2 : (e (pureTensor u) : (Fin n → T) → ℝ) =ᵐ[ν] fun x ↦ ∏ i, u i (x i) :=
      hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := μ) n u
    filter_upwards [h1, h2] with x h1x h2x
    rw [h1x]
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD, h2x]
    · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD]
  have hright : (e (pureTensor v) : (Fin n → T) → ℝ) =ᵐ[ν] fun x ↦ ∏ i, v i (x i) :=
    hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := μ) n v
  have hv_ae (i : Fin n) : (fun x : Fin n → T ↦ v i (x i)) =ᵐ[ν]
      (fun x : Fin n → T ↦ A.indicator (u i) (x i)) := by
    have hrepr : v i =ᵐ[μ] A.indicator (u i) :=
      ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).coeFn_toLp
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ) i).ae_eq_comp hrepr
  have hall : ∀ᵐ x ∂ν, ∀ i, v i (x i) = A.indicator (u i) (x i) :=
    Filter.eventually_all.mpr hv_ae
  filter_upwards [hleft, hright, hall] with x hlx hrx hx
  rw [hlx, hrx]
  rw [show (∏ i, v i (x i)) = ∏ i, A.indicator (u i) (x i) from
    Finset.prod_congr rfl fun i _ ↦ hx i]
  by_cases hxD : x ∈ D
  · rw [Set.indicator_of_mem hxD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hxD i)]
  · rw [Set.indicator_of_notMem hxD]
    have hnot : ∃ i : Fin n, x i ∉ A := by
      by_contra h
      push Not at h
      exact hxD (Set.mem_univ_pi.mpr h)
    obtain ⟨i, hi⟩ := hnot
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (u i))).symm

/-- The conditional expectation of a multiple integral on a tensor is the multiple integral of the
tensor cut off by `Aⁿ`. -/
private theorem condExpL2_multipleWienerItoIntegral_eq
    (hζ : IsIsonormal ζ P) {A : Set T} (hA : MeasurableSet A)
    (hle : supportedGaussianMeasurableSpace μ ζ A ≤ m) (n : ℕ)
    (t : HilbertTensorPower (Lp ℝ 2 μ) n) :
    (condExpL2 ℝ ℝ hle (hζ.multipleWienerItoIntegral n t) : Lp ℝ 2 P) =
      hζ.multipleWienerItoIntegral n
        ((hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n).symm
          (boxIndicatorCLM (μ := μ) (n := n) hA
            (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t))) := by
  classical
  let ν : Measure (Fin n → T) := Measure.pi fun _ : Fin n ↦ μ
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
  let Q : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := boxIndicatorCLM (μ := μ) (n := n) hA
  let C : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (supportedGaussianMeasurableSpace μ ζ A) 2 P).subtypeL.comp (condExpL2 ℝ ℝ hle)
  change C (hζ.multipleWienerItoIntegral n t) =
    hζ.multipleWienerItoIntegral n (e.symm (Q (e t)))
  apply Kallenberg.Internal.WienerChaos.PureSpan.induction
    (C := fun t ↦ C (hζ.multipleWienerItoIntegral n t) =
      hζ.multipleWienerItoIntegral n (e.symm (Q (e t))))
  · exact isClosed_eq (C.continuous.comp (hζ.multipleWienerItoIntegral n).continuous)
      ((hζ.multipleWienerItoIntegral n).continuous.comp
        (e.symm.continuous.comp (Q.continuous.comp e.continuous)))
  · intro u
    have hcut := WickCut.pure (μ := μ) (m := m) hζ hA hle u
    change (condExpL2 ℝ ℝ hle (hζ.multipleWienerItoIntegral n (pureTensor u)) : Lp ℝ 2 P) =
      hζ.multipleWienerItoIntegral n (e.symm (Q (e (pureTensor u))))
    rw [hcut]
    congr 1
    have hpure := boxIndicatorCLM_pureTensor (μ := μ) (n := n) hA u
    have hsymm : e.symm (Q (e (pureTensor u))) = pureTensor fun i ↦
        ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).toLp (A.indicator (u i)) := by
      calc
        e.symm (Q (e (pureTensor u))) = e.symm (e (pureTensor fun i ↦
            ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).toLp (A.indicator (u i)))) := by
              rw [hpure]
        _ = pureTensor fun i ↦
            ((Lp.memLp (u i)).indicator hA.nullMeasurableSet).toLp (A.indicator (u i)) :=
              e.symm_apply_apply _
    exact hsymm.symm
  · simp
  · intro x y hx hy
    simp only [map_add]
    rw [hx, hy]
  · intro c x hx
    simp only [map_smul]
    rw [hx]

/-- The class identity for a kernel: the conditional expectation of its multiple integral is the
multiple integral of the kernel cut off by `Aⁿ`. -/
private theorem condExpL2_kernelIntegral_eq
    (hζ : IsIsonormal ζ P) {A : Set T} (hA : MeasurableSet A)
    (hle : supportedGaussianMeasurableSpace μ ζ A ≤ m) {n : ℕ}
    {f : (Fin n → T) → ℝ} (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) :
    (condExpL2 ℝ ℝ hle (hζ.kernelIntegral f) : Lp ℝ 2 P) =
      hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator f) := by
  classical
  let ν : Measure (Fin n → T) := Measure.pi fun _ : Fin n ↦ μ
  let D : Set (Fin n → T) := Set.univ.pi fun _ : Fin n ↦ A
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
  let Q : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := boxIndicatorCLM (μ := μ) (n := n) hA
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ : Fin n ↦ hA
  have hfD : MemLp (D.indicator f) 2 ν := hf.indicator hD.nullMeasurableSet
  have hgen := condExpL2_multipleWienerItoIntegral_eq (μ := μ) (m := m) hζ hA hle n
    (tensorOfKernel μ f)
  change (condExpL2 ℝ ℝ hle (hζ.multipleWienerItoIntegral n (tensorOfKernel μ f)) : Lp ℝ 2 P) =
    hζ.multipleWienerItoIntegral n (tensorOfKernel μ (D.indicator f))
  rw [hgen]
  congr 1
  have h_tensor : e (tensorOfKernel μ f) = hf.toLp f := KernelPermutation.equiv_tensorOfKernel hf
  have h_Q : Q (hf.toLp f) = hfD.toLp (D.indicator f) := by
    apply Lp.ext
    have h1 : (Q (hf.toLp f) : (Fin n → T) → ℝ) =ᵐ[ν]
        D.indicator (hf.toLp f : (Fin n → T) → ℝ) := by
      change (((Lp.memLp (hf.toLp f)).indicator hD.nullMeasurableSet).toLp
        (D.indicator (hf.toLp f : (Fin n → T) → ℝ))) =ᵐ[ν] _
      exact MemLp.coeFn_toLp _
    have h2 : (hfD.toLp (D.indicator f) : (Fin n → T) → ℝ) =ᵐ[ν] D.indicator f :=
      MemLp.coeFn_toLp hfD
    filter_upwards [h1, h2, hf.coeFn_toLp] with x h1x h2x h3x
    rw [h1x, h2x]
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD, h3x]
    · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD]
  rw [h_tensor, h_Q, tensorOfKernel, dite_eq_left hfD]

end KernelCut

section Conditioning

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T] {μ : Measure T}
  {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

variable [SigmaFinite μ]

/-- [kallenberg2021], Corollary 14.28, for one multiple integral:
`E (ζⁿ f | 1_A ζ) = ζⁿ (1_A^{⊗n} f)` almost surely, for every kernel `f` in `L²(μⁿ)` and every
measurable set `A`. The kernel `1_A^{⊗n} f` is `f` on `Aⁿ` and `0` elsewhere; for `n = 0` it is `f`.
The measure `μ` may have atoms. -/
theorem condExp_kernelIntegral_ae_eq_kernelIntegral_indicator (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {n : ℕ}
    {f : (Fin n → T) → ℝ} (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ μ)) {A : Set T} (hA : MeasurableSet A) :
    P[hζ.kernelIntegral f | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
      hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator f) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hle : supportedGaussianMeasurableSpace μ ζ A ≤ m :=
    iSup₂_le fun h _ ↦ (hζm h).comap_le
  let X : Lp ℝ 2 P := hζ.kernelIntegral f
  have hclass := KernelCut.condExpL2_kernelIntegral_eq (μ := μ) (m := m) hζ hA hle hf
  have hcond : (condExpL2 ℝ ℝ hle X : Lp ℝ 2 P) =ᵐ[P] P[X | supportedGaussianMeasurableSpace μ ζ A] := by
    have hmem := (Lp.memLp X).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) hle
    rwa [Lp.toLp_coeFn] at hmem
  have hclass_fn : (condExpL2 ℝ ℝ hle X : Lp ℝ 2 P) =ᵐ[P]
      hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator f) :=
    EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 P ↦ (z : Ω → ℝ)) hclass)
  exact hcond.symm.trans hclass_fn

/-- [kallenberg2021], Corollary 14.28: if `ξ = ∑ₙ ζⁿ fₙ`, then
`E (ξ | 1_A ζ) = ∑ₙ ζⁿ (1_A^{⊗n} fₙ)`, for every measurable set `A`. Both series converge in
`L²(P)`, and the equality is one of classes in `L²(P)`, so almost sure for representatives. The
kernels need not be symmetric, and `μ` may have atoms. That `ξ` is in `L²(ζ)` follows from the
expansion. -/
theorem hasSum_kernelIntegral_indicator_condExp (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Lp ℝ 2 P}
    {f : ∀ n : ℕ, (Fin n → T) → ℝ} (hf : ∀ n, MemLp (f n) 2 (Measure.pi fun _ : Fin n ↦ μ))
    (hξ : HasSum (fun n ↦ hζ.kernelIntegral (f n)) ξ) {A : Set T} (hA : MeasurableSet A) :
    HasSum (fun n ↦ hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator (f n)))
      (((Lp.memLp ξ).condExp one_le_two).toLp (P[ξ | supportedGaussianMeasurableSpace μ ζ A])) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hle : supportedGaussianMeasurableSpace μ ζ A ≤ m :=
    iSup₂_le fun h _ ↦ (hζm h).comap_le
  let C : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (supportedGaussianMeasurableSpace μ ζ A) 2 P).subtypeL.comp (condExpL2 ℝ ℝ hle)
  have hterm (n : ℕ) : C (hζ.kernelIntegral (f n)) =
      hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator (f n)) := by
    change (condExpL2 ℝ ℝ hle (hζ.kernelIntegral (f n)) : Lp ℝ 2 P) = _
    exact KernelCut.condExpL2_kernelIntegral_eq (μ := μ) (m := m) hζ hA hle (hf n)
  have hmap : HasSum (fun n ↦ C (hζ.kernelIntegral (f n))) (C ξ) := hξ.mapL C
  have hCξ : C ξ = (((Lp.memLp ξ).condExp one_le_two).toLp
      (P[ξ | supportedGaussianMeasurableSpace μ ζ A])) := by
    apply Lp.ext
    have hcond : (C ξ : Ω → ℝ) =ᵐ[P] P[ξ | supportedGaussianMeasurableSpace μ ζ A] := by
      change (condExpL2 ℝ ℝ hle ξ : Lp ℝ 2 P) =ᵐ[P]
        P[ξ | supportedGaussianMeasurableSpace μ ζ A]
      have hmem := (Lp.memLp ξ).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) hle
      rwa [Lp.toLp_coeFn] at hmem
    have htoLp : ((((Lp.memLp ξ).condExp one_le_two).toLp
        (P[ξ | supportedGaussianMeasurableSpace μ ζ A]) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        P[ξ | supportedGaussianMeasurableSpace μ ζ A] :=
      MemLp.coeFn_toLp ((Lp.memLp ξ).condExp one_le_two)
    exact hcond.trans htoLp.symm
  simpa only [hterm, hCξ] using hmap

end Conditioning

end Kallenberg.Internal.MalliavinCalculus
