/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorKernels
public import Kallenberg.Internal.WienerChaos.BoxTests
public import Kallenberg.Internal.WienerChaos.ProductKernels
import all Kallenberg.Internal.WienerChaos.ProductKernels
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Adjoint as last-variable integration

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickProducts`. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ENNReal TensorProduct

universe u

namespace Kallenberg.Internal.WienerChaos

variable {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]

/-- Appending a last coordinate carries the product of `μ` with the `n`-fold product measure to the
`(n + 1)`-fold product measure. -/
theorem KernelContraction.measurePreserving_snoc (n : ℕ) :
    MeasurePreserving (fun p : S × (Fin n → S) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → S))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm
  have hfun : (fun p : S × (Fin n → S) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → S)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) (Fin.last n)).symm := by
    funext p
    exact (Fin.insertNth_last' p.1 p.2).symm
  rw [hfun]
  exact h

/-- Integration over the `(n + 1)`-fold product measure, with the last coordinate split off. No
measurability of the integrand is needed. -/
theorem KernelContraction.integral_comp_snoc (n : ℕ) (G : (Fin (n + 1) → S) → ℝ) :
    ∫ p : S × (Fin n → S), G (Fin.snoc p.2 p.1) ∂μ.prod (Measure.pi (fun _ : Fin n ↦ μ)) =
      ∫ y, G y ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ)
    (Fin.last n)).symm).integral_comp' G]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact congrArg G (Fin.insertNth_last' p.1 p.2).symm

/-- Integrating the last variable of a kernel against `g` and then testing against a product of
coordinate functions is integrable, and gives the pairing of the contracted tensor with the
corresponding pure tensor. -/
theorem KernelContraction.integral_pairing (n : ℕ)
    (d : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (Measure.pi (fun _ : Fin (n + 1) ↦ μ)))
    (hd : ∀ h : Fin (n + 1) → Lp ℝ 2 μ,
      d (pureTensor h) =ᵐ[Measure.pi (fun _ : Fin (n + 1) ↦ μ)] fun x ↦ ∏ i, h i (x i))
    (f : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1)) (g : Lp ℝ 2 μ) (h : Fin n → Lp ℝ 2 μ) :
    Integrable (fun x : Fin n → S ↦ (∫ s, d f (Fin.snoc x s) * g s ∂μ) * ∏ i, h i (x i))
        (Measure.pi (fun _ : Fin n ↦ μ)) ∧
      ∫ x : Fin n → S, (∫ s, d f (Fin.snoc x s) * g s ∂μ) * ∏ i, h i (x i)
          ∂Measure.pi (fun _ : Fin n ↦ μ) =
        inner ℝ (tensorContract n g f) (pureTensor h) := by
  have hT := KernelContraction.measurePreserving_snoc (μ := μ) n
  let k : Lp ℝ 2 (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) := d (pureTensor (Fin.snoc h g))
  have hF : MemLp (fun p : S × (Fin n → S) ↦ d f (Fin.snoc p.2 p.1)) 2
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) :=
    (Lp.memLp (d f)).comp_measurePreserving hT
  have hK : MemLp (fun p : S × (Fin n → S) ↦ k (Fin.snoc p.2 p.1)) 2
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) :=
    (Lp.memLp k).comp_measurePreserving hT
  have hae : (fun p : S × (Fin n → S) ↦ d f (Fin.snoc p.2 p.1) * k (Fin.snoc p.2 p.1))
      =ᵐ[μ.prod (Measure.pi (fun _ : Fin n ↦ μ))]
        fun p ↦ d f (Fin.snoc p.2 p.1) * ((∏ i, h i (p.2 i)) * g p.1) := by
    filter_upwards [hT.quasiMeasurePreserving.ae (hd (Fin.snoc h g))] with p hp
    have hp' : k (Fin.snoc p.2 p.1) = (∏ i, h i (p.2 i)) * g p.1 := by
      refine hp.trans ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hp']
  have hint : Integrable
      (fun p : S × (Fin n → S) ↦ d f (Fin.snoc p.2 p.1) * ((∏ i, h i (p.2 i)) * g p.1))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) :=
    (hF.integrable_mul hK).congr hae
  have hsec : ∀ x : Fin n → S,
      ∫ s, d f (Fin.snoc x s) * ((∏ i, h i (x i)) * g s) ∂μ =
        (∫ s, d f (Fin.snoc x s) * g s ∂μ) * ∏ i, h i (x i) := by
    intro x
    rw [← integral_mul_const]
    congr 1
    funext s
    ring
  refine ⟨hint.integral_prod_right.congr (Filter.Eventually.of_forall hsec), ?_⟩
  calc
    ∫ x : Fin n → S, (∫ s, d f (Fin.snoc x s) * g s ∂μ) * ∏ i, h i (x i)
          ∂Measure.pi (fun _ : Fin n ↦ μ)
        = ∫ x : Fin n → S, ∫ s, d f (Fin.snoc x s) * ((∏ i, h i (x i)) * g s) ∂μ
            ∂Measure.pi (fun _ : Fin n ↦ μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hsec x).symm)
    _ = ∫ p : S × (Fin n → S), d f (Fin.snoc p.2 p.1) * ((∏ i, h i (p.2 i)) * g p.1)
            ∂μ.prod (Measure.pi (fun _ : Fin n ↦ μ)) :=
          (integral_prod_symm _ hint).symm
    _ = ∫ p : S × (Fin n → S), d f (Fin.snoc p.2 p.1) * k (Fin.snoc p.2 p.1)
            ∂μ.prod (Measure.pi (fun _ : Fin n ↦ μ)) :=
          (integral_congr_ae hae).symm
    _ = ∫ y : Fin (n + 1) → S, d f y * k y ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) :=
          KernelContraction.integral_comp_snoc n fun y ↦ d f y * k y
    _ = inner ℝ (d f) k := by
          rw [L2.inner_def]
          simp_rw [Real.inner_apply]
    _ = inner ℝ f (pureTensor (Fin.snoc h g)) := d.inner_map_map _ _
    _ = inner ℝ f (tensorRight n g (pureTensor h)) := by
          rw [InnerProductSpace.pureTensor_snoc]
    _ = inner ℝ (tensorContract n g f) (pureTensor h) :=
          (ContinuousLinearMap.adjoint_inner_left (tensorRight n g) (pureTensor h) f).symm

/-- For any product-kernel identifications in orders `n` and `n + 1`, contraction in the last tensor
factor is integration of the last variable against `g`. -/
theorem KernelContraction.ae_eq_integral (n : ℕ)
    (e : HilbertTensorPower (H := Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ)))
    (he : ∀ h : Fin n → Lp ℝ 2 μ,
      e (pureTensor h) =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦ ∏ i, h i (x i))
    (d : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (Measure.pi (fun _ : Fin (n + 1) ↦ μ)))
    (hd : ∀ h : Fin (n + 1) → Lp ℝ 2 μ,
      d (pureTensor h) =ᵐ[Measure.pi (fun _ : Fin (n + 1) ↦ μ)] fun x ↦ ∏ i, h i (x i))
    (f : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1)) (g : Lp ℝ 2 μ) :
    e (tensorContract n g f) =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)]
      fun x ↦ ∫ s, d f (Fin.snoc x s) * g s ∂μ := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let J : (Fin n → S) → ℝ := fun x ↦ ∫ s, d f (Fin.snoc x s) * g s ∂μ
  have hbox : ∀ (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, μ (A i) ≠ ∞),
      (fun x ↦ J x * ∏ i, (indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) (x i))
        =ᵐ[ν] (Set.univ.pi A).indicator J := by
    intro A hA hfin
    filter_upwards [ProductKernels.indicators A hA hfin] with x hx
    rw [hx]
    by_cases hmem : x ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  have hJi : ∀ A : Fin n → Set S, (∀ i, MeasurableSet (A i)) → (∀ i, μ (A i) ≠ ∞) →
      IntegrableOn J (Set.univ.pi A) ν := by
    intro A hA hfin
    exact (integrable_indicator_iff (MeasurableSet.univ_pi hA)).mp
      ((KernelContraction.integral_pairing n d hd f g _).1.congr (hbox A hA hfin))
  have hei : ∀ A : Fin n → Set S, (∀ i, μ (A i) ≠ ∞) →
      IntegrableOn (e (tensorContract n g f)) (Set.univ.pi A) ν := by
    intro A hfin
    have : IsFiniteMeasure (ν.restrict (Set.univ.pi A)) :=
      isFiniteMeasure_restrict.mpr (measure_univ_pi_ne_top A hfin)
    exact ((Lp.memLp (e (tensorContract n g f))).restrict (Set.univ.pi A)).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hzero : (fun x ↦ e (tensorContract n g f) x - J x) =ᵐ[ν] 0 := by
    refine BoxTests.global_zero (μ := μ)
      (fun A hA hfin ↦ (hei A hfin).sub (hJi A hA hfin)) ?_
    intro A hA hfin
    have hB : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have hpure : e (pureTensor fun i ↦ indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) =
        indicatorConstLp 2 hB (measure_univ_pi_ne_top A hfin) (1 : ℝ) :=
      Lp.ext (((he _).trans (ProductKernels.indicators A hA hfin)).trans
        indicatorConstLp_coeFn.symm)
    have h1 : ∫ x in Set.univ.pi A, J x ∂ν = inner ℝ (tensorContract n g f)
        (pureTensor fun i ↦ indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) := by
      rw [← integral_indicator hB, ← integral_congr_ae (hbox A hA hfin)]
      exact (KernelContraction.integral_pairing n d hd f g _).2
    have h2 : ∫ x in Set.univ.pi A, e (tensorContract n g f) x ∂ν =
        inner ℝ (tensorContract n g f)
          (pureTensor fun i ↦ indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) := by
      rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) hB (measure_univ_pi_ne_top A hfin),
        ← hpure, e.inner_map_map, real_inner_comm]
    rw [integral_sub (hei A hfin) (hJi A hA hfin), h1, h2, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- On `L²(μ)`, contraction in the last tensor factor is integration of the last variable against
`g`. -/
theorem hilbertTensorPowerLinearIsometryEquivLp_tensorContract (n : ℕ)
    (f : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1)) (g : Lp ℝ 2 μ) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorContract n g f) =ᵐ[
      Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦
        ∫ s, hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1) f
          (Fin.snoc x s) * g s ∂μ :=
  KernelContraction.ae_eq_integral n _ (hilbertTensorPowerLinearIsometryEquivLp_pureTensor n) _
    (hilbertTensorPowerLinearIsometryEquivLp_pureTensor (n + 1)) f g

end Kallenberg.Internal.WienerChaos
