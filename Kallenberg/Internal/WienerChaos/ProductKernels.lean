/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Kallenberg.Internal.WienerChaos.BoxTests
public import Kallenberg.Internal.WienerChaos.GramLift
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.Filter.Finite

/-! # Auxiliary results: Product realization of completed powers

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ENNReal TensorProduct

universe u

namespace Kallenberg.Internal.WienerChaos

/-- The pointwise product of coordinate indicators in `L²` is the indicator of the corresponding
measurable rectangle. -/
theorem ProductKernels.indicators {S : Type u} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n : ℕ} (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, μ (A i) ≠ ∞) :
    (fun x : Fin n → S ↦ ∏ i, (indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) (x i))
      =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)]
        (Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) := by
  have h_eval : ∀ i : Fin n,
      (fun x : Fin n → S ↦ (indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) (x i))
        =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)]
          (fun x : Fin n → S ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) (x i)) := by
    intro i
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ) i).ae_eq_comp
      (indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA i) (hμs := hfin i) (c := (1 : ℝ)))
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
      ∀ i : Fin n, (indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) (x i) =
        (A i).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
    Filter.eventually_all.mpr h_eval
  filter_upwards [hall] with x hx
  simp only [hx]
  by_cases hmem : x ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem hmem]
    have hmem' : ∀ i, x i ∈ A i := Set.mem_univ_pi.mp hmem
    apply Finset.prod_eq_one
    intro i _
    rw [Set.indicator_of_mem (hmem' i)]
  · rw [Set.indicator_of_notMem hmem]
    have hmem' : ∃ i, x i ∉ A i := by
      simpa [Set.mem_univ_pi] using hmem
    obtain ⟨i, hi⟩ := hmem'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Set.indicator_of_notMem hi])

/-- Product of coordinate `L²` functions is square-integrable for the product measure. -/
private lemma prodLp_memLp {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    MemLp (fun x : Fin n → S ↦ ∏ i, h i (x i)) 2 (Measure.pi (fun _ : Fin n ↦ μ)) := by
  have hmeas : Measurable (fun x : Fin n → S ↦ ∏ i, h i (x i)) := by
    refine Finset.measurable_fun_prod Finset.univ ?_
    intro i _
    exact (Lp.stronglyMeasurable (h i)).measurable.comp (measurable_pi_apply i)
  have hae : AEStronglyMeasurable (fun x : Fin n → S ↦ ∏ i, h i (x i))
      (Measure.pi (fun _ : Fin n ↦ μ)) :=
    hmeas.aestronglyMeasurable
  have hint : Integrable (fun x : Fin n → S ↦ (∏ i, h i (x i)) ^ 2)
      (Measure.pi (fun _ : Fin n ↦ μ)) := by
    have hprod : Integrable (fun x : Fin n → S ↦ ∏ i, (h i (x i)) ^ 2)
        (Measure.pi (fun _ : Fin n ↦ μ)) :=
      Integrable.fintype_prod (f := fun i s ↦ (h i s) ^ 2)
        (fun i ↦ MemLp.integrable_sq (Lp.memLp (h i)))
    simpa only [Finset.prod_pow] using hprod
  exact (memLp_two_iff_integrable_sq hae).mpr hint

/-- The `L²` element corresponding to a product of coordinate functions. -/
private noncomputable def prodLp {S : Type u} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ)) :=
  (prodLp_memLp (μ := μ) h).toLp (fun x ↦ ∏ i, h i (x i))

/-- The `L²` element of a product of coordinate functions is their pointwise product almost
everywhere. -/
private lemma prodLp_coeFn {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {n : ℕ} (h : Fin n → Lp ℝ 2 μ) :
    prodLp (μ := μ) h =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)]
      fun x ↦ ∏ i, h i (x i) :=
  MemLp.coeFn_toLp (prodLp_memLp (μ := μ) h)

/-- Finiteness of a measurable rectangle for a finite product measure. -/
private lemma measure_univ_pi_ne_top {S : Type u} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n : ℕ} (A : Fin n → Set S) (hfin : ∀ i, μ (A i) ≠ ∞) :
    Measure.pi (fun _ : Fin n ↦ μ) (Set.univ.pi A) ≠ ∞ := by
  rw [Measure.pi_pi]
  exact ENNReal.prod_ne_top fun i _ ↦ hfin i

/-- The Gram matrix of products of coordinate `L²` functions matches that of pure tensors. -/
private lemma inner_prodLp {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {n : ℕ} (h k : Fin n → Lp ℝ 2 μ) :
    inner ℝ (prodLp (μ := μ) h) (prodLp (μ := μ) k) =
      inner ℝ (pureTensor h) (pureTensor k) := by
  rw [PureSpan.inner_pure]
  calc
    inner ℝ (prodLp (μ := μ) h) (prodLp (μ := μ) k)
        = ∫ x : Fin n → S, (prodLp (μ := μ) h x) * (prodLp (μ := μ) k x)
            ∂Measure.pi (fun _ : Fin n ↦ μ) := by
          rw [L2.inner_def]
          simp_rw [Real.inner_apply]
    _ = ∫ x : Fin n → S, (∏ i, h i (x i)) * (∏ i, k i (x i))
            ∂Measure.pi (fun _ : Fin n ↦ μ) := by
          apply integral_congr_ae
          filter_upwards [prodLp_coeFn (μ := μ) h, prodLp_coeFn (μ := μ) k] with x hx hx'
          rw [hx, hx']
    _ = ∫ x : Fin n → S, ∏ i, (h i (x i) * k i (x i))
            ∂Measure.pi (fun _ : Fin n ↦ μ) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∫ s : S, h i s * k i s ∂μ := by
          rw [integral_fintype_prod_eq_prod (fun i s ↦ h i s * k i s)]
    _ = ∏ i, inner ℝ (h i) (k i) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [L2.inner_def]
          simp_rw [Real.inner_apply]

/-- The closed linear span of products of coordinate `L²` functions is the full product `L²`
space. -/
private lemma prodLp_span_topologicalClosure {S : Type u} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n : ℕ} :
    (Submodule.span ℝ
      (Set.range (fun h : Fin n → Lp ℝ 2 μ => prodLp (μ := μ) h))).topologicalClosure = ⊤ := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let V : Submodule ℝ (Lp ℝ 2 ν) :=
    Submodule.span ℝ (Set.range (fun h : Fin n → Lp ℝ 2 μ => prodLp (μ := μ) h))
  have hVorth : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hrect : ∀ A : Fin n → Set S, (∀ i, MeasurableSet (A i)) → (∀ i, μ (A i) ≠ ∞) →
        (∫ x in Set.univ.pi A, (z : (Fin n → S) → ℝ) x ∂ν) = 0 := by
      intro A hA hfin
      have hmem_range : prodLp (μ := μ)
          (fun i => indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) ∈
          Set.range (fun h : Fin n → Lp ℝ 2 μ => prodLp (μ := μ) h) :=
        Set.mem_range_self _
      have hz_eq : prodLp (μ := μ) (fun i => indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)) =
          indicatorConstLp 2 (MeasurableSet.univ_pi hA) (measure_univ_pi_ne_top A hfin)
            (1 : ℝ) := by
        apply Lp.ext
        refine (prodLp_coeFn (μ := μ) _).trans ((ProductKernels.indicators A hA hfin).trans ?_)
        exact (indicatorConstLp_coeFn (μ := ν) (p := 2)
          (hs := MeasurableSet.univ_pi hA) (hμs := measure_univ_pi_ne_top A hfin)
          (c := (1 : ℝ))).symm
      have hzorth : inner ℝ (prodLp (μ := μ)
          (fun i => indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ))) z = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hmem_range) hz
      calc
        (∫ x in Set.univ.pi A, (z : (Fin n → S) → ℝ) x ∂ν)
            = inner ℝ (indicatorConstLp 2 (MeasurableSet.univ_pi hA)
                (measure_univ_pi_ne_top A hfin) (1 : ℝ)) z := by
              rw [L2.inner_indicatorConstLp_one]
        _ = inner ℝ (prodLp (μ := μ)
              (fun i => indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ))) z := by
              rw [hz_eq]
        _ = 0 := hzorth
    have hlocal : ∀ B : Fin n → Set S, (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) ≠ ∞) →
        IntegrableOn (z : (Fin n → S) → ℝ) (Set.univ.pi B) ν := by
      intro B _hB hfin
      have hfin_pi : ν (Set.univ.pi B) ≠ ∞ := measure_univ_pi_ne_top B hfin
      have : IsFiniteMeasure (ν.restrict (Set.univ.pi B)) := isFiniteMeasure_restrict.mpr hfin_pi
      have hmem : MemLp (z : (Fin n → S) → ℝ) 2 (ν.restrict (Set.univ.pi B)) :=
        (Lp.memLp z).restrict (Set.univ.pi B)
      exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmem
    have hzero_ae : (z : (Fin n → S) → ℝ) =ᵐ[ν] 0 :=
      BoxTests.global_zero (μ := μ) (n := n) (f := (z : (Fin n → S) → ℝ)) hlocal hrect
    exact Lp.eq_zero_iff_ae_eq_zero.mpr hzero_ae
  exact (Submodule.topologicalClosure_eq_top_iff).mpr hVorth

/-- For `H = L²(μ)`, the `n`-fold Hilbert tensor power is `L²` for the product measure on
`Fin n → S`, and pure tensors become pointwise products. -/
theorem exists_hilbertTensorPower_linearIsometryEquiv_lp {S : Type u} [MeasurableSpace S]
    {μ : Measure S} [SigmaFinite μ] (n : ℕ) :
    ∃ e : HilbertTensorPower (H := Lp ℝ 2 μ) n ≃ₗᵢ[ℝ]
        Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ)),
      ∀ h : Fin n → Lp ℝ 2 μ,
        e (pureTensor h) =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦ ∏ i, h i (x i) := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let x : (Fin n → Lp ℝ 2 μ) → HilbertTensorPower (H := Lp ℝ 2 μ) n :=
    fun h ↦ pureTensor h
  let y : (Fin n → Lp ℝ 2 μ) → Lp ℝ 2 ν :=
    fun h ↦ prodLp (μ := μ) h
  have hx : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
    PureSpan.dense (Lp ℝ 2 μ) n
  have hy : (Submodule.span ℝ (Set.range y)).topologicalClosure = ⊤ :=
    prodLp_span_topologicalClosure (μ := μ)
  have hgram : ∀ h k : Fin n → Lp ℝ 2 μ, inner ℝ (y h) (y k) = inner ℝ (x h) (x k) := by
    intro h k
    exact inner_prodLp (μ := μ) h k
  obtain ⟨e, he⟩ := GramLift.equiv x y hx hy hgram
  refine ⟨e, ?_⟩
  intro h
  rw [he h]
  exact prodLp_coeFn (μ := μ) h

end Kallenberg.Internal.WienerChaos
