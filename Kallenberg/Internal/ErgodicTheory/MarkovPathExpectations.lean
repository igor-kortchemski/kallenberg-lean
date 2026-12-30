/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.ErgodicTheory.InvariantKernelLpContractions

/-! # Auxiliary results

[kallenberg2021], 26.8 (ii), first part: the expectations of the sums exist, and the functions T^k
f̄.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioLimit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section ShiftPath

variable {S : Type*} [MeasurableSpace S]

/-- The law of the unit shift of the path started at `x` is the law obtained by one step of `κ`
and then starting the path again. -/
theorem map_shiftPath_one_pathKernel {κ : Kernel S S} [IsMarkovKernel κ] (x : S) :
    (κ.pathKernel x).map (shiftPath 1) = (κ x).bind κ.pathKernel := by
  ext A hA
  rw [Measure.map_apply (measurable_shiftPath (S := S) 1) hA]
  rw [Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage x 1 hA, pow_one,
    Measure.bind_apply hA (Kernel.aemeasurable κ.pathKernel)]

/-- For an invariant measure `ν`, the unit shift preserves the path measure
`ν.bind κ.pathKernel`. -/
theorem measurePreserving_shiftPath_one_bind_pathKernel {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) :
    MeasurePreserving (shiftPath 1 : (ℕ → S) → ℕ → S) (ν.bind κ.pathKernel)
      (ν.bind κ.pathKernel) := by
  refine ⟨measurable_shiftPath 1, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_shiftPath (S := S) 1) hA,
    Measure.bind_apply ((measurable_shiftPath (S := S) 1) hA)
      (Kernel.aemeasurable κ.pathKernel),
    Measure.bind_apply hA (Kernel.aemeasurable κ.pathKernel)]
  calc
    ∫⁻ x, κ.pathKernel x (shiftPath 1 ⁻¹' A) ∂ν
        = ∫⁻ x, ((κ.pathKernel x).map (shiftPath 1)) A ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          rw [Measure.map_apply (measurable_shiftPath (S := S) 1) hA]
    _ = ∫⁻ x, ((κ x).bind κ.pathKernel) A ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          rw [map_shiftPath_one_pathKernel (κ := κ) x]
    _ = ∫⁻ x, (∫⁻ y, κ.pathKernel y A ∂κ x) ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          rw [Measure.bind_apply hA (Kernel.aemeasurable κ.pathKernel)]
    _ = ∫⁻ y, κ.pathKernel y A ∂(ν.bind κ) := by
          rw [Measure.lintegral_bind (Kernel.aemeasurable κ)
            (κ.pathKernel.measurable_coe hA).aemeasurable]
    _ = ∫⁻ y, κ.pathKernel y A ∂ν := by rw [hν]

/-- For an invariant measure `ν`, every shift preserves the path measure `ν.bind κ.pathKernel`. -/
theorem measurePreserving_shiftPath_bind_pathKernel {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (k : ℕ) :
    MeasurePreserving (shiftPath k : (ℕ → S) → ℕ → S) (ν.bind κ.pathKernel)
      (ν.bind κ.pathKernel) := by
  rw [← shiftPath_iterate k]
  exact (measurePreserving_shiftPath_one_bind_pathKernel hν).iterate k

end ShiftPath

section ExpSum

variable {S : Type*} [MeasurableSpace S]

/-- For an integrable `f`, each shifted function `f ∘ shiftPath k` is integrable for the kernel
`κ.pathKernel x`, for `ν`-almost every `x`. -/
private theorem ae_integrable_shiftPath_pathKernel {κ : Kernel S S} [IsMarkovKernel κ]
    {ν : Measure S} {f : (ℕ → S) → ℝ} (hν : κ.Invariant ν)
    (hf : Integrable f (ν.bind κ.pathKernel)) (k : ℕ) :
    ∀ᵐ x ∂ν, Integrable (fun y ↦ f (shiftPath k y)) (κ.pathKernel x) := by
  have h_int : Integrable (fun y ↦ f (shiftPath k y)) (ν.bind κ.pathKernel) := by
    simpa [Function.comp_def] using
      (measurePreserving_shiftPath_bind_pathKernel hν k).integrable_comp_of_integrable hf
  exact Measure.ae_integrable_of_integrable_comp (κ := κ.pathKernel) (μ := ν) h_int

/-- [kallenberg2021], Corollary 26.8 (ii), a precision left out by the book: for almost every `x`,
all the sums `S_n f` are integrable for `P_x`, so that `E_x S_n f` is defined. -/
theorem ae_integrable_sum_shiftPath {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    {f : (ℕ → S) → ℝ} (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel)) :
    ∀ᵐ x ∂ν, ∀ n : ℕ,
      Integrable (fun y ↦ ∑ k ∈ Finset.range n, f (shiftPath k y)) (κ.pathKernel x) := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂ν, Integrable (fun y ↦ f (shiftPath k y)) (κ.pathKernel x) :=
    fun k ↦ ae_integrable_shiftPath_pathKernel hν hf k
  filter_upwards [ae_all_iff.2 hk] with x hx n
  exact integrable_finsetSum (Finset.range n) (fun k _ ↦ hx k)

/-- For an integrable `f`, the function `x ↦ ∫ f dP_x` is integrable for `ν`. -/
theorem integrable_integral_pathKernel {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    {f : (ℕ → S) → ℝ} (hf : Integrable f (ν.bind κ.pathKernel)) :
    Integrable (fun x ↦ ∫ y, f y ∂κ.pathKernel x) ν := by
  have hcomp : Integrable f ((κ.pathKernel ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hf
  have h := Integrable.integral_comp (κ := Kernel.const Unit ν) (η := κ.pathKernel)
    (a := ()) hcomp
  simpa using h

/-- For `ν`-almost every `x` and all `k`, the `(k + 1)`-th shifted integral is the transition
operator applied to the `k`-th shifted integral. -/
theorem ae_integral_shiftPath_succ_eq_transitionOp {κ : Kernel S S} [IsMarkovKernel κ]
    {ν : Measure S} {f : (ℕ → S) → ℝ} (hν : κ.Invariant ν)
    (hf : Integrable f (ν.bind κ.pathKernel)) :
    ∀ᵐ x ∂ν, ∀ k : ℕ,
      (∫ y, f (shiftPath (k + 1) y) ∂κ.pathKernel x) =
        κ.transitionOp (fun z ↦ ∫ y, f (shiftPath k y) ∂κ.pathKernel z) x := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂ν, Integrable (fun y ↦ f (shiftPath k y)) (κ.pathKernel x) :=
    fun k ↦ ae_integrable_shiftPath_pathKernel hν hf k
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂ν,
      (∫ y, f (shiftPath (k + 1) y) ∂κ.pathKernel x) =
        κ.transitionOp (fun z ↦ ∫ y, f (shiftPath k y) ∂κ.pathKernel z) x := by
    intro k
    let φ : (ℕ → S) → ℝ := fun y ↦ f (shiftPath k y)
    have hφ_int_P : Integrable φ (ν.bind κ.pathKernel) := by
      have h := (measurePreserving_shiftPath_bind_pathKernel hν k).integrable_comp_of_integrable hf
      simpa [φ, Function.comp_def] using h
    have hφP : AEStronglyMeasurable φ (ν.bind κ.pathKernel) := hφ_int_P.aestronglyMeasurable
    let Q : Kernel S (ℕ → S) := κ.pathKernel ∘ₖ κ
    have hQ_apply : ∀ x, Q x = (κ x).bind κ.pathKernel := fun x ↦ Kernel.comp_apply _ _ x
    have hP : ν.bind κ.pathKernel = ν.bind Q := by
      calc
        ν.bind κ.pathKernel = (ν.bind κ).bind κ.pathKernel := by rw [hν]
        _ = ν.bind (fun x ↦ (κ x).bind κ.pathKernel) := by
              rw [Measure.bind_bind (Kernel.aemeasurable κ) (by
                rw [Kernel.Invariant.def hν]
                exact Kernel.aemeasurable κ.pathKernel)]
        _ = ν.bind Q := by
              rw [show (fun x ↦ (κ x).bind κ.pathKernel) = Q from
                funext fun x ↦ (hQ_apply x).symm]
    have hφ_Q_asm : ∀ᵐ x ∂ν, AEStronglyMeasurable φ (Q x) := by
      have h_eq_bind : φ =ᵐ[ν.bind Q] hφP.mk φ := by
        rw [← hP]
        exact hφP.ae_eq_mk
      have h_ae := Measure.ae_ae_of_ae_bind (Kernel.aemeasurable Q) h_eq_bind
      filter_upwards [h_ae] with x hx
      exact ⟨hφP.mk φ, hφP.stronglyMeasurable_mk, hx⟩
    have hmap : ∀ x, (κ.pathKernel x).map (shiftPath 1) = Q x := by
      intro x
      rw [map_shiftPath_one_pathKernel (κ := κ) x, hQ_apply x]
    have hφ_asm_map : ∀ᵐ x ∂ν, AEStronglyMeasurable φ ((κ.pathKernel x).map (shiftPath 1)) := by
      filter_upwards [hφ_Q_asm] with x hx
      rwa [hmap x]
    have hshift_comp : ∀ y : ℕ → S, shiftPath (k + 1) y = shiftPath k (shiftPath 1 y) := by
      intro y
      funext s
      simp only [shiftPath]
      congr 1
    have hsplit : (fun y ↦ f (shiftPath (k + 1) y)) = φ ∘ shiftPath 1 := by
      funext y
      simp only [φ, Function.comp_apply]
      rw [hshift_comp y]
    have hφ_Q_int : ∀ᵐ x ∂ν, Integrable φ (Q x) := by
      filter_upwards [hk (k + 1), hφ_Q_asm] with x h_int_x h_asm_Q
      have h_eq : Integrable (φ ∘ shiftPath 1) (κ.pathKernel x) := by
        have h' : Integrable (fun y ↦ f (shiftPath (k + 1) y)) (κ.pathKernel x) := h_int_x
        rwa [hsplit] at h'
      have hmap_x : Integrable φ ((κ.pathKernel x).map (shiftPath 1)) :=
        (integrable_map_measure (μ := κ.pathKernel x) (f := shiftPath 1) (g := φ)
          (hg := by rwa [hmap x]) (hf := (measurable_shiftPath 1).aemeasurable)).2 h_eq
      rwa [hmap x] at hmap_x
    filter_upwards [hk (k + 1), hφ_asm_map, hφ_Q_int] with x h_int_kplus h_asm_map h_Q_int
    calc
      (∫ y, f (shiftPath (k + 1) y) ∂κ.pathKernel x)
          = ∫ y, φ (shiftPath 1 y) ∂κ.pathKernel x := by
              rw [hsplit]
              rfl
      _ = ∫ z, φ z ∂((κ.pathKernel x).map (shiftPath 1)) := by
            exact (integral_map (μ := κ.pathKernel x) (φ := shiftPath 1) (f := φ)
              (measurable_shiftPath 1).aemeasurable h_asm_map).symm
      _ = ∫ z, φ z ∂Q x := by rw [hmap x]
      _ = ∫ z, ∫ y, φ y ∂κ.pathKernel z ∂κ x := by
            change ∫ z, φ z ∂((κ.pathKernel ∘ₖ κ) x) = _
            exact Kernel.integral_comp (κ := κ) (η := κ.pathKernel) (a := x) h_Q_int
      _ = κ.transitionOp (fun z ↦ ∫ y, f (shiftPath k y) ∂κ.pathKernel z) x := rfl
  exact ae_all_iff.2 hstep

/-- If `fbar` is the class in `L¹(ν)` of `x ↦ ∫ f dP_x` and `T` agrees almost everywhere with the
transition operator `κ.transitionOp`, then the iterates of `T` on `fbar` agree almost everywhere
with the shifted integrals. -/
theorem ae_iterate_eq_integral_shiftPath {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    {f : (ℕ → S) → ℝ} (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel))
    (T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν)
    (hT : ∀ h : Lp ℝ 1 ν, (T h : S → ℝ) =ᵐ[ν] κ.transitionOp (h : S → ℝ))
    (fbar : Lp ℝ 1 ν)
    (hfbar : (fbar : S → ℝ) =ᵐ[ν] fun x ↦ ∫ y, f y ∂κ.pathKernel x) :
    ∀ᵐ x ∂ν, ∀ k : ℕ,
      (T^[k] fbar : S → ℝ) x = ∫ y, f (shiftPath k y) ∂κ.pathKernel x := by
  let u : ℕ → S → ℝ := fun k x ↦ ∫ y, f (shiftPath k y) ∂κ.pathKernel x
  have hstep := ae_integral_shiftPath_succ_eq_transitionOp (κ := κ) (ν := ν) (f := f) hν hf
  have hk : ∀ k : ℕ, ∀ᵐ x ∂ν, (T^[k] fbar : S → ℝ) x = u k x := by
    intro k
    induction k with
    | zero =>
        filter_upwards [hfbar] with x hx
        change (fbar : S → ℝ) x = u 0 x
        have hshift0 : (fun y : ℕ → S ↦ f (shiftPath 0 y)) = f := by
          funext y
          congr 1
        simp only [u]
        rw [hshift0]
        exact hx
    | succ k ih =>
        filter_upwards [hT (T^[k] fbar), transitionOp_congr_ae hν ih, hstep, ih] with
          x hTx hcongr hstepx hih
        calc
          (T^[k.succ] fbar : S → ℝ) x
              = (T (T^[k] fbar) : S → ℝ) x := by rw [Function.iterate_succ_apply']
          _ = κ.transitionOp ((T^[k] fbar : Lp ℝ 1 ν) : S → ℝ) x := hTx
          _ = κ.transitionOp (u k) x := hcongr
          _ = u (k + 1) x := (hstepx k).symm
  exact ae_all_iff.2 hk

end ExpSum

end Kallenberg.Internal.ErgodicTheory
