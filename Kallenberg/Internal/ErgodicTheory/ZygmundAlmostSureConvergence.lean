/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.VaryingFunctionErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.MaximalAverageMomentBounds
public import Kallenberg.Internal.ErgodicTheory.ZygmundLpConvergence

/-! # Auxiliary results ([kallenberg2021], 25.12: almost sure convergence for f in L log^{d-1} L)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SeveralTransformations`.

The proof is by induction on the number of maps. The averages over the first `d` maps converge by
the induction hypothesis, and they have an integrable envelope, obtained by `d` successive maximal
functions, each of which costs one logarithm. The theorem on averages of varying functions then
treats the last map. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section StateSpace

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

private theorem measurable_orderedAverage {d : ℕ} {T : Fin d → S → S} (hT : ∀ i, MeasurePreserving (T i) μ μ) {f : S → ℝ}
    (hf : Measurable f) (n : Fin d → ℕ) :
    Measurable fun x ↦ (∏ i, (n i : ℝ))⁻¹ *
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)), f (Function.orderedIterate T k x) :=
  (Finset.measurable_fun_sum _ fun k _ ↦ hf.comp (measurePreserving_orderedIterate hT k).measurable).const_mul _

/-- Step for the almost sure convergence in [kallenberg2021], Theorem 25.12: the averages of a
measurable `f` over `d` maps that preserve a probability measure, in the order of formula (3) of
Chapter 25, have a common measurable envelope `N`. For every `r ≥ 0`, the integral of `N (log₊ N)^r`
is bounded by a constant times `1` plus the integral of `|f| (log₊ |f|)^(r + d)`: every map costs
one logarithm. -/
theorem exists_envelope_orderedAverage [IsProbabilityMeasure μ] {d : ℕ} {T : Fin d → S → S} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {f : S → ℝ} (hf : Measurable f) :
    ∃ N : S → ℝ≥0∞, Measurable N ∧
      (∀ (n : Fin d → ℕ) (x : S), ‖(∏ i, (n i : ℝ))⁻¹ *
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)), f (Function.orderedIterate T k x)‖ₑ ≤ N x) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ≥0, ∫⁻ x, ENNReal.mulLogPow r (N x) ∂μ ≤ C * (1 + ∫⁻ x, ENNReal.mulLogPow (r + d) ‖f x‖ₑ ∂μ) := by
  induction d with
  | zero =>
    refine ⟨fun x ↦ ‖f x‖ₑ, hf.enorm, fun n x ↦ ?_, fun r _ ↦ ⟨1, ?_⟩⟩
    · simp [Function.orderedIterate]
    · simp
  | succ d ih =>
    obtain ⟨N, hN, hle, hint⟩ := ih (T := T ∘ Fin.castSucc) fun i ↦ hT i.castSucc
    have hU : MeasurePreserving (T (Fin.last d)) μ μ := hT _
    refine ⟨fun x ↦ ⨆ n : ℕ, (n + 1 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), N ((T (Fin.last d))^[k] x), ?_, fun n x ↦ ?_, fun r hr ↦ ?_⟩
    · exact .iSup fun n ↦ (Finset.measurable_fun_sum _ fun k _ ↦ hN.comp (hU.iterate k).measurable).const_mul _
    · rw [orderedAverage_castSucc_last]
      rcases hn : n (Fin.last d) with _ | j
      · simp
      · refine le_trans ?_ (le_iSup _ j)
        rw [enorm_mul]
        refine mul_le_mul' (le_of_eq ?_) ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
        · rw [enorm_inv (Nat.cast_ne_zero.2 j.succ_ne_zero), Real.enorm_natCast]
          push_cast
          rfl
        · exact hle (fun i ↦ n i.castSucc) _
    · obtain ⟨C, hC⟩ := hint (r + 1) (by positivity)
      refine ⟨maximalMulLogPowConstant r * (1 + C), (lintegral_mulLogPow_iSup_average_iterate_le hU hN hr).trans ?_⟩
      have hr' : r + 1 + (d : ℝ) = r + ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hr'] at hC
      push_cast at hC ⊢
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [add_mul, one_mul]
      exact add_le_add le_self_add hC

/-- [kallenberg2021], Theorem 25.12 (Zygmund), almost everywhere convergence on the state space, for
a measurable function `f` in `L log^{d-1} L` and `d` maps that preserve a probability measure `μ`
and need not commute. -/
theorem ae_tendsto_orderedAverage_iteratedCondExp [IsProbabilityMeasure μ] {d : ℕ} {T : Fin d → S → S}
    (hT : ∀ i, MeasurePreserving (T i) μ μ) {f : S → ℝ} (hf : Measurable f)
    (hfL : ∫⁻ s, ENNReal.mulLogPow (d - 1 : ℕ) ‖f s‖ₑ ∂μ < ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : Fin d → ℕ ↦ (∏ i, (n i : ℝ))⁻¹ *
        ∑ k ∈ Fintype.piFinset fun i ↦ Finset.range (n i), f (Function.orderedIterate T k x)) atTop
      (𝓝 (iteratedCondExp μ (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse f x)) := by
  induction d with
  | zero => exact .of_forall fun x ↦ by simp [Function.orderedIterate, iteratedCondExp]
  | succ d ih =>
    rw [Nat.add_sub_cancel] at hfL
    have hT₀ : ∀ i, MeasurePreserving ((T ∘ Fin.castSucc) i) μ μ := fun i ↦ hT i.castSucc
    have h1 := ih hT₀ (lintegral_mulLogPow_lt_top_of_le (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.sub_le d 1)) hfL)
    obtain ⟨N, -, hle, hint⟩ := exists_envelope_orderedAverage hT₀ hf
    have hNi : ∫⁻ x, N x ∂μ < ∞ := by
      obtain ⟨C, hC⟩ := hint 0 le_rfl
      simp only [mulLogPow_zero, zero_add] at hC
      exact hC.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hfL⟩))
    have h2 := ae_tendsto_average_varying (hT (Fin.last d))
      (F := fun (n : Fin d → ℕ) (_ : ℕ) x ↦ (∏ i, (n i : ℝ))⁻¹ *
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)), f (Function.orderedIterate (T ∘ Fin.castSucc) k x))
      (fun n _ ↦ measurable_orderedAverage hT₀ hf n) (h1.mono fun x hx ↦ hx.comp tendsto_fst)
      ((lintegral_mono fun x ↦ iSup₂_le fun n _ ↦ hle n x).trans_lt hNi)
    have h3 : Tendsto (fun n : Fin (d + 1) → ℕ ↦ ((fun i : Fin d ↦ n i.castSucc), n (Fin.last d))) atTop (atTop ×ˢ atTop) := by
      refine Tendsto.prodMk (tendsto_atTop_atTop.2 fun b ↦ ⟨Fin.snoc b 0, fun a ha i ↦ ?_⟩)
        (tendsto_atTop_atTop.2 fun b ↦ ⟨fun _ ↦ b, fun a ha ↦ ha _⟩)
      simpa using ha i.castSucc
    filter_upwards [h2] with x hx
    rw [iteratedCondExp_reverse_ofFn_castSucc_last]
    exact (hx.comp h3).congr fun n ↦ (orderedAverage_castSucc_last T n f x).symm

end StateSpace

/-- The iterated conditional expectations of two functions that are almost everywhere equal are
almost everywhere equal. -/
theorem iteratedCondExp_congr_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} (L : List (MeasurableSpace Ω)) {f g : Ω → ℝ}
    (hfg : f =ᵐ[P] g) : iteratedCondExp P L f =ᵐ[P] iteratedCondExp P L g := by
  induction L with
  | nil => exact hfg
  | cons 𝓖 L ih => exact condExp_congr_ae ih

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {ξ : Ω → S}
  {d : ℕ} {T : Fin d → S → S}

/-- [kallenberg2021], Theorem 25.12 (Zygmund), almost sure convergence: let `T_1, …, T_d` preserve
the law of `ξ`; they need not commute. If `f` is in `L log^{d-1} L`, then
`(n_1 ⋯ n_d)⁻¹ ∑_{k_1 < n_1} ⋯ ∑_{k_d < n_d} f(T_1^{k_1} ⋯ T_d^{k_d} ξ)` converges almost surely to
`E^{𝓙_d} ⋯ E^{𝓙_1} f(ξ)`, as `n_1, …, n_d → ∞` independently, where `𝓙_k = ξ⁻¹ 𝓘_k`. In the sum the
map `T_d` is applied first; in the limit the σ-field `𝓙_1` is used first. -/
theorem ae_tendsto_prod_inv_mul_sum_iteratedCondExp (hξ : Measurable ξ) (hT : ∀ i, MeasurePreserving (T i) (P.map ξ) (P.map ξ)) {f : S → ℝ}
    (hf : AEStronglyMeasurable f (P.map ξ)) (hfL : ∫⁻ s, ENNReal.mulLogPow (d - 1 : ℕ) ‖f s‖ₑ ∂P.map ξ < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ ↦
        (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset fun i ↦ Finset.range (n i), f (Function.orderedIterate T k (ξ ω))) atTop
      (𝓝 (iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse (fun ω ↦ f (ξ ω)) ω)) := by
  have probabilityMap : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hfi : Integrable f (P.map ξ) := by
    refine ⟨hf, ?_⟩
    have h := lintegral_mulLogPow_lt_top_of_le le_rfl (Nat.cast_nonneg _) hfL
    simp only [mulLogPow_zero] at h
    exact hasFiniteIntegral_iff_enorm.2 h
  have hff' : f =ᵐ[P.map ξ] hf.mk f := hf.ae_eq_mk
  have hf'L : ∫⁻ s, ENNReal.mulLogPow (d - 1 : ℕ) ‖hf.mk f s‖ₑ ∂P.map ξ < ∞ := by
    refine (lintegral_congr_ae ?_).trans_lt hfL
    filter_upwards [hff'] with s hs
    rw [hs]
  have h1 := ae_tendsto_orderedAverage_iteratedCondExp hT hf.stronglyMeasurable_mk.measurable hf'L
  have h2 : ∀ᵐ s ∂P.map ξ, ∀ k : Fin d → ℕ, f (Function.orderedIterate T k s) = hf.mk f (Function.orderedIterate T k s) :=
    ae_all_iff.2 fun k ↦ (measurePreserving_orderedIterate hT k).quasiMeasurePreserving.ae hff'
  have h3 := iteratedCondExp_congr_ae (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse hff'
  have h4 := iteratedCondExp_comp_measurePreserving (hξ.measurePreserving P) (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse
    (fun 𝓖 h𝓖 ↦ by
      rw [List.mem_reverse, List.mem_ofFn'] at h𝓖
      obtain ⟨i, rfl⟩ := h𝓖
      exact MeasurableSpace.invariants_le (T i)) hfi
  rw [List.map_reverse, List.map_ofFn] at h4
  filter_upwards [ae_of_ae_map hξ.aemeasurable h1, ae_of_ae_map hξ.aemeasurable h2, ae_of_ae_map hξ.aemeasurable h3, h4] with ω h1 h2 h3 h4
  have h5 : iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse (fun ω ↦ f (ξ ω)) ω =
      iteratedCondExp (P.map ξ) (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse (hf.mk f) (ξ ω) := h4.trans h3
  rw [h5]
  simpa only [h2] using h1

end Target

end Kallenberg.Internal.ErgodicTheory
