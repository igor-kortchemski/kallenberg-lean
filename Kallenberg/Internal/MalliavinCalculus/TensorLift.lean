/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.MalliavinGraphs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Auxiliary results: Tensoring a graph pair

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.TensorDerivatives`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_eLpNorm_zero_of_norm_le_mul {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ≥0∞} {c : ℝ}
    {f : ℕ → Ω → E} {g : ℕ → Ω → F}
    (hbound : ∀ n ω, ‖g n ω‖ ≤ c * ‖f n ω‖)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) P → AEStronglyMeasurable (g n) P)
    (hf : Tendsto (fun n ↦ eLpNorm (f n) p P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (g n) p P) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
    (h := fun n ↦ ENNReal.ofReal c * eLpNorm (f n) p P) tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (zero_le : 0 ≤ eLpNorm (g n) p P)) ?_
  · simpa using ENNReal.Tendsto.const_mul hf (a := ENNReal.ofReal c)
      (Or.inr ENNReal.ofReal_ne_top)
  · have hfin : ∀ᶠ n in atTop, eLpNorm (f n) p P < ∞ :=
      hf.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    filter_upwards [hfin] with n hn
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hmeas n (aestronglyMeasurable_of_eLpNorm_ne_top hn.ne))
      (Eventually.of_forall (hbound n)) p

/-- Bridge from scalar derivatives to Hilbert-valued derivatives: tensoring with a fixed vector
commutes with graph closure. -/
theorem hasMalliavinDerivativeHilbertValued_single {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {ξ : Ω → ℝ} {U : Ω → H}
    (h : HasMalliavinDerivative ζ P p ξ U) (k : K) :
    HasMalliavinDerivativeHilbertValued ζ P p (fun ω ↦ ξ ω • k)
      (fun ω ↦ ((U ω ⊗ₜ[ℝ] k : H ⊗[ℝ] K) : UniformSpace.Completion (H ⊗[ℝ] K))) := by
  let A : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight k
  let T : H →L[ℝ] UniformSpace.Completion (H ⊗[ℝ] K) :=
    (UniformSpace.Completion.toComplₗᵢ : H ⊗[ℝ] K →ₗᵢ[ℝ]
      UniformSpace.Completion (H ⊗[ℝ] K)).toContinuousLinearMap.comp
        ((TensorProduct.mkL ℝ H K).flip k)
  have hA (a : ℝ) : A a = a • k := rfl
  have hT (u : H) : T u = ((u ⊗ₜ[ℝ] k : H ⊗[ℝ] K) :
      UniformSpace.Completion (H ⊗[ℝ] K)) := rfl
  rcases h with ⟨hξ, hU, ξs, Us, hsmooth, hξlim, hUlim⟩
  have hY : MemGaussianLp ζ (fun ω ↦ ξ ω • k) p P := by
    constructor
    · simpa only [Function.comp_def, hA] using A.comp_memLp' hξ.1
    · simpa only [hA] using A.continuous.comp_aestronglyMeasurable hξ.2
  have hW : MemGaussianLp ζ
      (fun ω ↦ ((U ω ⊗ₜ[ℝ] k : H ⊗[ℝ] K) : UniformSpace.Completion (H ⊗[ℝ] K))) p P := by
    constructor
    · simpa only [Function.comp_def, hT] using T.comp_memLp' hU.1
    · simpa only [hT] using T.continuous.comp_aestronglyMeasurable hU.2
  refine ⟨hY, hW, fun n ω ↦ ξs n ω • k,
    fun n ω ↦ ((Us n ω ⊗ₜ[ℝ] k : H ⊗[ℝ] K) : UniformSpace.Completion (H ⊗[ℝ] K)), ?_, ?_, ?_⟩
  · intro n
    refine ⟨1, fun _ ↦ ξs n, fun _ ↦ Us n, fun _ ↦ k, ?_, ?_, ?_⟩
    · intro i
      exact hsmooth n
    · funext ω
      simp
    · funext ω
      simp
  · refine tendsto_eLpNorm_zero_of_norm_le_mul
      (f := fun n ω ↦ ξs n ω - ξ ω) (c := ‖k‖) ?_ ?_ hξlim
    · intro n ω
      simp only [← sub_smul, norm_smul]
      exact le_of_eq (mul_comm _ _)
    · intro n hn
      have hAn := A.continuous.comp_aestronglyMeasurable hn
      simpa only [hA, sub_smul] using hAn
  · refine tendsto_eLpNorm_zero_of_norm_le_mul
      (f := fun n ω ↦ Us n ω - U ω) (c := ‖k‖) ?_ ?_ hUlim
    · intro n ω
      rw [← UniformSpace.Completion.coe_sub, ← TensorProduct.sub_tmul,
        UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]
      exact le_of_eq (mul_comm _ _)
    · intro n hn
      have hTn := T.continuous.comp_aestronglyMeasurable hn
      simpa only [hT, TensorProduct.sub_tmul, UniformSpace.Completion.coe_sub] using hTn

end
end Kallenberg.Internal.MalliavinCalculus
