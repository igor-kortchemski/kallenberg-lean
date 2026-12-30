/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Auxiliary results: Transfer of null-level properties

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Transfer a property valid for every global `L¹` derivative pair to a local derivative pair. -/
theorem Exhaustion.transfer
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω} {ξ : Ω → ℝ} {U : Ω → H}
    (h : HasLocalMalliavinDerivative ζ P ξ U) (Q : ℝ → H → Prop)
    (hQ : ∀ x v, HasMalliavinDerivative ζ P 1 x v → ∀ᵐ w ∂P, Q (x w) (v w)) :
    ∀ᵐ w ∂P, Q (ξ w) (U w) := by
  obtain ⟨A, hA, _, hcover, ξs, Us, hDeriv, hξ, hU⟩ := h
  have hAll : ∀ᵐ w ∂P, ∀ n, w ∈ A n → Q (ξ w) (U w) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    refine (ae_restrict_iff' (hA n)).mp ?_
    filter_upwards [hξ n, hU n, ae_restrict_of_ae (hQ (ξs n) (Us n) (hDeriv n))] with w hξw hUw hQw
    rw [hξw, hUw]
    exact hQw
  filter_upwards [hAll, hcover] with w hw hcov
  obtain ⟨n, hn⟩ := hcov
  exact hw n hn

/-- Check of `HasLocalMalliavinDerivative`: every global `L¹` derivative is a local derivative. -/
theorem hasLocalMalliavinDerivative_of_hasMalliavinDerivative
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    (h : HasMalliavinDerivative ζ P 1 ξ U) : HasLocalMalliavinDerivative ζ P ξ U := by
  refine ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun _ _ _ ↦ Set.subset_univ _,
    Eventually.of_forall fun _ ↦ ⟨0, trivial⟩, fun _ ↦ ξ, fun _ ↦ U, fun _ ↦ h,
    fun _ ↦ Filter.EventuallyEq.rfl, fun _ ↦ Filter.EventuallyEq.rfl⟩

end

end Kallenberg.Internal.MalliavinCalculus
