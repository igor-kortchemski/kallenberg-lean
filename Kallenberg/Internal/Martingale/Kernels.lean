/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base

/-! # Auxiliary results ([kallenberg2021], 9.27)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.Convergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-- [kallenberg2021], Theorem 9.27: disintegration of a probability kernel with values in a
product of standard Borel spaces, with the conditional kernel identified almost everywhere with
the Radon–Nikodym derivatives of the restricted first marginals. -/
theorem exists_kernel_densities {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] (μ : Kernel S (T × U))
    [IsMarkovKernel μ] :
    ∃ ν : Kernel (S × T) U, IsMarkovKernel ν ∧ Kernel.fst μ ⊗ₖ ν = μ ∧
      (∀ s, ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
        μ s (A ×ˢ B) = ∫⁻ t in A, ν (s, t) B ∂(μ s).fst) ∧
      ∀ s, ∀ B, MeasurableSet B →
        (fun t ↦ ν (s, t) B) =ᵐ[(μ s).fst]
          ((μ s).restrict (Set.univ ×ˢ B)).fst.rnDeriv (μ s).fst := by
  classical
  cases isEmpty_or_nonempty U with
  | inl hU =>
      let _ := hU
      have hS : IsEmpty S := ⟨fun s ↦ by
        have : IsProbabilityMeasure (μ s) := IsMarkovKernel.isProbabilityMeasure s
        exact IsEmpty.false (nonempty_of_isProbabilityMeasure (μ s)).some⟩
      let _ := hS
      let ν : Kernel (S × T) U := 0
      refine ⟨ν, inferInstance, Subsingleton.elim _ _, ?_, ?_⟩
      · intro s
        exact isEmptyElim s
      · intro s
        exact isEmptyElim s
  | inr hU =>
      let _ := hU
      let ν : Kernel (S × T) U := Kernel.condKernel μ
      have hdis : Kernel.fst μ ⊗ₖ ν = μ := μ.disintegrate ν
      have hrect : ∀ s, ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
          μ s (A ×ˢ B) = ∫⁻ t in A, ν (s, t) B ∂(μ s).fst := by
        intro s A hA B hB
        calc
          μ s (A ×ˢ B) = (Kernel.fst μ ⊗ₖ ν) s (A ×ˢ B) := by rw [hdis]
          _ = ∫⁻ t in A, ν (s, t) B ∂(Kernel.fst μ s) :=
            Kernel.compProd_apply_prod hA hB
          _ = ∫⁻ t in A, ν (s, t) B ∂(μ s).fst := rfl
      refine ⟨ν, inferInstance, hdis, hrect, ?_⟩
      intro s B hB
      let ρ : Measure T := ((μ s).restrict (Set.univ ×ˢ B)).fst
      let base : Measure T := (μ s).fst
      let f : T → ℝ≥0∞ := fun t ↦ ν (s, t) B
      have hf : Measurable f := (Kernel.measurable_coe ν hB).comp measurable_prodMk_left
      have hρ : ρ = base.withDensity f := by
        ext A hA
        rw [withDensity_apply _ hA]
        change ((μ s).restrict (Set.univ ×ˢ B)).fst A = _
        rw [Measure.fst_apply hA, Measure.restrict_apply' (MeasurableSet.univ.prod hB)]
        have hset : Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ B) = A ×ˢ B := by
          ext p
          simp
        rw [hset]
        exact hrect s A hA B hB
      change f =ᵐ[base] ρ.rnDeriv base
      rw [hρ]
      exact (Measure.rnDeriv_withDensity base hf).symm

end Kallenberg.Internal.Martingale
