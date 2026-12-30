/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks

/-! # Independent uniform families on any index type

* `isUniformFamily_comp_of_injective`: a subfamily of a uniform family is uniform.
* `isUniformFamily_sumElim`: two independent uniform families form one uniform family.
* `identDistrib_of_isUniformFamily`: two uniform families on the same index type have the same law.
* `ae_ne_of_isUniformFamily`: two distinct members of a uniform family are almost surely different.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω ι κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If a family is independent and uniform, so is its composition with an injective map. -/
theorem isUniformFamily_comp_of_injective {ξ : ι → Ω → I} (hξ : IsUniformFamily ξ P) {τ : κ → ι} (hτ : Function.Injective τ) :
    IsUniformFamily (ξ ∘ τ) P where
  measurable i := hξ.measurable (τ i)
  hasLaw i := hξ.hasLaw (τ i)
  iIndepFun := iIndepFun.precomp (g := τ) hτ hξ.iIndepFun

/-- Two uniform families that are independent of each other form one uniform family, indexed by the
sum of the index types. -/
theorem isUniformFamily_sumElim {α : ι → Ω → I} {β : κ → Ω → I} (hα : IsUniformFamily α P) (hβ : IsUniformFamily β P)
    (h : IndepFun (fun ω i ↦ α i ω) (fun ω j ↦ β j ω) P) : IsUniformFamily (Sum.elim α β) P := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · cases i with
    | inl i => exact hα.measurable i
    | inr j => exact hβ.measurable j
  · cases i with
    | inl i => exact hα.hasLaw i
    | inr j => exact hβ.hasLaw j
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B hB
    have hBl : ∀ i ∈ s.toLeft, MeasurableSet (B (Sum.inl i)) := fun i hi ↦ hB _ (Finset.mem_toLeft.1 hi)
    have hBr : ∀ j ∈ s.toRight, MeasurableSet (B (Sum.inr j)) := fun j hj ↦ hB _ (Finset.mem_toRight.1 hj)
    have hset : (⋂ i ∈ s, Sum.elim α β i ⁻¹' B i) =
        (fun ω i ↦ α i ω) ⁻¹' (⋂ i ∈ s.toLeft, (fun x : ι → I ↦ x i) ⁻¹' B (Sum.inl i)) ∩
          (fun ω j ↦ β j ω) ⁻¹' (⋂ j ∈ s.toRight, (fun x : κ → I ↦ x j) ⁻¹' B (Sum.inr j)) := by
      ext ω
      simp [Sum.forall]
    rw [hset, h.measure_inter_preimage_eq_mul _ _ (Finset.measurableSet_biInter _ fun i hi ↦ measurable_pi_apply i (hBl i hi))
        (Finset.measurableSet_biInter _ fun j hj ↦ measurable_pi_apply j (hBr j hj)),
      Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    simp only [Set.preimage_iInter]
    exact congrArg₂ (· * ·) ((iIndepFun_iff_measure_inter_preimage_eq_mul.1 hα.iIndepFun) s.toLeft hBl)
      ((iIndepFun_iff_measure_inter_preimage_eq_mul.1 hβ.iIndepFun) s.toRight hBr)

/-- Two uniform families on the same index type have the same law. -/
theorem identDistrib_of_isUniformFamily {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {ξ : ι → Ω → I} {η : ι → Ω' → I}
    (hξ : IsUniformFamily ξ P) (hη : IsUniformFamily η P') : IdentDistrib (fun ω i ↦ ξ i ω) (fun ω' i ↦ η i ω') P P' :=
  ((isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).1 hξ).identDistrib
    ((isUniformFamily_iff_hasLaw_infinitePi hη.measurable).1 hη)

/-- Two distinct members of a uniform family are almost surely different. -/
theorem ae_ne_of_isUniformFamily {ξ : ι → Ω → I} (hξ : IsUniformFamily ξ P) {i j : ι} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, ξ i ω ≠ ξ j ω := by
  have : IsProbabilityMeasure P := hξ.iIndepFun.isProbabilityMeasure
  have hpair : P.map (fun ω ↦ (ξ i ω, ξ j ω)) = (volume : Measure I).prod volume := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hξ.measurable i).aemeasurable (hξ.measurable j).aemeasurable).1
      (hξ.iIndepFun.indepFun hij), (hξ.hasLaw i).map_eq, (hξ.hasLaw j).map_eq]
  have hdiag : ∀ᵐ q ∂(volume : Measure I).prod volume, q.1 ≠ q.2 := by
    refine (ae_iff.2 ?_ : ∀ᵐ q ∂(volume : Measure I).prod volume, ¬ q ∈ Set.diagonal I)
    simp only [not_not, Set.ofPred_mem_eq]
    rw [Measure.measure_prod_null measurableSet_diagonal]
    filter_upwards with x
    simp [Set.diagonal]
  rw [← hpair] at hdiag
  exact ae_of_ae_map ((hξ.measurable i).prodMk (hξ.measurable j)).aemeasurable hdiag

end Kallenberg.Internal.Exchangeability
