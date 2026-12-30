/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.PalmMeasureVersion
public import Kallenberg.Internal.PalmMeasures.PalmDeletion
public import Kallenberg.Internal.PalmMeasures.MeasurablePointDeletions

/-! # Complete deletion of the points in a bounded set

Fix a bounded measurable set `B`. The only deletion of points of a point measure `μ` that removes no
point outside `B` and leaves no point in `B` is the complete deletion of the points in `B`: the
removed points form `1_B μ`, and the remaining ones form `1_{Bᶜ} μ`. So, on the set of the pairs
`(removed points, remaining points)` with this property, the compound Campbell measure of a point
process `ξ` is the joint law of `1_B ξ` and `1_{Bᶜ} ξ`. The file also gives the disintegration of
such a joint law by a conditional law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

/-- The restriction of a composition-product to a product set. -/
theorem restrict_prod_compProd {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {L : Measure α} {G : Kernel α β} [SFinite L]
    [IsSFiniteKernel G] {U : Set α} {D : Set β} (hU : MeasurableSet U) (hD : MeasurableSet D) :
    (L ⊗ₘ G).restrict (U ×ˢ D) = L.restrict U ⊗ₘ G.restrict hD := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.compProd_apply (hA.inter (hU.prod hD)), Measure.compProd_apply hA, ← lintegral_indicator hU]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ U
  · rw [Set.indicator_of_mem ha, Kernel.restrict_apply, Measure.restrict_apply (measurable_prodMk_left hA)]
    congr 1
    ext b
    simp [ha]
  · rw [Set.indicator_of_notMem ha]
    refine measure_mono_null (fun b hb ↦ ?_) measure_empty
    exact ha hb.2.1

variable {S : Type*} [MeasurableSpace S]

/-- If two measures add up to `μ`, the first one carried by `B` and the second one by `Bᶜ`, they are
the restrictions of `μ`. -/
theorem restrict_eq_of_add_eq {μ μ₁ μ₂ : Measure S} (h : μ₁ + μ₂ = μ) {B : Set S} (h₁ : μ₁ Bᶜ = 0) (h₂ : μ₂ B = 0) :
    μ.restrict B = μ₁ ∧ μ.restrict Bᶜ = μ₂ := by
  subst h
  have h₁' : ∀ᵐ s ∂μ₁, s ∈ B := h₁
  have h₂' : ∀ᵐ s ∂μ₂, s ∈ Bᶜ := by rw [ae_iff]; simpa using h₂
  constructor
  · rw [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem h₁', Measure.restrict_eq_zero.2 h₂, add_zero]
  · rw [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem h₂', Measure.restrict_eq_zero.2 h₁, zero_add]

variable [Bornology S] [LocalizedSpace S]

/-! ### Complete deletion -/

section Deletion

variable [StandardBorelSpace S]

/-- Complete deletion: for a point measure `μ`, there is exactly one way to remove points of a
bounded set `B` such that no point remains in `B`. The removed points form `1_B μ`, and the
remaining ones form `1_{Bᶜ} μ`. -/
theorem restrict_finiteDeletions_eq_dirac {μ : Measure S} (hμb : μ.IsBoundedlyFinite) (hμ : μ.IsPointMeasure) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    μ.finiteDeletions.restrict ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) Bᶜ = 0} ×ˢ {ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0}) =
      Measure.dirac ((μ.restrict B).boundedlyFiniteVersion, (μ.restrict Bᶜ).boundedlyFiniteVersion) := by
  classical
  obtain ⟨ι, _, σ, rfl⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hμb hμ
  have hfin : {i | σ i ∈ B}.Finite := finite_setOf_mem_of_isBoundedlyFinite hμb hB hBb
  have hW := (measurableSet_apply_eq_zero hB.compl).prod (measurableSet_apply_eq_zero hB)
  set W : Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
    {ν : BoundedlyFiniteMeasure S | (ν : Measure S) Bᶜ = 0} ×ˢ {ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0}
  let z : Finset ι → BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S := fun J ↦
    ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion, (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion)
  have h₁ : ∀ J, ((z J).1 : Measure S) = ∑ i ∈ J, Measure.dirac (σ i) := coe_boundedlyFiniteVersion_finsetSum_dirac σ
  have h₂ : ∀ J, ((z J).2 : Measure S) = Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i) :=
    coe_boundedlyFiniteVersion_sum_dirac_notMem hμb
  have hmem : ∀ J, z J ∈ W ↔ J = hfin.toFinset := by
    intro J
    change ((z J).1 : Measure S) Bᶜ = 0 ∧ ((z J).2 : Measure S) B = 0 ↔ _
    rw [h₁, h₂, finsetSum_dirac_eq_zero_iff σ J hB.compl, sum_dirac_eq_zero_iff (fun i : {i // i ∉ J} ↦ σ i) hB]
    simp only [Set.mem_compl_iff, not_not, Subtype.forall, Finset.ext_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ ⟨h.1 i, fun hi ↦ by_contra fun hJ ↦ h.2 i hJ hi⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i hJ hi ↦ hJ ((h i).2 hi)⟩⟩
  have hval : z hfin.toFinset = (((Measure.sum fun i ↦ Measure.dirac (σ i)).restrict B).boundedlyFiniteVersion,
      ((Measure.sum fun i ↦ Measure.dirac (σ i)).restrict Bᶜ).boundedlyFiniteVersion) := by
    have h : ((z hfin.toFinset).1 : Measure S) Bᶜ = 0 ∧ ((z hfin.toFinset).2 : Measure S) B = 0 := (hmem _).2 rfl
    rw [h₁, h₂] at h
    obtain ⟨e₁, e₂⟩ := restrict_eq_of_add_eq (finsetSum_dirac_add_sum_dirac σ hfin.toFinset) h.1 h.2
    rw [e₁, e₂]
  rw [finiteDeletions_sum_dirac σ hμb, Measure.deletionsOfAtoms, ← hval]
  change (Measure.sum fun J ↦ Measure.dirac (z J)).restrict W = _
  ext A hA
  rw [Measure.restrict_apply hA, Measure.sum_apply _ (hA.inter hW), tsum_eq_single hfin.toFinset]
  · rw [Measure.dirac_apply' _ (hA.inter hW), Measure.dirac_apply' _ hA]
    by_cases h : z hfin.toFinset ∈ A <;> simp [Set.indicator, h, (hmem _).2 rfl]
  · intro J hJ
    rw [Measure.dirac_apply' _ (hA.inter hW)]
    exact Set.indicator_of_notMem (fun h ↦ hJ ((hmem J).1 h.2)) _

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}

/-- Complete deletion: the restriction of the compound Campbell measure of a point process `ξ` to
the pairs such that exactly the points of a bounded set `B` are removed is the joint law of `1_B ξ`
and `1_{Bᶜ} ξ`. -/
theorem restrict_compoundCampbellMeasure_eq_map_restrict_restrict_compl (hξ : IsPointProcess ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    (compoundCampbellMeasure ξ P).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) Bᶜ = 0} ×ˢ {ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0}) =
      P.map fun ω ↦ (((ξ ω).restrict B).boundedlyFiniteVersion, ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion) := by
  have hW := (measurableSet_apply_eq_zero hB.compl).prod (measurableSet_apply_eq_zero hB)
  have hpair : Measurable fun ω ↦ (((ξ ω).restrict B).boundedlyFiniteVersion, ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion) :=
    (measurable_boundedlyFiniteVersion_restrict hξ.measurable hB).prodMk (measurable_boundedlyFiniteVersion_restrict hξ.measurable hB.compl)
  ext A hA
  rw [Measure.restrict_apply hA, compoundCampbellMeasure, Measure.bind_apply (hA.inter hW) (aemeasurable_finiteDeletions hξ),
    Measure.map_apply hpair hA, ← lintegral_indicator_one (hpair hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
  rw [← Measure.restrict_apply hA, restrict_finiteDeletions_eq_dirac hb hp hB hBb, Measure.dirac_apply' _ hA]
  rfl

/-- Complete deletion, with the remaining points first: on the set of the pairs `(ν, μ)` with
`ν B = 0` and `μ Bᶜ = 0`, the swapped compound Campbell measure of a point process `ξ` is the joint
law of `1_{Bᶜ} ξ` and `1_B ξ`. -/
theorem restrict_map_swap_compoundCampbellMeasure (hξ : IsPointProcess ξ P) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ((compoundCampbellMeasure ξ P).map Prod.swap).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}) =
      P.map fun ω ↦ (((ξ ω).restrict Bᶜ).boundedlyFiniteVersion, ((ξ ω).restrict B).boundedlyFiniteVersion) := by
  rw [Measure.restrict_map measurable_swap ((measurableSet_apply_eq_zero hB).prod (measurableSet_apply_eq_zero hB.compl)), Set.preimage_swap_prod,
    restrict_compoundCampbellMeasure_eq_map_restrict_restrict_compl hξ hB hBb, Measure.map_map measurable_swap
      ((measurable_boundedlyFiniteVersion_restrict hξ.measurable hB).prodMk (measurable_boundedlyFiniteVersion_restrict hξ.measurable hB.compl))]
  rfl

end Deletion

/-! ### The conditional law of a restriction given another one -/

/-- The joint law of `1_A ξ` and `1_B ξ` on `𝓜_S × 𝓜_S`, disintegrated by a version `κ` of the
conditional law of `1_B ξ` given `1_A ξ`. -/
theorem map_restrict_prodMk_eq_compProd {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ξ : Ω → Measure S}
    {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ] (hξ : IsRandomMeasure ξ P) {A B : Set S} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict A) κ P) :
    (P.map fun ω ↦ (((ξ ω).restrict A).boundedlyFiniteVersion, ((ξ ω).restrict B).boundedlyFiniteVersion)) =
      (P.map fun ω ↦ ((ξ ω).restrict A).boundedlyFiniteVersion) ⊗ₘ κ.comap BoundedlyFiniteMeasure.toMeasure measurable_toMeasure := by
  have hX : Measurable fun ω ↦ (ξ ω).restrict A := (Internal.InfinitelyDivisible.measurable_restrict_measure hA).comp hξ.measurable
  have hX' := measurable_boundedlyFiniteVersion_restrict hξ.measurable hA
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hg : Measurable (Prod.map (Measure.boundedlyFiniteVersion (S := S)) (id : BoundedlyFiniteMeasure S → _)) :=
    Internal.VagueConvergence.measurable_boundedlyFiniteVersion.prodMap measurable_id
  have h : (P.map fun ω ↦ (((ξ ω).restrict A).boundedlyFiniteVersion, ((ξ ω).restrict B).boundedlyFiniteVersion)) =
      (P.map fun ω ↦ ((ξ ω).restrict A, ((ξ ω).restrict B).boundedlyFiniteVersion)).map (Prod.map Measure.boundedlyFiniteVersion id) := by
    rw [Measure.map_map hg (hX.prodMk hY)]
    rfl
  rw [h, hκ.map_eq]
  ext C hC
  rw [Measure.map_apply hg hC, Measure.compProd_apply (hg hC), Measure.compProd_apply hC,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (hg hC)) hX, lintegral_map (Kernel.measurable_kernel_prodMk_left hC) hX']
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (ξ ω).restrict A) inferInstance
  rw [Kernel.comap_apply, hc]
  rfl

end Kallenberg.Internal.PalmMeasures
