/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmCompleteDeletion
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.CompoundCampbellSigmaFiniteness
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Papangelou kernels and their relation with Gibbs kernels

Proof of the statement of [kallenberg2021] before Theorem 31.16 on the existence of Papangelou
kernels, stated in `Kallenberg.PalmMeasures.CompoundCampbell`. The map `s ↦ δ_s` is a measurable
embedding of `S` in `𝓜_S`, and it carries the reduced Campbell measure to the part of the compound
Campbell measure where one point is removed. Maximal partial disintegrations are compatible with
such embeddings. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### The embedding of the space by the Dirac masses -/

section Dirac

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- The map `s ↦ δ_s`, with values in the space of the boundedly finite measures, is measurable. -/
theorem measurable_boundedlyFiniteVersion_dirac [LocalizedSpace S] :
    Measurable fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion :=
  Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp Measure.measurable_dirac

/-- The map `s ↦ δ_s`, with values in the space of the boundedly finite measures, is injective. -/
theorem injective_boundedlyFiniteVersion_dirac [MeasurableSpace.SeparatesPoints S] :
    Function.Injective fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion := by
  intro s t h
  have h' := congrArg BoundedlyFiniteMeasure.toMeasure h
  simp only [Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac] at h'
  exact dirac_eq_dirac_iff.1 h'

/-- The map `s ↦ δ_s`, with values in the space of the boundedly finite measures, is a measurable
embedding. -/
theorem measurableEmbedding_boundedlyFiniteVersion_dirac [LocalizedSpace S] [StandardBorelSpace S] :
    MeasurableEmbedding fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion := by
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  exact measurable_boundedlyFiniteVersion_dirac.measurableEmbedding injective_boundedlyFiniteVersion_dirac

/-- The set of the boundedly finite measures of mass `1` is measurable. -/
theorem measurableSet_coe_univ_eq_one [LocalizedSpace S] :
    MeasurableSet {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Set.univ = 1} :=
  measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable) measurable_const

/-- The version of a Dirac mass has mass `1`. -/
theorem coe_boundedlyFiniteVersion_dirac_univ (s : S) :
    ((Measure.dirac s).boundedlyFiniteVersion : Measure S) Set.univ = 1 := by
  rw [Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac, measure_univ]

end Dirac

/-! ### Maximal partial disintegrations and embeddings of the target -/

section Transfer

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Restricting the kernel to a measurable set restricts the composition product. -/
theorem compProd_kernel_restrict (ν : Measure X) [SFinite ν] (κ : Kernel X Y) [IsSFiniteKernel κ] {E : Set Y}
    (hE : MeasurableSet E) : ν ⊗ₘ (κ.restrict hE) = (ν ⊗ₘ κ).restrict (Prod.snd ⁻¹' E) := by
  rw [← Set.univ_prod, restrict_prod_compProd MeasurableSet.univ hE, Measure.restrict_univ]

/-- Let `ι` be a measurable embedding of `Z` in `Y`, with values in the measurable set `E`, such
that the part of `ρ` over `E` is the image of `ρ'`. Then the part on `E` of the maximal partial
disintegration of `ρ` is the image under `ι` of the one of `ρ'`. -/
theorem restrict_ae_eq_map_of_isMaximalPartialDisintegration {ν : Measure X} {ρ : Measure (X × Y)} {ρ' : Measure (X × Z)}
    {G : Kernel X Y} {g : Kernel X Z} (hG : G.IsMaximalPartialDisintegration ν ρ) (hg : g.IsMaximalPartialDisintegration ν ρ')
    {ι : Z → Y} (hι : MeasurableEmbedding ι) {E : Set Y} (hE : MeasurableSet E) (hιE : ∀ z, ι z ∈ E)
    (hρ : ρ.restrict (Prod.snd ⁻¹' E) = ρ'.map (Prod.map id ι)) :
    ∀ᵐ x ∂ν, (G x).restrict E = (g x).map ι := by
  have hν : SFinite ν := hG.sFinite
  have hGs : IsSFiniteKernel G := hG.isSFiniteKernel
  have hgs : IsSFiniteKernel g := hg.isSFiniteKernel
  have hidι : MeasurableEmbedding (Prod.map (id : X → X) ι) := MeasurableEmbedding.id.prodMap hι
  -- the image of `g` is a partial disintegration of `ρ`
  have h1 : ν ⊗ₘ (g.map ι) ≤ ρ := by
    rw [Measure.compProd_map hι.measurable]
    exact ((Measure.map_mono hg.compProd_le hidι.measurable).trans_eq hρ.symm).trans Measure.restrict_le_self
  -- the part of `G` on `E` is carried by the range of `ι`
  have h2 : ν ⊗ₘ (G.restrict hE) ≤ ρ'.map (Prod.map id ι) := by
    rw [compProd_kernel_restrict, ← hρ]
    exact Measure.restrict_mono subset_rfl hG.compProd_le
  have h3 : ∀ᵐ x ∂ν, ∀ᵐ y ∂(G.restrict hE x), y ∈ Set.range ι := by
    refine Measure.ae_ae_of_ae_compProd (p := fun p : X × Y ↦ p.2 ∈ Set.range ι) ?_
    refine (Measure.absolutelyContinuous_of_le h2).ae_le ?_
    exact (ae_map_iff hidι.measurable.aemeasurable (measurable_snd hι.measurableSet_range)).2
      (ae_of_all _ fun p ↦ ⟨p.2, rfl⟩)
  -- its inverse image is a partial disintegration of `ρ'`
  have h4 : ν ⊗ₘ ((G.restrict hE).comapRight hι) ≤ ρ' := by
    have hmap : (ν ⊗ₘ ((G.restrict hE).comapRight hι)).map (Prod.map id ι) ≤ ρ'.map (Prod.map id ι) := by
      rw [← Measure.compProd_map hι.measurable]
      refine le_trans (le_of_eq ?_) h2
      refine Measure.compProd_congr ?_
      filter_upwards [h3] with x hx
      rw [Kernel.map_apply _ hι.measurable, Kernel.comapRight_apply, hι.map_comap, Measure.restrict_eq_self_of_ae_mem hx]
    refine Measure.le_iff.2 fun A _ ↦ ?_
    have hA := hmap (Prod.map id ι '' A)
    rwa [hidι.map_apply, hidι.map_apply, Set.preimage_image_eq _ hidι.injective] at hA
  filter_upwards [hG.ae_le_of_compProd_le _ inferInstance h1, hg.ae_le_of_compProd_le _ inferInstance h4, h3] with x hx1 hx2 hx3
  refine le_antisymm ?_ ?_
  · rw [Kernel.comapRight_apply] at hx2
    have hx := Measure.map_mono hx2 hι.measurable
    rwa [hι.map_comap, Measure.restrict_eq_self_of_ae_mem hx3, Kernel.restrict_apply] at hx
  · rw [Kernel.map_apply _ hι.measurable] at hx1
    have hmem : ∀ᵐ y ∂((g x).map ι), y ∈ E := (ae_map_iff hι.measurable.aemeasurable hE).2 (ae_of_all _ hιE)
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact Measure.restrict_mono subset_rfl hx1

end Transfer

/-! ### Papangelou kernels -/

section Papangelou

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : Ω → Measure S}

/-- The reduced Campbell measure of a point process is σ-finite when `P` is a finite measure. -/
theorem sigmaFinite_reducedCampbellMeasure [StandardBorelSpace S] [IsFiniteMeasure P] (hξ : IsPointProcess ξ P) :
    SigmaFinite (reducedCampbellMeasure ξ P) := by
  have hC : SigmaFinite (compoundCampbellMeasure ξ P) := sigmaFinite_compoundCampbellMeasure hξ
  have hf : Measurable fun z : S × BoundedlyFiniteMeasure S ↦ ((Measure.dirac z.1).boundedlyFiniteVersion, z.2) :=
    (measurable_boundedlyFiniteVersion_dirac.comp measurable_fst).prodMk measurable_snd
  refine SigmaFinite.of_map _ hf.aemeasurable ?_
  rw [← restrict_compoundCampbellMeasure_eq_map_reducedCampbellMeasure hξ]
  infer_instance

/-- With the remaining points first: the part of the compound Campbell measure where the removed
measure has mass `1` is the image of the reduced Campbell measure under `(μ, s) ↦ (μ, δ_s)`. -/
theorem restrict_map_swap_compoundCampbellMeasure_univ_eq_one [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    ((compoundCampbellMeasure ξ P).map Prod.swap).restrict (Prod.snd ⁻¹' {μ | (μ : Measure S) Set.univ = 1}) =
      ((reducedCampbellMeasure ξ P).map Prod.swap).map
        (Prod.map id fun s ↦ (Measure.dirac s).boundedlyFiniteVersion) := by
  have hι := measurable_boundedlyFiniteVersion_dirac (S := S)
  have hf : Measurable fun z : S × BoundedlyFiniteMeasure S ↦ ((Measure.dirac z.1).boundedlyFiniteVersion, z.2) :=
    (hι.comp measurable_fst).prodMk measurable_snd
  rw [Measure.restrict_map measurable_swap (measurable_snd measurableSet_coe_univ_eq_one),
    Measure.map_map (measurable_id.prodMap hι) measurable_swap]
  have h := congrArg (Measure.map Prod.swap) (restrict_compoundCampbellMeasure_eq_map_reducedCampbellMeasure hξ)
  rw [Measure.map_map measurable_swap hf] at h
  exact h

/-- [kallenberg2021], before Theorem 31.16: a Papangelou kernel exists, and the kernels obtained
from it and from a Gibbs kernel agree: the restriction of `Γ` to the measures of mass `1` is the
image of `γ` under `s ↦ δ_s`. -/
theorem exists_isPapangelouKernel_and_restrict_gibbsKernel [StandardBorelSpace S] [IsProbabilityMeasure P] (hξ : IsPointProcess ξ P) :
    (∃ g, IsPapangelouKernel g ξ P) ∧
      ∀ G g, IsGibbsKernel G ξ P → IsPapangelouKernel g ξ P → ∀ᵐ ω ∂P,
        (G (ξ ω).boundedlyFiniteVersion).restrict {μ | (μ : Measure S) Set.univ = 1} =
          (g (ξ ω).boundedlyFiniteVersion).map fun s ↦ (Measure.dirac s).boundedlyFiniteVersion := by
  have hf : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  constructor
  · have hR : SigmaFinite (reducedCampbellMeasure ξ P) := sigmaFinite_reducedCampbellMeasure hξ
    have hRswap : SigmaFinite ((reducedCampbellMeasure ξ P).map Prod.swap) :=
      MeasurableEquiv.sigmaFinite_map (μ := reducedCampbellMeasure ξ P)
        (MeasurableEquiv.prodComm (α := S) (β := BoundedlyFiniteMeasure S))
    have hmax := Measure.exists_maximal_kernel_compProd_le (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion)
      ((reducedCampbellMeasure ξ P).map Prod.swap)
    dsimp only at hmax
    obtain ⟨g, -, hg, -⟩ := hmax
    exact ⟨g, ⟨inferInstance, hg.1, hg.2.1, hg.2.2⟩⟩
  · intro G g hG hg
    exact ae_of_ae_map hf.aemeasurable (restrict_ae_eq_map_of_isMaximalPartialDisintegration hG hg
      measurableEmbedding_boundedlyFiniteVersion_dirac measurableSet_coe_univ_eq_one coe_boundedlyFiniteVersion_dirac_univ
      (restrict_map_swap_compoundCampbellMeasure_univ_eq_one hξ))

end Papangelou

end Kallenberg.Internal.PalmMeasures
