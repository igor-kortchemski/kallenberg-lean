/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.DissectionPartitions
public import Kallenberg.Internal.PalmMeasures.GibbsKernelExistence
public import Kallenberg.Internal.PalmMeasures.GibbsKernelConditioning
public import Kallenberg.Internal.PalmMeasures.PapangelouGibbsRelation
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Equality in the relations that define the Gibbs and Papangelou kernels, under condition (Σ)

Proof of Lemma 31.17 (ii) of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`.

For a bounded measurable set `B`, let `W_B` be the set of the pairs `(ν, μ)` with `ν B = 0` and
`μ Bᶜ = 0`. Under condition (Σ), the measure `𝓛(ξ) ⊗ G` and the swapped compound Campbell measure
agree on `W_B`. If `ξ` is simple, countably many sets `W_B` carry the compound Campbell measure,
because a finite set of points of `ξ` can be separated from the other points by a finite union of
cells of a dissection system. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Isolation of a finite set of points -/

section Isolation

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- The pairs `(ν, μ)` such that `ν` gives no mass to `B` and `μ` gives no mass to the complement of
`B`. -/
private def isolatedPairs (B : Set S) : Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  {ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}

private theorem measurableSet_isolatedPairs {B : Set S} (hB : MeasurableSet B) : MeasurableSet (isolatedPairs B) :=
  (measurableSet_apply_eq_zero hB).prod (measurableSet_apply_eq_zero hB.compl)

/-- A finite union of cells of a dissection system. -/
private def cellUnion (I : ℕ → ℕ → Set S) (p : ℕ × Finset ℕ) : Set S := ⋃ i ∈ p.2, I p.1 i

private theorem measurableSet_cellUnion {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I) (p : ℕ × Finset ℕ) :
    MeasurableSet (cellUnion I p) :=
  Finset.measurableSet_biUnion _ fun i _ ↦ hI.measurableSet p.1 i

private theorem isBounded_cellUnion {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I) (p : ℕ × Finset ℕ) :
    Bornology.IsBounded (cellUnion I p) :=
  (Bornology.isBounded_biUnion_finset p.2).2 fun i _ ↦ hI.isBounded p.1 i

/-- For a simple point measure `μ`, almost every deletion of finitely many points is isolated by a
finite union `B` of cells of a dissection system: `B` contains the removed points, and none of the
remaining ones. -/
private theorem ae_finiteDeletions_exists_cellUnion [StandardBorelSpace S] [LocalizedSpace S] {I : ℕ → ℕ → Set S}
    (hI : IsDissectionSystem I) {μ : Measure S} (hb : μ.IsBoundedlyFinite) (hs : μ.IsSimplePointMeasure) :
    ∀ᵐ z ∂μ.finiteDeletions, z.swap ∈ ⋃ p, isolatedPairs (cellUnion I p) := by
  classical
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  obtain ⟨ι, _, σ, rfl⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hs.1
  have hinj := injective_of_isSimplePointMeasure_sum_dirac hs
  rw [finiteDeletions_sum_dirac σ hb, Measure.deletionsOfAtoms, Measure.ae_sum_iff]
  intro J
  rw [ae_dirac_eq]
  change _ ∈ ⋃ p, isolatedPairs (cellUnion I p)
  -- the points of the measure have no finite accumulation
  have hF : ∀ ⦃B : Set S⦄, Bornology.IsBounded B → (Set.range σ ∩ B).Finite := by
    intro B hB
    obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hB
    refine ((finite_setOf_mem_of_isBoundedlyFinite hb (LocalizedSpace.measurableSet_seq k) (LocalizedSpace.isBounded_seq k)).image σ).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hk hi, rfl⟩
  obtain ⟨n, K, -, hK⟩ := exists_dissectionSystem_finset_cells_inter_eq hI hF (J.image σ) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨i, rfl⟩)
  have hmem : ∀ i, σ i ∈ cellUnion I (n, K) ↔ i ∈ J := by
    intro i
    have h := Set.ext_iff.1 hK (σ i)
    simp only [Set.mem_inter_iff, Set.mem_range_self, and_true, Finset.coe_image, hinj.mem_set_image, Finset.mem_coe] at h
    exact h
  have hB := measurableSet_cellUnion hI (n, K)
  refine Set.mem_iUnion.2 ⟨(n, K), ?_, ?_⟩
  · change ((Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion : Measure S) _ = 0
    rw [coe_boundedlyFiniteVersion_sum_dirac_notMem hb, sum_dirac_eq_zero_iff (fun i : {i // i ∉ J} ↦ σ i) hB]
    exact fun i h ↦ i.2 ((hmem i).1 h)
  · change ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion : Measure S) _ = 0
    rw [coe_boundedlyFiniteVersion_finsetSum_dirac, finsetSum_dirac_eq_zero_iff σ J hB.compl]
    exact fun i hi ↦ Set.notMem_compl_iff.2 ((hmem i).2 hi)

/-- For a simple point process, almost every pair for the swapped compound Campbell measure is
isolated by a finite union of cells of a dissection system. -/
private theorem ae_map_swap_compoundCampbellMeasure_exists_cellUnion [StandardBorelSpace S] [LocalizedSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S} {I : ℕ → ℕ → Set S} (hI : IsDissectionSystem I)
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    ∀ᵐ z ∂((compoundCampbellMeasure ξ P).map Prod.swap), z ∈ ⋃ p, isolatedPairs (cellUnion I p) := by
  have hW : MeasurableSet (⋃ p, isolatedPairs (cellUnion I p)) :=
    MeasurableSet.iUnion fun p ↦ measurableSet_isolatedPairs (measurableSet_cellUnion hI p)
  refine (ae_map_iff measurable_swap.aemeasurable hW).2 ?_
  rw [ae_iff]
  refine (Measure.bind_apply (measurable_swap hW).compl (aemeasurable_finiteDeletions hξ)).trans ?_
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hsimple] with ω hb hs
  exact ae_iff.1 (ae_finiteDeletions_exists_cellUnion hI hb hs)

end Isolation

/-! ### Equality in the defining relations -/

section Equality

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}
  {g : Kernel (BoundedlyFiniteMeasure S) S}

/-- Step for Lemma 31.17 (ii) of [kallenberg2021]: if `P(ξ B = 0 | 1_{Bᶜ} ξ) > 0` almost surely, the
measure `𝓛(ξ) ⊗ G` and the swapped compound Campbell measure agree on the set of the pairs `(ν, μ)`
with `ν B = 0` and `μ Bᶜ = 0`. The process need not be simple. -/
theorem restrict_compProd_gibbsKernel_eq_restrict_map_swap_compoundCampbellMeasure (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hpos : ∀ᵐ ω ∂P, 0 < condVoidProb ξ B P ω) :
    ((P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}) =
      ((compoundCampbellMeasure ξ P).map Prod.swap).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}) := by
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  have hne : Nonempty (BoundedlyFiniteMeasure S) := ⟨⟨0, inferInstance⟩⟩
  have hX : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have hX' := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB.compl
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ)
      (condDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) P) P :=
    ⟨(hX.prodMk hY).aemeasurable, (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm⟩
  rw [restrict_compProd_gibbsKernel_eq hξ hG hB hBb hκ, restrict_map_swap_compoundCampbellMeasure_eq_compProd hξ hB hBb hκ]
  congr 1
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have hmeas : MeasurableSet {ν : BoundedlyFiniteMeasure S |
      condDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) P (ν : Measure S)
        {μ | (μ : Measure S) Set.univ = 0} ≠ 0} :=
    ((Kernel.measurable_coe _ (measurableSet_apply_eq_zero MeasurableSet.univ)).comp measurable_toMeasure)
      (measurableSet_singleton 0).compl
  refine (ae_map_iff hX'.aemeasurable hmeas).2 ?_
  filter_upwards [hpos, ae_condDistrib_apply_eq_condVoidProb hξ.toIsRandomMeasure hB hκ, hξ.ae_isBoundedlyFinite] with ω h1 h2 hb
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (ξ ω).restrict Bᶜ) inferInstance
  rw [hc, h2]
  exact h1.ne'

/-- Step for Lemma 31.17 (ii) of [kallenberg2021], first equality: for a simple point process that
satisfies condition (Σ), a Gibbs kernel disintegrates the whole compound Campbell measure. -/
theorem compProd_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hpos : HasPosCondVoidProb ξ P)
    (hG : IsGibbsKernel G ξ P) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G = (compoundCampbellMeasure ξ P).map Prod.swap := by
  obtain ⟨I, hI⟩ := exists_isDissectionSystem (S := S)
  have h1 := ae_map_swap_compoundCampbellMeasure_exists_cellUnion hI hξ hsimple
  have h2 := (Measure.absolutelyContinuous_of_le hG.compProd_le).ae_le h1
  rw [← Measure.restrict_eq_self_of_ae_mem h1, ← Measure.restrict_eq_self_of_ae_mem h2, Measure.restrict_iUnion_congr]
  exact fun p ↦ restrict_compProd_gibbsKernel_eq_restrict_map_swap_compoundCampbellMeasure hξ hG (measurableSet_cellUnion hI p)
    (isBounded_cellUnion hI p) (hpos _ (measurableSet_cellUnion hI p) (isBounded_cellUnion hI p))

/-- If a Gibbs kernel of a point process disintegrates the whole compound Campbell measure, a
Papangelou kernel disintegrates the whole reduced Campbell measure. -/
theorem compProd_papangelouKernel_eq_of_compProd_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P)
    (hg : IsPapangelouKernel g ξ P)
    (h : (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G = (compoundCampbellMeasure ξ P).map Prod.swap) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g = (reducedCampbellMeasure ξ P).map Prod.swap := by
  have hGs : IsSFiniteKernel G := hG.isSFiniteKernel
  have hgs : IsSFiniteKernel g := hg.isSFiniteKernel
  have hι := measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)
  have hE := measurableSet_coe_univ_eq_one (S := S)
  have hidι : MeasurableEmbedding
      (Prod.map (id : BoundedlyFiniteMeasure S → _) fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion) :=
    MeasurableEmbedding.id.prodMap hι
  have hae : G.restrict hE =ᵐ[P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion] g.map fun s ↦ (Measure.dirac s).boundedlyFiniteVersion := by
    filter_upwards [restrict_ae_eq_map_of_isMaximalPartialDisintegration hG hg hι hE coe_boundedlyFiniteVersion_dirac_univ
      (restrict_map_swap_compoundCampbellMeasure_univ_eq_one hξ)] with ν hν
    rw [Kernel.restrict_apply, hν, Kernel.map_apply _ hι.measurable]
  have hmap : ((P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g).map
        (Prod.map id fun s ↦ (Measure.dirac s).boundedlyFiniteVersion) =
      ((reducedCampbellMeasure ξ P).map Prod.swap).map (Prod.map id fun s ↦ (Measure.dirac s).boundedlyFiniteVersion) := by
    rw [← Measure.compProd_map hι.measurable, ← Measure.compProd_congr hae, compProd_kernel_restrict, h,
      restrict_map_swap_compoundCampbellMeasure_univ_eq_one hξ]
  rw [← hidι.comap_map ((P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g), hmap, hidι.comap_map]

/-- [kallenberg2021], Lemma 31.17 (ii): for a simple point process that satisfies condition (Σ),
equality holds in the relations (9) and (10) that define the Gibbs and Papangelou kernels: they
disintegrate the whole compound and reduced Campbell measures. -/
theorem compProd_gibbsKernel_eq_and_compProd_papangelouKernel_eq (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hpos : HasPosCondVoidProb ξ P) (hG : IsGibbsKernel G ξ P)
    (hg : IsPapangelouKernel g ξ P) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G = (compoundCampbellMeasure ξ P).map Prod.swap ∧
      (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g = (reducedCampbellMeasure ξ P).map Prod.swap :=
  have h := compProd_gibbsKernel_eq hξ hsimple hpos hG
  ⟨h, compProd_papangelouKernel_eq_of_compProd_gibbsKernel_eq hξ hG hg h⟩

/-- The second equality of Lemma 31.17 (ii) of [kallenberg2021], without a Gibbs kernel in the
statement: for a simple point process that satisfies condition (Σ), a Papangelou kernel
disintegrates the whole reduced Campbell measure. -/
theorem compProd_papangelouKernel_eq (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hpos : HasPosCondVoidProb ξ P) (hg : IsPapangelouKernel g ξ P) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g = (reducedCampbellMeasure ξ P).map Prod.swap := by
  obtain ⟨G, hG⟩ := (exists_isGibbsKernel_and_ae_eq hξ).1
  exact (compProd_gibbsKernel_eq_and_compProd_papangelouKernel_eq hξ hsimple hpos hG hg).2

/-- Used for Theorem 31.18 of [kallenberg2021], the integral form of `compProd_papangelouKernel_eq`:
for a simple point process that satisfies condition (Σ), with Papangelou kernel `g`,
`E ∫ F(s, ξ - δ_s) ξ(ds) = E ∫ F(s, ξ) g(ξ, ds)` for all measurable `F ≥ 0`. -/
theorem lintegral_sub_dirac_eq_lintegral_papangelouKernel (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hpos : HasPosCondVoidProb ξ P) (hg : IsPapangelouKernel g ξ P) {F : S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ s, F (s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion) ∂(ξ ω) ∂P =
      ∫⁻ ω, ∫⁻ s, F (s, (ξ ω).boundedlyFiniteVersion) ∂(g (ξ ω).boundedlyFiniteVersion) ∂P := by
  have hgs : IsSFiniteKernel g := hg.isSFiniteKernel
  have hV : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hF' : Measurable fun z : BoundedlyFiniteMeasure S × S ↦ F z.swap := hF.comp measurable_swap
  have h := congrArg (fun ρ ↦ ∫⁻ z, F z.swap ∂ρ) (compProd_papangelouKernel_eq hξ hsimple hpos hg)
  simp only [Measure.lintegral_compProd hF', lintegral_map hF' measurable_swap, Prod.swap_swap, Prod.swap_prod_mk] at h
  have hint : Measurable fun ν : BoundedlyFiniteMeasure S ↦ ∫⁻ s, F (s, ν) ∂(g ν) := hF'.lintegral_kernel_prod_right'
  rw [lintegral_map hint hV, lintegral_reducedCampbellMeasure hξ hF] at h
  exact h.symm

end Equality

end Kallenberg.Internal.PalmMeasures
