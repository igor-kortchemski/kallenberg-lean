/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.Kernels
public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmMeasureVersion
public import Kallenberg.Internal.PalmMeasures.PalmDeletion
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.MeasurablePointDeletions
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Palm-Gibbs duality for finite point processes

Proof of Proposition 31.19 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`.
For a finite point process, the compound Campbell measure is symmetric, so the reduced Palm kernel
and the Gibbs kernel are proportional. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Symmetry of the deletions and deletion of no point -/

section Deletions

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- For finitely many atoms, the exchange of the removed and of the remaining points preserves the
measure of the deletions. -/
theorem map_swap_deletionsOfAtoms {ι : Type*} [Finite ι] (σ : ι → S) :
    (Measure.deletionsOfAtoms σ).map Prod.swap = Measure.deletionsOfAtoms σ := by
  classical
  have := Fintype.ofFinite ι
  have hsum : ∀ J : Finset ι, (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)) = ∑ i ∈ Jᶜ, Measure.dirac (σ i) := by
    intro J
    rw [Measure.sum_fintype]
    exact (Finset.sum_subtype Jᶜ (fun i ↦ Finset.mem_compl) fun i ↦ Measure.dirac (σ i)).symm
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF measurable_swap, lintegral_deletionsOfAtoms σ (F := fun z ↦ F z.swap) (hF.comp measurable_swap),
    lintegral_deletionsOfAtoms σ hF, ← (Function.Involutive.toPerm (compl : Finset ι → Finset ι) compl_involutive).tsum_eq]
  refine tsum_congr fun J ↦ ?_
  simp only [Function.Involutive.coe_toPerm, hsum, compl_compl, Prod.swap_prod_mk]

/-- For a finite point measure, the exchange of the removed and of the remaining points preserves
the measure of the deletions. -/
theorem map_swap_finiteDeletions [LocalizedSpace S] [StandardBorelSpace S] {μ : Measure S} (hb : μ.IsBoundedlyFinite)
    (hp : μ.IsPointMeasure) (hfin : μ Set.univ < ∞) : μ.finiteDeletions.map Prod.swap = μ.finiteDeletions := by
  obtain ⟨ι, _, σ, rfl⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have hι : Finite ι := by
    rw [Internal.PointProcesses.sum_dirac_apply_eq_encard σ MeasurableSet.univ, ENat.toENNReal_lt_top, Set.encard_lt_top_iff] at hfin
    exact Set.finite_univ_iff.1 (by simpa using hfin)
  rw [finiteDeletions_sum_dirac σ hb]
  exact map_swap_deletionsOfAtoms σ

/-- There is exactly one way to remove no point from a point measure, and then the whole measure
remains. -/
theorem finiteDeletions_fst_eq_zero_inter [LocalizedSpace S] [StandardBorelSpace S] {μ : Measure S} (hb : μ.IsBoundedlyFinite)
    (hp : μ.IsPointMeasure) {A : Set (BoundedlyFiniteMeasure S)} (hA : MeasurableSet A) :
    μ.finiteDeletions ({μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} ×ˢ A) = A.indicator 1 μ.boundedlyFiniteVersion := by
  classical
  obtain ⟨ι, _, σ, rfl⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have hm : MeasurableSet ({μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} ×ˢ A) := measurableSet_coe_eq_zero.prod hA
  rw [finiteDeletions_sum_dirac σ hb, Measure.deletionsOfAtoms, Measure.sum_apply _ hm, tsum_eq_single ∅]
  · have hz : ((0 : Measure S).boundedlyFiniteVersion : Measure S) = 0 := Internal.VagueConvergence.coe_boundedlyFiniteVersion_zero
    have hs : (Measure.sum fun i : {i // i ∉ (∅ : Finset ι)} ↦ Measure.dirac (σ i)) = Measure.sum fun i ↦ Measure.dirac (σ i) :=
      Measure.sum_comp_equiv (Equiv.subtypeUnivEquiv fun i ↦ Finset.notMem_empty i) fun i ↦ Measure.dirac (σ i)
    rw [Measure.dirac_apply' _ hm, Finset.sum_empty, hs]
    by_cases h : (Measure.sum fun i ↦ Measure.dirac (σ i)).boundedlyFiniteVersion ∈ A
    · have hmem : ((0 : Measure S).boundedlyFiniteVersion, (Measure.sum fun i ↦ Measure.dirac (σ i)).boundedlyFiniteVersion) ∈
          {μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} ×ˢ A := ⟨hz, h⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' ↦ h h'.2]
  · intro J hJ
    rw [Measure.dirac_apply' _ hm]
    refine Set.indicator_of_notMem (fun h ↦ hJ ?_) _
    have h1 : (∑ i ∈ J, Measure.dirac (σ i)) = 0 := (coe_boundedlyFiniteVersion_finsetSum_dirac σ J).symm.trans h.1
    exact Finset.eq_empty_of_forall_notMem fun i hi ↦
      (finsetSum_dirac_eq_zero_iff σ J MeasurableSet.univ).1 (by rw [h1]; rfl) i hi (Set.mem_univ _)

end Deletions

/-! ### The compound Campbell measure of a finite point process -/

section Campbell

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
  [LocalizedSpace S] {ξ : Ω → Measure S}

/-- The compound Campbell measure of an almost surely finite point process is symmetric. -/
theorem map_swap_compoundCampbellMeasure (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞) :
    (compoundCampbellMeasure ξ P).map Prod.swap = compoundCampbellMeasure ξ P := by
  ext A hA
  rw [Measure.map_apply measurable_swap hA, compoundCampbellMeasure,
    Measure.bind_apply (measurable_swap hA) (aemeasurable_finiteDeletions hξ), Measure.bind_apply hA (aemeasurable_finiteDeletions hξ)]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure, hfin] with ω hb hp hω
  rw [← Measure.map_apply measurable_swap hA, map_swap_finiteDeletions hb hp hω]

/-- On the event that no point is removed, the compound Campbell measure is the law of the point
process. -/
theorem compoundCampbellMeasure_fst_eq_zero_inter (hξ : IsPointProcess ξ P) {A : Set (BoundedlyFiniteMeasure S)}
    (hA : MeasurableSet A) :
    compoundCampbellMeasure ξ P ({μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} ×ˢ A) =
      P.map (fun ω ↦ (ξ ω).boundedlyFiniteVersion) A := by
  have hv : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  rw [compoundCampbellMeasure, Measure.bind_apply (measurableSet_coe_eq_zero.prod hA) (aemeasurable_finiteDeletions hξ),
    Measure.map_apply hv hA, ← lintegral_indicator_one (hv hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
  exact finiteDeletions_fst_eq_zero_inter hb hp hA

/-- For an almost surely finite point process, on the event that no point remains, the compound
Campbell measure is the law of the point process. -/
theorem compoundCampbellMeasure_inter_snd_eq_zero (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞)
    {A : Set (BoundedlyFiniteMeasure S)} (hA : MeasurableSet A) :
    compoundCampbellMeasure ξ P (A ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0}) =
      P.map (fun ω ↦ (ξ ω).boundedlyFiniteVersion) A := by
  rw [← compoundCampbellMeasure_fst_eq_zero_inter hξ hA, ← map_swap_compoundCampbellMeasure hξ hfin,
    Measure.map_apply measurable_swap (hA.prod measurableSet_coe_eq_zero), Set.preimage_swap_prod,
    map_swap_compoundCampbellMeasure hξ hfin]

/-- For an almost surely finite point process with reduced Palm kernel `Q`, the law of the process
has the density `μ ↦ Q(μ, {0})` with respect to the supporting measure. -/
theorem map_boundedlyFiniteVersion_eq_withDensity (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) :
    P.map (fun ω ↦ (ξ ω).boundedlyFiniteVersion) = ν.withDensity fun μ ↦ Q μ {μ | (μ : Measure S) = 0} := by
  have := hQ.sigmaFinite
  have := hQ.isSFiniteKernel
  ext A hA
  rw [← compoundCampbellMeasure_inter_snd_eq_zero hξ hfin hA, hQ.compoundCampbellMeasure_eq,
    Measure.compProd_apply_prod hA measurableSet_coe_eq_zero, withDensity_apply _ hA]

omit [StandardBorelSpace S] [LocalizedSpace S] in
/-- A jointly σ-finite kernel, for instance a reduced Palm kernel, gives a finite mass to the zero
measure. -/
theorem reducedPalmKernel_coe_eq_zero_ne_top {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}
    (hQ : Kernel.IsJointlySigmaFinite Q) (μ : BoundedlyFiniteMeasure S) : Q μ {μ | (μ : Measure S) = 0} ≠ ∞ := by
  obtain ⟨f, hf, hpos, hfin⟩ := hQ
  have hz : ((0 : Measure S).boundedlyFiniteVersion : Measure S) = 0 := Internal.VagueConvergence.coe_boundedlyFiniteVersion_zero
  have hset : {μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} = {(0 : Measure S).boundedlyFiniteVersion} := by
    ext x
    exact ⟨fun h ↦ Subtype.ext ((show (x : Measure S) = 0 from h).trans hz.symm), fun h ↦ by rw [Set.mem_singleton_iff.1 h]; exact hz⟩
  intro htop
  have hle := setLIntegral_le_lintegral (μ := Q μ) {(0 : Measure S).boundedlyFiniteVersion} fun x ↦ f (μ, x)
  rw [lintegral_singleton' (f := fun x ↦ f (μ, x)) (hf.comp measurable_prodMk_left), ← hset, htop, ENNReal.mul_top (hpos _).ne'] at hle
  exact (hfin μ).not_ge hle

end Campbell

/-! ### Palm-Gibbs duality -/

section Duality

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}

omit [IsProbabilityMeasure P] in
/-- Step for Proposition 31.19 of [kallenberg2021]: Palm-Gibbs duality for almost every value of the
point process. It does not use that `P` is a probability measure. -/
private theorem ae_map_gibbsKernel_eq_normalized_reducedPalmKernel (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞)
    (hG : IsGibbsKernel G ξ P)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) :
    ∀ᵐ μ ∂(P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion), Q μ {μ | (μ : Measure S) = 0} ≠ 0 ∧
      Q μ {μ | (μ : Measure S) = 0} ≠ ∞ ∧ G μ = (Q μ {μ | (μ : Measure S) = 0})⁻¹ • Q μ := by
  classical
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  have := hQ.sigmaFinite
  have := hQ.isSFiniteKernel
  have := hG.isSFiniteKernel
  let q : BoundedlyFiniteMeasure S → ℝ≥0∞ := fun μ ↦ Q μ {μ | (μ : Measure S) = 0}
  have hqm : Measurable q := Q.measurable_coe measurableSet_coe_eq_zero
  have hqtop : ∀ μ, q μ ≠ ∞ := reducedPalmKernel_coe_eq_zero_ne_top hQ.isJointlySigmaFinite
  have hL : P.map (fun ω ↦ (ξ ω).boundedlyFiniteVersion) = ν.withDensity q := map_boundedlyFiniteVersion_eq_withDensity hξ hfin hQ
  have hC : (compoundCampbellMeasure ξ P).map Prod.swap = ν ⊗ₘ Q :=
    (map_swap_compoundCampbellMeasure hξ hfin).trans hQ.compoundCampbellMeasure_eq
  have hpos : ∀ᵐ μ ∂ν.withDensity q, q μ ≠ 0 := by
    rw [ae_withDensity_iff hqm]
    exact ae_of_all _ fun μ h ↦ h
  -- the upper bound for `G`
  have hqm' : Measurable (Function.uncurry fun (μ _ : BoundedlyFiniteMeasure S) ↦ q μ) := hqm.comp measurable_fst
  have : IsSFiniteKernel (G.withDensity fun μ _ ↦ q μ) := Kernel.IsSFiniteKernel.withDensity _ fun μ _ ↦ hqtop μ
  have hupper : ∀ᵐ μ ∂ν, q μ • G μ ≤ Q μ := by
    obtain ⟨f, hf, hfpos, hffin⟩ := hQ.isJointlySigmaFinite
    have hle : ν ⊗ₘ (G.withDensity fun μ _ ↦ q μ) ≤ ν ⊗ₘ Q := by
      rw [Measure.compProd_withDensity hqm', ← Measure.withDensity_compProd hqm, ← hL, ← hC]
      exact hG.compProd_le
    filter_upwards [Internal.Measure.ae_le_of_compProd_le_of_density f hf hfpos hffin hle] with μ hμ
    rwa [Kernel.withDensity_apply _ hqm', withDensity_const] at hμ
  -- the lower bound for `G`
  let c : BoundedlyFiniteMeasure S → ℝ≥0∞ := fun μ ↦ if q μ = 0 then 0 else (q μ)⁻¹
  have hcm : Measurable c := Measurable.ite (hqm (measurableSet_singleton 0)) measurable_const hqm.inv
  have hcm' : Measurable (Function.uncurry fun (μ _ : BoundedlyFiniteMeasure S) ↦ c μ) := hcm.comp measurable_fst
  have hctop : ∀ μ, c μ ≠ ∞ := by
    intro μ
    by_cases h : q μ = 0
    · simp [c, h]
    · simp [c, h]
  have hqc : ∀ μ, q μ * c μ ≤ 1 := by
    intro μ
    by_cases h : q μ = 0
    · simp [h]
    · simp only [c, ite_eq_right h]
      exact ENNReal.mul_inv_le_one _
  have : IsSFiniteKernel (Q.withDensity fun μ _ ↦ c μ) := Kernel.IsSFiniteKernel.withDensity _ fun μ _ ↦ hctop μ
  have hlower : ∀ᵐ μ ∂ν.withDensity q, c μ • Q μ ≤ G μ := by
    have hle : (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ (Q.withDensity fun μ _ ↦ c μ) ≤
        (compoundCampbellMeasure ξ P).map Prod.swap := by
      rw [hL, hC, Measure.withDensity_compProd_withDensity hqm hcm']
      exact Internal.Measure.withDensity_le_self_of_le_one fun x ↦ hqc x.1
    have h := hG.ae_le_of_compProd_le _ inferInstance hle
    rw [hL] at h
    filter_upwards [h] with μ hμ
    rwa [Kernel.withDensity_apply _ hcm', withDensity_const] at hμ
  rw [hL]
  filter_upwards [hpos, hlower, (withDensity_absolutelyContinuous ν q).ae_le hupper] with μ h0 hl hu
  refine ⟨h0, hqtop μ, le_antisymm ?_ ?_⟩
  · refine Measure.le_iff'.2 fun A ↦ ?_
    have hA : q μ * G μ A ≤ Q μ A := hu A
    change G μ A ≤ (q μ)⁻¹ * Q μ A
    calc G μ A = (q μ)⁻¹ * (q μ * G μ A) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (hqtop μ), one_mul]
      _ ≤ (q μ)⁻¹ * Q μ A := by gcongr
  · simpa only [c, ite_eq_right h0] using hl

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Proposition 31.19: for a point process `ξ` that is almost surely finite, with
Gibbs kernel `G` and reduced Palm kernel `Q`, almost surely `0 < Q(ξ, {0}) < ∞` and
`G(ξ, ·) = Q(ξ, ·) / Q(ξ, {0})`. -/
theorem ae_gibbsKernel_eq_normalized_reducedPalmKernel (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞) (hG : IsGibbsKernel G ξ P)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) :
    ∀ᵐ ω ∂P, Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0} ≠ 0 ∧ Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0} ≠ ∞ ∧
      G (ξ ω).boundedlyFiniteVersion =
        (Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0})⁻¹ • Q (ξ ω).boundedlyFiniteVersion :=
  ae_of_ae_map (Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).aemeasurable
    (ae_map_gibbsKernel_eq_normalized_reducedPalmKernel hξ hfin hG hQ)

end Duality

end Kallenberg.Internal.PalmMeasures
