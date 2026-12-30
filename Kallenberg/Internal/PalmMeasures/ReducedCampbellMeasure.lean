/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.PalmDeletion
public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.MeasurablePointDeletions

/-! # The reduced Campbell measure is the part with one deleted point

Integrals against the reduced Campbell measure, and a check of the definitions in
`Kallenberg.PalmMeasures.CompoundCampbell`: when exactly one point is removed, the compound Campbell
measure is an image of the reduced one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S]

/-- The boundedly finite version of a measure minus a Dirac mass is jointly measurable in the
measure and the point. -/
theorem measurable_boundedlyFiniteVersion_sub_dirac [Bornology S] [LocalizedSpace S] [MeasurableEq S] :
    Measurable fun p : BoundedlyFiniteMeasure S × S ↦
      ((p.1 : Measure S) - Measure.dirac p.2).boundedlyFiniteVersion := by
  refine Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
    (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  have ht : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S |
      q.2 ∈ A ∧ q.2 ≠ q.1.2} := by
    exact (measurable_snd hA).inter
      (((measurable_snd).prodMk (measurable_snd.comp measurable_fst)) measurableSet_diagonal).compl
  have hEval := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hmeas := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := (BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.fst measurable_fst) ht
  have hfirst : Measurable fun p : BoundedlyFiniteMeasure S × S ↦
      (p.1 : Measure S) (A ∩ {p.2}ᶜ) := by
    convert hmeas using 1
    funext p
    change (p.1 : Measure S) (A ∩ {p.2}ᶜ) =
      (p.1 : Measure S) (Prod.mk p ⁻¹' {q | q.2 ∈ A ∧ q.2 ≠ q.1.2})
    congr 1
  simp_rw [sub_dirac_eq_restrict_compl_add_smul, Measure.add_apply, Measure.restrict_apply hA,
    Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  exact hfirst.add ((Kallenberg.Internal.Measure.measurable_apply_singleton.sub measurable_const).mul
    ((measurable_const.indicator hA).comp measurable_snd))

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [Bornology S] [LocalizedSpace S] [MeasurableSpace T] {ξ : Ω → Measure S}

/-- Mapping the evaluation kernel through a point-dependent measurable mark is measurable. -/
theorem measurable_map_prodMk_evalKernelComap (hξ : Measurable ξ)
    {η : Ω × S → T} (hη : Measurable η) :
    Measurable fun ω ↦ (evalKernelComap ξ hξ ω).map fun s ↦ (s, η (ω, s)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let F : Ω × S → ℝ≥0∞ := fun p ↦ (A.indicator (1 : S × T → ℝ≥0∞)) (p.2, η p)
  have hF : Measurable F :=
    ((measurable_const : Measurable fun _ : S × T ↦ (1 : ℝ≥0∞)).indicator hA).comp
      (measurable_snd.prodMk hη)
  have hInt : Measurable fun ω ↦ ∫⁻ s, F (ω, s) ∂(evalKernelComap ξ hξ ω) :=
    measurable_lintegral_evalKernelComap hξ hF
  have hEq : (fun ω ↦ ((evalKernelComap ξ hξ ω).map (fun s ↦ (s, η (ω, s)))) A) =
      fun ω ↦ ∫⁻ s, F (ω, s) ∂(evalKernelComap ξ hξ ω) := by
    funext ω
    have hf : Measurable (fun s : S ↦ (s, η (ω, s))) :=
      measurable_id.prodMk (hη.comp (measurable_const.prodMk measurable_id))
    rw [Measure.map_apply (f := fun s : S ↦ (s, η (ω, s))) hf hA]
    have hfun : (fun s : S ↦ (A.indicator (1 : S × T → ℝ≥0∞)) (s, η (ω, s))) =
        ((fun s : S ↦ (s, η (ω, s))) ⁻¹' A).indicator 1 := by
      funext s
      by_cases hs : (s, η (ω, s)) ∈ A <;> simp [Set.indicator, hs]
    rw [hfun, lintegral_indicator_one (hA.preimage hf)]
  rw [hEq]
  exact hInt

/-- The kernel used to define the reduced Campbell measure is almost everywhere measurable along a
point process. -/
theorem aemeasurable_map_sub_dirac [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    AEMeasurable (fun ω ↦ (ξ ω).map fun s ↦
      (s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion)) P := by
  let η : Ω × S → BoundedlyFiniteMeasure S := fun p ↦
    (((ξ p.1).boundedlyFiniteVersion : Measure S) - Measure.dirac p.2).boundedlyFiniteVersion
  have hη : Measurable η := by
    apply Measurable.comp
      (g := fun p : BoundedlyFiniteMeasure S × S ↦
        ((p.1 : Measure S) - Measure.dirac p.2).boundedlyFiniteVersion)
      (f := fun p : Ω × S ↦ ((ξ p.1).boundedlyFiniteVersion, p.2))
    · exact measurable_boundedlyFiniteVersion_sub_dirac
    · exact (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
        (hξ.measurable.comp measurable_fst)).prodMk measurable_snd
  have hmeas : Measurable (fun ω ↦ (evalKernelComap ξ hξ.measurable ω).map fun s ↦ (s, η (ω, s))) :=
    measurable_map_prodMk_evalKernelComap (ξ := ξ) (η := η) hξ.measurable hη
  refine (aemeasurable_congr ?_).2 hmeas.aemeasurable
  filter_upwards [hξ.ae_isBoundedlyFinite, evalKernelComap_ae_eq hξ.toIsRandomMeasure] with ω hb hK
  rw [hK]
  simp only [η, Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb]

/-- Integrating against the reduced Campbell measure averages the integral against the point process
of the function evaluated after deleting the integration point. -/
theorem lintegral_reducedCampbellMeasure [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    {F : S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(reducedCampbellMeasure ξ P) =
      ∫⁻ ω, ∫⁻ s, F (s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion) ∂(ξ ω) ∂P := by
  rw [reducedCampbellMeasure, Measure.lintegral_bind (aemeasurable_map_sub_dirac hξ) hF.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hb
  have hsub : Measurable (fun s : S ↦
      (((ξ ω).boundedlyFiniteVersion : Measure S) - Measure.dirac s).boundedlyFiniteVersion) := by
    apply Measurable.comp
      (g := fun p : BoundedlyFiniteMeasure S × S ↦
        ((p.1 : Measure S) - Measure.dirac p.2).boundedlyFiniteVersion)
      (f := fun s : S ↦ ((ξ ω).boundedlyFiniteVersion, s))
    · exact measurable_boundedlyFiniteVersion_sub_dirac
    · exact measurable_const.prodMk measurable_id
  have hμ : Measurable fun s : S ↦
      (s, (((ξ ω).boundedlyFiniteVersion : Measure S) - Measure.dirac s).boundedlyFiniteVersion) :=
    measurable_id.prodMk hsub
  rw [← Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb]
  exact lintegral_map hF hμ

private theorem measurableSet_removed_mass_eq_one :
    MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.1 : Measure S) Set.univ = 1} := by
  exact measurableSet_eq_fun
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst)) measurable_const

/-- The one-point part of `deletionsOfAtoms` is the sum over the indices, with the remaining
measure given by subtraction of the corresponding Dirac mass. -/
theorem lintegral_restrict_deletionsOfAtoms {ι : Type*} [Countable ι] (σ : ι → S)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.deletionsOfAtoms σ).restrict
        {z | (z.1 : Measure S) Set.univ = 1} =
      ∑' i, F ((Measure.dirac (σ i)).boundedlyFiniteVersion,
        ((Measure.sum fun j ↦ Measure.dirac (σ j)) - Measure.dirac (σ i)).boundedlyFiniteVersion) := by
  classical
  rw [← lintegral_indicator measurableSet_removed_mass_eq_one,
    lintegral_deletionsOfAtoms σ (hF.indicator measurableSet_removed_mass_eq_one)]
  let removed : Finset ι → BoundedlyFiniteMeasure S := fun J ↦
    (∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion
  let remaining : Finset ι → BoundedlyFiniteMeasure S := fun J ↦
    (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion
  have hmass (J : Finset ι) : ((removed J : BoundedlyFiniteMeasure S) : Measure S) Set.univ =
      (J.card : ℝ≥0∞) := by
    change (((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion :
      BoundedlyFiniteMeasure S) : Measure S) Set.univ = (J.card : ℝ≥0∞)
    rw [coe_boundedlyFiniteVersion_finsetSum_dirac, Measure.finsetSum_apply]
    simp
  let Q : Set (Finset ι) := {J | ((removed J : BoundedlyFiniteMeasure S) : Measure S) Set.univ = 1}
  have hremaining (i : ι) : remaining {i} =
      ((Measure.sum fun j ↦ Measure.dirac (σ j)) - Measure.dirac (σ i)).boundedlyFiniteVersion := by
    apply congrArg Measure.boundedlyFiniteVersion
    have hadd : (Measure.sum fun j : {j // j ∉ ({i} : Finset ι)} ↦ Measure.dirac (σ j)) +
        Measure.dirac (σ i) = Measure.sum fun j ↦ Measure.dirac (σ j) := by
      rw [add_comm]
      simpa only [Finset.sum_singleton] using finsetSum_dirac_add_sum_dirac σ {i}
    calc
      (Measure.sum fun j : {j // j ∉ ({i} : Finset ι)} ↦ Measure.dirac (σ j)) =
          (Measure.sum fun j : {j // j ∉ ({i} : Finset ι)} ↦ Measure.dirac (σ j)) +
            Measure.dirac (σ i) - Measure.dirac (σ i) := (Measure.add_sub_cancel).symm
      _ = (Measure.sum fun j ↦ Measure.dirac (σ j)) - Measure.dirac (σ i) := by rw [hadd]
  let e : ι ≃ Q := Equiv.ofBijective
    (fun i : ι ↦ (⟨{i}, by
      change ((removed {i} : BoundedlyFiniteMeasure S) : Measure S) Set.univ = 1
      rw [hmass]
      simp⟩ : Q)) (by
      constructor
      · intro i j hij
        have h := congrArg Subtype.val hij
        simpa using h
      · intro J
        have hc : J.1.card = 1 := by
          have hc' : (J.1.card : ℝ≥0∞) = 1 := (hmass J.1).symm.trans J.2
          exact_mod_cast hc'
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
        exact ⟨i, Subtype.ext hi.symm⟩)
  have hterms : (∑' J : Finset ι,
      {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
        (z.1 : Measure S) Set.univ = 1}.indicator F (removed J, remaining J)) =
      ∑' J : Finset ι, Q.indicator (fun J ↦ F (removed J, remaining J)) J := by
    apply tsum_congr
    intro J
    by_cases hJ : J ∈ Q
    · change ((removed J : BoundedlyFiniteMeasure S) : Measure S) Set.univ = 1 at hJ
      simp [Q, hJ]
    · change ¬((removed J : BoundedlyFiniteMeasure S) : Measure S) Set.univ = 1 at hJ
      simp [Q, hJ]
  rw [hterms, ← tsum_subtype, ← e.tsum_eq]
  apply tsum_congr
  intro i
  change F (removed {i}, remaining {i}) = _
  simp only [removed, Finset.sum_singleton, hremaining]

/-- Check of `compoundCampbellMeasure` and `reducedCampbellMeasure`: when one point is removed, the
compound Campbell measure is the image of the reduced one under `(s, μ) ↦ (δ_s, μ)`. -/
theorem restrict_compoundCampbellMeasure_eq_map_reducedCampbellMeasure [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    (compoundCampbellMeasure ξ P).restrict {z | (z.1 : Measure S) Set.univ = 1} =
      (reducedCampbellMeasure ξ P).map fun z ↦ ((Measure.dirac z.1).boundedlyFiniteVersion, z.2) := by
  have hE := measurableSet_removed_mass_eq_one (S := S)
  have hg : Measurable (fun z : S × BoundedlyFiniteMeasure S ↦
      ((Measure.dirac z.1).boundedlyFiniteVersion, z.2)) :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
      (Measure.measurable_dirac.comp measurable_fst)).prodMk measurable_snd
  refine (Measure.ext_iff_lintegral _).2 fun F hF ↦ ?_
  rw [← lintegral_indicator hE,
    lintegral_compoundCampbellMeasure hξ (hF.indicator hE),
    lintegral_map hF hg, lintegral_reducedCampbellMeasure hξ
      (F := fun z ↦ F ((Measure.dirac z.1).boundedlyFiniteVersion, z.2)) (hF.comp hg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
  obtain ⟨ι, _, σ, hσ⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have hσbf : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite := by
    rw [hσ]
    exact hb
  rw [← hσ, finiteDeletions_sum_dirac σ hσbf, lintegral_indicator hE,
    lintegral_restrict_deletionsOfAtoms σ hF,
    lintegral_sum_measure]
  apply tsum_congr
  intro i
  exact (lintegral_dirac (σ i) (fun s : S ↦ F ((Measure.dirac s).boundedlyFiniteVersion,
    ((Measure.sum fun j ↦ Measure.dirac (σ j)) - Measure.dirac s).boundedlyFiniteVersion))).symm

end Kallenberg.Internal.PalmMeasures
