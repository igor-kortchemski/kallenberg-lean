/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.Internal.Conditioning.Disintegration
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.LimitTheorems.StrongLaws

/-! # Auxiliary results ([kallenberg2021], 8.16–8.20)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.Disintegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Conditioning

section Base

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} {T : Type w} {U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]

/-- If the conditional law of `Y` given `(X, Z)` is a kernel of `X` alone, then `Y` and `Z` are
conditionally independent given `X`. -/
theorem condIndepField_of_hasCondDistrib_prodMkRight {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {μ : Kernel S T} [IsMarkovKernel μ]
    (h : HasCondDistrib Y (fun ω ↦ (X ω, Z ω)) (μ.prodMkRight U) P) :
    CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance) (MeasurableSpace.comap Z inferInstance) P := by
  have hYcond : HasCondDistrib Y X μ P := by
    have h' := h.comp_right (f := Prod.fst) (hf := measurable_fst)
    simpa [Function.comp_def] using h'
  have hYgivenX : ∀ {C : Set T}, MeasurableSet C →
      P⟦Y ⁻¹' C | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] fun ω ↦ (μ (X ω)).real C :=
    fun {C} hC ↦ condExp_indicator_ae_eq_of_disintegration hX hY hYcond.map_eq hC
  have hYgivenXZ : ∀ {C : Set T}, MeasurableSet C →
      P⟦Y ⁻¹' C | MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] fun ω ↦ (μ (X ω)).real C := by
    intro C hC
    let XZ : Ω → S × U := fun ω ↦ (X ω, Z ω)
    have hXZ : Measurable XZ := hX.prodMk hZ
    have hdis := condExp_indicator_ae_eq_of_disintegration hXZ hY h.map_eq hC
    have hcomap : MeasurableSpace.comap XZ inferInstance =
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance := by
      change (MeasurableSpace.prod (inferInstance : MeasurableSpace S)
        (inferInstance : MeasurableSpace U)).comap (fun ω ↦ (X ω, Z ω)) = _
      rw [MeasurableSpace.comap_prodMk, sup_comm]
    rw [hcomap] at hdis
    refine hdis.trans ?_
    filter_upwards with ω
    rfl
  rw [← condIndepField_comm]
  refine (condIndepField_iff_condExp_sup_ae_eq hZ.comap_le hX.comap_le hY.comap_le).2 ?_
  intro H hH
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hH
  exact (hYgivenXZ hC).trans (hYgivenX hC).symm

/-- Converse: if `Y` and `Z` are conditionally independent given `X`, and the conditional law of
`Y` given `X` is `μ`, then the conditional law of `Y` given `(X, Z)` is `μ`. -/
theorem hasCondDistrib_prodMkRight_of_condIndepField {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {μ : Kernel S T} [IsMarkovKernel μ]
    (hYcond : HasCondDistrib Y X μ P)
    (hind : CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance) (MeasurableSpace.comap Z inferInstance) P) :
    HasCondDistrib Y (fun ω ↦ (X ω, Z ω)) (μ.prodMkRight U) P := by
  let XZ : Ω → S × U := fun ω ↦ (X ω, Z ω)
  have hXZ : Measurable XZ := hX.prodMk hZ
  have hYgivenX : ∀ {B : Set T}, MeasurableSet B →
      P⟦Y ⁻¹' B | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] fun ω ↦ (μ (X ω)).real B :=
    fun {B} hB ↦ condExp_indicator_ae_eq_of_disintegration hX hY hYcond.map_eq hB
  have hind' : CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Z inferInstance) (MeasurableSpace.comap Y inferInstance) P :=
    condIndepField_comm.mp hind
  have hYgivenXZ : ∀ {B : Set T}, MeasurableSet B →
      P⟦Y ⁻¹' B | MeasurableSpace.comap XZ inferInstance⟧ =ᵐ[P]
        fun ω ↦ (μ (X ω)).real B := by
    intro B hB
    have hcomap : MeasurableSpace.comap XZ inferInstance =
        MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap Z inferInstance := by
      change (MeasurableSpace.prod (inferInstance : MeasurableSpace S)
        (inferInstance : MeasurableSpace U)).comap (fun ω ↦ (X ω, Z ω)) = _
      rw [MeasurableSpace.comap_prodMk]
    rw [hcomap]
    have h8 := (condIndepField_iff_condExp_sup_ae_eq hZ.comap_le hX.comap_le hY.comap_le).1 hind'
      (Y ⁻¹' B) ((MeasurableSpace.measurableSet_comap).2 ⟨B, hB, rfl⟩)
    -- h8 : P⟦Y ⁻¹' B | comap Z ⊔ comap X⟧ =ᵐ P⟦Y ⁻¹' B | comap X⟧
    have h' : (MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap Z inferInstance) =
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance := by
      rw [sup_comm]
    rw [h']
    exact h8.trans (hYgivenX hB)
  refine ⟨hXZ.prodMk hY |>.aemeasurable, ?_⟩
  -- equality of measures
  change P.map (fun ω ↦ (XZ ω, Y ω)) = (P.map XZ) ⊗ₘ μ.prodMkRight U
  symm
  refine Measure.ext_prod₃' (μ := (P.map XZ) ⊗ₘ μ.prodMkRight U) ?_
  intro A C B hA hC hB
  -- write both sides via real measures
  let ν : Measure (S × U) := P.map XZ
  let κ : Kernel (S × U) T := μ.prodMkRight U
  let A' : Set (S × U) := A ×ˢ C
  have hA' : MeasurableSet A' := hA.prod hC
  have hR : (((P.map XZ) ⊗ₘ κ) ((A' ×ˢ B))).toReal =
      ∫ ω in XZ ⁻¹' A', (μ (X ω)).real B ∂P := by
    have h1 : (((P.map XZ) ⊗ₘ κ).real (A' ×ˢ B)) =
        ∫ x in A', (κ x).real B ∂(P.map XZ) :=
      (setIntegral_real_compProd_prod hA' hB).symm
    have h2 : ∫ x in A', (κ x).real B ∂(P.map XZ) =
        ∫ ω in XZ ⁻¹' A', (μ (X ω)).real B ∂P := by
      have hg_meas : Measurable (fun x : S × U ↦ (κ x).real B) :=
        (Kernel.measurable_coe κ hB).ennreal_toReal
      rw [setIntegral_map hA' hg_meas.aestronglyMeasurable hXZ.aemeasurable]
      refine setIntegral_congr_fun (hXZ hA') fun ω _ ↦ ?_
      rfl
    exact h1.trans h2
  have hL : ((P.map (fun ω ↦ (XZ ω, Y ω))) ((A' ×ˢ B))).toReal =
      ∫ ω in XZ ⁻¹' A', (μ (X ω)).real B ∂P := by
    have hmap : (P.map (fun ω ↦ (XZ ω, Y ω))) (A' ×ˢ B) =
        P (XZ ⁻¹' A' ∩ Y ⁻¹' B) := by
      rw [Measure.map_apply (hXZ.prodMk hY) (hA'.prod hB)]
      rfl
    have hreal : ((P.map (fun ω ↦ (XZ ω, Y ω))) (A' ×ˢ B)).toReal =
        P.real (XZ ⁻¹' A' ∩ Y ⁻¹' B) := by
      rw [hmap]
      rfl
    rw [hreal]
    have hcondint : ∫ ω in XZ ⁻¹' A', (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in XZ ⁻¹' A', (P⟦Y ⁻¹' B | MeasurableSpace.comap XZ inferInstance⟧) ω ∂P := by
      refine (setIntegral_condExp hXZ.comap_le (integrable_indicator_one (hY hB)) ?_).symm
      exact ⟨A', hA', rfl⟩
    have hind1 : ∫ ω in XZ ⁻¹' A', (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in XZ ⁻¹' A', (μ (X ω)).real B ∂P := by
      rw [hcondint]
      refine setIntegral_congr_ae (hXZ hA') ?_
      filter_upwards [hYgivenXZ hB] with ω hω _
      exact hω
    have hind2 : P.real (XZ ⁻¹' A' ∩ Y ⁻¹' B) =
        ∫ ω in XZ ⁻¹' A', (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [Measure.real_def, setIntegral_indicator (hY hB), setIntegral_const,
        smul_eq_mul, mul_one]
      rfl
    exact (hind2.trans hind1)
  have hfinL : (P.map (fun ω ↦ (XZ ω, Y ω))) (A' ×ˢ B) ≠ ∞ :=
    measure_ne_top _ _
  have hfinR : (((P.map XZ) ⊗ₘ κ) (A' ×ˢ B)) ≠ ∞ := measure_ne_top _ _
  have heqreal : ((P.map (fun ω ↦ (XZ ω, Y ω))) (A' ×ˢ B)) =
      ((P.map XZ) ⊗ₘ κ) (A' ×ˢ B) := by
    apply (ENNReal.toReal_eq_toReal_iff' hfinL hfinR).mp
    rw [hL, hR]
  exact heqreal.symm

/-- Pushing forward `ν.prod volume` by `s ↦ (s, g (s, u))`, where `g` randomizes `μ`, gives
`ν ⊗ₘ μ`. -/
lemma map_prod_comp_randomization {ν : Measure S} [IsProbabilityMeasure ν]
    {μ : Kernel S T} [IsMarkovKernel μ] {g : S × I → T} (hg : Measurable g)
    (hgμ : ∀ s, volume.map (fun u ↦ g (s, u)) = μ s) :
    (ν.prod (volume : Measure I)).map (fun p : S × I ↦ (p.1, g p)) = ν ⊗ₘ μ := by
  classical
  refine Measure.ext_prod (μ := (ν.prod (volume : Measure I)).map (fun p : S × I ↦ (p.1, g p))) ?_
  intro A B hA hB
  have hset : MeasurableSet {p : S × I | p.1 ∈ A ∧ g p ∈ B} :=
    (hA.preimage measurable_fst).inter (hg hB)
  have hmapmeas : Measurable (fun p : S × I ↦ (p.1, g p)) := measurable_fst.prodMk hg
  rw [Measure.map_apply hmapmeas (hA.prod hB)]
  have hpre : (fun p : S × I ↦ (p.1, g p)) ⁻¹' (A ×ˢ B) =
      {p : S × I | p.1 ∈ A ∧ g p ∈ B} := rfl
  rw [hpre, Measure.prod_apply hset, Measure.compProd_apply_prod hA hB]
  have hinner : ∀ t : S, volume (Prod.mk t ⁻¹' {p : S × I | p.1 ∈ A ∧ g p ∈ B}) =
      A.indicator (fun t ↦ μ t B) t := by
    intro t
    have hpre_t : Prod.mk t ⁻¹' {p : S × I | p.1 ∈ A ∧ g p ∈ B} =
        {u : I | t ∈ A ∧ g (t, u) ∈ B} := by
      ext u
      simp
    rw [hpre_t]
    by_cases ht : t ∈ A
    · simp [Set.indicator, ht]
      have hmeas : Measurable (fun u : I ↦ g (t, u)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      have hmap := Measure.map_apply (μ := (volume : Measure I)) hmeas hB
      rw [hgμ t] at hmap
      exact hmap.symm
    · simp [Set.indicator, ht]
  simp_rw [hinner]
  rw [lintegral_indicator hA]

/-- If `g` randomizes a Markov kernel `μ : Kernel S T` by a uniform variable, then
`g (ξ ω, u)` has conditional law `μ (ξ ω)` given `ξ` on `P.prod volume`. -/
lemma hasCondDistrib_comp_fst (μ : Kernel S T) [IsMarkovKernel μ]
    {ξ : Ω → S} (hξ : Measurable ξ) {g : S × I → T} (hg : Measurable g)
    (hgμ : ∀ s, volume.map (fun u ↦ g (s, u)) = μ s) :
    HasCondDistrib (fun p : Ω × I ↦ g (ξ p.1, p.2)) (fun p : Ω × I ↦ ξ p.1) μ
      (P.prod (volume : Measure I)) := by
  classical
  have hmeas : Measurable (fun p : Ω × I ↦ (ξ p.1, g (ξ p.1, p.2))) :=
    (hξ.comp measurable_fst).prodMk (hg.comp ((hξ.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hmeas.aemeasurable, ?_⟩
  change (P.prod (volume : Measure I)).map (fun p : Ω × I ↦ (ξ p.1, g (ξ p.1, p.2))) =
    (P.prod (volume : Measure I)).map (fun p : Ω × I ↦ ξ p.1) ⊗ₘ μ
  have hξfst : (P.prod (volume : Measure I)).map (fun p : Ω × I ↦ ξ p.1) = P.map ξ := by
    have hfst : (P.prod (volume : Measure I)).map Prod.fst = P := measurePreserving_fst.map_eq
    have hcomp : (fun p : Ω × I ↦ ξ p.1) = ξ ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hξ measurable_fst, hfst]
  rw [hξfst]
  have hcomp : (fun p : Ω × I ↦ (ξ p.1, g (ξ p.1, p.2))) =
      (fun q : S × I ↦ (q.1, g q)) ∘ Prod.map ξ id := rfl
  rw [hcomp, ← Measure.map_map (measurable_fst.prodMk hg) (hξ.prodMap measurable_id)]
  have h1 : (P.prod (volume : Measure I)).map (Prod.map ξ id) =
      (P.map ξ).prod (volume : Measure I) := by
    have h := Measure.map_prod_map P (volume : Measure I) hξ measurable_id
    simpa [Prod.map] using h.symm
  rw [h1]
  exact map_prod_comp_randomization hg hgμ

/-- If `g` randomizes `μ : Kernel S T`, then on `P.prod volume` the variable `g (ξ, u)` has
conditional law `μ (ξ)` given `(ξ, ζ)`. -/
lemma hasCondDistrib_comp_prod (μ : Kernel S T) [IsMarkovKernel μ]
    {ξ : Ω → S} {ζ : Ω → U} (hξ : Measurable ξ) (hζ : Measurable ζ)
    {g : S × I → T} (hg : Measurable g) (hgμ : ∀ s, volume.map (fun u ↦ g (s, u)) = μ s) :
    HasCondDistrib (fun p : Ω × I ↦ g (ξ p.1, p.2))
      (fun p : Ω × I ↦ (ξ p.1, ζ p.1)) (μ.prodMkRight U) (P.prod (volume : Measure I)) := by
  classical
  have hp : Measurable (fun p : Ω × I ↦ ((ξ p.1, ζ p.1), g (ξ p.1, p.2))) :=
    ((hξ.comp measurable_fst).prodMk (hζ.comp measurable_fst)).prodMk
      (hg.comp ((hξ.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hp.aemeasurable, ?_⟩
  change (P.prod (volume : Measure I)).map (fun p : Ω × I ↦ ((ξ p.1, ζ p.1), g (ξ p.1, p.2))) =
    ((P.prod (volume : Measure I)).map (fun p : Ω × I ↦ (ξ p.1, ζ p.1))) ⊗ₘ μ.prodMkRight U
  have hmap_fst : (P.prod (volume : Measure I)).map (fun p : Ω × I ↦ (ξ p.1, ζ p.1)) =
      P.map (fun ω ↦ (ξ ω, ζ ω)) := by
    have hfst : (P.prod (volume : Measure I)).map Prod.fst = P := measurePreserving_fst.map_eq
    have hcomp : (fun p : Ω × I ↦ (ξ p.1, ζ p.1)) =
        (fun ω ↦ (ξ ω, ζ ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hξ.prodMk hζ) measurable_fst, hfst]
  rw [hmap_fst]
  refine Measure.ext_prod₃' (μ := (P.prod (volume : Measure I)).map
    (fun p : Ω × I ↦ ((ξ p.1, ζ p.1), g (ξ p.1, p.2)))) ?_
  intro A C B hA hC hB
  let D : Set Ω := (fun ω ↦ (ξ ω, ζ ω)) ⁻¹' (A ×ˢ C)
  have hD : MeasurableSet D := (hξ.prodMk hζ) (hA.prod hC)
  have hpre : (fun p : Ω × I ↦ ((ξ p.1, ζ p.1), g (ξ p.1, p.2))) ⁻¹'
      ((A ×ˢ C) ×ˢ B) = {p : Ω × I | p.1 ∈ D ∧ g (ξ p.1, p.2) ∈ B} := by
    ext p
    simp [D]
  have hset : MeasurableSet {p : Ω × I | p.1 ∈ D ∧ g (ξ p.1, p.2) ∈ B} :=
    (hD.preimage measurable_fst).inter
      ((hg.comp ((hξ.comp measurable_fst).prodMk measurable_snd)) hB)
  rw [Measure.map_apply hp ((hA.prod hC).prod hB), hpre, Measure.prod_apply hset]
  rw [Measure.compProd_apply_prod (hA.prod hC) hB]
  rw [setLIntegral_map (hA.prod hC) (Kernel.measurable_coe (μ.prodMkRight U) hB) (hξ.prodMk hζ)]
  have hinner : ∀ ω : Ω,
      volume (Prod.mk ω ⁻¹' {p : Ω × I | p.1 ∈ D ∧ g (ξ p.1, p.2) ∈ B}) =
        D.indicator (fun ω ↦ μ (ξ ω) B) ω := by
    intro ω
    have hpre_w : Prod.mk ω ⁻¹' {p : Ω × I | p.1 ∈ D ∧ g (ξ p.1, p.2) ∈ B} =
        {u : I | ω ∈ D ∧ g (ξ ω, u) ∈ B} := by
      ext u
      simp
    rw [hpre_w]
    by_cases hω : ω ∈ D
    · simp [Set.indicator, hω]
      have hmeas : Measurable (fun u : I ↦ g (ξ ω, u)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      have hmap := Measure.map_apply (μ := (volume : Measure I)) hmeas hB
      rw [show volume.map (fun u : I ↦ g (ξ ω, u)) = μ (ξ ω) from hgμ (ξ ω)] at hmap
      exact hmap.symm
    · simp [Set.indicator, hω]
  simp_rw [hinner]
  rw [show (fun a : Ω ↦ (ξ a, ζ a)) ⁻¹' (A ×ˢ C) = D from rfl]
  change ∫⁻ (x : Ω), D.indicator (fun x ↦ μ (ξ x) B) x ∂P =
    ∫⁻ (x : Ω) in D, μ (ξ x) B ∂P
  rw [lintegral_indicator hD]

/-- On `Ω × T` with measure `P ⊗ₘ (μ ∘ ξ)`, the second coordinate has conditional law `μ`
given `(ξ, ζ)`. -/
lemma hasCondDistrib_snd_compProd (μ : Kernel S T) [IsMarkovKernel μ]
    {ξ : Ω → S} {ζ : Ω → U} (hξ : Measurable ξ) (hζ : Measurable ζ) :
    HasCondDistrib (fun p : Ω × T ↦ p.2) (fun p : Ω × T ↦ (ξ p.1, ζ p.1))
      (μ.prodMkRight U) (P ⊗ₘ (μ.comap ξ hξ)) := by
  let κ : Kernel Ω T := μ.comap ξ hξ
  have hp : Measurable (fun p : Ω × T ↦ ((ξ p.1, ζ p.1), p.2)) :=
    ((hξ.comp measurable_fst).prodMk (hζ.comp measurable_fst)).prodMk measurable_snd
  refine ⟨hp.aemeasurable, ?_⟩
  change (P ⊗ₘ κ).map (fun p : Ω × T ↦ ((ξ p.1, ζ p.1), p.2)) =
    ((P ⊗ₘ κ).map (fun p : Ω × T ↦ (ξ p.1, ζ p.1))) ⊗ₘ μ.prodMkRight U
  have hmap_fst : (P ⊗ₘ κ).map (fun p : Ω × T ↦ (ξ p.1, ζ p.1)) =
      P.map (fun ω ↦ (ξ ω, ζ ω)) := by
    have hfst : (P ⊗ₘ κ).map Prod.fst = P := by
      simpa [Measure.fst] using Measure.fst_compProd P κ
    have hcomp : (fun p : Ω × T ↦ (ξ p.1, ζ p.1)) =
        (fun ω ↦ (ξ ω, ζ ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hξ.prodMk hζ) measurable_fst, hfst]
  rw [hmap_fst]
  refine Measure.ext_prod₃' (μ := (P ⊗ₘ κ).map (fun p : Ω × T ↦ ((ξ p.1, ζ p.1), p.2))) ?_
  intro A C B hA hC hB
  let D : Set Ω := (fun ω ↦ (ξ ω, ζ ω)) ⁻¹' (A ×ˢ C)
  have hD : MeasurableSet D := (hξ.prodMk hζ) (hA.prod hC)
  have hpre : (fun p : Ω × T ↦ ((ξ p.1, ζ p.1), p.2)) ⁻¹' ((A ×ˢ C) ×ˢ B) = D ×ˢ B := by
    ext p
    simp [D]
  rw [Measure.map_apply hp ((hA.prod hC).prod hB), hpre, Measure.compProd_apply_prod hD hB]
  rw [Measure.compProd_apply_prod (hA.prod hC) hB]
  rw [setLIntegral_map (hA.prod hC) (Kernel.measurable_coe (μ.prodMkRight U) hB) (hξ.prodMk hζ)]
  simp [κ, D]

end Base

section GenericCondIndep

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

omit [IsProbabilityMeasure P₀] in
/-- Conditional independence is invariant under changing one variable on a null set. -/
lemma CondIndepField.congr_right_of_ae_eq {X : Ω₀ → A} {Y₁ Y₂ : Ω₀ → B} {Z : Ω₀ → C}
    (hYeq : Y₁ =ᵐ[P₀] Y₂)
    (hind : CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y₁ inferInstance) (MeasurableSpace.comap Z inferInstance) P₀) :
    CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y₂ inferInstance) (MeasurableSpace.comap Z inferInstance) P₀ := by
  intro A' B' hA' hB'
  obtain ⟨C', hC', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  let A₁ : Set Ω₀ := Y₁ ⁻¹' C'
  have hA₁ : MeasurableSet[MeasurableSpace.comap Y₁ inferInstance] A₁ :=
    MeasurableSpace.measurableSet_comap.2 ⟨C', hC', rfl⟩
  have hset_eq : (Y₂ ⁻¹' C').indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P₀]
      (Y₁ ⁻¹' C').indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hYeq] with ω hω
    have hmem : ω ∈ Y₂ ⁻¹' C' ↔ ω ∈ Y₁ ⁻¹' C' := by
      simp only [Set.mem_preimage]
      rw [hω]
    by_cases h : ω ∈ Y₁ ⁻¹' C'
    · have h' : ω ∈ Y₂ ⁻¹' C' := hmem.mpr h
      simp [Set.indicator, h, h']
    · have h' : ω ∉ Y₂ ⁻¹' C' := by rwa [hmem]
      simp [Set.indicator, h, h']
  have hset_eq' : ((Y₂ ⁻¹' C') ∩ B').indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P₀]
      ((Y₁ ⁻¹' C') ∩ B').indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hYeq] with ω hω
    have hmem : ω ∈ (Y₂ ⁻¹' C' ∩ B') ↔ ω ∈ (Y₁ ⁻¹' C' ∩ B') := by
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      rw [hω]
    by_cases h : ω ∈ (Y₁ ⁻¹' C' ∩ B')
    · have h' : ω ∈ (Y₂ ⁻¹' C' ∩ B') := hmem.mpr h
      simp [Set.indicator, h, h']
    · have h' : ω ∉ (Y₂ ⁻¹' C' ∩ B') := by rwa [hmem]
      simp [Set.indicator, h, h']
  have hcond1 : P₀⟦Y₂ ⁻¹' C' | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P₀]
      P₀⟦A₁ | MeasurableSpace.comap X inferInstance⟧ :=
    condExp_congr_ae hset_eq
  have hcond2 : P₀⟦(Y₂ ⁻¹' C') ∩ B' | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P₀]
      P₀⟦A₁ ∩ B' | MeasurableSpace.comap X inferInstance⟧ :=
    condExp_congr_ae hset_eq'
  calc
    P₀⟦(Y₂ ⁻¹' C') ∩ B' | MeasurableSpace.comap X inferInstance⟧
        =ᵐ[P₀] P₀⟦A₁ ∩ B' | MeasurableSpace.comap X inferInstance⟧ := hcond2
    _ =ᵐ[P₀] P₀⟦A₁ | MeasurableSpace.comap X inferInstance⟧ *
        P₀⟦B' | MeasurableSpace.comap X inferInstance⟧ := hind A₁ B' hA₁ hB'
    _ =ᵐ[P₀] P₀⟦Y₂ ⁻¹' C' | MeasurableSpace.comap X inferInstance⟧ *
        P₀⟦B' | MeasurableSpace.comap X inferInstance⟧ := by
      filter_upwards [hcond1] with ω hω
      simp only [Pi.mul_apply]
      rw [hω]

end GenericCondIndep

section Main

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} {T : Type w} {U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]

/-- [kallenberg2021], Lemma 8.16: a random element with a given conditional law, on an extension of
the probability space. -/
theorem exists_extension_hasCondDistrib (μ : Kernel S T) [IsMarkovKernel μ] {ξ : Ω → S} {ζ : Ω → U}
    (hξ : Measurable ξ) (hζ : Measurable ζ) :
    ∃ (Ω' : Type (max u w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η ∧
        HasCondDistrib η (fun ω ↦ (ξ (π ω), ζ (π ω))) (μ.prodMkRight U) P' ∧
        CondIndepField (MeasurableSpace.comap (ξ ∘ π) inferInstance)
          (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap (ζ ∘ π) inferInstance)
          P' := by
  let κ : Kernel Ω T := μ.comap ξ hξ
  let P' : Measure (Ω × T) := P ⊗ₘ κ
  let π : Ω × T → Ω := Prod.fst
  let η : Ω × T → T := Prod.snd
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := hΩ
  have hT : Nonempty T := nonempty_of_isProbabilityMeasure (μ (ξ ω₀))
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P := by
    refine ⟨measurable_fst, ?_⟩
    simpa [π, P', Measure.fst] using Measure.fst_compProd P κ
  have hsurj : Function.Surjective π := by
    intro ω
    exact ⟨(ω, Classical.choice hT), rfl⟩
  have hη : Measurable η := measurable_snd
  have hcond : HasCondDistrib η (fun ω ↦ (ξ (π ω), ζ (π ω))) (μ.prodMkRight U) P' :=
    hasCondDistrib_snd_compProd μ hξ hζ
  refine ⟨Ω × T, inferInstance, P', π, η, hP', hπ, hsurj, hη, hcond, ?_⟩
  exact condIndepField_of_hasCondDistrib_prodMkRight (hξ.comp measurable_fst) measurable_snd
    (hζ.comp measurable_fst) hcond

/-- [kallenberg2021], Theorem 8.17, the transfer theorem. The pair `(ξ', ζ)` may live on another
space than `(ξ, η)`, and its space is the one extended. -/
theorem exists_extension_transfer [StandardBorelSpace T] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ : Ω₀ → S} {η : Ω₀ → T} (hξ : Measurable ξ)
    (hη : Measurable η) {ξ' : Ω → S} {ζ : Ω → U} (hξ' : Measurable ξ') (hζ : Measurable ζ)
    (h : IdentDistrib ξ' ξ P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
        IdentDistrib (fun ω ↦ (ξ' (π ω), η' ω)) (fun ω ↦ (ξ ω, η ω)) P' P₀ ∧
        CondIndepField (MeasurableSpace.comap (ξ' ∘ π) inferInstance)
          (MeasurableSpace.comap η' inferInstance) (MeasurableSpace.comap (ζ ∘ π) inferInstance)
          P' := by
  obtain ⟨μ, hμ, hμdis, -⟩ := exists_disintegration (P := P₀) hξ hη
  have hΩ₀ : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  obtain ⟨ω₀⟩ := hΩ₀
  have hT : Nonempty T := ⟨η ω₀⟩
  obtain ⟨g, hg, hgμ⟩ := Kernel.exists_measurable_map_eq_unitInterval μ
  let g' : S × I → T := Function.uncurry g
  have hg' : Measurable g' := by simpa [g'] using hg
  have hg'μ : ∀ s, volume.map (fun u ↦ g' (s, u)) = μ s := by
    intro s
    simpa [g', Function.uncurry] using hgμ s
  let P' : Measure (Ω × I) := P.prod (volume : Measure I)
  let π : Ω × I → Ω := Prod.fst
  let η' : Ω × I → T := fun p ↦ g' (ξ' p.1, p.2)
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P := measurePreserving_fst
  have hsurj : Function.Surjective π := by
    intro ω
    exact ⟨(ω, (0 : I)), rfl⟩
  have hη' : Measurable η' :=
    hg'.comp ((hξ'.comp measurable_fst).prodMk measurable_snd)
  have hcond_fst : HasCondDistrib η' (fun p : Ω × I ↦ ξ' p.1) μ P' :=
    hasCondDistrib_comp_fst μ hξ' hg' hg'μ
  have hmap_fst : P'.map (fun p : Ω × I ↦ ξ' p.1) = P.map ξ' := by
    have hfst : P'.map Prod.fst = P := measurePreserving_fst.map_eq
    have hcomp : (fun p : Ω × I ↦ ξ' p.1) = ξ' ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hξ' measurable_fst, hfst]
  have hident : IdentDistrib (fun p : Ω × I ↦ (ξ' p.1, η' p))
      (fun ω : Ω₀ ↦ (ξ ω, η ω)) P' P₀ := by
    refine ⟨((hξ'.comp measurable_fst).prodMk hη').aemeasurable,
      (hξ.prodMk hη).aemeasurable, ?_⟩
    rw [hcond_fst.map_eq, hmap_fst, h.map_eq, hμdis]
  have hcond_prod : HasCondDistrib η' (fun p : Ω × I ↦ (ξ' p.1, ζ p.1))
      (μ.prodMkRight U) P' :=
    hasCondDistrib_comp_prod μ hξ' hζ hg' hg'μ
  refine ⟨Ω × I, inferInstance, P', π, η', hP', hπ, hsurj, hη', hident, ?_⟩
  exact condIndepField_of_hasCondDistrib_prodMkRight (hξ'.comp measurable_fst) hη'
    (hζ.comp measurable_fst) hcond_prod

/-- [kallenberg2021], Corollary 8.18, stochastic equations. -/
theorem exists_extension_eq_comp [StandardBorelSpace S] [StandardBorelSpace T] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ : Ω → S} {η : Ω₀ → T}
    (hξ : Measurable ξ) (hη : Measurable η) {f : T → S} (hf : Measurable f)
    (h : IdentDistrib ξ (f ∘ η) P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
        IdentDistrib η' η P' P₀ ∧ ∀ᵐ ω ∂P', ξ (π ω) = f (η' ω) := by
  let ζ' : Ω → Unit := fun _ ↦ ()
  have hζ' : Measurable ζ' := measurable_const
  obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη', hident, -⟩ :=
    exists_extension_transfer (P := P) (Ω₀ := Ω₀) (P₀ := P₀) (S := S) (T := T) (U := Unit)
      (hf.comp hη) hη hξ hζ' h
  refine ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη', ?_, ?_⟩
  · have hcomp := hident.comp (measurable_snd : Measurable (Prod.snd : S × T → T))
    simpa [Function.comp_def] using hcomp
  · let D : Set (S × T) := {p | p.1 = f p.2}
    have hD : MeasurableSet D :=
      measurableSet_diagonal.preimage
        (measurable_fst.prodMk (hf.comp measurable_snd))
    have hae : ∀ᵐ ω ∂P', ξ (π ω) = f (η' ω) := by
      have hmem : ∀ᵐ ω ∂P', (fun ω : Ω' ↦ (ξ (π ω), η' ω)) ω ∈ D :=
        hident.symm.ae_mem_snd hD (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa [D] using hmem
    exact hae

section CoordRandomization

variable {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
  {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

omit [IsProbabilityMeasure Ps] in
/-- Composing a randomizer of a Markov kernel with a random variable of law `ν` and an independent
uniform coordinate gives a variable of law `μ ∘ₘ ν`. -/
lemma hasLaw_comp_coord {μ : Kernel A B} [IsMarkovKernel μ]
    {r : A × I → B} (hr : Measurable r)
    (hrμ : ∀ a, volume.map (fun u ↦ r (a, u)) = μ a)
    {X : Ωs → A} (hX : Measurable X) {ν : Measure A} [IsProbabilityMeasure ν]
    (hXlaw : HasLaw X ν Ps) (k : ℕ) :
    HasLaw (fun p : Ωs × (ℕ → I) ↦ r (X p.1, p.2 k)) (μ ∘ₘ ν)
      (Ps.prod (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I)))) := by
  let μU : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let P' : Measure (Ωs × (ℕ → I)) := Ps.prod μU
  have hμU_eval : μU.map (fun u : ℕ → I ↦ u k) = (volume : Measure I) :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (volume : Measure I)) k
  have hpair_meas : Measurable (fun p : Ωs × (ℕ → I) ↦ (X p.1, p.2 k)) :=
    (hX.comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have hpair_law : P'.map (fun p : Ωs × (ℕ → I) ↦ (X p.1, p.2 k)) =
      ν.prod (volume : Measure I) := by
    have hcomp : (fun p : Ωs × (ℕ → I) ↦ (X p.1, p.2 k)) =
        Prod.map X (fun u : ℕ → I ↦ u k) := rfl
    rw [hcomp, ← Measure.map_prod_map Ps μU hX (measurable_pi_apply k), hXlaw.map_eq, hμU_eval]
  have hmap_r : P'.map (fun p : Ωs × (ℕ → I) ↦ r (X p.1, p.2 k)) =
      (ν.prod (volume : Measure I)).map r := by
    have hcomp : (fun p : Ωs × (ℕ → I) ↦ r (X p.1, p.2 k)) =
        r ∘ (fun p : Ωs × (ℕ → I) ↦ (X p.1, p.2 k)) := rfl
    rw [hcomp, ← Measure.map_map hr hpair_meas, hpair_law]
  have hlaw_r : (ν.prod (volume : Measure I)).map r = μ ∘ₘ ν := by
    have h2 : (ν.prod (volume : Measure I)).map r =
        ((ν.prod (volume : Measure I)).map (fun q : A × I ↦ (q.1, r q))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk hr)]
      rfl
    rw [h2, map_prod_comp_randomization hr hrμ]
    change (ν ⊗ₘ μ).snd = μ ∘ₘ ν
    rw [Measure.snd_compProd]
  refine ⟨(hr.comp hpair_meas).aemeasurable, ?_⟩
  rw [hmap_r, hlaw_r]

end CoordRandomization

section RandomizationEquality

variable {S' T' : Type*} [MeasurableSpace S'] [MeasurableSpace T']
  [StandardBorelSpace S'] [StandardBorelSpace T'] [Nonempty T']
  {Ωs Ω₀ : Type*} [MeasurableSpace Ωs] [MeasurableSpace Ω₀]
  {Ps : Measure Ωs} [IsProbabilityMeasure Ps] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]

/-- Given `X ~ f ∘ η`, there is a measurable randomization `r` of the conditional law of `η` given
`f ∘ η` such that `f (r (X, U)) = X` almost surely for an independent uniform variable `U`. -/
lemma exists_randomization_eq_comp {X : Ωs → S'} {η : Ω₀ → T'} {f : T' → S'}
    (hX : Measurable X) (hη : Measurable η) (hf : Measurable f)
    (h : IdentDistrib X (f ∘ η) Ps P₀) :
    ∃ r : S' × I → T', Measurable r ∧
      (∀ t, volume.map (fun u ↦ r (t, u)) = condDistrib η (f ∘ η) P₀ t) ∧
      ∀ᵐ ω ∂Ps, ∀ᵐ u ∂(volume : Measure I), X ω = f (r (X ω, u)) := by
  let μ : Kernel S' T' := condDistrib η (f ∘ η) P₀
  have hfη : Measurable (f ∘ η) := hf.comp hη
  obtain ⟨g, hg, hgμ⟩ := Kernel.exists_measurable_map_eq_unitInterval μ
  let r : S' × I → T' := Function.uncurry g
  have hr : Measurable r := hg
  have hrμ : ∀ t, volume.map (fun u ↦ r (t, u)) = μ t := by
    intro t
    simpa [r, Function.uncurry] using hgμ t
  refine ⟨r, hr, hrμ, ?_⟩
  have hcond := hasCondDistrib_comp_fst (P := Ps) μ hX hr hrμ
  have hmap_fst : (Ps.prod (volume : Measure I)).map (fun p : Ωs × I ↦ X p.1) = Ps.map X := by
    have hfst : (Ps.prod (volume : Measure I)).map Prod.fst = Ps := measurePreserving_fst.map_eq
    have hcomp : (fun p : Ωs × I ↦ X p.1) = X ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hX measurable_fst, hfst]
  let Φ : Ωs × I → S' × T' := fun p ↦ (X p.1, r (X p.1, p.2))
  let Ψ : Ω₀ → S' × T' := fun ω ↦ (f (η ω), η ω)
  have hmap_prod : (Ps.prod (volume : Measure I)).map Φ = P₀.map Ψ := by
    have hΦ_eq : Φ = (fun p : Ωs × I ↦ (X p.1, r (X p.1, p.2))) := rfl
    rw [hΦ_eq, hcond.map_eq, hmap_fst, h.map_eq,
      compProd_map_condDistrib hfη.aemeasurable hη.aemeasurable]
    rfl
  let D : Set (S' × T') := {q | q.1 = f q.2}
  have hD : MeasurableSet D := measurableSet_diagonal.preimage (measurable_fst.prodMk (hf.comp measurable_snd))
  have hΦ_meas : Measurable Φ :=
    (hX.comp measurable_fst).prodMk (hr.comp ((hX.comp measurable_fst).prodMk measurable_snd))
  have hΨ_meas : Measurable Ψ := (hf.comp hη).prodMk hη
  have hD_ae_map : ∀ᵐ q ∂(P₀.map Ψ), q ∈ D :=
    (ae_map_iff hΨ_meas.aemeasurable hD).2 (Filter.Eventually.of_forall fun ω ↦ rfl)
  rw [← hmap_prod] at hD_ae_map
  have hD_ae_prod : ∀ᵐ p ∂(Ps.prod (volume : Measure I)), Φ p ∈ D :=
    (ae_map_iff hΦ_meas.aemeasurable hD).1 hD_ae_map
  have hD_ae_ae := Measure.ae_ae_of_ae_prod hD_ae_prod
  filter_upwards [hD_ae_ae] with ω hω
  filter_upwards [hω] with u hu
  simpa [D, Φ] using hu

end RandomizationEquality

section UniformRandomization

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- If a uniform variable independent of `X` randomizes a kernel `μ`, the resulting variable has
conditional law `μ (X)` given `X`. -/
lemma hasCondDistrib_comp_of_indep_uniform_fst
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Kernel A B} [IsMarkovKernel μ] {g : A × I → B}
    (hg : Measurable g) (hgμ : ∀ a, volume.map (fun u ↦ g (a, u)) = μ a)
    {X : Ω' → A} {ϑ : Ω' → I} (hX : Measurable X) (hϑ : Measurable ϑ)
    (hϑ_law : HasLaw ϑ volume P') (hind : IndepFun ϑ X P') :
    HasCondDistrib (fun ω ↦ g (X ω, ϑ ω)) X μ P' := by
  have hjoint : P'.map (fun ω ↦ (X ω, ϑ ω)) = (P'.map X).prod (volume : Measure I) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hϑ.aemeasurable).1 hind.symm,
      hϑ_law.map_eq]
  have hmeas_joint : Measurable (fun ω ↦ (X ω, ϑ ω)) := hX.prodMk hϑ
  have hmeas_out : Measurable (fun q : A × I ↦ (q.1, g q)) := measurable_fst.prodMk hg
  have hmeas_pair : Measurable (fun ω ↦ (X ω, g (X ω, ϑ ω))) :=
    hX.prodMk (hg.comp (hX.prodMk hϑ))
  refine ⟨hmeas_pair.aemeasurable, ?_⟩
  change P'.map (fun ω ↦ (X ω, g (X ω, ϑ ω))) = (P'.map X) ⊗ₘ μ
  have hcomp : (fun ω ↦ (X ω, g (X ω, ϑ ω))) =
      (fun q : A × I ↦ (q.1, g q)) ∘ (fun ω ↦ (X ω, ϑ ω)) := rfl
  rw [hcomp, ← Measure.map_map hmeas_out hmeas_joint, hjoint]
  exact map_prod_comp_randomization hg hgμ

/-- If a uniform variable independent of `(X, Y)` randomizes a kernel `μ`, the resulting variable
has conditional law `μ (X)` given `(X, Y)`. -/
lemma hasCondDistrib_comp_of_indep_uniform_prod
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Kernel A B} [IsMarkovKernel μ] {g : A × I → B}
    (hg : Measurable g) (hgμ : ∀ a, volume.map (fun u ↦ g (a, u)) = μ a)
    {X : Ω' → A} {Y : Ω' → C} {ϑ : Ω' → I}
    (hX : Measurable X) (hY : Measurable Y) (hϑ : Measurable ϑ)
    (hϑ_law : HasLaw ϑ volume P') (hind : IndepFun ϑ (fun ω ↦ (X ω, Y ω)) P') :
    HasCondDistrib (fun ω ↦ g (X ω, ϑ ω)) (fun ω ↦ (X ω, Y ω)) (μ.prodMkRight C) P' := by
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hjoint : P'.map (fun ω ↦ ((X ω, Y ω), ϑ ω)) =
      (P'.map (fun ω ↦ (X ω, Y ω))).prod (volume : Measure I) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXY.aemeasurable hϑ.aemeasurable).1 hind.symm,
      hϑ_law.map_eq]
  let gp : (A × C) × I → B := fun q ↦ g (q.1.1, q.2)
  have hgp : Measurable gp := hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hgpμ : ∀ p : A × C, volume.map (fun u ↦ gp (p, u)) = (μ.prodMkRight C) p := by
    intro p
    simpa [gp, Kernel.prodMkRight_apply'] using hgμ p.1
  have hmeas_joint : Measurable (fun ω ↦ ((X ω, Y ω), ϑ ω)) := hXY.prodMk hϑ
  have hmeas_out : Measurable (fun q : (A × C) × I ↦ (q.1, gp q)) := measurable_fst.prodMk hgp
  have hmeas_pair : Measurable (fun ω ↦ ((X ω, Y ω), g (X ω, ϑ ω))) :=
    hXY.prodMk (hg.comp (hX.prodMk hϑ))
  refine ⟨hmeas_pair.aemeasurable, ?_⟩
  change P'.map (fun ω ↦ ((X ω, Y ω), g (X ω, ϑ ω))) =
    (P'.map (fun ω ↦ (X ω, Y ω))) ⊗ₘ (μ.prodMkRight C)
  have hcomp : (fun ω ↦ ((X ω, Y ω), g (X ω, ϑ ω))) =
      (fun q : (A × C) × I ↦ (q.1, gp q)) ∘ (fun ω ↦ ((X ω, Y ω), ϑ ω)) := rfl
  rw [hcomp, ← Measure.map_map hmeas_out hmeas_joint, hjoint]
  exact map_prod_comp_randomization hgp hgpμ

end UniformRandomization

section Descent

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {π : Ω' → Ω}

/-- Conditional expectations of indicators pull back along a measure-preserving map. -/
lemma condExp_indicator_comp_measurePreserving
    {B : Type*} [MeasurableSpace B] (hπ : MeasurePreserving π P' P)
    {η : Ω → B} (hη : Measurable η) {A : Set Ω} (hA : MeasurableSet A) :
    P'⟦π ⁻¹' A | MeasurableSpace.comap (η ∘ π) inferInstance⟧ =ᵐ[P']
      (fun ω' : Ω' ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) := by
  have hm' : MeasurableSpace.comap (η ∘ π) inferInstance ≤ (inferInstance : MeasurableSpace Ω') :=
    (hη.comp hπ.measurable).comap_le
  obtain ⟨g, hg, hfg⟩ := exists_measurable_comp_of_stronglyMeasurable_comap
    (f := P⟦A | MeasurableSpace.comap η inferInstance⟧) stronglyMeasurable_condExp
  have hg_meas : Measurable[MeasurableSpace.comap (η ∘ π) inferInstance]
      (fun ω' : Ω' ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) := by
    have h : Measurable[MeasurableSpace.comap (η ∘ π) inferInstance] (g ∘ (η ∘ π)) :=
      hg.comp (comap_measurable (η ∘ π))
    have heq : (fun ω' : Ω' ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) =
        g ∘ (η ∘ π) := by
      funext ω'
      rw [Function.comp_apply, hfg]
      rfl
    rw [heq]
    exact h
  have hg_int : Integrable (fun ω' : Ω' ↦
      (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) P' :=
    hπ.integrable_comp_of_integrable integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' (integrable_indicator_one (hπ.measurable hA))
    (fun _ _ _ ↦ hg_int.integrableOn) (fun D hD _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
  let D₀ : Set Ω := η ⁻¹' C
  have hD₀ : MeasurableSet D₀ := hη hC
  have hL : ∫ x in (η ∘ π) ⁻¹' C, (π ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x ∂P' =
      P.real (D₀ ∩ A) := by
    rw [show (η ∘ π) ⁻¹' C = π ⁻¹' D₀ from rfl,
      setIntegral_indicator (hπ.measurable hA), setIntegral_const, smul_eq_mul, mul_one]
    have hpre : π ⁻¹' D₀ ∩ π ⁻¹' A = π ⁻¹' (D₀ ∩ A) := by ext x; simp
    rw [hpre, ← hπ.map_eq, map_measureReal_apply hπ.measurable (hD₀.inter hA)]
  have hR : ∫ x in (η ∘ π) ⁻¹' C, (fun ω' : Ω' ↦
      (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) x ∂P' =
      P.real (D₀ ∩ A) := by
    have h1 : ∫ x in (η ∘ π) ⁻¹' C, (fun ω' : Ω' ↦
        (P⟦A | MeasurableSpace.comap η inferInstance⟧) (π ω')) x ∂P' =
        ∫ x, (D₀.indicator (fun (ω : Ω) ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) ω)) (π x) ∂P' := by
      rw [show (η ∘ π) ⁻¹' C = π ⁻¹' D₀ from rfl, ← integral_indicator (hπ.measurable hD₀)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : π x ∈ D₀ <;> simp [Set.indicator, hx]
    have h2 : ∫ x, (D₀.indicator (fun (ω : Ω) ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) ω))
        (π x) ∂P' =
        ∫ y, (D₀.indicator (fun (ω : Ω) ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) ω)) y
          ∂(P'.map π) := by
      have hmeas : Measurable
          (D₀.indicator (fun (ω : Ω) ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) ω)) :=
        ((stronglyMeasurable_condExp.mono hη.comap_le).measurable).indicator hD₀
      exact (integral_map hπ.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
    have h3 : ∫ y, (D₀.indicator (fun (ω : Ω) ↦ (P⟦A | MeasurableSpace.comap η inferInstance⟧) ω)) y
        ∂(P'.map π) = P.real (D₀ ∩ A) := by
      rw [hπ.map_eq, integral_indicator hD₀,
        setIntegral_condExp (μ := P) (m := MeasurableSpace.comap η inferInstance) (s := D₀)
          hη.comap_le (integrable_indicator_one hA)
          (MeasurableSpace.measurableSet_comap.2 ⟨C, hC, rfl⟩),
        setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rw [h1, h2, h3]
  rw [hL, hR]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
/-- If two functions become a.e. equal after composition with a measure-preserving map, they are
a.e. equal. -/
lemma ae_eq_of_comp_measurePreserving {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hπ : MeasurePreserving π P' P) (h : f ∘ π =ᵐ[P'] g ∘ π) : f =ᵐ[P] g := by
  have hmeas : MeasurableSet {ω : Ω | f ω = g ω} :=
    measurableSet_diagonal.preimage (hf.prodMk hg)
  rw [← hπ.map_eq]
  exact (ae_map_iff hπ.measurable.aemeasurable hmeas).2 h

/-- Conditional independence descends along a measure-preserving map. -/
lemma condIndepField_of_measurePreserving
    {A : Type*} {B : Type*} {C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (hπ : MeasurePreserving π P' P)
    {X : Ω → A} {Y : Ω → B} {Z : Ω → C} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z)
    (h : CondIndepField (MeasurableSpace.comap (X ∘ π) inferInstance)
      (MeasurableSpace.comap (Y ∘ π) inferInstance)
      (MeasurableSpace.comap (Z ∘ π) inferInstance) P') :
    CondIndepField (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap Z inferInstance) P := by
  refine (condIndepField_iff_condExp_sup_ae_eq hY.comap_le hX.comap_le hZ.comap_le).2 ?_
  intro H hH
  obtain ⟨B₀, hB₀, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hH
  let H' : Set Ω' := π ⁻¹' (Z ⁻¹' B₀)
  have hH' : MeasurableSet[MeasurableSpace.comap (Z ∘ π) inferInstance] H' :=
    MeasurableSpace.measurableSet_comap.2 ⟨B₀, hB₀, rfl⟩
  have h8' := (condIndepField_iff_condExp_sup_ae_eq (hY.comp hπ.measurable).comap_le
    (hX.comp hπ.measurable).comap_le (hZ.comp hπ.measurable).comap_le).1 h H' hH'
  have hYX : Measurable (fun ω : Ω ↦ (Y ω, X ω)) := hY.prodMk hX
  have hcomap_YX : MeasurableSpace.comap (fun ω : Ω ↦ (Y ω, X ω)) inferInstance =
      MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap X inferInstance := by
    change (MeasurableSpace.prod (inferInstance : MeasurableSpace B)
      (inferInstance : MeasurableSpace A)).comap (fun ω : Ω ↦ (Y ω, X ω)) = _
    rw [MeasurableSpace.comap_prodMk]
  have hcomap_YXπ : MeasurableSpace.comap
      (fun ω' : Ω' ↦ (Y (π ω'), X (π ω'))) inferInstance =
      MeasurableSpace.comap (Y ∘ π) inferInstance ⊔
        MeasurableSpace.comap (X ∘ π) inferInstance := by
    change (MeasurableSpace.prod (inferInstance : MeasurableSpace B)
      (inferInstance : MeasurableSpace A)).comap
        (fun ω' : Ω' ↦ (Y (π ω'), X (π ω'))) = _
    rw [MeasurableSpace.comap_prodMk]
    rfl
  have hL0 := condExp_indicator_comp_measurePreserving (P := P) (P' := P') (π := π) hπ hYX
    (A := Z ⁻¹' B₀) (hZ hB₀)
  have hR0 := condExp_indicator_comp_measurePreserving (P := P) (P' := P') (π := π) hπ hX
    (A := Z ⁻¹' B₀) (hZ hB₀)
  have hL' : P'⟦H' | MeasurableSpace.comap (Y ∘ π) inferInstance ⊔
        MeasurableSpace.comap (X ∘ π) inferInstance⟧ =ᵐ[P']
      (fun ω' : Ω' ↦ (P⟦Z ⁻¹' B₀ | MeasurableSpace.comap Y inferInstance ⊔
        MeasurableSpace.comap X inferInstance⟧) (π ω')) := by
    simpa [H', Function.comp_def, hcomap_YX, hcomap_YXπ] using hL0
  have hR' : P'⟦H' | MeasurableSpace.comap (X ∘ π) inferInstance⟧ =ᵐ[P']
      (fun ω' : Ω' ↦ (P⟦Z ⁻¹' B₀ | MeasurableSpace.comap X inferInstance⟧) (π ω')) := by
    simpa [H'] using hR0
  have hpull' : (fun ω' : Ω' ↦ (P⟦Z ⁻¹' B₀ |
        MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap X inferInstance⟧) (π ω')) =ᵐ[P']
      (fun ω' : Ω' ↦ (P⟦Z ⁻¹' B₀ | MeasurableSpace.comap X inferInstance⟧) (π ω')) :=
    hL'.symm.trans (h8'.trans hR')
  have hpull : (P⟦Z ⁻¹' B₀ | MeasurableSpace.comap Y inferInstance ⊔
        MeasurableSpace.comap X inferInstance⟧) ∘ π =ᵐ[P']
      (P⟦Z ⁻¹' B₀ | MeasurableSpace.comap X inferInstance⟧) ∘ π := by
    simpa [Function.comp_def] using hpull'
  have hfinal : P⟦Z ⁻¹' B₀ | MeasurableSpace.comap Y inferInstance ⊔
        MeasurableSpace.comap X inferInstance⟧ =ᵐ[P]
      P⟦Z ⁻¹' B₀ | MeasurableSpace.comap X inferInstance⟧ :=
    ae_eq_of_comp_measurePreserving
      ((stronglyMeasurable_condExp.mono (sup_le hY.comap_le hX.comap_le)).measurable)
      ((stronglyMeasurable_condExp.mono hX.comap_le).measurable) hπ hpull
  exact hfinal
end Descent

/-- [kallenberg2021], Proposition 8.20: conditional independence by randomization, the uniform
variable being defined on an extension of the probability space. -/
theorem condIndepField_iff_exists_extension_uniform [StandardBorelSpace S] {ξ : Ω → S} {η : Ω → T}
    {ζ : Ω → U} (hξ : Measurable ξ) (hη : Measurable η) (hζ : Measurable ζ) :
    CondIndepField (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap ξ inferInstance)
        (MeasurableSpace.comap ζ inferInstance) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : T × I → S)
        (ϑ : Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ Measurable f ∧ Measurable ϑ ∧ HasLaw ϑ volume P' ∧
          IndepFun ϑ (fun ω ↦ (η (π ω), ζ (π ω))) P' ∧
          ∀ᵐ ω ∂P', ξ (π ω) = f (η (π ω), ϑ ω) := by
  constructor
  · intro hleft
    have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    obtain ⟨ω₀⟩ := hΩ
    let nodeC8ExtendNonemptyS : Nonempty S := ⟨ξ ω₀⟩
    let μ : Kernel T S := condDistrib ξ η P
    have hξcond : HasCondDistrib ξ η μ P := by
      refine ⟨(hη.prodMk hξ).aemeasurable, ?_⟩
      exact (compProd_map_condDistrib hη.aemeasurable hξ.aemeasurable).symm
    have hξcond_ηζ : HasCondDistrib ξ (fun ω ↦ (η ω, ζ ω)) (μ.prodMkRight U) P :=
      hasCondDistrib_prodMkRight_of_condIndepField hη hξ hζ hξcond hleft
    obtain ⟨g, hg, hgμ⟩ := Kernel.exists_measurable_map_eq_unitInterval μ
    let f : T × I → S := Function.uncurry g
    have hf : Measurable f := hg
    have hfμ : ∀ t, volume.map (fun u ↦ f (t, u)) = μ t := by
      intro t
      simpa [f, Function.uncurry] using hgμ t
    let P₀ : Measure (Ω × I) := P.prod (volume : Measure I)
    let ξt : Ω × I → S := fun p ↦ f (η p.1, p.2)
    have hξt_meas : Measurable ξt :=
      hf.comp ((hη.comp measurable_fst).prodMk measurable_snd)
    have hξt_ηζ : HasCondDistrib ξt (fun p : Ω × I ↦ (η p.1, ζ p.1))
        (μ.prodMkRight U) P₀ :=
      hasCondDistrib_comp_prod μ hη hζ hf hfμ
    have hmap_ηζ : P₀.map (fun p : Ω × I ↦ (η p.1, ζ p.1)) =
        P.map (fun ω ↦ (η ω, ζ ω)) := by
      have hfst : P₀.map Prod.fst = P := measurePreserving_fst.map_eq
      have hcomp : (fun p : Ω × I ↦ (η p.1, ζ p.1)) =
          (fun ω ↦ (η ω, ζ ω)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (hη.prodMk hζ) measurable_fst, hfst]
    have hξt_law_eq : P₀.map (fun p : Ω × I ↦ ((η p.1, ζ p.1), ξt p)) =
        P.map (fun ω ↦ ((η ω, ζ ω), ξ ω)) := by
      rw [hξt_ηζ.map_eq, hξcond_ηζ.map_eq, hmap_ηζ]
    let e : ((T × U) × S) ≃ᵐ (S × T × U) :=
      { toFun := fun p ↦ (p.2, (p.1.1, p.1.2))
        invFun := fun q ↦ ((q.2.1, q.2.2), q.1)
        left_inv := by rintro ⟨⟨t, u⟩, s⟩; rfl
        right_inv := by rintro ⟨s, t, u⟩; rfl
        measurable_toFun := measurable_snd.prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
        measurable_invFun :=
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd)).prodMk measurable_fst }
    have htriple : IdentDistrib (fun ω : Ω ↦ (ξ ω, η ω, ζ ω))
        (fun p : Ω × I ↦ (ξt p, η p.1, ζ p.1)) P P₀ := by
      have hp_meas : Measurable (fun ω : Ω ↦ ((η ω, ζ ω), ξ ω)) := (hη.prodMk hζ).prodMk hξ
      have hq_meas : Measurable (fun p : Ω × I ↦ ((η p.1, ζ p.1), ξt p)) :=
        ((hη.comp measurable_fst).prodMk (hζ.comp measurable_fst)).prodMk hξt_meas
      refine ⟨(hξ.prodMk (hη.prodMk hζ)).aemeasurable,
        (hξt_meas.prodMk ((hη.comp measurable_fst).prodMk (hζ.comp measurable_fst))).aemeasurable, ?_⟩
      have heq1 : (fun ω : Ω ↦ (ξ ω, η ω, ζ ω)) =
          e ∘ (fun ω : Ω ↦ ((η ω, ζ ω), ξ ω)) := rfl
      have heq2 : (fun p : Ω × I ↦ (ξt p, η p.1, ζ p.1)) =
          e ∘ (fun p : Ω × I ↦ ((η p.1, ζ p.1), ξt p)) := rfl
      rw [heq1, ← Measure.map_map e.measurable hp_meas,
        heq2, ← Measure.map_map e.measurable hq_meas, hξt_law_eq]
    let ζ' : Ω → Unit := fun _ ↦ ()
    have hζ' : Measurable ζ' := measurable_const
    have hξsrc_meas : Measurable (fun p : Ω × I ↦ (ξt p, η p.1, ζ p.1)) :=
      hξt_meas.prodMk ((hη.comp measurable_fst).prodMk (hζ.comp measurable_fst))
    have hξtgt_meas : Measurable (fun ω : Ω ↦ (ξ ω, η ω, ζ ω)) :=
      hξ.prodMk (hη.prodMk hζ)
    obtain ⟨Ω', mΩ', P', π, ϑ, hP', hπ, hsurj, hϑ_meas, hident, -⟩ :=
      exists_extension_transfer (P := P) (Ω₀ := Ω × I) (P₀ := P₀)
        (S := S × T × U) (T := I) (U := Unit)
        hξsrc_meas measurable_snd hξtgt_meas hζ' htriple
    let proj : (S × T × U) × I → (T × U) × I :=
      fun q ↦ ((q.1.2.1, q.1.2.2), q.2)
    have hproj_meas : Measurable proj := by
      have hq1 : Measurable (fun q : (S × T × U) × I ↦ q.1) := measurable_fst
      have hq12 : Measurable (fun q : (S × T × U) × I ↦ q.1.2) := measurable_snd.comp hq1
      exact ((measurable_fst.comp hq12).prodMk (measurable_snd.comp hq12)).prodMk measurable_snd
    have hproj_ident : IdentDistrib
        (fun ω' : Ω' ↦ ((η (π ω'), ζ (π ω')), ϑ ω'))
        (fun p : Ω × I ↦ ((η p.1, ζ p.1), p.2)) P' P₀ := by
      have h := hident.comp hproj_meas
      simpa [Function.comp_def, proj] using h
    have hP₀_ϑ : HasLaw (fun p : Ω × I ↦ p.2) volume P₀ :=
      ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
    have hϑ_ident : IdentDistrib ϑ (fun p : Ω × I ↦ p.2) P' P₀ := by
      have h := hproj_ident.comp (measurable_snd : Measurable (Prod.snd : (T × U) × I → I))
      simpa [Function.comp_def] using h
    have hLawϑ : HasLaw ϑ volume P' := hϑ_ident.symm.hasLaw hP₀_ϑ
    have hηζ : Measurable (fun ω : Ω ↦ (η ω, ζ ω)) := hη.prodMk hζ
    have hprod_indep : IndepFun (fun p : Ω × I ↦ (η p.1, ζ p.1))
        (fun p : Ω × I ↦ p.2) P₀ := by
      have h := indepFun_prod (μ := P) (ν := (volume : Measure I))
        (X := fun ω : Ω ↦ (η ω, ζ ω)) (Y := fun u : I ↦ u) hηζ measurable_id
      simpa [P₀] using h
    have hind_ηζ : IndepFun ϑ (fun ω' : Ω' ↦ (η (π ω'), ζ (π ω'))) P' := by
      have h := indepFun_of_identDistrib_pair (μ := P₀) (μ' := P') hprod_indep hproj_ident.symm
      exact h.symm
    let E : Set ((S × T × U) × I) := {q | q.1.1 = f (q.1.2.1, q.2)}
    have hE : MeasurableSet E := by
      have hq1 : Measurable (fun q : (S × T × U) × I ↦ q.1) := measurable_fst
      have hq11 : Measurable (fun q : (S × T × U) × I ↦ q.1.1) := measurable_fst.comp hq1
      have hq12 : Measurable (fun q : (S × T × U) × I ↦ q.1.2) := measurable_snd.comp hq1
      have hq121 : Measurable (fun q : (S × T × U) × I ↦ q.1.2.1) := measurable_fst.comp hq12
      have hq2 : Measurable (fun q : (S × T × U) × I ↦ q.2) := measurable_snd
      have hfq : Measurable (fun q : (S × T × U) × I ↦ f (q.1.2.1, q.2)) :=
        hf.comp (hq121.prodMk hq2)
      exact measurableSet_diagonal.preimage (hq11.prodMk hfq)
    have hξ_eq : ∀ᵐ ω ∂P', ξ (π ω) = f (η (π ω), ϑ ω) := by
      have hmem : ∀ᵐ ω ∂P',
          (fun ω' : Ω' ↦ ((ξ (π ω'), η (π ω'), ζ (π ω')), ϑ ω')) ω ∈ E := by
        refine hident.symm.ae_mem_snd hE ?_
        exact Filter.Eventually.of_forall fun p ↦ by
          simp [E, ξt]
      simpa [E] using hmem
    exact ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hf, hϑ_meas, hLawϑ, hind_ηζ, hξ_eq⟩
  · rintro ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hf, hϑ_meas, hLawϑ, hind, hcomp⟩
    let ξ' : Ω' → S := ξ ∘ π
    let η' : Ω' → T := η ∘ π
    let ζ' : Ω' → U := ζ ∘ π
    have hξ' : Measurable ξ' := hξ.comp hπ.measurable
    have hη' : Measurable η' := hη.comp hπ.measurable
    have hζ' : Measurable ζ' := hζ.comp hπ.measurable
    let ν : Kernel T S :=
      Kernel.snd ((Kernel.const T (volume : Measure I)) ⊗ₖ Kernel.deterministic f hf)
    have hν : ∀ t : T, volume.map (fun u : I ↦ f (t, u)) = ν t := by
      intro t
      ext B hB
      have hft : Measurable (fun u : I ↦ f (t, u)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply (μ := (volume : Measure I)) hft hB]
      rw [Kernel.snd_apply' _ t hB]
      have hpre : Prod.snd ⁻¹' B = (Set.univ : Set I) ×ˢ B := by ext q; simp
      rw [hpre]
      rw [Kernel.compProd_deterministic_apply hf (MeasurableSet.univ.prod hB)
        (Kernel.const T (volume : Measure I)) t]
      simp only [Kernel.const_apply, Set.mem_prod, Set.mem_univ, true_and]
      rfl
    let g' : Ω' → S := fun ω ↦ f (η' ω, ϑ ω)
    have hg' : Measurable g' := hf.comp (hη'.prodMk hϑ_meas)
    have hcond_g_prod : HasCondDistrib g' (fun ω ↦ (η' ω, ζ' ω)) (ν.prodMkRight U) P' :=
      hasCondDistrib_comp_of_indep_uniform_prod (μ := ν) (g := f) hf hν hη' hζ' hϑ_meas hLawϑ
        hind
    have hcond_field_g : CondIndepField (MeasurableSpace.comap η' inferInstance)
        (MeasurableSpace.comap g' inferInstance) (MeasurableSpace.comap ζ' inferInstance) P' :=
      condIndepField_of_hasCondDistrib_prodMkRight hη' hg' hζ' hcond_g_prod
    have hξ_eq : g' =ᵐ[P'] ξ' := by
      filter_upwards [hcomp] with ω hω
      simpa [g', ξ', η'] using hω.symm
    have hcond_field_ξ' : CondIndepField (MeasurableSpace.comap η' inferInstance)
        (MeasurableSpace.comap ξ' inferInstance) (MeasurableSpace.comap ζ' inferInstance) P' :=
      CondIndepField.congr_right_of_ae_eq hξ_eq hcond_field_g
    exact condIndepField_of_measurePreserving (A := T) (B := S) (C := U)
      hπ hη hξ hζ hcond_field_ξ'

end Main

/-- [kallenberg2021], Corollary 8.19, extended Skorohod coupling. -/
theorem exists_coupling_comp_tendsto {S T : Type u} [MeasurableSpace S] [StandardBorelSpace S]
    [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : (n : ℕ) → Ω n → S} {ξ₀ : Ω₀ → S} (hξ : ∀ n, Measurable (ξ n)) (hξ₀ : Measurable ξ₀)
    {f : ℕ → S → T} {f₀ : S → T} (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
    (hconv : TendstoInDistribution (fun n ω ↦ f n (ξ n ω)) atTop (fun ω ↦ f₀ (ξ₀ ω)) P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξ' : ℕ → Ω' → S) (ξ₀' : Ω' → S),
      IsProbabilityMeasure P' ∧ (∀ n, Measurable (ξ' n)) ∧ Measurable ξ₀' ∧
        IdentDistrib ξ₀' ξ₀ P' P₀ ∧ (∀ n, IdentDistrib (ξ' n) (ξ n) P' (P n)) ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ f n (ξ' n ω)) atTop (𝓝 (f₀ (ξ₀' ω))) := by
  obtain ⟨ωS⟩ := nonempty_of_isProbabilityMeasure (P 0)
  let nodeC8ExtendNonemptyS : Nonempty S := ⟨ξ 0 ωS⟩
  let nodeC8ExtendMetricSpaceT : MetricSpace T :=
    (TopologicalSpace.upgradeIsCompletelyMetrizable T).toMetricSpace
  have hX : ∀ n, Measurable (fun ω ↦ f n (ξ n ω)) := fun n ↦ (hf n).comp (hξ n)
  have hZ : Measurable (fun ω ↦ f₀ (ξ₀ ω)) := hf₀.comp hξ₀
  obtain ⟨Ωs, mΩs, Ps, hSk⟩ :=
    Kallenberg.skorohodDudley (fun n ω ↦ f n (ξ n ω)) (fun ω ↦ f₀ (ξ₀ ω)) hX hZ hconv
  let nodeC8ExtendMSΩs : MeasurableSpace Ωs := mΩs
  obtain ⟨hPs, Y, W, hY, hW, hWlaw, hYlaw, hlim⟩ := hSk
  have hrand (n : ℕ) : ∃ r : T × I → S, Measurable r ∧
      (∀ t, volume.map (fun u ↦ r (t, u)) = condDistrib (ξ n) (f n ∘ ξ n) (P n) t) ∧
      (∀ᵐ ω ∂Ps, ∀ᵐ u ∂(volume : Measure I), Y n ω = f n (r (Y n ω, u))) :=
    exists_randomization_eq_comp (hY n) (hξ n) (hf n) (hYlaw n)
  choose r hr hrest using hrand
  choose hrmu hr_eq using hrest
  obtain ⟨r₀, hr₀, hr₀μ, hr₀_eq⟩ :=
    exists_randomization_eq_comp (S' := T) (T' := S) (Ps := Ps) (P₀ := P₀)
      (X := W) (η := ξ₀) (f := f₀) hW hξ₀ hf₀ hWlaw
  let μU : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let Ω' : Type u := Ωs × (ℕ → I)
  let P' : Measure Ω' := Ps.prod μU
  let ξ' : ℕ → Ω' → S := fun n p ↦ r n (Y n p.1, p.2 (n + 1))
  let ξ₀' : Ω' → S := fun p ↦ r₀ (W p.1, p.2 0)
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hξ'_meas : ∀ n, Measurable (ξ' n) := by
    intro n
    exact (hr n).comp ((hY n |>.comp measurable_fst).prodMk
      ((measurable_pi_apply (n + 1)).comp measurable_snd))
  have hξ₀'_meas : Measurable ξ₀' :=
    hr₀.comp ((hW.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  have hμcomp (n : ℕ) :
      (condDistrib (ξ n) (f n ∘ ξ n) (P n)) ∘ₘ ((P n).map (f n ∘ ξ n)) =
        (P n).map (ξ n) := by
    have hdis := compProd_map_condDistrib (μ := P n) (X := f n ∘ ξ n) (Y := ξ n)
      ((hf n).comp (hξ n)).aemeasurable (hξ n).aemeasurable
    calc
      (condDistrib (ξ n) (f n ∘ ξ n) (P n)) ∘ₘ ((P n).map (f n ∘ ξ n))
          = (((P n).map (f n ∘ ξ n)) ⊗ₘ
              condDistrib (ξ n) (f n ∘ ξ n) (P n)).snd := by
              rw [Measure.snd_compProd]
      _ = ((P n).map (fun a ↦ (f n (ξ n a), ξ n a))).snd := by
            rw [hdis]
            rfl
      _ = (P n).map (ξ n) := Measure.snd_map_prodMk ((hf n).comp (hξ n)) (hξ n)
  have hμcomp₀ :
      (condDistrib ξ₀ (f₀ ∘ ξ₀) P₀) ∘ₘ (P₀.map (f₀ ∘ ξ₀)) = P₀.map ξ₀ := by
    have hdis := compProd_map_condDistrib (μ := P₀) (X := f₀ ∘ ξ₀) (Y := ξ₀)
      (hf₀.comp hξ₀).aemeasurable hξ₀.aemeasurable
    calc
      (condDistrib ξ₀ (f₀ ∘ ξ₀) P₀) ∘ₘ (P₀.map (f₀ ∘ ξ₀))
          = ((P₀.map (f₀ ∘ ξ₀)) ⊗ₘ condDistrib ξ₀ (f₀ ∘ ξ₀) P₀).snd := by
              rw [Measure.snd_compProd]
      _ = (P₀.map (fun a ↦ (f₀ (ξ₀ a), ξ₀ a))).snd := by
            rw [hdis]
            rfl
      _ = P₀.map ξ₀ := Measure.snd_map_prodMk (hf₀.comp hξ₀) hξ₀
  have hYlaw' (n : ℕ) : HasLaw (Y n) ((P n).map (f n ∘ ξ n)) Ps := by
    have hbase : HasLaw (f n ∘ ξ n) ((P n).map (f n ∘ ξ n)) (P n) :=
      ⟨((hf n).comp (hξ n)).aemeasurable, rfl⟩
    exact (hYlaw n).symm.hasLaw hbase
  have hWlaw' : HasLaw W (P₀.map (f₀ ∘ ξ₀)) Ps :=
    hWlaw.symm.hasLaw ⟨(hf₀.comp hξ₀).aemeasurable, rfl⟩
  have hξ'_law (n : ℕ) : HasLaw (ξ' n) ((P n).map (ξ n)) P' := by
    have h := hasLaw_comp_coord (Ps := Ps) (μ := condDistrib (ξ n) (f n ∘ ξ n) (P n))
      (r := r n) (X := Y n) (ν := (P n).map (f n ∘ ξ n)) (hr n) (hrmu n) (hY n)
      (hYlaw' n) (n + 1)
    rwa [hμcomp n] at h
  have hξ₀'_law : HasLaw ξ₀' (P₀.map ξ₀) P' := by
    have h := hasLaw_comp_coord (Ps := Ps) (μ := condDistrib ξ₀ (f₀ ∘ ξ₀) P₀)
      (r := r₀) (X := W) (ν := P₀.map (f₀ ∘ ξ₀)) hr₀ hr₀μ hW hWlaw' 0
    rwa [hμcomp₀] at h
  have hξ'_ident : ∀ n, IdentDistrib (ξ' n) (ξ n) P' (P n) := by
    intro n
    exact (hξ'_law n).identDistrib ⟨(hξ n).aemeasurable, rfl⟩
  have hξ₀'_ident : IdentDistrib ξ₀' ξ₀ P' P₀ :=
    hξ₀'_law.identDistrib ⟨hξ₀.aemeasurable, rfl⟩
  have h_ev_law (k : ℕ) : P'.map (fun p : Ω' ↦ (p.1, p.2 k)) =
      Ps.prod (volume : Measure I) := by
    have hcomp : (fun p : Ω' ↦ (p.1, p.2 k)) =
        Prod.map (id : Ωs → Ωs) (fun u : ℕ → I ↦ u k) := rfl
    rw [hcomp, ← Measure.map_prod_map Ps μU measurable_id (measurable_pi_apply k)]
    rw [Measure.map_id, Measure.infinitePi_map_eval]
  have h_eq_n (n : ℕ) : ∀ᵐ p ∂P', f n (ξ' n p) = Y n p.1 := by
    let Sn : Set (Ωs × I) := {q | Y n q.1 = f n (r n (Y n q.1, q.2))}
    have hpair_meas : Measurable (fun q : Ωs × I ↦
        (Y n q.1, f n (r n (Y n q.1, q.2)))) :=
      (hY n |>.comp measurable_fst).prodMk
        ((hf n).comp ((hr n).comp ((hY n |>.comp measurable_fst).prodMk measurable_snd)))
    have hSn : MeasurableSet Sn := measurableSet_diagonal.preimage hpair_meas
    have hprod_Sn : ∀ᵐ q ∂(Ps.prod (volume : Measure I)), q ∈ Sn :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hSn).2 (hr_eq n)
    have h_ev_meas : Measurable (fun p : Ω' ↦ (p.1, p.2 (n + 1))) :=
      measurable_fst.prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd)
    have hmap_ae : ∀ᵐ q ∂P'.map (fun p : Ω' ↦ (p.1, p.2 (n + 1))), q ∈ Sn := by
      rwa [h_ev_law (n + 1)]
    have hmem := (ae_map_iff h_ev_meas.aemeasurable hSn).1 hmap_ae
    filter_upwards [hmem] with p hp
    have hp' : Y n p.1 = f n (ξ' n p) := by simpa [Sn, ξ'] using hp
    exact hp'.symm
  have h_eq₀ : ∀ᵐ p ∂P', f₀ (ξ₀' p) = W p.1 := by
    let S0 : Set (Ωs × I) := {q | W q.1 = f₀ (r₀ (W q.1, q.2))}
    have hpair_meas : Measurable (fun q : Ωs × I ↦
        (W q.1, f₀ (r₀ (W q.1, q.2)))) :=
      (hW.comp measurable_fst).prodMk
        (hf₀.comp (hr₀.comp ((hW.comp measurable_fst).prodMk measurable_snd)))
    have hS0 : MeasurableSet S0 := measurableSet_diagonal.preimage hpair_meas
    have hprod_S0 : ∀ᵐ q ∂(Ps.prod (volume : Measure I)), q ∈ S0 :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hS0).2 hr₀_eq
    have h_ev_meas : Measurable (fun p : Ω' ↦ (p.1, p.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have hmap_ae : ∀ᵐ q ∂P'.map (fun p : Ω' ↦ (p.1, p.2 0)), q ∈ S0 := by
      rwa [h_ev_law 0]
    have hmem := (ae_map_iff h_ev_meas.aemeasurable hS0).1 hmap_ae
    filter_upwards [hmem] with p hp
    have hp' : W p.1 = f₀ (ξ₀' p) := by simpa [S0, ξ₀'] using hp
    exact hp'.symm
  have hlim_prod : ∀ᵐ p ∂P', Tendsto (fun n ↦ Y n p.1) atTop (𝓝 (W p.1)) := by
    have hEv : MeasurableSet {ω : Ωs | Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω))} :=
      MeasureTheory.measurableSet_tendsto_fun hY hW
    have hmap_ae : ∀ᵐ q ∂P'.map Prod.fst, Tendsto (fun n ↦ Y n q) atTop (𝓝 (W q)) := by
      rwa [measurePreserving_fst.map_eq]
    exact (ae_map_iff measurable_fst.aemeasurable hEv).1 hmap_ae
  have h_all_n : ∀ᵐ p ∂P', ∀ n, f n (ξ' n p) = Y n p.1 := ae_all_iff.2 h_eq_n
  have hconv_ae : ∀ᵐ p ∂P', Tendsto (fun n ↦ f n (ξ' n p)) atTop (𝓝 (f₀ (ξ₀' p))) := by
    filter_upwards [hlim_prod, h_all_n, h_eq₀] with p hlim_p hn h0
    have hfun : (fun n ↦ f n (ξ' n p)) = (fun n ↦ Y n p.1) := funext hn
    rw [hfun, h0]
    exact hlim_p
  exact ⟨Ω', inferInstance, P', ξ', ξ₀', hP', hξ'_meas, hξ₀'_meas, hξ₀'_ident, hξ'_ident, hconv_ae⟩

end Kallenberg.Internal.Conditioning
