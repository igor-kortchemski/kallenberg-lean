/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Kernel.DefinitionsSectionProduct
public import Kallenberg.Invariance.Disintegration

/-! # Auxiliary results: Recovery of the generating product from the triple product

Lemmas for the proofs of the statements of `Kallenberg.Kernel.SectionProducts`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal NNReal ProbabilityTheory

namespace Kallenberg.Internal.MeasuresAndKernels

/-- Check of the definition: for an s-finite measure and an s-finite kernel, the only product in the
sense of `IsSectionProduct` is Mathlib's `m ⊗ₘ κ`. -/
theorem isSectionProduct_iff_eq_compProd {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (m : Measure S) [SFinite m] (κ : Kernel S T) [IsSFiniteKernel κ] (P : Measure (S × T)) :
    IsSectionProduct m κ P ↔ P = m ⊗ₘ κ := by
  constructor
  · intro hP
    exact Measure.ext fun C hC ↦ (hP.apply_eq_lintegral hC).trans (Measure.compProd_apply hC).symm
  · rintro rfl
    exact ⟨fun C hC ↦ (Kernel.measurable_kernel_prodMk_left hC).aemeasurable,
      fun C hC ↦ Measure.compProd_apply hC⟩

/-- If `P` is the section product of `m` and `κ`, then every measurable `P`-null set has
`m`-almost everywhere null sections. -/
private lemma ae_measure_section_eq_zero {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {m : Measure S} {κ : Kernel S T} {P : Measure (S × T)}
    (hP : IsSectionProduct m κ P) {N : Set (S × T)} (hN : MeasurableSet N) (hN0 : P N = 0) :
    ∀ᵐ s ∂m, κ s (Prod.mk s ⁻¹' N) = 0 := by
  refine (lintegral_eq_zero_iff' (hP.aemeasurable hN)).1 ?_
  rw [← hP.apply_eq_lintegral hN]
  exact hN0

private abbrev orbitMap (G S T : Type*) [Group G] [MulAction G S] [MulAction G T] :
    (G × S) × T → S × T :=
  fun x ↦ (x.1.1⁻¹ • x.1.2, x.1.1⁻¹ • x.2)

private abbrev baseMap (G S : Type*) [Group G] [MulAction G S] : G × S → S :=
  fun x ↦ x.1⁻¹ • x.2

private lemma measurable_orbitMap {G S T : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T] :
    Measurable (orbitMap G S T) := by
  change Measurable (fun x : (G × S) × T ↦ (x.1.1⁻¹ • x.1.2, x.1.1⁻¹ • x.2))
  have hG : Measurable (fun x : (G × S) × T ↦ x.1.1⁻¹) :=
    measurable_inv.comp (measurable_fst.comp measurable_fst)
  have hS : Measurable (fun x : (G × S) × T ↦ x.1.2) :=
    measurable_snd.comp measurable_fst
  have hT : Measurable (fun x : (G × S) × T ↦ x.2) := measurable_snd
  exact (hG.smul hS).prod (hG.smul hT)

private lemma measurable_baseMap {G S : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S] :
    Measurable (baseMap G S) := by
  change Measurable (fun x : G × S ↦ x.1⁻¹ • x.2)
  exact (measurable_inv.comp measurable_fst).smul measurable_snd

private lemma sectionProduct_map_apply_generated {G S T : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
    {k : Kernel S T} {μ : Kernel (G × S) T}
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (k (r⁻¹ • s)).map (r • ·))
    {C : Set (S × T)} (hC : MeasurableSet C) (r : G) (s : S) :
    μ (r, s) (Prod.mk (r, s) ⁻¹' (orbitMap G S T ⁻¹' C)) =
      k (r⁻¹ • s) (Prod.mk (r⁻¹ • s) ⁻¹' C) := by
  have hpre : Prod.mk (r, s) ⁻¹' (orbitMap G S T ⁻¹' C) =
      (fun t : T ↦ r⁻¹ • t) ⁻¹' (Prod.mk (r⁻¹ • s) ⁻¹' C) := by
    ext t
    simp [orbitMap]
  have hD : MeasurableSet ((fun t : T ↦ r⁻¹ • t) ⁻¹' (Prod.mk (r⁻¹ • s) ⁻¹' C)) :=
    (measurable_const_smul (r⁻¹)) (measurable_prodMk_left hC)
  calc
    μ (r, s) (Prod.mk (r, s) ⁻¹' (orbitMap G S T ⁻¹' C))
        = μ (r, s) ((fun t : T ↦ r⁻¹ • t) ⁻¹' (Prod.mk (r⁻¹ • s) ⁻¹' C)) := by rw [hpre]
    _ = ((k (r⁻¹ • s)).map (r • ·))
          ((fun t : T ↦ r⁻¹ • t) ⁻¹' (Prod.mk (r⁻¹ • s) ⁻¹' C)) := by
          rw [hμ r s]
    _ = k (r⁻¹ • s)
          ((fun t : T ↦ r • t) ⁻¹' ((fun t : T ↦ r⁻¹ • t) ⁻¹' (Prod.mk (r⁻¹ • s) ⁻¹' C))) :=
          Measure.map_apply (measurable_const_smul r) hD
    _ = k (r⁻¹ • s) (Prod.mk (r⁻¹ • s) ⁻¹' C) := by
          congr 1
          ext t
          simp

private lemma sectionProduct_integrand_indicator_generated {G S T : Type*} [Group G]
    [MulAction G S] [MulAction G T]
    [MeasurableSpace G] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableInv G] [MeasurableSMul₂ G S] [MeasurableSMul₂ G T]
    {μ : Kernel (G × S) T} {k : Kernel S T}
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (k (r⁻¹ • s)).map (r • ·))
    {B : Set G} {C : Set (S × T)} (hC : MeasurableSet C) :
    ∀ x : G × S,
      μ x (Prod.mk x ⁻¹' ((fun y : (G × S) × T ↦ y.1.1) ⁻¹' B ∩ orbitMap G S T ⁻¹' C)) =
        ((fun y : G × S ↦ y.1) ⁻¹' B).indicator
          (fun y : G × S ↦ k (y.1⁻¹ • y.2) (Prod.mk (y.1⁻¹ • y.2) ⁻¹' C)) x := by
  intro x
  rcases x with ⟨r, s⟩
  by_cases hr : r ∈ B
  · have hpre : Prod.mk (r, s) ⁻¹' ((fun y : (G × S) × T ↦ y.1.1) ⁻¹' B ∩ orbitMap G S T ⁻¹' C) =
        Prod.mk (r, s) ⁻¹' (orbitMap G S T ⁻¹' C) := by
      ext t
      simp [hr]
    rw [hpre, sectionProduct_map_apply_generated hμ hC r s]
    simp [hr]
  · have hpre : Prod.mk (r, s) ⁻¹' ((fun y : (G × S) × T ↦ y.1.1) ⁻¹' B ∩ orbitMap G S T ⁻¹' C) =
        ∅ := by
      ext t
      simp [hr]
    rw [hpre, measure_empty]
    simp [hr]

private lemma kernel_section_indicator_generated {G S : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    {ν : Kernel G S} {m : Measure S}
    (hν : ∀ r : G, ν r = m.map (r • ·)) {B : Set G} {E : Set S} (hE : MeasurableSet E) (r : G) :
    ν r (Prod.mk r ⁻¹' (baseMap G S ⁻¹' E ∩ (fun x : G × S ↦ x.1) ⁻¹' B)) =
      B.indicator (fun _ ↦ m E) r := by
  by_cases hr : r ∈ B
  · have hpre : Prod.mk r ⁻¹' (baseMap G S ⁻¹' E ∩ (fun x : G × S ↦ x.1) ⁻¹' B) =
        (fun s : S ↦ r⁻¹ • s) ⁻¹' E := by
      ext t
      simp [baseMap, hr]
    rw [hpre, hν r, Measure.map_apply (measurable_const_smul r) ((measurable_const_smul (r⁻¹)) hE)]
    have hset : (fun s : S ↦ r • s) ⁻¹' ((fun s : S ↦ r⁻¹ • s) ⁻¹' E) = E := by
      ext t
      simp
    rw [hset, Set.indicator_of_mem hr]
  · have hpre : Prod.mk r ⁻¹' (baseMap G S ⁻¹' E ∩ (fun x : G × S ↦ x.1) ⁻¹' B) = ∅ := by
      ext t
      simp [baseMap, hr]
    rw [hpre, measure_empty]
    simp [hr]

private lemma map_restrict_fst_smul_generated {G S : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    {lam : Measure G} {ν : Kernel G S} {β : Measure (G × S)} {m : Measure S}
    (hβ : IsSectionProduct lam ν β) (hν : ∀ r : G, ν r = m.map (r • ·))
    {B : Set G} (hB : MeasurableSet B) :
    (β.restrict ((fun x : G × S ↦ x.1) ⁻¹' B)).map (baseMap G S) = (lam B) • m := by
  ext E hE
  have hBpre : MeasurableSet ((fun x : G × S ↦ x.1) ⁻¹' B) := measurable_fst hB
  have hpm : Measurable (baseMap G S) := measurable_baseMap
  rw [Measure.map_apply hpm hE, Measure.restrict_apply' hBpre, Measure.smul_apply, smul_eq_mul]
  have hD : MeasurableSet (baseMap G S ⁻¹' E ∩ (fun x : G × S ↦ x.1) ⁻¹' B) :=
    (hpm hE).inter hBpre
  rw [hβ.apply_eq_lintegral hD]
  have hfun : (fun r : G ↦
      ν r (Prod.mk r ⁻¹' (baseMap G S ⁻¹' E ∩ (fun x : G × S ↦ x.1) ⁻¹' B))) =
      B.indicator (fun _ ↦ m E) := by
    funext r
    exact kernel_section_indicator_generated hν hE r
  rw [hfun, lintegral_indicator_const hB (m E), mul_comm]

private lemma aemeasurable_section_kernel_of_generated {G S T : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
    {lam : Measure G} [NeZero lam] {ν : Kernel G S} {μ : Kernel (G × S) T}
    {β : Measure (G × S)} {ρ : Measure ((G × S) × T)}
    (hβ : IsSectionProduct lam ν β) (hρ : IsSectionProduct β μ ρ)
    {m : Measure S} {k : Kernel S T} (hν : ∀ r : G, ν r = m.map (r • ·))
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (k (r⁻¹ • s)).map (r • ·))
    {C : Set (S × T)} (hC : MeasurableSet C) :
    AEMeasurable (fun s ↦ k s (Prod.mk s ⁻¹' C)) m := by
  have hQ : Measurable (orbitMap G S T) := measurable_orbitMap
  set C' : Set ((G × S) × T) := orbitMap G S T ⁻¹' C with hC'_def
  have hC' : MeasurableSet C' := hQ hC
  set g : G × S → ℝ≥0∞ := fun x ↦ μ x (Prod.mk x ⁻¹' C') with hg_def
  have hg : AEMeasurable g β := hρ.aemeasurable hC'
  let H : G × S → ℝ≥0∞ := hg.mk g
  have hH : Measurable H := hg.measurable_mk
  have hN0 : β {x : G × S | H x ≠ g x} = 0 := by
    have h := hg.ae_eq_mk
    rw [Filter.EventuallyEq, ae_iff] at h
    simpa only [ne_eq, eq_comm] using h
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hN0
  have hN_ae : ∀ᵐ r ∂lam, ν r (Prod.mk r ⁻¹' N) = 0 :=
    ae_measure_section_eq_zero hβ hN_meas hN_null
  obtain ⟨r₀, hr₀⟩ := hN_ae.exists
  have hm0 : m ((fun s : S ↦ r₀ • s) ⁻¹' (Prod.mk r₀ ⁻¹' N)) = 0 := by
    rw [hν r₀, Measure.map_apply (measurable_const_smul r₀) (measurable_prodMk_left hN_meas)] at hr₀
    exact hr₀
  have hfeq : (fun s : S ↦ k s (Prod.mk s ⁻¹' C)) =ᵐ[m] (fun s : S ↦ H (r₀, r₀ • s)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm0] with s hs
    have hnotN : (r₀, r₀ • s) ∉ N := by
      intro hmem
      exact hs (Set.mem_preimage.2 (Set.mem_preimage.2 hmem))
    have hHg : H (r₀, r₀ • s) = μ (r₀, r₀ • s) (Prod.mk (r₀, r₀ • s) ⁻¹' C') := by
      by_contra hne
      exact hnotN (hN_sub hne)
    rw [hHg, hC'_def, sectionProduct_map_apply_generated hμ hC r₀ (r₀ • s), inv_smul_smul]
  have hmeas_repr : Measurable (fun s : S ↦ H (r₀, r₀ • s)) :=
    hH.comp (Measurable.prod measurable_const (measurable_const_smul r₀))
  exact hmeas_repr.aemeasurable.congr hfeq.symm

private lemma apply_eq_lintegral_smul_map_restrict {G S T : Type*} [Group G]
    [MeasurableSpace G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
    {lam : Measure G} [NeZero lam]
    {ν : Kernel G S} {μ : Kernel (G × S) T} {β : Measure (G × S)} {ρ : Measure ((G × S) × T)}
    (hβ : IsSectionProduct lam ν β) (hρ : IsSectionProduct β μ ρ)
    {m : Measure S} {k : Kernel S T} (hν : ∀ r : G, ν r = m.map (r • ·))
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (k (r⁻¹ • s)).map (r • ·))
    {B : Set G} (hB : MeasurableSet B) (hB0 : 0 < lam B) (hBt : lam B < ∞)
    {C : Set (S × T)} (hC : MeasurableSet C) :
    ((lam B)⁻¹ • (ρ.restrict ((fun x : (G × S) × T ↦ x.1.1) ⁻¹' B)).map (orbitMap G S T)) C =
      ∫⁻ s, k s (Prod.mk s ⁻¹' C) ∂m := by
  let f : S → ℝ≥0∞ := fun s ↦ k s (Prod.mk s ⁻¹' C)
  let D : Set ((G × S) × T) := (fun x : (G × S) × T ↦ x.1.1) ⁻¹' B
  let E : Set (G × S) := (fun x : G × S ↦ x.1) ⁻¹' B
  have hD : MeasurableSet D := (measurable_fst.comp measurable_fst) hB
  have hE : MeasurableSet E := measurable_fst hB
  have hQ : Measurable (orbitMap G S T) := measurable_orbitMap
  have hC' : MeasurableSet (orbitMap G S T ⁻¹' C) := hQ hC
  have hDC : MeasurableSet (D ∩ orbitMap G S T ⁻¹' C) := hD.inter hC'
  calc
    ((lam B)⁻¹ • (ρ.restrict D).map (orbitMap G S T)) C
        = (lam B)⁻¹ * ((ρ.restrict D).map (orbitMap G S T)) C := by
            rw [Measure.smul_apply, smul_eq_mul]
    _ = (lam B)⁻¹ * (ρ.restrict D) (orbitMap G S T ⁻¹' C) := by
            rw [Measure.map_apply hQ hC]
    _ = (lam B)⁻¹ * ρ (orbitMap G S T ⁻¹' C ∩ D) := by
            rw [Measure.restrict_apply' hD]
    _ = (lam B)⁻¹ * ρ (D ∩ orbitMap G S T ⁻¹' C) := by
            rw [Set.inter_comm]
    _ = (lam B)⁻¹ * ∫⁻ x : G × S, μ x (Prod.mk x ⁻¹' (D ∩ orbitMap G S T ⁻¹' C)) ∂β := by
            rw [hρ.apply_eq_lintegral hDC]
    _ = (lam B)⁻¹ * ∫⁻ x : G × S, E.indicator (fun x : G × S ↦ f (baseMap G S x)) x ∂β := by
            congr 1
            refine lintegral_congr fun x ↦ ?_
            simpa [D, E, f, baseMap] using
              sectionProduct_integrand_indicator_generated hμ hC x
    _ = (lam B)⁻¹ * ∫⁻ x : G × S, f (baseMap G S x) ∂(β.restrict E) := by
            congr 1
            exact lintegral_indicator hE (fun x : G × S ↦ f (baseMap G S x))
    _ = (lam B)⁻¹ * ∫⁻ s : S, f s ∂((β.restrict E).map (baseMap G S)) := by
            congr 1
            have hf : AEMeasurable f ((β.restrict E).map (baseMap G S)) := by
              rw [map_restrict_fst_smul_generated hβ hν hB]
              exact (aemeasurable_section_kernel_of_generated hβ hρ hν hμ hC).smul_measure (lam B)
            exact (lintegral_map' hf (measurable_baseMap.aemeasurable)).symm
    _ = (lam B)⁻¹ * ∫⁻ s : S, f s ∂((lam B) • m) := by
            rw [map_restrict_fst_smul_generated hβ hν hB]
    _ = (lam B)⁻¹ * ((lam B) * ∫⁻ s : S, f s ∂m) := by
            rw [lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ s : S, f s ∂m := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hB0.ne' hBt.ne, one_mul]

section GeneratingProduct

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

/-- For [kallenberg2021], Corollary 3.15 (iii), let `lam` be σ-finite and nonzero and let
`ρ = lam ⊗ ν ⊗ μ` on `G × S × T`. Suppose the kernels are generated as in (ii) by a measure `m` on
`S` and a kernel `k` from `S` to `T`. Thus `ν_r` is the image of `m` under the shift by `r`, and
`μ_{r,s}` is the image of `k_{r⁻¹s}` under the shift by `r`. The product `χ = m ⊗ k` exists and is
unique. For every measurable `B` with `0 < lam B < ∞`, `χ` is `(lam B)⁻¹` times the image of the
restriction of `ρ` to `B × S × T` under `(r, s, t) ↦ (r⁻¹s, r⁻¹t)`. All products are in the sense of
`IsSectionProduct`, and `β` is the intermediate product `lam ⊗ ν`. It is not needed that `lam` be
Haar, that `S` or `T` be standard Borel, that `ρ` be σ-finite or jointly invariant, or that `m`,
`k`, `ν`, `μ`, `β` or `ρ` be finite. -/
theorem exists_isSectionProduct_eq_smul_map_restrict_of_generated (lam : Measure G) [SigmaFinite lam] [NeZero lam]
    {ν : Kernel G S} {μ : Kernel (G × S) T} {β : Measure (G × S)} {ρ : Measure ((G × S) × T)}
    (hβ : IsSectionProduct lam ν β) (hρ : IsSectionProduct β μ ρ)
    {m : Measure S} {k : Kernel S T} (hν : ∀ r : G, ν r = m.map (r • ·))
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (k (r⁻¹ • s)).map (r • ·)) :
    ∃ χ : Measure (S × T), IsSectionProduct m k χ ∧ (∀ χ' : Measure (S × T), IsSectionProduct m k χ' → χ' = χ) ∧
      ∀ B : Set G, MeasurableSet B → 0 < lam B → lam B < ∞ →
        χ = (lam B)⁻¹ • (ρ.restrict ((fun x : (G × S) × T ↦ x.1.1) ⁻¹' B)).map
          (fun x : (G × S) × T ↦ (x.1.1⁻¹ • x.1.2, x.1.1⁻¹ • x.2)) := by
  obtain ⟨B, hB, -, hB0, hBt⟩ :=
    exists_subset_measure_lt_top (μ := lam) (s := Set.univ) (r := 0) MeasurableSet.univ
      (by simpa using Measure.measure_univ_pos.2 (NeZero.ne lam))
  let χ : Measure (S × T) :=
    (lam B)⁻¹ • (ρ.restrict ((fun x : (G × S) × T ↦ x.1.1) ⁻¹' B)).map (orbitMap G S T)
  have hχ : IsSectionProduct m k χ := by
    refine ⟨?_, ?_⟩
    · intro C hC
      exact aemeasurable_section_kernel_of_generated hβ hρ hν hμ hC
    · intro C hC
      exact apply_eq_lintegral_smul_map_restrict hβ hρ hν hμ hB hB0 hBt hC
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro χ' hχ'
    refine Measure.ext fun C hC ↦ ?_
    rw [hχ'.apply_eq_lintegral hC, hχ.apply_eq_lintegral hC]
  · intro B' hB' hB'0 hB't
    have hχ' : IsSectionProduct m k
        ((lam B')⁻¹ • (ρ.restrict ((fun x : (G × S) × T ↦ x.1.1) ⁻¹' B')).map (orbitMap G S T)) := by
      refine ⟨?_, ?_⟩
      · intro C hC
        exact aemeasurable_section_kernel_of_generated hβ hρ hν hμ hC
      · intro C hC
        exact apply_eq_lintegral_smul_map_restrict hβ hρ hν hμ hB' hB'0 hB't hC
    refine Measure.ext fun C hC ↦ ?_
    rw [hχ.apply_eq_lintegral hC, hχ'.apply_eq_lintegral hC]

/-- For [kallenberg2021], Corollary 3.15 (iii), let `lam` be σ-finite and nonzero. If the same `ρ`
on `G × S × T` has two disintegrations `ρ = lam ⊗ ν₁ ⊗ μ₁ = lam ⊗ ν₂ ⊗ μ₂`, generated as in (ii) by
the pairs `(m₁, k₁)` and `(m₂, k₂)`, then `m₁ ⊗ k₁` and `m₂ ⊗ k₂` exist in the sense of
`IsSectionProduct` and are the same measure `χ`. It is not needed that the generating measures be
σ-finite or that the generating kernels be s-finite. The theorem
`MeasureTheory.Measure.compProd_eq_of_generated_disintegrations`, where the measures are σ-finite
and the kernels s-finite, is a special case by
`MeasureTheory.Measure.isSectionProduct_iff_eq_compProd`. -/
theorem exists_isSectionProduct_and_isSectionProduct_of_generated (lam : Measure G) [SigmaFinite lam] [NeZero lam]
    {ρ : Measure ((G × S) × T)}
    {ν₁ : Kernel G S} {μ₁ : Kernel (G × S) T} {β₁ : Measure (G × S)}
    (hβ₁ : IsSectionProduct lam ν₁ β₁) (hρ₁ : IsSectionProduct β₁ μ₁ ρ)
    {m₁ : Measure S} {k₁ : Kernel S T} (hν₁ : ∀ r : G, ν₁ r = m₁.map (r • ·))
    (hμ₁ : ∀ (r : G) (s : S), μ₁ (r, s) = (k₁ (r⁻¹ • s)).map (r • ·))
    {ν₂ : Kernel G S} {μ₂ : Kernel (G × S) T} {β₂ : Measure (G × S)}
    (hβ₂ : IsSectionProduct lam ν₂ β₂) (hρ₂ : IsSectionProduct β₂ μ₂ ρ)
    {m₂ : Measure S} {k₂ : Kernel S T} (hν₂ : ∀ r : G, ν₂ r = m₂.map (r • ·))
    (hμ₂ : ∀ (r : G) (s : S), μ₂ (r, s) = (k₂ (r⁻¹ • s)).map (r • ·)) :
    ∃ χ : Measure (S × T), IsSectionProduct m₁ k₁ χ ∧ IsSectionProduct m₂ k₂ χ := by
  obtain ⟨χ₁, hχ₁, -, hform₁⟩ :=
    exists_isSectionProduct_eq_smul_map_restrict_of_generated lam hβ₁ hρ₁ hν₁ hμ₁
  obtain ⟨χ₂, hχ₂, -, hform₂⟩ :=
    exists_isSectionProduct_eq_smul_map_restrict_of_generated lam hβ₂ hρ₂ hν₂ hμ₂
  obtain ⟨B, hB, -, hB0, hBt⟩ :=
    exists_subset_measure_lt_top (μ := lam) (s := Set.univ) (r := 0) MeasurableSet.univ
      (by simpa using Measure.measure_univ_pos.2 (NeZero.ne lam))
  have hEq : χ₁ = χ₂ :=
    (hform₁ B hB hB0 hBt).trans (hform₂ B hB hB0 hBt).symm
  exact ⟨χ₁, hχ₁, by rwa [hEq]⟩

end GeneratingProduct

end Kallenberg.Internal.MeasuresAndKernels
