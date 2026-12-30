/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.PalmKernelExistence
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! # Duality between conditional intensities and Palm kernels

Proof of Theorem 31.13 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.PalmCriteria`. The
two disintegrations of the Campbell measure are compared with the product of the two base measures:
absolute continuity of the rows, and densities of the rows, are properties of the joint measure
(`compProd_absolutelyContinuous_prod_iff` and `compProd_eq_withDensity_prod_iff`), and these are
symmetric in the two variables. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Disintegrations and product measures -/

section Product

variable {Ω X Y : Type*} {m : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Y]

/-- If the image measure `P.map η` and an s-finite kernel `κ` have a composition product dominated
by `(P.map η).prod L`, then almost surely the row `κ (η ω)` is dominated by `L`, and conversely.
This is the form of `compProd_absolutelyContinuous_prod_iff` with the base measure given as a law.
No measurability of the set of the `x` with `κ x ≪ L` is needed. -/
theorem map_compProd_absolutelyContinuous_prod_iff [MeasurableSpace.CountableOrCountablyGenerated X Y] {P : Measure Ω} {η : Ω → X}
    (hη : Measurable η) [SFinite (P.map η)] (L : Measure Y) [SFinite L] (κ : Kernel X Y) [IsSFiniteKernel κ] :
    P.map η ⊗ₘ κ ≪ (P.map η).prod L ↔ ∀ᵐ ω ∂P, κ (η ω) ≪ L := by
  constructor
  · intro h
    refine ae_of_ae_map (p := fun x ↦ κ x ≪ L) hη.aemeasurable ?_
    have hL : L ≪ L.toFinite := absolutelyContinuous_toFinite L
    have hprod : (P.map η).prod L ≪ P.map η ⊗ₘ Kernel.const X L.toFinite := by
      rw [Measure.compProd_const]
      exact Measure.AbsolutelyContinuous.rfl.prod hL
    have hn : ∀ n, ∀ᵐ x ∂(P.map η), Kernel.seq κ n x ≪ L := by
      intro n
      have hle : P.map η ⊗ₘ Kernel.seq κ n ≪ P.map η ⊗ₘ κ := by
        refine Measure.AbsolutelyContinuous.compProd_right (Eventually.of_forall fun x ↦ ?_)
        rw [← Kernel.measure_sum_seq κ x]
        exact (Measure.le_sum (fun i ↦ Kernel.seq κ i x) n).absolutelyContinuous
      filter_upwards [((hle.trans h).trans hprod).kernel_of_compProd] with x hx
      rw [Kernel.const_apply] at hx
      exact hx.trans (toFinite_absolutelyContinuous L)
    filter_upwards [ae_all_iff.2 hn] with x hx
    rw [← Kernel.measure_sum_seq κ x]
    exact Measure.absolutelyContinuous_sum_left hx
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    have h0 := ae_of_ae_map hη.aemeasurable ((Measure.measure_prod_null hA).1 hA0)
    rw [Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hη]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h, h0] with ω hω hω0
    exact hω hω0

/-- For s-finite measures `ν`, `L` and an s-finite kernel `κ`, the measure `ν ⊗ₘ κ` is dominated by
`ν.prod L` iff almost every row `κ x` is dominated by `L`. Used for Theorem 31.13 (ii) of
[kallenberg2021]. -/
theorem compProd_absolutelyContinuous_prod_iff [MeasurableSpace.CountableOrCountablyGenerated X Y] (ν : Measure X) [SFinite ν]
    (L : Measure Y) [SFinite L] (κ : Kernel X Y) [IsSFiniteKernel κ] :
    ν ⊗ₘ κ ≪ ν.prod L ↔ ∀ᵐ x ∂ν, κ x ≪ L := by
  have hid : ν.map id = ν := Measure.map_id
  have hs : SFinite (ν.map id) := by rw [hid]; infer_instance
  have h := map_compProd_absolutelyContinuous_prod_iff (P := ν) (η := id) measurable_id L κ
  rwa [hid] at h

/-- A density of a σ-finite measure with respect to any measure is almost everywhere finite. -/
theorem ae_lt_top_of_sigmaFinite_withDensity {μ : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    ∀ᵐ x ∂μ, f x < ∞ := by
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite (μ.withDensity f) one_ne_zero
  have hwm' : Measurable fun x ↦ (w x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hwm
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hwm'] at hwint
  filter_upwards [ae_lt_top (hf.mul hwm') (hwint.trans ENNReal.one_lt_top).ne] with x hx
  by_contra hfx
  rw [not_lt_top_iff] at hfx
  have hw : (w x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hwpos x).ne'
  simp [hfx, ENNReal.top_mul hw] at hx

/-- If `P.map η ⊗ₘ κ` is σ-finite, a measurable `f ≥ 0` is its density with respect to
`(P.map η).prod L` iff almost surely `f (η ω, ·)` is a density of the row `κ (η ω)` with respect to
`L`. This is the form of `compProd_eq_withDensity_prod_iff` with the base measure given as a law. -/
theorem map_compProd_eq_withDensity_prod_iff [MeasurableSpace.CountableOrCountablyGenerated X Y] {P : Measure Ω} {η : Ω → X}
    (hη : Measurable η) [SigmaFinite (P.map η)] (L : Measure Y) [SFinite L] (κ : Kernel X Y) [IsSFiniteKernel κ]
    [SigmaFinite (P.map η ⊗ₘ κ)] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    P.map η ⊗ₘ κ = ((P.map η).prod L).withDensity f ↔ ∀ᵐ ω ∂P, κ (η ω) = L.withDensity fun y ↦ f (η ω, y) := by
  constructor
  · intro h
    refine ae_of_ae_map (p := fun x ↦ κ x = L.withDensity fun y ↦ f (x, y)) hη.aemeasurable ?_
    have hσ : SigmaFinite (((P.map η).prod L).withDensity f) := by rw [← h]; infer_instance
    have hfin : ∀ᵐ z ∂((P.map η).prod L), f z < ∞ := ae_lt_top_of_sigmaFinite_withDensity hf
    let g : X → Y → ℝ≥0∞ := fun x y ↦ ((f (x, y)).toNNReal : ℝ≥0∞)
    have hg : Measurable (Function.uncurry g) := measurable_coe_nnreal_ennreal.comp hf.ennreal_toNNReal
    have hfg : f =ᵐ[(P.map η).prod L] fun z ↦ g z.1 z.2 := hfin.mono fun z hz ↦ (ENNReal.coe_toNNReal hz.ne).symm
    have hgs : IsSFiniteKernel ((Kernel.const X L).withDensity g) :=
      Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.coe_ne_top
    have hC : P.map η ⊗ₘ κ = P.map η ⊗ₘ (Kernel.const X L).withDensity g := by
      rw [Measure.compProd_withDensity hg, Measure.compProd_const, h, withDensity_congr_ae hfg]
    filter_upwards [Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hC, Measure.ae_ae_of_ae_prod hfg] with x hx hx'
    rw [hx, Kernel.withDensity_apply _ hg, Kernel.const_apply]
    exact (withDensity_congr_ae hx').symm
  · intro h
    ext A hA
    rw [Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hη, withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_prod _ (hf.indicator hA).aemeasurable, lintegral_map (hf.indicator hA).lintegral_prod_right' hη]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [hω, withDensity_apply _ (measurable_prodMk_left hA), ← lintegral_indicator (measurable_prodMk_left hA)]
    rfl

/-- If `ν ⊗ₘ κ` is σ-finite, a measurable `f ≥ 0` is its density with respect to `ν.prod L` iff
`f (x, ·)` is a density of the row `κ x` with respect to `L`, for almost every `x`. Used for Theorem
31.13 (iii) of [kallenberg2021]. -/
theorem compProd_eq_withDensity_prod_iff [MeasurableSpace.CountableOrCountablyGenerated X Y] (ν : Measure X) [SigmaFinite ν]
    (L : Measure Y) [SFinite L] (κ : Kernel X Y) [IsSFiniteKernel κ] [SigmaFinite (ν ⊗ₘ κ)] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ν ⊗ₘ κ = (ν.prod L).withDensity f ↔ ∀ᵐ x ∂ν, κ x = L.withDensity fun y ↦ f (x, y) := by
  have hid : ν.map id = ν := Measure.map_id
  have hs : SigmaFinite (ν.map id) := by rw [hid]; infer_instance
  have hs' : SigmaFinite (ν.map id ⊗ₘ κ) := by rw [hid]; infer_instance
  have h := map_compProd_eq_withDensity_prod_iff (P := ν) (η := id) measurable_id L κ hf
  rwa [hid] at h

/-- The exchange of the two coordinates transports a density with respect to a product measure. -/
private theorem map_swap_withDensity_prod (ν : Measure X) [SFinite ν] (L : Measure Y) [SFinite L] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ((ν.prod L).withDensity f).map Prod.swap = (L.prod ν).withDensity fun z ↦ f z.swap := by
  ext A hA
  have hf' : Measurable fun z : Y × X ↦ f z.swap := hf.comp measurable_swap
  rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA, ← Measure.prod_swap (μ := ν) (ν := L),
    setLIntegral_map hA hf' measurable_swap]
  simp only [Prod.swap_swap]

/-- Domination by a product measure is preserved by the exchange of the two coordinates. -/
private theorem map_swap_absolutelyContinuous_prod_iff (ν : Measure X) [SFinite ν] (L : Measure Y) [SFinite L] {μ : Measure (X × Y)} :
    μ.map Prod.swap ≪ L.prod ν ↔ μ ≪ ν.prod L := by
  constructor
  · intro h
    have h' := h.map (measurable_swap : Measurable (Prod.swap : Y × X → X × Y))
    rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap] at h'
    simpa using h'
  · intro h
    have h' := h.map (measurable_swap : Measurable (Prod.swap : X × Y → Y × X))
    rwa [Measure.prod_swap] at h'

end Product

/-! ### The duality -/

section Duality

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] {ξ : Ω → Measure S} {η : Ω → T}

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T] in
/-- The second marginal of the Campbell measure `C_{ξ,η}` is dominated by the law of `η`. -/
theorem snd_campbellMeasure_absolutelyContinuous (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    (campbellMeasure ξ η P).snd ≪ P.map η := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  have hA' : MeasurableSet (Prod.snd ⁻¹' A : Set (S × T)) := measurable_snd hA
  rw [Measure.snd_apply hA, ← lintegral_indicator_one hA', lintegral_campbellMeasure hξ hη (measurable_one.indicator hA')]
  rw [Measure.map_apply hη hA] at hA0
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω
  have hω' : η ω ∉ A := hω
  simp [Set.indicator, hω']

/-- [kallenberg2021], Theorem 31.13 (i): the conditional intensity `E(ξ | η)` and the Palm kernel of
`η` for a supporting measure `ν` exist as σ-finite kernels at the same time, namely when the
Campbell measure is σ-finite. -/
theorem sigmaFinite_campbellMeasure_condIntensity_palmKernel_tfae (hξ : IsRandomMeasure ξ P) (hη : Measurable η) {ν : Measure S}
    (hν : IsSupportingMeasure ν ξ P) :
    List.TFAE [SigmaFinite (campbellMeasure ξ η P), ∃ ρ : Kernel T S, IsConditionalIntensity ρ ξ η P ∧ Kernel.IsJointlySigmaFinite ρ,
      ∃ κ : Kernel S T, IsPalmKernel κ ν ξ η P] := by
  have hνσ : SigmaFinite ν := hν.sigmaFinite
  have hL : IsProbabilityMeasure (P.map η) := (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).2 inferInstance
  tfae_have 1 → 3 := fun _ ↦ exists_isPalmKernel_of_absolutelyContinuous hξ hη ν hν.absolutelyContinuous_intensity
  tfae_have 3 → 1 := fun ⟨_, hκ⟩ ↦ sigmaFinite_campbellMeasure_of_isPalmKernel hκ
  tfae_have 1 → 2 := by
    intro _
    have hσ : SigmaFinite ((campbellMeasure ξ η P).map Prod.swap) :=
      Kallenberg.Internal.Measure.sigmaFinite_map_of_leftInverse _ measurable_swap measurable_swap Prod.swap_swap
    have hfst : ((campbellMeasure ξ η P).map Prod.swap).fst ≪ P.map η := by
      rw [Measure.fst_map_swap]
      exact snd_campbellMeasure_absolutelyContinuous hξ hη
    obtain ⟨ρ, hρs, hρj, hρ⟩ := Kallenberg.Internal.Measure.exists_compProd_eq_of_fst_ac _ (P.map η) hfst
    exact ⟨ρ, ⟨inferInstance, hρs, hρ⟩, hρj⟩
  tfae_have 2 → 1 := by
    rintro ⟨ρ, hρ, hρj⟩
    have hρs : IsSFiniteKernel ρ := hρ.isSFiniteKernel
    have hσ : SigmaFinite ((campbellMeasure ξ η P).map Prod.swap) := by
      rw [hρ.map_swap_campbellMeasure_eq]
      exact sigmaFinite_compProd_of_isJointlySigmaFinite (P.map η) ρ hρj
    exact SigmaFinite.of_map _ measurable_swap.aemeasurable hσ
  tfae_finish

set_option linter.unusedSectionVars false in -- the main statement assumes `[Bornology S]`
omit [LocalizedSpace S] in
/-- [kallenberg2021], Theorem 31.13 (iii): a measurable function `f ≥ 0` on `S × T` gives the
densities of the conditional intensity with respect to `ν` iff it gives the densities of the Palm
measures of `η` with respect to the law of `η`. -/
theorem ae_condIntensity_eq_withDensity_iff_ae_palmKernel_eq_withDensity (hη : Measurable η) {ν : Measure S}
    {ρ : Kernel T S} (hρ : IsConditionalIntensity ρ ξ η P) {κ : Kernel S T} (hκ : IsPalmKernel κ ν ξ η P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    (∀ᵐ ω ∂P, ρ (η ω) = ν.withDensity fun s ↦ f (s, η ω)) ↔ ∀ᵐ s ∂ν, κ s = (P.map η).withDensity fun t ↦ f (s, t) := by
  have hνσ : SigmaFinite ν := hκ.sigmaFinite
  have hκs : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hρs : IsSFiniteKernel ρ := hρ.isSFiniteKernel
  have hL : IsProbabilityMeasure (P.map η) := (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).2 inferInstance
  have hC : SigmaFinite (campbellMeasure ξ η P) := sigmaFinite_campbellMeasure_of_isPalmKernel hκ
  have hCκ : SigmaFinite (ν ⊗ₘ κ) := by rw [← hκ.campbellMeasure_eq]; exact hC
  have hCρ : SigmaFinite (P.map η ⊗ₘ ρ) := by
    rw [← hρ.map_swap_campbellMeasure_eq]
    exact Kallenberg.Internal.Measure.sigmaFinite_map_of_leftInverse _ measurable_swap measurable_swap Prod.swap_swap
  have h1 := map_compProd_eq_withDensity_prod_iff (P := P) hη ν ρ (f := fun z ↦ f z.swap) (hf.comp measurable_swap)
  have h2 := compProd_eq_withDensity_prod_iff ν (P.map η) κ hf
  have hswap : Function.Injective (Measure.map (Prod.swap : S × T → T × S)) := MeasurableEquiv.prodComm.measurableEmbedding.map_injective
  rw [← hρ.map_swap_campbellMeasure_eq, ← map_swap_withDensity_prod ν (P.map η) hf, hswap.eq_iff] at h1
  rw [← hκ.campbellMeasure_eq] at h2
  exact h1.symm.trans h2

set_option linter.unusedSectionVars false in -- the main statement assumes `[Bornology S]`
omit [LocalizedSpace S] in
/-- [kallenberg2021], Theorem 31.13 (ii): `E(ξ | η) ≪ ν` almost surely iff the Palm measure of `η`
at `s` is absolutely continuous for the law of `η`, for almost every `s`. Then the two kernels have
a common density, measurable on `S × T`. -/
theorem ae_condIntensity_absolutelyContinuous_iff_ae_palmKernel_absolutelyContinuous (hη : Measurable η) {ν : Measure S}
    {ρ : Kernel T S} (hρ : IsConditionalIntensity ρ ξ η P) {κ : Kernel S T} (hκ : IsPalmKernel κ ν ξ η P) :
    ((∀ᵐ ω ∂P, ρ (η ω) ≪ ν) ↔ ∀ᵐ s ∂ν, κ s ≪ P.map η) ∧
      ((∀ᵐ ω ∂P, ρ (η ω) ≪ ν) → ∃ f : S × T → ℝ≥0∞, Measurable f ∧ (∀ᵐ ω ∂P, ρ (η ω) = ν.withDensity fun s ↦ f (s, η ω)) ∧
        ∀ᵐ s ∂ν, κ s = (P.map η).withDensity fun t ↦ f (s, t)) := by
  have hνσ : SigmaFinite ν := hκ.sigmaFinite
  have hκs : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hρs : IsSFiniteKernel ρ := hρ.isSFiniteKernel
  have hL : IsProbabilityMeasure (P.map η) := (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).2 inferInstance
  have hC : SigmaFinite (campbellMeasure ξ η P) := sigmaFinite_campbellMeasure_of_isPalmKernel hκ
  have h1 := map_compProd_absolutelyContinuous_prod_iff (P := P) hη ν ρ
  have h2 := compProd_absolutelyContinuous_prod_iff ν (P.map η) κ
  rw [← hρ.map_swap_campbellMeasure_eq, map_swap_absolutelyContinuous_prod_iff] at h1
  rw [← hκ.campbellMeasure_eq] at h2
  refine ⟨h1.symm.trans h2, fun h ↦ ?_⟩
  let f : S × T → ℝ≥0∞ := (campbellMeasure ξ η P).rnDeriv (ν.prod (P.map η))
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hCf : campbellMeasure ξ η P = (ν.prod (P.map η)).withDensity f := (Measure.withDensity_rnDeriv_eq _ _ (h1.2 h)).symm
  have hCκ : SigmaFinite (ν ⊗ₘ κ) := by rw [← hκ.campbellMeasure_eq]; exact hC
  have hκf : ∀ᵐ s ∂ν, κ s = (P.map η).withDensity fun t ↦ f (s, t) :=
    (compProd_eq_withDensity_prod_iff ν (P.map η) κ hf).1 (hκ.campbellMeasure_eq.symm.trans hCf)
  exact ⟨f, hf, (ae_condIntensity_eq_withDensity_iff_ae_palmKernel_eq_withDensity hη hρ hκ hf).2 hκf, hκf⟩

end Duality

end Kallenberg.Internal.PalmMeasures
