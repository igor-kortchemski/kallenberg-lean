/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.PairFlow
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Spatial mixtures as integrals of orbit probabilities

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

namespace ShiftMixture

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- The kernel `K μ A (μ', t) = μ {x | incl (act x (μ', t)) ∈ A}` on the pairs of a boundedly finite
measure and a mark. -/
noncomputable def K (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T))
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) : ℝ≥0∞ :=
  μ ((fun x => PairFlow.incl (PairFlow.act x y)) ⁻¹' A)

/-! ### Private helpers -/

/-- For a fixed boundedly finite pair, the map `x ↦ incl (act x y)` is measurable. -/
private theorem measurable_incl_act (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) => PairFlow.incl (PairFlow.act x y)) := by
  have h1 : Measurable (fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
      EuclideanSpace ℝ (Fin d) => PairFlow.incl (PairFlow.act p.2 p.1)) :=
    PairFlow.measurable_incl.comp (PairFlow.flow (d := d) (T := T)).measurable_uncurry
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
      ((y, x) : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d))) :=
    measurable_const.prodMk measurable_id
  exact h1.comp h2

/-- The map `(y, x) ↦ incl (act x y)` is jointly measurable on the boundedly finite pairs. -/
private theorem measurable_incl_act_uncurry :
    Measurable (fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
      EuclideanSpace ℝ (Fin d) => PairFlow.incl (PairFlow.act p.2 p.1)) :=
  PairFlow.measurable_incl.comp (PairFlow.flow (d := d) (T := T)).measurable_uncurry

/-- For a fixed shift `x`, the map `y ↦ incl (act x y)` is measurable. -/
private theorem measurable_incl_act_left (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T =>
      PairFlow.incl (PairFlow.act x y)) :=
  measurable_incl_act_uncurry.comp ((measurable_id.prodMk (measurable_const :
    Measurable fun _ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T => x)))

/-- The kernel `K μ A` is the integral of the indicator of the orbit preimage against `μ`. -/
private theorem K_eq_lintegral (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : MeasurableSet A)
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    K μ A y = ∫⁻ x : EuclideanSpace ℝ (Fin d),
      A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
        (PairFlow.incl (PairFlow.act x y)) ∂μ := by
  rw [K]
  have hpre : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin d) =>
      PairFlow.incl (PairFlow.act x y)) ⁻¹' A) := (measurable_incl_act y) hA
  rw [← lintegral_indicator_one (μ := μ) hpre]
  refine lintegral_congr fun x => ?_
  by_cases h : PairFlow.incl (PairFlow.act x y) ∈ A
  · have h' : x ∈ (fun x => PairFlow.incl (PairFlow.act x y)) ⁻¹' A := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    rfl
  · have h' : x ∉ (fun x => PairFlow.incl (PairFlow.act x y)) ⁻¹' A := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-! ### The properties of the kernel -/

omit [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] in
/-- The kernel `K μ A` is measurable for a measurable set `A` and an s-finite measure `μ`. -/
theorem measurableK [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : MeasurableSet A) :
    Measurable (K μ A) := by
  have hf : Measurable (fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
      EuclideanSpace ℝ (Fin d) =>
      A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
        (PairFlow.incl (PairFlow.act p.2 p.1))) :=
    (measurable_const.indicator hA).comp measurable_incl_act_uncurry
  have h2 : Measurable (fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T =>
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y)) ∂μ) :=
    hf.lintegral_prod_right' (ν := μ)
  have hfun : K μ A = fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T =>
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y)) ∂μ := by
    funext y
    exact K_eq_lintegral μ hA y
  rw [hfun]
  exact h2

omit [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] in
/-- The averaged law of `(ξ, η)` against a probability measure `μ` is the mixture of the kernel `K`
along `retract ∘ (ξ, η)`. -/
theorem mixture [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : MeasurableSet A)
    (hX : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P)
    (hb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) :
    shiftAveragedLaw μ ξ η P A = ∫⁻ ω, K μ A (PairFlow.retract (ξ ω, η ω)) ∂P := by
  let F : Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) := fun ω =>
    (μ Set.univ)⁻¹ • μ.map (fun x : EuclideanSpace ℝ (Fin d) => Measure.vaddPair x (ξ ω, η ω))
  let G : Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) := fun ω =>
    μ.map (fun x : EuclideanSpace ℝ (Fin d) => PairFlow.incl (PairFlow.act x (PairFlow.retract (ξ ω, η ω))))
  have hFG : F =ᵐ[P] G := by
    filter_upwards [hb] with ω hω
    simp only [F, G]
    rw [measure_univ, inv_one, one_smul]
    congr 1
    funext x
    rw [PairFlow.incl_act x (PairFlow.retract (ξ ω, η ω)), PairFlow.incl_retract hω]
  have hbind : shiftAveragedLaw μ ξ η P = P.bind G := by
    rw [shiftAveragedLaw]
    exact Measure.bind_congr_right hFG
  have hY : AEMeasurable (fun ω => PairFlow.retract (ξ ω, η ω)) P :=
    PairFlow.measurable_retract.comp_aemeasurable hX
  let Y' : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T := hY.mk fun ω =>
    PairFlow.retract (ξ ω, η ω)
  let G' : Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) := fun ω =>
    μ.map (fun x : EuclideanSpace ℝ (Fin d) => PairFlow.incl (PairFlow.act x (Y' ω)))
  have hG'_meas : Measurable G' := by
    refine Measure.measurable_of_measurable_coe G' fun B hB => ?_
    have hEq : (fun ω => G' ω B) = (K μ B) ∘ Y' := by
      funext ω
      dsimp only [Function.comp_apply, G']
      rw [Measure.map_apply (measurable_incl_act (Y' ω)) hB]
      rfl
    rw [hEq]
    exact (measurableK hB).comp hY.measurable_mk
  have hGG' : G =ᵐ[P] G' := by
    filter_upwards [hY.ae_eq_mk] with ω hω
    simp only [G, G', Y', hω]
  have hG : AEMeasurable G P := hG'_meas.aemeasurable.congr hGG'.symm
  rw [hbind, Measure.bind_apply hA hG]
  refine lintegral_congr fun ω => ?_
  dsimp only [G]
  rw [Measure.map_apply (measurable_incl_act (PairFlow.retract (ξ ω, η ω))) hA]
  rfl

omit [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] in
/-- For a stationary pair `(ξ, η)`, the mixture of the kernel `K` along `retract ∘ (ξ, η)` equals
the law of `(ξ, η)`. -/
theorem stationary [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [SFinite P]
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}
    (hA : MeasurableSet A) (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    (∫⁻ ω, K μ A (PairFlow.retract (ξ ω, η ω)) ∂P) =
      P.map (fun ω ↦ (ξ ω, η ω)) A := by
  have hX : AEMeasurable (fun ω => (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hY : AEMeasurable (fun ω => PairFlow.retract (ξ ω, η ω)) P :=
    PairFlow.measurable_retract.comp_aemeasurable hX
  rw [← lintegral_map' (measurableK hA).aemeasurable hY]
  have hK : ∀ y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T,
      K μ A y = ∫⁻ x : EuclideanSpace ℝ (Fin d),
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y)) ∂μ :=
    fun y => K_eq_lintegral μ hA y
  simp_rw [hK]
  have hswap : ∫⁻ y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y)) ∂μ
        ∂(P.map fun ω => PairFlow.retract (ξ ω, η ω)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T,
          A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
            (PairFlow.incl (PairFlow.act x y))
          ∂(P.map fun ω => PairFlow.retract (ξ ω, η ω)) ∂μ := by
    refine lintegral_lintegral_swap (μ := P.map fun ω => PairFlow.retract (ξ ω, η ω)) (ν := μ) ?_
    have hmeas : Measurable (fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) =>
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act p.2 p.1))) :=
      (measurable_const.indicator hA).comp measurable_incl_act_uncurry
    exact hmeas.aemeasurable
  rw [hswap]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T,
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y))
        ∂(P.map fun ω => PairFlow.retract (ξ ω, η ω)) =
      P.map (fun ω => (ξ ω, η ω)) A := by
    intro x
    have hfx : Measurable (fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T =>
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x y))) :=
      (measurable_const.indicator hA).comp (measurable_incl_act_left x)
    rw [lintegral_map' hfx.aemeasurable hY]
    have hcongr : ∀ᵐ ω ∂P,
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (PairFlow.incl (PairFlow.act x (PairFlow.retract (ξ ω, η ω)))) =
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (Measure.vaddPair x (ξ ω, η ω)) := by
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
      rw [PairFlow.incl_act, PairFlow.incl_retract hω]
    rw [lintegral_congr_ae hcongr]
    let Zx : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω => Measure.vaddPair x (ξ ω, η ω)
    have hZx : AEMeasurable Zx P := (hst x).aemeasurable_fst
    have hnull : NullMeasurableSet (Zx ⁻¹' A) P := hZx.nullMeasurableSet_preimage hA
    have hcongr2 : ∀ᵐ ω ∂P,
        A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)
          (Measure.vaddPair x (ξ ω, η ω)) =
        (Zx ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) ω := by
      filter_upwards with ω
      rfl
    rw [lintegral_congr_ae hcongr2]
    rw [lintegral_indicator_one₀ hnull]
    rw [(hst x).measure_mem_eq hA]
    exact (Measure.map_apply_of_aemeasurable hX hA).symm
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

end ShiftMixture

end Kallenberg.Internal.PalmMeasures
