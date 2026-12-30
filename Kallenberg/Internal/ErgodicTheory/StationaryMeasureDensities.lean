/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Licensed under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Auxiliary results: Translations of measures, and the random measure ∫ f(T_s ξ) ds

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- On a localized additive group, the translation of a boundedly finite measure is jointly
measurable in the measure and the shift. -/
theorem measurable_translate_boundedlyFiniteMeasure_of_addGroup
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [Bornology G] [LocalizedSpace G] :
    Measurable fun p : BoundedlyFiniteMeasure G × G ↦ (p.1.1).translate p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := G)
  have ht : MeasurableSet {q : (BoundedlyFiniteMeasure G × G) × G | q.2 + q.1.2 ∈ B} :=
    (measurable_add.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) hB
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := (BoundedlyFiniteMeasure.evalKernel (S := G)).prodMkRight G) ht
  convert h using 1
  ext p
  change (p.1.1).translate p.2 B = p.1.1 {x | x + p.2 ∈ B}
  rw [Measure.translate, Measure.map_apply (measurable_add_const p.2) hB]
  rfl

/-- The random measure `λ^d.withDensity (s ↦ f (T s x))` on `ℝ^d`, as a function of the
state `x`. -/
noncomputable def withDensityFlow {S : Type*} [MeasurableSpace S] {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → S → S) (f : S → ℝ≥0∞) :
    S → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun x ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun s ↦ f (T s x)

/-- The map `x ↦ λ^d.withDensity (s ↦ f (T s x))` is measurable for a measurable flow `T`
and a measurable density `f`. -/
theorem measurable_withDensityFlow {S : Type*} [MeasurableSpace S] {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T) {f : S → ℝ≥0∞}
    (hf : Measurable f) : Measurable (withDensityFlow T f) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hjoint : Measurable fun p : S × EuclideanSpace ℝ (Fin d) ↦ f (T p.2 p.1) :=
    hf.comp hT.measurable_uncurry
  have hH : Measurable fun p : S × EuclideanSpace ℝ (Fin d) ↦
      (Set.univ ×ˢ B).indicator (fun q : S × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 q.1)) p :=
    hjoint.indicator (MeasurableSet.univ.prod hB)
  have hmeas := hH.lintegral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  convert hmeas using 1
  funext x
  rw [withDensityFlow, withDensity_apply _ hB, ← lintegral_indicator hB]
  refine lintegral_congr fun y ↦ ?_
  by_cases h : y ∈ B <;> simp [Set.indicator, h]

/-- Translating the random measure with density `f (T s x)` by `u` replaces `x` by
`T (-u) x`, using translation invariance of Lebesgue measure and the flow property of `T`. -/
private theorem translate_withDensity_flow {S : Type*} [MeasurableSpace S] {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    {f : S → ℝ≥0∞} (u : EuclideanSpace ℝ (Fin d)) (x : S) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun s ↦ f (T s x)).translate u =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun s ↦ f (T s (T (-u) x)) := by
  ext B hB
  have hpre : MeasurableSet {s : EuclideanSpace ℝ (Fin d) | s + u ∈ B} :=
    (measurable_add_const u) hB
  rw [Measure.translate, Measure.map_apply (measurable_add_const u) hB]
  change (volume.withDensity fun s ↦ f (T s x)) {s | s + u ∈ B}
      = (volume.withDensity fun s ↦ f (T s (T (-u) x))) B
  rw [withDensity_apply _ hpre, withDensity_apply _ hB]
  have hsubst : ∫⁻ s in {s | s + u ∈ B}, f (T s x) ∂volume
      = ∫⁻ s in B, f (T (s - u) x) ∂volume := by
    rw [← lintegral_indicator hpre, ← lintegral_indicator hB]
    calc
      ∫⁻ s, ({s | s + u ∈ B}).indicator (fun s ↦ f (T s x)) s ∂volume
          = ∫⁻ s, B.indicator (fun y ↦ f (T (y - u) x)) (s + u) ∂volume := by
              refine lintegral_congr fun s ↦ ?_
              by_cases hs : s + u ∈ B
              · simp [Set.indicator, hs]
              · simp [Set.indicator, hs]
      _ = ∫⁻ y, B.indicator (fun y ↦ f (T (y - u) x)) y ∂volume :=
              lintegral_add_right_eq_self _ u
  rw [hsubst]
  refine lintegral_congr fun y ↦ ?_
  congr 1
  have h := congrFun (hT.add y (-u)) x
  simpa [sub_eq_add_neg] using h

/-- The law of `η = withDensityFlow T f ∘ ξ` gives mass `E f(ξ) λ^d(B)` to a measurable set
`B`, when the flow `T` preserves the law of `ξ`. -/
private theorem bind_withDensity_flow_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → S} (hξ : Measurable ξ)
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    {f : S → ℝ≥0∞} (hf : Measurable f)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    P.bind (withDensityFlow T f ∘ ξ) B = (∫⁻ ω, f (ξ ω) ∂P) * volume B := by
  have hη : Measurable (withDensityFlow T f ∘ ξ) :=
    (measurable_withDensityFlow hT hf).comp hξ
  rw [Measure.bind_apply hB hη.aemeasurable]
  have hjoint : Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 (ξ q.1)) :=
    hf.comp (hT.measurable_uncurry.comp ((hξ.comp measurable_fst).prodMk measurable_snd))
  have hH : Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) ↦
      (Set.univ ×ˢ B).indicator
        (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T p.2 (ξ p.1))) q :=
    hjoint.indicator (MeasurableSet.univ.prod hB)
  have h1 : (fun ω ↦ (withDensityFlow T f ∘ ξ) ω B)
      = fun ω ↦ ∫⁻ s, (Set.univ ×ˢ B).indicator
          (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 (ξ q.1))) (ω, s) ∂volume := by
    funext ω
    rw [Function.comp_apply, withDensityFlow, withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ B <;> simp [Set.indicator, hs]
  rw [h1]
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have hinner : ∀ s, ∫⁻ ω, (Set.univ ×ˢ B).indicator
        (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 (ξ q.1))) (ω, s) ∂P
      = B.indicator (fun _ ↦ ∫⁻ ω, f (ξ ω) ∂P) s := by
    intro s
    by_cases hs : s ∈ B
    · have hEq : (fun ω : Ω ↦ (Set.univ ×ˢ B).indicator
            (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 (ξ q.1))) (ω, s))
          = fun ω ↦ f (T s (ξ ω)) := by
        funext ω
        simp [Set.indicator, hs]
      rw [hEq, Set.indicator_of_mem hs]
      calc
        ∫⁻ ω, f (T s (ξ ω)) ∂P = ∫⁻ x, f (T s x) ∂(P.map ξ) :=
          (lintegral_map (hf.comp (hTξ s).measurable) hξ).symm
        _ = ∫⁻ x, f x ∂(P.map ξ) := (hTξ s).lintegral_comp hf
        _ = ∫⁻ ω, f (ξ ω) ∂P := lintegral_map hf hξ
    · have hEq : (fun ω : Ω ↦ (Set.univ ×ˢ B).indicator
            (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ f (T q.2 (ξ q.1))) (ω, s)) = 0 := by
        funext ω
        simp [Set.indicator, hs]
      rw [hEq, Set.indicator_of_notMem hs]
      exact lintegral_zero_fun
  rw [lintegral_congr hinner]
  rw [lintegral_indicator hB]
  simp

section ChecksMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Check of `Measure.translate`: `(θ_s μ) B = μ {x | x + s ∈ B}`, and Lebesgue measure is
invariant. -/
theorem translate_apply_and_translate_volume (s : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    μ.translate s B = μ {x | x + s ∈ B} ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).translate s = volume := by
  constructor
  · rw [Measure.translate, Measure.map_apply (measurable_add_const s) hB]
    rfl
  · rw [Measure.translate, map_add_right_eq_self]

/-- The shift is jointly measurable on the measures that are finite on bounded sets. So
Theorem 25.14 applies to stationary random measures. -/
theorem measurable_translate_boundedlyFiniteMeasure :
    Measurable fun p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ (p.1.1).translate p.2 :=
  measurable_translate_boundedlyFiniteMeasure_of_addGroup

/-- Check of `IsStationaryRandomMeasure`: if the flow `T`
preserves the law of `ξ`, and `E f(ξ) < ∞`, then `η B = ∫_B f(T_s ξ) ds` is a stationary
random measure on `ℝ^d` with intensity `E f(ξ)`. -/
theorem isStationaryRandomMeasure_withDensity_flow {S : Type*} [MeasurableSpace S] {ξ : Ω → S}
    (hξ : Measurable ξ) {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∫⁻ ω, f (ξ ω) ∂P < ∞) :
    IsStationaryRandomMeasure
        (fun ω ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          fun s ↦ f (T s (ξ ω))) P ∧
      (P.bind fun ω ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          fun s ↦ f (T s (ξ ω))) =
        (∫⁻ ω, f (ξ ω) ∂P) • volume := by
  let η : Ω → Measure (EuclideanSpace ℝ (Fin d)) := withDensityFlow T f ∘ ξ
  have hF : Measurable (withDensityFlow T f) := measurable_withDensityFlow hT hf
  have hη : Measurable η := hF.comp hξ
  have hmean : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B →
      P.bind η B = (∫⁻ ω, f (ξ ω) ∂P) * volume B :=
    fun B hB ↦ bind_withDensity_flow_apply hξ hT hTξ hf hB
  have htrans_eq : ∀ (u : EuclideanSpace ℝ (Fin d)) (ω : Ω),
      (η ω).translate u = withDensityFlow T f (T (-u) (ξ ω)) := by
    intro u ω
    exact translate_withDensity_flow (f := f) hT u (ξ ω)
  have hη_bf : ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite := by
    have hball : ∀ n : ℕ, ∀ᵐ ω ∂P,
        η ω (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) < ∞ := by
      intro n
      have hB : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) :=
        measurableSet_ball
      have hfinvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) < ∞ :=
        measure_ball_lt_top
      have hmeas : Measurable fun ω ↦
          η ω (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) :=
        (Measure.measurable_coe hB).comp hη
      have hint : ∫⁻ ω, η ω (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) ∂P < ∞ := by
        rw [← Measure.bind_apply hB hη.aemeasurable, hmean _ hB]
        exact ENNReal.mul_lt_top hfi hfinvol
      exact ae_lt_top hmeas hint.ne
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
        η ω (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) < ∞ :=
      ae_all_iff.mpr hball
    filter_upwards [hall] with ω hω
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨r, hr⟩ := hB.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine (measure_mono (hr.trans ?_)).trans_lt (hω n)
    exact Metric.ball_subset_ball (le_of_lt hn)
  have hstat : ∀ u, IdentDistrib (fun ω ↦ (η ω).translate u) η P P := by
    intro u
    have hTu : Measurable (T (-u)) := (hTξ (-u)).measurable
    have hleft : Measurable fun ω ↦ (η ω).translate u := by
      have heq : (fun ω ↦ (η ω).translate u) =
          fun ω ↦ withDensityFlow T f (T (-u) (ξ ω)) := by
        funext ω
        exact htrans_eq u ω
      rw [heq]
      exact hF.comp (hTu.comp hξ)
    refine ⟨hleft.aemeasurable, hη.aemeasurable, ?_⟩
    have hmap1 : P.map (fun ω ↦ (η ω).translate u)
        = P.map (fun ω ↦ withDensityFlow T f (T (-u) (ξ ω))) := by
      rw [show (fun ω ↦ (η ω).translate u)
        = (fun ω ↦ withDensityFlow T f (T (-u) (ξ ω))) from by
          funext ω; exact htrans_eq u ω]
    rw [hmap1]
    have hcomp1 : (fun ω ↦ withDensityFlow T f (T (-u) (ξ ω)))
        = (withDensityFlow T f ∘ T (-u)) ∘ ξ := rfl
    rw [hcomp1]
    have hF' : Measurable (withDensityFlow T f ∘ T (-u)) := hF.comp hTu
    rw [← Measure.map_map hF' hξ]
    rw [← Measure.map_map hF hTu]
    rw [(hTξ (-u)).map_eq]
    rw [← Measure.map_map hF hξ]
  have hbind : P.bind η = (∫⁻ ω, f (ξ ω) ∂P) • volume := by
    ext B hB
    rw [hmean B hB, Measure.smul_apply, smul_eq_mul]
  exact ⟨⟨⟨hη, hη_bf⟩, hstat⟩, hbind⟩

end ChecksMeasures

end Kallenberg.Internal.ErgodicTheory
