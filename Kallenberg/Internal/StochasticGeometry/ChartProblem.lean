/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.ChartContraction

/-! # Auxiliary results: Martingale increments in a chart

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The interval of times up to a finite time `t` and an optional time `c`, seen as a subset of
`ℝ≥0`. -/
private lemma Ioc_stoppedTime_eq (t : ℝ≥0) (c : WithTop ℝ≥0) :
    Set.Ioc (0 : ℝ≥0) ((min (t : WithTop ℝ≥0) c).untopA) =
      Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ c} := by
  cases c with
  | top =>
    have h : (min (t : WithTop ℝ≥0) ⊤).untopA = t := untopA_min_top t
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun s ↦ (le_top : (s : WithTop ℝ≥0) ≤ ⊤)
    rw [h, hset, Set.inter_univ]
  | coe a =>
    rw [untopA_min_coe]
    ext s
    simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    constructor
    · rintro ⟨h0, hle⟩
      exact ⟨⟨h0, hle.trans (min_le_left _ _)⟩, hle.trans (min_le_right _ _)⟩
    · rintro ⟨⟨h0, hle⟩, hle'⟩
      exact ⟨h0, le_min hle hle'⟩

/-- The integral of a path over the stopped interval `(0, min t c]` is the integral over `(0, t]` of
the path masked by `{s ≤ c}`. -/
private lemma integral_stoppedTime_eq_indicator {d : ℝ≥0 → ℝ} {t : ℝ≥0} {c : WithTop ℝ≥0} :
    ∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) c).untopA), d s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ c then d s else 0) ∂lebesgueNNReal := by
  have hmeas : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ c} :=
    measurableSet_le WithTop.measurable_coe measurable_const
  have hind : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ c then d s else 0) =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ c}.indicator d := by
    funext s
    by_cases h : (s : WithTop ℝ≥0) ≤ c
    · rw [ite_eq_left h, Set.indicator_of_mem (by exact h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h)]
  rw [hind, setIntegral_indicator hmeas, ← Ioc_stoppedTime_eq t c]

/-- The difference of two stopped integrals of a path is the integral of the path masked by the
interval `(σ, τ]`. -/
private lemma integral_stopped_sub_eq_masked {d : ℝ≥0 → ℝ} {σ τ : WithTop ℝ≥0} (hστ : σ ≤ τ)
    {t : ℝ≥0} (hd : IntegrableOn d (Set.Ioc 0 t) lebesgueNNReal) :
    (∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) τ).untopA), d s ∂lebesgueNNReal) -
      (∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) σ).untopA), d s ∂lebesgueNNReal) =
      ∫ s in Set.Ioc 0 t, (if σ < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ then d s else 0) ∂lebesgueNNReal := by
  have hmeasσ : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σ} :=
    measurableSet_le WithTop.measurable_coe measurable_const
  have hmeasτ : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} :=
    measurableSet_le WithTop.measurable_coe measurable_const
  rw [integral_stoppedTime_eq_indicator (d := d) (t := t) (c := τ),
    integral_stoppedTime_eq_indicator (d := d) (t := t) (c := σ)]
  have hIτ : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ then d s else 0) (Set.Ioc 0 t) lebesgueNNReal := by
    have : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ then d s else 0) =
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}.indicator d := by
      funext s
      by_cases h : (s : WithTop ℝ≥0) ≤ τ
      · rw [ite_eq_left h, Set.indicator_of_mem (by exact h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h)]
    rw [this]
    exact hd.indicator hmeasτ
  have hIσ : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ σ then d s else 0) (Set.Ioc 0 t) lebesgueNNReal := by
    have : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ σ then d s else 0) =
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σ}.indicator d := by
      funext s
      by_cases h : (s : WithTop ℝ≥0) ≤ σ
      · rw [ite_eq_left h, Set.indicator_of_mem (by exact h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h)]
    rw [this]
    exact hd.indicator hmeasσ
  rw [← integral_sub hIτ hIσ]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro s _
  dsimp only
  by_cases hsσ : (s : WithTop ℝ≥0) ≤ σ
  · have hsτ : (s : WithTop ℝ≥0) ≤ τ := hsσ.trans hστ
    rw [ite_eq_left hsτ, ite_eq_left hsσ, ite_eq_right (by intro h; exact not_lt_of_ge hsσ h.1), sub_self]
  · have hσs : σ < (s : WithTop ℝ≥0) := lt_of_not_ge hsσ
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ
    · rw [ite_eq_left hsτ, ite_eq_right hsσ, ite_eq_left ⟨hσs, hsτ⟩, sub_zero]
    · rw [ite_eq_right hsτ, ite_eq_right hsσ, ite_eq_right (by intro h; exact hsτ h.2), sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.15 (iii), second formula: the local martingale problem in local
coordinates `z`, with `A^i = dz^i(A)` and `C^{ij} = ⟨C, dz^i ⊗ dz^j⟩`. The coordinates are only
defined on `z.source`, so the formula holds between two optional times `σ ≤ τ` such that `X` is in
`z.source` on `(σ, τ]`. If `X` never leaves `z.source`, take `σ = 0` and `τ = ∞`. -/
theorem IsRateMartingaleProblemSolution_isContinuousLocalMartingale_coordinates (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} (h : IsRateMartingaleProblemSolution D 𝓕 P X A C)
    {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω < (t : WithTop ℝ≥0) → (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ z.source) (f : C^∞⟮I, S; ℝ⟯) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (stoppedProcess X τ t ω) - f (stoppedProcess X σ t ω) -
      ∫ s in Set.Ioc 0 t, (if σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        1 / 2 * ∑ i, ∑ j, C s ω (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) (X s ω)) *
            (z.coordDeriv i (z.coordDeriv j f) (X s ω) - ∑ k, Γ k i j (X s ω) * z.coordDeriv k f (X s ω)) +
          ∑ i, mvfderiv I (fun q ↦ z q i) (X s ω) (A s ω) * z.coordDeriv i f (X s ω) else 0) ∂lebesgueNNReal := by
  let d : ℝ≥0 → Ω → ℝ := fun s ω ↦
    1 / 2 * C s ω (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (A s ω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X t ω) - ∫ s in Set.Ioc 0 t, d s ω ∂lebesgueNNReal
  have hM : IsContinuousLocalMartingale 𝓕 P M := h.isContinuousLocalMartingale f
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hMσ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M σ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hσ
  have hN : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ stoppedProcess M τ t ω - stoppedProcess M σ t ω :=
    ⟨IsLocalMartingale.sub h𝓕 hMτ.toIsLocalMartingale hMσ.toIsLocalMartingale
        (hMτ.continuous.mono fun ω h ↦ h.isRightContinuous)
        (hMσ.continuous.mono fun ω h ↦ h.isRightContinuous),
      by
        filter_upwards [hMτ.continuous, hMσ.continuous] with ω h1 h2
        exact h1.sub h2⟩
  refine IsContinuousLocalMartingale.congr h𝓕 hN ?_
  filter_upwards [hz, h.lintegral_drift_lt_top f, h.lintegral_diffusion_lt_top (D.hessian f)] with ω hzω hdriftω hdiffω t
  have hCmeas : Measurable fun s : ℝ≥0 ↦ C s ω (D.hessian f (X s ω)) :=
    measurable_section_of_isStronglyProgressive (h.isStronglyProgressive_diffusion (D.hessian f)) ω
  have hDmeas : Measurable fun s : ℝ≥0 ↦ mvfderiv I f (X s ω) (A s ω) :=
    measurable_section_of_isStronglyProgressive (h.isStronglyProgressive_drift f) ω
  have hCint : IntegrableOn (fun s : ℝ≥0 ↦ C s ω (D.hessian f (X s ω))) (Set.Ioc 0 t) lebesgueNNReal :=
    ⟨hCmeas.aestronglyMeasurable, hdiffω t⟩
  have hDint : IntegrableOn (fun s : ℝ≥0 ↦ mvfderiv I f (X s ω) (A s ω)) (Set.Ioc 0 t) lebesgueNNReal :=
    ⟨hDmeas.aestronglyMeasurable, hdriftω t⟩
  have hd : IntegrableOn (fun s : ℝ≥0 ↦ d s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    change IntegrableOn (fun s : ℝ≥0 ↦ 1 / 2 * C s ω (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (A s ω)) (Set.Ioc 0 t) lebesgueNNReal
    exact (hCint.const_mul (1 / 2)).add hDint
  have hMτ_apply : stoppedProcess M τ t ω = f (stoppedProcess X τ t ω) -
      ∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) (τ ω)).untopA), d s ω ∂lebesgueNNReal := rfl
  have hMσ_apply : stoppedProcess M σ t ω = f (stoppedProcess X σ t ω) -
      ∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) (σ ω)).untopA), d s ω ∂lebesgueNNReal := rfl
  have hint := integral_stopped_sub_eq_masked (d := fun s : ℝ≥0 ↦ d s ω) (σ := σ ω) (τ := τ ω) (hστ ω) (t := t) hd
  have hrewrite : stoppedProcess M τ t ω - stoppedProcess M σ t ω =
      f (stoppedProcess X τ t ω) - f (stoppedProcess X σ t ω) -
        ∫ s in Set.Ioc 0 t, (if σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω then d s ω else 0) ∂lebesgueNNReal := by
    rw [hMτ_apply, hMσ_apply, ← hint]
    ring
  have hchart : ∀ s : ℝ≥0, (if σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω then d s ω else 0) =
      (if σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        1 / 2 * ∑ i, ∑ j, C s ω (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) (X s ω)) *
            (z.coordDeriv i (z.coordDeriv j f) (X s ω) - ∑ k, Γ k i j (X s ω) * z.coordDeriv k f (X s ω)) +
          ∑ i, mvfderiv I (fun q ↦ z q i) (X s ω) (A s ω) * z.coordDeriv i f (X s ω) else 0) := by
    intro s
    by_cases hmask : σ ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left hmask, ite_eq_left hmask]
      have hx : X s ω ∈ z.source := hzω s hmask.1 hmask.2
      exact LocalCoordinates_IsChristoffelSymbol_half_hessian_add_mvfderiv_eq hΓ f hx (A s ω) (C s ω)
    · rw [ite_eq_right hmask, ite_eq_right hmask]
  rw [hrewrite]
  exact congrArg (fun r ↦ f (stoppedProcess X τ t ω) - f (stoppedProcess X σ t ω) - r)
    (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hchart s)

end Kallenberg.Internal.StochasticGeometry
