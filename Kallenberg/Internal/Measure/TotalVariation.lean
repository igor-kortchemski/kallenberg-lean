/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral

/-! # Auxiliary results for `Kallenberg.Invariance.Asymptotic` (general part)

The total-variation estimates go through the set-wise bound: for finite measures, `etvDist`
dominates every `|μ s - ν s|`, and conversely a Hahn decomposition shows that `etvDist` is at most
twice a uniform set-wise bound. The factor two is harmless for every limit statement below. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace Kallenberg.Internal.Measure

section General

variable {X : Type*} [MeasurableSpace X]

/-- The mass of a measurable set under `μ` exceeds its mass under `ν` by at most the extended
total-variation distance. -/
theorem apply_le_add_etvDist {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set X} (hs : MeasurableSet s) : μ s ≤ ν s + etvDist μ ν := by
  have h1 : etvDist (μ.restrict s) (ν.restrict s) ≤ etvDist μ ν := by
    rw [← etvDist_restrict_add_compl (μ := μ) (ν := ν) hs]
    exact le_self_add
  have h2 : etvDist (μ.restrict s) 0 ≤
      etvDist (μ.restrict s) (ν.restrict s) + etvDist (ν.restrict s) 0 :=
    etvDist_triangle _ _ _
  rw [etvDist_zero_right, etvDist_zero_right, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ] at h2
  calc μ s ≤ etvDist (μ.restrict s) (ν.restrict s) + ν s := h2
    _ ≤ etvDist μ ν + ν s := by gcongr
    _ = ν s + etvDist μ ν := add_comm _ _

/-- A uniform two-sided set-wise bound `c` between finite measures bounds their extended
total-variation distance by `2 * c` (through a Hahn decomposition). -/
theorem etvDist_le_two_mul_of_forall_le {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ≥0∞} (h₁ : ∀ s, MeasurableSet s → μ s ≤ ν s + c)
    (h₂ : ∀ s, MeasurableSet s → ν s ≤ μ s + c) : etvDist μ ν ≤ 2 * c := by
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition μ ν
  have hSm : MeasurableSet S := hS.measurableSet
  rw [← etvDist_restrict_add_compl (μ := μ) (ν := ν) hSm]
  have e1 : etvDist (μ.restrict S) (ν.restrict S) = ν S - μ S := by
    rw [etvDist_of_le hS.le_on, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have e2 : etvDist (μ.restrict Sᶜ) (ν.restrict Sᶜ) = μ Sᶜ - ν Sᶜ := by
    rw [etvDist_comm, etvDist_of_le hS.ge_on_compl, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  rw [e1, e2, two_mul]
  gcongr
  · exact tsub_le_iff_left.2 (h₂ S hSm)
  · exact tsub_le_iff_left.2 (h₁ Sᶜ hSm.compl)

/-- Pushing two finite measures forward along a measurable map at most doubles their extended
total-variation distance. -/
theorem etvDist_map_le_two_mul {Y : Type*} [MeasurableSpace Y] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → Y} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ 2 * etvDist μ ν := by
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact apply_le_add_etvDist (hf hs)
  · intro s hs
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs, etvDist_comm]
    exact apply_le_add_etvDist (hf hs)

/-- Dominated convergence for lower Lebesgue integrals of possibly non-measurable functions:
uniformly bounded functions tending to zero pointwise have integrals tending to zero against a
finite measure. -/
theorem tendsto_lintegral_zero_of_le_const {ρ : Measure X} [IsFiniteMeasure ρ]
    {F : ℕ → X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : ∀ n x, F n x ≤ C)
    (hlim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, F n x ∂ρ) atTop (𝓝 0) := by
  choose g hgm hgle hgeq using fun n ↦ exists_measurable_le_lintegral_eq ρ (F n)
  have hfun : (fun n ↦ ∫⁻ x, F n x ∂ρ) = fun n ↦ ∫⁻ x, g n x ∂ρ := funext hgeq
  rw [hfun]
  have := tendsto_lintegral_of_dominated_convergence (μ := ρ) (F := g) (f := fun _ ↦ 0)
    (fun _ ↦ C) hgm (fun n ↦ Eventually.of_forall fun x ↦ (hgle n x).trans (hle n x))
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top hC (measure_ne_top ρ univ))
    (Eventually.of_forall fun x ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim x) (fun n ↦ zero_le) (fun n ↦ hgle n x))
  simpa using this

/-- The Lebesgue-singular part of a finite measure is bounded in total mass by its extended
total-variation distance to any finite measure absolutely continuous with respect to the
reference measure. -/
theorem singularPart_univ_le_etvDist {μ ν lam : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hν : ν ≪ lam) : μ.singularPart lam univ ≤ etvDist μ ν := by
  obtain ⟨S, hSm, hS0, hSc⟩ := Measure.mutuallySingular_singularPart μ lam
  calc μ.singularPart lam univ ≤ μ.singularPart lam S + μ.singularPart lam Sᶜ :=
        measure_univ_le_add_compl S
    _ = μ.singularPart lam Sᶜ := by rw [hS0, zero_add]
    _ ≤ μ Sᶜ := Measure.le_iff'.1 (Measure.singularPart_le μ lam) Sᶜ
    _ ≤ ν Sᶜ + etvDist μ ν := apply_le_add_etvDist hSm.compl
    _ = etvDist μ ν := by rw [hν hSc, zero_add]

end General

section Group

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Convolution as a mixture of translates: `(μ ∗ ν) s = ∫ (μ ∗ δ_x) s ν(dx)`. -/
theorem conv_apply_eq_lintegral_conv_dirac (μ ν : Measure G) [SFinite μ] [SFinite ν]
    {s : Set G} (hs : MeasurableSet s) :
    (μ ∗ ν) s = ∫⁻ x, (μ ∗ Measure.dirac x) s ∂ν := by
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply_symm (measurable_add hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hs]
  rfl

/-- The mass of a fixed measurable set under the translates `μ ∗ δ_x` is measurable in `x`. -/
theorem measurable_conv_dirac_apply (μ : Measure G) [SFinite μ] {s : Set G}
    (hs : MeasurableSet s) : Measurable fun x ↦ (μ ∗ Measure.dirac x) s := by
  have h : (fun x ↦ (μ ∗ Measure.dirac x) s) =
      fun y ↦ μ ((fun x ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) := by
    funext x
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hs]
    rfl
  rw [h]
  exact measurable_measure_prodMk_right (measurable_add hs)

/-- Translation preserves total mass. -/
theorem conv_dirac_apply_univ (μ : Measure G) [SFinite μ] (x : G) :
    (μ ∗ Measure.dirac x) univ = μ univ := by
  rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) MeasurableSet.univ,
    preimage_univ]

/-- The distance between a finite measure and its translate is at most twice its mass. -/
theorem etvDist_conv_dirac_le (μ : Measure G) [IsFiniteMeasure μ] (x : G) :
    etvDist μ (μ ∗ Measure.dirac x) ≤ 2 * μ univ := by
  refine etvDist_le_add.trans ?_
  rw [conv_dirac_apply_univ, two_mul]

/-- Mixture bound for convolution with a probability measure:
`‖μ - μ ∗ ν‖ ≤ 2 ∫ ‖μ - μ ∗ δ_x‖ ν(dx)` (lower integral). -/
theorem etvDist_conv_le_lintegral (μ ν : Measure G) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] :
    etvDist μ (μ ∗ ν) ≤ 2 * ∫⁻ x, etvDist μ (μ ∗ Measure.dirac x) ∂ν := by
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [conv_apply_eq_lintegral_conv_dirac μ ν hs]
    calc μ s = ∫⁻ _, μ s ∂ν := by simp [lintegral_const]
      _ ≤ ∫⁻ x, ((μ ∗ Measure.dirac x) s + etvDist μ (μ ∗ Measure.dirac x)) ∂ν :=
          lintegral_mono fun x ↦ apply_le_add_etvDist hs
      _ = _ := lintegral_add_left (measurable_conv_dirac_apply μ hs) _
  · intro s hs
    rw [conv_apply_eq_lintegral_conv_dirac μ ν hs]
    calc ∫⁻ x, (μ ∗ Measure.dirac x) s ∂ν ≤
          ∫⁻ x, (μ s + etvDist μ (μ ∗ Measure.dirac x)) ∂ν :=
          lintegral_mono fun x ↦ by rw [etvDist_comm]; exact apply_le_add_etvDist hs
      _ = μ s + ∫⁻ x, etvDist μ (μ ∗ Measure.dirac x) ∂ν := by
          rw [lintegral_add_left measurable_const]; simp [lintegral_const]

/-- Asymptotic invariance under translations gives asymptotic invariance under convolution with
any probability measure, for uniformly bounded finite measures. -/
theorem tendsto_etvDist_conv_of_tendsto (μ : ℕ → Measure G) [∀ n, IsFiniteMeasure (μ n)]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : ∀ n, μ n univ ≤ C)
    (h : ∀ x, Tendsto (fun n ↦ etvDist (μ n) (μ n ∗ Measure.dirac x)) atTop (𝓝 0))
    (ν : Measure G) [IsProbabilityMeasure ν] :
    Tendsto (fun n ↦ etvDist (μ n) (μ n ∗ ν)) atTop (𝓝 0) := by
  have hF := tendsto_lintegral_zero_of_le_const (ρ := ν)
    (F := fun n x ↦ etvDist (μ n) (μ n ∗ Measure.dirac x)) (C := 2 * C)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC)
    (fun n x ↦ (etvDist_conv_dirac_le (μ n) x).trans (by gcongr; exact hle n)) h
  have h2 := ENNReal.Tendsto.const_mul hF (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n ↦ zero_le) (fun n ↦ etvDist_conv_le_lintegral (μ n) ν)

end Group

section CommGroup

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Convolution with a measure absolutely continuous with respect to a translation-invariant
measure stays absolutely continuous. -/
theorem conv_absolutelyContinuous {μ ν lam : Measure G} [SFinite μ] [SFinite ν]
    [lam.IsAddRightInvariant] (h : ν ≪ lam) : μ ∗ ν ≪ lam := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [Measure.conv_comm, conv_apply_eq_lintegral_conv_dirac ν μ hs]
  have : ∀ x, (ν ∗ Measure.dirac x) s = 0 := fun x ↦ by
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hs]
    exact h (by rw [measure_preimage_add_right]; exact hs0)
  simp [this]

/-- Smoothing bound behind the uniformity in [kallenberg2021], Lemma 3.17 (i): with `ν` the
normalized restriction of a translation-invariant measure to `B`, the distance between `μ` and a
translate `μ ∗ δ_x` is controlled by the integral of `y ↦ ‖μ - μ ∗ δ_y‖` over a set `K`
containing `B` and `B - x`. -/
theorem etvDist_conv_dirac_le_lintegral (μ : Measure G) [IsFiniteMeasure μ]
    (lam : Measure G) [SFinite lam] [lam.IsAddRightInvariant] {B K : Set G}
    (hB : MeasurableSet B) (hB0 : lam B ≠ 0) (hBtop : lam B ≠ ∞) (hBK : B ⊆ K) (x : G)
    (hx : ∀ y ∈ B, y + -x ∈ K) :
    etvDist μ (μ ∗ Measure.dirac x) ≤
      6 * ((lam B)⁻¹ * ∫⁻ y in K, etvDist μ (μ ∗ Measure.dirac y) ∂lam) := by
  have : IsProbabilityMeasure (lam[|B]) := cond_isProbabilityMeasure_of_finite hB0 hBtop
  set F : G → ℝ≥0∞ := fun y ↦ etvDist μ (μ ∗ Measure.dirac y) with hF
  set ν : Measure G := lam[|B] with hν
  set ν' : Measure G := ν ∗ Measure.dirac (-x) with hν'
  have : IsProbabilityMeasure ν' := by
    constructor
    rw [hν', conv_dirac_apply_univ, measure_univ]
  -- both smoothing measures are dominated by `(lam B)⁻¹ • lam.restrict K`
  have hνle : ν ≤ (lam B)⁻¹ • lam.restrict K := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [hν, cond_apply hB, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    gcongr (lam B)⁻¹ * lam ?_
    exact fun y hy ↦ ⟨hy.2, hBK hy.1⟩
  have hν'le : ν' ≤ (lam B)⁻¹ • lam.restrict K := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [hν', Measure.conv_dirac, Measure.map_apply (measurable_add_const _) hs, hν,
      cond_apply hB, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    gcongr (lam B)⁻¹ * ?_
    calc lam (B ∩ (fun y ↦ y + -x) ⁻¹' s) ≤ lam ((fun y ↦ y + -x) ⁻¹' (s ∩ K)) :=
          measure_mono fun y hy ↦ ⟨hy.2, hx y hy.1⟩
      _ = lam (s ∩ K) := measure_preimage_add_right lam (-x) _
  have hI1 : ∫⁻ y, F y ∂ν ≤ (lam B)⁻¹ * ∫⁻ y in K, F y ∂lam := by
    calc ∫⁻ y, F y ∂ν ≤ ∫⁻ y, F y ∂((lam B)⁻¹ • lam.restrict K) := lintegral_mono' hνle le_rfl
      _ = _ := lintegral_smul_measure _ _
  have hI2 : ∫⁻ y, F y ∂ν' ≤ (lam B)⁻¹ * ∫⁻ y in K, F y ∂lam := by
    calc ∫⁻ y, F y ∂ν' ≤ ∫⁻ y, F y ∂((lam B)⁻¹ • lam.restrict K) :=
          lintegral_mono' hν'le le_rfl
      _ = _ := lintegral_smul_measure _ _
  -- `μ ∗ ν` is the translate of `μ ∗ ν'` by `x`
  have hshift : (μ ∗ ν').map (fun y ↦ y + x) = μ ∗ ν := by
    rw [hν', ← Measure.conv_assoc, Measure.conv_dirac,
      Measure.map_map (measurable_add_const x) (measurable_add_const (-x))]
    simp [Function.comp_def]
  have hstep : etvDist (μ ∗ ν) (μ ∗ Measure.dirac x) ≤ 2 * etvDist μ (μ ∗ ν') := by
    rw [← hshift, Measure.conv_dirac, etvDist_comm μ]
    exact etvDist_map_le_two_mul (measurable_add_const x)
  calc etvDist μ (μ ∗ Measure.dirac x)
      ≤ etvDist μ (μ ∗ ν) + etvDist (μ ∗ ν) (μ ∗ Measure.dirac x) := etvDist_triangle _ _ _
    _ ≤ 2 * ∫⁻ y, F y ∂ν + 2 * (2 * ∫⁻ y, F y ∂ν') := by
        gcongr
        · exact etvDist_conv_le_lintegral μ ν
        · exact hstep.trans (by gcongr; exact etvDist_conv_le_lintegral μ ν')
    _ ≤ 2 * ((lam B)⁻¹ * ∫⁻ y in K, F y ∂lam) +
          2 * (2 * ((lam B)⁻¹ * ∫⁻ y in K, F y ∂lam)) := by gcongr
    _ = 6 * ((lam B)⁻¹ * ∫⁻ y in K, F y ∂lam) := by ring

/-- Translating two finite measures by the same point at most doubles their distance. -/
theorem etvDist_conv_dirac_conv_dirac_le (α β : Measure G) [IsFiniteMeasure α]
    [IsFiniteMeasure β] (y : G) :
    etvDist (α ∗ Measure.dirac y) (β ∗ Measure.dirac y) ≤ 2 * etvDist α β := by
  rw [Measure.conv_dirac, Measure.conv_dirac]
  exact etvDist_map_le_two_mul (measurable_add_const y)

/-- Convolution contraction, up to a constant: `‖μ ∗ α - μ ∗ β‖ ≤ 4 ‖μ‖ ‖α - β‖` for finite
measures (the book's `‖μ ∗ ν‖ ≤ ‖μ‖ ‖ν‖`, with the factor of the set-wise route). -/
theorem etvDist_conv_conv_le (μ α β : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure α]
    [IsFiniteMeasure β] :
    etvDist (μ ∗ α) (μ ∗ β) ≤ 2 * (μ univ * (2 * etvDist α β)) := by
  have key : ∀ (α β : Measure G) [IsFiniteMeasure α] [IsFiniteMeasure β] (s : Set G),
      MeasurableSet s → (μ ∗ α) s ≤ (μ ∗ β) s + μ univ * (2 * etvDist α β) := by
    intro α β _ _ s hs
    rw [Measure.conv_comm μ α, Measure.conv_comm μ β, conv_apply_eq_lintegral_conv_dirac α μ hs,
      conv_apply_eq_lintegral_conv_dirac β μ hs]
    calc ∫⁻ y, (α ∗ Measure.dirac y) s ∂μ
        ≤ ∫⁻ y, ((β ∗ Measure.dirac y) s + 2 * etvDist α β) ∂μ :=
          lintegral_mono fun y ↦ (apply_le_add_etvDist hs).trans
            (by gcongr; exact etvDist_conv_dirac_conv_dirac_le α β y)
      _ = ∫⁻ y, (β ∗ Measure.dirac y) s ∂μ + μ univ * (2 * etvDist α β) := by
          rw [lintegral_add_left (measurable_conv_dirac_apply β hs), lintegral_const, mul_comm]
  apply etvDist_le_two_mul_of_forall_le
  · exact key α β
  · intro s hs
    rw [etvDist_comm]
    exact key β α s hs

end CommGroup

section Translation

/-- Continuity of translation in mean for a continuous compactly supported function (dominated
convergence). Same argument as the Lemma 2.7 helper of `Helpers.LocalizedItems`, restated here
to keep this module's imports to Mathlib. -/
theorem tendsto_integral_norm_translate_sub_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun h : E ↦ ∫ x, ‖g (x + h) - g x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := (hgc.isCompact_range hg).isBounded.exists_norm_le
  set K' := Metric.cthickening 1 (tsupport g) with hK'
  have hK'c : IsCompact K' := IsCompact.cthickening (r := 1) hgc
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hbound : Integrable (K'.indicator fun _ ↦ 2 * C) μ :=
    (integrableOn_const hK'c.measure_lt_top.ne).integrable_indicator hK'm
  have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : E))
    (F := fun h x ↦ ‖g (x + h) - g x‖) (f := fun _ ↦ (0 : ℝ)) (K'.indicator fun _ ↦ 2 * C)
    (Eventually.of_forall fun h ↦
      (by fun_prop : Continuous fun x ↦ ‖g (x + h) - g x‖).aestronglyMeasurable)
    ?_ hbound (ae_of_all _ fun x ↦ ?_)
  · simpa using key
  · filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with h hh
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_norm]
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      calc ‖g (x + h) - g x‖ ≤ ‖g (x + h)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC _ ⟨_, rfl⟩) (hC _ ⟨_, rfl⟩)
        _ = 2 * C := by ring
    · rw [Set.indicator_of_notMem hx]
      have h1 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦
        hx (Metric.self_subset_cthickening _ hx')
      have h2 : g (x + h) = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx
        (Metric.mem_cthickening_of_dist_le x (x + h) 1 _ hx' (by
          rw [dist_self_add_right]
          exact (mem_ball_zero_iff.1 hh).le))
      simp [h1, h2]
  · have hc : Continuous fun h : E ↦ ‖g (x + h) - g x‖ := by fun_prop
    simpa using hc.tendsto 0

/-- Continuity of translation in mean ([kallenberg2021], Lemma 2.7) for a translation-invariant
regular measure on a proper normed group, by approximation with continuous compactly supported
functions. -/
theorem tendsto_integral_norm_translate_sub {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
    [μ.Regular] {f : E → ℝ} (hfi : Integrable f μ) :
    Tendsto (fun h : E ↦ ∫ x, ‖f (x + h) - f x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hfg, hg, hgi⟩ :=
    hfi.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  filter_upwards [Metric.tendsto_nhds.1
    (tendsto_integral_norm_translate_sub_of_hasCompactSupport (μ := μ) hg hgc) (ε / 4)
    (by positivity)] with h hh
  rw [Real.dist_eq, sub_zero] at hh ⊢
  have hnn : 0 ≤ ∫ x, ‖f (x + h) - f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hnn' : 0 ≤ ∫ x, ‖g (x + h) - g x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [abs_of_nonneg hnn]
  rw [abs_of_nonneg hnn'] at hh
  have i1 : Integrable (fun x ↦ ‖f (x + h) - g (x + h)‖) μ :=
    ((hfi.sub hgi).comp_add_right h).norm
  have i2 : Integrable (fun x ↦ ‖g (x + h) - g x‖) μ := ((hgi.comp_add_right h).sub hgi).norm
  have i3 : Integrable (fun x ↦ ‖g x - f x‖) μ := (hgi.sub hfi).norm
  have e1 : ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ = ∫ x, ‖f x - g x‖ ∂μ :=
    integral_add_right_eq_self (fun x ↦ ‖f x - g x‖) h
  have e3 : ∫ x, ‖g x - f x‖ ∂μ = ∫ x, ‖f x - g x‖ ∂μ := by
    congr 1
    funext x
    exact norm_sub_rev _ _
  have hle : ∫ x, ‖f (x + h) - f x‖ ∂μ ≤
      ∫ x, (‖f (x + h) - g (x + h)‖ + (‖g (x + h) - g x‖ + ‖g x - f x‖)) ∂μ :=
    integral_mono ((hfi.comp_add_right h).sub hfi).norm (i1.add (i2.add i3)) fun x ↦ by
      calc ‖f (x + h) - f x‖ ≤ ‖f (x + h) - g (x + h)‖ + ‖g (x + h) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
            gcongr
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have a1 : ∫ x, (‖f (x + h) - g (x + h)‖ + (‖g (x + h) - g x‖ + ‖g x - f x‖)) ∂μ =
      ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ + ∫ x, (‖g (x + h) - g x‖ + ‖g x - f x‖) ∂μ :=
    integral_add i1 (i2.add i3)
  have a2 : ∫ x, (‖g (x + h) - g x‖ + ‖g x - f x‖) ∂μ =
      ∫ x, ‖g (x + h) - g x‖ ∂μ + ∫ x, ‖g x - f x‖ ∂μ := integral_add i2 i3
  linarith

/-- Elementary bound `ofReal a ≤ ofReal b + ofReal ‖a - b‖`. -/
theorem ofReal_le_ofReal_add_ofReal_norm_sub (a b : ℝ) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal ‖a - b‖ := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
  rw [Real.norm_eq_abs]
  linarith [le_abs_self (a - b)]

/-- A finite measure absolutely continuous with respect to a translation-invariant regular measure
is continuous under translation in total variation: `‖μ - μ ∗ δ_y‖ → 0` as `y → 0`. -/
theorem tendsto_etvDist_conv_dirac_nhds_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [SecondCountableTopology E]
    (μ lam : Measure E) [IsFiniteMeasure μ] [SigmaFinite lam] [lam.IsAddRightInvariant]
    [lam.Regular] (hac : μ ≪ lam) :
    Tendsto (fun y ↦ etvDist μ (μ ∗ Measure.dirac y)) (𝓝 0) (𝓝 0) := by
  set f : E → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv μ lam).ennreal_toReal
  have hfi : Integrable f lam := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ lam).aemeasurable ?_
    have := congrArg (fun m : Measure E ↦ m univ) (Measure.withDensity_rnDeriv_eq μ lam hac)
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]
    exact measure_ne_top μ univ
  have hμf : μ = lam.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ lam hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ lam] with x hx
    rw [hf, ENNReal.ofReal_toReal hx.ne]
  have hT : Tendsto (fun y : E ↦ ∫ x, ‖f (x + -y) - f x‖ ∂lam) (𝓝 0) (𝓝 0) := by
    have hneg : Tendsto (fun y : E ↦ -y) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_neg (0 : E))
    exact (tendsto_integral_norm_translate_sub hfi).comp hneg
  have hset : ∀ y : E, ∀ s, MeasurableSet s →
      (μ ∗ Measure.dirac y) s = ∫⁻ x in s, ENNReal.ofReal (f (x + -y)) ∂lam := by
    intro y s hs
    have hs' : MeasurableSet ((fun z ↦ z + y) ⁻¹' s) := measurable_add_const y hs
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const y) hs]
    conv_lhs => rw [hμf]
    rw [withDensity_apply _ hs', ← lintegral_indicator hs', ← lintegral_indicator hs]
    refine Eq.trans ?_ (lintegral_add_right_eq_self (μ := lam)
      (fun x ↦ s.indicator (fun x ↦ ENNReal.ofReal (f (x + -y))) x) y)
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x + y ∈ s
    · simp [hx]
    · simp [hx]
  have hint : ∀ y : E,
      ∫⁻ x, ENNReal.ofReal ‖f (x + -y) - f x‖ ∂lam =
        ENNReal.ofReal (∫ x, ‖f (x + -y) - f x‖ ∂lam) := fun y ↦
    (ofReal_integral_eq_lintegral_ofReal ((hfi.comp_add_right (-y)).sub hfi).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hbound : ∀ y : E, etvDist μ (μ ∗ Measure.dirac y) ≤
      2 * ENNReal.ofReal (∫ x, ‖f (x + -y) - f x‖ ∂lam) := by
    intro y
    have hgy : Measurable fun x ↦ ENNReal.ofReal (f (x + -y)) :=
      (hfm.comp (measurable_add_const _)).ennreal_ofReal
    have hg : Measurable fun x ↦ ENNReal.ofReal (f x) := hfm.ennreal_ofReal
    apply etvDist_le_two_mul_of_forall_le
    · intro s hs
      rw [hset y s hs, ← hint y]
      conv_lhs => rw [hμf, withDensity_apply _ hs]
      calc ∫⁻ x in s, ENNReal.ofReal (f x) ∂lam
          ≤ ∫⁻ x in s, (ENNReal.ofReal (f (x + -y)) + ENNReal.ofReal ‖f (x + -y) - f x‖) ∂lam :=
            lintegral_mono fun x ↦ by
              rw [norm_sub_rev]; exact ofReal_le_ofReal_add_ofReal_norm_sub _ _
        _ = ∫⁻ x in s, ENNReal.ofReal (f (x + -y)) ∂lam +
              ∫⁻ x in s, ENNReal.ofReal ‖f (x + -y) - f x‖ ∂lam := lintegral_add_left hgy _
        _ ≤ _ := by gcongr; exact Measure.restrict_le_self
    · intro s hs
      rw [hset y s hs, ← hint y]
      conv_rhs => rw [hμf, withDensity_apply _ hs]
      calc ∫⁻ x in s, ENNReal.ofReal (f (x + -y)) ∂lam
          ≤ ∫⁻ x in s, (ENNReal.ofReal (f x) + ENNReal.ofReal ‖f (x + -y) - f x‖) ∂lam :=
            lintegral_mono fun x ↦ ofReal_le_ofReal_add_ofReal_norm_sub _ _
        _ = ∫⁻ x in s, ENNReal.ofReal (f x) ∂lam +
              ∫⁻ x in s, ENNReal.ofReal ‖f (x + -y) - f x‖ ∂lam := lintegral_add_left hg _
        _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have h2 : Tendsto (fun y : E ↦ 2 * ENNReal.ofReal (∫ x, ‖f (x + -y) - f x‖ ∂lam))
      (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hT)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) hbound

/-- Dilation and translation: the distance between the dilate `μ ∘ (t ·)⁻¹` and its translate by
`x` is at most twice the distance between `μ` and its translate by `t⁻¹ x`. -/
theorem etvDist_map_smul_conv_dirac_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {t : ℝ} (ht : t ≠ 0) (x : E) :
    etvDist (μ.map (t • ·)) (μ.map (t • ·) ∗ Measure.dirac x) ≤
      2 * etvDist μ (μ ∗ Measure.dirac (t⁻¹ • x)) := by
  have hsm : Measurable fun z : E ↦ t • z := measurable_const_smul t
  have h : μ.map (t • ·) ∗ Measure.dirac x = (μ ∗ Measure.dirac (t⁻¹ • x)).map (t • ·) := by
    rw [Measure.conv_dirac, Measure.conv_dirac, Measure.map_map (measurable_add_const x) hsm,
      Measure.map_map hsm (measurable_add_const _)]
    congr 1
    funext z
    simp [smul_add, smul_inv_smul₀ ht]
  rw [h]
  exact etvDist_map_le_two_mul hsm

end Translation

section Approximation

/-- Approximation principle: if for every `δ > 0` the function `φ` is eventually within `δ` of a
function tending to zero, then `φ` tends to zero. -/
theorem tendsto_zero_of_forall_le_add {ι : Type*} {l : Filter ι} {φ : ι → ℝ≥0∞}
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ ψ : ι → ℝ≥0∞, Tendsto ψ l (𝓝 0) ∧ ∀ᶠ i in l, φ i ≤ ψ i + δ) :
    Tendsto φ l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ψ, hψ, hle⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [hle, (ENNReal.tendsto_nhds_zero.1 hψ) (ε / 2) (ENNReal.half_pos hε.ne')]
    with i h1 h2
  calc φ i ≤ ψ i + ε / 2 := h1
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-- Monotone form of `ofReal_le_ofReal_add_ofReal_norm_sub`. -/
theorem ofReal_le_ofReal_add_of_abs_sub_le {u v ε : ℝ} (h : |u - v| ≤ ε) :
    ENNReal.ofReal u ≤ ENNReal.ofReal v + ENNReal.ofReal ε :=
  (ofReal_le_ofReal_add_ofReal_norm_sub u v).trans
    (by gcongr; rw [Real.norm_eq_abs]; exact h)

/-- Integrating two functions that differ by at most `c` almost everywhere over the same set. -/
theorem setLIntegral_le_setLIntegral_add {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {G₁ G₂ : X → ℝ≥0∞} (hG₂ : Measurable G₂) {c : ℝ≥0∞} (h : ∀ᵐ p ∂ρ, G₁ p ≤ G₂ p + c)
    (S : Set X) : ∫⁻ p in S, G₁ p ∂ρ ≤ ∫⁻ p in S, G₂ p ∂ρ + c * ρ univ := by
  calc ∫⁻ p in S, G₁ p ∂ρ ≤ ∫⁻ p in S, (G₂ p + c) ∂ρ := lintegral_mono_ae (ae_restrict_of_ae h)
    _ = ∫⁻ p in S, G₂ p ∂ρ + c * ρ S := by
        rw [lintegral_add_left hG₂, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ p in S, G₂ p ∂ρ + c * ρ univ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (measure_mono (μ := ρ) (subset_univ S))
          zero_le)

/-- Weighted set-wise bound: for a measurable weight `h ≤ M`,
`∫_s h dα ≤ ∫_s h dβ + M ‖α - β‖` (through a Hahn decomposition). -/
theorem setLIntegral_le_add_mul_etvDist {X : Type*} [MeasurableSpace X] {α β : Measure X}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {h : X → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ y, h y ≤ M)
    (s : Set X) : ∫⁻ y in s, h y ∂α ≤ ∫⁻ y in s, h y ∂β + M * etvDist α β := by
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition α β
  have hSm : MeasurableSet S := hS.measurableSet
  set γ : Measure X := α.restrict Sᶜ - β.restrict Sᶜ with hγ
  have hαc : α.restrict Sᶜ = γ + β.restrict Sᶜ :=
    (Measure.sub_add_cancel_of_le hS.ge_on_compl).symm
  have eα : ∫⁻ y in s, h y ∂α = ∫⁻ y in s, h y ∂(α.restrict S) +
      (∫⁻ y in s, h y ∂γ + ∫⁻ y in s, h y ∂(β.restrict Sᶜ)) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := α) hSm, hαc]
    rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure]
  have eβ : ∫⁻ y in s, h y ∂β = ∫⁻ y in s, h y ∂(β.restrict S) +
      ∫⁻ y in s, h y ∂(β.restrict Sᶜ) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := β) hSm]
    rw [Measure.restrict_add, lintegral_add_measure]
  have hγu : γ univ ≤ etvDist α β := by
    rw [hγ, Measure.sub_apply MeasurableSet.univ hS.ge_on_compl, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    calc α Sᶜ - β Sᶜ = etvDist (α.restrict Sᶜ) (β.restrict Sᶜ) := by
          rw [etvDist_comm, etvDist_of_le hS.ge_on_compl, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ]
      _ ≤ etvDist α β := by
          rw [← etvDist_restrict_add_compl (μ := α) (ν := β) hSm]
          exact le_add_self
  have hB : ∫⁻ y in s, h y ∂γ ≤ M * etvDist α β :=
    calc ∫⁻ y in s, h y ∂γ ≤ ∫⁻ y, h y ∂γ := setLIntegral_le_lintegral s _
      _ ≤ ∫⁻ _, M ∂γ := lintegral_mono fun y ↦ hM y
      _ = M * γ univ := lintegral_const M
      _ ≤ M * etvDist α β := by gcongr
  calc ∫⁻ y in s, h y ∂α = _ := eα
    _ ≤ ∫⁻ y in s, h y ∂(β.restrict S) +
          (M * etvDist α β + ∫⁻ y in s, h y ∂(β.restrict Sᶜ)) := by
        gcongr ?_ + (?_ + _)
        · exact lintegral_mono' (Measure.restrict_mono subset_rfl hS.le_on) le_rfl
    _ = ∫⁻ y in s, h y ∂β + M * etvDist α β := by rw [eβ]; ring

/-- Total mass of a convolution. -/
theorem conv_univ_eq_mul {G : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] : (μ ∗ ν) univ = μ univ * ν univ := by
  rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod]

/-- Approximation in total variation preserves asymptotic translation invariance: if each `B n`
is asymptotically invariant under the translation by `x` and `‖A i - B n i‖ ≤ err n → 0`
uniformly in `i`, then so is `A`. -/
theorem tendsto_etvDist_conv_dirac_of_approx {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {ι : Type*} {l : Filter ι} (A : ι → Measure G)
    (hA : ∀ i, IsFiniteMeasure (A i)) (x : G) (B : ℕ → ι → Measure G)
    (hB : ∀ n i, IsFiniteMeasure (B n i)) (err : ℕ → ℝ≥0∞) (herr : Tendsto err atTop (𝓝 0))
    (hle : ∀ n i, etvDist (A i) (B n i) ≤ err n)
    (hlim : ∀ n, Tendsto (fun i ↦ etvDist (B n i) (B n i ∗ Measure.dirac x)) l (𝓝 0)) :
    Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac x)) l (𝓝 0) := by
  refine tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  have h3 : Tendsto (fun n ↦ 3 * err n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul herr (Or.inr (ENNReal.ofNat_ne_top (n := 3)))
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h3) δ hδ).exists
  refine ⟨fun i ↦ etvDist (B n i) (B n i ∗ Measure.dirac x), hlim n,
    Eventually.of_forall fun i ↦ ?_⟩
  have := hA i
  have := hB n i
  calc etvDist (A i) (A i ∗ Measure.dirac x)
      ≤ etvDist (A i) (B n i) + etvDist (B n i) (A i ∗ Measure.dirac x) :=
        etvDist_triangle _ _ _
    _ ≤ etvDist (A i) (B n i) + (etvDist (B n i) (B n i ∗ Measure.dirac x) +
          etvDist (B n i ∗ Measure.dirac x) (A i ∗ Measure.dirac x)) := by
        gcongr
        exact etvDist_triangle _ _ _
    _ ≤ err n + (etvDist (B n i) (B n i ∗ Measure.dirac x) + 2 * err n) := by
        gcongr
        · exact hle n i
        · refine (etvDist_conv_dirac_conv_dirac_le _ _ x).trans ?_
          rw [etvDist_comm]
          gcongr
          exact hle n i
    _ = etvDist (B n i) (B n i ∗ Measure.dirac x) + 3 * err n := by ring
    _ ≤ etvDist (B n i) (B n i ∗ Measure.dirac x) + δ := by gcongr

/-- Densities close in `L¹(μ)` give measures close in total variation. -/
theorem etvDist_withDensity_ofReal_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f₁ f₂ : X → ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (hi₁ : Integrable f₁ μ)
    (hi₂ : Integrable f₂ μ) :
    etvDist (μ.withDensity fun y ↦ ENNReal.ofReal (f₁ y))
        (μ.withDensity fun y ↦ ENNReal.ofReal (f₂ y)) ≤
      2 * ENNReal.ofReal (∫ y, ‖f₁ y - f₂ y‖ ∂μ) := by
  have := isFiniteMeasure_withDensity_ofReal hi₁.2
  have := isFiniteMeasure_withDensity_ofReal hi₂.2
  have hint : ∫⁻ y, ENNReal.ofReal ‖f₁ y - f₂ y‖ ∂μ =
      ENNReal.ofReal (∫ y, ‖f₁ y - f₂ y‖ ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi₁.sub hi₂).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← hint]
    calc ∫⁻ y in s, ENNReal.ofReal (f₁ y) ∂μ
        ≤ ∫⁻ y in s, (ENNReal.ofReal (f₂ y) + ENNReal.ofReal ‖f₁ y - f₂ y‖) ∂μ :=
          lintegral_mono fun y ↦ ofReal_le_ofReal_add_ofReal_norm_sub _ _
      _ = ∫⁻ y in s, ENNReal.ofReal (f₂ y) ∂μ + ∫⁻ y in s, ENNReal.ofReal ‖f₁ y - f₂ y‖ ∂μ :=
          lintegral_add_left h₂.ennreal_ofReal _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  · intro s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← hint]
    calc ∫⁻ y in s, ENNReal.ofReal (f₂ y) ∂μ
        ≤ ∫⁻ y in s, (ENNReal.ofReal (f₁ y) + ENNReal.ofReal ‖f₁ y - f₂ y‖) ∂μ :=
          lintegral_mono fun y ↦ by
            rw [norm_sub_rev]; exact ofReal_le_ofReal_add_ofReal_norm_sub _ _
      _ = ∫⁻ y in s, ENNReal.ofReal (f₁ y) ∂μ + ∫⁻ y in s, ENNReal.ofReal ‖f₁ y - f₂ y‖ ∂μ :=
          lintegral_add_left h₁.ennreal_ofReal _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- A finite measure absolutely continuous with respect to a regular finite measure `μ` is a
limit in total variation of measures `g_n · μ` with continuous compactly supported densities. -/
theorem exists_seq_continuous_withDensity_approx {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] (μ μ' : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] [μ.Regular] (hac : μ' ≪ μ) :
    ∃ g : ℕ → E → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n, Integrable (g n) μ) ∧
      Tendsto (fun n ↦ etvDist μ' (μ.withDensity fun y ↦ ENNReal.ofReal (g n y))) atTop
        (𝓝 0) := by
  set f : E → ℝ := fun x ↦ (μ'.rnDeriv μ x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv μ' μ).ennreal_toReal
  have hfi : Integrable f μ := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ' μ).aemeasurable ?_
    have := congrArg (fun m : Measure E ↦ m univ) (Measure.withDensity_rnDeriv_eq μ' μ hac)
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]
    exact measure_ne_top μ' univ
  have hμf : μ' = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ' μ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ' μ] with x hx
    rw [hf, ENNReal.ofReal_toReal hx.ne]
  have key : ∀ n : ℕ, ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ Integrable g μ ∧
      etvDist μ' (μ.withDensity fun y ↦ ENNReal.ofReal (g y)) ≤
        2 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨g, hgc, hfg, hg, hgi⟩ :=
      hfi.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    refine ⟨g, hg, hgc, hgi, ?_⟩
    rw [hμf]
    refine (etvDist_withDensity_ofReal_le μ hfm hg.measurable hfi hgi).trans ?_
    gcongr
  choose g hgc hgcs hgi hgle using key
  refine ⟨g, hgc, hgcs, hgi, ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hgle

/-- Core estimate for [kallenberg2021], Theorem 3.19 (ii): for a bounded weight `g` with modulus of
continuity `ε` at scale `r` and a measure `ν` concentrated on the ball of radius `a ≤ t r`, the
dilate of `g · μ` convolved with `ν` is almost as translation invariant as the dilate of `μ`
convolved with `ν`. -/
theorem etvDist_withDensity_dilate_conv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : E → ℝ} (hgm : Measurable g)
    [IsFiniteMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (g y))] {M : ℝ} (hgM : ∀ y, g y ≤ M)
    {a r ε t : ℝ} (ht : 0 < t) (hν : ν (Metric.ball 0 a)ᶜ = 0)
    (hunif : ∀ u w : E, ‖w‖ ≤ r → |g (u + w) - g u| ≤ ε) (ha : a ≤ t * r) (x : E)
    (hx : ‖x‖ ≤ t * r) :
    etvDist ((μ.withDensity fun y ↦ ENNReal.ofReal (g y)).map (t • ·) ∗ ν)
        (((μ.withDensity fun y ↦ ENNReal.ofReal (g y)).map (t • ·) ∗ ν) ∗ Measure.dirac x) ≤
      2 * (3 * (ENNReal.ofReal ε * (μ univ * ν univ)) +
        ENNReal.ofReal M *
          etvDist (μ.map (t • ·) ∗ ν) ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)) := by
  have hsm : Measurable fun z : E ↦ t • z := measurable_const_smul t
  have hA : Measurable fun p : E × E ↦ p.1 + p.2 := measurable_add
  set G : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g (t⁻¹ • y)) with hG
  have hGm : Measurable G := (hgm.comp (measurable_const_smul _)).ennreal_ofReal
  have h0 : (μ.withDensity fun y ↦ ENNReal.ofReal (g y)).map (t • ·) =
      (μ.map (t • ·)).withDensity G := by
    ext s hs
    rw [Measure.map_apply hsm hs, withDensity_apply _ (hsm hs), withDensity_apply _ hs,
      setLIntegral_map hs hGm hsm]
    refine lintegral_congr fun w ↦ ?_
    simp [hG, inv_smul_smul₀ ht.ne']
  have : IsFiniteMeasure ((μ.map (t • ·)).withDensity G) := by rw [← h0]; infer_instance
  rw [h0]
  set μt : Measure E := μ.map (t • ·) with hμt
  set π : Measure (E × E) := μt.prod ν with hπ
  have hP : ∀ s, MeasurableSet s → (μt.withDensity G ∗ ν) s =
      ∫⁻ p in (fun p : E × E ↦ p.1 + p.2) ⁻¹' s, G p.1 ∂π := by
    intro s hs
    rw [Measure.conv, Measure.map_apply hA hs, prod_withDensity_left hGm,
      withDensity_apply _ (hA hs)]
  have hQ : ∀ s, MeasurableSet s → ∫⁻ u in s, G u ∂(μt ∗ ν) =
      ∫⁻ p in (fun p : E × E ↦ p.1 + p.2) ⁻¹' s, G (p.1 + p.2) ∂π := by
    intro s hs
    rw [Measure.conv, setLIntegral_map hs hGm hA]
  have hmass : π univ = μ univ * ν univ := by
    rw [hπ, ← univ_prod_univ, Measure.prod_prod, hμt, Measure.map_apply hsm MeasurableSet.univ,
      preimage_univ]
  have hαu : (μt ∗ ν) univ = π univ := by
    rw [Measure.conv, Measure.map_apply hA MeasurableSet.univ, preimage_univ]
  have hae : ∀ᵐ p ∂π, p.2 ∈ Metric.ball (0 : E) a := by
    rw [ae_iff]
    have : {p : E × E | ¬p.2 ∈ Metric.ball (0 : E) a} = univ ×ˢ (Metric.ball (0 : E) a)ᶜ := by
      ext p; simp
    rw [this, hπ, Measure.prod_prod, hν, mul_zero]
  have hsmall : ∀ u w : E, ‖w‖ ≤ t * r →
      G u ≤ G (u + w) + ENNReal.ofReal ε ∧ G (u + w) ≤ G u + ENNReal.ofReal ε := by
    intro u w hw
    have hw' : ‖t⁻¹ • w‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]
      exact hw
    have key := hunif (t⁻¹ • u) (t⁻¹ • w) hw'
    simp only [hG, smul_add]
    exact ⟨ofReal_le_ofReal_add_of_abs_sub_le (by rwa [abs_sub_comm]),
      ofReal_le_ofReal_add_of_abs_sub_le key⟩
  have hw2 : ∀ p : E × E, p.2 ∈ Metric.ball (0 : E) a → ‖p.2‖ ≤ t * r := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hp
    linarith
  have hPQ : ∀ s, MeasurableSet s → (μt.withDensity G ∗ ν) s ≤
      ∫⁻ u in s, G u ∂(μt ∗ ν) + ENNReal.ofReal ε * π univ := by
    intro s hs
    rw [hP s hs, hQ s hs]
    exact setLIntegral_le_setLIntegral_add (hGm.comp hA)
      (hae.mono fun p hp ↦ (hsmall p.1 p.2 (hw2 p hp)).1) _
  have hQP : ∀ s, MeasurableSet s → ∫⁻ u in s, G u ∂(μt ∗ ν) ≤
      (μt.withDensity G ∗ ν) s + ENNReal.ofReal ε * π univ := by
    intro s hs
    rw [hP s hs, hQ s hs]
    exact setLIntegral_le_setLIntegral_add (hGm.comp measurable_fst)
      (hae.mono fun p hp ↦ (hsmall p.1 p.2 (hw2 p hp)).2) _
  have hPx : ∀ s, MeasurableSet s → ((μt.withDensity G ∗ ν) ∗ Measure.dirac x) s =
      (μt.withDensity G ∗ ν) ((· + x) ⁻¹' s) := fun s hs ↦ by
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hs]
  have hQx1 : ∀ s, MeasurableSet s → ∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) ≤
      ∫⁻ u in (· + x) ⁻¹' s, G u ∂(μt ∗ ν) + ENNReal.ofReal ε * (μt ∗ ν) univ := by
    intro s hs
    rw [Measure.conv_dirac (μt ∗ ν), setLIntegral_map hs hGm (measurable_add_const x)]
    exact setLIntegral_le_setLIntegral_add hGm (ae_of_all _ fun v ↦ (hsmall v x hx).2) _
  have hQx2 : ∀ s, MeasurableSet s → ∫⁻ u in (· + x) ⁻¹' s, G u ∂(μt ∗ ν) ≤
      ∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) + ENNReal.ofReal ε * (μt ∗ ν) univ := by
    intro s hs
    rw [Measure.conv_dirac (μt ∗ ν), setLIntegral_map hs hGm (measurable_add_const x)]
    exact setLIntegral_le_setLIntegral_add (hGm.comp (measurable_add_const x))
      (ae_of_all _ fun v ↦ (hsmall v x hx).1) _
  have hGM : ∀ y, G y ≤ ENNReal.ofReal M := fun y ↦ ENNReal.ofReal_le_ofReal (hgM _)
  have hW1 : ∀ s, ∫⁻ u in s, G u ∂(μt ∗ ν) ≤ ∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) +
      ENNReal.ofReal M * etvDist (μt ∗ ν) ((μt ∗ ν) ∗ Measure.dirac x) := fun s ↦
    setLIntegral_le_add_mul_etvDist hGM s
  have hW2 : ∀ s, ∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) ≤ ∫⁻ u in s, G u ∂(μt ∗ ν) +
      ENNReal.ofReal M * etvDist (μt ∗ ν) ((μt ∗ ν) ∗ Measure.dirac x) := fun s ↦ by
    rw [etvDist_comm (μt ∗ ν)]
    exact setLIntegral_le_add_mul_etvDist hGM s
  rw [hαu] at hQx1 hQx2
  rw [← hmass]
  set e := etvDist (μt ∗ ν) ((μt ∗ ν) ∗ Measure.dirac x) with he
  set c := ENNReal.ofReal ε * π univ with hc
  set P := μt.withDensity G ∗ ν with hPdef
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    have hs' : MeasurableSet ((· + x) ⁻¹' s) := measurable_add_const x hs
    rw [hPx s hs]
    calc P s ≤ ∫⁻ u in s, G u ∂(μt ∗ ν) + c := hPQ s hs
      _ ≤ (∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) + ENNReal.ofReal M * e) + c := by
          gcongr; exact hW1 s
      _ ≤ ((∫⁻ u in (· + x) ⁻¹' s, G u ∂(μt ∗ ν) + c) + ENNReal.ofReal M * e) + c := by
          gcongr; exact hQx1 s hs
      _ ≤ (((P ((· + x) ⁻¹' s) + c) + c) + ENNReal.ofReal M * e) + c := by
          gcongr; exact hQP _ hs'
      _ = P ((· + x) ⁻¹' s) + (3 * c + ENNReal.ofReal M * e) := by ring
  · intro s hs
    have hs' : MeasurableSet ((· + x) ⁻¹' s) := measurable_add_const x hs
    rw [hPx s hs]
    calc P ((· + x) ⁻¹' s) ≤ ∫⁻ u in (· + x) ⁻¹' s, G u ∂(μt ∗ ν) + c := hPQ _ hs'
      _ ≤ (∫⁻ u in s, G u ∂((μt ∗ ν) ∗ Measure.dirac x) + c) + c := by
          gcongr; exact hQx2 s hs
      _ ≤ ((∫⁻ u in s, G u ∂(μt ∗ ν) + ENNReal.ofReal M * e) + c) + c := by
          gcongr; exact hW2 s
      _ ≤ (((P s + c) + ENNReal.ofReal M * e) + c) + c := by
          gcongr; exact hQP s hs
      _ = P s + (3 * c + ENNReal.ofReal M * e) := by ring

/-- Limit form of `etvDist_withDensity_dilate_conv_le` for a continuous compactly supported
weight and a measure concentrated on a ball. -/
theorem tendsto_withDensity_dilate_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : E → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) [IsFiniteMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (g y))]
    {a : ℝ} (hν : ν (Metric.ball 0 a)ᶜ = 0) (x : E)
    (h : Tendsto (fun t : ℝ ↦ etvDist (μ.map (t • ·) ∗ ν)
      ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ etvDist ((μ.withDensity fun y ↦ ENNReal.ofReal (g y)).map (t • ·) ∗ ν)
      (((μ.withDensity fun y ↦ ENNReal.ofReal (g y)).map (t • ·) ∗ ν) ∗ Measure.dirac x))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (hgc.isCompact_range hg).isBounded.exists_norm_le
  have hgM : ∀ y, g y ≤ M := fun y ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ ⟨y, rfl⟩)
  have huc := hgc.uniformContinuous_of_continuous hg
  refine tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  have hε : Tendsto (fun k : ℕ ↦ 2 * (3 * (ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
      (μ univ * ν univ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.mul_ne_top (measure_ne_top μ univ) (measure_ne_top ν univ)))
    have h3 := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 3))))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h3
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hε) δ hδ).exists
  have hεpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨r0, hr0, hr⟩ := Metric.uniformContinuous_iff.1 huc _ hεpos
  have hunif : ∀ u w : E, ‖w‖ ≤ r0 / 2 → |g (u + w) - g u| ≤ 1 / ((k : ℝ) + 1) := by
    intro u w hw
    have hd : dist (u + w) u < r0 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith
    have := hr hd
    rw [Real.dist_eq] at this
    exact this.le
  refine ⟨fun t ↦ 2 * (ENNReal.ofReal M *
      etvDist (μ.map (t • ·) ∗ ν) ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)), ?_, ?_⟩
  · have := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := M))))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using this
  · have hr2 : (0 : ℝ) < r0 / 2 := by positivity
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (a / (r0 / 2)),
      eventually_ge_atTop (‖x‖ / (r0 / 2))] with t ht hta htx
    have ha : a ≤ t * (r0 / 2) := by rwa [div_le_iff₀ hr2] at hta
    have hx : ‖x‖ ≤ t * (r0 / 2) := by rwa [div_le_iff₀ hr2] at htx
    calc _ ≤ 2 * (3 * (ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (μ univ * ν univ)) +
          ENNReal.ofReal M *
            etvDist (μ.map (t • ·) ∗ ν) ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)) :=
          etvDist_withDensity_dilate_conv_le μ ν hg.measurable hgM ht hν hunif ha x hx
      _ = 2 * (ENNReal.ofReal M *
            etvDist (μ.map (t • ·) ∗ ν) ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)) +
          2 * (3 * (ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (μ univ * ν univ))) := by ring
      _ ≤ _ := by gcongr

/-- [kallenberg2021], Theorem 3.19 (ii), finite-measure core: if the dilates of `μ` convolved
with any finite `ν ≪ lam` are asymptotically invariant under the translation by `x`, the same
holds for every finite `μ' ≪ μ`. -/
theorem tendsto_etvDist_dilate_conv_of_absolutelyContinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    [SecondCountableTopology E] (lam μ μ' : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [μ.Regular] (hac : μ' ≪ μ)
    (h : ∀ ν : Measure E, IsFiniteMeasure ν → ν ≪ lam → ∀ x : E,
      Tendsto (fun t : ℝ ↦ etvDist (μ.map (t • ·) ∗ ν)
        ((μ.map (t • ·) ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0))
    (ν : Measure E) [IsFiniteMeasure ν] (hν : ν ≪ lam) (x : E) :
    Tendsto (fun t : ℝ ↦ etvDist (μ'.map (t • ·) ∗ ν)
      ((μ'.map (t • ·) ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0) := by
  obtain ⟨g, hgc, hgcs, hgi, hgt⟩ := exists_seq_continuous_withDensity_approx μ μ' hac
  have hfin : ∀ n, IsFiniteMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (g n y)) :=
    fun n ↦ isFiniteMeasure_withDensity_ofReal (hgi n).2
  have hsm : ∀ t : ℝ, Measurable fun z : E ↦ t • z := fun t ↦ measurable_const_smul t
  have hstep : ∀ n (ν' : Measure E), IsFiniteMeasure ν' → ν' ≪ lam →
      Tendsto (fun t : ℝ ↦ etvDist ((μ.withDensity fun y ↦ ENNReal.ofReal (g n y)).map (t • ·) ∗ ν')
        (((μ.withDensity fun y ↦ ENNReal.ofReal (g n y)).map (t • ·) ∗ ν') ∗ Measure.dirac x))
        atTop (𝓝 0) := by
    intro n ν' hν'f hν'
    have := hfin n
    have hcompl : Tendsto (fun R : ℕ ↦ ν' (Metric.ball (0 : E) R)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := ν')
        (s := fun R : ℕ ↦ (Metric.ball (0 : E) R)ᶜ)
        (fun R ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun R R' hRR' ↦ compl_subset_compl.2 (Metric.ball_subset_ball (by exact_mod_cast hRR')))
        ⟨0, measure_ne_top _ _⟩
      have hempty : (⋂ R : ℕ, (Metric.ball (0 : E) R)ᶜ) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy ↦ ?_
        obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
        exact (mem_iInter.1 hy R) (by rw [Metric.mem_ball, dist_zero_right]; exact hR)
      rw [hempty, measure_empty] at h
      exact h
    refine tendsto_etvDist_conv_dirac_of_approx
      (fun t : ℝ ↦ (μ.withDensity fun y ↦ ENNReal.ofReal (g n y)).map (t • ·) ∗ ν')
      (fun t ↦ inferInstance) x
      (fun (R : ℕ) (t : ℝ) ↦ (μ.withDensity fun y ↦ ENNReal.ofReal (g n y)).map (t • ·) ∗
        ν'.restrict (Metric.ball 0 R)) (fun R t ↦ inferInstance)
      (fun R ↦ 2 * ((μ.withDensity fun y ↦ ENNReal.ofReal (g n y)) univ *
        (2 * ν' (Metric.ball (0 : E) R)ᶜ))) ?_ ?_ ?_
    · have h1 := ENNReal.Tendsto.const_mul hcompl (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have h2 := ENNReal.Tendsto.const_mul h1
        (Or.inr (measure_ne_top (μ.withDensity fun y ↦ ENNReal.ofReal (g n y)) univ))
      have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      simpa using h3
    · intro R t
      refine (etvDist_conv_conv_le _ _ _).trans (le_of_eq ?_)
      rw [Measure.map_apply (hsm t) MeasurableSet.univ, preimage_univ, etvDist_comm,
        etvDist_of_le Measure.restrict_le_self, Measure.restrict_apply_univ,
        ← measure_compl measurableSet_ball (measure_ne_top _ _)]
    · intro R
      exact tendsto_withDensity_dilate_conv μ (ν'.restrict (Metric.ball 0 R)) (hgc n) (hgcs n)
        (a := R)
        (by rw [Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty])
        x (h _ inferInstance
          ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hν') x)
  refine tendsto_etvDist_conv_dirac_of_approx
    (fun t : ℝ ↦ μ'.map (t • ·) ∗ ν) (fun t ↦ inferInstance) x
    (fun n (t : ℝ) ↦ (μ.withDensity fun y ↦ ENNReal.ofReal (g n y)).map (t • ·) ∗ ν)
    (fun n t ↦ by have := hfin n; infer_instance)
    (fun n ↦ 2 * (ν univ * (2 * (2 * etvDist μ' (μ.withDensity fun y ↦ ENNReal.ofReal (g n y))))))
    ?_ ?_ (fun n ↦ hstep n ν inferInstance hν)
  · have h1 := ENNReal.Tendsto.const_mul hgt (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (measure_ne_top ν univ))
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h4
  · intro n t
    have := hfin n
    rw [Measure.conv_comm (μ'.map _) ν, Measure.conv_comm _ ν]
    refine (etvDist_conv_conv_le _ _ _).trans ?_
    gcongr
    exact etvDist_map_le_two_mul (hsm t)

end Approximation

section WeakInvariance

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Convolution commutes with scalar multiplication of the right factor. -/
theorem conv_smul_right_eq (μ ν : Measure G) [SFinite ν] (c : ℝ≥0∞) :
    μ ∗ (c • ν) = c • (μ ∗ ν) := by
  rw [Measure.conv, Measure.conv, Measure.prod_smul_right,
    Measure.map_smul c measurable_add.aemeasurable]

/-- Convolution commutes with scalar multiplication of the left factor. -/
theorem conv_smul_left_eq (μ ν : Measure G) [SFinite ν] (c : ℝ≥0∞) :
    (c • μ) ∗ ν = c • (μ ∗ ν) := by
  rw [Measure.conv, Measure.conv, Measure.prod_smul_left,
    Measure.map_smul c measurable_add.aemeasurable]

/-- Scaling two finite measures by a finite constant scales their distance, up to a factor 2. -/
theorem etvDist_smul_le {X : Type*} [MeasurableSpace X] (α β : Measure X) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    etvDist (c • α) (c • β) ≤ 2 * (c * etvDist α β) := by
  have : IsFiniteMeasure (c • α) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (c • β) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
    gcongr
    exact apply_le_add_etvDist hs
  · intro s hs
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add,
      etvDist_comm]
    gcongr
    exact apply_le_add_etvDist hs

/-- Bridge between the notions before [kallenberg2021], Lemma 3.18: for uniformly bounded
measures, weak asymptotic invariance (convolutions with every finite `ν ≪ lam` are
asymptotically invariant) is equivalent to condition (iii) (`‖μ_n ∗ ν - μ_n ∗ ν'‖ → 0` for
probability measures `ν, ν' ≪ lam`). -/
theorem forall_tendsto_conv_dirac_iff_forall_tendsto_conv (lam : Measure G)
    [lam.IsAddRightInvariant] (μ : ℕ → Measure G) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ n, μ n univ ≤ C) :
    (∀ ν : Measure G, IsFiniteMeasure ν → ν ≪ lam → ∀ x : G,
        Tendsto (fun n ↦ etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0)) ↔
      (∀ ν ν' : Measure G, IsProbabilityMeasure ν → IsProbabilityMeasure ν' → ν ≪ lam →
        ν' ≪ lam → Tendsto (fun n ↦ etvDist (μ n ∗ ν) (μ n ∗ ν')) atTop (𝓝 0)) := by
  have : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hle n).trans_lt hC.lt_top⟩
  constructor
  · intro h ν ν' hν hν' hνa hν'a
    have hA := tendsto_etvDist_conv_of_tendsto (fun n ↦ μ n ∗ ν) hC
      (fun n ↦ by rw [conv_univ_eq_mul]; simpa using hle n)
      (h ν inferInstance hνa) ν'
    have hB := tendsto_etvDist_conv_of_tendsto (fun n ↦ μ n ∗ ν') hC
      (fun n ↦ by rw [conv_univ_eq_mul]; simpa using hle n)
      (h ν' inferInstance hν'a) ν
    have heq : ∀ n, (μ n ∗ ν) ∗ ν' = (μ n ∗ ν') ∗ ν := fun n ↦ by
      rw [Measure.conv_assoc, Measure.conv_comm ν ν', ← Measure.conv_assoc]
    have h2 := hA.add hB
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    calc etvDist (μ n ∗ ν) (μ n ∗ ν') ≤
          etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ ν') + etvDist ((μ n ∗ ν) ∗ ν') (μ n ∗ ν') :=
          etvDist_triangle _ _ _
      _ = etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ ν') + etvDist (μ n ∗ ν') ((μ n ∗ ν') ∗ ν) := by
          rw [etvDist_comm ((μ n ∗ ν) ∗ ν') (μ n ∗ ν'), heq n]
  · intro h ν hνf hνa x
    by_cases h0 : ν univ = 0
    · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 h0
      subst hν0
      simp only [Measure.conv_zero, Measure.zero_conv, etvDist_zero_left, Measure.coe_zero,
        Pi.zero_apply]
      exact tendsto_const_nhds
    · set c : ℝ≥0∞ := ν univ with hc
      have hctop : c ≠ ∞ := measure_ne_top ν univ
      set ν' : Measure G := c⁻¹ • ν with hν'def
      have hν' : IsProbabilityMeasure ν' :=
        ⟨by rw [hν'def, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hctop]⟩
      have hνeq : ν = c • ν' := by
        rw [hν'def, smul_smul, ENNReal.mul_inv_cancel h0 hctop, one_smul]
      have hν'a : ν' ≪ lam := Measure.smul_absolutelyContinuous.trans hνa
      have hxa : ν' ∗ Measure.dirac x ≪ lam := by
        rw [Measure.conv_comm]
        exact conv_absolutelyContinuous hν'a
      have hxp : IsProbabilityMeasure (ν' ∗ Measure.dirac x) :=
        ⟨by rw [conv_dirac_apply_univ, measure_univ]⟩
      have key := h ν' (ν' ∗ Measure.dirac x) hν' hxp hν'a hxa
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul key (Or.inr hctop))
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      rw [mul_zero, mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
        fun n ↦ ?_
      have e1 : μ n ∗ ν = c • (μ n ∗ ν') := by
        conv_lhs => rw [hνeq]
        exact conv_smul_right_eq _ _ _
      have e2 : (μ n ∗ ν) ∗ Measure.dirac x = c • (μ n ∗ (ν' ∗ Measure.dirac x)) := by
        rw [Measure.conv_assoc]
        conv_lhs => rw [hνeq]
        rw [conv_smul_left_eq, conv_smul_right_eq]
      rw [e2, e1]
      exact etvDist_smul_le _ _ hctop

/-- Density of a convolution with a restricted invariant measure: convolving `μ` with `lam`
restricted to the reflected set `-C` gives the measure with density `w ↦ μ (w + C)`. This is
the identity behind the cube criterion of [kallenberg2021], Lemma 3.18 (ii). -/
theorem conv_restrict_neg_apply [MeasurableNeg G] (μ lam : Measure G) [SFinite μ] [SFinite lam]
    [lam.IsAddLeftInvariant] {C : Set G} (hC : MeasurableSet C) {s : Set G}
    (hs : MeasurableSet s) :
    (μ ∗ lam.restrict (Neg.neg ⁻¹' C)) s = ∫⁻ w in s, μ ((fun b ↦ w + b) '' C) ∂lam := by
  have hK : MeasurableSet (Neg.neg ⁻¹' C : Set G) := measurable_neg hC
  have hA : MeasurableSet ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s) := measurable_add hs
  rw [Measure.conv, Measure.map_apply measurable_add hs, Measure.prod_apply hA]
  have h1 : ∀ y : G, (lam.restrict (Neg.neg ⁻¹' C)) (Prod.mk y ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) =
      ∫⁻ w, s.indicator 1 w * (Neg.neg ⁻¹' C).indicator 1 (w - y) ∂lam := by
    intro y
    have hAy : MeasurableSet (Prod.mk y ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) :=
      measurable_prodMk_left hA
    rw [Measure.restrict_apply hAy, ← lintegral_indicator_one (hAy.inter hK)]
    refine Eq.trans ?_ (lintegral_add_left_eq_self
      (fun w ↦ s.indicator 1 w * (Neg.neg ⁻¹' C).indicator 1 (w - y)) y)
    refine lintegral_congr fun z ↦ ?_
    by_cases h₁ : y + z ∈ s <;> by_cases h₂ : -z ∈ C <;>
      simp [h₁, h₂]
  rw [lintegral_congr h1]
  have hmeas : Measurable (Function.uncurry fun (y w : G) ↦
      s.indicator (1 : G → ℝ≥0∞) w * (Neg.neg ⁻¹' C).indicator 1 (w - y)) :=
    ((measurable_one.indicator hs).comp measurable_snd).mul
      ((measurable_one.indicator hK).comp (measurable_snd.sub measurable_fst))
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun w ↦ ?_
  have hpre : MeasurableSet ((fun y ↦ w - y) ⁻¹' (Neg.neg ⁻¹' C : Set G)) :=
    (measurable_const.sub measurable_id) hK
  have hset : (fun y ↦ w - y) ⁻¹' (Neg.neg ⁻¹' C : Set G) = (fun b ↦ w + b) '' C := by
    ext y
    simp [Set.image_add_left, neg_sub, neg_add_eq_sub]
  by_cases hw : w ∈ s
  · have : ∀ y, s.indicator (1 : G → ℝ≥0∞) w * (Neg.neg ⁻¹' C).indicator 1 (w - y) =
        ((fun y ↦ w - y) ⁻¹' (Neg.neg ⁻¹' C : Set G)).indicator 1 y := fun y ↦ by
      simp only [Set.indicator_of_mem hw, Pi.one_apply, one_mul]
      rfl
    rw [lintegral_congr this, lintegral_indicator_one hpre, hset, Set.indicator_of_mem hw]
  · simp [Set.indicator_of_notMem hw]

/-- Translating the set of integration: `∫_{s - b} f = ∫_s f(· - b)` for a right-invariant
measure. -/
theorem setLIntegral_preimage_add_right (lam : Measure G) [lam.IsAddRightInvariant]
    (f : G → ℝ≥0∞) (b : G) {s : Set G} (hs : MeasurableSet s) :
    ∫⁻ w in (· + b) ⁻¹' s, f w ∂lam = ∫⁻ w in s, f (w + -b) ∂lam := by
  have hs' : MeasurableSet ((· + b) ⁻¹' s) := measurable_add_const b hs
  rw [← lintegral_indicator hs', ← lintegral_indicator hs]
  refine Eq.trans ?_ (lintegral_add_right_eq_self (μ := lam)
    (fun w ↦ s.indicator (fun w ↦ f (w + -b)) w) b)
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w + b ∈ s <;> simp [hw]

/-- The mass `w ↦ μ (w + C)` of the translates of a measurable set is measurable. -/
theorem measurable_measure_image_add_left [MeasurableNeg G] (μ : Measure G) [SFinite μ]
    {C : Set G} (hC : MeasurableSet C) : Measurable fun w ↦ μ ((fun b ↦ w + b) '' C) := by
  have h : (fun w ↦ μ ((fun b ↦ w + b) '' C)) =
      fun w ↦ μ ((fun x ↦ (x, w)) ⁻¹' ((fun p : G × G ↦ -p.2 + p.1) ⁻¹' C)) := by
    funext w
    rw [Set.image_add_left]
    rfl
  rw [h]
  exact measurable_measure_prodMk_right ((measurable_snd.neg.add measurable_fst) hC)

/-- Translated form of `conv_restrict_neg_apply`. -/
theorem conv_restrict_neg_conv_dirac_apply [MeasurableNeg G] (μ lam : Measure G) [SFinite μ]
    [SFinite lam] [lam.IsAddLeftInvariant] [lam.IsAddRightInvariant] {C : Set G}
    (hC : MeasurableSet C) (a : G) {s : Set G} (hs : MeasurableSet s) :
    ((μ ∗ lam.restrict (Neg.neg ⁻¹' C)) ∗ Measure.dirac (-a)) s =
      ∫⁻ w in s, μ ((fun b ↦ w + a + b) '' C) ∂lam := by
  rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const _) hs,
    conv_restrict_neg_apply μ lam hC (measurable_add_const _ hs),
    setLIntegral_preimage_add_right lam _ (-a) hs]
  simp only [neg_neg]

/-- Upper bound of the distance between the smoothed measure `μ ∗ lam|₋C` and its translate by
the integrated difference of the masses `μ (w + C)` and `μ (w + a + C)`. -/
theorem etvDist_conv_restrict_neg_le [MeasurableNeg G] (μ lam : Measure G) [IsFiniteMeasure μ]
    [SFinite lam] [lam.IsAddLeftInvariant] [lam.IsAddRightInvariant] {C : Set G}
    (hC : MeasurableSet C) [IsFiniteMeasure (lam.restrict (Neg.neg ⁻¹' C))] (a : G) :
    etvDist (μ ∗ lam.restrict (Neg.neg ⁻¹' C))
        ((μ ∗ lam.restrict (Neg.neg ⁻¹' C)) ∗ Measure.dirac (-a)) ≤
      2 * ∫⁻ w, ENNReal.ofReal |(μ ((fun b ↦ w + b) '' C)).toReal -
        (μ ((fun b ↦ w + a + b) '' C)).toReal| ∂lam := by
  have hDm := measurable_measure_image_add_left μ hC
  have hDa : Measurable fun w ↦ μ ((fun b ↦ w + a + b) '' C) :=
    hDm.comp (measurable_add_const a)
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [conv_restrict_neg_apply μ lam hC hs, conv_restrict_neg_conv_dirac_apply μ lam hC a hs]
    calc ∫⁻ w in s, μ ((fun b ↦ w + b) '' C) ∂lam
        ≤ ∫⁻ w in s, (μ ((fun b ↦ w + a + b) '' C) + ENNReal.ofReal
            |(μ ((fun b ↦ w + b) '' C)).toReal - (μ ((fun b ↦ w + a + b) '' C)).toReal|) ∂lam :=
          lintegral_mono fun w ↦ by
            have h1 := ofReal_le_ofReal_add_of_abs_sub_le (le_refl
              |(μ ((fun b ↦ w + b) '' C)).toReal - (μ ((fun b ↦ w + a + b) '' C)).toReal|)
            rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
              ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      _ = _ := lintegral_add_left hDa _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  · intro s hs
    rw [conv_restrict_neg_apply μ lam hC hs, conv_restrict_neg_conv_dirac_apply μ lam hC a hs]
    calc ∫⁻ w in s, μ ((fun b ↦ w + a + b) '' C) ∂lam
        ≤ ∫⁻ w in s, (μ ((fun b ↦ w + b) '' C) + ENNReal.ofReal
            |(μ ((fun b ↦ w + b) '' C)).toReal - (μ ((fun b ↦ w + a + b) '' C)).toReal|) ∂lam :=
          lintegral_mono fun w ↦ by
            have h1 := ofReal_le_ofReal_add_of_abs_sub_le (le_of_eq (abs_sub_comm
              (μ ((fun b ↦ w + a + b) '' C)).toReal (μ ((fun b ↦ w + b) '' C)).toReal))
            rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
              ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      _ = _ := lintegral_add_left hDm _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- One-sided lower bound: for measures with densities `f, g`, `∫ (f - g)₊ ≤ ‖α - β‖`. -/
theorem lintegral_tsub_le_etvDist {X : Type*} [MeasurableSpace X] {α β lam : Measure X}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {f g : X → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hα : ∀ s, MeasurableSet s → α s = ∫⁻ w in s, f w ∂lam)
    (hβ : ∀ s, MeasurableSet s → β s = ∫⁻ w in s, g w ∂lam) :
    ∫⁻ w, (f w - g w) ∂lam ≤ etvDist α β := by
  have hS : MeasurableSet {w | g w ≤ f w} := measurableSet_le hg hf
  have h1 : ∫⁻ w, (f w - g w) ∂lam = ∫⁻ w in {w | g w ≤ f w}, (f w - g w) ∂lam := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : g w ≤ f w
    · rw [Set.indicator_of_mem (show w ∈ {w | g w ≤ f w} from hw)]
    · rw [Set.indicator_of_notMem (show w ∉ {w | g w ≤ f w} from hw),
        tsub_eq_zero_of_le (not_le.1 hw).le]
  rw [h1, lintegral_sub hg ?_ ((ae_restrict_mem hS).mono fun w hw ↦ hw), ← hα _ hS, ← hβ _ hS]
  · exact tsub_le_iff_left.2 (apply_le_add_etvDist hS)
  · rw [← hβ _ hS]
    exact measure_ne_top β _

/-- Lower bound of the distance between two measures with finite densities by the integrated
density difference. -/
theorem lintegral_ofReal_abs_sub_le_etvDist {X : Type*} [MeasurableSpace X]
    {α β lam : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β] {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfin : ∀ w, f w ≠ ∞) (hgin : ∀ w, g w ≠ ∞)
    (hα : ∀ s, MeasurableSet s → α s = ∫⁻ w in s, f w ∂lam)
    (hβ : ∀ s, MeasurableSet s → β s = ∫⁻ w in s, g w ∂lam) :
    ∫⁻ w, ENNReal.ofReal |(f w).toReal - (g w).toReal| ∂lam ≤ etvDist α β + etvDist β α := by
  calc ∫⁻ w, ENNReal.ofReal |(f w).toReal - (g w).toReal| ∂lam
      ≤ ∫⁻ w, ((f w - g w) + (g w - f w)) ∂lam := lintegral_mono fun w ↦ by
        rcases le_total (g w) (f w) with h | h
        · rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (hfin w) h)),
            ← ENNReal.toReal_sub_of_le h (hfin w),
            ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hfin w))]
          exact le_self_add
        · rw [abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono (hgin w) h)), neg_sub,
            ← ENNReal.toReal_sub_of_le h (hgin w),
            ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hgin w))]
          exact le_add_self
    _ = ∫⁻ w, (f w - g w) ∂lam + ∫⁻ w, (g w - f w) ∂lam := lintegral_add_left (hf.sub hg) _
    _ ≤ etvDist α β + etvDist β α :=
        add_le_add (lintegral_tsub_le_etvDist hf hg hα hβ) (lintegral_tsub_le_etvDist hg hf hβ hα)

/-- Translation by a sum: `A ∗ δ_(a+b) = (A ∗ δ_b) ∗ δ_a`. -/
theorem conv_dirac_add (A : Measure G) [SFinite A] (a b : G) :
    A ∗ Measure.dirac (a + b) = (A ∗ Measure.dirac b) ∗ Measure.dirac a := by
  rw [Measure.conv_dirac, Measure.conv_dirac, Measure.conv_dirac,
    Measure.map_map (measurable_add_const a) (measurable_add_const b)]
  congr 1
  funext y
  simp only [Function.comp_apply]
  abel

/-- The translations under which a uniformly finite family is asymptotically invariant are closed
under addition. -/
theorem tendsto_etvDist_conv_dirac_add {ι : Type*} {l : Filter ι} (A : ι → Measure G)
    (hA : ∀ i, IsFiniteMeasure (A i)) {a b : G}
    (ha : Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac a)) l (𝓝 0))
    (hb : Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac b)) l (𝓝 0)) :
    Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac (a + b))) l (𝓝 0) := by
  have h2 := ha.add (ENNReal.Tendsto.const_mul hb (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
  rw [mul_zero, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun i ↦ ?_
  have := hA i
  rw [conv_dirac_add]
  calc etvDist (A i) ((A i ∗ Measure.dirac b) ∗ Measure.dirac a)
      ≤ etvDist (A i) (A i ∗ Measure.dirac a) +
          etvDist (A i ∗ Measure.dirac a) ((A i ∗ Measure.dirac b) ∗ Measure.dirac a) :=
        etvDist_triangle _ _ _
    _ ≤ etvDist (A i) (A i ∗ Measure.dirac a) + 2 * etvDist (A i) (A i ∗ Measure.dirac b) := by
        gcongr
        exact etvDist_conv_dirac_conv_dirac_le _ _ a

/-- The translations under which a uniformly finite family is asymptotically invariant are closed
under negation. -/
theorem tendsto_etvDist_conv_dirac_neg {ι : Type*} {l : Filter ι} (A : ι → Measure G)
    (hA : ∀ i, IsFiniteMeasure (A i)) {a : G}
    (ha : Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac a)) l (𝓝 0)) :
    Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac (-a))) l (𝓝 0) := by
  have h2 := ENNReal.Tendsto.const_mul ha (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun i ↦ ?_
  have := hA i
  have hid : (A i ∗ Measure.dirac a) ∗ Measure.dirac (-a) = A i := by
    rw [← conv_dirac_add, neg_add_cancel, Measure.conv_dirac]
    simp
  calc etvDist (A i) (A i ∗ Measure.dirac (-a))
      = etvDist ((A i ∗ Measure.dirac a) ∗ Measure.dirac (-a)) (A i ∗ Measure.dirac (-a)) := by
        rw [hid]
    _ ≤ 2 * etvDist (A i ∗ Measure.dirac a) (A i) := etvDist_conv_dirac_conv_dirac_le _ _ _
    _ = 2 * etvDist (A i) (A i ∗ Measure.dirac a) := by rw [etvDist_comm]

/-- Natural multiples of an invariance translation are invariance translations. -/
theorem tendsto_etvDist_conv_dirac_nsmul {ι : Type*} {l : Filter ι} (A : ι → Measure G)
    (hA : ∀ i, IsFiniteMeasure (A i)) {a : G}
    (ha : Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac a)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i ↦ etvDist (A i) (A i ∗ Measure.dirac (k • a))) l (𝓝 0) := by
  induction k with
  | zero =>
    have : ∀ i, etvDist (A i) (A i ∗ Measure.dirac ((0 : ℕ) • a)) = 0 := fun i ↦ by
      have := hA i
      rw [zero_smul, Measure.conv_dirac]
      simp
    simp only [this]
    exact tendsto_const_nhds
  | succ k ih =>
    rw [succ_nsmul]
    exact tendsto_etvDist_conv_dirac_add A hA ih ha

end WeakInvariance

section WeakInvariance'

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Smoothing by a normalized kernel `c • V` and then by `ν` keeps asymptotic invariance under a
translation, with an explicit constant. -/
theorem etvDist_conv_smul_conv_le (μ V ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure V]
    [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ∞) (x : G) :
    etvDist (μ ∗ ((c • V) ∗ ν)) ((μ ∗ ((c • V) ∗ ν)) ∗ Measure.dirac x) ≤
      2 * (ν univ * (2 * (2 * (c * etvDist (μ ∗ V) ((μ ∗ V) ∗ Measure.dirac x))))) := by
  have : IsFiniteMeasure (c • V) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (c • (μ ∗ V)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (c • ((μ ∗ V) ∗ Measure.dirac x)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have e1 : μ ∗ ((c • V) ∗ ν) = ν ∗ (c • (μ ∗ V)) := by
    rw [← Measure.conv_assoc, conv_smul_right_eq, Measure.conv_comm]
  have e2 : (μ ∗ ((c • V) ∗ ν)) ∗ Measure.dirac x = ν ∗ (c • ((μ ∗ V) ∗ Measure.dirac x)) := by
    rw [e1, Measure.conv_assoc, conv_smul_left_eq]
  rw [e2, e1]
  calc etvDist (ν ∗ (c • (μ ∗ V))) (ν ∗ (c • ((μ ∗ V) ∗ Measure.dirac x)))
      ≤ 2 * (ν univ * (2 * etvDist (c • (μ ∗ V)) (c • ((μ ∗ V) ∗ Measure.dirac x)))) :=
        etvDist_conv_conv_le _ _ _
    _ ≤ _ := by gcongr; exact etvDist_smul_le _ _ hc

end WeakInvariance'

end Kallenberg.Internal.Measure
