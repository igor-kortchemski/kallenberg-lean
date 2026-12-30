/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictablePaths
public import Kallenberg.Semimartingales.SemimartingaleIntegral

/-! # Stochastic integrators and predictable transformations helpers: the image of the process of a random measure

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableImages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-- [kallenberg2021], before Theorem 27.16: if `X_t = ξ (0, t]` for a random measure `ξ` on
`(0, ∞)`, then `(X ∘ V⁻¹)_t = (ξ ∘ V⁻¹) [0, t]`, the distribution function of the image of `ξ` under
`V`. The image of `ξ` is assumed to be finite on the intervals `[0, t]`. -/
theorem isTerminalPredictableIntegral_massProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ)) {V : ℝ≥0 → Ω → ℝ≥0}
    (hV : IsStronglyPredictable 𝓕 V) (hfin : ∀ᵐ ω ∂P, ∀ t, (ξ ω).map (fun s ↦ V s ω) (Set.Iic t) < ∞) (t : ℝ≥0) :
    IsTerminalPredictableIntegral 𝓕 P (massProcess ξ) (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V s ω))
      fun ω ↦ ((ξ ω).map (fun s ↦ V s ω) (Set.Iic t)).toReal := by
  let X : ℝ≥0 → Ω → ℝ := massProcess ξ
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V s ω)
  let J : ℝ≥0 → Ω → ℝ := finiteVariationIntegral U X
  -- `X` is an increasing process whose path measure is `ξ`
  have hX := (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).2 ξ hξ hadapted
  have hXinc : IsIncreasingProcess 𝓕 X := hX.1
  have hXpath : ∀ ω, pathMeasure (fun s ↦ X s ω) = ξ ω := hX.2
  -- `U` is strongly predictable and bounded by `1`, hence locally bounded and predictable
  have hUstrong : IsStronglyPredictable 𝓕 U := by
    have hg : Measurable fun v : ℝ≥0 ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) v :=
      measurable_const.indicator measurableSet_Iic
    exact (hg.comp hV.measurable).stronglyMeasurable
  have hUlb : IsLocallyBoundedPredictable 𝓕 P U :=
    Kallenberg.Internal.Semimartingales.isLocallyBoundedPredictable_of_bound (K := 1)
      ⟨U, hUstrong, Indistinguishable.refl P U⟩ fun s ω ↦ by
        by_cases h : V s ω ≤ t
        · simp [U, h]
        · simp [U, h]
  -- the Stieltjes integral of `U` with respect to `X` is the predictable integral
  have hXcad : ∀ ω, IsCadlag fun s ↦ X s ω := fun ω ↦
    Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hXinc.mono ω) (hXinc.isRightContinuous ω)
  have hXvar : HasLocallyFiniteVariation P X :=
    Eventually.of_forall fun ω ↦
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hXinc.mono ω)
  have hJint : IsPredictableIntegral 𝓕 P X U J :=
    ((Kallenberg.isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hUlb).2 X J
      hXinc.adapted (Eventually.of_forall hXcad) hXvar).2 (Indistinguishable.refl P J)
  refine ⟨J, hJint, ?_⟩
  filter_upwards [hfin] with ω hfinω
  -- measurability of the time section of `V`
  have hVmeas : Measurable fun s : ℝ≥0 ↦ V s ω := measurable_path_of_isStronglyPredictable hV ω
  let B : Set ℝ≥0 := {r : ℝ≥0 | V r ω ≤ t}
  have hBmeas : MeasurableSet B := hVmeas measurableSet_Iic
  -- identification of the value of `J` as the mass of `(0, s] ∩ B`
  have hJ_eq : ∀ s : ℝ≥0, J s ω = (ξ ω (Set.Ioc 0 s ∩ B)).toReal := by
    intro s
    have hXmono : Monotone fun r ↦ X r ω := hXinc.mono ω
    have hXrc : IsRightContinuous fun r ↦ X r ω := hXinc.isRightContinuous ω
    have hXvarω : LocallyBoundedVariationOn (fun r ↦ X r ω) Set.univ :=
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hXmono
    have hpi : J s ω = ∫ r in Set.Ioc 0 s, U r ω ∂(ξ ω) := by
      change pathIntegral (fun r ↦ U r ω) (fun r ↦ X r ω) s = _
      rw [((Kallenberg.Internal.StochasticCalculus.pathIntegral_spec hXvarω hXrc)).2.2.2 hXmono |>.2 (fun r ↦ U r ω) s,
        hXpath ω]
    rw [hpi]
    have hUind : (fun r : ℝ≥0 ↦ U r ω) = B.indicator (fun _ ↦ (1 : ℝ)) := by
      funext r
      by_cases hr : V r ω ≤ t <;> simp [U, B, hr]
    rw [hUind, setIntegral_indicator hBmeas, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  -- the limit of the masses of `(0, s] ∩ B`
  have hAmono : Monotone fun s : ℝ≥0 ↦ Set.Ioc 0 s ∩ B := fun s s' hss' ↦
    Set.inter_subset_inter_left B (Set.Ioc_subset_Ioc_right hss')
  have hUnion : (⋃ s : ℝ≥0, Set.Ioc 0 s ∩ B) = Set.Ioi 0 ∩ B := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨s, ⟨h0, _⟩, hB⟩
      exact ⟨h0, hB⟩
    · rintro ⟨h0, hB⟩
      exact ⟨r, ⟨h0, le_rfl⟩, hB⟩
  have htend_enn : Tendsto (fun s : ℝ≥0 ↦ ξ ω (Set.Ioc 0 s ∩ B)) atTop (𝓝 (ξ ω (Set.Ioi 0 ∩ B))) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ ω) hAmono
    simpa only [Function.comp_def, hUnion] using h
  have hmap : (ξ ω).map (fun s ↦ V s ω) (Set.Iic t) = ξ ω B :=
    Measure.map_apply hVmeas measurableSet_Iic
  have hB_eq : ξ ω B = ξ ω (Set.Ioi 0 ∩ B) := by
    have hset : B \ {0} = Set.Ioi 0 ∩ B := by
      ext r
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ ⟨pos_iff_ne_zero.2 h.2, h.1⟩, fun h ↦ ⟨h.2, h.1.ne'⟩⟩
    have h0 : ξ ω (B ∩ {0}) = 0 :=
      measure_mono_null Set.inter_subset_right (hξ.measure_zero ω)
    rw [← hset]
    exact (measure_sdiff_null' h0).symm
  have hne : ξ ω (Set.Ioi 0 ∩ B) ≠ ∞ := by
    rw [← hB_eq, ← hmap]
    exact hfinω t |>.ne
  have htend_real : Tendsto (fun s : ℝ≥0 ↦ (ξ ω (Set.Ioc 0 s ∩ B)).toReal) atTop
      (𝓝 ((ξ ω (Set.Ioi 0 ∩ B)).toReal)) :=
    (ENNReal.tendsto_toReal hne).comp htend_enn
  have hcongr : (fun s : ℝ≥0 ↦ J s ω) = fun s ↦ (ξ ω (Set.Ioc 0 s ∩ B)).toReal :=
    funext hJ_eq
  rw [hcongr, hmap.trans hB_eq]
  exact htend_real

end Kallenberg.Internal.StochasticIntegrators
