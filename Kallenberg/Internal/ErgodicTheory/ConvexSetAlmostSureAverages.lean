/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.Internal.ErgodicTheory.SamplingUnitCube
public import Kallenberg.Internal.ErgodicTheory.WienerNonnegativeConvergence
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
public import Kallenberg.Internal.ErgodicTheory.ConvexSetParallelGeometry
public import Kallenberg.Internal.Measure.AsymptoticInvariance
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-! # Auxiliary results: Almost sure convergence of the averages on convex sets

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SampleAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Integrals of translated cube sections -/

/-- For every center, the translated cube `{s | x - s ∈ [0, 1)^d}` has volume `1`. -/
private lemma volume_preimage_sub_mem_euclideanCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    volume {s : EuclideanSpace ℝ (Fin d) | x - s ∈ Kallenberg.euclideanCube (d := d) 1} = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hpres : MeasurePreserving (fun s : E ↦ x - s) volume volume := by
    have hcomp : MeasurePreserving ((fun s : E ↦ s + x) ∘ (fun s : E ↦ -s)) volume volume :=
      (measurePreserving_add_right (volume : Measure E) x).comp
        (Measure.measurePreserving_neg (volume : Measure E))
    have hfun : ((fun s : E ↦ s + x) ∘ (fun s : E ↦ -s)) = fun s : E ↦ x - s := by
      funext s
      simp [sub_eq_add_neg, add_comm]
    rwa [hfun] at hcomp
  have hvol : volume ((fun s : E ↦ x - s) ⁻¹' C) = 1 := by
    rw [hpres.measure_preimage hCmeas.nullMeasurableSet]
    exact volume_euclideanCube_one d
  change volume ((fun s : E ↦ x - s) ⁻¹' C) = 1
  exact hvol

/-- If `B` is measurable and `s` lies in the inner parallel set of `B`, then each point of the
translated unit cube `s + C` lies in `B`. -/
private lemma mem_of_mem_innerParallel_sub_mem_euclideanCube {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {s x : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ innerParallel ((d : ℝ) + 1) B)
    (hx : x - s ∈ Kallenberg.euclideanCube 1) : x ∈ B := by
  have hball : Metric.ball s ((d : ℝ) + 1) ⊆ B := (mem_innerParallel).1 hs
  have hdist : dist x s < (d : ℝ) + 1 := by
    rw [dist_eq_norm]
    exact norm_lt_of_mem_euclideanCube_one hx
  exact hball (Metric.mem_ball.2 hdist)

/-- If `x` lies in `B` and `x - s` lies in the unit cube, then `s` lies in the outer parallel
set of `B`. -/
private lemma mem_outerParallel_of_mem_sub_mem_euclideanCube {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {s x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B) (hs : x - s ∈ Kallenberg.euclideanCube 1) :
    s ∈ outerParallel ((d : ℝ) + 1) B := by
  rw [mem_outerParallel]
  refine ⟨x, hx, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_lt_of_mem_euclideanCube_one hs

/-- Tonelli's theorem for the mass `μ {x | x - s ∈ C}` integrated over a measurable set of
translations: it equals the integral over `μ` of the volume of the corresponding sections. -/
private theorem lintegral_translate_apply_eq_lintegral_volume_sections {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsBoundedlyFinite]
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    (∫⁻ s in D, μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) =
      ∫⁻ x, volume (D ∩ {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1}) ∂μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let F : E → E → ℝ≥0∞ := fun s x ↦ ({x : E | x - s ∈ C}).indicator 1 x
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hrel : MeasurableSet {p : E × E | p.2 - p.1 ∈ C} :=
    hCmeas.preimage (measurable_snd.sub measurable_fst)
  have hFmeas : Measurable (Function.uncurry F) := by
    have hEq : Function.uncurry F =
        ({p : E × E | p.2 - p.1 ∈ C}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p.2 - p.1 ∈ C <;> simp [Function.uncurry, F, hp]
    rw [hEq]
    exact measurable_const.indicator hrel
  have hinner (s : E) : ∫⁻ x, F s x ∂μ = μ {x | x - s ∈ C} := by
    have hmeas_s : MeasurableSet {x : E | x - s ∈ C} :=
      hCmeas.preimage (measurable_id.sub measurable_const)
    simpa [F] using lintegral_indicator_one (μ := μ) hmeas_s
  have hinnerR (x : E) :
      ∫⁻ s, F s x ∂(volume.restrict D) = volume (D ∩ {s | x - s ∈ C}) := by
    have hmeas_x : MeasurableSet {s : E | x - s ∈ C} :=
      hCmeas.preimage (measurable_const.sub measurable_id)
    have hfun : (fun s : E ↦ F s x) = ({s : E | x - s ∈ C}).indicator 1 := by
      funext s
      by_cases hs : x - s ∈ C <;> simp [F, hs]
    rw [hfun, lintegral_indicator_one (μ := volume.restrict D) hmeas_x,
      Measure.restrict_apply hmeas_x, Set.inter_comm]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict D) (ν := μ)
    (f := F) hFmeas.aemeasurable
  calc
    (∫⁻ s in D, μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume)
        = ∫⁻ s, ∫⁻ x, F s x ∂μ ∂(volume.restrict D) := by
          refine lintegral_congr fun s ↦ ?_
          exact (hinner s).symm
    _ = ∫⁻ x, ∫⁻ s, F s x ∂(volume.restrict D) ∂μ := hswap
    _ = ∫⁻ x, volume (D ∩ {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1}) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simpa only [C] using hinnerR x

/-- Used for [kallenberg2021], Theorem 30.10: the mass of a measurable set `B` is at least the
integral, over the points `s` of its inner parallel set, of the mass of the translated unit cube
`s + [0, 1)^d`. -/
theorem lintegral_innerParallel_translate_apply_le_measure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsBoundedlyFinite]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (∫⁻ s in innerParallel ((d : ℝ) + 1) B,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) ≤ μ B := by
  let a : ℝ := (d : ℝ) + 1
  rw [lintegral_translate_apply_eq_lintegral_volume_sections μ]
  calc
    (∫⁻ x, volume (innerParallel a B ∩ {s | x - s ∈ Kallenberg.euclideanCube 1}) ∂μ)
        ≤ ∫⁻ x, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxB : x ∈ B
          · rw [Set.indicator_of_mem hxB]
            calc volume (innerParallel a B ∩ {s | x - s ∈ Kallenberg.euclideanCube 1})
                ≤ volume {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1} :=
                  measure_mono Set.inter_subset_right
              _ = 1 := volume_preimage_sub_mem_euclideanCube x
          · rw [Set.indicator_of_notMem hxB]
            have hempty : innerParallel a B ∩
                {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1} = ∅ := by
              refine Set.eq_empty_iff_forall_notMem.2 fun s hs ↦ ?_
              exact hxB (mem_of_mem_innerParallel_sub_mem_euclideanCube hs.1 hs.2)
            rw [hempty, measure_empty]
    _ = μ B := by rw [lintegral_indicator_one hB]

/-- Used for [kallenberg2021], Theorem 30.10: the mass of a measurable set `B` is at most the
integral, over the points `s` of its outer parallel set, of the mass of the translated unit cube
`s + [0, 1)^d`. -/
theorem measure_le_lintegral_outerParallel_translate_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsBoundedlyFinite]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    μ B ≤ (∫⁻ s in outerParallel ((d : ℝ) + 1) B,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) := by
  let a : ℝ := (d : ℝ) + 1
  rw [lintegral_translate_apply_eq_lintegral_volume_sections μ]
  calc
    μ B = ∫⁻ x, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x ∂μ :=
      (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ x, volume (outerParallel a B ∩
        {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1}) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxB : x ∈ B
          · rw [Set.indicator_of_mem hxB]
            have hsub : {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1} ⊆
                outerParallel a B ∩ {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1} := by
              intro s hs
              exact ⟨mem_outerParallel_of_mem_sub_mem_euclideanCube hxB hs, hs⟩
            calc (1 : ℝ≥0∞)
                = volume {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1} :=
                  (volume_preimage_sub_mem_euclideanCube x).symm
              _ ≤ volume (outerParallel a B ∩
                    {s | x - s ∈ Kallenberg.euclideanCube (d := d) 1}) :=
                  measure_mono hsub
          · rw [Set.indicator_of_notMem hxB]
            exact zero_le

/-- If the normalized cube-section averages over inner and outer parallel sets both tend to the
same extended nonnegative limit, then the normalized masses of the original sets have that limit
as well. -/
private theorem tendsto_div_volume_of_sandwich {d : ℕ}
    {B Bi Bo : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsBoundedlyFinite] {S : ℝ≥0∞}
    (hBi : IsConvexAveragingSequence Bi) (hBo : IsConvexAveragingSequence Bo)
    (hBi_ratio : Tendsto (fun n ↦ volume (Bi n) / volume (B n)) atTop (𝓝 1))
    (hBo_ratio : Tendsto (fun n ↦ volume (Bo n) / volume (B n)) atTop (𝓝 1))
    (hlower : ∀ n, (∫⁻ s in Bi n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) ≤ μ (B n))
    (hupper : ∀ n, μ (B n) ≤ (∫⁻ s in Bo n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume))
    (hlim_i : Tendsto (fun n ↦ (volume (Bi n))⁻¹ * ∫⁻ s in Bi n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) atTop (𝓝 S))
    (hlim_o : Tendsto (fun n ↦ (volume (Bo n))⁻¹ * ∫⁻ s in Bo n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) atTop (𝓝 S)) :
    Tendsto (fun n ↦ μ (B n) / volume (B n)) atTop (𝓝 S) := by
  let Ai : ℕ → ℝ≥0∞ := fun n ↦ (volume (Bi n))⁻¹ * ∫⁻ s in Bi n,
    μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume
  let Ao : ℕ → ℝ≥0∞ := fun n ↦ (volume (Bo n))⁻¹ * ∫⁻ s in Bo n,
    μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume
  have hAi : Tendsto Ai atTop (𝓝 S) := hlim_i
  have hAo : Tendsto Ao atTop (𝓝 S) := hlim_o
  have hprod_i : Tendsto (fun n ↦ (volume (Bi n) / volume (B n)) * Ai n)
      atTop (𝓝 S) := by
    simpa using (ENNReal.Tendsto.mul hBi_ratio (by simp) hAi (by simp))
  have hprod_o : Tendsto (fun n ↦ (volume (Bo n) / volume (B n)) * Ao n)
      atTop (𝓝 S) := by
    simpa using (ENNReal.Tendsto.mul hBo_ratio (by simp) hAo (by simp))
  have hBi_top : ∀ n, volume (Bi n) ≠ ∞ := fun n ↦
    (isConvexAveragingSequence_volume_lt_top hBi n).ne
  have hBo_top : ∀ n, volume (Bo n) ≠ ∞ := fun n ↦
    (isConvexAveragingSequence_volume_lt_top hBo n).ne
  have hge : ∀ᶠ n in atTop,
      (volume (Bi n) / volume (B n)) * Ai n ≤ μ (B n) / volume (B n) := by
    filter_upwards [isConvexAveragingSequence_eventually_volume_pos hBi] with n hpos
    have hne : volume (Bi n) ≠ 0 := hpos.ne'
    have heq : (volume (Bi n) / volume (B n)) * Ai n =
        (∫⁻ s in Bi n, μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) /
          volume (B n) := by
      dsimp [Ai]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      let I : ℝ≥0∞ := ∫⁻ s in Bi n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume
      calc
        (volume (B n))⁻¹ * volume (Bi n) * ((volume (Bi n))⁻¹ * I)
            = (volume (B n))⁻¹ * (volume (Bi n) * (volume (Bi n))⁻¹) * I := by
              ac_rfl
        _ = (volume (B n))⁻¹ * 1 * I := by rw [ENNReal.mul_inv_cancel hne (hBi_top n)]
        _ = (volume (B n))⁻¹ * I := by simp
    rw [heq]
    exact ENNReal.div_le_div_right (hlower n) (volume (B n))
  have hle : ∀ᶠ n in atTop,
      μ (B n) / volume (B n) ≤ (volume (Bo n) / volume (B n)) * Ao n := by
    filter_upwards [isConvexAveragingSequence_eventually_volume_pos hBo] with n hpos
    have hne : volume (Bo n) ≠ 0 := hpos.ne'
    have heq : (volume (Bo n) / volume (B n)) * Ao n =
        (∫⁻ s in Bo n, μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume) /
          volume (B n) := by
      dsimp [Ao]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      let I : ℝ≥0∞ := ∫⁻ s in Bo n,
        μ {x | x - s ∈ Kallenberg.euclideanCube 1} ∂volume
      calc
        (volume (B n))⁻¹ * volume (Bo n) * ((volume (Bo n))⁻¹ * I)
            = (volume (B n))⁻¹ * (volume (Bo n) * (volume (Bo n))⁻¹) * I := by
              ac_rfl
        _ = (volume (B n))⁻¹ * 1 * I := by rw [ENNReal.mul_inv_cancel hne (hBo_top n)]
        _ = (volume (B n))⁻¹ * I := by simp
    rw [heq]
    exact ENNReal.div_le_div_right (hupper n) (volume (B n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_i hprod_o hge hle

/-- [kallenberg2021], Theorem 30.10 (Nguyen and Zessin), almost sure convergence: for a stationary
random measure `ξ` on `ℝ^d`, the averages `ξ B_n / λ^d B_n` over an increasing sequence of bounded,
convex Borel sets `B_n` whose inner radius tends to infinity converge almost surely to the sample
intensity of `ξ`. No moment is assumed, and the limit may be infinite. -/
theorem ae_tendsto_div_volume_sampleIntensity
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ ω (B n) / volume (B n)) atTop (𝓝 (sampleIntensity ξ P ω)) := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := Kallenberg.euclideanCube 1
  let a : ℝ := (d : ℝ) + 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  let Bi : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ innerParallel a (B n)
  let Bo : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ outerParallel a (B n)
  have hBi : IsConvexAveragingSequence Bi := by
    simpa only [Bi, a] using isConvexAveragingSequence_innerParallel (d := d) ha hB
  have hBo : IsConvexAveragingSequence Bo := by
    simpa only [Bo, a] using isConvexAveragingSequence_outerParallel (d := d) ha hB
  let ξ' : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (ξ ω).boundedlyFiniteVersion
  let f : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun μ ↦ (μ : Measure (EuclideanSpace ℝ (Fin d))) C
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hf : Measurable f :=
    (Measure.measurable_coe hCmeas).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val (S := EuclideanSpace ℝ (Fin d))).measurable
  have hξ'm : Measurable ξ' := by
    simpa only [ξ'] using measurable_boundedlyFiniteVersion_comp hξ.measurable
  have hT : IsMeasurableFlow (boundedlyFiniteTranslate (d := d)) :=
    isMeasurableFlow_boundedlyFiniteTranslate
  have hTξ : ∀ s, MeasurePreserving (boundedlyFiniteTranslate (d := d) s)
      (P.map ξ') (P.map ξ') := by
    intro s
    simpa only [ξ'] using measurePreserving_boundedlyFiniteTranslate hξ s
  have hfT : ∀ (s : EuclideanSpace ℝ (Fin d))
      (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      f (boundedlyFiniteTranslate s μ) =
        (μ : Measure (EuclideanSpace ℝ (Fin d))) {x | x - s ∈ C} := by
    intro s μ
    simpa only [f] using boundedlyFiniteTranslate_apply s μ hCmeas
  have hbi0 := ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants
    (P := P) (ξ := ξ') (T := boundedlyFiniteTranslate (d := d)) (B := Bi)
    hξ'm hT hTξ hBi (f := f) hf
  have hbo0 := ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants
    (P := P) (ξ := ξ') (T := boundedlyFiniteTranslate (d := d)) (B := Bo)
    hξ'm hT hTξ hBo (f := f) hf
  have hcond : (fun ω ↦ P⁻[fun ω ↦ f (ξ' ω) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap ξ'] ω)
      =ᵐ[P] sampleIntensity ξ P := by
    filter_upwards [sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion hξ] with ω hω
    simpa only [f, ξ', C] using hω.symm
  have hbi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (Bi n))⁻¹ * ∫⁻ s in Bi n,
        ((ξ' ω : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) {x | x - s ∈ C}) atTop
      (𝓝 (sampleIntensity ξ P ω)) := by
    filter_upwards [hbi0, hcond] with ω hlim hc
    simp_rw [hfT] at hlim
    simpa [hc] using hlim
  have hbo : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (Bo n))⁻¹ * ∫⁻ s in Bo n,
        ((ξ' ω : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) {x | x - s ∈ C}) atTop
      (𝓝 (sampleIntensity ξ P ω)) := by
    filter_upwards [hbo0, hcond] with ω hlim hc
    simp_rw [hfT] at hlim
    simpa [hc] using hlim
  filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ, hbi, hbo] with ω hμω hlim_i hlim_o
  have hpoint : Tendsto (fun n ↦
      ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) (B n) /
        volume (B n)) atTop (𝓝 (sampleIntensity ξ P ω)) := by
    refine tendsto_div_volume_of_sandwich (B := B) (Bi := Bi) (Bo := Bo)
      (μ := ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))))
      hBi hBo ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [Bi, a] using tendsto_volume_innerParallel_div_volume (d := d) ha hB
    · simpa only [Bo, a] using tendsto_volume_outerParallel_div_volume (d := d) ha hB
    · intro n
      exact lintegral_innerParallel_translate_apply_le_measure
        (μ := ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))))
        (hB.measurableSet n)
    · intro n
      exact measure_le_lintegral_outerParallel_translate_apply
        (μ := ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))))
        (hB.measurableSet n)
    · simpa only [ξ', Bi, C] using hlim_i
    · simpa only [ξ', Bo, C] using hlim_o
  simpa [hμω] using hpoint

/-- If `Ψ` maps boundedly finite measures to measures, is dominated by the identity, and commutes
with translations, then its composition with the boundedly finite version of a stationary random
measure is again a stationary random measure. -/
theorem isStationaryRandomMeasure_comp_boundedlyFiniteVersion
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P)
    {Ψ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →
      Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ_meas : Measurable Ψ)
    (hΨ_le : ∀ μ, Ψ μ ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))))
    (hΨ_eq : ∀ (s : EuclideanSpace ℝ (Fin d))
      (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      Ψ (boundedlyFiniteTranslate s μ) = (Ψ μ).translate (-s)) :
    IsStationaryRandomMeasure (fun ω ↦ Ψ ((ξ ω).boundedlyFiniteVersion)) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let ξ' : Ω → BoundedlyFiniteMeasure E := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  let Ψξ' : Ω → Measure E := fun ω ↦ Ψ (ξ' ω)
  have hξ'm : Measurable ξ' := by
    simpa only [ξ'] using measurable_boundedlyFiniteVersion_comp hξ.measurable
  have hΨξ'm : Measurable Ψξ' := hΨ_meas.comp hξ'm
  have hbf : ∀ ω, (Ψξ' ω).IsBoundedlyFinite := by
    intro ω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    have hμ : (ξ' ω : Measure E).IsBoundedlyFinite := inferInstance
    exact lt_of_le_of_lt (Measure.le_iff.1 (hΨ_le (ξ' ω)) B hB) (hμ.measure_lt_top_of_isBounded hBb)
  refine ⟨⟨hΨξ'm, Eventually.of_forall hbf⟩, fun s ↦ ?_⟩
  · have hleft_m : Measurable fun ω ↦ (Ψξ' ω).translate s :=
      (measurable_translate s).comp hΨξ'm
    refine IdentDistrib.mk hleft_m.aemeasurable hΨξ'm.aemeasurable ?_
    have hMP := measurePreserving_boundedlyFiniteTranslate hξ (-s)
    have hTmeas : Measurable (boundedlyFiniteTranslate (d := d) (-s)) := hMP.measurable
    have hfun : (fun ω ↦ (Ψξ' ω).translate s) =
        fun ω ↦ Ψ (boundedlyFiniteTranslate (d := d) (-s) (ξ' ω)) := by
      funext ω
      change (Ψ (ξ' ω)).translate s = Ψ (boundedlyFiniteTranslate (d := d) (-s) (ξ' ω))
      rw [hΨ_eq (-s) (ξ' ω), neg_neg]
    have hTmap : P.map (fun ω ↦ boundedlyFiniteTranslate (d := d) (-s) (ξ' ω)) = P.map ξ' := by
      calc
        P.map (fun ω ↦ boundedlyFiniteTranslate (d := d) (-s) (ξ' ω))
            = (P.map ξ').map (boundedlyFiniteTranslate (d := d) (-s)) :=
              (Measure.map_map hTmeas hξ'm).symm
        _ = P.map ξ' := by
              simpa only [ξ'] using hMP.map_eq
    calc
      P.map (fun ω ↦ (Ψξ' ω).translate s)
          = P.map (fun ω ↦ Ψ (boundedlyFiniteTranslate (d := d) (-s) (ξ' ω))) :=
              Measure.map_congr (Eventually.of_forall fun ω ↦ congrFun hfun ω)
      _ = Measure.map Ψ (P.map (fun ω ↦ boundedlyFiniteTranslate (d := d) (-s) (ξ' ω))) :=
            (Measure.map_map hΨ_meas (hTmeas.comp hξ'm)).symm
      _ = Measure.map Ψ (P.map ξ') := by rw [hTmap]
      _ = P.map (fun ω ↦ Ψ (ξ' ω)) := Measure.map_map hΨ_meas hξ'm

/-- If `Ψ` maps boundedly finite measures to measures, is dominated by the identity, and commutes
with translations, then the sample intensity of the stationary random measure `Ψ ∘ ξ'` is, almost
surely, the conditional expectation of the mass of the unit cube under `Ψ ∘ ξ'` given the invariant
σ-field of the original random measure `ξ`. -/
theorem sampleIntensity_comp_boundedlyFiniteVersion_ae_eq_condLExp
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P)
    {Ψ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →
      Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ_meas : Measurable Ψ)
    (hΨ_le : ∀ μ, Ψ μ ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))))
    (hΨ_eq : ∀ (s : EuclideanSpace ℝ (Fin d))
      (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      Ψ (boundedlyFiniteTranslate s μ) = (Ψ μ).translate (-s)) :
    sampleIntensity (fun ω ↦ Ψ ((ξ ω).boundedlyFiniteVersion)) P =ᵐ[P]
      P⁻[fun ω ↦ Ψ ((ξ ω).boundedlyFiniteVersion) (Kallenberg.euclideanCube 1) |
        (MeasurableSpace.jointInvariants
          (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let B : ℕ → Set E := fun n ↦ Metric.ball (0 : E) n
  let ξ' : Ω → BoundedlyFiniteMeasure E := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  let Ψξ' : Ω → Measure E := fun ω ↦ Ψ (ξ' ω)
  let f1 : BoundedlyFiniteMeasure E → ℝ≥0∞ := fun μ ↦ Ψ μ C
  let f2 : BoundedlyFiniteMeasure E → ℝ≥0∞ := fun μ ↦ (μ : Measure E) C
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hξ'm : Measurable ξ' := by
    simpa only [ξ'] using measurable_boundedlyFiniteVersion_comp hξ.measurable
  have hΨξ'm : Measurable Ψξ' := hΨ_meas.comp hξ'm
  have hbf : ∀ ω, (Ψξ' ω).IsBoundedlyFinite := by
    intro ω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    have hμ : (ξ' ω : Measure E).IsBoundedlyFinite := inferInstance
    exact lt_of_le_of_lt (Measure.le_iff.1 (hΨ_le (ξ' ω)) B hB) (hμ.measure_lt_top_of_isBounded hBb)
  let η : Ω → BoundedlyFiniteMeasure E := fun ω ↦ ⟨Ψξ' ω, hbf ω⟩
  have hηm : Measurable η := hΨξ'm.subtype_mk
  have hPsiStat : IsStationaryRandomMeasure Ψξ' P :=
    isStationaryRandomMeasure_comp_boundedlyFiniteVersion hξ hΨ_meas hΨ_le hΨ_eq
  have hverPsi : (fun ω ↦ ((Ψξ' ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E)) = η := by
    funext ω
    exact Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk (hbf ω)
  have hMPη : ∀ s, MeasurePreserving (boundedlyFiniteTranslate (d := d) s)
      (P.map η) (P.map η) := by
    intro s
    have h := measurePreserving_boundedlyFiniteTranslate hPsiStat s
    simpa only [hverPsi] using h
  have hMPξ : ∀ s, MeasurePreserving (boundedlyFiniteTranslate (d := d) s)
      (P.map ξ') (P.map ξ') := by
    intro s
    simpa only [ξ'] using measurePreserving_boundedlyFiniteTranslate hξ s
  have hf1 : Measurable f1 := (Measure.measurable_coe hCmeas).comp hΨ_meas
  have hf2 : Measurable f2 := (Measure.measurable_coe hCmeas).comp
    (BoundedlyFiniteMeasure.measurableEmbedding_val (S := E)).measurable
  have hBball : IsConvexAveragingSequence B := by
    simpa only [B] using isConvexAveragingSequence_ball (d := d)
  have hlim1 := ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants
    (P := P) (ξ := ξ') (T := boundedlyFiniteTranslate (d := d)) (B := B)
    hξ'm isMeasurableFlow_boundedlyFiniteTranslate hMPξ hBball (f := f1) hf1
  have hlim2 := ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants
    (P := P) (ξ := η) (T := boundedlyFiniteTranslate (d := d)) (B := B)
    hηm isMeasurableFlow_boundedlyFiniteTranslate hMPη hBball (f := f2) hf2
  have havg : ∀ (ω : Ω) (n : ℕ),
      (∫⁻ s in B n, f1 (boundedlyFiniteTranslate (d := d) s (ξ' ω))) =
        ∫⁻ s in B n, f2 (boundedlyFiniteTranslate (d := d) s (η ω)) := by
    intro ω n
    refine lintegral_congr fun s ↦ ?_
    dsimp [f1, f2]
    rw [hΨ_eq s (ξ' ω), coe_boundedlyFiniteTranslate]
    rfl
  have hlimits_eq : (fun ω ↦
      P⁻[fun ω ↦ f1 (ξ' ω) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap ξ'] ω)
      =ᵐ[P] fun ω ↦
      P⁻[fun ω ↦ f2 (η ω) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap η] ω := by
    filter_upwards [hlim1, hlim2] with ω h1 h2
    have h2' : Tendsto (fun n ↦ (volume (B n))⁻¹ *
        ∫⁻ s in B n, f1 (boundedlyFiniteTranslate (d := d) s (ξ' ω))) atTop
        (𝓝 (P⁻[fun ω ↦ f2 (η ω) |
          (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap η] ω)) := by
      refine h2.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [havg ω n]
    exact tendsto_nhds_unique h1 h2'
  have hsample_eta : sampleIntensity Ψξ' P =ᵐ[P]
      fun ω ↦ P⁻[fun ω ↦ f2 (η ω) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap η] ω := by
    have h0 := sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion hPsiStat
    have hverE : (fun ω ↦ ((Ψξ' ω).boundedlyFiniteVersion : Measure E)) =
        fun ω ↦ (η ω : Measure E) := by
      funext ω
      exact congrArg (fun μ : BoundedlyFiniteMeasure E ↦ (μ : Measure E)) (congrFun hverPsi ω)
    have hinner : (fun ω ↦ ((Ψξ' ω).boundedlyFiniteVersion : Measure E) C) =
        fun ω ↦ f2 (η ω) := by
      funext ω
      rw [congrFun hverE ω]
    filter_upwards [h0] with ω hω
    simpa only [hverPsi, hverE, hinner, f2, C] using hω
  have hsample_xi' : sampleIntensity Ψξ' P =ᵐ[P]
      fun ω ↦ P⁻[fun ω ↦ f1 (ξ' ω) |
        (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap ξ'] ω :=
    hsample_eta.trans hlimits_eq.symm
  let g : Measure E → ℝ≥0∞ := fun ν ↦ Ψ (ν.boundedlyFiniteVersion) C
  have hg : Measurable g :=
    (Measure.measurable_coe hCmeas).comp
      (hΨ_meas.comp Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion)
  have htransfer := condLExp_comap_ae_eq_condLExp_boundedlyFiniteVersion hξ (g := g) hg
  have hg_left : (fun ω ↦ g (ξ ω)) = fun ω ↦ f1 (ξ' ω) := rfl
  have hg_right : (fun ω ↦ g ((ξ ω).boundedlyFiniteVersion : Measure E)) =
      fun ω ↦ f1 (ξ' ω) := by
    funext ω
    have hid : (((ξ ω).boundedlyFiniteVersion : Measure E).boundedlyFiniteVersion :
        BoundedlyFiniteMeasure E) = ξ' ω := by
      apply Subtype.ext
      exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite inferInstance
    dsimp [g, f1]
    rw [hid]
  rw [hg_left, hg_right] at htransfer
  exact hsample_xi'.trans htransfer.symm

end Kallenberg.Internal.ErgodicTheory
