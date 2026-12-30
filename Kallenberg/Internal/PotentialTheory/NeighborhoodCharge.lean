/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.MeanCount
public import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Pointwise recovery inside the neighborhood

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.NeighborhoodCharge

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- If `u` is excessive on the open set `W`, then for every open set `U ⊆ W` and every `y ∈ U`, the
transition operators killed at the exit from the smaller set `U` still recover `u y` as `t → 0`. The
value `u y` may be infinite. -/
private lemma tendsto_killedTransitionENNReal_of_subset (hQ : IsBrownianFamily Q) {U W : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W) {u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hu : Measurable u)
    (hexc : IsExcessiveOn Q u W) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    Tendsto (fun t ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime U) t u y) (𝓝[>] 0) (𝓝 (u y)) := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hprob : IsProbabilityMeasure (Q y) := hT.isMarkovKernel.isProbabilityMeasure y
  have hlsc : ∀ c < u y, ∀ᶠ z in 𝓝 y, c < u z := fun c hc ↦ by
    have h := ((Kallenberg.isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hW u).1 hexc).2 y (hUW hy) c hc
    rwa [hW.nhdsWithin_eq (hUW hy)] at h
  have hset (t : ℝ≥0) : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime U ω} :=
    measurableSet_lt measurable_const (measurable_domainExitTime hU)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · -- Lower bound: lower semicontinuity along the path, and Fatou's lemma.
    let f : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun t ↦
      {ω | (t : WithTop ℝ≥0) < domainExitTime U ω}.indicator fun ω ↦ u (ω.1 t)
    have hf (t : ℝ≥0) : Measurable (f t) := (hu.comp (Internal.LocalTime.measurable_continuousPath_eval t)).indicator (hset t)
    have hpt : ∀ᵐ ω ∂Q y, u y ≤ liminf (fun t ↦ f t ω) (𝓝[>] 0) := by
      filter_upwards [hT.ae_eval_zero y] with ω hω
      have hpos : 0 < domainExitTime U ω := domainExitTime_pos_of_mem hU (by rw [hω]; exact hy)
      have hlive : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, (t : WithTop ℝ≥0) < domainExitTime U ω := by
        obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s : WithTop ℝ≥0) ≤ domainExitTime U ω := by
          rcases eq_or_ne (domainExitTime U ω) ⊤ with h | h
          · exact ⟨1, one_pos, h ▸ le_top⟩
          · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
            rw [← hs] at hpos
            exact ⟨s, WithTop.coe_pos.1 hpos, hs.le⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs0)] with t ht
        have hts : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 ht
        exact hts.trans_le hs
      have hpath : Tendsto (fun t : ℝ≥0 ↦ ω.1 t) (𝓝[>] 0) (𝓝 y) := by
        have h := (ω.2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0)))
        rwa [hω] at h
      refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨c', hcc', hc'⟩ := exists_between hc
      refine hcc'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [hlive, hpath.eventually (hlsc c' hc')] with t ht htc
      change c' ≤ {ω | (t : WithTop ℝ≥0) < domainExitTime U ω}.indicator (fun ω ↦ u (ω.1 t)) ω
      rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime U ω} from ht)]
      exact htc.le
    calc u y = ∫⁻ _, u y ∂Q y := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, liminf (fun t ↦ f t ω) (𝓝[>] 0) ∂Q y := lintegral_mono_ae hpt
      _ ≤ liminf (fun t ↦ ∫⁻ ω, f t ω ∂Q y) (𝓝[>] 0) := lintegral_liminf_le hf
      _ = _ := by
        congr 1
        exact funext fun t ↦ lintegral_indicator (hset t) _
  · -- Upper bound: `U` is left before `W`, and `u` is excessive on `W`.
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun t ↦ ?_)
    refine le_trans ?_ (hexc.le t y (hUW hy))
    exact lintegral_mono_set fun ω hω ↦ lt_of_lt_of_le hω (domainExitTime_le_of_subset hUW ω)

/-- Two functions which are excessive on larger open sets, and almost everywhere equal on an open
set `U`, are equal everywhere on `U`. -/
private lemma eq_of_ae_eq_of_isExcessiveOn (hQ : IsBrownianFamily Q) {U W W' : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hW : IsOpen W) (hW' : IsOpen W') (hUW : U ⊆ W) (hUW' : U ⊆ W') {u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hue : IsExcessiveOn Q u W) (hve : IsExcessiveOn Q v W')
    (h : u =ᵐ[volume.restrict U] v) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) : u y = v y := by
  refine tendsto_nhds_unique (tendsto_killedTransitionENNReal_of_subset hQ hU hW hUW hu hue hy)
    ((tendsto_killedTransitionENNReal_of_subset hQ hU hW' hUW' hv hve hy).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [killedTransitionENNReal_eq_lintegral hQ hU ht hv hy, killedTransitionENNReal_eq_lintegral hQ hU ht hu hy]
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 h] with z hz
  by_cases hzU : z ∈ U
  · rw [hz hzU]
  · rw [killedDensity_of_notMem_right y hzU, ENNReal.ofReal_zero, zero_mul, zero_mul]

/-- Let `D ⊆ D'` be open, `D'` Greenian and `F ⊆ D` compact. For `x ∈ D'`, the Green potential in
`D` of the extended hitting kernel `H_F^{D,D'}(x, ·)` is equal to `g^{D'}(x, ·)` at every point of
the interior of `F`, also where the value is infinite. -/
theorem potential {D D' F : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : D ⊆ D') (hG : IsGreenian Q D') (hF : IsCompact F) (hFD : F ⊆ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D')
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ interior F) :
    greenPotential Q D ((extendedHittingKernel Q D D' F) x) y = greenFunction Q D' x y := by
  obtain ⟨C, hC⟩ := MeanCount.bound hQ hD hD' hDD' hG hF hFD
  set η := (extendedHittingKernel Q D D' F) x with hη
  have hfin : IsFiniteMeasure η := ⟨(hC x).trans_lt ENNReal.coe_lt_top⟩
  have hdirac (z : EuclideanSpace ℝ (Fin d)) : greenPotential Q D' (Measure.dirac x) z = greenFunction Q D' x z := by
    rw [greenFunction_comm hQ hD' x z]
    exact lintegral_dirac x _
  rw [← hdirac y]
  have hu : Measurable (greenPotential Q D η) := measurable_greenPotential hQ hD η
  have hv : Measurable (greenPotential Q D' (Measure.dirac x)) := measurable_greenPotential hQ hD' _
  refine eq_of_ae_eq_of_isExcessiveOn hQ isOpen_interior hD hD' (interior_subset.trans hFD)
    (interior_subset.trans (hFD.trans hDD')) hu hv (isExcessiveOn_greenPotential hQ hD η)
    (isExcessiveOn_greenPotential hQ hD' _) ?_ hy
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hu hv fun s hs _ ↦ ?_
  rw [Measure.restrict_restrict hs]
  set A := s ∩ interior F with hAdef
  have hA : MeasurableSet A := hs.inter isOpen_interior.measurableSet
  have hAF : A ⊆ F := Set.inter_subset_right.trans interior_subset
  have hone : Measurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hA
  calc ∫⁻ z in A, greenPotential Q D η z
      = ∫⁻ w, (∫⁻ z in A, greenFunction Q D z w) ∂η := lintegral_lintegral_swap (measurable_greenFunction hQ hD).aemeasurable
    _ = ∫⁻ w, greenPotential Q D (volume.restrict A) w ∂η :=
        lintegral_congr fun w ↦ lintegral_congr fun z ↦ greenFunction_comm hQ hD z w
    _ = ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D' ω},
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂Q x :=
        (SegmentOccupation.occupy hQ hD hD' hDD' hF hFD x A hA).2 hAF
    _ = ∫⁻ z, greenFunction Q D' x z * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
        (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD' hone hx).1
    _ = ∫⁻ z in A, greenPotential Q D' (Measure.dirac x) z := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ A
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one, hdirac]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

end Kallenberg.Internal.PotentialTheory.NeighborhoodCharge
