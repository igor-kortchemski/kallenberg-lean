/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `isOccupationDensityField_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Kallenberg.Internal.LocalTime.BrownianRange
import Kallenberg.Internal.LocalTime.BrownianSupport
import Kallenberg.LocalTime.LevelRegularity
import Kallenberg.LocalTime.LocalTimeComparison
import Kallenberg.Brownian.ArcsineLaws
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Brownian restart and growing local times

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`: Brownian
motion oscillates around its starting point immediately, it reaches every level, its occupation
density at the starting point is positive at every positive time, and the occupation density at
every fixed level is unbounded in time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace BrownianLevels

open Kallenberg.Internal.LocalTime

variable {W : Kernel ℝ (ContinuousPath ℝ)}

/-- A Brownian motion started at `0` is positive at arbitrarily small times, and it exceeds every
level. -/
private lemma ae_above {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, 0 < t → ∃ s < t, 0 < B s ω) ∧ ∀ r : ℝ, ∃ s, r < B s ω := by
  have half : ((1 / 2 : ℝ) : EReal) < 1 := by
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  filter_upwards [Kallenberg.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
  constructor
  · intro t ht
    have h1 := frequently_lt_of_lt_limsup (by isBoundedDefault) (half.trans_eq hω.1.symm)
    obtain ⟨s, hs, hst⟩ := (h1.and_eventually (Ioo_mem_nhdsGT ht)).exists
    refine ⟨s, hst.2, ?_⟩
    have hs' := EReal.coe_lt_coe_iff.1 hs
    by_contra! hneg
    have := div_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg (2 * s * Real.log (Real.log (1 / s))))
    linarith
  · intro r
    have h1 := frequently_lt_of_lt_limsup (by isBoundedDefault) (half.trans_eq hω.2.symm)
    have hlog : ∀ᶠ t : ℝ≥0 in atTop, 1 ≤ Real.log (Real.log t) :=
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_ge_atTop 1
    have hbig : ∀ᶠ t : ℝ≥0 in atTop, (2 * |r| + 1) ^ 2 ≤ (t : ℝ) :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop _
    obtain ⟨s, hs, hl, hb⟩ := (h1.and_eventually (hlog.and hbig)).exists
    refine ⟨s, ?_⟩
    have hs' := EReal.coe_lt_coe_iff.1 hs
    have hq : 2 * |r| + 1 ≤ √(2 * s * Real.log (Real.log s)) := by
      refine Real.le_sqrt_of_sq_le (hb.trans ?_)
      nlinarith [s.2]
    have hpos : 0 < √(2 * s * Real.log (Real.log s)) := lt_of_lt_of_le (by positivity) hq
    rw [lt_div_iff₀ hpos] at hs'
    linarith [le_abs_self r]

/-- Brownian motion visits both sides of its starting point before every positive time, and it takes
values above and below every level. -/
private lemma ae_both (hW : IsRealBrownianFamily W) (x : ℝ) :
    ∀ᵐ w ∂W x, (∀ t : ℝ≥0, 0 < t → ∃ s < t, ∃ u < t, w.1 s < x ∧ x < w.1 u) ∧ ∀ y : ℝ, ∃ s u, w.1 s < y ∧ y < w.1 u := by
  have := (isTranslationFamily_of_isRealBrownianFamily hW).isMarkovKernel
  filter_upwards [ae_above (hW x), ae_above (hW x).neg] with w h1 h2
  constructor
  · intro t ht
    obtain ⟨u, hu, hu'⟩ := h1.1 t ht
    obtain ⟨s, hs, hs'⟩ := h2.1 t ht
    simp only [Pi.neg_apply] at hs'
    exact ⟨s, hs, u, hu, by linarith, by linarith⟩
  · intro y
    obtain ⟨u, hu⟩ := h1.2 (y - x)
    obtain ⟨s, hs⟩ := h2.2 (x - y)
    simp only [Pi.neg_apply] at hs
    exact ⟨s, u, by linarith, by linarith⟩

/-- Brownian motion started at `x` is almost surely on both sides of `x` before every positive time.
-/
theorem oscillate (hW : IsRealBrownianFamily W) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ t : ℝ≥0, 0 < t → ∃ s < t, ∃ u < t, w.1 s < x ∧ x < w.1 u :=
  (ae_both hW x).mono fun _ h ↦ h.1

/-- The occupation density of Brownian motion at its starting point is positive at every positive
time, and it is unbounded. -/
private lemma ae_density (hW : IsRealBrownianFamily W) (x : ℝ) :
    ∀ᵐ w ∂W x, (∀ t : ℝ≥0, 0 < t → 0 < occDensity x t w) ∧ ∀ r : ℝ, ∃ t : ℝ≥0, r < occDensity x t w := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hW
  have hker := hT.isMarkovKernel
  let ν : Measure (ContinuousPath ℝ) := W x
  let X : ContinuousPath ℝ → ContinuousPath ℝ := translatePath (-x)
  let B : ℝ≥0 → ContinuousPath ℝ → ℝ := fun t w ↦ (X w).1 t
  have hBx : B = fun t w ↦ w.1 t - x := by
    funext t w
    exact neg_add_eq_sub x (w.1 t)
  have hB : IsBrownianReal B ν := hBx ▸ hW x
  have hBm (t : ℝ≥0) : Measurable (B t) := (measurable_continuousPath_eval t).comp (measurable_translatePath (-x))
  have hind : HasIndepFutureIncrements B (Filtration.induced B hBm) ν := Kallenberg.hasIndepFutureIncrements_induced_real hBm hB
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace (ContinuousPath ℝ) ν)) :=
    (Filtration.induced B hBm).augmentation ν
  have hprob : IsProbabilityMeasure ν.completion := ⟨by change ν Set.univ = 1; exact measure_univ⟩
  have hright : 𝓖.IsRightContinuous := (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.1
  have hcomplete : 𝓖.IsCompleteFor ν.completion := (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.2.1
  have hBc : IsBrownianReal B ν.completion := Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion hB
  have hindc : HasIndepFutureIncrements B 𝓖 ν.completion :=
    Kallenberg.Internal.BrownianCalculus.hasIndepFutureIncrements_augmentation hB.cont hind
  have hcov := Kallenberg.isCovariation_brownian (P := ν.completion) (𝓕 := 𝓖) (B := B) hBc hindc
  have hsm : IsContinuousSemimartingale 𝓖 ν.completion B :=
    ⟨B, fun _ _ ↦ (0 : ℝ), Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcov.1⟩
  obtain ⟨L, hL⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField hcomplete hsm
  have hlaw : @HasLaw (NullMeasurableSpace (ContinuousPath ℝ) ν) (ContinuousPath ℝ) NullMeasurableSpace.instMeasurableSpace _ X (W 0)
      ν.completion := by
    refine ⟨Kallenberg.Internal.BrownianCalculus.aemeasurable_completion (measurable_translatePath (-x)).aemeasurable, ?_⟩
    rw [Kallenberg.Internal.BrownianCalculus.map_completion_eq ν (measurable_translatePath (-x)).aemeasurable]
    have h := hT.eq_map_translatePath x 0
    rw [zero_sub] at h
    exact h.symm
  have heq := Kallenberg.ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField hW
    (isOccupationDensityField_occDensity hW) hcomplete hlaw hL
  have hrange := BrownianRange.interior hcomplete ⟨hBc, hindc⟩ hL
  have htop := terminal_top hcomplete hBc hindc (hL.isSemimartingaleLocalTime 0)
  have hall : ∀ᵐ w ∂ν.completion, (∀ t : ℝ≥0, 0 < t → 0 < occDensity x t w) ∧ ∀ r : ℝ, ∃ t : ℝ≥0, r < occDensity x t w := by
    filter_upwards [heq, hrange, htop, Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 (oscillate hW x)] with w h1 h2 h3 h4
    have h5 (t : ℝ≥0) : L 0 t w = occDensity x t w := by
      rw [h1 0 t]
      change occDensity 0 t (translatePath (-x) w) = _
      rw [occDensity_translatePath, zero_sub, neg_neg]
    have h6 (t : ℝ≥0) : B t w = w.1 t - x := congrFun (congrFun hBx t) w
    constructor
    · intro t ht
      obtain ⟨s, hs, u, hu, hs', hu'⟩ := h4 t ht
      rw [← h5]
      exact h2 0 t ⟨s, hs.le, by rw [h6]; linarith⟩ ⟨u, hu.le, by rw [h6]; linarith⟩
    · intro r
      have h7 : ENNReal.ofReal r < terminalValue (L 0) w := h3 ▸ ENNReal.ofReal_lt_top
      obtain ⟨t, ht⟩ := lt_iSup_iff.1 h7
      exact ⟨t, h5 t ▸ (ENNReal.ofReal_lt_ofReal_iff'.1 ht).1⟩
  exact Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hall

/-- For a path with a continuous occupation density, unboundedness of the density at a level can be
read at the integer times. -/
private lemma exists_nat {w : ContinuousPath ℝ} (hw : IsOccGood w) {y r : ℝ} (h : ∃ t : ℝ≥0, r < occDensity y t w) :
    ∃ n : ℕ, r < occDensity y n w := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ⟨n, ht.trans_le (occDensity_mono hw y hn)⟩

/-- Brownian motion started at `x`: the occupation density at `x` is almost surely positive at every
positive time and unbounded, and the path reaches every level. -/
theorem start (hW : IsRealBrownianFamily W) (x : ℝ) :
    ∀ᵐ w ∂W x, (∀ t : ℝ≥0, 0 < t → 0 < occDensity x t w) ∧ (∀ r : ℝ, ∃ n : ℕ, r < occDensity x n w) ∧ (∀ y : ℝ, ∃ t, w.1 t = y) := by
  filter_upwards [ae_density hW x, ae_isOccGood hW x, ae_both hW x] with w h1 h2 h3
  refine ⟨h1.1, fun r ↦ exists_nat h2 (h1.2 r), fun y ↦ ?_⟩
  obtain ⟨s, u, hs, hu⟩ := h3.2 y
  exact mem_range_of_exists_le_of_exists_ge w.2 ⟨s, hs.le⟩ ⟨u, hu.le⟩

/-- The occupation density of Brownian motion at a fixed level is almost surely unbounded, under
every starting point. -/
theorem grow (hW : IsRealBrownianFamily W) (x y : ℝ) : ∀ᵐ w ∂W x, ∀ r : ℝ, ∃ n : ℕ, r < occDensity y n w := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hW
  let τ : ContinuousPath ℝ → WithTop ℝ≥0 := debut {p : ℝ≥0 × ContinuousPath ℝ | p.2.1 p.1 ∈ ({y} : Set ℝ)}
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ := HitEvents.stop isClosed_singleton
  let G : Set (ContinuousPath ℝ) := {w | ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) < occDensity y n w}
  have hG : MeasurableSet G := by
    have hm (n : ℕ) : Measurable fun w : ContinuousPath ℝ ↦ occDensity y n w :=
      Measurable.mono (adapted_occDensity y n) ((Filtration.pathRightCont (S := ℝ) Continuous).le n) le_rfl
    have h (k n : ℕ) : MeasurableSet {w : ContinuousPath ℝ | (k : ℝ) < occDensity y n w} :=
      measurableSet_lt measurable_const (hm n)
    have he : G = ⋂ k : ℕ, ⋃ n : ℕ, {w : ContinuousPath ℝ | (k : ℝ) < occDensity y n w} := by
      ext w
      simp [G]
    rw [he]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ h k n
  have hGy : W y Gᶜ = 0 := by
    filter_upwards [start hW y] with w hw k using hw.2.1 k
  let F : Set (ContinuousPath ℝ) := {w | τ w ≠ ⊤}
  have hF : MeasurableSet[hτ.ambientSpace] F := Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
  have hFm : MeasurableSet F := hF.1
  have hhit (w : ContinuousPath ℝ) (hw : w ∈ F) : w.1 ((τ w).untopD 0) = y := by
    cases h : firstHitTime y w.1 with
    | top => exact absurd h hw
    | coe t =>
      have h' : τ w = t := h
      rw [h']
      exact ((firstHitTime_eq_coe_iff w.2 y t).1 h).1
  have hσ : Measurable fun w ↦ (τ w).untopD 0 := hτ.measurable'.untopD 0
  have hint : ∫⁻ w in F, Gᶜ.indicator 1 (w.shift ((τ w).untopD 0)) ∂W x = 0 := by
    rw [hT.setLIntegral_shift x hτ hF (fun _ h ↦ h) (measurable_one.indicator hG.compl)]
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) hFm fun w hw ↦ ?_]
    · simp
    · simp only
      rw [hhit w hw, lintegral_indicator_one hG.compl, hGy]
  have hshift : ∀ᵐ w ∂W x, w ∈ F → w.shift ((τ w).untopD 0) ∈ G := by
    have hm : Measurable fun w : ContinuousPath ℝ ↦ Gᶜ.indicator (1 : ContinuousPath ℝ → ℝ≥0∞) (w.shift ((τ w).untopD 0)) :=
      (measurable_one.indicator hG.compl).comp (measurable_continuousPath_shift hσ)
    filter_upwards [(ae_restrict_iff' hFm).1 ((lintegral_eq_zero_iff hm).1 hint)] with w hw hwF
    by_contra hn
    have h := hw hwF
    rw [Set.indicator_of_mem (show w.shift ((τ w).untopD 0) ∈ Gᶜ from hn)] at h
    exact one_ne_zero h
  filter_upwards [hshift, start hW x, ae_isOccGood hW x] with w h1 h2 h3 r
  have hwF : w ∈ F := by
    obtain ⟨t, ht⟩ := h2.2.2 y
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t, ht, rfl⟩)
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨n, hn⟩ := h1 hwF k
  refine exists_nat h3 ⟨(τ w).untopD 0 + n, ?_⟩
  rw [occDensity_add h3]
  linarith [occDensity_nonneg y ((τ w).untopD 0) w]

end BrownianLevels
end Internal.OneDimensionalDiffusions
end Kallenberg
