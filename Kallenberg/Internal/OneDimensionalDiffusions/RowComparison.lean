/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Auxiliary results: Independence of normalized rows from the start

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open OccupationRows

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {a b x r z : ℝ}

namespace RowComparison

/-- For finite endpoints, the Green function is continuous in the second variable. -/
private lemma continuous_green (a b x : ℝ) : Continuous fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y := by
  have h : (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y) =
      fun y ↦ ENNReal.ofReal (2 * (min x y - a) * (b - max x y) / (b - a)) := by
    funext y
    simp [intervalGreenFunction]
  rw [h]
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- For finite endpoints, the Green function is finite. -/
private lemma green_ne_top (a b x y : ℝ) : intervalGreenFunction (a : EReal) (b : EReal) x y ≠ ∞ := by
  simp [intervalGreenFunction]

/-- The Green function is strictly positive inside the interval. -/
private lemma green_ne_zero {y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    intervalGreenFunction (a : EReal) (b : EReal) x y ≠ 0 := by
  have h1 : 0 < min x y - a := sub_pos.2 (lt_min hx.1 hy.1)
  have h2 : 0 < b - max x y := sub_pos.2 (max_lt hx.2 hy.2)
  have h3 : 0 < b - a := sub_pos.2 (hx.1.trans hx.2)
  have h : 0 < 2 * (min x y - a) * (b - max x y) / (b - a) := by positivity
  simpa [intervalGreenFunction] using h

/-- The occupation measure before exit is finite. -/
private lemma isFiniteMeasure_row (hp : IsRegularDiffusion I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) : IsFiniteMeasure (row P a b x) := by
  obtain ⟨C, hC⟩ := (exists_meanExitTime_le hp ha hb).1
  refine ⟨?_⟩
  rw [(total hp hx).1]
  exact (hC x ⟨hx.1.le, hx.2.le⟩).trans_lt ENNReal.coe_lt_top

/-- The occupation measures before exit of two interior starting points have the same null sets. -/
private lemma row_absolutelyContinuous (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hr : r ∈ Set.Ioo a b) : row P a b x ≪ row P a b r := by
  refine Measure.AbsolutelyContinuous.mk fun B _ hB ↦ ?_
  have h := compare hp hs ha hb hr hx B
  rw [hB, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
  exact h.resolve_left (ENNReal.div_ne_zero.2 ⟨green_ne_zero hr hx, green_ne_top a b x x⟩)

/-- On a set separated from `r` by `z`, the rows started at `x` and `r` compare with the Green
functions at `z` as weights. -/
private lemma green_mul_row_le (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hr : r ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) {B : Set ℝ} (hB : MeasurableSet B)
    (hsep : ∀ y ∈ B, z ∈ Set.uIcc r y) :
    intervalGreenFunction (a : EReal) (b : EReal) x z * row P a b r B ≤
      intervalGreenFunction (a : EReal) (b : EReal) r z * row P a b x B := by
  have h := compare hp hs ha hb hx hz B
  rw [Measure.smul_apply, smul_eq_mul] at h
  calc intervalGreenFunction (a : EReal) (b : EReal) x z * row P a b r B
      = intervalGreenFunction (a : EReal) (b : EReal) r z * (H a b x z * row P a b z B) := by
        rw [beyond hp hs ha hb hr hz hB hsep, H, H, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring
    _ ≤ _ := by gcongr

/-- For a fixed level `z`, the density of the row started at `x` with respect to the row started at
`r` is bounded below on the side beyond `z` from `r`. -/
private lemma ae_green_le (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hr : r ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    ∀ᵐ y ∂row P a b r, z ∈ Set.uIcc r y →
      intervalGreenFunction (a : EReal) (b : EReal) x z ≤
        intervalGreenFunction (a : EReal) (b : EReal) r z * (row P a b x).rnDeriv (row P a b r) y := by
  have := isFiniteMeasure_row hp ha hb hx
  have := isFiniteMeasure_row hp ha hb hr
  have hT : MeasurableSet {y : ℝ | z ∈ Set.uIcc r y} :=
    (measurableSet_le (measurable_const.min measurable_id) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.max measurable_id))
  refine (ae_restrict_iff' hT).1 ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs' _ ↦ ?_
  rw [Measure.restrict_restrict hs', setLIntegral_const, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
    ← withDensity_apply _ (hs'.inter hT),
    Measure.withDensity_rnDeriv_eq _ _ (row_absolutelyContinuous hp hs ha hb hx hr)]
  exact green_mul_row_le hp hs ha hb hx hr hz (hs'.inter hT) fun y hy ↦ hy.2

/-- A point is a limit of points of `[r, y]` that are rational or equal to `r`. -/
private lemma mem_closure_levels (r y : ℝ) :
    y ∈ closure (Set.uIcc r y ∩ insert r (Set.range ((↑) : ℚ → ℝ))) := by
  rcases eq_or_ne r y with h | h
  · subst h
    exact subset_closure ⟨Set.left_mem_uIcc, Set.mem_insert _ _⟩
  · have h1 : y ∈ closure (Set.Ioo (min r y) (max r y)) := by
      rw [closure_Ioo (min_lt_max.2 h).ne]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    have h2 := closure_mono (Rat.denseRange_cast (𝕜 := ℝ).open_subset_closure_inter
      (isOpen_Ioo (a := min r y) (b := max r y))) h1
    rw [closure_closure] at h2
    exact closure_mono (Set.inter_subset_inter Set.Ioo_subset_Icc_self (Set.subset_insert _ _)) h2

/-- One half of the symmetric relation between the rows started at `x` and `r`. -/
private lemma withDensity_green_le (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hr : r ∈ Set.Ioo a b) :
    (row P a b r).withDensity (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y) ≤
      (row P a b x).withDensity (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) r y) := by
  have := isFiniteMeasure_row hp ha hb hx
  have := isFiniteMeasure_row hp ha hb hr
  have hin : ∀ᵐ y ∂row P a b r, y ∈ Set.Ioo a b := (total hp hr).2
  have hall : ∀ᵐ y ∂row P a b r, ∀ z ∈ insert r (Set.range ((↑) : ℚ → ℝ)), z ∈ Set.Ioo a b → z ∈ Set.uIcc r y →
      intervalGreenFunction (a : EReal) (b : EReal) x z ≤
        intervalGreenFunction (a : EReal) (b : EReal) r z * (row P a b x).rnDeriv (row P a b r) y := by
    refine (ae_ball_iff ((Set.countable_range _).insert r)).2 fun z _ ↦ ?_
    by_cases hz : z ∈ Set.Ioo a b
    · filter_upwards [ae_green_le hp hs ha hb hx hr hz] with y hy _ using hy
    · exact ae_of_all _ fun y h ↦ absurd h hz
  have hle : (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y) ≤ᵐ[row P a b r]
      (row P a b x).rnDeriv (row P a b r) * fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) r y := by
    filter_upwards [hin, hall] with y hy h
    rw [Pi.mul_apply, mul_comm]
    by_cases hd : (row P a b x).rnDeriv (row P a b r) y = ∞
    · rw [hd, ENNReal.mul_top (green_ne_zero hr hy)]
      exact le_top
    · have hclosed : IsClosed {z : ℝ | intervalGreenFunction (a : EReal) (b : EReal) x z ≤
          intervalGreenFunction (a : EReal) (b : EReal) r z * (row P a b x).rnDeriv (row P a b r) y} :=
        isClosed_le (continuous_green a b x) ((ENNReal.continuous_mul_const hd).comp (continuous_green a b r))
      exact closure_minimal (fun z hz ↦ h z hz.2 (Set.ordConnected_Ioo.uIcc_subset hr hy hz.1) hz.1) hclosed
        (mem_closure_levels r y)
  refine (withDensity_mono hle).trans_eq ?_
  rw [withDensity_mul _ (Measure.measurable_rnDeriv _ _) (continuous_green a b r).measurable,
    Measure.withDensity_rnDeriv_eq _ _ (row_absolutelyContinuous hp hs ha hb hx hr)]

/-- For a regular diffusion on a natural scale, the occupation measure before the exit from
`(a, b)`, divided by the Green function of `(a, b)`, does not depend on the starting point: the
occupation measure started at `x` has density `g(x, y) / g(r, y)` with respect to the occupation
measure started at `r`. -/
theorem normalized (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hr : r ∈ Set.Ioo a b) :
    row P a b x = (row P a b r).withDensity (fun y ↦ intervalGreenFunction a b x y / intervalGreenFunction a b r y) := by
  have hin : ∀ᵐ y ∂row P a b x, y ∈ Set.Ioo a b := (total hp hx).2
  have heq := le_antisymm (withDensity_green_le hp hs ha hb hx hr) (withDensity_green_le hp hs ha hb hr hx)
  have hmx := (continuous_green a b x).measurable
  have hmr := (continuous_green a b r).measurable
  have hmi : Measurable fun y ↦ (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ := hmr.inv
  have hdiv : (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y / intervalGreenFunction (a : EReal) (b : EReal) r y) =
      (fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y) *
        fun y ↦ (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [hdiv, withDensity_mul _ hmx hmi, heq, ← withDensity_mul _ hmr hmi]
  have hone : ((fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) r y) *
      fun y ↦ (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹) =ᵐ[row P a b x] 1 := by
    filter_upwards [hin] with y hy
    exact ENNReal.mul_inv_cancel (green_ne_zero hr hy) (green_ne_top a b r y)
  rw [withDensity_congr_ae hone, withDensity_one]

end RowComparison

end Internal.OneDimensionalDiffusions
end Kallenberg
