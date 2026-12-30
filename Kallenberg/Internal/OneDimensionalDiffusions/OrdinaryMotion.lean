/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.TraceDiffusion
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.LocalTime.LocalTimeMixtures

/-! # Auxiliary results: The volume speed law

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- Check of the definitions, and [kallenberg2021], after Theorem 33.9: Brownian motion in `ℝ` is a
regular, recurrent diffusion on a natural scale, and its speed measure is Lebesgue measure. -/
theorem exists_isRegularDiffusion_brownian {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) :
    ∃ P : Kernel EReal (ContinuousPath EReal), (∀ x : ℝ, (P (x : EReal)).map Subtype.val = (W x).map fun ω t ↦ (ω.1 t : EReal)) ∧
      IsRegularDiffusion Set.univ P ∧ IsOnNaturalScale Set.univ P ∧ IsRecurrentDiffusion Set.univ P ∧ IsSpeedMeasure Set.univ P volume := by
  obtain ⟨P, ⟨hPreg, hPnat, hPtc⟩, _⟩ :=
    existsUnique_isRegularDiffusion_of_measure Set.ordConnected_univ (by simp)
      (by simp)
      (by
        intro a _ b _ hab
        rw [Real.volume_Icc]
        exact ⟨ENNReal.ofReal_pos.2 (sub_pos.2 hab), ENNReal.ofReal_lt_top⟩)
      (by simp) (by simp)
  obtain ⟨⟨L, hL, _⟩, _⟩ := Kallenberg.exists_isOccupationDensityField_and_unique hW
  have hmap : ∀ x : ℝ, (P (x : EReal)).map Subtype.val = (W x).map fun ω t ↦ (ω.1 t : EReal) := by
    intro x
    rw [hPtc.map_eq W L hW hL x (by simp)]
    rw [Measure.map_congr]
    filter_upwards [levelClock_volume (P := W x) (X := fun s ω ↦ ω.1 s) (L := L)
      (Eventually.of_forall fun ω ↦ ω.2)
      ⟨hL.ae_nonneg x, hL.ae_continuous x, hL.ae_map_eq_withDensity x⟩] with ω hω
    funext t
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (hω t).2
  have hrec : IsRecurrentDiffusion Set.univ P :=
    (NaturalReturn.classify hPreg hPnat).mpr ⟨isClosed_univ, by simp⟩
  refine ⟨P, hmap, hPreg, hPnat, hrec, ?_⟩
  exact { toIsTimeChangeMeasure := hPtc, measure_singleton := by simp }

end Kallenberg.Internal.OneDimensionalDiffusions
