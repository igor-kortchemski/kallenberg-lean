/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockVersion

/-! # Auxiliary results: Generalized inverses up to a singular level

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`.

The right-continuous inverse of the clock `∫ L_s^y ν(dy)` has a version `ClockInverse.inv` which is
an optional time of the right-continuous filtration of the paths, for every measure `ν` on the line:
the infimum is taken over the rational times, for the adapted version `ClockVersion.read` of the
clock. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ClockInverse

/-- The nonnegative rational numbers are dense in the nonnegative real numbers. -/
private theorem exists_nnrat_between {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : 0 ≤ q := by exact_mod_cast a.2.trans haq.le
  lift q to ℚ≥0 using hq
  exact ⟨q, by rw [← NNReal.coe_lt_coe]; exact_mod_cast haq, by rw [← NNReal.coe_lt_coe]; exact_mod_cast hqb⟩

/-- The inverse at the level `t` of the adapted version `ClockVersion.read ν` of the clock: the
infimum of the nonnegative rational times at which the clock exceeds `t`, equal to `⊤` if there is
no such time. -/
noncomputable def inv (ν : Measure ℝ) (t : ℝ≥0) : ContinuousPath ℝ → WithTop ℝ≥0 :=
  fun w ↦ ⨅ q : ℚ≥0, ⨅ (_ : (t : ℝ≥0∞) < ClockVersion.read ν q w), ((q : ℝ≥0) : WithTop ℝ≥0)

/-- The inverse `inv ν t` is an optional time of the right-continuous filtration of the paths, for
every measure `ν`. -/
theorem stop (ν : Measure ℝ) (t : ℝ≥0) : IsStoppingTime (Filtration.pathRightCont Continuous) (inv ν t) := by
  have : (Filtration.pathRightCont (S := ℝ) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i ↦ ?_
  have h : {w | inv ν t w < (i : WithTop ℝ≥0)} =
      ⋃ q : ℚ≥0, ⋃ _ : (q : ℝ≥0) < i, ClockVersion.read ν q ⁻¹' Set.Ioi (t : ℝ≥0∞) := by
    ext w
    simp only [inv, Set.mem_ofPred_eq, iInf_lt_iff, WithTop.coe_lt_coe, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi, exists_prop]
    exact exists_congr fun q ↦ and_comm
  rw [h]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦
    (Filtration.pathRightCont (S := ℝ) Continuous).mono hq.le _ (ClockVersion.adapted ν q measurableSet_Ioi)

/-- For a path with a continuous occupation density, `inv ν t` is the inverse of the clock
`∫ L_s^y ν(dy)` of the canonical density, at all levels together and for every measure `ν`. -/
theorem eq (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) (t : ℝ≥0) :
    inv ν t w = inverseRate (levelClock ν Internal.LocalTime.occDensity) (t : ℝ≥0∞) w := by
  refine le_antisymm (le_sInf ?_) (le_iInf₂ fun q hq ↦ sInf_le ⟨q, ?_, rfl⟩)
  · rintro _ ⟨s, hs, rfl⟩
    refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨u, hsu, huc⟩ := WithTop.lt_iff_exists_coe_btwn.1 hc
    obtain ⟨q, hsq, hqu⟩ := exists_nnrat_between (WithTop.coe_lt_coe.1 hsu)
    refine lt_of_le_of_lt (iInf₂_le q ?_) ((WithTop.coe_lt_coe.2 hqu).trans huc)
    rw [ClockVersion.correct ν hw]
    exact lt_of_lt_of_le hs (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Internal.LocalTime.occDensity_mono hw y hsq.le))
  · change (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity q w
    rwa [← ClockVersion.correct ν hw]

/-- The inverse `inv ν t` is nondecreasing in the level `t`, for every path. -/
theorem mono (ν : Measure ℝ) (w : ContinuousPath ℝ) : Monotone (fun t ↦ inv ν t w) :=
  fun _ _ h ↦ le_iInf₂ fun q hq ↦ iInf₂_le q ((ENNReal.coe_le_coe.2 h).trans_lt hq)

/-- The inverse `inv ν t` is right-continuous in the level `t`, for every path: it is the infimum of
its values at the rational levels above `t`. -/
theorem rc (ν : Measure ℝ) (w : ContinuousPath ℝ) (t : ℝ≥0) :
    inv ν t w = ⨅ r : ℚ≥0, ⨅ (_ : t < (r : ℝ≥0)), inv ν r w := by
  refine le_antisymm (le_iInf₂ fun r hr ↦ mono ν w hr.le) (le_iInf₂ fun q hq ↦ ?_)
  obtain ⟨c, htc, hcq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  obtain ⟨r, htr, hrc⟩ := exists_nnrat_between (ENNReal.coe_lt_coe.1 htc)
  exact iInf₂_le_of_le r htr (iInf₂_le q ((ENNReal.coe_lt_coe.2 hrc).trans hcq))

end ClockInverse

/-- Check of `levelClock` and `clockChangedProcess`: for Lebesgue measure the clock is `A_s = s`,
and the time change is the identity. -/
theorem levelClock_volume {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hL : IsContinuousOccupationDensity P X L) :
    ∀ᵐ ω ∂P, ∀ s, levelClock volume L s ω = s ∧ clockChangedProcess (levelClock volume L) X s ω = X s ω := by
  filter_upwards [hX, hL.ae_map_eq_withDensity] with ω hω hmap
  have hclock (s : ℝ≥0) : levelClock volume L s ω = s := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) (hmap s)
    simp only [Measure.map_apply hω.measurable MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
      Internal.BrownianCalculus.lebesgueNNReal_Iic, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  refine fun s ↦ ⟨hclock s, ?_⟩
  have hinv : inverseRate (levelClock volume L) (s : ℝ≥0∞) ω = (s : WithTop ℝ≥0) := by
    refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (le_sInf ?_)
    · obtain ⟨u, hsu, huc⟩ := WithTop.lt_iff_exists_coe_btwn.1 hc
      refine lt_of_le_of_lt (sInf_le ⟨u, ?_, rfl⟩) huc
      change (s : ℝ≥0∞) < levelClock volume L u ω
      rw [hclock]
      exact ENNReal.coe_lt_coe.2 (WithTop.coe_lt_coe.1 hsu)
    · rintro _ ⟨u, hu, rfl⟩
      change (s : ℝ≥0∞) < levelClock volume L u ω at hu
      rw [hclock] at hu
      exact WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hu).le
  rw [clockChangedProcess, hinv, WithTop.untopD_coe]

end Kallenberg.Internal.OneDimensionalDiffusions
