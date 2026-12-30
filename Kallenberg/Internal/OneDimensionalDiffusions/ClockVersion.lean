/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: An adapted integral for arbitrary measures

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`.

The clock `∫ L_s^y ν(dy)` of the canonical occupation density has an adapted version
`ClockVersion.read`, for every measure `ν` on the line, also one that is not s-finite: the density
is the supremum of countably many rectangles, each accepted by an adapted test, and only integrals
of fixed functions occur. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ClockVersion

/-- An enumeration of the rational rectangles `(a, b, h)`: the base is the open interval `(a, b)`
and the height is `h`. -/
noncomputable def rect : ℕ → ℚ × ℚ × ℚ := (exists_surjective_nat (ℚ × ℚ × ℚ)).choose

/-- Every rational rectangle is enumerated. -/
theorem rect_surjective : Function.Surjective rect := (exists_surjective_nat (ℚ × ℚ × ℚ)).choose_spec

/-- The function of the level given by the rectangle of index `i`: its height on its base, and `0`
elsewhere. A negative height counts as `0`. -/
noncomputable def rectFun (i : ℕ) : ℝ → ℝ≥0∞ :=
  (Set.Ioo ((rect i).1 : ℝ) (rect i).2.1).indicator fun _ ↦ ENNReal.ofReal ((rect i).2.2 : ℝ)

/-- The paths for which the rectangle of index `i` is accepted at time `s`: the canonical occupation
density is at least the height at all rational points of the base. -/
def accepted (s : ℝ≥0) (i : ℕ) : Set (ContinuousPath ℝ) :=
  {w | ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo ((rect i).1 : ℝ) (rect i).2.1 → ((rect i).2.2 : ℝ) ≤ Internal.LocalTime.occDensity q s w}

open scoped Classical in
/-- The indices of the accepted rectangles among the first `n` ones. -/
noncomputable def acceptedIndices (n : ℕ) (s : ℝ≥0) (w : ContinuousPath ℝ) : Finset ℕ :=
  (Finset.range n).filter fun i ↦ w ∈ accepted s i

/-- An adapted version of the clock `∫ L_s^y ν(dy)` of the canonical occupation density, for an
arbitrary measure `ν`: the supremum over `n` of the integral of the maximum of the accepted
rectangles among the first `n` ones. -/
noncomputable def read (ν : Measure ℝ) (s : ℝ≥0) (w : ContinuousPath ℝ) : ℝ≥0∞ :=
  ⨆ n, ∫⁻ y, ⨆ i ∈ acceptedIndices n s w, rectFun i y ∂ν

/-- An index is accepted at stage `n` if it is less than `n` and its rectangle is accepted. -/
theorem mem_acceptedIndices {n : ℕ} {s : ℝ≥0} {w : ContinuousPath ℝ} {i : ℕ} :
    i ∈ acceptedIndices n s w ↔ i < n ∧ w ∈ accepted s i := by
  simp [acceptedIndices]

/-- The acceptance test of a rectangle at time `s` belongs to the past of `s`. -/
theorem measurableSet_accepted (s : ℝ≥0) (i : ℕ) :
    MeasurableSet[Filtration.pathRightCont (S := ℝ) Continuous s] (accepted s i) := by
  have h : accepted s i = ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ Set.Ioo ((rect i).1 : ℝ) (rect i).2.1,
      (fun w ↦ Internal.LocalTime.occDensity q s w) ⁻¹' Set.Ici ((rect i).2.2 : ℝ) := by
    ext w
    simp [accepted]
  rw [h]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ Internal.LocalTime.adapted_occDensity (q : ℝ) s measurableSet_Ici

/-- For each `n`, the integral of the maximum of the accepted rectangles takes finitely many values,
chosen by adapted tests. This uses no measurability of the integral in a parameter, so `ν` is
arbitrary. -/
theorem measurable_stage (ν : Measure ℝ) (n : ℕ) (s : ℝ≥0) :
    Measurable[Filtration.pathRightCont (S := ℝ) Continuous s]
      fun w ↦ ∫⁻ y, ⨆ i ∈ acceptedIndices n s w, rectFun i y ∂ν := by
  let measurableSpaceFinset : MeasurableSpace (Finset ℕ) := ⊤
  have hJ : Measurable[Filtration.pathRightCont (S := ℝ) Continuous s] (acceptedIndices n s) := by
    refine @measurable_to_countable' _ _ _ _ (Filtration.pathRightCont (S := ℝ) Continuous s) _ fun J ↦ ?_
    have h : acceptedIndices n s ⁻¹' {J} = ⋂ i : ℕ, {w | (i < n ∧ w ∈ accepted s i) ↔ i ∈ J} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, mem_acceptedIndices, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [h]
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hi : i < n <;> by_cases hiJ : i ∈ J
    · simpa [hi, hiJ] using measurableSet_accepted s i
    · have hc : {w | (i < n ∧ w ∈ accepted s i) ↔ i ∈ J} = (accepted s i)ᶜ := by
        ext w
        simp [hi, hiJ]
      rw [hc]
      exact (measurableSet_accepted s i).compl
    · simp [hi, hiJ]
    · simp [hi, hiJ]
  exact (measurable_from_top (f := fun J : Finset ℕ ↦ ∫⁻ y, ⨆ i ∈ J, rectFun i y ∂ν)).comp hJ

/-- The version `read ν` of the clock is adapted to the right-continuous filtration of the paths,
for every measure `ν`. -/
theorem adapted (ν : Measure ℝ) : Adapted (Filtration.pathRightCont Continuous) (read ν) :=
  fun s ↦ Measurable.iSup fun n ↦ measurable_stage ν n s

/-- For a good path, an accepted rectangle lies below the occupation density. -/
theorem rectFun_le_of_mem_accepted {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) {s : ℝ≥0} {i : ℕ}
    (hi : w ∈ accepted s i) (y : ℝ) : rectFun i y ≤ ENNReal.ofReal (Internal.LocalTime.occDensity y s w) := by
  by_cases hy : y ∈ Set.Ioo ((rect i).1 : ℝ) (rect i).2.1
  · rw [rectFun, Set.indicator_of_mem hy]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    obtain ⟨q, hz, hzI⟩ := Rat.denseRange_cast (𝕜 := ℝ).exists_mem_open
      ((isOpen_lt (Internal.LocalTime.continuous_occDensity_spatial hw s) continuous_const).inter isOpen_Ioo) ⟨y, hlt, hy⟩
    exact absurd (hi q hzI) (not_le.2 hz)
  · rw [rectFun, Set.indicator_of_notMem hy]
    exact zero_le

/-- For a good path, every value of the occupation density is approached from below by accepted
rectangles. -/
theorem exists_mem_accepted_lt {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) {s : ℝ≥0} {y : ℝ} {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (Internal.LocalTime.occDensity y s w)) : ∃ i, w ∈ accepted s i ∧ c < rectFun i y := by
  obtain ⟨h, _, hch, hh⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
  have hh' : (h : ℝ) < Internal.LocalTime.occDensity y s w := (ENNReal.ofReal_lt_ofReal_iff'.1 hh).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (Internal.LocalTime.continuous_occDensity_spatial hw s)) y hh'
  obtain ⟨a, ha, hay⟩ := exists_rat_btwn (sub_lt_self y hε)
  obtain ⟨b, hyb, hb⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
  obtain ⟨i, hi⟩ := rect_surjective (a, b, h)
  refine ⟨i, fun q hq ↦ ?_, ?_⟩
  · rw [hi] at hq ⊢
    refine (hball ?_ : (h : ℝ) < Internal.LocalTime.occDensity q s w).le
    rw [Real.ball_eq_Ioo]
    exact ⟨ha.trans hq.1, hq.2.trans hb⟩
  · have hy : y ∈ Set.Ioo ((rect i).1 : ℝ) (rect i).2.1 := by
      rw [hi]
      exact ⟨hay, hyb⟩
    rw [rectFun, Set.indicator_of_mem hy, hi]
    exact hch

/-- For a good path, the occupation density is the supremum of the accepted rectangles. -/
theorem iSup_acceptedIndices_eq {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) (s : ℝ≥0) (y : ℝ) :
    ⨆ n, ⨆ i ∈ acceptedIndices n s w, rectFun i y = ENNReal.ofReal (Internal.LocalTime.occDensity y s w) := by
  refine le_antisymm (iSup_le fun n ↦ iSup₂_le fun i hi ↦
    rectFun_le_of_mem_accepted hw (mem_acceptedIndices.1 hi).2 y) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨i, hi, hci⟩ := exists_mem_accepted_lt hw hc
  exact hci.trans_le (le_iSup_of_le (i + 1) (le_iSup₂_of_le i (mem_acceptedIndices.2 ⟨i.lt_succ_self, hi⟩) le_rfl))

/-- For every path with a continuous occupation density, `read ν` is the clock `∫ L_s^y ν(dy)` of
the canonical density, at all times together and for every measure `ν`. -/
theorem correct (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w) (s : ℝ≥0) :
    read ν s w = levelClock ν Internal.LocalTime.occDensity s w := by
  have hmeas (n : ℕ) : Measurable fun y ↦ ⨆ i ∈ acceptedIndices n s w, rectFun i y :=
    Measurable.iSup fun i ↦ Measurable.iSup fun _ ↦ measurable_const.indicator measurableSet_Ioo
  have hmono : Monotone fun n y ↦ ⨆ i ∈ acceptedIndices n s w, rectFun i y := fun m n hmn y ↦
    biSup_mono fun i hi ↦ mem_acceptedIndices.2
      ⟨(mem_acceptedIndices.1 hi).1.trans_le hmn, (mem_acceptedIndices.1 hi).2⟩
  rw [read, levelClock, ← lintegral_iSup hmeas hmono]
  exact lintegral_congr fun y ↦ iSup_acceptedIndices_eq hw s y

end ClockVersion

/-- Check of `IsContinuousOccupationDensity`: for all starting points together, it is the notion of
Chapter 29. -/
theorem isOccupationDensityField_iff_forall {W : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} :
    IsOccupationDensityField W L ↔ ∀ x, IsContinuousOccupationDensity (W x) (fun t ω ↦ ω.1 t) L :=
  ⟨fun h x ↦ ⟨h.ae_nonneg x, h.ae_continuous x, h.ae_map_eq_withDensity x⟩,
    fun h ↦ ⟨fun x ↦ (h x).ae_nonneg, fun x ↦ (h x).ae_continuous, fun x ↦ (h x).ae_map_eq_withDensity⟩⟩

end Kallenberg.Internal.OneDimensionalDiffusions
