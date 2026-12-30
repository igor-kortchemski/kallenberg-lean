/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EndLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.SplitLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.OneMirror
-- `import all` for the private `closure_eq_Ici_of_interior_eq_Ioi`
import all Kallenberg.Internal.OneDimensionalDiffusions.EndLimit
-- `import all` for the private `eval_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
-- `import all` for the private `isAbsorbingPoint_of_not_isAccessiblePoint`, `lt_of_interior_eq_Ioo`, `measurableSet_eventuallyEq_atTop_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.SplitLimit
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Absorbing endpoints and eventual equality

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Theorem 33.15, case `[0, ∞)`, for a half-line with endpoint `l`: if `l` is
accessible and absorbing, then almost surely `X_t = l` for all large `t`. -/
theorem ae_eventually_eq_of_isAbsorbingPoint_halfLine (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), ∀ᶠ t in atTop, ω.1 t = (l : EReal) := by
  by_cases hxl : x = l
  · subst x
    have hbeam : ∀ᵐ ω ∂P (l : EReal), ∀ t, ω.1 t = (l : EReal) := hl'
    exact hbeam.mono fun ω hω => Filter.Eventually.of_forall hω
  · have hcl : closure I = Set.Ici l := closure_eq_Ici_of_interior_eq_Ioi hP.ordConnected hI
    have hxge : l ≤ x := by
      have := hx
      rw [hcl] at this
      exact this
    obtain ⟨ν, hν, -⟩ := existsUnique_isSpeedMeasure hP hs
    have hv : IsTimeChangeMeasure I P ν := hν.toIsTimeChangeMeasure
    have hbase : SpeedSupport.Base I ν :=
      ⟨hP.ordConnected, hP.nonempty_interior, hv.measure_compl_closure, hv.measure_Icc⟩
    obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
    have hterm := EndLimit.terminal hP hv (a := (l : EReal)) (b := ⊤)
      (EReal.coe_le_coe_iff.2 hxge) le_top
      (by
        intro y hy
        rcases hy with hyl | hytop
        · have hy_eq : y = l := EReal.coe_injective hyl
          rw [hy_eq]
          exact ⟨by rw [hcl]; exact le_rfl, hl'⟩
        · exact absurd hytop (EReal.coe_ne_top y))
      (by
        intro y hySing hyIoo
        have hyl : l < y := EReal.coe_lt_coe_iff.1 hyIoo.1
        have hyint : y ∈ interior I := by rw [hI]; exact hyl
        exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hyint hySing)
      hW
    have haeW : ∀ᵐ w ∂W x, ∀ᶠ t in atTop, (TraceContinuity.changed ν w).1 t = (l : EReal) := by
      filter_upwards [hterm, BrownianLevels.start hW x] with w hterm hlevel
      dsimp only at hterm
      have hH_fin : firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal)) < ⊤ := by
        obtain ⟨t, ht⟩ := hlevel.2.2 l
        have hle : firstHitTime (l : EReal) (fun q => (w.1 q : EReal)) ≤ (t : WithTop ℝ≥0) := by
          unfold firstHitTime
          exact sInf_le ⟨t, by simp [ht], rfl⟩
        exact (min_le_left _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
      have hHne : firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal)) ≠ ⊤ := ne_of_lt hH_fin
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hHne
      have hs_untop : (firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal))).untopD 0 = s := by
        rw [← hs, WithTop.untopD_coe]
      have hval : (w.1 s : EReal) = (l : EReal) ∨ (w.1 s : EReal) = ⊤ :=
        TraceExit.eval_pair (a := (l : EReal)) (b := ⊤)
          (u := fun t : ℝ≥0 => (w.1 t : EReal)) (continuous_coe_real_ereal.comp w.2)
          (t := s) (h := hs.symm)
      have hval_l : w.1 s = l := by
        rcases hval with h | h
        · exact EReal.coe_injective h
        · exact absurd h (EReal.coe_ne_top (w.1 s))
      have hwe : w.1 ((firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal))).untopD 0) = l := by
        rw [hs_untop]
        exact hval_l
      have hacc : IsAccessiblePoint I P
          (w.1 ((firstHitTimePair (l : EReal) ⊤ (fun t => (w.1 t : EReal))).untopD 0) : EReal) := by
        rw [hwe]
        exact hl
      have hfin := (hterm hHne).2 hacc
      rwa [hwe] at hfin
    have hlaw := NaturalClock.law hv hbase hW hx
    have hmeas := measurableSet_eventuallyEq_atTop_coe l
    rw [hlaw]
    exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hmeas).2 haeW

/-- [kallenberg2021], Theorem 33.15, case `[0, 1)`, for a bounded interval with endpoints `l < r`:
if `l` is accessible and absorbing and `r` is inaccessible, then `X_t = l` for all large `t`, or
`X_t → r`, with the probabilities `(r - x) / (r - l)` and `(x - l) / (r - l)`. The case `(0, 1]` is
the image under `x ↦ -x`. -/
theorem measure_eventually_eq_and_tendsto_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) (hr : ¬ IsAccessiblePoint I P r) {x : ℝ}
    (hx : x ∈ closure I) :
    P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | Tendsto ω.1 atTop (𝓝 (r : EReal))} = ENNReal.ofReal ((x - l) / (r - l)) := by
  have hlr : l < r := lt_of_interior_eq_Ioo hP hI
  have hr' : IsAbsorbingPoint P (r : EReal) := isAbsorbingPoint_of_not_isAccessiblePoint hP hr
  have hsplit := SplitLimit.split hP hs hI hl' hr' hx
  constructor
  · have h := hsplit l (by simp)
    have heq : {ω : ContinuousPath EReal |
        if IsAccessiblePoint I P (l : EReal) then ∀ᶠ t in atTop, ω.1 t = (l : EReal)
          else Tendsto ω.1 atTop (𝓝 (l : EReal))} =
        {ω : ContinuousPath EReal | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} := by
      ext ω
      simp [hl]
    have hif : (if l = l then (r - x) / (r - l) else (x - l) / (r - l)) = (r - x) / (r - l) := by
      rw [ite_eq_left rfl]
    rw [heq, hif] at h
    exact h
  · have h := hsplit r (by simp)
    have heq : {ω : ContinuousPath EReal |
        if IsAccessiblePoint I P (r : EReal) then ∀ᶠ t in atTop, ω.1 t = (r : EReal)
          else Tendsto ω.1 atTop (𝓝 (r : EReal))} =
        {ω : ContinuousPath EReal | Tendsto ω.1 atTop (𝓝 (r : EReal))} := by
      ext ω
      simp [hr]
    have hif : (if r = l then (r - x) / (r - l) else (x - l) / (r - l)) = (x - l) / (r - l) := by
      rw [ite_eq_right (ne_of_gt hlr)]
    rw [heq, hif] at h
    exact h

/-- [kallenberg2021], Theorem 33.15, case `[0, 1]`, for a bounded interval with endpoints `l < r`:
if both are accessible and absorbing, then `X_t = l` for all large `t`, or `X_t = r` for all large
`t`, with the probabilities `(r - x) / (r - l)` and `(x - l) / (r - l)`. -/
theorem measure_eventually_eq_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsAccessiblePoint I P l) (hl' : IsAbsorbingPoint P l) (hr : IsAccessiblePoint I P r)
    (hr' : IsAbsorbingPoint P r) {x : ℝ} (hx : x ∈ closure I) :
    P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} = ENNReal.ofReal ((r - x) / (r - l)) ∧
      P (x : EReal) {ω | ∀ᶠ t in atTop, ω.1 t = (r : EReal)} = ENNReal.ofReal ((x - l) / (r - l)) := by
  have hlr : l < r := lt_of_interior_eq_Ioo hP hI
  have hsplit := SplitLimit.split hP hs hI hl' hr' hx
  constructor
  · have h := hsplit l (by simp)
    have heq : {ω : ContinuousPath EReal |
        if IsAccessiblePoint I P (l : EReal) then ∀ᶠ t in atTop, ω.1 t = (l : EReal)
          else Tendsto ω.1 atTop (𝓝 (l : EReal))} =
        {ω : ContinuousPath EReal | ∀ᶠ t in atTop, ω.1 t = (l : EReal)} := by
      ext ω
      simp [hl]
    have hif : (if l = l then (r - x) / (r - l) else (x - l) / (r - l)) = (r - x) / (r - l) := by
      rw [ite_eq_left rfl]
    rw [heq, hif] at h
    exact h
  · have h := hsplit r (by simp)
    have heq : {ω : ContinuousPath EReal |
        if IsAccessiblePoint I P (r : EReal) then ∀ᶠ t in atTop, ω.1 t = (r : EReal)
          else Tendsto ω.1 atTop (𝓝 (r : EReal))} =
        {ω : ContinuousPath EReal | ∀ᶠ t in atTop, ω.1 t = (r : EReal)} := by
      ext ω
      simp [hr]
    have hif : (if r = l then (r - x) / (r - l) else (x - l) / (r - l)) = (x - l) / (r - l) := by
      rw [ite_eq_right (ne_of_gt hlr)]
    rw [heq, hif] at h
    exact h

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1]`, for a bounded interval with endpoints `l < r`:
if `l` is reflecting and `r` is accessible and absorbing, then almost surely `X_t = r` for all large
`t`. -/
theorem ae_eventually_eq_of_isReflectingPoint_of_isAbsorbingPoint (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : IsAccessiblePoint I P r) (hr' : IsAbsorbingPoint P r) {x : ℝ}
    (hx : x ∈ closure I) : ∀ᵐ ω ∂P (x : EReal), ∀ᶠ t in atTop, ω.1 t = (r : EReal) := by
  exact OneMirror.right hP hs hI hl hr' hx hr

end Kallenberg.Internal.OneDimensionalDiffusions
