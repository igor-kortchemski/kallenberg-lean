/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundaryLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
-- `import all` for the private `green_eq_zero_of_notMem`
import all Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
import Kallenberg.Internal.OneDimensionalDiffusions.EndpointMeans
import Kallenberg.Internal.OneDimensionalDiffusions.ReflectingMass
import Kallenberg.Internal.OneDimensionalDiffusions.TraceDiffusion
import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula

/-! # Auxiliary results: Complete the measure and match exit data

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open InteriorSpeed
open BoundaryLimit

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- A point with a neighborhood of finite mass is not in the singular set. -/
private lemma not_mem_singularitySet_of_nhds_lt_top {ν : Measure ℝ} {x : ℝ}
    (h : ∃ U ∈ 𝓝 x, ν U < ∞) : x ∉ ν.singularitySet := by
  obtain ⟨U, hU, hlt⟩ := h
  intro hs
  exact hlt.ne (hs U hU)

/-- A continuous real path, viewed in the extended line, never hits `⊥`. -/
private lemma firstHitTime_bot_eq_top {x : ℝ≥0 → EReal} (hx : ∀ t, x t ≠ ⊥) :
    firstHitTime (⊥ : EReal) x = ⊤ := by
  have hPempty : {t : ℝ≥0 | x t = ⊥} = ∅ := by
    ext t
    simp [hx t]
  unfold firstHitTime
  change sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {t : ℝ≥0 | x t = ⊥}) = ⊤
  rw [hPempty, Set.image_empty, sInf_empty]

/-- A continuous real path, viewed in the extended line, never hits `⊤`. -/
private lemma firstHitTime_top_eq_top {x : ℝ≥0 → EReal} (hx : ∀ t, x t ≠ ⊤) :
    firstHitTime (⊤ : EReal) x = ⊤ := by
  have hPempty : {t : ℝ≥0 | x t = ⊤} = ∅ := by
    ext t
    simp [hx t]
  unfold firstHitTime
  change sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {t : ℝ≥0 | x t = ⊤}) = ⊤
  rw [hPempty, Set.image_empty, sInf_empty]

/-- The left endpoint of `closure I`, when finite, lies in `closure I` and not in `interior I`. -/
private lemma endpoint_left_mem {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (hbot : lo ≠ ⊥) :
    lo.toReal ∈ closure I \ interior I := by
  have htop : lo ≠ ⊤ := ne_top_of_lt hlt
  have hcoe : (lo.toReal : EReal) = lo := EReal.coe_toReal htop hbot
  refine ⟨?_, ?_⟩
  · rw [hcl]
    simp only [Set.mem_ofPred_eq, hcoe]
    exact ⟨le_refl lo, hlt.le⟩
  · intro hmem
    have hmem' : (lo.toReal : EReal) ∈ Set.Ioo lo hi := by
      rw [← hint]
      exact ⟨lo.toReal, hmem, rfl⟩
    rw [hcoe] at hmem'
    exact (lt_irrefl lo) hmem'.1

/-- The right endpoint of `closure I`, when finite, lies in `closure I` and not in `interior I`. -/
private lemma endpoint_right_mem {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (htop : hi ≠ ⊤) :
    hi.toReal ∈ closure I \ interior I := by
  have hbot : hi ≠ ⊥ := ne_bot_of_gt hlt
  have hcoe : (hi.toReal : EReal) = hi := EReal.coe_toReal htop hbot
  refine ⟨?_, ?_⟩
  · rw [hcl]
    simp only [Set.mem_ofPred_eq, hcoe]
    exact ⟨hlt.le, le_refl hi⟩
  · intro hmem
    have hmem' : (hi.toReal : EReal) ∈ Set.Ioo lo hi := by
      rw [← hint]
      exact ⟨hi.toReal, hmem, rfl⟩
    rw [hcoe] at hmem'
    exact (lt_irrefl hi) hmem'.2

/-- The mass added at the left endpoint: `∞` if it is absorbing, the reflecting mass if it is
reflecting, and `0` if unbounded. -/
private noncomputable def leftEndMass {m : Measure ℝ}
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) : ℝ≥0∞ := by
  classical
  exact if hbot : lo = ⊥ then 0
  else if habs : IsAbsorbingPoint P lo then ∞
  else
    have he : lo.toReal ∈ closure I \ interior I := endpoint_left_mem hcl hint hlt hbot
    have hrefl : IsReflectingPoint P (lo.toReal : EReal) := by
      have hcoe : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
      have hr : IsReflectingPoint P lo := (isReflectingPoint_iff_not_isAbsorbingPoint hp lo).1.2 habs
      rwa [hcoe]
    (ReflectingMass.atom hp hs hm he hrefl).choose

/-- The mass added at the right endpoint: `∞` if it is absorbing, the reflecting mass if it is
reflecting, and `0` if unbounded. -/
private noncomputable def rightEndMass {m : Measure ℝ}
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) : ℝ≥0∞ := by
  classical
  exact if htop : hi = ⊤ then 0
  else if habs : IsAbsorbingPoint P hi then ∞
  else
    have he : hi.toReal ∈ closure I \ interior I := endpoint_right_mem hcl hint hlt htop
    have hrefl : IsReflectingPoint P (hi.toReal : EReal) := by
      have hcoe : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
      have hr : IsReflectingPoint P hi := (isReflectingPoint_iff_not_isAbsorbingPoint hp hi).1.2 habs
      rwa [hcoe]
    (ReflectingMass.atom hp hs hm he hrefl).choose

/-- The measure obtained from the interior speed measure by adding the endpoint atoms. -/
private noncomputable def matchedMeasure {m : Measure ℝ}
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) : Measure ℝ :=
  m + leftEndMass hp hs hm hcl hint hlt • Measure.dirac lo.toReal
    + rightEndMass hp hs hm hcl hint hlt • Measure.dirac hi.toReal

/-- In the reflecting case, the left endpoint mass is the chosen reflecting mass. -/
private lemma left_refl_of_not_absorbing (hp : IsRegularDiffusion I P) {lo hi : EReal}
    (hlt : lo < hi) (hbot : lo ≠ ⊥) (hnot : ¬ IsAbsorbingPoint P lo) :
    IsReflectingPoint P (lo.toReal : EReal) := by
  have hcoe : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
  have hr : IsReflectingPoint P lo := (isReflectingPoint_iff_not_isAbsorbingPoint hp lo).1.2 hnot
  rwa [hcoe]

/-- In the reflecting case, the right endpoint mass is the chosen reflecting mass. -/
private lemma right_refl_of_not_absorbing (hp : IsRegularDiffusion I P) {lo hi : EReal}
    (hlt : lo < hi) (htop : hi ≠ ⊤) (hnot : ¬ IsAbsorbingPoint P hi) :
    IsReflectingPoint P (hi.toReal : EReal) := by
  have hcoe : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
  have hr : IsReflectingPoint P hi := (isReflectingPoint_iff_not_isAbsorbingPoint hp hi).1.2 hnot
  rwa [hcoe]

private lemma leftEndMass_eq_zero (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (hbot : lo = ⊥) :
    leftEndMass hp hs hm hcl hint hlt = 0 := by
  simp [leftEndMass, hbot]

private lemma leftEndMass_eq_top (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (hbot : lo ≠ ⊥)
    (habs : IsAbsorbingPoint P lo) :
    leftEndMass hp hs hm hcl hint hlt = ∞ := by
  simp [leftEndMass, hbot, habs]

private lemma leftEndMass_eq_choose (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (hbot : lo ≠ ⊥)
    (hnot : ¬ IsAbsorbingPoint P lo) :
    leftEndMass hp hs hm hcl hint hlt =
      ((ReflectingMass.atom hp hs hm (endpoint_left_mem hcl hint hlt hbot)
        (left_refl_of_not_absorbing hp hlt hbot hnot)).choose : ℝ≥0∞) := by
  simp [leftEndMass, hbot, hnot]

private lemma rightEndMass_eq_zero (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (htop : hi = ⊤) :
    rightEndMass hp hs hm hcl hint hlt = 0 := by
  simp [rightEndMass, htop]

private lemma rightEndMass_eq_top (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (htop : hi ≠ ⊤)
    (habs : IsAbsorbingPoint P hi) :
    rightEndMass hp hs hm hcl hint hlt = ∞ := by
  simp [rightEndMass, htop, habs]

private lemma rightEndMass_eq_choose (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (htop : hi ≠ ⊤)
    (hnot : ¬ IsAbsorbingPoint P hi) :
    rightEndMass hp hs hm hcl hint hlt =
      ((ReflectingMass.atom hp hs hm (endpoint_right_mem hcl hint hlt htop)
        (right_refl_of_not_absorbing hp hlt htop hnot)).choose : ℝ≥0∞) := by
  simp [rightEndMass, htop, hnot]

/-- The constructed measure is supported on the closure of `I`. -/
private lemma matchedMeasure_compl_closure (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) :
    matchedMeasure hp hs hm hcl hint hlt (closure I)ᶜ = 0 := by
  have hmc : m (closure I)ᶜ = 0 := hm.1.2.2.1
  rw [matchedMeasure, Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  have hleft : leftEndMass hp hs hm hcl hint hlt • ((closure I)ᶜ).indicator (1 : ℝ → ℝ≥0∞) lo.toReal = 0 := by
    by_cases hbot : lo = ⊥
    · rw [leftEndMass_eq_zero hp hs hm hcl hint hlt hbot, zero_smul]
    · have hmem : lo.toReal ∈ closure I := (endpoint_left_mem hcl hint hlt hbot).1
      rw [Set.indicator_of_notMem (by simpa using hmem), smul_zero]
  have hright : rightEndMass hp hs hm hcl hint hlt • ((closure I)ᶜ).indicator (1 : ℝ → ℝ≥0∞) hi.toReal = 0 := by
    by_cases htop : hi = ⊤
    · rw [rightEndMass_eq_zero hp hs hm hcl hint hlt htop, zero_smul]
    · have hmem : hi.toReal ∈ closure I := (endpoint_right_mem hcl hint hlt htop).1
      rw [Set.indicator_of_notMem (by simpa using hmem), smul_zero]
  rw [hmc, hleft, hright]
  simp

/-- The constructed measure agrees with the interior speed measure on the interior of `I`. -/
private lemma matchedMeasure_restrict_interior (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) :
    (matchedMeasure hp hs hm hcl hint hlt).restrict (interior I) = m := by
  classical
  have hae : ∀ᵐ y ∂m, y ∈ interior I := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ∈ interior I} = (interior I)ᶜ := by ext y; simp
    rw [hset]
    exact hm.2.1
  have hmrestrict : m.restrict (interior I) = m := Measure.restrict_eq_self_of_ae_mem hae
  conv_rhs => rw [← hmrestrict]
  rw [matchedMeasure, Measure.restrict_add, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul]
  have hleft : (Measure.dirac lo.toReal).restrict (interior I) = 0 ∨ leftEndMass hp hs hm hcl hint hlt = 0 := by
    by_cases hbot : lo = ⊥
    · exact Or.inr (leftEndMass_eq_zero hp hs hm hcl hint hlt hbot)
    · left
      rw [MeasureTheory.restrict_dirac]
      have hmem : lo.toReal ∉ interior I := (endpoint_left_mem hcl hint hlt hbot).2
      simp [hmem]
  have hright : (Measure.dirac hi.toReal).restrict (interior I) = 0 ∨ rightEndMass hp hs hm hcl hint hlt = 0 := by
    by_cases htop : hi = ⊤
    · exact Or.inr (rightEndMass_eq_zero hp hs hm hcl hint hlt htop)
    · left
      rw [MeasureTheory.restrict_dirac]
      have hmem : hi.toReal ∉ interior I := (endpoint_right_mem hcl hint hlt htop).2
      simp [hmem]
  rcases hleft with hleft | hleft
  · rw [hleft, smul_zero, add_zero]
    rcases hright with hright | hright
    · rw [hright, smul_zero, add_zero]
    · rw [hright, zero_smul, add_zero]
  · rw [hleft, zero_smul, add_zero]
    rcases hright with hright | hright
    · rw [hright, smul_zero, add_zero]
    · rw [hright, zero_smul, add_zero]

/-- On measurable subsets of the interior, the constructed measure equals the interior speed
measure. -/
private lemma matchedMeasure_apply_of_subset_interior (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ interior I) :
    matchedMeasure hp hs hm hcl hint hlt S = m S := by
  have h := congrArg (fun ν : Measure ℝ => ν S) (matchedMeasure_restrict_interior hp hs hm hcl hint hlt)
  rw [Measure.restrict_apply hS, Set.inter_eq_left.2 hsub] at h
  exact h

/-- A point of `closure I` which is not interior is the left or right endpoint of `closure I`. -/
private lemma eq_left_or_right_of_mem {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi)
    {e : ℝ} (he : e ∈ closure I \ interior I) :
    ((e : EReal) = lo ∧ lo ≠ ⊥ ∧ e = lo.toReal) ∨
      ((e : EReal) = hi ∧ hi ≠ ⊤ ∧ e = hi.toReal) := by
  have hIcc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := he.1
    rwa [hcl] at h
  have hnotIoo : (e : EReal) ∉ Set.Ioo lo hi := by
    intro hmem
    have hmem' : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
    obtain ⟨y, hy, hye⟩ := hmem'
    have hye' : y = e := EReal.coe_injective hye
    rw [hye'] at hy
    exact he.2 hy
  rcases lt_or_eq_of_le hIcc.1 with hlt | heq
  · right
    have hge : (e : EReal) ≤ hi := hIcc.2
    have heq_hi : (e : EReal) = hi := by
      by_contra hne
      exact hnotIoo ⟨hlt, lt_of_le_of_ne hge hne⟩
    have htop : hi ≠ ⊤ := by
      intro h
      exact (EReal.coe_ne_top e) (heq_hi.trans h)
    refine ⟨heq_hi, htop, ?_⟩
    rw [← heq_hi, EReal.toReal_coe]
  · left
    have hbot : lo ≠ ⊥ := by
      intro h
      exact (EReal.coe_ne_bot e) (heq.symm.trans h)
    refine ⟨heq.symm, hbot, ?_⟩
    rw [heq, EReal.toReal_coe]

/-- The measure of a set under the constructed measure, separated into the interior part and the two
endpoint atoms. -/
private lemma matchedMeasure_apply (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (S : Set ℝ) :
    matchedMeasure hp hs hm hcl hint hlt S =
      m S + leftEndMass hp hs hm hcl hint hlt • Measure.dirac lo.toReal S
        + rightEndMass hp hs hm hcl hint hlt • Measure.dirac hi.toReal S := by
  rw [matchedMeasure, Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]

/-- A finite scalar multiple of a Dirac measure has finite mass on every set. -/
private lemma smul_dirac_apply_lt_top {c : ℝ≥0∞} (hc : c < ∞) (a : ℝ) (S : Set ℝ) :
    c • Measure.dirac a S < ∞ := by
  classical
  rw [Measure.dirac_apply]
  by_cases hmem : a ∈ S
  · rw [Set.indicator_of_mem hmem]
    simpa using hc
  · rw [Set.indicator_of_notMem hmem]
    simp

/-- The constructed measure of the left endpoint is the left endpoint atom. -/
private lemma matchedMeasure_singleton_left (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (hbot : lo ≠ ⊥) :
    matchedMeasure hp hs hm hcl hint hlt {lo.toReal} = leftEndMass hp hs hm hcl hint hlt := by
  classical
  have hnotint : lo.toReal ∉ interior I := (endpoint_left_mem hcl hint hlt hbot).2
  have hm0 : m {lo.toReal} = 0 := by
    refine measure_mono_null ?_ hm.2.1
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    exact hnotint
  have hR0 : rightEndMass hp hs hm hcl hint hlt • Measure.dirac hi.toReal {lo.toReal} = 0 := by
    by_cases htop : hi = ⊤
    · rw [rightEndMass_eq_zero hp hs hm hcl hint hlt htop, zero_smul]
    · have hne : hi.toReal ≠ lo.toReal := by
        intro h
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have : hi = lo := by rw [← hcoe_hi, ← hcoe_lo, h]
        exact (ne_of_gt hlt) this
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hne])]
      simp
  rw [matchedMeasure_apply, hm0, hR0, add_zero, zero_add]
  rw [Measure.dirac_apply, Set.indicator_of_mem (by simp)]
  simp

/-- The constructed measure of the right endpoint is the right endpoint atom. -/
private lemma matchedMeasure_singleton_right (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) (htop : hi ≠ ⊤) :
    matchedMeasure hp hs hm hcl hint hlt {hi.toReal} = rightEndMass hp hs hm hcl hint hlt := by
  classical
  have hnotint : hi.toReal ∉ interior I := (endpoint_right_mem hcl hint hlt htop).2
  have hm0 : m {hi.toReal} = 0 := by
    refine measure_mono_null ?_ hm.2.1
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    exact hnotint
  have hL0 : leftEndMass hp hs hm hcl hint hlt • Measure.dirac lo.toReal {hi.toReal} = 0 := by
    by_cases hbot : lo = ⊥
    · rw [leftEndMass_eq_zero hp hs hm hcl hint hlt hbot, zero_smul]
    · have hne : lo.toReal ≠ hi.toReal := by
        intro h
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have : hi = lo := by rw [← hcoe_hi, ← hcoe_lo, h]
        exact (ne_of_gt hlt) this
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hne])]
      simp
  rw [matchedMeasure_apply, hm0, hL0, zero_add, zero_add]
  rw [Measure.dirac_apply, Set.indicator_of_mem (by simp)]
  simp

/-- The integral against a measure with two Dirac atoms splits into the integral against the base
measure and the two atoms. -/
private lemma setLIntegral_endpointMeasure {m : Measure ℝ} {L R : ℝ≥0∞} {c d : ℝ} {f : ℝ → ℝ≥0∞}
    (s : Set ℝ) :
    ∫⁻ y in s, f y ∂(m + L • Measure.dirac c + R • Measure.dirac d) =
      ∫⁻ y in s, f y ∂m + L • s.indicator f c + R • s.indicator f d := by
  classical
  rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul]
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have hdirac (z : ℝ) : ∫⁻ y, f y ∂(Measure.dirac z).restrict s = s.indicator f z := by
    rw [MeasureTheory.restrict_dirac]
    by_cases hz : z ∈ s
    · rw [ite_eq_left hz, lintegral_dirac, Set.indicator_of_mem hz]
    · rw [ite_eq_right hz]; simp [Set.indicator_of_notMem hz]
  rw [hdirac c, hdirac d]

/-- The first moment of the constructed measure is finite near a finite endpoint of `I`. -/
private lemma matchedMeasure_moment (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {e : ℝ} (he : e ∈ I \ interior I) :
    ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂(matchedMeasure hp hs hm hcl hint hlt) < ∞ := by
  classical
  obtain ⟨U0, hU0, hU0fin⟩ := exists_lintegral_enorm_sub_lt_top_of_mem_diff_interior hp hm he
  have he_cl : e ∈ closure I \ interior I := ⟨subset_closure he.1, he.2⟩
  rcases eq_left_or_right_of_mem hcl hint he_cl with ⟨heqL, hbot, rfl⟩ | ⟨heqR, htop, rfl⟩
  · -- left endpoint
    let V : Set ℝ := if hi = ⊤ then Set.univ else Set.Iio ((lo.toReal + hi.toReal) / 2)
    have hV : V ∈ 𝓝 lo.toReal := by
      by_cases htop : hi = ⊤
      · simp [V, htop]
      · have hlt' : lo.toReal < (lo.toReal + hi.toReal) / 2 := by
          have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
          have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
          have hlo_hi : lo.toReal < hi.toReal := by
            exact EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
          linarith
        rw [show V = Set.Iio ((lo.toReal + hi.toReal) / 2) by simp [V, htop]]
        exact isOpen_Iio.mem_nhds hlt'
    refine ⟨U0 ∩ V, Filter.inter_mem hU0 hV, ?_⟩
    rw [matchedMeasure, setLIntegral_endpointMeasure]
    have hm_fin : ∫⁻ y in U0 ∩ V, ‖y - lo.toReal‖ₑ ∂m < ∞ :=
      (lintegral_mono_set Set.inter_subset_left).trans_lt hU0fin
    have hL0 : leftEndMass hp hs hm hcl hint hlt •
        (U0 ∩ V).indicator (fun y => ‖y - lo.toReal‖ₑ) lo.toReal = 0 := by
      have hmem : lo.toReal ∈ U0 ∩ V := ⟨mem_of_mem_nhds hU0, mem_of_mem_nhds hV⟩
      rw [Set.indicator_of_mem hmem]
      simp
    have hR0 : rightEndMass hp hs hm hcl hint hlt •
        (U0 ∩ V).indicator (fun y => ‖y - lo.toReal‖ₑ) hi.toReal = 0 := by
      by_cases htop : hi = ⊤
      · rw [rightEndMass_eq_zero hp hs hm hcl hint hlt htop, zero_smul]
      · have hnotV : hi.toReal ∉ V := by
          have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
          have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
          have hlo_hi : lo.toReal < hi.toReal := by
            exact EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
          have hmid : (lo.toReal + hi.toReal) / 2 < hi.toReal := by linarith
          rw [show V = Set.Iio ((lo.toReal + hi.toReal) / 2) by simp [V, htop]]
          exact not_lt.2 hmid.le
        have hnotU : hi.toReal ∉ U0 ∩ V := fun h => hnotV h.2
        rw [Set.indicator_of_notMem hnotU, smul_zero]
    rw [hL0, hR0, add_zero, add_zero]
    exact hm_fin
  · -- right endpoint
    let V : Set ℝ := if lo = ⊥ then Set.univ else Set.Ioi ((lo.toReal + hi.toReal) / 2)
    have hV : V ∈ 𝓝 hi.toReal := by
      by_cases hbot : lo = ⊥
      · simp [V, hbot]
      · have hlt' : (lo.toReal + hi.toReal) / 2 < hi.toReal := by
          have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
          have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
          have hlo_hi : lo.toReal < hi.toReal := by
            exact EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
          linarith
        rw [show V = Set.Ioi ((lo.toReal + hi.toReal) / 2) by simp [V, hbot]]
        exact isOpen_Ioi.mem_nhds hlt'
    refine ⟨U0 ∩ V, Filter.inter_mem hU0 hV, ?_⟩
    rw [matchedMeasure, setLIntegral_endpointMeasure]
    have hm_fin : ∫⁻ y in U0 ∩ V, ‖y - hi.toReal‖ₑ ∂m < ∞ :=
      (lintegral_mono_set Set.inter_subset_left).trans_lt hU0fin
    have hR0 : rightEndMass hp hs hm hcl hint hlt •
        (U0 ∩ V).indicator (fun y => ‖y - hi.toReal‖ₑ) hi.toReal = 0 := by
      have hmem : hi.toReal ∈ U0 ∩ V := ⟨mem_of_mem_nhds hU0, mem_of_mem_nhds hV⟩
      rw [Set.indicator_of_mem hmem]
      simp
    have hL0 : leftEndMass hp hs hm hcl hint hlt •
        (U0 ∩ V).indicator (fun y => ‖y - hi.toReal‖ₑ) lo.toReal = 0 := by
      by_cases hbot : lo = ⊥
      · rw [leftEndMass_eq_zero hp hs hm hcl hint hlt hbot, zero_smul]
      · have hnotV : lo.toReal ∉ V := by
          have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
          have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
          have hlo_hi : lo.toReal < hi.toReal := by
            exact EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
          have hmid : lo.toReal < (lo.toReal + hi.toReal) / 2 := by linarith
          rw [show V = Set.Ioi ((lo.toReal + hi.toReal) / 2) by simp [V, hbot]]
          exact not_lt.2 hmid.le
        have hnotU : lo.toReal ∉ U0 ∩ V := fun h => hnotV h.2
        rw [Set.indicator_of_notMem hnotU, smul_zero]
    rw [hL0, hR0, add_zero, add_zero]
    exact hm_fin

/-- A finite endpoint of `I` which does not belong to `I` is absorbing, hence singular for the
constructed measure. -/
private lemma matchedMeasure_mem_singularitySet_of_notMem (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {e : ℝ} (he : e ∈ closure I \ I) :
    e ∈ (matchedMeasure hp hs hm hcl hint hlt).singularitySet := by
  classical
  have he_ci : e ∈ closure I \ interior I := ⟨he.1, fun h => he.2 (interior_subset h)⟩
  have hnotmem : (e : EReal) ∉ ((↑) '' I : Set EReal) := by
    intro h
    obtain ⟨x, hx, hxe⟩ := h
    have hxe' : x = e := EReal.coe_injective hxe
    rw [hxe'] at hx
    exact he.2 hx
  have habs : IsAbsorbingPoint P (e : EReal) := hp.toIsDiffusion.ae_eq_of_notMem (e : EReal) hnotmem
  refine fun U hU => ?_
  rcases eq_left_or_right_of_mem hcl hint he_ci with ⟨heqL, hbot, rfl⟩ | ⟨heqR, htop, rfl⟩
  · have habsL : IsAbsorbingPoint P lo := by rwa [heqL] at habs
    have hsingle : matchedMeasure hp hs hm hcl hint hlt {lo.toReal} = ∞ := by
      rw [matchedMeasure_singleton_left hp hs hm hcl hint hlt hbot,
        leftEndMass_eq_top hp hs hm hcl hint hlt hbot habsL]
    have hle : (∞ : ℝ≥0∞) ≤ matchedMeasure hp hs hm hcl hint hlt U := by
      rw [← hsingle]
      exact measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU))
    exact top_le_iff.1 hle
  · have habsR : IsAbsorbingPoint P hi := by rwa [heqR] at habs
    have hsingle : matchedMeasure hp hs hm hcl hint hlt {hi.toReal} = ∞ := by
      rw [matchedMeasure_singleton_right hp hs hm hcl hint hlt htop,
        rightEndMass_eq_top hp hs hm hcl hint hlt htop habsR]
    have hle : (∞ : ℝ≥0∞) ≤ matchedMeasure hp hs hm hcl hint hlt U := by
      rw [← hsingle]
      exact measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU))
    exact top_le_iff.1 hle

/-- The left endpoint atom is finite when the left endpoint is reflecting. -/
private lemma leftEndMass_lt_top_of_reflecting (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (hbot : lo ≠ ⊥) (hnot : ¬ IsAbsorbingPoint P lo) :
    leftEndMass hp hs hm hcl hint hlt < ∞ := by
  rw [leftEndMass_eq_choose hp hs hm hcl hint hlt hbot hnot]
  exact ENNReal.coe_lt_top

/-- The right endpoint atom is finite when the right endpoint is reflecting. -/
private lemma rightEndMass_lt_top_of_reflecting (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (htop : hi ≠ ⊤) (hnot : ¬ IsAbsorbingPoint P hi) :
    rightEndMass hp hs hm hcl hint hlt < ∞ := by
  rw [rightEndMass_eq_choose hp hs hm hcl hint hlt htop hnot]
  exact ENNReal.coe_lt_top

/-- At a reflecting left endpoint, the constructed measure is locally finite. -/
private lemma matchedMeasure_finite_nhds_of_reflecting_left (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (hbot : lo ≠ ⊥) (hnot : ¬ IsAbsorbingPoint P lo) :
    ∃ U ∈ 𝓝 lo.toReal, matchedMeasure hp hs hm hcl hint hlt U < ∞ := by
  classical
  have hspec := (ReflectingMass.atom hp hs hm (endpoint_left_mem hcl hint hlt hbot)
    (left_refl_of_not_absorbing hp hlt hbot hnot)).choose_spec
  obtain ⟨U0, hU0, hU0fin⟩ := hspec.1
  let V : Set ℝ := if hi = ⊤ then Set.univ else Set.Iio ((lo.toReal + hi.toReal) / 2)
  have hV : V ∈ 𝓝 lo.toReal := by
    by_cases htop : hi = ⊤
    · simp [V, htop]
    · have hlt' : lo.toReal < (lo.toReal + hi.toReal) / 2 := by
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hlo_hi : lo.toReal < hi.toReal :=
          EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
        linarith
      rw [show V = Set.Iio ((lo.toReal + hi.toReal) / 2) by simp [V, htop]]
      exact isOpen_Iio.mem_nhds hlt'
  refine ⟨U0 ∩ V, Filter.inter_mem hU0 hV, ?_⟩
  rw [matchedMeasure_apply]
  have hm_lt : m (U0 ∩ V) < ∞ := (measure_mono Set.inter_subset_left).trans_lt hU0fin
  have hL_lt : leftEndMass hp hs hm hcl hint hlt •
      Measure.dirac lo.toReal (U0 ∩ V) < ∞ :=
    smul_dirac_apply_lt_top (leftEndMass_lt_top_of_reflecting hp hs hm hcl hint hlt hbot hnot) _ _
  have hR0 : rightEndMass hp hs hm hcl hint hlt • Measure.dirac hi.toReal (U0 ∩ V) = 0 := by
    by_cases htop : hi = ⊤
    · rw [rightEndMass_eq_zero hp hs hm hcl hint hlt htop, zero_smul]
    · have hnotV : hi.toReal ∉ V := by
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hlo_hi : lo.toReal < hi.toReal :=
          EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
        have hmid : (lo.toReal + hi.toReal) / 2 < hi.toReal := by linarith
        rw [show V = Set.Iio ((lo.toReal + hi.toReal) / 2) by simp [V, htop]]
        exact not_lt.2 hmid.le
      have hnotU : hi.toReal ∉ U0 ∩ V := fun h => hnotV h.2
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hnotU), smul_zero]
  rw [hR0, add_zero]
  exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨hm_lt.ne, hL_lt.ne⟩)

/-- At a reflecting right endpoint, the constructed measure is locally finite. -/
private lemma matchedMeasure_finite_nhds_of_reflecting_right (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (htop : hi ≠ ⊤) (hnot : ¬ IsAbsorbingPoint P hi) :
    ∃ U ∈ 𝓝 hi.toReal, matchedMeasure hp hs hm hcl hint hlt U < ∞ := by
  classical
  have hspec := (ReflectingMass.atom hp hs hm (endpoint_right_mem hcl hint hlt htop)
    (right_refl_of_not_absorbing hp hlt htop hnot)).choose_spec
  obtain ⟨U0, hU0, hU0fin⟩ := hspec.1
  let V : Set ℝ := if lo = ⊥ then Set.univ else Set.Ioi ((lo.toReal + hi.toReal) / 2)
  have hV : V ∈ 𝓝 hi.toReal := by
    by_cases hbot : lo = ⊥
    · simp [V, hbot]
    · have hlt' : (lo.toReal + hi.toReal) / 2 < hi.toReal := by
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hlo_hi : lo.toReal < hi.toReal :=
          EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
        linarith
      rw [show V = Set.Ioi ((lo.toReal + hi.toReal) / 2) by simp [V, hbot]]
      exact isOpen_Ioi.mem_nhds hlt'
  refine ⟨U0 ∩ V, Filter.inter_mem hU0 hV, ?_⟩
  rw [matchedMeasure_apply]
  have hm_lt : m (U0 ∩ V) < ∞ := (measure_mono Set.inter_subset_left).trans_lt hU0fin
  have hR_lt : rightEndMass hp hs hm hcl hint hlt •
      Measure.dirac hi.toReal (U0 ∩ V) < ∞ :=
    smul_dirac_apply_lt_top (rightEndMass_lt_top_of_reflecting hp hs hm hcl hint hlt htop hnot) _ _
  have hL0 : leftEndMass hp hs hm hcl hint hlt • Measure.dirac lo.toReal (U0 ∩ V) = 0 := by
    by_cases hbot : lo = ⊥
    · rw [leftEndMass_eq_zero hp hs hm hcl hint hlt hbot, zero_smul]
    · have hnotV : lo.toReal ∉ V := by
        have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
        have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
        have hlo_hi : lo.toReal < hi.toReal :=
          EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo, hcoe_hi]; exact hlt)
        have hmid : lo.toReal < (lo.toReal + hi.toReal) / 2 := by linarith
        rw [show V = Set.Ioi ((lo.toReal + hi.toReal) / 2) by simp [V, hbot]]
        exact not_lt.2 hmid.le
      have hnotU : lo.toReal ∉ U0 ∩ V := fun h => hnotV h.2
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hnotU), smul_zero]
  rw [hL0, add_zero]
  exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨hm_lt.ne, hR_lt.ne⟩)

/-- The mean hitting time of an interior barrier by the time-changed Brownian motion, with an
infinite barrier below, is the integral of the Green function. -/
private lemma brownian_firstHitTime_left {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ}
    (hbase : SpeedSupport.Base I ν) (hW : IsRealBrownianFamily W)
    {e b : ℝ} (he : e ∈ closure I) (heb : e < b) (hb : b ∈ closure I)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (⊥ : EReal) (b : EReal)) :
    (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) (TraceContinuity.changed ν w).1) ∂W e) =
      ∫⁻ y, intervalGreenFunction (⊥ : EReal) (b : EReal) e y ∂ν := by
  have hreal : ∀ᵐ w ∂W e, ∀ t, (TraceContinuity.changed ν w).1 t ≠ ⊥ := by
    filter_upwards [TraceContinuity.paths hbase hW he] with w hw t
    rw [hw.2.1 t]
    exact EReal.coe_ne_bot _
  have hpair : ∀ᵐ w ∂W e, firstHitTimePair (⊥ : EReal) (b : EReal) (TraceContinuity.changed ν w).1 =
      firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 := by
    filter_upwards [hreal] with w hw
    rw [firstHitTimePair, firstHitTime_bot_eq_top hw, min_eq_right le_top]
  calc
    (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) (TraceContinuity.changed ν w).1) ∂W e)
        = ∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) <
            firstHitTimePair (⊥ : EReal) (b : EReal) (TraceContinuity.changed ν w).1},
            1 ∂lebesgueNNReal ∂W e := by
          refine lintegral_congr_ae ?_
          filter_upwards [hpair] with w hw
          rw [← hw, setLIntegral_one, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    _ = ∫⁻ y, intervalGreenFunction (⊥ : EReal) (b : EReal) e y * 1 ∂ν := by
          refine ExitPotential.potential hbase hW bot_le (EReal.coe_le_coe_iff.2 heb.le) hc ?_ measurable_const
          intro y hy
          rcases hy with hbot | hb'
          · exact absurd hbot (EReal.coe_ne_bot y)
          · rw [EReal.coe_injective hb']
            exact hb
    _ = ∫⁻ y, intervalGreenFunction (⊥ : EReal) (b : EReal) e y ∂ν := by
          refine lintegral_congr fun y => ?_
          rw [mul_one]

/-- The mean hitting time of an interior barrier by the time-changed Brownian motion, with an
infinite barrier above, is the integral of the Green function. -/
private lemma brownian_firstHitTime_right {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ}
    (hbase : SpeedSupport.Base I ν) (hW : IsRealBrownianFamily W)
    {e b : ℝ} (he : e ∈ closure I) (hbe : b < e) (hb : b ∈ closure I)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (b : EReal) (⊤ : EReal)) :
    (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) (TraceContinuity.changed ν w).1) ∂W e) =
      ∫⁻ y, intervalGreenFunction (b : EReal) (⊤ : EReal) e y ∂ν := by
  have hreal : ∀ᵐ w ∂W e, ∀ t, (TraceContinuity.changed ν w).1 t ≠ ⊤ := by
    filter_upwards [TraceContinuity.paths hbase hW he] with w hw t
    rw [hw.2.1 t]
    exact EReal.coe_ne_top _
  have hpair : ∀ᵐ w ∂W e, firstHitTimePair (b : EReal) (⊤ : EReal) (TraceContinuity.changed ν w).1 =
      firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 := by
    filter_upwards [hreal] with w hw
    rw [firstHitTimePair, firstHitTime_top_eq_top hw, min_eq_left le_top]
  calc
    (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) (TraceContinuity.changed ν w).1) ∂W e)
        = ∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) <
            firstHitTimePair (b : EReal) (⊤ : EReal) (TraceContinuity.changed ν w).1},
            1 ∂lebesgueNNReal ∂W e := by
          refine lintegral_congr_ae ?_
          filter_upwards [hpair] with w hw
          rw [← hw, setLIntegral_one, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    _ = ∫⁻ y, intervalGreenFunction (b : EReal) (⊤ : EReal) e y * 1 ∂ν := by
          refine ExitPotential.potential hbase hW (EReal.coe_le_coe_iff.2 hbe.le) le_top hc ?_ measurable_const
          intro y hy
          rcases hy with hb' | htop
          · rw [EReal.coe_injective hb']
            exact hb
          · exact absurd htop (EReal.coe_ne_top y)
    _ = ∫⁻ y, intervalGreenFunction (b : EReal) (⊤ : EReal) e y ∂ν := by
          refine lintegral_congr fun y => ?_
          rw [mul_one]

/-- The constructed measure satisfies the static support and finiteness conditions of a speed
measure. -/
private lemma matchedMeasure_base (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi) :
    SpeedSupport.Base I (matchedMeasure hp hs hm hcl hint hlt) := by
  have hconv : Convex ℝ (interior I) := hp.ordConnected.convex.interior
  refine ⟨hp.ordConnected, hp.nonempty_interior, matchedMeasure_compl_closure hp hs hm hcl hint hlt, ?_⟩
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ interior I := fun y hy => hconv.ordConnected.out ha hb hy
  rw [matchedMeasure_apply_of_subset_interior hp hs hm hcl hint hlt measurableSet_Icc hsub]
  exact hm.1.2.2.2 a ha b hb hab

/-- No singular point of the constructed measure lies below an interior barrier, when the left
endpoint is reflecting. -/
private lemma matchedMeasure_singularity_notMem_Ioo_left (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (hbot : lo ≠ ⊥) (hnotabs : ¬ IsAbsorbingPoint P lo) {b : ℝ} (hb : b ∈ interior I) :
    ∀ y ∈ (matchedMeasure hp hs hm hcl hint hlt).singularitySet,
      (y : EReal) ∉ Set.Ioo (⊥ : EReal) (b : EReal) := by
  intro y hy hyIoo
  have hbase := matchedMeasure_base hp hs hm hcl hint hlt
  have hfacts := SpeedSupport.facts hbase
  have hy_cl : y ∈ closure I := hfacts.2.2.2.1 hy
  have hy_notint : y ∉ interior I := Set.disjoint_right.1 hfacts.2.2.1 hy
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  rcases eq_left_or_right_of_mem hcl hint ⟨hy_cl, hy_notint⟩ with ⟨heqL, _, rfl⟩ | ⟨heqR, htop, rfl⟩
  · have hloc := matchedMeasure_finite_nhds_of_reflecting_left hp hs hm hcl hint hlt hbot hnotabs
    exact not_mem_singularitySet_of_nhds_lt_top hloc hy
  · rw [heqR] at hyIoo
    exact (lt_asymm hbIoo.2) hyIoo.2

/-- No singular point of the constructed measure lies above an interior barrier, when the right
endpoint is reflecting. -/
private lemma matchedMeasure_singularity_notMem_Ioo_right (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (htop : hi ≠ ⊤) (hnotabs : ¬ IsAbsorbingPoint P hi) {b : ℝ} (hb : b ∈ interior I) :
    ∀ y ∈ (matchedMeasure hp hs hm hcl hint hlt).singularitySet,
      (y : EReal) ∉ Set.Ioo (b : EReal) (⊤ : EReal) := by
  intro y hy hyIoo
  have hbase := matchedMeasure_base hp hs hm hcl hint hlt
  have hfacts := SpeedSupport.facts hbase
  have hy_cl : y ∈ closure I := hfacts.2.2.2.1 hy
  have hy_notint : y ∉ interior I := Set.disjoint_right.1 hfacts.2.2.1 hy
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  rcases eq_left_or_right_of_mem hcl hint ⟨hy_cl, hy_notint⟩ with ⟨heqL, _, rfl⟩ | ⟨heqR, _, rfl⟩
  · rw [heqL] at hyIoo
    exact (lt_asymm hbIoo.1) hyIoo.1
  · have hloc := matchedMeasure_finite_nhds_of_reflecting_right hp hs hm hcl hint hlt htop hnotabs
    exact not_mem_singularitySet_of_nhds_lt_top hloc hy

/-- The Green-function integral for the left endpoint green function against the constructed
measure. -/
private lemma integral_intervalGreenFunction_bot_left (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (hbot : lo ≠ ⊥) {b : ℝ} (hb : b ∈ interior I) :
    ∫⁻ y, intervalGreenFunction (⊥ : EReal) (b : EReal) lo.toReal y
        ∂(matchedMeasure hp hs hm hcl hint hlt) =
      2 * ‖b - lo.toReal‖ₑ * leftEndMass hp hs hm hcl hint hlt +
        ∫⁻ y in Set.uIoo lo.toReal b, 2 * ‖b - y‖ₑ ∂m := by
  classical
  have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  have hlo_b : lo.toReal < b := by
    exact EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo]; exact hbIoo.1)
  have hb_cl : b ∈ closure I := subset_closure (interior_subset hb)
  have hae_m : ∀ᵐ y ∂m, y ∈ interior I := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ∈ interior I} = (interior I)ᶜ := by ext y; simp
    rw [hset]
    exact hm.2.1
  let g : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (⊥ : EReal) (b : EReal) lo.toReal y
  have hg_e : g lo.toReal = 2 * ‖b - lo.toReal‖ₑ := by
    have hgy : g lo.toReal = ENNReal.ofReal (2 * (b - lo.toReal)) := by
      simp [g, intervalGreenFunction, EReal.toReal_coe]
    rw [hgy, Real.enorm_eq_ofReal_abs, abs_of_pos (sub_pos.2 hlo_b),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  have hg_hi : hi ≠ ⊤ → g hi.toReal = 0 := by
    intro htop
    have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
    have hb_hi : b < hi.toReal :=
      EReal.coe_lt_coe_iff.1 (by rw [hcoe_hi]; exact hbIoo.2)
    have hlo_hi : lo.toReal < hi.toReal := hlo_b.trans hb_hi
    have hgy : g hi.toReal = ENNReal.ofReal (2 * (b - max lo.toReal hi.toReal)) := by
      simp [g, intervalGreenFunction, EReal.toReal_coe]
    rw [hgy, max_eq_right hlo_hi.le]
    exact ENNReal.ofReal_of_nonpos (by linarith)
  have hm_int : ∫⁻ y, g y ∂m = ∫⁻ y in Set.uIoo lo.toReal b, 2 * ‖b - y‖ₑ ∂m := by
    have hcongr : ∀ᵐ y ∂m, g y = (Set.uIoo lo.toReal b).indicator (fun y => 2 * ‖b - y‖ₑ) y := by
      filter_upwards [hae_m] with y hy
      have hyIoo : (y : EReal) ∈ Set.Ioo lo hi := by
        rw [← hint]
        exact ⟨y, hy, rfl⟩
      have hy_gt : lo.toReal < y :=
        EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo]; exact hyIoo.1)
      by_cases hyb : y < b
      · have hmem : y ∈ Set.uIoo lo.toReal b := Set.mem_uIoo_of_lt hy_gt hyb
        rw [Set.indicator_of_mem hmem]
        have hgy : g y = ENNReal.ofReal (2 * (b - y)) := by
          simp [g, intervalGreenFunction, EReal.toReal_coe, max_eq_right hy_gt.le]
        rw [hgy, Real.enorm_eq_ofReal_abs, abs_of_pos (sub_pos.2 hyb),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      · have hge : b ≤ y := le_of_not_gt hyb
        have hnotmem : y ∉ Set.uIoo lo.toReal b := by
          intro hmem
          rw [Set.uIoo_of_le hlo_b.le] at hmem
          exact not_lt_of_ge hge hmem.2
        rw [Set.indicator_of_notMem hnotmem]
        by_cases hyeq : y = b
        · subst y
          simp [g, intervalGreenFunction, EReal.toReal_coe]
        · have hlt' : b < y := lt_of_le_of_ne hge (Ne.symm hyeq)
          have hgy : g y = ENNReal.ofReal (2 * (b - y)) := by
            simp [g, intervalGreenFunction, EReal.toReal_coe, max_eq_right hy_gt.le]
          rw [hgy]
          exact ENNReal.ofReal_of_nonpos (by linarith)
    rw [lintegral_congr_ae hcongr, Set.uIoo_of_le hlo_b.le,
      lintegral_indicator isOpen_Ioo.measurableSet]
  have hsplit : ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt) =
      ∫⁻ y, g y ∂m + leftEndMass hp hs hm hcl hint hlt • g lo.toReal +
        rightEndMass hp hs hm hcl hint hlt • g hi.toReal := by
    rw [matchedMeasure, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  have hRterm : rightEndMass hp hs hm hcl hint hlt • g hi.toReal = 0 := by
    by_cases htop : hi = ⊤
    · rw [rightEndMass_eq_zero hp hs hm hcl hint hlt htop, zero_smul]
    · rw [hg_hi htop, smul_zero]
  change ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt) = _
  rw [hsplit, hm_int, hg_e, hRterm, add_zero, smul_eq_mul, mul_comm, add_comm]

/-- The Green-function integral for the right endpoint green function against the constructed
measure. -/
private lemma integral_intervalGreenFunction_top_right (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    (htop : hi ≠ ⊤) {b : ℝ} (hb : b ∈ interior I) :
    ∫⁻ y, intervalGreenFunction (b : EReal) (⊤ : EReal) hi.toReal y
        ∂(matchedMeasure hp hs hm hcl hint hlt) =
      2 * ‖b - hi.toReal‖ₑ * rightEndMass hp hs hm hcl hint hlt +
        ∫⁻ y in Set.uIoo hi.toReal b, 2 * ‖b - y‖ₑ ∂m := by
  classical
  have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  have hb_hi : b < hi.toReal :=
    EReal.coe_lt_coe_iff.1 (by rw [hcoe_hi]; exact hbIoo.2)
  have hae_m : ∀ᵐ y ∂m, y ∈ interior I := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ∈ interior I} = (interior I)ᶜ := by ext y; simp
    rw [hset]
    exact hm.2.1
  let g : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (b : EReal) (⊤ : EReal) hi.toReal y
  have hg_e : g hi.toReal = 2 * ‖b - hi.toReal‖ₑ := by
    have hgy : g hi.toReal = ENNReal.ofReal (2 * (hi.toReal - b)) := by
      simp [g, intervalGreenFunction, EReal.toReal_coe]
    rw [hgy, Real.enorm_eq_ofReal_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hb_hi),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  have hg_lo : lo ≠ ⊥ → g lo.toReal = 0 := by
    intro hbot
    have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
    have hlo_b : lo.toReal < b :=
      EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo]; exact hbIoo.1)
    have hlo_hi : lo.toReal < hi.toReal := hlo_b.trans hb_hi
    have hgy : g lo.toReal = ENNReal.ofReal (2 * (min hi.toReal lo.toReal - b)) := by
      simp [g, intervalGreenFunction, EReal.toReal_coe]
    rw [hgy, min_eq_right hlo_hi.le]
    exact ENNReal.ofReal_of_nonpos (by linarith)
  have hm_int : ∫⁻ y, g y ∂m = ∫⁻ y in Set.uIoo hi.toReal b, 2 * ‖b - y‖ₑ ∂m := by
    have hcongr : ∀ᵐ y ∂m, g y = (Set.uIoo hi.toReal b).indicator (fun y => 2 * ‖b - y‖ₑ) y := by
      filter_upwards [hae_m] with y hy
      have hyIoo : (y : EReal) ∈ Set.Ioo lo hi := by
        rw [← hint]
        exact ⟨y, hy, rfl⟩
      have hy_lt : y < hi.toReal :=
        EReal.coe_lt_coe_iff.1 (by rw [hcoe_hi]; exact hyIoo.2)
      by_cases hby : b < y
      · have hmem : y ∈ Set.uIoo hi.toReal b := Set.mem_uIoo_of_gt hby hy_lt
        rw [Set.indicator_of_mem hmem]
        have hgy : g y = ENNReal.ofReal (2 * (y - b)) := by
          simp [g, intervalGreenFunction, EReal.toReal_coe, min_eq_right hy_lt.le]
        rw [hgy, Real.enorm_eq_ofReal_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hby),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      · have hyb : y ≤ b := le_of_not_gt hby
        have hnotmem : y ∉ Set.uIoo hi.toReal b := by
          intro hmem
          rw [Set.uIoo_of_ge hb_hi.le] at hmem
          exact not_lt_of_ge hyb hmem.1
        rw [Set.indicator_of_notMem hnotmem]
        by_cases hyeq : y = b
        · subst y
          simp [g, intervalGreenFunction, EReal.toReal_coe]
        · have hlt' : y < b := lt_of_le_of_ne hyb hyeq
          have hgy : g y = ENNReal.ofReal (2 * (y - b)) := by
            simp [g, intervalGreenFunction, EReal.toReal_coe, min_eq_right hy_lt.le]
          rw [hgy]
          exact ENNReal.ofReal_of_nonpos (by linarith)
    rw [lintegral_congr_ae hcongr, Set.uIoo_of_ge hb_hi.le,
      lintegral_indicator isOpen_Ioo.measurableSet]
  have hsplit : ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt) =
      ∫⁻ y, g y ∂m + leftEndMass hp hs hm hcl hint hlt • g lo.toReal +
        rightEndMass hp hs hm hcl hint hlt • g hi.toReal := by
    rw [matchedMeasure, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  have hLterm : leftEndMass hp hs hm hcl hint hlt • g lo.toReal = 0 := by
    by_cases hbot : lo = ⊥
    · rw [leftEndMass_eq_zero hp hs hm hcl hint hlt hbot, zero_smul]
    · rw [hg_lo hbot, smul_zero]
  change ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt) = _
  rw [hsplit, hm_int, hg_e, hLterm, add_zero, smul_eq_mul, mul_comm, add_comm]

/-- At a reflecting left endpoint, the mean passage time of a time-changed Brownian motion based on
the constructed measure matches the atom formula. -/
private lemma passage_eq_left (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQtc : IsTimeChangeMeasure I Q (matchedMeasure hp hs hm hcl hint hlt))
    (hbot : lo ≠ ⊥) (hnotabs : ¬ IsAbsorbingPoint P lo) :
    ∀ b ∈ interior I,
      (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂Q (lo.toReal : EReal)) =
        2 * ‖b - lo.toReal‖ₑ * leftEndMass hp hs hm hcl hint hlt +
          ∫⁻ y in Set.uIoo lo.toReal b, 2 * ‖b - y‖ₑ ∂m := by
  classical
  obtain ⟨W, hW⟩ := Kallenberg.Internal.LocalTime.exists_isRealBrownianFamily
  have hbase := matchedMeasure_base hp hs hm hcl hint hlt
  have he_cl : lo.toReal ∈ closure I := (endpoint_left_mem hcl hint hlt hbot).1
  have hcoe_lo : (lo.toReal : EReal) = lo := EReal.coe_toReal (ne_top_of_lt hlt) hbot
  have hmeasF (b : ℝ) : Measurable fun ω : ContinuousPath EReal =>
      timeToENNReal (firstHitTime (b : EReal) ω.1) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit (b : EReal)).measurable' measurableSet_Ioi
  intro b hb
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  have hlo_b : lo.toReal < b :=
    EReal.coe_lt_coe_iff.1 (by rw [hcoe_lo]; exact hbIoo.1)
  have hb_cl : b ∈ closure I := subset_closure (interior_subset hb)
  have hc := matchedMeasure_singularity_notMem_Ioo_left hp hs hm hcl hint hlt hbot hnotabs hb
  have hlaw := NaturalClock.law hQtc hbase hW he_cl
  rw [hlaw, lintegral_map (hmeasF b) (TraceContinuity.meas (matchedMeasure hp hs hm hcl hint hlt))]
  rw [brownian_firstHitTime_left hbase hW he_cl hlo_b hb_cl hc]
  exact integral_intervalGreenFunction_bot_left hp hs hm hcl hint hlt hbot hb

/-- At a reflecting right endpoint, the mean passage time of a time-changed Brownian motion based on
the constructed measure matches the atom formula. -/
private lemma passage_eq_right (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQtc : IsTimeChangeMeasure I Q (matchedMeasure hp hs hm hcl hint hlt))
    (htop : hi ≠ ⊤) (hnotabs : ¬ IsAbsorbingPoint P hi) :
    ∀ b ∈ interior I,
      (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂Q (hi.toReal : EReal)) =
        2 * ‖b - hi.toReal‖ₑ * rightEndMass hp hs hm hcl hint hlt +
          ∫⁻ y in Set.uIoo hi.toReal b, 2 * ‖b - y‖ₑ ∂m := by
  classical
  obtain ⟨W, hW⟩ := Kallenberg.Internal.LocalTime.exists_isRealBrownianFamily
  have hbase := matchedMeasure_base hp hs hm hcl hint hlt
  have he_cl : hi.toReal ∈ closure I := (endpoint_right_mem hcl hint hlt htop).1
  have hcoe_hi : (hi.toReal : EReal) = hi := EReal.coe_toReal htop (ne_bot_of_gt hlt)
  have hmeasF (b : ℝ) : Measurable fun ω : ContinuousPath EReal =>
      timeToENNReal (firstHitTime (b : EReal) ω.1) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit (b : EReal)).measurable' measurableSet_Ioi
  intro b hb
  have hbIoo : (b : EReal) ∈ Set.Ioo lo hi := by
    rw [← hint]
    exact ⟨b, hb, rfl⟩
  have hb_hi : b < hi.toReal :=
    EReal.coe_lt_coe_iff.1 (by rw [hcoe_hi]; exact hbIoo.2)
  have hb_cl : b ∈ closure I := subset_closure (interior_subset hb)
  have hc := matchedMeasure_singularity_notMem_Ioo_right hp hs hm hcl hint hlt htop hnotabs hb
  have hlaw := NaturalClock.law hQtc hbase hW he_cl
  rw [hlaw, lintegral_map (hmeasF b) (TraceContinuity.meas (matchedMeasure hp hs hm hcl hint hlt))]
  rw [brownian_firstHitTime_right hbase hW he_cl hb_hi hb_cl hc]
  exact integral_intervalGreenFunction_top_right hp hs hm hcl hint hlt htop hb

/-- The interior mean exit time of a time-changed Brownian motion based on the constructed measure
is the integral of the Green function against the interior speed measure. -/
private lemma meanExitTime_Q_eq (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ : IsRegularDiffusion I Q)
    (hQtc : IsTimeChangeMeasure I Q (matchedMeasure hp hs hm hcl hint hlt))
    {a b : ℝ} (ha : a ∈ interior I) (hb : b ∈ interior I) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) :
    meanExitTime Q (a : EReal) (b : EReal) x =
      ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y ∂m := by
  classical
  have hconv : Convex ℝ (interior I) := hp.ordConnected.convex.interior
  have ha_cl : (a : EReal) ∈ closure ((↑) '' I : Set EReal) :=
    subset_closure ⟨a, interior_subset ha, rfl⟩
  have hb_cl : (b : EReal) ∈ closure ((↑) '' I : Set EReal) :=
    subset_closure ⟨b, interior_subset hb, rfl⟩
  have hx_int : x ∈ interior I := hconv.ordConnected.out ha hb ⟨hx.1.le, hx.2.le⟩
  have hx_cl : x ∈ closure I := subset_closure (interior_subset hx_int)
  have hmean := meanExitTime_eq_lintegral_intervalGreenFunction hQ hQtc (Or.inl ⟨ha_cl, hb_cl⟩) hx_cl
    (EReal.coe_le_coe_iff.2 hx.1.le) (EReal.coe_le_coe_iff.2 hx.2.le)
  rw [hmean]
  let g : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (a : EReal) (b : EReal) x y
  have hsupp : ∀ y ∉ interior I, g y = 0 := by
    intro y hy
    refine InteriorSpeed.green_eq_zero_of_notMem hx ?_
    intro hyIoo
    exact hy (hconv.ordConnected.out ha hb ⟨hyIoo.1.le, hyIoo.2.le⟩)
  have hνres := matchedMeasure_restrict_interior hp hs hm hcl hint hlt
  have hcalc : ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt) = ∫⁻ y, g y ∂m := by
    calc ∫⁻ y, g y ∂(matchedMeasure hp hs hm hcl hint hlt)
        = ∫⁻ y, (interior I).indicator g y ∂(matchedMeasure hp hs hm hcl hint hlt) := by
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ interior I
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy, hsupp y hy]
      _ = ∫⁻ y in interior I, g y ∂(matchedMeasure hp hs hm hcl hint hlt) := by
            rw [lintegral_indicator isOpen_interior.measurableSet]
      _ = ∫⁻ y, g y ∂m := by
            rw [hνres]
  exact hcalc

/-- If an endpoint of `I` is absorbing for `P`, the constructed measure charges it with infinite
mass. -/
private lemma matchedMeasure_singleton_eq_top_of_absorbing (hp : IsRegularDiffusion I P)
    (hs : IsOnNaturalScale I P) {m : Measure ℝ} (hm : Interior I P m) {lo hi : EReal}
    (hcl : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc lo hi})
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo lo hi) (hlt : lo < hi)
    {e : ℝ} (he : e ∈ closure I \ interior I) (habs : IsAbsorbingPoint P (e : EReal)) :
    matchedMeasure hp hs hm hcl hint hlt {e} = ∞ := by
  rcases eq_left_or_right_of_mem hcl hint he with ⟨heqL, hbot, rfl⟩ | ⟨heqR, htop, rfl⟩
  · have habsL : IsAbsorbingPoint P lo := by rwa [heqL] at habs
    rw [matchedMeasure_singleton_left hp hs hm hcl hint hlt hbot,
      leftEndMass_eq_top hp hs hm hcl hint hlt hbot habsL]
  · have habsR : IsAbsorbingPoint P hi := by rwa [heqR] at habs
    rw [matchedMeasure_singleton_right hp hs hm hcl hint hlt htop,
      rightEndMass_eq_top hp hs hm hcl hint hlt htop habsR]

namespace MatchedSpeed

/-- A regular diffusion on a natural scale in `I` matches a regular diffusion on a natural scale in
`I` which is a time-changed Brownian motion based on a speed measure. -/
theorem matchLaw (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    ∃ Q : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion I Q ∧ IsOnNaturalScale I Q ∧
      Match I P Q ∧ ∃ ν, IsSpeedMeasure I Q ν := by
  classical
  obtain ⟨m, hm⟩ := InteriorSpeed.build hp hs
  obtain ⟨lo, hi, hlt, -, hint, hcl, -⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  let ν := matchedMeasure hp hs hm hcl hint hlt
  have hν₀ : ν (closure I)ᶜ = 0 := matchedMeasure_compl_closure hp hs hm hcl hint hlt
  have hν_Icc : ∀ a ∈ interior I, ∀ b ∈ interior I, a < b →
      0 < ν (Set.Icc a b) ∧ ν (Set.Icc a b) < ∞ := by
    intro a ha b hb hab
    have hconv : Convex ℝ (interior I) := hp.ordConnected.convex.interior
    have hsub : Set.Icc a b ⊆ interior I := fun y hy => hconv.ordConnected.out ha hb hy
    rw [matchedMeasure_apply_of_subset_interior hp hs hm hcl hint hlt measurableSet_Icc hsub]
    exact hm.1.2.2.2 a ha b hb hab
  have hν_mem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞ := fun e he =>
    matchedMeasure_moment hp hs hm hcl hint hlt (e := e) he
  have hν_not : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet := fun e he =>
    matchedMeasure_mem_singularitySet_of_notMem hp hs hm hcl hint hlt (e := e) he
  obtain ⟨Q, ⟨hQreg, hQnat, hQtc⟩, -⟩ :=
    existsUnique_isRegularDiffusion_of_measure hp.ordConnected hp.nonempty_interior hν₀ hν_Icc hν_mem hν_not
  have hMatch_int : ∀ a ∈ interior I, ∀ b ∈ interior I, ∀ x ∈ Set.Ioo a b,
      meanExitTime P a b x = meanExitTime Q a b x := by
    intro a ha b hb x hx
    rw [meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc hp hm (interior_subset ha) (interior_subset hb) ⟨hx.1.le, hx.2.le⟩]
    rw [meanExitTime_Q_eq hp hs hm hcl hint hlt hQreg hQtc ha hb hx]
  have hMatch_bd : ∀ e ∈ closure I \ interior I,
      (IsAbsorbingPoint P (e : EReal) ↔ IsAbsorbingPoint Q (e : EReal)) ∧
        (IsReflectingPoint P (e : EReal) → ∀ b ∈ interior I,
          (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal)) =
            ∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂Q (e : EReal)) := by
    intro e he
    have hQbeh := EdgeBehavior.behavior hQreg hQtc he
    have hQabs_iff := hQbeh.1
    have hP_to_Q : IsAbsorbingPoint P (e : EReal) → IsAbsorbingPoint Q (e : EReal) := by
      intro hPabs
      apply hQabs_iff.mpr
      intro U hU
      have hsingle : ν {e} = ∞ :=
        matchedMeasure_singleton_eq_top_of_absorbing hp hs hm hcl hint hlt he hPabs
      have hle : (∞ : ℝ≥0∞) ≤ ν U := by
        rw [← hsingle]
        exact measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU))
      exact top_le_iff.1 hle
    have hQ_to_P : IsAbsorbingPoint Q (e : EReal) → IsAbsorbingPoint P (e : EReal) := by
      intro hQabs
      by_contra hPnot
      have hsing : e ∈ ν.singularitySet := hQabs_iff.mp hQabs
      rcases eq_left_or_right_of_mem hcl hint he with ⟨heqL, hbot, rfl⟩ | ⟨heqR, htop, rfl⟩
      · have hnotabs : ¬ IsAbsorbingPoint P lo := by
          intro habs
          apply hPnot
          rw [heqL]
          exact habs
        have hloc := matchedMeasure_finite_nhds_of_reflecting_left hp hs hm hcl hint hlt hbot hnotabs
        exact not_mem_singularitySet_of_nhds_lt_top hloc hsing
      · have hnotabs : ¬ IsAbsorbingPoint P hi := by
          intro habs
          apply hPnot
          rw [heqR]
          exact habs
        have hloc := matchedMeasure_finite_nhds_of_reflecting_right hp hs hm hcl hint hlt htop hnotabs
        exact not_mem_singularitySet_of_nhds_lt_top hloc hsing
    refine ⟨⟨hP_to_Q, hQ_to_P⟩, ?_⟩
    intro hPrefl b hb
    rcases eq_left_or_right_of_mem hcl hint he with ⟨heqL, hbot, rfl⟩ | ⟨heqR, htop, rfl⟩
    · have hnotabs' : ¬ IsAbsorbingPoint P (lo.toReal : EReal) :=
        (isReflectingPoint_iff_not_isAbsorbingPoint hp (lo.toReal : EReal)).1.1 hPrefl
      have hnotabs : ¬ IsAbsorbingPoint P lo := by
        intro habs
        exact hnotabs' (by rwa [heqL])
      let kL : ℝ≥0 := (ReflectingMass.atom hp hs hm (endpoint_left_mem hcl hint hlt hbot)
        (left_refl_of_not_absorbing hp hlt hbot hnotabs)).choose
      have hLval : leftEndMass hp hs hm hcl hint hlt = (kL : ℝ≥0∞) :=
        leftEndMass_eq_choose hp hs hm hcl hint hlt hbot hnotabs
      have hPspec := (ReflectingMass.atom hp hs hm (endpoint_left_mem hcl hint hlt hbot)
        (left_refl_of_not_absorbing hp hlt hbot hnotabs)).choose_spec
      have hPform := hPspec.2 b hb
      have hQform := passage_eq_left hp hs hm hcl hint hlt hQtc hbot hnotabs b hb
      rw [hPform, hQform, hLval]
    · have hnotabs' : ¬ IsAbsorbingPoint P (hi.toReal : EReal) :=
        (isReflectingPoint_iff_not_isAbsorbingPoint hp (hi.toReal : EReal)).1.1 hPrefl
      have hnotabs : ¬ IsAbsorbingPoint P hi := by
        intro habs
        exact hnotabs' (by rwa [heqR])
      let kR : ℝ≥0 := (ReflectingMass.atom hp hs hm (endpoint_right_mem hcl hint hlt htop)
        (right_refl_of_not_absorbing hp hlt htop hnotabs)).choose
      have hRval : rightEndMass hp hs hm hcl hint hlt = (kR : ℝ≥0∞) :=
        rightEndMass_eq_choose hp hs hm hcl hint hlt htop hnotabs
      have hPspec := (ReflectingMass.atom hp hs hm (endpoint_right_mem hcl hint hlt htop)
        (right_refl_of_not_absorbing hp hlt htop hnotabs)).choose_spec
      have hPform := hPspec.2 b hb
      have hQform := passage_eq_right hp hs hm hcl hint hlt hQtc htop hnotabs b hb
      rw [hPform, hQform, hRval]
  have hMatch : Match I P Q := ⟨hMatch_int, hMatch_bd⟩
  have hspeed : IsSpeedMeasure I Q ν := by
    refine { toIsTimeChangeMeasure := hQtc, measure_singleton := ?_ }
    intro e he hQabs
    have hPabs : IsAbsorbingPoint P (e : EReal) := (hMatch_bd e he).1.mpr hQabs
    exact matchedMeasure_singleton_eq_top_of_absorbing hp hs hm hcl hint hlt he hPabs
  exact ⟨Q, hQreg, hQnat, hMatch, ν, hspeed⟩

end MatchedSpeed

end Internal.OneDimensionalDiffusions
end Kallenberg
