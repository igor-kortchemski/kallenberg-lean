/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
public import Kallenberg.Internal.LocalTime.LocalTimeMixtureFunctionals
-- `import all` for the private `measurable_pathMeasure_occDensity`
import all Kallenberg.Internal.LocalTime.LocalTimeMixtureFunctionals
import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Occupation up to a finite clock reading

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace ClockIntegral

/-- Lebesgue measure on `[0, ∞)` of a left-infinite interval `[0, a)`. -/
private lemma lebesgueNNReal_Iio (a : ℝ≥0) : lebesgueNNReal (Set.Iio a) = (a : ℝ≥0∞) := by
  have hzero : lebesgueNNReal ({a} : Set ℝ≥0) = 0 := Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton a
  have hset : Set.Iic a = Set.Iio a ∪ ({a} : Set ℝ≥0) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact lt_or_eq_of_le hx
    · rintro (hx | rfl)
      · exact hx.le
      · exact le_rfl
  have hdisj : Disjoint (Set.Iio a) ({a} : Set ℝ≥0) := by
    rw [Set.disjoint_left]
    intro x hx hxa
    rw [Set.mem_singleton_iff] at hxa
    subst hxa
    exact (lt_irrefl x) hx
  have h := congrArg (fun s : Set ℝ≥0 => lebesgueNNReal s) hset
  rw [measure_union hdisj (measurableSet_singleton a), hzero, add_zero,
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic a] at h
  exact h.symm

/-- Lebesgue measure on `[0, ∞)` of the strict sublevel set of a finite nonnegative clock reading.
-/
private lemma lebesgueNNReal_lt_of_lt_top {a : ℝ≥0∞} (ha : a < ∞) :
    lebesgueNNReal {t : ℝ≥0 | (t : ℝ≥0∞) < a} = a := by
  have hne : a ≠ ∞ := ne_of_lt ha
  let b : ℝ≥0 := a.toNNReal
  have hb : (b : ℝ≥0∞) = a := ENNReal.coe_toNNReal hne
  have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < a} = Set.Iio b := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [← hb, ENNReal.coe_lt_coe]
  rw [hset, lebesgueNNReal_Iio, hb]

/-- Lebesgue measure on `[0, ∞)` of the closed sublevel set of a finite nonnegative clock reading.
-/
private lemma lebesgueNNReal_le_of_lt_top {a : ℝ≥0∞} (ha : a < ∞) :
    lebesgueNNReal {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a} = a := by
  have hne : a ≠ ∞ := ne_of_lt ha
  let b : ℝ≥0 := a.toNNReal
  have hb : (b : ℝ≥0∞) = a := ENNReal.coe_toNNReal hne
  have hset : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a} = Set.Iic b := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rw [← hb, ENNReal.coe_le_coe]
  rw [hset, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic b, hb]

/-- Stieltjes mass of `[0, r]` for a nondecreasing right-continuous path starting at `a 0`. -/
private lemma pathMeasure_Iic {a : ℝ≥0 → ℝ} (ha : Monotone a) (hrc : IsRightContinuous a)
    (r : ℝ≥0) : pathMeasure a (Set.Iic r) = ENNReal.ofReal (a r - a 0) := by
  have hset : Set.Iic r = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 r := by
    ext s
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hs
      by_cases h0 : s = 0
      · exact Or.inl h0
      · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
    · rintro (rfl | hs)
      · exact bot_le
      · exact hs.2
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 r) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_singleton_iff] at hx1
    subst hx1
    exact (lt_irrefl (0 : ℝ≥0)) hx2.1
  rw [hset, measure_union hdisj measurableSet_Ioc,
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha hrc, zero_add,
    Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc ha hrc 0 r]

/-- Measurability in time of the inverse clock capped at a fixed time. -/
private lemma measurable_capInv (ν : Measure ℝ) (w : ContinuousPath ℝ) (s : ℝ≥0) :
    Measurable fun t : ℝ≥0 => min ((ClockInverse.inv ν t w).untopD s) s := by
  have hinv : Measurable fun t : ℝ≥0 => ClockInverse.inv ν t w :=
    (ClockInverse.mono ν w).measurable
  exact (hinv.untopD s).min measurable_const

/-- A path with a continuous occupation density has a clock reading strictly above `t` at a
finite time `r` as soon as `t` is below the clock reading at `r`. -/
private lemma exists_clock_lt_of_lt_levelClock (ν : Measure ℝ) {w : ContinuousPath ℝ}
    (hw : IsOccGood w) {r t : ℝ≥0} (ht : (t : ℝ≥0∞) < levelClock ν occDensity r w) :
    ∃ u : ℝ≥0, u < r ∧ (t : ℝ≥0∞) < levelClock ν occDensity u w := by
  by_contra h
  push Not at h
  refine (not_lt_of_ge ?_) ht
  rw [ClockGrowth.levelClock_left ν hw r]
  exact iSup_le fun u => iSup_le fun hu => h u hu

/-- Below a finite clock reading at `s`, the inverse clock is finite and strictly smaller than
`s`. -/
private lemma inv_lt_of_lt_levelClock (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < levelClock ν occDensity s w) :
    ClockInverse.inv ν t w < (s : WithTop ℝ≥0) := by
  obtain ⟨u, hus, htu⟩ := exists_clock_lt_of_lt_levelClock ν hw ht
  have hle : ClockInverse.inv ν t w ≤ (u : WithTop ℝ≥0) := by
    rw [ClockInverse.eq ν hw t]
    unfold inverseRate debut
    refine sInf_le ?_
    refine ⟨u, ?_, rfl⟩
    exact htu
  exact lt_of_le_of_lt hle (WithTop.coe_lt_coe.2 hus)

/-- Below a clock reading at `r`, the inverse clock at `t` is at most `r`. -/
private lemma inv_le_of_lt_levelClock (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    {r t : ℝ≥0} (ht : (t : ℝ≥0∞) < levelClock ν occDensity r w) :
    ClockInverse.inv ν t w ≤ (r : WithTop ℝ≥0) := by
  obtain ⟨u, hur, htu⟩ := exists_clock_lt_of_lt_levelClock ν hw ht
  have hle : ClockInverse.inv ν t w ≤ (u : WithTop ℝ≥0) := by
    rw [ClockInverse.eq ν hw t]
    unfold inverseRate debut
    refine sInf_le ?_
    refine ⟨u, ?_, rfl⟩
    exact htu
  exact le_trans hle (WithTop.coe_le_coe.2 hur.le)

/-- If the inverse clock at `t` is at most `r`, then the clock reading at `r` bounds `t` from
above, using continuity of the clock on a finite prefix strictly past `r`. -/
private lemma levelClock_le_of_inv_le (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    {s r t : ℝ≥0}
    (hAcont : ContinuousOn (fun q : ℝ≥0 => levelClock ν occDensity q w) (Set.Iic s))
    (hrs : r < s) (hinv : ClockInverse.inv ν t w ≤ (r : WithTop ℝ≥0)) :
    (t : ℝ≥0∞) ≤ levelClock ν occDensity r w := by
  let A : ℝ≥0 → ℝ≥0∞ := fun q => levelClock ν occDensity q w
  have hne : ClockInverse.inv ν t w ≠ ⊤ := by
    intro htop
    rw [htop] at hinv
    exact (WithTop.not_top_le_coe r hinv).elim
  have hcoe : (((ClockInverse.inv ν t w).untopD 0 : ℝ≥0) : WithTop ℝ≥0) =
      ClockInverse.inv ν t w := by
    cases h : ClockInverse.inv ν t w with
    | top => exact absurd h hne
    | coe q => rw [WithTop.untopD_coe]
  have hq_le_r : (ClockInverse.inv ν t w).untopD 0 ≤ r := by
    have := hinv
    rw [← hcoe] at this
    exact WithTop.coe_le_coe.1 this
  let q : ℝ≥0 := (ClockInverse.inv ν t w).untopD 0
  have hcut := ClockGrowth.cut ν hw (s := q) (t := t) hcoe.symm
  rcases lt_or_eq_of_le hq_le_r with hqr | hqr
  · exact le_of_lt (hcut.2.2 r hqr)
  · have hcwa : ContinuousWithinAt A (Set.Iic s) r := hAcont r (le_of_lt hrs)
    have hca : ContinuousAt A r := hcwa.continuousAt (Iic_mem_nhds hrs)
    have htend : Tendsto A (𝓝[>] r) (𝓝 (A r)) :=
      hca.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact le_of_lt (hcut.2.2 u (by simpa [hqr, q] using hu))

/-- For `r < s`, an inverse-clock value at most `r` means that the inverse clock capped at `s`
is at most `r`. -/
private lemma capInv_le_of_inv_le {ν : Measure ℝ} {w : ContinuousPath ℝ} {s r t : ℝ≥0}
    (hinv : ClockInverse.inv ν t w ≤ (r : WithTop ℝ≥0)) :
    min ((ClockInverse.inv ν t w).untopD s) s ≤ r := by
  have hne : ClockInverse.inv ν t w ≠ ⊤ := by
    intro htop
    rw [htop] at hinv
    exact (WithTop.not_top_le_coe r hinv).elim
  have hcoe : (((ClockInverse.inv ν t w).untopD s : ℝ≥0) : WithTop ℝ≥0) =
      ClockInverse.inv ν t w := by
    cases h : ClockInverse.inv ν t w with
    | top => exact absurd h hne
    | coe q => rw [WithTop.untopD_coe]
  have hle : (ClockInverse.inv ν t w).untopD s ≤ r := by
    have := hinv
    rw [← hcoe] at this
    exact WithTop.coe_le_coe.1 this
  exact le_trans (min_le_left _ _) hle

/-- For `r < s`, the inverse clock capped at `s` being at most `r` bounds the inverse clock by
`r`. -/
private lemma inv_le_of_capInv_le {ν : Measure ℝ} {w : ContinuousPath ℝ} {s r t : ℝ≥0}
    (hrs : r < s) (h : min ((ClockInverse.inv ν t w).untopD s) s ≤ r) :
    ClockInverse.inv ν t w ≤ (r : WithTop ℝ≥0) := by
  have hmin := (min_le_iff.1 h)
  have hle : (ClockInverse.inv ν t w).untopD s ≤ r := by
    rcases hmin with hle | hsr
    · exact hle
    · exact (not_lt_of_ge hsr hrs).elim
  have hne : ClockInverse.inv ν t w ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    simp at hle
    exact (not_lt_of_ge hle hrs).elim
  have hcoe : (((ClockInverse.inv ν t w).untopD s : ℝ≥0) : WithTop ℝ≥0) =
      ClockInverse.inv ν t w := by
    cases h' : ClockInverse.inv ν t w with
    | top => exact absurd h' hne
    | coe q => rw [WithTop.untopD_coe]
  rw [← hcoe]
  exact WithTop.coe_le_coe.2 hle

/-- Stieltjes mass of `[0, r]` for the local-time measure of a good path at level `y`. -/
private lemma pathMeasure_occDensity_Iic {w : ContinuousPath ℝ} (hw : IsOccGood w) (y : ℝ)
    (r : ℝ≥0) :
    pathMeasure (fun u : ℝ≥0 => occDensity y u w) (Set.Iic r) =
      ENNReal.ofReal (occDensity y r w) := by
  have hmono : Monotone (fun u : ℝ≥0 => occDensity y u w) :=
    fun a b hab => occDensity_mono hw y hab
  have hrc : IsRightContinuous (fun u : ℝ≥0 => occDensity y u w) :=
    (continuous_occDensity_time hw y).isRightContinuous
  rw [pathMeasure_Iic hmono hrc r, occDensity_zero_time, sub_zero]

/-- The map sending a level to the restriction to `[0, s]` of the local-time measure of a good
path is measurable for the Giry σ-field on measures. -/
private lemma measurable_pathMeasure_occDensity_restrict {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (s : ℝ≥0) :
    Measurable fun y : ℝ =>
      (pathMeasure (fun u : ℝ≥0 => occDensity y u w)).restrict (Set.Iic s) := by
  refine Measure.measurable_measure.2 fun A hA => ?_
  simp only [Measure.restrict_apply hA]
  exact (Measure.measurable_coe (hA.inter measurableSet_Iic)).comp
    (measurable_pathMeasure_occDensity hw)

/-- Integration of `f` against a time path on `[0, s]`, for the local-time measure at level `y`,
reduces to a multiple of `f y` because the measure is carried by the times when the path visits
`y`. -/
private lemma lintegral_restrict_occDensity {w : ContinuousPath ℝ} (hw : IsOccGood w) (y : ℝ)
    (s : ℝ≥0) {f : ℝ → ℝ≥0∞} :
    ∫⁻ u, f (w.1 u) ∂((pathMeasure (fun u : ℝ≥0 => occDensity y u w)).restrict (Set.Iic s)) =
      f y * ENNReal.ofReal (occDensity y s w) := by
  let μy : Measure ℝ≥0 := pathMeasure (fun u : ℝ≥0 => occDensity y u w)
  have hsupp : μy {u : ℝ≥0 | w.1 u = y}ᶜ = 0 :=
    pathMeasure_occDensity_compl_eq_zero_of_isOccGood hw y
  have hsuppr : (μy.restrict (Set.Iic s)) {u : ℝ≥0 | w.1 u = y}ᶜ = 0 := by
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hsupp) zero_le
  have hae : (fun u : ℝ≥0 => f (w.1 u)) =ᵐ[μy.restrict (Set.Iic s)] (fun _ => f y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsuppr] with u hu
    have huy : w.1 u = y := by
      by_contra h
      exact hu h
    simp [huy]
  calc
    ∫⁻ u, f (w.1 u) ∂(μy.restrict (Set.Iic s))
        = ∫⁻ u, f y ∂(μy.restrict (Set.Iic s)) := lintegral_congr_ae hae
    _ = f y * (μy.restrict (Set.Iic s)) Set.univ := lintegral_const _
    _ = f y * μy (Set.Iic s) := by rw [Measure.restrict_apply_univ]
    _ = f y * ENNReal.ofReal (occDensity y s w) := by
        rw [pathMeasure_occDensity_Iic hw y s]

/-- Distributional identity on `[0, s]`: the pushforward of time below the finite clock reading
`A_s` by the inverse clock (capped at `s`) is the mixture of the local-time Stieltjes measures
restricted to `[0, s]`. -/
private lemma measure_invClock_eq_bind_occDensity {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (ν : Measure ℝ) (s : ℝ≥0) (hs : levelClock ν occDensity s w < ∞) :
    (lebesgueNNReal.restrict {t : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity s w}).map
        (fun t : ℝ≥0 => min ((ClockInverse.inv ν t w).untopD s) s) =
      ν.bind fun y : ℝ =>
        (pathMeasure (fun u : ℝ≥0 => occDensity y u w)).restrict (Set.Iic s) := by
  classical
  let A : ℝ≥0 → ℝ≥0∞ := fun r => levelClock ν occDensity r w
  let S : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) < A s}
  let capInv : ℝ≥0 → ℝ≥0 := fun t => min ((ClockInverse.inv ν t w).untopD s) s
  let μy : ℝ → Measure ℝ≥0 := fun y =>
    (pathMeasure (fun u : ℝ≥0 => occDensity y u w)).restrict (Set.Iic s)
  have hcap : Measurable capInv := measurable_capInv ν w s
  have hμy : Measurable μy := measurable_pathMeasure_occDensity_restrict hw s
  have hAmono : Monotone A := fun _ _ hst => ClockGrowth.levelClock_mono ν hw hst
  have hAcont : ContinuousOn A (Set.Iic s) := (ClockGrowth.regular ν hw).2.2.2 s hs
  have hSmass : lebesgueNNReal S = A s := lebesgueNNReal_lt_of_lt_top hs
  have : IsFiniteMeasure (lebesgueNNReal.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ, hSmass]
    exact hs
  refine Measure.ext_of_Iic _ _ ?_
  intro r
  have hL : ((lebesgueNNReal.restrict S).map capInv) (Set.Iic r) =
      lebesgueNNReal (S ∩ capInv ⁻¹' Set.Iic r) := by
    rw [Measure.map_apply hcap measurableSet_Iic]
    rw [Measure.restrict_apply (measurableSet_Iic.preimage hcap)]
    rw [Set.inter_comm]
  have hR : (ν.bind μy) (Set.Iic r) = A (min r s) := by
    rw [Measure.bind_apply measurableSet_Iic hμy.aemeasurable]
    have hinner : ∀ y : ℝ, μy y (Set.Iic r) =
        ENNReal.ofReal (occDensity y (min r s) w) := by
      intro y
      dsimp [μy]
      rw [Measure.restrict_apply measurableSet_Iic]
      have hset : Set.Iic r ∩ Set.Iic s = Set.Iic (min r s) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
      rw [hset, pathMeasure_occDensity_Iic hw y (min r s)]
    simp_rw [hinner]
    rfl
  rw [hL, hR]
  rcases lt_or_ge r s with hrs | hsr
  · rw [min_eq_left hrs.le]
    let U : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) < A r}
    let V : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) ≤ A r}
    have hArlt : A r < ∞ := lt_of_le_of_lt (hAmono hrs.le) hs
    have hU_sub : U ⊆ S ∩ capInv ⁻¹' Set.Iic r := by
      intro t ht
      refine ⟨lt_of_lt_of_le ht (hAmono hrs.le), ?_⟩
      exact capInv_le_of_inv_le (inv_le_of_lt_levelClock ν hw ht)
    have hT_sub : S ∩ capInv ⁻¹' Set.Iic r ⊆ V := by
      rintro t ⟨-, htcap⟩
      exact levelClock_le_of_inv_le ν hw hAcont hrs (inv_le_of_capInv_le hrs htcap)
    have hU_mass : lebesgueNNReal U = A r := lebesgueNNReal_lt_of_lt_top hArlt
    have hV_mass : lebesgueNNReal V = A r := lebesgueNNReal_le_of_lt_top hArlt
    have hle1 : lebesgueNNReal U ≤ lebesgueNNReal (S ∩ capInv ⁻¹' Set.Iic r) :=
      measure_mono hU_sub
    have hle2 : lebesgueNNReal (S ∩ capInv ⁻¹' Set.Iic r) ≤ lebesgueNNReal V :=
      measure_mono hT_sub
    rw [hU_mass] at hle1
    rw [hV_mass] at hle2
    exact le_antisymm hle2 hle1
  · rw [min_eq_right hsr]
    have hset : S ∩ capInv ⁻¹' Set.Iic r = S := by
      refine Set.inter_eq_left.2 ?_
      intro t _
      change capInv t ≤ r
      exact (min_le_right _ _).trans hsr
    rw [hset, hSmass]

/-- Occupation integral up to a finite clock reading: below the finite clock value `A_s`, the
pushforward of time by the inverse clock carries `f ∘ w` to the local-time mixture weighted by the
occupation density at time `s`. -/
theorem occupation {w : ContinuousPath ℝ} (hw : IsOccGood w) (ν : Measure ℝ) [SFinite ν]
    (s : ℝ≥0) (hs : levelClock ν occDensity s w < ∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity s w},
        f (w.1 ((ClockInverse.inv ν t w).untopD 0)) ∂lebesgueNNReal) =
      ∫⁻ y, ENNReal.ofReal (occDensity y s w) * f y ∂ν := by
  classical
  let A : ℝ≥0 → ℝ≥0∞ := fun r => levelClock ν occDensity r w
  let S : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) < A s}
  let capInv : ℝ≥0 → ℝ≥0 := fun t => min ((ClockInverse.inv ν t w).untopD s) s
  let μy : ℝ → Measure ℝ≥0 := fun y =>
    (pathMeasure (fun u : ℝ≥0 => occDensity y u w)).restrict (Set.Iic s)
  have hSmeas : MeasurableSet S :=
    measurableSet_lt measurable_coe_nnreal_ennreal measurable_const
  have hcap : Measurable capInv := measurable_capInv ν w s
  have hμy : Measurable μy := measurable_pathMeasure_occDensity_restrict hw s
  have hf_w : Measurable fun u : ℝ≥0 => f (w.1 u) := hf.comp w.2.measurable
  have hmeasure : (lebesgueNNReal.restrict S).map capInv = ν.bind μy :=
    measure_invClock_eq_bind_occDensity hw ν s hs
  have hcap_eq : ∀ t ∈ S, (ClockInverse.inv ν t w).untopD 0 = capInv t := by
    intro t ht
    have hlt : ClockInverse.inv ν t w < (s : WithTop ℝ≥0) :=
      inv_lt_of_lt_levelClock ν hw ht
    have hne : ClockInverse.inv ν t w ≠ ⊤ :=
      ne_of_lt (lt_trans hlt (WithTop.coe_lt_top s))
    have hcoe0 : (((ClockInverse.inv ν t w).untopD 0 : ℝ≥0) : WithTop ℝ≥0) =
        ClockInverse.inv ν t w := by
      cases h : ClockInverse.inv ν t w with
      | top => exact (hne h).elim
      | coe q => rw [WithTop.untopD_coe]
    have hcoeS : (((ClockInverse.inv ν t w).untopD s : ℝ≥0) : WithTop ℝ≥0) =
        ClockInverse.inv ν t w := by
      cases h : ClockInverse.inv ν t w with
      | top => exact (hne h).elim
      | coe q => rw [WithTop.untopD_coe]
    have hlt0 : (ClockInverse.inv ν t w).untopD 0 < s := by
      have := hlt
      rw [← hcoe0] at this
      exact WithTop.coe_lt_coe.1 this
    have heq : (ClockInverse.inv ν t w).untopD 0 =
        (ClockInverse.inv ν t w).untopD s := by
      apply WithTop.coe_inj.1
      rw [hcoe0, hcoeS]
    dsimp only [capInv]
    rw [← heq]
    exact (min_eq_left hlt0.le).symm
  calc
    (∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity s w},
        f (w.1 ((ClockInverse.inv ν t w).untopD 0)) ∂lebesgueNNReal)
        = ∫⁻ t in S, f (w.1 (capInv t)) ∂lebesgueNNReal := by
            refine setLIntegral_congr_fun hSmeas ?_
            intro t ht
            dsimp only
            rw [hcap_eq t ht]
    _ = ∫⁻ u, f (w.1 u) ∂((lebesgueNNReal.restrict S).map capInv) :=
          (lintegral_map hf_w hcap).symm
    _ = ∫⁻ u, f (w.1 u) ∂(ν.bind μy) := by rw [hmeasure]
    _ = ∫⁻ y, ∫⁻ u, f (w.1 u) ∂μy y ∂ν :=
          Measure.lintegral_bind hμy.aemeasurable hf_w.aemeasurable
    _ = ∫⁻ y, f y * ENNReal.ofReal (occDensity y s w) ∂ν := by
          refine lintegral_congr fun y => ?_
          exact lintegral_restrict_occDensity hw y s
    _ = ∫⁻ y, ENNReal.ofReal (occDensity y s w) * f y ∂ν := by
          refine lintegral_congr fun y => ?_
          rw [mul_comm]

end ClockIntegral

end Kallenberg.Internal.OneDimensionalDiffusions
