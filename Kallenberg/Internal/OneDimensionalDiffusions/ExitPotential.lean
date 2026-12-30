/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianGreen
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockIntegral
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `isOccupationDensityField_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Expected occupation up to compatible barriers

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

The occupation of the time-changed path before its first visit to one of two barriers is computed
for each Brownian path: it is the integral, for the measure `ν`, of the occupation density of the
Brownian path before its own first visit. The mean is then the integral of the Green function. All
suprema over times are taken over a countable dense set of times strictly before the first visit, so
that the functions are jointly measurable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace ExitPotential

variable {I : Set ℝ} {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ} {x : ℝ}

/-- Between two times there is a time of the dense sequence. -/
private lemma exists_denseSeq_btwn {s t : ℝ≥0} (h : s < t) :
    ∃ n, s < TopologicalSpace.denseSeq ℝ≥0 n ∧ TopologicalSpace.denseSeq ℝ≥0 n < t :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 h)

/-- The occupation density at the level `y`, at the time `q n` of the dense sequence if this time is
strictly before `H`, and `0` otherwise. -/
private noncomputable def guarded (H : WithTop ℝ≥0) (n : ℕ) (w : ContinuousPath ℝ) (y : ℝ) : ℝ≥0∞ :=
  open Classical in
  if (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < H then ENNReal.ofReal (occDensity y (TopologicalSpace.denseSeq ℝ≥0 n) w) else 0

/-- The guarded density at a dense time strictly before `H`. -/
private lemma guarded_pos {H : WithTop ℝ≥0} {n : ℕ} (h : (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < H) (w : ContinuousPath ℝ) (y : ℝ) :
    guarded H n w y = ENNReal.ofReal (occDensity y (TopologicalSpace.denseSeq ℝ≥0 n) w) := ite_eq_left h

/-- The guarded density vanishes at a dense time which is not strictly before `H`. -/
private lemma guarded_neg {H : WithTop ℝ≥0} {n : ℕ} (h : ¬ (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < H) (w : ContinuousPath ℝ) (y : ℝ) :
    guarded H n w y = 0 := ite_eq_right h

/-- The supremum of the occupation density over the dense times strictly before `H` is the supremum
over all times up to `H`. -/
private lemma iSup_guarded {w : ContinuousPath ℝ} (hw : IsOccGood w) (H : WithTop ℝ≥0) (y : ℝ) :
    ⨆ n, guarded H n w y = ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ H), ENNReal.ofReal (occDensity y s w) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
  · unfold guarded
    split_ifs with h
    · exact le_iSup₂_of_le _ h.le le_rfl
    · exact zero_le
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hs0 : 0 < s := by
      refine pos_iff_ne_zero.2 ?_
      rintro rfl
      simp [occDensity_zero_time] at hc
    have hcont : Continuous fun r : ℝ≥0 ↦ ENNReal.ofReal (occDensity y r w) :=
      ENNReal.continuous_ofReal.comp (continuous_occDensity_time hw y)
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hcont.continuousAt.eventually (lt_mem_nhds hc)) ⟨0, hs0⟩
    obtain ⟨n, hn1, hn2⟩ := exists_denseSeq_btwn hl
    refine lt_of_lt_of_le (hsub ⟨hn1, hn2.le⟩) (le_iSup_of_le n ?_)
    rw [guarded_pos ((WithTop.coe_lt_coe.2 hn2).trans_le hs)]

/-- The guarded densities form a directed family. -/
private lemma directed_guarded {w : ContinuousPath ℝ} (hw : IsOccGood w) (H : WithTop ℝ≥0) (f : ℝ → ℝ≥0∞) :
    Directed (· ≤ ·) fun n y ↦ guarded H n w y * f y := by
  intro m n
  by_cases hm : (TopologicalSpace.denseSeq ℝ≥0 m : WithTop ℝ≥0) < H
  · by_cases hn : (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < H
    · rcases le_total (TopologicalSpace.denseSeq ℝ≥0 m) (TopologicalSpace.denseSeq ℝ≥0 n) with h | h
      · refine ⟨n, fun y ↦ mul_le_mul_left ?_ _, le_rfl⟩
        rw [guarded_pos hm, guarded_pos hn]
        exact ENNReal.ofReal_le_ofReal (occDensity_mono hw y h)
      · refine ⟨m, le_rfl, fun y ↦ mul_le_mul_left ?_ _⟩
        rw [guarded_pos hm, guarded_pos hn]
        exact ENNReal.ofReal_le_ofReal (occDensity_mono hw y h)
    · exact ⟨m, le_rfl, fun y ↦ by simp [guarded_neg hn]⟩
  · exact ⟨n, fun y ↦ by simp [guarded_neg hm], le_rfl⟩

/-- For one path with a continuous occupation density, the occupation of the time-changed path
before the supremum `T` of the clock readings strictly before `H` is the integral of the occupation
density up to `H`, if these readings are finite. -/
private lemma occupation_path [SFinite ν] {w : ContinuousPath ℝ} (hw : IsOccGood w) {H T : WithTop ℝ≥0}
    (hfin : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < H → levelClock ν occDensity s w < ∞)
    (hT : timeToENNReal T = ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), levelClock ν occDensity s w) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < T}, f (w.1 ((ClockInverse.inv ν t w).untopD 0)) ∂lebesgueNNReal) =
      ∫⁻ y, (⨆ n, guarded H n w y) * f y ∂ν := by
  classical
  let q := TopologicalSpace.denseSeq ℝ≥0
  let D : ℕ → Set ℝ≥0 := fun n ↦ {t | (q n : WithTop ℝ≥0) < H ∧ (t : ℝ≥0∞) < levelClock ν occDensity (q n) w}
  have hD : {t : ℝ≥0 | (t : WithTop ℝ≥0) < T} = ⋃ n, D n := by
    ext t
    rw [Set.mem_ofPred_eq, ← Internal.Feller.coe_lt_timeToENNReal_iff, hT, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨s, hs⟩ := lt_iSup_iff.1 ht
      obtain ⟨hsH, hts⟩ := lt_iSup_iff.1 hs
      rw [ClockGrowth.levelClock_left ν hw s] at hts
      obtain ⟨u, hu⟩ := lt_iSup_iff.1 hts
      obtain ⟨hus, htu⟩ := lt_iSup_iff.1 hu
      obtain ⟨n, hn1, hn2⟩ := exists_denseSeq_btwn hus
      exact ⟨n, (WithTop.coe_lt_coe.2 hn2).trans hsH, htu.trans_le (ClockGrowth.levelClock_mono ν hw hn1.le)⟩
    · rintro ⟨n, hn, htn⟩
      exact htn.trans_le (le_iSup₂_of_le (q n) hn le_rfl)
  have hdir : Directed (· ⊆ ·) D := by
    intro m n
    by_cases hm : (q m : WithTop ℝ≥0) < H
    · by_cases hn : (q n : WithTop ℝ≥0) < H
      · rcases le_total (q m) (q n) with h | h
        · exact ⟨n, fun t ht ↦ ⟨hn, ht.2.trans_le (ClockGrowth.levelClock_mono ν hw h)⟩, subset_rfl⟩
        · exact ⟨m, subset_rfl, fun t ht ↦ ⟨hm, ht.2.trans_le (ClockGrowth.levelClock_mono ν hw h)⟩⟩
      · exact ⟨m, subset_rfl, fun t ht ↦ absurd ht.1 hn⟩
    · exact ⟨n, fun t ht ↦ absurd ht.1 hm, subset_rfl⟩
  have hmeas (n : ℕ) : Measurable fun y ↦ guarded H n w y * f y := by
    refine Measurable.mul ?_ hf
    unfold guarded
    split_ifs
    · exact (continuous_occDensity_spatial hw _).measurable.ennreal_ofReal
    · exact measurable_const
  rw [hD, setLIntegral_iUnion_of_directed _ hdir]
  simp only [ENNReal.iSup_mul]
  rw [lintegral_iSup_directed_of_measurable hmeas (directed_guarded hw H f)]
  refine iSup_congr fun n ↦ ?_
  by_cases hn : (q n : WithTop ℝ≥0) < H
  · have hDn : D n = {t : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity (q n) w} := by
      ext t
      exact and_iff_right hn
    rw [hDn, ClockIntegral.occupation hw ν (q n) (hfin _ hn) hf]
    refine lintegral_congr fun y ↦ ?_
    rw [guarded_pos hn]
  · have hDn : D n = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ hn ht.1
    simp [hDn, guarded_neg hn]

/-- The first time when a real path is at one of two points of the extended line is a measurable
function of the path. -/
private lemma measurable_pair (a b : EReal) : Measurable fun w : ContinuousPath ℝ ↦ firstHitTimePair a b (fun t ↦ (w.1 t : EReal)) := by
  have hm : Measurable fun w : ContinuousPath ℝ ↦
      (⟨fun t ↦ (w.1 t : EReal), continuous_coe_real_ereal.comp w.2⟩ : ContinuousPath EReal) :=
    (measurable_pi_iff.2 fun t ↦ measurable_coe_real_ereal.comp ((measurable_pi_apply t).comp measurable_subtype_coe)).subtype_mk
  exact (HitEvents.hit_pair a b).measurable'.comp hm

/-- The guarded densities at a measurable random time are measurable in the path and the level
together. -/
private lemma measurable_guarded {H : ContinuousPath ℝ → WithTop ℝ≥0} (hH : Measurable H) (n : ℕ) :
    Measurable fun p : ContinuousPath ℝ × ℝ ↦ guarded (H p.1) n p.1 p.2 := by
  classical
  unfold guarded
  refine Measurable.ite (measurableSet_lt measurable_const (hH.comp measurable_fst)) ?_ measurable_const
  exact ((measurable_occDensity_prod_univ _).comp measurable_swap).ennreal_ofReal

/-- The occupation density before the first visit to `a` or `b` is measurable in the path and the
level together. -/
private lemma measurable_iSup_guarded (a b : EReal) :
    Measurable (Function.uncurry fun (w : ContinuousPath ℝ) (y : ℝ) ↦ ⨆ n, guarded (firstHitTimePair a b fun t ↦ (w.1 t : EReal)) n w y) :=
  Measurable.iSup fun n ↦ measurable_guarded (measurable_pair a b) n

/-- Exchange of two integrals, for a function multiplied by a function of the second variable. -/
private lemma lintegral_mul_swap {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ρ : Measure β} [SFinite μ]
    [SFinite ρ] {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, ∫⁻ y, G w y * f y ∂ρ ∂μ = ∫⁻ y, (∫⁻ w, G w y ∂μ) * f y ∂ρ := by
  have hm : Measurable (Function.uncurry fun w y ↦ G w y * f y) := hG.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_mul_const _ (hG.comp measurable_prodMk_right)

/-- Almost surely, the occupation of the time-changed path before its first visit to `a` or `b` is
the integral of the occupation density of the Brownian path before its own first visit. -/
private lemma ae_occupation (h : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W) {a b : EReal} (ha : a ≤ x)
    (hb : (x : EReal) ≤ b) (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b)
    (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ w ∂W x, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (TraceContinuity.changed ν w).1},
      f ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal) =
        ∫⁻ y, (⨆ n, guarded (firstHitTimePair a b fun t ↦ (w.1 t : EReal)) n w y) * f y ∂ν := by
  have hsf : SFinite ν := (SpeedSupport.facts h).1
  filter_upwards [Internal.LocalTime.ae_isOccGood hw x, ClockGrowth.finite hw (SpeedSupport.facts h).2.1 x,
    (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x, TraceExit.exit h hw ha hb hc hd] with w hg hinv h0 hexit
  simp only [TraceContinuity.changed_apply h hg hinv, EReal.toReal_coe]
  refine occupation_path hg (fun s hs ↦ ?_) hexit.1 hf
  have h0' : (w.1 0 : EReal) ∈ Set.Icc a b := by
    rw [h0]
    exact ⟨ha, hb⟩
  exact SingularDebut.before ν hg fun t hts ht ↦ hc _ ht
    (HitEvents.inside ⟨fun t ↦ (w.1 t : EReal), continuous_coe_real_ereal.comp w.2⟩ h0' ((WithTop.coe_le_coe.2 hts).trans_lt hs))

/-- The mean of the occupation density of a Brownian path before its first visit to `a` or `b` is
the Green function. -/
private lemma lintegral_guarded (hw : IsRealBrownianFamily W) {a b : EReal} (ha : a ≤ x) (hb : (x : EReal) ≤ b) (y : ℝ) :
    ∫⁻ w, ⨆ n, guarded (firstHitTimePair a b fun t ↦ (w.1 t : EReal)) n w y ∂W x = intervalGreenFunction a b x y := by
  refine Eq.trans (lintegral_congr_ae ?_)
    (lintegral_localTime_exit_eq_intervalGreenFunction hw (isOccupationDensityField_occDensity hw) ha hb y)
  filter_upwards [Internal.LocalTime.ae_isOccGood hw x, (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x] with w hg h0
  have hH : debut {q : ℝ≥0 × ContinuousPath ℝ | (q.2.1 q.1 : EReal) ∉ Set.Ioo a b} w = firstHitTimePair a b fun t ↦ (w.1 t : EReal) :=
    BrownianGreen.sInf_notMem_Ioo_eq_min_firstHitTime w.1 w.2 (h0.symm ▸ ha) (h0.symm ▸ hb)
  rw [iSup_guarded hg, hH]

/-- Mean occupation of a time-changed Brownian motion before the first visit to one of two barriers.
Let `ν` be a measure that is carried by the closure of the interval `I`, and is positive and finite
on the segments of its interior, and let `x ∈ [a, b]` be a point of this closure. No singular point
of `ν` is in `(a, b)`, and `a` and `b` are in the closure of `I` if they are finite. Then, for the
Brownian motion started at `x` and its time change `changed ν w`, the mean of the integral of `f`
along the time-changed path, up to its first visit to `a` or `b`, is the integral of
`g_{a,b}(x, y) f(y)` for `ν(dy)`, for the Green function `g_{a,b}` of the interval. Both sides can
be infinite. -/
theorem potential (h : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W) {a b : EReal} (ha : a ≤ x) (hb : (x : EReal) ≤ b)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b) (hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (TraceContinuity.changed ν w).1},
      f ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal ∂W x) = ∫⁻ y, intervalGreenFunction a b x y * f y ∂ν := by
  have hsf : SFinite ν := (SpeedSupport.facts h).1
  have hprob : IsProbabilityMeasure (W x) := (hw x).isGaussianProcess.isProbabilityMeasure
  refine (lintegral_congr_ae (ae_occupation h hw ha hb hc hd hf)).trans ?_
  refine (lintegral_mul_swap (measurable_iSup_guarded a b) hf).trans (lintegral_congr fun y ↦ ?_)
  exact congrArg (· * f y) (lintegral_guarded hw ha hb y)

end ExitPotential

end Kallenberg.Internal.OneDimensionalDiffusions
