/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `firstHitTime_le`, `eval_of_firstHitTime_eq`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Strict and continuous crossing probabilities

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: the
probability that a regular diffusion reaches one barrier before another is positive from every state
strictly between them, factors at the intermediate states, and is continuous and strictly monotone
in the starting point. The two barriers are not ordered in the helper lemmas, so that they can be
interchanged. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The order between real numbers is that of the extended line. -/
private lemma coe_mem_uIcc {x y z : ℝ} (h : y ∈ Set.uIcc x z) : (y : EReal) ∈ Set.uIcc (x : EReal) z := by
  rw [Set.mem_uIcc] at h ⊢
  simpa only [EReal.coe_le_coe_iff] using h

/-- The event that one state is reached before another is measurable. -/
theorem CrossingLaw.measurableSet_firstHitTime_lt (s t : EReal) :
    MeasurableSet {w : ContinuousPath EReal | firstHitTime t w.1 < firstHitTime s w.1} :=
  measurableSet_lt (HitEvents.hit t).measurable' (HitEvents.hit s).measurable'

/-- The strong Markov property of a diffusion, for the measures of events. -/
private lemma measure_shift_inter (h : IsDiffusion I P) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[hτ.ambientSpace] F) (hf : ∀ w ∈ F, τ w ≠ ⊤) {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) :
    P x ((fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' A ∩ F) = ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) A ∂P x := by
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have h1 := Restart.restart h x hτ hm hf (measurable_const.indicator hA : Measurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)))
  simp only [lintegral_indicator_const hA, one_mul] at h1
  rw [← h1, ← Measure.restrict_apply (hθ hA), ← lintegral_indicator_one (hθ hA)]
  rfl

/-- The strong Markov property of a diffusion at the hitting time of a state. -/
private lemma measure_shift_hit_inter (h : IsDiffusion I P) (x y : EReal) {F : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[(HitEvents.hit y).ambientSpace] F) (hf : ∀ w ∈ F, firstHitTime y w.1 ≠ ⊤) {A : Set (ContinuousPath EReal)}
    (hA : MeasurableSet A) :
    P x ((fun w ↦ w.shift ((firstHitTime y w.1).untopD 0)) ⁻¹' A ∩ F) = P x F * P y A := by
  rw [measure_shift_inter h x (HitEvents.hit y) hm hf hA, mul_comm, ← setLIntegral_const]
  refine setLIntegral_congr_fun hm.1 fun w hw ↦ ?_
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hf w hw)
  simp only [← hs, WithTop.untopD_coe]
  rw [HitEvents.eval_of_firstHitTime_eq w.2 hs.symm]

/-- The probability to reach `t` before `s` factors at every state `y` between the starting point
and `t`. -/
theorem CrossingLaw.measure_firstHitTime_lt_eq_mul (h : IsDiffusion I P) (s : EReal) {t y z : EReal} (hy : y ∈ Set.uIcc z t) :
    P z {w | firstHitTime t w.1 < firstHitTime s w.1} =
      P z {w | firstHitTime y w.1 < firstHitTime s w.1} * P y {w | firstHitTime t w.1 < firstHitTime s w.1} := by
  have hF : MeasurableSet[(HitEvents.hit y).ambientSpace] {w : ContinuousPath EReal | firstHitTime y w.1 < firstHitTime s w.1} := by
    have h1 := Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (HitEvents.hit y) _
      (IsStoppingTime.measurableSet_stopping_time_le (HitEvents.hit s) (HitEvents.hit y)).compl
    convert h1 using 1
    ext w
    simp
  rw [← measure_shift_hit_inter h z y hF (fun w hw ↦ ne_top_of_lt hw) (CrossingLaw.measurableSet_firstHitTime_lt s t)]
  refine measure_congr ?_
  filter_upwards [h.ae_eval_zero z] with w hw
  have hyt : firstHitTime y w.1 ≤ firstHitTime t w.1 := HitEvents.cross w (by rw [hw]; exact hy)
  refine propext ⟨fun hts ↦ ?_, fun hts ↦ ?_⟩
  · have hts' : firstHitTime t w.1 < firstHitTime s w.1 := hts
    have hys : firstHitTime y w.1 < firstHitTime s w.1 := hyt.trans_lt hts'
    refine ⟨?_, hys⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hys)
    change firstHitTime t (w.shift ((firstHitTime y w.1).untopD 0)).1 < firstHitTime s (w.shift ((firstHitTime y w.1).untopD 0)).1
    rw [← hr] at hyt hys ⊢
    rw [HitEvents.residual w t r hyt, HitEvents.residual w s r hys.le] at hts'
    exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 hts'
  · obtain ⟨h1, h2⟩ := hts
    have hys : firstHitTime y w.1 < firstHitTime s w.1 := h2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hys)
    change firstHitTime t (w.shift ((firstHitTime y w.1).untopD 0)).1 < firstHitTime s (w.shift ((firstHitTime y w.1).untopD 0)).1 at h1
    change firstHitTime t w.1 < firstHitTime s w.1
    rw [← hr] at hyt hys h1
    rw [HitEvents.residual w t r hyt, HitEvents.residual w s r hys.le]
    exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).2 h1

/-- If a diffusion started at `x`, strictly between `a` and `b`, does not reach `b` before `a`, then
it does not reach `b`. -/
private lemma measure_firstHitTime_lt_top_eq_zero (h : IsDiffusion I P) {a b x : EReal} (hx : x ∈ Set.uIcc a b) (hxa : x ≠ a)
    (h0 : P x {w | firstHitTime b w.1 < firstHitTime a w.1} = 0) : P x {w | firstHitTime b w.1 < ⊤} = 0 := by
  have := h.isMarkovKernel
  set A : Set (ContinuousPath EReal) := {w | firstHitTime b w.1 < firstHitTime a w.1} with hAdef
  have hA : MeasurableSet A := CrossingLaw.measurableSet_firstHitTime_lt a b
  have hT : MeasurableSet[(HitEvents.hit x).ambientSpace] {w : ContinuousPath EReal | firstHitTime x w.1 ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace (HitEvents.hit x) (measurableSet_singleton ⊤).compl
  set E : Set (ContinuousPath EReal) :=
    (fun w ↦ w.shift ((firstHitTime x w.1).untopD 0)) ⁻¹' A ∩ {w | firstHitTime x w.1 ≠ ⊤} with hEdef
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((firstHitTime x w.1).untopD 0) :=
    TimeValues.shift.comp (((HitEvents.hit x).measurable'.untopD 0).prodMk measurable_id)
  have hE : MeasurableSet E := (hθ hA).inter hT.1
  have hE0 : ∀ y, P y E = 0 := fun y ↦ by
    rw [hEdef, measure_shift_hit_inter h y x hT (fun w hw ↦ hw) hA, h0, mul_zero]
  have hq : ∀ q : ℝ≥0, P x {w | w.shift q ∈ E} = 0 := by
    intro q
    obtain ⟨hτ, -⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.pathRightCont (S := EReal) Continuous) q
    have h1 := measure_shift_inter h x hτ (F := Set.univ) MeasurableSet.univ (fun _ _ ↦ WithTop.coe_ne_top) hE
    simp only [hE0, lintegral_zero, Set.inter_univ, WithTop.untopD_coe] at h1
    exact h1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hU : P x (A ∪ ⋃ q ∈ D, {w | w.shift q ∈ E}) = 0 :=
    measure_union_null h0 ((measure_biUnion_null_iff hDc).2 fun q _ ↦ hq q)
  refine measure_mono_null (fun w hw ↦ ?_) hU
  by_cases hwA : w ∈ A
  · exact Or.inl hwA
  refine Or.inr ?_
  have hab : firstHitTime a w.1 ≤ firstHitTime b w.1 := not_lt.1 hwA
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show firstHitTime b w.1 < ⊤ from hw))
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ne_top_of_lt hw) hab)
  have hwt := HitEvents.eval_of_firstHitTime_eq w.2 ht.symm
  have hwu := HitEvents.eval_of_firstHitTime_eq w.2 hu.symm
  have hut : u ≤ t := by
    rw [← ht, ← hu] at hab
    exact WithTop.coe_le_coe.1 hab
  -- the last visit to `a` before the first visit to `b`
  have hK : IsCompact (Set.Icc 0 t ∩ {r | w.1 r = a}) := isCompact_Icc.inter_right (isClosed_singleton.preimage w.2)
  obtain ⟨s, ⟨hs, hsa⟩, hsmax⟩ := hK.exists_isGreatest ⟨u, ⟨zero_le, hut⟩, hwu⟩
  have hsa' : w.1 s = a := hsa
  obtain ⟨r, hr, hrx⟩ := intermediate_value_uIcc (w.2.continuousOn (s := Set.uIcc s t)) (show x ∈ Set.uIcc (w.1 s) (w.1 t) by
    rw [hsa', hwt]; exact hx)
  rw [Set.uIcc_of_le hs.2] at hr
  have hsr : s < r := lt_of_le_of_ne hr.1 fun e ↦ hxa (by rw [← hrx, ← e, hsa'])
  obtain ⟨q, hqD, hsq, hqr⟩ := hDd.exists_between hsr
  refine Set.mem_biUnion hqD ?_
  have hvx : firstHitTime x (w.shift q).1 ≤ ((r - q : ℝ≥0) : WithTop ℝ≥0) := HitEvents.firstHitTime_le (by
    change w.1 (r - q + q) = x
    rw [tsub_add_cancel_of_le hqr.le, hrx])
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hvx)
  have hvr : v + q ≤ r := by
    rw [← hv] at hvx
    calc v + q ≤ r - q + q := by gcongr; exact WithTop.coe_le_coe.1 hvx
      _ = r := tsub_add_cancel_of_le hqr.le
  refine ⟨?_, by change firstHitTime x (w.shift q).1 ≠ ⊤; rw [← hv]; exact WithTop.coe_ne_top⟩
  change firstHitTime b ((w.shift q).shift ((firstHitTime x (w.shift q).1).untopD 0)).1 <
    firstHitTime a ((w.shift q).shift ((firstHitTime x (w.shift q).1).untopD 0)).1
  rw [← hv, WithTop.untopD_coe]
  have hvt : v + q ≤ t := hvr.trans hr.2
  have hb : firstHitTime b ((w.shift q).shift v).1 ≤ ((t - (v + q) : ℝ≥0) : WithTop ℝ≥0) := HitEvents.firstHitTime_le (by
    change w.1 (t - (v + q) + v + q) = b
    rw [add_assoc, tsub_add_cancel_of_le hvt, hwt])
  refine hb.trans_lt (not_le.1 fun hle ↦ ?_)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hma : w.1 (m + v + q) = a := HitEvents.eval_of_firstHitTime_eq ((w.shift q).shift v).2 hm.symm
  rw [← hm] at hle
  have hmt : m + v + q ≤ t := by
    calc m + v + q = m + (v + q) := add_assoc _ _ _
      _ ≤ t - (v + q) + (v + q) := by gcongr; exact WithTop.coe_le_coe.1 hle
      _ = t := tsub_add_cancel_of_le hvt
  have h1 : m + v + q ≤ s := hsmax ⟨⟨zero_le, hmt⟩, hma⟩
  exact (hsq.trans_le le_add_self).not_ge h1

/-- A regular diffusion started strictly between two states `a` and `b` of the interval, in any
order, reaches `b` before `a` with positive probability. -/
theorem CrossingLaw.measure_firstHitTime_lt_ne_zero (hP : IsRegularDiffusion I P) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.uIoo a b) :
    P (x : EReal) {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} ≠ 0 := by
  have hxI : x ∈ interior I :=
    interior_maximal (Set.uIoo_subset_uIcc_self.trans (hP.ordConnected.uIcc_subset ha hb)) isOpen_Ioo hx
  intro h0
  refine hP.measure_firstHitTime_ne_zero x hxI b hb (measure_firstHitTime_lt_top_eq_zero hP.toIsDiffusion (a := (a : EReal)) ?_ ?_ h0)
  · have h1 := Set.uIoo_subset_uIcc_self hx
    rw [Set.mem_uIcc] at h1 ⊢
    simpa only [EReal.coe_le_coe_iff] using h1
  · intro e
    rw [EReal.coe_injective e] at hx
    exact Set.left_notMem_uIoo hx

/-- For a regular diffusion started between two states of the interval, in any order, one of them is
almost surely reached. -/
theorem CrossingLaw.ae_firstHitTimePair_lt_top (hP : IsRegularDiffusion I P) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.uIcc a b) :
    ∀ᵐ w ∂P (x : EReal), firstHitTimePair (a : EReal) b w.1 < ⊤ := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at hx
    exact (exists_meanExitTime_le hP ha hb).2 x hx
  · rw [Set.uIcc_of_ge hab] at hx
    filter_upwards [(exists_meanExitTime_le hP hb ha).2 x hx] with w hw
    rwa [firstHitTimePair, min_comm]

/-- Two different states are not reached at the same finite time. -/
private lemma firstHitTime_ne (w : ContinuousPath EReal) {a b : EReal} (hab : a ≠ b) (h : firstHitTimePair a b w.1 < ⊤) :
    firstHitTime a w.1 ≠ firstHitTime b w.1 := by
  intro e
  rw [firstHitTimePair, ← e, min_self] at h
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h.ne
  exact hab ((HitEvents.eval_of_firstHitTime_eq w.2 hr.symm).symm.trans (HitEvents.eval_of_firstHitTime_eq w.2 (e ▸ hr.symm)))

/-- For a regular diffusion started between two different states of the interval, the probabilities
to reach one before the other add up to `1`. -/
theorem CrossingLaw.measureReal_firstHitTime_lt_add (hP : IsRegularDiffusion I P) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hx : x ∈ Set.uIcc a b) :
    (P (x : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1} +
      (P (x : EReal)).real {w | firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1} = 1 := by
  have := hP.isMarkovKernel
  have hc : (P (x : EReal)).real {w | firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1} =
      (P (x : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}ᶜ := by
    refine measureReal_congr ?_
    filter_upwards [CrossingLaw.ae_firstHitTimePair_lt_top hP ha hb hx] with w hw
    have hne := firstHitTime_ne w (EReal.coe_injective.ne hab) hw
    refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact fun h' ↦ lt_asymm h h'
    · exact lt_of_le_of_ne (not_lt.1 h) hne
  rw [hc]
  exact probReal_add_probReal_compl (CrossingLaw.measurableSet_firstHitTime_lt _ _)

/-- A path which reaches states `p n` converging to `y` before `s`, and which reaches `s` or `y`,
reaches `y` before `s`. -/
private lemma firstHitTime_lt_of_tendsto (w : ContinuousPath EReal) {s y : EReal} (hsy : s ≠ y) {p : ℕ → EReal}
    (hp : Tendsto p atTop (𝓝 y)) (h : ∀ n, firstHitTime (p n) w.1 < firstHitTime s w.1) (hf : firstHitTimePair s y w.1 < ⊤) :
    firstHitTime y w.1 < firstHitTime s w.1 := by
  by_contra hc
  have hle := not_lt.1 hc
  rw [firstHitTimePair, min_eq_left hle] at hf
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hf.ne
  have hK : IsClosed (w.1 '' Set.Icc 0 r) := (isCompact_Icc.image w.2).isClosed
  obtain ⟨u, hu, huy⟩ := hK.mem_of_tendsto hp (Eventually.of_forall fun n ↦ by
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (h n))
    have hvr := h n
    rw [← hv, ← hr] at hvr
    exact ⟨v, ⟨zero_le, (WithTop.coe_lt_coe.1 hvr).le⟩, HitEvents.eval_of_firstHitTime_eq w.2 hv.symm⟩)
  have h1 : firstHitTime y w.1 ≤ u := HitEvents.firstHitTime_le huy
  rw [← hr] at hle
  have h2 : r = u := le_antisymm (WithTop.coe_le_coe.1 (hle.trans h1)) hu.2
  exact hsy ((HitEvents.eval_of_firstHitTime_eq w.2 hr.symm).symm.trans ((congrArg w.1 h2).trans huy))

/-- The factorization of the crossing probability, for real states and real probabilities. -/
private lemma measureReal_eq_mul (h : IsDiffusion I P) (s : ℝ) {t y z : ℝ} (hy : y ∈ Set.uIcc z t) :
    (P (z : EReal)).real {w | firstHitTime (t : EReal) w.1 < firstHitTime (s : EReal) w.1} =
      (P (z : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (s : EReal) w.1} *
        (P (y : EReal)).real {w | firstHitTime (t : EReal) w.1 < firstHitTime (s : EReal) w.1} := by
  simp only [Measure.real]
  rw [CrossingLaw.measure_firstHitTime_lt_eq_mul h s (coe_mem_uIcc hy), ENNReal.toReal_mul]

/-- From the states `p` between `s` and `y`, the probability to reach `y` before `s` tends to `1` as
`p` tends to `y`. -/
theorem CrossingLaw.tendsto_measureReal_firstHitTime_lt_one (hP : IsRegularDiffusion I P) {s y : ℝ} (hs : s ∈ I) (hy : y ∈ I) (hsy : s ≠ y) :
    Tendsto (fun p : ℝ ↦ (P (p : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (s : EReal) w.1}) (𝓝[Set.uIcc s y] y) (𝓝 1) := by
  have := hP.isMarkovKernel
  have hD := hP.toIsDiffusion
  obtain ⟨z, hz⟩ : (Set.uIoo s y).Nonempty := Set.nonempty_uIoo.2 hsy
  set c : ℝ := (P (z : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (s : EReal) w.1} with hc
  have hc0 : 0 < c := ENNReal.toReal_pos (CrossingLaw.measure_firstHitTime_lt_ne_zero hP hs hy hz) (measure_ne_top _ _)
  let p : ℕ → ℝ := fun n ↦ y + (z - y) * (1 / ((n : ℝ) + 1))
  have hp : Tendsto p atTop (𝓝 y) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (z - y)).const_add y
    rw [mul_zero, add_zero] at h1
    exact h1
  have hle1 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hpz : ∀ n, p n ∈ Set.uIcc z y := fun n ↦ by
    obtain ⟨h1, h2⟩ := hle1 n
    rw [Set.mem_uIcc]
    simp only [p]
    rcases le_total z y with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  have hpp : ∀ n, p n ∈ Set.uIcc z (p (n + 1)) := fun n ↦ by
    have h0 := hle1 n
    have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    rw [Set.mem_uIcc]
    simp only [p]
    rcases le_total z y with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  -- the probabilities to reach `p n` before `s` from `z` decrease to `c`
  let E : ℕ → Set (ContinuousPath EReal) := fun n ↦
    {w | w.1 0 = (z : EReal)} ∩ {w | firstHitTime (p n : EReal) w.1 < firstHitTime (s : EReal) w.1}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurable_pi_apply 0).comp measurable_subtype_coe (measurableSet_singleton _)).inter (CrossingLaw.measurableSet_firstHitTime_lt _ _)
  have hEP : ∀ n, P (z : EReal) (E n) = P (z : EReal) {w | firstHitTime (p n : EReal) w.1 < firstHitTime (s : EReal) w.1} := fun n ↦ by
    refine measure_congr ?_
    filter_upwards [hD.ae_eval_zero z] with w hw
    exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
  have hEanti : Antitone E := antitone_nat_of_succ_le fun n w hw ↦
    ⟨hw.1, (HitEvents.cross w (by rw [show w.1 0 = (z : EReal) from hw.1]; exact coe_mem_uIcc (hpp n))).trans_lt hw.2⟩
  have hlim : Tendsto (fun n ↦ (P (z : EReal)).real {w | firstHitTime (p n : EReal) w.1 < firstHitTime (s : EReal) w.1}) atTop (𝓝 c) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P (z : EReal)) (fun n ↦ (hE n).nullMeasurableSet) hEanti ⟨0, measure_ne_top _ _⟩
    have h2 : P (z : EReal) (⋂ n, E n) = P (z : EReal) {w | firstHitTime (y : EReal) w.1 < firstHitTime (s : EReal) w.1} := by
      refine measure_congr ?_
      filter_upwards [hD.ae_eval_zero z, CrossingLaw.ae_firstHitTimePair_lt_top hP hs hy (Set.uIoo_subset_uIcc_self hz)] with w hw hw'
      refine propext ⟨fun h ↦ ?_, fun h ↦ Set.mem_iInter.2 fun n ↦ ⟨hw, ?_⟩⟩
      · exact firstHitTime_lt_of_tendsto w (EReal.coe_injective.ne hsy)
          ((continuous_coe_real_ereal.tendsto y).comp hp) (fun n ↦ (Set.mem_iInter.1 h n).2) hw'
      · exact (HitEvents.cross w (by rw [hw]; exact coe_mem_uIcc (hpz n))).trans_lt h
    rw [h2] at h1
    simp only [Function.comp_def, hEP] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have hlim1 : Tendsto (fun n ↦ c / (P (z : EReal)).real {w | firstHitTime (p n : EReal) w.1 < firstHitTime (s : EReal) w.1}) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := c)).div hlim hc0.ne'
    rw [div_self hc0.ne'] at h1
    exact h1
  refine tendsto_order.2 ⟨fun e he ↦ ?_, fun e he ↦ Eventually.of_forall fun q ↦ measureReal_le_one.trans_lt he⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim1).1 e he).exists
  have hfac := measureReal_eq_mul hD s (hpz n)
  rw [← hc] at hfac
  have hpos : (P (z : EReal)).real {w | firstHitTime (p n : EReal) w.1 < firstHitTime (s : EReal) w.1} ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfac
    exact hc0.ne' hfac
  rw [hfac, mul_div_cancel_left₀ _ hpos] at hn
  have hpy : p n ≠ y := by
    have hzy : z - y ≠ 0 := sub_ne_zero.2 fun e ↦ Set.right_notMem_uIoo (e ▸ hz)
    simpa [p] using ⟨hzy, (Nat.cast_add_one_ne_zero n : ((n : ℝ) + 1) ≠ 0)⟩
  have hnear : ∀ᶠ q in 𝓝[Set.uIcc s y] y, q ∈ Set.uIcc (p n) y := by
    have hps := hpz n
    have hz' := Set.uIoo_subset_uIcc_self hz
    rcases lt_or_gt_of_ne hsy with h | h
    · rw [Set.uIcc_of_le h.le] at hz' ⊢
      rw [Set.uIcc_of_le hz'.2] at hps
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_le_of_ne hps.2 hpy))] with q hq hq'
      exact Set.mem_uIcc.2 (Or.inl ⟨le_of_lt hq', hq.2⟩)
    · rw [Set.uIcc_of_ge h.le] at hz' ⊢
      rw [Set.uIcc_of_ge hz'.1] at hps
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_le_of_ne hps.1 hpy.symm))] with q hq hq'
      exact Set.mem_uIcc.2 (Or.inr ⟨hq.1, le_of_lt hq'⟩)
  filter_upwards [hnear] with q hq
  refine hn.trans_le ?_
  rw [measureReal_eq_mul hD s hq]
  exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one

/-- For `y` between `s` and `t`, different from `s`, the probability to reach `t` before `s` is
continuous at `y` on the side of `s`. -/
private lemma continuousWithinAt_side (hP : IsRegularDiffusion I P) {s t y : ℝ} (hs : s ∈ I) (hy : y ∈ I) (hsy : s ≠ y)
    (hyt : y ∈ Set.uIcc s t) :
    ContinuousWithinAt (fun x : ℝ ↦ (P (x : EReal)).real {w | firstHitTime (t : EReal) w.1 < firstHitTime (s : EReal) w.1}) (Set.uIcc s y) y := by
  have h1 := (CrossingLaw.tendsto_measureReal_firstHitTime_lt_one hP hs hy hsy).mul_const
    ((P (y : EReal)).real {w | firstHitTime (t : EReal) w.1 < firstHitTime (s : EReal) w.1})
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  refine (measureReal_eq_mul hP.toIsDiffusion s ?_).symm
  rw [Set.mem_uIcc] at hq hyt ⊢
  rcases hq with hq | hq <;> rcases hyt with hyt | hyt
  · exact Or.inl ⟨hq.2, hyt.2⟩
  · exact absurd (le_antisymm (hq.1.trans hq.2) hyt.2) hsy
  · exact absurd (le_antisymm hyt.1 (hq.1.trans hq.2)) hsy
  · exact Or.inr ⟨hyt.1, hq.1⟩

/-- [kallenberg2021], Lemma 33.8 (i). For a regular diffusion and `a, b ∈ I`, the function
`x ↦ P_x {τ_b < τ_a}` is continuous and strictly increasing on `[a, b]`. It is not needed that
`a < b`, since `[a, b]` is empty when `b < a` and a singleton when `a = b`. -/
theorem continuousOn_and_strictMonoOn_measure_firstHitTime_lt (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn (fun x : ℝ ↦ (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) (Set.Icc a b) ∧
      StrictMonoOn (fun x : ℝ ↦ (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) (Set.Icc a b) := by
  have := hP.isMarkovKernel
  have hD := hP.toIsDiffusion
  have hI : Set.Icc a b ⊆ I := hD.ordConnected.out ha hb
  constructor
  · intro y hy
    rw [← Set.Icc_union_Icc_eq_Icc hy.1 hy.2]
    refine ContinuousWithinAt.union ?_ ?_
    · rcases hy.1.eq_or_lt with rfl | hay
      · rw [Set.Icc_self]
        exact continuousWithinAt_singleton
      · rw [← Set.uIcc_of_le hy.1]
        exact continuousWithinAt_side hP ha (hI hy) hay.ne (Set.Icc_subset_uIcc hy)
    · rcases hy.2.eq_or_lt with rfl | hyb
      · rw [Set.Icc_self]
        exact continuousWithinAt_singleton
      · have hab : a ≠ b := (hy.1.trans_lt hyb).ne
        have h1 := continuousWithinAt_side hP hb (hI hy) hyb.ne' (Set.Icc_subset_uIcc' hy)
        rw [Set.uIcc_of_ge hy.2] at h1
        have h2 : ∀ x ∈ Set.Icc a b, (P (x : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} =
            1 - (P (x : EReal)).real {ω | firstHitTime (a : EReal) ω.1 < firstHitTime (b : EReal) ω.1} := fun x hx ↦
          eq_sub_of_add_eq (CrossingLaw.measureReal_firstHitTime_lt_add hP ha hb hab (Set.Icc_subset_uIcc hx))
        exact (continuousWithinAt_const.sub h1).congr (fun x hx ↦ h2 x ⟨hy.1.trans hx.1, hx.2⟩) (h2 y hy)
  · intro x hx y hy hxy
    have hay : a < y := hx.1.trans_lt hxy
    have hpos : 0 < (P (y : EReal)).real {ω | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} := by
      rcases hy.2.eq_or_lt with rfl | hyb
      · have h0 : (P (y : EReal)).real {ω | firstHitTime (a : EReal) ω.1 < firstHitTime (y : EReal) ω.1} = 0 := by
          rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
          filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero hD (y : EReal)] with w hw (h : firstHitTime _ w.1 < firstHitTime _ w.1)
          rw [hw] at h
          exact not_lt_bot h
        have h1 := CrossingLaw.measureReal_firstHitTime_lt_add hP ha hb hay.ne Set.right_mem_uIcc
        rw [h0, add_zero] at h1
        rw [h1]
        exact one_pos
      · exact ENNReal.toReal_pos (CrossingLaw.measure_firstHitTime_lt_ne_zero hP ha hb (by
          rw [Set.uIoo_of_lt (hay.trans hyb)]; exact ⟨hay, hyb⟩)) (measure_ne_top _ _)
    have hlt : (P (x : EReal)).real {ω | firstHitTime (y : EReal) ω.1 < firstHitTime (a : EReal) ω.1} < 1 := by
      have h1 := CrossingLaw.measureReal_firstHitTime_lt_add hP ha (hI hy) hay.ne (Set.Icc_subset_uIcc ⟨hx.1, hxy.le⟩)
      have h2 : 0 < (P (x : EReal)).real {ω | firstHitTime (a : EReal) ω.1 < firstHitTime (y : EReal) ω.1} := by
        rcases hx.1.eq_or_lt with rfl | hax
        · have h0 : (P (a : EReal)).real {ω | firstHitTime (y : EReal) ω.1 < firstHitTime (a : EReal) ω.1} = 0 := by
            rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
            filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero hD (a : EReal)] with w hw (h : firstHitTime _ w.1 < firstHitTime _ w.1)
            rw [hw] at h
            exact not_lt_bot h
          rw [h0, zero_add] at h1
          rw [h1]
          exact one_pos
        · exact ENNReal.toReal_pos (CrossingLaw.measure_firstHitTime_lt_ne_zero hP (hI hy) ha (by
            rw [Set.uIoo_of_gt hay]; exact ⟨hax, hxy⟩)) (measure_ne_top _ _)
      linarith
    change (P (x : EReal)).real _ < (P (y : EReal)).real _
    rw [measureReal_eq_mul hD a (Set.Icc_subset_uIcc ⟨hxy.le, hy.2⟩)]
    exact mul_lt_of_lt_one_left hpos hlt

end Kallenberg.Internal.OneDimensionalDiffusions
