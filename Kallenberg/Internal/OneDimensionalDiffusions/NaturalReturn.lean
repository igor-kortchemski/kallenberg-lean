/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `firstHitTime_le`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Markov.StrongMarkov
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Recurrent intervals and confinement

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x : ℝ}

/-- A finite hitting time is attained. -/
private lemma eval_firstHitTime_of_ne_top {y : EReal} {w : ContinuousPath EReal}
    (h : firstHitTime y w.1 ≠ ⊤) : w.1 ((firstHitTime y w.1).untopD 0) = y := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
  rw [← hr, WithTop.untopD_coe]
  exact ((firstHitTime_eq_coe_iff w.2 y r).1 hr.symm).1

/-- If a stopping time and the hitting time of a target after it are finite, then their iterated
time is finite. -/
private lemma iteratedTime_lt_top_of_lt_top {σ : ContinuousPath EReal → WithTop ℝ≥0} {y : EReal}
    {w : ContinuousPath EReal}
    (hσ : σ w < ⊤) (hτ : firstHitTime y (w.shift ((σ w).untopD 0)).1 < ⊤) :
    iteratedTime ContinuousPath.shift σ (fun v => firstHitTime y v.1) w < ⊤ := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hσ)
  rw [MeasureTheory.iteratedTime_of_eq_coe (θ := ContinuousPath.shift) (σ := σ)
    (τ := fun v => firstHitTime y v.1) (x := w) ht.symm]
  have hσuntop : (σ w).untopD 0 = t := by rw [← ht, WithTop.untopD_coe]
  rw [hσuntop] at hτ
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hτ)
  rw [← hs, ← WithTop.coe_add]
  exact WithTop.coe_lt_top _

/-- A finite iterated time of a hitting time ends at the target. -/
private lemma eval_iteratedTime_of_ne_top {σ : ContinuousPath EReal → WithTop ℝ≥0} {y : EReal}
    {w : ContinuousPath EReal} (hσ : σ w ≠ ⊤)
    (hiter : iteratedTime ContinuousPath.shift σ (fun v => firstHitTime y v.1) w ≠ ⊤) :
    w.1 ((iteratedTime ContinuousPath.shift σ (fun v => firstHitTime y v.1) w).untopD 0) = y := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hσ
  rw [MeasureTheory.iteratedTime_of_eq_coe (θ := ContinuousPath.shift) (σ := σ)
    (τ := fun v => firstHitTime y v.1) (x := w) ht.symm] at hiter ⊢
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hiter
  have hshiftfin : firstHitTime y (w.shift t).1 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, WithTop.add_top] at hs
    exact WithTop.coe_ne_top hs
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hshiftfin)
  have hsr : s = t + r := by
    rw [← hr, ← WithTop.coe_add] at hs
    exact WithTop.coe_inj.1 hs
  have hvalr := eval_firstHitTime_of_ne_top (ne_of_lt hshiftfin)
  rw [show (firstHitTime y (w.shift t).1).untopD 0 = r by rw [← hr, WithTop.untopD_coe]] at hvalr
  change w.1 ((↑t + firstHitTime y (w.shift t).1).untopD 0) = y
  rw [← hs, WithTop.untopD_coe, hsr, add_comm t r]
  exact hvalr

/-- After a stopping time at which the path is in a fixed state `y`, a target `target` is reached in
finite time almost surely if it is reached almost surely from `y`. -/
private lemma ae_hit_after_stopping (h : IsDiffusion I P) {x y target : EReal}
    {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    (hstate : ∀ᵐ w ∂P x, τ w ≠ ⊤ → w.1 ((τ w).untopD 0) = y)
    (hfin : ∀ᵐ w ∂P x, τ w < ⊤)
    (hnext : ∀ᵐ v ∂P y, firstHitTime target v.1 < ⊤) :
    ∀ᵐ w ∂P x, iteratedTime ContinuousPath.shift τ (fun v => firstHitTime target v.1) w < ⊤ := by
  have := h.isMarkovKernel
  let A : Set (ContinuousPath EReal) := {v | firstHitTime target v.1 < ⊤}
  have hA : MeasurableSet A := by
    have hEq : A = {v : ContinuousPath EReal | firstHitTime target v.1 = ⊤}ᶜ := by
      ext v
      simp only [A, Set.mem_ofPred_eq, Set.mem_compl_iff, lt_top_iff_ne_top, ne_eq]
    rw [hEq]
    exact (HitEvents.hit target).measurableSet_eq_top.compl
  have hAcompl : P y Aᶜ = 0 := by
    have hEq : Aᶜ = {v : ContinuousPath EReal | ¬ firstHitTime target v.1 < ⊤} := by
      ext v
      simp [A]
    rw [hEq]
    exact ae_iff.1 hnext
  let F : Set (ContinuousPath EReal) := {w | τ w ≠ ⊤}
  have hF : MeasurableSet[hτ.ambientSpace] F :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ) (measurableSet_singleton ⊤).compl
  have hf : ∀ w ∈ F, τ w ≠ ⊤ := fun _ hw => hw
  have hg : Measurable (Aᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA.compl
  have hrestart := Restart.restart h x hτ hF hf hg
  simp only [lintegral_indicator_const hA.compl, one_mul] at hrestart
  have hzero : ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) Aᶜ ∂P x = 0 := by
    rw [setLIntegral_congr_fun_ae hF.1 (by
      filter_upwards [hstate] with w hw hwF
      rw [hw hwF, hAcompl]), lintegral_zero]
  rw [hzero] at hrestart
  have hs : Measurable fun w : ContinuousPath EReal => w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have hi : Measurable fun w : ContinuousPath EReal =>
      Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (w.shift ((τ w).untopD 0)) := hg.comp hs
  rw [lintegral_eq_zero_iff hi, EventuallyEq, ae_restrict_iff' hF.1] at hrestart
  filter_upwards [hrestart, hfin] with w hw hfinw
  have hshift : firstHitTime target (w.shift ((τ w).untopD 0)).1 < ⊤ := by
    by_contra hn
    have hn' : w.shift ((τ w).untopD 0) ∈ Aᶜ := by
      rw [Set.mem_compl_iff]
      exact hn
    have h3 := hw (show w ∈ F from ne_of_lt hfinw)
    rw [Set.indicator_of_mem hn'] at h3
    exact one_ne_zero h3
  exact iteratedTime_lt_top_of_lt_top hfinw hshift

/-- The alternating target `y₁, y₂, y₁, …`. -/
private noncomputable def altTarget (y₁ y₂ : ℝ) (n : ℕ) : EReal :=
  if n % 2 = 0 then (y₁ : EReal) else (y₂ : EReal)

/-- The successive alternating hitting times of `y₁, y₂, y₁, …`. -/
private noncomputable def altHitAt (y₁ y₂ : ℝ) : ℕ → ContinuousPath EReal → WithTop ℝ≥0
  | 0 => fun w => firstHitTime (altTarget y₁ y₂ 0) w.1
  | n + 1 => fun w => iteratedTime ContinuousPath.shift (altHitAt y₁ y₂ n)
      (fun v => firstHitTime (altTarget y₁ y₂ (n + 1)) v.1) w

/-- For continuous paths in the extended line, the iterated time of two optional times is optional.
-/
private lemma isStoppingTime_iteratedTime_ereal {σ τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ)
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    IsStoppingTime (Filtration.pathRightCont Continuous)
      (iteratedTime ContinuousPath.shift σ τ) := by
  let metricSpaceEReal : MetricSpace EReal := TopologicalSpace.metrizableSpaceMetric EReal
  exact Kallenberg.isStoppingTime_iteratedTime_continuousPath hσ hτ

/-- Each alternating hitting time is an optional time. -/
private lemma isStoppingTime_altHitAt (y₁ y₂ : ℝ) (n : ℕ) :
    IsStoppingTime (Filtration.pathRightCont Continuous) (altHitAt y₁ y₂ n) := by
  induction n with
  | zero => exact HitEvents.hit (altTarget y₁ y₂ 0)
  | succ n ih =>
    exact isStoppingTime_iteratedTime_ereal ih (HitEvents.hit (altTarget y₁ y₂ (n + 1)))

/-- Under recurrence, the alternating hitting times are almost surely finite and end at the
alternating targets. -/
private lemma ae_altHitAt_prop (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {y₁ y₂ x : ℝ} (hy₁ : y₁ ∈ I) (hy₂ : y₂ ∈ I) (hx : x ∈ I) :
    ∀ n : ℕ, ∀ᵐ w ∂P (x : EReal),
      altHitAt y₁ y₂ n w < ⊤ ∧ w.1 ((altHitAt y₁ y₂ n w).untopD 0) = altTarget y₁ y₂ n := by
  have hmem : ∀ n, altTarget y₁ y₂ n ∈ ((↑) '' I : Set EReal) := by
    intro n
    unfold altTarget
    split_ifs
    · exact ⟨y₁, hy₁, rfl⟩
    · exact ⟨y₂, hy₂, rfl⟩
  intro n
  induction n with
  | zero =>
    have hfin : ∀ᵐ w ∂P (x : EReal), firstHitTime (y₁ : EReal) w.1 < ⊤ := hr x hx y₁ hy₁
    filter_upwards [hfin] with w hw
    exact ⟨hw, eval_firstHitTime_of_ne_top (ne_of_lt hw)⟩
  | succ n ih =>
    obtain ⟨z, hzI, hzeq⟩ := hmem n
    obtain ⟨z', hz'I, hzeq'⟩ := hmem (n + 1)
    have hstate : ∀ᵐ w ∂P (x : EReal),
        altHitAt y₁ y₂ n w ≠ ⊤ → w.1 ((altHitAt y₁ y₂ n w).untopD 0) = altTarget y₁ y₂ n := by
      filter_upwards [ih] with w hw hwT
      exact hw.2
    have hfin : ∀ᵐ w ∂P (x : EReal), altHitAt y₁ y₂ n w < ⊤ := by
      filter_upwards [ih] with w hw
      exact hw.1
    have hnext : ∀ᵐ v ∂P (altTarget y₁ y₂ n), firstHitTime (altTarget y₁ y₂ (n + 1)) v.1 < ⊤ := by
      rw [← hzeq, ← hzeq']
      exact hr z hzI z' hz'I
    have hiter := ae_hit_after_stopping hP.toIsDiffusion (isStoppingTime_altHitAt y₁ y₂ n) hstate hfin hnext
    filter_upwards [ih, hiter] with w hw hiterw
    refine ⟨hiterw, ?_⟩
    have hnot : altHitAt y₁ y₂ n w ≠ ⊤ := ne_of_lt hw.1
    rw [show altHitAt y₁ y₂ (n + 1) w = iteratedTime ContinuousPath.shift (altHitAt y₁ y₂ n)
      (fun v => firstHitTime (altTarget y₁ y₂ (n + 1)) v.1) w from rfl]
    exact eval_iteratedTime_of_ne_top hnot (ne_of_lt hiterw)

/-- There are two distinct interior points of the interval of a regular diffusion. -/
private lemma exists_interior_pair (hP : IsRegularDiffusion I P) :
    ∃ y₁ y₂ : ℝ, y₁ ∈ interior I ∧ y₂ ∈ interior I ∧ y₁ < y₂ := by
  obtain ⟨x, hx⟩ := hP.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x - ε / 2, x + ε / 2, ?_, ?_, by linarith⟩
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have : x - ε / 2 - x = -(ε / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have : x + ε / 2 - x = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε)]
    linarith

/-- A point of the closed interval `Icc a b` which is not in the image of `I`, while `Ioo a b` is
the image of the interior, is one of the two endpoints. -/
private lemma eq_left_or_right_of_mem_Icc_of_notMem {a b y : EReal} {I : Set ℝ}
    (hint : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hy : y ∈ Set.Icc a b) (hnot : y ∉ ((↑) '' I : Set EReal)) :
    y = a ∨ y = b := by
  rcases hy with ⟨hay, hyb⟩
  rcases hay.eq_or_lt with rfl | haylt
  · exact Or.inl rfl
  · right
    rcases hyb.eq_or_lt with rfl | hyltb
    · rfl
    · exfalso
      apply hnot
      have hIoo : y ∈ Set.Ioo a b := ⟨haylt, hyltb⟩
      rw [← hint] at hIoo
      obtain ⟨z, hz, hzy⟩ := hIoo
      exact ⟨z, interior_subset hz, hzy⟩

/-- At the first hitting time of a state whose law is almost surely constant there, the shifted path
is almost surely in any almost sure event under that law. -/
private lemma ae_shift_mem_at_firstHit (h : IsDiffusion I P) {x e : EReal}
    {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) (hAe : ∀ᵐ v ∂P e, v ∈ A) :
    ∀ᵐ w ∂P x, firstHitTime e w.1 ≠ ⊤ →
      w.shift ((firstHitTime e w.1).untopD 0) ∈ A := by
  have := h.isMarkovKernel
  have hτ := HitEvents.hit e
  let F : Set (ContinuousPath EReal) := {w | firstHitTime e w.1 ≠ ⊤}
  have hF : MeasurableSet[hτ.ambientSpace] F :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ) (measurableSet_singleton ⊤).compl
  have hf : ∀ w ∈ F, firstHitTime e w.1 ≠ ⊤ := fun _ hw => hw
  have hg : Measurable (Aᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA.compl
  have hrestart := Restart.restart h x hτ hF hf hg
  simp only [lintegral_indicator_const hA.compl, one_mul] at hrestart
  have hAe0 : P e Aᶜ = 0 := ae_iff.1 hAe
  have hzero : ∫⁻ w in F, P (w.1 ((firstHitTime e w.1).untopD 0)) Aᶜ ∂P x = 0 := by
    rw [setLIntegral_congr_fun hF.1 (fun w hw => by
      rw [eval_firstHitTime_of_ne_top hw, hAe0]), lintegral_zero]
  rw [hzero] at hrestart
  have hs : Measurable fun w : ContinuousPath EReal => w.shift ((firstHitTime e w.1).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have hi : Measurable fun w : ContinuousPath EReal =>
      Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (w.shift ((firstHitTime e w.1).untopD 0)) := hg.comp hs
  rw [lintegral_eq_zero_iff hi, EventuallyEq, ae_restrict_iff' hF.1] at hrestart
  filter_upwards [hrestart] with w hw hwT
  by_contra hn
  have hn' : w.shift ((firstHitTime e w.1).untopD 0) ∈ Aᶜ := hn
  have h3 := hw hwT
  rw [Set.indicator_of_mem hn'] at h3
  exact one_ne_zero h3

/-- An exterior state is absorbing: after it is first reached, the path stays there. -/
private lemma ae_absorbed_after_firstHit (h : IsDiffusion I P) {x e : EReal}
    (he : e ∉ ((↑) '' I : Set EReal)) :
    ∀ᵐ w ∂P x, firstHitTime e w.1 ≠ ⊤ →
      ∀ t : ℝ≥0, firstHitTime e w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = e := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (α := ℝ≥0)
  have hsingle (n : ℕ) : MeasurableSet {v : ContinuousPath EReal | v.1 (q n) = e} := by
    have hmeas : Measurable fun v : ContinuousPath EReal => v.1 (q n) :=
      (measurable_pi_apply (q n)).comp measurable_subtype_coe
    exact hmeas (measurableSet_singleton e)
  have hAe (n : ℕ) : ∀ᵐ v ∂P e, v ∈ {v : ContinuousPath EReal | v.1 (q n) = e} := by
    filter_upwards [h.ae_eq_of_notMem e he] with v hv
    exact hv (q n)
  have hall : ∀ᵐ w ∂P x, ∀ n, firstHitTime e w.1 ≠ ⊤ →
      (w.shift ((firstHitTime e w.1).untopD 0)).1 (q n) = e :=
    ae_all_iff.2 fun n => ae_shift_mem_at_firstHit h (hsingle n) (hAe n)
  filter_upwards [hall] with w hw hwT t ht
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hwT
  have hru : (firstHitTime e w.1).untopD 0 = r := by rw [← hr, WithTop.untopD_coe]
  have hq_eq : ∀ n, (w.shift r).1 (q n) = e := by
    intro n
    have h1 := hw n hwT
    rwa [hru] at h1
  have hclosed : IsClosed {u : ℝ≥0 | (w.shift r).1 u = e} :=
    isClosed_singleton.preimage (w.shift r).2
  have hrange : Set.range q ⊆ {u : ℝ≥0 | (w.shift r).1 u = e} := by
    rintro u ⟨n, rfl⟩
    exact hq_eq n
  have hsub : (Set.univ : Set ℝ≥0) ⊆ {u : ℝ≥0 | (w.shift r).1 u = e} := by
    rw [← hq.closure_range, ← hclosed.closure_eq]
    exact closure_mono hrange
  have hallu : ∀ u : ℝ≥0, (w.shift r).1 u = e := fun u => hsub (Set.mem_univ u)
  have htr : r ≤ t := by
    rw [← WithTop.coe_le_coe, hr]
    exact ht
  have ht_eq : w.1 t = (w.shift r).1 (t - r) := by
    change w.1 t = w.1 (t - r + r)
    rw [tsub_add_cancel_of_le htr]
  rw [ht_eq]
  exact hallu (t - r)

/-- The successive alternating hitting times satisfy the iterated-time relation at each step. -/
private lemma altHitAt_succ_eq_coe_add {y₁ y₂ : ℝ} {w : ContinuousPath EReal} {n : ℕ}
    (hσ : altHitAt y₁ y₂ n w ≠ ⊤) :
    altHitAt y₁ y₂ (n + 1) w =
      (↑((altHitAt y₁ y₂ n w).untopD 0) : WithTop ℝ≥0) +
        firstHitTime (altTarget y₁ y₂ (n + 1)) (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1 := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hσ
  have htu : (altHitAt y₁ y₂ n w).untopD 0 = t := by rw [← ht, WithTop.untopD_coe]
  rw [htu]
  exact MeasureTheory.iteratedTime_of_eq_coe (θ := ContinuousPath.shift) (σ := altHitAt y₁ y₂ n)
    (τ := fun v => firstHitTime (altTarget y₁ y₂ (n + 1)) v.1) (x := w) ht.symm

/-- The finite value of the next alternating hitting time is the sum of the previous value and the
remaining hitting time. -/
private lemma altHitAt_succ_untopD {y₁ y₂ : ℝ} {w : ContinuousPath EReal} {n : ℕ}
    (hσ : altHitAt y₁ y₂ n w ≠ ⊤) (hiter : altHitAt y₁ y₂ (n + 1) w ≠ ⊤) :
    (altHitAt y₁ y₂ (n + 1) w).untopD 0 =
      (altHitAt y₁ y₂ n w).untopD 0 +
        (firstHitTime (altTarget y₁ y₂ (n + 1))
          (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1).untopD 0 := by
  rw [altHitAt_succ_eq_coe_add hσ] at hiter ⊢
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hiter
  have hτfin : firstHitTime (altTarget y₁ y₂ (n + 1))
      (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1 ≠ ⊤ := by
    intro htop
    rw [htop, WithTop.add_top] at hs
    exact WithTop.coe_ne_top hs
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτfin
  have hsr : s = (altHitAt y₁ y₂ n w).untopD 0 + r := by
    rw [← hr, ← WithTop.coe_add] at hs
    exact WithTop.coe_inj.1 hs
  rw [show (↑((altHitAt y₁ y₂ n w).untopD 0) + firstHitTime (altTarget y₁ y₂ (n + 1))
      (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1).untopD 0 = s by rw [← hs, WithTop.untopD_coe]]
  rw [hsr, show (firstHitTime (altTarget y₁ y₂ (n + 1))
      (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1).untopD 0 = r by rw [← hr, WithTop.untopD_coe]]

/-- Consecutive alternating targets are different. -/
private lemma altTarget_ne_succ {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) (n : ℕ) :
    altTarget y₁ y₂ n ≠ altTarget y₁ y₂ (n + 1) := by
  unfold altTarget
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h', EReal.coe_injective.ne hne]
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h, h', EReal.coe_injective.ne hne.symm]

/-- The alternating hitting times of a path are strictly increasing. -/
private lemma altHitAt_strictMono_untopD {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) {w : ContinuousPath EReal}
    (hval : ∀ n, w.1 ((altHitAt y₁ y₂ n w).untopD 0) = altTarget y₁ y₂ n)
    (hfin : ∀ n, altHitAt y₁ y₂ n w < ⊤) :
    StrictMono fun n => (altHitAt y₁ y₂ n w).untopD 0 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hσ : altHitAt y₁ y₂ n w ≠ ⊤ := ne_of_lt (hfin n)
  have hiter : altHitAt y₁ y₂ (n + 1) w ≠ ⊤ := ne_of_lt (hfin (n + 1))
  have hsum := altHitAt_succ_eq_coe_add (y₁ := y₁) (y₂ := y₂) (w := w) (n := n) hσ
  have hτfin : firstHitTime (altTarget y₁ y₂ (n + 1))
      (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1 ≠ ⊤ := by
    intro htop
    rw [show altHitAt y₁ y₂ (n + 1) w = _ from hsum, htop, WithTop.add_top] at hiter
    exact hiter rfl
  have hpos : 0 < (firstHitTime (altTarget y₁ y₂ (n + 1))
      (w.shift ((altHitAt y₁ y₂ n w).untopD 0)).1).untopD 0 := by
    rw [pos_iff_ne_zero]
    intro h0
    have hval_shift := eval_firstHitTime_of_ne_top hτfin
    rw [h0] at hval_shift
    change w.1 (0 + (altHitAt y₁ y₂ n w).untopD 0) = altTarget y₁ y₂ (n + 1) at hval_shift
    rw [zero_add] at hval_shift
    exact altTarget_ne_succ hne n ((hval n).symm.trans hval_shift)
  rw [altHitAt_succ_untopD hσ hiter]
  exact lt_add_of_pos_right _ hpos

/-- A continuous path cannot alternate infinitely many times between two distinct values inside a
compact time interval. -/
private lemma not_strictMono_altTarget_bounded {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) {w : ContinuousPath EReal}
    {r : ℝ≥0} {t : ℕ → ℝ≥0} (hmono : StrictMono t) (htr : ∀ n, t n < r)
    (hval : ∀ n, w.1 (t n) = altTarget y₁ y₂ n) : False := by
  have hbdd : BddAbove (Set.range t) := ⟨r, by rintro y ⟨n, rfl⟩; exact (htr n).le⟩
  let L : ℝ≥0 := ⨆ n, t n
  have htend : Tendsto t atTop (𝓝 L) := tendsto_atTop_ciSup hmono.monotone hbdd
  have hwlim : Tendsto (fun n : ℕ => w.1 (t n)) atTop (𝓝 (w.1 L)) :=
    (w.2.tendsto L).comp htend
  have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun a ha => ?_⟩
    nlinarith
  have h2k1 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun a ha => ?_⟩
    nlinarith
  have heven : Tendsto (fun k : ℕ => w.1 (t (2 * k))) atTop (𝓝 (w.1 L)) := hwlim.comp h2k
  have hodd : Tendsto (fun k : ℕ => w.1 (t (2 * k + 1))) atTop (𝓝 (w.1 L)) := hwlim.comp h2k1
  have heven_eq : (fun k : ℕ => w.1 (t (2 * k))) = fun _ => (y₁ : EReal) := by
    funext k
    rw [hval (2 * k)]
    simp [altTarget]
  have hodd_eq : (fun k : ℕ => w.1 (t (2 * k + 1))) = fun _ => (y₂ : EReal) := by
    funext k
    rw [hval (2 * k + 1)]
    simp [altTarget]
  have hy1 : w.1 L = (y₁ : EReal) := by
    rw [heven_eq] at heven
    exact tendsto_nhds_unique heven tendsto_const_nhds
  have hy2 : w.1 L = (y₂ : EReal) := by
    rw [hodd_eq] at hodd
    exact tendsto_nhds_unique hodd tendsto_const_nhds
  exact hne (EReal.coe_injective (hy1.symm.trans hy2))

/-- [kallenberg2021], Theorem 33.15: a recurrent diffusion does not leave its interval. -/
theorem NaturalReturn.confined (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hx : x ∈ I) :
    ∀ᵐ w ∂P (x : EReal), ∀ t, w.1 t ∈ ((↑) '' I : Set EReal) := by
  obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  obtain ⟨y₁, y₂, hy₁int, hy₂int, hy₁y₂⟩ := exists_interior_pair hP
  have hy₁ : y₁ ∈ I := interior_subset hy₁int
  have hy₂ : y₂ ∈ I := interior_subset hy₂int
  have hmem : ∀ n, altTarget y₁ y₂ n ∈ ((↑) '' I : Set EReal) := by
    intro n
    unfold altTarget
    split_ifs
    · exact ⟨y₁, hy₁, rfl⟩
    · exact ⟨y₂, hy₂, rfl⟩
  have hall : ∀ᵐ w ∂P (x : EReal), ∀ n,
      altHitAt y₁ y₂ n w < ⊤ ∧ w.1 ((altHitAt y₁ y₂ n w).untopD 0) = altTarget y₁ y₂ n :=
    ae_all_iff.2 (ae_altHitAt_prop hP hr hy₁ hy₂ hx)
  have hbad (e : EReal) (he : e ∉ ((↑) '' I : Set EReal)) :
      ∀ᵐ w ∂P (x : EReal), firstHitTime e w.1 ≠ ⊤ →
        ∀ t : ℝ≥0, firstHitTime e w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = e :=
    ae_absorbed_after_firstHit hP.toIsDiffusion he
  have habs_a : ∀ᵐ w ∂P (x : EReal),
      a ∉ ((↑) '' I : Set EReal) → firstHitTime a w.1 ≠ ⊤ →
        ∀ t : ℝ≥0, firstHitTime a w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = a := by
    by_cases ha : a ∈ ((↑) '' I : Set EReal)
    · exact ae_of_all _ (fun w h => absurd ha h)
    · filter_upwards [hbad a ha] with w hw _ hT
      exact hw hT
  have habs_b : ∀ᵐ w ∂P (x : EReal),
      b ∉ ((↑) '' I : Set EReal) → firstHitTime b w.1 ≠ ⊤ →
        ∀ t : ℝ≥0, firstHitTime b w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = b := by
    by_cases hb : b ∈ ((↑) '' I : Set EReal)
    · exact ae_of_all _ (fun w h => absurd hb h)
    · filter_upwards [hbad b hb] with w hw _ hT
      exact hw hT
  filter_upwards [hP.toIsDiffusion.ae_mem_closure x hx, hall, habs_a, habs_b] with w hwcl hval ha_abs hb_abs
  intro s
  by_contra hnot
  have hcl_s : w.1 s ∈ Set.Icc a b := by
    have h1 := hwcl s
    rwa [hcl] at h1
  have hdecomp : w.1 s = a ∨ w.1 s = b := eq_left_or_right_of_mem_Icc_of_notMem hint hcl_s hnot
  rcases hdecomp with hsa | hsb
  · have hnot_a : a ∉ ((↑) '' I : Set EReal) := fun ha => hnot (by rwa [hsa])
    have hτs : firstHitTime a w.1 ≤ (s : WithTop ℝ≥0) := HitEvents.firstHitTime_le hsa
    have hτne : firstHitTime a w.1 ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hτs (WithTop.coe_lt_top s))
    have habs_e : ∀ t : ℝ≥0, firstHitTime a w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = a :=
      ha_abs hnot_a hτne
    have htr : ∀ n, (altHitAt y₁ y₂ n w).untopD 0 < s := by
      intro n
      by_contra hn
      have hns : s ≤ (altHitAt y₁ y₂ n w).untopD 0 := not_lt.1 hn
      have h1 : w.1 ((altHitAt y₁ y₂ n w).untopD 0) = a :=
        habs_e _ (hτs.trans (WithTop.coe_le_coe.2 hns))
      have h2 : w.1 ((altHitAt y₁ y₂ n w).untopD 0) ∈ ((↑) '' I : Set EReal) := by
        rw [(hval n).2]
        exact hmem n
      rw [h1] at h2
      exact hnot_a h2
    have hmono : StrictMono fun n => (altHitAt y₁ y₂ n w).untopD 0 :=
      altHitAt_strictMono_untopD (ne_of_lt hy₁y₂) (fun n => (hval n).2) (fun n => (hval n).1)
    exact not_strictMono_altTarget_bounded (ne_of_lt hy₁y₂) hmono htr (fun n => (hval n).2)
  · have hnot_b : b ∉ ((↑) '' I : Set EReal) := fun hb => hnot (by rwa [hsb])
    have hτs : firstHitTime b w.1 ≤ (s : WithTop ℝ≥0) := HitEvents.firstHitTime_le hsb
    have hτne : firstHitTime b w.1 ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hτs (WithTop.coe_lt_top s))
    have habs_e : ∀ t : ℝ≥0, firstHitTime b w.1 ≤ (t : WithTop ℝ≥0) → w.1 t = b :=
      hb_abs hnot_b hτne
    have htr : ∀ n, (altHitAt y₁ y₂ n w).untopD 0 < s := by
      intro n
      by_contra hn
      have hns : s ≤ (altHitAt y₁ y₂ n w).untopD 0 := not_lt.1 hn
      have h1 : w.1 ((altHitAt y₁ y₂ n w).untopD 0) = b :=
        habs_e _ (hτs.trans (WithTop.coe_le_coe.2 hns))
      have h2 : w.1 ((altHitAt y₁ y₂ n w).untopD 0) ∈ ((↑) '' I : Set EReal) := by
        rw [(hval n).2]
        exact hmem n
      rw [h1] at h2
      exact hnot_b h2
    have hmono : StrictMono fun n => (altHitAt y₁ y₂ n w).untopD 0 :=
      altHitAt_strictMono_untopD (ne_of_lt hy₁y₂) (fun n => (hval n).2) (fun n => (hval n).1)
    exact not_strictMono_altTarget_bounded (ne_of_lt hy₁y₂) hmono htr (fun n => (hval n).2)

/-- If the hitting time of a state is at most a finite time, the state is visited at some time no
later than that. -/
private lemma exists_eval_of_firstHitTime_le {y : EReal} {w : ContinuousPath EReal} {r : ℝ≥0}
    (h : firstHitTime y w.1 ≤ (r : WithTop ℝ≥0)) :
    ∃ s : ℝ≥0, s ≤ r ∧ w.1 s = y := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  refine ⟨s, WithTop.coe_le_coe.1 ?_, ?_⟩
  · rwa [← hs] at h
  · exact ((firstHitTime_eq_coe_iff w.2 y s).1 hs.symm).1

/-- If a sequence of barriers approaches an exterior state `e` from the side of `x`, then a path
started at `x` reaches `y` before `e` iff it reaches `y` before one of the barriers. -/
private lemma ae_firstHitTime_lt_iff_exists_lt {e x y : ℝ} {a : ℕ → ℝ}
    (hae0 : ∀ᵐ w ∂P (x : EReal), w.1 0 = (x : EReal))
    (ha_between : ∀ n, (a n - e) * (x - a n) > 0)
    (ha_tendsto : Tendsto a atTop (𝓝 e)) :
    ∀ᵐ w ∂P (x : EReal),
      firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1 ↔
        ∃ n, firstHitTime (y : EReal) w.1 < firstHitTime (a n : EReal) w.1 := by
  filter_upwards [hae0] with w hw0
  constructor
  · intro hlt
    have hτy_lt_top : firstHitTime (y : EReal) w.1 < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hτy_lt_top)
    let K : Set EReal := w.1 '' Set.Icc 0 r
    have hKclosed : IsClosed K := (isCompact_Icc.image w.2).isClosed
    have heK : (e : EReal) ∉ K := by
      rintro ⟨s, hs, hse⟩
      have hτe : firstHitTime (e : EReal) w.1 ≤ (s : WithTop ℝ≥0) :=
        HitEvents.firstHitTime_le hse
      have hsr : (s : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hs.2
      have hle : firstHitTime (e : EReal) w.1 ≤ (r : WithTop ℝ≥0) := hτe.trans hsr
      have hcontra : firstHitTime (y : EReal) w.1 < (r : WithTop ℝ≥0) := hlt.trans_le hle
      rw [← hr] at hcontra
      exact lt_irrefl _ hcontra
    have hcont_a : Tendsto (fun n => (a n : EReal)) atTop (𝓝 (e : EReal)) :=
      (continuous_coe_real_ereal.tendsto e).comp ha_tendsto
    have hneigh : Kᶜ ∈ 𝓝 (e : EReal) := hKclosed.isOpen_compl.mem_nhds heK
    obtain ⟨n, hn⟩ := (hcont_a.eventually hneigh).exists
    refine ⟨n, ?_⟩
    rw [← hr]
    by_contra hle
    have hτle : firstHitTime (a n : EReal) w.1 ≤ (r : WithTop ℝ≥0) := not_lt.1 hle
    obtain ⟨s, hsr, hse⟩ := exists_eval_of_firstHitTime_le hτle
    exact hn ⟨s, ⟨zero_le, hsr⟩, hse⟩
  · rintro ⟨n, hn⟩
    have hprod := ha_between n
    have huIcc : (a n : EReal) ∈ Set.uIcc (w.1 0) (e : EReal) := by
      rw [hw0]
      rw [Set.mem_uIcc]
      rcases lt_or_gt_of_ne (show e ≠ a n by intro h; rw [h] at hprod; nlinarith) with hlt | hgt
      · have hle : a n < x := by
          by_contra hx
          nlinarith
        exact Or.inr ⟨EReal.coe_le_coe_iff.2 hlt.le, EReal.coe_le_coe_iff.2 hle.le⟩
      · have hle : x < a n := by
          by_contra hx
          nlinarith
        exact Or.inl ⟨EReal.coe_le_coe_iff.2 hle.le, EReal.coe_le_coe_iff.2 hgt.le⟩
    exact hn.trans_le (HitEvents.cross w huIcc)

/-- If a sequence of barriers approaches an end `e` from the side of `x` and stays between `e` and
`x`, the probability to reach `y` before `e` is a limit of crossing probabilities and is strictly
below one. -/
private lemma measureReal_firstHitTime_lt_lt_one_of_barriers
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {e x y : ℝ} {a : ℕ → ℝ}
    (hy : y ∈ I)
    (hord : (e < x ∧ x < y) ∨ (y < x ∧ x < e))
    (haI : ∀ n, a n ∈ I)
    (ha_between : ∀ n, (a n - e) * (x - a n) > 0)
    (ha_mono : ∀ n m, n ≤ m → (a n : EReal) ∈ Set.uIcc (x : EReal) (a m : EReal))
    (ha_tendsto : Tendsto a atTop (𝓝 e)) :
    (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1} < 1 := by
  have := hP.isMarkovKernel
  let B : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | firstHitTime (y : EReal) w.1 < firstHitTime (a n : EReal) w.1}
  let C : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | w.1 0 = (x : EReal)} ∩ B n
  have hCmono : Monotone C := by
    intro n m hnm w hw
    rcases hw with ⟨hw0, hwB⟩
    refine ⟨hw0, ?_⟩
    have huIcc : (a n : EReal) ∈ Set.uIcc (w.1 0) (a m : EReal) := by
      rw [hw0]
      exact ha_mono n m hnm
    exact hwB.trans_le (HitEvents.cross w huIcc)
  have hCeqB : ∀ n, P (x : EReal) (C n) = P (x : EReal) (B n) := by
    intro n
    refine measure_congr ?_
    filter_upwards [hP.ae_eval_zero x] with w hw
    simp [C, hw]
  have hunion : {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1}
      =ᵐ[P (x : EReal)] ⋃ n, C n := by
    filter_upwards [ae_firstHitTime_lt_iff_exists_lt (hP.ae_eval_zero x) ha_between ha_tendsto,
      hP.ae_eval_zero x] with w hw hw0
    apply propext
    rw [Set.mem_iUnion]
    simp only [C, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := hw.mp hlt
      exact ⟨n, hw0, hn⟩
    · rintro ⟨n, -, hn⟩
      exact hw.mpr ⟨n, hn⟩
  have hunion_meas : P (x : EReal) {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1}
      = P (x : EReal) (⋃ n, C n) := measure_congr hunion
  have hlimB : Tendsto (fun n => (P (x : EReal)).real (B n)) atTop
      (𝓝 ((P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1})) := by
    have htend : Tendsto (fun n => P (x : EReal) (C n)) atTop (𝓝 (P (x : EReal) (⋃ n, C n))) :=
      tendsto_measure_iUnion_atTop hCmono
    rw [← hunion_meas] at htend
    have htend_real : Tendsto (fun n => (P (x : EReal)).real (C n)) atTop
        (𝓝 ((P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1})) := by
      have hcomp := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
      simpa only [Function.comp_def, Measure.real] using hcomp
    refine htend_real.congr' ?_
    filter_upwards with n
    simpa only [Measure.real] using congrArg ENNReal.toReal (hCeqB n)
  rcases hord with ⟨hex, hxy⟩ | ⟨hyx, hxe⟩
  · have hax : ∀ n, a n < x := by
      intro n
      by_contra hn
      have hge : x ≤ a n := not_lt.1 hn
      nlinarith [ha_between n]
    have hay : ∀ n, a n < y := fun n => (hax n).trans hxy
    have hBval : ∀ n, (P (x : EReal)).real (B n) = (x - a n) / (y - a n) := by
      intro n
      have h := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) (haI n) hy (hay n)
        ⟨(hax n).le, hxy.le⟩
      simpa [B] using h
    have hlim : Tendsto (fun n => (x - a n) / (y - a n)) atTop (𝓝 ((x - e) / (y - e))) := by
      refine (tendsto_const_nhds.sub ha_tendsto).div (tendsto_const_nhds.sub ha_tendsto) ?_
      linarith
    have hlim' : Tendsto (fun n => (P (x : EReal)).real (B n)) atTop (𝓝 ((x - e) / (y - e))) :=
      hlim.congr' (Eventually.of_forall fun n => (hBval n).symm)
    rw [tendsto_nhds_unique hlimB hlim']
    exact (div_lt_one (by linarith)).2 (by linarith)
  · have hax : ∀ n, x < a n := by
      intro n
      by_contra hn
      have hle : a n ≤ x := not_lt.1 hn
      nlinarith [ha_between n]
    have hay : ∀ n, y < a n := fun n => hyx.trans (hax n)
    have hBval : ∀ n, (P (x : EReal)).real (B n) = 1 - (x - y) / (a n - y) := by
      intro n
      have hne : y ≠ a n := (hay n).ne
      have hxIcc : x ∈ Set.Icc y (a n) := ⟨hyx.le, (hax n).le⟩
      have huIcc : x ∈ Set.uIcc y (a n) := by
        rw [Set.uIcc_of_le (hay n).le]
        exact hxIcc
      have hcomp := CrossingLaw.measureReal_firstHitTime_lt_add hP hy (haI n) hne huIcc
      have hscale := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) hy (haI n) (hay n) hxIcc
      have hscale' : (P (x : EReal)).real {w | firstHitTime (a n : EReal) w.1 < firstHitTime (y : EReal) w.1}
          = (x - y) / (a n - y) := by simpa using hscale
      have hval : (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (a n : EReal) w.1}
          = 1 - (x - y) / (a n - y) := by
        rw [hscale'] at hcomp
        linarith
      simpa [B] using hval
    have hlim : Tendsto (fun n => 1 - (x - y) / (a n - y)) atTop (𝓝 (1 - (x - y) / (e - y))) := by
      have hden : Tendsto (fun n => a n - y) atTop (𝓝 (e - y)) :=
        ha_tendsto.sub tendsto_const_nhds
      have hdiv : Tendsto (fun n => (x - y) / (a n - y)) atTop (𝓝 ((x - y) / (e - y))) :=
        tendsto_const_nhds.div hden (by linarith)
      exact tendsto_const_nhds.sub hdiv
    have hlim' : Tendsto (fun n => (P (x : EReal)).real (B n)) atTop (𝓝 (1 - (x - y) / (e - y))) :=
      hlim.congr' (Eventually.of_forall fun n => (hBval n).symm)
    rw [tendsto_nhds_unique hlimB hlim']
    have hpos : 0 < (x - y) / (e - y) := div_pos (by linarith) (by linarith)
    linarith

/-- A real number whose coercion lies in the image of a set of reals lies in that set. -/
private lemma mem_of_coe_mem_image {s : Set ℝ} {x : ℝ} (h : (x : EReal) ∈ ((↑) '' s : Set EReal)) : x ∈ s := by
  obtain ⟨z, hz, hzx⟩ := h
  have hzx' : z = x := EReal.coe_injective hzx
  rwa [hzx'] at hz

/-- Under a recurrent diffusion, if `e` is outside the interval and `x, y` are in it, the path
started at `x` reaches `y` before `e` almost surely. -/
private lemma measureReal_firstHitTime_lt_eq_one_of_confined
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {e x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (he : (e : EReal) ∉ ((↑) '' I : Set EReal)) :
    (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1} = 1 := by
  have := hP.isMarkovKernel
  have hconf : ∀ᵐ w ∂P (x : EReal), ∀ t, w.1 t ∈ ((↑) '' I : Set EReal) := NaturalReturn.confined hP hr hx
  have hrec : ∀ᵐ w ∂P (x : EReal), firstHitTime (y : EReal) w.1 < ⊤ := hr x hx y hy
  have hτe_top : ∀ᵐ w ∂P (x : EReal), firstHitTime (e : EReal) w.1 = ⊤ := by
    filter_upwards [hconf] with w hw
    unfold firstHitTime
    have hempty : {t : ℝ≥0 | w.1 t = (e : EReal)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact he (h ▸ hw t)
    rw [hempty, Set.image_empty, sInf_empty]
  have hgood : ∀ᵐ w ∂P (x : EReal),
      firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1 := by
    filter_upwards [hrec, hτe_top] with w h1 h2
    rwa [h2]
  have hAmeas : MeasurableSet {w : ContinuousPath EReal |
      firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1} :=
    CrossingLaw.measurableSet_firstHitTime_lt (e : EReal) (y : EReal)
  have hcompl : P (x : EReal) {w : ContinuousPath EReal |
      firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1}ᶜ = 0 := by
    rw [Set.compl_ofPred]
    exact ae_iff.1 hgood
  have hprob : P (x : EReal) {w : ContinuousPath EReal |
      firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1} = 1 :=
    (prob_compl_eq_zero_iff hAmeas).1 hcompl
  rw [Measure.real, hprob]
  rfl

/-- A finite point of the closure of the interval of a recurrent diffusion belongs to the interval.
-/
private lemma mem_of_mem_closure_of_recurrent
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hr : IsRecurrentDiffusion I P)
    {e : ℝ} (he : e ∈ closure I) : e ∈ I := by
  by_contra heI
  obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have heIcc : (e : EReal) ∈ Set.Icc a b := by
    have h := he
    rw [hclI] at h
    exact h
  have hnot_image : (e : EReal) ∉ ((↑) '' I : Set EReal) := by
    rintro ⟨z, hz, hze⟩
    apply heI
    rw [← EReal.coe_injective hze]
    exact hz
  have hdecomp : (e : EReal) = a ∨ (e : EReal) = b :=
    eq_left_or_right_of_mem_Icc_of_notMem hint heIcc hnot_image
  obtain ⟨y, hy_int⟩ := hP.nonempty_interior
  have hyIoo : (y : EReal) ∈ Set.Ioo a b := by
    have h := Set.mem_image_of_mem (fun z : ℝ => (z : EReal)) hy_int
    rwa [hint] at h
  have hyI : y ∈ I := interior_subset hy_int
  rcases hdecomp with he_a | he_b
  · -- left endpoint: `e = a`
    have he_lt_y : e < y := by
      have h : (e : EReal) < (y : EReal) := by rw [he_a]; exact hyIoo.1
      exact EReal.coe_lt_coe_iff.1 h
    let x : ℝ := (e + y) / 2
    have hx_bounds : e < x ∧ x < y := by constructor <;> dsimp [x] <;> linarith
    have hx_int : x ∈ interior I := by
      have hxIoo : (x : EReal) ∈ Set.Ioo a b := by
        rw [← he_a]
        refine ⟨EReal.coe_lt_coe_iff.2 hx_bounds.1, ?_⟩
        exact (EReal.coe_lt_coe_iff.2 hx_bounds.2).trans hyIoo.2
      rw [← hint] at hxIoo
      exact mem_of_coe_mem_image hxIoo
    have hxI : x ∈ I := interior_subset hx_int
    let seq : ℕ → ℝ := fun n => e + (x - e) / ((n : ℝ) + 2)
    have hseq_tendsto : Tendsto seq atTop (𝓝 e) := by
      have h1 : Tendsto (fun n : ℕ => (x - e) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (x - e)
      have h2 := h1.comp (tendsto_add_atTop_nat 2)
      have hzero : Tendsto (fun n : ℕ => (x - e) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using h2
      simpa [seq] using tendsto_const_nhds.add hzero
    have hfrac_pos : ∀ n : ℕ, 0 < (x - e) / ((n : ℝ) + 2) := fun n =>
      div_pos (by linarith) (by positivity)
    have hfrac_lt : ∀ n : ℕ, (x - e) / ((n : ℝ) + 2) < x - e := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hseq_between : ∀ n, (seq n - e) * (x - seq n) > 0 := by
      intro n
      have h1 := hfrac_pos n
      have h2 := hfrac_lt n
      have h3 : e < seq n := by dsimp [seq]; linarith
      have h4 : seq n < x := by dsimp [seq]; linarith
      nlinarith
    have hseq_I : ∀ n, seq n ∈ I := by
      intro n
      have h1 := hfrac_pos n
      have h2 := hfrac_lt n
      have hgt : e < seq n := by dsimp [seq]; linarith
      have hlt : seq n < y := by dsimp [seq]; linarith
      have hIoo : (seq n : EReal) ∈ Set.Ioo a b := by
        rw [← he_a]
        refine ⟨EReal.coe_lt_coe_iff.2 hgt, ?_⟩
        exact (EReal.coe_lt_coe_iff.2 hlt).trans hyIoo.2
      rw [← hint] at hIoo
      exact interior_subset (mem_of_coe_mem_image hIoo)
    have hseq_mono : ∀ n m, n ≤ m → (seq n : EReal) ∈ Set.uIcc (x : EReal) (seq m : EReal) := by
      intro n m hnm
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle_den : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnm 2
      have hfrac : (x - e) / ((m : ℝ) + 2) ≤ (x - e) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by linarith) hden hle_den
      have hle : seq m ≤ seq n := by dsimp [seq]; linarith
      have hlt_x : seq n < x := by
        have h1 := hfrac_pos n
        have h2 := hfrac_lt n
        dsimp [seq]; linarith
      rw [Set.mem_uIcc]
      exact Or.inr ⟨EReal.coe_le_coe_iff.2 hle, EReal.coe_le_coe_iff.2 hlt_x.le⟩
    have hlt_one := measureReal_firstHitTime_lt_lt_one_of_barriers hP hs (e := e) (x := x) (y := y)
      (a := seq) hyI (Or.inl hx_bounds) hseq_I hseq_between hseq_mono hseq_tendsto
    have heq_one := measureReal_firstHitTime_lt_eq_one_of_confined hP hr hxI hyI hnot_image
    linarith
  · -- right endpoint: `e = b`
    have hy_lt_e : y < e := by
      have h : (y : EReal) < (e : EReal) := by rw [he_b]; exact hyIoo.2
      exact EReal.coe_lt_coe_iff.1 h
    let x : ℝ := (e + y) / 2
    have hx_bounds : y < x ∧ x < e := by constructor <;> dsimp [x] <;> linarith
    have hx_int : x ∈ interior I := by
      have hxIoo : (x : EReal) ∈ Set.Ioo a b := by
        rw [← he_b]
        refine ⟨hyIoo.1.trans (EReal.coe_lt_coe_iff.2 hx_bounds.1), EReal.coe_lt_coe_iff.2 hx_bounds.2⟩
      rw [← hint] at hxIoo
      exact mem_of_coe_mem_image hxIoo
    have hxI : x ∈ I := interior_subset hx_int
    let seq : ℕ → ℝ := fun n => e - (e - x) / ((n : ℝ) + 2)
    have hseq_tendsto : Tendsto seq atTop (𝓝 e) := by
      have h1 : Tendsto (fun n : ℕ => (e - x) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (e - x)
      have h2 := h1.comp (tendsto_add_atTop_nat 2)
      have hzero : Tendsto (fun n : ℕ => (e - x) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using h2
      have h3 : Tendsto (fun n : ℕ => e - (e - x) / ((n : ℝ) + 2)) atTop (𝓝 (e - 0)) :=
        tendsto_const_nhds.sub hzero
      simpa [seq] using h3
    have hfrac_pos : ∀ n : ℕ, 0 < (e - x) / ((n : ℝ) + 2) := fun n =>
      div_pos (by linarith) (by positivity)
    have hfrac_lt : ∀ n : ℕ, (e - x) / ((n : ℝ) + 2) < e - x := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hseq_between : ∀ n, (seq n - e) * (x - seq n) > 0 := by
      intro n
      have h1 := hfrac_pos n
      have h2 := hfrac_lt n
      have h3 : x < seq n := by dsimp [seq]; linarith
      have h4 : seq n < e := by dsimp [seq]; linarith
      nlinarith
    have hseq_I : ∀ n, seq n ∈ I := by
      intro n
      have h1 := hfrac_pos n
      have h2 := hfrac_lt n
      have hgt : y < seq n := by dsimp [seq]; linarith
      have hlt : seq n < e := by dsimp [seq]; linarith
      have hIoo : (seq n : EReal) ∈ Set.Ioo a b := by
        rw [← he_b]
        refine ⟨hyIoo.1.trans (EReal.coe_lt_coe_iff.2 hgt), EReal.coe_lt_coe_iff.2 hlt⟩
      rw [← hint] at hIoo
      exact interior_subset (mem_of_coe_mem_image hIoo)
    have hseq_mono : ∀ n m, n ≤ m → (seq n : EReal) ∈ Set.uIcc (x : EReal) (seq m : EReal) := by
      intro n m hnm
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle_den : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnm 2
      have hfrac : (e - x) / ((m : ℝ) + 2) ≤ (e - x) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by linarith) hden hle_den
      have hle : seq n ≤ seq m := by dsimp [seq]; linarith
      have hlt_x : x < seq n := by
        have h1 := hfrac_pos n
        have h2 := hfrac_lt n
        dsimp [seq]; linarith
      rw [Set.mem_uIcc]
      exact Or.inl ⟨EReal.coe_le_coe_iff.2 hlt_x.le, EReal.coe_le_coe_iff.2 hle⟩
    have hlt_one := measureReal_firstHitTime_lt_lt_one_of_barriers hP hs (e := e) (x := x) (y := y)
      (a := seq) hyI (Or.inr hx_bounds) hseq_I hseq_between hseq_mono hseq_tendsto
    have heq_one := measureReal_firstHitTime_lt_eq_one_of_confined hP hr hxI hyI hnot_image
    linarith

/-- If `e` is absorbing and different from `y`, a recurrent path started at `x` cannot hit `e`
before `y`. -/
private lemma measureReal_firstHitTime_lt_eq_zero_of_absorbing
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {e x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (habs : IsAbsorbingPoint P (e : EReal)) (hey : e ≠ y) :
    (P (x : EReal)).real {w | firstHitTime (e : EReal) w.1 < firstHitTime (y : EReal) w.1} = 0 := by
  have := hP.isMarkovKernel
  have hτy_fin : ∀ᵐ w ∂P (x : EReal), firstHitTime (y : EReal) w.1 < ⊤ := hr x hx y hy
  have hAe : ∀ᵐ v ∂P (e : EReal), firstHitTime (y : EReal) v.1 = ⊤ := by
    filter_upwards [habs] with v hv
    unfold firstHitTime
    have hempty : {t : ℝ≥0 | v.1 t = (y : EReal)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hey (EReal.coe_injective ((hv t).symm.trans h))
    rw [hempty, Set.image_empty, sInf_empty]
  have hshift := ae_shift_mem_at_firstHit hP.toIsDiffusion (x := (x : EReal))
    (A := {v : ContinuousPath EReal | firstHitTime (y : EReal) v.1 = ⊤})
    ((HitEvents.hit (y : EReal)).measurableSet_eq_top) hAe
  have hno : ∀ᵐ w ∂P (x : EReal),
      ¬ (firstHitTime (e : EReal) w.1 < firstHitTime (y : EReal) w.1) := by
    filter_upwards [hτy_fin, hshift] with w hfin hws hlt
    have hτe_lt_top : firstHitTime (e : EReal) w.1 < ⊤ := lt_of_lt_of_le hlt hfin.le
    have hτe_ne : firstHitTime (e : EReal) w.1 ≠ ⊤ := ne_of_lt hτe_lt_top
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτe_ne
    have hshift_eq : firstHitTime (y : EReal) (w.shift r).1 = ⊤ := by
      have h1 := hws hτe_ne
      rwa [show (firstHitTime (e : EReal) w.1).untopD 0 = r by rw [← hr, WithTop.untopD_coe]] at h1
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hfin)
    have hrs : r < s := by
      rw [← hr, ← hs] at hlt
      exact WithTop.coe_lt_coe.1 hlt
    have hval : w.1 (s - r + r) = (y : EReal) := by
      rw [tsub_add_cancel_of_le hrs.le]
      exact ((firstHitTime_eq_coe_iff w.2 (y : EReal) s).1 hs.symm).1
    have hshift_val : (w.shift r).1 (s - r) = (y : EReal) := by
      change w.1 (s - r + r) = (y : EReal)
      exact hval
    have hlt_top : firstHitTime (y : EReal) (w.shift r).1 < ⊤ :=
      lt_of_le_of_lt (HitEvents.firstHitTime_le hshift_val) (WithTop.coe_lt_top (s - r))
    rw [hshift_eq] at hlt_top
    exact not_top_lt hlt_top
  have hzero : P (x : EReal) {w | firstHitTime (e : EReal) w.1 < firstHitTime (y : EReal) w.1} = 0 := by
    have h := ae_iff.1 hno
    simpa only [not_not] using h
  rw [Measure.real, hzero]
  rfl

/-- A finite endpoint of the interval of a recurrent diffusion is not absorbing. -/
private lemma not_isAbsorbingPoint_of_mem_closure_diff_interior
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hr : IsRecurrentDiffusion I P)
    (hclosed : IsClosed I) {e : ℝ} (he : e ∈ closure I \ interior I) :
    ¬ IsAbsorbingPoint P (e : EReal) := by
  intro habs
  obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have heI : e ∈ I := by
    have h1 : e ∈ closure I := he.1
    rwa [hclosed.closure_eq] at h1
  have he_end : (e : EReal) ∈ intervalEndpoints I := by
    refine ⟨?_, ?_⟩
    · rw [hcl]
      have h := he.1
      rw [hclI] at h
      exact h
    · rintro ⟨z, hz, hze⟩
      apply he.2
      have hze' : z = e := EReal.coe_injective hze
      rwa [hze'] at hz
  rw [hends] at he_end
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he_end
  obtain ⟨y, hy_int⟩ := hP.nonempty_interior
  have hyI : y ∈ I := interior_subset hy_int
  have hyIoo : (y : EReal) ∈ Set.Ioo a b := by
    have h := Set.mem_image_of_mem (fun z : ℝ => (z : EReal)) hy_int
    rwa [hint] at h
  have hey : e ≠ y := by
    intro h
    exact he.2 (h ▸ hy_int)
  rcases he_end with he_a | he_b
  · -- left endpoint `e = a`, so `e < y`
    have he_lt_y : e < y := by
      have h : (e : EReal) < (y : EReal) := by rw [he_a]; exact hyIoo.1
      exact EReal.coe_lt_coe_iff.1 h
    let x : ℝ := (e + y) / 2
    have hx_bounds : e < x ∧ x < y := by constructor <;> dsimp [x] <;> linarith
    have hxI : x ∈ I := by
      have hxIoo : (x : EReal) ∈ Set.Ioo a b := by
        rw [← he_a]
        refine ⟨EReal.coe_lt_coe_iff.2 hx_bounds.1, ?_⟩
        exact (EReal.coe_lt_coe_iff.2 hx_bounds.2).trans hyIoo.2
      rw [← hint] at hxIoo
      exact interior_subset (mem_of_coe_mem_image hxIoo)
    have hzero := measureReal_firstHitTime_lt_eq_zero_of_absorbing hP hr hxI hyI habs hey
    have hcomp := CrossingLaw.measureReal_firstHitTime_lt_add hP heI hyI (ne_of_lt he_lt_y)
      (by
        rw [Set.uIcc_of_le he_lt_y.le]
        exact ⟨hx_bounds.1.le, hx_bounds.2.le⟩)
    have hone : (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1} = 1 := by
      linarith
    have hscale := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) heI hyI he_lt_y
      ⟨hx_bounds.1.le, hx_bounds.2.le⟩
    have hscale' : (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (e : EReal) w.1}
        = (x - e) / (y - e) := by simpa using hscale
    rw [hscale'] at hone
    have hlt : (x - e) / (y - e) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  · -- right endpoint `e = b`, so `y < e`
    have hy_lt_e : y < e := by
      have h : (y : EReal) < (e : EReal) := by rw [he_b]; exact hyIoo.2
      exact EReal.coe_lt_coe_iff.1 h
    let x : ℝ := (e + y) / 2
    have hx_bounds : y < x ∧ x < e := by constructor <;> dsimp [x] <;> linarith
    have hxI : x ∈ I := by
      have hxIoo : (x : EReal) ∈ Set.Ioo a b := by
        rw [← he_b]
        refine ⟨hyIoo.1.trans (EReal.coe_lt_coe_iff.2 hx_bounds.1), EReal.coe_lt_coe_iff.2 hx_bounds.2⟩
      rw [← hint] at hxIoo
      exact interior_subset (mem_of_coe_mem_image hxIoo)
    have hzero := measureReal_firstHitTime_lt_eq_zero_of_absorbing hP hr hxI hyI habs hey
    have hscale := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) hyI heI hy_lt_e
      ⟨hx_bounds.1.le, hx_bounds.2.le⟩
    have hscale' : (P (x : EReal)).real {w | firstHitTime (e : EReal) w.1 < firstHitTime (y : EReal) w.1}
        = (x - y) / (e - y) := by simpa using hscale
    rw [hscale'] at hzero
    have hpos : 0 < (x - y) / (e - y) := div_pos (by linarith) (by linarith)
    linarith

/-- An almost sure event of a probability measure has real measure one. -/
private lemma ae_of_measureReal_eq_one (μ : Measure (ContinuousPath EReal)) [IsProbabilityMeasure μ]
    {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) (h : μ.real A = 1) :
    ∀ᵐ w ∂μ, w ∈ A := by
  have hμ : μ A = 1 := (ENNReal.toReal_eq_one_iff _).1 h
  have hcompl : μ Aᶜ = 0 := (prob_compl_eq_zero_iff hA).2 hμ
  have hnot : ∀ᵐ w ∂μ, w ∉ Aᶜ := measure_eq_zero_iff_ae_notMem.1 hcompl
  filter_upwards [hnot] with w hw
  simpa using hw

/-- The sequence `(n + 1) / (n + 1 + c)` tends to `1`. -/
private lemma tendsto_one_add_ratio (c : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (((n : ℝ) + 1) + c)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat c
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h2
  have hden : Tendsto (fun n : ℕ => 1 + c / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hzero
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + c / ((n : ℝ) + 1))) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hden (by norm_num)
  rw [div_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The sequence `c / (c + (n + 1))` tends to `0`. -/
private lemma tendsto_const_div_add_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (c + ((n : ℝ) + 1))) atTop (𝓝 0) := by
  by_cases hc : c = 0
  · subst hc
    simp
  have hzero : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat c
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h2
  have hden : Tendsto (fun n : ℕ => 1 + c / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hzero
  have hlim : Tendsto (fun n : ℕ => (c / ((n : ℝ) + 1)) / (1 + c / ((n : ℝ) + 1))) atTop (𝓝 (0 / 1)) :=
    hzero.div hden (by norm_num)
  rw [zero_div] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  rw [add_comm]

/-- The event that the hitting time of a state is finite is measurable. -/
private lemma measurableSet_firstHitTime_lt_top (y : EReal) :
    MeasurableSet {v : ContinuousPath EReal | firstHitTime y v.1 < ⊤} := by
  have h := (HitEvents.hit y).measurableSet_eq_top.compl
  have hEq : {v : ContinuousPath EReal | firstHitTime y v.1 < ⊤} =
      {v : ContinuousPath EReal | firstHitTime y v.1 = ⊤}ᶜ := by
    ext v
    simp [lt_top_iff_ne_top]
  rw [hEq]
  exact h

/-- A reflecting endpoint of the interval is reached in finite time from the opposite side: a state
`y` is hit almost surely from a state `x` between `y` and the reflecting endpoint `e`. -/
private lemma ae_firstHitTime_lt_top_of_reflecting
    (hP : IsRegularDiffusion I P) {e x y : ℝ} (he : e ∈ I) (hy : y ∈ I)
    (he_end : e ∈ closure I \ interior I) (hrefl : IsReflectingPoint P (e : EReal))
    (hne : e ≠ y) (hx_uIcc : x ∈ Set.uIcc e y) :
    ∀ᵐ w ∂P (x : EReal), firstHitTime (y : EReal) w.1 < ⊤ := by
  have := hP.isMarkovKernel
  have hpair := CrossingLaw.ae_firstHitTimePair_lt_top hP he hy hx_uIcc
  have hAe : ∀ᵐ v ∂P (e : EReal), firstHitTime (y : EReal) v.1 < ⊤ :=
    ReflectPassage.finite hP he_end hrefl hy hne
  have hshift := ae_shift_mem_at_firstHit hP.toIsDiffusion (x := (x : EReal))
    (A := {v : ContinuousPath EReal | firstHitTime (y : EReal) v.1 < ⊤})
    (measurableSet_firstHitTime_lt_top (y : EReal)) hAe
  filter_upwards [hpair, hshift] with w hpairw hshiftw
  by_cases hyfin : firstHitTime (y : EReal) w.1 = ⊤
  · exfalso
    have hmin : min (firstHitTime (e : EReal) w.1) (firstHitTime (y : EReal) w.1) < ⊤ := by
      simpa [firstHitTimePair] using hpairw
    have hefin : firstHitTime (e : EReal) w.1 ≠ ⊤ := by
      intro heq
      rw [heq, hyfin] at hmin
      exact not_top_lt hmin
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hefin
    have hshift_fin : firstHitTime (y : EReal) (w.shift ((firstHitTime (e : EReal) w.1).untopD 0)).1 < ⊤ :=
      hshiftw hefin
    rw [show (firstHitTime (e : EReal) w.1).untopD 0 = r by rw [← hr, WithTop.untopD_coe]] at hshift_fin
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hshift_fin)
    have hval : w.1 (s + r) = (y : EReal) :=
      ((firstHitTime_eq_coe_iff (w.shift r).2 (y : EReal) s).1 hs.symm).1
    have hle : firstHitTime (y : EReal) w.1 ≤ ((s + r : ℝ≥0) : WithTop ℝ≥0) :=
      HitEvents.firstHitTime_le hval
    rw [hyfin] at hle
    exact (not_le_of_gt (WithTop.coe_lt_top (s + r))) hle
  · exact lt_top_iff_ne_top.2 hyfin

/-- If the left endpoint of the interval of a closed natural-scale diffusion is `-∞`, then every
higher state is hit in finite time almost surely. The barriers are sent to `-∞`. -/
private lemma ae_firstHitTime_lt_top_of_left_unbounded
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hclosed : IsClosed I)
    {a b : EReal} (ha : a = ⊥)
    (hclI : closure I = {z : ℝ | (z : EReal) ∈ Set.Icc a b})
    {x y : ℝ} (hy : y ∈ I) (hxy : x < y) :
    ∀ᵐ w ∂P (x : EReal), firstHitTime (y : EReal) w.1 < ⊤ := by
  have := hP.isMarkovKernel
  have hI_iff : ∀ z : ℝ, z ∈ I ↔ (z : EReal) ∈ Set.Icc a b := by
    intro z
    rw [← hclosed.closure_eq, hclI]
    rfl
  have hy_le_b : (y : EReal) ≤ b := ((hI_iff y).1 hy).2
  let c : ℕ → ℝ := fun n => x - ((n : ℝ) + 1)
  have hc_I : ∀ n, c n ∈ I := by
    intro n
    rw [hI_iff]
    refine ⟨?_, ?_⟩
    · rw [ha]
      exact bot_le
    · exact ((EReal.coe_lt_coe_iff.2 (by dsimp [c]; linarith)).le).trans hy_le_b
  have hc_lt_y : ∀ n, c n < y := fun n => by dsimp [c]; linarith
  have hscale : ∀ n, (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (c n : EReal) w.1}
      = (x - c n) / (y - c n) := by
    intro n
    have hxIcc : x ∈ Set.Icc (c n) y := ⟨by dsimp [c]; linarith, hxy.le⟩
    have h := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) (hc_I n) hy (hc_lt_y n) hxIcc
    simpa using h
  let pr : ℝ := (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < ⊤}
  have hle : ∀ n, (x - c n) / (y - c n) ≤ pr := by
    intro n
    rw [← hscale n]
    refine measureReal_mono ?_
    intro w hw
    change firstHitTime (y : EReal) w.1 < firstHitTime (c n : EReal) w.1 at hw
    exact hw.trans_le le_top
  have hratio : Tendsto (fun n : ℕ => (x - c n) / (y - c n)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ => (x - c n) / (y - c n)) =
        fun n : ℕ => ((n : ℝ) + 1) / (((n : ℝ) + 1) + (y - x)) := by
      funext n
      dsimp [c]
      ring_nf
    rw [heq]
    exact tendsto_one_add_ratio (y - x)
  have hge : (1 : ℝ) ≤ pr := le_of_tendsto hratio (Eventually.of_forall hle)
  have hpr : pr = 1 := le_antisymm measureReal_le_one hge
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime (y : EReal) w.1 < ⊤} :=
    measurableSet_firstHitTime_lt_top (y : EReal)
  exact ae_of_measureReal_eq_one (P (x : EReal)) hA hpr

/-- If the right endpoint of the interval of a closed natural-scale diffusion is `+∞`, then every
lower state is hit in finite time almost surely. The barriers are sent to `+∞`. -/
private lemma ae_firstHitTime_lt_top_of_right_unbounded
    (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hclosed : IsClosed I)
    {a b : EReal} (hb : b = ⊤)
    (hclI : closure I = {z : ℝ | (z : EReal) ∈ Set.Icc a b})
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hyx : y < x) :
    ∀ᵐ w ∂P (x : EReal), firstHitTime (y : EReal) w.1 < ⊤ := by
  have := hP.isMarkovKernel
  have hI_iff : ∀ z : ℝ, z ∈ I ↔ (z : EReal) ∈ Set.Icc a b := by
    intro z
    rw [← hclosed.closure_eq, hclI]
    rfl
  have ha_le_x : a ≤ (x : EReal) := ((hI_iff x).1 hx).1
  let c : ℕ → ℝ := fun n => x + ((n : ℝ) + 1)
  have hc_I : ∀ n, c n ∈ I := by
    intro n
    rw [hI_iff]
    refine ⟨?_, ?_⟩
    · exact ha_le_x.trans (EReal.coe_le_coe_iff.2 (by dsimp [c]; linarith))
    · rw [hb]
      exact le_top
  have hy_lt_c : ∀ n, y < c n := fun n => by dsimp [c]; linarith
  have hBval : ∀ n, (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (c n : EReal) w.1}
      = 1 - (x - y) / (c n - y) := by
    intro n
    have hne : y ≠ c n := (hy_lt_c n).ne
    have hxIcc : x ∈ Set.Icc y (c n) := ⟨hyx.le, by dsimp [c]; linarith⟩
    have huIcc : x ∈ Set.uIcc y (c n) := by
      rw [Set.uIcc_of_le (hy_lt_c n).le]
      exact hxIcc
    have hcomp := CrossingLaw.measureReal_firstHitTime_lt_add hP hy (hc_I n) hne huIcc
    have hscale := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs (p := id) hy (hc_I n) (hy_lt_c n) hxIcc
    have hscale' : (P (x : EReal)).real {w | firstHitTime (c n : EReal) w.1 < firstHitTime (y : EReal) w.1}
        = (x - y) / (c n - y) := by simpa using hscale
    have hval : (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < firstHitTime (c n : EReal) w.1}
        = 1 - (x - y) / (c n - y) := by
      rw [hscale'] at hcomp
      linarith
    simpa using hval
  let pr : ℝ := (P (x : EReal)).real {w | firstHitTime (y : EReal) w.1 < ⊤}
  have hle : ∀ n, 1 - (x - y) / (c n - y) ≤ pr := by
    intro n
    rw [← hBval n]
    refine measureReal_mono ?_
    intro w hw
    change firstHitTime (y : EReal) w.1 < firstHitTime (c n : EReal) w.1 at hw
    exact hw.trans_le le_top
  have hratio : Tendsto (fun n : ℕ => 1 - (x - y) / (c n - y)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ => (x - y) / ((x - y) + ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_div_add_nat (x - y)
    have heq : (fun n : ℕ => (x - y) / (c n - y)) =
        fun n : ℕ => (x - y) / ((x - y) + ((n : ℝ) + 1)) := by
      funext n
      dsimp [c]
      ring_nf
    have hzero' : Tendsto (fun n : ℕ => (x - y) / (c n - y)) atTop (𝓝 0) := by
      rw [heq]
      exact hzero
    simpa using tendsto_const_nhds.sub hzero'
  have hge : (1 : ℝ) ≤ pr := le_of_tendsto hratio (Eventually.of_forall hle)
  have hpr : pr = 1 := le_antisymm measureReal_le_one hge
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime (y : EReal) w.1 < ⊤} :=
    measurableSet_firstHitTime_lt_top (y : EReal)
  exact ae_of_measureReal_eq_one (P (x : EReal)) hA hpr

/-- [kallenberg2021], Theorem 33.15: on a natural scale, a regular diffusion is recurrent if and
only if its interval is closed and every finite endpoint is reflecting. -/
theorem NaturalReturn.classify (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    IsRecurrentDiffusion I P ↔ IsClosed I ∧ ∀ e ∈ closure I \ interior I, IsReflectingPoint P (e : EReal) := by
  constructor
  · intro hr
    have hclosed : IsClosed I :=
      closure_subset_iff_isClosed.1 fun e he => mem_of_mem_closure_of_recurrent hP hs hr he
    refine ⟨hclosed, fun e he => ?_⟩
    have hnot := not_isAbsorbingPoint_of_mem_closure_diff_interior hP hs hr hclosed he
    exact (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).1.mpr hnot
  · rintro ⟨hclosed, hrefl⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      refine (BoundedExit.ae_firstHitTime_self_eq_zero hP.toIsDiffusion (x : EReal)).mono fun w hw => ?_
      rw [hw]
      exact WithTop.coe_lt_top 0
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · -- `x < y`
      obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
      by_cases ha : a = ⊥
      · exact ae_firstHitTime_lt_top_of_left_unbounded hP hs hclosed ha hclI hy hlt
      · have ha_ne_top : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hab le_top)
        let l : ℝ := a.toReal
        have hla : (l : EReal) = a := EReal.coe_toReal ha_ne_top ha
        have hl_closure : l ∈ closure I := by
          rw [hclI]
          change (l : EReal) ∈ Set.Icc a b
          rw [hla]
          exact ⟨le_rfl, hab.le⟩
        have hlI : l ∈ I := by
          rw [← hclosed.closure_eq]
          exact hl_closure
        have hl_end : l ∈ closure I \ interior I := by
          refine ⟨hl_closure, ?_⟩
          intro hlint
          have hmem : (l : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨l, hlint, rfl⟩
          rw [hint, hla] at hmem
          exact lt_irrefl a hmem.1
        have hl_refl : IsReflectingPoint P (l : EReal) := hrefl l hl_end
        have hxIcc : (x : EReal) ∈ Set.Icc a b := by
          have h := hx
          rw [← hclosed.closure_eq, hclI] at h
          exact h
        have hl_le_x : l ≤ x := by
          have h : (l : EReal) ≤ (x : EReal) := by rw [hla]; exact hxIcc.1
          exact EReal.coe_le_coe_iff.1 h
        have hl_lt_y : l < y := lt_of_le_of_lt hl_le_x hlt
        have hx_uIcc : x ∈ Set.uIcc l y := by
          rw [Set.uIcc_of_le hl_lt_y.le]
          exact ⟨hl_le_x, hlt.le⟩
        exact ae_firstHitTime_lt_top_of_reflecting hP hlI hy hl_end hl_refl hl_lt_y.ne hx_uIcc
    · -- `y < x`
      obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
      by_cases hb : b = ⊤
      · exact ae_firstHitTime_lt_top_of_right_unbounded hP hs hclosed hb hclI hx hy hgt
      · have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hab)
        let r : ℝ := b.toReal
        have hrb : (r : EReal) = b := EReal.coe_toReal hb hb_ne_bot
        have hr_closure : r ∈ closure I := by
          rw [hclI]
          change (r : EReal) ∈ Set.Icc a b
          rw [hrb]
          exact ⟨hab.le, le_rfl⟩
        have hrI : r ∈ I := by
          rw [← hclosed.closure_eq]
          exact hr_closure
        have hr_end : r ∈ closure I \ interior I := by
          refine ⟨hr_closure, ?_⟩
          intro hrint
          have hmem : (r : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨r, hrint, rfl⟩
          rw [hint, hrb] at hmem
          exact lt_irrefl b hmem.2
        have hr_refl : IsReflectingPoint P (r : EReal) := hrefl r hr_end
        have hxIcc : (x : EReal) ∈ Set.Icc a b := by
          have h := hx
          rw [← hclosed.closure_eq, hclI] at h
          exact h
        have hx_le_r : x ≤ r := by
          have h : (x : EReal) ≤ (r : EReal) := by rw [hrb]; exact hxIcc.2
          exact EReal.coe_le_coe_iff.1 h
        have hy_lt_r : y < r := lt_of_lt_of_le hgt hx_le_r
        have hx_uIcc : x ∈ Set.uIcc r y := by
          rw [Set.uIcc_of_ge hy_lt_r.le]
          exact ⟨hgt.le, hx_le_r⟩
        exact ae_firstHitTime_lt_top_of_reflecting hP hrI hy hr_end hr_refl hy_lt_r.ne' hx_uIcc

/-- [kallenberg2021], Theorem 33.15: the interval of a recurrent regular diffusion on a natural
scale is `ℝ`, a half-line, or a compact interval. -/
theorem NaturalReturn.shapes (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hr : IsRecurrentDiffusion I P) :
    I = Set.univ ∨ (∃ l, I = Set.Ici l) ∨ (∃ r, I = Set.Iic r) ∨ ∃ l r, l < r ∧ I = Set.Icc l r := by
  have hclosed : IsClosed I := ((NaturalReturn.classify hP hs).mp hr).1
  obtain ⟨a, b, hab, hcl, hint, hclI, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hI_eq : ∀ z : ℝ, z ∈ I ↔ (z : EReal) ∈ Set.Icc a b := by
    intro z
    rw [← hclosed.closure_eq, hclI]
    rfl
  by_cases ha : a = ⊥ <;> by_cases hb : b = ⊤
  · left
    apply Set.eq_univ_of_forall
    intro z
    rw [hI_eq, ha, hb]
    simp only [Set.mem_Icc]
    exact ⟨bot_le, le_top⟩
  · right; right; left
    have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hab)
    let r : ℝ := b.toReal
    have hrb : (r : EReal) = b := EReal.coe_toReal hb hb_ne_bot
    refine ⟨r, ?_⟩
    ext z
    rw [hI_eq, ha, ← hrb]
    simp only [Set.mem_Icc, Set.mem_Iic]
    constructor
    · intro h
      exact EReal.coe_le_coe_iff.1 h.2
    · intro h
      exact ⟨bot_le, EReal.coe_le_coe_iff.2 h⟩
  · right; left
    have ha_ne_top : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hab le_top)
    let l : ℝ := a.toReal
    have hla : (l : EReal) = a := EReal.coe_toReal ha_ne_top ha
    refine ⟨l, ?_⟩
    ext z
    rw [hI_eq, ← hla, hb]
    simp only [Set.mem_Icc, Set.mem_Ici]
    constructor
    · intro h
      exact EReal.coe_le_coe_iff.1 h.1
    · intro h
      exact ⟨EReal.coe_le_coe_iff.2 h, le_top⟩
  · right; right; right
    have ha_ne_top : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hab le_top)
    have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hab)
    let l : ℝ := a.toReal
    let r : ℝ := b.toReal
    have hla : (l : EReal) = a := EReal.coe_toReal ha_ne_top ha
    have hrb : (r : EReal) = b := EReal.coe_toReal hb hb_ne_bot
    have hlr : l < r := by
      have h : (l : EReal) < (r : EReal) := by rw [hla, hrb]; exact hab
      exact EReal.coe_lt_coe_iff.1 h
    refine ⟨l, r, hlr, ?_⟩
    ext z
    rw [hI_eq, ← hla, ← hrb]
    simp only [Set.mem_Icc]
    constructor
    · intro h
      exact ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩
    · intro h
      exact ⟨EReal.coe_le_coe_iff.2 h.1, EReal.coe_le_coe_iff.2 h.2⟩
