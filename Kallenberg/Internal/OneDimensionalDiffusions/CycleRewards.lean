/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
-- `import all` for the private `eval_firstHitTime_of_ne_top`, `isStoppingTime_iteratedTime_ereal`
import all Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Markov.StrongMarkov
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Passage cycles and their rewards

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`.

A recurrent diffusion started at `x` visits another state `y` and comes back to `x`, again and
again. The rewards `∫ f(X_s) ds` collected during these cycles are pairwise independent, with the
same law, and their mean is a constant multiple of the integral of `f` for the speed measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ} {x : ℝ}

/-- The reward `∫_0^t f(w_s) ds` collected by the path `w` up to the time `t`, in `[0, ∞]`. -/
noncomputable def CycleRewards.reward (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Set.Iic t, f (w.1 s).toReal ∂lebesgueNNReal

namespace CycleRewards

/-! ### Rewards between two times -/

/-- The reward collected by a path in the time interval `[σ, τ)`. -/
private noncomputable def chunk (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) (σ τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in {s : ℝ≥0 | σ ≤ s ∧ (s : WithTop ℝ≥0) < τ}, f (w.1 s).toReal ∂lebesgueNNReal

/-- The time interval `[σ, τ)` is measurable. -/
private lemma measurableSet_chunk (σ τ : WithTop ℝ≥0) : MeasurableSet {s : ℝ≥0 | σ ≤ s ∧ (s : WithTop ℝ≥0) < τ} :=
  (measurableSet_le measurable_const WithTop.continuous_coe.measurable).inter
    (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)

/-- The reward in a time interval that starts at a finite time is that of the shifted path. -/
private lemma chunk_shift (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) (S : ℝ≥0) (r : WithTop ℝ≥0) :
    chunk f w S (S + r) = chunk f (w.shift S) 0 r := by
  have hm : Measurable fun u : ℝ≥0 ↦ u + S := measurable_id.add_const S
  have he : MeasurableEmbedding fun u : ℝ≥0 ↦ u + S := (continuous_add_const S).measurableEmbedding (add_left_injective S)
  have hmap : lebesgueNNReal.map (fun u : ℝ≥0 ↦ u + S) = lebesgueNNReal.restrict (Set.Ici S) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hm hA, Measure.restrict_apply hA]
    exact Kallenberg.Internal.ErgodicTheory.lebesgueNNReal_preimage_add S A
  have hE := measurableSet_chunk (S : WithTop ℝ≥0) (S + r)
  have hsub : {s : ℝ≥0 | (S : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < S + r} ∩ Set.Ici S =
      {s : ℝ≥0 | (S : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < S + r} :=
    Set.inter_eq_left.2 fun s hs ↦ Set.mem_Ici.2 (WithTop.coe_le_coe.1 hs.1)
  have hpre : (fun u : ℝ≥0 ↦ u + S) ⁻¹' {s : ℝ≥0 | (S : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < S + r} =
      {s : ℝ≥0 | (0 : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < r} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr ⟨fun _ ↦ zero_le, fun _ ↦ WithTop.coe_le_coe.2 le_add_self⟩ ?_
    cases r with
    | top => simp only [WithTop.add_top, WithTop.coe_lt_top]
    | coe r => rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, add_comm u S, add_lt_add_iff_left]
  unfold chunk
  rw [← hsub, ← Measure.restrict_restrict hE, ← hmap, he.restrict_map, he.lintegral_map, hpre]
  rfl

/-- The rewards in two consecutive time intervals add up. -/
private lemma chunk_add (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) {σ τ ρ : WithTop ℝ≥0} (h : σ ≤ τ) (h' : τ ≤ ρ) :
    chunk f w σ ρ = chunk f w σ τ + chunk f w τ ρ := by
  unfold chunk
  rw [← lintegral_union (measurableSet_chunk τ ρ)]
  · congr 2
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge (s : WithTop ℝ≥0) τ with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_le h'⟩
      · exact ⟨h.trans h1, h2⟩
  · exact Set.disjoint_left.2 fun s hs hs' ↦ hs.2.not_ge hs'.1

/-- The reward up to a finite time is the reward in the time interval that ends there. -/
private lemma reward_eq_chunk (f : ℝ → ℝ≥0∞) (w : ContinuousPath EReal) (t : ℝ≥0) : reward f w t = chunk f w 0 t := by
  have h : Set.Iic t = {s : ℝ≥0 | (0 : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < t} ∪ {t} := by
    ext s
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, WithTop.coe_lt_coe]
    rw [le_iff_lt_or_eq]
    exact or_congr_left ⟨fun h ↦ ⟨zero_le, h⟩, fun h ↦ h.2⟩
  unfold reward chunk
  refine setLIntegral_congr ?_
  rw [h]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton t))

/-- The reward between two optional times is known at every later optional time. -/
private lemma measurable_chunk {f : ℝ → ℝ≥0∞} (hf : Measurable f) {σ τ ρ : ContinuousPath EReal → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ) (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    (hρ : IsStoppingTime (Filtration.pathRightCont Continuous) ρ) (h1 : ∀ w, σ w ≤ ρ w) (h2 : ∀ w, τ w ≤ ρ w) :
    Measurable[hρ.ambientSpace] fun w ↦ chunk f w (σ w) (τ w) := by
  have hs : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hσm := (Kallenberg.Internal.Martingale.measurable_ambientSpace hσ).mono (Kallenberg.Internal.Martingale.ambientSpace_mono hσ hρ h1) le_rfl
  have hτm := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (Kallenberg.Internal.Martingale.ambientSpace_mono hτ hρ h2) le_rfl
  let u : ℝ≥0 → ContinuousPath EReal → EReal := fun s w ↦ w.1 ((min (s : WithTop ℝ≥0) (ρ w)).untopD 0)
  have hu (s : ℝ≥0) : Measurable[hρ.ambientSpace] (u s) := by
    have hmin := (Kallenberg.isStoppingTime_max_and_min
      (isStoppingTime_const (Filtration.pathRightCont (S := EReal) Continuous) s) hρ).2
    exact (TimeValues.past hmin).mono (Kallenberg.Internal.Martingale.ambientSpace_mono hmin hρ fun w ↦ min_le_right _ _) le_rfl
  have hc (w : ContinuousPath EReal) : Continuous fun s ↦ u s w := by
    refine w.2.comp ?_
    cases h : ρ w with
    | top =>
      refine continuous_id.congr fun s ↦ ?_
      rw [min_eq_left le_top, WithTop.untopD_coe, id]
    | coe r =>
      refine (continuous_id.min (continuous_const (y := r))).congr fun s ↦ ?_
      rw [← WithTop.coe_min, WithTop.untopD_coe, id]
  let measurableSpaceAmbient : MeasurableSpace (ContinuousPath EReal) := hρ.ambientSpace
  have hj : Measurable fun p : ℝ≥0 × ContinuousPath EReal ↦ f (u p.1 p.2).toReal :=
    hf.comp (measurable_ereal_toReal.comp (measurable_uncurry_of_continuous_of_measurable hc hu))
  have hS : MeasurableSet {p : ℝ≥0 × ContinuousPath EReal | σ p.2 ≤ p.1 ∧ (p.1 : WithTop ℝ≥0) < τ p.2} :=
    (measurableSet_le (hσm.comp measurable_snd) (WithTop.continuous_coe.measurable.comp measurable_fst)).inter
      (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst) (hτm.comp measurable_snd))
  have hg := (hj.indicator hS).lintegral_prod_left' (μ := lebesgueNNReal)
  convert hg using 2 with w
  rw [chunk, ← lintegral_indicator (measurableSet_chunk _ _)]
  refine lintegral_congr fun s ↦ ?_
  by_cases hsw : σ w ≤ s ∧ (s : WithTop ℝ≥0) < τ w
  · rw [Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | σ w ≤ s ∧ (s : WithTop ℝ≥0) < τ w} from hsw), Set.indicator_of_mem
      (show (s, w) ∈ {p : ℝ≥0 × ContinuousPath EReal | σ p.2 ≤ p.1 ∧ (p.1 : WithTop ℝ≥0) < τ p.2} from hsw)]
    change _ = f (w.1 ((min (s : WithTop ℝ≥0) (ρ w)).untopD 0)).toReal
    rw [min_eq_left (hsw.2.le.trans (h2 w)), WithTop.untopD_coe]
  · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | σ w ≤ s ∧ (s : WithTop ℝ≥0) < τ w} from hsw), Set.indicator_of_notMem
      (show (s, w) ∉ {p : ℝ≥0 × ContinuousPath EReal | σ p.2 ≤ p.1 ∧ (p.1 : WithTop ℝ≥0) < τ p.2} from hsw)]

/-! ### Restarts at a fixed state -/

/-- The restart formula at an optional time at which the path is at a fixed state: the past and the
shifted path are independent. -/
private lemma renew (h : IsDiffusion I P) {z e : EReal} {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hstate : ∀ᵐ w ∂P z, τ w ≠ ⊤ → w.1 ((τ w).untopD 0) = e)
    {F : Set (ContinuousPath EReal)} (hm : MeasurableSet[hτ.ambientSpace] F) (hf : ∀ w ∈ F, τ w ≠ ⊤)
    {g : ContinuousPath EReal → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in F, g (w.shift ((τ w).untopD 0)) ∂P z = P z F * ∫⁻ v, g v ∂P e := by
  rw [Restart.restart h z hτ hm hf hg, setLIntegral_congr_fun_ae hm.1 (g := fun _ ↦ ∫⁻ v, g v ∂P e), setLIntegral_const, mul_comm]
  filter_upwards [hstate] with w hw hwF
  rw [hw (hf w hwF)]

/-- The event that an optional time is finite belongs to its σ-field. -/
private lemma measurableSet_ne_top {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) : MeasurableSet[hτ.ambientSpace] {w | τ w ≠ ⊤} :=
  Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl

/-- After an optional time at which the path is at a fixed state, the shifted path has the almost
sure properties of the paths started there. -/
private lemma ae_shift (h : IsDiffusion I P) {z e : EReal} {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hstate : ∀ᵐ w ∂P z, τ w ≠ ⊤ → w.1 ((τ w).untopD 0) = e)
    {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) (hAe : ∀ᵐ v ∂P e, v ∈ A) :
    ∀ᵐ w ∂P z, τ w ≠ ⊤ → w.shift ((τ w).untopD 0) ∈ A := by
  have hg : Measurable (Aᶜ.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hA.compl
  have h1 := renew h hτ hstate (measurableSet_ne_top hτ) (fun _ hw ↦ hw) hg
  have h0 : P e Aᶜ = 0 := ae_iff.1 hAe
  rw [lintegral_indicator_const hA.compl, h0, mul_zero, mul_zero] at h1
  have hs : Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have hi : Measurable fun w : ContinuousPath EReal ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.shift ((τ w).untopD 0)) := hg.comp hs
  rw [lintegral_eq_zero_iff hi, EventuallyEq, ae_restrict_iff' (measurableSet_ne_top hτ).1] at h1
  filter_upwards [h1] with w hw hwT
  by_contra hn
  have h2 := hw hwT
  rw [Set.indicator_of_mem (show w.shift ((τ w).untopD 0) ∈ Aᶜ from hn)] at h2
  exact one_ne_zero h2

/-! ### Cycles -/

/-- The duration of a cycle: the time of the first visit of `x` after the first visit of `y`. -/
private noncomputable def cyc (x y : EReal) : ContinuousPath EReal → WithTop ℝ≥0 :=
  iteratedTime ContinuousPath.shift (fun w ↦ firstHitTime y w.1) fun w ↦ firstHitTime x w.1

/-- The times at which the successive cycles start. -/
private noncomputable def ret (x y : EReal) : ℕ → ContinuousPath EReal → WithTop ℝ≥0
  | 0 => fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)
  | n + 1 => iteratedTime ContinuousPath.shift (ret x y n) (cyc x y)

/-- The duration of a cycle is an optional time. -/
private lemma stop_cyc (x y : EReal) : IsStoppingTime (Filtration.pathRightCont Continuous) (cyc x y) :=
  isStoppingTime_iteratedTime_ereal (HitEvents.hit y) (HitEvents.hit x)

/-- The start of a cycle is an optional time. -/
private lemma stop_ret (x y : EReal) (n : ℕ) : IsStoppingTime (Filtration.pathRightCont Continuous) (ret x y n) := by
  induction n with
  | zero => exact isStoppingTime_const _ 0
  | succ n ih => exact isStoppingTime_iteratedTime_ereal ih (stop_cyc x y)

/-- An iterated time is at least the first time. -/
private lemma le_iterated (σ τ : ContinuousPath EReal → WithTop ℝ≥0) (w : ContinuousPath EReal) :
    σ w ≤ iteratedTime ContinuousPath.shift σ τ w := by
  cases h : σ w with
  | top => rw [MeasureTheory.iteratedTime_of_eq_top _ _ h]
  | coe t =>
    rw [MeasureTheory.iteratedTime_of_eq_coe _ _ h]
    exact le_self_add

/-- The starts of the cycles are nondecreasing. -/
private lemma ret_mono (x y : EReal) (w : ContinuousPath EReal) : Monotone fun n ↦ ret x y n w :=
  monotone_nat_of_le_succ fun n ↦ le_iterated (ret x y n) (cyc x y) w

/-- The start of the next cycle, if the present one starts at a finite time. -/
private lemma ret_succ {x y : EReal} {n : ℕ} {w : ContinuousPath EReal} (h : ret x y n w ≠ ⊤) :
    ret x y (n + 1) w = ((ret x y n w).untopD 0 : ℝ≥0) + cyc x y (w.shift ((ret x y n w).untopD 0)) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
  rw [← ht, WithTop.untopD_coe]
  exact MeasureTheory.iteratedTime_of_eq_coe _ _ ht.symm

/-- The value of an extended time which is not infinite. -/
private lemma coe_untopD {t : WithTop ℝ≥0} (h : t ≠ ⊤) : ((t.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = t := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 h
  rw [WithTop.untopD_coe]

/-- The duration of a cycle, if `y` is visited: the time to reach `y`, and then the time to come
back to `x`. -/
private lemma cyc_eq {x y : EReal} {w : ContinuousPath EReal} (h : firstHitTime y w.1 ≠ ⊤) :
    cyc x y w = ((firstHitTime y w.1).untopD 0 : ℝ≥0) + firstHitTime x (w.shift ((firstHitTime y w.1).untopD 0)).1 :=
  MeasureTheory.iteratedTime_of_eq_coe (σ := fun w : ContinuousPath EReal ↦ firstHitTime y w.1) ContinuousPath.shift
    (fun w ↦ firstHitTime x w.1) (coe_untopD h).symm

/-- A cycle of finite duration visits `y` and ends at `x`. -/
private lemma cyc_path {x y : EReal} {w : ContinuousPath EReal} {c : ℝ≥0} (h : cyc x y w = c) :
    w.1 c = x ∧ ∃ u ≤ c, w.1 u = y := by
  have hy : firstHitTime y w.1 ≠ ⊤ := fun hy ↦ by
    have h1 : cyc x y w = ⊤ := MeasureTheory.iteratedTime_of_eq_top (σ := fun w : ContinuousPath EReal ↦ firstHitTime y w.1)
      ContinuousPath.shift (fun w ↦ firstHitTime x w.1) hy
    exact WithTop.coe_ne_top (h.symm.trans h1)
  rw [cyc_eq hy] at h
  have hx : firstHitTime x (w.shift ((firstHitTime y w.1).untopD 0)).1 ≠ ⊤ := fun hx ↦ by
    rw [hx, WithTop.add_top] at h
    exact WithTop.coe_ne_top h.symm
  rw [← coe_untopD hx, ← WithTop.coe_add] at h
  have hc := WithTop.coe_inj.1 h
  refine ⟨?_, _, ?_, eval_firstHitTime_of_ne_top hy⟩
  · rw [← hc, add_comm]
    exact eval_firstHitTime_of_ne_top hx
  · rw [← hc]
    exact le_self_add

/-- If all the cycles of a path started at `x` start at finite times, these times increase strictly
to infinity. -/
private lemma ret_path {x y : EReal} (hxy : x ≠ y) {w : ContinuousPath EReal} (h0 : w.1 0 = x) (hf : ∀ n, ret x y n w ≠ ⊤) :
    StrictMono (fun n ↦ (ret x y n w).untopD 0) ∧ Tendsto (fun n ↦ (ret x y n w).untopD 0) atTop atTop := by
  let t : ℕ → ℝ≥0 := fun n ↦ (ret x y n w).untopD 0
  have hstep (n : ℕ) : w.1 (t (n + 1)) = x ∧ ∃ u, t n ≤ u ∧ u ≤ t (n + 1) ∧ w.1 u = y := by
    have h1 := ret_succ (hf n)
    have hc : cyc x y (w.shift (t n)) ≠ ⊤ := fun hc ↦ hf (n + 1) (by rw [h1, hc, WithTop.add_top])
    obtain ⟨h2, u, hu, hy⟩ := cyc_path (coe_untopD hc).symm
    have h3 : t (n + 1) = t n + (cyc x y (w.shift (t n))).untopD 0 := by
      refine WithTop.coe_inj.1 ?_
      rw [WithTop.coe_add, coe_untopD hc, ← h1]
      exact coe_untopD (hf (n + 1))
    refine ⟨?_, u + t n, le_add_self, ?_, hy⟩
    · rw [h3, add_comm]
      exact h2
    · rw [h3, add_comm]
      gcongr
  have hx (n : ℕ) : w.1 (t n) = x := by
    cases n with
    | zero => exact h0
    | succ n => exact (hstep n).1
  choose u hu1 hu2 huy using fun n ↦ (hstep n).2
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ by
    refine lt_of_lt_of_le (lt_of_le_of_ne (hu1 n) fun he ↦ hxy ?_) (hu2 n)
    rw [← hx n, he, huy n]
  refine ⟨hmono, ?_⟩
  rcases tendsto_atTop_of_monotone hmono.monotone with h | ⟨l, hl⟩
  · exact h
  · refine absurd ?_ hxy
    have hul : Tendsto u atTop (𝓝 l) := tendsto_of_tendsto_of_tendsto_of_le_of_le hl (hl.comp (tendsto_add_atTop_nat 1)) hu1 hu2
    have h1 := (w.2.tendsto l).comp hl
    have h2 := (w.2.tendsto l).comp hul
    rw [show w.1 ∘ t = fun _ ↦ x from funext hx] at h1
    rw [show w.1 ∘ u = fun _ ↦ y from funext huy] at h2
    exact (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- The cycles of a recurrent diffusion have a finite duration. -/
private lemma ae_cyc (h : IsDiffusion I P) (hr : IsRecurrentDiffusion I P) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∀ᵐ w ∂P (x : EReal), cyc x y w ≠ ⊤ := by
  have h1 := ae_shift h (z := x) (e := y) (HitEvents.hit (y : EReal)) (ae_of_all _ fun w hw ↦ eval_firstHitTime_of_ne_top hw)
    (measurableSet_ne_top (HitEvents.hit (x : EReal))).1 ((hr y hy x hx).mono fun _ hw ↦ hw.ne)
  filter_upwards [h1, hr x hx y hy] with w hw hwy
  rw [cyc_eq hwy.ne]
  exact WithTop.add_ne_top.2 ⟨WithTop.coe_ne_top, hw hwy.ne⟩

/-- The cycles of a recurrent diffusion start at finite times, at the state `x`. -/
private lemma ae_ret (h : IsDiffusion I P) (hr : IsRecurrentDiffusion I P) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) :
    ∀ᵐ w ∂P (x : EReal), ret x y n w ≠ ⊤ ∧ w.1 ((ret x y n w).untopD 0) = x := by
  induction n with
  | zero =>
    filter_upwards [h.ae_eval_zero x] with w hw
    exact ⟨WithTop.coe_ne_top, hw⟩
  | succ n ih =>
    have h1 := ae_shift h (stop_ret x y n) (ih.mono fun _ hw _ ↦ hw.2) (measurableSet_ne_top (stop_cyc x y)).1 (ae_cyc h hr hx hy)
    filter_upwards [ih, h1] with w hw hw1
    have hc := hw1 hw.1
    have h2 := ret_succ hw.1
    rw [← coe_untopD hc, ← WithTop.coe_add] at h2
    refine ⟨h2 ▸ WithTop.coe_ne_top, ?_⟩
    rw [h2, WithTop.untopD_coe, add_comm]
    exact (cyc_path (coe_untopD hc).symm).1

/-! ### The mean reward of a cycle -/

/-- The mean rewards of the two halves of a cycle add up to a multiple of the integral for the
time-change measure: the sum of the two one-sided Green functions is constant. -/
private lemma lintegral_halves (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {u v : ℝ} (hu : u ∈ I) (hv' : v ∈ I) (huv : u < v) :
    ∫⁻ w, chunk f w 0 (firstHitTime (v : EReal) w.1) ∂P (u : EReal) + ∫⁻ w, chunk f w 0 (firstHitTime (u : EReal) w.1) ∂P (v : EReal) =
      ENNReal.ofReal (2 * (v - u)) * ∫⁻ y, f y ∂ν := by
  have hcl {z : ℝ} (hz : z ∈ I) : (z : EReal) ∈ closure ((↑) '' I : Set EReal) := subset_closure ⟨z, hz, rfl⟩
  have hinf {w : ContinuousPath EReal} (hw : ∀ t, w.1 t ∈ ((↑) '' I : Set EReal)) {e : EReal} (he : e = ⊥ ∨ e = ⊤) :
      firstHitTime e w.1 = ⊤ := by
    by_contra hne
    obtain ⟨z, -, hz⟩ := hw ((firstHitTime e w.1).untopD 0)
    rw [eval_firstHitTime_of_ne_top hne] at hz
    rcases he with rfl | rfl
    · exact EReal.coe_ne_bot z hz
    · exact EReal.coe_ne_top z hz
  have hset (τ : WithTop ℝ≥0) : {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ} = {t : ℝ≥0 | (0 : WithTop ℝ≥0) ≤ t ∧ (t : WithTop ℝ≥0) < τ} := by
    ext t
    exact ⟨fun h ↦ ⟨zero_le, h⟩, fun h ↦ h.2⟩
  have h1 : ∫⁻ w, chunk f w 0 (firstHitTime (v : EReal) w.1) ∂P (u : EReal) = ∫⁻ z, ENNReal.ofReal (2 * (v - max u z)) * f z ∂ν := by
    have h := lintegral_lintegral_firstHitTimePair_eq hp hv hf (a := ⊥) (b := v) (Or.inr ⟨hr, Or.inl rfl, Or.inr (hcl hv')⟩)
      (subset_closure hu) bot_le (EReal.coe_le_coe_iff.2 huv.le)
    refine (lintegral_congr_ae ?_).trans (h.trans (lintegral_congr fun z ↦ ?_))
    · filter_upwards [NaturalReturn.confined hp hr hu] with w hw
      rw [firstHitTimePair, hinf hw (Or.inl rfl), min_eq_right le_top, hset]
      rfl
    · rw [intervalGreenFunction, ite_eq_left rfl, ite_eq_right (EReal.coe_ne_top v), EReal.toReal_coe]
  have h2 : ∫⁻ w, chunk f w 0 (firstHitTime (u : EReal) w.1) ∂P (v : EReal) = ∫⁻ z, ENNReal.ofReal (2 * (min v z - u)) * f z ∂ν := by
    have h := lintegral_lintegral_firstHitTimePair_eq hp hv hf (a := u) (b := ⊤) (Or.inr ⟨hr, Or.inr (hcl hu), Or.inl rfl⟩)
      (subset_closure hv') (EReal.coe_le_coe_iff.2 huv.le) le_top
    refine (lintegral_congr_ae ?_).trans (h.trans (lintegral_congr fun z ↦ ?_))
    · filter_upwards [NaturalReturn.confined hp hr hv'] with w hw
      rw [firstHitTimePair, hinf hw (Or.inr rfl), min_eq_left le_top, hset]
      rfl
    · rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot u), ite_eq_left rfl, EReal.toReal_coe]
  have hm : Measurable fun z : ℝ ↦ ENNReal.ofReal (2 * (v - max u z)) * f z := by fun_prop
  rw [h1, h2, ← lintegral_add_left hm, ← lintegral_const_mul _ hf]
  refine lintegral_congr fun z ↦ ?_
  rw [← add_mul]
  congr 1
  rcases le_total z u with hz | hz
  · rw [max_eq_left hz, min_eq_right (hz.trans huv.le), ENNReal.ofReal_of_nonpos (p := 2 * (z - u)) (by linarith), add_zero]
  · rcases le_total z v with hz' | hz'
    · rw [max_eq_right hz, min_eq_right hz', ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    · rw [max_eq_right hz, min_eq_left hz', ENNReal.ofReal_of_nonpos (p := 2 * (v - z)) (by linarith), zero_add]

/-- The mean reward of a cycle. -/
private lemma lintegral_cyc (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    ∫⁻ w, chunk f w 0 (cyc x y w) ∂P (x : EReal) = ENNReal.ofReal (2 * |x - y|) * ∫⁻ z, f z ∂ν := by
  have := hp.isMarkovKernel
  have hty := HitEvents.hit (y : EReal)
  have h0 := isStoppingTime_const (Filtration.pathRightCont (S := EReal) Continuous) 0
  have hle {τ : ContinuousPath EReal → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
      Measurable fun w ↦ chunk f w 0 (τ w) :=
    (measurable_chunk hf h0 hτ hτ (fun _ ↦ zero_le) fun _ ↦ le_rfl).mono (fun _ hA ↦ hA.1) le_rfl
  have hsplit : ∀ᵐ w ∂P (x : EReal), chunk f w 0 (cyc x y w) = chunk f w 0 (firstHitTime (y : EReal) w.1) +
      chunk f (w.shift ((firstHitTime (y : EReal) w.1).untopD 0)) 0
        (firstHitTime (x : EReal) (w.shift ((firstHitTime (y : EReal) w.1).untopD 0)).1) := by
    filter_upwards [hr x hx y hy] with w hw
    have h1 : firstHitTime (y : EReal) w.1 ≤ cyc x y w :=
      le_iterated (fun w ↦ firstHitTime (y : EReal) w.1) (fun w ↦ firstHitTime (x : EReal) w.1) w
    rw [chunk_add f w zero_le h1, ← chunk_shift, ← cyc_eq hw.ne, coe_untopD hw.ne]
  have hae : ∀ᵐ w ∂P (x : EReal), w ∈ {w : ContinuousPath EReal | firstHitTime (y : EReal) w.1 ≠ ⊤} :=
    (hr x hx y hy).mono fun _ hw ↦ hw.ne
  have hF : P (x : EReal) {w | firstHitTime (y : EReal) w.1 ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_ne_top hty).1).1 (ae_iff.1 hae)
  have hsecond := renew hp.toIsDiffusion (z := x) hty (ae_of_all _ fun w hw ↦ eval_firstHitTime_of_ne_top hw) (measurableSet_ne_top hty)
    (fun _ hw ↦ hw) (hle (HitEvents.hit (x : EReal)))
  rw [hF, one_mul, Measure.restrict_eq_self_of_ae_mem hae] at hsecond
  rw [lintegral_congr_ae hsplit, lintegral_add_left (hle hty), hsecond]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [lintegral_halves hp hr hv hf hx hy h, abs_sub_comm, abs_of_pos (sub_pos.2 h)]
  · rw [add_comm, lintegral_halves hp hr hv hf hy hx h, abs_of_pos (sub_pos.2 h)]

/-! ### The sequence of cycles -/

/-- The reward of the cycle number `n`. -/
private noncomputable def gain (f : ℝ → ℝ≥0∞) (x y : EReal) (n : ℕ) (w : ContinuousPath EReal) : ℝ≥0∞ :=
  chunk f w (ret x y n w) (ret x y (n + 1) w)

/-- The reward of a cycle is known at the start of every later cycle. -/
private lemma measurable_gain {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x y : EReal) {i j : ℕ} (hij : i < j) :
    Measurable[(stop_ret x y j).ambientSpace] (gain f x y i) :=
  measurable_chunk hf (stop_ret x y i) (stop_ret x y (i + 1)) (stop_ret x y j) (fun w ↦ ret_mono x y w hij.le)
    fun w ↦ ret_mono x y w hij

/-- The reward of a cycle is independent of the past of its start, and it has the law of the reward
of a cycle of a new path. -/
private lemma measure_inter_gain (h : IsDiffusion I P) (hr : IsRecurrentDiffusion I P) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) {A : Set (ContinuousPath EReal)}
    (hA : MeasurableSet[(stop_ret x y n).ambientSpace] A) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    P (x : EReal) (A ∩ gain f x y n ⁻¹' B) = P (x : EReal) A * P (x : EReal) ((fun w ↦ chunk f w 0 (cyc x y w)) ⁻¹' B) := by
  have hret := ae_ret h hr hx hy n
  have hτ := stop_ret (x : EReal) y n
  let G : ContinuousPath EReal → ℝ≥0∞ := fun w ↦ chunk f w 0 (cyc x y w)
  have hG : Measurable G := (measurable_chunk hf (isStoppingTime_const _ 0) (stop_cyc x y) (stop_cyc x y) (fun _ ↦ zero_le)
    fun _ ↦ le_rfl).mono (fun _ hA ↦ hA.1) le_rfl
  have hT := measurableSet_ne_top hτ
  have hs : Measurable fun w : ContinuousPath EReal ↦ w.shift ((ret x y n w).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have h1 := renew h hτ (hret.mono fun _ hw _ ↦ hw.2) (MeasurableSet.inter hA hT) (fun _ hw ↦ hw.2)
    (measurable_const.indicator (hG hB) : Measurable ((G ⁻¹' B).indicator fun _ ↦ (1 : ℝ≥0∞)))
  have h2 : ∫⁻ w in A ∩ {w | ret x y n w ≠ ⊤}, (G ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.shift ((ret x y n w).untopD 0)) ∂P x =
      P x ((fun w ↦ w.shift ((ret x y n w).untopD 0)) ⁻¹' (G ⁻¹' B) ∩ (A ∩ {w | ret x y n w ≠ ⊤})) := by
    rw [← Measure.restrict_apply (hs (hG hB)), ← lintegral_indicator_one (hs (hG hB))]
    rfl
  rw [h2, lintegral_indicator_const (hG hB), one_mul] at h1
  have h3 : P (x : EReal) (A ∩ {w | ret x y n w ≠ ⊤}) = P (x : EReal) A := by
    refine measure_congr ?_
    filter_upwards [hret] with w hw
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hw.1⟩⟩
  rw [h3] at h1
  rw [← h1]
  refine measure_congr ?_
  filter_upwards [hret] with w hw
  have h4 : gain f x y n w = G (w.shift ((ret x y n w).untopD 0)) := by
    change chunk f w (ret x y n w) (ret x y (n + 1) w) = chunk f _ 0 _
    rw [← chunk_shift, ← ret_succ hw.1, coe_untopD hw.1]
  refine propext ⟨fun h ↦ ⟨?_, h.1, hw.1⟩, fun h ↦ ⟨h.2.1, ?_⟩⟩
  · change G (w.shift ((ret x y n w).untopD 0)) ∈ B
    exact h4 ▸ h.2
  · change gain f x y n w ∈ B
    rw [h4]
    exact h.1

/-- The reward up to the start of a cycle is the sum of the rewards of the previous cycles. -/
private lemma chunk_ret (f : ℝ → ℝ≥0∞) (x y : EReal) (w : ContinuousPath EReal) (n : ℕ) :
    chunk f w 0 (ret x y n w) = ∑ i ∈ Finset.range n, gain f x y i w := by
  induction n with
  | zero =>
    have h : {s : ℝ≥0 | (0 : WithTop ℝ≥0) ≤ s ∧ (s : WithTop ℝ≥0) < ret x y 0 w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs ↦ not_lt_zero (WithTop.coe_lt_coe.1 hs.2)
    rw [chunk, h, Measure.restrict_empty, lintegral_zero_measure, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact chunk_add f w zero_le (ret_mono x y w n.le_succ)

/-- The cycles of a recurrent diffusion started at a state `x` of its interval: there are times
`T n`, increasing to infinity, such that for every measurable `f ≥ 0` the rewards up to these times
are the partial sums of pairwise independent variables with the same law, whose mean is `c ∫ f dν`,
for a constant `c` in `(0, ∞)` that does not depend on `f`. -/
theorem cycles (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hv : IsTimeChangeMeasure I P ν) (hx : x ∈ I) :
    ∃ (T : ℕ → ContinuousPath EReal → ℝ≥0) (c : ℝ≥0∞), 0 < c ∧ c < ∞ ∧
      (∀ᵐ w ∂P (x : EReal), StrictMono (fun n ↦ T n w) ∧ Tendsto (fun n ↦ T n w) atTop atTop) ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f → ∃ Y : ℕ → ContinuousPath EReal → ℝ≥0∞, (∀ n, Measurable (Y n)) ∧
        Pairwise (fun i j ↦ IndepFun (Y i) (Y j) (P (x : EReal))) ∧
        (∀ n, IdentDistrib (Y n) (Y 0) (P (x : EReal)) (P (x : EReal))) ∧
        (∫⁻ w, Y 0 w ∂P (x : EReal)) = c * (∫⁻ y, f y ∂ν) ∧
        ∀ᵐ w ∂P (x : EReal), ∀ n, reward f w (T n w) = ∑ i ∈ Finset.range n, Y i w := by
  have := hp.isMarkovKernel
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ I, y ≠ x := by
    obtain ⟨z, hz⟩ := hp.nonempty_interior
    obtain ⟨y, hy, hyx⟩ := (infinite_of_mem_nhds z (mem_interior_iff_mem_nhds.1 hz)).exists_notMem_finite (Set.finite_singleton x)
    exact ⟨y, hy, hyx⟩
  have hret : ∀ᵐ w ∂P (x : EReal), ∀ n, ret x y n w ≠ ⊤ :=
    ae_all_iff.2 fun n ↦ (ae_ret hp.toIsDiffusion hr hx hy n).mono fun _ hw ↦ hw.1
  refine ⟨fun n w ↦ (ret x y n w).untopD 0, ENNReal.ofReal (2 * |x - y|), ?_, ENNReal.ofReal_lt_top, ?_, fun f hf ↦ ?_⟩
  · exact ENNReal.ofReal_pos.2 (mul_pos two_pos (abs_pos.2 (sub_ne_zero.2 hyx.symm)))
  · filter_upwards [hret, hp.ae_eval_zero x] with w hw h0
    exact ret_path (EReal.coe_injective.ne hyx.symm) h0 hw
  have hm (n : ℕ) : Measurable (gain f x y n) := (measurable_gain hf x y n.lt_succ_self).mono (fun _ hA ↦ hA.1) le_rfl
  have hlaw (n : ℕ) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
      P (x : EReal) (gain f x y n ⁻¹' B) = P (x : EReal) ((fun w ↦ chunk f w 0 (cyc x y w)) ⁻¹' B) := by
    have h := measure_inter_gain hp.toIsDiffusion hr hf hx hy n (@MeasurableSet.univ _ (stop_ret x y n).ambientSpace) hB
    rwa [Set.univ_inter, measure_univ, one_mul] at h
  have hind {i j : ℕ} (hij : i < j) : IndepFun (gain f x y i) (gain f x y j) (P (x : EReal)) := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun A B hA hB ↦ ?_
    rw [measure_inter_gain hp.toIsDiffusion hr hf hx hy j (measurable_gain hf x y hij hA) hB, hlaw j hB]
  refine ⟨gain f x y, hm, fun i j hij ↦ ?_, fun n ↦ ⟨(hm n).aemeasurable, (hm 0).aemeasurable, ?_⟩, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hind h
    · exact (hind h).symm
  · refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (hm n) hB, Measure.map_apply (hm 0) hB, hlaw n hB, hlaw 0 hB]
  · rw [← lintegral_cyc hp hr hv hf hx hy hyx.symm]
    refine lintegral_congr fun w ↦ ?_
    have h1 : ret x y 0 w = ((0 : ℝ≥0) : WithTop ℝ≥0) := rfl
    have h2 := ret_succ (n := 0) (x := x) (y := y) (w := w) WithTop.coe_ne_top
    have h3 : w.shift 0 = w := Subtype.ext (funext fun s ↦ congrArg w.1 (add_zero s))
    rw [h1, WithTop.untopD_coe, h3, WithTop.coe_zero, zero_add (cyc (x : EReal) y w)] at h2
    rw [gain, h2]
    rfl
  · filter_upwards [hret] with w hw n
    rw [reward_eq_chunk, coe_untopD (hw n), chunk_ret]

end CycleRewards

end Kallenberg.Internal.OneDimensionalDiffusions
