/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.RemoteEnd
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
public import Kallenberg.Internal.Markov.StrongMarkov
-- `import all` for the private `condProb_shiftPath_ae_eq`
import all Kallenberg.Internal.Markov.StrongMarkov
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.Markov.Shift
import Kallenberg.Internal.ErgodicTheory.ResolventEquation
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Auxiliary results: Markov extension including the initial germ

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`.

The laws of a regular diffusion are completed by the entrance laws at the entrance boundaries. The
means of continuous functions of the state at a fixed time are then continuous on the closed
interval, and this gives the Markov property of the new family, first against continuous functions
of finitely many coordinates of the past, then for the right-continuous filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.OneDimensionalDiffusions

open StateContinuity

variable {I : Set ℝ} {P Q : Kernel EReal (ContinuousPath EReal)}

namespace ExtendedFamily

/-! ### The paths of the diffusion avoid the entrance boundaries -/

/-- There are at most countably many entrance boundaries. -/
private lemma countable_entrance (hp : IsRegularDiffusion I P) : {e | IsEntranceBoundary I P e}.Countable := by
  obtain ⟨a, b, -, -, -, -, hends⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  exact (Set.toFinite ({a, b} : Set EReal)).countable.mono fun e he ↦ hends ▸ he.mem_intervalEndpoints

/-- The states of the interval are accessible. -/
private lemma isAccessiblePoint_of_mem (hp : IsRegularDiffusion I P) {y : ℝ} (hy : y ∈ I) : IsAccessiblePoint I P y := by
  obtain ⟨x, hx⟩ := hp.nonempty_interior
  exact ⟨x, hx, hp.measure_firstHitTime_ne_zero x hx y hy⟩

/-- An entrance boundary does not belong to the interval. -/
private lemma notMem_of_entrance (hp : IsRegularDiffusion I P) {e : EReal} (he : IsEntranceBoundary I P e) : e ∉ ((↑) '' I : Set EReal) := by
  rintro ⟨y, hy, rfl⟩
  exact he.not_isAccessiblePoint (isAccessiblePoint_of_mem hp hy)

/-- From an interior state an entrance boundary is almost surely not reached. -/
private lemma ae_top_of_interior {e : EReal} (he : IsEntranceBoundary I P e) {c : ℝ} (hc : c ∈ interior I) :
    P (c : EReal) {w | firstHitTime e w.1 < ⊤} = 0 := by
  by_contra h0
  exact he.not_isAccessiblePoint ⟨c, hc, h0⟩

/-- From a state which is not an entrance boundary, a given entrance boundary is almost surely never
reached. -/
private lemma ae_ne_entrance (hp : IsRegularDiffusion I P) {e x : EReal} (he : IsEntranceBoundary I P e) (hx : ¬ IsEntranceBoundary I P x) :
    ∀ᵐ w ∂P x, ∀ t, w.1 t ≠ e := by
  have hxe : x ≠ e := fun h ↦ hx (h ▸ he)
  by_cases hxI : x ∈ ((↑) '' I : Set EReal)
  swap
  · filter_upwards [hp.ae_eq_of_notMem x hxI] with w hw t
    rw [hw t]
    exact hxe
  suffices h0 : P x {w | firstHitTime e w.1 < ⊤} = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw t ht
    exact hw ((sInf_le ⟨t, ht, rfl⟩ : firstHitTime e w.1 ≤ t).trans_lt (WithTop.coe_lt_top t))
  obtain ⟨r, hr, rfl⟩ := hxI
  by_cases hri : r ∈ interior I
  · exact ae_top_of_interior he hri
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  obtain ⟨c, hc⟩ := hp.nonempty_interior
  have hcab : (c : EReal) ∈ Set.Ioo a b := hint ▸ Set.mem_image_of_mem _ hc
  have hrE : (r : EReal) ∈ intervalEndpoints I := by
    refine ⟨subset_closure (Set.mem_image_of_mem _ hr), ?_⟩
    rintro ⟨r', hr', h⟩
    exact hri (EReal.coe_injective h ▸ hr')
  have heE := he.mem_intervalEndpoints
  rw [hends] at hrE heE
  have hcu : (c : EReal) ∈ Set.uIcc (r : EReal) e := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrE heE
    rcases hrE with h1 | h1 <;> rcases heE with h2 | h2
    · exact absurd (h1.trans h2.symm) hxe
    · rw [h1, h2]
      exact Set.mem_uIcc.2 (Or.inl ⟨hcab.1.le, hcab.2.le⟩)
    · rw [h1, h2]
      exact Set.mem_uIcc.2 (Or.inr ⟨hcab.1.le, hcab.2.le⟩)
    · exact absurd (h1.trans h2.symm) hxe
  -- the interior state `c` is crossed first, and the path is restarted there
  have hτ := HitEvents.hit (c : EReal)
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime e w.1 < ⊤} := (HitEvents.hit e).measurable' measurableSet_Iio
  have hF : MeasurableSet[hτ.ambientSpace] {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 < ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iio
  have h1 := Restart.restart hp.toIsDiffusion r hτ hF (fun w (hw : firstHitTime (c : EReal) w.1 < ⊤) ↦ ne_of_lt hw) (measurable_one.indicator hA)
  have h2 : ∫⁻ w in {w : ContinuousPath EReal | firstHitTime (c : EReal) w.1 < ⊤},
      ∫⁻ v, {w : ContinuousPath EReal | firstHitTime e w.1 < ⊤}.indicator 1 v
        ∂P (w.1 ((firstHitTime (c : EReal) w.1).untopD 0)) ∂P (r : EReal) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) hF.1 fun w hw ↦ ?_, lintegral_zero]
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (show firstHitTime (c : EReal) w.1 < ⊤ from hw))
    have huc : w.1 u = c := ((firstHitTime_eq_coe_iff w.2 _ u).1 hu.symm).1
    simp only [← hu, WithTop.untopD_coe, huc]
    rw [lintegral_indicator_one hA]
    exact ae_top_of_interior he hc
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((firstHitTime (c : EReal) w.1).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have hg : Measurable fun w : ContinuousPath EReal ↦ {w : ContinuousPath EReal | firstHitTime e w.1 < ⊤}.indicator (1 : ContinuousPath EReal → ℝ≥0∞)
      (w.shift ((firstHitTime (c : EReal) w.1).untopD 0)) := (measurable_one.indicator hA).comp hθ
  rw [h2, lintegral_eq_zero_iff hg] at h1
  have h3 := (ae_restrict_iff' hF.1).1 h1
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h3, hp.ae_eval_zero r] with w hw hw0 hwe
  have hce : firstHitTime (c : EReal) w.1 ≤ firstHitTime e w.1 := HitEvents.cross w (hw0.symm ▸ hcu)
  have hcT : firstHitTime (c : EReal) w.1 < ⊤ := hce.trans_lt hwe
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hcT)
  have h4 := HitEvents.residual w e u (hu ▸ hce)
  have h5 : firstHitTime e (w.shift u).1 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h ↦ (ne_of_lt hwe) ?_
    rw [h4, h, WithTop.add_top]
  have h6 := hw hcT
  simp only [← hu, WithTop.untopD_coe, Pi.zero_apply] at h6
  rw [Set.indicator_of_mem (show w.shift u ∈ {w : ContinuousPath EReal | firstHitTime e w.1 < ⊤} from h5)] at h6
  exact one_ne_zero h6

/-- From a state which is not an entrance boundary, the entrance boundaries are almost surely never
reached. -/
private lemma ae_not_entrance (hp : IsRegularDiffusion I P) {x : EReal} (hx : ¬ IsEntranceBoundary I P x) :
    ∀ᵐ w ∂P x, ∀ t, ¬ IsEntranceBoundary I P (w.1 t) := by
  have h := (ae_ball_iff (countable_entrance hp)).2 fun e (he : IsEntranceBoundary I P e) ↦ ae_ne_entrance hp he hx
  filter_upwards [h] with w hw t ht
  exact hw _ ht t rfl

/-! ### The extended kernel -/

/-- The kernel `Q` extends the diffusion `P` by the entrance laws. -/
private structure IsExtension (I : Set ℝ) (P Q : Kernel EReal (ContinuousPath EReal)) : Prop where
  isMarkovKernel : IsMarkovKernel Q
  eq_of_not : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x
  ae_entrance : ∀ e, IsEntranceBoundary I P e →
    ∀ᵐ w ∂Q e, w.1 0 = e ∧ ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e
  tendsto : ∀ e, IsEntranceBoundary I P e → ∀ (n : ℕ) (u : Fin n → ℝ≥0) (f : C((Fin n → EReal), ℝ)),
    Tendsto (fun z ↦ ∫ w, f (fun i ↦ w.1 (u i)) ∂P z) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 (∫ w, f (fun i ↦ w.1 (u i)) ∂Q e))

/-- The extension of a regular diffusion by the entrance laws exists. -/
private lemma exists_isExtension (hp : IsRegularDiffusion I P) : ∃ Q, IsExtension I P Q := by
  classical
  have := hp.isMarkovKernel
  choose m hm using fun e (he : IsEntranceBoundary I P e) ↦ EntranceLimit.entrance hp he
  let q : EReal → Measure (ContinuousPath EReal) := fun x ↦ if h : IsEntranceBoundary I P x then m x h else P x
  have hq0 (x : EReal) (h : ¬ IsEntranceBoundary I P x) : q x = P x := dite_eq_right h
  have hq1 (x : EReal) (h : IsEntranceBoundary I P x) : q x = m x h := dite_eq_left h
  have hq : Measurable q := by
    refine P.measurable.measurable_of_countable_ne ((countable_entrance hp).mono fun x hx ↦ ?_)
    by_contra h
    exact hx (hq0 x h).symm
  refine ⟨⟨q, hq⟩, ⟨fun x ↦ ?_⟩, hq0, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · change IsProbabilityMeasure (q x)
    by_cases h : IsEntranceBoundary I P x
    · rw [hq1 x h]
      exact (hm x h).1
    · rw [hq0 x h]
      infer_instance
  · change ∀ᵐ w ∂q e, _
    rw [hq1 e he]
    exact (hm e he).2.1
  · change ∀ n u f, Tendsto _ _ (𝓝 (∫ w, _ ∂q e))
    rw [hq1 e he]
    exact (hm e he).2.2

/-- Under an entrance law the path stays in the closure of the interval. -/
private lemma IsExtension.ae_mem_closure (hQ : IsExtension I P Q) {e : EReal} (he : IsEntranceBoundary I P e) :
    ∀ᵐ w ∂Q e, ∀ t, w.1 t ∈ closure ((↑) '' I : Set EReal) := by
  filter_upwards [hQ.ae_entrance e he] with w hw t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hw.1]
    exact he.mem_intervalEndpoints.1
  · exact (hw.2 t (pos_iff_ne_zero.2 ht)).1

/-- The interior of the interval accumulates at every point of its closure. -/
private lemma neBot_interior (hp : IsRegularDiffusion I P) {e : EReal} (he : e ∈ closure ((↑) '' I : Set EReal)) :
    (𝓝[((↑) '' interior I : Set EReal)] e).NeBot := by
  obtain ⟨a, b, hab, hcl, hint, -, -⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  rw [← mem_closure_iff_nhdsWithin_neBot, hint, closure_Ioo hab.ne, ← hcl]
  exact he

/-- An interior state is not an entrance boundary. -/
private lemma not_entrance_of_interior (hp : IsRegularDiffusion I P) {z : EReal} (hz : z ∈ ((↑) '' interior I : Set EReal)) :
    ¬ IsEntranceBoundary I P z := fun h ↦ notMem_of_entrance hp h (Set.image_mono interior_subset hz)

/-- For the extended kernel, the mean of a continuous function of the state at a fixed time is
continuous on the closure of the interval. -/
private lemma IsExtension.continuousOn_obs (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) (t : ℝ≥0) (f : C(EReal, ℝ)) :
    ContinuousOn (obs Q f t) (closure ((↑) '' I : Set EReal)) := by
  have := hp.isMarkovKernel
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  intro e he
  have key : Tendsto (obs P f t) (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 (obs Q f t e)) := by
    by_cases h1 : IsEntranceBoundary I P e
    · exact hQ.tendsto e h1 1 (fun _ ↦ t) ⟨fun x ↦ f (x 0), f.continuous.comp (continuous_apply 0)⟩
    have hQe : obs Q f t e = obs P f t e := by rw [obs, obs, hQ.eq_of_not e h1]
    rw [hQe]
    by_cases h2 : IsAccessiblePoint I P e
    · exact StateContinuity.limit hp f t h2
    have heI : e ∉ ((↑) '' I : Set EReal) := by
      rintro ⟨y, hy, rfl⟩
      exact h2 (isAccessiblePoint_of_mem hp hy)
    have hee : e ∈ intervalEndpoints I := ⟨he, fun h ↦ heI (Set.image_mono interior_subset h)⟩
    have hfe : obs P f t e = f e := by
      have h3 : (fun w : ContinuousPath EReal ↦ f (w.1 t)) =ᵐ[P e] fun _ ↦ f e := by
        filter_upwards [hp.ae_eq_of_notMem e heI] with w hw
        rw [hw t]
      rw [obs, integral_congr_ae h3, integral_const, probReal_univ, one_smul]
    rw [hfe]
    exact RemoteEnd.limit hp hee h2 h1 f t
  have h4 : ContinuousWithinAt (obs Q f t) ((↑) '' interior I : Set EReal) e := by
    refine Tendsto.congr' ?_ key
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [obs, obs, hQ.eq_of_not z (not_entrance_of_interior hp hz)]
  have h5 : closure ((↑) '' I : Set EReal) = insert a (insert b ((↑) '' interior I : Set EReal)) := by
    rw [hcl, hint, Set.Ioo_insert_right hab, Set.Ioc_insert_left hab.le]
  rw [h5, continuousWithinAt_insert, continuousWithinAt_insert]
  exact h4

/-! ### The one-step Markov identity at an entrance boundary -/

/-- The mean of a continuous function with values in `ℝ≥0`, at a fixed time, is on the closure of
the interval the restriction of a continuous function. -/
private lemma IsExtension.exists_prediction (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) (h : ℝ≥0) (f : C(EReal, ℝ≥0)) :
    ∃ G : C(EReal, ℝ≥0), ∀ z ∈ closure ((↑) '' I : Set EReal), ∫⁻ w, f (w.1 h) ∂Q z = G z := by
  have := hQ.isMarkovKernel
  obtain ⟨a, b, hab, hcl, -, -, -⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  let F : C(EReal, ℝ) := ⟨fun y ↦ (f y : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  have hF := hQ.continuousOn_obs hp h F
  rw [hcl] at hF ⊢
  have hc : Continuous fun y : EReal ↦ max a (min b y) := by fun_prop
  have hm (y : EReal) : max a (min b y) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  refine ⟨⟨fun y ↦ (obs Q F h (max a (min b y))).toNNReal, continuous_real_toNNReal.comp (hF.comp_continuous hc hm)⟩, fun z hz ↦ ?_⟩
  have hi : Integrable (fun w : ContinuousPath EReal ↦ (f (w.1 h) : ℝ)) (Q z) :=
    Integrable.of_bound (F.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal h)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun w ↦ F.norm_coe_le_norm _)
  change _ = ENNReal.ofReal (obs Q F h (max a (min b z)))
  rw [min_eq_right hz.2, max_eq_right hz.1]
  exact lintegral_coe_eq_integral _ hi

/-- The one-step Markov identity from an interior state, against a continuous function of finitely
many coordinates of the past. -/
private lemma IsExtension.interior_identity (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) {s h : ℝ≥0} {f G : C(EReal, ℝ≥0)}
    (hG : ∀ z ∈ closure ((↑) '' I : Set EReal), ∫⁻ w, f (w.1 h) ∂Q z = G z) {n : ℕ} {u : Fin n → ℝ≥0} (hu : ∀ i, u i ≤ s)
    (φ : C((Fin n → EReal), ℝ≥0)) {z : EReal} (hz : z ∈ ((↑) '' interior I : Set EReal)) :
    ∫⁻ w, φ (fun i ↦ w.1 (u i)) * f (w.1 (h + s)) ∂P z = ∫⁻ w, φ (fun i ↦ w.1 (u i)) * G (w.1 s) ∂P z := by
  have hP := Restart.family hp.toIsDiffusion
  have hφ : Measurable[Filtration.pathRightCont Continuous s] fun w : ContinuousPath EReal ↦ (φ (fun i ↦ w.1 (u i)) : ℝ≥0∞) := by
    have hv : Measurable[Filtration.pathRightCont Continuous s] fun (w : ContinuousPath EReal) (i : Fin n) ↦ w.1 (u i) :=
      @Measurable.of_eval _ _ _ (Filtration.pathRightCont Continuous s) _ _ fun i ↦
        (hP.adapted (u i)).mono ((Filtration.pathRightCont Continuous).mono (hu i)) le_rfl
    have hφ' : Measurable fun x : Fin n → EReal ↦ (φ x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp φ.continuous.measurable
    exact hφ'.comp hv
  have hf : Measurable fun w : ContinuousPath EReal ↦ (f (w.1 h) : ℝ≥0∞) :=
    (measurable_coe_nnreal_ennreal.comp f.continuous.measurable).comp (TimeValues.measurable_continuousPath_eval_EReal h)
  refine (Kallenberg.Internal.ErgodicTheory.lintegral_mul_comp_shift hP s hφ hf z).trans (lintegral_congr_ae ?_)
  obtain ⟨x, hx, rfl⟩ := hz
  have hxE := not_entrance_of_interior hp (Set.mem_image_of_mem _ hx)
  filter_upwards [hp.ae_mem_closure x (interior_subset hx), ae_not_entrance hp hxE] with w hw1 hw2
  rw [← hG _ (hw1 s), hQ.eq_of_not _ (hw2 s)]

/-- A continuous function on a compact space with values in `ℝ≥0` is bounded. -/
private lemma exists_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, ℝ≥0)) : ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous).bddAbove
  exact ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩

/-- The one-step Markov identity at an entrance boundary, against a continuous function of finitely
many coordinates of the past. -/
private lemma IsExtension.cylinder_identity (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) {e : EReal} (he : IsEntranceBoundary I P e)
    {s h : ℝ≥0} {f G : C(EReal, ℝ≥0)} (hG : ∀ z ∈ closure ((↑) '' I : Set EReal), ∫⁻ w, f (w.1 h) ∂Q z = G z) {n : ℕ} {u : Fin n → ℝ≥0}
    (hu : ∀ i, u i ≤ s) (φ : C((Fin n → EReal), ℝ≥0)) :
    ∫⁻ w, φ (fun i ↦ w.1 (u i)) * f (w.1 (h + s)) ∂Q e = ∫⁻ w, φ (fun i ↦ w.1 (u i)) * G (w.1 s) ∂Q e := by
  have := hp.isMarkovKernel
  have := hQ.isMarkovKernel
  have hne := neBot_interior hp he.mem_intervalEndpoints.1
  -- the integral of a product, as that of a continuous function of `n + 1` coordinates
  let Φ (g : C(EReal, ℝ≥0)) : C((Fin (n + 1) → EReal), ℝ) :=
    ⟨fun x ↦ ((φ (fun i ↦ x i.castSucc) * g (x (Fin.last n)) : ℝ≥0) : ℝ), by fun_prop⟩
  have hprod (g : C(EReal, ℝ≥0)) (t : ℝ≥0) (z : EReal) (R : Kernel EReal (ContinuousPath EReal)) (_ : IsMarkovKernel R) :
      ∫⁻ w, φ (fun i ↦ w.1 (u i)) * g (w.1 t) ∂R z =
        ENNReal.ofReal (∫ w, Φ g (fun i ↦ w.1 (Fin.snoc (α := fun _ ↦ ℝ≥0) u t i)) ∂R z) := by
    have h1 (w : ContinuousPath EReal) : Φ g (fun i ↦ w.1 (Fin.snoc (α := fun _ ↦ ℝ≥0) u t i)) =
        ((φ (fun i ↦ w.1 (u i)) * g (w.1 t) : ℝ≥0) : ℝ) := by
      simp only [Φ, ContinuousMap.coe_mk, Fin.snoc_castSucc, Fin.snoc_last]
    have hm : Measurable fun w : ContinuousPath EReal ↦ Φ g (fun i ↦ w.1 (Fin.snoc (α := fun _ ↦ ℝ≥0) u t i)) :=
      (Φ g).continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ TimeValues.measurable_continuousPath_eval_EReal _)
    have hi : Integrable (fun w : ContinuousPath EReal ↦ Φ g (fun i ↦ w.1 (Fin.snoc (α := fun _ ↦ ℝ≥0) u t i))) (R z) :=
      Integrable.of_bound hm.aestronglyMeasurable ‖Φ g‖ (ae_of_all _ fun w ↦ (Φ g).norm_coe_le_norm _)
    simp only [h1] at hi ⊢
    rw [← lintegral_coe_eq_integral _ hi]
    simp only [ENNReal.coe_mul]
  have hlim (g : C(EReal, ℝ≥0)) (t : ℝ≥0) :
      Tendsto (fun z ↦ ∫⁻ w, φ (fun i ↦ w.1 (u i)) * g (w.1 t) ∂P z) (𝓝[((↑) '' interior I : Set EReal)] e)
        (𝓝 (∫⁻ w, φ (fun i ↦ w.1 (u i)) * g (w.1 t) ∂Q e)) := by
    rw [hprod g t e Q hQ.isMarkovKernel]
    simp only [hprod g t _ P hp.isMarkovKernel]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hQ.tendsto e he (n + 1) _ (Φ g))
  refine tendsto_nhds_unique (hlim f (h + s)) ((hlim G s).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hQ.interior_identity hp hG hu φ hz).symm

/-! ### From continuous functions of the past to events -/

/-- An identity between the integrals of two functions against all continuous functions of finitely
many coordinates of the past holds on the events of the past. -/
private lemma setLIntegral_eq_of_cylinder {μ : Measure (ContinuousPath EReal)} [IsProbabilityMeasure μ] {s : ℝ≥0}
    {g₁ g₂ : ContinuousPath EReal → ℝ≥0} (h₁ : Measurable g₁) (h₂ : Measurable g₂) {C : ℝ≥0} (hC₁ : ∀ w, g₁ w ≤ C) (hC₂ : ∀ w, g₂ w ≤ C)
    (H : ∀ (n : ℕ) (u : Fin n → ℝ≥0), (∀ i, u i ≤ s) → ∀ φ : C((Fin n → EReal), ℝ≥0),
      ∫⁻ w, φ (fun i ↦ w.1 (u i)) * g₁ w ∂μ = ∫⁻ w, φ (fun i ↦ w.1 (u i)) * g₂ w ∂μ)
    {B : Set (ℝ≥0 → EReal)} (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ EReal) s] B) :
    ∫⁻ w in Subtype.val ⁻¹' B, g₁ w ∂μ = ∫⁻ w in Subtype.val ⁻¹' B, g₂ w ∂μ := by
  obtain ⟨A, hA, rfl⟩ := hB
  let ρ : ContinuousPath EReal → (Set.Iic s → EReal) := fun w r ↦ w.1 r
  have hρ : Measurable ρ := measurable_pi_iff.2 fun r ↦ TimeValues.measurable_continuousPath_eval_EReal _
  have hfin {g : ContinuousPath EReal → ℝ≥0} (hg : ∀ w, g w ≤ C) : IsFiniteMeasure (μ.withDensity fun w ↦ (g w : ℝ≥0∞)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := (C : ℝ≥0∞)) ENNReal.coe_ne_top ?_)
    calc ∫⁻ w, (g w : ℝ≥0∞) ∂μ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂μ := lintegral_mono fun w ↦ ENNReal.coe_le_coe.2 (hg w)
      _ = C := by simp
  have hf1 := hfin hC₁
  have hf2 := hfin hC₂
  have key : (μ.withDensity fun w ↦ (g₁ w : ℝ≥0∞)).map ρ = (μ.withDensity fun w ↦ (g₂ w : ℝ≥0∞)).map ρ := by
    refine IsProjectiveLimit.unique (P := fun J : Finset (Set.Iic s) ↦ ((μ.withDensity fun w ↦ (g₂ w : ℝ≥0∞)).map ρ).map J.restrict)
      (fun J ↦ ?_) (fun J ↦ rfl)
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    have hφ : Measurable fun x : J → EReal ↦ (φ x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp φ.continuous.measurable
    have hJ : Measurable (J.restrict : (Set.Iic s → EReal) → J → EReal) := J.measurable_restrict
    have hφJ : Measurable fun x : Set.Iic s → EReal ↦ (φ (J.restrict x) : ℝ≥0∞) := hφ.comp hJ
    have hφρ : Measurable fun w : ContinuousPath EReal ↦ (φ (J.restrict (ρ w)) : ℝ≥0∞) := hφJ.comp hρ
    beta_reduce
    rw [lintegral_map hφ hJ, lintegral_map hφJ hρ, lintegral_map hφ hJ, lintegral_map hφJ hρ,
      lintegral_withDensity_eq_lintegral_mul _ h₁.coe_nnreal_ennreal hφρ,
      lintegral_withDensity_eq_lintegral_mul _ h₂.coe_nnreal_ennreal hφρ]
    have h := H J.card (fun i ↦ ((J.equivFin.symm i).1 : ℝ≥0)) (fun i ↦ (J.equivFin.symm i).1.2)
      ⟨fun x ↦ φ fun j ↦ x (J.equivFin j), by fun_prop⟩
    simp only [ContinuousMap.coe_mk, Equiv.symm_apply_apply] at h
    simp only [Pi.mul_apply, mul_comm (g₁ _ : ℝ≥0∞), mul_comm (g₂ _ : ℝ≥0∞)]
    exact h
  have h := congrArg (fun ν : Measure (Set.Iic s → EReal) ↦ ν A) key
  simp only [Measure.map_apply hρ hA, withDensity_apply _ (hρ hA)] at h
  exact h

/-- The one-step Markov identity at an entrance boundary, on the events of the right-continuous
past. -/
private lemma IsExtension.setLIntegral_identity (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) {e : EReal}
    (he : IsEntranceBoundary I P e) (s h : ℝ≥0) (f : C(EReal, ℝ≥0)) {A : Set (ContinuousPath EReal)}
    (hA : MeasurableSet[Filtration.pathRightCont Continuous s] A) :
    ∫⁻ w in A, f (w.1 (h + s)) ∂Q e = ∫⁻ w in A, ∫⁻ v, f (v.1 h) ∂Q (w.1 s) ∂Q e := by
  have := hQ.isMarkovKernel
  obtain ⟨G, hG⟩ := hQ.exists_prediction hp h f
  obtain ⟨C₁, hC₁⟩ := exists_bound f
  obtain ⟨C₂, hC₂⟩ := exists_bound G
  -- the identity at the times `r > s`
  have hraw (r : ℝ≥0) (hr : s < r) : ∫⁻ w in A, f (w.1 (h + r)) ∂Q e = ∫⁻ w in A, G (w.1 r) ∂Q e := by
    obtain ⟨B, hB, rfl⟩ := (Kallenberg.Internal.Markov.Filtration_measurableSet_pathRightCont_iff _ s A).1 hA r hr
    exact setLIntegral_eq_of_cylinder (C := max C₁ C₂) (f.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal _))
      (G.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal _)) (fun w ↦ (hC₁ _).trans (le_max_left _ _))
      (fun w ↦ (hC₂ _).trans (le_max_right _ _)) (fun n u hu φ ↦ hQ.cylinder_identity hp he hG hu φ) hB
  have hlim (g : C(EReal, ℝ≥0)) {C : ℝ≥0} (hC : ∀ x, g x ≤ C) (k : ℝ≥0) :
      Tendsto (fun r ↦ ∫⁻ w in A, g (w.1 (k + r)) ∂Q e) (𝓝[>] s) (𝓝 (∫⁻ w in A, g (w.1 (k + s)) ∂Q e)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (C : ℝ≥0∞))
      (Eventually.of_forall fun r ↦ (measurable_coe_nnreal_ennreal.comp g.continuous.measurable).comp (TimeValues.measurable_continuousPath_eval_EReal _))
      (Eventually.of_forall fun r ↦ ae_of_all _ fun w ↦ ENNReal.coe_le_coe.2 (hC _)) ?_ (ae_of_all _ fun w ↦ ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · have hc : Continuous fun r : ℝ≥0 ↦ (g (w.1 (k + r)) : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp (g.continuous.comp (w.2.comp (continuous_const.add continuous_id)))
      exact (hc.tendsto s).mono_left nhdsWithin_le_nhds
  have h1 := hlim G hC₂ 0
  simp only [zero_add] at h1
  have h2 := tendsto_nhds_unique ((hlim f hC₁ h).congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hraw r hr)) h1
  rw [h2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hQ.ae_mem_closure he] with w hw
  exact (hG _ (hw s)).symm

/-! ### The Markov property of the extended kernel -/

/-- Under every law of the extended kernel the coordinate process has the transition kernels given
by the extended kernel. -/
private lemma IsExtension.hasTransitionKernels (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) (x : EReal) :
    HasTransitionKernels (fun t (w : ContinuousPath EReal) ↦ w.1 t) (Filtration.pathRightCont Continuous)
      (fun s t ↦ Q.map fun w : ContinuousPath EReal ↦ w.1 (t - s)) (Q x) := by
  have := hp.isMarkovKernel
  have := hQ.isMarkovKernel
  have hP := Restart.family hp.toIsDiffusion
  have hκ (t : ℝ≥0) : IsMarkovKernel (Q.map fun w : ContinuousPath EReal ↦ w.1 t) := Kernel.IsMarkovKernel.map _ (TimeValues.measurable_continuousPath_eval_EReal t)
  refine ⟨hP.adapted, fun s t _ ↦ hκ (t - s), fun s t hst ↦ ?_⟩
  by_cases hx : IsEntranceBoundary I P x
  · refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict ((Filtration.pathRightCont Continuous).le s) (hP.adapted s)
      (TimeValues.measurable_continuousPath_eval_EReal t) _).2 fun A hA ↦ ?_
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hf : Measurable fun y : EReal ↦ (f y : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
    rw [lintegral_map hf (TimeValues.measurable_continuousPath_eval_EReal t), Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      lintegral_map hf.lintegral_kernel (TimeValues.measurable_continuousPath_eval_EReal s)]
    have h1 := hQ.setLIntegral_identity hp hx s (t - s) f.toContinuousMap hA
    rw [tsub_add_cancel_of_le hst] at h1
    refine h1.trans (lintegral_congr fun w ↦ ?_)
    rw [Kernel.map_apply _ (TimeValues.measurable_continuousPath_eval_EReal _), lintegral_map hf (TimeValues.measurable_continuousPath_eval_EReal _)]
    rfl
  · intro B hB
    rw [hQ.eq_of_not x hx]
    have hB' : MeasurableSet {w : ContinuousPath EReal | w.1 (t - s) ∈ B} := TimeValues.measurable_continuousPath_eval_EReal _ hB
    have h1 := hP.condProb_shift x s hB'
    have h2 : ContinuousPath.shift s ⁻¹' {w : ContinuousPath EReal | w.1 (t - s) ∈ B} = (fun w : ContinuousPath EReal ↦ w.1 t) ⁻¹' B := by
      ext w
      change w.1 (t - s + s) ∈ B ↔ w.1 t ∈ B
      rw [tsub_add_cancel_of_le hst]
    rw [h2] at h1
    filter_upwards [h1, ae_not_entrance hp hx] with w hw hw2
    rw [hw, Measure.real, Measure.real, Kernel.map_apply' _ (TimeValues.measurable_continuousPath_eval_EReal _) _ hB, hQ.eq_of_not _ (hw2 s)]
    rfl

/-- The extended kernel starts at the given state. -/
private lemma IsExtension.ae_eval_zero (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) (x : EReal) : ∀ᵐ w ∂Q x, w.1 0 = x := by
  by_cases hx : IsEntranceBoundary I P x
  · filter_upwards [hQ.ae_entrance x hx] with w hw using hw.1
  · rw [hQ.eq_of_not x hx]
    exact hp.ae_eval_zero x

/-- The extended kernel is a Markov family for the right-continuous filtration of the paths. -/
private lemma IsExtension.isMarkovFamily (hp : IsRegularDiffusion I P) (hQ : IsExtension I P Q) :
    IsMarkovFamily (fun t (w : ContinuousPath EReal) ↦ w.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q := by
  have := hQ.isMarkovKernel
  have hP := Restart.family hp.toIsDiffusion
  have hlaw (x : EReal) : IsPathLaw (fun s t ↦ Q.map fun w : ContinuousPath EReal ↦ w.1 (t - s)) (Measure.dirac x)
      ((Q.map Subtype.val) x) := by
    have h1 := isPathLaw_map (hQ.hasTransitionKernels hp x)
    have h2 : (Q x).map (fun w : ContinuousPath EReal ↦ w.1 ⊥) = Measure.dirac x := by
      have h3 : (fun w : ContinuousPath EReal ↦ w.1 ⊥) =ᵐ[Q x] fun _ ↦ x := hQ.ae_eval_zero hp x
      rw [Measure.map_congr h3, Measure.map_const, measure_univ, one_smul]
    rw [h2] at h1
    rw [Kernel.map_apply _ measurable_subtype_coe]
    exact h1
  refine ⟨hQ.isMarkovKernel, hP.adapted, hP.measurable_shift, hP.shift_shift, hP.eval_shift, hQ.ae_eval_zero hp, fun x t B hB ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := hB
  refine (Kallenberg.Internal.Markov.condProb_shiftPath_ae_eq (μ := fun t ↦ Q.map fun w : ContinuousPath EReal ↦ w.1 t)
    (hQ.hasTransitionKernels hp x) hlaw t hA).trans (ae_of_all _ fun w ↦ ?_)
  simp only [Measure.real, Kernel.map_apply' _ measurable_subtype_coe _ hA]

/-- A regular diffusion extends to its entrance boundaries. There is a Markov family on the
continuous paths in the extended line which has the laws of the diffusion at every state that is not
an entrance boundary. Started at an entrance boundary, the path is at all positive times in the
closure of the interval and different from this boundary. The mean of a continuous function of the
state at a fixed time is continuous on the closure of the interval. -/
theorem extend (hp : IsRegularDiffusion I P) :
    ∃ Q : Kernel EReal (ContinuousPath EReal), (∀ x, ¬ IsEntranceBoundary I P x → Q x = P x) ∧
      IsMarkovFamily (fun t (w : ContinuousPath EReal) ↦ w.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q ∧
      (∀ e, IsEntranceBoundary I P e → ∀ᵐ w ∂Q e, ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e) ∧
      ∀ t (f : C(EReal, ℝ)), ContinuousOn (obs Q f t) (closure ((↑) '' I : Set EReal)) := by
  obtain ⟨Q, hQ⟩ := exists_isExtension hp
  refine ⟨Q, hQ.eq_of_not, hQ.isMarkovFamily hp, fun e he ↦ ?_, fun t f ↦ hQ.continuousOn_obs hp t f⟩
  filter_upwards [hQ.ae_entrance e he] with w hw using hw.2

end ExtendedFamily

end Kallenberg.Internal.OneDimensionalDiffusions
