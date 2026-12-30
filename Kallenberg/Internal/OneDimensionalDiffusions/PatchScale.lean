/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart

/-! # Auxiliary results: Normalized scale on nested intervals

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: the exit
probabilities on nested intervals are affine functions of the exit probability on the smaller
interval, and patching normalized exit probabilities gives a scale function of a regular diffusion.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The probability that a path started at `x` reaches `b` before `a`. -/
private noncomputable def crossProb (P : Kernel EReal (ContinuousPath EReal)) (a b x : ℝ) : ℝ :=
  (P (x : EReal)).real {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}

/-- At the left barrier, the probability to reach the right barrier first is zero. -/
private lemma crossProb_left (hD : IsDiffusion I P) {a b : ℝ} :
    crossProb P a b a = 0 := by
  have := hD.isMarkovKernel
  unfold crossProb
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero hD (a : EReal)] with w hw h
  rw [hw] at h
  exact not_lt_bot h

/-- At the right barrier, the probability to reach the right barrier first is one. -/
private lemma crossProb_right (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    crossProb P a b b = 1 := by
  have := hP.isMarkovKernel
  have hD := hP.toIsDiffusion
  have h0 : (P (b : EReal)).real {w : ContinuousPath EReal |
      firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1} = 0 := by
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero hD (b : EReal)] with w hw h
    rw [hw] at h
    exact not_lt_bot h
  have h1 := CrossingLaw.measureReal_firstHitTime_lt_add hP ha hb hab.ne (Set.right_mem_uIcc (a := a) (b := b))
  rw [h0, add_zero] at h1
  exact h1

/-- The crossing probability on `[a, b]` is continuous. -/
private lemma crossProb_continuousOn (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn (crossProb P a b) (Set.Icc a b) :=
  (continuousOn_and_strictMonoOn_measure_firstHitTime_lt hP ha hb).1

/-- The crossing probability on `[a, b]` is strictly increasing. -/
private lemma crossProb_strictMonoOn (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    StrictMonoOn (crossProb P a b) (Set.Icc a b) :=
  (continuousOn_and_strictMonoOn_measure_firstHitTime_lt hP ha hb).2

/-- On nested intervals `[a, b] ⊆ [c, d]`, the crossing probability on the larger interval is the
affine interpolation of its values at `a` and `b` with weight the crossing probability on the
smaller interval. -/
private lemma crossProb_affine (hP : IsRegularDiffusion I P) {a b c d x : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    (hx : x ∈ Set.Icc a b) :
    crossProb P c d x = crossProb P c d a +
      (crossProb P c d b - crossProb P c d a) * crossProb P a b x := by
  have := hP.isMarkovKernel
  have hD := hP.toIsDiffusion
  let τ : ContinuousPath EReal → WithTop ℝ≥0 :=
    fun w => firstHitTimePair (a : EReal) (b : EReal) w.1
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    HitEvents.hit_pair (a : EReal) (b : EReal)
  let F : Set (ContinuousPath EReal) := {w | τ w ≠ ⊤}
  have hF : MeasurableSet[hτ.ambientSpace] F := by
    refine ⟨hτ.measurable' (measurableSet_singleton ⊤).compl, fun t => ?_⟩
    have hset : F ∩ {w | τ w ≤ (t : WithTop ℝ≥0)} = {w | τ w ≤ (t : WithTop ℝ≥0)} := by
      ext w
      simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨fun htop => by
        rw [htop] at h
        exact (not_le.2 (WithTop.coe_lt_top t)) h, h⟩⟩
    rw [hset]
    exact hτ t
  have hFm : MeasurableSet F := hF.1
  let A : Set (ContinuousPath EReal) :=
    {w | firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1}
  have hA : MeasurableSet A :=
    CrossingLaw.measurableSet_firstHitTime_lt (c : EReal) (d : EReal)
  let Ea : Set (ContinuousPath EReal) :=
    {w | firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1}
  let Eb : Set (ContinuousPath EReal) :=
    {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}
  have hEa : MeasurableSet Ea :=
    CrossingLaw.measurableSet_firstHitTime_lt (b : EReal) (a : EReal)
  have hEb : MeasurableSet Eb :=
    CrossingLaw.measurableSet_firstHitTime_lt (a : EReal) (b : EReal)
  let θ : ContinuousPath EReal → ContinuousPath EReal :=
    fun w => w.shift ((τ w).untopD 0)
  have hθ : Measurable θ :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  -- the strong Markov property at the exit time of `[a, b]`
  have hrestart := Restart.restart hD (x : EReal) hτ hF (fun w hw => hw)
    (g := A.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hA)
  have hleft : ∫⁻ w in F, (A.indicator fun _ => (1 : ℝ≥0∞)) (θ w) ∂P (x : EReal)
      = P (x : EReal) (θ ⁻¹' A ∩ F) := by
    rw [← lintegral_indicator hFm]
    calc ∫⁻ w, F.indicator ((A.indicator fun _ => (1 : ℝ≥0∞)) ∘ θ) w ∂P (x : EReal)
        = ∫⁻ w, (θ ⁻¹' A ∩ F).indicator (fun _ => (1 : ℝ≥0∞)) w ∂P (x : EReal) := by
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ F <;> by_cases hwA : θ w ∈ A <;> simp [Set.indicator, hw, hwA]
      _ = P (x : EReal) (θ ⁻¹' A ∩ F) := lintegral_indicator_one ((hθ hA).inter hFm)
  have hright : ∫⁻ w in F, ∫⁻ v, (A.indicator fun _ => (1 : ℝ≥0∞)) v ∂P (w.1 ((τ w).untopD 0)) ∂P (x : EReal)
      = ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) A ∂P (x : EReal) := by
    refine setLIntegral_congr_fun hFm fun w _ => ?_
    exact lintegral_indicator_one hA
  have hμA_lintegral : P (x : EReal) (θ ⁻¹' A ∩ F) =
      ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) A ∂P (x : EReal) := by
    rw [← hleft, hrestart, hright]
  -- on the event that the exit time is finite, the shifted path exits `[c, d]` as the original path does
  have hAeq : A =ᵐ[P (x : EReal)] (θ ⁻¹' A ∩ F) := by
    filter_upwards [hD.ae_eval_zero x] with w hw0
    have hxb : (b : EReal) ∈ Set.uIcc (w.1 0) (d : EReal) := by
      rw [hw0, Set.mem_uIcc]
      exact Or.inl ⟨EReal.coe_le_coe_iff.2 hx.2, EReal.coe_le_coe_iff.2 hbd⟩
    have hxa : (a : EReal) ∈ Set.uIcc (w.1 0) (c : EReal) := by
      rw [hw0, Set.mem_uIcc]
      exact Or.inr ⟨EReal.coe_le_coe_iff.2 hca, EReal.coe_le_coe_iff.2 hx.1⟩
    have hle_bd : firstHitTime (b : EReal) w.1 ≤ firstHitTime (d : EReal) w.1 :=
      HitEvents.cross w hxb
    have hle_ac : firstHitTime (a : EReal) w.1 ≤ firstHitTime (c : EReal) w.1 :=
      HitEvents.cross w hxa
    apply propext
    constructor
    · intro hAmem
      simp only [A, Set.mem_ofPred_eq] at hAmem
      have hd_fin : firstHitTime (d : EReal) w.1 < ⊤ := hAmem.trans_le le_top
      have hbd_fin : firstHitTime (b : EReal) w.1 < ⊤ := hle_bd.trans_lt hd_fin
      have hτfin : τ w ≠ ⊤ := by
        simp only [τ, firstHitTimePair]
        exact ne_top_of_le_ne_top (ne_top_of_lt hbd_fin) (min_le_right _ _)
      refine ⟨?_, hτfin⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτfin
      have hle_r_c : (r : WithTop ℝ≥0) ≤ firstHitTime (c : EReal) w.1 := by
        rw [hr]
        exact (min_le_left _ _).trans hle_ac
      have hle_r_d : (r : WithTop ℝ≥0) ≤ firstHitTime (d : EReal) w.1 := by
        rw [hr]
        exact (min_le_right _ _).trans hle_bd
      have hres_c := HitEvents.residual w (c : EReal) r hle_r_c
      have hres_d := HitEvents.residual w (d : EReal) r hle_r_d
      have hθeq : θ w = w.shift r := by
        simp only [θ]
        rw [← hr, WithTop.untopD_coe]
      have hlt' : firstHitTime (d : EReal) (w.shift r).1 < firstHitTime (c : EReal) (w.shift r).1 := by
        rw [hres_d, hres_c] at hAmem
        exact (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top)).1 hAmem
      change firstHitTime (d : EReal) (θ w).1 < firstHitTime (c : EReal) (θ w).1
      rw [hθeq]
      exact hlt'
    · rintro ⟨hwθA, hτfin⟩
      simp only [A, Set.mem_ofPred_eq, Set.mem_preimage] at hwθA
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτfin
      have hle_r_c : (r : WithTop ℝ≥0) ≤ firstHitTime (c : EReal) w.1 := by
        rw [hr]
        exact (min_le_left _ _).trans hle_ac
      have hle_r_d : (r : WithTop ℝ≥0) ≤ firstHitTime (d : EReal) w.1 := by
        rw [hr]
        exact (min_le_right _ _).trans hle_bd
      have hres_c := HitEvents.residual w (c : EReal) r hle_r_c
      have hres_d := HitEvents.residual w (d : EReal) r hle_r_d
      have hθeq : θ w = w.shift r := by
        simp only [θ]
        rw [← hr, WithTop.untopD_coe]
      have hlt' : firstHitTime (d : EReal) (w.shift r).1 < firstHitTime (c : EReal) (w.shift r).1 := by
        simpa [hθeq] using hwθA
      change firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1
      rw [hres_d, hres_c]
      exact (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top)).2 hlt'
  -- the exit time is finite almost surely, and the path exits through `a` or `b`
  have hunion : F = Ea ∪ Eb := by
    ext w
    constructor
    · intro hw
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
      have hmin : min (firstHitTime (a : EReal) w.1) (firstHitTime (b : EReal) w.1) = (r : WithTop ℝ≥0) := by
        simpa only [τ, firstHitTimePair] using hr.symm
      have ha_eq : ∀ (heq : firstHitTime (a : EReal) w.1 = firstHitTime (b : EReal) w.1), False := by
        intro heq
        have hra : firstHitTime (a : EReal) w.1 = (r : WithTop ℝ≥0) := by
          rw [← hmin, min_eq_left heq.le]
        have hrb : firstHitTime (b : EReal) w.1 = (r : WithTop ℝ≥0) := by
          rw [← hra, heq]
        have hwa : w.1 r = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) r).1 hra).1
        have hwb : w.1 r = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) r).1 hrb).1
        exact hab.ne (EReal.coe_injective (hwa.symm.trans hwb))
      rcases le_total (firstHitTime (a : EReal) w.1) (firstHitTime (b : EReal) w.1) with hle | hle
      · left
        refine lt_of_le_of_ne hle fun heq => ha_eq heq
      · right
        refine lt_of_le_of_ne hle fun heq => ha_eq heq.symm
    · rintro (hw | hw)
      · have hfin : firstHitTime (a : EReal) w.1 ≠ ⊤ := ne_top_of_lt (hw.trans_le le_top)
        show firstHitTimePair (a : EReal) (b : EReal) w.1 ≠ ⊤
        exact ne_top_of_le_ne_top hfin (min_le_left _ _)
      · have hfin : firstHitTime (b : EReal) w.1 ≠ ⊤ := ne_top_of_lt (hw.trans_le le_top)
        show firstHitTimePair (a : EReal) (b : EReal) w.1 ≠ ⊤
        exact ne_top_of_le_ne_top hfin (min_le_right _ _)
  have hdisj : Disjoint Ea Eb := by
    rw [Set.disjoint_left]
    intro w hwa hwb
    simp only [Ea, Eb, Set.mem_ofPred_eq] at hwa hwb
    exact lt_asymm hwa hwb
  -- at the exit time, the path is at `a` on `Ea` and at `b` on `Eb`
  have hval_a : ∀ w, w ∈ Ea → w.1 ((τ w).untopD 0) = (a : EReal) := by
    intro w hw
    simp only [Ea, Set.mem_ofPred_eq] at hw
    have hne : firstHitTime (a : EReal) w.1 ≠ ⊤ := ne_top_of_lt (hw.trans_le le_top)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    have hτw : τ w = (r : WithTop ℝ≥0) := by
      simp only [τ, firstHitTimePair]
      rw [hr]
      exact min_eq_left hw.le
    rw [hτw, WithTop.untopD_coe]
    exact ((firstHitTime_eq_coe_iff w.2 (a : EReal) r).1 hr.symm).1
  have hval_b : ∀ w, w ∈ Eb → w.1 ((τ w).untopD 0) = (b : EReal) := by
    intro w hw
    simp only [Eb, Set.mem_ofPred_eq] at hw
    have hne : firstHitTime (b : EReal) w.1 ≠ ⊤ := ne_top_of_lt (hw.trans_le le_top)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    have hτw : τ w = (r : WithTop ℝ≥0) := by
      simp only [τ, firstHitTimePair]
      rw [hr]
      exact min_eq_right hw.le
    rw [hτw, WithTop.untopD_coe]
    exact ((firstHitTime_eq_coe_iff w.2 (b : EReal) r).1 hr.symm).1
  have hFsplit : ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) A ∂P (x : EReal)
      = P (a : EReal) A * P (x : EReal) Ea + P (b : EReal) A * P (x : EReal) Eb := by
    rw [hunion, lintegral_union hEb hdisj]
    congr 1
    · rw [setLIntegral_congr_fun hEa (fun w hw => by rw [hval_a w hw]), setLIntegral_const]
    · rw [setLIntegral_congr_fun hEb (fun w hw => by rw [hval_b w hw]), setLIntegral_const]
  have hμA : P (x : EReal) A =
      P (a : EReal) A * P (x : EReal) Ea + P (b : EReal) A * P (x : EReal) Eb := by
    rw [measure_congr hAeq, hμA_lintegral, hFsplit]
  -- pass to real numbers
  have hEa_real : (P (x : EReal) Ea).toReal = 1 - crossProb P a b x := by
    have hadd := CrossingLaw.measureReal_firstHitTime_lt_add hP ha hb hab.ne (Set.Icc_subset_uIcc hx)
    have hEb_eq : (P (x : EReal)).real {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}
        = crossProb P a b x := rfl
    have hEa_eq : (P (x : EReal)).real {w | firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1}
        = ((P (x : EReal)) Ea).toReal := rfl
    rw [hEb_eq, hEa_eq] at hadd
    linarith
  have hEb_real : (P (x : EReal) Eb).toReal = crossProb P a b x := rfl
  have hreal := congrArg ENNReal.toReal hμA
  have hPa_fin : P (a : EReal) A ≠ ⊤ := measure_ne_top _ _
  have hpb_fin : P (b : EReal) A ≠ ⊤ := measure_ne_top _ _
  have hEa_fin : P (x : EReal) Ea ≠ ⊤ := measure_ne_top _ _
  have hEb_fin : P (x : EReal) Eb ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hPa_fin hEa_fin) (ENNReal.mul_ne_top hpb_fin hEb_fin),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  change (P (x : EReal) A).toReal = _
  have hpa_eq : (P (a : EReal) A).toReal = crossProb P c d a := rfl
  have hpb_eq : (P (b : EReal) A).toReal = crossProb P c d b := rfl
  rw [hreal, hEa_real, hEb_real, hpa_eq, hpb_eq]
  ring

/-- The crossing probability normalized at `u` and `v` on the interval `[a, b]`. -/
private noncomputable def scaleAux (P : Kernel EReal (ContinuousPath EReal)) (u v : ℝ) (a b x : ℝ) : ℝ :=
  (crossProb P a b x - crossProb P a b u) / (crossProb P a b v - crossProb P a b u)

/-- The candidate scale function: normalize the crossing probability on the hull of `x`, `u` and
`v`, and set it to zero outside `I`. -/
private noncomputable def scaleCandidate (P : Kernel EReal (ContinuousPath EReal)) (I : Set ℝ) (u v x : ℝ) : ℝ :=
  if x ∈ I then scaleAux P u v (min x u) (max x v) x else 0

/-- A minimum of two points of `I` belongs to `I`. -/
private lemma min_mem {x u : ℝ} (hx : x ∈ I) (hu : u ∈ I) : min x u ∈ I := by
  rcases le_total x u with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hu

/-- A maximum of two points of `I` belongs to `I`. -/
private lemma max_mem {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) : max x v ∈ I := by
  rcases le_total x v with h | h
  · rw [max_eq_right h]; exact hv
  · rw [max_eq_left h]; exact hx

/-- The normalized crossing probability does not depend on the interval containing the point and the
anchors. -/
private lemma scaleAux_interval_eq (hP : IsRegularDiffusion I P) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ I)
    (hax : a ≤ x) (hau : a ≤ u) (hxb : x ≤ b) (hvb : v ≤ b) :
    scaleAux P u v a b x = scaleAux P u v (min x u) (max x v) x := by
  have hL : min x u ∈ I := min_mem hx hu
  have hR : max x v ∈ I := max_mem hx hv
  have haL : a ≤ min x u := le_min hax hau
  have hRb : max x v ≤ b := max_le hxb hvb
  have huv' : u < v := huv
  have hLR : min x u < max x v :=
    (min_le_right x u).trans_lt (huv'.trans_le (le_max_right x v))
  have hx_in : x ∈ Set.Icc (min x u) (max x v) := ⟨min_le_left x u, le_max_left x v⟩
  have hu_in : u ∈ Set.Icc (min x u) (max x v) := ⟨min_le_right x u, huv.le.trans (le_max_right x v)⟩
  have hv_in : v ∈ Set.Icc (min x u) (max x v) := ⟨(min_le_right x u).trans huv.le, le_max_right x v⟩
  have hfx := crossProb_affine hP hL hR haL hLR hRb hx_in
  have hfu := crossProb_affine hP hL hR haL hLR hRb hu_in
  have hfv := crossProb_affine hP hL hR haL hLR hRb hv_in
  let β := crossProb P a b (max x v) - crossProb P a b (min x u)
  have hx0 : crossProb P a b x - crossProb P a b u =
      β * (crossProb P (min x u) (max x v) x - crossProb P (min x u) (max x v) u) := by
    dsimp only [β]
    linarith
  have hv0 : crossProb P a b v - crossProb P a b u =
      β * (crossProb P (min x u) (max x v) v - crossProb P (min x u) (max x v) u) := by
    dsimp only [β]
    linarith
  have hβ : β ≠ 0 := by
    have hL_in : min x u ∈ Set.Icc a b := ⟨haL, hLR.le.trans hRb⟩
    have hR_in : max x v ∈ Set.Icc a b := ⟨haL.trans hLR.le, hRb⟩
    have hlt := (crossProb_strictMonoOn hP ha hb) hL_in hR_in hLR
    exact ne_of_gt (sub_pos.2 hlt)
  unfold scaleAux
  rw [hx0, hv0, mul_div_mul_left _ _ hβ]

/-- The candidate scale function on an interval containing `x`, `u` and `v`. -/
private lemma scaleCandidate_eq_scaleAux (hP : IsRegularDiffusion I P) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ I)
    (hax : a ≤ x) (hau : a ≤ u) (hxb : x ≤ b) (hvb : v ≤ b) :
    scaleCandidate P I u v x = scaleAux P u v a b x := by
  rw [scaleCandidate, ite_eq_left hx]
  exact (scaleAux_interval_eq hP hu hv huv ha hb hx hax hau hxb hvb).symm

/-- The candidate scale function is strictly increasing on `I`. -/
private lemma strictMonoOn_scaleCandidate (hP : IsRegularDiffusion I P) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
    StrictMonoOn (scaleCandidate P I u v) I := by
  intro x hx y hy hxy
  let c := min x u
  let d := max y v
  have hcI : c ∈ I := min_mem hx hu
  have hdI : d ∈ I := max_mem hy hv
  have hcd : c < d := (min_le_left x u).trans_lt (hxy.trans_le (le_max_left y v))
  have hpx : scaleCandidate P I u v x = scaleAux P u v c d x :=
    scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI hx (min_le_left x u) (min_le_right x u)
      (hxy.le.trans (le_max_left y v)) (le_max_right y v)
  have hpy : scaleCandidate P I u v y = scaleAux P u v c d y :=
    scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI hy ((min_le_left x u).trans hxy.le) (min_le_right x u)
      (le_max_left y v) (le_max_right y v)
  let D := crossProb P c d v - crossProb P c d u
  have hDpos : 0 < D := by
    have hu_in : u ∈ Set.Icc c d := ⟨min_le_right x u, huv.le.trans (le_max_right y v)⟩
    have hv_in : v ∈ Set.Icc c d := ⟨(min_le_right x u).trans huv.le, le_max_right y v⟩
    exact sub_pos.2 ((crossProb_strictMonoOn hP hcI hdI) hu_in hv_in huv)
  have hFlt : crossProb P c d x < crossProb P c d y := by
    have hx_in : x ∈ Set.Icc c d := ⟨min_le_left x u, hxy.le.trans (le_max_left y v)⟩
    have hy_in : y ∈ Set.Icc c d := ⟨(min_le_left x u).trans hxy.le, le_max_left y v⟩
    exact (crossProb_strictMonoOn hP hcI hdI) hx_in hy_in hxy
  have hdiff : scaleCandidate P I u v y - scaleCandidate P I u v x =
      (crossProb P c d y - crossProb P c d x) / D := by
    rw [hpy, hpx]
    unfold scaleAux
    rw [← sub_div]
    congr 1
    ring
  have hpos : 0 < scaleCandidate P I u v y - scaleCandidate P I u v x := by
    rw [hdiff]
    exact div_pos (sub_pos.2 hFlt) hDpos
  exact sub_pos.1 hpos

/-- The candidate scale function is continuous on `I`. -/
private lemma continuousOn_scaleCandidate (hP : IsRegularDiffusion I P) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
    ContinuousOn (scaleCandidate P I u v) I := by
  refine ScaleCriterion.continuousOn_of_compact_subintervals fun a ha b hb _hab => ?_
  let c := min a u
  let d := max b v
  have hcI : c ∈ I := min_mem ha hu
  have hdI : d ∈ I := max_mem hb hv
  have hsub : Set.Icc a b ⊆ Set.Icc c d :=
    Set.Icc_subset_Icc (min_le_left a u) (le_max_left b v)
  have hcont : ContinuousOn (fun x => (crossProb P c d x - crossProb P c d u) /
      (crossProb P c d v - crossProb P c d u)) (Set.Icc c d) :=
    ((crossProb_continuousOn hP hcI hdI).sub continuousOn_const).div_const _
  refine (hcont.mono hsub).congr ?_
  intro x hx
  have hxI : x ∈ I := hP.ordConnected.out ha hb hx
  have hc_x : c ≤ x := (min_le_left a u).trans hx.1
  have hx_d : x ≤ d := hx.2.trans (le_max_left b v)
  exact scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI hxI hc_x (min_le_right a u) hx_d
    (le_max_right b v)

/-- The candidate scale function satisfies the affine hitting formula. -/
private lemma scaleCandidate_quotient (hP : IsRegularDiffusion I P) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    crossProb P a b x = (scaleCandidate P I u v x - scaleCandidate P I u v a) /
      (scaleCandidate P I u v b - scaleCandidate P I u v a) := by
  let c := min a u
  let d := max b v
  have hcI : c ∈ I := min_mem ha hu
  have hdI : d ∈ I := max_mem hb hv
  have hca : c ≤ a := min_le_left a u
  have hcu : c ≤ u := min_le_right a u
  have hbd : b ≤ d := le_max_left b v
  have hvd : v ≤ d := le_max_right b v
  have hxI : x ∈ I := hP.ordConnected.out ha hb hx
  have hpx : scaleCandidate P I u v x = scaleAux P u v c d x :=
    scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI hxI (hca.trans hx.1) hcu
      (hx.2.trans hbd) hvd
  have hpa : scaleCandidate P I u v a = scaleAux P u v c d a :=
    scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI ha hca hcu (hab.le.trans hbd) hvd
  have hpb : scaleCandidate P I u v b = scaleAux P u v c d b :=
    scaleCandidate_eq_scaleAux hP hu hv huv hcI hdI hb (hca.trans hab.le) hcu hbd hvd
  -- the affine identity between `[a, b]` and `[c, d]`
  have hfx := crossProb_affine hP ha hb hca hab hbd hx
  let B := crossProb P c d b - crossProb P c d a
  let D := crossProb P c d v - crossProb P c d u
  have hB : B ≠ 0 := by
    have ha_in : a ∈ Set.Icc c d := ⟨hca, hab.le.trans hbd⟩
    have hb_in : b ∈ Set.Icc c d := ⟨hca.trans hab.le, hbd⟩
    exact ne_of_gt (sub_pos.2 ((crossProb_strictMonoOn hP hcI hdI) ha_in hb_in hab))
  have hD : D ≠ 0 := by
    have hu_in : u ∈ Set.Icc c d := ⟨hcu, huv.le.trans hvd⟩
    have hv_in : v ∈ Set.Icc c d := ⟨hcu.trans huv.le, hvd⟩
    exact ne_of_gt (sub_pos.2 ((crossProb_strictMonoOn hP hcI hdI) hu_in hv_in huv))
  have hpx_sub : scaleCandidate P I u v x - scaleCandidate P I u v a = B * crossProb P a b x / D := by
    rw [hpx, hpa]
    unfold scaleAux
    rw [← sub_div]
    congr 1
    rw [hfx]
    dsimp only [B]
    ring
  have hpb_sub : scaleCandidate P I u v b - scaleCandidate P I u v a = B / D := by
    rw [hpb, hpa]
    unfold scaleAux
    rw [← sub_div]
    congr 1
    dsimp only [B]
    ring
  have hden : scaleCandidate P I u v b - scaleCandidate P I u v a ≠ 0 := by
    rw [hpb_sub]
    exact div_ne_zero hB hD
  rw [eq_div_iff hden, hpx_sub, hpb_sub]
  field_simp [hD]

/-- [kallenberg2021], Theorem 33.7 (i) (Feller, Dynkin): a regular diffusion has a scale function.
-/
theorem exists_isScaleFunction (hP : IsRegularDiffusion I P) : ∃ p : ℝ → ℝ, IsScaleFunction I P p := by
  obtain ⟨x0, hx0⟩ := hP.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
  let u := x0
  let v := x0 + ε / 2
  have hu : u ∈ I := interior_subset hx0
  have hv_ball : v ∈ Metric.ball x0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show v - x0 = ε / 2 by dsimp [v]; ring]
    rw [abs_of_pos (by linarith [hε])]
    linarith [hε]
  have hv : v ∈ I := interior_subset (hball hv_ball)
  have huv : u < v := by dsimp [u, v]; linarith [hε]
  refine ⟨scaleCandidate P I u v, ?_⟩
  have hmono : MonotoneOn (scaleCandidate P I u v) I :=
    (strictMonoOn_scaleCandidate hP hu hv huv).monotoneOn
  refine (isScaleFunction_iff_forall_measure_firstHitTime_lt hP hmono).2 ?_
  intro a ha b hb hab x hx
  exact scaleCandidate_quotient hP hu hv huv ha hb hab hx

end Kallenberg.Internal.OneDimensionalDiffusions
