/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Feller.MeanEscapeTime
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Consistent strict concavity

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace ExitChord

/-- A continuous path which does not start at a state has a strictly positive first hitting time of
this state. -/
private lemma firstHitTime_pos_of_ne (w : ContinuousPath EReal) {y : EReal} (hy : w.1 0 ≠ y) :
    0 < firstHitTime y w.1 := by
  rcases eq_or_ne (firstHitTime y w.1) 0 with h | h
  · exact absurd ((firstHitTime_eq_coe_iff w.2 y 0).1 h).1 hy
  · exact lt_of_le_of_ne zero_le (Ne.symm h)

/-- The map from extended nonnegative times to `[0, ∞]` is strictly positive on strictly positive
times. -/
private lemma timeToENNReal_pos {t : WithTop ℝ≥0} (ht : 0 < t) : 0 < timeToENNReal t := by
  obtain ⟨e, he⟩ := TimeValues.time_iso
  rw [← he t]
  have h0 : e 0 = 0 := by rw [he 0]; rfl
  rw [← h0, e.lt_iff_lt]
  exact ht

/-- The mean exit time from an interval with endpoints in `I` is finite at every point of the
interval. -/
private lemma meanExitTime_ne_top_of_mem_Icc (hP : IsRegularDiffusion I P) {a b x : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.Icc a b) :
    meanExitTime P a b x ≠ ∞ := by
  obtain ⟨C, hC⟩ := (exists_meanExitTime_le hP ha hb).1
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x hx)

/-- Restarting at the exit of a nested interval: the difference of the two mean exit times is the
chord of the outer mean exit time at the inner barriers. -/
private lemma meanExitTime_nested (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {A a b B x : ℝ} (hA : A ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hB : B ∈ I)
    (hAa : A ≤ a) (hab : a < b) (hbB : b ≤ B) (hx : x ∈ Set.Icc a b) :
    (meanExitTime P A B x).toReal - (meanExitTime P a b x).toReal =
      (x - a) / (b - a) * (meanExitTime P A B b).toReal +
        (b - x) / (b - a) * (meanExitTime P A B a).toReal := by
  have := hP.isMarkovKernel
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTimePair (a : EReal) (b : EReal) w.1
  let hit : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTimePair (A : EReal) (B : EReal) w.1
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    HitEvents.hit_pair (a : EReal) (b : EReal)
  have hg : Measurable fun v : ContinuousPath EReal => timeToENNReal (hit v) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit_pair (A : EReal) (B : EReal)).measurable' measurableSet_Ioi
  have hτmeas : Measurable fun w : ContinuousPath EReal => timeToENNReal (τ w) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t => hτ.measurable' measurableSet_Ioi
  have hτ_fin : ∀ᵐ w ∂P (x : EReal), τ w < ⊤ := (exists_meanExitTime_le hP ha hb).2 x hx
  have hτ_le_hit : ∀ᵐ w ∂P (x : EReal), τ w ≤ hit w := by
    filter_upwards [hP.ae_eval_zero (x : EReal)] with w hw
    dsimp only [τ, hit]
    have h1 : firstHitTime (a : EReal) w.1 ≤ firstHitTime (A : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw, Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 (hAa.trans hx.1))]
      exact ⟨EReal.coe_le_coe_iff.2 hAa, EReal.coe_le_coe_iff.2 hx.1⟩
    have h2 : firstHitTime (b : EReal) w.1 ≤ firstHitTime (B : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw, Set.uIcc_of_le (EReal.coe_le_coe_iff.2 (hx.2.trans hbB))]
      exact ⟨EReal.coe_le_coe_iff.2 hx.2, EReal.coe_le_coe_iff.2 hbB⟩
    exact min_le_min h1 h2
  have hres : ∀ᵐ w ∂P (x : EReal), hit w = τ w + hit (w.shift ((τ w).untopD 0)) := by
    filter_upwards [hτ_fin, hτ_le_hit] with w hfin hle
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    have hle' : (s : WithTop ℝ≥0) ≤ hit w := by
      rw [hs]
      exact hle
    have h := HitEvents.residual_pair w (A : EReal) (B : EReal) s hle'
    have hs' : (s : WithTop ℝ≥0) = firstHitTimePair (a : EReal) (b : EReal) w.1 := hs
    dsimp only [hit, τ]
    rw [← hs', WithTop.untopD_coe]
    exact h
  have hsplit : meanExitTime P A B x = meanExitTime P a b x +
      ∫⁻ w, timeToENNReal (hit (w.shift ((τ w).untopD 0))) ∂P (x : EReal) := by
    calc meanExitTime P A B x
        = ∫⁻ w, timeToENNReal (hit w) ∂P (x : EReal) := rfl
      _ = ∫⁻ w, timeToENNReal (τ w + hit (w.shift ((τ w).untopD 0))) ∂P (x : EReal) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hres] with w hw
            rw [hw]
      _ = ∫⁻ w, (timeToENNReal (τ w) + timeToENNReal (hit (w.shift ((τ w).untopD 0)))) ∂P (x : EReal) := by
            refine lintegral_congr_ae ?_
            filter_upwards [] with w
            rw [TimeValues.add]
      _ = meanExitTime P a b x + ∫⁻ w, timeToENNReal (hit (w.shift ((τ w).untopD 0))) ∂P (x : EReal) := by
            rw [lintegral_add_left hτmeas]
            rfl
  let F : Set (ContinuousPath EReal) := {w | τ w ≠ ⊤}
  have hFamb : MeasurableSet[hτ.ambientSpace] F :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
  have hFmeas : MeasurableSet F := hFamb.1
  have hF_ae : ∀ᵐ w ∂P (x : EReal), w ∈ F := hτ_fin.mono fun w hw => ne_of_lt hw
  have hFrestrict : (P (x : EReal)).restrict F = P (x : EReal) := Measure.restrict_eq_self_of_ae_mem hF_ae
  have hrestart := Restart.restart hP.toIsDiffusion (x : EReal) hτ hFamb (fun w hw => hw) hg
  have hshift_eq : ∫⁻ w, timeToENNReal (hit (w.shift ((τ w).untopD 0))) ∂P (x : EReal) =
      ∫⁻ w in F, timeToENNReal (hit (w.shift ((τ w).untopD 0))) ∂P (x : EReal) := by
    rw [hFrestrict]
  have hrestart'' : ∫⁻ w in F, ∫⁻ v, timeToENNReal (hit v) ∂P (w.1 ((τ w).untopD 0)) ∂P (x : EReal) =
      ∫⁻ w, ∫⁻ v, timeToENNReal (hit v) ∂P (w.1 ((τ w).untopD 0)) ∂P (x : EReal) := by
    rw [hFrestrict]
  let Eb : Set (ContinuousPath EReal) := {w | firstHitTime (b : EReal) w.1 < firstHitTime (a : EReal) w.1}
  have hEb : MeasurableSet Eb := CrossingLaw.measurableSet_firstHitTime_lt (a : EReal) (b : EReal)
  have hinner : ∀ᵐ w ∂P (x : EReal),
      ∫⁻ v, timeToENNReal (hit v) ∂P (w.1 ((τ w).untopD 0)) =
        Eb.indicator (fun _ => meanExitTime P A B b) w + Ebᶜ.indicator (fun _ => meanExitTime P A B a) w := by
    filter_upwards [hτ_fin] with w hfin
    have hint_a : ∫⁻ v, timeToENNReal (hit v) ∂P (a : EReal) = meanExitTime P A B a := rfl
    have hint_b : ∫⁻ v, timeToENNReal (hit v) ∂P (b : EReal) = meanExitTime P A B b := rfl
    by_cases hw : w ∈ Eb
    · have hle : firstHitTime (b : EReal) w.1 ≤ firstHitTime (a : EReal) w.1 := le_of_lt hw
      have hτ_eq : τ w = firstHitTime (b : EReal) w.1 := by
        simp only [τ, firstHitTimePair, min_eq_right hle]
      have hw1 : w.1 ((τ w).untopD 0) = (b : EReal) := by
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
        have hsb : (s : WithTop ℝ≥0) = firstHitTime (b : EReal) w.1 := hs.trans hτ_eq
        rw [← hs, WithTop.untopD_coe]
        exact ((firstHitTime_eq_coe_iff w.2 (b : EReal) s).1 hsb.symm).1
      rw [hw1, hint_b]
      simp [hw]
    · have hle : firstHitTime (a : EReal) w.1 ≤ firstHitTime (b : EReal) w.1 := le_of_not_gt hw
      have hτ_eq : τ w = firstHitTime (a : EReal) w.1 := by
        simp only [τ, firstHitTimePair, min_eq_left hle]
      have hw1 : w.1 ((τ w).untopD 0) = (a : EReal) := by
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
        have hsa : (s : WithTop ℝ≥0) = firstHitTime (a : EReal) w.1 := hs.trans hτ_eq
        rw [← hs, WithTop.untopD_coe]
        exact ((firstHitTime_eq_coe_iff w.2 (a : EReal) s).1 hsa.symm).1
      rw [hw1, hint_a]
      simp [hw]
  have hstep : ∫⁻ w, ∫⁻ v, timeToENNReal (hit v) ∂P (w.1 ((τ w).untopD 0)) ∂P (x : EReal) =
      meanExitTime P A B b * P (x : EReal) Eb + meanExitTime P A B a * P (x : EReal) Ebᶜ := by
    calc ∫⁻ w, ∫⁻ v, timeToENNReal (hit v) ∂P (w.1 ((τ w).untopD 0)) ∂P (x : EReal)
        = ∫⁻ w, (Eb.indicator (fun _ => meanExitTime P A B b) w +
            Ebᶜ.indicator (fun _ => meanExitTime P A B a) w) ∂P (x : EReal) :=
          lintegral_congr_ae hinner
      _ = ∫⁻ w, Eb.indicator (fun _ => meanExitTime P A B b) w ∂P (x : EReal) +
            ∫⁻ w, Ebᶜ.indicator (fun _ => meanExitTime P A B a) w ∂P (x : EReal) := by
          rw [lintegral_add_left (measurable_const.indicator hEb)]
      _ = meanExitTime P A B b * P (x : EReal) Eb + meanExitTime P A B a * P (x : EReal) Ebᶜ := by
          rw [lintegral_indicator_const hEb, lintegral_indicator_const hEb.compl]
  have hM_eq : meanExitTime P A B x = meanExitTime P a b x +
      (meanExitTime P A B b * P (x : EReal) Eb + meanExitTime P A B a * P (x : EReal) Ebᶜ) := by
    rw [hsplit, hshift_eq, hrestart, hrestart'', hstep]
  have hreal_Eb : (P (x : EReal) Eb).toReal = (x - a) / (b - a) := by
    have hscale := ScaleCriterion.measureReal_eq_of_isScaleFunction hP hs ha hb hab hx
    simpa [Eb, Measure.real] using hscale
  let Ec : Set (ContinuousPath EReal) := {w | firstHitTime (a : EReal) w.1 < firstHitTime (b : EReal) w.1}
  have hcompl_ae : Ebᶜ =ᵐ[P (x : EReal)] Ec := by
    filter_upwards [hτ_fin] with w hfin
    have hne : firstHitTime (a : EReal) w.1 ≠ firstHitTime (b : EReal) w.1 := by
      intro heq
      have hτ_eq : τ w = firstHitTime (a : EReal) w.1 := by
        simp only [τ, firstHitTimePair, heq, min_self]
      have hfin' : firstHitTime (a : EReal) w.1 < ⊤ := by
        rwa [← hτ_eq]
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin'.ne
      have hsa : w.1 s = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) s).1 hs.symm).1
      have hsb : w.1 s = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) s).1 (hs.trans heq).symm).1
      exact (EReal.coe_ne_coe_iff.2 (ne_of_lt hab)) (hsa.symm.trans hsb)
    refine propext ⟨fun hw => ?_, fun hw => ?_⟩
    · simp only [Eb, Ec, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw ⊢
      exact lt_of_le_of_ne (not_lt.1 hw) hne
    · simp only [Eb, Ec, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw ⊢
      exact not_lt.2 hw.le
  have hreal_Ebc : (P (x : EReal) Ebᶜ).toReal = (b - x) / (b - a) := by
    have h1 : (P (x : EReal) Ebᶜ).toReal = (P (x : EReal) Ec).toReal := by
      simpa [Measure.real] using measureReal_congr hcompl_ae
    have h3 : (P (x : EReal)).real Eb + (P (x : EReal)).real Ec = 1 :=
      CrossingLaw.measureReal_firstHitTime_lt_add hP ha hb (ne_of_lt hab) (Set.Icc_subset_uIcc hx)
    have h4 : (P (x : EReal)).real Eb = (x - a) / (b - a) := hreal_Eb
    have h5 : (P (x : EReal) Ec).toReal = (b - x) / (b - a) := by
      rw [h4] at h3
      have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 hab.ne'
      rw [Measure.real] at h3
      rw [eq_div_iff hba]
      have h3' : (x - a) / (b - a) + (P (x : EReal) Ec).toReal = 1 := h3
      have h3'' : (x - a) + (P (x : EReal) Ec).toReal * (b - a) = b - a := by
        have h := congrArg (fun t : ℝ => t * (b - a)) h3'
        field_simp [hba] at h
        linarith
      linarith
    rw [h1, h5]
  have hMx_fin : meanExitTime P A B x ≠ ∞ :=
    meanExitTime_ne_top_of_mem_Icc hP hA hB ⟨hAa.trans hx.1, hx.2.trans hbB⟩
  have hMab_fin : meanExitTime P a b x ≠ ∞ := meanExitTime_ne_top_of_mem_Icc hP ha hb hx
  have hMb_fin : meanExitTime P A B b ≠ ∞ :=
    meanExitTime_ne_top_of_mem_Icc hP hA hB ⟨hAa.trans hab.le, hbB⟩
  have hMa_fin : meanExitTime P A B a ≠ ∞ :=
    meanExitTime_ne_top_of_mem_Icc hP hA hB ⟨hAa, hab.le.trans hbB⟩
  have hμEb_fin : P (x : EReal) Eb ≠ ∞ := measure_ne_top _ Eb
  have hμEbc_fin : P (x : EReal) Ebᶜ ≠ ∞ := measure_ne_top _ Ebᶜ
  have hprod1_fin : meanExitTime P A B b * P (x : EReal) Eb ≠ ∞ :=
    ENNReal.mul_ne_top hMb_fin hμEb_fin
  have hprod2_fin : meanExitTime P A B a * P (x : EReal) Ebᶜ ≠ ∞ :=
    ENNReal.mul_ne_top hMa_fin hμEbc_fin
  have hsum_fin : meanExitTime P A B b * P (x : EReal) Eb +
      meanExitTime P A B a * P (x : EReal) Ebᶜ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hprod1_fin, hprod2_fin⟩
  have hreal_eq : (meanExitTime P A B x).toReal =
      (meanExitTime P a b x).toReal +
        (meanExitTime P A B b).toReal * (x - a) / (b - a) +
        (meanExitTime P A B a).toReal * (b - x) / (b - a) := by
    rw [hM_eq, ENNReal.toReal_add hMab_fin hsum_fin,
      ENNReal.toReal_add hprod1_fin hprod2_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
      hreal_Eb, hreal_Ebc]
    ring
  rw [hreal_eq]
  ring

/-- The linear interpolation at `u` and `v` of the values of `f`. -/
private noncomputable def chord (u v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (v - x) / (v - u) * f u + (x - u) / (v - u) * f v

/-- The chord is linear in the function. -/
private lemma chord_sub (u v : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    chord u v (fun t => f t - g t) x = chord u v f x - chord u v g x := by
  unfold chord
  ring

/-- The chord of an affine function is the function itself. -/
private lemma chord_affine {u v x α β : ℝ} (huv : u ≠ v) :
    chord u v (fun t => α * t + β) x = α * x + β := by
  unfold chord
  field_simp [sub_ne_zero.2 huv]
  ring

/-- The chord of a chord is the inner chord. -/
private lemma chord_chord {c d u v x : ℝ} (hcd : c ≠ d) (huv : u ≠ v) (f : ℝ → ℝ) :
    chord u v (fun t => chord c d f t) x = chord c d f x := by
  have h : (fun t => chord c d f t) =
      fun t => ((f d - f c) / (d - c)) * t + (d * f c - c * f d) / (d - c) := by
    funext t
    unfold chord
    field_simp [sub_ne_zero.2 hcd]
    ring
  rw [h, chord_affine huv]
  unfold chord
  field_simp [sub_ne_zero.2 hcd]
  ring

/-- The mean exit time from `[a, b]` normalized to have vanishing affine interpolation at the
anchors `u, v`. -/
private noncomputable def normMean (P : Kernel EReal (ContinuousPath EReal)) (u v a b x : ℝ) : ℝ :=
  (meanExitTime P a b x).toReal - chord u v (fun t => (meanExitTime P a b t).toReal) x

/-- The normalized mean exit time is invariant when the interval is enlarged, as long as the anchors
and the evaluation point stay inside the inner interval. -/
private lemma normMean_eq_of_nested (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {A a b B u v x : ℝ} (hA : A ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hB : B ∈ I)
    (hAa : A ≤ a) (hab : a < b) (hbB : b ≤ B)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v)
    (hx : x ∈ Set.Icc a b) :
    normMean P u v A B x = normMean P u v a b x := by
  have hdiff : ∀ t ∈ Set.Icc a b,
      (meanExitTime P A B t).toReal - (meanExitTime P a b t).toReal =
        chord a b (fun s => (meanExitTime P A B s).toReal) t := by
    intro t ht
    have h := meanExitTime_nested hP hs hA ha hb hB hAa hab hbB ht
    unfold chord
    linarith
  have hFu := hdiff u hu
  have hFv := hdiff v hv
  have hFx := hdiff x hx
  have hch : chord u v (fun t => (meanExitTime P A B t).toReal - (meanExitTime P a b t).toReal) x =
      chord u v (fun t => chord a b (fun s => (meanExitTime P A B s).toReal) t) x := by
    simp only [chord]
    rw [hFu, hFv]
    simp only [chord]
  have hch2 : chord u v (fun t => chord a b (fun s => (meanExitTime P A B s).toReal) t) x =
      chord a b (fun s => (meanExitTime P A B s).toReal) x :=
    chord_chord (ne_of_lt hab) (ne_of_lt huv) _
  have hsub : chord u v (fun t => (meanExitTime P A B t).toReal) x -
      chord u v (fun t => (meanExitTime P a b t).toReal) x =
      chord u v (fun t => (meanExitTime P A B t).toReal - (meanExitTime P a b t).toReal) x :=
    (chord_sub u v (fun t => (meanExitTime P A B t).toReal)
      (fun t => (meanExitTime P a b t).toReal) x).symm
  unfold normMean
  linarith

/-- There are two distinct anchors in the interior of `I`. -/
private lemma exists_anchors (hP : IsRegularDiffusion I P) :
    ∃ u v : ℝ, u ∈ I ∧ v ∈ I ∧ u < v := by
  obtain ⟨x₀, hx₀⟩ := hP.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  refine ⟨x₀ - ε / 2, x₀ + ε / 2, interior_subset (hball ?_), interior_subset (hball ?_), by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have h : x₀ - ε / 2 - x₀ = -(ε / 2) := by ring
    rw [h, abs_neg, abs_of_pos (by positivity)]
    linarith
  · rw [Metric.mem_ball, Real.dist_eq]
    have h : x₀ + ε / 2 - x₀ = ε / 2 := by ring
    rw [h, abs_of_pos (by positivity)]
    linarith

/-- The candidate function `h`: on `I`, it is the normalized mean exit time of the smallest interval
containing the point and the two anchors; it is zero outside `I`. -/
private noncomputable def h (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (u v : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ I then normMean P u v (min x u) (max x v) x else 0

/-- On an interval containing the anchors `u, v` and a point `x`, the function `h` is the normalized
mean exit time of this interval at `x`. -/
private lemma h_eq_normMean (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (huab : u ∈ Set.Icc a b) (hvab : v ∈ Set.Icc a b) (hxab : x ∈ Set.Icc a b) :
    h I P u v x = normMean P u v a b x := by
  have hxI : x ∈ I := hP.toIsDiffusion.ordConnected.out ha hb hxab
  dsimp only [h]
  rw [ite_eq_left hxI]
  have hmin_mem : min x u ∈ I := by
    rcases le_total x u with hxu | hux
    · rwa [min_eq_left hxu]
    · rwa [min_eq_right hux]
  have hmax_mem : max x v ∈ I := by
    rcases le_total x v with hxv | hvx
    · rwa [max_eq_right hxv]
    · rwa [max_eq_left hvx]
  have hlt : min x u < max x v :=
    lt_of_le_of_lt (min_le_right x u) (lt_of_lt_of_le huv (le_max_right x v))
  have hle1 : a ≤ min x u := le_min hxab.1 huab.1
  have hle2 : max x v ≤ b := max_le hxab.2 hvab.2
  have hu' : u ∈ Set.Icc (min x u) (max x v) :=
    ⟨min_le_right x u, (le_of_lt huv).trans (le_max_right x v)⟩
  have hv' : v ∈ Set.Icc (min x u) (max x v) :=
    ⟨(min_le_right x u).trans (le_of_lt huv), le_max_right x v⟩
  have hx' : x ∈ Set.Icc (min x u) (max x v) :=
    ⟨min_le_left x u, le_max_left x v⟩
  exact (normMean_eq_of_nested hP hs ha hmin_mem hmax_mem hb hle1 hlt hle2 hu' hv' huv hx').symm

/-- The chord identity for `h` on any interval `[a, b]` with endpoints in `I`. -/
private lemma h_chord (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    h I P u v x - chord a b (h I P u v) x = (meanExitTime P a b x).toReal := by
  let A : ℝ := min a u
  let B : ℝ := max b v
  have hA : A ∈ I := by
    dsimp only [A]
    rcases le_total a u with hau | hua
    · rwa [min_eq_left hau]
    · rwa [min_eq_right hua]
  have hB : B ∈ I := by
    dsimp only [B]
    rcases le_total b v with hbv | hvb
    · rwa [max_eq_right hbv]
    · rwa [max_eq_left hvb]
  have hAa : A ≤ a := min_le_left a u
  have hbB : b ≤ B := le_max_left b v
  have hAB : A < B := lt_of_le_of_lt (min_le_right a u) (lt_of_lt_of_le huv (le_max_right b v))
  have huAB : u ∈ Set.Icc A B := ⟨min_le_right a u, (le_of_lt huv).trans (le_max_right b v)⟩
  have hvAB : v ∈ Set.Icc A B := ⟨(min_le_right a u).trans (le_of_lt huv), le_max_right b v⟩
  have habAB : a ∈ Set.Icc A B := ⟨hAa, (le_of_lt hab).trans hbB⟩
  have hbbAB : b ∈ Set.Icc A B := ⟨hAa.trans (le_of_lt hab), hbB⟩
  have hxAB : x ∈ Set.Icc A B := ⟨hAa.trans hx.1, hx.2.trans hbB⟩
  have hha : h I P u v a = normMean P u v A B a :=
    h_eq_normMean hP hs hu hv huv hA hB huAB hvAB habAB
  have hhb : h I P u v b = normMean P u v A B b :=
    h_eq_normMean hP hs hu hv huv hA hB huAB hvAB hbbAB
  have hhx : h I P u v x = normMean P u v A B x :=
    h_eq_normMean hP hs hu hv huv hA hB huAB hvAB hxAB
  let F : ℝ → ℝ := fun t => (meanExitTime P A B t).toReal
  let G : ℝ → ℝ := fun t => (meanExitTime P a b t).toReal
  have hFchord : ∀ t ∈ Set.Icc a b, F t - G t = chord a b F t := by
    intro t ht
    have h := meanExitTime_nested hP hs hA ha hb hB hAa hab hbB ht
    dsimp only [F, G]
    unfold chord
    linarith
  have hchord_h : chord a b (h I P u v) x = chord a b (normMean P u v A B) x := by
    unfold chord
    rw [hha, hhb]
  have hnorm_eq : normMean P u v A B = fun t => F t - chord u v F t := by
    funext t
    rfl
  have hchord_norm : chord a b (normMean P u v A B) x =
      chord a b F x - chord u v F x := by
    rw [hnorm_eq, chord_sub, chord_chord (ne_of_lt huv) (ne_of_lt hab) F]
  rw [hhx, hchord_h, hchord_norm]
  change (F x - chord u v F x) - (chord a b F x - chord u v F x) = G x
  have hx_ab := hFchord x hx
  linarith

/-- Strict concavity for ordered points: the mean exit time between the points is strictly positive.
-/
private lemma strictConcaveOn_h_aux (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {x y a b : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * h I P u v x + b * h I P u v y < h I P u v (a * x + b * y) := by
  have := hP.isMarkovKernel
  let z : ℝ := a * x + b * y
  have hz : z = a * x + b * y := rfl
  have hconv : Convex ℝ I := hP.toIsDiffusion.ordConnected.convex
  have hzI : z ∈ I := hconv hx hy ha.le hb.le hab
  have hxz : x < z := by
    have h : z - x = b * (y - x) := by
      rw [hz]
      have hab' : a = 1 - b := by linarith
      rw [hab']
      ring
    have hpos : 0 < b * (y - x) := mul_pos hb (sub_pos.2 hxy)
    linarith
  have hzy : z < y := by
    have h : y - z = a * (y - x) := by
      rw [hz]
      have hba' : b = 1 - a := by linarith
      rw [hba']
      ring
    have hpos : 0 < a * (y - x) := mul_pos ha (sub_pos.2 hxy)
    linarith
  have hz_mem : z ∈ Set.Icc x y := ⟨hxz.le, hzy.le⟩
  have hchord := h_chord hP hs hu hv huv hx hy hxy hz_mem
  have hmean_pos : 0 < (meanExitTime P x y z).toReal := by
    have hne0 : meanExitTime P x y z ≠ 0 := by
      intro hzero
      have hmeas : Measurable fun w : ContinuousPath EReal =>
          timeToENNReal (firstHitTimePair (x : EReal) (y : EReal) w.1) :=
        Internal.Feller.measurable_timeToENNReal_comp fun t =>
          (HitEvents.hit_pair (x : EReal) (y : EReal)).measurable' measurableSet_Ioi
      have hae : (fun w : ContinuousPath EReal =>
          timeToENNReal (firstHitTimePair (x : EReal) (y : EReal) w.1)) =ᵐ[P (z : EReal)] 0 :=
        (lintegral_eq_zero_iff hmeas).1 hzero
      have hpos_ae : ∀ᵐ w ∂P (z : EReal),
          0 < timeToENNReal (firstHitTimePair (x : EReal) (y : EReal) w.1) := by
        filter_upwards [hP.ae_eval_zero (z : EReal)] with w hw
        have hxne : w.1 0 ≠ (x : EReal) := by
          rw [hw]
          exact EReal.coe_ne_coe_iff.2 (ne_of_gt hxz)
        have hyne : w.1 0 ≠ (y : EReal) := by
          rw [hw]
          exact EReal.coe_ne_coe_iff.2 (ne_of_lt hzy)
        exact timeToENNReal_pos (lt_min (firstHitTime_pos_of_ne w hxne) (firstHitTime_pos_of_ne w hyne))
      have hfalse : ∀ᵐ w ∂P (z : EReal), False := by
        filter_upwards [hae, hpos_ae] with w hw hwpos
        rw [hw] at hwpos
        exact lt_irrefl 0 hwpos
      have hzero_univ : P (z : EReal) Set.univ = 0 := by
        have h := ae_iff.mp hfalse
        simp only [not_false_eq_true, Set.ofPred_true] at h
        exact h
      rw [measure_univ] at hzero_univ
      exact one_ne_zero hzero_univ
    have hnetop : meanExitTime P x y z ≠ ∞ :=
      meanExitTime_ne_top_of_mem_Icc hP hx hy hz_mem
    exact ENNReal.toReal_pos hne0 hnetop
  have hcoef1 : (z - x) / (y - x) = b := by
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
    rw [div_eq_iff hyx, hz]
    have hab' : a = 1 - b := by linarith
    rw [hab']
    ring
  have hcoef2 : (y - z) / (y - x) = a := by
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
    rw [div_eq_iff hyx, hz]
    have hba' : b = 1 - a := by linarith
    rw [hba']
    ring
  have hchord' : (meanExitTime P x y z).toReal =
      h I P u v z - (z - x) / (y - x) * h I P u v y - (y - z) / (y - x) * h I P u v x := by
    rw [← hchord]
    unfold chord
    ring
  rw [hcoef1, hcoef2] at hchord'
  change a * h I P u v x + b * h I P u v y < h I P u v z
  linarith

/-- Strict concavity of `h` on `I`. -/
private lemma strictConcaveOn_h (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
    StrictConcaveOn ℝ I (h I P u v) := by
  refine ⟨hP.toIsDiffusion.ordConnected.convex, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change a * h I P u v x + b * h I P u v y < h I P u v (a * x + b * y)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact strictConcaveOn_h_aux hP hs hu hv huv hx hy hlt ha hb hab
  · have h := strictConcaveOn_h_aux hP hs hu hv huv hy hx hgt hb ha (by linarith)
    rw [add_comm] at h
    simpa only [add_comm] using h

end ExitChord

/-- [kallenberg2021], Lemma 33.11. For a regular diffusion on a natural scale in `I`, there is a
function `h`, strictly concave on `I`, such that
`E_x τ_{a,b} = h(x) - (x - a) / (b - a) h(b) - (b - x) / (b - a) h(a)` for all `a < b` in `I` and
`x ∈ [a, b]`. Endpoints that belong to `I` can be used in the formula. The left-hand side is finite
by `exists_meanExitTime_le`. -/
theorem exists_strictConcaveOn_meanExitTime_eq (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    ∃ h : ℝ → ℝ, StrictConcaveOn ℝ I h ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ x ∈ Set.Icc a b,
      (meanExitTime P a b x).toReal = h x - (x - a) / (b - a) * h b - (b - x) / (b - a) * h a := by
  obtain ⟨u, v, hu, hv, huv⟩ := ExitChord.exists_anchors hP
  refine ⟨ExitChord.h I P u v, ExitChord.strictConcaveOn_h hP hs hu hv huv, ?_⟩
  intro a ha b hb hab x hx
  have h := ExitChord.h_chord hP hs hu hv huv ha hb hab hx
  rw [← h]
  unfold ExitChord.chord
  ring

end Kallenberg.Internal.OneDimensionalDiffusions
