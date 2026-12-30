/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceTail
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Conditioning.ProjectiveLimits
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Compatible successive descents

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`.

Along a sequence of interior points that approaches an entrance boundary, the laws of the diffusion
are coupled so that each path is the next one, shifted to its first hit of the lower level; the
total time of these descents is almost surely finite. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {e : EReal}

namespace DescentChain

/-- The path shifted to its first hit of the state `c`; the path itself if there is no hit. -/
private noncomputable def descend (c : EReal) (w : ContinuousPath EReal) : ContinuousPath EReal :=
  w.shift ((firstHitTime c w.1).untopD 0)

private lemma measurable_descend (c : EReal) : Measurable (descend c) :=
  TimeValues.shift.comp (((HitEvents.hit c).measurable'.untopD 0).prodMk measurable_id)

private lemma measurable_hit (c : EReal) : Measurable fun w : ContinuousPath EReal ↦ timeToENNReal (firstHitTime c w.1) :=
  Internal.Feller.measurable_timeToENNReal_comp fun _ ↦ (HitEvents.hit c).measurable' measurableSet_Ioi

/-- A path that starts at `c` hits it at the time `0`. -/
private lemma firstHitTime_of_eval_zero {c : EReal} {w : ContinuousPath EReal} (h : w.1 0 = c) :
    firstHitTime c w.1 = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
  (firstHitTime_eq_coe_iff w.2 c 0).2 ⟨h, fun _ hs ↦ absurd hs not_lt_zero⟩

/-- A path that starts at `c` is not changed by the descent to `c`. -/
private lemma descend_of_eval_zero {c : EReal} {w : ContinuousPath EReal} (h : w.1 0 = c) : descend c w = w := by
  rw [descend, firstHitTime_of_eval_zero h, WithTop.untopD_coe]
  exact Subtype.ext (funext fun u ↦ congrArg w.1 (add_zero u))

/-- The hitting time of a farther level is the sum of that of a nearer one and of the remaining
time. -/
private lemma hit_add {b c : EReal} {w : ContinuousPath EReal} (hb : b ∈ Set.uIcc (w.1 0) c) (hf : firstHitTime b w.1 ≠ ⊤) :
    firstHitTime c w.1 = firstHitTime b w.1 + firstHitTime c (descend b w).1 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hf
  have h := HitEvents.residual w c s (hs.le.trans (HitEvents.cross w hb))
  rw [descend, ← hs, WithTop.untopD_coe]
  exact h

/-- The descent to a farther level goes through a nearer one. -/
private lemma descend_descend {b c : EReal} {w : ContinuousPath EReal} (hb : b ∈ Set.uIcc (w.1 0) c)
    (hc : firstHitTime c w.1 ≠ ⊤) : descend c (descend b w) = descend c w := by
  have hf : firstHitTime b w.1 ≠ ⊤ := ne_top_of_le_ne_top hc (HitEvents.cross w hb)
  have h := hit_add hb hf
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hf
  have hc' : firstHitTime c (descend b w).1 ≠ ⊤ := by
    intro h'
    rw [h', WithTop.add_top] at h
    exact hc h
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hc'
  rw [← hs, ← ht, ← WithTop.coe_add] at h
  have h1 : descend c (descend b w) = (descend b w).shift t := by
    conv_lhs => rw [descend, ← ht, WithTop.untopD_coe]
  have h2 : descend b w = w.shift s := by rw [descend, ← hs, WithTop.untopD_coe]
  have h3 : descend c w = w.shift (s + t) := by rw [descend, h, WithTop.untopD_coe]
  rw [h1, h2, h3]
  refine Subtype.ext (funext fun u ↦ congrArg w.1 ?_)
  rw [add_assoc, add_comm t s]

/-- If the state `b` is almost surely reached from `x`, the path shifted to its first hit of `b` has
the law started at `b`. -/
private lemma map_descend (hp : IsDiffusion I P) {x b : EReal} (hf : ∀ᵐ w ∂P x, firstHitTime b w.1 ≠ ⊤) :
    (P x).map (descend b) = P b := by
  have := hp.isMarkovKernel
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hF : MeasurableSet[(HitEvents.hit b).ambientSpace] {w : ContinuousPath EReal | firstHitTime b w.1 ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace (HitEvents.hit b) (measurableSet_singleton ⊤).compl
  have hr : (P x).restrict {w : ContinuousPath EReal | firstHitTime b w.1 ≠ ⊤} = P x :=
    Measure.restrict_eq_self_of_ae_mem hf
  have h := Restart.restart hp x (HitEvents.hit b) hF (fun _ hw ↦ hw) hg
  rw [hr] at h
  rw [lintegral_map hg (measurable_descend b)]
  refine h.trans ?_
  have h2 : ∀ᵐ w ∂P x, ∫⁻ v, g v ∂P (w.1 ((firstHitTime b w.1).untopD 0)) = ∫⁻ v, g v ∂P b := by
    filter_upwards [hf] with w hw
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hw
    rw [← hs, WithTop.untopD_coe, ((firstHitTime_eq_coe_iff w.2 b s).1 hs.symm).1]
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

/-- A sequence of interior points that approaches an endpoint of the interval strictly and in order.
-/
private lemma exists_seq (hI : I.OrdConnected) (hne : (interior I).Nonempty) (he : e ∈ intervalEndpoints I) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ interior I) ∧ Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 e) ∧
      (∀ i j, i < j → (a j : EReal) ∈ Set.uIoo (a i : EReal) e) ∧
      ∀ i N M, i ≤ N → N ≤ M → (a N : EReal) ∈ Set.uIcc (a M : EReal) (a i) := by
  obtain ⟨l, r, hlr, -, himg, -, hends⟩ := IntervalEnds.ends hI hne
  rw [hends] at he
  rcases he with rfl | he
  · obtain ⟨u, hu, hmem, hlim⟩ := exists_seq_strictAnti_tendsto' hlr
    have h : ∀ n, ∃ x ∈ interior I, (x : EReal) = u n := fun n ↦ by
      have h := hmem n
      rwa [← himg] at h
    choose a ha hau using h
    refine ⟨a, ha, by simpa only [hau] using hlim, fun i j hij ↦ ?_, fun i N M h1 h2 ↦ ?_⟩
    · rw [hau, hau, Set.uIoo_of_ge (hmem i).1.le]
      exact ⟨(hmem j).1, hu hij⟩
    · rw [hau, hau, hau]
      exact Set.mem_uIcc.2 (Or.inl ⟨hu.antitone h2, hu.antitone h1⟩)
  · obtain rfl : e = r := he
    obtain ⟨u, hu, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hlr
    have h : ∀ n, ∃ x ∈ interior I, (x : EReal) = u n := fun n ↦ by
      have h := hmem n
      rwa [← himg] at h
    choose a ha hau using h
    refine ⟨a, ha, by simpa only [hau] using hlim, fun i j hij ↦ ?_, fun i N M h1 h2 ↦ ?_⟩
    · rw [hau, hau, Set.uIoo_of_le (hmem i).2.le]
      exact ⟨hu hij, (hmem j).2⟩
    · rw [hau, hau, hau]
      exact Set.mem_uIcc.2 (Or.inr ⟨hu.monotone h1, hu.monotone h2⟩)

/-- For an entrance boundary `e` of a regular diffusion there are interior points `a n`, each
strictly between the previous one and `e`, with limit `e`, and a coupling `R` of the laws started at
these points: almost surely the path of index `n` is the path of index `n + 1` shifted to its first
hit of `a n`, which is finite, and the sum of these hitting times is finite. -/
theorem chain (hp : IsRegularDiffusion I P) (he : IsEntranceBoundary I P e) :
    ∃ (a : ℕ → ℝ) (R : Measure (ℕ → ContinuousPath EReal)),
      (∀ n, a n ∈ interior I ∧ (a (n + 1) : EReal) ∈ Set.uIoo (a n : EReal) e) ∧
      Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 e) ∧ IsProbabilityMeasure R ∧
      (∀ n, R.map (fun w ↦ w n) = P (a n : EReal)) ∧
      ∀ᵐ w ∂R, (∀ n, let d := firstHitTime (a n : EReal) (w (n + 1)).1; d ≠ ⊤ ∧ w n = (w (n + 1)).shift (d.untopD 0)) ∧
        (∑' n, timeToENNReal (firstHitTime (a n : EReal) (w (n + 1)).1)) < ∞ := by
  have := hp.isMarkovKernel
  have hstd : StandardBorelSpace (ContinuousPath EReal) := (standardBorelSpace_continuousPath_and_cadlagPath (S := EReal)).1
  obtain ⟨a, ha, hlim, hstep, hord⟩ := exists_seq hp.ordConnected hp.nonempty_interior he.mem_intervalEndpoints
  -- every lower level is reached almost surely
  have hfin : ∀ i M, i ≤ M → ∀ᵐ w ∂P (a M : EReal), firstHitTime (a i : EReal) w.1 ≠ ⊤ := by
    intro i M hiM
    rcases hiM.eq_or_lt with rfl | hlt
    · filter_upwards [hp.ae_eval_zero (a i : EReal)] with w hw
      rw [firstHitTime_of_eval_zero hw]
      exact WithTop.coe_ne_top
    · filter_upwards [(ae_firstHitTime_lt_top_of_isEntranceBoundary hp he (ha i)).1 (a M) (ha M) (hstep i M hlt)] with w hw
      exact hw.ne
  have hmeasF : ∀ J : Finset ℕ, Measurable fun (w : ContinuousPath EReal) (i : J) ↦ descend (a i : EReal) w :=
    fun J ↦ measurable_pi_iff.2 fun i ↦ measurable_descend _
  -- the joint law of the descents does not depend on the starting level
  have hindep : ∀ (J : Finset ℕ) (N M : ℕ), (∀ i ∈ J, i ≤ N) → N ≤ M →
      (P (a M : EReal)).map (fun w (i : J) ↦ descend (a i : EReal) w) =
        (P (a N : EReal)).map (fun w (i : J) ↦ descend (a i : EReal) w) := by
    intro J N M hJ hNM
    rw [← map_descend hp.toIsDiffusion (hfin N M hNM), Measure.map_map (hmeasF J) (measurable_descend _)]
    refine Measure.map_congr ?_
    have hall : ∀ᵐ w ∂P (a M : EReal), ∀ i : J, firstHitTime (a i : EReal) w.1 ≠ ⊤ :=
      ae_all_iff.2 fun i ↦ hfin i M ((hJ i i.2).trans hNM)
    filter_upwards [hp.ae_eval_zero (a M : EReal), hall] with w hw0 hw
    funext i
    refine (descend_descend ?_ (hw i)).symm
    rw [hw0]
    exact hord i N M (hJ i i.2) hNM
  let μ : (J : Finset ℕ) → Measure (J → ContinuousPath EReal) := fun J ↦
    (P (a (J.sup id) : EReal)).map (fun w (i : J) ↦ descend (a i : EReal) w)
  have hle : ∀ (J : Finset ℕ), ∀ i ∈ J, i ≤ J.sup id := fun J i hi ↦ Finset.le_sup (f := id) hi
  have hμp : ∀ J, IsProbabilityMeasure (μ J) := fun J ↦
    (Measure.isProbabilityMeasure_map_iff (hmeasF J).aemeasurable).2 inferInstance
  have hμ : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ContinuousPath EReal) μ := by
    intro K J hJK
    have hl : (μ K).map (Finset.restrict₂ (π := fun _ : ℕ ↦ ContinuousPath EReal) hJK) =
        (P (a (K.sup id) : EReal)).map (fun w (i : J) ↦ descend (a i : EReal) w) :=
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ ContinuousPath EReal) hJK) (hmeasF K)
    exact (hl.trans (hindep J (J.sup id) (K.sup id) (hle J) (Finset.sup_mono hJK))).symm
  obtain ⟨R, hR, hproj⟩ := exists_isProjectiveLimit (X := fun _ : ℕ ↦ ContinuousPath EReal) μ hμ
  -- the joint law of two successive paths
  have hpair : ∀ n, R.map (fun w ↦ (w n, w (n + 1))) = (P (a (n + 1) : EReal)).map (fun w ↦ (descend (a n : EReal) w, w)) := by
    intro n
    let J : Finset ℕ := {n, n + 1}
    have h0 : n ∈ J := by simp [J]
    have h1 : n + 1 ∈ J := by simp [J]
    have hJ : ∀ i ∈ J, i ≤ n + 1 := by
      intro i hi
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hi
      lia
    have hsup : J.sup id ≤ n + 1 := Finset.sup_le hJ
    have hg : Measurable fun v : J → ContinuousPath EReal ↦ (v ⟨n, h0⟩, v ⟨n + 1, h1⟩) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hl : (R.map J.restrict).map (fun v : J → ContinuousPath EReal ↦ (v ⟨n, h0⟩, v ⟨n + 1, h1⟩)) =
        R.map (fun w ↦ (w n, w (n + 1))) := Measure.map_map hg (Finset.measurable_restrict J)
    rw [← hl, hproj J]
    change ((P (a (J.sup id) : EReal)).map _).map _ = _
    rw [← hindep J (J.sup id) (n + 1) (hle J) hsup, Measure.map_map hg (hmeasF J)]
    refine Measure.map_congr ?_
    filter_upwards [hp.ae_eval_zero (a (n + 1) : EReal)] with w hw
    exact Prod.ext rfl (descend_of_eval_zero hw)
  have hev : ∀ n, Measurable fun w : ℕ → ContinuousPath EReal ↦ w n := fun n ↦ measurable_pi_apply n
  have hdm : ∀ n, Measurable fun w : ContinuousPath EReal ↦ (descend (a n : EReal) w, w) := fun n ↦
    (measurable_descend _).prodMk measurable_id
  have hth : ∀ n, Measurable fun w : ℕ → ContinuousPath EReal ↦ timeToENNReal (firstHitTime (a n : EReal) (w (n + 1)).1) :=
    fun n ↦ (measurable_hit _).comp (hev (n + 1))
  have hmarg1 : ∀ n, R.map (fun w ↦ w (n + 1)) = P (a (n + 1) : EReal) := by
    intro n
    have h := congrArg (Measure.map Prod.snd) (hpair n)
    rw [Measure.map_map measurable_snd ((hev n).prodMk (hev (n + 1))), Measure.map_map measurable_snd (hdm n)] at h
    exact h.trans Measure.map_id
  have hmarg : ∀ n, R.map (fun w ↦ w n) = P (a n : EReal) := by
    intro n
    have h := congrArg (Measure.map Prod.fst) (hpair n)
    rw [Measure.map_map measurable_fst ((hev n).prodMk (hev (n + 1))), Measure.map_map measurable_fst (hdm n)] at h
    exact h.trans (map_descend hp.toIsDiffusion (hfin n (n + 1) n.le_succ))
  -- the consecutive identities
  have hgraph : ∀ n, ∀ᵐ w ∂R, firstHitTime (a n : EReal) (w (n + 1)).1 ≠ ⊤ ∧ w n = descend (a n : EReal) (w (n + 1)) := by
    intro n
    have hS : MeasurableSet {q : ContinuousPath EReal × ContinuousPath EReal |
        firstHitTime (a n : EReal) q.2.1 ≠ ⊤ ∧ q.1 = descend (a n : EReal) q.2} :=
      (((HitEvents.hit (a n : EReal)).measurable'.comp measurable_snd) (measurableSet_singleton ⊤).compl).inter
        (measurableSet_eq_fun measurable_fst ((measurable_descend _).comp measurable_snd))
    refine (ae_map_iff ((hev n).prodMk (hev (n + 1))).aemeasurable hS).1 ?_
    rw [hpair n]
    refine (ae_map_iff (hdm n).aemeasurable hS).2 ?_
    filter_upwards [hfin n (n + 1) n.le_succ] with w hw
    exact ⟨hw, rfl⟩
  -- the mean descent times telescope
  have hsum : ∀ n, ∑ k ∈ Finset.range n, ∫⁻ w, timeToENNReal (firstHitTime (a k : EReal) w.1) ∂P (a (k + 1) : EReal) ≤
      ∫⁻ w, timeToENNReal (firstHitTime (a 0 : EReal) w.1) ∂P (a n : EReal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : ∀ᵐ w ∂P (a (n + 1) : EReal), timeToENNReal (firstHitTime (a 0 : EReal) w.1) =
          timeToENNReal (firstHitTime (a 0 : EReal) (descend (a n : EReal) w).1) +
            timeToENNReal (firstHitTime (a n : EReal) w.1) := by
        filter_upwards [hp.ae_eval_zero (a (n + 1) : EReal), hfin n (n + 1) n.le_succ] with w hw0 hw
        rw [hit_add (by rw [hw0]; exact hord 0 n (n + 1) n.zero_le n.le_succ) hw, TimeValues.add, add_comm]
      rw [lintegral_congr_ae h, lintegral_add_right _ (measurable_hit _),
        ← lintegral_map (measurable_hit (a 0 : EReal)) (measurable_descend (a n : EReal)),
        map_descend hp.toIsDiffusion (hfin n (n + 1) n.le_succ)]
      gcongr
  obtain ⟨C, hC⟩ := EntranceTail.means hp he (ha 0)
  have htot : ∫⁻ w, ∑' n, timeToENNReal (firstHitTime (a n : EReal) (w (n + 1)).1) ∂R ≤ C := by
    rw [lintegral_tsum fun n ↦ (hth n).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
    have h : ∀ k, ∫⁻ w, timeToENNReal (firstHitTime (a k : EReal) (w (k + 1)).1) ∂R =
        ∫⁻ w, timeToENNReal (firstHitTime (a k : EReal) w.1) ∂P (a (k + 1) : EReal) := fun k ↦ by
      rw [← hmarg1 k, lintegral_map (measurable_hit _) (hev (k + 1))]
    simp only [h]
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono n.le_succ)).trans
      ((hsum (n + 1)).trans (hC _ (ha (n + 1)) (hstep 0 (n + 1) n.succ_pos)))
  refine ⟨a, R, fun n ↦ ⟨ha n, hstep n (n + 1) n.lt_succ_self⟩, hlim, hR, hmarg, ?_⟩
  have hms : Measurable fun w : ℕ → ContinuousPath EReal ↦ ∑' n, timeToENNReal (firstHitTime (a n : EReal) (w (n + 1)).1) :=
    Measurable.tsum hth
  filter_upwards [ae_all_iff.2 hgraph, ae_lt_top hms (ne_top_of_le_ne_top ENNReal.coe_ne_top htot)] with w h1 h2
  exact ⟨h1, h2⟩

end DescentChain

end Kallenberg.Internal.OneDimensionalDiffusions
