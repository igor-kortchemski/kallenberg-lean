/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
public import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials
-- `import all` for the private `timeToENNReal_lt_top_iff`
import all Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Entrance means and uniform tails

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace EntranceTail

/-- The open interval of the extended line between an interior point and an endpoint of `I` is
contained in the image of the interior of `I`. -/
private lemma uIoo_subset_image_interior (hI : I.OrdConnected) (hne : (interior I).Nonempty) {x : ℝ}
    (hx : x ∈ interior I) {e : EReal} (he : e ∈ intervalEndpoints I) :
    Set.uIoo (x : EReal) e ⊆ ((↑) '' interior I : Set EReal) := by
  obtain ⟨a, b, hab, -, himg, -, hends⟩ := IntervalEnds.ends hI hne
  have hxab : (x : EReal) ∈ Set.Ioo a b := by
    have h : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨x, hx, rfl⟩
    rwa [himg] at h
  have heab : e = a ∨ e = b := by
    have h : e ∈ ({a, b} : Set EReal) := by rw [← hends]; exact he
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  have hae : a ≤ e := by rcases heab with rfl | rfl; exacts [le_rfl, hab.le]
  have heb : e ≤ b := by rcases heab with rfl | rfl; exacts [hab.le, le_rfl]
  intro z hz
  have haz : a < z := lt_of_le_of_lt (le_min hxab.1.le hae) hz.1
  have hzb : z < b := lt_of_lt_of_le hz.2 (max_le hxab.2.le heb)
  rw [himg]
  exact ⟨haz, hzb⟩

/-- From every interior point between an interior point `x` and an entrance boundary `e`, the mean
of the hitting time of `x` is bounded. -/
theorem means (hP : IsRegularDiffusion I P) {e : EReal} (he : IsEntranceBoundary I P e) {x : ℝ}
    (hx : x ∈ interior I) :
    ∃ C : ℝ≥0, ∀ y ∈ interior I, (y : EReal) ∈ Set.uIoo (x : EReal) e →
      ∫⁻ w, timeToENNReal (firstHitTime (x : EReal) w.1) ∂P (y : EReal) ≤ C := by
  have hDsub := uIoo_subset_image_interior hP.ordConnected hP.nonempty_interior hx he.mem_intervalEndpoints
  have hnotacc : ∀ y ∈ interior I, P (y : EReal) {w | firstHitTime e w.1 < ⊤} = 0 := by
    intro y hy
    by_contra h
    exact he.not_isAccessiblePoint ⟨y, hy, h⟩
  have hs : ∀ z ∈ Set.uIoo (x : EReal) e, ∀ᵐ w ∂P z, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < firstHitTime (x : EReal) w.1 →
        w.1 t ∈ Set.uIoo (x : EReal) e ∧
          firstHitTime (x : EReal) w.1 = t + firstHitTime (x : EReal) (w.shift t).1 := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hDsub hz
    have h0 : P z {w | firstHitTime e w.1 < ⊤} = 0 := by rw [← hyz]; exact hnotacc y hy
    have hnoe : ∀ᵐ w ∂P z, firstHitTime e w.1 = ⊤ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with w hw
      exact eq_top_iff.mpr (not_lt.mp hw)
    filter_upwards [hP.ae_eval_zero z, hnoe] with w hw0 hwe
    intro t ht
    have hpair0 : firstHitTimePair (min (x : EReal) e) (max (x : EReal) e) w.1
        = firstHitTimePair (x : EReal) e w.1 := by
      rcases le_total (x : EReal) e with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, firstHitTimePair, firstHitTimePair, min_comm]
    have hpair : firstHitTimePair (x : EReal) e w.1 = firstHitTime (x : EReal) w.1 := by
      rw [firstHitTimePair, hwe, min_eq_left le_top]
    have htz : (t : WithTop ℝ≥0) < firstHitTimePair (min (x : EReal) e) (max (x : EReal) e) w.1 := by
      rw [hpair0, hpair]; exact ht
    have h0mem : w.1 0 ∈ Set.Icc (min (x : EReal) e) (max (x : EReal) e) := by
      rw [hw0]; exact ⟨hz.1.le, hz.2.le⟩
    exact ⟨HitEvents.inside w h0mem htz, HitEvents.residual w (x : EReal) t ht.le⟩
  have hp : ∃ r : ℝ≥0, ∃ d : ℝ≥0∞, 0 < d ∧ ∀ z ∈ Set.uIoo (x : EReal) e,
      d ≤ P z {w | firstHitTime (x : EReal) w.1 ≤ r} := by
    obtain ⟨r, hr⟩ := he.exists_iInf_pos x hx
    refine ⟨r, ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
      P (y : EReal) {w | firstHitTime (x : EReal) w.1 ≤ r}, hr, fun z hz => ?_⟩
    obtain ⟨y, hy, hyz⟩ := hDsub hz
    have hyS : y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)} :=
      ⟨hy, by rw [hyz]; exact hz⟩
    calc ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
          P (y : EReal) {w | firstHitTime (x : EReal) w.1 ≤ r}
        ≤ P (y : EReal) {w | firstHitTime (x : EReal) w.1 ≤ r} := iInf₂_le_of_le y hyS le_rfl
      _ = P z {w | firstHitTime (x : EReal) w.1 ≤ r} := by rw [hyz]
  obtain ⟨C, hC⟩ := UniformTrials.bound hP.toIsDiffusion
    (HitEvents.hit (x : EReal)) hs hp
  exact ⟨C, fun y hy hyD => hC (y : EReal) hyD⟩

end EntranceTail

/-- Check of `IsEntranceBoundary`, and [kallenberg2021], after formula (20) of Chapter 33: from
every interior point between `x` and an entrance boundary `e`, the state `x` is reached almost
surely, and the limit in (20) is `1`. -/
theorem ae_firstHitTime_lt_top_of_isEntranceBoundary (hP : IsRegularDiffusion I P) {e : EReal}
    (he : IsEntranceBoundary I P e) {x : ℝ} (hx : x ∈ interior I) :
    (∀ y ∈ interior I, (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e) →
        ∀ᵐ ω ∂P (y : EReal), firstHitTime (x : EReal) ω.1 < ⊤) ∧
      Tendsto (fun r : ℝ≥0 ↦ ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
        P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}) atTop (𝓝 1) := by
  have := hP.isMarkovKernel
  obtain ⟨C, hC⟩ := EntranceTail.means hP he hx
  have hDsub := EntranceTail.uIoo_subset_image_interior hP.ordConnected hP.nonempty_interior hx he.mem_intervalEndpoints
  have hxe : (x : EReal) ≠ e := by
    intro h
    exact he.mem_intervalEndpoints.2 (h ▸ (⟨x, hx, rfl⟩ : (x : EReal) ∈ ((↑) '' interior I : Set EReal)))
  have hτ : Measurable fun w : ContinuousPath EReal ↦ timeToENNReal (firstHitTime (x : EReal) w.1) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t ↦ (HitEvents.hit (x : EReal)).measurable' measurableSet_Ioi
  constructor
  · intro y hy hyD
    have hfin : ∫⁻ w, timeToENNReal (firstHitTime (x : EReal) w.1) ∂P (y : EReal) ≤ (C : ℝ≥0∞) := hC y hy hyD
    have hne : ∫⁻ w, timeToENNReal (firstHitTime (x : EReal) w.1) ∂P (y : EReal) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top hfin
    filter_upwards [ae_lt_top hτ hne] with w hw
    exact (timeToENNReal_lt_top_iff _).1 hw
  · have hSne : ({y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)} : Set ℝ).Nonempty := by
      obtain ⟨z, hz⟩ := Set.nonempty_uIoo.2 hxe
      obtain ⟨y, hy, hyz⟩ := hDsub hz
      exact ⟨y, hy, by rw [hyz]; exact hz⟩
    have hgf : ∀ᶠ r : ℝ≥0 in atTop, (1 : ℝ≥0∞) - (C : ℝ≥0∞) / (r : ℝ≥0∞) ≤
        ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
          P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} := by
      filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with r hr
      refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
      have hr0 : (r : ℝ≥0∞) ≠ 0 := by
        have hpos : (0 : ℝ≥0) < r := lt_of_lt_of_le zero_lt_one hr
        exact_mod_cast hpos.ne'
      have hge : P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1}
          ≤ (C : ℝ≥0∞) / (r : ℝ≥0∞) := by
        refine le_trans (measure_mono fun ω hω ↦ ?_)
          (le_trans (meas_ge_le_lintegral_div hτ.aemeasurable hr0 ENNReal.coe_ne_top) ?_)
        · exact ((Internal.Feller.coe_lt_timeToENNReal_iff r _).2 hω).le
        · gcongr
          exact hC y hy.1 hy.2
      have hmeas : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r} :=
        (HitEvents.hit (x : EReal)).measurable' measurableSet_Iic
      have hcompl : {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ
          = {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have hq : (1 : ℝ≥0∞) ≤
          P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} + (C : ℝ≥0∞) / (r : ℝ≥0∞) := by
        calc (1 : ℝ≥0∞) = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}
              + P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ :=
              (prob_add_prob_compl (μ := P (y : EReal)) hmeas).symm
          _ = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}
              + P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by rw [hcompl]
          _ ≤ P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} + (C : ℝ≥0∞) / (r : ℝ≥0∞) :=
              add_le_add le_rfl hge
      exact tsub_le_iff_right.2 hq
    have hfh : ∀ᶠ r : ℝ≥0 in atTop,
        (⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
          P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}) ≤ 1 := by
      obtain ⟨y0, hy0⟩ := hSne
      refine Eventually.of_forall fun r ↦ ?_
      exact (iInf₂_le_of_le y0 hy0 le_rfl).trans prob_le_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun r : ℝ≥0 ↦ (1 : ℝ≥0∞) - (C : ℝ≥0∞) / (r : ℝ≥0∞)) atTop (𝓝 1) from ?_)
      (show Tendsto (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) atTop (𝓝 1) from tendsto_const_nhds) hgf hfh
    have hdiv : Tendsto (fun r : ℝ≥0 ↦ (C : ℝ≥0∞) / (r : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) atTop (𝓝 ∞) := ENNReal.tendsto_coe_nhds_top.2 tendsto_id
      have h2 := ENNReal.Tendsto.const_div (f := atTop) (a := (C : ℝ≥0∞))
        (m := fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
      simpa using h2
    have h3 := ENNReal.Tendsto.sub (f := atTop) (ma := fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞))
      (mb := fun r : ℝ≥0 ↦ (C : ℝ≥0∞) / (r : ℝ≥0∞)) tendsto_const_nhds hdiv (Or.inl ENNReal.one_ne_top)
    simpa using h3

end Kallenberg.Internal.OneDimensionalDiffusions
