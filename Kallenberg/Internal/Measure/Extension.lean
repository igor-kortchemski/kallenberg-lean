/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag

/-! # Auxiliary results: Ch2

Lemmas for the Chapter 2 statements of `Kallenberg.Measure.Supplements`. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory.Measure

/-- The oriented distribution function of a measure on `ℝ`, normalized to vanish at zero. -/
noncomputable def normalizedDistribution (μ : Measure ℝ) : ℝ → ℝ := fun x =>
  if 0 ≤ x then μ.real (Ioc 0 x) else -μ.real (Ioc x 0)

@[simp] lemma normalizedDistribution_zero (μ : Measure ℝ) : normalizedDistribution μ 0 = 0 := by
  simp [normalizedDistribution]

/-- The oriented distribution function of a measure finite on compact sets is nondecreasing. -/
lemma monotone_normalizedDistribution (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    Monotone (normalizedDistribution μ) := by
  intro x y hxy
  by_cases hy : 0 ≤ y
  · by_cases hx : 0 ≤ x
    · simp only [normalizedDistribution, ite_eq_left hx, ite_eq_left hy]
      exact measureReal_mono (Ioc_subset_Ioc_right hxy) measure_Ioc_lt_top.ne
    · simp only [normalizedDistribution, ite_eq_right hx, ite_eq_left hy]
      exact neg_nonpos.mpr measureReal_nonneg |>.trans measureReal_nonneg
  · have hx : ¬0 ≤ x := fun hx => hy (hx.trans hxy)
    simp only [normalizedDistribution, ite_eq_right hx, ite_eq_right hy, neg_le_neg_iff]
    exact measureReal_mono (Ioc_subset_Ioc_left hxy) measure_Ioc_lt_top.ne

/-- The oriented distribution function is right-continuous. -/
lemma isRightContinuous_normalizedDistribution (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IsRightContinuous (normalizedDistribution μ) := by
  have hmono := monotone_normalizedDistribution μ
  have hseq (x : ℝ) : Tendsto (fun n : ℕ =>
      normalizedDistribution μ (x + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (normalizedDistribution μ x)) := by
    have hxlim : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      convert tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
      simp
    by_cases hx : 0 ≤ x
    · let s : ℕ → Set ℝ := fun n => Ioc 0 (x + 1 / ((n : ℝ) + 1))
      have hanti : Antitone s := by
        intro n m hnm
        apply Ioc_subset_Ioc_right
        have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hnm 1)
        have hi := one_div_le_one_div_of_le (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hnm'
        linarith
      have hinter : (⋂ n, s n) = Ioc 0 x := by
        ext y
        simp only [s, mem_iInter, mem_Ioc]
        constructor
        · intro h
          refine ⟨(h 0).1, ?_⟩
          exact ge_of_tendsto hxlim (Eventually.of_forall fun n => (h n).2)
        · rintro ⟨hy0, hyx⟩ n
          refine ⟨hy0, hyx.trans ?_⟩
          have : 0 ≤ (1 / ((n : ℝ) + 1) : ℝ) := by positivity
          linarith
      have hm := tendsto_measure_iInter_atTop (μ := μ) (s := s)
        (fun _ => measurableSet_Ioc.nullMeasurableSet) hanti
        ⟨0, measure_Ioc_lt_top.ne⟩
      rw [hinter] at hm
      have hr := (ENNReal.tendsto_toReal (measure_Ioc_lt_top (μ := μ) (a := 0) (b := x)).ne).comp hm
      have hxn (n : ℕ) : 0 ≤ x + 1 / ((n : ℝ) + 1) := by positivity
      simpa only [normalizedDistribution, ite_eq_left hx, ite_eq_left (hxn _), Function.comp_def, Measure.real, s] using hr
    · let s : ℕ → Set ℝ := fun n => Ioc (x + 1 / ((n : ℝ) + 1)) 0
      have hmono_s : Monotone s := by
        intro n m hnm
        apply Ioc_subset_Ioc_left
        have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hnm 1)
        have hi := one_div_le_one_div_of_le (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hnm'
        linarith
      have hinter : (⋃ n, s n) = Ioc x 0 := by
        ext y
        simp only [s, mem_iUnion, mem_Ioc]
        constructor
        · rintro ⟨n, hn, hy0⟩
          have hxn : x < x + 1 / ((n : ℝ) + 1) := by
            have : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
            linarith
          exact ⟨hxn.trans hn, hy0⟩
        · rintro ⟨hxy, hy0⟩
          have he : ∀ᶠ n : ℕ in atTop, x + 1 / ((n : ℝ) + 1) < y :=
            (tendsto_order.1 hxlim).2 y hxy
          obtain ⟨n, hn⟩ := he.exists
          exact ⟨n, hn, hy0⟩
      have hm := tendsto_measure_iUnion_atTop (μ := μ) (s := s) hmono_s
      rw [hinter] at hm
      have hr := (ENNReal.tendsto_toReal (measure_Ioc_lt_top (μ := μ) (a := x) (b := 0)).ne).comp hm
      have hseq' : Tendsto (fun n : ℕ => -(μ (s n)).toReal) atTop
          (𝓝 (normalizedDistribution μ x)) := by
        simpa only [normalizedDistribution, ite_eq_right hx, Function.comp_def, Measure.real] using hr.neg
      apply Tendsto.congr' ?_ hseq'
      have he : ∀ᶠ n : ℕ in atTop, x + 1 / ((n : ℝ) + 1) < 0 :=
        (tendsto_order.1 hxlim).2 0 (lt_of_not_ge hx)
      filter_upwards [he] with n hn
      simp only [normalizedDistribution, ite_eq_right (not_le.mpr hn), Measure.real, s]
  intro x
  apply hmono.continuousWithinAt_Ioi_iff_rightLim_eq.mpr
  have hxlim : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (show Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) by
        convert tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
        simp)
    filter_upwards with n
    simp only [mem_Ioi]
    have : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    linarith
  exact tendsto_nhds_unique ((hmono.tendsto_rightLim x).comp hxlim) (hseq x)

/-- The normalized Stieltjes function associated with a measure finite on compact sets. -/
noncomputable def normalizedStieltjes (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    StieltjesFunction ℝ where
  toFun := normalizedDistribution μ
  mono' := monotone_normalizedDistribution μ
  right_continuous' x := continuousWithinAt_Ioi_iff_Ici.mp
    (isRightContinuous_normalizedDistribution μ x)

@[simp] lemma normalizedStieltjes_apply (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    normalizedStieltjes μ x = normalizedDistribution μ x := rfl

@[simp] lemma normalizedStieltjes_zero (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    normalizedStieltjes μ 0 = 0 := normalizedDistribution_zero μ

/-- The Stieltjes measure of the oriented normalized distribution is the original measure. -/
@[simp] lemma measure_normalizedStieltjes (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    (normalizedStieltjes μ).measure = μ := by
  apply Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [StieltjesFunction.measure_Ioc]
  have hreal : normalizedStieltjes μ b - normalizedStieltjes μ a = μ.real (Ioc a b) := by
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab.le
      have hsub : Ioc 0 a ⊆ Ioc 0 b := Ioc_subset_Ioc_right hab.le
      have hset : Ioc 0 b \ Ioc 0 a = Ioc a b := by
        ext x
        simp only [Set.mem_sdiff, mem_Ioc]
        constructor
        · rintro ⟨⟨h0x, hxb⟩, hxa⟩
          refine ⟨?_, hxb⟩
          by_contra h
          exact hxa ⟨h0x, le_of_not_gt h⟩
        · rintro ⟨hax, hxb⟩
          exact ⟨⟨ha.trans_lt hax, hxb⟩, fun h => (not_lt_of_ge h.2) hax⟩
      simp only [normalizedStieltjes_apply, normalizedDistribution, ite_eq_left ha, ite_eq_left hb]
      rw [← hset, measureReal_sdiff hsub measurableSet_Ioc measure_Ioc_lt_top.ne]
    · by_cases hb : 0 ≤ b
      · have hset : Ioc a 0 ∪ Ioc 0 b = Ioc a b :=
        Ioc_union_Ioc_eq_Ioc (le_of_not_ge ha) hb
        have hdisj : Disjoint (Ioc a 0) (Ioc 0 b) :=
          Set.disjoint_left.mpr fun x hxa hxb => (not_lt_of_ge hxa.2) hxb.1
        simp only [normalizedStieltjes_apply, normalizedDistribution, ite_eq_right ha, ite_eq_left hb,
          sub_neg_eq_add]
        rw [← hset, measureReal_union hdisj measurableSet_Ioc
          measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
        exact add_comm _ _
      · have ha' : ¬0 ≤ a := ha
        have hsub : Ioc b 0 ⊆ Ioc a 0 := Ioc_subset_Ioc_left hab.le
        have hset : Ioc a 0 \ Ioc b 0 = Ioc a b := by
          ext x
          simp only [Set.mem_sdiff, mem_Ioc]
          constructor
          · rintro ⟨⟨hax, hx0⟩, hxb⟩
            refine ⟨hax, ?_⟩
            by_contra h
            exact hxb ⟨lt_of_not_ge h, hx0⟩
          · rintro ⟨hax, hxb⟩
            exact ⟨⟨hax, hxb.trans (le_of_not_ge hb)⟩, fun h => (not_lt_of_ge hxb) h.1⟩
        simp only [normalizedStieltjes_apply, normalizedDistribution, ite_eq_right ha', ite_eq_right hb]
        rw [← hset, measureReal_sdiff hsub measurableSet_Ioc measure_Ioc_lt_top.ne]
        ring
  exact (congrArg ENNReal.ofReal hreal).trans
    (ENNReal.ofReal_toReal (measure_Ioc_lt_top (μ := μ) (a := a) (b := b)).ne)

end MeasureTheory.Measure

namespace MeasureTheory.Measure

/-- The Lebesgue measure with a nonnegative locally integrable density is finite on compact sets. -/
lemma isFiniteMeasureOnCompacts_withDensity_nnreal {f : ℝ → ℝ≥0}
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) :
    IsFiniteMeasureOnCompacts (volume.withDensity fun x => f x) := by
  refine ⟨fun K hK => ?_⟩
  rw [withDensity_apply _ hK.measurableSet,
    lintegral_coe_eq_integral _ (hf.integrableOn_isCompact hK)]
  exact ENNReal.ofReal_lt_top

/-- The normalized Stieltjes function of the measure with density `f`, written as an integral. -/
noncomputable def integralStieltjes (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) : StieltjesFunction ℝ := by
  letI := isFiniteMeasureOnCompacts_withDensity_nnreal hf
  exact normalizedStieltjes (volume.withDensity fun x => f x)

/-- The values of `integralStieltjes` are oriented integrals of its density. -/
lemma integralStieltjes_apply (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) (x : ℝ) :
    integralStieltjes f hf x = if 0 ≤ x then ∫ t in Ioc 0 x, (f t : ℝ)
      else -(∫ t in Ioc x 0, (f t : ℝ)) := by
  let := isFiniteMeasureOnCompacts_withDensity_nnreal hf
  change normalizedDistribution (volume.withDensity fun x => f x) x = _
  by_cases hx : 0 ≤ x
  · have hi : IntegrableOn (fun x => (f x : ℝ)) (Ioc 0 x) volume :=
      (hf.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [normalizedDistribution, ite_eq_left hx, Measure.real]
    rw [withDensity_apply _ measurableSet_Ioc, lintegral_coe_eq_integral _ hi,
      ENNReal.toReal_ofReal (integral_nonneg fun t => (f t).coe_nonneg)]
  · have hi : IntegrableOn (fun x => (f x : ℝ)) (Ioc x 0) volume :=
      (hf.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [normalizedDistribution, ite_eq_right hx, Measure.real]
    rw [withDensity_apply _ measurableSet_Ioc, lintegral_coe_eq_integral _ hi,
      ENNReal.toReal_ofReal (integral_nonneg fun t => (f t).coe_nonneg)]

@[simp] lemma integralStieltjes_zero (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) : integralStieltjes f hf 0 = 0 := by
  rw [integralStieltjes_apply]
  simp

/-- The measure associated to `integralStieltjes` is Lebesgue measure with density `f`. -/
@[simp] lemma measure_integralStieltjes (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) :
    (integralStieltjes f hf).measure = volume.withDensity (fun x => f x) := by
  let := isFiniteMeasureOnCompacts_withDensity_nnreal hf
  exact measure_normalizedStieltjes _

/-- The density is the derivative of its normalized integral Stieltjes function almost everywhere.
-/
lemma ae_hasDerivAt_integralStieltjes (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) :
    ∀ᵐ x ∂volume, HasDerivAt (integralStieltjes f hf) (f x : ℝ) x := by
  have heq : integralStieltjes f hf = fun x => ∫ t in (0 : ℝ)..x, (f t : ℝ) := by
    funext x
    rw [integralStieltjes_apply]
    by_cases hx : 0 ≤ x
    · simp only [ite_eq_left hx, intervalIntegral.integral_of_le hx]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp only [ite_eq_right hx, intervalIntegral.integral_of_ge hx']
  rw [heq]
  exact (LocallyIntegrable.ae_hasDerivAt_integral hf).mono fun x hx => hx 0

end MeasureTheory.Measure

namespace StieltjesFunction

/-- A Stieltjes function whose measure is singular with respect to Lebesgue has derivative zero
almost everywhere. -/
lemma ae_hasDerivAt_zero_of_mutuallySingular (F : StieltjesFunction ℝ)
    (hF : F.measure ⟂ₘ volume) : ∀ᵐ x ∂volume, HasDerivAt F 0 x := by
  filter_upwards [F.ae_hasDerivAt, hF.rnDeriv_ae_eq_zero] with x hx hr
  rw [hr] at hx
  simpa using hx

end StieltjesFunction

namespace Kallenberg.Internal.Measure

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- The right jumps of a monotone function are summable on every bounded half-open interval.
The proof bounds them by atoms of the associated Stieltjes measure. -/
lemma summable_rightJump_sub_of_monotone {G : ℝ → ℝ} (hG : Monotone G) (a b : ℝ) :
    Summable (fun s : Set.Ico a b => rightLim G s - G s) := by
  classical
  let G' := hG.stieltjesFunction
  let μ := G'.measure
  apply summable_of_sum_le (c := μ.real (Icc a b))
  · exact fun s => sub_nonneg.mpr (hG.le_rightLim le_rfl)
  · intro T
    let e : Set.Ico a b ↪ ℝ := ⟨Subtype.val, Subtype.coe_injective⟩
    let U : Finset ℝ := T.map e
    have hU (x : ℝ) (hx : x ∈ U) : x ∈ Icc a b := by
      simp only [U, Finset.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨s.2.1, s.2.2.le⟩
    calc
      ∑ s ∈ T, (rightLim G s - G s) ≤ ∑ s ∈ T, μ.real {(s : ℝ)} := by
        apply Finset.sum_le_sum
        intro s hs
        have hleft : leftLim G' s = leftLim G s := by
          dsimp [G']
          exact leftLim_rightLim (hG.tendsto_leftLim s)
        have hμ : μ.real {(s : ℝ)} = rightLim G s - leftLim G s := by
          rw [show μ.real {(s : ℝ)} = (G'.measure {(s : ℝ)}).toReal from rfl,
            StieltjesFunction.measure_singleton, hleft, hG.stieltjesFunction_eq,
            ENNReal.toReal_ofReal]
          exact sub_nonneg.mpr (hG.leftLim_le_rightLim le_rfl)
        rw [hμ]
        exact sub_le_sub_left (hG.leftLim_le le_rfl) _
      _ = ∑ x ∈ U, μ.real {x} := by
        rw [Finset.sum_map]
        rfl
      _ = μ.real (U : Set ℝ) := by
        exact MeasureTheory.sum_measureReal_singleton U
      _ ≤ μ.real (Icc a b) := by
        apply MeasureTheory.measureReal_mono _ (isCompact_Icc.measure_lt_top (μ := μ)).ne
        intro x hx
        exact hU x hx

/-- The right limit of a difference of monotone functions is the difference of their right
limits. -/
lemma rightLim_sub_of_monotone {P Q : ℝ → ℝ} (hP : Monotone P) (hQ : Monotone Q) (x : ℝ) :
    rightLim (P - Q) x = rightLim P x - rightLim Q x := by
  apply rightLim_eq_of_tendsto
  exact (hP.tendsto_rightLim x).sub (hQ.tendsto_rightLim x)

/-- On a bounded half-open interval, the right jumps of a locally bounded-variation function are
absolutely summable. -/
lemma summable_norm_rightJump_sub_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (a b : ℝ) :
    Summable (fun s : Set.Ico a b => ‖rightLim F s - F s‖) := by
  obtain ⟨P, Q, hP, hQ, hF_eq⟩ := hF.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hP hQ
  have hd (x : ℝ) : rightLim F x - F x =
      (rightLim P x - P x) - (rightLim Q x - Q x) := by
    rw [hF_eq, rightLim_sub_of_monotone hP hQ]
    change rightLim P x - rightLim Q x - (P x - Q x) = _
    ring
  apply Summable.of_norm_bounded
    ((summable_rightJump_sub_of_monotone hP a b).add
      (summable_rightJump_sub_of_monotone hQ a b))
  intro s
  calc
    ‖‖rightLim F s - F s‖‖ = ‖rightLim F s - F s‖ := Real.norm_of_nonneg (norm_nonneg _)
    _ = ‖(rightLim P s - P s) - (rightLim Q s - Q s)‖ := by rw [hd]
    _ ≤ ‖rightLim P s - P s‖ + ‖rightLim Q s - Q s‖ := norm_sub_le _ _
    _ = (rightLim P s - P s) + (rightLim Q s - Q s) := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hP.le_rightLim le_rfl)),
        Real.norm_of_nonneg (sub_nonneg.mpr (hQ.le_rightLim le_rfl))]

/-- On a bounded half-open interval, the right jumps of a locally bounded-variation function are
summable. -/
lemma summable_rightJump_sub_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (a b : ℝ) :
    Summable (fun s : Set.Ico a b => rightLim F s - F s) :=
  (summable_norm_rightJump_sub_of_locallyBoundedVariation hF a b).of_norm

end Kallenberg.Internal.Measure

namespace Kallenberg.Internal.Measure

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Additivity of unconditionally summable interval sums for adjacent half-open intervals. -/
lemma tsum_Ico_add_tsum_Ico {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : Summable (fun s : Set.Ico a b => f s))
    (h₂ : Summable (fun s : Set.Ico b c => f s)) :
    (∑' s : Set.Ico a b, f s) + (∑' s : Set.Ico b c, f s) =
      ∑' s : Set.Ico a c, f s := by
  classical
  have H₁ : Summable ((Ico a b).indicator f) := summable_subtype_iff_indicator.mp h₁
  have H₂ : Summable ((Ico b c).indicator f) := summable_subtype_iff_indicator.mp h₂
  have hd : Disjoint (Ico a b) (Ico b c) := Set.disjoint_left.mpr fun x hx₁ hx₂ =>
    (not_lt_of_ge hx₂.1) hx₁.2
  simp only [tsum_subtype]
  rw [← Ico_union_Ico_eq_Ico hab hbc, Set.indicator_union_of_disjoint hd]
  exact (H₁.tsum_add H₂).symm

/-- The left endpoint contributes its value to a summable half-open interval sum. -/
lemma tsum_Ico_eq_add_tsum_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : Summable (fun s : Set.Ico a b => f s)) :
    (∑' s : Set.Ico a b, f s) = f a + ∑' s : Set.Ioo a b, f s := by
  classical
  have hs : Summable (fun s : ({a} : Set ℝ) => f s) := Summable.of_finite
  have h₁ : Summable (({a} : Set ℝ).indicator f) := summable_subtype_iff_indicator.mp hs
  have H : Summable ((Ico a b).indicator f) := summable_subtype_iff_indicator.mp h
  have h₂ : Summable ((Ioo a b).indicator f) := by
    simpa only [indicator_indicator, inter_eq_left.mpr Ioo_subset_Ico_self] using
      H.indicator (Ioo a b)
  have hset : ({a} : Set ℝ) ∪ Ioo a b = Ico a b := by
    simpa using Icc_union_Ioo_eq_Ico (a := a) (b := a) (c := b) le_rfl hab
  have hd : Disjoint ({a} : Set ℝ) (Ioo a b) := by simp
  simp only [tsum_subtype]
  rw [← hset, Set.indicator_union_of_disjoint hd, h₁.tsum_add h₂,
    ← tsum_subtype, tsum_singleton]

/-- The signed sum of right jumps over a half-open interval. -/
noncomputable def jumpSum (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑' s : Set.Ico a b, (rightLim F s - F s)

/-- Adjacent jump sums add. -/
lemma jumpSum_add_jumpSum {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    jumpSum F a b + jumpSum F b c = jumpSum F a c := by
  unfold jumpSum
  apply tsum_Ico_add_tsum_Ico (f := fun x => rightLim F x - F x) hab hbc
  · exact summable_rightJump_sub_of_locallyBoundedVariation hF a b
  · exact summable_rightJump_sub_of_locallyBoundedVariation hF b c

/-- The explicit oriented jump part from Theorem 2.22 (i), based at zero. -/
noncomputable def jumpPart (F : ℝ → ℝ) : ℝ → ℝ := fun t =>
  if 0 < t then jumpSum F 0 t else -jumpSum F t 0

@[simp] lemma jumpPart_zero (F : ℝ → ℝ) : jumpPart F 0 = 0 := by
  simp [jumpPart, jumpSum]

/-- Increment formula for the oriented jump part. -/
lemma jumpPart_add_jumpSum {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    {a b : ℝ} (hab : a < b) : jumpPart F b = jumpPart F a + jumpSum F a b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · by_cases hb : 0 < b
    · have hsum := jumpSum_add_jumpSum hF (a := a) (b := 0) (c := b) ha.le hb.le
      simp only [jumpPart, ite_eq_right (not_lt.mpr ha.le), ite_eq_left hb]
      rw [← hsum]
      ring
    · have hb0 : b ≤ 0 := le_of_not_gt hb
      have hsum := jumpSum_add_jumpSum hF (a := a) (b := b) (c := 0) hab.le hb0
      simp only [jumpPart, ite_eq_right (not_lt.mpr ha.le), ite_eq_right hb]
      rw [← hsum]
      ring
  · simp [jumpPart, jumpSum, hab]
  · have hb : 0 < b := ha.trans hab
    have hsum := jumpSum_add_jumpSum hF (a := 0) (b := a) (c := b) ha.le hab.le
    simp only [jumpPart, ite_eq_left ha, ite_eq_left hb]
    rw [← hsum]

end Kallenberg.Internal.Measure

namespace Kallenberg.Internal.Measure

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Sums over `[x,t)` converge from the right to the value at the retained endpoint `x`. -/
lemma tendsto_tsum_Ico_right {f : ℝ → ℝ} {x b : ℝ} (hxb : x < b)
    (h : Summable (fun s : Set.Ico x b => f s)) :
    Tendsto (fun t => ∑' s : Set.Ico x t, f s) (𝓝[>] x) (𝓝 (f x)) := by
  classical
  have H : Summable ((Ico x b).indicator f) := summable_subtype_iff_indicator.mp h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := H.tsum_vanishing (Metric.ball_mem_nhds 0 hε)
  have hfin : ∀ᶠ t in 𝓝[>] x, ∀ s ∈ T, x < s → t ≤ s := by
    refine T.eventually_all.2 fun s hs => ?_
    by_cases hxs : x < s
    · filter_upwards [Ioo_mem_nhdsGT hxs] with t ht
      intro _
      exact ht.2.le
    · exact Eventually.of_forall fun _ hxs' => (hxs hxs').elim
  filter_upwards [Ioo_mem_nhdsGT hxb, hfin] with t htb hav
  have hsub : Summable (fun s : Set.Ico x t => f s) := by
    apply summable_subtype_iff_indicator.mpr
    simpa only [indicator_indicator, inter_eq_left.mpr
      (show Ico x t ⊆ Ico x b from fun s hs => ⟨hs.1, hs.2.trans_le htb.2.le⟩)] using
      H.indicator (Ico x t)
  rw [tsum_Ico_eq_add_tsum_Ioo htb.1 hsub]
  simp only [dist_eq_norm, add_sub_cancel_left]
  have hdis : Disjoint (Ioo x t) (T : Set ℝ) := Set.disjoint_left.mpr fun s hs hsT =>
    (not_lt_of_ge (hav s hsT hs.1)) hs.2
  have hm := hT (Ioo x t) hdis
  have heq : (∑' s : Set.Ioo x t, f s) =
      ∑' s : Set.Ioo x t, (Ico x b).indicator f s := by
    apply tsum_congr
    intro s
    exact (indicator_of_mem
      (show (s : ℝ) ∈ Ico x b from ⟨s.2.1.le, s.2.2.trans_le htb.2.le⟩) f).symm
  rw [heq]
  simpa [Metric.mem_ball, dist_eq_norm] using hm

/-- Sums over `[t,x)` tend to zero as `t` approaches `x` from the left. -/
lemma tendsto_tsum_Ico_left {f : ℝ → ℝ} {a x : ℝ} (hax : a < x)
    (h : Summable (fun s : Set.Ico a x => f s)) :
    Tendsto (fun t => ∑' s : Set.Ico t x, f s) (𝓝[<] x) (𝓝 0) := by
  classical
  have H : Summable ((Ico a x).indicator f) := summable_subtype_iff_indicator.mp h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := H.tsum_vanishing (Metric.ball_mem_nhds 0 hε)
  have hfin : ∀ᶠ t in 𝓝[<] x, ∀ s ∈ T, s < x → s < t := by
    refine T.eventually_all.2 fun s hs => ?_
    by_cases hsx : s < x
    · filter_upwards [Ioo_mem_nhdsLT hsx] with t ht
      intro _
      exact ht.1
    · exact Eventually.of_forall fun _ hsx' => (hsx hsx').elim
  filter_upwards [Ioo_mem_nhdsLT hax, hfin] with t hat hav
  have hdis : Disjoint (Ico t x) (T : Set ℝ) := Set.disjoint_left.mpr fun s hs hsT =>
    (not_lt_of_ge hs.1) (hav s hsT hs.2)
  have hm := hT (Ico t x) hdis
  have heq : (∑' s : Set.Ico t x, f s) =
      ∑' s : Set.Ico t x, (Ico a x).indicator f s := by
    apply tsum_congr
    intro s
    exact (indicator_of_mem
      (show (s : ℝ) ∈ Ico a x from ⟨(hat.1.trans_le s.2.1).le, s.2.2⟩) f).symm
  rw [heq]
  simpa [Metric.mem_ball, dist_eq_norm] using hm

end Kallenberg.Internal.Measure

namespace Kallenberg.Internal.Measure

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- The left limit of a difference of monotone functions is the difference of their left limits. -/
lemma leftLim_sub_of_monotone {P Q : ℝ → ℝ} (hP : Monotone P) (hQ : Monotone Q) (x : ℝ) :
    leftLim (P - Q) x = leftLim P x - leftLim Q x := by
  apply leftLim_eq_of_tendsto
  exact (hP.tendsto_leftLim x).sub (hQ.tendsto_leftLim x)

/-- A locally bounded-variation function tends to its right limit on the right. -/
lemma tendsto_rightLim_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto F (𝓝[>] x) (𝓝 (rightLim F x)) := by
  obtain ⟨P, Q, hP, hQ, hF_eq⟩ := hF.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hP hQ
  rw [hF_eq, rightLim_sub_of_monotone hP hQ]
  exact (hP.tendsto_rightLim x).sub (hQ.tendsto_rightLim x)

/-- A locally bounded-variation function tends to its left limit on the left. -/
lemma tendsto_leftLim_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto F (𝓝[<] x) (𝓝 (leftLim F x)) := by
  obtain ⟨P, Q, hP, hQ, hF_eq⟩ := hF.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hP hQ
  rw [hF_eq, leftLim_sub_of_monotone hP hQ]
  exact (hP.tendsto_leftLim x).sub (hQ.tendsto_leftLim x)

/-- On the right, a jump sum over `[x,t)` tends to the right jump at `x`. -/
lemma tendsto_jumpSum_right {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto (jumpSum F x) (𝓝[>] x) (𝓝 (rightLim F x - F x)) := by
  unfold jumpSum
  exact tendsto_tsum_Ico_right (f := fun s => rightLim F s - F s)
    (lt_add_one x) (summable_rightJump_sub_of_locallyBoundedVariation hF x (x + 1))

/-- On the left, a jump sum over `[t,x)` tends to zero. -/
lemma tendsto_jumpSum_left {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto (fun t => jumpSum F t x) (𝓝[<] x) (𝓝 0) := by
  simpa only [jumpSum] using tendsto_tsum_Ico_left (f := fun s => rightLim F s - F s)
    (sub_one_lt x) (summable_rightJump_sub_of_locallyBoundedVariation hF (x - 1) x)

/-- The right limit of the explicit jump part is the sum of its value and the right jump of `F`. -/
lemma tendsto_jumpPart_right {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto (jumpPart F) (𝓝[>] x) (𝓝 (jumpPart F x + (rightLim F x - F x))) := by
  have H : Tendsto (fun t => jumpPart F x + jumpSum F x t) (𝓝[>] x)
      (𝓝 (jumpPart F x + (rightLim F x - F x))) :=
    tendsto_const_nhds.add (tendsto_jumpSum_right hF x)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (jumpPart_add_jumpSum hF ht).symm

/-- The explicit jump part is left-continuous. -/
lemma tendsto_jumpPart_left {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ) (x : ℝ) :
    Tendsto (jumpPart F) (𝓝[<] x) (𝓝 (jumpPart F x)) := by
  have H : Tendsto (fun t => jumpPart F x - jumpSum F t x) (𝓝[<] x)
      (𝓝 (jumpPart F x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_jumpSum_left hF x)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := jumpPart_add_jumpSum hF (a := t) (b := x) ht
  linarith

/-- Explicit form of [kallenberg2021], Theorem 2.22 (i): subtracting the oriented right-jump part
of a locally bounded-variation function yields a càdlàg function, and the jump part is càglàd. -/
lemma isCadlag_sub_jumpPart_and_isCaglad_jumpPart {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) :
    IsCadlag (F - jumpPart F) ∧ IsCaglad (jumpPart F) := by
  have hJ : IsCaglad (jumpPart F) := by
    constructor
    · intro x
      exact tendsto_jumpPart_left hF x
    · intro x
      exact ⟨jumpPart F x + (rightLim F x - F x), tendsto_jumpPart_right hF x⟩
  refine ⟨?_, hJ⟩
  constructor
  · intro x
    change Tendsto (F - jumpPart F) (𝓝[>] x) (𝓝 (F x - jumpPart F x))
    have heq : rightLim F x - (jumpPart F x + (rightLim F x - F x)) =
        F x - jumpPart F x := by ring
    rw [← heq]
    exact (tendsto_rightLim_of_locallyBoundedVariation hF x).sub (tendsto_jumpPart_right hF x)
  · intro x
    exact ⟨leftLim F x - jumpPart F x,
      (tendsto_leftLim_of_locallyBoundedVariation hF x).sub (tendsto_jumpPart_left hF x)⟩

/-- Existential form of [kallenberg2021], Theorem 2.22 (i), obtained from the explicit jump
part. -/
lemma exists_cadlag_add_caglad_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) :
    ∃ Fr Fl : ℝ → ℝ, F = Fr + Fl ∧ IsCadlag Fr ∧ IsCaglad Fl := by
  obtain ⟨hR, hL⟩ := isCadlag_sub_jumpPart_and_isCaglad_jumpPart hF
  refine ⟨F - jumpPart F, jumpPart F, ?_, hR, hL⟩
  ext x
  simp

end Kallenberg.Internal.Measure
