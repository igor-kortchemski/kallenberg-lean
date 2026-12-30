/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceMarkov
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
-- `import all` for the private `Ioo_subset_interior`, `firstHitTimePair_coe_ereal`, `firstHitTime_lt_iff_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: A unique diffusion from compatible speed

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

The Green function of a segment with endpoints in the interval has a finite integral for the
measure, since it vanishes linearly at both ends. So the time-changed Brownian motion leaves the
segment in finite time, and it does so at each end with the probability of Brownian motion. This
gives the regularity of the diffusion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace TraceDiffusion

variable {I : Set ℝ} {ν : Measure ℝ} {W : Kernel ℝ (ContinuousPath ℝ)}

/-! ### The integral of the Green function -/

/-- The Green function of a segment is at most twice the distance to each end, and vanishes outside
the open segment. -/
private lemma green_le {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (y : ℝ) :
    intervalGreenFunction a b x y ≤ 2 * ‖y - a‖ₑ ∧ intervalGreenFunction a b x y ≤ 2 * ‖y - b‖ₑ ∧
      (y ∉ Set.Icc a b → intervalGreenFunction a b x y = 0) := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hout : y ∉ Set.Icc a b → intervalGreenFunction a b x y = 0 := by
    intro hy
    rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot a), ite_eq_right (EReal.coe_ne_top b), EReal.toReal_coe, EReal.toReal_coe]
    refine ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    rcases lt_or_ge y a with h | h
    · rw [min_eq_right (h.le.trans hax), max_eq_left (h.le.trans hax)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have h' : b < y := not_le.1 fun h' ↦ hy ⟨h, h'⟩
      rw [min_eq_left (hxb.trans h'.le), max_eq_right (hxb.trans h'.le)]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  by_cases hy : y ∈ Set.Icc a b
  · have h1 : 0 ≤ min x y - a := sub_nonneg.2 (le_min hax hy.1)
    have h2 : 0 ≤ b - max x y := sub_nonneg.2 (max_le hxb hy.2)
    have h3 : min x y - a ≤ y - a := sub_le_sub_right (min_le_right x y) a
    have h4 : b - max x y ≤ b - y := sub_le_sub_left (le_max_right x y) b
    have h5 : y - a ≤ b - a := sub_le_sub_right hy.2 a
    have h6 : b - y ≤ b - a := sub_le_sub_left hy.1 b
    refine ⟨?_, ?_, hout⟩
    all_goals
      rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot a), ite_eq_right (EReal.coe_ne_top b), EReal.toReal_coe, EReal.toReal_coe,
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd).2 ?_)
    · rw [abs_of_nonneg (h1.trans h3), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h3 (h4.trans h6) h2 (h1.trans h3)) zero_le_two
    · rw [abs_sub_comm, abs_of_nonneg (h2.trans h4), mul_assoc, mul_assoc, mul_comm (b - y)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h3.trans h5) h4 h2 hd.le) zero_le_two
  · rw [hout hy]
    exact ⟨zero_le, zero_le, fun _ ↦ rfl⟩

/-- The Green function of a segment with ends in `I` has a finite integral, if the first moment of
the measure is finite near the endpoints of `I` that belong to `I`. -/
private lemma lintegral_green_lt_top (h : SpeedSupport.Base I ν) (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞)
    {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) : ∫⁻ y, intervalGreenFunction a b x y ∂ν < ∞ := by
  have hsf : SFinite ν := (SpeedSupport.facts h).1
  -- a bound by twice a distance of finite integral
  have hbound {U : Set ℝ} {c : ℝ} (hU : ∫⁻ y in U, ‖y - c‖ₑ ∂ν < ∞) (hc : ∀ y, intervalGreenFunction a b x y ≤ 2 * ‖y - c‖ₑ) :
      ν.withDensity (intervalGreenFunction a b x) U < ∞ := by
    rw [withDensity_apply']
    refine (lintegral_mono hc).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top hU
  have hK : ν.withDensity (intervalGreenFunction a b x) (Set.Icc a b) < ∞ := by
    refine isCompact_Icc.measure_lt_top_of_nhdsWithin fun e he ↦ ?_
    by_cases hi : e ∈ interior I
    · obtain ⟨K, hKc, heK, hKI⟩ := exists_compact_subset isOpen_interior hi
      refine ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 heK), hbound (c := a) ?_ fun y ↦ (green_le hab hax hxb y).1⟩
      exact setLIntegral_lt_top_of_isCompact (SpeedSupport.finiteCompact h hKc hKI).ne hKc (f := fun y ↦ ‖y - a‖₊) (by fun_prop)
    · obtain ⟨U, hU, hlt⟩ := hmem e ⟨h.1.out ha hb he, hi⟩
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, hbound hlt fun y ↦ ?_⟩
      rcases he.1.eq_or_lt with rfl | hae
      · exact (green_le hab hax hxb y).1
      rcases he.2.eq_or_lt with rfl | heb
      · exact (green_le hab hax hxb y).2.1
      exact absurd (Ioo_subset_interior h.1 ha hb ⟨hae, heb⟩) hi
  rw [withDensity_apply'] at hK
  refine lt_of_eq_of_lt (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm hK
  by_contra hn
  exact hy ((green_le hab hax hxb y).2.2 hn)

/-! ### The exit from a segment -/

/-- The time as a number of `[0, ∞]` is a measurable function. -/
private lemma measurable_timeToENNReal : Measurable timeToENNReal :=
  WithTop.measurable_of_measurable_comp_coe ENNReal.continuous_coe.measurable

/-- The time-changed Brownian motion, started in a segment with ends in `I`, hits one of the ends
almost surely, and its position at this time is that of the Brownian motion at its own first hit. -/
private lemma ae_exit (h : SpeedSupport.Base I ν) (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞)
    (hW : IsRealBrownianFamily W) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ w ∂W x, (firstHitTime b w.1 < firstHitTime a w.1 → firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 < ⊤) ∧
      (firstHitTime (a : EReal) (TraceContinuity.changed ν w).1 = ⊤ → firstHitTime b w.1 < firstHitTime a w.1) := by
  have hx : x ∈ closure I := subset_closure (h.1.out ha hb ⟨hax, hxb⟩)
  have hax' : (a : EReal) ≤ x := EReal.coe_le_coe_iff.2 hax
  have hxb' : (x : EReal) ≤ b := EReal.coe_le_coe_iff.2 hxb
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (a : EReal) b := fun y hy hmem ↦
    Set.disjoint_left.1 (SpeedSupport.facts h).2.2.1
      (Ioo_subset_interior h.1 ha hb ⟨EReal.coe_lt_coe_iff.1 hmem.1, EReal.coe_lt_coe_iff.1 hmem.2⟩) hy
  have hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I := by
    rintro y (hy | hy)
    · exact EReal.coe_injective hy ▸ subset_closure ha
    · exact EReal.coe_injective hy ▸ subset_closure hb
  -- the mean exit time is the integral of the Green function
  have hfin : ∀ᵐ w ∂W x, timeToENNReal (firstHitTimePair (a : EReal) b (TraceContinuity.changed ν w).1) < ∞ := by
    refine ae_lt_top (measurable_timeToENNReal.comp ((HitEvents.hit_pair a b).measurable'.comp (TraceContinuity.meas ν))) ?_
    have hp := ExitPotential.potential h hW hax' hxb' hc hd (f := fun _ ↦ 1) measurable_const
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one, Internal.Feller.lebesgueNNReal_coe_lt] at hp
    rw [hp]
    exact (lintegral_green_lt_top h hmem ha hb hab hax hxb).ne
  filter_upwards [hfin, TraceExit.exit h hW hax' hxb' hc hd, BrownianLevels.start hW x] with w hT hex hlev
  have hT' : firstHitTimePair (a : EReal) b (TraceContinuity.changed ν w).1 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun he ↦ ?_
    rw [he] at hT
    exact lt_irrefl _ hT
  have hH : firstHitTimePair a b w.1 < ⊤ := by
    obtain ⟨t, ht⟩ := hlev.2.2 a
    exact (min_le_left _ _).trans_lt ((sInf_le ⟨t, ht, rfl⟩ : firstHitTime a w.1 ≤ t).trans_lt (WithTop.coe_lt_top t))
  have hpos := hex.2.2 hT'.ne
  rw [firstHitTimePair_coe_ereal] at hpos
  constructor
  · intro hlt
    have hb' := ((firstHitTime_lt_iff_pair w.2 hab.ne).1 hlt).2
    rw [hb'] at hpos
    exact ((firstHitTime_lt_iff_pair (TraceContinuity.changed ν w).2 (EReal.coe_injective.ne hab.ne)).2 ⟨hT', hpos⟩).trans_le le_top
  · intro htop
    have hlt : firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 < firstHitTime (a : EReal) (TraceContinuity.changed ν w).1 := by
      rw [htop]
      rwa [firstHitTimePair, htop, min_eq_right le_top] at hT'
    have hb' := ((firstHitTime_lt_iff_pair (TraceContinuity.changed ν w).2 (EReal.coe_injective.ne hab.ne)).1 hlt).2
    exact (firstHitTime_lt_iff_pair w.2 hab.ne).2 ⟨hH, EReal.coe_injective (hpos.symm.trans hb')⟩

/-- The time-changed Brownian motion started at an interior point of `I` hits every point of `I`
with positive probability. -/
private lemma measure_hit_ne_zero (h : SpeedSupport.Base I ν) (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞)
    (hW : IsRealBrownianFamily W) {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ I) :
    W x {w | firstHitTime (y : EReal) (TraceContinuity.changed ν w).1 < ⊤} ≠ 0 := by
  have hprob : IsProbabilityMeasure (W x) := (hW x).isGaussianProcess.isProbabilityMeasure
  intro h0
  have hnot : ∀ᵐ w ∂W x, firstHitTime (y : EReal) (TraceContinuity.changed ν w).1 = ⊤ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact not_lt_top_iff.1 hw
  obtain ⟨l, r, hxlr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hx)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · -- a barrier below the start
    obtain ⟨a, hla, hax⟩ := exists_between hxlr.1
    have ha : a ∈ I := interior_subset (hlr ⟨hla, hax.trans hxlr.2⟩)
    have hup := FiniteGreen.upper hW (hax.trans hxy) hax.le hxy.le
    have hz : W x {w | firstHitTime y w.1 < firstHitTime a w.1} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hnot, ae_exit h hmem hW ha hy (hax.trans hxy) hax.le hxy.le] with w hw hex hlt
      exact (hex.1 hlt).ne hw
    rw [Measure.real, hz, ENNReal.toReal_zero] at hup
    exact (div_pos (sub_pos.2 hax) (sub_pos.2 (hax.trans hxy))).ne hup
  · obtain ⟨w, hw, hw0⟩ := (hnot.and (TraceContinuity.paths h hW (subset_closure (interior_subset hx)))).exists
    have hle : firstHitTime (x : EReal) (TraceContinuity.changed ν w).1 ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := sInf_le ⟨0, hw0.1, rfl⟩
    exact (hle.trans_lt (WithTop.coe_lt_top 0)).ne hw
  · -- a barrier above the start
    obtain ⟨b, hxb, hbr⟩ := exists_between hxlr.2
    have hb : b ∈ I := interior_subset (hlr ⟨hxlr.1.trans hxb, hbr⟩)
    have hup := FiniteGreen.upper hW (hyx.trans hxb) hyx.le hxb.le
    have hone : W x {w | firstHitTime b w.1 < firstHitTime y w.1} = 1 := by
      rw [← measure_univ (μ := W x)]
      refine measure_congr (eventuallyEqSet_univ.2 ?_)
      filter_upwards [hnot, ae_exit h hmem hW hy hb (hyx.trans hxb) hyx.le hxb.le] with w hw hex
      exact hex.2 hw
    rw [Measure.real, hone, ENNReal.toReal_one, eq_comm, div_eq_one_iff_eq (sub_pos.2 (hyx.trans hxb)).ne'] at hup
    linarith

/-! ### Regularity and uniqueness -/

/-- A diffusion in `I` which is a time-changed Brownian motion based on `ν` is regular, if the first
moment of `ν` is finite near the endpoints of `I` that belong to `I`. -/
theorem isRegularDiffusion {P : Kernel EReal (ContinuousPath EReal)} (h : SpeedSupport.Base I ν)
    (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞) (hP : IsDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    IsRegularDiffusion I P where
  toIsDiffusion := hP
  nonempty_interior := h.2.1
  measure_firstHitTime_ne_zero x hx y hy := by
    obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
    have hm : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (y : EReal) ω.1 < ⊤} :=
      measurableSet_lt (HitEvents.hit y).measurable' measurable_const
    rw [NaturalClock.law hν h hW (subset_closure (interior_subset hx)), Measure.map_apply (TraceContinuity.meas ν) hm]
    exact measure_hit_ne_zero h hmem hW hx hy

/-- A law on the continuous paths which is carried by one path is the unit mass at this path. -/
private lemma eq_dirac {μ : Measure (ContinuousPath EReal)} [IsProbabilityMeasure μ] {e : EReal} (h : ∀ᵐ ω ∂μ, ∀ t, ω.1 t = e) :
    μ = Measure.dirac ⟨fun _ ↦ e, continuous_const⟩ := by
  calc μ = μ.map id := Measure.map_id.symm
    _ = μ.map fun _ ↦ (⟨fun _ ↦ e, continuous_const⟩ : ContinuousPath EReal) :=
      Measure.map_congr (h.mono fun ω hω ↦ Subtype.ext (funext hω))
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

/-- Two diffusions in `I` which are time-changed Brownian motions based on the same measure are
equal, at all states of the extended line. -/
theorem unique {P Q : Kernel EReal (ContinuousPath EReal)} (h : SpeedSupport.Base I ν) (hP : IsDiffusion I P) (hQ : IsDiffusion I Q)
    (hPν : IsTimeChangeMeasure I P ν) (hQν : IsTimeChangeMeasure I Q ν) : P = Q := by
  have := hP.isMarkovKernel
  have := hQ.isMarkovKernel
  refine Kernel.ext fun e ↦ ?_
  by_cases he : e ∈ ((↑) '' I : Set EReal)
  · obtain ⟨x, hx, rfl⟩ := he
    obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
    rw [NaturalClock.law hPν h hW (subset_closure hx), NaturalClock.law hQν h hW (subset_closure hx)]
  · rw [eq_dirac (hP.ae_eq_of_notMem e he), eq_dirac (hQ.ae_eq_of_notMem e he)]

end TraceDiffusion

variable {I : Set ℝ}

/-- [kallenberg2021], Theorem 33.9 (ii): let `ν` be a measure on `ℝ`, equal to `0` outside the
closure of an interval `I`, with `ν [a, b] ∈ (0, ∞)` for `a < b` in the interior of `I`. Then the
Brownian motions with the time change based on `ν` form a regular diffusion in `I` on a natural
scale. The interval must fit the measure: an endpoint `e ∈ I` must be accessible, that is
`∫ |y - e| ν(dy) < ∞` near `e`; and a finite endpoint `e ∉ I` must be absorbing, that is, every
neighborhood of `e` has infinite mass. The laws `P_x` are determined, also for `x ∉ I`, where they
are carried by constant paths. -/
theorem existsUnique_isRegularDiffusion_of_measure (hI : I.OrdConnected) (hI₀ : (interior I).Nonempty) {ν : Measure ℝ} (hν₀ : ν (closure I)ᶜ = 0)
    (hν : ∀ a ∈ interior I, ∀ b ∈ interior I, a < b → 0 < ν (Set.Icc a b) ∧ ν (Set.Icc a b) < ∞)
    (hmem : ∀ e ∈ I \ interior I, ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞) (hnot : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet) :
    ∃! P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion I P ∧ IsOnNaturalScale I P ∧ IsTimeChangeMeasure I P ν := by
  have h : SpeedSupport.Base I ν := ⟨hI, hI₀, hν₀, hν⟩
  obtain ⟨P, hP, hPν⟩ := TraceMarkov.construct h hnot
  have hreg := TraceDiffusion.isRegularDiffusion h hmem hP hPν
  exact ⟨P, ⟨hreg, isOnNaturalScale_of_isTimeChangeMeasure hreg hPν, hPν⟩, fun Q hQ ↦
    TraceDiffusion.unique h hQ.1.toIsDiffusion hP hQ.2.2 hPν⟩

end Kallenberg.Internal.OneDimensionalDiffusions
