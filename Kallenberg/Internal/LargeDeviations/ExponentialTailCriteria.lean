/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Kallenberg.Internal.LargeDeviations.LargeDeviationExtendedReals
public import Kallenberg.Internal.LargeDeviations.LargeDeviationSampleMeans
public import Kallenberg.Internal.LargeDeviations.CramerTailAsymptotics
public import Kallenberg.Internal.LargeDeviations.EmpiricalMeasureEntropy
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Filter.Finite

/-! # Auxiliary results: Exponential decrease of tail probabilities

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

private lemma decreasesExponentially_congr_eventually {p q : ℕ → ℝ≥0∞}
    (h : p =ᶠ[atTop] q) : DecreasesExponentially p ↔ DecreasesExponentially q := by
  unfold DecreasesExponentially
  have hrate : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (p n)) =ᶠ[atTop]
      fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (q n) :=
    h.mono fun n hn ↦ by simp [hn]
  constructor
  · rintro ⟨c, hc, hlim⟩
    exact ⟨c, hc, Filter.Tendsto.congr' hrate hlim⟩
  · rintro ⟨c, hc, hlim⟩
    exact ⟨c, hc, Filter.Tendsto.congr' hrate.symm hlim⟩

private lemma exp_sub_one_div_monoOn (s : ℝ) :
    MonotoneOn (fun u : ℝ => (Real.exp (u * s) - 1) / u) (Set.Ioi 0) := by
  have hslope : MonotoneOn (slope Real.exp 0) (Set.univ \ {0}) :=
    convexOn_exp.slope_mono (Set.mem_univ (0 : ℝ))
  by_cases hs : s = 0
  · subst s
    intro u hu v hv huv
    simp
  · have hsne : s ≠ 0 := hs
    have hrel : ∀ w : ℝ, w ≠ 0 →
        (Real.exp (w * s) - 1) / w = slope Real.exp 0 (w * s) * s := by
      intro w hw
      have hws : w * s ≠ 0 := mul_ne_zero hw hsne
      rw [slope, vsub_eq_sub, sub_zero, Real.exp_zero]
      simp only [smul_eq_mul]
      field_simp [hw, hws]
    intro u hu v hv huv
    change (Real.exp (u * s) - 1) / u ≤ (Real.exp (v * s) - 1) / v
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hsu : u * s ≠ 0 := mul_ne_zero hu0 hsne
    have hsv : v * s ≠ 0 := mul_ne_zero hv0 hsne
    have hsu_mem : u * s ∈ Set.univ \ {0} := by simp [hsu]
    have hsv_mem : v * s ∈ Set.univ \ {0} := by simp [hsv]
    rw [hrel u hu0, hrel v hv0]
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · have huvs : v * s ≤ u * s := mul_le_mul_of_nonpos_right huv hneg.le
      have hle := hslope hsv_mem hsu_mem huvs
      exact mul_le_mul_of_nonpos_right hle hneg.le
    · have huvs : u * s ≤ v * s := mul_le_mul_of_nonneg_right huv hpos.le
      exact mul_le_mul_of_nonneg_right (hslope hsu_mem hsv_mem huvs) hpos.le

private lemma tendsto_exp_mul_sub_one_div (s : ℝ) :
    Tendsto (fun u : ℝ => (Real.exp (u * s) - 1) / u) (𝓝[>] 0) (𝓝 s) := by
  have hlin : HasDerivAt (fun u : ℝ => u * s) s 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
  have hder_comp := (Real.hasDerivAt_exp (0 * s)).comp (0 : ℝ) hlin
  have hder : HasDerivAt (fun u : ℝ => Real.exp (u * s)) s 0 := by
    simpa [Function.comp_def] using hder_comp
  have h := hder.tendsto_slope_zero_right
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [div_eq_inv_mul, smul_eq_mul]

private lemma abs_exp_mul_sub_one_div_le {s u ε : ℝ} (hu0 : 0 < u) (huε : u ≤ ε) (hε : 0 < ε) :
    |(Real.exp (u * s) - 1) / u| ≤ |s| + (1 / ε) * Real.exp (ε * s) := by
  by_cases hs : 0 ≤ s
  · have hus_nonneg : 0 ≤ u * s := mul_nonneg hu0.le hs
    have hexp_ge_one : 1 ≤ Real.exp (u * s) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hus_nonneg
    have hnonneg : 0 ≤ (Real.exp (u * s) - 1) / u := by
      exact div_nonneg (by linarith) hu0.le
    rw [abs_of_nonneg hnonneg]
    have hu_mem : u ∈ Set.Ioi (0 : ℝ) := hu0
    have hε_mem : ε ∈ Set.Ioi (0 : ℝ) := hε
    have hmono := exp_sub_one_div_monoOn s hu_mem hε_mem huε
    have hε_le : (Real.exp (ε * s) - 1) / ε ≤ (1 / ε) * Real.exp (ε * s) := by
      have hsub : Real.exp (ε * s) - 1 ≤ Real.exp (ε * s) := by linarith
      have hR : (1 / ε) * Real.exp (ε * s) = Real.exp (ε * s) / ε := by ring
      rw [hR]
      exact div_le_div_of_nonneg_right hsub hε.le
    have hnonneg_s : 0 ≤ |s| := abs_nonneg s
    exact hmono.trans (hε_le.trans (le_add_of_nonneg_left hnonneg_s))
  · have hslt : s < 0 := lt_of_not_ge hs
    have hus_neg : u * s < 0 := mul_neg_of_pos_of_neg hu0 hslt
    have hexp_lt_one : Real.exp (u * s) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hus_neg
    have hneg : (Real.exp (u * s) - 1) / u < 0 := div_neg_of_neg_of_pos (by linarith) hu0
    rw [abs_of_neg hneg]
    have hle1 : -((Real.exp (u * s) - 1) / u) ≤ -s := by
      have h := Real.add_one_le_exp (u * s)
      have hnum : 1 - Real.exp (u * s) ≤ -u * s := by linarith
      have hrewrite : -((Real.exp (u * s) - 1) / u) = (1 - Real.exp (u * s)) / u := by ring
      rw [hrewrite]
      calc (1 - Real.exp (u * s)) / u ≤ (-u * s) / u := by
            exact div_le_div_of_nonneg_right hnum hu0.le
        _ = -s := by field_simp [hu0.ne']
    have h_abs : |s| = -s := abs_of_neg hslt
    rw [h_abs]
    have hsecond_nonneg : 0 ≤ (1 / ε) * Real.exp (ε * s) := by positivity
    linarith

private lemma max_exp_mul_sub_one_div_le {s u ε : ℝ} (hu0 : 0 < u) (huε : u ≤ ε) (hε : 0 < ε) :
    max ((Real.exp (u * s) - 1) / u) 0 ≤ (1 / ε) * Real.exp (ε * s) := by
  by_cases hs : 0 ≤ s
  · have hexp_ge_one : 1 ≤ Real.exp (u * s) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hu0.le hs)
    have hnonneg : 0 ≤ (Real.exp (u * s) - 1) / u :=
      div_nonneg (by linarith) hu0.le
    rw [max_eq_left hnonneg]
    have hmono := exp_sub_one_div_monoOn s hu0 hε huε
    have hε_le : (Real.exp (ε * s) - 1) / ε ≤ (1 / ε) * Real.exp (ε * s) := by
      have hsub : Real.exp (ε * s) - 1 ≤ Real.exp (ε * s) := by linarith
      have hR : (1 / ε) * Real.exp (ε * s) = Real.exp (ε * s) / ε := by ring
      rw [hR]
      exact div_le_div_of_nonneg_right hsub hε.le
    exact hmono.trans hε_le
  · have hslt : s < 0 := lt_of_not_ge hs
    have hus_neg : u * s < 0 := mul_neg_of_pos_of_neg hu0 hslt
    have hexp_lt_one : Real.exp (u * s) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hus_neg
    have hneg : (Real.exp (u * s) - 1) / u < 0 := div_neg_of_neg_of_pos (by linarith) hu0
    rw [max_eq_right hneg.le]
    positivity

private lemma abs_exp_mul_sub_one_div_le_const {s u ε : ℝ} (hu0 : 0 < u) (huε : u ≤ ε) (hε : 0 < ε) :
    |(Real.exp (u * s) - 1) / u| ≤ 1 / u + (1 / ε) * Real.exp (ε * s) := by
  by_cases hs : 0 ≤ s
  · have hbound := max_exp_mul_sub_one_div_le (s := s) hu0 huε hε
    have hexp_ge_one : 1 ≤ Real.exp (u * s) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hu0.le hs)
    have hnonneg : 0 ≤ (Real.exp (u * s) - 1) / u := div_nonneg (by linarith) hu0.le
    rw [abs_of_nonneg hnonneg]
    exact (max_eq_left hnonneg ▸ hbound).trans (le_add_of_nonneg_left (one_div_nonneg.mpr hu0.le))
  · have hslt : s < 0 := lt_of_not_ge hs
    have hus_neg : u * s < 0 := mul_neg_of_pos_of_neg hu0 hslt
    have hexp_lt_one : Real.exp (u * s) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hus_neg
    have hneg : (Real.exp (u * s) - 1) / u < 0 := div_neg_of_neg_of_pos (by linarith) hu0
    rw [abs_of_neg hneg]
    have hrewrite : -((Real.exp (u * s) - 1) / u) = (1 - Real.exp (u * s)) / u := by ring
    rw [hrewrite]
    have hnum : 1 - Real.exp (u * s) ≤ 1 := by
      have hpos : 0 < Real.exp (u * s) := Real.exp_pos _
      linarith
    have hle : (1 - Real.exp (u * s)) / u ≤ 1 / u := by
      exact div_le_div_of_nonneg_right hnum hu0.le
    exact hle.trans (le_add_of_nonneg_right (by positivity))

private lemma integrable_exp_mul_sub_one_div {μ : Measure ℝ} [IsProbabilityMeasure μ] {x ε u : ℝ}
    (hε : 0 < ε) (hu0 : 0 < u) (huε : u ≤ ε)
    (hExpInt : Integrable (fun t : ℝ => Real.exp (ε * (t - x))) μ) :
    Integrable (fun t : ℝ => (Real.exp (u * (t - x)) - 1) / u) μ := by
  have hbound : Integrable (fun t : ℝ => 1 / u + (1 / ε) * Real.exp (ε * (t - x))) μ :=
    (integrable_const (μ := μ) (1 / u)).add (hExpInt.const_mul (1 / ε))
  refine Integrable.mono' hbound (by fun_prop : AEStronglyMeasurable (fun t : ℝ => (Real.exp (u * (t - x)) - 1) / u) μ) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact abs_exp_mul_sub_one_div_le_const hu0 huε hε

private lemma integrable_exp_mul_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {x ε u : ℝ}
    (hε : 0 < ε) (hu0 : 0 < u) (huε : u ≤ ε)
    (hExpInt : Integrable (fun t : ℝ => Real.exp (ε * (t - x))) μ) :
    Integrable (fun t : ℝ => Real.exp (u * (t - x))) μ := by
  have hH := integrable_exp_mul_sub_one_div (μ := μ) hε hu0 huε hExpInt
  have hEq : (fun t : ℝ => Real.exp (u * (t - x))) =
      fun t => u * ((Real.exp (u * (t - x)) - 1) / u) + 1 := by
    funext t
    field_simp [hu0.ne']
    ring
  rw [hEq]
  exact (hH.const_mul u).add (integrable_const 1)

private lemma integral_exp_mul_sub_one_div_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {x u : ℝ}
    (hExpInt : Integrable (fun t : ℝ => Real.exp (u * (t - x))) μ) :
    ∫ t, (Real.exp (u * (t - x)) - 1) / u ∂μ =
      (∫ t, Real.exp (u * (t - x)) ∂μ - 1) / u := by
  have hEq : (fun t : ℝ => (Real.exp (u * (t - x)) - 1) / u) =
      fun t => u⁻¹ * (Real.exp (u * (t - x)) - 1) := by
    funext t
    ring
  rw [hEq, integral_const_mul]
  rw [integral_sub hExpInt (integrable_const (μ := μ) 1)]
  have hconst : ∫ t : ℝ, (1 : ℝ) ∂μ = 1 := by
    simp
  rw [hconst]
  ring

private lemma lintegral_pos_part_sub_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ0 : Ω → ℝ} (hξ0 : AEMeasurable ξ0 P)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-ξ0 ω) ∂P = ⊤) {x : ℝ} :
    ∫⁻ t, ENNReal.ofReal (max (x - t) 0) ∂(P.map ξ0) = ⊤ := by
  let μ : Measure ℝ := P.map ξ0
  have hnegμ : ∫⁻ t, ENNReal.ofReal (-t) ∂μ = ⊤ := by
    rw [show μ = P.map ξ0 from rfl, lintegral_map' (by fun_prop) hξ0, hneg]
  let I : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (max (x - t) 0) ∂μ
  have hpoint : ∀ t : ℝ, ENNReal.ofReal (-t) ≤
      ENNReal.ofReal (max (x - t) 0) + ENNReal.ofReal |x| := by
    intro t
    by_cases ht : 0 ≤ -t
    · have hreal : -t ≤ max (x - t) 0 + |x| := by
        have hxle : -|x| ≤ x := neg_abs_le x
        have hxt : x - t ≤ max (x - t) 0 := le_max_left _ _
        linarith
      calc ENNReal.ofReal (-t) ≤ ENNReal.ofReal (max (x - t) 0 + |x|) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (max (x - t) 0) + ENNReal.ofReal |x| :=
            ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg x)
    · have hnonpos : -t ≤ 0 := le_of_not_ge ht
      rw [ENNReal.ofReal_of_nonpos hnonpos]
      exact zero_le
  have hint_le : ⊤ ≤ I + ENNReal.ofReal |x| := by
    calc (⊤ : ℝ≥0∞) = ∫⁻ t, ENNReal.ofReal (-t) ∂μ := hnegμ.symm
      _ ≤ ∫⁻ t, (ENNReal.ofReal (max (x - t) 0) + ENNReal.ofReal |x|) ∂μ :=
          lintegral_mono hpoint
      _ = I + ENNReal.ofReal |x| := by
          dsimp [I]
          rw [lintegral_add_left (by fun_prop), lintegral_const]
          simp
  by_contra hIne
  have hIlt : I < ⊤ := lt_top_iff_ne_top.mpr hIne
  have hsumlt : I + ENNReal.ofReal |x| < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hIlt, ENNReal.ofReal_lt_top⟩
  exact (not_lt_of_ge hint_le) hsumlt

private lemma cumulantTransform_lt_top_of_lt_essSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop
      (𝓝 (-cumulantTransform (P.map (ξ 0)) x)))
    (hxb : (x : EReal) < essSup (fun ω ↦ (ξ 0 ω : EReal)) P) :
    cumulantTransform (P.map (ξ 0)) x < ⊤ := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hq_pos : 0 < P {ω | x ≤ ξ 0 ω} := by
    by_contra hnot
    have hzero : P {ω | x ≤ ξ 0 ω} = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hae_not : ∀ᵐ ω ∂P, ¬ (x ≤ ξ 0 ω) := by
      rw [MeasureTheory.ae_iff]
      simpa using hzero
    have hae_le : ∀ᵐ ω ∂P, (ξ 0 ω : EReal) ≤ (x : EReal) := by
      filter_upwards [hae_not] with ω hω
      exact EReal.coe_le_coe_iff.mpr (le_of_not_ge hω)
    have hle_ess : essSup (fun ω ↦ (ξ 0 ω : EReal)) P ≤ (x : EReal) :=
      essSup_le_of_ae_le _ hae_le
    exact (not_lt_of_ge hle_ess) hxb
  have hrate_le : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (P {ω | x ≤ ξ 0 ω}) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω}) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hpow := pow_le_measure_le_sampleMean hξ hident hn x
    have hlog := ENNReal.log_le_log hpow
    rw [ENNReal.log_pow] at hlog
    have hcoef_nonneg : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hlog hcoef_nonneg
    have hleft : (((n : ℝ)⁻¹ : ℝ) : EReal) * ((n : EReal) * ENNReal.log (P {ω | x ≤ ξ 0 ω})) =
        ENNReal.log (P {ω | x ≤ ξ 0 ω}) :=
      inv_natCast_mul_natCast_mul hn _
    rwa [hleft] at hmul
  have hliminf := le_liminf_of_le (by isBoundedDefault) hrate_le
  rw [hlim.liminf_eq] at hliminf
  have hlog_bot : (⊥ : EReal) < ENNReal.log (P {ω | x ≤ ξ 0 ω}) :=
    ENNReal.bot_lt_log_iff.mpr hq_pos
  have hne_bot_neg : -cumulantTransform (P.map (ξ 0)) x ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le hlog_bot hliminf)
  have hne_top : cumulantTransform (P.map (ξ 0)) x ≠ ⊤ := by
    intro htop
    apply hne_bot_neg
    simp [htop]
  exact lt_top_iff_ne_top.mpr hne_top

private lemma decreasesExponentially_iff_tendsto_neg {p : ℕ → ℝ≥0∞} {L : EReal}
    (hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (p n)) atTop (𝓝 (-L))) :
    DecreasesExponentially p ↔ 0 < L ∧ L < ⊤ := by
  unfold DecreasesExponentially
  constructor
  · rintro ⟨c, hc, hlimc⟩
    have heq : -L = ((-c : ℝ) : EReal) := tendsto_nhds_unique hlim hlimc
    have hLeq : L = (c : EReal) := by
      have := congrArg Neg.neg heq
      simpa using this
    rw [hLeq]
    exact ⟨EReal.coe_lt_coe_iff.mpr hc, EReal.coe_lt_top c⟩
  · rintro ⟨hpos, htop⟩
    have hne_top : L ≠ ⊤ := ne_of_lt htop
    have hne_bot : L ≠ ⊥ := ne_bot_of_gt (lt_trans EReal.bot_lt_zero hpos)
    set c : ℝ := L.toReal with hcdef
    have hL_eq : (c : EReal) = L := EReal.coe_toReal hne_top hne_bot
    have hc_pos : 0 < c := by
      have h : (0 : EReal) < (c : EReal) := by rwa [hL_eq]
      exact EReal.coe_lt_coe_iff.mp h
    have hneg_eq : ((-c : ℝ) : EReal) = -L := by
      rw [EReal.coe_neg, hL_eq]
    refine ⟨c, hc_pos, ?_⟩
    rw [hneg_eq]
    exact hlim

private lemma exists_pos_cumulantFunction_lt_top_of_cumulantTransform_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ0 : Ω → ℝ} (hξ0 : AEMeasurable ξ0 P) {x : ℝ}
    (hx : (Integrable ξ0 P ∧ ∫ ω, ξ0 ω ∂P < x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ0 ω) ∂P = ⊤))
    (hpos : 0 < cumulantTransform (P.map ξ0) x) :
    ∃ u : ℝ, 0 < u ∧ cumulantFunction (P.map ξ0) u < ⊤ := by
  let μ : Measure ℝ := P.map ξ0
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hneg_lt0 : -cumulantTransform μ x < (0 : EReal) := by
    simpa using (EReal.neg_lt_zero).2 hpos
  have hneg_eq := neg_cumulantTransform_eq_iInf_log_lintegral_exp μ x
  rw [hneg_eq] at hneg_lt0
  obtain ⟨u, hu_log_lt⟩ := iInf_lt_iff.mp hneg_lt0
  let φ : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ
  have hφ_lt_one : φ < 1 := ENNReal.log_lt_zero_iff.mp hu_log_lt
  have hu_pos : 0 < u := by
    by_contra hnot
    have hu_le : u ≤ 0 := le_of_not_gt hnot
    have hge_one : 1 ≤ φ := by
      rcases hx with ⟨hInt, hmean⟩ | ⟨_, hneg⟩
      · exact one_le_lintegral_exp_mul_sub hInt hmean.le hu_le
      · by_cases hu0 : u = 0
        · subst u
          have hφ_eq : φ = 1 := by
            dsimp [φ]
            simp
          exact le_of_eq hφ_eq.symm
        · have hu_neg : u < 0 := lt_of_le_of_ne hu_le hu0
          let a : ℝ := -u
          have ha : 0 < a := by dsimp [a]; linarith
          have htop := lintegral_exp_neg_mul_eq_top hξ0 hneg ha
          have hscale := lintegral_exp_mul_sub μ u x
          have hueq : u = -a := by dsimp [a]; ring
          change 1 ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ
          rw [hscale, hueq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
          exact le_top
    exact not_lt_of_ge hge_one hφ_lt_one
  have hφ_lt_top : φ < ⊤ := lt_trans hφ_lt_one (by simp)
  let J : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (Real.exp (u * t)) ∂μ
  have hJ_lt_top : J < ⊤ := by
    have hscale := lintegral_exp_mul_sub μ u x
    have hprod_lt : ENNReal.ofReal (Real.exp (-(u * x))) * J < ⊤ := by
      have htmp : (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ) < ⊤ := hφ_lt_top
      rw [hscale] at htmp
      simpa [J] using htmp
    have hfac : ENNReal.ofReal (Real.exp (-(u * x))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, hJ⟩ | hfac0 | hJ0
    · exact hJ
    · exact (hfac hfac0).elim
    · rw [hJ0]
      exact ENNReal.zero_lt_top
  have hcum : cumulantFunction μ u < ⊤ := by
    rw [cumulantFunction_eq_log_lintegral_exp_mul]
    exact ENNReal.log_lt_top_iff.mpr hJ_lt_top
  exact ⟨u, hu_pos, hcum⟩

private lemma cumulantTransform_pos_of_finite_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {x ε : ℝ}
    (hε : 0 < ε) (hExpInt : Integrable (fun t : ℝ => Real.exp (ε * (t - x))) μ)
    (hInt : Integrable (fun t : ℝ => t) μ) (hmean : ∫ t, t ∂μ < x) :
    0 < cumulantTransform μ x := by
  let F : ℝ → ℝ → ℝ := fun u t => (Real.exp (u * (t - x)) - 1) / u
  let bound : ℝ → ℝ := fun t => |t - x| + (1 / ε) * Real.exp (ε * (t - x))
  have hIntS : Integrable (fun t : ℝ => t - x) μ := by
    have h := hInt.sub (integrable_const (μ := μ) x)
    convert h using 1
  have hIntAbs : Integrable (fun t : ℝ => |t - x|) μ := by
    simpa using hIntS.abs
  have hBoundInt : Integrable bound μ :=
    hIntAbs.add (hExpInt.const_mul (1 / ε))
  have hF_meas : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F u) μ :=
    Filter.Eventually.of_forall fun u => by
      dsimp [F]
      fun_prop
  have hu_le_eventually : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), u ≤ ε :=
    ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).mono fun u hu ↦ hu.le
  have h_bound : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖F u t‖ ≤ bound t := by
    filter_upwards [self_mem_nhdsWithin, hu_le_eventually] with u hu0 huε
    filter_upwards with t
    dsimp [F, bound]
    exact abs_exp_mul_sub_one_div_le hu0 huε hε
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun u : ℝ => F u t) (𝓝[>] (0 : ℝ)) (𝓝 (t - x)) :=
    Filter.Eventually.of_forall fun t => tendsto_exp_mul_sub_one_div (t - x)
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun t => t - x)
    bound hF_meas h_bound hBoundInt h_lim
  have hlim_val : ∫ t, (t - x) ∂μ = (∫ t, t ∂μ) - x := by
    rw [integral_sub hInt (integrable_const (μ := μ) x)]
    have hc : ∫ _t : ℝ, x ∂μ = x := by
      rw [integral_const]
      simp
    rw [hc]
  have hlim_neg : ∫ t, (t - x) ∂μ < 0 := by
    rw [hlim_val]
    linarith
  have hev_neg : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ∫ t, F u t ∂μ < 0 :=
    hDCT.eventually (isOpen_Iio.mem_nhds hlim_neg)
  have hev_all : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), 0 < u ∧ u ≤ ε ∧ ∫ t, F u t ∂μ < 0 := by
    filter_upwards [self_mem_nhdsWithin, hu_le_eventually, hev_neg] with u hu0 huε hneg
    exact ⟨hu0, huε, hneg⟩
  obtain ⟨u, hu0, huε, hneg⟩ := hev_all.exists
  have hExp_u : Integrable (fun t : ℝ => Real.exp (u * (t - x))) μ :=
    integrable_exp_mul_of_le hε hu0 huε hExpInt
  have hIntEq := integral_exp_mul_sub_one_div_eq (x := x) (u := u) (μ := μ) hExp_u
  have hreal_lt_one : ∫ t, Real.exp (u * (t - x)) ∂μ < 1 := by
    have h := hneg
    dsimp [F] at h
    rw [hIntEq] at h
    have hmul := (div_lt_iff₀ hu0).mp h
    linarith
  have hφ_lt_one : ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ < 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hExp_u
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_one.mpr hreal_lt_one
  have hneg_lt : -cumulantTransform μ x < 0 := by
    rw [neg_cumulantTransform_eq_iInf_log_lintegral_exp]
    exact lt_of_le_of_lt
      (iInf_le (fun u : ℝ => ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ)) u)
      (ENNReal.log_lt_zero_iff.mpr hφ_lt_one)
  exact EReal.neg_lt_zero.mp hneg_lt

private lemma cumulantTransform_pos_of_mean_neg_infty {μ : Measure ℝ} [IsProbabilityMeasure μ] {x ε : ℝ}
    (hε : 0 < ε) (hExpInt : Integrable (fun t : ℝ => Real.exp (ε * (t - x))) μ)
    (hneg : ∫⁻ t, ENNReal.ofReal (-t) ∂μ = ⊤) :
    0 < cumulantTransform μ x := by
  have hneg_pos : ∫⁻ t, ENNReal.ofReal (max (x - t) 0) ∂μ = ⊤ := by
    have h := lintegral_pos_part_sub_eq_top (P := μ) (ξ0 := fun t : ℝ => t)
      measurable_id.aemeasurable (by simpa using hneg) (x := x)
    simpa using h
  let u : ℕ → ℝ := fun n => ε / ((n : ℝ) + 1)
  have hu_pos : ∀ n : ℕ, 0 < u n := by
    intro n
    dsimp [u]
    positivity
  have hu_le : ∀ n : ℕ, u n ≤ ε := by
    intro n
    dsimp [u]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn_pos]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hε]
  have hu_antitone : Antitone u := by
    intro n m hnm
    dsimp [u]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hm_pos hn_pos]
    have hle : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) := by
      have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    exact mul_le_mul_of_nonneg_left hle hε.le
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    have hconst : Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε) := tendsto_const_nhds
    have hmul := hconst.mul hinv
    simpa [u, div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hmul
  have hu_nhdsGT : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Filter.Eventually.of_forall hu_pos⟩
  let H : ℕ → ℝ → ℝ := fun n t => (Real.exp (u n * (t - x)) - 1) / u n
  let G : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (max (-(H n t)) 0)
  let Ginf : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (max (x - t) 0)
  have hG_meas : ∀ n : ℕ, AEMeasurable (G n) μ := by
    intro n
    exact (show Measurable (G n) by
      dsimp [G, H]
      fun_prop).aemeasurable
  have hG_mono : ∀ᵐ t ∂μ, Monotone (fun n : ℕ => G n t) := by
    filter_upwards with t
    intro n m hnm
    have hHle : H m t ≤ H n t :=
      exp_sub_one_div_monoOn (t - x) (hu_pos m) (hu_pos n) (hu_antitone hnm)
    dsimp [G]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (le_trans (neg_le_neg hHle) (le_max_left _ _)) (le_max_right _ _)
  have hG_tendsto : ∀ᵐ t ∂μ, Tendsto (fun n : ℕ => G n t) atTop (𝓝 (Ginf t)) := by
    filter_upwards with t
    have hHlim : Tendsto (fun n : ℕ => H n t) atTop (𝓝 (t - x)) := by
      have h := (tendsto_exp_mul_sub_one_div (t - x)).comp hu_nhdsGT
      simpa [H, Function.comp_def] using h
    have hmaxlim : Tendsto (fun n : ℕ => max (-(H n t)) 0) atTop (𝓝 (max (-(t - x)) 0)) :=
      ((continuous_id.neg.max continuous_const).tendsto (t - x)).comp hHlim
    have hGlim : Tendsto (fun n : ℕ => G n t) atTop (𝓝 (ENNReal.ofReal (max (-(t - x)) 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hmaxlim
    simpa [G, Ginf, neg_sub] using hGlim
  have hlinlim := lintegral_tendsto_of_tendsto_of_monotone hG_meas hG_mono hG_tendsto
  have hGinf_int : ∫⁻ t, Ginf t ∂μ = ⊤ := by
    simpa [Ginf] using hneg_pos
  rw [hGinf_int] at hlinlim
  let C : ℝ := ∫ t, (1 / ε) * Real.exp (ε * (t - x)) ∂μ
  have hCfun_int : Integrable (fun t : ℝ => (1 / ε) * Real.exp (ε * (t - x))) μ :=
    hExpInt.const_mul (1 / ε)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact integral_nonneg fun t => by positivity
  have hbig : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C + 1) < ∫⁻ t, G n t ∂μ :=
    hlinlim.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)
  obtain ⟨n, hn_big⟩ := hbig.exists
  let pos : ℝ → ℝ := fun t => max (H n t) 0
  let neg : ℝ → ℝ := fun t => max (-(H n t)) 0
  have hH_int : Integrable (H n) μ :=
    integrable_exp_mul_sub_one_div (μ := μ) hε (hu_pos n) (hu_le n) hExpInt
  have hpos_int : Integrable pos μ := hH_int.pos_part
  have hneg_int : Integrable neg μ := hH_int.neg_part
  have hneg_lin_eq : ENNReal.ofReal (∫ t, neg t ∂μ) = ∫⁻ t, G n t ∂μ := by
    simpa [G, neg, H] using
      (ofReal_integral_eq_lintegral_ofReal hneg_int
        (Eventually.of_forall fun t => le_max_right (-(H n t)) 0))
  have hneg_gt : C + 1 < ∫ t, neg t ∂μ := by
    rw [← hneg_lin_eq] at hn_big
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hn_big
  have hpos_le_C : ∫ t, pos t ∂μ ≤ C := by
    have hmono : ∀ᵐ t ∂μ, pos t ≤ (1 / ε) * Real.exp (ε * (t - x)) := by
      filter_upwards with t
      dsimp [pos, H, u]
      exact max_exp_mul_sub_one_div_le (s := t - x) (hu_pos n) (hu_le n) hε
    have h := integral_mono_ae hpos_int hCfun_int hmono
    simpa [C] using h
  have hdecomp : H n = fun t => pos t - neg t := by
    funext t
    dsimp [pos, neg]
    by_cases ht : 0 ≤ H n t
    · have hneg_nonpos : -(H n t) ≤ 0 := by linarith
      rw [max_eq_left ht, max_eq_right hneg_nonpos]
      ring
    · have hlt : H n t ≤ 0 := le_of_not_ge ht
      have hneg_nonneg : 0 ≤ -(H n t) := by linarith
      rw [max_eq_right hlt, max_eq_left hneg_nonneg]
      ring
  have hH_integral : ∫ t, H n t ∂μ = ∫ t, pos t ∂μ - ∫ t, neg t ∂μ := by
    rw [hdecomp, integral_sub hpos_int hneg_int]
  have hH_neg : ∫ t, H n t ∂μ < 0 := by
    rw [hH_integral]
    linarith
  have hExp_n : Integrable (fun t : ℝ => Real.exp (u n * (t - x))) μ :=
    integrable_exp_mul_of_le hε (hu_pos n) (hu_le n) hExpInt
  have hIntEq := integral_exp_mul_sub_one_div_eq (x := x) (u := u n) (μ := μ) hExp_n
  have hreal_lt_one : ∫ t, Real.exp (u n * (t - x)) ∂μ < 1 := by
    have h := hH_neg
    dsimp [H] at h
    rw [hIntEq] at h
    have hmul := (div_lt_iff₀ (hu_pos n)).mp h
    linarith
  have hφ_lt_one : ∫⁻ t, ENNReal.ofReal (Real.exp (u n * (t - x))) ∂μ < 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hExp_n
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_one.mpr hreal_lt_one
  have hneg_lt : -cumulantTransform μ x < 0 := by
    rw [neg_cumulantTransform_eq_iInf_log_lintegral_exp]
    exact lt_of_le_of_lt
      (iInf_le (fun w : ℝ => ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (w * (t - x))) ∂μ)) (u n))
      (ENNReal.log_lt_zero_iff.mpr hφ_lt_one)
  exact EReal.neg_lt_zero.mp hneg_lt

private lemma cumulantTransform_pos_of_exists_pos_cumulantFunction_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ0 : Ω → ℝ} (hξ0 : AEMeasurable ξ0 P) {x : ℝ}
    (hx : (Integrable ξ0 P ∧ ∫ ω, ξ0 ω ∂P < x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ0 ω) ∂P = ⊤))
    {ε : ℝ} (hε : 0 < ε) (hΛ : cumulantFunction (P.map ξ0) ε < ⊤) :
    0 < cumulantTransform (P.map ξ0) x := by
  let μ : Measure ℝ := P.map ξ0
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hIlt : (∫⁻ t, ENNReal.ofReal (Real.exp (ε * t)) ∂μ) < ⊤ := by
    rw [cumulantFunction_eq_log_lintegral_exp_mul] at hΛ
    exact ENNReal.log_lt_top_iff.mp hΛ
  have hIntExp : Integrable (fun t : ℝ => Real.exp (ε * t)) μ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ne_of_lt hIlt
  have hExpInt : Integrable (fun t : ℝ => Real.exp (ε * (t - x))) μ := by
    have h := hIntExp.const_mul (Real.exp (-(ε * x)))
    convert h using 1
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  rcases hx with ⟨hInt, hmean⟩ | ⟨_, hneg⟩
  · have hIntId : Integrable (fun t : ℝ => t) μ := by
      rw [show μ = P.map ξ0 from rfl]
      exact (integrable_map_measure aestronglyMeasurable_id hξ0).2 (by simpa [Function.comp_def] using hInt)
    have hmeanμ : ∫ t, t ∂μ < x := by
      have hlaw : HasLaw ξ0 μ P := ⟨hξ0, rfl⟩
      rw [← hlaw.integral_eq]
      exact hmean
    exact cumulantTransform_pos_of_finite_mean hε hExpInt hIntId hmeanμ
  · have hnegμ : ∫⁻ t, ENNReal.ofReal (-t) ∂μ = ⊤ := by
      rw [show μ = P.map ξ0 from rfl, lintegral_map' (by fun_prop) hξ0]
      exact hneg
    exact cumulantTransform_pos_of_mean_neg_infty hε hExpInt hnegμ

/-- [kallenberg2021], Corollary 24.4 (ii): let `b` be the essential supremum of `ξ 0`, which may be
`∞`. The probabilities `P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ b}` decrease exponentially iff
`0 < P {ξ 0 = b} < 1`. Here the rate must be finite: if `P {ξ 0 = b} = 0`, all these probabilities
vanish for `n ≥ 1`, and this does not count as an exponential decrease. No assumption on the mean is
needed for this endpoint assertion. -/
theorem decreasesExponentially_measure_essSup_le_sampleMean_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {b : EReal}
    (hb : essSup (fun ω ↦ (ξ 0 ω : EReal)) P = b) :
    (DecreasesExponentially (fun n ↦ P {ω | b ≤ ((sampleMean ξ n ω : ℝ) : EReal)}) ↔
      0 < P {ω | (ξ 0 ω : EReal) = b} ∧ P {ω | (ξ 0 ω : EReal) = b} < 1) ∧
      (P {ω | (ξ 0 ω : EReal) = b} = 0 → ∀ n : ℕ, 1 ≤ n → P {ω | b ≤ ((sampleMean ξ n ω : ℝ) : EReal)} = 0) := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hle_f : ∀ᵐ ω ∂P, (ξ 0 ω : EReal) ≤ b := by
    rw [← hb]
    exact ae_le_essSup
  have hb_ne_bot : b ≠ ⊥ := by
    intro hbot
    have hle_bot : ∀ᵐ ω ∂P, (ξ 0 ω : EReal) ≤ (⊥ : EReal) := by simpa [hbot] using hle_f
    have hzero : P {ω | ¬ (ξ 0 ω : EReal) ≤ (⊥ : EReal)} = 0 := MeasureTheory.ae_iff.mp hle_bot
    have hset : {ω | ¬ (ξ 0 ω : EReal) ≤ (⊥ : EReal)} = Set.univ := by
      ext ω
      simp
    rw [hset, measure_univ] at hzero
    exact one_ne_zero hzero
  induction b using EReal.rec with
  | bot => exact (hb_ne_bot rfl).elim
  | top =>
      have hq0 : P {ω | (ξ 0 ω : EReal) = (⊤ : EReal)} = 0 := by
        have hset : {ω | (ξ 0 ω : EReal) = (⊤ : EReal)} = ∅ := by
          ext ω
          simp
        rw [hset, measure_empty]
      have hp0 : ∀ n : ℕ, P {ω | (⊤ : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)} = 0 := by
        intro n
        have hset : {ω | (⊤ : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)} = ∅ := by
          ext ω
          simp
        rw [hset, measure_empty]
      have hev : (fun n : ℕ ↦ P {ω | (⊤ : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)}) =ᶠ[atTop]
          fun n : ℕ ↦ (0 : ℝ≥0∞) ^ n := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
        rw [hp0 n]
        symm
        exact zero_pow (by omega)
      refine ⟨?_, ?_⟩
      · rw [decreasesExponentially_congr_eventually hev, decreasesExponentially_pow_iff]
        simp
      · intro _ n hn
        exact hp0 n
  | coe r =>
      have hle0 : ∀ᵐ ω ∂P, ξ 0 ω ≤ r := by
        filter_upwards [hle_f] with ω hω
        exact EReal.coe_le_coe_iff.mp hω
      have hq_real : P {ω | (ξ 0 ω : EReal) = (r : EReal)} = P {ω | ξ 0 ω = r} :=
        by simp only [EReal.coe_eq_coe_iff]
      have hev : (fun n : ℕ ↦ P {ω | (r : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)}) =ᶠ[atTop]
          fun n : ℕ ↦ (P {ω | (ξ 0 ω : EReal) = (r : EReal)}) ^ n := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
        have hevent : P {ω | (r : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)} =
            P {ω | r ≤ sampleMean ξ n ω} := by simp only [EReal.coe_le_coe_iff]
        rw [hevent, measure_le_sampleMean_eq_pow_of_ae_le hξ hident hle0 hn, hq_real]
      have hD : DecreasesExponentially (fun n : ℕ ↦ P {ω | (r : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)}) ↔
          0 < P {ω | (ξ 0 ω : EReal) = (r : EReal)} ∧ P {ω | (ξ 0 ω : EReal) = (r : EReal)} < 1 := by
        rw [decreasesExponentially_congr_eventually hev, decreasesExponentially_pow_iff]
      refine ⟨hD, ?_⟩
      intro hqzero n hn
      have hevent : P {ω | (r : EReal) ≤ ((sampleMean ξ n ω : ℝ) : EReal)} =
          P {ω | r ≤ sampleMean ξ n ω} := by simp only [EReal.coe_le_coe_iff]
      have hqreal0 : P {ω | ξ 0 ω = r} = 0 := by rw [← hq_real, hqzero]
      rw [hevent, measure_le_sampleMean_eq_pow_of_ae_le hξ hident hle0 hn, hqreal0]
      exact zero_pow (by omega)

/-- [kallenberg2021], Corollary 24.4 (ii), the other reading: if an exponential decrease only means
an upper bound `exp (-c n)` with `c > 0`, then the condition is `P {ξ 0 = b} < 1`, and the value `0`
is allowed. So the condition `P {ξ = b} ∈ (0, 1)` does not fit that reading, for instance for the
uniform law on `[0, 1]`. -/
theorem exists_measure_essSup_le_sampleMean_le_exp_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {b : ℝ}
    (hb : essSup (fun ω ↦ (ξ 0 ω : EReal)) P = b) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, P {ω | b ≤ sampleMean ξ n ω} ≤ ENNReal.ofReal (Real.exp (-c * n))) ↔ P {ω | ξ 0 ω = b} < 1 := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hle_f : ∀ᵐ ω ∂P, (ξ 0 ω : EReal) ≤ (b : EReal) := by
    rw [← hb]
    exact ae_le_essSup
  have hle0 : ∀ᵐ ω ∂P, ξ 0 ω ≤ b := by
    filter_upwards [hle_f] with ω hω
    exact EReal.coe_le_coe_iff.mp hω
  have hpow : ∀ n : ℕ, 1 ≤ n → P {ω | b ≤ sampleMean ξ n ω} = (P {ω | ξ 0 ω = b}) ^ n :=
    fun n hn ↦ measure_le_sampleMean_eq_pow_of_ae_le hξ hident hle0 hn
  constructor
  · rintro ⟨c, hc, hbound⟩
    have h1 := hbound 1
    have hp1 : P {ω | b ≤ sampleMean ξ 1 ω} = P {ω | ξ 0 ω = b} := by
      simpa using hpow 1 le_rfl
    rw [hp1] at h1
    have hexp_lt : Real.exp (-c * (1 : ℕ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
      linarith
    exact lt_of_le_of_lt h1 (ENNReal.ofReal_lt_one.mpr hexp_lt)
  · intro hqlt
    by_cases hq0 : P {ω | ξ 0 ω = b} = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro n
      rcases n with _ | n
      · have hle : P {ω | b ≤ sampleMean ξ 0 ω} ≤ 1 := by
          calc P {ω | b ≤ sampleMean ξ 0 ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using hle
      · have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        rw [hpow (n + 1) hn, hq0, zero_pow (by omega)]
        exact zero_le
    · have hqpos : 0 < P {ω | ξ 0 ω = b} := lt_of_le_of_ne zero_le (Ne.symm hq0)
      have hq_ne_top : P {ω | ξ 0 ω = b} ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hqlt le_top)
      set r : ℝ := (P {ω | ξ 0 ω = b}).toReal with hrdef
      have hq_eq : ENNReal.ofReal r = P {ω | ξ 0 ω = b} := ENNReal.ofReal_toReal hq_ne_top
      have hr_pos : 0 < r := ENNReal.toReal_pos hq0 hq_ne_top
      have hr_lt_one : r < 1 := by
        have h := ENNReal.ofReal_lt_one.mp (by rwa [hq_eq])
        exact h
      have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt_one
      refine ⟨-Real.log r, by linarith, ?_⟩
      intro n
      rcases n with _ | n
      · have hle : P {ω | b ≤ sampleMean ξ 0 ω} ≤ 1 := by
          calc P {ω | b ≤ sampleMean ξ 0 ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using hle
      · have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        rw [hpow (n + 1) hn, ← hq_eq, ← ENNReal.ofReal_pow hr_pos.le]
        apply ENNReal.ofReal_le_ofReal
        have hrexp : Real.exp (Real.log r) = r := Real.exp_log hr_pos
        have hpow_eq : r ^ (n + 1) = Real.exp ((↑(n + 1) : ℝ) * Real.log r) := by
          symm
          rw [Real.exp_nat_mul, hrexp]
        rw [hpow_eq]
        apply Real.exp_le_exp.mpr
        ring_nf
        exact le_rfl

/-- [kallenberg2021], Corollary 24.4 (i): let the mean `m` of `ξ 0` exist in `[-∞, ∞)`, and let `b`
be the essential supremum of `ξ 0`, in `(-∞, ∞]`. For `m < x < b`, the probabilities
`P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x}` decrease exponentially iff `Λ(ε) < ∞` for some `ε > 0`. -/
theorem decreasesExponentially_measure_le_sampleMean_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P < x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ∞ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ∞))
    (hxb : (x : EReal) < essSup (fun ω ↦ (ξ 0 ω : EReal)) P) :
    DecreasesExponentially (fun n ↦ P {ω | x ≤ sampleMean ξ n ω}) ↔ ∃ ε : ℝ, 0 < ε ∧ cumulantFunction (P.map (ξ 0)) ε < ⊤ := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hx_le : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ⊤) := by
    rcases hx with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr h
  have hlim := tendsto_log_measure_le_sampleMean hξ hident hx_le
  have hfin : cumulantTransform (P.map (ξ 0)) x < ⊤ :=
    cumulantTransform_lt_top_of_lt_essSup hξ hident hlim hxb
  trans (0 < cumulantTransform (P.map (ξ 0)) x ∧ cumulantTransform (P.map (ξ 0)) x < ⊤)
  · exact decreasesExponentially_iff_tendsto_neg hlim
  · constructor
    · rintro ⟨hpos, _⟩
      exact exists_pos_cumulantFunction_lt_top_of_cumulantTransform_pos (hident 0).aemeasurable_fst hx hpos
    · rintro ⟨ε, hε, hΛ⟩
      exact ⟨cumulantTransform_pos_of_exists_pos_cumulantFunction_lt_top (hident 0).aemeasurable_fst hx hε hΛ, hfin⟩

end Kallenberg.Internal.LargeDeviations
