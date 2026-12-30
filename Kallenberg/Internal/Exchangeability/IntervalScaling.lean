/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.OptionalWindows
-- `import all` for the private `unitInterval_dist_toNNReal`
import all Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension

import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.FunctionalConvergence.PathTightness
import Kallenberg.FunctionalConvergence.OptionalTimeCriteria
import Kallenberg.LimitTheorems.StrongLaws
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: Unit interval and half-line time scales

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.IntervalScaling

/-- The path `t ↦ x (t / T)` on the half-line, for a càdlàg path `x` on `[0, 1]`: the time is
rescaled by the factor `1 / T` on `[0, T]`, and the path is constant from `T` on. -/
noncomputable def scale (T : ℝ≥0) (hT : 0 < T) (x : CadlagMap I ℝ) : CadlagMap ℝ≥0 ℝ :=
  ⟨fun t ↦ x (unitInterval.capOne (t / T)),
    Kallenberg.Internal.FunctionalConvergence.isCadlag_comp_of_monotone x.isCadlag
      (Kallenberg.Internal.StochasticIntegrators.continuous_capOne.comp (by fun_prop))
      (fun a b hab ↦ unitInterval.monotone_capOne (div_le_div_of_nonneg_right hab hT.le))⟩

/-- The defining equation of `scale`. -/
@[simp] theorem scale_apply (T : ℝ≥0) (hT : 0 < T) (x : CadlagMap I ℝ) (t : ℝ≥0) :
    scale T hT x t = x (unitInterval.capOne (t / T)) := rfl

/-- Extend an order isomorphism of `[0, 1]` to `ℝ≥0`, by the identity from `1` on. -/
private noncomputable def extendOrderIso (ψ : I ≃o I) : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective
    (fun t : ℝ≥0 ↦ if t ≤ 1 then unitInterval.toNNReal (ψ (unitInterval.capOne t)) else t)
    (by
      intro a b hab
      by_cases hb : b ≤ 1
      · have ha : a ≤ 1 := le_trans hab.le hb
        simp only [ite_eq_left ha, ite_eq_left hb]
        have hcap : unitInterval.capOne a < unitInterval.capOne b := by
          rw [Subtype.mk_lt_mk]
          rw [Kallenberg.Internal.StochasticIntegrators.coe_capOne_of_le ha,
            Kallenberg.Internal.StochasticIntegrators.coe_capOne_of_le hb]
          exact_mod_cast hab
        have hψ := ψ.strictMono hcap
        rw [← NNReal.coe_lt_coe]
        simpa using hψ
      · have hb' : 1 < b := lt_of_not_ge hb
        by_cases ha : a ≤ 1
        · simp only [ite_eq_left ha, ite_eq_right hb]
          have hle : unitInterval.toNNReal (ψ (unitInterval.capOne a)) ≤ 1 := by
            rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
            exact (ψ (unitInterval.capOne a)).2.2
          exact lt_of_le_of_lt hle hb'
        · simp only [ite_eq_right ha, ite_eq_right hb]
          exact hab)
    (by
      intro u
      by_cases hu : u ≤ 1
      · refine ⟨unitInterval.toNNReal (ψ.symm (unitInterval.capOne u)), ?_⟩
        have hle : unitInterval.toNNReal (ψ.symm (unitInterval.capOne u)) ≤ 1 := by
          rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
          exact (ψ.symm (unitInterval.capOne u)).2.2
        simp only [ite_eq_left hle]
        rw [Kallenberg.Internal.StochasticIntegrators.capOne_toNNReal_and_toNNReal_capOne.1]
        simp only [OrderIso.apply_symm_apply]
        rw [Kallenberg.Internal.StochasticIntegrators.capOne_toNNReal_and_toNNReal_capOne.2, min_eq_left hu]
      · have hu' : 1 < u := lt_of_not_ge hu
        exact ⟨u, by simp only [ite_eq_right (not_le.mpr hu')]⟩)

/-- The underlying function of the extended order isomorphism. -/
private lemma extendOrderIso_apply (ψ : I ≃o I) (t : ℝ≥0) :
    extendOrderIso ψ t =
      if t ≤ 1 then unitInterval.toNNReal (ψ (unitInterval.capOne t)) else t :=
  congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) t

/-- On `[0, 1]`, the extended order isomorphism acts as the original one. -/
private lemma extendOrderIso_of_le (ψ : I ≃o I) {t : ℝ≥0} (ht : t ≤ 1) :
    extendOrderIso ψ t = unitInterval.toNNReal (ψ (unitInterval.capOne t)) := by
  rw [extendOrderIso_apply, ite_eq_left ht]

/-- Beyond `1`, the extended order isomorphism is the identity. -/
private lemma extendOrderIso_of_one_lt (ψ : I ≃o I) {t : ℝ≥0} (ht : 1 < t) :
    extendOrderIso ψ t = t := by
  rw [extendOrderIso_apply, ite_eq_right (not_le.mpr ht)]

/-- The time change on `ℝ≥0` induced by a scaling `T > 0` and an order isomorphism of `[0, 1]`. -/
private noncomputable def scaledOrderIso (T : ℝ≥0) (hT : 0 < T) (ψ : I ≃o I) : ℝ≥0 ≃o ℝ≥0 :=
  (OrderIso.mulLeft₀ T hT).symm.trans ((extendOrderIso ψ).trans (OrderIso.mulLeft₀ T hT))

private lemma scaledOrderIso_apply (T : ℝ≥0) (hT : 0 < T) (ψ : I ≃o I) (t : ℝ≥0) :
    scaledOrderIso T hT ψ t = T * extendOrderIso ψ (t / T) := by
  rw [scaledOrderIso, OrderIso.trans_apply, OrderIso.trans_apply,
    OrderIso.mulLeft₀_apply, OrderIso.mulLeft₀_symm, OrderIso.mulLeft₀_apply]
  have h : T⁻¹ * t = t / T := by rw [div_eq_mul_inv, mul_comm]
  rw [h]

private lemma scaledOrderIso_of_le (T : ℝ≥0) (hT : 0 < T) (ψ : I ≃o I) {t : ℝ≥0} (ht : t ≤ T) :
    scaledOrderIso T hT ψ t = T * unitInterval.toNNReal (ψ (unitInterval.capOne (t / T))) := by
  rw [scaledOrderIso_apply, extendOrderIso_of_le ψ ((div_le_one₀ hT).2 ht)]

private lemma scaledOrderIso_of_one_lt (T : ℝ≥0) (hT : 0 < T) (ψ : I ≃o I) {t : ℝ≥0} (ht : T < t) :
    scaledOrderIso T hT ψ t = t := by
  rw [scaledOrderIso_apply, extendOrderIso_of_one_lt ψ ((one_lt_div₀ hT).2 ht)]
  exact mul_div_cancel₀ t hT.ne'

private lemma tendstoLocallyUniformly_scaledOrderIso (T : ℝ≥0) (hT : 0 < T) {ψ : ℕ → I ≃o I}
    (hψ : TendstoLocallyUniformly (fun n t ↦ ψ n t) id atTop) :
    TendstoLocallyUniformly (fun n t ↦ scaledOrderIso T hT (ψ n) t) id atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hψu : TendstoUniformly (fun n t ↦ ψ n t) id atTop :=
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hψ
  rw [Metric.tendstoUniformly_iff] at hψu
  filter_upwards [hψu (ε / T) (div_pos hε hTpos)] with n hn
  intro t _
  by_cases hle : t ≤ T
  · rw [scaledOrderIso_of_le T hT (ψ n) hle]
    have hs : t / T ≤ 1 := (div_le_one₀ hT).2 hle
    have hto : unitInterval.toNNReal (unitInterval.capOne (t / T)) = t / T := by
      rw [Kallenberg.Internal.StochasticIntegrators.capOne_toNNReal_and_toNNReal_capOne.2, min_eq_left hs]
    have hdist : dist (t / T) (unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T)))) < ε / T := by
      have h1 : dist (unitInterval.toNNReal (unitInterval.capOne (t / T)))
          (unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T)))) < ε / T := by
        rw [unitInterval_dist_toNNReal]
        exact hn _
      rwa [hto] at h1
    have hdist_mul : dist t (T * unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T)))) =
        (T : ℝ) * dist (t / T) (unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T)))) := by
      rw [NNReal.dist_eq, NNReal.dist_eq]
      have h1 : (t : ℝ) = (T : ℝ) * ((t : ℝ) / T) :=
        (mul_div_cancel₀ (t : ℝ) hTpos.ne').symm
      nth_rewrite 1 [h1]
      rw [NNReal.coe_mul, ← mul_sub, abs_mul, abs_of_nonneg hTpos.le, NNReal.coe_div]
    calc
      dist t (T * unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T))))
          = (T : ℝ) * dist (t / T) (unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T)))) := hdist_mul
      _ < (T : ℝ) * (ε / T) := mul_lt_mul_of_pos_left hdist hTpos
      _ = ε := mul_div_cancel₀ ε hTpos.ne'
  · rw [scaledOrderIso_of_one_lt T hT (ψ n) (lt_of_not_ge hle)]
    simpa using hε

private lemma tendstoLocallyUniformly_scale_comp (T : ℝ≥0) (hT : 0 < T) {ψ : ℕ → I ≃o I}
    {xs : ℕ → CadlagMap I ℝ} {x : CadlagMap I ℝ}
    (hxψ : TendstoLocallyUniformly (fun n t ↦ xs n (ψ n t)) x atTop) :
    TendstoLocallyUniformly (fun n t ↦ scale T hT (xs n) (scaledOrderIso T hT (ψ n) t))
      (scale T hT x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hxψu : TendstoUniformly (fun n t ↦ xs n (ψ n t)) x atTop :=
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hxψ
  rw [Metric.tendstoUniformly_iff] at hxψu
  have hend : ∀ᶠ n in atTop, dist (x 1) (xs n 1) < ε := by
    filter_upwards [hxψu ε hε] with n hn
    have h1 : (ψ n) 1 = 1 := OrderIso.map_top (ψ n)
    simpa only [h1] using hn (1 : I)
  filter_upwards [hxψu ε hε, hend] with n hn hne
  intro t _
  by_cases hle : t ≤ T
  · have hs : t / T ≤ 1 := (div_le_one₀ hT).2 hle
    have hPhi_div : scaledOrderIso T hT (ψ n) t / T =
        unitInterval.toNNReal (ψ n (unitInterval.capOne (t / T))) := by
      rw [scaledOrderIso_of_le T hT (ψ n) hle, mul_div_cancel_left₀ _ hT.ne']
    simp only [scale_apply]
    rw [hPhi_div, Kallenberg.Internal.StochasticIntegrators.capOne_toNNReal_and_toNNReal_capOne.1]
    exact hn (unitInterval.capOne (t / T))
  · have hgt : T < t := lt_of_not_ge hle
    have htT : 1 < t / T := (one_lt_div₀ hT).2 hgt
    have hcap1 : unitInterval.capOne (t / T) = 1 :=
      Kallenberg.Internal.StochasticIntegrators.capOne_of_one_le (le_of_lt htT)
    rw [scaledOrderIso_of_one_lt T hT (ψ n) hgt]
    simp only [scale_apply]
    rw [hcap1]
    exact hne

/-- Checking that the scaling to the half-line is continuous for the Skorohod topology: the time
changes on `ℝ≥0` are the scaled extensions of those given by the Skorohod topology on `[0, 1]`. -/
theorem continuous_scale (T : ℝ≥0) (hT : 0 < T) : Continuous (scale T hT) := by
  let _ : MetricSpace (CadlagMap I ℝ) := TopologicalSpace.metrizableSpaceMetric (CadlagMap I ℝ)
  rw [continuous_iff_seqContinuous]
  intro xs x hxs
  obtain ⟨ψ, hψ, hxψ⟩ :=
    Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso.mp hxs
  have hΦ := tendstoLocallyUniformly_scaledOrderIso T hT hψ
  have hval := tendstoLocallyUniformly_scale_comp T hT hxψ
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso.mpr
    ⟨fun n ↦ scaledOrderIso T hT (ψ n), hΦ, hval⟩

/-! ### Clipping time changes for the restriction from the half-line to `[0, 1]` -/

/-- Clipping a real number `x` to the window `[2 t - 1, (1 + t) / 2]`. -/
private noncomputable def clip (t x : ℝ) : ℝ := max (2 * t - 1) (min ((1 + t) / 2) x)

private lemma clip_eq_self {t x : ℝ} (hL : 2 * t - 1 ≤ x) (hU : x ≤ (1 + t) / 2) :
    clip t x = x := by
  unfold clip
  rw [min_eq_right hU, max_eq_right hL]

private lemma clip_strictMono {α : Type*} [LinearOrder α] {A B C : α → ℝ}
    (hA : StrictMono A) (hB : StrictMono B) (hC : StrictMono C) :
    StrictMono fun t ↦ max (A t) (min (B t) (C t)) := by
  intro t₁ t₂ h12
  change max (A t₁) (min (B t₁) (C t₁)) < max (A t₂) (min (B t₂) (C t₂))
  have hA12 := hA h12
  have hB12 := hB h12
  have hC12 := hC h12
  rcases le_total (A t₁) (min (B t₁) (C t₁)) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total (B t₁) (C t₁) with hBC | hBC
    · rw [min_eq_left hBC]
      have hmin : B t₁ < min (B t₂) (C t₂) := lt_min hB12 (lt_of_le_of_lt hBC hC12)
      exact lt_of_lt_of_le hmin (le_max_right _ _)
    · rw [min_eq_right hBC]
      have hmin : C t₁ < min (B t₂) (C t₂) := lt_min (lt_of_le_of_lt hBC hB12) hC12
      exact lt_of_lt_of_le hmin (le_max_right _ _)
  · rw [max_eq_left h1]
    exact lt_of_lt_of_le hA12 (le_max_left _ _)

private lemma clip_mem_I {t x : ℝ} (ht : t ∈ I) (hx : 0 ≤ x) : clip t x ∈ I := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ min ((1 + t) / 2) x := le_min (by linarith [ht.1]) hx
    exact h0.trans (le_max_right _ _)
  · apply max_le
    · linarith [ht.2]
    · exact (min_le_left _ _).trans (by linarith [ht.2])

private lemma clip_abs_sub_le {t x : ℝ} (ht : t ∈ I) : |clip t x - t| ≤ |x - t| := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hLt : 2 * t - 1 ≤ t := by linarith
  have htU : t ≤ (1 + t) / 2 := by linarith
  by_cases hxL : x ≤ 2 * t - 1
  · have hclip : clip t x = 2 * t - 1 := by
      unfold clip
      rw [min_eq_right (hxL.trans (by linarith)), max_eq_left hxL]
    rw [hclip, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at hxL
    by_cases hxU : (1 + t) / 2 ≤ x
    · have hclip : clip t x = (1 + t) / 2 := by
        unfold clip
        rw [min_eq_left hxU, max_eq_right (by linarith)]
      rw [hclip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hxU
      rw [clip_eq_self (le_of_lt hxL) (le_of_lt hxU)]

private lemma one_sub_le_two_mul_abs_of_clip_ne {t x : ℝ} (ht : t ∈ I)
    (hne : clip t x ≠ x) : 1 - t ≤ 2 * |x - t| := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  by_cases hL : 2 * t - 1 ≤ x
  · by_cases hU : x ≤ (1 + t) / 2
    · exact absurd (clip_eq_self hL hU) hne
    · push Not at hU
      have hpos : 0 ≤ x - t := by linarith
      rw [abs_of_nonneg hpos]
      linarith
  · push Not at hL
    have hnonpos : x - t ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith

private noncomputable def clipMap (Φ : ℝ≥0 ≃o ℝ≥0) : I → I :=
  fun t ↦ ⟨clip (t : ℝ) (Φ (unitInterval.toNNReal t) : ℝ),
    clip_mem_I t.2 (Φ (unitInterval.toNNReal t)).2⟩

private lemma clipMap_mono (Φ : ℝ≥0 ≃o ℝ≥0) : StrictMono (clipMap Φ) := by
  intro a b hab
  apply Subtype.mk_lt_mk.mpr
  have hA : StrictMono (fun t : I ↦ 2 * (t : ℝ) - 1) := by
    intro x y hxy
    have : (x : ℝ) < (y : ℝ) := hxy
    linarith
  have hB : StrictMono (fun t : I ↦ (1 + (t : ℝ)) / 2) := by
    intro x y hxy
    have : (x : ℝ) < (y : ℝ) := hxy
    linarith
  have hC : StrictMono (fun t : I ↦ (Φ (unitInterval.toNNReal t) : ℝ)) := by
    intro x y hxy
    have hto : unitInterval.toNNReal x < unitInterval.toNNReal y := by
      rw [← NNReal.coe_lt_coe]
      simpa [unitInterval.coe_toNNReal] using (show (x : ℝ) < (y : ℝ) from hxy)
    have hΦ := Φ.strictMono hto
    change (Φ (unitInterval.toNNReal x) : ℝ) < (Φ (unitInterval.toNNReal y) : ℝ)
    exact NNReal.coe_lt_coe.mpr hΦ
  exact clip_strictMono hA hB hC hab

private lemma clipMap_zero (Φ : ℝ≥0 ≃o ℝ≥0) : clipMap Φ 0 = 0 := by
  apply Subtype.ext
  change clip 0 (Φ (unitInterval.toNNReal 0) : ℝ) = 0
  rw [unitInterval.toNNReal_zero]
  have h0 : Φ 0 = 0 := OrderIso.map_bot Φ
  rw [h0]
  norm_num [clip]

private lemma clipMap_one (Φ : ℝ≥0 ≃o ℝ≥0) : clipMap Φ 1 = 1 := by
  apply Subtype.ext
  change clip 1 (Φ (unitInterval.toNNReal 1) : ℝ) = 1
  have h1 : clip 1 (Φ (unitInterval.toNNReal 1) : ℝ) =
      max (1 : ℝ) (min 1 (Φ (unitInterval.toNNReal 1) : ℝ)) := by
    unfold clip
    norm_num
  rw [h1, max_eq_left (min_le_left 1 _)]

private lemma clipMap_surjective (Φ : ℝ≥0 ≃o ℝ≥0) : Function.Surjective (clipMap Φ) := by
  intro u
  have hcont : Continuous (clipMap Φ) := by
    apply Continuous.subtype_mk
    have hC : Continuous fun t : I ↦ (Φ (unitInterval.toNNReal t) : ℝ) :=
      (continuous_subtype_val : Continuous fun x : ℝ≥0 ↦ (x : ℝ)).comp
        ((Φ.continuous).comp unitInterval.toNNReal_continuous)
    unfold clip
    fun_prop
  have hmem : u ∈ Set.Icc (clipMap Φ 0) (clipMap Φ 1) := by
    rw [clipMap_zero, clipMap_one]
    exact ⟨u.2.1, u.2.2⟩
  obtain ⟨a, -, ha⟩ :=
    intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one) hcont.continuousOn hmem
  exact ⟨a, ha⟩

private noncomputable def clipOrderIso (Φ : ℝ≥0 ≃o ℝ≥0) : I ≃o I :=
  StrictMono.orderIsoOfSurjective (clipMap Φ) (clipMap_mono Φ) (clipMap_surjective Φ)

private lemma clipOrderIso_apply (Φ : ℝ≥0 ≃o ℝ≥0) (t : I) :
    clipOrderIso Φ t = clipMap Φ t :=
  congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) t

private lemma tendstoLocallyUniformly_clipOrderIso {Φ : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hΦ : TendstoLocallyUniformly (fun n t ↦ Φ n t) id atTop) :
    TendstoLocallyUniformly (fun n t ↦ clipOrderIso (Φ n) t) id atTop := by
  rw [tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hΦu : TendstoUniformlyOn (fun n s ↦ Φ n s) id atTop (Set.Icc (0 : ℝ≥0) 1) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hΦ) _ isCompact_Icc
  have hΦu' := (Metric.tendstoUniformlyOn_iff.mp hΦu) ε hε
  filter_upwards [hΦu'] with n hn
  intro t
  have ht0 : unitInterval.toNNReal t ∈ Set.Icc (0 : ℝ≥0) 1 := by
    refine ⟨(unitInterval.toNNReal t).2, ?_⟩
    rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
    exact t.2.2
  have hdist := hn (unitInterval.toNNReal t) ht0
  have hdist' : |(Φ n (unitInterval.toNNReal t) : ℝ) - (t : ℝ)| < ε := by
    rw [dist_comm, NNReal.dist_eq] at hdist
    simpa [Real.dist_eq, unitInterval.coe_toNNReal] using hdist
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
  change |clip (t : ℝ) (Φ n (unitInterval.toNNReal t) : ℝ) - (t : ℝ)| < ε
  exact (clip_abs_sub_le t.2).trans_lt hdist'

/-- The restriction of a càdlàg path on `ℝ≥0` to the interval `[0, 1]`. -/
private noncomputable def restrict (y : CadlagMap ℝ≥0 ℝ) : CadlagMap I ℝ :=
  ⟨fun t ↦ y (unitInterval.toNNReal t),
    Kallenberg.Internal.FunctionalConvergence.isCadlag_comp_of_monotone y.isCadlag
      unitInterval.toNNReal_continuous unitInterval.monotone_toNNReal⟩

private lemma measurable_restrict : Measurable restrict :=
  Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff.2 fun t ↦
    Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff.1 measurable_id (unitInterval.toNNReal t)

private lemma restrict_extend (x : CadlagMap I ℝ) :
    restrict (OptionalWindows.extend x) = x := by
  apply CadlagMap.ext
  intro t
  change x (unitInterval.capOne (unitInterval.toNNReal t)) = x t
  rw [Kallenberg.Internal.StochasticIntegrators.capOne_toNNReal_and_toNNReal_capOne.1]

private lemma tendsto_restrict_of_tendsto {z : ℕ → CadlagMap ℝ≥0 ℝ} {y : CadlagMap ℝ≥0 ℝ}
    (hy : ContinuousAt y (1 : ℝ≥0)) (hz : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun n ↦ restrict (z n)) atTop (𝓝 (restrict y)) := by
  obtain ⟨Φ, hΦ, hzΦ⟩ :=
    Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso.mp hz
  refine Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso.mpr
    ⟨fun n ↦ clipOrderIso (Φ n), tendstoLocallyUniformly_clipOrderIso hΦ, ?_⟩
  rw [tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hy (ε / 4) (by positivity)
  let η : ℝ := min (δ / 8) (ε / 8)
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : 4 * η < δ := by
    have h1 : η ≤ δ / 8 := min_le_left _ _
    linarith
  have hΦu : TendstoUniformlyOn (fun n s ↦ Φ n s) id atTop (Set.Icc (0 : ℝ≥0) 2) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hΦ) _ isCompact_Icc
  have hzΦu : TendstoUniformlyOn (fun n s ↦ z n (Φ n s)) y atTop (Set.Icc (0 : ℝ≥0) 2) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hzΦ) _ isCompact_Icc
  have hevΦ : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (0 : ℝ≥0) 2, dist (id s) (Φ n s) < η :=
    (Metric.tendstoUniformlyOn_iff.mp hΦu) η hηpos
  have hevz : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (0 : ℝ≥0) 2, dist (y s) (z n (Φ n s)) < ε / 2 :=
    (Metric.tendstoUniformlyOn_iff.mp hzΦu) (ε / 2) (by positivity)
  have hev2 : ∀ᶠ n in atTop, 1 < Φ n 2 := by
    have h := (Metric.tendstoUniformlyOn_iff.mp hΦu) 1 one_pos
    filter_upwards [h] with n hn
    have h2 := hn 2 (by norm_num)
    rw [NNReal.dist_eq] at h2
    have h2' : |(2 : ℝ) - (Φ n 2 : ℝ)| < 1 := by simpa using h2
    have : (1 : ℝ) < (Φ n 2 : ℝ) := by linarith [(abs_lt.mp h2').2]
    exact_mod_cast this
  have hev : ∀ᶠ n in atTop,
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 2, dist (id s) (Φ n s) < η) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 2, dist (y s) (z n (Φ n s)) < ε / 2) ∧
      (1 < Φ n 2) := hevΦ.and (hevz.and hev2)
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  push Not at hbad
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨n, hnN, t, htbad⟩ := frequently_atTop.mp hbad N0
  obtain ⟨hΦη, hyzε, hΦ2⟩ := hN0 n hnN
  let a : ℝ≥0 := Φ n (unitInterval.toNNReal t)
  let s : ℝ≥0 := unitInterval.toNNReal (clipOrderIso (Φ n) t)
  let r : ℝ≥0 := (Φ n).symm s
  have hs_le1 : s ≤ 1 := by
    change unitInterval.toNNReal (clipOrderIso (Φ n) t) ≤ 1
    rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
    exact (clipOrderIso (Φ n) t).2.2
  have hs_coe : (s : ℝ) = clip (t : ℝ) (a : ℝ) := by
    change ((unitInterval.toNNReal (clipOrderIso (Φ n) t) : ℝ≥0) : ℝ) = _
    rw [unitInterval.coe_toNNReal, clipOrderIso_apply]
    rfl
  have hr_phi : Φ n r = s := (Φ n).apply_symm_apply s
  have hr2 : r < 2 := by
    by_contra hge
    push Not at hge
    have h1 : Φ n 2 ≤ Φ n r := (Φ n).monotone hge
    rw [hr_phi] at h1
    exact (not_lt_of_ge (h1.trans hs_le1)) hΦ2
  have hrI : r ∈ Set.Icc (0 : ℝ≥0) 2 := ⟨zero_le, le_of_lt hr2⟩
  have hdist_r : dist r s < η := by
    have h := hΦη r hrI
    simpa [id, hr_phi] using h
  have hyz_r : dist (y r) (z n s) < ε / 2 := by
    have h := hyzε r hrI
    simpa [hr_phi] using h
  have htoI : unitInterval.toNNReal t ∈ Set.Icc (0 : ℝ≥0) 2 := by
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
    norm_num
    linarith [t.2.2]
  have hΦa : dist (unitInterval.toNNReal t) a < η := by
    have h := hΦη (unitInterval.toNNReal t) htoI
    simpa [id, a] using h
  have hat : |(a : ℝ) - (t : ℝ)| < η := by
    rw [NNReal.dist_eq, unitInterval.coe_toNNReal] at hΦa
    rwa [abs_sub_comm] at hΦa
  have hgoal_lt : dist ((restrict y) t) ((restrict (z n)) (clipOrderIso (Φ n) t)) < ε := by
    change dist (y (unitInterval.toNNReal t)) (z n s) < ε
    by_cases hclip : clip (t : ℝ) (a : ℝ) = (a : ℝ)
    · have hsa : s = a := by
        apply NNReal.eq
        rw [hs_coe, hclip]
      have hr_eq : r = unitInterval.toNNReal t := by
        change (Φ n).symm s = unitInterval.toNNReal t
        rw [hsa]
        exact (Φ n).symm_apply_apply _
      have h := hyz_r
      rw [hr_eq] at h
      linarith
    · have h1mt_le : 1 - (t : ℝ) ≤ 2 * |(a : ℝ) - (t : ℝ)| :=
        one_sub_le_two_mul_abs_of_clip_ne t.2 hclip
      have h1mt : 1 - (t : ℝ) < 2 * η :=
        lt_of_le_of_lt h1mt_le (mul_lt_mul_of_pos_left hat two_pos)
      have hs_ge : 2 * (t : ℝ) - 1 ≤ (s : ℝ) := by
        rw [hs_coe]
        exact le_max_left _ _
      have hs_le1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs_le1
      have hs_one : |(s : ℝ) - 1| < 4 * η := by
        have hnonpos : (s : ℝ) - 1 ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos]
        linarith
      have ht_one : |(t : ℝ) - 1| < 2 * η := by
        have hnonpos : (t : ℝ) - 1 ≤ 0 := by linarith [t.2.2]
        rw [abs_of_nonpos hnonpos]
        linarith
      have hst : |(s : ℝ) - (t : ℝ)| < η := by
        have h := clip_abs_sub_le (x := (a : ℝ)) t.2
        rw [← hs_coe] at h
        exact h.trans_lt hat
      have hrs : |(r : ℝ) - (s : ℝ)| < η := by
        rw [NNReal.dist_eq] at hdist_r
        simpa [abs_sub_comm] using hdist_r
      have hr_one : |(r : ℝ) - 1| < 4 * η := by
        have hsplit : (r : ℝ) - 1 =
            ((r : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ)) + ((t : ℝ) - 1) := by ring
        rw [hsplit]
        have h1 : |((r : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ)) + ((t : ℝ) - 1)|
            ≤ |((r : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ))| + |(t : ℝ) - 1| := abs_add_le _ _
        have h2 : |((r : ℝ) - (s : ℝ)) + ((s : ℝ) - (t : ℝ))|
            ≤ |(r : ℝ) - (s : ℝ)| + |(s : ℝ) - (t : ℝ)| := abs_add_le _ _
        linarith
      have hy_t : dist (y (unitInterval.toNNReal t)) (y 1) < ε / 4 := by
        have hdist1 : dist (unitInterval.toNNReal t) (1 : ℝ≥0) < δ := by
          rw [NNReal.dist_eq, unitInterval.coe_toNNReal, NNReal.coe_one]
          linarith [ht_one, hηδ]
        exact hδ hdist1
      have hy_r : dist (y r) (y 1) < ε / 4 := by
        have hdistr : dist r (1 : ℝ≥0) < δ := by
          rw [NNReal.dist_eq, NNReal.coe_one]
          linarith [hr_one, hηδ]
        exact hδ hdistr
      have hy1r : dist (y 1) (y r) < ε / 4 := by
        simpa [dist_comm] using hy_r
      have htri : dist (y (unitInterval.toNNReal t)) (z n s)
          ≤ dist (y (unitInterval.toNNReal t)) (y 1) + dist (y 1) (y r) + dist (y r) (z n s) := by
        calc dist (y (unitInterval.toNNReal t)) (z n s)
            ≤ dist (y (unitInterval.toNNReal t)) (y 1) + dist (y 1) (z n s) := dist_triangle _ _ _
          _ ≤ dist (y (unitInterval.toNNReal t)) (y 1) + (dist (y 1) (y r) + dist (y r) (z n s)) := by
              gcongr
              exact dist_triangle _ _ _
          _ = _ := by ring
      linarith
  exact (not_lt_of_ge htbad) hgoal_lt

private lemma continuousAt_restrict {y : CadlagMap ℝ≥0 ℝ} (hy : ContinuousAt y (1 : ℝ≥0)) :
    ContinuousAt restrict y := by
  let _ : MetricSpace (CadlagMap ℝ≥0 ℝ) := TopologicalSpace.metrizableSpaceMetric (CadlagMap ℝ≥0 ℝ)
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro z hz
  exact tendsto_restrict_of_tendsto hy hz

/-- Step for [kallenberg2021], Theorem 27.12: let `X n` be exchangeable processes on `[0, 1]` whose
finite-dimensional distributions converge to those of a càdlàg process `Z` that is almost surely
continuous at every fixed time. If `X n (s n) → 0` in probability for all deterministic times
`s n → 0`, then `X n → Z` in distribution for the Skorohod topology. -/
theorem tendstoInDistribution_of_tendstoInFiniteDimDistribution_of_tendstoInMeasure_zero
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → CadlagMap I ℝ}
    (hX : ∀ n, Measurable (X n)) (he : ∀ n, IsExchangeableProcess (fun t w ↦ X n w t) (P n))
    (hZ : Measurable Z) (hc : ∀ t, ∀ᵐ w ∂P', ContinuousAt (Z w) t)
    (hf : TendstoInFiniteDimDistribution (fun n t w ↦ X n w t) atTop (fun t w ↦ Z w t) Set.univ P P')
    (hs : ∀ (s : ℕ → I), Tendsto s atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {w | ε < |X n w (s n)|}) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z P P' := by
  let Xe : ∀ n, Ω n → CadlagMap ℝ≥0 ℝ := fun n ω ↦ OptionalWindows.extend (X n ω)
  let Ze : Ω' → CadlagMap ℝ≥0 ℝ := fun ω ↦ OptionalWindows.extend (Z ω)
  have hXe : ∀ n, Measurable (Xe n) := fun n ↦ OptionalWindows.measurable_extend.comp (hX n)
  have hZe : Measurable Ze := OptionalWindows.measurable_extend.comp hZ
  have hconvExt : TendstoInDistribution Xe atTop Ze P P' := by
    refine (Kallenberg.tendstoInDistribution_cadlagMap_iff (S := ℝ) (A := Set.univ) dense_univ ?_ ?_ ?_).2
      ⟨?_, ?_⟩
    · intro t _
      filter_upwards [hc (unitInterval.capOne t)] with ω hω
      exact hω.comp (Kallenberg.Internal.StochasticIntegrators.continuous_capOne.continuousAt (x := t))
    · exact fun n ↦ (hXe n).aemeasurable
    · exact hZe.aemeasurable
    · intro k t _
      simpa [Xe, Ze, OptionalWindows.extend] using
        hf k (fun j ↦ unitInterval.capOne (t j)) (fun _ ↦ Set.mem_univ _)
    · intro t ht
      exact Kallenberg.tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition
        hXe (OptionalWindows.aldous hX he hs) ht
  have hcontExt : ∀ᵐ ω ∂P', ContinuousAt restrict (Ze ω) := by
    filter_upwards [hc (1 : I)] with ω hω
    apply continuousAt_restrict
    have hω' : ContinuousAt (Z ω) (unitInterval.capOne 1) := by
      rw [Kallenberg.Internal.StochasticIntegrators.capOne_of_one_le le_rfl]
      exact hω
    exact hω'.comp Kallenberg.Internal.StochasticIntegrators.continuous_capOne.continuousAt
  let _ : MetricSpace (CadlagMap ℝ≥0 ℝ) := TopologicalSpace.metrizableSpaceMetric (CadlagMap ℝ≥0 ℝ)
  let _ : MetricSpace (CadlagMap I ℝ) := TopologicalSpace.metrizableSpaceMetric (CadlagMap I ℝ)
  have hconvRes := Kallenberg.continuousMapping_ae (X := Xe) (Z := Ze) hXe hZe
    restrict measurable_restrict hcontExt hconvExt
  refine hconvRes.congr (fun n ↦ ?_) ?_
  · filter_upwards with ω
    exact restrict_extend (X n ω)
  · filter_upwards with ω
    exact restrict_extend (Z ω)

end Kallenberg.Internal.Exchangeability.IntervalScaling
