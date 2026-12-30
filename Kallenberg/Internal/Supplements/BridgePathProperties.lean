/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
import Kallenberg.Internal.Brownian.Suprema
import Kallenberg.Internal.Brownian.LawOfIteratedLogarithm
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Auxiliary results ([kallenberg2021], 14.8 and 14.15 for the bridge)

Lemmas for the proofs of the statements of `Kallenberg.Brownian.BridgeExtrema`.

For the level sets, the bridge is replaced by a version with continuous paths and measurable values,
and the claim follows from Tonelli's theorem, since `X t` has a law without atoms for `0 < t < 1`.

For the local extremes, let `b < c ≤ d < 1`. A linear combination `ξ` of `X b`, `X c` and `X d` has
covariance `0` with `X t` for `t ≤ b`, and `1` for `c ≤ t ≤ d`. Subtracting from `X` its projection
on `ξ` gives a process independent of `ξ`, equal to `X` up to `b`, and which differs from `X` by a
multiple of `ξ` on `[c, d]`. So the extreme values of `X` over `[c, d]` and over an interval that
ends at `b` are almost surely distinct. The time `1` is treated by time reversal, and the pair
`(0, 1)` by the oscillation of the path near `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Supplements

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}

/-! ### Level sets -/

/-- A process on `[0, 1]` with almost everywhere measurable values and almost surely continuous
paths has a version with measurable values and continuous paths, equal to it at all times outside
one null set. -/
theorem exists_measurable_continuous_version (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : I → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  let q : ℕ → I := TopologicalSpace.denseSeq I
  have hgood : ∀ᵐ ω ∂P, Continuous (X · ω) ∧ ∀ n, X (q n) ω = (hm (q n)).mk _ ω :=
    hc.and (ae_all_iff.2 fun n ↦ (hm (q n)).ae_eq_mk)
  obtain ⟨S, hS, hSm, hSP⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hS' : ∀ ω ∉ S, Continuous (X · ω) ∧ ∀ n, X (q n) ω = (hm (q n)).mk _ ω := fun ω hω ↦ by
    by_contra h
    exact hω (hS h)
  classical
  refine ⟨fun t ω ↦ if ω ∈ S then 0 else X t ω, fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
  · obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq I t)
    choose k hk using hu
    refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ S then 0 else (hm (q (k n))).mk _ ω)
      (fun n ↦ Measurable.ite hSm measurable_const (hm _).measurable_mk)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · simp [hω]
    · simp only [hω, ite_false]
      refine (((hS' ω hω).1.tendsto t).comp hut).congr fun n ↦ ?_
      rw [← (hS' ω hω).2, Function.comp_apply, ← hk n]
  · by_cases hω : ω ∈ S
    · simp [hω, continuous_const]
    · simpa [hω] using (hS' ω hω).1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hSP] with ω hω t
    simp [hω]

/-- For `0 < t < 1`, the value at `t` of a pre-Brownian bridge almost surely differs from a given
level. -/
theorem ae_bridge_ne (hX : IsPreBrownianBridgeReal X P) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (u : ℝ) :
    ∀ᵐ ω ∂P, X t ω ≠ u := by
  have hG := hX.isGaussianProcess.hasGaussianLaw_eval t
  have hv : 0 < Var[X t; P] := by
    rw [← covariance_self hG.aemeasurable, hX.covariance_eval, min_self]
    have h2 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 h0
    have h3 : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
    nlinarith
  have hna := nullSingletonClass_gaussianReal (μ := P[X t]) (Real.toNNReal_pos.2 hv).ne'
  rw [← hG.map_eq_gaussianReal] at hna
  have h2 := measure_singleton (μ := P.map (X t)) u
  rw [Measure.map_apply_of_aemeasurable hG.aemeasurable (measurableSet_singleton u)] at h2
  exact measure_eq_zero_iff_ae_notMem.1 h2

/-- [kallenberg2021], Lemma 14.8, for a Brownian bridge: for each level `u`, almost surely, the set
of times `t ∈ [0, 1]` with `X t = u` has Lebesgue measure `0`. The null set may depend on `u`. -/
theorem ae_volume_levelSet_bridge_eq_zero [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) (u : ℝ) :
    ∀ᵐ ω ∂P, volume {t : I | X t ω = u} = 0 := by
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    exists_measurable_continuous_version hX.isGaussianProcess.aemeasurable hX.cont
  have hYu : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hYm
  let E : Set (Ω × I) := {z | Y z.2 z.1 = u}
  have hE : MeasurableSet E := (hYu.comp measurable_swap) (measurableSet_singleton u)
  have hnull : P.prod (volume : Measure I) E = 0 := by
    rw [Measure.prod_apply_symm hE, lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) 0),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) 1)] with t h0 h1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_bridge_ne hX.toIsPreBrownianBridgeReal h0 h1 u, hYX] with ω h2 h3 h4
    exact h2 ((h3 t).symm.trans h4)
  filter_upwards [Measure.measure_ae_null_of_prod_null hnull, hYX] with ω h1 h2
  have h3 : {t : I | X t ω = u} = Prod.mk ω ⁻¹' E := by
    ext t
    simp [E, h2 t]
  rw [h3]
  exact h1

/-! ### Symmetries of the bridge, and the path near `0` -/

/-- The opposite of a Brownian bridge is a Brownian bridge. -/
private lemma bridge_neg (hX : IsBrownianBridgeReal X P) :
    IsBrownianBridgeReal (fun t ω ↦ -X t ω) P where
  isGaussianProcess := by simpa using hX.isGaussianProcess.smul fun _ ↦ (-1 : ℝ)
  integral_eval t := by rw [integral_neg, hX.integral_eval, neg_zero]
  covariance_eval s t := by
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]
    exact hX.covariance_eval s t
  cont := hX.cont.mono fun _ h ↦ h.neg

/-- The time reversal of a Brownian bridge is a Brownian bridge. -/
private lemma bridge_symm (hX : IsBrownianBridgeReal X P) :
    IsBrownianBridgeReal (fun t ω ↦ X (unitInterval.symm t) ω) P where
  isGaussianProcess := hX.isGaussianProcess.comp_right unitInterval.symm
  integral_eval t := hX.integral_eval _
  covariance_eval s t := by
    refine (hX.covariance_eval _ _).trans ?_
    simp only [unitInterval.coe_symm_eq]
    rcases le_total (s : ℝ) t with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith)]
      ring
  cont := hX.cont.mono fun _ h ↦ h.comp unitInterval.continuous_symm

private lemma continuous_divOneAdd : Continuous unitInterval.divOneAdd :=
  Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity) _

/-- The process `(1 + t) X (t / (1 + t))` is a Brownian motion if `X` is a Brownian bridge. -/
private lemma isBrownianReal_bridge (hX : IsBrownianBridgeReal X P) :
    IsBrownianReal (fun (t : ℝ≥0) ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P where
  toIsPreBrownianReal := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) fun s t hst ↦ ?_
    · exact (hX.isGaussianProcess.comp_right unitInterval.divOneAdd).smul fun t : ℝ≥0 ↦ 1 + (t : ℝ)
    · rw [integral_const_mul, hX.integral_eval, mul_zero]
    · have hst' : (s : ℝ) ≤ t := hst
      have hs := s.2
      have ht := t.2
      rw [covariance_const_mul_left, covariance_const_mul_right, hX.covariance_eval, min_eq_left]
      · simp only [unitInterval.divOneAdd]
        field_simp
        ring
      · simp only [unitInterval.divOneAdd]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  cont := hX.cont.mono fun ω h ↦ by
    have := h.comp continuous_divOneAdd
    exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ 1 + (t : ℝ)).mul this

/-- Almost surely, the time `0` is not a local maximum of a Brownian bridge. -/
private lemma ae_not_isLocalMax_zero [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ¬ IsLocalMax (fun t ↦ X t ω) 0 := by
  have hB := isBrownianReal_bridge hX
  filter_upwards [Internal.Brownian.ae_limsup_div_sqrt_log_log_eq_one hB, hB.eval_zero_ae_eq_zero]
    with ω h1 h2 hmax
  have h0 : unitInterval.divOneAdd 0 = 0 := Subtype.ext (by simp [unitInterval.divOneAdd])
  rw [h0] at h2
  have hX0 : X 0 ω = 0 := by simpa using h2
  have h3 : ∀ᶠ t : ℝ≥0 in 𝓝 0, X (unitInterval.divOneAdd t) ω ≤ 0 := by
    have h4 := continuous_divOneAdd.tendsto 0
    rw [h0] at h4
    filter_upwards [h4.eventually hmax] with t ht
    exact ht.trans hX0.le
  have h5 : (1 : EReal) ≤ 0 := by
    rw [← h1.1]
    refine limsup_le_of_le ?_ ?_
    · isBoundedDefault
    filter_upwards [nhdsWithin_le_nhds h3] with t ht
    refine EReal.coe_nonpos.2 (div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
  exact absurd h5 (by simp)

/-- Almost surely, the time `0` is not a local extremum of a Brownian bridge. -/
theorem ae_not_isLocalExtr_bridge_zero [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ¬ IsLocalExtr (fun t ↦ X t ω) 0 := by
  filter_upwards [ae_not_isLocalMax_zero hX, ae_not_isLocalMax_zero (bridge_neg hX)] with ω h1 h2 h
  exact h.elim (fun h ↦ h2 h.neg) h1

/-! ### Extreme values over two disjoint intervals -/

/-- The point `min t 1` of `[0, 1]`, for `t ≥ 0`. -/
private noncomputable def toI (t : ℝ≥0) : I := Set.projIcc (0 : ℝ) 1 zero_le_one t

private lemma continuous_toI : Continuous toI := continuous_projIcc.comp NNReal.continuous_coe

private lemma coe_toI {t : ℝ≥0} (ht : t ≤ 1) : (toI t : ℝ) = t := by
  have h : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

private lemma toI_toNNReal (t : I) : toI (unitInterval.toNNReal t) = t :=
  Set.projIcc_val zero_le_one t

open Internal.Brownian in
private lemma supOn_eq_add {w z : ℝ≥0 → ℝ} (hw : Continuous w) {a l : ℝ≥0} {k : ℝ}
    (h : ∀ t ∈ Icc a (a + l), w t = z t + k) : supOn a l w = supOn a l z + k := by
  have hmem (n : ℕ) : a + min l (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc a (a + l) :=
    ⟨le_self_add, by gcongr; exact min_le_left _ _⟩
  have hb : BddAbove (range fun n : ℕ ↦ z (a + min l (TopologicalSpace.denseSeq ℝ≥0 n))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := a + l)).bddAbove_image hw.continuousOn
    refine ⟨M - k, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hM ⟨_, hmem n, rfl⟩
    have h2 := h _ (hmem n)
    simp only at h1 ⊢
    linarith
  exact (iSup_congr fun n ↦ h _ (hmem n)).trans ((OrderIso.addRight k).map_ciSup hb).symm

/-- The covariance with a combination of three values of the process. -/
private lemma covariance_comb [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) (p q r : ℝ) (b c d : I)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    cov[fun ω ↦ p * X c ω + q * X b ω + r * X d ω, Y; P] =
      p * cov[X c, Y; P] + q * cov[X b, Y; P] + r * cov[X d, Y; P] := by
  have hL (t : I) (e : ℝ) : MemLp (fun ω ↦ e * X t ω) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.const_mul e
  change cov[(fun ω ↦ p * X c ω) + (fun ω ↦ q * X b ω) + (fun ω ↦ r * X d ω), Y; P] = _
  rw [covariance_add_left ((hL c p).add (hL b q)) (hL d r) hY, covariance_add_left (hL c p) (hL b q) hY,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left]

open Internal.Brownian in
/-- The statement of `ae_supOn_bridge_ne`, for a bridge with measurable values. -/
private lemma ae_supOn_bridge_ne_of_measurable [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P)
    (hXm : ∀ t, Measurable (X t)) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 1) :
    ∀ᵐ ω ∂P, supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ supOn a (b - a) (fun t ↦ X (toI t) ω) ∧
      supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ -supOn a (b - a) (fun t ↦ -X (toI t) ω) := by
  have hbc' : (b : ℝ) < c := hbc
  have hcd' : (c : ℝ) ≤ d := hcd
  have hd' : (d : ℝ) < 1 := hd
  have hcI : (toI c : ℝ) = c := coe_toI (hcd.trans hd.le)
  have hbI : (toI b : ℝ) = b := coe_toI (hbc.le.trans (hcd.trans hd.le))
  have hdI : (toI d : ℝ) = d := coe_toI hd.le
  have hcb0 : (c : ℝ) - b ≠ 0 := by linarith
  have hd0 : 1 - (d : ℝ) ≠ 0 := by linarith
  let p : ℝ := 1 / (c - b)
  let r : ℝ := 1 / (1 - d)
  let ξ : Ω → ℝ := fun ω ↦ p * X (toI c) ω + -p * X (toI b) ω + r * X (toI d) ω
  let h : I → ℝ := fun t ↦ cov[ξ, X t; P]
  have hL (t : I) : MemLp (X t) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hh (t : I) : h t = p * (min (c : ℝ) t - c * t) + -p * (min (b : ℝ) t - b * t) +
      r * (min (d : ℝ) t - d * t) := by
    simp only [h, ξ]
    rw [covariance_comb hX _ _ _ _ _ _ (hL t), hX.covariance_eval, hX.covariance_eval,
      hX.covariance_eval, hcI, hbI, hdI]
  have hh0 (t : I) (ht : (t : ℝ) ≤ b) : h t = 0 := by
    rw [hh, min_eq_right ht, min_eq_right (by linarith), min_eq_right (by linarith)]
    simp only [p, r]
    field_simp
    ring
  have hh1 (t : I) (h1 : (c : ℝ) ≤ t) (h2 : (t : ℝ) ≤ d) : h t = 1 := by
    rw [hh, min_eq_left h1, min_eq_right h2, min_eq_left (by linarith)]
    simp only [p, r]
    field_simp
    ring
  let v : ℝ := p + r
  have hv : 0 < v := add_pos (one_div_pos.2 (by linarith)) (one_div_pos.2 (by linarith))
  let Z : I → Ω → ℝ := fun t ω ↦ X t ω - h t / v * ξ ω
  have hξG : IsGaussianProcess (Sum.elim Z fun _ : Unit ↦ ξ) P := by
    classical
    refine hX.isGaussianProcess.of_isGaussianProcess ?_
    rintro (t | -)
    · let F : Finset I := {t, toI c, toI b, toI d}
      let L (s : F) : (F → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
      refine ⟨F, L ⟨t, by simp [F]⟩ - (h t / v) • (p • L ⟨toI c, by simp [F]⟩ +
        (-p) • L ⟨toI b, by simp [F]⟩ + r • L ⟨toI d, by simp [F]⟩), fun ω ↦ ?_⟩
      simp [L, Z, ξ]
      ring
    · let F : Finset I := {toI c, toI b, toI d}
      let L (s : F) : (F → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
      refine ⟨F, p • L ⟨toI c, by simp [F]⟩ + (-p) • L ⟨toI b, by simp [F]⟩ +
        r • L ⟨toI d, by simp [F]⟩, fun ω ↦ ?_⟩
      simp [L, ξ]
  have hξ : HasGaussianLaw ξ P := hξG.hasGaussianLaw_eval (Sum.inr ())
  have hZm (t : I) : Measurable (Z t) :=
    (hXm t).sub (((((hXm _).const_mul p).add ((hXm _).const_mul (-p))).add
      ((hXm _).const_mul r)).const_mul _)
  have hvar : cov[ξ, ξ; P] = v := by
    have h1 := covariance_comb hX p (-p) r (toI b) (toI c) (toI d) hξ.memLp_two
    rw [covariance_comm (X (toI c)), covariance_comm (X (toI b)), covariance_comm (X (toI d))] at h1
    refine h1.trans ?_
    change p * h (toI c) + -p * h (toI b) + r * h (toI d) = v
    rw [hh1 _ hcI.ge (hcI.trans_le hcd'), hh0 _ hbI.le, hh1 _ (hcd'.trans hdI.ge) hdI.le]
    simp [v]
  have hind : IndepFun (fun ω t ↦ Z t ω) (fun ω (_ : Unit) ↦ ξ ω) P := by
    refine hξG.indepFun_of_covariance_eq_zero (fun t ↦ (hZm t).aemeasurable)
      (fun _ ↦ hξ.aemeasurable) fun t _ ↦ ?_
    simp only [Z]
    rw [covariance_fun_sub_left (hL t) (hξ.memLp_two.const_mul _) hξ.memLp_two,
      covariance_const_mul_left, hvar, covariance_comm]
    change h t - h t / v * v = 0
    field_simp
    ring
  have hna : NullSingletonClass (P.map ξ) := by
    rw [hξ.map_eq_gaussianReal]
    refine nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 ?_).ne'
    rwa [← covariance_self hξ.aemeasurable, hvar]
  -- the variable `ξ` differs from every measurable function of the path of `Z`
  have key {g : (I → ℝ) → ℝ} (hg : Measurable g) : ∀ᵐ ω ∂P, ξ ω ≠ g fun t ↦ Z t ω :=
    ae_ne_of_indepFun_of_noAtoms hξ.aemeasurable
      (hg.comp (Measurable.of_eval hZm)).aemeasurable
      (hind.symm.comp (measurable_pi_apply ()) hg) hna
  have hsup (x y : ℝ≥0) : Measurable fun z : I → ℝ ↦ supOn x y fun t ↦ z (toI t) :=
    (measurable_supOn x y).comp (Measurable.of_eval fun t ↦ measurable_pi_apply _)
  have hsup' (x y : ℝ≥0) : Measurable fun z : I → ℝ ↦ supOn x y fun t ↦ -z (toI t) :=
    (measurable_supOn x y).comp (Measurable.of_eval fun t ↦ (measurable_pi_apply _).neg)
  filter_upwards [hX.cont, key (((hsup a (b - a)).sub (hsup c (d - c))).const_mul v),
    key (((hsup' a (b - a)).neg.sub (hsup c (d - c))).const_mul v)] with ω hc h1 h2
  have hY : Continuous fun t ↦ X (toI t) ω := hc.comp continuous_toI
  have e1 : supOn c (d - c) (fun t ↦ X (toI t) ω) = supOn c (d - c) (fun t ↦ Z (toI t) ω) + ξ ω / v := by
    refine supOn_eq_add hY fun t ht ↦ ?_
    rw [add_tsub_cancel_of_le hcd] at ht
    have ht' : (toI t : ℝ) = t := coe_toI (ht.2.trans hd.le)
    simp only [Z]
    rw [hh1 _ (ht'.symm ▸ NNReal.coe_le_coe.2 ht.1) (ht'.symm ▸ NNReal.coe_le_coe.2 ht.2)]
    ring
  have hZX (t : ℝ≥0) (ht : t ∈ Icc a (a + (b - a))) : X (toI t) ω = Z (toI t) ω := by
    rw [add_tsub_cancel_of_le hab] at ht
    have ht' : (toI t : ℝ) = t := coe_toI (ht.2.trans (hbc.le.trans (hcd.trans hd.le)))
    simp only [Z]
    rw [hh0 _ (ht'.symm ▸ NNReal.coe_le_coe.2 ht.2)]
    ring
  have e2 : supOn a (b - a) (fun t ↦ X (toI t) ω) = supOn a (b - a) (fun t ↦ Z (toI t) ω) + 0 :=
    supOn_eq_add hY fun t ht ↦ by rw [hZX t ht, add_zero]
  have e3 : supOn a (b - a) (fun t ↦ -X (toI t) ω) = supOn a (b - a) (fun t ↦ -Z (toI t) ω) + 0 :=
    supOn_eq_add hY.neg fun t ht ↦ by rw [Pi.neg_apply, hZX t ht, add_zero]
  constructor
  · intro heq
    refine h1 ?_
    rw [e1, e2] at heq
    simp only [Pi.sub_apply]
    rw [show ξ ω = v * (ξ ω / v) by field_simp]
    congr 1
    linarith
  · intro heq
    refine h2 ?_
    rw [e1, e3] at heq
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [show ξ ω = v * (ξ ω / v) by field_simp]
    congr 1
    linarith

open Internal.Brownian in
/-- For `b < c ≤ d < 1`, the supremum of a Brownian bridge over `[c, d]` almost surely differs from
its supremum and from its infimum over `[a, b]`. -/
private lemma ae_supOn_bridge_ne [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 1) :
    ∀ᵐ ω ∂P, supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ supOn a (b - a) (fun t ↦ X (toI t) ω) ∧
      supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ -supOn a (b - a) (fun t ↦ -X (toI t) ω) := by
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    exists_measurable_continuous_version hX.isGaussianProcess.aemeasurable hX.cont
  have hYX' (t : I) : Y t =ᵐ[P] X t := hYX.mono fun ω h ↦ h t
  have hY : IsBrownianBridgeReal Y P :=
    { isGaussianProcess := hX.isGaussianProcess.congr fun t ↦ (hYX' t).symm
      integral_eval := fun t ↦ (integral_congr_ae (hYX' t)).trans (hX.integral_eval t)
      covariance_eval := fun s t ↦ by
        rw [← hX.covariance_eval s t, covariance, covariance, integral_congr_ae (hYX' s),
          integral_congr_ae (hYX' t)]
        refine integral_congr_ae ?_
        filter_upwards [hYX' s, hYX' t] with ω h1 h2
        rw [h1, h2]
      cont := ae_of_all _ hYc }
  filter_upwards [ae_supOn_bridge_ne_of_measurable hY hYm hab hbc hcd hd, hYX] with ω h1 h2
  simpa only [h2] using h1

/-! ### Local extremes -/

open Internal.Brownian in
/-- Almost surely, the value of a Brownian bridge at a time `t < 1` of local maximum differs from
its value at any earlier time `s` of local maximum or minimum. -/
private lemma ae_forall_lt_isLocalMax_bridge_ne [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∀ s t : I, s < t → t < 1 → IsLocalExtr (fun u ↦ X u ω) s → IsLocalMax (fun u ↦ X u ω) t →
      X s ω ≠ X t ω := by
  obtain ⟨D₀, hD₀c, hD₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀
  have hDc : D.Countable := hD₀c.insert 0
  have hD : Dense D := hD₀.mono (subset_insert _ _)
  have h0 : (0 : ℝ≥0) ∈ D := mem_insert _ _
  have key : ∀ᵐ ω ∂P, ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≤ b → b < c → c ≤ d → d < 1 →
      supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ supOn a (b - a) (fun t ↦ X (toI t) ω) ∧
      supOn c (d - c) (fun t ↦ X (toI t) ω) ≠ -supOn a (b - a) (fun t ↦ -X (toI t) ω) := by
    refine (ae_ball_iff hDc).2 fun a _ ↦ (ae_ball_iff hDc).2 fun b _ ↦ (ae_ball_iff hDc).2 fun c _ ↦
      (ae_ball_iff hDc).2 fun d _ ↦ ?_
    by_cases h : a ≤ b ∧ b < c ∧ c ≤ d ∧ d < 1
    · filter_upwards [ae_supOn_bridge_ne hX h.1 h.2.1 h.2.2.1 h.2.2.2] with ω h _ _ _ _ using h
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ h
  filter_upwards [hX.cont, key] with ω hc hkey s' t' hst' ht1' hs' ht' heq'
  -- the path as a function on `[0, ∞)`
  set w : ℝ≥0 → ℝ := fun u ↦ X (toI u) ω
  have hw : Continuous w := hc.comp continuous_toI
  set s : ℝ≥0 := unitInterval.toNNReal s'
  set t : ℝ≥0 := unitInterval.toNNReal t'
  have hst : s < t := hst'
  have ht1 : t < 1 := ht1'
  have hsI : toI s = s' := toI_toNNReal s'
  have htI : toI t = t' := toI_toNNReal t'
  have ht : IsLocalMax w t :=
    IsLocalMax.comp_continuous (f := fun u ↦ X u ω) (g := toI) (by rwa [htI]) continuous_toI.continuousAt
  have hs : IsLocalMin w s ∨ IsLocalMax w s := by
    rcases hs' with h | h
    · exact Or.inl (IsLocalMin.comp_continuous (f := fun u ↦ X u ω) (g := toI) (by rwa [hsI])
        continuous_toI.continuousAt)
    · exact Or.inr (IsLocalMax.comp_continuous (f := fun u ↦ X u ω) (g := toI) (by rwa [hsI])
        continuous_toI.continuousAt)
  have heq : w s = w t := by
    simp only [w, hsI, htI]
    exact heq'
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  obtain ⟨c, hcD, d, hdD, hct, htd, hd1, hcd⟩ := exists_Icc_subset_of_dense hD h0 ht1
    (inter_mem ht (Ioi_mem_nhds hrt))
  have hcd' : c + (d - c) = d := add_tsub_cancel_of_le (hct.trans htd)
  have hrc : r < c := (hcd ⟨le_rfl, hct.trans htd⟩).2
  have hSt : supOn c (d - c) w = w t :=
    supOn_eq_of_isMaxOn hw (by rw [hcd']; exact ⟨hct, htd⟩)
      (by rw [hcd']; exact fun x hx ↦ (hcd hx).1)
  rcases hs with hs | hs
  · obtain ⟨a, haD, b, hbD, has, hsb, hbr, hab⟩ := exists_Icc_subset_of_dense hD h0 hsr hs
    have hab' : a + (b - a) = b := add_tsub_cancel_of_le (has.trans hsb)
    have hSs : supOn a (b - a) (fun u ↦ -w u) = -w s :=
      supOn_eq_of_isMaxOn (w := fun u ↦ -w u) hw.neg (by rw [hab']; exact ⟨has, hsb⟩)
        (by rw [hab']; exact fun x hx ↦ neg_le_neg (hab hx))
    refine (hkey a haD b hbD c hcD d hdD (has.trans hsb) (hbr.trans hrc) (hct.trans htd) hd1).2 ?_
    rw [hSt, hSs, neg_neg, heq]
  · obtain ⟨a, haD, b, hbD, has, hsb, hbr, hab⟩ := exists_Icc_subset_of_dense hD h0 hsr hs
    have hab' : a + (b - a) = b := add_tsub_cancel_of_le (has.trans hsb)
    have hSs : supOn a (b - a) w = w s :=
      supOn_eq_of_isMaxOn hw (by rw [hab']; exact ⟨has, hsb⟩)
        (by rw [hab']; exact fun x hx ↦ hab hx)
    refine (hkey a haD b hbD c hcD d hdD (has.trans hsb) (hbr.trans hrc) (hct.trans htd) hd1).1 ?_
    rw [hSt, hSs, heq]

/-- Almost surely, the values of a Brownian bridge at two distinct times `s < t < 1` of local
maximum or minimum are distinct. -/
private lemma ae_forall_lt_isLocalExtr_bridge_ne [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∀ s t : I, s < t → t < 1 → IsLocalExtr (fun u ↦ X u ω) s → IsLocalExtr (fun u ↦ X u ω) t →
      X s ω ≠ X t ω := by
  filter_upwards [ae_forall_lt_isLocalMax_bridge_ne hX, ae_forall_lt_isLocalMax_bridge_ne (bridge_neg hX)]
    with ω h1 h2 s t hst ht1 hs ht heq
  rcases ht with ht | ht
  · exact h2 s t hst ht1 hs.neg ht.neg (congrArg Neg.neg heq)
  · exact h1 s t hst ht1 hs ht heq

/-- [kallenberg2021], Lemma 14.15, for a Brownian bridge: almost surely, the values of the path at
any two distinct times of local maximum or minimum are distinct. Two maxima, two minima, and one of
each are all covered, with one null set for all pairs of times. The extremes are in the wide sense,
for the topology of `[0, 1]`, so that the times `0` and `1` are covered too. -/
theorem ae_forall_isLocalExtr_bridge_ne [IsProbabilityMeasure P] (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∀ s t : I, s ≠ t → IsLocalExtr (fun u ↦ X u ω) s → IsLocalExtr (fun u ↦ X u ω) t →
      X s ω ≠ X t ω := by
  filter_upwards [ae_forall_lt_isLocalExtr_bridge_ne hX, ae_forall_lt_isLocalExtr_bridge_ne (bridge_symm hX),
    ae_not_isLocalExtr_bridge_zero hX] with ω h1 h2 h3
  have hrev {s : I} (hs : IsLocalExtr (fun u ↦ X u ω) s) :
      IsLocalExtr (fun u ↦ X (unitInterval.symm u) ω) (unitInterval.symm s) := by
    have hc : ContinuousAt unitInterval.symm (unitInterval.symm s) :=
      unitInterval.continuous_symm.continuousAt
    rcases hs with h | h
    · exact Or.inl (IsLocalMin.comp_continuous (f := fun u ↦ X u ω) (g := unitInterval.symm)
        (by rwa [unitInterval.symm_symm]) hc)
    · exact Or.inr (IsLocalMax.comp_continuous (f := fun u ↦ X u ω) (g := unitInterval.symm)
        (by rwa [unitInterval.symm_symm]) hc)
  have main : ∀ s t : I, s < t → IsLocalExtr (fun u ↦ X u ω) s → IsLocalExtr (fun u ↦ X u ω) t →
      X s ω ≠ X t ω := by
    intro s t hst hs ht heq
    have hs0 : s ≠ 0 := fun h ↦ h3 (h ▸ hs)
    have hs1 : unitInterval.symm s < 1 := by
      rw [unitInterval.lt_one_iff_ne_one]
      simpa using hs0
    refine h2 (unitInterval.symm t) (unitInterval.symm s) (unitInterval.symm_lt_symm.2 hst) hs1
      (hrev ht) (hrev hs) ?_
    simpa using heq.symm
  intro s t hst hs ht
  rcases hst.lt_or_gt with h | h
  · exact main s t h hs ht
  · exact (main t s h ht hs).symm

end Kallenberg.Internal.Supplements
