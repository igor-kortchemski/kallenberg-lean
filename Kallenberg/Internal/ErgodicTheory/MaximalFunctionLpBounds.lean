/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.LpOperatorAction
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionSupremumBound
public import Kallenberg.Internal.ErgodicTheory.WeakMaximalInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results ([kallenberg2021], 26.3 (iii) for 1 < p < ∞, with the constant)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.OperatorErgodicTheorem`.

* `IsLpVersion.mul_measure_maximalAverage_gt_le`: the weak maximum inequality, directly on `L^p`.
* `IsLpVersion.ofReal_rpow_mul_measure_maximalAverage_abs_gt_le`: its consequence with the `p`-th
  power of `f`.
* `IsLpVersion.ae_maximalAverage_abs_lt_top`: the maximal function of `|f|` is finite almost
  everywhere.
* `eLpNorm_maximalAverage_le_of_onL1`: the strong maximum inequality on `L^p`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-! ### From the weak inequality to the strong inequality -/

private lemma rpow_sub_one_mul_le_rpow {r x q : ℝ} (hr : 0 < r) (hx : r ≤ x) (hq : 1 ≤ q) :
    r ^ (q - 1) * x ≤ x ^ q := by
  have hx0 : 0 < x := hr.trans_le hx
  calc r ^ (q - 1) * x ≤ x ^ (q - 1) * x := by
        have := Real.rpow_le_rpow hr.le hx (sub_nonneg.2 hq)
        gcongr
    _ = x ^ q := by
        rw [Real.rpow_sub_one hx0.ne', div_mul_cancel₀ _ hx0.ne']

/-- If `t μ{G > t} ≤ ∫_{h > t} h` for all `t > 0`, then `∫ G^q ≤ q / (q - 1) ∫ h^q`. The measure is
arbitrary. -/
private lemma lintegral_rpow_le_of_forall_mul_measure_le {G h : S → ℝ} (hG : Measurable G) (hG0 : 0 ≤ᵐ[μ] G)
    (hh : Measurable h) (hh0 : 0 ≤ᵐ[μ] h) {q : ℝ} (hq : 1 < q)
    (H : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {s | t < G s} ≤ ∫⁻ s in {s | t < h s}, ENNReal.ofReal (h s) ∂μ) :
    ∫⁻ s, ENNReal.ofReal (G s ^ q) ∂μ ≤ ENNReal.ofReal (q / (q - 1)) * ∫⁻ s, ENNReal.ofReal (h s ^ q) ∂μ := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  set ρ : Measure S := μ.withDensity fun s ↦ ENNReal.ofReal (h s) with hρ
  have hρh : ∫⁻ s, ENNReal.ofReal (h s ^ (q - 1)) ∂ρ = ∫⁻ s, ENNReal.ofReal (h s ^ q) ∂μ := by
    rw [hρ, lintegral_withDensity_eq_lintegral_mul μ hh.ennreal_ofReal (hh.pow_const (q - 1)).ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [hh0] with s hs
    have hs' : 0 ≤ h s := hs
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hs']
    congr 1
    rcases hs'.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hq0.ne', zero_mul]
    · rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne']
  have hρ0 : 0 ≤ᵐ[ρ] h := (withDensity_absolutelyContinuous μ _).ae_le hh0
  calc ∫⁻ s, ENNReal.ofReal (G s ^ q) ∂μ
      = ENNReal.ofReal q * ∫⁻ t in Set.Ioi (0 : ℝ), μ {s | t < G s} * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul μ hG0 hG.aemeasurable hq0
    _ ≤ ENNReal.ofReal q * ∫⁻ t in Set.Ioi (0 : ℝ), ρ {s | t < h s} * ENNReal.ofReal (t ^ (q - 1 - 1)) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
        have ht0 : 0 < t := ht
        have hpow : t ^ (q - 1) = t * t ^ (q - 1 - 1) := by
          rw [Real.rpow_sub_one ht0.ne' (q - 1), mul_div_cancel₀ _ ht0.ne']
        rw [hpow, ENNReal.ofReal_mul ht0.le, ← mul_assoc, mul_comm (μ _),
          hρ, withDensity_apply _ (measurableSet_lt measurable_const hh)]
        exact mul_le_mul_left (H t ht0) _
    _ = ENNReal.ofReal (q / (q - 1)) *
          (ENNReal.ofReal (q - 1) * ∫⁻ t in Set.Ioi (0 : ℝ), ρ {s | t < h s} * ENNReal.ofReal (t ^ (q - 1 - 1))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq1.ne']
    _ = ENNReal.ofReal (q / (q - 1)) * ∫⁻ s, ENNReal.ofReal (h s ^ q) ∂μ := by
        rw [← lintegral_rpow_eq_lintegral_meas_lt_mul ρ hρ0 hh.aemeasurable hq1, hρh]

/-! ### The weak inequality on `L^p` -/

section OnL1

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}

/-- The weak maximum inequality of [kallenberg2021], Lemma 26.3 (ii), for the action `Tp` on `L^p`
with `p < ∞`: for `h ≥ 0` in `L^p` and `r > 0`, one has `r μ{M h > 2r} ≤ μ(h ; h > r)`. -/
theorem IsLpVersion.mul_measure_maximalAverage_gt_le (hTp : IsLpVersion T Tp) (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞)
    {h : Lp ℝ p μ} (hh : 0 ≤ h) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp h s} ≤
      ∫⁻ s in {s | r < h s}, ENNReal.ofReal (h s) ∂μ := by
  classical
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set G : Set S := {s | r < h s} with hG_def
  have hG_meas : MeasurableSet G := measurableSet_lt measurable_const (Lp.stronglyMeasurable h).measurable
  have hgp : MemLp (G.indicator (h : S → ℝ)) p μ := (Lp.memLp h).indicator hG_meas.nullMeasurableSet
  have hg1 : MemLp (G.indicator (h : S → ℝ)) 1 μ := by
    refine memLp_one_iff_integrable.2 ?_
    refine (((Lp.memLp h).integrable_norm_rpow hp0 hp).const_mul (r ^ (p.toReal - 1))⁻¹).mono'
      ((Lp.stronglyMeasurable h).indicator hG_meas).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    by_cases hsG : s ∈ G
    · have hs : r < h s := hsG
      have hs0 : 0 < h s := hr.trans hs
      rw [Set.indicator_of_mem hsG, Real.norm_of_nonneg hs0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
      exact rpow_sub_one_mul_le_rpow hr hs.le hq1
    · rw [Set.indicator_of_notMem hsG, norm_zero]
      positivity
  set g : Lp ℝ p μ := hgp.toLp _ with hg_def
  set g₁ : Lp ℝ 1 μ := hg1.toLp _ with hg₁_def
  have hg_coe : (g : S → ℝ) =ᵐ[μ] G.indicator (h : S → ℝ) := hgp.coeFn_toLp
  have hg₁_coe : (g₁ : S → ℝ) =ᵐ[μ] G.indicator (h : S → ℝ) := hg1.coeFn_toLp
  have hg₁_nonneg : 0 ≤ g₁ := by
    refine (Lp.coeFn_nonneg g₁).mp ?_
    filter_upwards [hg₁_coe, (Lp.coeFn_nonneg h).mpr hh] with s hs hs0
    rw [hs]
    exact Set.indicator_apply_nonneg fun _ ↦ hs0
  have hsub_le : ∀ᵐ s ∂μ, (h - g : Lp ℝ p μ) s ≤ r := by
    filter_upwards [hg_coe, Lp.coeFn_sub h g] with s hgs hsub
    rw [hsub, Pi.sub_apply, hgs]
    by_cases hsG : s ∈ G
    · rw [Set.indicator_of_mem hsG]
      linarith
    · rw [Set.indicator_of_notMem hsG]
      have : ¬ r < h s := hsG
      linarith
  have hA_le : ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffAverage ℝ Tp id (n + 1) h : Lp ℝ p μ) s ≤ (birkhoffAverage ℝ T id (n + 1) g₁ : Lp ℝ 1 μ) s + r := by
    filter_upwards [ae_all_iff.2 fun k ↦ IsLpVersion.ae_iterate_map_le_of_ae_le hTp hT hp hr.le hsub_le k,
      ae_birkhoffSum_sub_apply (T := Tp) h g, ae_birkhoffSum_eq_sum (T := Tp) (h - g), ae_birkhoffSum_eq_sum (T := Tp) h,
      ae_birkhoffSum_eq_sum (T := Tp) g, ae_birkhoffAverage_coe_eq (U := Tp) h, ae_birkhoffAverage_coe_eq (U := Tp) g,
      ae_all_iff.2 fun n ↦ IsLpVersion.birkhoffAverage_ae_eq hTp (hg₁_coe.trans hg_coe.symm) n]
      with s hiter hsub hsumd hsumh hsumg hAh hAg hAg₁ n
    have hsum_le : ∑ k ∈ Finset.range (n + 1), (Tp^[k] (h - g) : Lp ℝ p μ) s ≤ ((n + 1 : ℕ) : ℝ) * r := by
      calc ∑ k ∈ Finset.range (n + 1), (Tp^[k] (h - g) : Lp ℝ p μ) s
          ≤ ∑ _k ∈ Finset.range (n + 1), r := Finset.sum_le_sum fun k _ ↦ hiter k
        _ = ((n + 1 : ℕ) : ℝ) * r := by simp
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hS_le : (birkhoffSum Tp id (n + 1) h : Lp ℝ p μ) s ≤
        (birkhoffSum Tp id (n + 1) g : Lp ℝ p μ) s + ((n + 1 : ℕ) : ℝ) * r := by
      have h1 := hsub (n + 1)
      rw [hsumd (n + 1)] at h1
      linarith
    rw [hAg₁ (n + 1), hAh (n + 1), hAg (n + 1), ← hsumh (n + 1), ← hsumg (n + 1)]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * (birkhoffSum Tp id (n + 1) h : Lp ℝ p μ) s
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((birkhoffSum Tp id (n + 1) g : Lp ℝ p μ) s + ((n + 1 : ℕ) : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hNpos.le)
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ * (birkhoffSum Tp id (n + 1) g : Lp ℝ p μ) s + r := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hmeasure_le : μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp h s} ≤
      μ {s | (r : EReal) < maximalAverage T g₁ s} := by
    refine measure_mono_ae ?_
    filter_upwards [hA_le] with s hs hlt
    have hlt' : ((2 * r : ℝ) : EReal) < maximalAverage Tp h s := hlt
    rw [maximalAverage, lt_iSup_iff] at hlt'
    obtain ⟨n, hn⟩ := hlt'
    rw [EReal.coe_lt_coe_iff] at hn
    have hle := hs n
    have hlt1 : r < (birkhoffAverage ℝ T id (n + 1) g₁ : Lp ℝ 1 μ) s := by linarith
    change (r : EReal) < maximalAverage T g₁ s
    exact (EReal.coe_lt_coe_iff.mpr hlt1).trans_le
      (le_iSup (fun m : ℕ ↦ (((birkhoffAverage ℝ T id (m + 1) g₁ : Lp ℝ 1 μ) s : ℝ) : EReal)) n)
  have hlintegral_eq : ∫⁻ s, ENNReal.ofReal (g₁ s) ∂μ = ∫⁻ s in G, ENNReal.ofReal (h s) ∂μ := by
    rw [← lintegral_indicator hG_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hg₁_coe] with s hgs
    rw [hgs]
    by_cases hsG : s ∈ G
    · rw [Set.indicator_of_mem hsG, Set.indicator_of_mem hsG]
    · rw [Set.indicator_of_notMem hsG, Set.indicator_of_notMem hsG, ENNReal.ofReal_zero]
  calc ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp h s}
      ≤ ENNReal.ofReal r * μ {s | (r : EReal) < maximalAverage T g₁ s} := by gcongr
    _ ≤ ∫⁻ s, ENNReal.ofReal (g₁ s) ∂μ := mul_measure_maximalAverage_gt_le_lintegral hT g₁ hg₁_nonneg hr
    _ = ∫⁻ s in G, ENNReal.ofReal (h s) ∂μ := hlintegral_eq

omit [Fact (1 ≤ p)] in
private lemma lintegral_ofReal_abs_rpow (f : Lp ℝ p μ) :
    ∫⁻ s, ENNReal.ofReal ((|f| : Lp ℝ p μ) s ^ p.toReal) ∂μ = ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_abs f] with s hs
  rw [hs, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]

/-- A Markov inequality for the maximal function of [kallenberg2021], Lemma 26.3: for `f` in `L^p`
with `p < ∞` and `r > 0`, one has `r^p μ{M |f| > 2r} ≤ ∫ |f|^p`. -/
theorem IsLpVersion.ofReal_rpow_mul_measure_maximalAverage_abs_gt_le (hTp : IsLpVersion T Tp)
    (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞) (f : Lp ℝ p μ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ p.toReal) * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp |f| s} ≤
      ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ := by
  have hp1 : 1 ≤ p := Fact.out
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hG_meas : MeasurableSet {s | r < (|f| : Lp ℝ p μ) s} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hpow : r ^ p.toReal = r ^ (p.toReal - 1) * r := by
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  calc ENNReal.ofReal (r ^ p.toReal) * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp |f| s}
      = ENNReal.ofReal (r ^ (p.toReal - 1)) *
          (ENNReal.ofReal r * μ {s | ((2 * r : ℝ) : EReal) < maximalAverage Tp |f| s}) := by
        rw [hpow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (r ^ (p.toReal - 1)) *
          ∫⁻ s in {s | r < (|f| : Lp ℝ p μ) s}, ENNReal.ofReal ((|f| : Lp ℝ p μ) s) ∂μ := by
        gcongr
        exact IsLpVersion.mul_measure_maximalAverage_gt_le hTp hT hp (abs_nonneg f) hr
    _ = ∫⁻ s in {s | r < (|f| : Lp ℝ p μ) s},
          ENNReal.ofReal (r ^ (p.toReal - 1)) * ENNReal.ofReal ((|f| : Lp ℝ p μ) s) ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in {s | r < (|f| : Lp ℝ p μ) s}, ENNReal.ofReal ((|f| : Lp ℝ p μ) s ^ p.toReal) ∂μ := by
        refine setLIntegral_mono' hG_meas fun s hs ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (rpow_sub_one_mul_le_rpow hr (le_of_lt hs) hq1)
    _ ≤ ∫⁻ s, ENNReal.ofReal ((|f| : Lp ℝ p μ) s ^ p.toReal) ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ := lintegral_ofReal_abs_rpow f

/-- For `f` in `L^p` with `p < ∞`, the maximal function `M |f|` of [kallenberg2021], Lemma 26.3, is
finite almost everywhere. -/
theorem IsLpVersion.ae_maximalAverage_abs_lt_top (hTp : IsLpVersion T Tp)
    (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞) (f : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, maximalAverage Tp |f| s < ⊤ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set C : ℝ≥0∞ := ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ with hC
  have hC_top : C ≠ ∞ := (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.eLpNorm_lt_top f)).ne
  rw [ae_iff]
  by_contra hE
  set c : ℝ≥0∞ := μ {s | ¬ maximalAverage Tp |f| s < ⊤} with hc
  set K : ℝ := (C / c).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hCc : C / c ≠ ∞ := ENNReal.div_ne_top hC_top hE
  have hr : 0 < (K + 1) ^ p.toReal⁻¹ := by positivity
  have h1 := IsLpVersion.ofReal_rpow_mul_measure_maximalAverage_abs_gt_le hTp hT hp f hr
  rw [Real.rpow_inv_rpow (by positivity) hq0.ne'] at h1
  have h2 : ENNReal.ofReal (K + 1) * c ≤ C := by
    refine le_trans ?_ h1
    gcongr
    refine measure_mono fun s hs ↦ ?_
    have hs' : maximalAverage Tp |f| s = ⊤ := not_lt_top_iff.1 hs
    simp only [Set.mem_ofPred_eq, hs']
    exact EReal.coe_lt_top _
  have h3 : ENNReal.ofReal (K + 1) ≤ C / c := (ENNReal.le_div_iff_mul_le (Or.inl hE) (Or.inr hC_top)).2 h2
  have h4 : K + 1 ≤ K := (ENNReal.ofReal_le_iff_le_toReal hCc).1 h3
  linarith

end OnL1

/-! ### The strong inequality on `L^p` -/

/-- [kallenberg2021], Lemma 26.3 (iii), for `1 < p < ∞`, generalized to operators that satisfy the
condition on `L¹` alone, with action `Tp` on `L^p`: for any `f` in `L^p`, one has
`‖M f‖_p ≤ C_p ‖f‖_p`. The book leaves the constant implicit. Here `C_p = 2 (p / (p - 1))^{1/p}`,
which depends only on `p`, as (ii) gives. The operator `Tp` exists and is unique by
`existsUnique_isLpVersion`. -/
theorem eLpNorm_maximalAverage_le_of_onL1 {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    {Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hTp : IsLpVersion T Tp) (f : Lp ℝ p μ) :
    eLpNorm (fun s ↦ (maximalAverage Tp f s).abs) p μ ≤ 2 * (p / (p - 1)) ^ (p.toReal)⁻¹ * eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq1
  have hqi : 0 ≤ (p.toReal)⁻¹ := by positivity
  have hTp_pos : IsPositiveLpContraction Tp := IsLpVersion.isPositiveLpContraction hTp hT hp
  set h : Lp ℝ p μ := |f| with hh_def
  have hh : 0 ≤ h := abs_nonneg f
  set G : S → ℝ := fun s ↦ (maximalAverage Tp h s).toReal / 2 with hG_def
  have hG : Measurable G := (measurable_maximalAverage (U := Tp) h).ereal_toReal.div_const 2
  have hM0 : ∀ᵐ s ∂μ, 0 ≤ maximalAverage Tp h s := by
    filter_upwards [(Lp.coeFn_nonneg h).mpr hh] with s hs
    have h1 : (((birkhoffAverage ℝ Tp id (0 + 1) h : Lp ℝ p μ) s : ℝ) : EReal) ≤ maximalAverage Tp h s :=
      le_iSup (fun n : ℕ ↦ (((birkhoffAverage ℝ Tp id (n + 1) h : Lp ℝ p μ) s : ℝ) : EReal)) 0
    have hA1 : (birkhoffAverage ℝ Tp id (0 + 1) h : Lp ℝ p μ) = h := by simp
    rw [hA1] at h1
    exact (EReal.coe_nonneg.2 hs).trans h1
  have hG0 : 0 ≤ᵐ[μ] G := by
    filter_upwards [hM0] with s hs
    exact div_nonneg (EReal.toReal_nonneg hs) zero_le_two
  have hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {s | t < G s} ≤ ∫⁻ s in {s | t < h s}, ENNReal.ofReal (h s) ∂μ := by
    intro t ht
    refine le_trans ?_ (IsLpVersion.mul_measure_maximalAverage_gt_le hTp hT hp hh ht)
    refine mul_le_mul_right (measure_mono fun s hs ↦ ?_) _
    have hs1 : t < (maximalAverage Tp h s).toReal / 2 := hs
    have hs2 : 2 * t < (maximalAverage Tp h s).toReal := by linarith
    have hne_top : maximalAverage Tp h s ≠ ⊤ := by
      intro h0
      rw [h0, EReal.toReal_top] at hs2
      linarith
    have hne_bot : maximalAverage Tp h s ≠ ⊥ := by
      intro h0
      rw [h0, EReal.toReal_bot] at hs2
      linarith
    change ((2 * t : ℝ) : EReal) < maximalAverage Tp h s
    rw [← EReal.coe_toReal hne_top hne_bot]
    exact EReal.coe_lt_coe_iff.2 hs2
  have hstrong := lintegral_rpow_le_of_forall_mul_measure_le hG hG0 (Lp.stronglyMeasurable h).measurable
    ((Lp.coeFn_nonneg h).mpr hh) hq1 hweak
  rw [lintegral_ofReal_abs_rpow f] at hstrong
  have hconst : ENNReal.ofReal (p.toReal / (p.toReal - 1)) = p / (p - 1) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.2 hq1), ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hp, ENNReal.ofReal_one]
  rw [hconst] at hstrong
  have hmeas : AEStronglyMeasurable (fun s ↦ (maximalAverage Tp f s).abs) μ :=
    (EReal.measurable_abs.comp (measurable_maximalAverage (U := Tp) f)).aestronglyMeasurable
  have hle : ∫⁻ s, ‖(maximalAverage Tp f s).abs‖ₑ ^ p.toReal ∂μ ≤
      2 ^ p.toReal * (p / (p - 1) * ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ) := by
    calc ∫⁻ s, ‖(maximalAverage Tp f s).abs‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ s, 2 ^ p.toReal * ENNReal.ofReal (G s ^ p.toReal) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_abs_maximalAverage_le hTp_pos f, IsLpVersion.ae_maximalAverage_abs_lt_top hTp hT hp f, hG0]
            with s hs hs_top hs0
          have hs0' : 0 ≤ G s := hs0
          have h2G : (maximalAverage Tp h s).toENNReal = 2 * ENNReal.ofReal (G s) := by
            rw [EReal.toENNReal_of_ne_top hs_top.ne, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
            congr 1
            simp only [hG_def]
            ring
          rw [enorm_eq_self, ← ENNReal.ofReal_rpow_of_nonneg hs0' hq0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← h2G]
          exact ENNReal.rpow_le_rpow hs hq0.le
      _ = 2 ^ p.toReal * ∫⁻ s, ENNReal.ofReal (G s ^ p.toReal) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofNat_ne_top)
      _ ≤ 2 ^ p.toReal * (p / (p - 1) * ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ) := by gcongr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hmeas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (Lp.aestronglyMeasurable f), one_div]
  calc (∫⁻ s, ‖(maximalAverage Tp f s).abs‖ₑ ^ p.toReal ∂μ) ^ (p.toReal)⁻¹
      ≤ (2 ^ p.toReal * (p / (p - 1) * ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ)) ^ (p.toReal)⁻¹ := ENNReal.rpow_le_rpow hle hqi
    _ = 2 * (p / (p - 1)) ^ (p.toReal)⁻¹ * (∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ) ^ (p.toReal)⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqi, ENNReal.mul_rpow_of_nonneg _ _ hqi, ENNReal.rpow_rpow_inv hq0.ne', mul_assoc]

end Kallenberg.Internal.ErgodicTheory
