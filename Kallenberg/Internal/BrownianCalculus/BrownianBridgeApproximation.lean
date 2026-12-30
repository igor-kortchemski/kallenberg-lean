/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Brownian.BridgeTransformations
public import Kallenberg.Brownian.GaussianProcesses
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Gaussian approximations for the Brownian bridge

The bridge transformation, Gaussian limits, and the approximation scheme used to construct a
filtration Brownian bridge. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Integration on `ℝ≥0` and elementary calculus -/

/-- Integration on `(0, t]` with `lebesgueNNReal` is integration on `(0, t]` in `ℝ` with Lebesgue
measure. -/
lemma integral_lebesgueNNReal_Ioc_eq_integral_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal = ∫ x in Set.Ioc (0:ℝ) (t:ℝ), f x ∂volume :=
  (setIntegral_Ioc_eq_integral_extendNNReal (fun s : ℝ≥0 => f (s : ℝ)) t).trans <| by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx.1
    simp [extendNNReal, hx0]

/-- Integrability on `(0, t]` with `lebesgueNNReal` is integrability on `(0, t]` in `ℝ` with
Lebesgue measure. -/
private lemma integrableOn_lebesgueNNReal_Ioc_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 t) lebesgueNNReal ↔
      IntegrableOn f (Set.Ioc (0:ℝ) (t:ℝ)) volume := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [← integrable_indicator_iff measurableSet_Ioc (f := fun s : ℝ≥0 ↦ f s),
    ← integrable_indicator_iff measurableSet_Ioc (f := f)]
  set G : ℝ → E := (Set.Ioc (0:ℝ) (t:ℝ)).indicator f
  have hGF : (fun s : ℝ≥0 ↦ G s) = (Set.Ioc 0 t).indicator (fun s : ℝ≥0 ↦ f s) := by
    funext s
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hs' : (s : ℝ) ∈ Set.Ioc (0:ℝ) (t:ℝ) := hs
      simp [G, hs, hs']
    · have hs' : (s : ℝ) ∉ Set.Ioc (0:ℝ) (t:ℝ) := hs
      simp [G, hs, hs']
  rw [← hGF]
  have h1 : Integrable (fun s : ℝ≥0 ↦ G s) lebesgueNNReal ↔
      Integrable G (Measure.map ((↑) : ℝ≥0 → ℝ) lebesgueNNReal) := by
    simpa only [Function.comp_def] using
      (hme.integrable_map_iff (μ := lebesgueNNReal) (g := G)).symm
  have hsupp : Function.support G ⊆ Set.Ici (0:ℝ) := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra h
    apply hx
    have hx' : x ∉ Set.Ioc (0:ℝ) (t:ℝ) := fun h' ↦ h (le_of_lt h'.1)
    simp [G, hx']
  rw [h1, lebesgueNNReal_map_coe]
  exact (integrableOn_iff_integrable_of_support_subset (μ := volume) hsupp)

/-- The integral of `(1 - x)⁻²` on `(a, b]` for `b < 1`. -/
lemma integral_inv_one_sub_sq {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ∫ x in Set.Ioc a b, ((1 - x) ^ 2)⁻¹ = (1 - b)⁻¹ - (1 - a)⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) ((1 - x) ^ 2)⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      have := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
      convert this using 1
      · ext y; simp
      · simp
    have hne : (1 - x) ≠ 0 := by
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.2]
    have h2 := h1.inv hne
    convert h2 using 1
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ ↦ ((1 - x) ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ _ (fun x hx ↦ ?_)
    · fun_prop
    rw [Set.uIcc_of_le hab] at hx
    nlinarith [hx.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Right-endpoint Riemann sums of a continuous function on `[a, b]` converge to its integral on
`(a, b]`. -/
lemma tendsto_riemannSum_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun n : ℕ ↦ ((b - a) / ((n : ℝ) + 1)) *
      ∑ i ∈ Finset.range (n + 1), f (a + (i + 1 : ℝ) * ((b - a) / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ x in Set.Ioc a b, f x ∂volume)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  rw [← intervalIntegral.integral_of_le hab_lt.le]
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (b - a + 1)) with hε'_def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  set h := (b - a) / ((n : ℝ) + 1) with hh_def
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := div_pos hba_pos hnpos
  have hh_lt : h < δ := by
    rw [hh_def, div_lt_iff₀ hnpos]
    have h1 : (b - a) / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h2 : b - a < (n : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at h1
    nlinarith [hδ]
  have hnh : ((n : ℝ) + 1) * h = b - a := by
    rw [hh_def]; field_simp [hnpos.ne']
  let p : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hp0 : p 0 = a := by simp [p]
  have hpn : p (n + 1) = b := by
    simp only [p, Nat.cast_add, Nat.cast_one]
    rw [hnh]
    ring
  have hp_mono : ∀ k, p k ≤ p (k+1) := by
    intro k
    simp only [p, Nat.cast_add, Nat.cast_one]
    nlinarith [hh_pos]
  have hp_diff : ∀ k, p (k+1) - p k = h := by
    intro k
    simp only [p, Nat.cast_add, Nat.cast_one]
    ring
  have hp_in : ∀ k ≤ n+1, p k ∈ Set.Icc a b := by
    intro k hk
    constructor
    · simp only [p]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
    · have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
      have hle : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hnpos]; linarith
      calc p k = a + (b - a) * ((k : ℝ) / ((n : ℝ) + 1)) := by
              simp only [p, hh_def]
              field_simp [hnpos.ne']
        _ ≤ a + (b - a) * 1 := by gcongr
        _ = b := by ring
  have hint : ∀ k < n + 1, IntervalIntegrable f volume (p k) (p (k+1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    apply hf.mono
    intro x hx
    rw [Set.uIcc_of_le (hp_mono k)] at hx
    exact ⟨le_trans (hp_in k (le_of_lt hk)).1 hx.1, le_trans hx.2 (hp_in (k+1) (by omega)).2⟩
  have hsplit : ∫ x in a..b, f x = ∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), f x := by
    rw [← hp0, ← hpn]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals hint
  have hterm : ∀ k < n + 1, ∫ x in p k..p (k+1), f x =
      (∫ x in p k..p (k+1), (f x - f (p (k+1)))) + h * f (p (k+1)) := by
    intro k hk
    have hik := hint k hk
    have hc : IntervalIntegrable (fun _ : ℝ ↦ f (p (k+1))) volume (p k) (p (k+1)) :=
      intervalIntegrable_const
    have hik2 : IntervalIntegrable (fun x : ℝ ↦ f x - f (p (k+1))) volume (p k) (p (k+1)) :=
      hik.sub hc
    have h1 : ∫ x in p k..p (k+1), ((fun x : ℝ ↦ f x - f (p (k+1))) x + f (p (k+1))) =
        (∫ x in p k..p (k+1), (f x - f (p (k+1)))) + ∫ x in p k..p (k+1), f (p (k+1)) :=
      intervalIntegral.integral_add hik2 hc
    have h2 : (fun x : ℝ ↦ f x - f (p (k+1)) + f (p (k+1))) = f := by ext x; ring
    rw [h2] at h1
    have h3 : (∫ x in p k..p (k+1), f (p (k+1))) = h * f (p (k+1)) := by
      rw [intervalIntegral.integral_const, hp_diff k, smul_eq_mul]
    rw [h1, h3]
  have hterm_all : ∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), f x =
      (∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), (f x - f (p (k+1)))) +
        h * ∑ k ∈ Finset.range (n+1), f (p (k+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact hterm k (Finset.mem_range.1 hk)
  have hsum_eq : ((b - a) / ((n : ℝ) + 1)) *
      ∑ i ∈ Finset.range (n + 1), f (a + (i + 1 : ℝ) * ((b - a) / ((n : ℝ) + 1))) =
      h * ∑ k ∈ Finset.range (n+1), f (p (k+1)) := by
    simp only [p, hh_def, Nat.cast_add, Nat.cast_one]
  have hbound : ‖∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), (f x - f (p (k+1)))‖ ≤
      (b - a) * ε' := by
    calc ‖∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), (f x - f (p (k+1)))‖
        ≤ ∑ k ∈ Finset.range (n+1), ‖∫ x in p k..p (k+1), (f x - f (p (k+1)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n+1), ε' * (p (k+1) - p k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun x : ℝ ↦ f x - f (p (k+1))) (C := ε') (a := p k) (b := p (k+1)) (fun x hx ↦ by
              rw [Set.uIoc_of_le (hp_mono k)] at hx
              have hklt : k < n + 1 := Finset.mem_range.1 hk
              have hx_in : x ∈ Set.Icc a b :=
                ⟨le_trans (hp_in k (le_of_lt hklt)).1 (le_of_lt hx.1),
                 le_trans hx.2 (hp_in (k+1) (by omega)).2⟩
              have hdist : dist x (p (k+1)) < δ := by
                rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
                have hsub : p (k+1) - x ≤ p (k+1) - p k := by linarith [hx.1.le]
                rw [show p (k+1) - p k = h by exact hp_diff k] at hsub
                linarith
              have hb := hδ_uc x hx_in (p (k+1)) (hp_in (k+1) (by omega)) hdist
              rw [Real.dist_eq] at hb
              exact hb.le)
          simpa [hp_diff k, abs_of_pos hh_pos] using hb
      _ = (b - a) * ε' := by
          simp_rw [hp_diff]
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          push_cast
          rw [hnh, mul_comm]
  have hdiff : ((b - a) / ((n : ℝ) + 1)) *
        ∑ i ∈ Finset.range (n + 1), f (a + (i + 1 : ℝ) * ((b - a) / ((n : ℝ) + 1))) -
      ∫ x in a..b, f x =
      -(∑ k ∈ Finset.range (n+1), ∫ x in p k..p (k+1), (f x - f (p (k+1)))) := by
    rw [hsplit, hsum_eq, hterm_all]
    ring
  rw [Real.dist_eq, hdiff, abs_neg]
  refine lt_of_le_of_lt hbound ?_
  have hfinal : (b - a) * ε' < ε := by
    rw [hε'_def]
    have hpos : 0 < 2 * (b - a + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith [hε]
  exact hfinal

/-! ### The candidate bridge and its adaptedness -/

omit [IsProbabilityMeasure P] in
/-- A measurable superset of the null set where a Brownian motion is discontinuous or does not
start at `0`. -/
lemma exists_good_null_set {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧
      ∀ ω ∉ N, Continuous (fun s : ℝ≥0 ↦ W s ω) ∧ W 0 ω = 0 := by
  have hgood : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ W s ω) ∧ W 0 ω = 0 :=
    hW.cont.and hW.eval_zero_ae_eq_zero
  have hnull : P {ω | ¬ (Continuous (fun s : ℝ≥0 ↦ W s ω) ∧ W 0 ω = 0)} = 0 := ae_iff.mp hgood
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  exact ⟨N, hNm, hN0, fun ω hω ↦ not_not.mp fun h ↦ hω (hNsub h)⟩

/-- The candidate process `X_t(ω) = W_t(ω) - (1 - t) ∫_0^t W_s(ω)/(1 - s)² ds` for `t < 1`, and
`0` for `t ≥ 1` and outside a null set `N`. -/
noncomputable def bridgeCandidate (W : ℝ≥0 → Ω → ℝ) (N : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : ℝ) < 1 ∧ ω ∉ N then
    W t ω - (1 - (t : ℝ)) * ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal
  else 0

/-- The parametric integral defining `bridgeCandidate` is measurable with respect to `m'` when `W`
is `m'`-adapted on `[0, t]` and continuous on the good set. -/
lemma measurable_integral_bridge {m' : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    {N : Set Ω} {t : ℝ≥0} (hNm : MeasurableSet[m'] N)
    (hW : ∀ r ≤ t, Measurable[m'] (W r))
    (hgood : ∀ ω ∉ N, Continuous fun s : ℝ≥0 ↦ W s ω) (ht : (t : ℝ) < 1) :
    Measurable[m'] (fun ω ↦ if ω ∈ N then 0 else
      ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal) := by
  let G : Ω → ℝ → ℝ := fun ω s ↦
    if ω ∈ N then 0 else W (min s.toNNReal t) ω / (1 - min s (t : ℝ)) ^ 2
  have hG_cont : ∀ ω, Continuous fun s : ℝ ↦ G ω s := by
    intro ω
    by_cases hω : ω ∈ N
    · simp only [G, hω, ↓reduceIte]
      exact continuous_const
    · simp only [G, hω, ↓reduceIte]
      have hcontW : Continuous fun s : ℝ ↦ W (min s.toNNReal t) ω :=
        (hgood ω hω).comp (by fun_prop)
      have hden : ∀ s : ℝ, (1 - min s (t : ℝ)) ^ 2 ≠ 0 := by
        intro s
        have hmin : min s (t : ℝ) ≤ (t : ℝ) := min_le_right _ _
        have hpos : 0 < 1 - min s (t : ℝ) := by linarith
        positivity
      exact hcontW.div (by fun_prop) hden
  have hG_meas : ∀ s : ℝ, Measurable[m'] (fun ω ↦ G ω s) := by
    intro s
    let r : ℝ≥0 := min s.toNNReal t
    have hr : r ≤ t := min_le_right _ _
    have hWr : Measurable[m'] (fun ω ↦ W r ω) := hW r hr
    simp only [G]
    exact Measurable.ite hNm measurable_const (hWr.div_const _)
  have huncurry : Measurable (fun p : ℝ × Ω ↦ G p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun s ω ↦ G ω s)
      (fun ω ↦ hG_cont ω) hG_meas
  have hsm : StronglyMeasurable
      (fun ω ↦ ∫ s : ℝ, G ω s ∂(volume.restrict (Set.Ioc (0:ℝ) (t:ℝ)))) := by
    have h1 : StronglyMeasurable (fun p : Ω × ℝ ↦ G p.1 p.2) := by
      have h2 : StronglyMeasurable (fun p : ℝ × Ω ↦ G p.2 p.1) := huncurry.stronglyMeasurable
      simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
        h2.comp_measurable measurable_swap
    exact StronglyMeasurable.integral_prod_right (f := fun ω s ↦ G ω s) h1
  have hmeasInt : Measurable[m']
      (fun ω ↦ ∫ s : ℝ, G ω s ∂(volume.restrict (Set.Ioc (0:ℝ) (t:ℝ)))) :=
    hsm.measurable
  have heq : (fun ω ↦ if ω ∈ N then 0 else
      ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal) =
      fun ω ↦ ∫ s : ℝ, G ω s ∂(volume.restrict (Set.Ioc (0:ℝ) (t:ℝ))) := by
    funext ω
    by_cases hω : ω ∈ N
    · simp [G, hω]
    · simp only [hω, ↓reduceIte]
      have hfun : (fun s : ℝ≥0 ↦ W s ω / (1 - (s : ℝ)) ^ 2) =
          fun s : ℝ≥0 ↦ W (s : ℝ).toNNReal ω / (1 - (s : ℝ)) ^ 2 := by
        funext s; simp
      rw [hfun]
      rw [integral_lebesgueNNReal_Ioc_eq_integral_Ioc
        (f := fun x : ℝ ↦ W x.toNNReal ω / (1 - x) ^ 2) t]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext s
      simp only [G, hω, ↓reduceIte, Set.indicator_apply, Set.mem_Ioc]
      split_ifs with hs
      · have h1 : min s (t:ℝ) = s := min_eq_left hs.2
        have h2 : min s.toNNReal t = s.toNNReal := by
          apply min_eq_left
          rw [← NNReal.coe_le_coe]
          rw [Real.coe_toNNReal _ (le_of_lt hs.1)]
          exact hs.2
        simp only [h1, h2]
      · rfl
  rw [heq]
  exact hmeasInt

omit [IsProbabilityMeasure P] in
/-- The candidate bridge process is adapted when the filtration is complete for `P`. -/
lemma adapted_bridgeCandidate (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFiltrationBrownianReal 𝓕 P W) (N : Set Ω) (hN0 : P N = 0)
    (hgood : ∀ ω ∉ N, Continuous (fun s : ℝ≥0 ↦ W s ω) ∧ W 0 ω = 0) :
    Adapted 𝓕 (bridgeCandidate W N) := by
  intro t
  by_cases ht : (t : ℝ) < 1
  · have hNm : MeasurableSet[𝓕 t] N := h𝓕.measurableSet_of_null t N hN0
    have hJ : Measurable[𝓕 t] (fun ω ↦ if ω ∈ N then 0 else
        ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal) :=
      measurable_integral_bridge (m' := 𝓕 t) hNm
        (fun r hr ↦ (hW.hasIndepFutureIncrements.adapted r).mono (𝓕.mono hr) le_rfl)
        (fun ω hω ↦ (hgood ω hω).1) ht
    have hWt : Measurable[𝓕 t] (W t) := hW.hasIndepFutureIncrements.adapted t
    have hYraw : Measurable[𝓕 t] (fun ω ↦ if ω ∈ N then 0 else
        W t ω - (1 - (t : ℝ)) * (if ω ∈ N then 0 else
          ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal)) :=
      Measurable.ite hNm measurable_const (hWt.sub (hJ.const_mul _))
    have heq : (fun ω ↦ if ω ∈ N then 0 else
        W t ω - (1 - (t : ℝ)) * (if ω ∈ N then 0 else
          ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal)) =
        (fun ω ↦ if ω ∈ N then 0 else
          W t ω - (1 - (t : ℝ)) *
            ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal) := by
      funext ω
      by_cases hω : ω ∈ N <;> simp [hω]
    rw [heq] at hYraw
    have hXeq : bridgeCandidate W N t = fun ω ↦ if ω ∈ N then 0 else
        W t ω - (1 - (t : ℝ)) *
          ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal := by
      funext ω
      simp only [bridgeCandidate]
      by_cases hω : ω ∈ N
      · simp [hω]
      · simp [ht, hω]
    rw [hXeq]
    exact hYraw
  · have hX : bridgeCandidate W N t = fun _ ↦ (0 : ℝ) := by
      funext ω
      simp only [bridgeCandidate]
      by_cases hp : (t : ℝ) < 1 ∧ ω ∉ N
      · exact absurd hp.1 ht
      · simp only [hp, ↓reduceIte]
    rw [hX]
    exact measurable_const

/-! ### Pathwise calculus for the bridge identity -/

omit [IsProbabilityMeasure P] in
/-- Splitting an integral over `(a, c]` at `b` for a function continuous on `[a, c]`. -/
lemma integral_Ioc_add_Ioc {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Set.Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Set.Ioc a c, f x ∂volume =
      ∫ x in Set.Ioc a b, f x ∂volume + ∫ x in Set.Ioc b c, f x ∂volume := by
  have hI : IntegrableOn f (Set.Icc a c) volume := hf.integrableOn_compact isCompact_Icc
  have hi1 : IntegrableOn f (Set.Ioc a b) volume :=
    hI.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hbc))
  have hi2 : IntegrableOn f (Set.Ioc b c) volume :=
    hI.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hab le_rfl))
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]

omit [IsProbabilityMeasure P] in
/-- Change of variables `v ↦ d + c * v` in an integral over `(a, b]`. -/
lemma integral_comp_add_mul_Ioc {F : ℝ → ℝ} {a b c d : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ v in Set.Ioc a b, F (d + c * v) ∂volume =
      c⁻¹ * ∫ x in Set.Ioc (d + c * a) (d + c * b), F x ∂volume := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_add_mul F hc.ne' d,
    ← intervalIntegral.integral_of_le (by nlinarith : d + c * a ≤ d + c * b)]
  simp [smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure P] in
omit [IsProbabilityMeasure P] in
/-- The pathwise identity underlying the Brownian bridge formula: subtracting `(1-u)` times the
value at `t` from the value at `r = t + (1-t) u`, and re-expressing the integral after changing
variables. -/
lemma path_identity {w : ℝ → ℝ} (hw : Continuous w)
    {t u r : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hr : r = t + (1 - t) * u) :
    ((w r - (1 - r) * ∫ s in Set.Ioc 0 r, w s / (1 - s) ^ 2 ∂volume) -
        (1 - u) * (w t - (1 - t) * ∫ s in Set.Ioc 0 t, w s / (1 - s) ^ 2 ∂volume)) / √(1 - t) =
      (w r - w t) / √(1 - t) -
        (1 - u) * ∫ v in Set.Ioc 0 u,
          ((w (t + (1 - t) * v) - w t) / √(1 - t)) / (1 - v) ^ 2 ∂volume := by
  have hr0 : 0 ≤ r := by nlinarith [ht0, hu0]
  have htr : t ≤ r := by nlinarith [ht0, hu0]
  have hr1 : r < 1 := by nlinarith [ht0, ht1, hu0]
  have hc : 0 < 1 - t := by linarith
  have hFcont : ContinuousOn (fun s : ℝ ↦ w s / (1 - s) ^ 2) (Set.Icc 0 r) := by
    apply ContinuousOn.div hw.continuousOn (by fun_prop)
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr1
    have : 0 < 1 - x := by linarith
    positivity
  have hsplit := integral_Ioc_add_Ioc hFcont ht0 htr
  set Jt := ∫ s in Set.Ioc 0 t, w s / (1 - s) ^ 2 ∂volume with hJt
  set Jtr := ∫ s in Set.Ioc t r, w s / (1 - s) ^ 2 ∂volume with hJtr
  have hJr : ∫ s in Set.Ioc 0 r, w s / (1 - s) ^ 2 ∂volume = Jt + Jtr := hsplit
  have hchange : (1 - t) * Jtr =
      ∫ v in Set.Ioc 0 u, w (t + (1 - t) * v) / (1 - v) ^ 2 ∂volume := by
    have h1 := integral_comp_add_mul_Ioc (F := fun s : ℝ ↦ w s / (1 - s) ^ 2)
      (a := 0) (b := u) (c := 1 - t) (d := t) hc hu0
    have h2 : ∫ v in Set.Ioc 0 u, (fun s : ℝ ↦ w s / (1 - s) ^ 2) (t + (1 - t) * v) ∂volume =
        (1 - t)⁻¹ * Jtr := by
      simpa [hr, Jtr] using h1
    have h3 : ∫ v in Set.Ioc 0 u, (fun s : ℝ ↦ w s / (1 - s) ^ 2) (t + (1 - t) * v) ∂volume =
        (1 - t) ^ (-2 : ℤ) *
          ∫ v in Set.Ioc 0 u, w (t + (1 - t) * v) / (1 - v) ^ 2 ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu1
      have hd : 1 - (t + (1 - t) * v) = (1 - t) * (1 - v) := by ring
      simp only
      rw [hd, mul_pow]
      have h1ne : (1 - t) ≠ 0 := hc.ne'
      have h2ne : (1 - v) ≠ 0 := by linarith
      field_simp
    have h4 : (1 - t)⁻¹ * Jtr =
        (1 - t) ^ (-2 : ℤ) *
          ∫ v in Set.Ioc 0 u, w (t + (1 - t) * v) / (1 - v) ^ 2 ∂volume :=
      h2.symm.trans h3
    have h5 : (1 - t) * Jtr =
        ∫ v in Set.Ioc 0 u, w (t + (1 - t) * v) / (1 - v) ^ 2 ∂volume := by
      have hne : (1 - t) ≠ 0 := hc.ne'
      field_simp at h4 ⊢
      linarith [h4]
    exact h5
  set K := ∫ v in Set.Ioc 0 u, w (t + (1 - t) * v) / (1 - v) ^ 2 ∂volume with hK
  have hJtr' : (1 - r) * Jtr = (1 - u) * K := by
    have h1r : 1 - r = (1 - t) * (1 - u) := by rw [hr]; ring
    rw [h1r]
    calc (1 - t) * (1 - u) * Jtr = (1 - u) * ((1 - t) * Jtr) := by ring
      _ = (1 - u) * K := by rw [hchange]
  have hintK : ∫ v in Set.Ioc 0 u,
      ((w (t + (1 - t) * v) - w t) / √(1 - t)) / (1 - v) ^ 2 ∂volume =
      (1 / √(1 - t)) * K - (w t / √(1 - t)) *
        ∫ v in Set.Ioc 0 u, ((1 - v) ^ 2)⁻¹ ∂volume := by
    have hnum : Continuous fun v : ℝ ↦ (w (t + (1 - t) * v) - w t) / √(1 - t) :=
      ((hw.comp (by fun_prop)).sub continuous_const).div_const _
    have hcont : ContinuousOn (fun v : ℝ ↦ ((w (t + (1 - t) * v) - w t) / √(1 - t)) / (1 - v) ^ 2)
        (Set.Icc 0 u) := by
      apply ContinuousOn.div hnum.continuousOn (by fun_prop)
      intro v hv
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu1
      have : 0 < 1 - v := by linarith
      positivity
    have hcont2 : ContinuousOn (fun v : ℝ ↦ ((1 - v) ^ 2)⁻¹) (Set.Icc 0 u) := by
      apply ContinuousOn.inv₀ (by fun_prop) (fun v hv ↦ ?_)
      have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu1
      nlinarith [hv1]
    have hi1 : IntegrableOn (fun v : ℝ ↦ ((w (t + (1 - t) * v) - w t) / √(1 - t)) / (1 - v) ^ 2)
        (Set.Ioc 0 u) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun v : ℝ ↦ (w (t + (1 - t) * v) / √(1 - t)) / (1 - v) ^ 2)
        (Set.Ioc 0 u) volume := by
      have hnum2 : Continuous fun v : ℝ ↦ w (t + (1 - t) * v) / √(1 - t) :=
        (hw.comp (by fun_prop)).div_const _
      have hcont3 : ContinuousOn (fun v : ℝ ↦ (w (t + (1 - t) * v) / √(1 - t)) / (1 - v) ^ 2)
          (Set.Icc 0 u) := by
        apply ContinuousOn.div hnum2.continuousOn (by fun_prop)
        intro v hv
        have hv1 : v < 1 := lt_of_le_of_lt hv.2 hu1
        have : 0 < 1 - v := by linarith
        positivity
      exact (hcont3.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hi3 : IntegrableOn (fun v : ℝ ↦ (w t / √(1 - t)) * ((1 - v) ^ 2)⁻¹)
        (Set.Ioc 0 u) volume :=
      ((hcont2.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
    have hEq : ∀ v ∈ Set.Ioc 0 u,
        ((w (t + (1 - t) * v) - w t) / √(1 - t)) / (1 - v) ^ 2 =
          (w (t + (1 - t) * v) / √(1 - t)) / (1 - v) ^ 2 -
            (w t / √(1 - t)) * ((1 - v) ^ 2)⁻¹ := by
      intro v hv
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_sub hi2 hi3]
    congr 1
    · have hEq2 : ∀ v ∈ Set.Ioc 0 u,
          (w (t + (1 - t) * v) / √(1 - t)) / (1 - v) ^ 2 =
            (1 / √(1 - t)) * (w (t + (1 - t) * v) / (1 - v) ^ 2) := by
        intro v hv
        field_simp
      rw [setIntegral_congr_fun measurableSet_Ioc hEq2, integral_const_mul]
    · rw [integral_const_mul]
  have h1u : ∫ v in Set.Ioc 0 u, ((1 - v) ^ 2)⁻¹ ∂volume = u / (1 - u) := by
    rw [integral_inv_one_sub_sq hu0 hu1]
    have h1u' : (1 - u) ≠ 0 := by linarith
    field_simp
    ring
  rw [hJr, hintK]
  have hrewrite : (1 - r) * (Jt + Jtr) = (1 - r) * Jt + (1 - u) * K := by
    rw [mul_add, hJtr']
  rw [hrewrite, h1u]
  have h1r : 1 - r = (1 - t) * (1 - u) := by rw [hr]; ring
  have h1t : 1 - t ≠ 0 := hc.ne'
  have h1u' : 1 - u ≠ 0 := by linarith
  rw [h1r]
  field_simp
  ring

/-! ### The bridge transform of a Brownian motion -/

/-- The pathwise functional `G_B(0, r) = B_r/(1-r) - ∫_0^r B_s/(1-s)² ds`. -/
noncomputable def bridgeG (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  B r ω / (1 - (r : ℝ)) - ∫ q in Set.Ioc 0 r, B q ω / (1 - (q : ℝ)) ^ 2 ∂lebesgueNNReal

/-- The candidate Brownian motion `s ↦ G_B(0, s/(1+s))`. -/
noncomputable def bridgeC (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  bridgeG B (unitInterval.toNNReal (unitInterval.divOneAdd s)) ω

/-- The bridge transform of a process `B`, `u ↦ B_u - (1-u) ∫_0^u B_s/(1-s)² ds`, with value
`0` at the endpoints. -/
noncomputable def bridgeTransform (B : ℝ≥0 → Ω → ℝ) (u : I) (ω : Ω) : ℝ :=
  if u = 0 ∨ u = 1 then 0 else
    B (unitInterval.toNNReal u) ω - (1 - (u : ℝ)) *
      ∫ s in Set.Ioc 0 (unitInterval.toNNReal u), B s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal

/-- The bridge formula obtained from `bridgeC`, as in Chapter 14. -/
noncomputable def bridgeBridge (B : ℝ≥0 → Ω → ℝ) (u : I) (ω : Ω) : ℝ :=
  if u = 0 ∨ u = 1 then 0 else (1 - (u : ℝ)) *
    bridgeC B (unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u)) ω

/-- For `u ∈ (0, 1)`, the point `u / (1 - u)` maps back to `u` under `divOneAdd`. -/
lemma divOneAdd_div_toNNReal_symm {u : I} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    unitInterval.divOneAdd (unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u)) = u := by
  apply Subtype.ext
  have h0 : (u : ℝ) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have h1 : (u : ℝ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
  have hsymm : unitInterval.toNNReal (unitInterval.symm u) ≠ 0 := by
    intro h
    have hreal : 1 - (u : ℝ) = 0 := by
      have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
      simpa [unitInterval.coe_symm_eq, unitInterval.coe_toNNReal] using this
    exact h1 (by linarith)
  have hs_coe : ((unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u) : ℝ≥0) : ℝ) =
      (u : ℝ) / (1 - (u : ℝ)) := by
    simp [NNReal.coe_div, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  change ((unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u) : ℝ≥0) : ℝ) /
      (1 + ((unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u) : ℝ≥0) : ℝ)) =
      (u : ℝ)
  rw [hs_coe]
  field_simp [h0, h1]
  ring

/-- The two bridge formulas agree: `bridgeTransform B = bridgeBridge B`. -/
lemma bridgeTransform_eq_bridgeBridge (B : ℝ≥0 → Ω → ℝ) :
    bridgeTransform B = bridgeBridge B := by
  funext u ω
  by_cases h : u = 0 ∨ u = 1
  · simp [bridgeTransform, bridgeBridge, h]
  · have hu0 : u ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hu1 : u ≠ 1 := fun h1 ↦ h (Or.inr h1)
    have hdiv := divOneAdd_div_toNNReal_symm hu0 hu1
    have hto : unitInterval.toNNReal (unitInterval.divOneAdd
        (unitInterval.toNNReal u / unitInterval.toNNReal (unitInterval.symm u))) =
        unitInterval.toNNReal u := by
      rw [hdiv]
    have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h' ↦ hu1 (Subtype.ext h'))
    have hu1' : (1 - (u : ℝ)) ≠ 0 := by linarith
    simp only [bridgeTransform, bridgeBridge, h, ↓reduceIte, bridgeC, hto, bridgeG,
      unitInterval.coe_toNNReal]
    field_simp [hu1']

/-! ### Limits of centered Gaussian random variables -/

omit [IsProbabilityMeasure P] in
/-- The characteristic function of a centered Gaussian real variable. -/
lemma charFun_map_eq_of_hasGaussianLaw
    {X : Ω → ℝ} (hXg : HasGaussianLaw X P) (hXm : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    charFun (P.map X) t = Complex.exp (Complex.ofReal (-(t ^ 2 * Var[X; P] / 2))) := by
  rw [hXg.charFun_map_eq t]
  have hmean : (∫ ω, (fun ω ↦ inner ℝ t (X ω)) ω ∂P) = 0 := by
    have h : (fun ω ↦ inner ℝ t (X ω)) = fun ω ↦ t * X ω := by
      funext ω; simp [mul_comm]
    rw [h, integral_const_mul, hXm, mul_zero]
  have hvar : Var[fun ω ↦ inner ℝ t (X ω); P] = t ^ 2 * Var[X; P] := by
    have h : (fun ω ↦ inner ℝ t (X ω)) = fun ω ↦ t * X ω := by
      funext ω; simp [mul_comm]
    rw [h, variance_const_mul]
  rw [hmean, hvar]
  congr 2
  push_cast
  ring

/-- An almost sure limit of centered Gaussian real random variables with uniformly bounded variances
is centered Gaussian, has mean zero, and its variance is the limit of the variances. -/
lemma hasGaussianLaw_of_tendsto_ae_of_bounded_variance {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hXg : ∀ n, HasGaussianLaw (X n) P) (hXm : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hXlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hbound : ∃ C, ∀ n, Var[X n; P] ≤ C) :
    HasGaussianLaw Y P ∧ ∫ ω, Y ω ∂P = 0 ∧
      ∃ σ2 : ℝ, 0 ≤ σ2 ∧ Tendsto (fun n ↦ Var[X n; P]) atTop (𝓝 σ2) ∧ Var[Y; P] = σ2 := by
  have hcharn (n : ℕ) (t : ℝ) :
      charFun (P.map (X n)) t = Complex.exp (Complex.ofReal (-(t ^ 2 * Var[X n; P] / 2))) :=
    charFun_map_eq_of_hasGaussianLaw (hXg n) (hXm n) t
  have hYae : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω ↦ X n ω)
      (fun n ↦ (hXg n).aemeasurable) hXlim
  have hcharY (t : ℝ) : Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (P.map Y) t)) := by
    have hF : ∀ n, charFun (P.map (X n)) t =
        ∫ ω, Complex.exp (↑(t * X n ω) * Complex.I) ∂P := by
      intro n
      rw [charFun_apply_real, MeasureTheory.integral_map (hXg n).aemeasurable (by fun_prop)]
      congr 1
      ext ω
      norm_cast
    have hFY : charFun (P.map Y) t =
        ∫ ω, Complex.exp (↑(t * Y ω) * Complex.I) ∂P := by
      rw [charFun_apply_real, MeasureTheory.integral_map hYae (by fun_prop)]
      congr 1
      ext ω
      norm_cast
    rw [hFY]
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Complex.exp (↑(t * X n ω) * Complex.I))
        atTop (𝓝 (Complex.exp (↑(t * Y ω) * Complex.I))) := by
      refine hXlim.mono fun ω h ↦ ?_
      have h1 : Tendsto (fun n ↦ ((t * X n ω : ℝ) : ℂ)) atTop (𝓝 ((t * Y ω : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (h.const_mul t)
      have h2 : Tendsto (fun n ↦ ((t * X n ω : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 (((t * Y ω : ℝ) : ℂ) * Complex.I)) := h1.mul_const Complex.I
      exact (Complex.continuous_exp.tendsto _).comp h2
    have hmeas : ∀ᶠ n in atTop,
        AEStronglyMeasurable (fun ω ↦ Complex.exp (↑(t * X n ω) * Complex.I)) P := by
      refine Eventually.of_forall fun n ↦ ?_
      exact (Complex.continuous_exp.measurable.comp_aemeasurable
        (((Complex.continuous_ofReal.measurable.comp_aemeasurable
          ((hXg n).aemeasurable.const_mul t)).mul_const Complex.I))).aestronglyMeasurable
    have hbound_pt : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
        ‖Complex.exp (↑(t * X n ω) * Complex.I)‖ ≤ 1 := by
      refine Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_
      exact (Complex.norm_exp_ofReal_mul_I (t * X n ω)).le
    have hDCT := tendsto_integral_filter_of_norm_le_const (F := fun n ω ↦
      Complex.exp (↑(t * X n ω) * Complex.I))
      (f := fun ω ↦ Complex.exp (↑(t * Y ω) * Complex.I)) hmeas ⟨1, hbound_pt⟩ hlim
    simpa only [hF] using hDCT
  -- variance of the limit through the characteristic function at `1`
  let C := hbound.choose
  have hC : ∀ n, Var[X n; P] ≤ C := hbound.choose_spec
  let L : ℝ := ‖charFun (P.map Y) 1‖
  have hnormn (n : ℕ) : ‖charFun (P.map (X n)) 1‖ = Real.exp (-(Var[X n; P] / 2)) := by
    rw [hcharn n 1, Complex.norm_exp]
    simp
  have hLlim : Tendsto (fun n ↦ Real.exp (-(Var[X n; P] / 2))) atTop (𝓝 L) := by
    have hthis : Tendsto (fun n ↦ ‖charFun (P.map (X n)) 1‖) atTop (𝓝 L) := by
      simpa only [L, Function.comp_def] using
        (continuous_norm.tendsto (charFun (P.map Y) 1)).comp (hcharY 1)
    have heq : (fun n ↦ Real.exp (-(Var[X n; P] / 2))) =
        fun n ↦ ‖charFun (P.map (X n)) 1‖ := funext fun n ↦ (hnormn n).symm
    rw [heq]
    exact hthis
  have hLpos : 0 < L := by
    have hge : Real.exp (-(C / 2)) ≤ L := by
      refine ge_of_tendsto hLlim (Eventually.of_forall fun n ↦ ?_)
      exact Real.exp_le_exp.mpr (by linarith [variance_nonneg (X n) P, hC n])
    have hpos : 0 < Real.exp (-(C / 2)) := Real.exp_pos _
    linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  let σ2 : ℝ := -2 * Real.log L
  have hσ : Tendsto (fun n ↦ Var[X n; P]) atTop (𝓝 σ2) := by
    have hlog : Tendsto (fun n ↦ -(Var[X n; P] / 2)) atTop (𝓝 (Real.log L)) := by
      have h1 : Tendsto (fun n ↦ Real.log (Real.exp (-(Var[X n; P] / 2)))) atTop (𝓝 (Real.log L)) :=
        (Real.continuousAt_log hLne).tendsto.comp hLlim
      simpa only [Real.log_exp] using h1
    have h2 := hlog.const_mul (-2)
    have heq : (fun n : ℕ ↦ -2 * -(Var[X n; P] / 2)) = fun n ↦ Var[X n; P] := by
      funext n; ring
    rw [heq] at h2
    simpa only [σ2] using h2
  have hσ_nonneg : 0 ≤ σ2 := by
    have hLe : L ≤ 1 := by
      simpa only [L] using norm_charFun_le_one (μ := P.map Y) (1 : ℝ)
    have := Real.log_nonpos (le_of_lt hLpos) hLe
    dsimp only [σ2]
    linarith
  have hcharY_formula (t : ℝ) :
      charFun (P.map Y) t = Complex.exp (Complex.ofReal (-(t ^ 2 * σ2 / 2))) := by
    have h1 : Tendsto (fun n ↦ -(t ^ 2 * Var[X n; P] / 2)) atTop (𝓝 (-(t ^ 2 * σ2 / 2))) := by
      have h2 := ((hσ.const_mul (t ^ 2)).neg).div_const 2
      have heq : (fun n : ℕ ↦ -(t ^ 2 * Var[X n; P]) / 2) =
          fun n ↦ -(t ^ 2 * Var[X n; P] / 2) := by
        funext n; ring
      rw [heq] at h2
      simpa only [neg_div] using h2
    have h3 : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-(t ^ 2 * Var[X n; P] / 2)))) atTop
        (𝓝 (Complex.exp (Complex.ofReal (-(t ^ 2 * σ2 / 2))))) :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _ |>.comp h1
    exact tendsto_nhds_unique (hcharY t) (by simpa only [hcharn] using h3)
  -- the limit is Gaussian
  let f : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := σ2 • ContinuousLinearMap.mul ℝ ℝ
  have hf : f.toBilinForm.IsPosSemidef := by
    refine { eq := ?_, nonneg := ?_ }
    · intro x y
      simp [f, mul_comm, mul_assoc]
    · intro x
      have hval : f.toBilinForm x x = σ2 * (x * x) := by simp [f]
      rw [hval]
      exact mul_nonneg hσ_nonneg (mul_self_nonneg x)
  have hgauss_hyp (t : ℝ) :
      charFun (P.map Y) t = Complex.exp (↑(inner ℝ t (0:ℝ)) * Complex.I - ↑((f t) t) / 2) := by
    rw [hcharY_formula t]
    congr 1
    simp [f]
    ring
  have hgauss : IsGaussian (P.map Y) :=
    (isGaussian_iff_gaussian_charFun (μ := P.map Y)).2 ⟨0, f, hf, hgauss_hyp⟩
  have hc := gaussian_charFun_congr (μ := P.map Y) 0 f hf hgauss_hyp
  have hmean0 : ∫ x : ℝ, x ∂(P.map Y) = 0 := hc.1.symm
  have hcovf : f = covarianceBilin (P.map Y) := hc.2
  have hYintegral : ∫ ω, Y ω ∂P = 0 := by
    have h := MeasureTheory.integral_map hYae (f := fun x : ℝ ↦ x) (by fun_prop)
    rw [← h]
    exact hmean0
  have hYvar : Var[Y; P] = σ2 := by
    have h1 : ((covarianceBilin (P.map Y)) 1) 1 = Var[id; P.map Y] := by
      simpa using covarianceBilin_real_self (μ := P.map Y) 1
    have h2 : (f 1) 1 = σ2 := by simp [f]
    rw [← variance_id_map hYae, ← h1, ← hcovf, h2]
  have hYlaw : HasGaussianLaw Y P := by
    refine (hasGaussianLaw_iff_charFun_map_eq (P := P) hYae).2 fun t ↦ ?_
    rw [hcharY_formula t]
    congr 1
    have hmean_t : ∫ ω, inner ℝ t (Y ω) ∂P = 0 := by
      have hfun : (fun ω ↦ inner ℝ t (Y ω)) = fun ω ↦ t * Y ω := by
        funext ω; simp [mul_comm]
      rw [hfun, integral_const_mul, hYintegral, mul_zero]
    have hvar_t : Var[fun ω ↦ inner ℝ t (Y ω); P] = t ^ 2 * σ2 := by
      have hfun : (fun ω ↦ inner ℝ t (Y ω)) = fun ω ↦ t * Y ω := by
        funext ω; simp [mul_comm]
      rw [hfun, variance_const_mul, hYvar]
    rw [hmean_t, hvar_t]
    push_cast
    ring
  exact ⟨hYlaw, hYintegral, σ2, hσ_nonneg, hσ, hYvar⟩

end Kallenberg.Internal.BrownianCalculus
