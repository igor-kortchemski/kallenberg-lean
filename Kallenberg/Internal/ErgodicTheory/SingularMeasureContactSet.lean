/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Auxiliary results: Measure-determining classes; the contact set of a singular increasing path

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`.

The main lemma is `tendsto_lebesgueNNReal_contact_div`: let `μ` be a locally finite singular measure
on `[0, ∞)` with `t⁻¹ μ (0, t] → c < r`. Then the set of the times `s` with `μ (s, s + u] ≤ r u` for
every `u` has density `1 - c / r`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Measure-determining classes -/

/-- Check of `IsMeasureDetermining`: a class that is stable under finite intersections and generates
the σ-field is measure-determining. -/
theorem isMeasureDetermining_of_isPiSystem {S : Type*} [mS : MeasurableSpace S] {C : Set (Set S)} (hC : IsPiSystem C)
    (hgen : mS = MeasurableSpace.generateFrom C) : IsMeasureDetermining C := by
  refine ⟨fun A hA ↦ ?_, fun μ ν _ _ h ↦ ext_of_generate_finite C hgen hC h (by simp)⟩
  rw [hgen]
  exact MeasurableSpace.measurableSet_generateFrom hA

/-! ### The future infimum of a path with drift, on the real line -/

section RealLine

variable {X : ℝ → ℝ} {r c : ℝ}

/-- The future infimum `inf_{s ≥ t} (r s - X s)`. -/
private noncomputable def futureInf (X : ℝ → ℝ) (r t : ℝ) : ℝ := sInf ((fun s ↦ r * s - X s) '' Ici t)

private lemma bddBelow_drift (hX : Monotone X) (hr : 0 < r) (hcr : c < r) (hlim : Tendsto (fun t ↦ X t / t) atTop (𝓝 c)) (t : ℝ) :
    BddBelow ((fun s ↦ r * s - X s) '' Ici t) := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hlim.eventually_lt_const hcr).and (eventually_gt_atTop 0))
  refine ⟨min 0 (r * t - X S), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : t ≤ s := hs
  rcases le_total S s with h | h
  · obtain ⟨h1, h2⟩ := hS s h
    rw [div_lt_iff₀ h2] at h1
    exact (min_le_left _ _).trans (by simp only; linarith)
  · refine (min_le_right _ _).trans ?_
    have h1 := hX h
    have h2 := mul_le_mul_of_nonneg_left hs' hr.le
    simp only
    linarith

private lemma futureInf_le (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) {t s : ℝ} (h : t ≤ s) :
    futureInf X r t ≤ r * s - X s :=
  csInf_le (hbdd t) ⟨s, h, rfl⟩

private lemma le_futureInf {t a : ℝ} (h : ∀ s, t ≤ s → a ≤ r * s - X s) : a ≤ futureInf X r t := by
  refine le_csInf ⟨_, t, self_mem_Ici, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private lemma futureInf_mono (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) : Monotone (futureInf X r) :=
  fun _ _ h ↦ le_futureInf fun _ hu ↦ futureInf_le hbdd (h.trans hu)

private lemma lipschitzWith_futureInf (hX : Monotone X) (hr : 0 < r) (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) :
    LipschitzWith r.toNNReal (futureInf X r) := by
  refine LipschitzWith.of_le_add_mul' r fun t s ↦ ?_
  rcases le_total t s with h | h
  · exact (futureInf_mono hbdd h).trans (le_add_of_nonneg_right (by positivity))
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), ← sub_le_iff_le_add]
    refine le_futureInf fun u hu ↦ ?_
    rcases le_total t u with h' | h'
    · have h1 := futureInf_le hbdd h'
      have h2 := mul_nonneg hr.le (sub_nonneg.2 h)
      linarith
    · have h1 := futureInf_le hbdd (le_refl t)
      have h2 := hX h'
      have h3 := mul_le_mul_of_nonneg_left hu hr.le
      linarith

private lemma contact_iff (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) (s : ℝ) :
    (∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u) ↔ futureInf X r s = r * s - X s := by
  constructor
  · intro h
    refine le_antisymm (futureInf_le hbdd le_rfl) (le_futureInf fun u hu ↦ ?_)
    have h1 := h (u - s) (sub_nonneg.2 hu)
    rw [add_sub_cancel] at h1
    linarith
  · intro h u hu
    have h1 := futureInf_le hbdd (le_add_of_nonneg_right hu : s ≤ s + u)
    rw [h] at h1
    linarith

private lemma measurableSet_contact_real (hX : Monotone X) (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) :
    MeasurableSet {s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u} := by
  simp_rw [contact_iff hbdd]
  exact measurableSet_eq_fun (futureInf_mono hbdd).measurable ((measurable_const.mul measurable_id).sub hX.measurable)

/-- At a time that is not a contact time, the future infimum is constant on the right. -/
private lemma futureInf_eventuallyEq (hX : Monotone X) (hXr : ∀ x, ContinuousWithinAt X (Ici x) x) (hr : 0 < r)
    (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) {t : ℝ} (ht : futureInf X r t ≠ r * t - X t) :
    ∀ᶠ s in 𝓝[>] t, futureInf X r s = futureInf X r t := by
  have hlt : X t < r * t - futureInf X r t := by
    have := lt_of_le_of_ne (futureInf_le hbdd (le_refl t)) ht
    linarith
  have h1 : ∀ᶠ s in 𝓝[>] t, X s < r * t - futureInf X r t :=
    ((hXr t).mono Ioi_subset_Ici_self).eventually_lt_const hlt
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hts
  refine le_antisymm ?_ (futureInf_mono hbdd (le_of_lt hts))
  -- the infimum over `[t, s)` is at least `r t - X s > A t`
  by_contra! hcon
  have h2 : min (r * t - X s) (futureInf X r s) ≤ futureInf X r t := by
    refine le_futureInf fun u hu ↦ ?_
    rcases le_total s u with h | h
    · exact (min_le_right _ _).trans (futureInf_le hbdd h)
    · refine (min_le_left _ _).trans ?_
      have h3 := hX h
      have h4 := mul_le_mul_of_nonneg_left hu hr.le
      linarith
  rcases min_le_iff.1 h2 with h | h <;> linarith

/-- The derivative of the future infimum is almost everywhere `r` on the contact set and `0`
outside. -/
private lemma ae_deriv_futureInf (hX : Monotone X) (hXr : ∀ x, ContinuousWithinAt X (Ici x) x) (hX0 : ∀ᵐ x, HasDerivAt X 0 x)
    (hr : 0 < r) (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) :
    ∀ᵐ t, deriv (futureInf X r) t = {s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u}.indicator (fun _ ↦ r) t := by
  set D := {s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u} with hD
  filter_upwards [hX0, (lipschitzWith_futureInf hX hr hbdd).ae_differentiableAt_real,
    (countable_setOfPred_isolated_right_within (s := D)).ae_notMem volume] with t hXt hAt hiso
  have hA := hasDerivAt_iff_tendsto_slope.1 hAt.hasDerivAt
  by_cases htD : t ∈ D
  · rw [indicator_of_mem htD]
    have hne : (𝓝[D ∩ Ioi t] t).NeBot := ⟨fun h ↦ hiso ⟨htD, h⟩⟩
    have hle : 𝓝[D ∩ Ioi t] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs ↦ (ne_of_gt hs.2 : s ≠ t)
    refine tendsto_nhds_unique (hA.mono_left hle) ?_
    have h1 : Tendsto (fun s ↦ r - slope X t s) (𝓝[D ∩ Ioi t] t) (𝓝 (r - 0)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hXt).mono_left hle).const_sub r
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h2 : s - t ≠ 0 := (sub_pos.2 hs.2).ne'
    rw [slope_def_field, slope_def_field, (contact_iff hbdd s).1 hs.1, (contact_iff hbdd t).1 htD]
    field_simp
    ring
  · rw [indicator_of_notMem htD]
    have hle : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs ↦ (ne_of_gt hs : s ≠ t)
    refine tendsto_nhds_unique (hA.mono_left hle) (tendsto_const_nhds.congr' ?_)
    filter_upwards [futureInf_eventuallyEq hX hXr hr hbdd fun h ↦ htD ((contact_iff hbdd t).2 h)] with s hs
    rw [slope_def_field, hs, sub_self, zero_div]

/-- The increment of the future infimum is `r` times the Lebesgue measure of the contact set. -/
private lemma futureInf_sub_eq (hX : Monotone X) (hXr : ∀ x, ContinuousWithinAt X (Ici x) x) (hX0 : ∀ᵐ x, HasDerivAt X 0 x)
    (hr : 0 < r) (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) {t : ℝ} (ht : 0 ≤ t) :
    futureInf X r t - futureInf X r 0 = r * volume.real ({s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u} ∩ Ioc 0 t) := by
  rw [← ((lipschitzWith_futureInf hX hr hbdd).lipschitzOnWith).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le ht, integral_congr_ae (ae_restrict_of_ae (ae_deriv_futureInf hX hXr hX0 hr hbdd)),
    integral_indicator_const _ (measurableSet_contact_real hX hbdd), measureReal_restrict_apply (measurableSet_contact_real hX hbdd),
    smul_eq_mul, mul_comm]

private lemma tendsto_futureInf_div (hcr : c < r)
    (hlim : Tendsto (fun t ↦ X t / t) atTop (𝓝 c)) (hbdd : ∀ t, BddBelow ((fun s ↦ r * s - X s) '' Ici t)) :
    Tendsto (fun t ↦ futureInf X r t / t) atTop (𝓝 (r - c)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- a slope `b` with `max a 0 < b < r - c`
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha (sub_pos.2 hcr))
    have hab := (le_max_left _ _).trans_lt hb1
    have hb0 := (le_max_right _ _).trans_lt hb1
    obtain ⟨S, hS⟩ := eventually_atTop.1 ((hlim.eventually_lt_const (show c < r - b by linarith)).and (eventually_gt_atTop 0))
    filter_upwards [eventually_ge_atTop S] with t ht
    refine hab.trans_le ((le_div_iff₀ (hS t ht).2).2 (le_futureInf fun s hs ↦ ?_))
    obtain ⟨h1, h2⟩ := hS s (ht.trans hs)
    rw [div_lt_iff₀ h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hs hb0.le
    linarith
  · filter_upwards [hlim.eventually_const_lt (show r - a < c by linarith), eventually_gt_atTop 0] with t h1 h2
    rw [lt_div_iff₀ h2] at h1
    rw [div_lt_iff₀ h2]
    have h3 := futureInf_le hbdd (le_refl t)
    linarith

/-- The contact lemma for a path on the real line: if `X` is nondecreasing and right-continuous,
with derivative `0` almost everywhere, and if `X t / t → c < r`, then the set of the times `s` such
that `X (s + u) - X s ≤ r u` for every `u ≥ 0` is measurable and has density `1 - c / r`. -/
theorem measurableSet_and_tendsto_volume_contact_div (hX : Monotone X) (hXr : ∀ x, ContinuousWithinAt X (Ici x) x)
    (hX0 : ∀ᵐ x, HasDerivAt X 0 x) (hr : 0 < r) (hcr : c < r) (hlim : Tendsto (fun t ↦ X t / t) atTop (𝓝 c)) :
    MeasurableSet {s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u} ∧
      Tendsto (fun t : ℝ ↦ volume.real ({s : ℝ | ∀ u, 0 ≤ u → X (s + u) - X s ≤ r * u} ∩ Ioc 0 t) / t) atTop (𝓝 (1 - c / r)) := by
  have hbdd := bddBelow_drift hX hr hcr hlim
  refine ⟨measurableSet_contact_real hX hbdd, ?_⟩
  have h1 : Tendsto (fun t ↦ (futureInf X r t / t - futureInf X r 0 / t) / r) atTop (𝓝 ((r - c - 0) / r)) :=
    ((tendsto_futureInf_div hcr hlim hbdd).sub (tendsto_const_nhds.div_atTop tendsto_id)).div_const r
  rw [sub_zero, sub_div, div_self hr.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← sub_div, futureInf_sub_eq hX hXr hX0 hr hbdd ht.le]
  field_simp

end RealLine

/-! ### The path of a singular measure on the half-line -/

section HalfLine

variable {μ : Measure ℝ≥0} {r c : ℝ}

private lemma measure_Ioc_ne_top (hμ : μ.IsBoundedlyFinite) (s t : ℝ≥0) : μ (Ioc s t) ≠ ∞ :=
  (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc s t)).ne

private lemma measureReal_Ioc_sub (hμ : μ.IsBoundedlyFinite) (s u : ℝ≥0) :
    μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) = μ.real (Ioc s (s + u)) := by
  rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ s) (le_self_add : s ≤ s + u),
    measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (measure_Ioc_ne_top hμ _ _) (measure_Ioc_ne_top hμ _ _)]
  ring

/-- The contact condition at `s` in terms of the masses of the intervals `(s, s + u]`, in `[0, ∞]`.
-/
theorem contact_iff_measure_Ioc_le (hμ : μ.IsBoundedlyFinite) (hr : 0 ≤ r) (s : ℝ≥0) :
    (∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u) ↔ ∀ u : ℝ≥0, μ (Ioc s (s + u)) ≤ ENNReal.ofReal (r * u) := by
  refine forall_congr' fun u ↦ ?_
  rw [measureReal_Ioc_sub hμ, ENNReal.le_ofReal_iff_toReal_le (measure_Ioc_ne_top hμ _ _) (by positivity), measureReal_def]

/-- The path `t ↦ μ (0, t]`, extended by `0` to the left of `0`, as a Stieltjes function. -/
private noncomputable def pathStieltjes (hμ : μ.IsBoundedlyFinite) : StieltjesFunction ℝ where
  toFun t := μ.real (Ioc 0 t.toNNReal)
  mono' _ _ h := measureReal_mono (Ioc_subset_Ioc_right (Real.toNNReal_le_toNNReal h)) (measure_Ioc_ne_top hμ _ _)
  right_continuous' x := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h1 := tendsto_measure_biInter_gt (μ := μ) (s := fun t : ℝ ↦ Ioc 0 t.toNNReal) (a := x)
      (fun _ _ ↦ measurableSet_Ioc.nullMeasurableSet) (fun _ _ _ h ↦ Ioc_subset_Ioc_right (Real.toNNReal_le_toNNReal h))
      ⟨x + 1, by simp, measure_Ioc_ne_top hμ _ _⟩
    have h2 : ⋂ t > x, Ioc 0 t.toNNReal = Ioc 0 x.toNNReal := by
      refine Subset.antisymm (fun y hy ↦ ?_) (subset_iInter₂ fun t ht ↦ Ioc_subset_Ioc_right (Real.toNNReal_le_toNNReal (le_of_lt ht)))
      simp only [mem_iInter] at hy
      have h3 : Tendsto Real.toNNReal (𝓝[>] x) (𝓝 x.toNNReal) :=
        continuous_real_toNNReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ⟨(hy (x + 1) (by simp)).1, ge_of_tendsto h3 ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht using (hy t ht).2
    rw [h2] at h1
    exact (ENNReal.tendsto_toReal (measure_Ioc_ne_top hμ _ _)).comp h1

private lemma pathStieltjes_apply (hμ : μ.IsBoundedlyFinite) (t : ℝ) : pathStieltjes hμ t = μ.real (Ioc 0 t.toNNReal) := rfl

private lemma measure_pathStieltjes (hμ : μ.IsBoundedlyFinite) :
    (pathStieltjes hμ).measure = (μ.restrict (Ioi 0)).map ((↑) : ℝ≥0 → ℝ) := by
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  have h1 : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc a b ∩ Ioi 0 = Ioc a.toNNReal b.toNNReal := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal',
      NNReal.coe_zero, max_lt_iff, le_max_iff]
    grind
  have h2 := measureReal_Ioc_sub hμ a.toNNReal (b.toNNReal - a.toNNReal)
  rw [add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal hab.le)] at h2
  rw [StieltjesFunction.measure_Ioc, Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.map_apply,
    Measure.restrict_apply (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.measurable measurableSet_Ioc), h1, pathStieltjes_apply, pathStieltjes_apply,
    h2, ofReal_measureReal (measure_Ioc_ne_top hμ _ _)]

private lemma mutuallySingular_measure_pathStieltjes (hμ : μ.IsBoundedlyFinite) (hsing : μ ⟂ₘ lebesgueNNReal) :
    (pathStieltjes hμ).measure ⟂ₘ volume := by
  obtain ⟨s, hs, h1, h2⟩ := hsing
  rw [lebesgueNNReal, Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply] at h2
  rw [measure_pathStieltjes]
  refine ⟨Iio 0 ∪ (↑) '' s, measurableSet_Iio.union
    (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.measurableSet_image.2 hs), ?_,
    measure_mono_null (fun x hx ↦ ?_) h2⟩
  · rw [Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.map_apply]
    refine measure_mono_null (fun y hy ↦ ?_) (Measure.restrict_le_self.absolutelyContinuous h1)
    rcases hy with hy | ⟨z, hz, hzy⟩
    · exact absurd (show (y : ℝ) < 0 from hy) (not_lt.2 y.2)
    · rwa [← NNReal.coe_injective hzy]
  · simp only [mem_compl_iff, mem_union, mem_Iio, not_or, not_lt] at hx
    exact ⟨⟨x, hx.1⟩, fun h ↦ hx.2 ⟨_, h, rfl⟩, rfl⟩

private lemma ae_hasDerivAt_pathStieltjes (hμ : μ.IsBoundedlyFinite) (hsing : μ ⟂ₘ lebesgueNNReal) :
    ∀ᵐ x, HasDerivAt (pathStieltjes hμ) 0 x := by
  filter_upwards [(pathStieltjes hμ).ae_hasDerivAt, (mutuallySingular_measure_pathStieltjes hμ hsing).rnDeriv_ae_eq_zero] with x h1 h2
  rwa [h2, Pi.zero_apply, ENNReal.toReal_zero] at h1

/-- It is enough to test the contact condition at the rational times. -/
theorem contact_iff_forall_nnrat (hμ : μ.IsBoundedlyFinite) (hr : 0 ≤ r) (s : ℝ≥0) :
    (∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u) ↔
      ∀ q : ℚ≥0, μ.real (Ioc 0 (s + (q : ℝ≥0))) - μ.real (Ioc 0 s) ≤ r * (q : ℝ≥0) := by
  refine ⟨fun h q ↦ h q, fun h u ↦ ?_⟩
  have h1 : Tendsto (fun v : ℝ≥0 ↦ r * (v : ℝ)) (𝓝[>] u) (𝓝 (r * u)) :=
    (continuous_const.mul NNReal.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (show u < v from hv))
  lift q to ℚ≥0 using by exact_mod_cast (u.coe_nonneg.trans hq1.le)
  have hq : ((q : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) := (map_nnratCast NNReal.toRealHom q).trans (by simp)
  rw [← hq] at hq1 hq2
  replace hq1 : u ≤ (q : ℝ≥0) := NNReal.coe_le_coe.1 hq1.le
  replace hq2 : (q : ℝ≥0) ≤ v := NNReal.coe_le_coe.1 hq2.le
  have h2 : μ.real (Ioc 0 (s + u)) ≤ μ.real (Ioc 0 (s + (q : ℝ≥0))) :=
    measureReal_mono (Ioc_subset_Ioc_right (by gcongr)) (measure_Ioc_ne_top hμ _ _)
  have h3 : r * ((q : ℝ≥0) : ℝ) ≤ r * v := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hq2) hr
  linarith [h q]

/-- The contact set of the path of a locally finite measure on `[0, ∞)` is a Borel set. -/
theorem measurableSet_contact (hμ : μ.IsBoundedlyFinite) (hr : 0 ≤ r) :
    MeasurableSet {s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} := by
  have hX : Measurable fun t : ℝ≥0 ↦ μ.real (Ioc 0 t) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Ioc_subset_Ioc_right h) (measure_Ioc_ne_top hμ _ _)
  simp_rw [contact_iff_forall_nnrat hμ hr, ofPred_forall]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le ((hX.comp (measurable_id.add_const _)).sub hX) measurable_const

/-- The Lebesgue measures of the contact set on the half-line and on the real line are the same. -/
private lemma lebesgueNNReal_contact_inter (hμ : μ.IsBoundedlyFinite) (t : ℝ≥0) :
    lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} ∩ Ioc 0 t) =
      volume ({s : ℝ | ∀ u, 0 ≤ u → pathStieltjes hμ (s + u) - pathStieltjes hμ s ≤ r * u} ∩ Ioc 0 (t : ℝ)) := by
  rw [lebesgueNNReal, Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply]
  congr 1
  have h1 : {s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} ∩ Ioc 0 t =
      ((↑) : ℝ≥0 → ℝ) ⁻¹' ({s : ℝ | ∀ u, 0 ≤ u → pathStieltjes hμ (s + u) - pathStieltjes hμ s ≤ r * u} ∩ Ioc 0 (t : ℝ)) := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe, pathStieltjes_apply, NNReal.forall,
      Real.toNNReal_coe]
    refine and_congr_left fun _ ↦ forall₂_congr fun u hu ↦ ?_
    rw [Real.toNNReal_add s.coe_nonneg hu, Real.toNNReal_coe, Real.toNNReal_of_nonneg hu]
    rfl
  rw [h1, image_preimage_eq_of_subset]
  exact fun x hx ↦ ⟨⟨x, hx.2.1.le⟩, rfl⟩

/-- The contact lemma, in real form: let `μ` be a locally finite measure on `[0, ∞)`, singular with
respect to Lebesgue measure, with `μ (0, t] / t → c < r`. Then the set of the times `s` such that
`μ (0, s + u] - μ (0, s] ≤ r u` for every `u` has density `1 - c / r`. This is the analytic part of
[kallenberg2021], Theorem 25.27. -/
theorem tendsto_lebesgueNNReal_real_contact_div (hμ : μ.IsBoundedlyFinite) (hsing : μ ⟂ₘ lebesgueNNReal) (hr : 0 < r) (hcr : c < r)
    (hlim : Tendsto (fun t : ℝ≥0 ↦ μ.real (Ioc 0 t) / t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ *
      lebesgueNNReal.real ({s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} ∩ Ioc 0 t)) atTop (𝓝 (1 - c / r)) := by
  have h1 : Tendsto (fun t : ℝ ↦ pathStieltjes hμ t / t) atTop (𝓝 c) := by
    refine (hlim.comp tendsto_real_toNNReal_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Function.comp_apply, Real.coe_toNNReal t ht, pathStieltjes_apply]
  have h2 := (measurableSet_and_tendsto_volume_contact_div (pathStieltjes hμ).mono (pathStieltjes hμ).right_continuous
    (ae_hasDerivAt_pathStieltjes hμ hsing) hr hcr h1).2.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine h2.congr fun t ↦ ?_
  rw [Function.comp_apply, id_eq, measureReal_def, measureReal_def, lebesgueNNReal_contact_inter hμ, div_eq_inv_mul]

/-- The contact lemma, in `[0, ∞]`: let `μ` be a locally finite measure on `[0, ∞)`, singular with
respect to Lebesgue measure, with `μ (0, t] / t → c < r`. Then the set of the times `s` such that
`μ (0, s + u] - μ (0, s] ≤ r u` for every `u` has density `1 - c / r`. This is the analytic part of
[kallenberg2021], Theorem 25.27. -/
theorem tendsto_lebesgueNNReal_contact_div (hμ : μ.IsBoundedlyFinite) (hsing : μ ⟂ₘ lebesgueNNReal) (hr : 0 < r) (hcr : c < r)
    (hlim : Tendsto (fun t : ℝ≥0 ↦ μ.real (Ioc 0 t) / t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} ∩ Ioc 0 t))
      atTop (𝓝 (ENNReal.ofReal (1 - c / r))) := by
  refine (ENNReal.tendsto_ofReal (tendsto_lebesgueNNReal_real_contact_div hμ hsing hr hcr hlim)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h1 : lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0, μ.real (Ioc 0 (s + u)) - μ.real (Ioc 0 s) ≤ r * u} ∩ Ioc 0 t) ≠ ∞ := by
    rw [lebesgueNNReal_contact_inter hμ]
    exact measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal h1, ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 ht), ENNReal.ofReal_coe_nnreal]

end HalfLine

end Kallenberg.Internal.ErgodicTheory
