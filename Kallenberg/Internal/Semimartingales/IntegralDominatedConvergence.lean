/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.PathIntegrals

/-! # Dominated convergence for the integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Locally bounded, predictable processes -/

section Bounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Used for [kallenberg2021], Theorem 20.4 (ii): a predictable process `W` with `|W| ≤ V` on
`(0, ∞)`, almost surely, is locally bounded if `V` is. -/
theorem isLocallyBoundedPredictable_of_abs_le_of_pos {V W : ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (hW : IsPredictableProcess 𝓕 P W) (h : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → |W s ω| ≤ V s ω) :
    IsLocallyBoundedPredictable 𝓕 P W := by
  obtain ⟨τ, hτ, hb⟩ := hV.exists_localizing
  refine ⟨hW, τ, hτ, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb n
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with ω h1 h2 s hs hsn
  exact (h2 s hs).trans ((le_abs_self _).trans (h1 s hs hsn))

/-- A linear combination of locally bounded, predictable processes is locally bounded and
predictable. -/
private lemma isLocallyBoundedPredictable_linear {U V : ℝ≥0 → Ω → ℝ} (hU : IsLocallyBoundedPredictable 𝓕 P U)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) (a b : ℝ) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ a * U t ω + b * V t ω := by
  obtain ⟨σ, hσ, hb⟩ := hU.exists_localizing
  obtain ⟨τ, hτ, hc⟩ := hV.exists_localizing
  refine ⟨isPredictableProcess_add (isPredictableProcess_const_mul a hU.isPredictableProcess)
    (isPredictableProcess_const_mul b hV.isPredictableProcess), min σ τ, hσ.min hτ, fun n ↦ ?_⟩
  obtain ⟨B, hB⟩ := hb n
  obtain ⟨C, hC⟩ := hc n
  refine ⟨|a| * B + |b| * C, ?_⟩
  filter_upwards [hB, hC] with ω h1 h2 s hs hsn
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h1 s hs (hsn.trans (min_le_left _ _))) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (h2 s hs (hsn.trans (min_le_right _ _))) (abs_nonneg b))

/-- Dominated convergence for the integrals `(|W n|^k · R)_t`, for a nondecreasing adapted process
`R`: almost surely, the paths of the `W n` are bounded on `(0, t]` by one constant, and they tend to
`0` there. -/
private lemma tendstoInMeasure_increasingIntegral_pow [IsFiniteMeasure P] {R : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ} (hR : Adapted 𝓕 R)
    (hmono : ∀ ω, Monotone fun t ↦ R t ω) (hrc : ∀ ω, IsRightContinuous fun t ↦ R t ω) (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    {k : ℕ} (hk : k ≠ 0) {t : ℝ≥0} (hbound : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |W n s ω| ≤ C)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ W n s ω) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω‖ₑ ^ k) R t) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_zero_of_ae (fun n ↦ aemeasurable_increasingIntegral_pow hR hmono hrc (hW n) k t) ?_
  filter_upwards [hbound, hlim, ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hW n)] with ω ⟨C, hC⟩ h1 h2
  have h3 := tendsto_lintegral_of_dominated_convergence (μ := (pathMeasure fun s ↦ R s ω).restrict (Set.Ioc 0 t))
    (F := fun n s ↦ ‖W n s ω‖ₑ ^ k) (f := fun _ ↦ 0) (fun _ ↦ ENNReal.ofReal C ^ k) (fun n ↦ (h2 n).enorm.pow_const k)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_)) ?_
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_))
  · simpa only [lintegral_zero, increasingIntegral] using h3
  · refine pow_le_pow_left' ?_ k
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC n s hs.1 hs.2)
  · rw [setLIntegral_const]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (pathMeasure_lt_top (hmono ω) (hrc ω) t)).ne
  · have h4 := ((ENNReal.continuous_pow k).comp continuous_enorm).continuousAt.tendsto.comp (h1 s hs.1 hs.2)
    simpa only [Function.comp_def, enorm_zero, zero_pow hk] using h4

end Bounds

/-! ### Dominated convergence -/

section Convergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.4 (ii), on a fixed interval: let `Y n = W n · X`. Suppose
that almost surely the paths of the `W n` are bounded on `(0, t]` by one constant, which may depend
on `ω`, and tend to `0` at all times of `(0, t]`. Then `(W n · X)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_predictableIntegral_of_ae_bounded (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {W Y : ℕ → ℝ≥0 → Ω → ℝ} (hY : ∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n)) {t : ℝ≥0}
    (hbound : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |W n s ω| ≤ C)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ W n s ω) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (Y n) t) atTop (fun _ ↦ 0) := by
  have hWb (n : ℕ) : IsLocallyBoundedPredictable 𝓕 P (W n) := (hY n).1
  have hWp (n : ℕ) : IsPredictableProcess 𝓕 P (W n) := (hWb n).isPredictableProcess
  obtain ⟨-, M, A, I₀, hdec, hI₀, -⟩ := hY 0
  have hM := hI₀.integrator
  choose I hI using fun n ↦ exists_isL2MartingaleIntegral h𝓕 hM (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM (hWb n))
  have hYI (n : ℕ) := (isPredictableIntegral_iff h𝓕 hdec (hWb n) (hI n) (Y n)).1 (hY n)
  -- the local martingale part
  obtain ⟨-, Q, hQc, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hQi := hQc.isIncreasingProcess
  have hQ := (hiff Q).2 (.of_forall fun _ _ ↦ rfl)
  have h1 : TendstoInMeasure P (fun n ↦ runningSup (I n) t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (M := fun _ t ω ↦ M t ω - M 0 ω) (Q := fun _ ↦ Q) hI (fun _ ↦ hQ)
      (tendstoInMeasure_increasingIntegral_pow hQi.adapted hQi.mono hQi.isRightContinuous hWp two_ne_zero hbound hlim)
  -- the part of locally finite variation
  obtain ⟨A', hA'a, hA'c, hA'v, hAA'⟩ := exists_isCadlag_indistinguishable_of_ae h𝓕 hdec.adapted_variation hdec.isCadlag_variation
    hdec.hasLocallyFiniteVariation
  have h2 : TendstoInMeasure P (fun n ↦ runningSup (finiteVariationIntegral (W n) A) t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) (tendstoInMeasure_increasingIntegral_pow
      (R := fun t ω ↦ pathVariation (fun s ↦ A' s ω) t) (adapted_pathVariation hA'a fun ω ↦ (hA'c ω).isRightContinuous)
      (fun ω ↦ monotone_pathVariation (hA'v ω)) (fun ω ↦ isRightContinuous_pathVariation (hA'v ω) (hA'c ω).isRightContinuous)
      hWp one_ne_zero hbound hlim)
    filter_upwards [hAA', hbound, ae_measurable_path_of_isPredictableProcess (hWp n)] with ω h3 ⟨C, hC⟩ h4
    have hrc := (hA'c ω).isRightContinuous
    simp only [runningSup, finiteVariationIntegral, h3, increasingIntegral, pow_one]
    exact iSup_enorm_pathIntegral_le (hA'v ω) hrc (integrableOn_pathVariationMeasure_of_bound (hA'v ω) hrc h4 (hC n))
  refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) (tendstoInMeasure_zero_add h1 h2)
  filter_upwards [hYI n] with ω h3
  rw [runningSup_congr (M' := I n + finiteVariationIntegral (W n) A) h3]
  exact runningSup_add_le _ _ t ω

/-- [kallenberg2021], Theorem 20.4 (ii), dominated convergence: let `V` be locally bounded and
predictable, and `W n` predictable with, outside one null set, `|W n| ≤ V` and `W n → 0` at all
times `s > 0`. Then the `W n` are locally bounded, and `(W n · X)*_t → 0` in probability for every
`t`. The book assumes that `W n` is locally bounded. -/
theorem tendstoInMeasure_runningSup_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ W n s ω) atTop (𝓝 0)) :
    (∀ n, IsLocallyBoundedPredictable 𝓕 P (W n)) ∧
      ∀ Y : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n)) →
        ∀ t, TendstoInMeasure P (fun n ↦ runningSup (Y n) t) atTop (fun _ ↦ 0) := by
  refine ⟨fun n ↦ isLocallyBoundedPredictable_of_abs_le_of_pos hV (hW n) (hbound.mono fun ω h ↦ h n), fun Y hY t ↦ ?_⟩
  refine tendstoInMeasure_runningSup_predictableIntegral_of_ae_bounded h𝓕 hY ?_ (hlim.mono fun ω h s hs _ ↦ h s hs)
  filter_upwards [hbound, ae_exists_bound_of_isLocallyBoundedPredictable hV] with ω h1 h2
  obtain ⟨C, hC⟩ := h2 t
  exact ⟨C, fun n s hs hst ↦ (h1 n s hs).trans ((le_abs_self _).trans (hC s hs hst))⟩

/-- The integral of a difference of integrands, `(U - V) · X = U · X - V · X`. -/
private lemma isPredictableIntegral_sub (h𝓕 : 𝓕.IsCompleteFor P) {X U V I J : ℝ≥0 → Ω → ℝ} (hI : IsPredictableIntegral 𝓕 P X U I)
    (hJ : IsPredictableIntegral 𝓕 P X V J) :
    IsPredictableIntegral 𝓕 P X (fun t ω ↦ U t ω - V t ω) fun t ω ↦ I t ω - J t ω := by
  obtain ⟨hU, M, A, K, hdec, hK, hIK⟩ := hI
  have hV := hJ.1
  have hM := hK.integrator
  obtain ⟨L, hL⟩ := exists_isL2MartingaleIntegral h𝓕 hM (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM hV)
  have hJL := (isPredictableIntegral_iff h𝓕 hdec hV hL J).1 hJ
  have e (f g : ℝ≥0 → Ω → ℝ) : (fun t ω ↦ 1 * f t ω + (-1) * g t ω) = fun t ω ↦ f t ω - g t ω :=
    funext fun t ↦ funext fun ω ↦ by ring
  have h1 := isLocallyBoundedPredictable_linear hU hV 1 (-1)
  have h2 := (isL2MartingaleIntegral_linear h𝓕 hK hL hL 1 (-1)).1
  rw [e] at h1
  rw [e, e] at h2
  refine (isPredictableIntegral_iff h𝓕 hdec h1 h2 _).2 ?_
  filter_upwards [hIK, hJL, hdec.hasLocallyFiniteVariation, hdec.isCadlag_variation,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hU,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω h3 h4 h5 h6 h7 h8 t
  have h9 : finiteVariationIntegral (fun t ω ↦ U t ω - V t ω) A t ω =
      finiteVariationIntegral U A t ω - finiteVariationIntegral V A t ω :=
    pathIntegral_sub h5 h6.isRightContinuous (h7 _ h5 h6.isRightContinuous t) (h8 _ h5 h6.isRightContinuous t)
  rw [h3 t, h4 t, h9]
  ring

/-- Step for [kallenberg2021], Theorem 20.4 (ii), on a fixed interval, for any limit: let
`Y n = W n · X` and `Z = U · X`. Suppose that almost surely the paths of the `W n` are bounded on
`(0, t]` by one constant, which may depend on `ω`, and tend to `U` at all times of `(0, t]`. Then
`(W n · X - U · X)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded (h𝓕 : 𝓕.IsCompleteFor P) {X U Z : ℝ≥0 → Ω → ℝ}
    {W Y : ℕ → ℝ≥0 → Ω → ℝ} (hY : ∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n)) (hZ : IsPredictableIntegral 𝓕 P X U Z) {t : ℝ≥0}
    (hbound : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |W n s ω| ≤ C)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ W n s ω) atTop (𝓝 (U s ω))) :
    TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Y n s ω - Z s ω) t) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_runningSup_predictableIntegral_of_ae_bounded h𝓕 (fun n ↦ isPredictableIntegral_sub h𝓕 (hY n) hZ) ?_ ?_
  · filter_upwards [hbound, hlim] with ω ⟨C, hC⟩ h1
    refine ⟨C + C, fun n s hs hst ↦ (abs_sub _ _).trans (add_le_add (hC n s hs hst) ?_)⟩
    exact le_of_tendsto' (h1 s hs hst).abs fun n ↦ hC n s hs hst
  · filter_upwards [hlim] with ω h1 s hs hst
    simpa only [sub_self] using (h1 s hs hst).sub_const (U s ω)

/-- Step for [kallenberg2021], Theorem 20.4 (ii), on a fixed interval: let `V` be locally bounded
and predictable, `Y n = W n · X` and `Z = U · X`. If, outside one null set, `|W n| ≤ V` and
`W n → U` at all times of `(0, t]`, then `(W n · X - U · X)*_t → 0` in probability. Nothing is
assumed after `t`. -/
theorem tendstoInMeasure_runningSup_sub_predictableIntegral_of_le (h𝓕 : 𝓕.IsCompleteFor P) {X V U Z : ℝ≥0 → Ω → ℝ}
    {W Y : ℕ → ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V) (hY : ∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n))
    (hZ : IsPredictableIntegral 𝓕 P X U Z) {t : ℝ≥0} (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |W n s ω| ≤ V s ω)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ W n s ω) atTop (𝓝 (U s ω))) :
    TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Y n s ω - Z s ω) t) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕 hY hZ ?_ hlim
  filter_upwards [hbound, ae_exists_bound_of_isLocallyBoundedPredictable hV] with ω h1 h2
  obtain ⟨C, hC⟩ := h2 t
  exact ⟨C, fun n s hs hst ↦ (h1 n s hs hst).trans ((le_abs_self _).trans (hC s hs hst))⟩

/-- Step for [kallenberg2021], Theorem 20.4 (ii), for any limit: let `V` be locally bounded and
predictable, `Y n = W n · X` and `Z = U · X`. If, outside one null set, `|W n| ≤ V` and `W n → U` at
all times `s > 0`, then `(W n · X - U · X)*_t → 0` in probability for every `t`. -/
theorem tendstoInMeasure_runningSup_sub_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V U Z : ℝ≥0 → Ω → ℝ}
    {W Y : ℕ → ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V) (hY : ∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n))
    (hZ : IsPredictableIntegral 𝓕 P X U Z) (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ W n s ω) atTop (𝓝 (U s ω))) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Y n s ω - Z s ω) t) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_runningSup_sub_predictableIntegral_of_le h𝓕 hV hY hZ (hbound.mono fun _ h n s hs _ ↦ h n s hs)
    (hlim.mono fun _ h s hs _ ↦ h s hs)

end Convergence

end Kallenberg.Internal.Semimartingales
