/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralExistence
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralRules
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales

/-! # Continuity of the L² integral and uniqueness of the continuous bilinear extension

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Versions -/

section Versions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Used for [kallenberg2021], Theorem 20.2: the relation `I = V · M` is unchanged if the
integrator, the integrand and the integral are replaced by indistinguishable processes. -/
theorem IsL2MartingaleIntegral.congr (h𝓕 : 𝓕.IsCompleteFor P) {M V I M' V' I' : ℝ≥0 → Ω → ℝ}
    (h : IsL2MartingaleIntegral 𝓕 P M V I) (hM : Indistinguishable P M M') (hV : Indistinguishable P V V')
    (hI : Indistinguishable P I I') : IsL2MartingaleIntegral 𝓕 P M' V' I' := by
  refine ⟨isLocalL2Martingale_congr h𝓕 h.integrator hM, ⟨?_, ?_⟩, isLocalL2Martingale_congr h𝓕 h.isLocalL2Martingale hI, ?_,
    fun N C hN hC ↦ ?_⟩
  · obtain ⟨U, hU, hVU⟩ := h.integrand.isPredictableProcess
    exact ⟨U, hU, hV.symm.trans hVU⟩
  · obtain ⟨Q, hQ, hfin⟩ := h.integrand.exists_lt_top
    refine ⟨Q, IsPredictableCovariation.congr h𝓕 hQ hM hM (.of_forall fun _ _ ↦ rfl), ?_⟩
    filter_upwards [hfin, hV] with ω h1 h2 t
    simpa only [increasingIntegral, h2] using h1 t
  · filter_upwards [h.zero, hI] with ω h1 h2
    rw [← h2 0, h1]
  · have h1 := h.isPredictableCovariation N C hN
      (IsPredictableCovariation.congr h𝓕 hC hM.symm (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl))
    refine IsPredictableCovariation.congr h𝓕 h1 hI (.of_forall fun _ _ ↦ rfl) ?_
    filter_upwards [hV] with ω h2 t
    simp only [finiteVariationIntegral, h2]

end Versions

/-! ### Continuity of the integral -/

section Continuity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.2 (i), quantitative form: if `I = V · M` and `Q = ⟨M⟩`,
then `P {I*_t ≥ δ} ≤ 4 ε / δ² + P {(V² · Q)_t ≥ ε}` for `ε, δ > 0`. -/
theorem measure_runningSup_l2MartingaleIntegral_ge_le (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hQ : IsPredictableCovariation 𝓕 P M M Q) (t : ℝ≥0) {ε δ : ℝ≥0∞}
    (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ runningSup I t ω} ≤
      4 * ε / δ ^ 2 + P {ω | ε ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} := by
  have h1 := measure_runningSup_ge_le_of_predictableCovariation h𝓕 hI.isLocalL2Martingale
    (isPredictableCovariation_l2Integral_self h𝓕 hI hQ) t hε hδ
  have h2 : P {ω | δ ≤ runningSup I t ω} ≤ P {ω | δ ≤ runningSup (fun s ω ↦ I s ω - I 0 ω) t ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hI.zero] with ω h0 h3
    rwa [runningSup_congr (M' := I) fun s ↦ by rw [h0, sub_zero]]
  refine h2.trans (h1.trans (add_le_add le_rfl (measure_mono fun ω h3 ↦ ?_)))
  exact le_trans h3 ENNReal.ofReal_toReal_le

/-- [kallenberg2021], Theorem 20.2 (i): for local `L²`-martingales `M n`, with `Q n = ⟨M n⟩`, and
`V n` in `L²(M n)`, and for every `t`: if `(V n² · ⟨M n⟩)_t → 0` in probability, then
`(V n · M n)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_l2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : ∀ n, IsL2MartingaleIntegral 𝓕 P (M n) (V n) (I n))
    (hQ : ∀ n, IsPredictableCovariation 𝓕 P (M n) (M n) (Q n)) {t : ℝ≥0}
    (hlim : TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (I n) t) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_zero_iff] at hlim ⊢
  intro δ hδ
  let d : ℝ≥0∞ := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hd2 : d ^ 2 ≠ 0 := (ENNReal.pow_pos hd 2).ne'
  have hd2' : d ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  have hc : 0 < η / 2 / 4 := ENNReal.div_pos (ENNReal.div_pos hη.ne' (by norm_num)).ne' (by norm_num)
  have hε : 0 < d ^ 2 * (η / 2 / 4) := ENNReal.mul_pos hd2 hc.ne'
  obtain ⟨n₀, hn₀⟩ := ENNReal.tendsto_atTop_zero.1 (hlim _ hε) (η / 2) (ENNReal.div_pos hη.ne' (by norm_num))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h1 : 4 * (d ^ 2 * (η / 2 / 4)) / d ^ 2 = η / 2 := by
    rw [mul_left_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_comm, ENNReal.mul_div_cancel_right hd2 hd2']
  calc P {ω | δ ≤ runningSup (I n) t ω} ≤ P {ω | d ≤ runningSup (I n) t ω} :=
        measure_mono fun ω h ↦ (min_le_left δ 1).trans h
    _ ≤ 4 * (d ^ 2 * (η / 2 / 4)) / d ^ 2 +
          P {ω | d ^ 2 * (η / 2 / 4) ≤ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t ω} :=
        measure_runningSup_l2MartingaleIntegral_ge_le h𝓕 (hI n) (hQ n) t hε hd
    _ ≤ η / 2 + η / 2 := add_le_add h1.le (hn₀ n hn)
    _ = η := ENNReal.add_halves η

end Continuity

/-! ### Characterization of the continuous bilinear extension -/

section Characterization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- If `Φ M V` is always a version of `V · M`, then `Φ` is a continuous bilinear extension of the
elementary integral. -/
private lemma isContinuousBilinearIntegral_of_forall (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V →
      IsL2MartingaleIntegral 𝓕 P M V (Φ M V)) : IsContinuousBilinearIntegral 𝓕 P Φ := by
  refine ⟨fun M V hM hV ↦ ?_, fun M U V hM hU hV a b ↦ ?_, fun M N V hM hN hMV hNV a b ↦ ?_,
    fun M V Q hM hV hQ t _ hlim ↦ ?_⟩
  · have h := isL2MartingaleIntegral_of_isElementary h𝓕 hM hV
    exact isL2MartingaleIntegral_unique h𝓕 (hΦ _ _ hM h.integrand) h
  · have h := (isL2MartingaleIntegral_linear h𝓕 (hΦ _ _ hM hU) (hΦ _ _ hM hV) (hΦ _ _ hM hV) a b).1
    exact isL2MartingaleIntegral_unique h𝓕 (hΦ _ _ hM h.integrand) h
  · have h := (isL2MartingaleIntegral_linear h𝓕 (hΦ _ _ hM hMV) (hΦ _ _ hM hMV) (hΦ _ _ hN hNV) a b).2
    exact isL2MartingaleIntegral_unique h𝓕 (hΦ _ _ h.integrator h.integrand) h
  · exact tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (fun n ↦ hΦ _ _ (hM n) (hV n)) hQ hlim

/-- If `Φ` is a continuous bilinear extension of the elementary integral, then `Φ M V` is a version
of `V · M`. -/
private lemma isL2MartingaleIntegral_of_isContinuousBilinearIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hΦ : IsContinuousBilinearIntegral 𝓕 P Φ)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsPredictableL2Integrand 𝓕 P M V) :
    IsL2MartingaleIntegral 𝓕 P M V (Φ M V) := by
  obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 hM hV
  obtain ⟨-, Q, hQc, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hQi := hQc.isIncreasingProcess
  have hQ : IsPredictableCovariation 𝓕 P M M Q := (hiff Q).2 (.of_forall fun _ _ ↦ rfl)
  obtain ⟨W, hW, hWlim⟩ := exists_isElementary_tendsto_increasingIntegral (𝓕 := 𝓕) (P := P) (A := Q) (V := V)
    (fun t ↦ (hQi.adapted t).mono (𝓕.le t) le_rfl) (.of_forall fun ω ↦ ⟨hQi.mono ω, hQi.isRightContinuous ω⟩)
    one_le_two hV.isPredictableProcess
    (by simpa only [ENNReal.rpow_two] using ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hQ)
  simp only [ENNReal.rpow_two] at hWlim
  have hWI (n : ℕ) := isL2MartingaleIntegral_of_isElementary h𝓕 hM (hW n)
  -- The error `D n = W n - V`, written as a linear combination.
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * (W n).toProcess t ω + (-1) * V t ω
  have hD (n : ℕ) (s : ℝ≥0) (ω : Ω) : D n s ω = (W n).toProcess s ω - V s ω := by
    simp only [D]
    ring
  have hDI (n : ℕ) : IsL2MartingaleIntegral 𝓕 P M (D n) fun t ω ↦ 1 * (W n).integral M t ω + (-1) * I t ω :=
    (isL2MartingaleIntegral_linear h𝓕 (hWI n) hI hI 1 (-1)).1
  have hDlim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖D n s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae
      (fun n ↦ aemeasurable_increasingIntegral_sq hQi (hDI n).integrand.isPredictableProcess t) ?_
    filter_upwards [hWlim] with ω h
    simpa only [hD] using h t
  -- A null set may be neglected, and the horizon `0` is below the horizon `1`.
  have key {X : ℝ≥0 → Ω → ℝ} {Z : ℕ → ℝ≥0 → Ω → ℝ}
      (hZ : ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n ↦ runningSup (Z n) t) atTop (fun _ ↦ 0))
      (hZX : ∀ n, Indistinguishable P (Z n) fun s ω ↦ (W n).integral M s ω - X s ω) (k : ℕ) :
      TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - X s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) (hZ ((k : ℝ≥0) + 1) (by positivity))
    filter_upwards [hZX n] with ω h
    rw [← runningSup_congr h]
    exact (monotone_runningSup_and_iSup_eq (Z n) ω).1 (le_add_of_nonneg_right zero_le_one)
  have h1 : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - Φ M V s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    refine key (Z := fun n ↦ Φ M (D n)) (fun t ht ↦ ?_) fun n ↦ ?_
    · exact hΦ.continuous (fun _ ↦ M) D (fun _ ↦ Q) (fun _ ↦ hM) (fun n ↦ (hDI n).integrand) (fun _ ↦ hQ) t ht (hDlim t)
    · filter_upwards [hΦ.linear_integrand M (W n).toProcess V hM (hWI n).integrand hV 1 (-1), hΦ.elementary M (W n) hM (hW n)]
        with ω h2 h3 t
      rw [h2 t, h3 t]
      ring
  have h2 : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - I s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    refine key (Z := fun n t ω ↦ 1 * (W n).integral M t ω + (-1) * I t ω) (fun t _ ↦ ?_) fun n ↦ ?_
    · exact tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (M := fun _ ↦ M) (Q := fun _ ↦ Q) hDI (fun _ ↦ hQ) (hDlim t)
    · exact .of_forall fun ω t ↦ by ring
  exact IsL2MartingaleIntegral.congr h𝓕 hI (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (indistinguishable_of_runningSup_tendsto h2 h1)

/-- [kallenberg2021], Theorem 20.2, uniqueness of the extension: there is a continuous bilinear
extension of the elementary integral, and a map `Φ` is one iff `Φ M V` is a version of `V · M` for
every local `L²`-martingale `M` and every `V` in `L²(M)`. -/
theorem exists_isContinuousBilinearIntegral_and_iff_isL2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousBilinearIntegral 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousBilinearIntegral 𝓕 P Φ ↔
        ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V →
          IsL2MartingaleIntegral 𝓕 P M V (Φ M V) := by
  refine ⟨?_, fun Φ ↦ ⟨fun hΦ M V hM hV ↦ isL2MartingaleIntegral_of_isContinuousBilinearIntegral h𝓕 hΦ hM hV,
    isContinuousBilinearIntegral_of_forall h𝓕⟩⟩
  have h (M V : ℝ≥0 → Ω → ℝ) : ∃ I : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V →
      IsL2MartingaleIntegral 𝓕 P M V I := by
    by_cases h1 : IsLocalL2Martingale 𝓕 P M ∧ IsPredictableL2Integrand 𝓕 P M V
    · obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 h1.1 h1.2
      exact ⟨I, fun _ _ ↦ hI⟩
    · exact ⟨0, fun h2 h3 ↦ absurd ⟨h2, h3⟩ h1⟩
  choose Φ hΦ using h
  exact ⟨Φ, isContinuousBilinearIntegral_of_forall h𝓕 hΦ⟩

end Characterization

end Kallenberg.Internal.Semimartingales
