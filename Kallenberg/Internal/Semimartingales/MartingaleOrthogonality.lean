/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.OptionalCovariationCauchySchwarz
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # Continuous local martingales are orthogonal to purely discontinuous semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Energy estimate, as in [kallenberg2021], Theorem 18.5: for a regular local martingale `L`
starting at `0` and a version `Q` of `[L]`, one has `E Q_t ≤ E (L*_t)²` in `[0, ∞]`. -/
theorem lintegral_optionalCovariation_self_le_lintegral_runningSup_sq
    (h𝓕 : 𝓕.IsCompleteFor P) {L Q : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalMartingale 𝓕 P L) (hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    (hL0 : ∀ᵐ ω ∂P, L 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P L L Q) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P ≤ ∫⁻ ω, runningSup L t ω ^ 2 ∂P := by
  obtain ⟨I, -, hI, -, -⟩ := id hQ
  have hLs : IsSemimartingale 𝓕 P L :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hL hLc
  have hQeq : Indistinguishable P Q fun s ω ↦ L s ω ^ 2 - L 0 ω ^ 2 - 2 * I s ω :=
    (isOptionalCovariation_self_iff h𝓕 hI Q).1 hQ
  obtain ⟨hQad, hQcad, hQ0, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hLs hLs).2.2 Q hQ
  have hQmono : ∀ᵐ ω ∂P, Monotone fun s ↦ Q s ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hI0 : ∀ᵐ ω ∂P, I 0 ω = 0 :=
    (exists_isPredictableIntegral_and_unique h𝓕 hLs hI.1).2.2 I hI |>.2
  have hIlm : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hL hI
  obtain ⟨τ, hτ, hMart⟩ := hIlm.exists_localizing
  have hQst (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess Q (τ n)) :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun s ↦ (hQad s).stronglyMeasurable)
      (hQcad.mono fun ω h => h.isRightContinuous) (hτ.isStoppingTime n)
  have hLst (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess L (τ n)) :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 hL.stronglyAdapted
      (hLc.mono fun ω h => h.isRightContinuous) (hτ.isStoppingTime n)
  -- the stopped integral `I^{τ_n}` has zero expectation at every finite time
  have hmart_n (n : ℕ) : ∫ ω, stoppedProcess I (τ n) t ω ∂P = 0 := by
    have hset := (hMart n).setIntegral_eq (i := 0) (j := t) (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ, stoppedProcess_zero_time] at hset
    have hzero : (fun ω ↦ stoppedProcess I (τ n) t ω - I 0 ω) =ᵐ[P] stoppedProcess I (τ n) t := by
      filter_upwards [hI0] with ω h
      simp [h]
    rw [← integral_congr_ae hzero, ← hset]
    simp
  by_cases hfin : ∫⁻ ω, runningSup L t ω ^ 2 ∂P = ∞
  · rw [hfin]; exact le_top
  have hfin' : ∫⁻ ω, runningSup L t ω ^ 2 ∂P < ∞ := lt_top_iff_ne_top.mpr hfin
  have hkey (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (τ n) t ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((stoppedProcess L (τ n) t ω) ^ 2) ∂P := by
    have hpt : ∀ᵐ ω ∂P, stoppedProcess Q (τ n) t ω =
        (stoppedProcess L (τ n) t ω) ^ 2 - 2 * stoppedProcess I (τ n) t ω := by
      filter_upwards [hQeq, hL0] with ω hq h0
      have h := hq (min (t : WithTop ℝ≥0) (τ n ω)).untopA
      simp only [stoppedProcess, h, h0, zero_pow two_ne_zero, sub_zero]
    have hQnn_stop : 0 ≤ᵐ[P] fun ω ↦ stoppedProcess Q (τ n) t ω := by
      filter_upwards [hQ0, hQmono] with ω h0 hm
      have hQ0le : Q 0 ω ≤ Q ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω :=
        hm (zero_le : (0 : ℝ≥0) ≤ _)
      rw [h0] at hQ0le
      simpa only [stoppedProcess, Pi.zero_apply] using hQ0le
    have hLsq_int : Integrable (fun ω ↦ (stoppedProcess L (τ n) t ω) ^ 2) P := by
      refine ⟨((((hLst n t).mono (𝓕.le t)).measurable).pow_const 2).aestronglyMeasurable, ?_⟩
      have hle : ∀ᵐ ω ∂P, ‖(stoppedProcess L (τ n) t ω) ^ 2‖ₑ ≤ runningSup L t ω ^ 2 := by
        filter_upwards [] with ω
        have h1 : (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≤ t := by
          rw [← WithTop.coe_le_coe, coe_untopA_min]
          exact min_le_left _ _
        calc ‖(stoppedProcess L (τ n) t ω) ^ 2‖ₑ
            = ‖stoppedProcess L (τ n) t ω‖ₑ ^ 2 := by
                rw [enorm_pow, sq]
          _ ≤ runningSup L t ω ^ 2 := by
                gcongr
                simp only [runningSup]
                exact le_iSup₂ (f := fun s (h : s ≤ t) ↦ ‖L s ω‖ₑ) _ h1
      exact lt_of_le_of_lt (lintegral_mono_ae hle) hfin'
    have hI_int' : Integrable (fun ω ↦ stoppedProcess I (τ n) t ω) P := by
      have h1 := (hMart n).integrable t
      refine ⟨?_, ?_⟩
      · refine h1.1.congr ?_
        filter_upwards [hI0] with ω h
        simp [h]
      · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h1.2
        filter_upwards [hI0] with ω h
        simp [h]
    have hQ_int : Integrable (fun ω ↦ stoppedProcess Q (τ n) t ω) P := by
      have htmp := hLsq_int.sub (hI_int'.const_mul 2)
      refine ⟨?_, ?_⟩
      · refine htmp.1.congr ?_
        filter_upwards [hpt] with ω h
        simp only [Pi.sub_apply]
        rw [h]
      · refine lt_of_le_of_lt (lintegral_mono_ae ?_) htmp.2
        filter_upwards [hpt] with ω h
        simp only [Pi.sub_apply]
        rw [h]
    have hreal : ∫ ω, stoppedProcess Q (τ n) t ω ∂P =
        ∫ ω, (stoppedProcess L (τ n) t ω) ^ 2 ∂P := by
      have h1 : ∫ ω, stoppedProcess Q (τ n) t ω ∂P =
          ∫ ω, ((stoppedProcess L (τ n) t ω) ^ 2 - 2 * stoppedProcess I (τ n) t ω) ∂P :=
        integral_congr_ae hpt
      rw [h1, integral_sub hLsq_int (hI_int'.const_mul 2), integral_const_mul, hmart_n n]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hQ_int hQnn_stop,
      ← ofReal_integral_eq_lintegral_ofReal hLsq_int (Eventually.of_forall fun ω => sq_nonneg _), hreal]
  have hbound (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (τ n) t ω) ∂P ≤
        ∫⁻ ω, runningSup L t ω ^ 2 ∂P := by
    rw [hkey n]
    refine lintegral_mono fun ω ↦ ?_
    have h1 : (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≤ t := by
      rw [← WithTop.coe_le_coe, coe_untopA_min]
      exact min_le_left _ _
    calc ENNReal.ofReal ((stoppedProcess L (τ n) t ω) ^ 2)
        = ‖stoppedProcess L (τ n) t ω‖ₑ ^ 2 := (enorm_sq_eq_ofReal_sq _).symm
      _ ≤ (runningSup L t ω) ^ 2 := by
          gcongr
          simp only [runningSup]
          exact le_iSup₂ (f := fun s (h : s ≤ t) ↦ ‖L s ω‖ₑ) _ h1
  have hmeas (n : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedProcess Q (τ n) t ω)) P :=
    (Measurable.ennreal_ofReal (((hQst n t).mono (𝓕.le t)).measurable)).aemeasurable
  have hmono_ae : ∀ᵐ ω ∂P, Monotone fun n ↦ ENNReal.ofReal (stoppedProcess Q (τ n) t ω) := by
    filter_upwards [hQmono, hτ.mono] with ω hm hτm n k hnk
    have hle : (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≤
        (min (t : WithTop ℝ≥0) (τ k ω)).untopA := by
      rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
      exact min_le_min_left _ (hτm hnk)
    exact ENNReal.ofReal_le_ofReal (hm hle)
  have hsup_ae : (fun ω ↦ ⨆ n, ENNReal.ofReal (stoppedProcess Q (τ n) t ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (Q t ω) := by
    filter_upwards [hQmono, hτ.mono, hτ.tendsto_top] with ω hm hτm hτtop
    have hlim_stop : Tendsto (fun n ↦ stoppedProcess Q (τ n) t ω) atTop (𝓝 (Q t ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hτtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (stoppedProcess Q (τ n) t ω)) atTop
        (𝓝 (ENNReal.ofReal (Q t ω))) :=
      (ENNReal.continuous_ofReal.tendsto (Q t ω)).comp hlim_stop
    have hmono : Monotone fun n ↦ ENNReal.ofReal (stoppedProcess Q (τ n) t ω) := by
      intro n k hnk
      have hle : (min (t : WithTop ℝ≥0) (τ n ω)).untopA ≤
          (min (t : WithTop ℝ≥0) (τ k ω)).untopA := by
        rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
        exact min_le_min_left _ (hτm hnk)
      exact ENNReal.ofReal_le_ofReal (hm hle)
    exact iSup_eq_of_tendsto hmono hlim
  have hsup_eq : ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (τ n) t ω) ∂P := by
    rw [← lintegral_iSup' hmeas hmono_ae]
    exact lintegral_congr_ae hsup_ae.symm
  calc ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P
      = ⨆ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (τ n) t ω) ∂P := hsup_eq
    _ ≤ ∫⁻ ω, runningSup L t ω ^ 2 ∂P := iSup_le hbound

/-- For a regular local martingale `L` and a version `Q` of `[L]`, one has `E Q_t ≤ 4 E (L*_t)²` in
`[0, ∞]`, with no condition on `L_0`. -/
theorem lintegral_optionalCovariation_self_le_four_mul_lintegral_runningSup_sq
    (h𝓕 : 𝓕.IsCompleteFor P) {L Q : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalMartingale 𝓕 P L) (hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    (hQ : IsOptionalCovariation 𝓕 P L L Q) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P ≤ 4 * ∫⁻ ω, runningSup L t ω ^ 2 ∂P := by
  let L' : ℝ≥0 → Ω → ℝ := fun s ω ↦ L s ω - L 0 ω
  have hL'_lm : IsLocalMartingale 𝓕 P L' := IsLocalMartingale.sub_initial hL
  have hL'_cad : ∀ᵐ ω ∂P, IsCadlag fun s ↦ L' s ω :=
    hLc.mono fun ω h ↦ h.fun_sub IsCadlag.const
  have hL'_0 : ∀ᵐ ω ∂P, L' 0 ω = 0 := .of_forall fun _ ↦ sub_self _
  have hLs : IsSemimartingale 𝓕 P L :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hL hLc
  have hL'_sem : IsSemimartingale 𝓕 P L' :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L' hL'_lm hL'_cad
  have hQ' : IsOptionalCovariation 𝓕 P L' L' Q := by
    have h1 : IsOptionalCovariation 𝓕 P L' L Q :=
      (isOptionalCovariation_sub_initial_iff h𝓕 hLs hLs Q).1 hQ
    have h2 : IsOptionalCovariation 𝓕 P L L' Q := isOptionalCovariation_comm.1 h1
    exact (isOptionalCovariation_sub_initial_iff h𝓕 hLs hL'_sem Q).1 h2
  refine (lintegral_optionalCovariation_self_le_lintegral_runningSup_sq h𝓕 hL'_lm hL'_cad hL'_0 hQ' t).trans ?_
  have hsup_le : ∀ ω, runningSup L' t ω ≤ 2 * runningSup L t ω := by
    intro ω
    simp only [runningSup]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    calc ‖L' s ω‖ₑ = ‖L s ω - L 0 ω‖ₑ := rfl
      _ ≤ ‖L s ω‖ₑ + ‖L 0 ω‖ₑ := enorm_sub_le
      _ ≤ runningSup L t ω + runningSup L t ω := by
          gcongr
          · exact le_iSup₂ (f := fun s _ ↦ ‖L s ω‖ₑ) s hs
          · exact le_iSup₂ (f := fun s _ ↦ ‖L s ω‖ₑ) 0 (zero_le : (0 : ℝ≥0) ≤ t)
      _ = 2 * runningSup L t ω := by ring
  calc ∫⁻ ω, runningSup L' t ω ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * runningSup L t ω) ^ 2 ∂P :=
        lintegral_mono fun ω ↦ pow_le_pow_left' (hsup_le ω) 2
    _ = ∫⁻ ω, 4 * runningSup L t ω ^ 2 ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [mul_pow]
        norm_num
    _ = 4 * ∫⁻ ω, runningSup L t ω ^ 2 ∂P := lintegral_const_mul' 4 _ (by norm_num)

/-- A continuous local martingale is orthogonal to any semi-martingale of locally finite variation.
-/
private lemma isOptionalCovariation_zero_of_isContinuousLocalMartingale_of_hasLocallyFiniteVariation
    (h𝓕 : 𝓕.IsCompleteFor P) {N A : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hAsem : IsSemimartingale 𝓕 P A)
    (hAv : HasLocallyFiniteVariation P A) :
    IsOptionalCovariation 𝓕 P N A fun _ _ ↦ 0 := by
  have hNsem : IsSemimartingale 𝓕 P N :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 N hN.toIsLocalMartingale
      (hN.continuous.mono fun ω h ↦ h.isCadlag)
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hAsem).1
  have hCtsum := ae_optionalCovariation_eq_tsum h𝓕 hAv hC
  have hC0 : Indistinguishable P C fun _ _ ↦ 0 := by
    filter_upwards [hCtsum, hN.continuous] with ω htsum hcont
    intro t
    rw [(htsum t).2]
    have hzero : ∀ s : Set.Iic t, pathJump (fun r ↦ N r ω) (s : ℝ≥0) *
        pathJump (fun r ↦ A r ω) (s : ℝ≥0) = 0 := by
      intro s
      have hleft : Function.leftLim (fun r ↦ N r ω) (s : ℝ≥0) = N (s : ℝ≥0) ω :=
        (hcont.continuousAt.continuousWithinAt (s := Set.Iic (s : ℝ≥0))).leftLim_eq
      simp [pathJump, hleft]
    simp only [hzero, tsum_zero]
  exact IsOptionalCovariation.congr h𝓕 hC (.refl P N) (.refl P A) hC0

/-- [kallenberg2021], proof of Theorem 20.14: a continuous local martingale is orthogonal to a
purely discontinuous semi-martingale. -/
theorem isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {N X : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsOptionalCovariation 𝓕 P N X fun _ _ ↦ 0 := by
  obtain ⟨M, A, hdec, Nn, hNn, hlim⟩ := hX
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ M t ω - Nn n t ω
  have hNlm := hN.toIsLocalMartingale
  have hNcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω :=
    hN.continuous.mono fun ω h ↦ h.isCadlag
  have hNsem : IsSemimartingale 𝓕 P N :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 N hNlm hNcad
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hdec.isLocalMartingale hdec.isCadlag_martingale
  have hAsem : IsSemimartingale 𝓕 P A :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 A hdec.adapted_variation
      hdec.isCadlag_variation hdec.hasLocallyFiniteVariation
  have hNA0 : IsOptionalCovariation 𝓕 P N A fun _ _ ↦ 0 :=
    isOptionalCovariation_zero_of_isContinuousLocalMartingale_of_hasLocallyFiniteVariation
      h𝓕 hN hAsem hdec.hasLocallyFiniteVariation
  have hNNn0 (n : ℕ) : IsOptionalCovariation 𝓕 P N (Nn n) fun _ _ ↦ 0 :=
    isOptionalCovariation_zero_of_isContinuousLocalMartingale_of_hasLocallyFiniteVariation h𝓕 hN
      ((isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 (Nn n) (hNn n).1 (hNn n).2.1)
      (hNn n).2.2
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hMsem).1
  obtain ⟨-, hCcad, -, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hMsem).2.2 C hC
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hNsem).1
  have hD_lm (n : ℕ) : IsLocalMartingale 𝓕 P (D n) :=
    IsLocalMartingale.sub h𝓕 hdec.isLocalMartingale (hNn n).1
      (hdec.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
      ((hNn n).2.1.mono fun ω h ↦ h.isRightContinuous)
  have hD_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D n t ω := by
    filter_upwards [hdec.isCadlag_martingale, (hNn n).2.1] with ω h1 h2 using h1.fun_sub h2
  have hD_sem (n : ℕ) : IsSemimartingale 𝓕 P (D n) :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 (D n) (hD_lm n) (hD_cad n)
  have hR_exists (n : ℕ) : ∃ R, IsOptionalCovariation 𝓕 P (D n) (D n) R :=
    (exists_isOptionalCovariation_and_unique h𝓕 (hD_sem n) (hD_sem n)).1
  choose R hR using hR_exists
  have hE_exists (n : ℕ) : ∃ E, IsOptionalCovariation 𝓕 P N (D n) E :=
    (exists_isOptionalCovariation_and_unique h𝓕 hNsem (hD_sem n)).1
  choose E hE using hE_exists
  have hRad (n : ℕ) : Adapted 𝓕 (R n) :=
    ((exists_isOptionalCovariation_and_unique h𝓕 (hD_sem n) (hD_sem n)).2.2 (R n) (hR n)).1
  have hRmeas (n : ℕ) (q : ℝ≥0) : Measurable (fun ω ↦ R n q ω) :=
    ((hRad n q).stronglyMeasurable.mono (𝓕.le q)).measurable
  have hD_lim (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (R n t ω) ∂P) atTop (𝓝 0) := by
    have hle : ∀ n, ∫⁻ ω, ENNReal.ofReal (R n t ω) ∂P ≤
        4 * ∫⁻ ω, runningSup (D n) t ω ^ 2 ∂P := fun n ↦
      lintegral_optionalCovariation_self_le_four_mul_lintegral_runningSup_sq h𝓕
        (hD_lm n) (hD_cad n) (hR n) t
    have hlim4 : Tendsto (fun n ↦ 4 * ∫⁻ ω, runningSup (D n) t ω ^ 2 ∂P) atTop (𝓝 0) := by
      have h := hlim t ht
      simpa [D] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) h (Or.inr (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim4 (fun _ ↦ zero_le) hle
  have hCE (n : ℕ) : Indistinguishable P C (E n) := by
    have hM_ind : Indistinguishable P M (fun t ω ↦ D n t ω + Nn n t ω) :=
      .of_forall fun t ω ↦ by simp [D]
    have hE_comm : IsOptionalCovariation 𝓕 P (D n) N (E n) := isOptionalCovariation_comm.1 (hE n)
    have hNNn_comm : IsOptionalCovariation 𝓕 P (Nn n) N fun _ _ ↦ 0 :=
      isOptionalCovariation_comm.1 (hNNn0 n)
    have hlin := isOptionalCovariation_linear h𝓕 hE_comm hNNn_comm 1 1
    have hlin' : IsOptionalCovariation 𝓕 P (fun t ω ↦ D n t ω + Nn n t ω) N (E n) := by
      refine IsOptionalCovariation.congr h𝓕 hlin ?_ (.refl P N) ?_
      · exact .of_forall fun t ω ↦ by ring
      · exact .of_forall fun t ω ↦ by ring
    have hlin'' : IsOptionalCovariation 𝓕 P N (fun t ω ↦ D n t ω + Nn n t ω) (E n) :=
      isOptionalCovariation_comm.1 hlin'
    have hlinM : IsOptionalCovariation 𝓕 P N M (E n) :=
      IsOptionalCovariation.congr h𝓕 hlin'' (.refl P N) hM_ind.symm (.refl P (E n))
    exact (exists_isOptionalCovariation_and_unique h𝓕 hNsem hMsem).2.1 C (E n) hC hlinM
  have hCS (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, ‖C s ω‖ₑ ≤
      (ENNReal.ofReal (Q s ω) * ENNReal.ofReal (R n s ω)) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_enorm_optionalCovariation_le h𝓕 (hE n) hQ (hR n), hCE n] with ω hω hce s
    rw [hce s]
    exact (hω s).1.trans (hω s).2
  have hRnonneg (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ R n t ω := by
    have hR0 : ∀ᵐ ω ∂P, R n 0 ω = 0 :=
      ((exists_isOptionalCovariation_and_unique h𝓕 (hD_sem n) (hD_sem n)).2.2 (R n) (hR n)).2.2.1
    have hRmono : ∀ᵐ ω ∂P, Monotone fun s ↦ R n s ω :=
      ae_monotone_of_isOptionalCovariation_self h𝓕 (hR n)
    filter_upwards [hR0, hRmono] with ω h0 hm
    have := hm (zero_le : (0 : ℝ≥0) ≤ t)
    simpa only [h0] using this
  have hCrational : ∀ q : ℚ≥0, C (q : ℝ≥0) =ᵐ[P] 0 := by
    intro q
    by_cases hq : (0 : ℝ≥0) < (q : ℝ≥0)
    · have hDlim := hD_lim (q : ℝ≥0) hq
      have hTI_enn : TendstoInMeasure P (fun n ω ↦ ENNReal.ofReal (R n (q : ℝ≥0) ω)) atTop
          (fun _ ↦ 0) := by
        refine tendstoInMeasure_zero_of_lintegral (fun n ↦ ?_) hDlim
        exact (Measurable.ennreal_ofReal (hRmeas n (q : ℝ≥0))).aemeasurable
      have hTI_real : TendstoInMeasure P (fun n ω ↦ R n (q : ℝ≥0) ω) atTop (fun _ ↦ 0) := by
        refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
        have hA : Tendsto (fun n ↦ P {ω | ε ≤ ENNReal.ofReal (R n (q : ℝ≥0) ω)}) atTop (𝓝 0) := by
          have h := hTI_enn ε hε
          simpa only [ENNReal.edist_zero_right] using h
        refine hA.congr' (Eventually.of_forall fun n ↦ ?_)
        have hset : {ω | ε ≤ edist (R n (q : ℝ≥0) ω) 0} =ᵐ[P]
            {ω | ε ≤ ENNReal.ofReal (R n (q : ℝ≥0) ω)} := by
          filter_upwards [hRnonneg n (q : ℝ≥0)] with ω hω
          simp only [edist_zero_right, Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
        exact (measure_congr hset).symm
      obtain ⟨φ, -, hφae⟩ := hTI_real.exists_seq_tendsto_ae
      have hCS_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ s, ‖C s ω‖ₑ ≤
          (ENNReal.ofReal (Q s ω) * ENNReal.ofReal (R (φ k) s ω)) ^ (1 / 2 : ℝ) :=
        ae_all_iff.2 fun k ↦ hCS (φ k)
      filter_upwards [hCS_all, hφae] with ω hCSω hφω
      have hφE : Tendsto (fun k ↦ ENNReal.ofReal (R (φ k) (q : ℝ≥0) ω)) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hφω
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
      have hlimRHS : Tendsto (fun k ↦ (ENNReal.ofReal (Q (q : ℝ≥0) ω) *
          ENNReal.ofReal (R (φ k) (q : ℝ≥0) ω)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Q (q : ℝ≥0) ω)) hφE
          (Or.inr ENNReal.ofReal_ne_top)
        have h1' : Tendsto (fun k ↦ ENNReal.ofReal (Q (q : ℝ≥0) ω) *
            ENNReal.ofReal (R (φ k) (q : ℝ≥0) ω)) atTop (𝓝 0) := by
          simpa using h1
        have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          using h2.comp h1'
      have hle0 : ‖C (q : ℝ≥0) ω‖ₑ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlimRHS
          (Eventually.of_forall fun k ↦ hCSω k (q : ℝ≥0))
      have hzero : ‖C (q : ℝ≥0) ω‖ₑ = 0 := le_antisymm hle0 (zero_le : (0 : ℝ≥0∞) ≤ _)
      simpa only [Pi.zero_apply] using enorm_eq_zero.mp hzero
    · have hq0 : (q : ℝ≥0) = 0 := le_antisymm (le_of_not_gt hq) (zero_le : (0 : ℝ≥0) ≤ _)
      have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 :=
        ((exists_isOptionalCovariation_and_unique h𝓕 hNsem hMsem).2.2 C hC).2.2.1
      filter_upwards [hC0] with ω h
      simpa only [hq0, Pi.zero_apply] using h
  have hC_rat_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, C (q : ℝ≥0) ω = 0 := ae_all_iff.2 hCrational
  have hC_zero : Indistinguishable P C fun _ _ ↦ 0 := by
    filter_upwards [hCcad, hC_rat_all] with ω hcad hrat
    intro t
    exact Kallenberg.Internal.Feller.eq_of_forall_rat_lt hcad.isRightContinuous (IsRightContinuous.const (c := (0 : ℝ)))
      (n := t + 1) (fun q _ ↦ by simpa using hrat q) (lt_add_one t)
  have hNM0 : IsOptionalCovariation 𝓕 P N M fun _ _ ↦ 0 :=
    IsOptionalCovariation.congr h𝓕 hC (.refl P N) (.refl P M) hC_zero
  have hM_comm : IsOptionalCovariation 𝓕 P M N fun _ _ ↦ 0 := isOptionalCovariation_comm.1 hNM0
  have hA_comm : IsOptionalCovariation 𝓕 P A N fun _ _ ↦ 0 := isOptionalCovariation_comm.1 hNA0
  have hlin_comm := isOptionalCovariation_linear h𝓕 hM_comm hA_comm 1 1
  have hlin_comm' : IsOptionalCovariation 𝓕 P (fun t ω ↦ M t ω + A t ω) N fun _ _ ↦ 0 := by
    refine IsOptionalCovariation.congr h𝓕 hlin_comm ?_ (.refl P N) ?_
    · exact .of_forall fun t ω ↦ by ring
    · exact .of_forall fun t ω ↦ by ring
  have hlin : IsOptionalCovariation 𝓕 P N (fun t ω ↦ M t ω + A t ω) fun _ _ ↦ 0 :=
    isOptionalCovariation_comm.1 hlin_comm'
  exact IsOptionalCovariation.congr h𝓕 hlin (.refl P N) hdec.indistinguishable.symm (.refl P (fun _ _ ↦ 0))

/-- [kallenberg2021], proof of Theorem 20.14: a continuous local martingale is purely discontinuous
if and only if it is almost surely constant in time. -/
theorem isPurelyDiscontinuousSemimartingale_iff_of_isContinuousLocalMartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    hM.continuous.mono fun ω h ↦ h.isCadlag
  constructor
  · intro hPD
    exact ae_eq_initial_of_isOptionalCovariation_self_zero h𝓕 hM.toIsLocalMartingale hMcad
      (isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hM hPD)
  · intro hconst
    have hMad : Adapted 𝓕 M := hM.toIsLocalMartingale.stronglyAdapted.adapted
    have hfv : HasLocallyFiniteVariation P M := by
      filter_upwards [hconst] with ω hω
      have hfun : (fun t ↦ M t ω) = fun _ ↦ M 0 ω := funext hω
      rw [hfun]
      exact locallyBoundedVariationOn_of_monotone monotone_const
    exact isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hMad hMcad hfv

end Kallenberg.Internal.Semimartingales
