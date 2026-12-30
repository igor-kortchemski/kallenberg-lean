/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.MartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.StepIntegralBilinearity
public import Kallenberg.Internal.Semimartingales.IntegralConvergenceInProbability
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # Uniqueness of the bilinear extension

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Predictability and truncation helpers -/

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma isPredictableProcess_cutoff {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) (n : ℕ) :
    IsPredictableProcess 𝓕 P fun t ω ↦ cutoff n (V t ω) :=
  isPredictableProcess_comp hV (measurable_cutoff n)

/-- The absolute value of an integrand in `L(M)` is in `L(M)`. -/
private lemma isPredictableMartingaleIntegrand_abs {M V : ℝ≥0 → Ω → ℝ}
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) :
    IsPredictableMartingaleIntegrand 𝓕 P M fun t ω ↦ |V t ω| := by
  obtain ⟨hVpred, Q, hQ, τ, hτ, hfin⟩ := hV
  refine ⟨isPredictableProcess_comp hVpred continuous_abs.measurable, Q, hQ, τ, hτ, fun n ↦ ?_⟩
  refine lt_of_eq_of_lt ?_ (hfin n)
  refine lintegral_congr_ae ?_
  exact .of_forall fun ω ↦ by
    refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
    congr 1
    simp only [increasingIntegral]
    exact lintegral_congr fun s ↦ by rw [Real.enorm_abs]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For an optional covariation and a predictable process, the increasing integrals of the square of
the process are almost surely measurable. -/
private lemma aemeasurable_increasingIntegral_sq_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q V : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hV : IsPredictableProcess 𝓕 P V) (t : ℝ≥0) :
    AEMeasurable (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t) P := by
  have hM := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQad, hQcad, hQzero, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hM hM).2.2 Q hQ
  have hQmono := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hgood : ∀ᵐ ω ∂P, Q 0 ω = 0 ∧ Monotone fun t ↦ Q t ω := by
    filter_upwards [hQzero, hQmono] with ω h0 hm
    exact ⟨h0, hm⟩
  obtain ⟨A, hA, hQA⟩ :=
    (exists_isRightContinuous_indistinguishable h𝓕 hQad (hQcad.mono fun ω h ↦ h.isRightContinuous)).2 hgood
  obtain ⟨U, hU, hVU⟩ := hV
  have hprog : IsStronglyProgressive 𝓕 fun s ω ↦ ‖U s ω‖ₑ ^ 2 := fun s ↦
    ((ENNReal.continuous_pow 2).comp continuous_enorm).comp_stronglyMeasurable (hU.isStronglyProgressive s)
  have hAmeas : AEMeasurable (increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) A t) P :=
    (adapted_increasingIntegral_of_isCadlag hA.adapted hA.mono hA.isRightContinuous hprog t).mono (𝓕.le t) le_rfl |>.aemeasurable
  refine hAmeas.congr ?_
  filter_upwards [hQA, hVU] with ω hωQ hωV
  simp only [increasingIntegral]
  have h1 : (fun s ↦ Q s ω) = fun s ↦ A s ω := funext hωQ
  rw [h1]
  exact lintegral_congr fun s ↦ by rw [hωV s]

/-- For `V` in `L(M)` and an optional covariation `Q = [M]`, almost surely `(V² · Q)_t < ∞` for all
`t`. -/
private lemma ae_increasingIntegral_sq_lt_top_of_isPredictableMartingaleIntegrand (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ :=
  (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V).2.2 hV

/-- Dominated convergence for the increasing integrals of a dominated sequence of predictable
processes. -/
private lemma ae_tendsto_increasingIntegral_sq_of_dominated (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    (hle : ∀ n s ω, |W n s ω| ≤ |V s ω|)
    (hlim : ∀ s ω, Tendsto (fun n ↦ W n s ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω‖ₑ ^ 2) Q t ω) atTop (𝓝 0) := by
  have hVfin := ae_increasingIntegral_sq_lt_top_of_isPredictableMartingaleIntegrand h𝓕 hM hQ hV
  filter_upwards [hVfin, ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hW n)]
    with ω hVfinω hWmeas t
  rw [← lintegral_zero (μ := (pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 t))]
  refine tendsto_lintegral_of_dominated_convergence'
    (μ := (pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 t))
    (fun s ↦ ‖V s ω‖ₑ ^ 2) (fun n ↦ ((hWmeas n).enorm.pow_const 2).aemeasurable)
    (fun n ↦ .of_forall fun s ↦ ?_) (hVfinω t).ne (.of_forall fun s ↦ ?_)
  · change ‖W n s ω‖ₑ ^ 2 ≤ ‖V s ω‖ₑ ^ 2
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hle n s ω)) 2
  · have hcont : Continuous fun x : ℝ ↦ ‖x‖ₑ ^ 2 :=
      (ENNReal.continuous_pow 2).comp continuous_enorm
    have h0 := (hcont.tendsto (0 : ℝ)).comp (hlim s ω)
    simpa [Function.comp_def] using h0

end Helpers

/-! ### The characterization of the bilinear extension -/

section Characterization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- If `Φ M V` is always a version of the martingale integral `V · M`, then `Φ` is a bilinear
extension with the continuity property (i). -/
private lemma isBilinearMartingaleIntegral_of_forall (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
      IsPredictableMartingaleIntegrand 𝓕 P M V → IsLocalMartingaleIntegral 𝓕 P M V (Φ M V)) :
    IsBilinearMartingaleIntegral 𝓕 P Φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M V hM hcad _
    have hVint := isLocalMartingaleIntegral_stepProcess h𝓕 hM hcad V
    have hΦint := hΦ M V.toProcess hM hcad hVint.integrand
    exact isLocalMartingaleIntegral_unique h𝓕 hΦint hVint
  · intro M U V hM hcad hU hV a b
    have hIU := hΦ M U hM hcad hU
    have hIV := hΦ M V hM hcad hV
    have hlin := (isLocalMartingaleIntegral_linear h𝓕 hIU hIV hIV a b).1
    have hIlin := hΦ M (fun t ω ↦ a * U t ω + b * V t ω) hM hcad hlin.integrand
    exact isLocalMartingaleIntegral_unique h𝓕 hIlin hlin
  · intro M N V hM hcadM hN hcadN hMV hNV a b
    have hIM := hΦ M V hM hcadM hMV
    have hIN := hΦ N V hN hcadN hNV
    have hlin := (isLocalMartingaleIntegral_linear h𝓕 hIM hIM hIN a b).2
    have hIlin := hΦ (fun t ω ↦ a * M t ω + b * N t ω) V
      hlin.integrator hlin.isCadlag_integrator hlin.integrand
    exact isLocalMartingaleIntegral_unique h𝓕 hIlin hlin
  · intro M V Q W hM hcadM hV hQ hWpred hbound t hlim
    have hW := tendstoInMeasure_runningSup_localMartingaleIntegral h𝓕 hM hV hQ hWpred hbound
    have hWint : ∀ n, IsLocalMartingaleIntegral 𝓕 P M (W n) (Φ M (W n)) := fun n ↦
      hΦ M (W n) hM hcadM (hW.1 n)
    exact hW.2 (fun n ↦ Φ M (W n)) hWint t hlim

/-- Step 1 in the proof of the characterization: for a bounded integrand `V`, the value `Φ M V` is
indistinguishable from every version of `V · M`. -/
private lemma isLocalMartingaleIntegral_iff_of_bilinear_of_bounded (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : IsBilinearMartingaleIntegral 𝓕 P Φ)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |V t ω| ≤ C) :
    ∀ J : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V J → Indistinguishable P (Φ M V) J := by
  intro J hJ
  obtain ⟨Q, hQ, τ, hτ, hfin⟩ := hV.exists_localizing
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQad, hQcad, hQzero, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  have hQmono := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQmeas : ∀ t : ℝ≥0, Measurable (Q t) := fun t ↦ hQad.measurable
  have hQgood : ∀ᵐ ω ∂P, Monotone (fun t ↦ Q t ω) ∧ IsRightContinuous fun t ↦ Q t ω := by
    filter_upwards [hQmono, hQcad] with ω hm hc
    exact ⟨hm, hc.isRightContinuous⟩
  obtain ⟨W, hWbound, hWlim⟩ := exists_isElementary_bounded_tendsto_increasingIntegral
    (𝓕 := 𝓕) (P := P) (A := Q) (V := V) hQmeas hQgood (p := 2) (by norm_num)
    hV.isPredictableProcess hC
  simp only [ENNReal.rpow_two] at hWlim
  let A : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ (W n).toProcess t ω
  let E : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * A n t ω + (-1) * V t ω
  let Jw : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ (W n).integral M
  have hE_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) : E n t ω = A n t ω - V t ω := by
    simp only [E]
    ring
  have hWint (n : ℕ) : IsLocalMartingaleIntegral 𝓕 P M (A n) (Jw n) :=
    isLocalMartingaleIntegral_stepProcess h𝓕 hM hcad (W n)
  have hJE (n : ℕ) : IsLocalMartingaleIntegral 𝓕 P M (E n)
      (fun t ω ↦ 1 * Jw n t ω + (-1) * J t ω) :=
    (isLocalMartingaleIntegral_linear h𝓕 (hWint n) hJ hJ 1 (-1)).1
  have hElim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) Q t)
        atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae
      (fun n ↦ aemeasurable_increasingIntegral_sq_of_isOptionalCovariation h𝓕 hQ
        (hJE n).integrand.isPredictableProcess t) ?_
    filter_upwards [hWlim] with ω hω
    have hfun : (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) Q t ω) =
        fun n ↦ increasingIntegral
          (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω := by
      funext n
      have hsq : (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) =
          fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2 := by
        funext s ω
        rw [hE_eq n s ω]
      simp only [hsq]
    rw [hfun]
    exact hω t
  have hDint : IsPredictableMartingaleIntegrand 𝓕 P M (fun _ _ ↦ 2 * C) :=
    (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ
      (fun _ _ ↦ 2 * C)).2.1 (isLocallyBoundedPredictable_const (2 * C))
  have hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |E n s ω| ≤ (fun _ _ ↦ 2 * C) s ω := by
    filter_upwards [hC] with ω hCω n s _
    rw [hE_eq n s ω]
    calc
      |A n s ω - V s ω| ≤ |A n s ω| + |V s ω| := abs_sub _ _
      _ ≤ C + C := add_le_add ((hWbound n).2 s ω) (hCω s)
      _ = 2 * C := by ring
  have hΦElim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ runningSup (Φ M (E n)) t) atTop (fun _ ↦ 0) :=
    hΦ.continuous M (fun _ _ ↦ 2 * C) Q E hM hcad hDint hQ
      (fun n ↦ (hJE n).integrand.isPredictableProcess) hbound t (hElim t)
  have hlinE (n : ℕ) := hΦ.linear_integrand M (A n) V hM hcad (hWint n).integrand hV 1 (-1)
  have hIconv (t : ℝ≥0) :
      TendstoInMeasure P
        (fun n ↦ runningSup (fun s ω ↦ Φ M (A n) s ω - Φ M V s ω) t) atTop (fun _ ↦ 0) := by
    refine (hΦElim t).congr_left fun n ↦ ?_
    filter_upwards [hlinE n] with ω hω
    refine runningSup_congr fun s ↦ ?_
    change Φ M (fun t ω ↦ 1 * A n t ω + (-1) * V t ω) s ω =
      Φ M (A n) s ω - Φ M V s ω
    rw [hω s]
    ring
  have hUcp := tendstoInMeasure_runningSup_localMartingaleIntegral h𝓕 hM hDint hQ
    (fun n ↦ (hJE n).integrand.isPredictableProcess) hbound
  have hJconv (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Jw n s ω - J s ω) t)
        atTop (fun _ ↦ 0) := by
    have hraw := hUcp.2 (fun n t ω ↦ 1 * Jw n t ω + (-1) * J t ω) (fun n ↦ hJE n) t (hElim t)
    refine hraw.congr_left fun n ↦ ?_
    filter_upwards with ω
    refine runningSup_congr fun s ↦ ?_
    ring
  have hElem (n : ℕ) : Indistinguishable P (Φ M (A n)) (Jw n) :=
    hΦ.elementary M (W n) hM hcad (hWbound n).1
  have hY : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Jw n s ω - Φ M V s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    intro k
    refine (hIconv (k : ℝ≥0)).congr_left fun n ↦ ?_
    filter_upwards [hElem n] with ω hω
    exact runningSup_congr fun s ↦ by rw [hω s]
  have hY' : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Jw n s ω - J s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    intro k
    exact hJconv (k : ℝ≥0)
  exact indistinguishable_of_runningSup_tendsto hY hY'

/-- If `Φ` is a bilinear extension with property (i), then `Φ M V` is a version of `V · M`. -/
private lemma isLocalMartingaleIntegral_of_isBilinearMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : IsBilinearMartingaleIntegral 𝓕 P Φ)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) :
    IsLocalMartingaleIntegral 𝓕 P M V (Φ M V) := by
  obtain ⟨Q, hQ, τ, hτ, hfin⟩ := hV.exists_localizing
  let U : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ cutoff n (V t ω)
  have hUpred (n : ℕ) : IsPredictableProcess 𝓕 P (U n) :=
    isPredictableProcess_cutoff hV.isPredictableProcess n
  have hU_LM (n : ℕ) : IsPredictableMartingaleIntegrand 𝓕 P M (U n) :=
    (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ (U n)).2.1
      (isLocallyBoundedPredictable_cutoff hV.isPredictableProcess n)
  have hJn_exists (n : ℕ) : ∃ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M (U n) I :=
    exists_isLocalMartingaleIntegral h𝓕 hM hcad (hU_LM n)
  choose Jn hJn using hJn_exists
  obtain ⟨J, hJ⟩ := exists_isLocalMartingaleIntegral h𝓕 hM hcad hV
  have hUn_indist (n : ℕ) : Indistinguishable P (Φ M (U n)) (Jn n) := by
    exact isLocalMartingaleIntegral_iff_of_bilinear_of_bounded (C := (n : ℝ)) h𝓕 hΦ hM hcad (hU_LM n)
      (.of_forall fun ω t ↦ abs_cutoff_le n (V t ω)) (Jn n) (hJn n)
  let E : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * U n t ω + (-1) * V t ω
  have hE_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) : E n t ω = cutoff n (V t ω) - V t ω := by
    simp only [E, U]
    ring
  have hEJ (n : ℕ) : IsLocalMartingaleIntegral 𝓕 P M (E n)
      (fun t ω ↦ 1 * Jn n t ω + (-1) * J t ω) :=
    (isLocalMartingaleIntegral_linear h𝓕 (hJn n) hJ hJ 1 (-1)).1
  have hleE : ∀ n s ω, |E n s ω| ≤ |V s ω| := by
    intro n s ω
    rw [hE_eq n s ω, abs_sub_comm]
    exact abs_sub_cutoff_le_abs n (V s ω)
  have hlimE : ∀ s ω, Tendsto (fun n ↦ E n s ω) atTop (𝓝 0) := by
    intro s ω
    have hfun : ∀ᶠ n : ℕ in atTop, E n s ω = 0 := by
      filter_upwards [eventually_cutoff_eq (V s ω)] with n hn
      rw [hE_eq n s ω, hn, sub_self]
    exact tendsto_const_nhds.congr' (hfun.mono fun n hn ↦ hn.symm)
  have hElim_ae := ae_tendsto_increasingIntegral_sq_of_dominated h𝓕 hM hQ hV
    (fun n ↦ (hEJ n).integrand.isPredictableProcess) hleE hlimE
  have hElim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) Q t)
        atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae
      (fun n ↦ aemeasurable_increasingIntegral_sq_of_isOptionalCovariation h𝓕 hQ
        ((hEJ n).integrand.isPredictableProcess) t) ?_
    filter_upwards [hElim_ae] with ω hω
    exact hω t
  have hVabs : IsPredictableMartingaleIntegrand 𝓕 P M (fun t ω ↦ |V t ω|) :=
    isPredictableMartingaleIntegrand_abs hV
  have hEbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s →
      |E n s ω| ≤ (fun t ω ↦ |V t ω|) s ω :=
    .of_forall fun ω n s _ ↦ hleE n s ω
  have hΦElim (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ runningSup (Φ M (E n)) t) atTop (fun _ ↦ 0) :=
    hΦ.continuous M (fun t ω ↦ |V t ω|) Q E hM hcad hVabs hQ
      (fun n ↦ (hEJ n).integrand.isPredictableProcess) hEbound t (hElim t)
  have hlinE (n : ℕ) := hΦ.linear_integrand M (U n) V hM hcad (hU_LM n) hV 1 (-1)
  have hIconv (t : ℝ≥0) :
      TendstoInMeasure P
        (fun n ↦ runningSup (fun s ω ↦ Φ M (U n) s ω - Φ M V s ω) t) atTop (fun _ ↦ 0) := by
    refine (hΦElim t).congr_left fun n ↦ ?_
    filter_upwards [hlinE n] with ω hω
    refine runningSup_congr fun s ↦ ?_
    change Φ M (fun t ω ↦ 1 * U n t ω + (-1) * V t ω) s ω =
      Φ M (U n) s ω - Φ M V s ω
    rw [hω s]
    ring
  have hUcp := tendstoInMeasure_runningSup_localMartingaleIntegral h𝓕 hM hVabs hQ
    (fun n ↦ (hEJ n).integrand.isPredictableProcess) hEbound
  have hJconv (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Jn n s ω - J s ω) t)
        atTop (fun _ ↦ 0) := by
    have hraw := hUcp.2 (fun n t ω ↦ 1 * Jn n t ω + (-1) * J t ω) (fun n ↦ hEJ n) t (hElim t)
    refine hraw.congr_left fun n ↦ ?_
    filter_upwards with ω
    refine runningSup_congr fun s ↦ ?_
    ring
  have hY : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Φ M (U n) s ω - Φ M V s ω) (k : ℝ≥0))
        atTop (fun _ ↦ 0) := fun k ↦ hIconv (k : ℝ≥0)
  have hY' : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Φ M (U n) s ω - J s ω) (k : ℝ≥0))
        atTop (fun _ ↦ 0) := by
    intro k
    refine (hJconv (k : ℝ≥0)).congr_left fun n ↦ ?_
    filter_upwards [hUn_indist n] with ω hω
    exact runningSup_congr fun s ↦ by rw [← hω s]
  have hIJ : Indistinguishable P (Φ M V) J :=
    indistinguishable_of_runningSup_tendsto hY hY'
  exact IsLocalMartingaleIntegral.congr h𝓕 hJ (.refl P M) (.refl P V) hIJ.symm

/-- [kallenberg2021], Theorem 20.13, uniqueness of the extension: there is a bilinear extension of
the elementary integral with property (i), and a map `Φ` is one iff `Φ M V` is a version of `V · M`
for every regular local martingale `M` and every `V` in `L(M)`. -/
theorem exists_isBilinearMartingaleIntegral_and_iff_isLocalMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearMartingaleIntegral 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearMartingaleIntegral 𝓕 P Φ ↔
        ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
          IsPredictableMartingaleIntegrand 𝓕 P M V → IsLocalMartingaleIntegral 𝓕 P M V (Φ M V) := by
  constructor
  · have h (M V : ℝ≥0 → Ω → ℝ) : ∃ I : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
          IsPredictableMartingaleIntegrand 𝓕 P M V → IsLocalMartingaleIntegral 𝓕 P M V I := by
      by_cases hMV : IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧
          IsPredictableMartingaleIntegrand 𝓕 P M V
      · obtain ⟨I, hI⟩ := exists_isLocalMartingaleIntegral h𝓕 hMV.1 hMV.2.1 hMV.2.2
        exact ⟨I, fun _ _ _ ↦ hI⟩
      · refine ⟨fun _ _ ↦ 0, fun hM hcad hV ↦ ?_⟩
        exact absurd ⟨hM, hcad, hV⟩ hMV
    choose Φ hΦ using h
    exact ⟨Φ, isBilinearMartingaleIntegral_of_forall h𝓕 fun M V hM hcad hV ↦ hΦ M V hM hcad hV⟩
  · intro Φ
    constructor
    · intro hΦ M V hM hcad hV
      exact isLocalMartingaleIntegral_of_isBilinearMartingaleIntegral h𝓕 hΦ hM hcad hV
    · intro hΦ
      exact isBilinearMartingaleIntegral_of_forall h𝓕 hΦ

end Characterization

end Kallenberg.Internal.Semimartingales
