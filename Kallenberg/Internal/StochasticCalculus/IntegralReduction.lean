/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations

/-! # The reduced case of the stochastic integral existence proof

Estimates, covariation identities, and Riesz functionals used in the reduced case of the
existence proof for the stochastic integral.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

section Reduced
/-- The square of the extended norm of a real number is the `ofReal` of its square. -/
private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [show ‖x‖ₑ = ENNReal.ofReal |x| from Real.enorm_eq_ofReal_abs x]
  rw [← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

omit [𝓕.IsRightContinuous] in
/-- The increasing integral is nondecreasing in its upper time bound. -/
lemma increasingIntegral_mono_time {W : ℝ≥0 → Ω → ℝ≥0∞} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {s t : ℝ≥0} (hst : s ≤ t) :
    increasingIntegral W A s ω ≤ increasingIntegral W A t ω :=
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

omit [𝓕.IsRightContinuous] in
/-- An almost sure limit of a process of `𝓜²` is in `L²`. -/
lemma IsL2BoundedContinuousMartingale.memLp_of_ae_tendsto
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    MemLp ξ 2 P := by
  obtain ⟨η, hη_mem, hη_ae, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale hM
  have hξη : ξ =ᵐ[P] η := by
    filter_upwards [hξ, hη_ae] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have heq : eLpNorm ξ (2 : ℝ≥0∞) P = eLpNorm η (2 : ℝ≥0∞) P := eLpNorm_congr_ae hξη
  change eLpNorm ξ (2 : ℝ≥0∞) P < ∞
  rw [heq]
  exact hη_mem

/-- Cauchy's bound for `V · [M, N]` when `N` is in `𝓜²`, in terms of the terminal variable of `N`.
-/
private lemma cauchy_bound_of_isL2BoundedContinuousMartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) :
    ∫⁻ ω, ‖finiteVariationIntegral V C t ω‖ₑ ∂P ≤
      (∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
          (covariation 𝓕 P M M) t ω ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
  have hQ := (isCovariation_covariation h𝓕 hM hM).1
  have hR := (isCovariation_covariation h𝓕 hNcont hNcont).1
  have hVint := isVariationIntegrand_covariation h𝓕 hM hNcont hV hC
  have h := lintegral_enorm_finiteVariationIntegral_le (V := V) h𝓕 t hM hNcont hC hQ hR
    hV.isStronglyProgressive hVint
  have hterm := lintegral_terminalValue_eq h𝓕 hN hR hξ
  rwa [hterm] at h

/-- The Stieltjes integral `V · [M, N]` up to time `n` is integrable when `N` is in `𝓜²`. -/
private lemma integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)))
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) t ω ∂P < ∞) :
    Integrable (fun ω ↦ finiteVariationIntegral V C t ω) P := by
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
  have hR := (isCovariation_covariation h𝓕 hNcont hNcont).1
  have hVint := isVariationIntegrand_covariation h𝓕 hM hNcont hV hC
  have hCad : Adapted 𝓕 C :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hNcont.stronglyAdapted hC).adapted
  have hmeas : AEMeasurable (fun ω ↦ finiteVariationIntegral V C t ω) P := by
    have h := (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCad hC.continuous hC.hasLocallyFiniteVariation hVint).1
      t
    exact ((h.mono (𝓕.le t) le_rfl).aemeasurable)
  have hbound := cauchy_bound_of_isL2BoundedContinuousMartingale h𝓕 t hM hV hN hC hξ
  have hξ_mem : MemLp ξ 2 P :=
    IsL2BoundedContinuousMartingale.memLp_of_ae_tendsto hN hξ
  have hξfin : ∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P < ∞ := by
    have hp : eLpNorm ξ (2 : ℝ≥0∞) P = (∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P) (by norm_num)
        (by norm_num) hξ_mem.aestronglyMeasurable]
      congr 1
      apply lintegral_congr
      intro ω
      simp [enorm_sq_eq_ofReal_sq]
    change eLpNorm ξ (2 : ℝ≥0∞) P < ∞ at hξ_mem
    rw [hp] at hξ_mem
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hξ_mem
  have hfin : ∫⁻ ω, ‖finiteVariationIntegral V C t ω‖ₑ ∂P < ∞ := by
    refine lt_of_le_of_lt hbound ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hξfin.ne)
  exact ⟨hmeas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hfin⟩

omit [𝓕.IsRightContinuous] in
/-- If `N` is in `𝓜²` with terminal variable `ξ`, then `E (terminalValue [N]) = E ξ²` is finite. -/
private lemma lintegral_ofReal_sq_lt_top_of_isL2
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    ∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P < ∞ := by
  have hξ_mem : MemLp ξ 2 P :=
    IsL2BoundedContinuousMartingale.memLp_of_ae_tendsto hM hξ
  have hp : eLpNorm ξ (2 : ℝ≥0∞) P = (∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P) (by norm_num)
      (by norm_num) hξ_mem.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro ω
    simp [enorm_sq_eq_ofReal_sq]
  change eLpNorm ξ (2 : ℝ≥0∞) P < ∞ at hξ_mem
  rw [hp] at hξ_mem
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hξ_mem

/-- The Stieltjes integral `V · [M, N]` is integrable at every time `s ≤ n` when `N` is in `𝓜²`
and the quadratic variation integral at time `n` is finite. -/
private lemma integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale_le
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)))
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞) {s : ℝ≥0} (hs : s ≤ (n : ℝ≥0)) :
    Integrable (fun ω ↦ finiteVariationIntegral V C s ω) P := by
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
  have hVint := isVariationIntegrand_covariation h𝓕 hM hNcont hV hC
  have hCad : Adapted 𝓕 C :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hNcont.stronglyAdapted hC).adapted
  have hmeas : AEMeasurable (fun ω ↦ finiteVariationIntegral V C s ω) P := by
    have h := (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCad hC.continuous hC.hasLocallyFiniteVariation hVint).1 s
    exact ((h.mono (𝓕.le s) le_rfl).aemeasurable)
  have hXs : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) s ω ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono (fun ω ↦ increasingIntegral_mono_time hs)) hK
  have hbound := cauchy_bound_of_isL2BoundedContinuousMartingale h𝓕 s hM hV hN hC hξ
  have hξfin := lintegral_ofReal_sq_lt_top_of_isL2 hN hξ
  have hfin : ∫⁻ ω, ‖finiteVariationIntegral V C s ω‖ₑ ∂P < ∞ := by
    refine lt_of_le_of_lt hbound ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hXs.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hξfin.ne)
  exact ⟨hmeas.aestronglyMeasurable, by simpa [HasFiniteIntegral] using hfin⟩

/-- If `M` is stopped at time `n`, every covariation of `M` and `N` is a version of its own stopped
process at time `n`. -/
private lemma isCovariation_stopped_of_stopped_left (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω) :
    Indistinguishable P C (stoppedProcess C (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 (n : ℝ≥0)
  have hMst : Indistinguishable P M (stoppedProcess M τ) := by
    filter_upwards [hMstop] with ω hω t
    change M t ω = M ((min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA) ω
    rw [untopA_min_coe t (n : ℝ≥0)]
    exact hω t
  have hCst := (isCovariation_stoppedProcess h𝓕 hM hN hC hτ).1
  have hCM : IsCovariation 𝓕 P M N (stoppedProcess C τ) :=
    IsCovariation.congr h𝓕 hCst hMst.symm (Indistinguishable.refl P N)
      (Indistinguishable.refl P (stoppedProcess C τ))
  exact isCovariation_unique h𝓕 hM hN hC hCM

omit [IsProbabilityMeasure P] in
/-- If the integrator path is stopped at time `n`, the finite-variation integral is constant after
time `n`. -/
lemma finiteVariationIntegral_const_after {A V : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hAvar : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hAstop : ∀ᵐ ω ∂P, ∀ t, A t ω = A (min t (n : ℝ≥0)) ω) :
    ∀ᵐ ω ∂P, ∀ t, (n : ℝ≥0) ≤ t →
      finiteVariationIntegral V A t ω = finiteVariationIntegral V A (n : ℝ≥0) ω := by
  filter_upwards [hAvar, hArc, hAstop] with ω hvar hrc hstop t ht
  have h1 := pathIntegral_stop hvar hrc (fun s ↦ V s ω) (n : ℝ≥0) t
  have hfun : (fun s : ℝ≥0 => (fun r => A r ω) (min s (n : ℝ≥0))) = fun s => A s ω := by
    funext s
    exact (hstop s).symm
  rw [hfun] at h1
  change finiteVariationIntegral V A t ω = finiteVariationIntegral V A (min t (n : ℝ≥0)) ω at h1
  rw [h1, min_eq_right ht]

omit [𝓕.IsRightContinuous] in
/-- For processes `I`, `N` of `𝓜²` and `η` the terminal variable of `I`, the integrals of `I_t N_t`
and of `η N_t` on a set of `𝓕 t` agree. -/
lemma integral_mul_condExp_eq_setIntegral
    {I N : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ} (hI : IsL2BoundedContinuousMartingale 𝓕 P I)
    (hIη : ∀ᵐ ω ∂P, Tendsto (fun s ↦ I s ω) atTop (𝓝 (η ω)))
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N) (t : ℝ≥0) {B : Set Ω}
    (hB : MeasurableSet[𝓕 t] B) :
    ∫ ω in B, I t ω * N t ω ∂P = ∫ ω in B, η ω * N t ω ∂P := by
  have hBm : MeasurableSet B := 𝓕.le t B hB
  have hη_mem : MemLp η 2 P :=
    IsL2BoundedContinuousMartingale.memLp_of_ae_tendsto hI hIη
  have hNt_mem : MemLp (N t) 2 P := isL2BoundedContinuousMartingale_memLp hN t
  have hη_int : Integrable η P := hη_mem.integrable (by norm_num)
  have hprod_int : Integrable (fun ω ↦ η ω * N t ω) P :=
    hη_mem.integrable_mul hNt_mem
  have hcond : (fun ω ↦ (P[η | 𝓕 t]) ω * N t ω) =ᵐ[P]
      P[fun ω ↦ η ω * N t ω | 𝓕 t] :=
    (condExp_mul_of_stronglyMeasurable_right (hN.martingale.stronglyAdapted t)
      hprod_int hη_int).symm
  have hprod_cond_int : Integrable (fun ω ↦ (P[η | 𝓕 t]) ω * N t ω) P :=
    (integrable_condExp (μ := P) (f := fun ω ↦ η ω * N t ω) (m := 𝓕 t)).congr hcond.symm
  have hIt : I t =ᵐ[P] P[η | 𝓕 t] := IsL2BoundedContinuousMartingale.condExp_eq hI hIη t
  calc ∫ ω in B, I t ω * N t ω ∂P
      = ∫ ω in B, (P[η | 𝓕 t]) ω * N t ω ∂P :=
        setIntegral_congr_ae hBm (hIt.mono fun ω hω _ ↦ by rw [hω])
    _ = ∫ ω in B, (P[fun ω ↦ η ω * N t ω | 𝓕 t]) ω ∂P :=
        setIntegral_congr_ae hBm (hcond.mono fun ω hω _ ↦ hω)
    _ = ∫ ω in B, η ω * N t ω ∂P :=
        setIntegral_condExp (𝓕.le t) hprod_int hB

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integral of a two-valued function against a fixed integrable process. -/
lemma integral_comp_two_valued
    {σ : Ω → ℝ≥0} {s t : ℝ≥0} {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) (hval : ∀ ω, (ω ∈ B → σ ω = s) ∧ (ω ∉ B → σ ω = t))
    {f : ℝ≥0 → Ω → ℝ} (hf_s : Integrable (f s) P) (hf_t : Integrable (f t) P) :
    ∫ ω, f (σ ω) ω ∂P = ∫ ω in B, f s ω ∂P + ∫ ω in Bᶜ, f t ω ∂P := by
  have hBm : MeasurableSet B := 𝓕.le s B hB
  have hfun : (fun ω ↦ f (σ ω) ω) = B.indicator (f s) + Bᶜ.indicator (f t) := by
    funext ω
    by_cases hω : ω ∈ B
    · have hσ : σ ω = s := (hval ω).1 hω
      simp [hσ, hω]
    · have hσ : σ ω = t := (hval ω).2 hω
      simp [hσ, hω]
  calc ∫ ω, f (σ ω) ω ∂P
      = ∫ ω, (B.indicator (f s) ω + Bᶜ.indicator (f t) ω) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        exact congrFun hfun ω
    _ = ∫ ω, B.indicator (f s) ω ∂P + ∫ ω, Bᶜ.indicator (f t) ω ∂P :=
        integral_add (hf_s.indicator hBm) (hf_t.indicator hBm.compl)
    _ = ∫ ω in B, f s ω ∂P + ∫ ω in Bᶜ, f t ω ∂P := by
        rw [integral_indicator hBm, integral_indicator hBm.compl]

/-- Stopping a covariation in the right argument. -/
lemma isCovariation_stopped_process_of_isCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    IsCovariation 𝓕 P M (stoppedProcess N ρ) (stoppedProcess C ρ) := by
  have hNρ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess N ρ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hN hρ
  have h1 : Indistinguishable P (covariation 𝓕 P M (stoppedProcess N ρ))
      (stoppedProcess (covariation 𝓕 P M N) ρ) :=
    covariation_stopped_right_of_indistinguishable h𝓕 hM hN hρ
  have h2 : Indistinguishable P (covariation 𝓕 P M N) C :=
    isCovariation_unique h𝓕 hM hN (isCovariation_covariation h𝓕 hM hN).1 hC
  have h2stop : Indistinguishable P (stoppedProcess (covariation 𝓕 P M N) ρ)
      (stoppedProcess C ρ) := by
    filter_upwards [h2] with ω hω t
    simp only [stoppedProcess]
    rw [hω ((min (t : WithTop ℝ≥0) (ρ ω)).untopA)]
  exact IsCovariation.congr h𝓕 (isCovariation_covariation h𝓕 hM hNρ).1
    (Indistinguishable.refl P M) (Indistinguishable.refl P (stoppedProcess N ρ))
    (h1.trans h2stop)

/-- If `M` is stopped at time `n`, almost every path of a covariation of `M` and `N` is constant
after time `n`. -/
lemma ae_const_after_of_isCovariation_stopped_left (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = C (min t (n : ℝ≥0)) ω := by
  have hCstop := isCovariation_stopped_of_stopped_left h𝓕 n hM hN hC hMstop
  filter_upwards [hCstop] with ω hω t
  have ht := hω t
  have hmin : (min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA = min t (n : ℝ≥0) :=
    untopA_min_coe t (n : ℝ≥0)
  change C t ω = C ((min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA) ω at ht
  rwa [hmin] at ht

/-- The Stieltjes integral `V · [M, N]` is integrable at every time when `N` is in `𝓜²` and `M` is
stopped at time `n`. -/
lemma integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale_any
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)))
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ finiteVariationIntegral V C t ω) P := by
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
  have hCstop := ae_const_after_of_isCovariation_stopped_left h𝓕 n hM hNcont hC hMstop
  have hCrc : ∀ᵐ ω ∂P, IsRightContinuous fun r ↦ C r ω :=
    hC.continuous.mono fun ω h ↦ h.isRightContinuous
  have hconst := finiteVariationIntegral_const_after (V := V) n hC.hasLocallyFiniteVariation hCrc hCstop
  have hmin_le : min t (n : ℝ≥0) ≤ (n : ℝ≥0) := min_le_right _ _
  have hGmin := integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale_le h𝓕 n hM hV
    hN hC hξ hK hmin_le
  have hEq : (fun ω ↦ finiteVariationIntegral V C t ω) =ᵐ[P]
      fun ω ↦ finiteVariationIntegral V C (min t (n : ℝ≥0)) ω := by
    filter_upwards [hconst] with ω hω
    by_cases ht : (n : ℝ≥0) ≤ t
    · rw [min_eq_right ht]
      exact hω t ht
    · rw [min_eq_left (le_of_not_ge ht)]
  exact hGmin.congr hEq.symm

/-- A chosen process of `𝓜²` with terminal variable `ξ`. -/
noncomputable def martingaleOfL2 (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : continuousMartingaleL2 𝓕 P) : ℝ≥0 → Ω → ℝ :=
  Classical.choose ((continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.1 ξ)

/-- The defining properties of the chosen process of `𝓜²` with terminal variable `ξ`. -/
lemma martingaleOfL2_spec (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : continuousMartingaleL2 𝓕 P) :
    IsL2BoundedContinuousMartingale 𝓕 P (martingaleOfL2 𝓕 P ξ) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ martingaleOfL2 𝓕 P ξ t ω) atTop (𝓝 ((ξ : Lp ℝ 2 P) ω))) ∧
      ‖ξ‖ₑ = ⨆ t, eLpNorm (martingaleOfL2 𝓕 P ξ t) 2 P :=
  Classical.choose_spec ((continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.1 ξ)

/-- The chosen covariation of `M` with the chosen process of `𝓜²` of terminal variable `ξ`. -/
noncomputable def covOfL2 (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ℝ≥0 → Ω → ℝ) (ξ : continuousMartingaleL2 𝓕 P) : ℝ≥0 → Ω → ℝ :=
  covariation 𝓕 P M (martingaleOfL2 𝓕 P ξ)

/-- The Riesz functional on `𝓜²`: `ξ ↦ E ∫_0^n V d[M, N]` for a process `N` of `𝓜²` with terminal
variable `ξ`. -/
noncomputable def reducedRieszFunctional (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] (M V : ℝ≥0 → Ω → ℝ) (n : ℕ) (ξ : continuousMartingaleL2 𝓕 P) : ℝ :=
  ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω ∂P

/-- The chosen covariation of `M` with `ξ` is the covariation of `M` with any process of `𝓜²` having
terminal variable `ξ`. -/
lemma covOfL2_congr_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {ξ : continuousMartingaleL2 𝓕 P} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 ((ξ : Lp ℝ 2 P) ω))) :
    Indistinguishable P (covOfL2 𝓕 P M ξ) (covariation 𝓕 P M N) := by
  have hspec := martingaleOfL2_spec 𝓕 P ξ
  have hN₀ : IsContinuousLocalMartingale 𝓕 P (martingaleOfL2 𝓕 P ξ) :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspec.1
  have hind : Indistinguishable P (martingaleOfL2 𝓕 P ξ) N :=
    (continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.2 _ _ hspec.1 hN _ hspec.2.1 hlim
  exact covariation_congr_right h𝓕 hM hN₀ hind

/-- The chosen covariation of `M` with `ξ` is additive in `ξ`. -/
private lemma covOfL2_add_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (ξ η : continuousMartingaleL2 𝓕 P) :
    Indistinguishable P (covOfL2 𝓕 P M (ξ + η))
      (fun t ω ↦ covOfL2 𝓕 P M ξ t ω + covOfL2 𝓕 P M η t ω) := by
  let E := continuousMartingaleL2 𝓕 P
  let N₁ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P ξ
  let N₂ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P η
  let N₃ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P (ξ + η)
  have h₁ := martingaleOfL2_spec 𝓕 P ξ
  have h₂ := martingaleOfL2_spec 𝓕 P η
  have h₃ := martingaleOfL2_spec 𝓕 P (ξ + η)
  have hN₁₂ : IsL2BoundedContinuousMartingale 𝓕 P (fun t ω ↦ N₁ t ω + N₂ t ω) :=
    isL2BoundedContinuousMartingale_add h₁.1 h₂.1
  have hlim₁₂ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N₁ t ω + N₂ t ω) atTop
      (𝓝 (((ξ + η : E) : Lp ℝ 2 P) ω)) := by
    filter_upwards [h₁.2.1, h₂.2.1, Lp.coeFn_add (ξ : Lp ℝ 2 P) (η : Lp ℝ 2 P)] with ω h1 h2 h3
    have hadd : ((ξ + η : E) : Lp ℝ 2 P) = (ξ : Lp ℝ 2 P) + (η : Lp ℝ 2 P) := rfl
    rw [hadd, h3]
    exact h1.add h2
  have hN₃₀ : IsContinuousLocalMartingale 𝓕 P N₃ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₃.1
  have hind : Indistinguishable P N₃ (fun t ω ↦ N₁ t ω + N₂ t ω) :=
    (continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.2 N₃ _ h₃.1 hN₁₂ _
      h₃.2.1 hlim₁₂
  have hc1 : Indistinguishable P (covOfL2 𝓕 P M (ξ + η))
      (covariation 𝓕 P M (fun t ω ↦ N₁ t ω + N₂ t ω)) :=
    covariation_congr_right h𝓕 hM hN₃₀ hind
  have hN₁₀ : IsContinuousLocalMartingale 𝓕 P N₁ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₁.1
  have hN₂₀ : IsContinuousLocalMartingale 𝓕 P N₂ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₂.1
  have hlin := covariation_linear_right_of_indistinguishable h𝓕 hM hN₁₀ hN₂₀ (1 : ℝ) (1 : ℝ)
  have hfun : (fun t ω ↦ (1 : ℝ) * N₁ t ω + (1 : ℝ) * N₂ t ω) =
      fun t ω ↦ N₁ t ω + N₂ t ω := by
    funext t ω; simp
  rw [hfun] at hlin
  have hlin' : Indistinguishable P (covariation 𝓕 P M (fun t ω ↦ N₁ t ω + N₂ t ω))
      (fun t ω ↦ covOfL2 𝓕 P M ξ t ω + covOfL2 𝓕 P M η t ω) := by
    simpa [covOfL2, N₁, N₂] using hlin
  exact hc1.trans hlin'

/-- The chosen covariation of `M` with `ξ` is homogeneous in `ξ`. -/
private lemma covOfL2_smul_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (c : ℝ) (ξ : continuousMartingaleL2 𝓕 P) :
    Indistinguishable P (covOfL2 𝓕 P M (c • ξ))
      (fun t ω ↦ c * covOfL2 𝓕 P M ξ t ω) := by
  let E := continuousMartingaleL2 𝓕 P
  let N₁ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P ξ
  let N₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * N₁ t ω
  let N₃ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P (c • ξ)
  have h₁ := martingaleOfL2_spec 𝓕 P ξ
  have h₃ := martingaleOfL2_spec 𝓕 P (c • ξ)
  have hN₂ : IsL2BoundedContinuousMartingale 𝓕 P N₂ :=
    isL2BoundedContinuousMartingale_smul h₁.1 c
  have hlim₂ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N₂ t ω) atTop
      (𝓝 (((c • ξ : E) : Lp ℝ 2 P) ω)) := by
    filter_upwards [h₁.2.1, Lp.coeFn_smul c (ξ : Lp ℝ 2 P)] with ω h1 h2
    have hsmul : ((c • ξ : E) : Lp ℝ 2 P) = c • (ξ : Lp ℝ 2 P) := rfl
    rw [hsmul, h2]
    exact h1.const_mul c
  have hN₃₀ : IsContinuousLocalMartingale 𝓕 P N₃ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₃.1
  have hind : Indistinguishable P N₃ N₂ :=
    (continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.2 N₃ _ h₃.1 hN₂ _
      h₃.2.1 hlim₂
  have hc1 : Indistinguishable P (covOfL2 𝓕 P M (c • ξ)) (covariation 𝓕 P M N₂) :=
    covariation_congr_right h𝓕 hM hN₃₀ hind
  have hN₁₀ : IsContinuousLocalMartingale 𝓕 P N₁ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₁.1
  have hlin := covariation_linear_right_of_indistinguishable h𝓕 hM hN₁₀ hN₁₀ c 0
  have hfun : (fun t ω ↦ c * N₁ t ω + (0 : ℝ) * N₁ t ω) = N₂ := by
    funext t ω; simp [N₂]
  have hfun2 : (fun t ω ↦ c * covariation 𝓕 P M N₁ t ω + (0 : ℝ) * covariation 𝓕 P M N₁ t ω) =
      fun t ω ↦ c * covOfL2 𝓕 P M ξ t ω := by
    funext t ω; simp [covOfL2, N₁]
  rw [hfun, hfun2] at hlin
  exact hc1.trans hlin

/-- The chosen covariation of `M` with `0` vanishes. -/
private lemma covOfL2_zero_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    Indistinguishable P (covOfL2 𝓕 P M 0) (fun _ _ ↦ (0 : ℝ)) := by
  let E := continuousMartingaleL2 𝓕 P
  let N₀ : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P (0 : E)
  have h₀ := martingaleOfL2_spec 𝓕 P (0 : E)
  let Z : ℝ≥0 → Ω → ℝ := fun _ _ ↦ (0 : ℝ)
  have hZ : IsL2BoundedContinuousMartingale 𝓕 P Z := isL2BoundedContinuousMartingale_zero
  have hlim₀ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N₀ t ω) atTop (𝓝 ((0 : Lp ℝ 2 P) ω)) := h₀.2.1
  have hlimZ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 ((0 : Lp ℝ 2 P) ω)) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω]
    exact tendsto_const_nhds
  have hN₀₀ : IsContinuousLocalMartingale 𝓕 P N₀ :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale h₀.1
  have hind : Indistinguishable P N₀ Z :=
    (continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)).2.2 N₀ Z h₀.1 hZ _
      hlim₀ hlimZ
  have hc1 : Indistinguishable P (covOfL2 𝓕 P M 0) (covariation 𝓕 P M Z) :=
    covariation_congr_right h𝓕 hM hN₀₀ hind
  have hZcont : IsContinuousLocalMartingale 𝓕 P Z :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hZ
  have hC0 : IsCovariation 𝓕 P M Z (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_comm.1
      ((isCovariation_const (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.2 M hM)
  have hchosen := (isCovariation_covariation h𝓕 hM hZcont).1
  have hindZ : Indistinguishable P (covariation 𝓕 P M Z) (fun _ _ ↦ (0 : ℝ)) :=
    isCovariation_unique h𝓕 hM hZcont hchosen hC0
  exact hc1.trans hindZ

/-- The finite-variation integral of `V` against the chosen covariation of `ξ` is integrable. -/
private lemma integrable_finiteVariationIntegral_covOfL2
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    (ξ : continuousMartingaleL2 𝓕 P) :
    Integrable (fun ω ↦ finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω) P := by
  have hspec := martingaleOfL2_spec 𝓕 P ξ
  have hNcont : IsContinuousLocalMartingale 𝓕 P (martingaleOfL2 𝓕 P ξ) :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspec.1
  have hC : IsCovariation 𝓕 P M (martingaleOfL2 𝓕 P ξ) (covOfL2 𝓕 P M ξ) :=
    (isCovariation_covariation h𝓕 hM hNcont).1
  exact integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale h𝓕 (n : ℝ≥0) hM hV
    hspec.1 hC hspec.2.1 hK

/-- The Riesz functional vanishes at zero. -/
private lemma reducedRieszFunctional_zero
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    reducedRieszFunctional 𝓕 P M V n (0 : continuousMartingaleL2 𝓕 P) = 0 := by
  have hc0 := covOfL2_zero_of_indistinguishable h𝓕 hM
  have hF0 : ∀ᵐ ω ∂P, finiteVariationIntegral V (covOfL2 𝓕 P M 0) (n : ℝ≥0) ω = 0 := by
    filter_upwards [(finiteVariationIntegral_congr_of_indistinguishable hc0).mono fun ω h ↦ h (n : ℝ≥0)] with ω h
    rw [h]
    exact finiteVariationIntegral_zero_right V (n : ℝ≥0) ω
  rw [reducedRieszFunctional, integral_congr_ae hF0]
  simp

/-- The Riesz functional is additive. -/
lemma reducedRieszFunctional_add
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    (ξ η : continuousMartingaleL2 𝓕 P) :
    reducedRieszFunctional 𝓕 P M V n (ξ + η) =
      reducedRieszFunctional 𝓕 P M V n ξ + reducedRieszFunctional 𝓕 P M V n η := by
  have hspecξ := martingaleOfL2_spec 𝓕 P ξ
  have hspecη := martingaleOfL2_spec 𝓕 P η
  have hNξ : IsContinuousLocalMartingale 𝓕 P (martingaleOfL2 𝓕 P ξ) :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspecξ.1
  have hNη : IsContinuousLocalMartingale 𝓕 P (martingaleOfL2 𝓕 P η) :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspecη.1
  have hCξ : IsCovariation 𝓕 P M (martingaleOfL2 𝓕 P ξ) (covOfL2 𝓕 P M ξ) :=
    (isCovariation_covariation h𝓕 hM hNξ).1
  have hCη : IsCovariation 𝓕 P M (martingaleOfL2 𝓕 P η) (covOfL2 𝓕 P M η) :=
    (isCovariation_covariation h𝓕 hM hNη).1
  have hVξ : IsVariationIntegrand 𝓕 P (covOfL2 𝓕 P M ξ) V :=
    isVariationIntegrand_covariation h𝓕 hM hNξ hV hCξ
  have hVη : IsVariationIntegrand 𝓕 P (covOfL2 𝓕 P M η) V :=
    isVariationIntegrand_covariation h𝓕 hM hNη hV hCη
  have hVfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ covOfL2 𝓕 P M ξ s ω) < ∞ ∧
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ covOfL2 𝓕 P M η s ω) < ∞ := by
    filter_upwards [hVξ.lt_top, hVη.lt_top] with ω h1 h2 t
    exact ⟨h1 t, h2 t⟩
  have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ covOfL2 𝓕 P M ξ t ω :=
    hCξ.continuous.mono fun ω h ↦ h.isRightContinuous
  have hBrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ covOfL2 𝓕 P M η t ω :=
    hCη.continuous.mono fun ω h ↦ h.isRightContinuous
  have hadd := finiteVariationIntegral_add_integrator
    (A := covOfL2 𝓕 P M ξ) (B := covOfL2 𝓕 P M η) (V := V)
    hCξ.hasLocallyFiniteVariation hArc hCη.hasLocallyFiniteVariation hBrc
    (fun ω ↦ measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω) hVfin
  have hc := covOfL2_add_of_indistinguishable h𝓕 hM ξ η
  have hind : ∀ᵐ ω ∂P, finiteVariationIntegral V (covOfL2 𝓕 P M (ξ + η)) (n : ℝ≥0) ω =
      finiteVariationIntegral V
        (fun t ω ↦ covOfL2 𝓕 P M ξ t ω + covOfL2 𝓕 P M η t ω) (n : ℝ≥0) ω :=
    (finiteVariationIntegral_congr_of_indistinguishable hc).mono fun ω h ↦ h (n : ℝ≥0)
  have hF₁ := integrable_finiteVariationIntegral_covOfL2 h𝓕 n hM hV hK ξ
  have hF₂ := integrable_finiteVariationIntegral_covOfL2 h𝓕 n hM hV hK η
  rw [reducedRieszFunctional, reducedRieszFunctional, reducedRieszFunctional]
  calc ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M (ξ + η)) (n : ℝ≥0) ω ∂P
      = ∫ ω, finiteVariationIntegral V
          (fun t ω ↦ covOfL2 𝓕 P M ξ t ω + covOfL2 𝓕 P M η t ω) (n : ℝ≥0) ω ∂P :=
        integral_congr_ae hind
    _ = ∫ ω, (finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω +
          finiteVariationIntegral V (covOfL2 𝓕 P M η) (n : ℝ≥0) ω) ∂P :=
        integral_congr_ae (hadd.mono fun ω h ↦ h (n : ℝ≥0))
    _ = ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω ∂P +
          ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M η) (n : ℝ≥0) ω ∂P :=
        integral_add hF₁ hF₂

/-- The Riesz functional is homogeneous. -/
lemma reducedRieszFunctional_smul
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    (c : ℝ) (ξ : continuousMartingaleL2 𝓕 P) :
    reducedRieszFunctional 𝓕 P M V n (c • ξ) =
      c * reducedRieszFunctional 𝓕 P M V n ξ := by
  have hspecξ := martingaleOfL2_spec 𝓕 P ξ
  have hNξ : IsContinuousLocalMartingale 𝓕 P (martingaleOfL2 𝓕 P ξ) :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspecξ.1
  have hCξ : IsCovariation 𝓕 P M (martingaleOfL2 𝓕 P ξ) (covOfL2 𝓕 P M ξ) :=
    (isCovariation_covariation h𝓕 hM hNξ).1
  have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ covOfL2 𝓕 P M ξ t ω :=
    hCξ.continuous.mono fun ω h ↦ h.isRightContinuous
  have hcm := finiteVariationIntegral_const_mul_integrator (A := covOfL2 𝓕 P M ξ) (V := V) c
    hCξ.hasLocallyFiniteVariation hArc
  have hc := covOfL2_smul_of_indistinguishable h𝓕 hM c ξ
  have hind : ∀ᵐ ω ∂P, finiteVariationIntegral V (covOfL2 𝓕 P M (c • ξ)) (n : ℝ≥0) ω =
      finiteVariationIntegral V (fun t ω ↦ c * covOfL2 𝓕 P M ξ t ω) (n : ℝ≥0) ω :=
    (finiteVariationIntegral_congr_of_indistinguishable hc).mono fun ω h ↦ h (n : ℝ≥0)
  have hF := integrable_finiteVariationIntegral_covOfL2 h𝓕 n hM hV hK ξ
  rw [reducedRieszFunctional, reducedRieszFunctional]
  calc ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M (c • ξ)) (n : ℝ≥0) ω ∂P
      = ∫ ω, finiteVariationIntegral V (fun t ω ↦ c * covOfL2 𝓕 P M ξ t ω) (n : ℝ≥0) ω ∂P :=
        integral_congr_ae hind
    _ = ∫ ω, c * finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω ∂P :=
        integral_congr_ae (hcm.mono fun ω h ↦ h (n : ℝ≥0))
    _ = c * ∫ ω, finiteVariationIntegral V (covOfL2 𝓕 P M ξ) (n : ℝ≥0) ω ∂P :=
        integral_const_mul c _

/-- Cauchy-Schwarz bound for the Riesz functional on `𝓜²`. -/
lemma reducedRieszFunctional_norm_le
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    (ξ : continuousMartingaleL2 𝓕 P) :
    ‖reducedRieszFunctional 𝓕 P M V n ξ‖ ≤
      Real.sqrt (∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P).toReal * ‖ξ‖ := by
  let K : ℝ≥0∞ := ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
    (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P
  let N : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P ξ
  let C : ℝ≥0 → Ω → ℝ := covOfL2 𝓕 P M ξ
  let G : Ω → ℝ := fun ω ↦ finiteVariationIntegral V C (n : ℝ≥0) ω
  change ‖reducedRieszFunctional 𝓕 P M V n ξ‖ ≤ Real.sqrt K.toReal * ‖ξ‖
  have hspec := martingaleOfL2_spec 𝓕 P ξ
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hspec.1
  have hC : IsCovariation 𝓕 P M N C :=
    (isCovariation_covariation h𝓕 hM hNcont).1
  have hGint : Integrable G P :=
    integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale h𝓕 (n : ℝ≥0) hM hV
      hspec.1 hC hspec.2.1 hK
  have hbound := cauchy_bound_of_isL2BoundedContinuousMartingale h𝓕 (n : ℝ≥0) hM hV hspec.1 hC hspec.2.1
  have hξ_norm : (∫⁻ ω, ENNReal.ofReal (((ξ : Lp ℝ 2 P) ω) ^ 2) ∂P) ^ (1 / 2 : ℝ) = ‖ξ‖ₑ := by
    have hcoee : eLpNorm (fun ω ↦ (ξ : Lp ℝ 2 P) ω) (2 : ℝ≥0∞) P = ‖ξ‖ₑ := by
      rw [← Lp.enorm_def]
      norm_cast
    rw [← hcoee, eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P)
      (by norm_num) (by norm_num) (Lp.aestronglyMeasurable (ξ : Lp ℝ 2 P))]
    congr 1
    apply lintegral_congr
    intro ω
    simp [enorm_sq_eq_ofReal_sq]
  have hbound' : ∫⁻ ω, ‖G ω‖ₑ ∂P ≤ K ^ (1 / 2 : ℝ) * ‖ξ‖ₑ := by
    have h := hbound
    rwa [hξ_norm] at h
  have hK'_ : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK.ne).symm
  have hKpow : K ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt K.toReal) := by
    conv_lhs => rw [hK'_]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  have hξenorm : ‖ξ‖ₑ = ENNReal.ofReal ‖ξ‖ := (ofReal_norm ξ).symm
  have hprod : K ^ (1 / 2 : ℝ) * ‖ξ‖ₑ = ENNReal.ofReal (Real.sqrt K.toReal * ‖ξ‖) := by
    rw [hKpow, hξenorm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hmain : ENNReal.ofReal ‖reducedRieszFunctional 𝓕 P M V n ξ‖ ≤
      ENNReal.ofReal (Real.sqrt K.toReal * ‖ξ‖) := by
    calc ENNReal.ofReal ‖reducedRieszFunctional 𝓕 P M V n ξ‖
        = ENNReal.ofReal ‖∫ ω, G ω ∂P‖ := rfl
      _ ≤ ENNReal.ofReal (∫ ω, ‖G ω‖ ∂P) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm G)
      _ = ∫⁻ ω, ‖G ω‖ₑ ∂P := ofReal_integral_norm_eq_lintegral_enorm hGint
      _ ≤ K ^ (1 / 2 : ℝ) * ‖ξ‖ₑ := hbound'
      _ = ENNReal.ofReal (Real.sqrt K.toReal * ‖ξ‖) := hprod
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hmain

/-- The Riesz functional as a continuous linear functional on `𝓜²`. -/
noncomputable def reducedRieszContinuousLinearMap
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞) :
    continuousMartingaleL2 𝓕 P →L[ℝ] ℝ :=
  let K : ℝ≥0∞ := ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
    (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P
  LinearMap.mkContinuous
    { toFun := reducedRieszFunctional 𝓕 P M V n
      map_add' := reducedRieszFunctional_add h𝓕 n hM hV hK
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact reducedRieszFunctional_smul h𝓕 n hM hV hK c ξ }
    (Real.sqrt K.toReal)
    (fun ξ ↦ by
      have h := reducedRieszFunctional_norm_le h𝓕 n hM hV hK ξ
      simpa [K] using h)

end Reduced

end Uniqueness

end Kallenberg.Internal.StochasticCalculus
